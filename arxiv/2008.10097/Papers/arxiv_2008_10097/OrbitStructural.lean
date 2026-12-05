module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihong Wu, Jiaming Xu, Sophie H. Yu,
   "Testing correlation of unlabeled random graphs", arXiv:2008.10097 (v4),
   https://arxiv.org/abs/2008.10097v4, DOI: https://doi.org/10.1214/22-aap1786. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2008_10097.OrbitBackbone

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural Constraints `(T1)`–`(T4)` and `(P1)`–`(P7)` on Backbone Graphs

This module formalizes Section 5.2 part 2 (backbone structural properties `(T1)`–`(T4)` for orbit
forests and `(P1)`–`(P7)` for orbit pseudoforests) of *Testing Correlation of Unlabeled Random
Graphs* (Wu, Xu, Yu, `arXiv:2008.10097v4`):

1. **Giant-edge endpoint pairs and forest properties `(T1)`–`(T4)`**: canonical unordered giant
   endpoint pair `giantPair hO : Sym2 (nodeOrbitLayer σ m)` for `O ∈ layerGiantEdges σ H m`,
   `forest_backbone_props`, loop-freeness `not_giantPair_isDiag_of_isAcyclic` (`(T3)`), and simple
   forest structure `isAcyclic_backboneSimple_of_isAcyclic` (`(T1)`).
2. **Pseudoforest properties `(P1)`–`(P7)` and single/double bridge decomposition**:
   `pseudoforest_backbone_props` (`(P1)`–`(P5)`), `layerBridgesSingle` (`ℰ_single(m)`),
   `layerBridgesDouble` (`ℰ_double(m)`), `layerBridgesDouble_half`, and
   `layerBridgesDouble_plain_and_distinct` (`(P6)`–`(P7)`).
3. **Layerwise edge-orbit decomposition**: partition of `edgeOrbitsOf σ H` across layers
   `t ∈ Finset.Icc 1 k` for orbit forests and orbit pseudoforests (`two_mul_ncard_edgeSet_forest`,
   `two_mul_ncard_edgeSet_pseudoforest`).

## Main declarations

- `giantPair`, `giantPair_spec`, `forest_backbone_props`, `not_giantPair_isDiag_of_isAcyclic`,
  `isAcyclic_backboneSimple_of_isAcyclic`.
- `pseudoforest_backbone_props`, `layerBridgesSingle`, `layerBridgesDouble`,
  `layerBridgesDouble_half`, `layerBridgesDouble_plain_and_distinct`.
- `layerBridges_eq_single_union_double`, `disjoint_layerBridgesSingle_double`,
  `layerBridgesDouble_eq_empty_of_isAcyclic`, `two_mul_ncard_edgeSet_forest`,
  `two_mul_ncard_edgeSet_pseudoforest`.

## Source correspondence

Source file: `main.tex`:
- , , ,
  : `forest_backbone_props`, `not_giantPair_isDiag_of_isAcyclic`,
  `isAcyclic_backboneSimple_of_isAcyclic`.
- , , , ,
  , , : `pseudoforest_backbone_props`,
  `layerBridgesSingle`, `layerBridgesDouble`, `layerBridgesDouble_plain_and_distinct`.
-/

public section

open Equiv Equiv.Perm SimpleGraph
open scoped Finset BigOperators

namespace Papers.arxiv_2008_10097

section StructuralProperties

variable {V : Type*} [Finite V]

private lemma existsUnique_giantPair {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    {O : Set (Sym2 V)} (hO : O ∈ layerGiantEdges σ H m) :
    ∃! p : Sym2 (nodeOrbitLayer σ m), ∀ e ∈ O, edgeNodeOrbits σ e = p.map Subtype.val := by
  obtain ⟨hOof, hlen, _⟩ := mem_layerGiantEdges_iff.mp hO
  obtain ⟨i, j, _, rfl, _⟩ := mem_edgeOrbitsOf_iff.mp hOof
  have he₀ : s(i, j) ∈ sym2EdgeOrbit σ s(i, j) := mem_sym2EdgeOrbit_self σ _
  have hui : (nodeOrbitMk σ i).len = m := hlen _ he₀ _ (Sym2.mem_mk_left _ _)
  have huj : (nodeOrbitMk σ j).len = m := hlen _ he₀ _ (Sym2.mem_mk_right _ _)
  refine ⟨s(⟨nodeOrbitMk σ i, hui⟩, ⟨nodeOrbitMk σ j, huj⟩), fun e he ↦ ?_, fun p hp ↦ ?_⟩
  · exact edgeNodeOrbits_eq_of_mem_sym2EdgeOrbit he
  · exact Sym2.map.injective Subtype.val_injective (hp _ he₀).symm

/-- Canonical unordered pair of `m`-node orbits connected by `O ∈ layerGiantEdges σ H m`
(off-diagonal for Type-M matchings, diagonal `s(u, u)` for Type-C self-loops). -/
noncomputable def giantPair {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    {O : Set (Sym2 V)} (hO : O ∈ layerGiantEdges σ H m) : Sym2 (nodeOrbitLayer σ m) :=
  (existsUnique_giantPair hO).choose

theorem giantPair_spec {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    {O : Set (Sym2 V)} (hO : O ∈ layerGiantEdges σ H m) {e : Sym2 V} (he : e ∈ O) :
    edgeNodeOrbits σ e = (giantPair hO).map Subtype.val :=
  (existsUnique_giantPair hO).choose_spec.1 e he

theorem giantPair_eq_of_mem {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    {O : Set (Sym2 V)} (hO : O ∈ layerGiantEdges σ H m)
    {u v : nodeOrbitLayer σ m} {i j : V} (hi : i ∈ u.1.carrier) (hj : j ∈ v.1.carrier)
    (he : s(i, j) ∈ O) : giantPair hO = s(u, v) := by
  apply Sym2.map.injective Subtype.val_injective
  rw [← giantPair_spec hO he]
  change s(nodeOrbitMk σ i, nodeOrbitMk σ j) = s(u.1, v.1)
  rw [NodeOrbit.mem_carrier_iff.mp hi, NodeOrbit.mem_carrier_iff.mp hj]

theorem mem_compGiantEdges_iff_giantPair {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    {C : (backboneSimple σ H m).ConnectedComponent} {O : Set (Sym2 V)} :
    O ∈ compGiantEdges σ H m C ↔
      ∃ hO : O ∈ layerGiantEdges σ H m, ∀ u ∈ giantPair hO, u ∈ C.supp := by
  rw [mem_compGiantEdges_iff]
  constructor
  · rintro ⟨hO, u₀, hu₀, e₀, he₀, hm₀⟩
    refine ⟨hO, fun u hu ↦ ?_⟩
    obtain ⟨_, _, _, hEq, _⟩ := mem_edgeOrbitsOf_iff.mp (mem_layerGiantEdges_iff.mp hO).1
    have hspec := giantPair_spec hO he₀
    have hu_mem : u.1 ∈ edgeNodeOrbits σ e₀ := by
      rw [hspec]; exact Sym2.mem_map.mpr ⟨u, hu, rfl⟩
    induction e₀ using Sym2.ind with
    | _ x y =>
      change u.1 ∈ s(nodeOrbitMk σ x, nodeOrbitMk σ y) at hu_mem
      rw [Sym2.mem_iff] at hu_mem
      rcases hu_mem with hx | hy
      · obtain ⟨w, hwC, hxw⟩ := compGiantEdges_endpoints_in_comp
          (mem_compGiantEdges_iff.mpr ⟨hO, u₀, hu₀, _, he₀, hm₀⟩) he₀ (Sym2.mem_mk_left x y)
        have hwu : w = u := Subtype.ext ((NodeOrbit.mem_carrier_iff.mp hxw).symm.trans hx.symm)
        exact hwu ▸ hwC
      · obtain ⟨w, hwC, hyw⟩ := compGiantEdges_endpoints_in_comp
          (mem_compGiantEdges_iff.mpr ⟨hO, u₀, hu₀, _, he₀, hm₀⟩) he₀ (Sym2.mem_mk_right x y)
        have hwu : w = u := Subtype.ext ((NodeOrbit.mem_carrier_iff.mp hyw).symm.trans hy.symm)
        exact hwu ▸ hwC
  · rintro ⟨hO, hall⟩
    obtain ⟨i, j, _, hEq, _⟩ := mem_edgeOrbitsOf_iff.mp (mem_layerGiantEdges_iff.mp hO).1
    have he₀ : s(i, j) ∈ O := hEq ▸ mem_sym2EdgeOrbit_self σ _
    induction hp : giantPair hO using Sym2.ind with
    | _ u v =>
      refine ⟨hO, u, hall u (hp ▸ Sym2.mem_mk_left u v), s(i, j), he₀, ?_⟩
      rw [giantPair_spec hO he₀, hp]
      exact Sym2.mem_mk_left u.1 v.1

private lemma comp_sum_bridge_excess_ge {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    (C : (backboneSimple σ H m).ConnectedComponent) {ℬ : Finset (Set (Sym2 V))}
    (hℬ : ℬ ⊆ compBridges σ H m C) :
    (m : ℤ) * ℬ.card ≤ ∑ O ∈ ℬ.attach,
      (if hO : O.1 ∈ layerBridges σ H m then
        2 * ((Nat.lcm (bridgeEnd hO).len m : ℤ) - ((bridgeEnd hO).len : ℤ)) else 0) := by
  have hle : ∑ _ ∈ ℬ.attach, (m : ℤ) ≤ ∑ O ∈ ℬ.attach,
      (if hO : O.1 ∈ layerBridges σ H m then
        2 * ((Nat.lcm (bridgeEnd hO).len m : ℤ) - ((bridgeEnd hO).len : ℤ)) else 0) :=
    Finset.sum_le_sum fun O _ ↦ by
      have hOB : O.1 ∈ layerBridges σ H m := (mem_compBridges_iff.mp (hℬ O.2)).1
      simp only [hOB, ↓reduceDIte]; exact bridge_excess_term_ge hOB
  simpa [Finset.sum_const, smul_eq_mul, mul_comm] using hle

/-- **Properties `(T1)`–`(T4)` for orbit forests**: every backbone component is a tree component
with at most one split or incident bridge (`(compSplits).card + (compBridges).card ≤ 1`), and every
bridge connects `S_m` to `S_ℓ` with `ℓ ∣ m`. -/
theorem forest_backbone_props {σ : Equiv.Perm V} {H : SimpleGraph V} (hF : H.IsAcyclic) (m : ℕ) :
    (∀ C : (backboneSimple σ H m).ConnectedComponent,
      IsTreeComponent σ H m C ∧ (compSplits σ H m C).card + (compBridges σ H m C).card ≤ 1) ∧
    (∀ O ∈ layerBridges σ H m, ∀ hO : O ∈ layerBridges σ H m, (bridgeEnd hO).len ∣ m) := by
  constructor
  · intro C
    have hm_pos : 0 < m := by obtain ⟨u, _⟩ := C.nonempty_supp; exact u.2 ▸ u.1.len_pos
    have hlt := compExcessWith_lt_zero_of_isAcyclic hF C (Finset.Subset.refl _)
    have hge := two_mul_compExcessWith_ge C (Finset.Subset.refl _)
    have hconn := compGiantEdges_card_ge σ H m C
    have hB := comp_sum_bridge_excess_ge C (Finset.Subset.refl _)
    have htot : 2 * (m : ℤ) * ((compGiantEdges σ H m C).card - (C.supp.ncard : ℤ)) +
        (m : ℤ) * ((compSplits σ H m C).card + (compBridges σ H m C).card) < 0 := by linarith
    have hT : (compGiantEdges σ H m C).card + 1 = C.supp.ncard := by
      by_contra hne
      have : (0 : ℤ) ≤ (compGiantEdges σ H m C).card - (C.supp.ncard : ℤ) := by omega
      have : (0 : ℤ) ≤ (m : ℤ) * ((compSplits σ H m C).card + (compBridges σ H m C).card) := by
        positivity
      nlinarith
    have hdiff : ((compGiantEdges σ H m C).card : ℤ) - (C.supp.ncard : ℤ) = -1 := by omega
    rw [hdiff] at htot; exact ⟨hT, by nlinarith⟩
  · intro O _ hO; obtain ⟨hlt, i, hi, j, hj, hOeq⟩ := bridge_spec hO
    obtain ⟨_, _, _, _, hOsub⟩ := mem_edgeOrbitsOf_iff.mp (mem_layerBridges_iff.mp hO).1
    have hmi : (nodeOrbit σ i).ncard = m := by
      rw [← NodeOrbit.len_mk, NodeOrbit.mem_carrier_iff.mp hi, (bridgeStart hO).2]
    have hmj : (nodeOrbit σ j).ncard = (bridgeEnd hO).len := by
      rw [← NodeOrbit.len_mk, NodeOrbit.mem_carrier_iff.mp hj]
    have hns : ¬ σ.SameCycle j i := fun hs ↦ by
      have := congrArg Set.ncard (nodeOrbit_eq_iff_sameCycle.mpr hs); omega
    by_contra hndvd
    exact not_isPseudoforest_of_bridge_not_dvd hns (by omega) (by rw [hmj, hmi]; exact hndvd)
      (by rw [Sym2.eq_swap, ← hOeq]; exact hOsub) hF.hasPseudoforestDensity

/-- **Property `(T3)` (no Type-C self-loops in orbit forests)**: if `H` is acyclic, no giant edge
in `layerGiantEdges σ H m` is diagonal. -/
theorem not_giantPair_isDiag_of_isAcyclic {σ : Equiv.Perm V} {H : SimpleGraph V}
    (hF : H.IsAcyclic) {m : ℕ} {O : Set (Sym2 V)} (hO : O ∈ layerGiantEdges σ H m) :
    ¬ (giantPair hO).IsDiag := by
  intro hdiag
  induction hp : giantPair hO using Sym2.ind with
  | _ u v =>
    rw [hp, Sym2.mk_isDiag_iff] at hdiag
    subst hdiag
    obtain ⟨hOof, _, hOnc⟩ := mem_layerGiantEdges_iff.mp hO
    obtain ⟨_, _, _, _, hOsub⟩ := mem_edgeOrbitsOf_iff.mp hOof
    set S := (Set.toFinite u.1.carrier).toFinset
    obtain ⟨x₀, hx₀⟩ := u.1.carrier_nonempty
    have hSne : S.Nonempty := ⟨x₀, (Set.Finite.mem_toFinset _).mpr hx₀⟩
    have hScard : S.card = m := by
      rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _), ← NodeOrbit.len_def, u.2]
    have hsub : O ⊆ {e : Sym2 V | e ∈ H.edgeSet ∧ ∀ x ∈ e, x ∈ S} := fun e he ↦ by
      refine ⟨hOsub he, fun x hx ↦ (Set.Finite.mem_toFinset _).mpr ?_⟩
      have hm : nodeOrbitMk σ x ∈ edgeNodeOrbits σ e := Sym2.mem_map.mpr ⟨x, hx, rfl⟩
      rw [giantPair_spec hO he, hp] at hm
      change nodeOrbitMk σ x ∈ s(u.1, u.1) at hm
      rw [Sym2.mem_iff, or_self] at hm
      exact NodeOrbit.mem_carrier_iff.mpr hm
    have hlt := ncard_edgeSet_induce_lt_of_isAcyclic hF hSne
    rw [ncard_edgeSet_induce_eq H S, hScard] at hlt
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega

/-- **Property `(T1)` (`backboneSimple` is acyclic for orbit forests)**. -/
theorem isAcyclic_backboneSimple_of_isAcyclic {σ : Equiv.Perm V} {H : SimpleGraph V}
    (hF : H.IsAcyclic) (m : ℕ) : (backboneSimple σ H m).IsAcyclic := by
  have htree_all : ∀ C : (backboneSimple σ H m).ConnectedComponent, C.toSimpleGraph.IsTree := by
    have hlt_all : ∀ C : (backboneSimple σ H m).ConnectedComponent,
        C.toSimpleGraph.edgeSet.ncard < C.supp.ncard := by
      intro C
      have hT : (compGiantEdges σ H m C).card + 1 = C.supp.ncard :=
        ((forest_backbone_props hF m).1 C).1
      have hex : ∀ e : C.toSimpleGraph.edgeSet,
          ∃ O ∈ compGiantEdges σ H m C,
            ∀ x ∈ O, edgeNodeOrbits σ x = e.1.map (fun u ↦ u.1.1) := by
        rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u v =>
          obtain ⟨huv, i, hi, j, hj, hsub⟩ := (backboneSimple_adj σ H m u.1 v.1).mp he
          have huv' : u.1 ≠ v.1 := huv
          have hi' : i ∈ u.1.1.carrier := hi; have hj' : j ∈ v.1.1.carrier := hj
          have hns : ¬ σ.SameCycle i j := fun hs ↦ huv' <| Subtype.ext <|
            (NodeOrbit.mem_carrier_iff.mp hi').symm.trans
              ((nodeOrbitMk_eq_iff.mpr hs).trans (NodeOrbit.mem_carrier_iff.mp hj'))
          have hnc : (sym2EdgeOrbit σ s(i, j)).ncard = m := by
            rw [ncard_sym2EdgeOrbit_of_not_sameCycle σ hns,
              show (nodeOrbit σ i).ncard = m by
                rw [← NodeOrbit.len_mk, NodeOrbit.mem_carrier_iff.mp hi', u.1.2],
              show (nodeOrbit σ j).ncard = m by
                rw [← NodeOrbit.len_mk, NodeOrbit.mem_carrier_iff.mp hj', v.1.2], Nat.lcm_self]
          have hno : ∀ x ∈ sym2EdgeOrbit σ s(i, j), edgeNodeOrbits σ x = s(u.1.1, v.1.1) :=
            fun x hx ↦ by
              rw [edgeNodeOrbits_eq_of_mem_sym2EdgeOrbit hx]
              change s(nodeOrbitMk σ i, nodeOrbitMk σ j) = s(u.1.1, v.1.1)
              rw [NodeOrbit.mem_carrier_iff.mp hi', NodeOrbit.mem_carrier_iff.mp hj']
          refine ⟨sym2EdgeOrbit σ s(i, j), mem_compGiantEdges_iff.mpr ⟨mem_layerGiantEdges_iff.mpr
            ⟨mem_edgeOrbitsOf_iff.mpr ⟨i, j, fun h ↦ hns (h ▸ SameCycle.rfl), rfl, hsub⟩,
              fun x hx w hw ↦ ?_, hnc⟩,
            u.1, u.2, s(i, j), mem_sym2EdgeOrbit_self σ _,
            by rw [hno _ (mem_sym2EdgeOrbit_self σ _)]; exact Sym2.mem_mk_left _ _⟩, hno⟩
          rw [hno x hx, Sym2.mem_iff] at hw
          rcases hw with rfl | rfl <;> [exact u.1.2; exact v.1.2]
      let pick : C.toSimpleGraph.edgeSet → Set (Sym2 V) := fun e ↦ (hex e).choose
      have hinj : Function.Injective pick := fun e₁ e₂ heq ↦ Subtype.ext <| by
        obtain ⟨i, j, _, hOeq, _⟩ := mem_edgeOrbitsOf_iff.mp
          (mem_layerGiantEdges_iff.mp (mem_compGiantEdges_iff.mp (hex e₁).choose_spec.1).1).1
        have hx₁ : s(i, j) ∈ pick e₁ := by
          change s(i, j) ∈ (hex e₁).choose; rw [hOeq]; exact mem_sym2EdgeOrbit_self σ _
        have hx₂ : s(i, j) ∈ pick e₂ := by rw [← heq]; exact hx₁
        exact Sym2.map.injective (fun a b h ↦ Subtype.ext (Subtype.ext h))
          (((hex e₁).choose_spec.2 _ hx₁).symm.trans ((hex e₂).choose_spec.2 _ hx₂))
      have hle : C.toSimpleGraph.edgeSet.ncard ≤ (compGiantEdges σ H m C).card := by
        calc C.toSimpleGraph.edgeSet.ncard = Nat.card C.toSimpleGraph.edgeSet :=
              (Nat.card_coe_set_eq _).symm
          _ = (Set.range pick).ncard := (Set.ncard_range_of_injective hinj).symm
          _ ≤ (compGiantEdges σ H m C : Set (Set (Sym2 V))).ncard :=
              Set.ncard_le_ncard (Set.range_subset_iff.mpr fun e ↦ (hex e).choose_spec.1)
                (Set.toFinite _)
          _ = (compGiantEdges σ H m C).card := Set.ncard_coe_finset _
      omega
    have hpf : (backboneSimple σ H m).HasPseudoforestDensity :=
      SimpleGraph.hasPseudoforestDensity_iff_connectedComponent.mpr fun C ↦ (hlt_all C).le
    intro C
    rcases SimpleGraph.hasPseudoforestDensity_iff_connectedComponent_isTree_or_eq.mp hpf C with
      hT | heq
    · exact hT
    · exact absurd heq (hlt_all C).ne
  intro u c hc
  set C := (backboneSimple σ H m).connectedComponentMk u
  have hsupp : ∀ w ∈ c.support, w ∈ C.supp := fun w hw ↦ by
    classical exact ConnectedComponent.sound (c.takeUntil w hw).reachable.symm
  let emb := SimpleGraph.Embedding.induce (G := backboneSimple σ H m) C.supp
  have hc_ind : (c.induce C.supp hsupp).IsCycle := by
    rw [← SimpleGraph.Walk.isCycle_map_iff_of_injective (f := emb.toHom) emb.injective,
      SimpleGraph.Walk.map_induce]
    exact hc
  exact (htree_all C).isAcyclic (c.induce C.supp hsupp) hc_ind

/-- **Properties `(P1)`–`(P5)` for orbit pseudoforests**. -/
theorem pseudoforest_backbone_props {σ : Equiv.Perm V} {H : SimpleGraph V}
    (hpf : H.HasPseudoforestDensity) (m : ℕ) :
    (∀ C : (backboneSimple σ H m).ConnectedComponent,
      (IsTreeComponent σ H m C ∨ IsUnicyclicComponent σ H m C) ∧
      (IsUnicyclicComponent σ H m C → IsPlainComponent σ H m C) ∧
      (compSplits σ H m C).card + (compBridges σ H m C).card ≤ 2 ∧
      ((compSplits σ H m C).card + (compBridges σ H m C).card = 2 →
        ∀ O ∈ compBridges σ H m C, ∀ hO : O ∈ layerBridges σ H m,
          Even m ∧ 2 * (bridgeEnd hO).len = m)) ∧
    (∀ O ∈ layerBridges σ H m, ∀ hO : O ∈ layerBridges σ H m, (bridgeEnd hO).len ∣ m) := by
  constructor
  · intro C
    have hm_pos : 0 < m := by obtain ⟨u, _⟩ := C.nonempty_supp; exact u.2 ▸ u.1.len_pos
    have hle0 : compExcessWith σ H m C (compBridges σ H m C) ≤ 0 := by
      have hle := pseudoforest_union_orbits_le_verts hpf
        (compOrbitFinset σ H m C (compBridges σ H m C))
        (compOrbitFinset_subset_edgeOrbitsOf C (Finset.Subset.refl _))
        (compVertsWith σ H m C (compBridges σ H m C))
        (fun O hO ↦ (compOrbitFinset_spec C (Finset.Subset.refl _) hO).1)
      have hnc := ncard_biUnion_finset_eq (compOrbitFinset σ H m C (compBridges σ H m C))
        (fun O ↦ O) ((edgeOrbitsOf_pairwiseDisjoint σ H).subset (Finset.coe_subset.mpr
          (compOrbitFinset_subset_edgeOrbitsOf C (Finset.Subset.refl _))))
      rw [compExcessWith_def, compEdgesWith_def, hnc]; simpa [Nat.cast_sum] using hle
    have hge := two_mul_compExcessWith_ge C (Finset.Subset.refl _)
    have hconn := compGiantEdges_card_ge σ H m C
    have hB := comp_sum_bridge_excess_ge C (Finset.Subset.refl _)
    have htot : 2 * (m : ℤ) * ((compGiantEdges σ H m C).card - (C.supp.ncard : ℤ)) +
        (m : ℤ) * ((compSplits σ H m C).card + (compBridges σ H m C).card) ≤ 0 := by linarith
    have hP1 : IsTreeComponent σ H m C ∨ IsUnicyclicComponent σ H m C := by
      by_contra h; push Not at h
      have : (1 : ℤ) ≤ (compGiantEdges σ H m C).card - (C.supp.ncard : ℤ) := by
        rw [isTreeComponent_def, isUnicyclicComponent_def] at h; omega
      have : (0 : ℤ) ≤ (m : ℤ) * ((compSplits σ H m C).card + (compBridges σ H m C).card) := by
        positivity
      nlinarith
    have hP3 : IsUnicyclicComponent σ H m C → IsPlainComponent σ H m C := fun hU ↦ by
      rw [isUnicyclicComponent_def] at hU
      have hdiff : ((compGiantEdges σ H m C).card : ℤ) - (C.supp.ncard : ℤ) = 0 := by omega
      rw [hdiff] at htot
      have : (compSplits σ H m C).card + (compBridges σ H m C).card = 0 := by nlinarith
      exact ⟨Finset.card_eq_zero.mp (by omega), Finset.card_eq_zero.mp (by omega)⟩
    have hP4 : (compSplits σ H m C).card + (compBridges σ H m C).card ≤ 2 := by
      have : (-1 : ℤ) ≤ (compGiantEdges σ H m C).card - (C.supp.ncard : ℤ) := by omega
      nlinarith
    have hP5 : (compSplits σ H m C).card + (compBridges σ H m C).card = 2 →
        ∀ O ∈ compBridges σ H m C, ∀ hO : O ∈ layerBridges σ H m,
          Even m ∧ 2 * (bridgeEnd hO).len = m := by
      intro h2 O hOC hO
      have hdiff : ((compGiantEdges σ H m C).card : ℤ) - (C.supp.ncard : ℤ) = -1 := by
        rcases hP1 with hT | hU
        · rw [isTreeComponent_def] at hT; omega
        · have ⟨hS, hBr⟩ := hP3 hU; simp [hS, hBr] at h2
      have hsum_eq : ∑ x ∈ (compBridges σ H m C).attach,
          (if h : x.1 ∈ layerBridges σ H m then
            2 * ((Nat.lcm (bridgeEnd h).len m : ℤ) - ((bridgeEnd h).len : ℤ)) else 0) =
          (m : ℤ) * (compBridges σ H m C).card := by
        have hle_sum : ∑ x ∈ (compBridges σ H m C).attach,
            (if h : x.1 ∈ layerBridges σ H m then
              2 * ((Nat.lcm (bridgeEnd h).len m : ℤ) - ((bridgeEnd h).len : ℤ)) else 0) ≤
            (m : ℤ) * (compBridges σ H m C).card := by
          rw [hdiff] at hge
          have hm2 : (m : ℤ) * (compSplits σ H m C).card + (m : ℤ) * (compBridges σ H m C).card =
              2 * (m : ℤ) := by
            have h2z : ((compSplits σ H m C).card : ℤ) +
                ((compBridges σ H m C).card : ℤ) = 2 := by exact_mod_cast h2
            nlinarith
          linarith
        exact le_antisymm hle_sum hB
      have hterm_eq :
          2 * ((Nat.lcm (bridgeEnd hO).len m : ℤ) - ((bridgeEnd hO).len : ℤ)) = m := by
        have hsub0 : ∑ x ∈ (compBridges σ H m C).attach,
            ((if h : x.1 ∈ layerBridges σ H m then
              2 * ((Nat.lcm (bridgeEnd h).len m : ℤ) - ((bridgeEnd h).len : ℤ)) else 0) - m) =
            0 := by
          rw [Finset.sum_sub_distrib, hsum_eq, Finset.sum_const, Finset.card_attach, nsmul_eq_mul,
            mul_comm, sub_self]
        have hnn : ∀ x ∈ (compBridges σ H m C).attach,
            (0 : ℤ) ≤ (if h : x.1 ∈ layerBridges σ H m then
              2 * ((Nat.lcm (bridgeEnd h).len m : ℤ) - ((bridgeEnd h).len : ℤ)) else 0) - m := by
          intro x _; have hxB : x.1 ∈ layerBridges σ H m := (mem_compBridges_iff.mp x.2).1
          simp only [hxB, ↓reduceDIte]; have := bridge_excess_term_ge hxB; omega
        have hx0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsub0 ⟨O, hOC⟩
          (Finset.mem_attach _ _)
        simp only [hO, ↓reduceDIte] at hx0; omega
      have hpos := (bridgeEnd hO).len_pos; have hlt := (bridge_spec hO).1
      have hle_lcm := Nat.le_of_dvd (Nat.lcm_pos hpos (by omega))
        (Nat.dvd_lcm_right (bridgeEnd hO).len m)
      exact (two_mul_lcm_sub_ge hpos hlt).2.mp (by omega)
    exact ⟨hP1, hP3, hP4, hP5⟩
  · intro O _ hO; obtain ⟨hlt, i, hi, j, hj, hOeq⟩ := bridge_spec hO
    obtain ⟨_, _, _, _, hOsub⟩ := mem_edgeOrbitsOf_iff.mp (mem_layerBridges_iff.mp hO).1
    have hmi : (nodeOrbit σ i).ncard = m := by
      rw [← NodeOrbit.len_mk, NodeOrbit.mem_carrier_iff.mp hi, (bridgeStart hO).2]
    have hmj : (nodeOrbit σ j).ncard = (bridgeEnd hO).len := by
      rw [← NodeOrbit.len_mk, NodeOrbit.mem_carrier_iff.mp hj]
    have hns : ¬ σ.SameCycle j i := fun hs ↦ by
      have := congrArg Set.ncard (nodeOrbit_eq_iff_sameCycle.mpr hs); omega
    by_contra hndvd
    exact not_isPseudoforest_of_bridge_not_dvd hns (by omega) (by rw [hmj, hmi]; exact hndvd)
      (by rw [Sym2.eq_swap, ← hOeq]; exact hOsub) hpf

/-- Single-bridge set `ℰ_single(m)` (`main.tex` eq. (7141)). -/
noncomputable def layerBridgesSingle (σ : Equiv.Perm V) (H : SimpleGraph V) (m : ℕ) :
    Finset (Set (Sym2 V)) :=
  (Set.toFinite {O | ∃ hO : O ∈ layerBridges σ H m,
    compSplits σ H m ((backboneSimple σ H m).connectedComponentMk (bridgeStart hO)) = ∅ ∧
    compBridges σ H m ((backboneSimple σ H m).connectedComponentMk (bridgeStart hO)) =
      {O}}).toFinset

/-- Double-bridge set `ℰ_double(m)` (`main.tex` eq. (7143)). -/
noncomputable def layerBridgesDouble (σ : Equiv.Perm V) (H : SimpleGraph V) (m : ℕ) :
    Finset (Set (Sym2 V)) :=
  (Set.toFinite {O | ∃ hO : O ∈ layerBridges σ H m,
    compSplits σ H m ((backboneSimple σ H m).connectedComponentMk (bridgeStart hO)) ≠ ∅ ∨
    compBridges σ H m ((backboneSimple σ H m).connectedComponentMk (bridgeStart hO)) ≠
      {O}}).toFinset

@[simp]
theorem mem_layerBridgesSingle_iff {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    {O : Set (Sym2 V)} :
    O ∈ layerBridgesSingle σ H m ↔ ∃ hO : O ∈ layerBridges σ H m,
      compSplits σ H m ((backboneSimple σ H m).connectedComponentMk (bridgeStart hO)) = ∅ ∧
      compBridges σ H m ((backboneSimple σ H m).connectedComponentMk (bridgeStart hO)) = {O} :=
  Set.Finite.mem_toFinset _

@[simp]
theorem mem_layerBridgesDouble_iff {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    {O : Set (Sym2 V)} :
    O ∈ layerBridgesDouble σ H m ↔ ∃ hO : O ∈ layerBridges σ H m,
      compSplits σ H m ((backboneSimple σ H m).connectedComponentMk (bridgeStart hO)) ≠ ∅ ∨
      compBridges σ H m ((backboneSimple σ H m).connectedComponentMk (bridgeStart hO)) ≠ {O} :=
  Set.Finite.mem_toFinset _

theorem bridge_mem_compBridges_self {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    {O : Set (Sym2 V)} (hO : O ∈ layerBridges σ H m) :
    O ∈ compBridges σ H m ((backboneSimple σ H m).connectedComponentMk (bridgeStart hO)) :=
  mem_compBridges_iff.mpr ⟨hO, rfl⟩

theorem disjoint_layerBridgesSingle_double (σ : Equiv.Perm V) (H : SimpleGraph V) (m : ℕ) :
    Disjoint (layerBridgesSingle σ H m) (layerBridgesDouble σ H m) :=
  Finset.disjoint_left.mpr fun _ hS hD ↦ by
    obtain ⟨_, h1, h2⟩ := mem_layerBridgesSingle_iff.mp hS
    obtain ⟨_, hne⟩ := mem_layerBridgesDouble_iff.mp hD
    rcases hne with hne1 | hne2
    · exact hne1 h1
    · exact hne2 h2

theorem layerBridges_eq_single_union_double (σ : Equiv.Perm V) (H : SimpleGraph V) (m : ℕ) :
    layerBridges σ H m = layerBridgesSingle σ H m ∪ layerBridgesDouble σ H m := by
  classical
  ext O
  rw [Finset.mem_union, mem_layerBridgesSingle_iff, mem_layerBridgesDouble_iff]
  constructor
  · intro hO
    by_cases h :
        compSplits σ H m ((backboneSimple σ H m).connectedComponentMk (bridgeStart hO)) = ∅ ∧
        compBridges σ H m ((backboneSimple σ H m).connectedComponentMk (bridgeStart hO)) = {O}
    · exact Or.inl ⟨hO, h⟩
    · rw [not_and_or] at h
      exact Or.inr ⟨hO, h⟩
  · rintro (⟨hO, _⟩ | ⟨hO, _⟩) <;> exact hO

theorem layerBridgesDouble_eq_empty_of_isAcyclic {σ : Equiv.Perm V} {H : SimpleGraph V}
    (hF : H.IsAcyclic) (m : ℕ) : layerBridgesDouble σ H m = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun O hOD ↦ ?_
  obtain ⟨hO, hne⟩ := mem_layerBridgesDouble_iff.mp hOD
  set C := (backboneSimple σ H m).connectedComponentMk (bridgeStart hO)
  have hle := ((forest_backbone_props hF m).1 C).2
  have hOin : O ∈ compBridges σ H m C := bridge_mem_compBridges_self hO
  have hBpos : 1 ≤ (compBridges σ H m C).card := Finset.one_le_card.mpr ⟨O, hOin⟩
  rcases hne with hS | hBr
  · have := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS); omega
  · obtain ⟨O', hO'eq⟩ := Finset.card_eq_one.mp (by omega : (compBridges σ H m C).card = 1)
    exact hBr ((Finset.mem_singleton.mp (hO'eq ▸ hOin)).symm ▸ hO'eq)

theorem layerBridgesDouble_half {σ : Equiv.Perm V} {H : SimpleGraph V}
    (hpf : H.HasPseudoforestDensity) {m : ℕ} {O : Set (Sym2 V)}
    (hO : O ∈ layerBridgesDouble σ H m) :
    ∃ hOB : O ∈ layerBridges σ H m, Even m ∧ 2 * (bridgeEnd hOB).len = m := by
  obtain ⟨hOB, hne⟩ := mem_layerBridgesDouble_iff.mp hO
  set C := (backboneSimple σ H m).connectedComponentMk (bridgeStart hOB)
  have hOin : O ∈ compBridges σ H m C := bridge_mem_compBridges_self hOB
  have hBpos : 1 ≤ (compBridges σ H m C).card := Finset.one_le_card.mpr ⟨O, hOin⟩
  have h2 : (compSplits σ H m C).card + (compBridges σ H m C).card = 2 := by
    have hle := ((pseudoforest_backbone_props hpf m).1 C).2.2.1
    rcases hne with hS | hBr
    · have := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS); omega
    · have : 2 ≤ (compBridges σ H m C).card := by
        by_contra hlt2
        obtain ⟨O', hO'⟩ := Finset.card_eq_one.mp (by omega : (compBridges σ H m C).card = 1)
        exact hBr ((Finset.mem_singleton.mp (hO' ▸ hOin)).symm ▸ hO')
      omega
  exact ⟨hOB, ((pseudoforest_backbone_props hpf m).1 C).2.2.2 h2 O hOin hOB⟩

private lemma disjoint_compOrbitFinset_of_ne_comp {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    {C₁ C₂ : (backboneSimple σ H m).ConnectedComponent} (hne : C₁ ≠ C₂)
    {ℬ₁ ℬ₂ : Finset (Set (Sym2 V))} (h₁ : ℬ₁ ⊆ compBridges σ H m C₁)
    (h₂ : ℬ₂ ⊆ compBridges σ H m C₂) :
    Disjoint (compOrbitFinset σ H m C₁ ℬ₁) (compOrbitFinset σ H m C₂ ℬ₂) :=
  Finset.disjoint_left.mpr fun O hO₁ hO₂ ↦ by
    obtain ⟨_, _, _, rfl, hOs⟩ := mem_edgeOrbitsOf_iff.mp
      (compOrbitFinset_subset_edgeOrbitsOf C₁ h₁ hO₁)
    obtain ⟨u₁, hu₁, hm₁⟩ := (compOrbitFinset_spec C₁ h₁ hO₁).2.1 _ (mem_sym2EdgeOrbit_self σ _)
    obtain ⟨u₂, hu₂, hm₂⟩ := (compOrbitFinset_spec C₂ h₂ hO₂).2.1 _ (mem_sym2EdgeOrbit_self σ _)
    have hne_u : u₁ ≠ u₂ := fun h ↦ hne (hu₁.symm.trans (h ▸ hu₂))
    rw [edgeNodeOrbits_def] at hm₁ hm₂
    change _ ∈ s(_, _) at hm₁ hm₂; rw [Sym2.mem_iff] at hm₁ hm₂
    have hadj : (backboneSimple σ H m).Adj u₁ u₂ := by
      rw [backboneSimple_adj]
      refine ⟨hne_u, ?_⟩
      rcases hm₁ with h1 | h1 <;> rcases hm₂ with h2 | h2
      · exact (hne_u (Subtype.ext (h1.trans h2.symm))).elim
      · exact ⟨_, NodeOrbit.mem_carrier_iff.mpr h1.symm, _,
          NodeOrbit.mem_carrier_iff.mpr h2.symm, hOs⟩
      · exact ⟨_, NodeOrbit.mem_carrier_iff.mpr h1.symm, _,
          NodeOrbit.mem_carrier_iff.mpr h2.symm, by rwa [Sym2.eq_swap]⟩
      · exact (hne_u (Subtype.ext (h1.trans h2.symm))).elim
    exact hne (hu₁.symm.trans ((ConnectedComponent.sound hadj.reachable).trans hu₂))

private lemma disjoint_compOrbitFinset_of_lt {σ : Equiv.Perm V} {H : SimpleGraph V} {ℓ m : ℕ}
    (hlt : ℓ < m) (C₁ : (backboneSimple σ H m).ConnectedComponent)
    (C₂ : (backboneSimple σ H ℓ).ConnectedComponent)
    {ℬ₁ ℬ₂ : Finset (Set (Sym2 V))} (h₁ : ℬ₁ ⊆ compBridges σ H m C₁)
    (h₂ : ℬ₂ ⊆ compBridges σ H ℓ C₂) :
    Disjoint (compOrbitFinset σ H m C₁ ℬ₁) (compOrbitFinset σ H ℓ C₂ ℬ₂) :=
  Finset.disjoint_left.mpr fun O hO₁ hO₂ ↦ by
    obtain ⟨_, _, _, rfl, _⟩ := mem_edgeOrbitsOf_iff.mp
      (compOrbitFinset_subset_edgeOrbitsOf C₁ h₁ hO₁)
    obtain ⟨u₁, _, hm₁⟩ := (compOrbitFinset_spec C₁ h₁ hO₁).2.1 _ (mem_sym2EdgeOrbit_self σ _)
    have := (compOrbitFinset_spec C₂ h₂ hO₂).2.2 _ (mem_sym2EdgeOrbit_self σ _) u₁.1 hm₁
    rw [u₁.2] at this; omega

private lemma bridge_notMem_compOrbitFinset {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    (C : (backboneSimple σ H m).ConnectedComponent) {ℬ : Finset (Set (Sym2 V))}
    (_hℬ : ℬ ⊆ compBridges σ H m C) {O : Set (Sym2 V)} (hO : O ∈ layerBridges σ H m)
    (hnot : O ∉ ℬ) : O ∉ compOrbitFinset σ H m C ℬ := by
  rw [mem_compOrbitFinset_iff]
  rintro (hG | ⟨u, _, hEq⟩ | hB)
  · obtain ⟨hlt, i, _, j, hj, rfl⟩ := bridge_spec hO
    have hmem : bridgeEnd hO ∈ edgeNodeOrbits σ s(i, j) := by
      change bridgeEnd hO ∈ s(nodeOrbitMk σ i, nodeOrbitMk σ j)
      rw [NodeOrbit.mem_carrier_iff.mp hj]; exact Sym2.mem_mk_right _ _
    have := (mem_layerGiantEdges_iff.mp (mem_compGiantEdges_iff.mp hG).1).2.1 _
      (mem_sym2EdgeOrbit_self σ _) _ hmem
    omega
  · obtain ⟨hlt, i, _, j, hj, hOeq⟩ := bridge_spec hO
    have hmem : bridgeEnd hO ∈ edgeNodeOrbits σ s(i, j) := by
      change bridgeEnd hO ∈ s(nodeOrbitMk σ i, nodeOrbitMk σ j)
      rw [NodeOrbit.mem_carrier_iff.mp hj]; exact Sym2.mem_mk_right _ _
    rw [edgeNodeOrbits_mem_splitOrbit u (by rw [hEq, hOeq]; exact mem_sym2EdgeOrbit_self σ _),
      Sym2.mem_iff, or_self] at hmem
    rw [hmem, u.2] at hlt; omega
  · exact hnot hB

private lemma sum_compOrbitFinset_eq_excess_add_verts {σ : Equiv.Perm V} {H : SimpleGraph V}
    {m : ℕ} (C : (backboneSimple σ H m).ConnectedComponent) {ℬ : Finset (Set (Sym2 V))}
    (hℬ : ℬ ⊆ compBridges σ H m C) :
    (∑ O ∈ compOrbitFinset σ H m C ℬ, (O.ncard : ℤ)) =
      compExcessWith σ H m C ℬ + (compVertsWith σ H m C ℬ).ncard := by
  have hnc := ncard_biUnion_finset_eq (compOrbitFinset σ H m C ℬ) (fun O ↦ O)
    ((edgeOrbitsOf_pairwiseDisjoint σ H).subset
      (Finset.coe_subset.mpr (compOrbitFinset_subset_edgeOrbitsOf C hℬ)))
  rw [compExcessWith_def, compEdgesWith_def, hnc]; push_cast; ring

/-- **Properties `(P6)` and `(P7)` for `ℰ_double(2t)`**: every bridge in `ℰ_double(2t)` ends in a
plain tree component of `Γ_t`, and distinct bridges in `ℰ_double(2t)` end in distinct components of
`Γ_t`. -/
theorem layerBridgesDouble_plain_and_distinct {σ : Equiv.Perm V} {H : SimpleGraph V}
    (hpf : H.HasPseudoforestDensity) {t : ℕ} :
    (∀ O ∈ layerBridgesDouble σ H (2 * t), ∀ hO : O ∈ layerBridges σ H (2 * t),
      ∃ hv : (bridgeEnd hO).len = t,
        let Cv := (backboneSimple σ H t).connectedComponentMk ⟨bridgeEnd hO, hv⟩
        IsPlainComponent σ H t Cv ∧ IsTreeComponent σ H t Cv) ∧
    (∀ O₁ ∈ layerBridgesDouble σ H (2 * t), ∀ O₂ ∈ layerBridgesDouble σ H (2 * t),
      O₁ ≠ O₂ → ∀ (h₁ : O₁ ∈ layerBridges σ H (2 * t)) (h₂ : O₂ ∈ layerBridges σ H (2 * t))
        (hv₁ : (bridgeEnd h₁).len = t) (hv₂ : (bridgeEnd h₂).len = t),
        (backboneSimple σ H t).connectedComponentMk ⟨bridgeEnd h₁, hv₁⟩ ≠
          (backboneSimple σ H t).connectedComponentMk ⟨bridgeEnd h₂, hv₂⟩) := by
  classical
  have hlen_t : ∀ O ∈ layerBridgesDouble σ H (2 * t), ∀ hO : O ∈ layerBridges σ H (2 * t),
      (bridgeEnd hO).len = t := fun O hOD hO ↦ by
    obtain ⟨hO', _, h2⟩ := layerBridgesDouble_half hpf hOD
    have heq : bridgeEnd hO = bridgeEnd hO' := rfl
    rw [heq]; omega
  have hbr_v : ∀ {O : Set (Sym2 V)} (hO : O ∈ layerBridges σ H (2 * t))
      (hv : (bridgeEnd hO).len = t) (ℬ₁ ℬ₂ : Finset (Set (Sym2 V))) (e : Sym2 V) (_ : e ∈ O)
      (x : V) (_ : x ∈ e),
      x ∈ compVertsWith σ H (2 * t)
            ((backboneSimple σ H (2 * t)).connectedComponentMk (bridgeStart hO)) ℬ₁ ∪
          compVertsWith σ H t
            ((backboneSimple σ H t).connectedComponentMk ⟨bridgeEnd hO, hv⟩) ℬ₂ := by
    intro O hO hv ℬ₁ ℬ₂ e heO x hx
    obtain ⟨_, i, hi, j, hj, hOeq⟩ := bridge_spec hO
    have hm : nodeOrbitMk σ x ∈ edgeNodeOrbits σ e := Sym2.mem_map.mpr ⟨x, hx, rfl⟩
    rw [edgeNodeOrbits_eq_of_mem_sym2EdgeOrbit (hOeq ▸ heO)] at hm
    change nodeOrbitMk σ x ∈ s(nodeOrbitMk σ i, nodeOrbitMk σ j) at hm
    rw [NodeOrbit.mem_carrier_iff.mp hi, NodeOrbit.mem_carrier_iff.mp hj, Sym2.mem_iff] at hm
    rw [Set.mem_union, compVertsWith_def, compVertsWith_def]
    rcases hm with hx' | hx'
    · exact Or.inl (Or.inl (Set.mem_iUnion₂.mpr
        ⟨bridgeStart hO, (Set.Finite.mem_toFinset _).mpr rfl,
          NodeOrbit.mem_carrier_iff.mpr hx'⟩))
    · exact Or.inr (Or.inl (Set.mem_iUnion₂.mpr ⟨⟨bridgeEnd hO, hv⟩,
        (Set.Finite.mem_toFinset _).mpr rfl, NodeOrbit.mem_carrier_iff.mpr hx'⟩))
  have hG_bound : ∀ {O : Set (Sym2 V)} (hOD : O ∈ layerBridgesDouble σ H (2 * t))
      (hO : O ∈ layerBridges σ H (2 * t)) (ℬ : Finset (Set (Sym2 V)))
      (hℬsub : ℬ ⊆ compBridges σ H (2 * t)
        ((backboneSimple σ H (2 * t)).connectedComponentMk (bridgeStart hO)))
      (hnot : O ∉ ℬ),
      (if (compSplits σ H (2 * t)
          ((backboneSimple σ H (2 * t)).connectedComponentMk (bridgeStart hO))).card + ℬ.card ≥ 1
        then -(t : ℤ) else -(2 * (t : ℤ))) ≤
      compExcessWith σ H (2 * t)
        ((backboneSimple σ H (2 * t)).connectedComponentMk (bridgeStart hO)) ℬ := by
    intro O _ hO ℬ hℬsub _
    set C := (backboneSimple σ H (2 * t)).connectedComponentMk (bridgeStart hO)
    have hge := two_mul_compExcessWith_ge C hℬsub
    have hconn := compGiantEdges_card_ge σ H (2 * t) C
    have hB := comp_sum_bridge_excess_ge C hℬsub
    have h1 : -(4 * (t : ℤ)) ≤
        2 * ((2 * t : ℕ) : ℤ) * ((compGiantEdges σ H (2 * t) C).card - (C.supp.ncard : ℤ)) := by
      have : (-1 : ℤ) ≤ (compGiantEdges σ H (2 * t) C).card - (C.supp.ncard : ℤ) := by omega
      push_cast; nlinarith
    split_ifs with hSB1
    · have h2 : (2 * (t : ℤ)) ≤
          ((2 * t : ℕ) : ℤ) * ((compSplits σ H (2 * t) C).card + ℬ.card) := by
        push_cast; nlinarith
      push_cast at hge hB ⊢; nlinarith
    · have h2 : (0 : ℤ) ≤ (2 * (t : ℤ)) * (compSplits σ H (2 * t) C).card := by positivity
      have h3 : (0 : ℤ) ≤ (2 * (t : ℤ)) * ℬ.card := by positivity
      push_cast at hge hB ⊢; nlinarith
  have hCvO_not : ∀ (Cv : (backboneSimple σ H t).ConnectedComponent) {O : Set (Sym2 V)}
      (hO : O ∈ layerBridges σ H (2 * t)),
      O ∉ compOrbitFinset σ H t Cv (compBridges σ H t Cv) := fun Cv O hO hmem ↦ by
    obtain ⟨_, i, hi, j, _, hOeq⟩ := bridge_spec hO
    have he_mem : s(i, j) ∈ O := by rw [hOeq]; exact mem_sym2EdgeOrbit_self σ _
    have hle := (compOrbitFinset_spec Cv (Finset.Subset.refl _) hmem).2.2 s(i, j) he_mem
      (bridgeStart hO).1 (by
        change (bridgeStart hO).1 ∈ s(nodeOrbitMk σ i, nodeOrbitMk σ j)
        rw [NodeOrbit.mem_carrier_iff.mp hi]; exact Sym2.mem_mk_left _ _)
    rw [(bridgeStart hO).2] at hle
    have ht_pos : 0 < t := by obtain ⟨u, _⟩ := Cv.nonempty_supp; exact u.2 ▸ u.1.len_pos
    omega
  have hPart1 : ∀ O ∈ layerBridgesDouble σ H (2 * t), ∀ hO : O ∈ layerBridges σ H (2 * t),
      ∃ hv : (bridgeEnd hO).len = t,
        let Cv := (backboneSimple σ H t).connectedComponentMk ⟨bridgeEnd hO, hv⟩
        IsPlainComponent σ H t Cv ∧ IsTreeComponent σ H t Cv := by
    intro O hOD hO
    have hv : (bridgeEnd hO).len = t := hlen_t O hOD hO
    refine ⟨hv, ?_⟩
    set C := (backboneSimple σ H (2 * t)).connectedComponentMk (bridgeStart hO)
    set Cv := (backboneSimple σ H t).connectedComponentMk ⟨bridgeEnd hO, hv⟩
    set ℬ := (compBridges σ H (2 * t) C).erase O
    have hO_nc : O.ncard = 2 * t := by
      rw [bridge_ncard_eq_lcm hO, hv, Nat.lcm_eq_right ⟨2, by ring⟩]
    set 𝒥 := insert O (compOrbitFinset σ H (2 * t) C ℬ ∪
      compOrbitFinset σ H t Cv (compBridges σ H t Cv))
    have h𝒥sub : 𝒥 ⊆ edgeOrbitsOf σ H :=
      Finset.insert_subset_iff.mpr ⟨(mem_layerBridges_iff.mp hO).1,
        Finset.union_subset (compOrbitFinset_subset_edgeOrbitsOf C (Finset.erase_subset _ _))
          (compOrbitFinset_subset_edgeOrbitsOf Cv (Finset.Subset.refl _))⟩
    have hle := pseudoforest_union_orbits_le_verts hpf 𝒥 h𝒥sub
      (compVertsWith σ H (2 * t) C ℬ ∪ compVertsWith σ H t Cv (compBridges σ H t Cv))
      (fun O' hO' e he x hx ↦ by
        rcases Finset.mem_insert.mp hO' with rfl | hU
        · exact hbr_v hO hv ℬ (compBridges σ H t Cv) e he x hx
        · rcases Finset.mem_union.mp hU with h1 | h2
          · exact Or.inl ((compOrbitFinset_spec C (Finset.erase_subset _ _) h1).1 e he x hx)
          · exact Or.inr ((compOrbitFinset_spec Cv (Finset.Subset.refl _) h2).1 e he x hx))
    have hO_not : O ∉ compOrbitFinset σ H (2 * t) C ℬ ∪
        compOrbitFinset σ H t Cv (compBridges σ H t Cv) := by
      rw [Finset.mem_union]; rintro (h1 | h2)
      · exact bridge_notMem_compOrbitFinset C (Finset.erase_subset _ _) hO
          (Finset.notMem_erase O _) h1
      · exact hCvO_not Cv hO h2
    have hdisj : Disjoint (compOrbitFinset σ H (2 * t) C ℬ)
        (compOrbitFinset σ H t Cv (compBridges σ H t Cv)) :=
      disjoint_compOrbitFinset_of_lt (by have := hv ▸ (bridgeEnd hO).len_pos; omega) C Cv
        (Finset.erase_subset _ _) (Finset.Subset.refl _)
    rw [Finset.sum_insert hO_not, Finset.sum_union hdisj, hO_nc] at hle
    have hs1 := sum_compOrbitFinset_eq_excess_add_verts C (Finset.erase_subset O _)
    have hs2 := sum_compOrbitFinset_eq_excess_add_verts Cv (Finset.Subset.refl _)
    have hVle := Set.ncard_union_le (compVertsWith σ H (2 * t) C ℬ)
      (compVertsWith σ H t Cv (compBridges σ H t Cv))
    have hG1 := hG_bound hOD hO ℬ (Finset.erase_subset _ _) (Finset.notMem_erase O _)
    have hSB1 : (compSplits σ H (2 * t) C).card + ℬ.card ≥ 1 := by
      obtain ⟨hO', hne⟩ := mem_layerBridgesDouble_iff.mp hOD
      have hC_eq :
          (backboneSimple σ H (2 * t)).connectedComponentMk (bridgeStart hO') = C := rfl
      rw [hC_eq] at hne
      have hOin : O ∈ compBridges σ H (2 * t) C := bridge_mem_compBridges_self hO
      rcases hne with hS | hBr
      · have := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS); omega
      · have h2 : 2 ≤ (compBridges σ H (2 * t) C).card := by
          by_contra hlt2
          obtain ⟨O', hO'eq⟩ := Finset.card_eq_one.mp
            (by have := Finset.one_le_card.mpr ⟨O, hOin⟩
                omega : (compBridges σ H (2 * t) C).card = 1)
          exact hBr ((Finset.mem_singleton.mp (hO'eq ▸ hOin)).symm ▸ hO'eq)
        have her : ℬ.card = (compBridges σ H (2 * t) C).card - 1 := Finset.card_erase_of_mem hOin
        omega
    change (if (compSplits σ H (2 * t) C).card + ℬ.card ≥ 1 then -(t : ℤ) else -(2 * (t : ℤ))) ≤
      compExcessWith σ H (2 * t) C ℬ at hG1
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hSB1 h] at hG1
    have hG2 := compExcess_ge_neg Cv; rw [compExcess_def] at hG2
    push_cast at hle
    have hVle_z : (((compVertsWith σ H (2 * t) C ℬ ∪
        compVertsWith σ H t Cv (compBridges σ H t Cv)).ncard : ℤ)) ≤
        (compVertsWith σ H (2 * t) C ℬ).ncard +
          (compVertsWith σ H t Cv (compBridges σ H t Cv)).ncard := by
      exact_mod_cast hVle
    exact (compExcess_eq_neg_iff Cv).mp (by rw [compExcess_def]; linarith)
  refine ⟨hPart1, ?_⟩
  intro O₁ hO₁D O₂ hO₂D hneO h₁ h₂ hv₁ hv₂ hEqC
  set C₁ := (backboneSimple σ H (2 * t)).connectedComponentMk (bridgeStart h₁)
  set C₂ := (backboneSimple σ H (2 * t)).connectedComponentMk (bridgeStart h₂)
  set Cv := (backboneSimple σ H t).connectedComponentMk ⟨bridgeEnd h₁, hv₁⟩
  have ht_pos : 0 < t := hv₁ ▸ (bridgeEnd h₁).len_pos
  have hO₁_nc : O₁.ncard = 2 * t := by
    rw [bridge_ncard_eq_lcm h₁, hv₁, Nat.lcm_eq_right ⟨2, by ring⟩]
  have hO₂_nc : O₂.ncard = 2 * t := by
    rw [bridge_ncard_eq_lcm h₂, hv₂, Nat.lcm_eq_right ⟨2, by ring⟩]
  let s : Finset (backboneSimple σ H (2 * t)).ConnectedComponent := {C₁, C₂}
  let ℬ : (backboneSimple σ H (2 * t)).ConnectedComponent → Finset (Set (Sym2 V)) := fun C ↦
    ((compBridges σ H (2 * t) C).erase O₁).erase O₂
  have hℬsub : ∀ C, ℬ C ⊆ compBridges σ H (2 * t) C := fun C ↦
    (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  let 𝒥s := s.biUnion (fun C ↦ compOrbitFinset σ H (2 * t) C (ℬ C))
  let 𝒥₀ := 𝒥s ∪ compOrbitFinset σ H t Cv (compBridges σ H t Cv)
  let Vs : Set V := ⋃ C ∈ s, compVertsWith σ H (2 * t) C (ℬ C)
  have hle := pseudoforest_union_orbits_le_verts hpf (insert O₁ (insert O₂ 𝒥₀))
    (Finset.insert_subset_iff.mpr ⟨(mem_layerBridges_iff.mp h₁).1,
      Finset.insert_subset_iff.mpr ⟨(mem_layerBridges_iff.mp h₂).1,
        Finset.union_subset (Finset.biUnion_subset.mpr fun C _ ↦
            compOrbitFinset_subset_edgeOrbitsOf C (hℬsub C))
          (compOrbitFinset_subset_edgeOrbitsOf Cv (Finset.Subset.refl _))⟩⟩)
    (Vs ∪ compVertsWith σ H t Cv (compBridges σ H t Cv))
    (fun O' hO' e he x hx ↦ by
      rcases Finset.mem_insert.mp hO' with rfl | hO'
      · rcases hbr_v h₁ hv₁ (ℬ C₁) (compBridges σ H t Cv) e he x hx with hx1 | hxv
        · exact Or.inl (Set.mem_iUnion₂.mpr ⟨C₁, Finset.mem_insert_self _ _, hx1⟩)
        · exact Or.inr hxv
      · rcases Finset.mem_insert.mp hO' with rfl | hO'
        · have h := hbr_v h₂ hv₂ (ℬ C₂) (compBridges σ H t Cv) e he x hx
          rw [← hEqC] at h
          rcases h with hx2 | hxv
          · exact Or.inl (Set.mem_iUnion₂.mpr
              ⟨C₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hx2⟩)
          · exact Or.inr hxv
        · rcases Finset.mem_union.mp hO' with hs | hv
          · obtain ⟨C, hCs, hOC⟩ := Finset.mem_biUnion.mp hs
            exact Or.inl (Set.mem_iUnion₂.mpr
              ⟨C, hCs, (compOrbitFinset_spec C (hℬsub C) hOC).1 e he x hx⟩)
          · exact Or.inr ((compOrbitFinset_spec Cv (Finset.Subset.refl _) hv).1 e he x hx))
  have hnot₁ : O₁ ∉ insert O₂ 𝒥₀ := by
    rw [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion]
    rintro (rfl | ⟨C, _, hOC⟩ | hCv)
    · exact hneO rfl
    · exact bridge_notMem_compOrbitFinset C (hℬsub C) h₁
        (fun h ↦ Finset.notMem_erase O₁ _ (Finset.mem_of_mem_erase h)) hOC
    · exact hCvO_not Cv h₁ hCv
  have hnot₂ : O₂ ∉ 𝒥₀ := by
    rw [Finset.mem_union, Finset.mem_biUnion]; rintro (⟨C, _, hOC⟩ | hCv)
    · exact bridge_notMem_compOrbitFinset C (hℬsub C) h₂ (Finset.notMem_erase O₂ _) hOC
    · exact hCvO_not Cv h₂ hCv
  have hpw_s : (s : Set _).PairwiseDisjoint (fun C ↦ compOrbitFinset σ H (2 * t) C (ℬ C)) :=
    fun C_a _ C_b _ hne ↦ disjoint_compOrbitFinset_of_ne_comp hne (hℬsub C_a) (hℬsub C_b)
  have hdisj_sv : Disjoint 𝒥s (compOrbitFinset σ H t Cv (compBridges σ H t Cv)) :=
    Finset.disjoint_left.mpr fun O h1 h2 ↦ by
      obtain ⟨C, _, hOC⟩ := Finset.mem_biUnion.mp h1
      exact Finset.disjoint_left.mp
        (disjoint_compOrbitFinset_of_lt (by omega : t < 2 * t) C Cv (hℬsub C)
          (Finset.Subset.refl _)) hOC h2
  rw [Finset.sum_insert hnot₁, Finset.sum_insert hnot₂, Finset.sum_union hdisj_sv,
    Finset.sum_biUnion hpw_s, hO₁_nc, hO₂_nc] at hle
  have hsum_s : ∑ C ∈ s, ∑ O' ∈ compOrbitFinset σ H (2 * t) C (ℬ C), (O'.ncard : ℤ) =
      ∑ C ∈ s,
        (compExcessWith σ H (2 * t) C (ℬ C) + (compVertsWith σ H (2 * t) C (ℬ C)).ncard) :=
    Finset.sum_congr rfl fun C _ ↦ sum_compOrbitFinset_eq_excess_add_verts C (hℬsub C)
  have hsv := sum_compOrbitFinset_eq_excess_add_verts Cv (Finset.Subset.refl _)
  have hVle1 := Set.ncard_union_le Vs (compVertsWith σ H t Cv (compBridges σ H t Cv))
  have hVle_s : (Vs.ncard : ℤ) ≤ ∑ C ∈ s, ((compVertsWith σ H (2 * t) C (ℬ C)).ncard : ℤ) := by
    have hleN := ncard_biUnion_finset_le s (fun C ↦ compVertsWith σ H (2 * t) C (ℬ C))
    simpa [Vs, Nat.cast_sum] using Int.ofNat_le.mpr hleN
  have hs_ex : -(2 * (t : ℤ)) ≤ ∑ C ∈ s, compExcessWith σ H (2 * t) C (ℬ C) := by
    by_cases hCeq : C₁ = C₂
    · have hs_eq : s = {C₁} := by simp [s, hCeq]
      rw [hs_eq, Finset.sum_singleton]
      have hg := hG_bound hO₁D h₁ (ℬ C₁) (hℬsub C₁)
        (fun h ↦ Finset.notMem_erase O₁ _ (Finset.mem_of_mem_erase h))
      split_ifs at hg <;> linarith
    · have h1 := hG_bound hO₁D h₁ (ℬ C₁) (hℬsub C₁)
        (fun h ↦ Finset.notMem_erase O₁ _ (Finset.mem_of_mem_erase h))
      have h2 := hG_bound hO₂D h₂ (ℬ C₂) (hℬsub C₂) (Finset.notMem_erase O₂ _)
      have hO₂_not1 : O₂ ∉ compBridges σ H (2 * t) C₁ := fun h ↦ by
        obtain ⟨_, hst⟩ := mem_compBridges_iff.mp h; exact hCeq (hst.symm.trans rfl)
      have hO₁_not2 : O₁ ∉ compBridges σ H (2 * t) C₂ := fun h ↦ by
        obtain ⟨_, hst⟩ := mem_compBridges_iff.mp h; exact hCeq (rfl.trans hst)
      have hB1 : ℬ C₁ = (compBridges σ H (2 * t) C₁).erase O₁ := by
        dsimp only [ℬ]
        rw [Finset.erase_eq_self.mpr fun h ↦ hO₂_not1 (Finset.erase_subset _ _ h)]
      have hB2 : ℬ C₂ = (compBridges σ H (2 * t) C₂).erase O₂ := by
        dsimp only [ℬ]
        rw [Finset.erase_right_comm,
          Finset.erase_eq_self.mpr fun h ↦ hO₁_not2 (Finset.erase_subset _ _ h)]
      have hSB1 : (compSplits σ H (2 * t) C₁).card + (ℬ C₁).card ≥ 1 := by
        obtain ⟨hO', hne⟩ := mem_layerBridgesDouble_iff.mp hO₁D
        have hC_eq :
            (backboneSimple σ H (2 * t)).connectedComponentMk (bridgeStart hO') = C₁ := rfl
        rw [hC_eq] at hne
        have hOin : O₁ ∈ compBridges σ H (2 * t) C₁ := bridge_mem_compBridges_self h₁
        rcases hne with hS | hBr
        · have := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS); omega
        · have h2c : 2 ≤ (compBridges σ H (2 * t) C₁).card := by
            by_contra hlt2
            obtain ⟨O', hO'eq⟩ := Finset.card_eq_one.mp
              (by have := Finset.one_le_card.mpr ⟨O₁, hOin⟩
                  omega : (compBridges σ H (2 * t) C₁).card = 1)
            exact hBr ((Finset.mem_singleton.mp (hO'eq ▸ hOin)).symm ▸ hO'eq)
          rw [hB1, Finset.card_erase_of_mem hOin]; omega
      have hSB2 : (compSplits σ H (2 * t) C₂).card + (ℬ C₂).card ≥ 1 := by
        obtain ⟨hO', hne⟩ := mem_layerBridgesDouble_iff.mp hO₂D
        have hC_eq :
            (backboneSimple σ H (2 * t)).connectedComponentMk (bridgeStart hO') = C₂ := rfl
        rw [hC_eq] at hne
        have hOin : O₂ ∈ compBridges σ H (2 * t) C₂ := bridge_mem_compBridges_self h₂
        rcases hne with hS | hBr
        · have := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS); omega
        · have h2c : 2 ≤ (compBridges σ H (2 * t) C₂).card := by
            by_contra hlt2
            obtain ⟨O', hO'eq⟩ := Finset.card_eq_one.mp
              (by have := Finset.one_le_card.mpr ⟨O₂, hOin⟩
                  omega : (compBridges σ H (2 * t) C₂).card = 1)
            exact hBr ((Finset.mem_singleton.mp (hO'eq ▸ hOin)).symm ▸ hO'eq)
          rw [hB2, Finset.card_erase_of_mem hOin]; omega
      change (if (compSplits σ H (2 * t) C₁).card + (ℬ C₁).card ≥ 1
          then -(t : ℤ) else -(2 * (t : ℤ))) ≤
        compExcessWith σ H (2 * t) C₁ (ℬ C₁) at h1
      change (if (compSplits σ H (2 * t) C₂).card + (ℬ C₂).card ≥ 1
          then -(t : ℤ) else -(2 * (t : ℤ))) ≤
        compExcessWith σ H (2 * t) C₂ (ℬ C₂) at h2
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hSB1 h] at h1
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hSB2 h] at h2
      rw [Finset.sum_insert (Finset.notMem_singleton.mpr hCeq), Finset.sum_singleton]
      linarith
  have hGv := compExcess_ge_neg Cv; rw [compExcess_def] at hGv
  rw [Finset.sum_add_distrib] at hsum_s
  push_cast at hle; rw [hsum_s, hsv] at hle; linarith [Int.ofNat_le.mpr hVle1]

/-! ### Layerwise Orbit Partition of `edgeOrbitsOf σ H` -/

/-- Orbits assigned to layer `t` in the decomposition of `H`: giant edges in `Γ_t`, splits in
`Γ_t`, single forward bridges in `ℰ_single(t)`, and backward double bridges in `ℰ_double(2t)` (when
`2t ≤ k`). -/
noncomputable def layerAssignedOrbits (σ : Equiv.Perm V) (H : SimpleGraph V) (k t : ℕ) :
    Finset (Set (Sym2 V)) := by
  classical
  exact layerGiantEdges σ H t ∪ (layerSplits σ H t).image (splitOrbit σ) ∪
    layerBridgesSingle σ H t ∪ (if 2 * t ≤ k then layerBridgesDouble σ H (2 * t) else ∅)

@[simp]
theorem mem_layerAssignedOrbits_iff {σ : Equiv.Perm V} {H : SimpleGraph V} {k t : ℕ}
    {O : Set (Sym2 V)} :
    O ∈ layerAssignedOrbits σ H k t ↔
      O ∈ layerGiantEdges σ H t ∨
        (∃ u ∈ layerSplits σ H t, splitOrbit σ u = O) ∨
        O ∈ layerBridgesSingle σ H t ∨
        (2 * t ≤ k ∧ O ∈ layerBridgesDouble σ H (2 * t)) := by
  classical
  simp only [layerAssignedOrbits, Finset.mem_union, Finset.mem_image]
  split_ifs with h2t
  · simp [h2t, or_assoc]
  · simp [h2t, or_assoc]

/-- Definitional unfolding of `layerAssignedOrbits`. -/
theorem layerAssignedOrbits_def (σ : Equiv.Perm V) (H : SimpleGraph V) (k t : ℕ)
    [DecidableEq (Set (Sym2 V))] :
    layerAssignedOrbits σ H k t =
      layerGiantEdges σ H t ∪ (layerSplits σ H t).image (splitOrbit σ) ∪
        layerBridgesSingle σ H t ∪
        (if 2 * t ≤ k then layerBridgesDouble σ H (2 * t) else ∅) := by
  ext O
  simp only [mem_layerAssignedOrbits_iff, Finset.mem_union, Finset.mem_image]
  split_ifs with h2t <;> simp [h2t, or_assoc]

/-- For every orbit pseudoforest `H ∈ orbitPseudoforests σ k`, `edgeOrbitsOf σ H` is the disjoint
union of `layerAssignedOrbits σ H k t` over `t ∈ Finset.Icc 1 k`. -/
theorem edgeOrbitsOf_eq_biUnion_layerAssignedOrbits {σ : Equiv.Perm V} {k : ℕ}
    {H : SimpleGraph V} (hH : IsOrbitGraph σ k H) (hpf : H.HasPseudoforestDensity) :
    edgeOrbitsOf σ H = (Finset.Icc 1 k).biUnion (layerAssignedOrbits σ H k) := by
  classical
  ext O
  rw [Finset.mem_biUnion]
  constructor
  · intro hOof
    obtain ⟨a, b, hab, hOeq, hOsub⟩ := mem_edgeOrbitsOf_iff.mp hOof
    have hab_mem : s(a, b) ∈ H.edgeSet := hOsub (hOeq ▸ mem_sym2EdgeOrbit_self σ _)
    obtain ⟨i, j, hij, hOeq', hi_le, hj_le, _⟩ :=
      mem_shortEdgeOrbits_iff.mp (hH _ hab_mem).2
    have hO_ij : O = sym2EdgeOrbit σ s(i, j) := by
      have hab_ij : s(a, b) ∈ sym2EdgeOrbit σ s(i, j) :=
        hOeq' ▸ hOeq ▸ mem_sym2EdgeOrbit_self σ s(a, b)
      exact hOeq.trans (sym2EdgeOrbit_eq_of_mem hab_ij)
    set ui := nodeOrbitMk σ i
    set uj := nodeOrbitMk σ j
    have hui_pos : 1 ≤ ui.len := ui.len_pos
    have huj_pos : 1 ≤ uj.len := uj.len_pos
    have hui_le : ui.len ≤ k := hi_le
    have huj_le : uj.len ≤ k := hj_le
    by_cases huv : ui = uj
    · have hsame : σ.SameCycle i j := nodeOrbitMk_eq_iff.mp huv
      set t := ui.len
      refine ⟨t, Finset.mem_Icc.mpr ⟨hui_pos, hui_le⟩, ?_⟩
      simp only [layerAssignedOrbits, Finset.mem_union, Finset.mem_image]
      by_cases hsp : Even (nodeOrbit σ i).ncard ∧ (σ ^ ((nodeOrbit σ i).ncard / 2)) i = j
      · left; left; right
        let u : nodeOrbitLayer σ t := ⟨ui, rfl⟩
        have hsp_eq : O = splitOrbit σ u := by
          rw [hO_ij]
          exact eq_splitOrbit_of_mem_carrier u (NodeOrbit.mem_carrier_iff.mpr rfl) hsp.2
        exact ⟨u, mem_layerSplits_iff.mpr ⟨hsp.1, hsp_eq ▸ hOsub⟩, hsp_eq.symm⟩
      · left; left; left
        refine mem_layerGiantEdges_iff.mpr ⟨hOof, fun e he w hw ↦ ?_, ?_⟩
        · rw [hO_ij] at he
          rw [edgeNodeOrbits_eq_of_mem_sym2EdgeOrbit he] at hw
          change w ∈ s(ui, uj) at hw
          rw [← huv, Sym2.mem_iff, or_self] at hw; rw [hw]
        · rw [hO_ij, ncard_sym2EdgeOrbit_of_sameCycle_cycle σ hsame hij hsp]; rfl
    · by_cases hlen_eq : ui.len = uj.len
      · set t := ui.len
        refine ⟨t, Finset.mem_Icc.mpr ⟨hui_pos, hui_le⟩, ?_⟩
        simp only [layerAssignedOrbits, Finset.mem_union]
        left; left; left
        have hns : ¬ σ.SameCycle i j := fun hs ↦ huv (nodeOrbitMk_eq_iff.mpr hs)
        refine mem_layerGiantEdges_iff.mpr ⟨hOof, fun e he w hw ↦ ?_, ?_⟩
        · rw [hO_ij] at he
          rw [edgeNodeOrbits_eq_of_mem_sym2EdgeOrbit he] at hw
          change w ∈ s(ui, uj) at hw
          rw [Sym2.mem_iff] at hw
          rcases hw with rfl | rfl <;> [rfl; exact hlen_eq.symm]
        · rw [hO_ij, ncard_sym2EdgeOrbit_of_not_sameCycle σ hns]
          change Nat.lcm ui.len uj.len = t
          rw [← hlen_eq, Nat.lcm_self]
      · have hbridge : ∃ m ∈ Finset.Icc 1 k, O ∈ layerBridges σ H m := by
          rcases lt_or_gt_of_ne hlen_eq with hlt | hgt
          · refine ⟨uj.len, Finset.mem_Icc.mpr ⟨huj_pos, huj_le⟩,
              mem_layerBridges_iff.mpr ⟨hOof, ⟨uj, rfl⟩, ui, hlt, j,
                NodeOrbit.mem_carrier_iff.mpr rfl, i, NodeOrbit.mem_carrier_iff.mpr rfl, ?_⟩⟩
            rw [Sym2.eq_swap]; exact hO_ij
          · exact ⟨ui.len, Finset.mem_Icc.mpr ⟨hui_pos, hui_le⟩,
              mem_layerBridges_iff.mpr ⟨hOof, ⟨ui, rfl⟩, uj, hgt, i,
                NodeOrbit.mem_carrier_iff.mpr rfl, j, NodeOrbit.mem_carrier_iff.mpr rfl, hO_ij⟩⟩
        obtain ⟨m, hmIcc, hOB⟩ := hbridge
        rw [layerBridges_eq_single_union_double, Finset.mem_union] at hOB
        rcases hOB with hS | hD
        · refine ⟨m, hmIcc, ?_⟩
          simp only [layerAssignedOrbits, Finset.mem_union]
          exact Or.inl (Or.inr hS)
        · obtain ⟨hOB', _, h2m⟩ := layerBridgesDouble_half hpf hD
          set t := (bridgeEnd hOB').len
          have ht_pos : 1 ≤ t := (bridgeEnd hOB').len_pos
          have hm_le : m ≤ k := (Finset.mem_Icc.mp hmIcc).2
          refine ⟨t, Finset.mem_Icc.mpr ⟨ht_pos, by omega⟩, ?_⟩
          simp only [layerAssignedOrbits, Finset.mem_union]
          right
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 2 * t ≤ k) h,
            show 2 * t = m from h2m]
          exact hD
  · rintro ⟨t, _, hOt⟩
    simp only [layerAssignedOrbits, Finset.mem_union, Finset.mem_image] at hOt
    rcases hOt with ((hG | ⟨u, hu, rfl⟩) | hS) | hD
    · exact (mem_layerGiantEdges_iff.mp hG).1
    · exact splitOrbit_mem_edgeOrbitsOf hu
    · obtain ⟨hOB, _⟩ := mem_layerBridgesSingle_iff.mp hS
      exact (mem_layerBridges_iff.mp hOB).1
    · split_ifs at hD with h2t
      · obtain ⟨hOB, _⟩ := mem_layerBridgesDouble_iff.mp hD
        exact (mem_layerBridges_iff.mp hOB).1
      · simp at hD

private lemma pairwiseDisjoint_layerAssignedOrbits {σ : Equiv.Perm V} {k : ℕ}
    {H : SimpleGraph V} (hpf : H.HasPseudoforestDensity) :
    (Finset.Icc 1 k : Set ℕ).PairwiseDisjoint (layerAssignedOrbits σ H k) := by
  classical
  have htag : ∀ {t : ℕ} {O : Set (Sym2 V)}, O ∈ layerAssignedOrbits σ H k t →
      (O ∈ layerGiantEdges σ H t ∧ ∀ e ∈ O, ∀ w ∈ edgeNodeOrbits σ e, w.len = t) ∨
      ((∃ u ∈ layerSplits σ H t, O = splitOrbit σ u) ∧
        ∀ e ∈ O, ∀ w ∈ edgeNodeOrbits σ e, w.len = t) ∨
      (O ∈ layerBridgesSingle σ H t ∧
        ∃ hO : O ∈ layerBridges σ H t,
          ∀ e ∈ O, edgeNodeOrbits σ e = s((bridgeStart hO).1, bridgeEnd hO)) ∨
      (2 * t ≤ k ∧ O ∈ layerBridgesDouble σ H (2 * t) ∧
        ∃ hO : O ∈ layerBridges σ H (2 * t), (bridgeEnd hO).len = t ∧
          ∀ e ∈ O, edgeNodeOrbits σ e = s((bridgeStart hO).1, bridgeEnd hO)) := by
    intro t O hO
    simp only [layerAssignedOrbits, Finset.mem_union, Finset.mem_image] at hO
    rcases hO with ((hG | ⟨u, hu, rfl⟩) | hS) | hD
    · exact Or.inl ⟨hG, (mem_layerGiantEdges_iff.mp hG).2.1⟩
    · refine Or.inr (Or.inl ⟨⟨u, hu, rfl⟩, fun e he w hw ↦ ?_⟩)
      rw [edgeNodeOrbits_mem_splitOrbit u he, Sym2.mem_iff, or_self] at hw
      rw [hw, u.2]
    · obtain ⟨hOB, _⟩ := mem_layerBridgesSingle_iff.mp hS
      obtain ⟨_, i, hi, j, hj, hEq⟩ := bridge_spec hOB
      refine Or.inr (Or.inr (Or.inl ⟨hS, hOB, fun e he ↦ ?_⟩))
      rw [edgeNodeOrbits_eq_of_mem_sym2EdgeOrbit (hEq ▸ he)]
      change s(nodeOrbitMk σ i, nodeOrbitMk σ j) = _
      rw [NodeOrbit.mem_carrier_iff.mp hi, NodeOrbit.mem_carrier_iff.mp hj]
    · split_ifs at hD with h2t
      · obtain ⟨hOB, _, h2len⟩ := layerBridgesDouble_half hpf hD
        obtain ⟨_, i, hi, j, hj, hEq⟩ := bridge_spec hOB
        refine Or.inr (Or.inr (Or.inr ⟨h2t, hD, hOB, by omega, fun e he ↦ ?_⟩))
        rw [edgeNodeOrbits_eq_of_mem_sym2EdgeOrbit (hEq ▸ he)]
        change s(nodeOrbitMk σ i, nodeOrbitMk σ j) = _
        rw [NodeOrbit.mem_carrier_iff.mp hi, NodeOrbit.mem_carrier_iff.mp hj]
      · simp at hD
  intro t₁ ht₁ t₂ ht₂ hne
  have ht₁_pos : 1 ≤ t₁ := (Finset.mem_Icc.mp (Finset.mem_coe.mp ht₁)).1
  have ht₂_pos : 1 ≤ t₂ := (Finset.mem_Icc.mp (Finset.mem_coe.mp ht₂)).1
  refine Finset.disjoint_left.mpr fun O h₁ h₂ ↦ hne ?_
  have hOof : O ∈ edgeOrbitsOf σ H := by
    simp only [layerAssignedOrbits, Finset.mem_union, Finset.mem_image] at h₁
    rcases h₁ with ((hG | ⟨_, hu, rfl⟩) | hS) | hD
    · exact (mem_layerGiantEdges_iff.mp hG).1
    · exact splitOrbit_mem_edgeOrbitsOf hu
    · exact (mem_layerBridges_iff.mp (mem_layerBridgesSingle_iff.mp hS).1).1
    · split_ifs at hD
      · exact (mem_layerBridges_iff.mp (mem_layerBridgesDouble_iff.mp hD).1).1
      · simp at hD
  obtain ⟨a, b, _, hOab, _⟩ := mem_edgeOrbitsOf_iff.mp hOof
  have he₀ : s(a, b) ∈ O := hOab ▸ mem_sym2EdgeOrbit_self σ _
  -- Helper: max and min node-orbit lengths on `edgeNodeOrbits σ (s(a, b))`
  have hpair_lens : ∀ {t : ℕ}, O ∈ layerAssignedOrbits σ H k t →
      ((∀ w ∈ edgeNodeOrbits σ s(a, b), w.len = t)) ∨
      (∃ u v : NodeOrbit σ, edgeNodeOrbits σ s(a, b) = s(u, v) ∧ u.len = t ∧ v.len < t ∧
        O ∈ layerBridgesSingle σ H t) ∨
      (∃ u v : NodeOrbit σ, edgeNodeOrbits σ s(a, b) = s(u, v) ∧ u.len = 2 * t ∧ v.len = t ∧
        O ∈ layerBridgesDouble σ H (2 * t)) := by
    intro t hOt
    rcases htag hOt with ⟨_, hlen⟩ | ⟨_, hlen⟩ | ⟨hS, hOB, hno⟩ | ⟨_, hD, hOB, hv, hno⟩
    · exact Or.inl (hlen _ he₀)
    · exact Or.inl (hlen _ he₀)
    · exact Or.inr (Or.inl ⟨(bridgeStart hOB).1, bridgeEnd hOB, hno _ he₀,
        (bridgeStart hOB).2, (bridge_spec hOB).1, hS⟩)
    · exact Or.inr (Or.inr ⟨(bridgeStart hOB).1, bridgeEnd hOB, hno _ he₀,
        (bridgeStart hOB).2, hv, hD⟩)
  rcases hpair_lens h₁ with hall₁ | ⟨u₁, v₁, hp₁, hu₁, hv₁, hS₁⟩ | ⟨u₁, v₁, hp₁, hu₁, hv₁, hD₁⟩ <;>
    rcases hpair_lens h₂ with hall₂ | ⟨u₂, v₂, hp₂, hu₂, hv₂, hS₂⟩ | ⟨u₂, v₂, hp₂, hu₂, hv₂, hD₂⟩
  · have hmem : nodeOrbitMk σ a ∈ edgeNodeOrbits σ s(a, b) := Sym2.mem_mk_left _ _
    exact (hall₁ _ hmem).symm.trans (hall₂ _ hmem)
  · have := hall₁ v₂ (hp₂ ▸ Sym2.mem_mk_right u₂ v₂)
    have := hall₁ u₂ (hp₂ ▸ Sym2.mem_mk_left u₂ v₂); omega
  · have := hall₁ v₂ (hp₂ ▸ Sym2.mem_mk_right u₂ v₂)
    have := hall₁ u₂ (hp₂ ▸ Sym2.mem_mk_left u₂ v₂); omega
  · have := hall₂ v₁ (hp₁ ▸ Sym2.mem_mk_right u₁ v₁)
    have := hall₂ u₁ (hp₁ ▸ Sym2.mem_mk_left u₁ v₁); omega
  · have hsym := Sym2.eq_iff.mp (hp₁.symm.trans hp₂)
    rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · have hsym := Sym2.eq_iff.mp (hp₁.symm.trans hp₂)
    have hteq : t₁ = 2 * t₂ := by rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    subst hteq
    exact absurd hD₂ (Finset.disjoint_left.mp
      (disjoint_layerBridgesSingle_double σ H (2 * t₂)) hS₁)
  · have := hall₂ v₁ (hp₁ ▸ Sym2.mem_mk_right u₁ v₁)
    have := hall₂ u₁ (hp₁ ▸ Sym2.mem_mk_left u₁ v₁); omega
  · have hsym := Sym2.eq_iff.mp (hp₁.symm.trans hp₂)
    have ht₂eq : t₂ = 2 * t₁ := by rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    subst ht₂eq
    exact absurd hD₁ (Finset.disjoint_left.mp
      (disjoint_layerBridgesSingle_double σ H (2 * t₁)) hS₂)
  · have hsym := Sym2.eq_iff.mp (hp₁.symm.trans hp₂)
    rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private lemma two_mul_sum_layerAssignedOrbits {σ : Equiv.Perm V} {k t : ℕ}
    {H : SimpleGraph V} (hpf : H.HasPseudoforestDensity) :
    ∑ O ∈ layerAssignedOrbits σ H k t, 2 * O.ncard =
      2 * t * (layerGiantEdges σ H t).card + t * (layerSplits σ H t).card +
        2 * t * (layerBridgesSingle σ H t).card +
        4 * t * (if 2 * t ≤ k then (layerBridgesDouble σ H (2 * t)).card else 0) := by
  classical
  set A := layerGiantEdges σ H t
  set B := (layerSplits σ H t).image (splitOrbit σ)
  set C := layerBridgesSingle σ H t
  set D : Finset (Set (Sym2 V)) := if 2 * t ≤ k then layerBridgesDouble σ H (2 * t) else ∅
  have hdAB : Disjoint A B := Finset.disjoint_left.mpr fun O hA hB ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hB
    have h1 := (mem_layerGiantEdges_iff.mp hA).2.2
    have hE := (mem_layerSplits_iff.mp hu).1
    have h2 := ncard_splitOrbit σ u hE
    have ht_pos : 0 < t := u.2 ▸ u.1.len_pos
    obtain ⟨r, _⟩ := hE; omega
  have hdABC : Disjoint (A ∪ B) C := Finset.disjoint_left.mpr fun O hAB hC ↦ by
    obtain ⟨hOB, _⟩ := mem_layerBridgesSingle_iff.mp hC
    obtain ⟨hlt, i, _, j, hj, rfl⟩ := bridge_spec hOB
    have hmem : bridgeEnd hOB ∈ edgeNodeOrbits σ s(i, j) := by
      change bridgeEnd hOB ∈ s(nodeOrbitMk σ i, nodeOrbitMk σ j)
      rw [NodeOrbit.mem_carrier_iff.mp hj]; exact Sym2.mem_mk_right _ _
    rcases Finset.mem_union.mp hAB with hA | hB
    · have := (mem_layerGiantEdges_iff.mp hA).2.1 _ (mem_sym2EdgeOrbit_self σ _) _ hmem; omega
    · obtain ⟨u, _, hEq⟩ := Finset.mem_image.mp hB
      rw [edgeNodeOrbits_mem_splitOrbit u (hEq ▸ mem_sym2EdgeOrbit_self σ _),
        Sym2.mem_iff, or_self] at hmem
      rw [hmem, u.2] at hlt; omega
  have hdABCD : Disjoint (A ∪ B ∪ C) D := Finset.disjoint_left.mpr fun O hABC hD ↦ by
    dsimp only [D] at hD
    split_ifs at hD with h2t; swap; · simp at hD
    obtain ⟨hOB, _, h2len⟩ := layerBridgesDouble_half hpf hD
    obtain ⟨_, i, hi, j, _, rfl⟩ := bridge_spec hOB
    have ht_pos : 0 < t := by have := (bridgeEnd hOB).len_pos; omega
    have hmem : (bridgeStart hOB).1 ∈ edgeNodeOrbits σ s(i, j) := by
      change (bridgeStart hOB).1 ∈ s(nodeOrbitMk σ i, nodeOrbitMk σ j)
      rw [NodeOrbit.mem_carrier_iff.mp hi]; exact Sym2.mem_mk_left _ _
    rcases Finset.mem_union.mp hABC with hAB | hC
    · rcases Finset.mem_union.mp hAB with hA | hB
      · have := (mem_layerGiantEdges_iff.mp hA).2.1 _ (mem_sym2EdgeOrbit_self σ _) _ hmem
        rw [(bridgeStart hOB).2] at this; omega
      · obtain ⟨u, _, hEq⟩ := Finset.mem_image.mp hB
        rw [edgeNodeOrbits_mem_splitOrbit u (hEq ▸ mem_sym2EdgeOrbit_self σ _),
          Sym2.mem_iff, or_self] at hmem
        have := congrArg NodeOrbit.len hmem
        rw [(bridgeStart hOB).2, u.2] at this; omega
    · obtain ⟨hOBC, _⟩ := mem_layerBridgesSingle_iff.mp hC
      obtain ⟨hltC, i', hi', j', hj', hEqC⟩ := bridge_spec hOBC
      have hno := edgeNodeOrbits_eq_of_mem_sym2EdgeOrbit (hEqC ▸ mem_sym2EdgeOrbit_self σ s(i, j))
      change s(nodeOrbitMk σ i, nodeOrbitMk σ j) = s(nodeOrbitMk σ i', nodeOrbitMk σ j') at hno
      rw [NodeOrbit.mem_carrier_iff.mp hi', NodeOrbit.mem_carrier_iff.mp hj'] at hno
      change (bridgeStart hOB).1 ∈ s(nodeOrbitMk σ i, nodeOrbitMk σ j) at hmem
      rw [hno, Sym2.mem_iff] at hmem
      rcases hmem with h1 | h1
      · have := congrArg NodeOrbit.len h1
        rw [(bridgeStart hOB).2, (bridgeStart hOBC).2] at this; omega
      · have := congrArg NodeOrbit.len h1
        rw [(bridgeStart hOB).2] at this; omega
  change ∑ O ∈ A ∪ B ∪ C ∪ D, 2 * O.ncard = _
  rw [Finset.sum_union hdABCD, Finset.sum_union hdABC, Finset.sum_union hdAB]
  have hsumA : ∑ O ∈ A, 2 * O.ncard = 2 * t * A.card := by
    rw [Finset.sum_congr rfl fun O hO ↦ by rw [(mem_layerGiantEdges_iff.mp hO).2.2],
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hsumB : ∑ O ∈ B, 2 * O.ncard = t * (layerSplits σ H t).card := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ splitOrbit_inj h)]
    calc ∑ u ∈ layerSplits σ H t, 2 * (splitOrbit σ u).ncard =
          ∑ _ ∈ layerSplits σ H t, t := Finset.sum_congr rfl fun u hu ↦ by
            have hE := (mem_layerSplits_iff.mp hu).1
            rw [ncard_splitOrbit σ u hE]; obtain ⟨r, _⟩ := hE; omega
      _ = t * (layerSplits σ H t).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsumC : ∑ O ∈ C, 2 * O.ncard = 2 * t * C.card := by
    have hterm : ∀ O ∈ C, 2 * O.ncard = 2 * t := fun O hO ↦ by
      obtain ⟨hOB, _⟩ := mem_layerBridgesSingle_iff.mp hO
      have hdvd := (pseudoforest_backbone_props hpf t).2 O hOB hOB
      rw [bridge_ncard_eq_lcm hOB, Nat.lcm_eq_right hdvd]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsumD : ∑ O ∈ D, 2 * O.ncard =
      4 * t * (if 2 * t ≤ k then (layerBridgesDouble σ H (2 * t)).card else 0) := by
    dsimp only [D]
    split_ifs with h2t
    · have hterm : ∀ O ∈ layerBridgesDouble σ H (2 * t), 2 * O.ncard = 4 * t := fun O hO ↦ by
        obtain ⟨hOB, _, h2len⟩ := layerBridgesDouble_half hpf hO
        have hdvd : (bridgeEnd hOB).len ∣ 2 * t := ⟨2, by omega⟩
        rw [bridge_ncard_eq_lcm hOB, Nat.lcm_eq_right hdvd]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    · simp
  rw [hsumA, hsumB, hsumC, hsumD]

/-- Exact twice-edge-count formula for an orbit forest `H ∈ orbitForests σ k`. -/
theorem two_mul_ncard_edgeSet_forest {σ : Equiv.Perm V} {k : ℕ} {H : SimpleGraph V}
    (hH : IsOrbitGraph σ k H) (hF : H.IsAcyclic) :
    2 * H.edgeSet.ncard = ∑ t ∈ Finset.Icc 1 k,
      (2 * t * (layerGiantEdges σ H t).card + t * (layerSplits σ H t).card +
        2 * t * (layerBridges σ H t).card) := by
  classical
  rw [ncard_edgeSet_eq_sum_edgeOrbitsOf hH, Finset.mul_sum,
    edgeOrbitsOf_eq_biUnion_layerAssignedOrbits hH hF.hasPseudoforestDensity,
    Finset.sum_biUnion (pairwiseDisjoint_layerAssignedOrbits hF.hasPseudoforestDensity)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [two_mul_sum_layerAssignedOrbits hF.hasPseudoforestDensity,
    layerBridgesDouble_eq_empty_of_isAcyclic hF (2 * t),
    layerBridges_eq_single_union_double σ H t, layerBridgesDouble_eq_empty_of_isAcyclic hF t]
  simp

/-- Exact twice-edge-count formula for an orbit pseudoforest `H ∈ orbitPseudoforests σ k`. -/
theorem two_mul_ncard_edgeSet_pseudoforest {σ : Equiv.Perm V} {k : ℕ} {H : SimpleGraph V}
    (hH : IsOrbitGraph σ k H) (hpf : H.HasPseudoforestDensity) :
    2 * H.edgeSet.ncard = ∑ t ∈ Finset.Icc 1 k,
      (2 * t * (layerGiantEdges σ H t).card + t * (layerSplits σ H t).card +
        2 * t * (layerBridgesSingle σ H t).card +
        4 * t * (if 2 * t ≤ k then (layerBridgesDouble σ H (2 * t)).card else 0)) := by
  classical
  rw [ncard_edgeSet_eq_sum_edgeOrbitsOf hH, Finset.mul_sum,
    edgeOrbitsOf_eq_biUnion_layerAssignedOrbits hH hpf,
    Finset.sum_biUnion (pairwiseDisjoint_layerAssignedOrbits hpf)]
  exact Finset.sum_congr rfl fun t _ ↦ two_mul_sum_layerAssignedOrbits hpf

end StructuralProperties

/-! ### Candidate Layer Orbit Finsets and Giant-Edge Slices -/

section LayerCandidateOrbits

/-- Canonical `Fintype` instance on `nodeOrbitLayer σ m` when `V` is finite. -/
noncomputable scoped instance instFintypeNodeOrbitLayer {V : Type*} [Finite V]
    (σ : Equiv.Perm V) (m : ℕ) : Fintype (nodeOrbitLayer σ m) :=
  Fintype.ofFinite _

open scoped Papers.arxiv_2008_10097

section FiniteLayerCandidateOrbits

variable {V : Type*} [Finite V]

/-- Two `k`-orbit pseudoforests with identical `layerAssignedOrbits` on `1 ≤ t ≤ k` are equal. -/
theorem eq_of_forall_layerAssignedOrbits_eq {σ : Equiv.Perm V} {k : ℕ}
    {H₁ H₂ : SimpleGraph V} (hH₁ : IsOrbitGraph σ k H₁) (hpf₁ : H₁.HasPseudoforestDensity)
    (hH₂ : IsOrbitGraph σ k H₂) (hpf₂ : H₂.HasPseudoforestDensity)
    (h : ∀ t ∈ Finset.Icc 1 k, layerAssignedOrbits σ H₁ k t = layerAssignedOrbits σ H₂ k t) :
    H₁ = H₂ := by
  have horb : edgeOrbitsOf σ H₁ = edgeOrbitsOf σ H₂ := by
    rw [edgeOrbitsOf_eq_biUnion_layerAssignedOrbits hH₁ hpf₁,
      edgeOrbitsOf_eq_biUnion_layerAssignedOrbits hH₂ hpf₂]
    ext O; simp only [Finset.mem_biUnion]
    exact exists_congr fun t ↦ and_congr_right fun ht ↦ by rw [h t ht]
  have hedge : ∀ {H : SimpleGraph V}, IsOrbitGraph σ k H →
      H.edgeSet = ⋃ O ∈ edgeOrbitsOf σ H, O := fun {H} hH ↦ by
    ext e; simp only [Set.mem_iUnion, mem_edgeOrbitsOf_iff]
    exact ⟨fun he ↦ by
        induction e using Sym2.ind with
        | _ i j =>
          exact ⟨sym2EdgeOrbit σ s(i, j), ⟨i, j, H.ne_of_adj he, rfl, (hH _ he).1⟩,
            mem_sym2EdgeOrbit_self σ _⟩,
      fun ⟨_, ⟨_, _, _, _, hsub⟩, heO⟩ ↦ hsub heO⟩
  exact SimpleGraph.edgeSet_inj.mp ((hedge hH₁).trans (horb ▸ (hedge hH₂).symm))

/-- Candidate `t`-edge giant orbits (Type M or Type C) on pair `p : Sym2 (nodeOrbitLayer σ t)`. -/
noncomputable def giantOrbitCand (σ : Equiv.Perm V) (t : ℕ)
    (p : Sym2 (nodeOrbitLayer σ t)) : Finset (Set (Sym2 V)) :=
  (Set.toFinite {O : Set (Sym2 V) |
    (∃ i j : V, i ≠ j ∧ O = sym2EdgeOrbit σ s(i, j)) ∧
    O.ncard = t ∧ ∀ e ∈ O, edgeNodeOrbits σ e = p.map Subtype.val}).toFinset

theorem mem_giantOrbitCand_of_giantPair {σ : Equiv.Perm V} {H : SimpleGraph V} {t : ℕ}
    {O : Set (Sym2 V)} (hO : O ∈ layerGiantEdges σ H t) :
    O ∈ giantOrbitCand σ t (giantPair hO) := by
  obtain ⟨hOof, -, hnc⟩ := mem_layerGiantEdges_iff.mp hO
  obtain ⟨i, j, hij, hEq, -⟩ := mem_edgeOrbitsOf_iff.mp hOof
  exact (Set.Finite.mem_toFinset _).mpr ⟨⟨i, j, hij, hEq⟩, hnc, fun e he ↦ giantPair_spec hO he⟩

/-- At most `t` candidate giant-edge orbits exist on any pair `p : Sym2 (nodeOrbitLayer σ t)`. -/
theorem card_giantOrbitCand_le (σ : Equiv.Perm V) (t : ℕ)
    (p : Sym2 (nodeOrbitLayer σ t)) : (giantOrbitCand σ t p).card ≤ t := by
  classical
  induction p using Sym2.ind with
  | _ u v =>
    have ht_pos : 0 < t := u.2 ▸ u.1.len_pos
    by_cases huv : u = v
    · subst huv
      let f : giantOrbitCand σ t s(u, u) →
          {O : Set (Sym2 V) // ∃ i ∈ u.1.carrier, ∃ j ∈ u.1.carrier,
            i ≠ j ∧ ¬ (Even t ∧ (σ ^ (t / 2)) i = j) ∧ O = sym2EdgeOrbit σ s(i, j)} :=
        fun ⟨O, hO⟩ ↦ ⟨O, by
          obtain ⟨⟨i, j, hij, rfl⟩, hnc, hno⟩ := (Set.Finite.mem_toFinset _).mp hO
          have h0 := hno s(i, j) (mem_sym2EdgeOrbit_self σ _)
          change s(nodeOrbitMk σ i, nodeOrbitMk σ j) = s(u.1, u.1) at h0
          rw [Sym2.eq_iff, or_self] at h0
          have hmi : (nodeOrbit σ i).ncard = t := by
            rw [← NodeOrbit.len_mk, h0.1, u.2]
          refine ⟨i, NodeOrbit.mem_carrier_iff.mpr h0.1, j,
            NodeOrbit.mem_carrier_iff.mpr h0.2, hij, fun ⟨hE, hsp⟩ ↦ ?_, rfl⟩
          have hsp_nc := ncard_sym2EdgeOrbit_of_sameCycle_split σ (j := j) (hmi.symm ▸ hE)
            (by rwa [hmi])
          rw [hmi, hnc] at hsp_nc
          obtain ⟨r, _⟩ := hE; omega⟩
      have hinj : Function.Injective f := fun _ _ h ↦ Subtype.ext (congrArg (fun z ↦ z.1) h)
      calc (giantOrbitCand σ t s(u, u)).card
          = Nat.card (giantOrbitCand σ t s(u, u)) := (Nat.card_eq_finsetCard _).symm
        _ ≤ Nat.card _ := Nat.card_le_card_of_injective f hinj
        _ = (t - 1) / 2 := by rw [Nat.card_congr (cycleOrbitEquiv σ u), Nat.card_fin]
        _ ≤ t := by omega
    · let f : giantOrbitCand σ t s(u, v) →
          {O : Set (Sym2 V) // ∃ i ∈ u.1.carrier, ∃ j ∈ v.1.carrier,
            O = sym2EdgeOrbit σ s(i, j)} :=
        fun ⟨O, hO⟩ ↦ ⟨O, by
          obtain ⟨⟨i, j, -, rfl⟩, -, hno⟩ := (Set.Finite.mem_toFinset _).mp hO
          have h0 := hno s(i, j) (mem_sym2EdgeOrbit_self σ _)
          change s(nodeOrbitMk σ i, nodeOrbitMk σ j) = s(u.1, v.1) at h0
          rcases Sym2.eq_iff.mp h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨i, NodeOrbit.mem_carrier_iff.mpr h1, j,
              NodeOrbit.mem_carrier_iff.mpr h2, rfl⟩
          · exact ⟨j, NodeOrbit.mem_carrier_iff.mpr h2, i,
              NodeOrbit.mem_carrier_iff.mpr h1, by rw [Sym2.eq_swap]⟩⟩
      have hinj : Function.Injective f := fun _ _ h ↦ Subtype.ext (congrArg (fun z ↦ z.1) h)
      calc (giantOrbitCand σ t s(u, v)).card
          = Nat.card (giantOrbitCand σ t s(u, v)) := (Nat.card_eq_finsetCard _).symm
        _ ≤ Nat.card _ := Nat.card_le_card_of_injective f hinj
        _ = t := by rw [Nat.card_congr (matchingOrbitEquiv σ u v huv), Nat.card_fin]

/-- Giant-edge orbits of `H` in layer `t` having endpoint pair `p`. -/
noncomputable def giantSlice (σ : Equiv.Perm V) (H : SimpleGraph V) (t : ℕ)
    (p : Sym2 (nodeOrbitLayer σ t)) : Finset (Set (Sym2 V)) := by
  classical
  exact ((layerGiantEdges σ H t).attach.filter (fun O ↦ giantPair O.2 = p)).image Subtype.val

@[simp]
theorem mem_giantSlice_iff {σ : Equiv.Perm V} {H : SimpleGraph V} {t : ℕ}
    {p : Sym2 (nodeOrbitLayer σ t)} {O : Set (Sym2 V)} :
    O ∈ giantSlice σ H t p ↔ ∃ hO : O ∈ layerGiantEdges σ H t, giantPair hO = p := by
  classical
  simp only [giantSlice, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
    Subtype.exists]
  exact ⟨fun ⟨O', hO', hp, hEq⟩ ↦ hEq ▸ ⟨hO', hp⟩, fun ⟨hO, hp⟩ ↦ ⟨O, hO, hp, rfl⟩⟩

theorem giantSlice_subset_giantOrbitCand (σ : Equiv.Perm V) (H : SimpleGraph V) (t : ℕ)
    (p : Sym2 (nodeOrbitLayer σ t)) : giantSlice σ H t p ⊆ giantOrbitCand σ t p := fun _ hO ↦ by
  obtain ⟨hOG, rfl⟩ := mem_giantSlice_iff.mp hO
  exact mem_giantOrbitCand_of_giantPair hOG

private lemma disjoint_giantSlice_of_ne {σ : Equiv.Perm V} {H : SimpleGraph V} {t : ℕ}
    {p₁ p₂ : Sym2 (nodeOrbitLayer σ t)} (hne : p₁ ≠ p₂) :
    Disjoint (giantSlice σ H t p₁) (giantSlice σ H t p₂) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    obtain ⟨_, rfl⟩ := mem_giantSlice_iff.mp h₁
    obtain ⟨_, rfl⟩ := mem_giantSlice_iff.mp h₂
    exact hne rfl

theorem biUnion_giantSlice (σ : Equiv.Perm V) (H : SimpleGraph V) (t : ℕ)
    [DecidableEq (Set (Sym2 V))] :
    Finset.univ.biUnion (giantSlice σ H t) = layerGiantEdges σ H t := by
  ext O; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_giantSlice_iff]
  exact ⟨fun ⟨_, hO, _⟩ ↦ hO, fun hO ↦ ⟨giantPair hO, hO, rfl⟩⟩

theorem sum_card_giantSlice (σ : Equiv.Perm V) (H : SimpleGraph V) (t : ℕ) :
    ∑ p : Sym2 (nodeOrbitLayer σ t), (giantSlice σ H t p).card =
      (layerGiantEdges σ H t).card := by
  classical
  rw [← Finset.card_biUnion (fun _ _ _ _ h ↦ disjoint_giantSlice_of_ne h), biUnion_giantSlice]

theorem sum_card_giantSlice_comp (σ : Equiv.Perm V) (H : SimpleGraph V) (t : ℕ)
    (C : (backboneSimple σ H t).ConnectedComponent)
    [DecidablePred (fun p : Sym2 (nodeOrbitLayer σ t) ↦ ∀ u ∈ p, u ∈ C.supp)] :
    ∑ p ∈ Finset.univ.filter (fun p : Sym2 (nodeOrbitLayer σ t) ↦ ∀ u ∈ p, u ∈ C.supp),
      (giantSlice σ H t p).card = (compGiantEdges σ H t C).card := by
  classical
  rw [← Finset.card_biUnion (fun _ _ _ _ h ↦ disjoint_giantSlice_of_ne h)]
  congr 1; ext O
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_giantSlice_iff, mem_compGiantEdges_iff_giantPair]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, hp, hO, rfl⟩; exact ⟨hO, hp⟩
  · rintro ⟨hO, hp⟩; exact ⟨giantPair hO, hp, hO, rfl⟩

/-- Candidate forward bridges from `u ∈ S_t` to `⋃_{1 ≤ ℓ < t} S_ℓ`. -/
noncomputable def fwdBridgeCand (σ : Equiv.Perm V) (t : ℕ)
    (u : nodeOrbitLayer σ t) : Finset (Set (Sym2 V)) :=
  (Set.toFinite {O : Set (Sym2 V) | ∃ ℓ ∈ Finset.Ico 1 t, ∃ v : nodeOrbitLayer σ ℓ,
    ∃ i ∈ u.1.carrier, ∃ j ∈ v.1.carrier, O = sym2EdgeOrbit σ s(i, j)}).toFinset

theorem bridge_mem_fwdBridgeCand {σ : Equiv.Perm V} {H : SimpleGraph V} {t : ℕ}
    {O : Set (Sym2 V)} (hO : O ∈ layerBridges σ H t) :
    O ∈ fwdBridgeCand σ t (bridgeStart hO) := by
  obtain ⟨hlt, i, hi, j, hj, hEq⟩ := bridge_spec hO
  exact (Set.Finite.mem_toFinset _).mpr ⟨(bridgeEnd hO).len,
    Finset.mem_Ico.mpr ⟨(bridgeEnd hO).len_pos, hlt⟩, ⟨bridgeEnd hO, rfl⟩, i, hi, j, hj, hEq⟩

/-- Candidate backward bridges from `S_{2t}` landing at `v ∈ S_t`. -/
noncomputable def bwdBridgeCand (σ : Equiv.Perm V) (t : ℕ)
    (v : nodeOrbitLayer σ t) : Finset (Set (Sym2 V)) :=
  (Set.toFinite {O : Set (Sym2 V) | ∃ u : nodeOrbitLayer σ (2 * t),
    ∃ i ∈ u.1.carrier, ∃ j ∈ v.1.carrier, O = sym2EdgeOrbit σ s(i, j)}).toFinset

theorem doubleBridge_mem_bwdBridgeCand {σ : Equiv.Perm V} {H : SimpleGraph V} {t : ℕ}
    {O : Set (Sym2 V)} (hO : O ∈ layerBridges σ H (2 * t)) (hv : (bridgeEnd hO).len = t) :
    O ∈ bwdBridgeCand σ t ⟨bridgeEnd hO, hv⟩ := by
  obtain ⟨-, i, hi, j, hj, hEq⟩ := bridge_spec hO
  exact (Set.Finite.mem_toFinset _).mpr ⟨bridgeStart hO, i, hi, j, hj, hEq⟩

end FiniteLayerCandidateOrbits

theorem card_fwdBridgeCand_le {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (t : ℕ) (u : nodeOrbitLayer σ t) :
    (fwdBridgeCand σ t u).card ≤ ∑ ℓ ∈ Finset.Ico 1 t, ℓ * σ.cycleCount ℓ := by
  classical
  let candPair : ∀ ℓ : ℕ, nodeOrbitLayer σ ℓ → Finset (Set (Sym2 V)) := fun ℓ v ↦
    (Set.toFinite {O : Set (Sym2 V) |
      ∃ i ∈ u.1.carrier, ∃ j ∈ v.1.carrier, O = sym2EdgeOrbit σ s(i, j)}).toFinset
  have hsub : fwdBridgeCand σ t u ⊆
      (Finset.Ico 1 t).biUnion (fun ℓ ↦ Finset.univ.biUnion (candPair ℓ)) := fun O hO ↦ by
    obtain ⟨ℓ, hℓ, v, h⟩ := (Set.Finite.mem_toFinset _).mp hO
    exact Finset.mem_biUnion.mpr ⟨ℓ, hℓ,
      Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, (Set.Finite.mem_toFinset _).mpr h⟩⟩
  calc (fwdBridgeCand σ t u).card
      ≤ ((Finset.Ico 1 t).biUnion (fun ℓ ↦ Finset.univ.biUnion (candPair ℓ))).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ ℓ ∈ Finset.Ico 1 t, (Finset.univ.biUnion (candPair ℓ)).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ ℓ ∈ Finset.Ico 1 t, ∑ v : nodeOrbitLayer σ ℓ, (candPair ℓ v).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
    _ ≤ ∑ ℓ ∈ Finset.Ico 1 t, ℓ * σ.cycleCount ℓ := Finset.sum_le_sum fun ℓ hℓ ↦ by
          obtain ⟨h1, hlt⟩ := Finset.mem_Ico.mp hℓ
          have hpair : ∀ v : nodeOrbitLayer σ ℓ, (candPair ℓ v).card ≤ ℓ := fun v ↦ by
            have heq : (candPair ℓ v).card = Nat.gcd ℓ t := by
              rw [← Nat.card_eq_finsetCard]
              let e1 : candPair ℓ v ≃ {O : Set (Sym2 V) //
                  ∃ i ∈ u.1.carrier, ∃ j ∈ v.1.carrier, O = sym2EdgeOrbit σ s(i, j)} :=
                ⟨fun x ↦ ⟨x.1, (Set.Finite.mem_toFinset _).mp x.2⟩,
                 fun x ↦ ⟨x.1, (Set.Finite.mem_toFinset _).mpr x.2⟩,
                 fun _ ↦ rfl, fun _ ↦ rfl⟩
              rw [Nat.card_congr (e1.trans (bridgeOrbitEquiv σ hlt u v)), Nat.card_fin]
            rw [heq]; exact Nat.gcd_le_left t (by omega)
          calc ∑ v : nodeOrbitLayer σ ℓ, (candPair ℓ v).card
              ≤ ∑ _ : nodeOrbitLayer σ ℓ, ℓ := Finset.sum_le_sum fun v _ ↦ hpair v
            _ = ℓ * σ.cycleCount ℓ := by
                rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
                  natCard_nodeOrbitLayer_eq_cycleCount, smul_eq_mul, mul_comm]

theorem card_bwdBridgeCand_le {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) {t : ℕ} (ht : 1 ≤ t) (v : nodeOrbitLayer σ t) :
    (bwdBridgeCand σ t v).card ≤ t * σ.cycleCount (2 * t) := by
  classical
  let candPair : nodeOrbitLayer σ (2 * t) → Finset (Set (Sym2 V)) := fun u ↦
    (Set.toFinite {O : Set (Sym2 V) |
      ∃ i ∈ u.1.carrier, ∃ j ∈ v.1.carrier, O = sym2EdgeOrbit σ s(i, j)}).toFinset
  have hsub : bwdBridgeCand σ t v ⊆ Finset.univ.biUnion candPair := fun O hO ↦ by
    obtain ⟨u, h⟩ := (Set.Finite.mem_toFinset _).mp hO
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, (Set.Finite.mem_toFinset _).mpr h⟩
  calc (bwdBridgeCand σ t v).card
      ≤ (Finset.univ.biUnion candPair).card := Finset.card_le_card hsub
    _ ≤ ∑ u : nodeOrbitLayer σ (2 * t), (candPair u).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : nodeOrbitLayer σ (2 * t), t := Finset.sum_le_sum fun u _ ↦ by
          have heq : (candPair u).card = Nat.gcd t (2 * t) := by
            rw [← Nat.card_eq_finsetCard]
            let e1 : candPair u ≃ {O : Set (Sym2 V) //
                ∃ i ∈ u.1.carrier, ∃ j ∈ v.1.carrier, O = sym2EdgeOrbit σ s(i, j)} :=
              ⟨fun x ↦ ⟨x.1, (Set.Finite.mem_toFinset _).mp x.2⟩,
               fun x ↦ ⟨x.1, (Set.Finite.mem_toFinset _).mpr x.2⟩,
               fun _ ↦ rfl, fun _ ↦ rfl⟩
            rw [Nat.card_congr (e1.trans (bridgeOrbitEquiv σ (by omega : t < 2 * t) u v)),
              Nat.card_fin]
          rw [heq, Nat.gcd_eq_left ⟨2, by ring⟩]
    _ = t * σ.cycleCount (2 * t) := by
          rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
            natCard_nodeOrbitLayer_eq_cycleCount, smul_eq_mul, mul_comm]

end LayerCandidateOrbits

end Papers.arxiv_2008_10097
