module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "Greedoids from flames",
   arXiv:2008.09107 (v1), https://arxiv.org/abs/2008.09107v1. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2008_09107.Defs
public import TauCeti.Combinatorics.Network.Decomposition

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Combinatorics.Network.CutSubmodular
import TauCeti.Combinatorics.Network.MinimumCut.Basic
import TauCeti.Combinatorics.Network.ShortestAugmentation

/-!
# Fractional Flows, Max-Flow Min-Cut, and Cut Submodularity

Formalization of the Section 4 flow, minimum-cut, integrality, and tight-cut foundations of
Attila Joó's paper *Greedoids from flames* (`arXiv:2008.09107v1`):
* Flow-cut and flow-conservation identities (`flowAmount_eq_cutInSum_sub_cutOutSum`,
  `inSum_eq_flowAmount_of_isDirectedFlow`, `IsDirectedFlow.flowAmount_le_cutInSum`,
  `IsDirectedFlow.flowAmount_le_flowConn`, `isDirectedFlow_sum_weightedWalk`,
  `IsDirectedFlow.pathDecomposition`).
* Max-flow min-cut and subgroup/integrality bridges (`exists_isDirectedFlow_eq_flowConn_mem`,
  `exists_isDirectedFlow_eq_flowConn`, `exists_isDirectedFlow_integral_eq_flowConn`,
  `isGreatest_flowAmount_eq_flowConn`, `flowConn_eq_sSup_flowAmount`,
  `isFractionalFlame_iff_flowConn_eq_inSum`, `IsFractionalFlame.apply_loop_eq_zero`).
* Cut submodularity and maximal tight cuts (`isSubmodular_cutInSum`, `maxTightSetFlow`,
  `isTightSetFlow_maxTightSetFlow`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2008.09107v1`), Section 4
(lines 321–349 and lines 372–375).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2008_09107

open Finset TauCeti TauCeti.ArrowSubgraph

/-! ### 1. Flow-Cut and Flow-Conservation Identities -/

section FlowCutIdentities

variable {V : Type*} {Q : V → V → Type*}

private lemma notMem_arrows_of_isPath_target {s t : V} {p : ArrowWalk Q s t}
    (hp : p.IsPath) {w : V} (e : Q w s) : ⟨w, s, e⟩ ∉ p.arrows := by
  intro hmem
  have htail : s ∈ p.vertices.tail := by
    rw [← p.map_target_arrows, List.mem_map]
    exact ⟨⟨w, s, e⟩, hmem, rfl⟩
  have hnodup : p.vertices.Nodup := (ArrowWalk.isPath_def p).mp hp
  rw [p.vertices_eq_cons_map_target_arrows, p.map_target_arrows, List.nodup_cons] at hnodup
  exact hnodup.1 htail

variable [Fintype V] [∀ u v, Fintype (Q u v)]

private lemma IsDirectedFlow.excessAt_eq_zero {r v : V} {x : Assignment Q ℝ}
    (hx : IsDirectedFlow r v x) {u : V} (hur : u ≠ r) (huv : u ≠ v) : excessAt x u = 0 := by
  rw [excessAt_eq_inSum_sub_outSum, hx.conserve hur huv, sub_self]

private lemma IsDirectedFlow.excessAt_root {r v : V} {x : Assignment Q ℝ}
    (hx : IsDirectedFlow r v x) : excessAt x r = -flowAmount x r := by
  rw [excessAt_eq_inSum_sub_outSum, hx.inSum_root, zero_sub, flowAmount_def]

private lemma IsDirectedFlow.excessAt_sink {r v : V} {x : Assignment Q ℝ}
    (hx : IsDirectedFlow r v x) : excessAt x v = inSum x v := by
  rw [excessAt_eq_inSum_sub_outSum, hx.outSum_sink, sub_zero]

/-- For a directed `r`-to-`v` flow `x` and a cut `W` with `v ∈ W` and `r ∉ W`,
`flowAmount x r = cutInSum x W - cutOutSum x W`. -/
theorem flowAmount_eq_cutInSum_sub_cutOutSum [DecidableEq V] {r v : V} {x : Assignment Q ℝ}
    (hx : IsDirectedFlow r v x) {W : Finset V} (hvW : v ∈ W) (hrW : r ∉ W) :
    flowAmount x r = cutInSum x W - cutOutSum x W := by
  have hcons : ∀ u, u ≠ r → u ≠ v → excessAt x u = 0 := fun u hur huv ↦ hx.excessAt_eq_zero hur huv
  have hsrc := excessAt_source_eq_neg_sink x hcons
  have hsink := excessAt_sink_eq_arrowSum_sub x hcons (S := Wᶜ) (mem_compl.mpr hrW)
    (by simpa using hvW)
  rw [hx.excessAt_root, neg_inj] at hsrc
  rw [hsrc, hsink, compl_compl, cutInSum_def, cutOutSum_def]

/-- For any directed `r`-to-`v` flow `x`, the incoming sum at `v` equals `flowAmount x r`. -/
theorem inSum_eq_flowAmount_of_isDirectedFlow {r v : V} {x : Assignment Q ℝ}
    (hx : IsDirectedFlow r v x) : inSum x v = flowAmount x r := by
  have hcons : ∀ u, u ≠ r → u ≠ v → excessAt x u = 0 := fun u hur huv ↦ hx.excessAt_eq_zero hur huv
  have hsrc := excessAt_source_eq_neg_sink x hcons
  rw [hx.excessAt_root, hx.excessAt_sink, neg_inj] at hsrc
  exact hsrc.symm

/-- Weak duality for directed flows against an arbitrary cut `W` separating `r` and `v`. -/
theorem IsDirectedFlow.flowAmount_le_cutInSum [DecidableEq V] {r v : V} {c x : Assignment Q ℝ}
    (hx : IsDirectedFlow r v x) (hle : x ≤ c) {W : Finset V} (hvW : v ∈ W) (hrW : r ∉ W) :
    flowAmount x r ≤ cutInSum c W := by
  rw [flowAmount_eq_cutInSum_sub_cutOutSum hx hvW hrW]
  exact (sub_le_self _ (cutOutSum_nonneg hx.nonneg W)).trans (cutInSum_mono hle W)

/-- Weak duality for directed flows against `flowConn c r v`. -/
theorem IsDirectedFlow.flowAmount_le_flowConn [DecidableEq V] {r v : V} {c x : Assignment Q ℝ}
    (hx : IsDirectedFlow r v x) (hle : x ≤ c) : flowAmount x r ≤ flowConn c r v := by
  by_cases hv : v = r
  · subst hv
    rw [flowConn_self, flowAmount_def, hx.outSum_sink]
  · obtain ⟨W, hvW, hrW, hW⟩ := exists_cutInSum_eq_flowConn c hv
    exact hW ▸ hx.flowAmount_le_cutInSum hle hvW hrW

/-- Any nonnegative linear combination of directed `r`-to-`v` paths forms a directed `r`-to-`v`
flow. -/
theorem isDirectedFlow_sum_weightedWalk {r v : V} (L : List (WeightedWalk Q ℝ))
    (hpath : ∀ p ∈ L, p.walk.IsPath) (hw : ∀ p ∈ L, 0 ≤ p.weight)
    (hsrc : ∀ p ∈ L, p.source = r) (htar : ∀ p ∈ L, p.target = v) :
    IsDirectedFlow r v (L.map WeightedWalk.assignment).sum := by
  classical
  have hnonneg : 0 ≤ (L.map WeightedWalk.assignment).sum :=
    List.sum_nonneg fun a ha ↦ by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      rw [WeightedWalk.assignment_def]
      exact walkAssignment_nonneg p.walk (hw p hp)
  have hroot : inSum (L.map WeightedWalk.assignment).sum r = 0 := by
    rw [inSum_def]
    refine sum_eq_zero fun w _ ↦ sum_eq_zero fun e _ ↦ ?_
    simp only [Pi.list_sum_apply, List.map_map, Function.comp_def, WeightedWalk.assignment_def]
    refine List.sum_eq_zero fun a ha ↦ ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    have hps := hsrc p hp
    subst hps
    exact walkAssignment_eq_zero_of_notMem p.walk p.weight
      (notMem_arrows_of_isPath_target (hpath p hp) e)
  have hsink : outSum (L.map WeightedWalk.assignment).sum v = 0 := by
    rw [outSum_def]
    refine sum_eq_zero fun w _ ↦ sum_eq_zero fun e _ ↦ ?_
    simp only [Pi.list_sum_apply, List.map_map, Function.comp_def, WeightedWalk.assignment_def]
    refine List.sum_eq_zero fun a ha ↦ ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    have hpt := htar p hp
    subst hpt
    exact walkAssignment_eq_zero_of_notMem p.walk p.weight fun hmem ↦
      (hpath p hp).fst_ne_of_mem_arrows hmem rfl
  refine isDirectedFlow_iff.mpr ⟨hnonneg, fun u hur huv ↦ ?_, hroot, hsink⟩
  have hexc := WeightedWalk.excessAt_sum_map_assignment L u
  have hf1 : (L.filter fun p ↦ p.target = u) = [] :=
    List.filter_eq_nil_iff.mpr fun p hp ↦ by simp [htar p hp, huv.symm]
  have hf2 : (L.filter fun p ↦ p.source = u) = [] :=
    List.filter_eq_nil_iff.mpr fun p hp ↦ by simp [hsrc p hp, hur.symm]
  rw [hf1, hf2] at hexc
  simp only [List.map_nil, List.sum_nil, sub_self] at hexc
  rw [excessAt_eq_inSum_sub_outSum] at hexc
  exact sub_eq_zero.mp hexc

/-- Any directed `r`-to-`v` flow `x` admits a path-cycle decomposition whose path part
`D.pathAssignment` is itself a directed `r`-to-`v` flow bounded by `x` with the same flow amount
and the same incoming restriction at `v`. -/
theorem IsDirectedFlow.pathDecomposition {r v : V} {x : Assignment Q ℝ}
    (hx : IsDirectedFlow r v x) :
    ∃ D : PathCycleDecomposition x,
      IsDirectedFlow r v D.pathAssignment ∧
      D.pathAssignment ≤ x ∧
      flowAmount D.pathAssignment r = flowAmount x r ∧
      inRestriction v D.pathAssignment = inRestriction v x := by
  obtain ⟨D, -⟩ := exists_pathCycleDecomposition (⊤ : AddSubgroup ℝ) hx.nonneg
    fun _ _ _ ↦ AddSubgroup.mem_top _
  have hcin_le : inSum D.cycleAssignment r ≤ inSum x r := inSum_mono D.cycleAssignment_le r
  have hcin : inSum D.cycleAssignment r = 0 :=
    le_antisymm (hcin_le.trans_eq hx.inSum_root) (inSum_nonneg D.cycleAssignment_nonneg r)
  have hcout_le : outSum D.cycleAssignment v ≤ outSum x v :=
    outSum_mono D.cycleAssignment_le v
  have hcout : outSum D.cycleAssignment v = 0 :=
    le_antisymm (hcout_le.trans_eq hx.outSum_sink) (outSum_nonneg D.cycleAssignment_nonneg v)
  have hcexc_r : excessAt D.cycleAssignment r = 0 :=
    (isCirculation_iff _).mp D.isCirculation_cycleAssignment r
  have hcexc_v : excessAt D.cycleAssignment v = 0 :=
    (isCirculation_iff _).mp D.isCirculation_cycleAssignment v
  rw [excessAt_eq_inSum_sub_outSum, hcin, zero_sub, neg_eq_zero] at hcexc_r
  rw [excessAt_eq_inSum_sub_outSum, hcout, sub_zero] at hcexc_v
  have hsplit := D.pathAssignment_add_cycleAssignment
  have hpin_r : inSum D.pathAssignment r = 0 := by
    have h := congrArg (fun a ↦ inSum a r) hsplit
    rw [inSum_add, hcin, add_zero, hx.inSum_root] at h
    exact h
  have hpout_v : outSum D.pathAssignment v = 0 := by
    have h := congrArg (fun a ↦ outSum a v) hsplit
    rw [outSum_add, hcout, add_zero, hx.outSum_sink] at h
    exact h
  have hpcons : ∀ u : V, u ≠ r → u ≠ v → inSum D.pathAssignment u = outSum D.pathAssignment u := by
    intro u hur huv
    have hexc := D.excessAt_pathAssignment u
    rw [hx.excessAt_eq_zero hur huv, excessAt_eq_inSum_sub_outSum] at hexc
    exact sub_eq_zero.mp hexc
  have hpamt : flowAmount D.pathAssignment r = flowAmount x r := by
    have h := congrArg (fun a ↦ outSum a r) hsplit
    rw [outSum_add, hcexc_r, add_zero] at h
    simpa only [flowAmount_def] using h
  have hc_zero_v : ∀ w (e : Q w v), D.cycleAssignment e = 0 := by
    rw [inSum_def] at hcexc_v
    have h1 := (sum_eq_zero_iff_of_nonneg fun w _ ↦
      sum_nonneg fun e _ ↦ D.cycleAssignment_nonneg w v e).mp hcexc_v
    intro w e
    exact (sum_eq_zero_iff_of_nonneg fun e' _ ↦
      D.cycleAssignment_nonneg w v e').mp (h1 w (mem_univ w)) e (mem_univ e)
  have hpin_eq : inRestriction v D.pathAssignment = inRestriction v x := by
    funext a
    simp only [inRestriction_apply, ← hsplit, Pi.add_apply, hc_zero_v a.1 a.2, add_zero]
  exact ⟨D, isDirectedFlow_iff.mpr ⟨D.pathAssignment_nonneg, hpcons, hpin_r, hpout_v⟩,
    D.pathAssignment_le, hpamt, hpin_eq⟩

/-- Every path in a path-cycle decomposition of a directed `r`-to-`v` flow starts at `r`. -/
theorem IsDirectedFlow.source_eq_of_mem_paths {r v : V} {x : Assignment Q ℝ}
    (hx : IsDirectedFlow r v x) (D : PathCycleDecomposition x) {p : WeightedWalk Q ℝ}
    (hp : p ∈ D.paths) : p.source = r := by
  by_contra h
  refine D.source_ne_of_mem_paths hp ?_ rfl
  by_cases hv : p.source = v
  · rw [hv, hx.excessAt_sink]
    exact inSum_nonneg hx.nonneg v
  · rw [hx.excessAt_eq_zero h hv]

/-- Every path in a path-cycle decomposition of a directed `r`-to-`v` flow ends at `v`. -/
theorem IsDirectedFlow.target_eq_of_mem_paths {r v : V} {x : Assignment Q ℝ}
    (hx : IsDirectedFlow r v x) (D : PathCycleDecomposition x) {p : WeightedWalk Q ℝ}
    (hp : p ∈ D.paths) : p.target = v := by
  by_contra h
  refine D.target_ne_of_mem_paths hp ?_ rfl
  by_cases hr : p.target = r
  · rw [hr, hx.excessAt_root, neg_nonpos]
    exact hx.flowAmount_nonneg
  · rw [hx.excessAt_eq_zero hr h]

end FlowCutIdentities

/-! ### 2. Max-Flow Min-Cut and Subgroup Integrality Bridges -/

section MaxFlowMinCut

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]

/-- Max-flow min-cut and additive subgroup preservation for directed `r`-to-`v` flows. -/
theorem exists_isDirectedFlow_eq_flowConn_mem [DecidableEq V] {c : Assignment Q ℝ} (hc : 0 ≤ c)
    (H : AddSubgroup ℝ) (hcH : ∀ ⦃u w : V⦄ (e : Q u w), c e ∈ H) (r v : V) :
    ∃ x : Assignment Q ℝ,
      IsDirectedFlow r v x ∧ x ≤ c ∧ flowAmount x r = flowConn c r v ∧
        ∀ ⦃u w : V⦄ (e : Q u w), x e ∈ H := by
  rcases eq_or_ne v r with rfl | hv
  · exact ⟨0, isDirectedFlow_zero v v, hc, by simp, fun _ _ _ ↦ H.zero_mem⟩
  · obtain ⟨f, hfmax, hfH⟩ := Flow.exists_isMaximum_mem (Q := Q) (cap := c) (s := r) (t := v)
      hc H hcH
    obtain ⟨S, hrS, hvS, hS⟩ := hfmax.exists_val_eq_arrowSum (Ne.symm hv)
    obtain ⟨W₀, hvW₀, hrW₀, hW₀⟩ := exists_cutInSum_eq_flowConn c hv
    have hfval : f.val = flowConn c r v := by
      refine le_antisymm ?_ ?_
      · have hle := f.val_le_arrowSum (S := W₀ᶜ) (mem_compl.mpr hrW₀) (by simpa using hvW₀)
        rwa [compl_compl, ← cutInSum_def, hW₀] at hle
      · rw [hS]
        have hle := flowConn_le_cutInSum c (W := Sᶜ) (mem_compl.mpr hvS) (by simpa using hrS)
        rwa [cutInSum_def, compl_compl] at hle
    obtain ⟨D, hP, -, -⟩ := exists_pathCycleDecomposition H (fun _ _ e ↦ f.nonneg e) hfH
    have hflow : IsDirectedFlow r v D.pathAssignment := by
      rw [D.pathAssignment_def]
      exact isDirectedFlow_sum_weightedWalk D.paths D.isPath_walk
        (fun p hp ↦ (D.weight_pos_of_mem_paths p hp).le)
        (fun p hp ↦ D.source_eq_of_mem_paths hp)
        (fun p hp ↦ D.target_eq_of_mem_paths hp)
    have hle : D.pathAssignment ≤ c := D.pathAssignment_le.trans fun _ _ e ↦ f.le_upper e
    have hamt : flowAmount D.pathAssignment r = flowConn c r v := by
      have hexc : excessAt D.pathAssignment v = f.val := by
        rw [D.excessAt_pathAssignment, f.val_def]
      rw [← inSum_eq_flowAmount_of_isDirectedFlow hflow, ← hflow.excessAt_sink, hexc, hfval]
    have hmem : ∀ ⦃u w : V⦄ (e : Q u w), D.pathAssignment e ∈ H := by
      intro u w e
      rw [D.pathAssignment_def]
      simp only [Pi.list_sum_apply, List.map_map, Function.comp_def, WeightedWalk.assignment_def]
      refine list_sum_mem fun a ha ↦ ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      exact walkAssignment_mem p.walk (hP p hp) e
    exact ⟨D.pathAssignment, hflow, hle, hamt, hmem⟩

/-- Max-flow min-cut attainment for directed `r`-to-`v` flows. -/
theorem exists_isDirectedFlow_eq_flowConn [DecidableEq V] {c : Assignment Q ℝ} (hc : 0 ≤ c)
    (r v : V) :
    ∃ x : Assignment Q ℝ,
      IsDirectedFlow r v x ∧ x ≤ c ∧ flowAmount x r = flowConn c r v := by
  obtain ⟨x, hx, hle, hamt, -⟩ := exists_isDirectedFlow_eq_flowConn_mem hc ⊤
    (fun _ _ _ ↦ AddSubgroup.mem_top _) r v
  exact ⟨x, hx, hle, hamt⟩

/-- Integral capacity vectors admit an integral maximum directed `r`-to-`v` flow. -/
theorem exists_isDirectedFlow_integral_eq_flowConn [DecidableEq V] {c : Assignment Q ℝ}
    (hc : IsIntegralAssignment c) (r v : V) :
    ∃ x : Assignment Q ℝ,
      IsDirectedFlow r v x ∧ x ≤ c ∧ flowAmount x r = flowConn c r v ∧ IsIntegralAssignment x := by
  have hcH : ∀ ⦃u w : V⦄ (e : Q u w), c e ∈ AddSubgroup.zmultiples (1 : ℝ) := by
    intro u w e
    obtain ⟨n, hn⟩ := isIntegralAssignment_iff.mp hc e
    exact ⟨(n : ℤ), by simp [hn]⟩
  obtain ⟨x, hx, hle, hamt, hxH⟩ := exists_isDirectedFlow_eq_flowConn_mem hc.nonneg
    (AddSubgroup.zmultiples (1 : ℝ)) hcH r v
  refine ⟨x, hx, hle, hamt, isIntegralAssignment_iff.mpr fun u w e ↦ ?_⟩
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hxH e)
  have hx0 : 0 ≤ x e := hx.nonneg u w e
  rw [← hk, zsmul_one] at hx0
  have hnonneg : 0 ≤ k := by exact_mod_cast hx0
  exact ⟨k.toNat, by rw [← hk, zsmul_one, ← Int.cast_natCast, Int.toNat_of_nonneg hnonneg]⟩

/-- `flowConn c r v` is the maximum of `flowAmount x r` over directed `r`-to-`v` flows `x ≤ c`. -/
theorem isGreatest_flowAmount_eq_flowConn [DecidableEq V] {c : Assignment Q ℝ} (hc : 0 ≤ c)
    (r v : V) :
    IsGreatest
      {a : ℝ | ∃ x : Assignment Q ℝ, IsDirectedFlow r v x ∧ x ≤ c ∧ flowAmount x r = a}
      (flowConn c r v) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx, hle, hamt⟩ := exists_isDirectedFlow_eq_flowConn hc r v
    exact ⟨x, hx, hle, hamt⟩
  · rintro a ⟨x, hx, hle, rfl⟩
    exact hx.flowAmount_le_flowConn hle

/-- `flowConn c r v` equals `sSup` of directed `r`-to-`v` flow amounts under `c`. -/
theorem flowConn_eq_sSup_flowAmount [DecidableEq V] {c : Assignment Q ℝ} (hc : 0 ≤ c)
    (r v : V) :
    flowConn c r v = sSup
      {a : ℝ | ∃ x : Assignment Q ℝ, IsDirectedFlow r v x ∧ x ≤ c ∧ flowAmount x r = a} :=
  (isGreatest_flowAmount_eq_flowConn hc r v).csSup_eq.symm

/-- A nonnegative assignment `f` is a fractional flame rooted at `r` iff
`flowConn f r v = inSum f v` for every `v ≠ r`. -/
theorem isFractionalFlame_iff_flowConn_eq_inSum [DecidableEq V] {r : V} {f : Assignment Q ℝ}
    (hf : 0 ≤ f) :
    IsFractionalFlame r f ↔ ∀ v : V, v ≠ r → flowConn f r v = inSum f v := by
  rw [isFractionalFlame_iff, and_iff_right hf]
  refine forall₂_congr fun v _ ↦ ?_
  constructor
  · intro hvmem
    obtain ⟨x, hx, hle, hres⟩ := mem_polygammoid_iff.mp hvmem
    have hsum_eq : inSum x v = inSum f v := by
      rw [← sum_inRestriction, hres, sum_inRestriction]
    refine le_antisymm (flowConn_le_inSum hf r v) ?_
    calc inSum f v = inSum x v := hsum_eq.symm
      _ = flowAmount x r := inSum_eq_flowAmount_of_isDirectedFlow hx
      _ ≤ flowConn f r v := hx.flowAmount_le_flowConn hle
  · intro heq
    obtain ⟨x, hx, hle, hamt⟩ := exists_isDirectedFlow_eq_flowConn hf r v
    have hsum_eq : inSum x v = inSum f v := by
      rw [inSum_eq_flowAmount_of_isDirectedFlow hx, hamt, heq]
    rw [inSum_def, inSum_def] at hsum_eq
    have hterm : ∀ w ∈ (univ : Finset V), ∑ e : Q w v, x e = ∑ e : Q w v, f e :=
      (sum_eq_sum_iff_of_le fun w _ ↦ sum_le_sum fun e _ ↦ hle w v e).mp hsum_eq
    have hcoord : ∀ w (e : Q w v), x e = f e := fun w e ↦
      (sum_eq_sum_iff_of_le fun e' _ ↦ hle w v e').mp (hterm w (mem_univ w)) e (mem_univ e)
    refine mem_polygammoid_iff.mpr ⟨x, hx, hle, funext fun a ↦ ?_⟩
    rw [inRestriction_apply, inRestriction_apply]
    exact hcoord a.1 a.2

/-- In a fractional flame rooted at `r`, every self-loop at `v ≠ r` carries value `0`. -/
theorem IsFractionalFlame.apply_loop_eq_zero {r v : V} {f : Assignment Q ℝ}
    (hf : IsFractionalFlame r f) (hv : v ≠ r) (e : Q v v) : f e = 0 := by
  obtain ⟨_, hfl⟩ := isFractionalFlame_iff.mp hf
  obtain ⟨x, hx, -, hres⟩ := mem_polygammoid_iff.mp (hfl v hv)
  have hxe : x e = f e := by
    have h := congrFun hres ⟨v, e⟩
    simpa only [inRestriction_apply] using h
  have hnonneg : 0 ≤ x e := hx.nonneg v v e
  have hle0 : x e ≤ 0 := by
    calc x e ≤ ∑ e' : Q v v, x e' :=
          single_le_sum (fun e' _ ↦ hx.nonneg v v e') (mem_univ e)
      _ ≤ outSum x v := by
          rw [outSum_def]
          exact single_le_sum (f := fun w ↦ ∑ e' : Q v w, x e')
            (fun w _ ↦ sum_nonneg fun e' _ ↦ hx.nonneg v w e') (mem_univ v)
      _ = 0 := hx.outSum_sink
  exact hxe.symm.trans (le_antisymm hle0 hnonneg)

end MaxFlowMinCut

/-! ### 3. Cut Submodularity and Maximal Tight Sets -/

section TightSetFlow

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]

/-- For a nonnegative assignment `x`, the cut in-sum `W ↦ cutInSum x W` is submodular. -/
theorem isSubmodular_cutInSum [DecidableEq V] {x : Assignment Q ℝ} (hx : 0 ≤ x) :
    TauCeti.IsSubmodular (cutInSum x) := by
  rw [isSubmodular_def]
  intro S T
  have h := (isSubmodular_outgoingArrowSum x hx).apply Sᶜ Tᶜ
  change arrowSum x (Sᶜ ∪ Tᶜ) (Sᶜ ∪ Tᶜ)ᶜ + arrowSum x (Sᶜ ∩ Tᶜ) (Sᶜ ∩ Tᶜ)ᶜ ≤
    arrowSum x Sᶜ Sᶜᶜ + arrowSum x Tᶜ Tᶜᶜ at h
  rw [← compl_inter, ← compl_union, compl_compl, compl_compl, compl_compl, compl_compl] at h
  simpa only [cutInSum_def, add_comm] using h

/-- The unique inclusion-maximal tight set `U` for `cutInSum x` separating `u` (`u ∈ U`) from
root `r` (`r ∉ U`). -/
noncomputable def maxTightSetFlow [DecidableEq V] {x : Assignment Q ℝ} (hx : 0 ≤ x)
    {r u : V} (hu : u ≠ r) : Finset V :=
  TerminalCut.largest (isSubmodular_cutInSum hx) (A := {u}) (B := {r})
    (disjoint_singleton.mpr hu)

/-- `maxTightSetFlow hx hu` contains `u`, avoids `r`, attains `flowConn x r u`, and has strictly
larger `cutInSum` on any strict superset avoiding `r`. -/
theorem isTightSetFlow_maxTightSetFlow [DecidableEq V] {x : Assignment Q ℝ} (hx : 0 ≤ x)
    {r u : V} (hu : u ≠ r) :
    let U := maxTightSetFlow hx hu
    u ∈ U ∧ r ∉ U ∧ cutInSum x U = flowConn x r u ∧
      ∀ W : Finset V, U ⊆ W → r ∉ W → W ≠ U → cutInSum x U < cutInSum x W := by
  intro U
  have hmax := TerminalCut.isGreatest_largest (isSubmodular_cutInSum hx)
    (A := {u}) (B := {r}) (disjoint_singleton.mpr hu)
  have hUmin : TerminalCut.IsMinimum (cutInSum x) {u} {r} U := hmax.1
  obtain ⟨huU, hrU⟩ := TerminalCut.isAdmissible_singleton.mp hUmin.admissible
  have hcut : cutInSum x U = flowConn x r u := by
    obtain ⟨W₀, huW₀, hrW₀, hW₀⟩ := exists_cutInSum_eq_flowConn x hu
    refine le_antisymm ?_ (flowConn_le_cutInSum x huU hrU)
    rw [← hW₀]
    exact hUmin.le (TerminalCut.isAdmissible_singleton.mpr ⟨huW₀, hrW₀⟩)
  refine ⟨huU, hrU, hcut, fun W hUW hrW hne ↦ ?_⟩
  have hWadm : TerminalCut.IsAdmissible {u} {r} W :=
    TerminalCut.isAdmissible_singleton.mpr ⟨hUW huU, hrW⟩
  have hle : cutInSum x U ≤ cutInSum x W := hUmin.le hWadm
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  have hWmin : TerminalCut.IsMinimum (cutInSum x) {u} {r} W :=
    TerminalCut.isMinimum_singleton_iff.mpr ⟨hUW huU, hrW, fun T huT hrT ↦
      heq.symm.le.trans (hUmin.le (TerminalCut.isAdmissible_singleton.mpr ⟨huT, hrT⟩))⟩
  exact le_antisymm (hmax.2 hWmin) hUW

end TightSetFlow

end Papers.arxiv_2008_09107
