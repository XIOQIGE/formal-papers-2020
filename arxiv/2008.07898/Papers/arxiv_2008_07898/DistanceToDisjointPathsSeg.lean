module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Kučera, Ondřej Suchý, "Minimum
   Eccentricity Shortest Path Problem with Respect to Structural Parameters", arXiv:2008.07898,
   https://arxiv.org/abs/2008.07898, DOI: https://doi.org/10.1007/978-3-030-79987-8_31. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Papers.arxiv_2008_07898.Defs
public import Papers.arxiv_2008_07898.DistanceToDisjointPaths

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Segment Uniqueness and Complexity Bounds for Distance to Disjoint Paths (Section 3.4)

This module continues Subsection 3.4 of Kučera–Suchý (`arXiv:2008.07898`, `main.tex:898–1005`):
- Observation `th:distance-to-disjoint-paths--est-plus-1-sat-same-pi-i`
  (`disjoint_paths_est_plus_one_sat_same_segment`).
- Lemma `th:distance-to-disjoint-paths--two-est-plus-one-implies-true-segment`
  (`disjoint_paths_two_est_plus_one_eq_true_segment`).
- Lemma `th:distance-to-disjoint-paths--est-big-implies-plus-one`
  (`disjoint_paths_est_big_implies_two_plus_one`).
- Requirement-size and operation-count bounds for Theorem
  `th:distance-to-disjoint-paths--complexity` (`disjoint_paths_req_card_le`,
  `distance_to_disjoint_paths_ops_bound`).
-/

public section

namespace Papers.arxiv_2008_07898

open SimpleGraph

section SegmentUniqueness

variable {V : Type*}

/-- **Observation `th:distance-to-disjoint-paths--est-plus-1-sat-same-pi-i` (`main.tex:898–909`)**:
if a candidate segment `σ̄ ∈ S(a, b)` between letters `a, b ∈ L^P` (ordered with `d(s, a) ≤ d(s,
b)`)
contains a vertex `u` with `d_G^{δ^P}(u, Ĉ^P) = k + 1`, and `u' ∈ P` is a nearest vertex to `u` on
`P`,
then `u'` lies strictly between `a` and `b` on `p` (i.e., on the true segment of `p` in `S(a,
  b)`). -/
theorem disjoint_paths_est_plus_one_sat_same_segment {G : SimpleGraph V} {C : Set V}
    {s t : V} {p : G.Walk s t} (hp : IsShortestPath G p) {k : ℕ}
    (hecc : HasEccentricityLe G {x | x ∈ p.support} k)
    {a b : V} (ha : a ∈ p.support) (hb : b ∈ p.support)
    (haC : a ∈ cHat C s t) (hbC : b ∈ cHat C s t) (hdist_ab : G.dist s a ≤ G.dist s b)
    {q : G.Walk a b} (hq : IsShortestPath G q)
    {u u' : V} (hu : u ∈ q.support) (hu' : u' ∈ p.support)
    (hmin : G.edist u u' = edistSet G u {x | x ∈ p.support})
    (hest : estDist G (deltaOfPath G p) u (cHat C s t) = (k + 1 : ℕ∞)) :
    G.dist s a < G.dist s u' ∧ G.dist s u' < G.dist s b := by
  classical
  have hdu'_le : G.edist u u' ≤ k := hmin.trans_le (by
    obtain ⟨x, hx, hdx⟩ := hasEccentricityLe_iff.mp hecc u
    rw [edistSet_eq_iInf]
    exact (biInf_le (fun z => G.edist u z) hx).trans hdx)
  have hreach_uu' : G.Reachable u u' :=
    SimpleGraph.edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (by simp) hdu'_le)
  have hdu'_nat : G.dist u u' ≤ k := by
    rw [← SimpleGraph.Reachable.coe_dist_eq_edist hreach_uu'] at hdu'_le; exact_mod_cast hdu'_le
  have hda_ge : k + 1 ≤ G.dist u a := by
    have h0 : deltaOfPath G p a = 0 := deltaOfPath_eq_zero_of_mem ha
    have hle : (k + 1 : ℕ∞) ≤ G.edist u a := by
      rw [← hest]; simpa [h0] using estDist_le_of_mem (G := G) (δ := deltaOfPath G p) (v := u) haC
    rw [← SimpleGraph.Reachable.coe_dist_eq_edist (q.takeUntil u hu).reachable.symm] at hle
    exact_mod_cast hle
  have hdb_ge : k + 1 ≤ G.dist u b := by
    have h0 : deltaOfPath G p b = 0 := deltaOfPath_eq_zero_of_mem hb
    have hle : (k + 1 : ℕ∞) ≤ G.edist u b := by
      rw [← hest]; simpa [h0] using estDist_le_of_mem (G := G) (δ := deltaOfPath G p) (v := u) hbC
    rw [← SimpleGraph.Reachable.coe_dist_eq_edist (q.dropUntil u hu).reachable] at hle
    exact_mod_cast hle
  have hsub_of_le : ∀ {x y : V}, x ∈ p.support → y ∈ p.support → G.dist s x ≤ G.dist s y →
      G.dist s x + G.dist x y = G.dist s y := by
    intro x y hx hy hle
    by_cases hxy : x = y
    · subst hxy; simp
    · have hlt : G.dist s x < G.dist s y := lt_of_le_of_ne hle (fun h =>
        hxy (eq_of_mem_support_shortest_of_dist_eq hp hx hy h))
      have hsub_xy : [x, y].Sublist p.support := by
        have hy_drop : y ∈ (p.dropUntil x hx).support := by
          by_contra hnd_y
          have hsp := congrArg Walk.support (Walk.take_spec p hx)
          rw [Walk.support_append] at hsp
          have hy_tk : y ∈ (p.takeUntil x hx).support := by
            rw [← hsp, List.mem_append] at hy; exact hy.resolve_right (fun h =>
                hnd_y (List.mem_of_mem_tail h))
          have := Walk.length_takeUntil_le_length (p.takeUntil x hx) hy_tk
          rw [isShortestPath_iff.mp ((hp.takeUntil hx).takeUntil hy_tk),
            isShortestPath_iff.mp (hp.takeUntil hx)] at this
          omega
        have hsp := congrArg Walk.support (Walk.take_spec p hx)
        rw [← hsp, Walk.support_append, walk_support_eq_cons (p.dropUntil x hx)]
        have h1 : [x].Sublist (p.takeUntil x hx).support :=
          List.singleton_sublist.mpr (Walk.end_mem_support _)
        have h2 : [y].Sublist (p.dropUntil x hx).support.tail := List.singleton_sublist.mpr (by
          rw [walk_support_eq_cons] at hy_drop; exact (List.mem_cons.mp
            hy_drop).resolve_left (Ne.symm hxy))
        simpa using h1.append h2
      exact hp.dist_add_dist_of_sublist_pair hsub_xy
  have hq_sum : G.dist a u + G.dist u b = G.dist a b := by
    have h1 := congrArg Walk.length (Walk.take_spec q hu)
    rw [Walk.length_append, isShortestPath_iff.mp (hq.takeUntil hu),
      isShortestPath_iff.mp (hq.dropUntil hu), isShortestPath_iff.mp hq] at h1
    exact h1
  have hab_sum := hsub_of_le ha hb hdist_ab
  constructor
  · by_contra hle; push Not at hle
    have hu'a := hsub_of_le hu' ha hle
    have hu'b := hsub_of_le hu' hb (hle.trans hdist_ab)
    have htri := SimpleGraph.Reachable.dist_triangle_left hreach_uu'.symm b
    rw [SimpleGraph.dist_comm (u := u') (v := u)] at htri
    rw [SimpleGraph.dist_comm (u := a) (v := u)] at hq_sum
    omega
  · by_contra hle; push Not at hle
    have hau' := hsub_of_le ha hu' (hdist_ab.trans hle)
    have htri := SimpleGraph.Reachable.dist_triangle_left (q.takeUntil u hu).reachable u'
    rw [SimpleGraph.dist_comm (u := a) (v := u)] at hq_sum htri
    omega

/-- **Lemma `th:distance-to-disjoint-paths--two-est-plus-one-implies-true-segment`
(`main.tex:913–926`)**: if a candidate segment `q̄ ∈ S(a, b)` contains two distinct vertices `u ≠ v`
with `d_G^{δ^P}(u, Ĉ^P) = d_G^{δ^P}(v, Ĉ^P) = k + 1`, then `q̄` coincides with the true segment
`q`
of `p` between `a` and `b`. -/
theorem disjoint_paths_two_est_plus_one_eq_true_segment [Finite V]
    {G : SimpleGraph V} {C : Set V}
    (hC : IsModulator IsDisjointPaths G C) {s t : V} {p : G.Walk s t}
    (hp : IsShortestPath G p) {k : ℕ} (hecc : HasEccentricityLe G {x | x ∈ p.support} k)
    {a b : V} (ha : a ∈ p.support) (hb : b ∈ p.support)
    (haC : a ∈ cHat C s t) (hbC : b ∈ cHat C s t) (hdist_ab : G.dist s a ≤ G.dist s b)
    {q qbar : G.Walk a b} (hq_sp : IsShortestPath G q) (hq_sub : ∀ w ∈ q.support, w ∈ p.support)
    (hq_int : ∀ w ∈ q.support, w ≠ a → w ≠ b → w ∉ cHat C s t)
    (hqbar_sp : IsShortestPath G qbar)
    (hqbar_int : ∀ w ∈ qbar.support, w ≠ a → w ≠ b → w ∉ cHat C s t)
    {u v : V} (huv : u ≠ v) (hu : u ∈ qbar.support) (hv : v ∈ qbar.support)
    (hest_u : estDist G (deltaOfPath G p) u (cHat C s t) = (k + 1 : ℕ∞))
    (hest_v : estDist G (deltaOfPath G p) v (cHat C s t) = (k + 1 : ℕ∞)) :
    qbar = q := by
  classical
  have := Fintype.ofFinite V
  -- Helper: any two shortest `a`-`b` paths with identical supports are equal!
  have heq_of_supp : ∀ {w₁ w₂ : G.Walk a b}, IsShortestPath G w₁ → IsShortestPath G w₂ →
      (∀ z, z ∈ w₁.support ↔ z ∈ w₂.support) → w₁ = w₂ := by
    intro w₁ w₂ hw₁ hw₂ hsupp
    have hlen : w₁.length = w₂.length :=
      (isShortestPath_iff.mp hw₁).trans (isShortestPath_iff.mp hw₂).symm
    have hperm : w₁.support.Perm w₂.support :=
      (List.perm_ext_iff_of_nodup hw₁.isPath.support_nodup hw₂.isPath.support_nodup).mpr hsupp
    have hsp_eq : w₁.support = w₂.support :=
      hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => (lt_asymm h1 h2).elim)
        (hw₁.support_pairwise_dist_lt G) (hw₂.support_pairwise_dist_lt G)
    exact Walk.ext_support hsp_eq
  -- Helper: every `z ∈ p.support` strictly between `a` and `b` in `G.dist s` lies in `q.support`.
  have hmem_q_of_between : ∀ z ∈ p.support, G.dist s a < G.dist s z → G.dist s z < G.dist s b →
      z ∈ q.support := by
    intro z hz hlt1 hlt2
    have hlen_p : G.dist s a + G.dist a b = G.dist s b := by
      have hsub : [a, b].Sublist p.support := by
        have hne : a ≠ b := fun h => by subst h; omega
        have hb_drop : b ∈ (p.dropUntil a ha).support := by
          by_contra hnb
          have hsp := congrArg Walk.support (Walk.take_spec p ha)
          rw [Walk.support_append] at hsp
          have hbt : b ∈ (p.takeUntil a ha).support := by
            rw [← hsp, List.mem_append] at hb; exact hb.resolve_right (fun h =>
                hnb (List.mem_of_mem_tail h))
          have := Walk.length_takeUntil_le_length (p.takeUntil a ha) hbt
          rw [isShortestPath_iff.mp ((hp.takeUntil ha).takeUntil hbt),
            isShortestPath_iff.mp (hp.takeUntil ha)] at this
          omega
        have hsp := congrArg Walk.support (Walk.take_spec p ha)
        rw [← hsp, Walk.support_append, walk_support_eq_cons (p.dropUntil a ha)]
        have h1 : [a].Sublist (p.takeUntil a ha).support :=
          List.singleton_sublist.mpr (Walk.end_mem_support _)
        have h2 : [b].Sublist (p.dropUntil a ha).support.tail := List.singleton_sublist.mpr (by
          rw [walk_support_eq_cons] at hb_drop; exact (List.mem_cons.mp
            hb_drop).resolve_left hne.symm)
        simpa using h1.append h2
      exact hp.dist_add_dist_of_sublist_pair hsub
    have hab_len : q.length = G.dist s b - G.dist s a := by
      rw [isShortestPath_iff.mp hq_sp]; omega
    let S_seg := p.support.toFinset.filter fun w => G.dist s a ≤ G.dist s w ∧
      G.dist s w ≤ G.dist s b
    have hq_sub_S : q.support.toFinset ⊆ S_seg := fun w hw => by
      have hwq := List.mem_toFinset.mp hw
      have hwp := hq_sub w hwq
      refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hwp, ?_, ?_⟩
      · by_contra hlt; push Not at hlt
        have htri := SimpleGraph.Reachable.dist_triangle_left (p.takeUntil w hwp).reachable b
        have hq_len := congrArg Walk.length (Walk.take_spec q hwq)
        rw [Walk.length_append, isShortestPath_iff.mp (hq_sp.takeUntil hwq),
          isShortestPath_iff.mp (hq_sp.dropUntil hwq), isShortestPath_iff.mp hq_sp] at hq_len
        omega
      · by_contra hgt; push Not at hgt
        have htri := SimpleGraph.Reachable.dist_triangle_left (p.takeUntil a ha).reachable w
        have hq_len := congrArg Walk.length (Walk.take_spec q hwq)
        rw [Walk.length_append, isShortestPath_iff.mp (hq_sp.takeUntil hwq),
          isShortestPath_iff.mp (hq_sp.dropUntil hwq), isShortestPath_iff.mp hq_sp] at hq_len
        omega
    have hS_card : S_seg.card ≤ q.support.toFinset.card := by
      rw [List.toFinset_card_of_nodup hq_sp.isPath.support_nodup, Walk.length_support, hab_len]
      have hinj : Set.InjOn (G.dist s) (S_seg : Set V) := fun x hx y hy hxy =>
        eq_of_mem_support_shortest_of_dist_eq hp
          (List.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1)
          (List.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1) hxy
      have himg : S_seg.image (G.dist s) ⊆ Finset.Icc (G.dist s a) (G.dist s b) := by
        intro d hd; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hd
        exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hw).2
      calc S_seg.card = (S_seg.image (G.dist s)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc (G.dist s a) (G.dist s b)).card := Finset.card_le_card himg
        _ = G.dist s b + 1 - G.dist s a := Nat.card_Icc _ _
        _ = G.dist s b - G.dist s a + 1 := by omega
    have hEq := Finset.eq_of_subset_of_card_le hq_sub_S hS_card
    have hmemS : z ∈ S_seg := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hz, hlt1.le, hlt2.le⟩
    rw [← hEq] at hmemS
    exact List.mem_toFinset.mp hmemS
  -- Case `k = 0`: every vertex lies in `p.support`, so every internal vertex of `qbar` lies in `q`!
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hsub_q : ∀ z ∈ qbar.support, z ∈ q.support := by
      intro z hz
      by_cases hza : z = a
      · exact hza ▸ Walk.start_mem_support q
      · by_cases hzb : z = b
        · exact hzb ▸ Walk.end_mem_support q
        · have hzP : z ∈ p.support := by
            obtain ⟨x, hx, hdx⟩ := hasEccentricityLe_iff.mp hecc z
            have h0 : G.edist z x = 0 := le_antisymm hdx zero_le
            exact (SimpleGraph.edist_eq_zero_iff.mp h0) ▸ hx
          have hqbar_sum := congrArg Walk.length (Walk.take_spec qbar hz)
          rw [Walk.length_append, isShortestPath_iff.mp (hqbar_sp.takeUntil hz),
            isShortestPath_iff.mp (hqbar_sp.dropUntil hz),
            isShortestPath_iff.mp hqbar_sp] at hqbar_sum
          have hda : 0 < G.dist a z :=
            dist_pos_of_reachable_ne (qbar.takeUntil z hz).reachable (Ne.symm hza)
          have hdb : 0 < G.dist z b :=
            dist_pos_of_reachable_ne (qbar.dropUntil z hz).reachable hzb
          have hab_eq : G.dist s a + G.dist a b = G.dist s b := by
            by_cases hab : a = b
            · subst hab; simp
            · have hb_drop : b ∈ (p.dropUntil a ha).support := by
                by_contra hnb; have hsp := congrArg Walk.support (Walk.take_spec p ha)
                rw [Walk.support_append] at hsp
                have hbt : b ∈ (p.takeUntil a ha).support := by
                  rw [← hsp, List.mem_append] at hb; exact hb.resolve_right (fun h =>
                      hnb (List.mem_of_mem_tail h))
                have := Walk.length_takeUntil_le_length (p.takeUntil a ha) hbt
                rw [isShortestPath_iff.mp ((hp.takeUntil ha).takeUntil hbt),
                  isShortestPath_iff.mp (hp.takeUntil ha)] at this
                exact hab (eq_of_mem_support_shortest_of_dist_eq hp ha hb (by omega))
              have hsp := congrArg Walk.support (Walk.take_spec p ha)
              have hsub : [a, b].Sublist p.support := by
                rw [← hsp, Walk.support_append, walk_support_eq_cons (p.dropUntil a ha)]
                simpa using (List.singleton_sublist.mpr
                  (Walk.end_mem_support (p.takeUntil a ha))).append
                  (List.singleton_sublist.mpr
                    (by rw [walk_support_eq_cons] at hb_drop; exact (List.mem_cons.mp
                      hb_drop).resolve_left (Ne.symm hab)))
              exact hp.dist_add_dist_of_sublist_pair hsub
          have hlt1 : G.dist s a < G.dist s z := by
            by_contra hle; push Not at hle
            have h1 := SimpleGraph.Reachable.dist_triangle_left (p.takeUntil z hzP).reachable b
            omega
          have hlt2 : G.dist s z < G.dist s b := by
            by_contra hle; push Not at hle
            have h1 := SimpleGraph.Reachable.dist_triangle_left (p.takeUntil a ha).reachable z
            omega
          exact hmem_q_of_between z hzP hlt1 hlt2
    apply heq_of_supp hqbar_sp hq_sp
    intro z; constructor
    · exact hsub_q z
    · intro hz
      have hsub_fin : qbar.support.toFinset ⊆ q.support.toFinset := fun w hw =>
        List.mem_toFinset.mpr (hsub_q w (List.mem_toFinset.mp hw))
      have hcard_eq : q.support.toFinset.card ≤ qbar.support.toFinset.card := by
        rw [List.toFinset_card_of_nodup hq_sp.isPath.support_nodup,
          List.toFinset_card_of_nodup hqbar_sp.isPath.support_nodup,
          Walk.length_support, Walk.length_support, isShortestPath_iff.mp hq_sp,
            isShortestPath_iff.mp hqbar_sp]
      have hEq := Finset.eq_of_subset_of_card_le hsub_fin hcard_eq
      exact List.mem_toFinset.mp (by rw [hEq]; exact List.mem_toFinset.mpr hz)
  -- Case `k ≥ 1`:
  -- First, `estDist x = k + 1 ≥ 2` implies `G.dist a x ≥ 2` and `G.dist x b ≥ 2`, so `q.length =
  -- qbar.length ≥ 4`!
  have hdist_ge2 : ∀ x, estDist G (deltaOfPath G p) x (cHat C s t) = (k + 1 : ℕ∞) →
      x ∈ qbar.support → 2 ≤ G.dist a x ∧ 2 ≤ G.dist x b := by
    intro x hx hxq
    have h0a : deltaOfPath G p a = 0 := deltaOfPath_eq_zero_of_mem ha
    have h0b : deltaOfPath G p b = 0 := deltaOfPath_eq_zero_of_mem hb
    have h1a : (k + 1 : ℕ∞) ≤ G.edist x a := by
      rw [← hx]; simpa [h0a] using estDist_le_of_mem (G := G) (δ := deltaOfPath G p) (v := x) haC
    have h1b : (k + 1 : ℕ∞) ≤ G.edist x b := by
      rw [← hx]; simpa [h0b] using estDist_le_of_mem (G := G) (δ := deltaOfPath G p) (v := x) hbC
    rw [← SimpleGraph.Reachable.coe_dist_eq_edist (qbar.takeUntil x hxq).reachable.symm,
      SimpleGraph.dist_comm] at h1a
    rw [← SimpleGraph.Reachable.coe_dist_eq_edist (qbar.dropUntil x hxq).reachable] at h1b
    have hna : k + 1 ≤ G.dist a x := Nat.cast_le.mp h1a
    have hnb : k + 1 ≤ G.dist x b := Nat.cast_le.mp h1b
    omega
  have hlen_ge4 : 4 ≤ q.length := by
    have hq_len := congrArg Walk.length (Walk.take_spec qbar hu)
    rw [Walk.length_append, isShortestPath_iff.mp (hqbar_sp.takeUntil hu),
      isShortestPath_iff.mp (hqbar_sp.dropUntil hu), isShortestPath_iff.mp hqbar_sp,
      ← isShortestPath_iff.mp hq_sp] at hq_len
    have := hdist_ge2 u hest_u hu; omega
  have hqbar_len_ge4 : 4 ≤ qbar.length := by
    rw [isShortestPath_iff.mp hqbar_sp, ← isShortestPath_iff.mp hq_sp]; exact hlen_ge4
  -- Extract the internal subpaths `q_int : a₁ → b₁` and `qbar_int : a₂ → b₂` inside `H = G.induce
  -- Cᶜ`!
  let H := G.induce Cᶜ
  have hH_deg : ∀ x : ↥Cᶜ, H.degree x ≤ 2 :=
    (isDisjointPaths_iff_finite.mp (isModulator_iff.mp hC)).2
  have hH_acyc : H.IsAcyclic := (isDisjointPaths_iff_finite.mp (isModulator_iff.mp hC)).1
  cases hq0 : q with
  | nil => simp [hq0] at hlen_ge4
  | @cons _ a₁ _ haa1 q1 =>
    cases hq1r : q1.reverse with
    | nil =>
      have := Walk.length_reverse q1; rw [hq1r] at this
      rw [hq0, Walk.length_cons] at hlen_ge4; simp at this; omega
    | @cons _ b₁ _ hbb1 q_int_rev =>
      cases hqb0 : qbar with
      | nil => simp [hqb0] at hqbar_len_ge4
      | @cons _ a₂ _ haa2 qb1 =>
        cases hqb1r : qb1.reverse with
        | nil =>
          have := Walk.length_reverse qb1; rw [hqb1r] at this
          rw [hqb0, Walk.length_cons] at hqbar_len_ge4; simp at this; omega
        | @cons _ b₂ _ hbb2 qb_int_rev =>
          let q_int : G.Walk a₁ b₁ := q_int_rev.reverse
          let qb_int : G.Walk a₂ b₂ := qb_int_rev.reverse
          have hq1_eq : q1 = q_int.append (Walk.cons hbb1.symm Walk.nil) := by
            have := congrArg Walk.reverse hq1r; simpa [q_int, Walk.reverse_cons] using this
          have hqb1_eq : qb1 = qb_int.append (Walk.cons hbb2.symm Walk.nil) := by
            have := congrArg Walk.reverse hqb1r; simpa [qb_int, Walk.reverse_cons] using this
          have hqi_path : q_int.IsPath :=
            Walk.IsPath.of_append_left (hq1_eq ▸ Walk.IsPath.of_cons (hq0 ▸ hq_sp.isPath))
          have hqbi_path : qb_int.IsPath :=
            Walk.IsPath.of_append_left (hqb1_eq ▸ Walk.IsPath.of_cons (hqb0 ▸ hqbar_sp.isPath))
          have hqi_supp : ∀ w, w ∈ q_int.support ↔ w ∈ q.support ∧ w ≠ a ∧ w ≠ b := fun w => by
            have hnd := hq_sp.isPath.support_nodup
            rw [hq0, hq1_eq, Walk.support_cons, Walk.support_append] at hnd ⊢
            simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons,
              List.mem_append, List.not_mem_nil, or_false]
            constructor
            · intro hw
              refine ⟨Or.inr (Or.inl hw), ?_, ?_⟩
              · intro heq; subst heq
                exact (List.nodup_cons.mp hnd).1 (List.mem_append_left _ hw)
              · intro heq; subst heq
                have hdisj := (List.nodup_append.mp (List.nodup_cons.mp hnd).2).2.2
                exact hdisj w hw w (List.mem_singleton_self w) rfl
            · rintro ⟨rfl | hw | rfl, ha', hb'⟩
              · exact (ha' rfl).elim
              · exact hw
              · exact (hb' rfl).elim
          have hqbi_supp : ∀ w, w ∈ qb_int.support ↔ w ∈ qbar.support ∧ w ≠ a ∧ w ≠ b :=
            fun w => by
            have hnd := hqbar_sp.isPath.support_nodup
            rw [hqb0, hqb1_eq, Walk.support_cons, Walk.support_append] at hnd ⊢
            simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons,
              List.mem_append, List.not_mem_nil, or_false]
            constructor
            · intro hw
              refine ⟨Or.inr (Or.inl hw), ?_, ?_⟩
              · intro heq; subst heq
                exact (List.nodup_cons.mp hnd).1 (List.mem_append_left _ hw)
              · intro heq; subst heq
                have hdisj := (List.nodup_append.mp (List.nodup_cons.mp hnd).2).2.2
                exact hdisj w hw w (List.mem_singleton_self w) rfl
            · rintro ⟨rfl | hw | rfl, ha', hb'⟩
              · exact (ha' rfl).elim
              · exact hw
              · exact (hb' rfl).elim
          have hqi_C : ∀ w ∈ q_int.support, w ∉ C := fun w hw => by
            have h := (hqi_supp w).mp hw
            exact fun hc => hq_int w h.1 h.2.1 h.2.2 (mem_cHat_iff.mpr (Or.inl hc))
          have hqbi_C : ∀ w ∈ qb_int.support, w ∉ C := fun w hw => by
            have h := (hqbi_supp w).mp hw
            exact fun hc => hqbar_int w h.1 h.2.1 h.2.2 (mem_cHat_iff.mpr (Or.inl hc))
          -- Core step: for any `x ∈ qb_int.support` with `estDist x = k + 1`, its nearest vertex
          -- `x'` on `P`
          -- lies in `q_int.support ∩ qb_int.support`, and `G.dist x x' = k` (if `x ≠ x'`) with the
          -- walk
          -- from `x` to `x'` lying inside `qb_int`!
          have hnearest_on_both : ∀ x, x ∈ qbar.support →
            estDist G (deltaOfPath G p) x (cHat C s t) = (k + 1 : ℕ∞) →
              ∃ x' ∈ q_int.support, x' ∈ qb_int.support ∧ (x = x' ∨ G.dist x x' = k) := by
            intro x hxq hxe
            have hdx := hdist_ge2 x hxe hxq
            have hx_ne_a : x ≠ a := fun h => by subst h; simp at hdx
            have hx_ne_b : x ≠ b := fun h => by subst h; simp at hdx
            have hx_qbi : x ∈ qb_int.support := (hqbi_supp x).mpr ⟨hxq, hx_ne_a, hx_ne_b⟩
            have hx_ne_a2 : x ≠ a₂ := fun h => by
              subst h; have : G.dist a x ≤ 1 := by simpa using G.dist_le (Walk.cons haa2 Walk.nil)
              omega
            have hx_ne_b2 : x ≠ b₂ := fun h => by
              subst h; have : G.dist x b ≤ 1 := by
                simpa using G.dist_le (Walk.cons hbb2.symm Walk.nil)
              omega
            obtain ⟨x', hx'_fin, hx'_min⟩ :=
              p.support.toFinset.exists_min_image (fun z => G.edist x z) ⟨s, by simp⟩
            have hx'P : x' ∈ p.support := List.mem_toFinset.mp hx'_fin
            have hdx' : G.edist x x' = edistSet G x {z | z ∈ p.support} := by
              rw [edistSet_eq_iInf]
              have hm : x' ∈ {z | z ∈ p.support} := hx'P
              exact le_antisymm
                (le_iInf fun z => le_iInf fun hz => hx'_min z (List.mem_toFinset.mpr hz))
                (biInf_le (fun z => G.edist x z) hm)
            have hbet :=
                disjoint_paths_est_plus_one_sat_same_segment hp hecc ha hb haC hbC hdist_ab
                  hqbar_sp hxq hx'P hdx' hxe
            have hx'_q : x' ∈ q.support := hmem_q_of_between x' hx'P hbet.1 hbet.2
            have hx'_qi : x' ∈ q_int.support :=
              (hqi_supp x').mpr ⟨hx'_q, fun h => by rw [h] at hbet; omega,
              fun h => by rw [h] at hbet; omega⟩
            by_cases hxx' : x = x'
            · exact ⟨x', hx'_qi, hxx' ▸ hx_qbi, Or.inl hxx'⟩
            · have hest_ge : (k + 1 : ℕ∞) ≤ estDist G (deltaOfPath G p) x (cHat C s t) :=
              le_of_eq hxe.symm
              rcases disjoint_paths_distance_to_mesp hC hp hecc hx'P hdx' hest_ge with heq | ⟨hd_eq,
                _⟩
              · exact (hxx' heq.symm).elim
              · -- Take a shortest walk `r : G.Walk x x'` of length `k` avoiding `cHat`; in `H`,
                -- `r` must follow `qb_int`!
                have hreach : G.Reachable x x' := by
                  have hle : G.edist x x' ≤ k := hdx'.trans_le (by
                    obtain ⟨z, hz, hdz⟩ := hasEccentricityLe_iff.mp hecc x
                    rw [edistSet_eq_iInf]
                    exact (biInf_le (fun y => G.edist x y) hz).trans hdz)
                  exact SimpleGraph.edist_ne_top_iff_reachable.mp
                    (ne_top_of_le_ne_top (by simp) hle)
                obtain ⟨r, hr_len⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist hreach
                have hr_k : r.length = k := by rw [hr_len, SimpleGraph.dist_comm]; exact hd_eq
                have hr_avoid : ∀ w ∈ r.support, w ∉ cHat C s t :=
                  walk_to_path_avoids_cHat hx'P r (le_of_eq hr_k)
                    (by rw [hxe]; exact_mod_cast Nat.lt_succ_self k)
                have hr_path : r.IsPath := (isShortestPath_iff.mpr hr_len).isPath
                -- Prove by induction along `r` that every vertex of `r` lies in `qb_int.support`!
                have hr_in_qbi : ∀ w ∈ r.support, w ∈ qb_int.support := by
                  suffices ∀ (m : ℕ) (w : V) (hw : w ∈ r.support), (r.takeUntil w hw).length = m →
                      w ∈ qb_int.support ∧
                      (w ≠ x' → w ≠ a₂ ∧ w ≠ b₂) by
                    intro w hw; exact (this _ w hw rfl).1
                  intro m; induction m with
                  | zero =>
                    intro w hw hlen0
                    have hwx : w = x := by
                      cases ht : r.takeUntil w hw with
                      | nil => rfl
                      | cons _ _ => simp [ht] at hlen0
                    subst hwx; exact ⟨hx_qbi, fun _ => ⟨hx_ne_a2, hx_ne_b2⟩⟩
                  | succ m ih =>
                    intro w hw hlen_s
                    let htk := r.takeUntil w hw
                    have hlen_rv : htk.length = m + 1 := hlen_s
                    cases htr : htk.reverse with
                    | nil =>
                      have := Walk.length_reverse htk; rw [htr] at this; simp at this; omega
                    | @cons _ prev _ hwprev r_prev_rev =>
                      have hprev_r : prev ∈ r.support := Walk.support_takeUntil_subset_support r hw
                        (by have : prev ∈ htk.reverse.support := by rw [htr]; simp
                            simpa [Walk.support_reverse] using this)
                      have hprev_len : (r.takeUntil prev hprev_r).length = m := by
                        have hrev_len : r_prev_rev.length = m := by
                          have := Walk.length_reverse htk; rw [htr] at this; simp at this; omega
                        have hle1 : (r.takeUntil prev hprev_r).length ≤ m := by
                          have := (isShortestPath_iff.mpr hr_len).takeUntil hprev_r
                          have h2 : G.dist x prev ≤ r_prev_rev.reverse.length :=
                            G.dist_le r_prev_rev.reverse
                          rw [← isShortestPath_iff.mp this, Walk.length_reverse,
                            hrev_len] at h2; exact h2
                        have hge1 : m ≤ (r.takeUntil prev hprev_r).length := by
                          have htri := SimpleGraph.Reachable.dist_triangle_left
                            (r.takeUntil prev hprev_r).reachable w
                          have h1 : G.dist prev w ≤ 1 := by
                            simpa using G.dist_le (Walk.cons hwprev.symm Walk.nil)
                          have h2 := isShortestPath_iff.mp ((isShortestPath_iff.mpr
                            hr_len).takeUntil hw)
                          have h3 := isShortestPath_iff.mp ((isShortestPath_iff.mpr
                            hr_len).takeUntil hprev_r)
                          rw [← h2, ← h3] at htri; omega
                        omega
                      obtain ⟨hprev_qbi, hprev_int⟩ := ih prev hprev_r hprev_len
                      have hprev_ne_x' : prev ≠ x' := by
                        intro heq; subst heq
                        have h2 := isShortestPath_iff.mp ((isShortestPath_iff.mpr
                          hr_len).takeUntil hprev_r)
                        rw [hprev_len, ← hr_len] at h2
                        have h3 := Walk.length_takeUntil_le_length r hw; omega
                      obtain ⟨hprev_ne_a2, hprev_ne_b2⟩ := hprev_int hprev_ne_x'
                      have hw_qbi : w ∈ qb_int.support := by
                        let htk2 := qb_int.takeUntil prev hprev_qbi
                        let hdr2 := qb_int.dropUntil prev hprev_qbi
                        cases htr2 : htk2.reverse with
                        | nil =>
                          exact (hprev_ne_a2 (walk_eq_of_length_zero
                            (by rw [← Walk.length_reverse, htr2]; rfl)).symm).elim
                        | @cons _ z₁ _ hpz1 _ =>
                          cases hdp2 : hdr2 with
                          | nil =>
                            exact (hprev_ne_b2 (walk_eq_of_length_zero (p := hdr2)
                              (by rw [hdp2]; rfl))).elim
                          | @cons _ z₂ _ hpz2 _ =>
                            have hz1_in : z₁ ∈ qb_int.support :=
                              Walk.support_takeUntil_subset_support qb_int hprev_qbi
                              (by have : z₁ ∈ htk2.reverse.support := by rw [htr2]; simp
                                  simpa [Walk.support_reverse] using this)
                            have hz2_in : z₂ ∈ qb_int.support :=
                              Walk.support_dropUntil_subset_support qb_int hprev_qbi
                                (show z₂ ∈ hdr2.support by rw [hdp2]; simp)
                            have hz12 : z₁ ≠ z₂ := by
                              intro heq; subst heq
                              have hnd := hqbi_path.support_nodup
                              have hsp := congrArg Walk.support (Walk.take_spec qb_int hprev_qbi)
                              rw [Walk.support_append] at hsp; rw [← hsp] at hnd
                              exact (List.nodup_append.mp hnd).2.2 z₁
                                (by have : z₁ ∈ htk2.reverse.support := by rw [htr2]; simp
                                    simpa [Walk.support_reverse] using this)
                                z₁ (show z₁ ∈ hdr2.support.tail by rw [hdp2]; simp) rfl
                            by_contra hw_not
                            have hwz1 : w ≠ z₁ := fun h => hw_not (h ▸ hz1_in)
                            have hwz2 : w ≠ z₂ := fun h => hw_not (h ▸ hz2_in)
                            have hsub : ({⟨z₁, hqbi_C z₁ hz1_in⟩, ⟨z₂, hqbi_C z₂ hz2_in⟩,
                                ⟨w, fun hc => hr_avoid w hw (mem_cHat_iff.mpr (Or.inl hc))⟩} :
                                Finset ↥Cᶜ) ⊆
                                H.neighborFinset ⟨prev, hqbi_C prev hprev_qbi⟩ := fun z hz => by
                              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                              rw [mem_neighborFinset]
                              rcases hz with rfl | rfl | rfl
                              · exact hpz1
                              · exact hpz2
                              · exact hwprev.symm
                            have hc3 : ({⟨z₁, hqbi_C z₁ hz1_in⟩, ⟨z₂, hqbi_C z₂ hz2_in⟩,
                                ⟨w, fun hc => hr_avoid w hw (mem_cHat_iff.mpr (Or.inl hc))⟩} :
                                Finset ↥Cᶜ).card = 3 := by
                              rw [Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, hz12,
                                hwz1.symm]),
                                Finset.card_pair (by simp [Subtype.ext_iff, hwz2.symm])]
                            have h3 : 3 ≤ H.degree ⟨prev, hqbi_C prev hprev_qbi⟩ := by
                              rw [← card_neighborFinset_eq_degree,
                                ← hc3]; exact Finset.card_le_card hsub
                            have := hH_deg ⟨prev, hqbi_C prev hprev_qbi⟩; omega
                      refine ⟨hw_qbi, fun hwx' => ⟨?_, ?_⟩⟩
                      · intro hwa2; subst hwa2
                        have hlt_k : G.dist x w < k := by
                          have h1 := isShortestPath_iff.mp ((isShortestPath_iff.mpr
                            hr_len).takeUntil hw)
                          have hlen_lt : (r.takeUntil w hw).length < r.length := by
                            have hle := Walk.length_takeUntil_le_length r hw
                            have hne : (r.takeUntil w hw).length ≠ r.length := fun heq => by
                              have hdrop_len : (r.dropUntil w hw).length = 0 := by
                                have := congrArg Walk.length (Walk.take_spec r hw)
                                rw [Walk.length_append] at this; omega
                              cases hd : r.dropUntil w hw with
                              | nil => exact hwx' rfl
                              | cons _ _ => simp [hd] at hdrop_len
                            omega
                          omega
                        have htri := SimpleGraph.Reachable.dist_triangle_left
                          (r.takeUntil w hw).reachable a
                        have h1 : G.dist w a ≤ 1 := by
                          simpa using G.dist_le (Walk.cons haa2.symm Walk.nil)
                        have h0a : deltaOfPath G p a = 0 := deltaOfPath_eq_zero_of_mem ha
                        have hle_a : (k + 1 : ℕ∞) ≤ G.edist x a := by
                          rw [← hxe]; simpa [h0a] using estDist_le_of_mem (G := G) (δ :=
                            deltaOfPath G p) (v := x) haC
                        rw [← SimpleGraph.Reachable.coe_dist_eq_edist
                          (qbar.takeUntil x hxq).reachable.symm] at hle_a
                        have : k + 1 ≤ G.dist x a := Nat.cast_le.mp hle_a
                        omega
                      · intro hwb2; subst hwb2
                        have hlt_k : G.dist x w < k := by
                          have h1 := isShortestPath_iff.mp ((isShortestPath_iff.mpr
                            hr_len).takeUntil hw)
                          have hlen_lt : (r.takeUntil w hw).length < r.length := by
                            have hle := Walk.length_takeUntil_le_length r hw
                            have hne : (r.takeUntil w hw).length ≠ r.length := fun heq => by
                              have hdrop_len : (r.dropUntil w hw).length = 0 := by
                                have := congrArg Walk.length (Walk.take_spec r hw)
                                rw [Walk.length_append] at this; omega
                              cases hd : r.dropUntil w hw with
                              | nil => exact hwx' rfl
                              | cons _ _ => simp [hd] at hdrop_len
                            omega
                          omega
                        have htri := SimpleGraph.Reachable.dist_triangle_left
                          (r.takeUntil w hw).reachable b
                        have h1 : G.dist w b ≤ 1 := by
                          simpa using G.dist_le (Walk.cons hbb2.symm Walk.nil)
                        have h0b : deltaOfPath G p b = 0 := deltaOfPath_eq_zero_of_mem hb
                        have hle_b : (k + 1 : ℕ∞) ≤ G.edist x b := by
                          rw [← hxe]; simpa [h0b] using estDist_le_of_mem (G := G) (δ :=
                            deltaOfPath G p) (v := x) hbC
                        rw [← SimpleGraph.Reachable.coe_dist_eq_edist
                          (qbar.dropUntil x hxq).reachable] at hle_b
                        have : k + 1 ≤ G.dist x b := Nat.cast_le.mp hle_b
                        omega
                exact ⟨x', hx'_qi, hr_in_qbi x' (Walk.end_mem_support r),
                  Or.inr (SimpleGraph.dist_comm (u := x) (v := x') ▸ hd_eq)⟩
          -- Now `q_int ∩ qb_int` is nonempty (contains `u'` and `v'`)!
          obtain ⟨u', hu'_qi, hu'_qbi, hu'_d⟩ := hnearest_on_both u hu hest_u
          obtain ⟨v', hv'_qi, hv'_qbi, hv'_d⟩ := hnearest_on_both v hv hest_v
          let I : Finset V := q_int.support.toFinset.filter fun w => w ∈ qb_int.support
          have hI_ne : I.Nonempty :=
            ⟨u', Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu'_qi, hu'_qbi⟩⟩
          obtain ⟨w_min, hw_min_m, hw_min_le⟩ := I.exists_min_image (G.dist a) hI_ne
          obtain ⟨w_max, hw_max_m, hw_max_ge⟩ := I.exists_max_image (G.dist a) hI_ne
          have hw_min_qi : w_min ∈ q_int.support :=
            List.mem_toFinset.mp (Finset.mem_filter.mp hw_min_m).1
          have hw_min_qbi : w_min ∈ qb_int.support := (Finset.mem_filter.mp hw_min_m).2
          have hw_max_qi : w_max ∈ q_int.support :=
            List.mem_toFinset.mp (Finset.mem_filter.mp hw_max_m).1
          have hw_max_qbi : w_max ∈ qb_int.support := (Finset.mem_filter.mp hw_max_m).2
          have hda1 : G.dist a a₁ = 1 := by
            have := hq_sp.dist_getVert (show 1 ≤ q.length by omega); simpa [hq0] using this
          have hda2 : G.dist a a₂ = 1 := by
            have := hqbar_sp.dist_getVert (show 1 ≤ qbar.length by omega); simpa [hqb0] using this
          have hdb1 : G.dist a b₁ = q.length - 1 := by
            have h1 := hq_sp.dist_getVert (show q.length - 1 ≤ q.length by omega)
            have hgb : q.getVert (q.length - 1) = b₁ := by
              have hrev := Walk.getVert_reverse q 1
              have hqr : q.reverse =
                  Walk.cons hbb1 (q_int_rev.append (Walk.cons haa1.symm Walk.nil)) := by
                rw [hq0, Walk.reverse_cons, hq1r, Walk.cons_append]
              have hrev1 : q.reverse.getVert 1 = b₁ := by
                rw [hqr, Walk.getVert_cons_succ, Walk.getVert_zero]
              simpa [hrev1] using hrev.symm
            rwa [hgb] at h1
          have hdb2 : G.dist a b₂ = q.length - 1 := by
            have h1 := hqbar_sp.dist_getVert (show qbar.length - 1 ≤ qbar.length by omega)
            have hgb : qbar.getVert (qbar.length - 1) = b₂ := by
              have hrev := Walk.getVert_reverse qbar 1
              have hqr : qbar.reverse =
                  Walk.cons hbb2 (qb_int_rev.append (Walk.cons haa2.symm Walk.nil)) := by
                rw [hqb0, Walk.reverse_cons, hqb1r, Walk.cons_append]
              have hrev1 : qbar.reverse.getVert 1 = b₂ := by
                rw [hqr, Walk.getVert_cons_succ, Walk.getVert_zero]
              simpa [hrev1] using hrev.symm
            rw [hgb, isShortestPath_iff.mp hqbar_sp, ← isShortestPath_iff.mp hq_sp] at h1; exact h1
          have hsingleton_contra : ∀ z ∈ I, (∀ w ∈ I, w = z) →
              (z = a₁ ∨ z = b₁) → False := fun z hz hall hz_end => by
            have hu'z : u' = z :=
              hall u' (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu'_qi, hu'_qbi⟩)
            have hv'z : v' = z :=
              hall v' (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv'_qi, hv'_qbi⟩)
            have hdz_le1 : G.dist a z ≤ 1 ∨ G.dist z b ≤ 1 := by
              rcases hz_end with rfl | rfl
              · exact Or.inl (le_of_eq hda1)
              · exact Or.inr (by simpa using G.dist_le (Walk.cons hbb1.symm Walk.nil))
            have huz_ne : u ≠ z := by
              intro h; subst h
              have := hdist_ge2 u hest_u hu; omega
            have hvz_ne : v ≠ z := by
              intro h; subst h
              have := hdist_ge2 v hest_v hv; omega
            have hduz : G.dist u z = k := (hu'_d.resolve_left (hu'z ▸ huz_ne)) |> (hu'z ▸ ·)
            have hdvz : G.dist v z = k := (hv'_d.resolve_left (hv'z ▸ hvz_ne)) |> (hv'z ▸ ·)
            have hzq : z ∈ qbar.support := ((hqbi_supp z).mp (Finset.mem_filter.mp hz).2).1
            have hqbar_u := congrArg Walk.length (Walk.take_spec qbar hu)
            have hqbar_v := congrArg Walk.length (Walk.take_spec qbar hv)
            have hqbar_z := congrArg Walk.length (Walk.take_spec qbar hzq)
            rw [Walk.length_append, isShortestPath_iff.mp (hqbar_sp.takeUntil hu),
              isShortestPath_iff.mp (hqbar_sp.dropUntil hu),
                isShortestPath_iff.mp hqbar_sp] at hqbar_u
            rw [Walk.length_append, isShortestPath_iff.mp (hqbar_sp.takeUntil hv),
              isShortestPath_iff.mp (hqbar_sp.dropUntil hv),
                isShortestPath_iff.mp hqbar_sp] at hqbar_v
            rw [Walk.length_append, isShortestPath_iff.mp (hqbar_sp.takeUntil hzq),
              isShortestPath_iff.mp (hqbar_sp.dropUntil hzq),
                isShortestPath_iff.mp hqbar_sp] at hqbar_z
            have hsame_dist : G.dist a u = G.dist a v := by
              rcases hz_end with rfl | rfl
              · -- `z = a₁`: `G.dist a z = 1`, and `G.dist a u ≥ 2`, `G.dist a v ≥ 2`,
                -- so `z` precedes both `u` and `v` on `qbar`!
                have hdu_a : G.dist a u = 1 + k := by
                  have hu_ge : 2 ≤ G.dist a u := (hdist_ge2 u hest_u hu).1
                  have hsub_au : [z, u].Sublist qbar.support := by
                    have hdrop_u : u ∈ (qbar.dropUntil z hzq).support := by
                      by_contra hnd_u; have hsp := congrArg Walk.support (Walk.take_spec qbar hzq)
                      rw [Walk.support_append] at hsp
                      have hut : u ∈ (qbar.takeUntil z hzq).support := by
                        rw [← hsp, List.mem_append] at hu; exact hu.resolve_right (fun h =>
                            hnd_u (List.mem_of_mem_tail h))
                      have := Walk.length_takeUntil_le_length (qbar.takeUntil z hzq) hut
                      rw [isShortestPath_iff.mp ((hqbar_sp.takeUntil hzq).takeUntil hut),
                        isShortestPath_iff.mp (hqbar_sp.takeUntil hzq)] at this
                      omega
                    have hsp := congrArg Walk.support (Walk.take_spec qbar hzq)
                    rw [← hsp, Walk.support_append, walk_support_eq_cons (qbar.dropUntil z hzq)]
                    simpa using (List.singleton_sublist.mpr (Walk.end_mem_support _)).append
                      (List.singleton_sublist.mpr
                        (by rw [walk_support_eq_cons] at hdrop_u; exact (List.mem_cons.mp
                          hdrop_u).resolve_left huz_ne))
                  have := hqbar_sp.dist_add_dist_of_sublist_pair hsub_au
                  rw [hda1, SimpleGraph.dist_comm (u := z) (v := u), hduz] at this; exact this.symm
                have hdv_a : G.dist a v = 1 + k := by
                  have hv_ge : 2 ≤ G.dist a v := (hdist_ge2 v hest_v hv).1
                  have hsub_av : [z, v].Sublist qbar.support := by
                    have hdrop_v : v ∈ (qbar.dropUntil z hzq).support := by
                      by_contra hnd_v; have hsp := congrArg Walk.support (Walk.take_spec qbar hzq)
                      rw [Walk.support_append] at hsp
                      have hvt : v ∈ (qbar.takeUntil z hzq).support := by
                        rw [← hsp, List.mem_append] at hv; exact hv.resolve_right (fun h =>
                            hnd_v (List.mem_of_mem_tail h))
                      have := Walk.length_takeUntil_le_length (qbar.takeUntil z hzq) hvt
                      rw [isShortestPath_iff.mp ((hqbar_sp.takeUntil hzq).takeUntil hvt),
                        isShortestPath_iff.mp (hqbar_sp.takeUntil hzq)] at this
                      omega
                    have hsp := congrArg Walk.support (Walk.take_spec qbar hzq)
                    rw [← hsp, Walk.support_append, walk_support_eq_cons (qbar.dropUntil z hzq)]
                    simpa using (List.singleton_sublist.mpr (Walk.end_mem_support _)).append
                      (List.singleton_sublist.mpr
                        (by rw [walk_support_eq_cons] at hdrop_v; exact (List.mem_cons.mp
                          hdrop_v).resolve_left hvz_ne))
                  have := hqbar_sp.dist_add_dist_of_sublist_pair hsub_av
                  rw [hda1, SimpleGraph.dist_comm (u := z) (v := v), hdvz] at this; exact this.symm
                omega
              · -- `z = b₁`: `G.dist a z = q.length - 1`,
                -- so both `u` and `v` precede `z` on `qbar`!
                have hdu_b : G.dist a u + k = q.length - 1 := by
                  have hu_ge : 2 ≤ G.dist u b := (hdist_ge2 u hest_u hu).2
                  have hsub_ub : [u, z].Sublist qbar.support := by
                    have hdrop_b : z ∈ (qbar.dropUntil u hu).support := by
                      by_contra hnd_b; have hsp := congrArg Walk.support (Walk.take_spec qbar hu)
                      rw [Walk.support_append] at hsp
                      have hbt : z ∈ (qbar.takeUntil u hu).support := by
                        rw [← hsp, List.mem_append] at hzq; exact hzq.resolve_right (fun h =>
                            hnd_b (List.mem_of_mem_tail h))
                      have := Walk.length_takeUntil_le_length (qbar.takeUntil u hu) hbt
                      rw [isShortestPath_iff.mp ((hqbar_sp.takeUntil hu).takeUntil hbt),
                        isShortestPath_iff.mp (hqbar_sp.takeUntil hu)] at this
                      omega
                    have hsp := congrArg Walk.support (Walk.take_spec qbar hu)
                    rw [← hsp, Walk.support_append, walk_support_eq_cons (qbar.dropUntil u hu)]
                    simpa using (List.singleton_sublist.mpr (Walk.end_mem_support _)).append
                      (List.singleton_sublist.mpr
                        (by rw [walk_support_eq_cons] at hdrop_b; exact (List.mem_cons.mp
                          hdrop_b).resolve_left huz_ne.symm))
                  have := hqbar_sp.dist_add_dist_of_sublist_pair hsub_ub
                  rw [hduz, hdb1] at this; exact this
                have hdv_b : G.dist a v + k = q.length - 1 := by
                  have hv_ge : 2 ≤ G.dist v b := (hdist_ge2 v hest_v hv).2
                  have hsub_vb : [v, z].Sublist qbar.support := by
                    have hdrop_b : z ∈ (qbar.dropUntil v hv).support := by
                      by_contra hnd_b; have hsp := congrArg Walk.support (Walk.take_spec qbar hv)
                      rw [Walk.support_append] at hsp
                      have hbt : z ∈ (qbar.takeUntil v hv).support := by
                        rw [← hsp, List.mem_append] at hzq; exact hzq.resolve_right (fun h =>
                            hnd_b (List.mem_of_mem_tail h))
                      have := Walk.length_takeUntil_le_length (qbar.takeUntil v hv) hbt
                      rw [isShortestPath_iff.mp ((hqbar_sp.takeUntil hv).takeUntil hbt),
                        isShortestPath_iff.mp (hqbar_sp.takeUntil hv)] at this
                      omega
                    have hsp := congrArg Walk.support (Walk.take_spec qbar hv)
                    rw [← hsp, Walk.support_append, walk_support_eq_cons (qbar.dropUntil v hv)]
                    simpa using (List.singleton_sublist.mpr (Walk.end_mem_support _)).append
                      (List.singleton_sublist.mpr
                        (by rw [walk_support_eq_cons] at hdrop_b; exact (List.mem_cons.mp
                          hdrop_b).resolve_left hvz_ne.symm))
                  have := hqbar_sp.dist_add_dist_of_sublist_pair hsub_vb
                  rw [hdvz, hdb1] at this; exact this
                omega
            exact huv (eq_of_mem_support_shortest_of_dist_eq hqbar_sp hu hv hsame_dist)
          -- Now analyze `w_min` and `w_max`:
          have hw_min_eq : w_min = a₁ := by
            by_contra hne_a1
            by_cases hwb1 : w_min = b₁
            · exact (hsingleton_contra b₁ (hwb1 ▸ hw_min_m) (fun w hw => by
                have h1 : G.dist a b₁ ≤ G.dist a w := hwb1 ▸ hw_min_le w hw
                have h2 : G.dist a w ≤ G.dist a b₁ := by
                  have hwq := ((hqi_supp w).mp (List.mem_toFinset.mp (Finset.mem_filter.mp hw).1)).1
                  have hw_ne_b : w ≠ b :=
                    ((hqi_supp w).mp (List.mem_toFinset.mp (Finset.mem_filter.mp hw).1)).2.2
                  have hlt : G.dist a w < q.length := by
                    rw [← isShortestPath_iff.mp (hq_sp.takeUntil hwq)]
                    have hne_l : (q.takeUntil w hwq).length ≠ q.length := fun h => by
                      cases hd : q.dropUntil w hwq with
                      | nil => exact hw_ne_b rfl
                      | cons _ _ =>
                        have := congrArg Walk.length (Walk.take_spec q hwq)
                        rw [Walk.length_append, hd] at this; simp at this; omega
                    have := Walk.length_takeUntil_le_length q hwq; omega
                  omega
                exact eq_of_mem_support_shortest_of_dist_eq hq_sp
                  ((hqi_supp w).mp (List.mem_toFinset.mp (Finset.mem_filter.mp hw).1)).1
                  ((hqi_supp b₁).mp (Walk.end_mem_support q_int)).1 (le_antisymm h2 h1))
                    (Or.inr rfl)).elim
            · have hne_a2 : w_min ≠ a₂ :=
                fun h => hne_a1 (eq_of_mem_support_shortest_of_dist_eq hq_sp
                ((hqi_supp w_min).mp hw_min_qi).1 ((hqi_supp a₁).mp
                  (Walk.start_mem_support q_int)).1
                (by rw [h, hda2, hda1]))
              let htk1 := q_int.takeUntil w_min hw_min_qi
              let hdr1 := q_int.dropUntil w_min hw_min_qi
              let htk2 := qb_int.takeUntil w_min hw_min_qbi
              cases htr1 : htk1.reverse with
              | nil =>
                exact hne_a1 (walk_eq_of_length_zero
                  (by rw [← Walk.length_reverse, htr1]; rfl)).symm
              | @cons _ z₁ _ hz1 _ =>
                cases hdp1 : hdr1 with
                | nil => exact hwb1 (walk_eq_of_length_zero (p := hdr1) (by rw [hdp1]; rfl))
                | @cons _ z₃ _ hz3 _ =>
                  cases htr2 : htk2.reverse with
                  | nil =>
                    exact hne_a2 (walk_eq_of_length_zero
                      (by rw [← Walk.length_reverse, htr2]; rfl)).symm
                  | @cons _ z₂ _ hz2 _ =>
                    have hz1_qi : z₁ ∈ q_int.support :=
                      Walk.support_takeUntil_subset_support q_int hw_min_qi
                      (by have : z₁ ∈ htk1.reverse.support := by rw [htr1]; simp
                          simpa [Walk.support_reverse] using this)
                    have hz3_qi : z₃ ∈ q_int.support :=
                      Walk.support_dropUntil_subset_support q_int hw_min_qi
                        (show z₃ ∈ hdr1.support by rw [hdp1]; simp)
                    have hz2_qbi : z₂ ∈ qb_int.support :=
                      Walk.support_takeUntil_subset_support qb_int hw_min_qbi
                      (by have : z₂ ∈ htk2.reverse.support := by rw [htr2]; simp
                          simpa [Walk.support_reverse] using this)
                    have hdz1 : G.dist a z₁ < G.dist a w_min := by
                      have hsub : [z₁, w_min].Sublist q.support := by
                        have hsp := congrArg Walk.support (Walk.take_spec q_int hw_min_qi)
                        have hsub_qi : [z₁, w_min].Sublist q_int.support := by
                          rw [← hsp, Walk.support_append]
                          have hrsub : [w_min, z₁].Sublist htk1.reverse.support := by
                            rw [htr1, Walk.support_cons, walk_support_eq_cons]
                            exact List.Sublist.cons_cons w_min (List.Sublist.cons_cons z₁
                              (List.nil_sublist _))
                          have := hrsub.reverse; simpa [Walk.support_reverse] using this.trans
                            (List.sublist_append_left _ _)
                        have hsub_q1 : q_int.support.Sublist q1.support := by
                          rw [hq1_eq, Walk.support_append]; exact List.sublist_append_left _ _
                        rw [hq0, Walk.support_cons]; exact List.Sublist.cons a (hsub_qi.trans
                          hsub_q1)
                      have := hq_sp.dist_add_dist_of_sublist_pair hsub
                      have hpos := dist_pos_of_reachable_ne hz1.symm.reachable hz1.ne.symm; omega
                    have hdz3 : G.dist a w_min < G.dist a z₃ := by
                      have hsub : [w_min, z₃].Sublist q.support := by
                        have hsp : htk1.support ++ hdr1.support.tail = q_int.support := by
                          rw [← Walk.support_append]
                          exact congrArg Walk.support (Walk.take_spec q_int hw_min_qi)
                        have hsub_qi : [w_min, z₃].Sublist q_int.support := by
                          rw [← hsp, hdp1, Walk.support_cons, List.tail_cons]
                          simpa using (List.singleton_sublist.mpr
                            (Walk.end_mem_support htk1)).append
                            (List.singleton_sublist.mpr (Walk.start_mem_support _))
                        have hsub_q1 : q_int.support.Sublist q1.support := by
                          rw [hq1_eq, Walk.support_append]; exact List.sublist_append_left _ _
                        rw [hq0, Walk.support_cons]; exact List.Sublist.cons a (hsub_qi.trans
                          hsub_q1)
                      have := hq_sp.dist_add_dist_of_sublist_pair hsub
                      have hpos := dist_pos_of_reachable_ne hz3.reachable hz3.ne; omega
                    have hdz2 : G.dist a z₂ < G.dist a w_min := by
                      have hsub : [z₂, w_min].Sublist qbar.support := by
                        have hsp := congrArg Walk.support (Walk.take_spec qb_int hw_min_qbi)
                        have hsub_qbi : [z₂, w_min].Sublist qb_int.support := by
                          rw [← hsp, Walk.support_append]
                          have hrsub : [w_min, z₂].Sublist htk2.reverse.support := by
                            rw [htr2, Walk.support_cons, walk_support_eq_cons]
                            exact List.Sublist.cons_cons w_min (List.Sublist.cons_cons z₂
                              (List.nil_sublist _))
                          have := hrsub.reverse; simpa [Walk.support_reverse] using this.trans
                            (List.sublist_append_left _ _)
                        have hsub_qb1 : qb_int.support.Sublist qb1.support := by
                          rw [hqb1_eq, Walk.support_append]; exact List.sublist_append_left _ _
                        rw [hqb0, Walk.support_cons]; exact List.Sublist.cons a (hsub_qbi.trans
                          hsub_qb1)
                      have := hqbar_sp.dist_add_dist_of_sublist_pair hsub
                      have hpos := dist_pos_of_reachable_ne hz2.symm.reachable hz2.ne.symm; omega
                    have hz12 : z₁ ≠ z₂ := fun heq => by
                      have hmem : z₁ ∈ I :=
                        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hz1_qi, heq ▸ hz2_qbi⟩
                      have := hw_min_le z₁ hmem; omega
                    have hz13 : z₁ ≠ z₃ := fun heq => by subst heq; omega
                    have hz23 : z₂ ≠ z₃ := fun heq => by subst heq; omega
                    have hsub : ({⟨z₁, hqi_C z₁ hz1_qi⟩, ⟨z₂, hqbi_C z₂ hz2_qbi⟩,
                        ⟨z₃, hqi_C z₃ hz3_qi⟩} : Finset ↥Cᶜ) ⊆
                        H.neighborFinset ⟨w_min, hqi_C w_min hw_min_qi⟩ := fun z hz => by
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                      rw [mem_neighborFinset]; rcases hz with rfl | rfl | rfl <;> assumption
                    have hc3 : ({⟨z₁, hqi_C z₁ hz1_qi⟩, ⟨z₂, hqbi_C z₂ hz2_qbi⟩,
                        ⟨z₃, hqi_C z₃ hz3_qi⟩} : Finset ↥Cᶜ).card = 3 := by
                      rw [Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, hz12, hz13]),
                        Finset.card_pair (by simp [Subtype.ext_iff, hz23])]
                    have h3 : 3 ≤ H.degree ⟨w_min, hqi_C w_min hw_min_qi⟩ := by
                      rw [← card_neighborFinset_eq_degree, ← hc3]; exact Finset.card_le_card hsub
                    have := hH_deg ⟨w_min, hqi_C w_min hw_min_qi⟩; omega
          have hw_max_eq : w_max = b₁ := by
            by_contra hne_b1
            by_cases hwa1 : w_max = a₁
            · exact (hsingleton_contra a₁ (hwa1 ▸ hw_max_m) (fun w hw => by
                have h1 : G.dist a w ≤ G.dist a a₁ := hwa1 ▸ hw_max_ge w hw
                have h2 : G.dist a a₁ ≤ G.dist a w := by
                  have hwq := ((hqi_supp w).mp (List.mem_toFinset.mp (Finset.mem_filter.mp hw).1)).1
                  have hw_ne_a : w ≠ a :=
                    ((hqi_supp w).mp (List.mem_toFinset.mp (Finset.mem_filter.mp hw).1)).2.1
                  have := dist_pos_of_reachable_ne (q.takeUntil w hwq).reachable hw_ne_a.symm
                  omega
                exact eq_of_mem_support_shortest_of_dist_eq hq_sp
                  ((hqi_supp w).mp (List.mem_toFinset.mp (Finset.mem_filter.mp hw).1)).1
                  ((hqi_supp a₁).mp (Walk.start_mem_support q_int)).1 (le_antisymm h1 h2))
                    (Or.inl rfl)).elim
            · have hne_b2 : w_max ≠ b₂ :=
                fun h => hne_b1 (eq_of_mem_support_shortest_of_dist_eq hq_sp
                ((hqi_supp w_max).mp hw_max_qi).1 ((hqi_supp b₁).mp (Walk.end_mem_support q_int)).1
                (by rw [h, hdb2, hdb1]))
              let htk1 := q_int.takeUntil w_max hw_max_qi
              let hdr1 := q_int.dropUntil w_max hw_max_qi
              let hdr2 := qb_int.dropUntil w_max hw_max_qbi
              cases htr1 : htk1.reverse with
              | nil =>
                exact hwa1 (walk_eq_of_length_zero
                  (by rw [← Walk.length_reverse, htr1]; rfl)).symm
              | @cons _ z₁ _ hz1 _ =>
                cases hdp1 : hdr1 with
                | nil => exact hne_b1 (walk_eq_of_length_zero (p := hdr1) (by rw [hdp1]; rfl))
                | @cons _ z₂ _ hz2 _ =>
                  cases hdp2 : hdr2 with
                  | nil => exact hne_b2 (walk_eq_of_length_zero (p := hdr2) (by rw [hdp2]; rfl))
                  | @cons _ z₃ _ hz3 _ =>
                    have hz1_qi : z₁ ∈ q_int.support :=
                      Walk.support_takeUntil_subset_support q_int hw_max_qi
                      (by have : z₁ ∈ htk1.reverse.support := by rw [htr1]; simp
                          simpa [Walk.support_reverse] using this)
                    have hz2_qi : z₂ ∈ q_int.support :=
                      Walk.support_dropUntil_subset_support q_int hw_max_qi
                        (show z₂ ∈ hdr1.support by rw [hdp1]; simp)
                    have hz3_qbi : z₃ ∈ qb_int.support :=
                      Walk.support_dropUntil_subset_support qb_int hw_max_qbi
                        (show z₃ ∈ hdr2.support by rw [hdp2]; simp)
                    have hdz1 : G.dist a z₁ < G.dist a w_max := by
                      have hsub : [z₁, w_max].Sublist q.support := by
                        have hsp := congrArg Walk.support (Walk.take_spec q_int hw_max_qi)
                        have hsub_qi : [z₁, w_max].Sublist q_int.support := by
                          rw [← hsp, Walk.support_append]
                          have hrsub : [w_max, z₁].Sublist htk1.reverse.support := by
                            rw [htr1, Walk.support_cons, walk_support_eq_cons]
                            exact List.Sublist.cons_cons w_max (List.Sublist.cons_cons z₁
                              (List.nil_sublist _))
                          have := hrsub.reverse; simpa [Walk.support_reverse] using this.trans
                            (List.sublist_append_left _ _)
                        have hsub_q1 : q_int.support.Sublist q1.support := by
                          rw [hq1_eq, Walk.support_append]; exact List.sublist_append_left _ _
                        rw [hq0, Walk.support_cons]; exact List.Sublist.cons a (hsub_qi.trans
                          hsub_q1)
                      have := hq_sp.dist_add_dist_of_sublist_pair hsub
                      have hpos := dist_pos_of_reachable_ne hz1.symm.reachable hz1.ne.symm; omega
                    have hdz2 : G.dist a w_max < G.dist a z₂ := by
                      have hsub : [w_max, z₂].Sublist q.support := by
                        have hsp : htk1.support ++ hdr1.support.tail = q_int.support := by
                          rw [← Walk.support_append]
                          exact congrArg Walk.support (Walk.take_spec q_int hw_max_qi)
                        have hsub_qi : [w_max, z₂].Sublist q_int.support := by
                          rw [← hsp, hdp1, Walk.support_cons, List.tail_cons]
                          simpa using (List.singleton_sublist.mpr
                            (Walk.end_mem_support htk1)).append
                            (List.singleton_sublist.mpr (Walk.start_mem_support _))
                        have hsub_q1 : q_int.support.Sublist q1.support := by
                          rw [hq1_eq, Walk.support_append]; exact List.sublist_append_left _ _
                        rw [hq0, Walk.support_cons]; exact List.Sublist.cons a (hsub_qi.trans
                          hsub_q1)
                      have := hq_sp.dist_add_dist_of_sublist_pair hsub
                      have hpos := dist_pos_of_reachable_ne hz2.reachable hz2.ne; omega
                    have hdz3 : G.dist a w_max < G.dist a z₃ := by
                      have hsub : [w_max, z₃].Sublist qbar.support := by
                        have hsp : (qb_int.takeUntil w_max hw_max_qbi).support ++
                            hdr2.support.tail = qb_int.support := by
                          rw [← Walk.support_append]
                          exact congrArg Walk.support (Walk.take_spec qb_int hw_max_qbi)
                        have hsub_qbi : [w_max, z₃].Sublist qb_int.support := by
                          rw [← hsp, hdp2, Walk.support_cons, List.tail_cons]
                          simpa using (List.singleton_sublist.mpr
                            (Walk.end_mem_support (qb_int.takeUntil w_max hw_max_qbi))).append
                            (List.singleton_sublist.mpr (Walk.start_mem_support _))
                        have hsub_qb1 : qb_int.support.Sublist qb1.support := by
                          rw [hqb1_eq, Walk.support_append]; exact List.sublist_append_left _ _
                        rw [hqb0, Walk.support_cons]; exact List.Sublist.cons a (hsub_qbi.trans
                          hsub_qb1)
                      have := hqbar_sp.dist_add_dist_of_sublist_pair hsub
                      have hpos := dist_pos_of_reachable_ne hz3.reachable hz3.ne; omega
                    have hz23 : z₂ ≠ z₃ := fun heq => by
                      have hmem : z₂ ∈ I :=
                        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hz2_qi, heq ▸ hz3_qbi⟩
                      have := hw_max_ge z₂ hmem; omega
                    have hz12 : z₁ ≠ z₂ := fun heq => by subst heq; omega
                    have hz13 : z₁ ≠ z₃ := fun heq => by subst heq; omega
                    have hsub : ({⟨z₁, hqi_C z₁ hz1_qi⟩, ⟨z₂, hqi_C z₂ hz2_qi⟩,
                        ⟨z₃, hqbi_C z₃ hz3_qbi⟩} : Finset ↥Cᶜ) ⊆
                        H.neighborFinset ⟨w_max, hqi_C w_max hw_max_qi⟩ := fun z hz => by
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                      rw [mem_neighborFinset]; rcases hz with rfl | rfl | rfl <;> assumption
                    have hc3 : ({⟨z₁, hqi_C z₁ hz1_qi⟩, ⟨z₂, hqi_C z₂ hz2_qi⟩,
                        ⟨z₃, hqbi_C z₃ hz3_qbi⟩} : Finset ↥Cᶜ).card = 3 := by
                      rw [Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, hz12, hz13]),
                        Finset.card_pair (by simp [Subtype.ext_iff, hz23])]
                    have h3 : 3 ≤ H.degree ⟨w_max, hqi_C w_max hw_max_qi⟩ := by
                      rw [← card_neighborFinset_eq_degree, ← hc3]; exact Finset.card_le_card hsub
                    have := hH_deg ⟨w_max, hqi_C w_max hw_max_qi⟩; omega
          have ha_eq : a₂ = a₁ := eq_of_mem_support_shortest_of_dist_eq hqbar_sp
            (by rw [hqb0]; simp)
              ((hqbi_supp a₁).mp (hw_min_eq ▸ hw_min_qbi)).1 (hda2.trans hda1.symm)
          have hb_eq : b₂ = b₁ := eq_of_mem_support_shortest_of_dist_eq hqbar_sp
            ((hqbi_supp b₂).mp (Walk.end_mem_support qb_int)).1
            ((hqbi_supp b₁).mp (hw_max_eq ▸ hw_max_qbi)).1 (hdb2.trans hdb1.symm)
          let qH : H.Walk ⟨a₁, hqi_C a₁ (Walk.start_mem_support _)⟩ ⟨b₁,
            hqi_C b₁ (Walk.end_mem_support _)⟩ :=
            q_int.induce Cᶜ hqi_C
          let qbH : H.Walk ⟨a₁, hqi_C a₁ (Walk.start_mem_support _)⟩ ⟨b₁,
            hqi_C b₁ (Walk.end_mem_support _)⟩ :=
            (qb_int.copy ha_eq hb_eq).induce Cᶜ (fun w hw => hqbi_C w (by simpa using hw))
          have hqH_path : qH.IsPath := by
            rw [Walk.isPath_def]; exact List.Nodup.of_map Subtype.val
              (by simpa [qH] using hqi_path.support_nodup)
          have hqbH_path : qbH.IsPath := by
            rw [Walk.isPath_def]; exact List.Nodup.of_map Subtype.val
              (by simpa [qbH] using hqbi_path.support_nodup)
          have hH_eq : qbH = qH := by
            have := hH_acyc.subsingleton_path ⟨a₁, hqi_C a₁ (Walk.start_mem_support _)⟩
              ⟨b₁, hqi_C b₁ (Walk.end_mem_support _)⟩
            exact congrArg Subtype.val
              (Subsingleton.elim (⟨qbH, hqbH_path⟩ : H.Path _ _) ⟨qH, hqH_path⟩)
          have hsupp_int : ∀ w, w ∈ qb_int.support ↔ w ∈ q_int.support := fun w => by
            have hmap : qb_int.support = q_int.support := by
              have := congrArg (List.map Subtype.val ∘ Walk.support) hH_eq
              simpa [qH, qbH] using this
            rw [hmap]
          rw [← hqb0, ← hq0]
          apply heq_of_supp hqbar_sp hq_sp
          intro z
          by_cases hza : z = a
          · simp [hza]
          · by_cases hzb : z = b
            · simp [hzb]
            · exact ⟨fun hz => ((hqi_supp z).mp ((hsupp_int z).mp ((hqbi_supp z).mpr ⟨hz, hza,
                hzb⟩))).1,
                fun hz => ((hqbi_supp z).mp ((hsupp_int z).mpr ((hqi_supp z).mpr ⟨hz, hza,
                hzb⟩))).1⟩

/-- **Lemma `th:distance-to-disjoint-paths--est-big-implies-plus-one` (`main.tex:941–950`)**:
if a candidate segment `σ` between `a, b ∈ L^P` contains a vertex `u` with
`d_G^δ(u, Ĉ) > k + 1` (where `δ(a) = δ(b) = 0`), then `σ` contains two distinct vertices `v, v'`
with `d_G^δ(v, Ĉ) = d_G^δ(v', Ĉ) = k + 1`. -/
theorem disjoint_paths_est_big_implies_two_plus_one {G : SimpleGraph V} {CHat : Set V}
    {δ : V → ℕ∞} {k : ℕ} {a b : V} (ha : a ∈ CHat) (hb : b ∈ CHat)
    (hδa : δ a = 0) (hδb : δ b = 0)
    {q : G.Walk a b} (hq_path : q.IsPath) {u : V} (hu : u ∈ q.support)
    (hbig : (k + 1 : ℕ∞) < estDist G δ u CHat) :
    ∃ v v' : V, v ≠ v' ∧
      v ∈ q.support ∧ v ≠ a ∧ v ≠ b ∧ estDist G δ v CHat = (k + 1 : ℕ∞) ∧
      v' ∈ q.support ∧ v' ≠ a ∧ v' ≠ b ∧ estDist G δ v' CHat = (k + 1 : ℕ∞) := by
  classical
  -- Discrete IVT along any walk `w : G.Walk x y` with `f(x) ≤ k + 1 < f(y)`:
  have hivt : ∀ {x y : V} (w : G.Walk x y),
      estDist G δ x CHat ≤ (k + 1 : ℕ∞) → (k + 1 : ℕ∞) < estDist G δ y CHat →
      ∃ z ∈ w.support, z ≠ y ∧ estDist G δ z CHat = (k + 1 : ℕ∞) := by
    intro x y w
    induction w with
    | nil => intro h1 h2; exact (not_lt_of_ge h1 h2).elim
    | @cons x₁ x₂ y h12 w' ih =>
      intro h1 h2
      by_cases hx2 : (k + 1 : ℕ∞) < estDist G δ x₂ CHat
      · -- Since `f(x₁) ≤ k + 1 < f(x₂) ≤ f(x₁) + 1`, we MUST have `f(x₁) = k + 1`!
        have hstep := estDist_le_add_one_of_adj (δ := δ) (S := CHat) h12.symm
        have heq : estDist G δ x₁ CHat = (k + 1 : ℕ∞) := by
          cases hf1 : estDist G δ x₁ CHat with
          | top => rw [hf1] at h1; simp at h1
          | coe m =>
            rw [hf1] at h1 hstep
            have hm1 : m ≤ k + 1 := Nat.cast_le.mp h1
            have hlt2 : (k + 1 : ℕ∞) < (m : ℕ∞) + 1 := lt_of_lt_of_le hx2 hstep
            have hm2 : k + 1 < m + 1 := by exact_mod_cast hlt2
            have : m = k + 1 := by omega
            simp [this]
        have hx1_ne : x₁ ≠ y := fun h => not_lt_of_ge (h ▸ h1) h2
        exact ⟨x₁, by simp, hx1_ne, heq⟩
      · push Not at hx2
        obtain ⟨z, hz, hzy, hfz⟩ := ih hx2 h2
        exact ⟨z, List.mem_cons_of_mem _ hz, hzy, hfz⟩
  have hfa : estDist G δ a CHat ≤ (k + 1 : ℕ∞) := by
    calc estDist G δ a CHat ≤ G.edist a a + δ a := estDist_le_of_mem ha
      _ = 0 := by simp [hδa]
      _ ≤ (k + 1 : ℕ∞) := zero_le
  have hfb : estDist G δ b CHat ≤ (k + 1 : ℕ∞) := by
    calc estDist G δ b CHat ≤ G.edist b b + δ b := estDist_le_of_mem hb
      _ = 0 := by simp [hδb]
      _ ≤ (k + 1 : ℕ∞) := zero_le
  obtain ⟨v, hv_tk, hv_u, hfv⟩ := hivt (q.takeUntil u hu) hfa hbig
  obtain ⟨v', hv'_dr, hv'_u, hfv'⟩ := hivt (q.dropUntil u hu).reverse hfb hbig
  have hv_q : v ∈ q.support := Walk.support_takeUntil_subset_support q hu hv_tk
  have hv'_q : v' ∈ q.support :=
    Walk.support_dropUntil_subset_support q hu (by simpa [Walk.support_reverse] using hv'_dr)
  have hv_ne_v' : v ≠ v' := by
    intro heq; subst heq
    have hnd := hq_path.support_nodup
    have hsp := congrArg Walk.support (Walk.take_spec q hu)
    rw [Walk.support_append] at hsp; rw [← hsp] at hnd
    have hv_tail : v ∈ (q.dropUntil u hu).support.tail := by
      have hm : v ∈ (q.dropUntil u hu).support := by simpa [Walk.support_reverse] using hv'_dr
      rw [walk_support_eq_cons] at hm; exact (List.mem_cons.mp hm).resolve_left hv_u
    exact (List.nodup_append.mp hnd).2.2 v hv_tk v hv_tail rfl
  have hne_ab : ∀ z, estDist G δ z CHat = (k + 1 : ℕ∞) → z ≠ a ∧ z ≠ b := fun z hfz => by
    constructor
    · rintro rfl
      have h0 : estDist G δ z CHat = 0 := le_antisymm (by
        calc estDist G δ z CHat ≤ G.edist z z + δ z := estDist_le_of_mem ha
          _ = 0 := by simp [hδa]) zero_le
      rw [h0] at hfz
      have h1 : (0 : ℕ∞) = ((k + 1 : ℕ) : ℕ∞) := by simpa using hfz
      have h2 : (0 : ℕ) = k + 1 := Nat.cast_injective h1
      omega
    · rintro rfl
      have h0 : estDist G δ z CHat = 0 := le_antisymm (by
        calc estDist G δ z CHat ≤ G.edist z z + δ z := estDist_le_of_mem hb
          _ = 0 := by simp [hδb]) zero_le
      rw [h0] at hfz
      have h1 : (0 : ℕ∞) = ((k + 1 : ℕ) : ℕ∞) := by simpa using hfz
      have h2 : (0 : ℕ) = k + 1 := Nat.cast_injective h1
      omega
  exact ⟨v, v', hv_ne_v', hv_q, (hne_ab v hfv).1, (hne_ab v hfv).2, hfv,
    hv'_q, (hne_ab v' hfv').1, (hne_ab v' hfv').2, hfv'⟩

/-! ### 4. Requirement Size and Operation-Count Bounds (`main.tex:973–1005`) -/

/-- **Requirement-cardinality bound (`main.tex:994–1000`)**:
`|R| ≤ |Ĉ \ L| + |U| ≤ (c + 2) + (c + 2) - 2 = 2c + 2`. -/
theorem disjoint_paths_req_card_le (c cHatCard lCard uCard : ℕ)
    (hcHat : cHatCard ≤ c + 2) (hl_le : lCard ≤ cHatCard) (h1 : 1 ≤ lCard)
    (hu : uCard ≤ 2 * (lCard - 1)) :
    (cHatCard - lCard) + uCard ≤ 2 * c + 2 := by
  omega

/-- **Operation-count bound for Theorem `th:distance-to-disjoint-paths--complexity`
(`main.tex:973–1005`)**:
`n² · 2^c · (k + 1)^c · (c · n² + 2^(4c + 4) · c · n) = O(2^(5c) · (k + 1)^c · c · n⁴)`. -/
theorem distance_to_disjoint_paths_ops_bound (c k n : ℕ) (hc : 1 ≤ c) (hn : 1 ≤ n) :
    n ^ 2 * (2 ^ c * (k + 1) ^ c * (c * n ^ 2 + 2 ^ (4 * c + 4) * c * n)) ≤
      17 * (2 ^ (5 * c) * (k + 1) ^ c * c * n ^ 4) := by
  have h1 : n ≤ n ^ 2 := by nlinarith
  have h2 : 1 ≤ 2 ^ (4 * c) := Nat.one_le_pow _ _ (by decide)
  have hpow : 2 ^ c * 2 ^ (4 * c + 4) = 16 * 2 ^ (5 * c) := by
    rw [← pow_add, show c + (4 * c + 4) = 5 * c + 4 by omega, pow_add]; ring
  have h3 : c * n ^ 2 + 2 ^ (4 * c + 4) * c * n ≤ (1 + 2 ^ (4 * c + 4)) * c * n ^ 2 := by
    calc c * n ^ 2 + 2 ^ (4 * c + 4) * c * n
        ≤ c * n ^ 2 + 2 ^ (4 * c + 4) * c * n ^ 2 :=
          add_le_add le_rfl (Nat.mul_le_mul_left _ h1)
      _ = (1 + 2 ^ (4 * c + 4)) * c * n ^ 2 := by ring
  have h4 : 2 ^ c * (1 + 2 ^ (4 * c + 4)) ≤ 17 * 2 ^ (5 * c) := by
    have hpow2 : 2 ^ c ≤ 2 ^ (5 * c) := Nat.pow_le_pow_right (by decide) (by omega)
    nlinarith [hpow, hpow2]
  calc n ^ 2 * (2 ^ c * (k + 1) ^ c * (c * n ^ 2 + 2 ^ (4 * c + 4) * c * n))
      ≤ n ^ 2 * (2 ^ c * (k + 1) ^ c * ((1 + 2 ^ (4 * c + 4)) * c * n ^ 2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
    _ = (2 ^ c * (1 + 2 ^ (4 * c + 4))) * ((k + 1) ^ c * c * n ^ 4) := by ring
    _ ≤ (17 * 2 ^ (5 * c)) * ((k + 1) ^ c * c * n ^ 4) := Nat.mul_le_mul_right _ h4
    _ = 17 * (2 ^ (5 * c) * (k + 1) ^ c * c * n ^ 4) := by ring

end SegmentUniqueness

end Papers.arxiv_2008_07898
