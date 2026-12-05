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

public import CslibFrontier.Computability.Complexity.Parameterized
public import Papers.arxiv_2008_07898.DistanceToClusterCheck
public import Papers.arxiv_2008_07898.DistanceToClusterComplete
public import Papers.arxiv_2008_07898.DistanceToClusterMod

import CslibFrontier.Computability.Complexity.FineGrained.ExhaustiveSearch
import CslibFrontier.Computability.Complexity.FineGrained.Padding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# FPT Algorithm for MESP Parameterized by Distance to Cluster Graph (Section 3.3 of
arXiv:2008.07898)

This module proves soundness (`clusterCheckMask_sound`), polynomial-time computability of the
padded CSC checker (`computableInPolyTime_clusterCheckMask`), and the full multi-tape Turing-machine
FPT theorem (`MESP_cluster_mem_FPT`) for Theorem `th:distance-to-cluster--complexity`
(`main.tex:741–756`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2008_07898

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM

attribute [local fun_prop] encMESPInstance_graph_polyTime encMESPInstance_target_polyTime

/-! ### 1. Soundness of `clusterCheckMask` -/

private lemma foldl_add_zero_eq_sum (l : List ℕ) : l.foldl (· + ·) 0 = l.sum := by
  suffices ∀ init, l.foldl (· + ·) init = init + l.sum by simpa using this 0
  induction l with
  | nil => intro _; simp
  | cons x xs ih => intro init; rw [List.foldl_cons, ih, List.sum_cons]; omega

private lemma mem_zipIdx_zero_iff {α : Type*} {xs : List α} {x : α} {i : ℕ} :
    (x, i) ∈ xs.zipIdx ↔ ∃ hi : i < xs.length, xs[i] = x := by
  constructor
  · intro h
    obtain ⟨_, hi, hget⟩ := List.mem_zipIdx h
    simp only [zero_add, Nat.sub_zero] at hi hget
    exact ⟨hi, hget.symm⟩
  · rintro ⟨hi, rfl⟩
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hi], by simp⟩

private lemma map_fst_zipIdx_eq {α : Type*} (l : List α) : l.zipIdx.map Prod.fst = l := by
  suffices ∀ k, (l.zipIdx k).map Prod.fst = l from this 0
  induction l with
  | nil => intro _; rfl
  | cons x xs ih => intro k; simp [ih]

private lemma exists_le_of_edistSet_le {V : Type*} {G : SimpleGraph V} {u : V} {S : Set V}
    (hfin : S.Finite) {k : ℕ} (h : edistSet G u S ≤ k) : ∃ s ∈ S, G.edist u s ≤ k := by
  by_cases hne : S.Nonempty
  · obtain ⟨s, hs, hmin⟩ :=
      Finset.exists_min_image hfin.toFinset (fun s => G.edist u s) (by simpa using hne)
    have hs' : s ∈ S := hfin.mem_toFinset.mp hs
    have hmin' : edistSet G u S = G.edist u s :=
      le_antisymm (by rw [edistSet_eq_iInf]; exact biInf_le (fun t => G.edist u t) hs')
        (by
          rw [edistSet_eq_iInf]
          exact le_iInf fun t => le_iInf fun ht => hmin t (hfin.mem_toFinset.mpr ht))
    exact ⟨s, hs', hmin' ▸ h⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, edistSet_empty] at h; simp at h

/-- Soundness of `clusterCheckMask`: if `clusterCheckMask (x, U) m (2 ^ U.length) = true` on a
valid cluster modulator `U`, then `x ∈ MESP`. -/
theorem clusterCheckMask_sound {x : MESPInstance} {U : List ℕ} {m : ℕ}
    (hUnd : U.Nodup) (hUV : ∀ v ∈ U, v ∈ x.graph.vertices)
    (hcheck : clusterCheckMask (x, U) m (2 ^ U.length) = true) :
    x ∈ MESP := by
  rw [clusterCheckMask_eq] at hcheck
  dsimp only at hcheck
  set G := x.graph; set k := x.target; set vs := G.distinctVertices; set n := vs.length
  have hcard_eq := card_vertices_eq G
  by_cases hConn : G.induced.Connected
  swap
  · have hcf : connectedBool G = false :=
      Bool.eq_false_iff.mpr fun hc => hConn ((connectedBool_eq_true_iff G).mp hc)
    simp [hcf] at hcheck
  have hct : connectedBool G = true := (connectedBool_eq_true_iff G).mpr hConn
  simp only [hct, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
  by_cases hn1 : n ≤ 1
  · rw [mem_MESP_iff]
    refine ⟨hConn, hasMESP_iff.mpr ?_⟩
    obtain ⟨v₀⟩ := hConn.nonempty
    refine ⟨v₀, v₀, Walk.nil, isShortestPath_iff.mpr (by simp),
      hasEccentricityLe_iff.mpr fun z => ?_⟩
    have : Subsingleton {z // z ∈ G.vertices} :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [hcard_eq]; exact hn1)
    exact ⟨v₀, by simp, by rw [Subsingleton.elim z v₀]; simp⟩
  simp only [decide_eq_false hn1, Bool.false_eq_true, ↓reduceIte] at hcheck
  by_cases hk0 : k = 0
  · simp only [decide_eq_true hk0, ↓reduceIte, List.any_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨s, hs, t, ht, hst⟩ := hcheck
    have hsV := Graph.mem_distinctVertices.mp hs
    have htV := Graph.mem_distinctVertices.mp ht
    rw [mem_MESP_iff, show x.target = 0 from hk0]
    refine ⟨hConn, (hasMESP_zero_iff_exists_dist_eq_card_sub_one hConn).mpr ?_⟩
    refine ⟨⟨s, hsV⟩, ⟨t, htV⟩, ?_⟩
    rw [hcard_eq, ← distNat_eq_dist hsV htV (hConn _ _)]; exact hst
  simp only [decide_eq_false hk0, Bool.false_eq_true, ↓reduceIte] at hcheck
  by_cases hUemp : U.isEmpty = true
  · simp only [hUemp, ↓reduceIte, List.any_eq_true] at hcheck
    obtain ⟨_, _, _, _, h⟩ := hcheck
    obtain ⟨_, u, v, p, hp, _, hecc⟩ := isMESPPathBool_eq_true_iff.mp h
    exact mem_MESP_iff.mpr ⟨hConn, hasMESP_iff.mpr ⟨u, v, p, hp, hecc⟩⟩
  simp only [hUemp, Bool.false_eq_true, ↓reduceIte] at hcheck
  set L := ((U.zipIdx).filter fun p => !m.testBit (2 * p.2) && !m.testBit (2 * p.2 +
    1)).map Prod.fst
  set R₁ := ((U.zipIdx).filter fun p => m.testBit (2 * p.2) && !m.testBit (2 * p.2 +
    1)).map Prod.fst
  set R₂ := ((U.zipIdx).filter fun p => !m.testBit (2 * p.2) && m.testBit (2 * p.2 +
    1)).map Prod.fst
  by_cases hLemp : L.isEmpty = true
  · simp [hLemp] at hcheck
  simp only [hLemp, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hcheck
  have hL_ne : L ≠ [] := List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hLemp)
  have hL_sub : L.Sublist U := by
    simpa [L, map_fst_zipIdx_eq] using (List.filter_sublist (l := U.zipIdx)
      (p := fun p => !m.testBit (2 * p.2) && !m.testBit (2 * p.2 + 1))).map Prod.fst
  have hR1_sub : R₁.Sublist U := by
    simpa [R₁, map_fst_zipIdx_eq] using (List.filter_sublist (l := U.zipIdx)
      (p := fun p => m.testBit (2 * p.2) && !m.testBit (2 * p.2 + 1))).map Prod.fst
  have hR2_sub : R₂.Sublist U := by
    simpa [R₂, map_fst_zipIdx_eq] using (List.filter_sublist (l := U.zipIdx)
      (p := fun p => !m.testBit (2 * p.2) && m.testBit (2 * p.2 + 1))).map Prod.fst
  have hL_V : ∀ v ∈ L, v ∈ G.vertices := fun v hv => hUV v (hL_sub.subset hv)
  have hR1_V : ∀ v ∈ R₁, v ∈ G.vertices := fun v hv => hUV v (hR1_sub.subset hv)
  have hR2_V : ∀ v ∈ R₂, v ∈ G.vertices := fun v hv => hUV v (hR2_sub.subset hv)
  obtain ⟨s, hsL, ⟨⟨⟨hπ_len, hπ_head⟩, hπ_sum⟩, hπ_consec⟩, pre, hpre, suf, hsuf, hpreSuf⟩ := hcheck
  set π := (List.range n).flatMap fun d => L.filter fun v => decide (distNat G s v = d)
  set t := π.reverse.headD 0
  have hπ_V : ∀ v ∈ π, v ∈ G.vertices := fun v hv => by
    simp only [π, List.mem_flatMap, List.mem_filter] at hv
    obtain ⟨_, _, hvL, _⟩ := hv; exact hL_V v hvL
  have hπ_ne : π ≠ [] := fun h => hL_ne (List.eq_nil_of_length_eq_zero (by rw [← hπ_len, h]; rfl))
  have hL_in_π : ∀ v ∈ L, v ∈ π := fun v hv => by
    have hnd_L : L.Nodup := hUnd.sublist hL_sub
    have hnd_π : π.Nodup := List.nodup_flatMap.mpr ⟨fun _ _ => hnd_L.filter _,
      (List.nodup_range (n := n)).imp fun hne w hw1 hw2 =>
        hne ((decide_eq_true_eq.mp (List.mem_filter.mp hw1).2).symm.trans
          (decide_eq_true_eq.mp (List.mem_filter.mp hw2).2))⟩
    have hsub_π : ∀ w ∈ π, w ∈ L := fun w hw => by
      simp only [π, List.mem_flatMap, List.mem_filter] at hw; exact hw.choose_spec.2.1
    have heq_f : π.toFinset = L.toFinset := Finset.eq_of_subset_of_card_le
      (fun w hw => List.mem_toFinset.mpr (hsub_π w (List.mem_toFinset.mp hw)))
      (by rw [List.toFinset_card_of_nodup hnd_π, List.toFinset_card_of_nodup hnd_L, hπ_len])
    exact List.mem_toFinset.mp (heq_f ▸ List.mem_toFinset.mpr hv)
  -- Lift `π` to `π_sub : List {z // z ∈ G.vertices}`:
  let π_sub : List {z // z ∈ G.vertices} := π.attach.map fun v => ⟨v.1, hπ_V v.1 v.2⟩
  have hπ_sub_ne : π_sub ≠ [] := by simp [π_sub, hπ_ne]
  have hs_sub : (π_sub.head hπ_sub_ne).1 = s := by
    cases h : π with
    | nil => exact (hπ_ne h).elim
    | cons a _ => simpa [π_sub, h] using hπ_head
  have ht_sub : (π_sub.getLast hπ_sub_ne).1 = t := by
    have h1 : π.reverse.headD 0 = π.getLast hπ_ne := by
      cases hr : π.reverse with
      | nil => exact (hπ_ne (List.reverse_eq_nil_iff.mp hr)).elim
      | cons a _ =>
        have ha := List.head_reverse (List.reverse_ne_nil_iff.mpr hπ_ne)
        simpa [hr] using ha
    rw [show t = π.getLast hπ_ne from h1]
    have hmap : π_sub.map Subtype.val = π := by simp [π_sub]
    have := List.getLast_map (f := Subtype.val) (l := π_sub) (by rw [hmap]; exact hπ_ne)
    simpa [hmap] using this.symm
  -- Unpack `clusterCheckPreSuf`:
  rw [clusterCheckPreSuf_eq] at hpreSuf
  simp only [hπ_head, Bool.and_eq_true, decide_eq_true_eq] at hpreSuf
  obtain ⟨⟨⟨hlenOk, hdeltaOk⟩, hk1Ok⟩, hcsc⟩ := hpreSuf
  set reqs := (R₁.filter fun r => decide (1 < minDistList G r L) && !((pre ++ suf).any fun w =>
      G.adjBool w r)) ++
    (R₂.filter fun r => decide (2 < minDistList G r L) && !((pre ++ suf).any fun w =>
        decide (distNat G w r ≤ 2)))
  set activePairs := (π.zip π.tail).filter fun pq => decide (2 ≤ distNat G pq.1 pq.2)
  set groups := activePairs.map fun pq =>
    (clusterFilterK1 G k U L R₁ R₂ (clusterCands G U pq.1 pq.2)).map fun seg =>
      (R₁.filter fun r => seg.any fun w => G.adjBool w r) ++
      (R₂.filter fun r => seg.any fun w => decide (distNat G w r ≤ 2))
  have hnum_le : (⟨reqs, groups⟩ : CSCInstance).numReqs ≤ U.length := by
    rw [CSCInstance.numReqs_eq_length,
      ← List.toFinset_card_of_nodup (CSCInstance.nodup_distinctReqs _),
      ← List.toFinset_card_of_nodup hUnd]
    refine Finset.card_le_card fun r hr => ?_
    have hr' := CSCInstance.mem_distinctReqs.mp (List.mem_toFinset.mp hr)
    exact List.mem_toFinset.mpr ((List.mem_append.mp hr').elim
      (fun h1 => hR1_sub.subset (List.mem_filter.mp h1).1)
      (fun h2 => hR2_sub.subset (List.mem_filter.mp h2).1))
  obtain ⟨chosen, hfor, hcov⟩ := mem_ConstrainedSetCover_iff.mp
    ((cscBoolOfPad_eq_true_iff _ (Nat.pow_le_pow_right (by decide) hnum_le)).mp hcsc)
  -- From `chosen`, extract a segment `seg_pq ∈ clusterFilterK1 ... (clusterCands G U a b)` for each
  -- active pair, and build a walk `w_mid` along `π_sub`!
  have hfor_segs : ∃ segs_all : List (List {z // z ∈ G.vertices}),
      List.Forall₂ (fun pq seg =>
        ∃ w : G.induced.Walk pq.1 pq.2, w.length = G.induced.dist pq.1 pq.2 ∧
          (∀ v ∈ seg, v ∈ w.support)) (π_sub.zip π_sub.tail) segs_all ∧
      (∀ c ∈ chosen, ∃ seg ∈ segs_all,
        c = (R₁.filter fun r => (seg.map Subtype.val).any fun w => G.adjBool w r) ++
            (R₂.filter fun r => (seg.map Subtype.val).any fun w => decide (distNat G w r ≤ 2))) ∧
      (∀ pq ∈ activePairs, ∀ z,
        let fc := clusterFilterK1 G k U L R₁ R₂ (clusterCands G U pq.1 pq.2)
        !fc.isEmpty && fc.all (hitsClosedNbhd G z) →
        ∃ seg ∈ segs_all, hitsClosedNbhd G z (seg.map Subtype.val) = true) := by
    -- First lift `chosen` to `actSegs : List (List ℕ)` matching `activePairs`!
    have hact_lift : ∃ actSegs : List (List ℕ),
        List.Forall₂ (fun pq seg =>
          seg ∈ clusterFilterK1 G k U L R₁ R₂ (clusterCands G U pq.1 pq.2)) activePairs actSegs ∧
        List.Forall₂ (fun seg c =>
          c = (R₁.filter fun r => seg.any fun w => G.adjBool w r) ++
              (R₂.filter fun r => seg.any fun w => decide (distNat G w r ≤ 2))) actSegs chosen := by
      have hfor' : List.Forall₂ (fun c pq =>
          c ∈ (clusterFilterK1 G k U L R₁ R₂ (clusterCands G U pq.1 pq.2)).map fun seg =>
            (R₁.filter fun r => seg.any fun w => G.adjBool w r) ++
            (R₂.filter fun r => seg.any fun w => decide (distNat G w r ≤ 2))) chosen activePairs :=
        List.forall₂_map_right_iff.mp hfor
      suffices ∀ (cs : List (List ℕ)) (pqs : List (ℕ × ℕ)),
          List.Forall₂ (fun c pq =>
            c ∈ (clusterFilterK1 G k U L R₁ R₂ (clusterCands G U pq.1 pq.2)).map fun seg =>
              (R₁.filter fun r => seg.any fun w => G.adjBool w r) ++
              (R₂.filter fun r => seg.any fun w => decide (distNat G w r ≤ 2))) cs pqs →
          ∃ actSegs : List (List ℕ),
            List.Forall₂ (fun pq seg =>
              seg ∈ clusterFilterK1 G k U L R₁ R₂ (clusterCands G U pq.1 pq.2)) pqs actSegs ∧
            List.Forall₂ (fun seg c =>
              c = (R₁.filter fun r => seg.any fun w => G.adjBool w r) ++
                  (R₂.filter fun r => seg.any fun w => decide (distNat G w r ≤ 2))) actSegs cs from
        this chosen activePairs hfor'
      intro cs pqs h
      induction h with
      | nil => exact ⟨[], List.Forall₂.nil, List.Forall₂.nil⟩
      | @cons c pq cs pqs hc _ ih =>
        obtain ⟨seg, hseg, hceq⟩ := List.mem_map.mp hc
        obtain ⟨rest, h1, h2⟩ := ih
        exact ⟨seg :: rest, List.Forall₂.cons hseg h1, List.Forall₂.cons hceq.symm h2⟩
    obtain ⟨actSegs, hact_for, hact_c⟩ := hact_lift
    have hcand_walk : ∀ (a b : {z // z ∈ G.vertices}) (seg : List ℕ),
        seg ∈ clusterCands G U a.1 b.1 →
        ∃ (seg' : List {z // z ∈ G.vertices}) (w : G.induced.Walk a b),
          seg'.map Subtype.val = seg ∧ w.length = G.induced.dist a b ∧
          (∀ v ∈ seg', v ∈ w.support) := by
      intro a b seg hseg
      rw [clusterCands_eq] at hseg
      rw [distNat_eq_dist a.2 b.2 (hConn a b)] at hseg
      split_ifs at hseg with hd2 hd3
      · obtain ⟨x₀, hx, rfl⟩ := List.mem_map.mp hseg
        obtain ⟨hxRem, hxAdj⟩ := List.mem_filter.mp hx
        have hxV := Graph.mem_distinctVertices.mp (List.mem_filter.mp hxRem).1
        simp only [Bool.and_eq_true] at hxAdj
        have hax : G.induced.Adj a ⟨x₀, hxV⟩ :=
          Graph.induced_adj.mpr ((Graph.adjBool_eq_true_iff G _ _).mp hxAdj.1)
        have hxb : G.induced.Adj ⟨x₀, hxV⟩ b :=
          Graph.induced_adj.mpr ((Graph.adjBool_eq_true_iff G _ _).mp hxAdj.2)
        refine ⟨[⟨x₀, hxV⟩], Walk.cons hax (Walk.cons hxb Walk.nil), rfl,
          by simp [beq_iff_eq.mp hd2],
          fun v hv => by simp [List.mem_singleton.mp hv]⟩
      · obtain ⟨x₀, hx, hflat⟩ := List.mem_flatMap.mp hseg
        obtain ⟨y₀, hy, rfl⟩ := List.mem_map.mp hflat
        have hxV := Graph.mem_distinctVertices.mp (List.mem_filter.mp hx).1
        obtain ⟨hyRem, hyAdj⟩ := List.mem_filter.mp hy
        have hyV := Graph.mem_distinctVertices.mp (List.mem_filter.mp hyRem).1
        simp only [Bool.and_eq_true] at hyAdj
        have hax : G.induced.Adj a ⟨x₀, hxV⟩ :=
          Graph.induced_adj.mpr ((Graph.adjBool_eq_true_iff G _ _).mp hyAdj.1.1)
        have hxy : G.induced.Adj ⟨x₀, hxV⟩ ⟨y₀, hyV⟩ :=
          Graph.induced_adj.mpr ((Graph.adjBool_eq_true_iff G _ _).mp hyAdj.1.2)
        have hyb : G.induced.Adj ⟨y₀, hyV⟩ b :=
          Graph.induced_adj.mpr ((Graph.adjBool_eq_true_iff G _ _).mp hyAdj.2)
        refine ⟨[⟨x₀, hxV⟩, ⟨y₀, hyV⟩], Walk.cons hax (Walk.cons hxy (Walk.cons hyb Walk.nil)), rfl,
          by simp [beq_iff_eq.mp hd3],
            fun v hv => by rcases List.mem_cons.mp hv with rfl | hv' <;> simp_all⟩
      · simp at hseg
    have hfc_sub : ∀ (a b : ℕ) (seg : List ℕ),
        seg ∈ clusterFilterK1 G k U L R₁ R₂ (clusterCands G U a b) →
          seg ∈ clusterCands G U a b := by
      intro a b seg hseg; rw [clusterFilterK1_eq] at hseg; split_ifs at hseg
      · exact (List.mem_filter.mp hseg).1
      · exact hseg
    -- Match `π_sub.zip π_sub.tail` against `actSegs` via filtering:
    have hzip_map : (π_sub.zip π_sub.tail).map (fun pq => (pq.1.1, pq.2.1)) = π.zip π.tail := by
      have h1 : π_sub.map Subtype.val = π := by simp [π_sub]
      have h2 : π_sub.tail.map Subtype.val = π.tail := by rw [← h1, List.map_tail]
      rw [← h2, ← h1, List.zip_map]; rfl
    -- Induct on `l : List ({z // z ∈ G.vertices} × {z // z ∈ G.vertices})` matching `actSegs`!
    suffices ∀ (l : List ({z // z ∈ G.vertices} × {z // z ∈ G.vertices})) (as : List (List ℕ)),
        (∀ pq ∈ l, 1 ≤ G.induced.dist pq.1 pq.2 ∧ G.induced.dist pq.1 pq.2 ≤ 3) →
        List.Forall₂ (fun pq seg =>
          seg ∈ clusterFilterK1 G k U L R₁ R₂ (clusterCands G U pq.1 pq.2))
          ((l.map fun pq => (pq.1.1, pq.2.1)).filter fun pq => decide (2 ≤
            distNat G pq.1 pq.2)) as →
        ∃ (segs : List (List {z // z ∈ G.vertices})),
          List.Forall₂ (fun pq seg =>
            ∃ w : G.induced.Walk pq.1 pq.2, w.length = G.induced.dist pq.1 pq.2 ∧
              (∀ v ∈ seg, v ∈ w.support)) l segs ∧
          (∀ seg ∈ as, ∃ seg' ∈ segs, seg'.map Subtype.val = seg) by
      have hconsec_sub : ∀ pq ∈ π_sub.zip π_sub.tail,
          1 ≤ G.induced.dist pq.1 pq.2 ∧ G.induced.dist pq.1 pq.2 ≤ 3 := by
        intro pq hpq
        have hmem : (pq.1.1, pq.2.1) ∈ π.zip π.tail := hzip_map ▸ List.mem_map.mpr ⟨pq, hpq, rfl⟩
        have h := List.all_eq_true.mp hπ_consec _ hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq,
          distNat_eq_dist pq.1.2 pq.2.2 (hConn pq.1 pq.2)] at h
        exact h
      obtain ⟨segs, hfor_s, hsub_s⟩ := this (π_sub.zip π_sub.tail) actSegs hconsec_sub
        (by simpa [activePairs, hzip_map] using hact_for)
      have hfa_r : ∀ {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β},
          List.Forall₂ R l₁ l₂ → ∀ y ∈ l₂, ∃ x ∈ l₁, R x y := by
        intro _ _ _ _ _ h; induction h with
        | nil => intro _ hy; simp at hy
        | @cons a b _ _ hab _ ih =>
          intro y hy; rcases List.mem_cons.mp hy with rfl | hy'
          · exact ⟨a, List.mem_cons_self, hab⟩
          · obtain ⟨x, hx, hxy⟩ := ih y hy'; exact ⟨x, List.mem_cons_of_mem _ hx, hxy⟩
      refine ⟨segs, hfor_s, fun c hc => ?_, fun pq hpq z hfc => ?_⟩
      · obtain ⟨seg, hseg_in, hceq⟩ := hfa_r hact_c c hc
        obtain ⟨seg', hseg'_in, hmap⟩ := hsub_s seg hseg_in
        exact ⟨seg', hseg'_in, by rw [hmap]; exact hceq⟩
      · obtain ⟨seg, hseg_in, hseg_fc⟩ := hfa_r hact_for.flip pq hpq
        obtain ⟨seg', hseg'_in, hmap⟩ := hsub_s seg hseg_in
        simp only [Bool.and_eq_true, List.all_eq_true] at hfc
        exact ⟨seg', hseg'_in, by rw [hmap]; exact hfc.2 seg hseg_fc⟩
    intro l; induction l with
    | nil =>
      intro as _ hfor
      simp only [List.map_nil, List.filter_nil, List.forall₂_nil_left_iff] at hfor
      subst hfor; exact ⟨[], List.Forall₂.nil, by simp⟩
    | cons pq l ih =>
      intro as hcons hfor
      have hpq13 := hcons pq List.mem_cons_self
      simp only [List.map_cons, List.filter_cons,
        distNat_eq_dist pq.1.2 pq.2.2 (hConn pq.1 pq.2)] at hfor
      by_cases hd2 : 2 ≤ G.induced.dist pq.1 pq.2
      · simp only [decide_eq_true hd2, ↓reduceIte] at hfor
        cases hfor with
        | cons hhead htail =>
          obtain ⟨seg', w, hmap, hlen, hsup⟩ := hcand_walk pq.1 pq.2 _ (hfc_sub _ _ _ hhead)
          obtain ⟨segs, h1, h2⟩ := ih _ (fun q hq => hcons q (List.mem_cons_of_mem _ hq)) htail
          exact ⟨seg' :: segs, List.Forall₂.cons ⟨w, hlen, hsup⟩ h1, fun s hs =>
            (List.mem_cons.mp hs).elim (fun he => ⟨seg', List.mem_cons_self, he ▸ hmap⟩)
              (fun hs' => let ⟨s', hs'm, hm⟩ := h2 s hs'; ⟨s', List.mem_cons_of_mem _ hs'm, hm⟩)⟩
      · simp only [decide_eq_false hd2, Bool.false_eq_true, ↓reduceIte] at hfor
        have hd1 : G.induced.dist pq.1 pq.2 = 1 := by omega
        obtain ⟨w, hw⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (hConn pq.1 pq.2)
        obtain ⟨segs, h1, h2⟩ := ih _ (fun q hq => hcons q (List.mem_cons_of_mem _ hq)) hfor
        exact ⟨[] :: segs, List.Forall₂.cons ⟨w, hw, by simp⟩ h1, fun s hs =>
          let ⟨s', hs'm, hm⟩ := h2 s hs; ⟨s', List.mem_cons_of_mem _ hs'm, hm⟩⟩
  obtain ⟨segs_all, hfor_segs, hchosen_in, hk1_in⟩ := hfor_segs
  obtain ⟨w_mid, hw_mid_len, hw_mid_π, hw_mid_segs⟩ :=
    walk_concat_of_segments π_sub segs_all hπ_sub_ne hfor_segs
  -- Build prefix walk `w_pre` and suffix walk `w_suf`:
  have hpre_walk : ∃ (u_st : {z // z ∈ G.vertices})
    (w_pre : G.induced.Walk u_st (π_sub.head hπ_sub_ne)),
      u_st.1 = (pre ++ [s]).headD 0 ∧ w_pre.length = pre.length ∧
      ∀ v ∈ pre, ∃ w : {z // z ∈ G.vertices}, w.1 = v ∧ w ∈ w_pre.support := by
    rw [shortPrefixes_eq] at hpre
    simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_flatMap,
      List.mem_filter, Graph.mem_distinctVertices, Bool.and_eq_true, decide_eq_true_eq] at hpre
    rcases hpre with (rfl | ⟨x₀, ⟨⟨hxV, _⟩, hxAdj⟩, rfl⟩) | ⟨y₀, ⟨⟨hyV, _⟩, hyAdj⟩, x₀, ⟨⟨hxV, _⟩,
      hxyAdj, _⟩, rfl⟩
    · exact ⟨π_sub.head hπ_sub_ne, Walk.nil, by simp [hs_sub], by simp, by simp⟩
    · have hxs : G.induced.Adj ⟨x₀, hxV⟩ (π_sub.head hπ_sub_ne) :=
        Graph.induced_adj.mpr ((Graph.adjBool_eq_true_iff G _ _).mp (by rw [hs_sub]; exact hxAdj))
      exact ⟨⟨x₀, hxV⟩, Walk.cons hxs Walk.nil, by simp, by simp, fun v hv =>
        ⟨⟨x₀, hxV⟩, (List.mem_singleton.mp hv).symm, Walk.start_mem_support _⟩⟩
    · have hxy : G.induced.Adj ⟨x₀, hxV⟩ ⟨y₀, hyV⟩ :=
        Graph.induced_adj.mpr ((Graph.adjBool_eq_true_iff G _ _).mp hxyAdj)
      have hys : G.induced.Adj ⟨y₀, hyV⟩ (π_sub.head hπ_sub_ne) :=
        Graph.induced_adj.mpr ((Graph.adjBool_eq_true_iff G _ _).mp (by rw [hs_sub]; exact hyAdj))
      exact ⟨⟨x₀, hxV⟩, Walk.cons hxy (Walk.cons hys Walk.nil), by simp, by simp, fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact ⟨⟨v, hxV⟩, rfl, by simp⟩
        · exact ⟨⟨y₀, hyV⟩, (List.mem_singleton.mp hv').symm, by simp⟩⟩
  have hsuf_walk : ∃ (v_en : {z // z ∈ G.vertices})
    (w_suf : G.induced.Walk (π_sub.getLast hπ_sub_ne) v_en),
      v_en.1 = ([t] ++ suf).reverse.headD 0 ∧ w_suf.length = suf.length ∧
      ∀ v ∈ suf, ∃ w : {z // z ∈ G.vertices}, w.1 = v ∧ w ∈ w_suf.support := by
    rw [shortSuffixes_eq] at hsuf
    simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_flatMap,
      List.mem_filter, Graph.mem_distinctVertices, Bool.and_eq_true, decide_eq_true_eq] at hsuf
    rcases hsuf with (rfl | ⟨x₀, ⟨⟨hxV, _⟩, hxAdj⟩, rfl⟩) | ⟨x₀, ⟨⟨hxV, _⟩, hxAdj⟩, y₀, ⟨⟨hyV, _⟩,
      hxyAdj, _⟩, rfl⟩
    · exact ⟨π_sub.getLast hπ_sub_ne, Walk.nil, by simp [ht_sub], by simp, by simp⟩
    · have htx : G.induced.Adj (π_sub.getLast hπ_sub_ne) ⟨x₀, hxV⟩ :=
        Graph.induced_adj.mpr ((Graph.adjBool_eq_true_iff G _ _).mp (by rw [ht_sub]; exact hxAdj))
      exact ⟨⟨x₀, hxV⟩, Walk.cons htx Walk.nil, by simp, by simp, fun v hv =>
        ⟨⟨x₀, hxV⟩, (List.mem_singleton.mp hv).symm, by simp⟩⟩
    · have htx : G.induced.Adj (π_sub.getLast hπ_sub_ne) ⟨x₀, hxV⟩ :=
        Graph.induced_adj.mpr ((Graph.adjBool_eq_true_iff G _ _).mp (by rw [ht_sub]; exact hxAdj))
      have hxy : G.induced.Adj ⟨x₀, hxV⟩ ⟨y₀, hyV⟩ :=
        Graph.induced_adj.mpr ((Graph.adjBool_eq_true_iff G _ _).mp hxyAdj)
      exact ⟨⟨y₀, hyV⟩, Walk.cons htx (Walk.cons hxy Walk.nil), by simp, by simp, fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact ⟨⟨v, hxV⟩, rfl, by simp⟩
        · exact ⟨⟨y₀, hyV⟩, (List.mem_singleton.mp hv').symm, by simp⟩⟩
  obtain ⟨u_st, w_pre, hu_st, hpre_len, hpre_sup⟩ := hpre_walk
  obtain ⟨v_en, w_suf, hv_en, hsuf_len, hsuf_sup⟩ := hsuf_walk
  let w_full : G.induced.Walk u_st v_en := w_pre.append (w_mid.append w_suf)
  have hw_full_sp : IsShortestPath G.induced w_full := by
    rw [isShortestPath_iff]
    have hmid_dist : w_mid.length =
      G.induced.dist (π_sub.head hπ_sub_ne) (π_sub.getLast hπ_sub_ne) := by
      rw [hw_mid_len]
      have hmap : π_sub.map Subtype.val = π := by simp [π_sub]
      have hzm : (π_sub.zip π_sub.tail).map (fun pq => (pq.1.1, pq.2.1)) = π.zip π.tail := by
        have h2 : π_sub.tail.map Subtype.val = π.tail := by rw [← hmap, List.map_tail]
        rw [← h2, ← hmap, List.zip_map]; rfl
      have hzip : ((π_sub.zip π_sub.tail).map fun pq => G.induced.dist pq.1 pq.2) =
          (π.zip π.tail).map fun pq => distNat G pq.1 pq.2 := by
        rw [← hzm, List.map_map]
        exact List.map_congr_left fun (pq : {z // z ∈ G.vertices} × {z // z ∈ G.vertices}) _ =>
          (distNat_eq_dist pq.1.2 pq.2.2 (hConn pq.1 pq.2)).symm
      rw [hzip, ← foldl_add_zero_eq_sum, hπ_sum, ← hs_sub, ← ht_sub,
        distNat_eq_dist (π_sub.head hπ_sub_ne).2 (π_sub.getLast hπ_sub_ne).2 (hConn _ _)]
    simp only [w_full, Walk.length_append, hpre_len, hmid_dist, hsuf_len]
    rw [← distNat_eq_dist u_st.2 v_en.2 (hConn u_st v_en), hu_st, hv_en, ← hlenOk, ← hs_sub,
      ← show (π_sub.getLast hπ_sub_ne).1 = π.reverse.headD 0 from ht_sub,
      distNat_eq_dist (π_sub.head hπ_sub_ne).2 (π_sub.getLast hπ_sub_ne).2 (hConn _ _)]
    simp only [Subtype.coe_eta]; omega
  -- Check eccentricity of `P' := {z | z ∈ w_full.support}` via
  -- `cluster_ecc_from_covered_requirements`!
  set P' : Set {z // z ∈ G.vertices} := {z | z ∈ w_full.support}
  have hP'L : {z | z.1 ∈ L} ⊆ P' := fun z hz => by
    have hzπ := hL_in_π z.1 hz
    have hz_sub : z ∈ π_sub := by
      simp only [π_sub, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      exact ⟨z.1, hzπ, Subtype.ext rfl⟩
    exact (Walk.mem_support_append_iff _ _).mpr (Or.inr ((Walk.mem_support_append_iff _ _).mpr
      (Or.inl (hw_mid_π z hz_sub))))
  have hP'ps : ∀ v ∈ pre ++ suf, ∃ w ∈ P', w.1 = v := fun v hv => by
    rcases List.mem_append.mp hv with h1 | h2
    · obtain ⟨w, rfl, hw⟩ := hpre_sup v h1
      exact ⟨w, (Walk.mem_support_append_iff _ _).mpr (Or.inl hw), rfl⟩
    · obtain ⟨w, rfl, hw⟩ := hsuf_sup v h2
      exact ⟨w, (Walk.mem_support_append_iff _ _).mpr (Or.inr ((Walk.mem_support_append_iff _ _).mpr
        (Or.inr hw))), rfl⟩
  have hP'R1 : ∀ r ∈ ({z | z.1 ∈ R₁} : Set {z // z ∈ G.vertices}),
      (1 : ℕ∞) < edistSet G.induced r {z | z.1 ∈ L} → ∃ s' ∈ P', G.induced.Adj s' r := by
    intro r hrR1 hgt1
    have hgt1_nat : 1 < minDistList G r.1 L := by
      rw [← Nat.cast_lt (α := ℕ∞), minDistList_eq_edistSet hConn r.2 hL_V hL_ne]; exact hgt1
    by_cases hps : ((pre ++ suf).any fun w => G.adjBool w r.1) = true
    · obtain ⟨w, hwps, hwr⟩ := List.any_eq_true.mp hps
      obtain ⟨w', hw'P', rfl⟩ := hP'ps w hwps
      exact ⟨w', hw'P', (Graph.adjBool_eq_true_iff G _ _).mp hwr⟩
    · have hr_req : r.1 ∈ reqs :=
      List.mem_append_left _ (List.mem_filter.mpr ⟨hrR1, by simp [hgt1_nat, hps]⟩)
      obtain ⟨c, hc_in, hr_c⟩ := hcov r.1 hr_req
      obtain ⟨seg, hseg_in, rfl⟩ := hchosen_in c hc_in
      rcases List.mem_append.mp hr_c with h1 | h2
      · obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp (List.mem_filter.mp h1).2
        obtain ⟨w', hw's, rfl⟩ := List.mem_map.mp hw
        exact ⟨w', (Walk.mem_support_append_iff _ _).mpr
          (Or.inr ((Walk.mem_support_append_iff _ _).mpr
            (Or.inl (hw_mid_segs seg hseg_in w' hw's)))), (Graph.adjBool_eq_true_iff G _ _).mp hwr⟩
      · obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp (List.mem_filter.mp h2).2
        obtain ⟨w', hw's, rfl⟩ := List.mem_map.mp hw
        -- Wait: `r ∈ R₁` and `r ∈ R₂` are disjoint!
        exfalso
        have hdisj : ∀ z, z ∈ R₁ → z ∈ R₂ → False := by
          intro z hz1 hz2
          simp only [R₁, R₂, List.mem_map, List.mem_filter, mem_zipIdx_zero_iff, Prod.exists,
            Bool.and_eq_true, Bool.not_eq_true'] at hz1 hz2
          obtain ⟨_, i, ⟨⟨hi, hgi⟩, hb0, hb1⟩, rfl⟩ := hz1
          obtain ⟨_, j, ⟨⟨hj, hgj⟩, hb0', hb1'⟩, heq⟩ := hz2
          have hij : i = j := by
            have := List.Nodup.getElem_inj_iff hUnd |>.mp (hgi.trans (heq.symm.trans hgj.symm))
            exact this
          subst hij; simp [hb0] at hb0'
        exact hdisj r.1 hrR1 (List.mem_filter.mp h2).1
  have hP'R2 : ∀ r ∈ ({z | z.1 ∈ R₂} : Set {z // z ∈ G.vertices}),
      (2 : ℕ∞) < edistSet G.induced r {z | z.1 ∈ L} → ∃ s' ∈ P', G.induced.edist s' r ≤ 2 := by
    intro r hrR2 hgt2
    have hgt2_nat : 2 < minDistList G r.1 L := by
      rw [← Nat.cast_lt (α := ℕ∞), minDistList_eq_edistSet hConn r.2 hL_V hL_ne]; exact hgt2
    by_cases hps : ((pre ++ suf).any fun w => decide (distNat G w r.1 ≤ 2)) = true
    · obtain ⟨w, hwps, hwr⟩ := List.any_eq_true.mp hps
      obtain ⟨w', hw'P', rfl⟩ := hP'ps w hwps
      refine ⟨w', hw'P', ?_⟩
      rw [← SimpleGraph.Reachable.coe_dist_eq_edist (hConn w' r),
        ← distNat_eq_dist w'.2 r.2 (hConn w' r)]
      exact_mod_cast decide_eq_true_eq.mp hwr
    · have hr_req : r.1 ∈ reqs :=
      List.mem_append_right _ (List.mem_filter.mpr ⟨hrR2, by simp [hgt2_nat, hps]⟩)
      obtain ⟨c, hc_in, hr_c⟩ := hcov r.1 hr_req
      obtain ⟨seg, hseg_in, rfl⟩ := hchosen_in c hc_in
      rcases List.mem_append.mp hr_c with h1 | h2
      · obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp (List.mem_filter.mp h1).2
        obtain ⟨w', hw's, rfl⟩ := List.mem_map.mp hw
        exact ⟨w', (Walk.mem_support_append_iff _ _).mpr
            (Or.inr ((Walk.mem_support_append_iff _ _).mpr
              (Or.inl (hw_mid_segs seg hseg_in w' hw's)))),
          ((SimpleGraph.edist_le_one_iff_adj_or_eq).mpr
            (Or.inl (Graph.induced_adj.mpr ((Graph.adjBool_eq_true_iff G _ _).mp hwr)))).trans
              (by decide : (1 : ℕ∞) ≤ 2)⟩
      · obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp (List.mem_filter.mp h2).2
        obtain ⟨w', hw's, rfl⟩ := List.mem_map.mp hw
        refine ⟨w', (Walk.mem_support_append_iff _ _).mpr
          (Or.inr ((Walk.mem_support_append_iff _ _).mpr
            (Or.inl (hw_mid_segs seg hseg_in w' hw's)))), ?_⟩
        rw [← SimpleGraph.Reachable.coe_dist_eq_edist (hConn w' r),
          ← distNat_eq_dist w'.2 r.2 (hConn w' r)]
        exact_mod_cast decide_eq_true_eq.mp hwr
  have hcov_all := cluster_ecc_from_covered_requirements hP'L hP'R1 hP'R2
  rw [mem_MESP_iff]
  refine ⟨hConn, hasMESP_iff.mpr
    ⟨u_st, v_en, w_full, hw_full_sp, hasEccentricityLe_iff.mpr fun z => ?_⟩⟩
  by_cases hk1 : k = 1
  · rw [show x.target = 1 from hk1]
    rw [hk1] at hdeltaOk hk1Ok
    simp only [decide_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      Bool.not_true, Bool.false_or] at hdeltaOk hk1Ok
    by_cases hzU : z.1 ∈ U
    · refine exists_le_of_edistSet_le w_full.support.finite_toSet ((hcov_all z).trans ?_)
      rw [← clusterDeltaNat_eq hConn hL_V hR1_V hR2_V hL_ne z.2]
      exact_mod_cast hdeltaOk.1 z.1 hzU
    · have hzRem : z.1 ∈ vs.filter fun v => decide (v ∉ U) :=
        List.mem_filter.mpr ⟨Graph.mem_distinctVertices.mpr z.2, decide_eq_true hzU⟩
      have hle2 := hdeltaOk.2 z.1 hzRem
      by_cases hle1 : clusterDeltaNat G L R₁ R₂ z.1 ≤ 1
      · refine exists_le_of_edistSet_le w_full.support.finite_toSet ((hcov_all z).trans ?_)
        rw [← clusterDeltaNat_eq hConn hL_V hR1_V hR2_V hL_ne z.2]
        exact_mod_cast hle1
      · have heq2 : clusterDeltaNat G L R₁ R₂ z.1 = 2 := by omega
        have hzd2 : z.1 ∈ (vs.filter fun v => decide (v ∉ U)).filter
            fun w => decide (clusterDeltaNat G L R₁ R₂ w = 2) :=
          List.mem_filter.mpr ⟨hzRem, decide_eq_true heq2⟩
        rcases Bool.or_eq_true _ _ |>.mp (hk1Ok z.1 hzd2) with hps | hact
        · rw [hitsClosedNbhd_eq] at hps
          obtain ⟨w, hwps, hhit⟩ := List.any_eq_true.mp hps
          obtain ⟨w', hw'P', rfl⟩ := hP'ps w hwps
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hhit
          exact ⟨w', hw'P',
            (SimpleGraph.edist_le_one_iff_adj_or_eq).mpr ((hhit.imp (fun h =>
              (Subtype.ext h).symm) (fun h =>
              ((Graph.adjBool_eq_true_iff G _ _).mp h).symm)).symm)⟩
        · obtain ⟨pq, hpq, hfc⟩ := List.any_eq_true.mp hact
          obtain ⟨seg, hseg_in, hhit⟩ := hk1_in pq hpq z.1 (by rwa [hk1])
          rw [hitsClosedNbhd_eq] at hhit
          obtain ⟨w, hw, hhitw⟩ := List.any_eq_true.mp hhit
          obtain ⟨w', hw's, rfl⟩ := List.mem_map.mp hw
          have hw'P' : w' ∈ P' := (Walk.mem_support_append_iff _ _).mpr (Or.inr
            ((Walk.mem_support_append_iff _ _).mpr (Or.inl (hw_mid_segs seg hseg_in w' hw's))))
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hhitw
          exact ⟨w', hw'P',
            (SimpleGraph.edist_le_one_iff_adj_or_eq).mpr ((hhitw.imp (fun h =>
              (Subtype.ext h).symm) (fun h =>
              ((Graph.adjBool_eq_true_iff G _ _).mp h).symm)).symm)⟩
  · simp only [hk1, ↓reduceIte, List.all_eq_true, decide_eq_true_eq] at hdeltaOk
    refine exists_le_of_edistSet_le w_full.support.finite_toSet ((hcov_all z).trans ?_)
    rw [← clusterDeltaNat_eq hConn hL_V hR1_V hR2_V hL_ne z.2]
    exact_mod_cast hdeltaOk z.1 (Graph.mem_distinctVertices.mpr z.2)

/-- Combined soundness and completeness of `clusterCheckMask`. -/
theorem clusterCheckMask_correct {x : MESPInstance} {U : List ℕ}
    (hUnd : U.Nodup) (hUV : ∀ v ∈ U, v ∈ x.graph.vertices)
    (hUmod : IsModulator IsClusterGraph x.graph.induced {z | z.1 ∈ U}) :
    x ∈ MESP ↔ ∃ m < 2 ^ (2 * U.length), clusterCheckMask (x, U) m (2 ^ U.length) = true :=
  ⟨clusterCheckMask_complete hUnd hUV hUmod,
    fun ⟨_, _, h⟩ => clusterCheckMask_sound hUnd hUV h⟩

/-! ### 2. Polynomial-Time Certificates and FPT Theorems -/

private lemma computableInPolyTime_minDistList :
    ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × List ℕ =>
        minDistList q.1.1 q.1.2 q.2)
      (encPair (encPair encGraph encNat) (encList encNat)) encUnary := by
  simp only [minDistList_eq_foldl]
  set encQ := encPair (encPair encGraph encNat) (encList encNat)
  set encS := encPair (encPair (encPair encGraph encNat) encUnary) encNat
  have hacc : ComputableInPolyTime (fun u : ((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ => u.1.2)
      encS encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hG : ComputableInPolyTime (fun u : ((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ => u.1.1.1)
      encS encGraph :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hu : ComputableInPolyTime (fun u : ((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ => u.1.1.2)
      encS encNat :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hv : ComputableInPolyTime (fun u : ((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ => u.2)
      encS encNat :=
    ComputableInPolyTime.snd _ _
  have hstep : ComputableInPolyTime
      (fun u : ((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ => min u.1.2 (distNat u.1.1.1 u.1.1.2 u.2))
      encS encUnary :=
    ComputableInPolyTime.unary_min.comp (hacc.prod (computableInPolyTime_distNat_comp hG hu hv))
  have hinit : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × List ℕ => q.1.1.distinctVertices.length + 1)
      encQ encUnary := by fun_prop
  refine ComputableInPolyTime.foldlWith (encA := encNat) (encL := encList encNat)
    (encB := encUnary) (encP := encPair encGraph encNat)
    (par := Prod.fst) (list := Prod.snd)
    (init := fun q => q.1.1.distinctVertices.length + 1)
    (step := fun p acc v => min acc (distNat p.1 p.2 v))
    (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _) hinit hstep
    hinit.polyBounded_length ?_
  intro q i _
  have hle : ∀ (l : List ℕ) (init : ℕ),
    l.foldl (fun acc v => min acc (distNat q.1.1 q.1.2 v)) init ≤ init := by
    intro l; induction l with
    | nil => intro init; exact le_rfl
    | cons v l ih => intro init; exact (ih _).trans (min_le_left _ _)
  simpa only [encUnary_apply, List.length_replicate] using hle (q.2.take i) _

private lemma computableInPolyTime_minDistList_comp {α : Type} {encIn : α ↪ List Bool}
    {fG : α → Cslib.Complexity.Graph} {fu : α → ℕ} {fS : α → List ℕ}
    (hG : ComputableInPolyTime fG encIn encGraph)
    (hu : ComputableInPolyTime fu encIn encNat)
    (hS : ComputableInPolyTime fS encIn (encList encNat)) :
    ComputableInPolyTime (fun a => minDistList (fG a) (fu a) (fS a)) encIn encUnary :=
  (computableInPolyTime_minDistList.comp ((hG.prod hu).prod hS)).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_clusterDeltaNat :
    ComputableInPolyTime
      (fun q : ((((Cslib.Complexity.Graph × List ℕ) × List ℕ) × List ℕ) × ℕ) =>
        clusterDeltaNat q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encPair encGraph (encList encNat)) (encList encNat))
        (encList encNat)) encNat) encUnary := by
  simp only [clusterDeltaNat_eq_min]
  set encQ := encPair (encPair (encPair (encPair encGraph (encList encNat)) (encList encNat))
    (encList encNat)) encNat
  have hG : ComputableInPolyTime (fun q : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) ×
      List ℕ) × ℕ => q.1.1.1.1) encQ encGraph := by fun_prop
  have hL_l : ComputableInPolyTime (fun q : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) ×
      List ℕ) × ℕ => q.1.1.1.2) encQ (encList encNat) := by fun_prop
  have hR1_l : ComputableInPolyTime (fun q : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) ×
      List ℕ) × ℕ => q.1.1.2) encQ (encList encNat) := by fun_prop
  have hR2_l : ComputableInPolyTime (fun q : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) ×
      List ℕ) × ℕ => q.1.2) encQ (encList encNat) := by fun_prop
  have hu : ComputableInPolyTime (fun q : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) ×
      List ℕ) × ℕ => q.2) encQ encNat := by fun_prop
  have hL := computableInPolyTime_minDistList_comp hG hu hL_l
  have hR1 := computableInPolyTime_minDistList_comp hG hu hR1_l
  have hR2 := computableInPolyTime_minDistList_comp hG hu hR2_l
  have h1 := ComputableInPolyTime.unary_add.comp (hR1.prod (ComputableInPolyTime.const 1))
  have h2 := ComputableInPolyTime.unary_add.comp (hR2.prod (ComputableInPolyTime.const 2))
  exact ComputableInPolyTime.unary_min.comp (hL.prod (ComputableInPolyTime.unary_min.comp
    (h1.prod h2)))

private lemma computableInPolyTime_clusterDeltaNat_comp {α : Type} {encIn : α ↪ List Bool}
    {fG : α → Cslib.Complexity.Graph} {fL fR1 fR2 : α → List ℕ} {fu : α → ℕ}
    (hG : ComputableInPolyTime fG encIn encGraph)
    (hL : ComputableInPolyTime fL encIn (encList encNat))
    (hR1 : ComputableInPolyTime fR1 encIn (encList encNat))
    (hR2 : ComputableInPolyTime fR2 encIn (encList encNat))
    (hu : ComputableInPolyTime fu encIn encNat) :
    ComputableInPolyTime (fun a => clusterDeltaNat (fG a) (fL a) (fR1 a) (fR2 a) (fu a))
      encIn encUnary :=
  (computableInPolyTime_clusterDeltaNat.comp ((((hG.prod hL).prod hR1).prod hR2).prod hu)).of_enc_eq
    fun _ => rfl

private lemma computableInPolyTime_hitsClosedNbhd :
    ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × List ℕ => hitsClosedNbhd q.1.1 q.1.2 q.2)
      (encPair (encPair encGraph encNat) (encList encNat)) encBool := by
  simp only [hitsClosedNbhd_eq]
  set encS := encPair (encPair (encPair encGraph encNat) (encList encNat)) encNat
  refine ComputableInPolyTime.anyWithInput (ComputableInPolyTime.snd _ _) ?_
  have hG : ComputableInPolyTime (fun u : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ => u.1.1.1)
      encS encGraph := by fun_prop
  have hz : ComputableInPolyTime (fun u : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ => u.1.1.2)
      encS encNat := by fun_prop
  have hw : ComputableInPolyTime (fun u : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ => u.2)
      encS encNat := by fun_prop
  have heq : ComputableInPolyTime
      (fun u : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ => decide (u.2 = u.1.1.2))
      encS encBool :=
    (ComputableInPolyTime.beq hw hz).of_enc_eq fun _ => by simp [beq_eq_decide]
  have hadj := Graph.computableInPolyTime_adjBool_comp hG hw hz
  exact ComputableInPolyTime.bool_or' heq hadj

private lemma computableInPolyTime_hitsClosedNbhd_comp {α : Type} {encIn : α ↪ List Bool}
    {fG : α → Cslib.Complexity.Graph} {fz : α → ℕ} {fS : α → List ℕ}
    (hG : ComputableInPolyTime fG encIn encGraph)
    (hz : ComputableInPolyTime fz encIn encNat)
    (hS : ComputableInPolyTime fS encIn (encList encNat)) :
    ComputableInPolyTime (fun a => hitsClosedNbhd (fG a) (fz a) (fS a)) encIn encBool :=
  (computableInPolyTime_hitsClosedNbhd.comp ((hG.prod hz).prod hS)).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_singletonMap {α : Type} {encIn : α ↪ List Bool}
    {list : α → List ℕ} (hlist : ComputableInPolyTime list encIn (encList encNat)) :
    ComputableInPolyTime (fun q => (list q).map fun x => [x]) encIn (encList (encList encNat)) := by
  have hs : ComputableInPolyTime (fun p : α × ℕ => [p.2]) (encPair encIn encNat)
      (encList encNat) :=
    ((ComputableInPolyTime.cons encNat).comp
      ((ComputableInPolyTime.snd encIn encNat).prod
        (ComputableInPolyTime.const ([] : List ℕ)))).of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.mapWithInput hlist hs

private lemma computableInPolyTime_pairMap {α : Type} {encIn : α ↪ List Bool}
    {list : α → List ℕ} {fst : α → ℕ}
    (hlist : ComputableInPolyTime list encIn (encList encNat))
    (hfst : ComputableInPolyTime fst encIn encNat) :
    ComputableInPolyTime (fun q => (list q).map fun y => [fst q, y]) encIn
      (encList (encList encNat)) := by
  have hs : ComputableInPolyTime (fun p : α × ℕ => [fst p.1, p.2]) (encPair encIn encNat)
      (encList encNat) :=
    ((ComputableInPolyTime.cons encNat).comp
      ((hfst.comp (ComputableInPolyTime.fst encIn encNat)).prod
        ((ComputableInPolyTime.cons encNat).comp
          ((ComputableInPolyTime.snd encIn encNat).prod
            (ComputableInPolyTime.const ([] : List ℕ)))))).of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.mapWithInput hlist hs

private lemma computableInPolyTime_remVertices {α : Type} {encIn : α ↪ List Bool}
    {fG : α → Cslib.Complexity.Graph} {fU : α → List ℕ}
    (hG : ComputableInPolyTime fG encIn encGraph)
    (hU : ComputableInPolyTime fU encIn (encList encNat)) :
    ComputableInPolyTime (fun a => (fG a).distinctVertices.filter fun v => decide (v ∉ fU a))
      encIn (encList encNat) :=
  ComputableInPolyTime.filterWithInput (Graph.computableInPolyTime_distinctVertices.comp hG)
    (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.decide_mem (hU.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _)))

private lemma computableInPolyTime_clusterCands :
    ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ =>
          clusterCands q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat)
      (encList (encList encNat)) := by
  simp only [clusterCands_eq]
  set encQ := encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat
  have hG : ComputableInPolyTime (fun q : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => q.1.1.1)
      encQ encGraph := by fun_prop
  have hU : ComputableInPolyTime (fun q : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => q.1.1.2)
      encQ (encList encNat) := by fun_prop
  have ha : ComputableInPolyTime (fun q : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => q.1.2)
      encQ encNat := by fun_prop
  have hb : ComputableInPolyTime (fun q : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => q.2)
      encQ encNat := by fun_prop
  have hrem := computableInPolyTime_remVertices hG hU
  have hd := computableInPolyTime_distNat_comp hG ha hb
  have hd2 := ComputableInPolyTime.unary_beq hd (ComputableInPolyTime.const 2)
  have hd3 := ComputableInPolyTime.unary_beq hd (ComputableInPolyTime.const 3)
  have hbr2 : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ =>
        ((q.1.1.1.distinctVertices.filter fun v => decide (v ∉ q.1.1.2)).filter
          fun x => q.1.1.1.adjBool q.1.2 x && q.1.1.1.adjBool x q.2).map fun x => [x])
      encQ (encList (encList encNat)) := by
    refine computableInPolyTime_singletonMap (ComputableInPolyTime.filterWithInput hrem ?_)
    have hf1 := ComputableInPolyTime.fst encQ encNat
    exact ComputableInPolyTime.bool_and'
      (Graph.computableInPolyTime_adjBool_comp (hG.comp hf1) (ha.comp hf1)
        (ComputableInPolyTime.snd _ _))
      (Graph.computableInPolyTime_adjBool_comp (hG.comp hf1) (ComputableInPolyTime.snd _ _)
        (hb.comp hf1))
  have hbr3 : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ =>
        (q.1.1.1.distinctVertices.filter fun v => decide (v ∉ q.1.1.2)).flatMap fun x =>
          ((q.1.1.1.distinctVertices.filter fun v => decide (v ∉ q.1.1.2)).filter
            fun y => q.1.1.1.adjBool q.1.2 x && q.1.1.1.adjBool x y && q.1.1.1.adjBool y q.2).map
            fun y => [x, y])
      encQ (encList (encList encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrem ?_
    have hf1 := ComputableInPolyTime.fst encQ encNat
    have hx := ComputableInPolyTime.snd encQ encNat
    refine computableInPolyTime_pairMap
      (ComputableInPolyTime.filterWithInput (hrem.comp hf1) ?_) hx
    have hf2 := ComputableInPolyTime.fst (encPair encQ encNat) encNat
    have hy := ComputableInPolyTime.snd (encPair encQ encNat) encNat
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (Graph.computableInPolyTime_adjBool_comp (hG.comp (hf1.comp hf2)) (ha.comp (hf1.comp hf2))
          (hx.comp hf2))
        (Graph.computableInPolyTime_adjBool_comp (hG.comp (hf1.comp hf2)) (hx.comp hf2) hy))
      (Graph.computableInPolyTime_adjBool_comp (hG.comp (hf1.comp hf2)) hy (hb.comp (hf1.comp hf2)))
  exact hd2.ite' hbr2 (hd3.ite' hbr3 (ComputableInPolyTime.const []))

private lemma computableInPolyTime_clusterCands_comp {α : Type} {encIn : α ↪ List Bool}
    {fG : α → Cslib.Complexity.Graph} {fU : α → List ℕ} {fa fb : α → ℕ}
    (hG : ComputableInPolyTime fG encIn encGraph)
    (hU : ComputableInPolyTime fU encIn (encList encNat))
    (ha : ComputableInPolyTime fa encIn encNat)
    (hb : ComputableInPolyTime fb encIn encNat) :
    ComputableInPolyTime (fun a => clusterCands (fG a) (fU a) (fa a) (fb a))
      encIn (encList (encList encNat)) :=
  (computableInPolyTime_clusterCands.comp (((hG.prod hU).prod ha).prod hb)).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_clusterFilterK1 :
    ComputableInPolyTime
      (fun q : (((((Cslib.Complexity.Graph × ℕ) × List ℕ) × List ℕ) × List ℕ) × List ℕ) × List
        (List ℕ) =>
        clusterFilterK1 q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encPair (encPair (encPair encGraph encNat) (encList encNat))
        (encList encNat)) (encList encNat)) (encList encNat)) (encList (encList encNat)))
      (encList (encList encNat)) := by
  simp only [clusterFilterK1_eq]
  set encQ := encPair (encPair (encPair (encPair (encPair (encPair encGraph encNat)
    (encList encNat)) (encList encNat)) (encList encNat)) (encList encNat))
    (encList (encList encNat))
  have hG : ComputableInPolyTime (fun q : (((((Cslib.Complexity.Graph × ℕ) × List ℕ) × List ℕ) ×
      List ℕ) × List ℕ) × List (List ℕ) => q.1.1.1.1.1.1) encQ encGraph := by fun_prop
  have hk : ComputableInPolyTime (fun q : (((((Cslib.Complexity.Graph × ℕ) × List ℕ) × List ℕ) ×
      List ℕ) × List ℕ) × List (List ℕ) => q.1.1.1.1.1.2) encQ encNat := by fun_prop
  have hU : ComputableInPolyTime (fun q : (((((Cslib.Complexity.Graph × ℕ) × List ℕ) × List ℕ) ×
      List ℕ) × List ℕ) × List (List ℕ) => q.1.1.1.1.2) encQ (encList encNat) := by fun_prop
  have hL : ComputableInPolyTime (fun q : (((((Cslib.Complexity.Graph × ℕ) × List ℕ) × List ℕ) ×
      List ℕ) × List ℕ) × List (List ℕ) => q.1.1.1.2) encQ (encList encNat) := by fun_prop
  have hR1 : ComputableInPolyTime (fun q : (((((Cslib.Complexity.Graph × ℕ) × List ℕ) × List ℕ) ×
      List ℕ) × List ℕ) × List (List ℕ) => q.1.1.2) encQ (encList encNat) := by fun_prop
  have hR2 : ComputableInPolyTime (fun q : (((((Cslib.Complexity.Graph × ℕ) × List ℕ) × List ℕ) ×
      List ℕ) × List ℕ) × List (List ℕ) => q.1.2) encQ (encList encNat) := by fun_prop
  have hcands : ComputableInPolyTime (fun q : (((((Cslib.Complexity.Graph × ℕ) × List ℕ) ×
      List ℕ) × List ℕ) × List ℕ) × List (List ℕ) => q.2) encQ (encList (encList encNat)) := by
    fun_prop
  have hk1 : ComputableInPolyTime
      (fun q : (((((Cslib.Complexity.Graph × ℕ) × List ℕ) × List ℕ) × List ℕ) × List ℕ) × List
        (List ℕ) => decide (q.1.1.1.1.1.2 = 1)) encQ encBool :=
    (ComputableInPolyTime.beq hk (ComputableInPolyTime.const 1)).of_enc_eq
      fun _ => by simp [beq_eq_decide]
  have hrem := computableInPolyTime_remVertices hG hU
  have hd2 : ComputableInPolyTime
      (fun q : (((((Cslib.Complexity.Graph × ℕ) × List ℕ) × List ℕ) × List ℕ) × List ℕ) × List
        (List ℕ) =>
        (q.1.1.1.1.1.1.distinctVertices.filter fun v => decide (v ∉ q.1.1.1.1.2)).filter
          fun z => decide (clusterDeltaNat q.1.1.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 z = 2))
      encQ (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hrem ?_
    have hf1 := ComputableInPolyTime.fst encQ encNat
    exact (ComputableInPolyTime.unary_beq
      (computableInPolyTime_clusterDeltaNat_comp (hG.comp hf1) (hL.comp hf1) (hR1.comp hf1)
        (hR2.comp hf1) (ComputableInPolyTime.snd _ _))
      (ComputableInPolyTime.const 2)).of_enc_eq fun _ => by simp [beq_eq_decide]
  have hfilt : ComputableInPolyTime
      (fun q : (((((Cslib.Complexity.Graph × ℕ) × List ℕ) × List ℕ) × List ℕ) × List ℕ) × List
        (List ℕ) =>
        q.2.filter fun seg =>
          ((q.1.1.1.1.1.1.distinctVertices.filter fun v => decide (v ∉ q.1.1.1.1.2)).filter
            fun z => decide (clusterDeltaNat q.1.1.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 z = 2)).all
            fun z => !(q.2.any (hitsClosedNbhd q.1.1.1.1.1.1 z)) ||
              hitsClosedNbhd q.1.1.1.1.1.1 z seg)
      encQ (encList (encList encNat)) := by
    refine ComputableInPolyTime.filterWithInput hcands ?_
    have hf1 := ComputableInPolyTime.fst encQ (encList encNat)
    have hseg := ComputableInPolyTime.snd encQ (encList encNat)
    refine ComputableInPolyTime.allWithInput (hd2.comp hf1) ?_
    have hf2 := ComputableInPolyTime.fst (encPair encQ (encList encNat)) encNat
    have hz := ComputableInPolyTime.snd (encPair encQ (encList encNat)) encNat
    have hany := ComputableInPolyTime.anyWithInput (hcands.comp (hf1.comp hf2))
      (test := fun u seg => hitsClosedNbhd u.1.1.1.1.1.1.1.1 u.2 seg)
      (computableInPolyTime_hitsClosedNbhd_comp
        (hG.comp (hf1.comp (hf2.comp (ComputableInPolyTime.fst _ _))))
        (hz.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _))
    have hhit := computableInPolyTime_hitsClosedNbhd_comp (hG.comp (hf1.comp hf2)) hz
      (hseg.comp hf2)
    exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp hany) hhit
  exact hk1.ite' hfilt hcands

private lemma computableInPolyTime_clusterFilterK1_comp {α : Type} {encIn : α ↪ List Bool}
    {fG : α → Cslib.Complexity.Graph} {fk : α → ℕ} {fU fL fR1 fR2 : α → List ℕ}
    {fcands : α → List (List ℕ)}
    (hG : ComputableInPolyTime fG encIn encGraph) (hk : ComputableInPolyTime fk encIn encNat)
    (hU : ComputableInPolyTime fU encIn (encList encNat))
    (hL : ComputableInPolyTime fL encIn (encList encNat))
    (hR1 : ComputableInPolyTime fR1 encIn (encList encNat))
    (hR2 : ComputableInPolyTime fR2 encIn (encList encNat))
    (hcands : ComputableInPolyTime fcands encIn (encList (encList encNat))) :
    ComputableInPolyTime
      (fun a => clusterFilterK1 (fG a) (fk a) (fU a) (fL a) (fR1 a) (fR2 a) (fcands a))
      encIn (encList (encList encNat)) :=
  (computableInPolyTime_clusterFilterK1.comp
    ((((((hG.prod hk).prod hU).prod hL).prod hR1).prod hR2).prod hcands)).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_shortPrefixes :
    ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => shortPrefixes q.1.1 q.1.2 q.2)
      (encPair (encPair encGraph (encList encNat)) encNat) (encList (encList encNat)) := by
  simp only [shortPrefixes_eq]
  set encQ := encPair (encPair encGraph (encList encNat)) encNat
  have hG : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => q.1.1)
      encQ encGraph := by fun_prop
  have hU : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => q.1.2)
      encQ (encList encNat) := by fun_prop
  have hs : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => q.2)
      encQ encNat := by fun_prop
  have hrem := computableInPolyTime_remVertices hG hU
  have hnbr : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
        (q.1.1.distinctVertices.filter fun v => decide (v ∉ q.1.2)).filter
          fun x => q.1.1.adjBool x q.2)
      encQ (encList encNat) :=
    ComputableInPolyTime.filterWithInput hrem
      (Graph.computableInPolyTime_adjBool_comp (hG.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) (hs.comp (ComputableInPolyTime.fst _ _)))
  have h1 := computableInPolyTime_singletonMap hnbr
  have h2 : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
        ((q.1.1.distinctVertices.filter fun v => decide (v ∉ q.1.2)).filter
          fun x => q.1.1.adjBool x q.2).flatMap fun x =>
          ((q.1.1.distinctVertices.filter fun v => decide (v ∉ q.1.2)).filter
            fun y => q.1.1.adjBool y x && !q.1.1.adjBool y q.2).map fun y => [y, x])
      encQ (encList (encList encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hnbr ?_
    have hf1 := ComputableInPolyTime.fst encQ encNat
    have hx := ComputableInPolyTime.snd encQ encNat
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.filterWithInput (hrem.comp hf1) ?_) ?_
    · have hf2 := ComputableInPolyTime.fst (encPair encQ encNat) encNat
      have hy := ComputableInPolyTime.snd (encPair encQ encNat) encNat
      exact ComputableInPolyTime.bool_and'
        (Graph.computableInPolyTime_adjBool_comp (hG.comp (hf1.comp hf2)) hy (hx.comp hf2))
        (ComputableInPolyTime.bool_not.comp
          (Graph.computableInPolyTime_adjBool_comp (hG.comp (hf1.comp hf2)) hy
            (hs.comp (hf1.comp hf2))))
    · have hf2 := ComputableInPolyTime.fst (encPair encQ encNat) encNat
      have hy := ComputableInPolyTime.snd (encPair encQ encNat) encNat
      exact ((ComputableInPolyTime.cons encNat).comp
        (hy.prod ((ComputableInPolyTime.cons encNat).comp
          ((hx.comp hf2).prod (ComputableInPolyTime.const ([] : List ℕ)))))).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.listAppend (encList encNat)).comp
    (((ComputableInPolyTime.listAppend (encList encNat)).comp
      ((ComputableInPolyTime.const [[]]).prod h1)).prod h2)

private lemma computableInPolyTime_shortPrefixes_comp {α : Type} {encIn : α ↪ List Bool}
    {fG : α → Cslib.Complexity.Graph} {fU : α → List ℕ} {fs : α → ℕ}
    (hG : ComputableInPolyTime fG encIn encGraph)
    (hU : ComputableInPolyTime fU encIn (encList encNat))
    (hs : ComputableInPolyTime fs encIn encNat) :
    ComputableInPolyTime (fun a => shortPrefixes (fG a) (fU a) (fs a))
      encIn (encList (encList encNat)) :=
  (computableInPolyTime_shortPrefixes.comp ((hG.prod hU).prod hs)).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_shortSuffixes :
    ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => shortSuffixes q.1.1 q.1.2 q.2)
      (encPair (encPair encGraph (encList encNat)) encNat) (encList (encList encNat)) := by
  simp only [shortSuffixes_eq]
  set encQ := encPair (encPair encGraph (encList encNat)) encNat
  have hG : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => q.1.1)
      encQ encGraph := by fun_prop
  have hU : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => q.1.2)
      encQ (encList encNat) := by fun_prop
  have ht : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => q.2)
      encQ encNat := by fun_prop
  have hrem := computableInPolyTime_remVertices hG hU
  have hnbr : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
        (q.1.1.distinctVertices.filter fun v => decide (v ∉ q.1.2)).filter
          fun x => q.1.1.adjBool q.2 x)
      encQ (encList encNat) :=
    ComputableInPolyTime.filterWithInput hrem
      (Graph.computableInPolyTime_adjBool_comp (hG.comp (ComputableInPolyTime.fst _ _))
        (ht.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _))
  have h1 := computableInPolyTime_singletonMap hnbr
  have h2 : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
        ((q.1.1.distinctVertices.filter fun v => decide (v ∉ q.1.2)).filter
          fun x => q.1.1.adjBool q.2 x).flatMap fun x =>
          ((q.1.1.distinctVertices.filter fun v => decide (v ∉ q.1.2)).filter
            fun y => q.1.1.adjBool x y && !q.1.1.adjBool q.2 y).map fun y => [x, y])
      encQ (encList (encList encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hnbr ?_
    have hf1 := ComputableInPolyTime.fst encQ encNat
    have hx := ComputableInPolyTime.snd encQ encNat
    refine computableInPolyTime_pairMap
      (ComputableInPolyTime.filterWithInput (hrem.comp hf1) ?_) hx
    have hf2 := ComputableInPolyTime.fst (encPair encQ encNat) encNat
    have hy := ComputableInPolyTime.snd (encPair encQ encNat) encNat
    exact ComputableInPolyTime.bool_and'
      (Graph.computableInPolyTime_adjBool_comp (hG.comp (hf1.comp hf2)) (hx.comp hf2) hy)
      (ComputableInPolyTime.bool_not.comp
        (Graph.computableInPolyTime_adjBool_comp (hG.comp (hf1.comp hf2))
          (ht.comp (hf1.comp hf2)) hy))
  exact (ComputableInPolyTime.listAppend (encList encNat)).comp
    (((ComputableInPolyTime.listAppend (encList encNat)).comp
      ((ComputableInPolyTime.const [[]]).prod h1)).prod h2)

private lemma computableInPolyTime_shortSuffixes_comp {α : Type} {encIn : α ↪ List Bool}
    {fG : α → Cslib.Complexity.Graph} {fU : α → List ℕ} {ft : α → ℕ}
    (hG : ComputableInPolyTime fG encIn encGraph)
    (hU : ComputableInPolyTime fU encIn (encList encNat))
    (ht : ComputableInPolyTime ft encIn encNat) :
    ComputableInPolyTime (fun a => shortSuffixes (fG a) (fU a) (ft a))
      encIn (encList (encList encNat)) :=
  (computableInPolyTime_shortSuffixes.comp ((hG.prod hU).prod ht)).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_clusterCheckPreSuf :
    ComputableInPolyTime
      (fun q : (((((((Cslib.Complexity.Graph × ℕ) × List ℕ) × List ℕ) × List ℕ) ×
        List ℕ) × List ℕ) × ℕ) × (List ℕ × List ℕ) =>
        clusterCheckPreSuf q.1.1.1.1.1.1.1.1 q.1.1.1.1.1.1.1.2 q.1.1.1.1.1.1.2
          q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2.1 q.2.2)
      (encPair (encPair (encPair (encPair (encPair (encPair (encPair (encPair encGraph encNat)
        (encList encNat)) (encList encNat)) (encList encNat)) (encList encNat)) (encList encNat))
        encUnary) (encPair (encList encNat) (encList encNat)))
      encBool := by
  simp only [clusterCheckPreSuf_eq]
  set encQ := encPair (encPair (encPair (encPair (encPair (encPair (encPair (encPair encGraph
    encNat) (encList encNat)) (encList encNat)) (encList encNat)) (encList encNat))
    (encList encNat)) encUnary) (encPair (encList encNat) (encList encNat))
  let Q := (((((((Cslib.Complexity.Graph × ℕ) × List ℕ) × List ℕ) × List ℕ) ×
    List ℕ) × List ℕ) × ℕ) × (List ℕ × List ℕ)
  have hG : ComputableInPolyTime (fun q : Q => q.1.1.1.1.1.1.1.1) encQ encGraph := by fun_prop
  have hk : ComputableInPolyTime (fun q : Q => q.1.1.1.1.1.1.1.2) encQ encNat := by fun_prop
  have hU : ComputableInPolyTime (fun q : Q => q.1.1.1.1.1.1.2) encQ (encList encNat) := by
    fun_prop
  have hL : ComputableInPolyTime (fun q : Q => q.1.1.1.1.1.2) encQ (encList encNat) := by fun_prop
  have hR1 : ComputableInPolyTime (fun q : Q => q.1.1.1.1.2) encQ (encList encNat) := by fun_prop
  have hR2 : ComputableInPolyTime (fun q : Q => q.1.1.1.2) encQ (encList encNat) := by fun_prop
  have hπ : ComputableInPolyTime (fun q : Q => q.1.1.2) encQ (encList encNat) := by fun_prop
  have hN : ComputableInPolyTime (fun q : Q => q.1.2) encQ encUnary := by fun_prop
  have hpre : ComputableInPolyTime (fun q : Q => q.2.1) encQ (encList encNat) := by fun_prop
  have hsuf : ComputableInPolyTime (fun q : Q => q.2.2) encQ (encList encNat) := by fun_prop
  have hps : ComputableInPolyTime (fun q : Q => q.2.1 ++ q.2.2) encQ (encList encNat) :=
    (ComputableInPolyTime.listAppend encNat).comp (hpre.prod hsuf)
  have hrem := computableInPolyTime_remVertices hG hU
  have hact : ComputableInPolyTime
      (fun q : Q => (q.1.1.2.zip q.1.1.2.tail).filter fun pq =>
        decide (2 ≤ distNat q.1.1.1.1.1.1.1.1 pq.1 pq.2))
      encQ (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.filterWithInput
      ((ComputableInPolyTime.zip encNat encNat).comp
        (hπ.prod ((ComputableInPolyTime.listTail encNat).comp hπ))) ?_
    have hf1 := ComputableInPolyTime.fst encQ (encPair encNat encNat)
    have hpq := ComputableInPolyTime.snd encQ (encPair encNat encNat)
    exact ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.const 2).prod
      (computableInPolyTime_distNat_comp (hG.comp hf1)
        ((ComputableInPolyTime.fst _ _).comp hpq)
        ((ComputableInPolyTime.snd _ _).comp hpq)))
  have hlenOk : ComputableInPolyTime
      (fun q : Q => decide (q.2.1.length + distNat q.1.1.1.1.1.1.1.1 (q.1.1.2.headD 0)
          (q.1.1.2.reverse.headD 0) + q.2.2.length =
        distNat q.1.1.1.1.1.1.1.1 ((q.2.1 ++ [q.1.1.2.headD 0]).headD 0)
          (([q.1.1.2.reverse.headD 0] ++ q.2.2).reverse.headD 0)))
      encQ encBool := by
    have hs := ComputableInPolyTime.listHeadDWithInput hπ (ComputableInPolyTime.const 0)
    have ht := ComputableInPolyTime.listHeadDWithInput
      ((ComputableInPolyTime.listReverse encNat).comp hπ) (ComputableInPolyTime.const 0)
    have hst := ComputableInPolyTime.listHeadDWithInput
      ((ComputableInPolyTime.listAppend encNat).comp
        (hpre.prod ((ComputableInPolyTime.cons encNat).comp
          (hs.prod (ComputableInPolyTime.const ([] : List ℕ))))))
      (ComputableInPolyTime.const 0)
    have hfn := ComputableInPolyTime.listHeadDWithInput
      ((ComputableInPolyTime.listReverse encNat).comp
        ((ComputableInPolyTime.listAppend encNat).comp
          (((ComputableInPolyTime.cons encNat).comp
            (ht.prod (ComputableInPolyTime.const ([] : List ℕ)))).prod hsuf)))
      (ComputableInPolyTime.const 0)
    have hlhs := ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp
        (((ComputableInPolyTime.length_list encNat).comp hpre).prod
          (computableInPolyTime_distNat_comp hG hs ht))).prod
        ((ComputableInPolyTime.length_list encNat).comp hsuf))
    have hrhs := computableInPolyTime_distNat_comp hG hst hfn
    exact (ComputableInPolyTime.unary_beq hlhs hrhs).of_enc_eq fun _ => by simp [beq_eq_decide]
  have hk1 : ComputableInPolyTime (fun q : Q => decide (q.1.1.1.1.1.1.1.2 = 1)) encQ encBool :=
    (ComputableInPolyTime.beq hk (ComputableInPolyTime.const 1)).of_enc_eq
      fun _ => by simp [beq_eq_decide]
  refine ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hlenOk ?_) ?_) ?_
  · refine hk1.ite' (ComputableInPolyTime.bool_and' ?_ ?_) ?_
    · refine ComputableInPolyTime.allWithInput hU ?_
      have hf1 := ComputableInPolyTime.fst encQ encNat
      exact ComputableInPolyTime.unary_le.comp
        ((computableInPolyTime_clusterDeltaNat_comp (hG.comp hf1) (hL.comp hf1) (hR1.comp hf1)
          (hR2.comp hf1) (ComputableInPolyTime.snd _ _)).prod (ComputableInPolyTime.const 1))
    · refine ComputableInPolyTime.allWithInput hrem ?_
      have hf1 := ComputableInPolyTime.fst encQ encNat
      exact ComputableInPolyTime.unary_le.comp
        ((computableInPolyTime_clusterDeltaNat_comp (hG.comp hf1) (hL.comp hf1) (hR1.comp hf1)
          (hR2.comp hf1) (ComputableInPolyTime.snd _ _)).prod (ComputableInPolyTime.const 2))
    · refine ComputableInPolyTime.allWithInput
        (Graph.computableInPolyTime_distinctVertices.comp hG) ?_
      have hf1 := ComputableInPolyTime.fst encQ encNat
      exact ComputableInPolyTime.binary_le'
        (ComputableInPolyTime.unary_to_binary.comp
          (computableInPolyTime_clusterDeltaNat_comp (hG.comp hf1) (hL.comp hf1) (hR1.comp hf1)
            (hR2.comp hf1) (ComputableInPolyTime.snd _ _)))
        (hk.comp hf1)
  · refine ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp hk1)
      (ComputableInPolyTime.allWithInput (ComputableInPolyTime.filterWithInput hrem ?_) ?_)
    · have hf1 := ComputableInPolyTime.fst encQ encNat
      exact (ComputableInPolyTime.unary_beq
        (computableInPolyTime_clusterDeltaNat_comp (hG.comp hf1) (hL.comp hf1) (hR1.comp hf1)
          (hR2.comp hf1) (ComputableInPolyTime.snd _ _))
        (ComputableInPolyTime.const 2)).of_enc_eq fun _ => by simp [beq_eq_decide]
    · have hf1 := ComputableInPolyTime.fst encQ encNat
      have hz := ComputableInPolyTime.snd encQ encNat
      have hhit := computableInPolyTime_hitsClosedNbhd_comp (hG.comp hf1) hz (hps.comp hf1)
      refine ComputableInPolyTime.bool_or' hhit
        (ComputableInPolyTime.anyWithInput (hact.comp hf1) ?_)
      have hf2 := ComputableInPolyTime.fst (encPair encQ encNat) (encPair encNat encNat)
      have hpq := ComputableInPolyTime.snd (encPair encQ encNat) (encPair encNat encNat)
      have hfc := computableInPolyTime_clusterFilterK1_comp
        (hG.comp (hf1.comp hf2)) (hk.comp (hf1.comp hf2)) (hU.comp (hf1.comp hf2))
        (hL.comp (hf1.comp hf2)) (hR1.comp (hf1.comp hf2)) (hR2.comp (hf1.comp hf2))
        (computableInPolyTime_clusterCands_comp (hG.comp (hf1.comp hf2)) (hU.comp (hf1.comp hf2))
          ((ComputableInPolyTime.fst _ _).comp hpq) ((ComputableInPolyTime.snd _ _).comp hpq))
      refine ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_not.comp
          ((ComputableInPolyTime.listIsEmpty' (encList encNat)).comp hfc))
        (ComputableInPolyTime.allWithInput hfc ?_)
      have hf3 := ComputableInPolyTime.fst
        (encPair (encPair encQ encNat) (encPair encNat encNat)) (encList encNat)
      exact computableInPolyTime_hitsClosedNbhd_comp
        (hG.comp (hf1.comp (hf2.comp hf3))) (hz.comp (hf2.comp hf3))
        (ComputableInPolyTime.snd _ _)
  · refine (computableInPolyTime_cscBoolOfPad.comp
      ((encCSCInstance_mk_polyTime ?_ ?_).prod hN)).of_enc_eq fun _ => rfl
    · refine (ComputableInPolyTime.listAppend encNat).comp
        ((ComputableInPolyTime.filterWithInput hR1 ?_).prod
          (ComputableInPolyTime.filterWithInput hR2 ?_))
      · have hf1 := ComputableInPolyTime.fst encQ encNat
        have hr := ComputableInPolyTime.snd encQ encNat
        refine ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 1).prod
            (computableInPolyTime_minDistList_comp (hG.comp hf1) hr (hL.comp hf1))))
          (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.anyWithInput (hps.comp hf1) ?_))
        have hf2 := ComputableInPolyTime.fst (encPair encQ encNat) encNat
        exact Graph.computableInPolyTime_adjBool_comp
          (hG.comp (hf1.comp hf2)) (ComputableInPolyTime.snd _ _) (hr.comp hf2)
      · have hf1 := ComputableInPolyTime.fst encQ encNat
        have hr := ComputableInPolyTime.snd encQ encNat
        refine ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 2).prod
            (computableInPolyTime_minDistList_comp (hG.comp hf1) hr (hL.comp hf1))))
          (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.anyWithInput (hps.comp hf1) ?_))
        have hf2 := ComputableInPolyTime.fst (encPair encQ encNat) encNat
        exact ComputableInPolyTime.unary_le.comp
          ((computableInPolyTime_distNat_comp (hG.comp (hf1.comp hf2))
            (ComputableInPolyTime.snd _ _) (hr.comp hf2)).prod (ComputableInPolyTime.const 2))
    · refine ComputableInPolyTime.mapWithInput hact ?_
      have hf1 := ComputableInPolyTime.fst encQ (encPair encNat encNat)
      have hpq := ComputableInPolyTime.snd encQ (encPair encNat encNat)
      have hfc := computableInPolyTime_clusterFilterK1_comp
        (hG.comp hf1) (hk.comp hf1) (hU.comp hf1) (hL.comp hf1) (hR1.comp hf1) (hR2.comp hf1)
        (computableInPolyTime_clusterCands_comp (hG.comp hf1) (hU.comp hf1)
          ((ComputableInPolyTime.fst _ _).comp hpq) ((ComputableInPolyTime.snd _ _).comp hpq))
      refine ComputableInPolyTime.mapWithInput hfc ?_
      have hf2 := ComputableInPolyTime.fst (encPair encQ (encPair encNat encNat)) (encList encNat)
      have hseg := ComputableInPolyTime.snd (encPair encQ (encPair encNat encNat)) (encList encNat)
      refine (ComputableInPolyTime.listAppend encNat).comp
        ((ComputableInPolyTime.filterWithInput (hR1.comp (hf1.comp hf2)) ?_).prod
          (ComputableInPolyTime.filterWithInput (hR2.comp (hf1.comp hf2)) ?_))
      · have hf3 := ComputableInPolyTime.fst
          (encPair (encPair encQ (encPair encNat encNat)) (encList encNat)) encNat
        have hr := ComputableInPolyTime.snd
          (encPair (encPair encQ (encPair encNat encNat)) (encList encNat)) encNat
        refine ComputableInPolyTime.anyWithInput (hseg.comp hf3) ?_
        have hf4 := ComputableInPolyTime.fst
          (encPair (encPair (encPair encQ (encPair encNat encNat)) (encList encNat)) encNat) encNat
        exact Graph.computableInPolyTime_adjBool_comp
          (hG.comp (hf1.comp (hf2.comp (hf3.comp hf4))))
          (ComputableInPolyTime.snd _ _) (hr.comp hf4)
      · have hf3 := ComputableInPolyTime.fst
          (encPair (encPair encQ (encPair encNat encNat)) (encList encNat)) encNat
        have hr := ComputableInPolyTime.snd
          (encPair (encPair encQ (encPair encNat encNat)) (encList encNat)) encNat
        refine ComputableInPolyTime.anyWithInput (hseg.comp hf3) ?_
        have hf4 := ComputableInPolyTime.fst
          (encPair (encPair (encPair encQ (encPair encNat encNat)) (encList encNat)) encNat) encNat
        exact ComputableInPolyTime.unary_le.comp
          ((computableInPolyTime_distNat_comp (hG.comp (hf1.comp (hf2.comp (hf3.comp hf4))))
            (ComputableInPolyTime.snd _ _) (hr.comp hf4)).prod (ComputableInPolyTime.const 2))

private lemma computableInPolyTime_clusterCheckPreSuf_comp {α : Type} {encIn : α ↪ List Bool}
    {fG : α → Cslib.Complexity.Graph} {fk : α → ℕ} {fU fL fR1 fR2 fπ : α → List ℕ}
    {fN : α → ℕ} {fpre fsuf : α → List ℕ}
    (hG : ComputableInPolyTime fG encIn encGraph) (hk : ComputableInPolyTime fk encIn encNat)
    (hU : ComputableInPolyTime fU encIn (encList encNat))
    (hL : ComputableInPolyTime fL encIn (encList encNat))
    (hR1 : ComputableInPolyTime fR1 encIn (encList encNat))
    (hR2 : ComputableInPolyTime fR2 encIn (encList encNat))
    (hπ : ComputableInPolyTime fπ encIn (encList encNat))
    (hN : ComputableInPolyTime fN encIn encUnary)
    (hpre : ComputableInPolyTime fpre encIn (encList encNat))
    (hsuf : ComputableInPolyTime fsuf encIn (encList encNat)) :
    ComputableInPolyTime
      (fun a => clusterCheckPreSuf (fG a) (fk a) (fU a) (fL a) (fR1 a) (fR2 a) (fπ a) (fN a)
        (fpre a) (fsuf a)) encIn encBool :=
  (computableInPolyTime_clusterCheckPreSuf.comp
    ((((((((hG.prod hk).prod hU).prod hL).prod hR1).prod hR2).prod hπ).prod hN).prod
      (hpre.prod hsuf))).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_clusterCheckMask :
    ComputableInPolyTime
      (fun p : ((MESPInstance × List ℕ) × ℕ) × ℕ => clusterCheckMask p.1.1 p.1.2 p.2)
      (encPair (encPair (encPair encMESPInstance (encList encNat)) encNat) encUnary) encBool := by
  simp only [clusterCheckMask_eq]
  set encP := encPair (encPair (encPair encMESPInstance (encList encNat)) encNat) encUnary
  have hG : ComputableInPolyTime
      (fun p : ((MESPInstance × List ℕ) × ℕ) × ℕ => p.1.1.1.graph) encP encGraph := by fun_prop
  have hk : ComputableInPolyTime
      (fun p : ((MESPInstance × List ℕ) × ℕ) × ℕ => p.1.1.1.target) encP encNat := by fun_prop
  have hU : ComputableInPolyTime
      (fun p : ((MESPInstance × List ℕ) × ℕ) × ℕ => p.1.1.2) encP (encList encNat) := by fun_prop
  have hm : ComputableInPolyTime
      (fun p : ((MESPInstance × List ℕ) × ℕ) × ℕ => p.1.2) encP encNat := by fun_prop
  have hN : ComputableInPolyTime
      (fun p : ((MESPInstance × List ℕ) × ℕ) × ℕ => p.2) encP encUnary :=
    ComputableInPolyTime.snd _ _
  have hvs : ComputableInPolyTime
      (fun p : ((MESPInstance × List ℕ) × ℕ) × ℕ => p.1.1.1.graph.distinctVertices) encP
      (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG
  have hConn := ComputableInPolyTime.bool_not.comp (computableInPolyTime_connectedBool.comp hG)
  have hn1 := ComputableInPolyTime.unary_le.comp
    (((ComputableInPolyTime.length_list encNat).comp hvs).prod (ComputableInPolyTime.const 1))
  have hk0 : ComputableInPolyTime
      (fun p : ((MESPInstance × List ℕ) × ℕ) × ℕ => decide (p.1.1.1.target = 0)) encP encBool :=
    (ComputableInPolyTime.beq hk (ComputableInPolyTime.const 0)).of_enc_eq
      fun _ => by simp [beq_eq_decide]
  have hUemp : ComputableInPolyTime
      (fun p : ((MESPInstance × List ℕ) × ℕ) × ℕ => p.1.1.2.isEmpty) encP encBool :=
    (ComputableInPolyTime.listIsEmpty' encNat).comp hU
  have hzip : ComputableInPolyTime
      (fun p : ((MESPInstance × List ℕ) × ℕ) × ℕ => p.1.1.2.zipIdx) encP
      (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp hU
  have hbit0 : ComputableInPolyTime
      (fun u : (((MESPInstance × List ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => u.1.1.2.testBit (2 * u.2.2))
      (encPair encP (encPair encNat encUnary)) encBool :=
    ComputableInPolyTime.binary_testBit (hm.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))))
  have hbit1 : ComputableInPolyTime
      (fun u : (((MESPInstance × List ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => u.1.1.2.testBit (2 * u.2.2 + 1))
      (encPair encP (encPair encNat encUnary)) encBool :=
    ComputableInPolyTime.binary_testBit (hm.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))).prod
          (ComputableInPolyTime.const 1)))
  have hnb0 : ComputableInPolyTime (fun u : (((MESPInstance × List ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
      !u.1.1.2.testBit (2 * u.2.2)) (encPair encP (encPair encNat encUnary)) encBool :=
    (ComputableInPolyTime.bool_not.comp hbit0).of_enc_eq fun _ => rfl
  have hnb1 : ComputableInPolyTime (fun u : (((MESPInstance × List ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
      !u.1.1.2.testBit (2 * u.2.2 + 1)) (encPair encP (encPair encNat encUnary)) encBool :=
    (ComputableInPolyTime.bool_not.comp hbit1).of_enc_eq fun _ => rfl
  have hL := ComputableInPolyTime.mapWithInput (ComputableInPolyTime.filterWithInput hzip
      (test := fun p q => !p.1.2.testBit (2 * q.2) && !p.1.2.testBit (2 * q.2 + 1))
      (ComputableInPolyTime.bool_and' hnb0 hnb1))
      (f := fun _ (q : ℕ × ℕ) => q.1)
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hR1 := ComputableInPolyTime.mapWithInput (ComputableInPolyTime.filterWithInput hzip
      (test := fun p q => p.1.2.testBit (2 * q.2) && !p.1.2.testBit (2 * q.2 + 1))
      (ComputableInPolyTime.bool_and' hbit0 hnb1))
      (f := fun _ (q : ℕ × ℕ) => q.1)
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hR2 := ComputableInPolyTime.mapWithInput (ComputableInPolyTime.filterWithInput hzip
      (test := fun p q => !p.1.2.testBit (2 * q.2) && p.1.2.testBit (2 * q.2 + 1))
      (ComputableInPolyTime.bool_and' hnb0 hbit1))
      (f := fun _ (q : ℕ × ℕ) => q.1)
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  refine hConn.ite' (ComputableInPolyTime.const false)
    (hn1.ite' (ComputableInPolyTime.const true)
      (hk0.ite' ?_ (hUemp.ite' ?_ ?_)))
  · refine ComputableInPolyTime.anyWithInput hvs ?_
    have hf1 := ComputableInPolyTime.fst encP encNat
    have hs := ComputableInPolyTime.snd encP encNat
    refine ComputableInPolyTime.anyWithInput (hvs.comp hf1) ?_
    have hf2 := ComputableInPolyTime.fst (encPair encP encNat) encNat
    have ht := ComputableInPolyTime.snd (encPair encP encNat) encNat
    have hd := computableInPolyTime_distNat_comp (hG.comp (hf1.comp hf2)) (hs.comp hf2) ht
    have hl := ComputableInPolyTime.unary_sub.comp
      (((ComputableInPolyTime.length_list encNat).comp (hvs.comp (hf1.comp hf2))).prod
        (ComputableInPolyTime.const 1))
    exact (ComputableInPolyTime.unary_beq hd hl).of_enc_eq fun _ => by simp [beq_eq_decide]
  · refine ComputableInPolyTime.anyWithInput hvs ?_
    have hf1 := ComputableInPolyTime.fst encP encNat
    have hs := ComputableInPolyTime.snd encP encNat
    refine ComputableInPolyTime.anyWithInput (hvs.comp hf1) ?_
    have hf2 := ComputableInPolyTime.fst (encPair encP encNat) encNat
    have ht := ComputableInPolyTime.snd (encPair encP encNat) encNat
    have heq := ComputableInPolyTime.beq (hs.comp hf2) ht
    have hlist := heq.ite' ((ComputableInPolyTime.cons encNat).comp
          ((hs.comp hf2).prod (ComputableInPolyTime.const ([] : List ℕ))))
        ((ComputableInPolyTime.cons encNat).comp ((hs.comp hf2).prod
          ((ComputableInPolyTime.cons encNat).comp
            (ht.prod (ComputableInPolyTime.const ([] : List ℕ))))))
    exact (computableInPolyTime_isMESPPathBool.comp
      (((hG.comp (hf1.comp hf2)).prod (hk.comp (hf1.comp hf2))).prod hlist)).of_enc_eq fun _ => rfl
  · refine ((ComputableInPolyTime.listIsEmpty' encNat).comp hL).ite'
      (ComputableInPolyTime.const false) (ComputableInPolyTime.anyWithInput hL ?_)
    have hf1 := ComputableInPolyTime.fst encP encNat
    have hs := ComputableInPolyTime.snd encP encNat
    have hπ : ComputableInPolyTime
        (fun r : (((MESPInstance × List ℕ) × ℕ) × ℕ) × ℕ =>
          (List.range r.1.1.1.1.graph.distinctVertices.length).flatMap fun d =>
            ((((r.1.1.1.2.zipIdx).filter fun p =>
                !r.1.1.2.testBit (2 * p.2) && !r.1.1.2.testBit (2 * p.2 + 1)).map Prod.fst).filter
              fun v => decide (distNat r.1.1.1.1.graph r.2 v = d)))
        (encPair encP encNat) (encList encNat) := by
      refine ComputableInPolyTime.flatMapWithInput
        (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encNat).comp
          (hvs.comp hf1))) ?_
      have hf2 := ComputableInPolyTime.fst (encPair encP encNat) encUnary
      have hd_var := ComputableInPolyTime.snd (encPair encP encNat) encUnary
      refine ComputableInPolyTime.filterWithInput (hL.comp (hf1.comp hf2)) ?_
      have hf3 := ComputableInPolyTime.fst (encPair (encPair encP encNat) encUnary) encNat
      exact (ComputableInPolyTime.unary_beq
        (computableInPolyTime_distNat_comp (hG.comp (hf1.comp (hf2.comp hf3)))
          (hs.comp (hf2.comp hf3)) (ComputableInPolyTime.snd _ _))
        (hd_var.comp hf3)).of_enc_eq fun _ => by simp [beq_eq_decide]
    have ht := ComputableInPolyTime.listHeadDWithInput
      ((ComputableInPolyTime.listReverse encNat).comp hπ) (ComputableInPolyTime.const 0)
    have hds := ComputableInPolyTime.mapWithInput
      ((ComputableInPolyTime.zip encNat encNat).comp
        (hπ.prod ((ComputableInPolyTime.listTail encNat).comp hπ)))
      (f := fun r pq => distNat r.1.1.1.1.graph pq.1 pq.2)
      (computableInPolyTime_distNat_comp
        (hG.comp (hf1.comp (ComputableInPolyTime.fst _ _)))
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
    let dsf : (((MESPInstance × List ℕ) × ℕ) × ℕ) × ℕ → List ℕ := fun r =>
      let π' := (List.range r.1.1.1.1.graph.distinctVertices.length).flatMap fun d =>
        ((((r.1.1.1.2.zipIdx).filter fun p =>
            !r.1.1.2.testBit (2 * p.2) && !r.1.1.2.testBit (2 * p.2 + 1)).map Prod.fst).filter
          fun v => decide (distNat r.1.1.1.1.graph r.2 v = d))
      (π'.zip π'.tail).map fun pq => distNat r.1.1.1.1.graph pq.1 pq.2
    have hsumD : ComputableInPolyTime (fun r => (dsf r).foldl (· + ·) 0)
        (encPair encP encNat) encUnary := by
      refine ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
        (encB := encUnary) (encP := encPair encP encNat)
        (par := id) (list := dsf) (init := fun _ => 0) (step := fun _ a b => a + b)
        ComputableInPolyTime.id' hds (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.unary_add.comp
          (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
            (ComputableInPolyTime.snd _ _)))
        (B := fun r => (encList encUnary (dsf r)).length) (hds.polyBounded_length) ?_
      intro r i _
      have hle : ∀ (l : List ℕ) (init : ℕ), l.foldl (· + ·) init ≤
        init + (encList encUnary l).length := by
        intro l; induction l with
        | nil => intro init; simp
        | cons x l ih =>
          intro init; simp only [List.foldl_cons, encList_cons, List.length_append, length_frame,
            encUnary_apply, List.length_replicate]
          have := ih (init + x); omega
      simpa only [encUnary_apply, List.length_replicate] using
        (hle _ 0).trans (by simpa using length_encList_take_le encUnary _ i)
    have hpre := computableInPolyTime_shortPrefixes_comp (hG.comp hf1) (hU.comp hf1) hs
    have hsuf := computableInPolyTime_shortSuffixes_comp (hG.comp hf1) (hU.comp hf1) ht
    refine ComputableInPolyTime.bool_and' ?_
      (ComputableInPolyTime.anyWithInput hpre
        (ComputableInPolyTime.anyWithInput (hsuf.comp (ComputableInPolyTime.fst _ _)) ?_))
    · refine ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' ?_ ?_) ?_) ?_
      · exact (ComputableInPolyTime.unary_beq ((ComputableInPolyTime.length_list encNat).comp hπ)
          ((ComputableInPolyTime.length_list encNat).comp (hL.comp hf1))).of_enc_eq
            fun _ => by simp [beq_eq_decide]
      · exact (ComputableInPolyTime.beq
          (ComputableInPolyTime.listHeadDWithInput hπ (ComputableInPolyTime.const 0)) hs).of_enc_eq
            fun _ => by simp [beq_eq_decide]
      · exact (ComputableInPolyTime.unary_beq hsumD
          (computableInPolyTime_distNat_comp (hG.comp hf1) hs ht)).of_enc_eq
            fun _ => by simp [beq_eq_decide, dsf]
      · refine ComputableInPolyTime.allWithInput
          ((ComputableInPolyTime.zip encNat encNat).comp
            (hπ.prod ((ComputableInPolyTime.listTail encNat).comp hπ))) ?_
        have hf2 := ComputableInPolyTime.fst (encPair encP encNat) (encPair encNat encNat)
        have hpq := ComputableInPolyTime.snd (encPair encP encNat) (encPair encNat encNat)
        have hd := computableInPolyTime_distNat_comp (hG.comp (hf1.comp hf2))
          ((ComputableInPolyTime.fst _ _).comp hpq) ((ComputableInPolyTime.snd _ _).comp hpq)
        exact ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.const 1).prod hd))
          (ComputableInPolyTime.unary_le.comp (hd.prod (ComputableInPolyTime.const 3)))
    · have hf2 := ComputableInPolyTime.fst (encPair encP encNat) (encList encNat)
      have hpre_v := ComputableInPolyTime.snd (encPair encP encNat) (encList encNat)
      have hf3 := ComputableInPolyTime.fst (encPair (encPair encP encNat) (encList encNat))
        (encList encNat)
      have hsuf_v := ComputableInPolyTime.snd (encPair (encPair encP encNat) (encList encNat))
        (encList encNat)
      exact computableInPolyTime_clusterCheckPreSuf_comp
        (hG.comp (hf1.comp (hf2.comp hf3))) (hk.comp (hf1.comp (hf2.comp hf3)))
        (hU.comp (hf1.comp (hf2.comp hf3))) (hL.comp (hf1.comp (hf2.comp hf3)))
        (hR1.comp (hf1.comp (hf2.comp hf3))) (hR2.comp (hf1.comp (hf2.comp hf3)))
        (hπ.comp (hf2.comp hf3)) (hN.comp (hf1.comp (hf2.comp hf3))) (hpre_v.comp hf3) hsuf_v

private lemma computableInFPTTime_prod {α β₁ β₂ : Type} {encA : α ↪ List Bool}
    {enc₁ : β₁ ↪ List Bool} {enc₂ : β₂ ↪ List Bool} {κ : α → ℕ}
    {f : α → β₁} {g : α → β₂}
    (hf : ComputableInFPTTime f encA enc₁ κ) (hg : ComputableInFPTTime g encA enc₂ κ) :
    ComputableInFPTTime (fun a => (f a, g a)) encA (encPair enc₁ enc₂) κ := by
  obtain ⟨F₁, c₁, hf⟩ := hf
  obtain ⟨F₂, c₂, hg⟩ := hg
  have hfO : ComputableInO f encA enc₁ (fun a => F₁ (κ a) * ((encA a).length + 1) ^ c₁)
      (fun a => F₁ (κ a) * ((encA a).length + 1) ^ c₁) :=
    .of_bounds hf 1 (fun _ => by omega) (fun _ => by omega)
      fun a => (hf.length_le a).trans (by omega)
  have hgO : ComputableInO g encA enc₂ (fun a => F₂ (κ a) * ((encA a).length + 1) ^ c₂)
      (fun a => F₂ (κ a) * ((encA a).length + 1) ^ c₂) :=
    .of_bounds hg 1 (fun _ => by omega) (fun _ => by omega)
      fun a => (hg.length_le a).trans (by omega)
  have hle (a : α) : F₁ (κ a) * ((encA a).length + 1) ^ c₁ +
      F₂ (κ a) * ((encA a).length + 1) ^ c₂ ≤
      (F₁ (κ a) + F₂ (κ a)) * ((encA a).length + 1) ^ (c₁ + c₂) := by
    have h1 := Nat.mul_le_mul_left (F₁ (κ a))
      (Nat.pow_le_pow_right (Nat.succ_pos (encA a).length) (Nat.le_add_right c₁ c₂))
    have h2 := Nat.mul_le_mul_left (F₂ (κ a))
      (Nat.pow_le_pow_right (Nat.succ_pos (encA a).length) (Nat.le_add_left c₂ c₁))
    simp only [Nat.succ_eq_add_one] at h1 h2
    rw [Nat.add_mul]; omega
  exact ComputableInO.computableInFPTTime (F := fun k => F₁ k + F₂ k) (c := c₁ + c₂)
    ((hfO.prod hgO).mono_le hle hle)

/-- **Theorem `th:distance-to-cluster--complexity` (`main.tex:741–756`) — Multi-Tape TM FPT**:
`MESP` is fixed-parameter tractable parameterized by `clusterVertexDeletionNumber`
(`Cslib.Complexity.FPT`), under standard Lean axioms. -/
theorem MESP_cluster_mem_FPT :
    MESP ∈ FPT encMESPInstance (fun x => clusterVertexDeletionNumber x.graph.induced) := by
  obtain ⟨findU, hfindU_fpt, hfindU_spec⟩ := exists_computableInFPTTime_clusterModulator
  let B : Set ((MESPInstance × List ℕ) × ℕ) :=
    {p | clusterCheckMask p.1 p.2 (2 ^ p.1.2.length) = true}
  have hlen_p : ComputableInPolyTime
      (fun p : (MESPInstance × List ℕ) × ℕ => p.1.2.length)
      (encPair (encPair encMESPInstance (encList encNat)) encNat) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  obtain ⟨δ, hB⟩ := DecidableInExpTime.of_computableInPolyTime_pad
    (A := B) (μ := fun p => p.1.2.length) (ν := fun p => p.1.2.length)
    computableInPolyTime_clusterCheckMask hlen_p (fun _ => le_rfl) (fun _ => Iff.rfl)
  let A : Set (MESPInstance × List ℕ) := {q | ∃ m < 2 ^ (2 * q.2.length), (q, m) ∈ B}
  have hν2 : ComputableInPolyTime (fun q : MESPInstance × List ℕ => 2 * q.2.length)
      (encPair encMESPInstance (encList encNat)) encUnary :=
    ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const 2).prod
        ((ComputableInPolyTime.length_list encNat).comp (ComputableInPolyTime.snd _ _)))
  have hA_exp : DecidableInExpTime A (encPair encMESPInstance (encList encNat))
      (fun q => 2 * q.2.length) (1 / (1 : ℕ) + (1 : ℕ) * max δ 0) :=
    (hB.mono (le_max_left δ 0)).of_exhaustiveSearch ComputableInPolyTime.id' hν2 (fun _ => Iff.rfl)
      (c := 1) (fun q _ => by dsimp; omega) (M := 1) (K := 0) (fun q => by simp) (le_max_right δ 0)
  have hA : A ∈ FPT (encPair encMESPInstance (encList encNat)) (fun q => q.2.length) :=
    FPT_subset_FPT_of_le_comp (h := (2 * ·)) (fun _ => le_rfl) hA_exp.mem_FPT
  obtain ⟨decA, hdecA_fpt, hdecA_iff⟩ := mem_FPT_iff_computableInFPTTime.mp hA
  have hpair : ComputableInFPTTime (fun x : MESPInstance => (x, findU x.graph))
      encMESPInstance (encPair encMESPInstance (encList encNat))
      (fun x => clusterVertexDeletionNumber x.graph.induced) := by
    have h1 : ComputableInFPTTime (fun x : MESPInstance => x) encMESPInstance encMESPInstance
        (fun x => clusterVertexDeletionNumber x.graph.induced) :=
      ComputableInPolyTime.id'.computableInFPTTime _
    have h2 : ComputableInFPTTime (fun x : MESPInstance => findU x.graph)
        encMESPInstance (encList encNat)
        (fun x => clusterVertexDeletionNumber x.graph.induced) :=
      hfindU_fpt.comp ((by fun_prop : ComputableInPolyTime (fun x : MESPInstance => x.graph)
        encMESPInstance encGraph).computableInFPTTime _) (h := id) (fun _ => le_rfl)
    exact computableInFPTTime_prod h1 h2
  have hcomp : ComputableInFPTTime (fun x : MESPInstance => decA (x, findU x.graph))
      encMESPInstance encBool (fun x => clusterVertexDeletionNumber x.graph.induced) :=
    hdecA_fpt.comp hpair (h := id) (fun x => (hfindU_spec x.graph).2.2.2)
  exact mem_FPT_iff_computableInFPTTime.mpr ⟨fun x => decA (x, findU x.graph), hcomp, fun x => by
    have ⟨hnd, hV, hmod, _⟩ := hfindU_spec x.graph
    rw [clusterCheckMask_correct hnd hV hmod]
    exact hdecA_iff (x, findU x.graph)⟩

end Papers.arxiv_2008_07898
