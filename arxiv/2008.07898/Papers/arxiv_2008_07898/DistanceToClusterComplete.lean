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

public import Papers.arxiv_2008_07898.Complexity
public import Papers.arxiv_2008_07898.DistanceToCluster
public import Papers.arxiv_2008_07898.DistanceToClusterCheck
public import Papers.arxiv_2008_07898.DistanceToClusterMod

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# Completeness of the Distance-to-Cluster Padded CSC Checker (Section 3.3 of arXiv:2008.07898)

This module proves completeness (`clusterCheckMask_complete`) of the padded CSC-based MESP checker
defined in `DistanceToClusterCheck` for Theorem `th:distance-to-cluster--complexity`
(`main.tex:741–756`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2008_07898

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM

private lemma edistSet_le_of_mem {V : Type*} {G : SimpleGraph V} {u s : V} {S : Set V}
    (hs : s ∈ S) : edistSet G u S ≤ G.edist u s := by
  rw [edistSet_eq_iInf]
  exact biInf_le (fun t => G.edist u t) hs

private lemma foldl_add_zero_eq_sum (l : List ℕ) : l.foldl (· + ·) 0 = l.sum := by
  suffices ∀ init, l.foldl (· + ·) init = init + l.sum by simpa using this 0
  induction l with
  | nil => intro _; simp
  | cons x xs ih => intro init; rw [List.foldl_cons, ih, List.sum_cons]; omega

private lemma mem_zip_tail_iff {α : Type*} {l : List α} {a b : α} :
    (a, b) ∈ l.zip l.tail ↔ ∃ l₁ l₂, l = l₁ ++ a :: b :: l₂ := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.tail_cons, List.zip_nil_right, List.not_mem_nil, false_iff, not_exists]
      intro l₁ l₂ h
      have := congrArg List.length h
      simp at this; omega
    | cons y ys =>
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq]
      rw [show (y :: ys).zip ys = (y :: ys).zip (y :: ys).tail from rfl, ih]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨l₁, l₂, h⟩)
        · exact ⟨[], ys, rfl⟩
        · exact ⟨x :: l₁, l₂, by rw [h]; rfl⟩
      · rintro ⟨l₁, l₂, h⟩
        cases l₁ with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h
          exact Or.inl ⟨h.1.symm, h.2.1.symm⟩
        | cons z zs =>
          simp only [List.cons_append, List.cons.injEq] at h
          exact Or.inr ⟨zs, l₂, h.2⟩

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

private lemma dropUntil_dropUntil_of_isPath {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {u v a b : V} {p : G.Walk u v} (hp : p.IsPath) (ha : a ∈ p.support)
    (hb : b ∈ (p.dropUntil a ha).support) :
    (p.dropUntil a ha).dropUntil b hb =
      p.dropUntil b (Walk.support_dropUntil_subset_support p ha hb) := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at ha; subst ha
    simp only [Walk.dropUntil_first, Walk.support_nil, List.mem_singleton] at hb; subst hb; rfl
  | @cons x y z hxy q ih =>
    by_cases hxa : x = a
    · subst hxa; simp only [Walk.dropUntil_first]
    · have hx_not : x ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
      have haq : a ∈ q.support := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
      have hda : (Walk.cons hxy q).dropUntil a ha = q.dropUntil a haq := by
        simp [Walk.dropUntil, hxa]
      have hbq : b ∈ q.support :=
        Walk.support_dropUntil_subset_support q haq (hda ▸ hb)
      have hxb : x ≠ b := fun h => hx_not (h ▸ hbq)
      have hdb : (Walk.cons hxy q).dropUntil b
          (Walk.support_dropUntil_subset_support _ ha hb) = q.dropUntil b hbq := by
        simp [Walk.dropUntil, hxb]
      rw [hdb]
      have haux : ∀ (q' : G.Walk a z), q' = q.dropUntil a haq →
          ∀ (hb' : b ∈ q'.support), q'.dropUntil b hb' = q.dropUntil b hbq := by
        rintro _ rfl hb'; exact ih hp.of_cons haq hb'
      exact haux _ hda hb

/-- Completeness of `clusterCheckMask` on valid cluster modulators `U`. -/
theorem clusterCheckMask_complete {x : MESPInstance} {U : List ℕ}
    (hUnd : U.Nodup) (hUV : ∀ v ∈ U, v ∈ x.graph.vertices)
    (hUmod : IsModulator IsClusterGraph x.graph.induced {z | z.1 ∈ U})
    (hx : x ∈ MESP) :
    ∃ m < 2 ^ (2 * U.length), clusterCheckMask (x, U) m (2 ^ U.length) = true := by
  classical
  set G := x.graph; set k := x.target; set vs := G.distinctVertices; set n := vs.length
  set Uset : Set {z // z ∈ G.vertices} := {z | z.1 ∈ U}
  have hcard_eq := card_vertices_eq G
  obtain ⟨hConn, hxMESP⟩ := mem_MESP_iff.mp hx
  have hct : connectedBool G = true := (connectedBool_eq_true_iff G).mpr hConn
  by_cases hn1 : n ≤ 1
  · refine ⟨0, Nat.two_pow_pos _, ?_⟩
    rw [clusterCheckMask_eq]; dsimp only
    rw [show connectedBool x.graph = true from hct]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true (show x.graph.distinctVertices.length ≤ 1 from hn1)]
  by_cases hk0 : k = 0
  · refine ⟨0, Nat.two_pow_pos _, ?_⟩
    rw [clusterCheckMask_eq]; dsimp only
    rw [show connectedBool x.graph = true from hct]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      decide_eq_false (show ¬(x.graph.distinctVertices.length ≤ 1) from hn1),
      decide_eq_true (show x.target = 0 from hk0)]
    simp only [List.any_eq_true, decide_eq_true_eq]
    obtain ⟨s, t, hst⟩ := (hasMESP_zero_iff_exists_dist_eq_card_sub_one hConn).mp (hk0 ▸ hxMESP)
    exact ⟨s.1, Graph.mem_distinctVertices.mpr s.2, t.1, Graph.mem_distinctVertices.mpr t.2,
      (distNat_eq_dist s.2 t.2 (hConn s t)).trans (hcard_eq ▸ hst)⟩
  by_cases hUemp : U = []
  · refine ⟨0, Nat.two_pow_pos _, ?_⟩
    rw [clusterCheckMask_eq]; dsimp only
    rw [show connectedBool x.graph = true from hct]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      decide_eq_false (show ¬(x.graph.distinctVertices.length ≤ 1) from hn1),
      decide_eq_false (show x.target ≠ 0 from hk0), hUemp, List.isEmpty_nil]
    simp only [List.any_eq_true]
    obtain ⟨u, v, p, hp, hecc⟩ := hasMESP_iff.mp hxMESP
    have hlen : p.length ≤ 1 := by
      by_contra hgt; push Not at hgt
      exact cluster_modulator_shortest_no_three_outside hUmod hp hgt
        (by simp [Uset, hUemp]) (by simp [Uset, hUemp]) (by simp [Uset, hUemp])
    have hsup : p.support.map Subtype.val = if u.1 == v.1 then [u.1] else [u.1, v.1] := by
      cases p with
      | nil => simp
      | @cons _ w _ huw p' =>
        cases p' with
        | nil => have hne : u.1 ≠ v.1 := fun h => huw.ne (Subtype.ext h); simp [hne]
        | cons _ _ => simp at hlen
    exact ⟨u.1, Graph.mem_distinctVertices.mpr u.2, v.1, Graph.mem_distinctVertices.mpr v.2,
      isMESPPathBool_eq_true_iff.mpr ⟨hConn, u, v, p, hp, hsup, hecc⟩⟩
  have hUne : Uset.Nonempty := by
    cases hU : U with
    | nil => exact (hUemp hU).elim
    | cons u₀ _ => exact ⟨⟨u₀, hUV u₀ (hU ▸ List.mem_cons_self)⟩, by simp [Uset, hU]⟩
  have hUisEmp : U.isEmpty = false := List.isEmpty_eq_false_iff.mpr hUemp
  have hrem_iff : ∀ v, v ∈ (vs.filter fun z => decide (z ∉ U)) ↔ v ∈ G.vertices ∧ v ∉ U :=
    fun v => by simp [vs, Graph.mem_distinctVertices]
  -- Completeness
  obtain ⟨u₀, v₀, p, hp_sp, hp_ecc, hPU⟩ :=
    exists_mesp_intersects_cluster_modulator hConn hUmod hUne hxMESP
  set P : Set {z // z ∈ G.vertices} := {z | z ∈ p.support}
  let Lset := clusterPathL P Uset
  let R₁set := clusterPathR G.induced P Uset 1
  let R₂set := clusterPathR G.induced P Uset 2
  let lbl (i : Fin U.length) : ℕ :=
    let u : {z // z ∈ G.vertices} := ⟨U[i.1], hUV _ (List.getElem_mem i.2)⟩
    if u ∈ Lset then 0 else if u ∈ R₁set then 1 else if u ∈ R₂set then 2 else 3
  let m : ℕ := ∑ i : Fin U.length, lbl i * 2 ^ (2 * i.1)
  obtain ⟨hm_lt, hm_bits⟩ := mask_decode_bits lbl (fun i => by dsimp [lbl]; split_ifs <;> omega)
  set L := ((U.zipIdx).filter fun p => !m.testBit (2 * p.2) && !m.testBit (2 * p.2 +
    1)).map Prod.fst
  set R₁ := ((U.zipIdx).filter fun p => m.testBit (2 * p.2) && !m.testBit (2 * p.2 +
    1)).map Prod.fst
  set R₂ := ((U.zipIdx).filter fun p => !m.testBit (2 * p.2) && m.testBit (2 * p.2 +
    1)).map Prod.fst
  have hL_iff : ∀ z : {w // w ∈ G.vertices}, z.1 ∈ L ↔ z ∈ Lset := fun z => by
    simp only [L, List.mem_map, List.mem_filter, Prod.exists, mem_zipIdx_zero_iff,
      Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨w, i, ⟨⟨hi, hget⟩, hb0, hb1⟩, rfl⟩
      have hbits := hm_bits ⟨i, hi⟩; rw [hb0, hb1] at hbits
      have hb0' := hbits.1.symm; have hb1' := hbits.2.symm
      simp only [decide_eq_false_iff_not] at hb0' hb1'
      have h0 : lbl ⟨i, hi⟩ = 0 := by
        have : lbl ⟨i, hi⟩ < 4 := by dsimp [lbl]; split_ifs <;> omega
        omega
      dsimp only [lbl] at h0
      by_cases hL : (⟨U[i], hUV _ (List.getElem_mem hi)⟩ : {w // w ∈ G.vertices}) ∈ Lset
      · exact (Subtype.ext hget : (⟨U[i], hUV _ (List.getElem_mem hi)⟩ : {w // w ∈ G.vertices}) =
          z) ▸ hL
      · simp only [hL, ↓reduceIte] at h0; split_ifs at h0
    · intro hz
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem (mem_clusterPathL_iff.mp hz).2
      have h0 : lbl ⟨i, hi⟩ = 0 := by
        dsimp only [lbl]
        have : (⟨U[i], hUV _ (List.getElem_mem hi)⟩ : {w // w ∈ G.vertices}) = z :=
          Subtype.ext hget
        rw [this]; simp [hz]
      exact ⟨z.1, i, ⟨⟨hi, hget⟩, by simpa [h0] using hm_bits ⟨i, hi⟩⟩, rfl⟩
  have hR1_iff : ∀ z : {w // w ∈ G.vertices}, z.1 ∈ R₁ ↔ z ∈ R₁set := fun z => by
    simp only [R₁, List.mem_map, List.mem_filter, Prod.exists, mem_zipIdx_zero_iff,
      Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨w, i, ⟨⟨hi, hget⟩, hb0, hb1⟩, rfl⟩
      have hbits := hm_bits ⟨i, hi⟩; rw [hb0, hb1] at hbits
      have hb0' := hbits.1.symm; have hb1' := hbits.2.symm
      simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hb0' hb1'
      have h1 : lbl ⟨i, hi⟩ = 1 := by
        have : lbl ⟨i, hi⟩ < 4 := by dsimp [lbl]; split_ifs <;> omega
        omega
      dsimp only [lbl] at h1
      by_cases hL : (⟨U[i], hUV _ (List.getElem_mem hi)⟩ : {w // w ∈ G.vertices}) ∈ Lset
      · simp [hL] at h1
      · simp only [hL, ↓reduceIte] at h1
        by_cases hR1 : (⟨U[i], hUV _ (List.getElem_mem hi)⟩ : {w // w ∈ G.vertices}) ∈ R₁set
        · exact (Subtype.ext hget : (⟨U[i], hUV _ (List.getElem_mem hi)⟩ : {w // w ∈ G.vertices}) =
            z) ▸ hR1
        · simp only [hR1, ↓reduceIte] at h1; split_ifs at h1 <;> omega
    · intro hz
      obtain ⟨hzU, hzD⟩ := mem_clusterPathR_iff.mp hz
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hzU
      have hnotL : z ∉ Lset := fun hL => by
        have h0 : edistSet G.induced z P = 0 :=
          le_antisymm ((edistSet_le_of_mem (mem_clusterPathL_iff.mp hL).1).trans (by simp)) zero_le
        rw [h0] at hzD; exact absurd hzD (by decide)
      have h1 : lbl ⟨i, hi⟩ = 1 := by
        dsimp only [lbl]
        have : (⟨U[i], hUV _ (List.getElem_mem hi)⟩ : {w // w ∈ G.vertices}) = z :=
          Subtype.ext hget
        rw [this]; simp [hnotL, hz]
      exact ⟨z.1, i, ⟨⟨hi, hget⟩, by simpa [h1] using hm_bits ⟨i, hi⟩⟩, rfl⟩
  have hR2_iff : ∀ z : {w // w ∈ G.vertices}, z.1 ∈ R₂ ↔ z ∈ R₂set := fun z => by
    simp only [R₂, List.mem_map, List.mem_filter, Prod.exists, mem_zipIdx_zero_iff,
      Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨w, i, ⟨⟨hi, hget⟩, hb0, hb1⟩, rfl⟩
      have hbits := hm_bits ⟨i, hi⟩; rw [hb0, hb1] at hbits
      have hb0' := hbits.1.symm; have hb1' := hbits.2.symm
      simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hb0' hb1'
      have h2 : lbl ⟨i, hi⟩ = 2 := by
        have : lbl ⟨i, hi⟩ < 4 := by dsimp [lbl]; split_ifs <;> omega
        omega
      dsimp only [lbl] at h2
      by_cases hL : (⟨U[i], hUV _ (List.getElem_mem hi)⟩ : {w // w ∈ G.vertices}) ∈ Lset
      · simp [hL] at h2
      · simp only [hL, ↓reduceIte] at h2
        by_cases hR1 : (⟨U[i], hUV _ (List.getElem_mem hi)⟩ : {w // w ∈ G.vertices}) ∈ R₁set
        · simp [hR1] at h2
        · simp only [hR1, ↓reduceIte] at h2
          by_cases hR2 : (⟨U[i], hUV _ (List.getElem_mem hi)⟩ : {w // w ∈ G.vertices}) ∈ R₂set
          · exact (Subtype.ext hget :
              (⟨U[i], hUV _ (List.getElem_mem hi)⟩ : {w // w ∈ G.vertices}) = z) ▸ hR2
          · simp [hR2] at h2
    · intro hz
      obtain ⟨hzU, hzD⟩ := mem_clusterPathR_iff.mp hz
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hzU
      have hnotL : z ∉ Lset := fun hL => by
        have h0 : edistSet G.induced z P = 0 :=
          le_antisymm ((edistSet_le_of_mem (mem_clusterPathL_iff.mp hL).1).trans (by simp)) zero_le
        rw [h0] at hzD; exact absurd hzD (by decide)
      have hnotR1 : z ∉ R₁set := fun h1 => by
        have h1d := (mem_clusterPathR_iff.mp h1).2
        rw [hzD] at h1d; exact absurd h1d (by decide)
      have h2 : lbl ⟨i, hi⟩ = 2 := by
        dsimp only [lbl]
        have : (⟨U[i], hUV _ (List.getElem_mem hi)⟩ : {w // w ∈ G.vertices}) = z :=
          Subtype.ext hget
        rw [this]; simp [hnotL, hnotR1, hz]
      exact ⟨z.1, i, ⟨⟨hi, hget⟩, by simpa [h2] using hm_bits ⟨i, hi⟩⟩, rfl⟩
  have hL_V : ∀ v ∈ L, v ∈ G.vertices := fun v hv => by
    simp only [L, List.mem_map, List.mem_filter] at hv
    obtain ⟨⟨_, i⟩, ⟨hzip, _⟩, rfl⟩ := hv
    obtain ⟨hi, hget⟩ := mem_zipIdx_zero_iff.mp hzip
    exact hget ▸ hUV _ (List.getElem_mem hi)
  have hR1_V : ∀ v ∈ R₁, v ∈ G.vertices := fun v hv => by
    simp only [R₁, List.mem_map, List.mem_filter] at hv
    obtain ⟨⟨_, i⟩, ⟨hzip, _⟩, rfl⟩ := hv
    obtain ⟨hi, hget⟩ := mem_zipIdx_zero_iff.mp hzip
    exact hget ▸ hUV _ (List.getElem_mem hi)
  have hR2_V : ∀ v ∈ R₂, v ∈ G.vertices := fun v hv => by
    simp only [R₂, List.mem_map, List.mem_filter] at hv
    obtain ⟨⟨_, i⟩, ⟨hzip, _⟩, rfl⟩ := hv
    obtain ⟨hi, hget⟩ := mem_zipIdx_zero_iff.mp hzip
    exact hget ▸ hUV _ (List.getElem_mem hi)
  have hL_nd : L.Nodup := hUnd.sublist (by
    simpa [L, map_fst_zipIdx_eq] using (List.filter_sublist (l := U.zipIdx)
      (p := fun p => !m.testBit (2 * p.2) && !m.testBit (2 * p.2 + 1))).map Prod.fst)
  obtain ⟨wU, hwU, hwP⟩ := hPU
  have hL_ne : L ≠ [] := fun h => by
    have := (hL_iff wU).mpr (mem_clusterPathL_iff.mpr ⟨hwP, hwU⟩); simp [h] at this
  have hLisEmp : L.isEmpty = false := List.isEmpty_eq_false_iff.mpr hL_ne
  let qU : {z // z ∈ G.vertices} → Bool := fun z => decide (z ∈ Uset)
  let π_sub := p.support.filter qU
  have hπ_sub_ne : π_sub ≠ [] := fun h => by
    have : wU ∈ π_sub := List.mem_filter.mpr ⟨hwP, decide_eq_true hwU⟩; simp [h] at this
  have hπ_sub_sub : π_sub.Sublist p.support := List.filter_sublist
  have hπ_sub_nd : π_sub.Nodup := hp_sp.isPath.support_nodup.sublist hπ_sub_sub
  have hπ_sub_mem : ∀ z, z ∈ π_sub ↔ z ∈ Lset := fun z => by
    simp [π_sub, qU, Lset, P, mem_clusterPathL_iff]
  let s₀ := π_sub.head hπ_sub_ne
  let t₀ := π_sub.getLast hπ_sub_ne
  have hs₀P : s₀ ∈ p.support := (List.mem_filter.mp (List.head_mem hπ_sub_ne)).1
  obtain ⟨hpre_nil, hdrop_eq⟩ := filter_takeUntil_head_eq_nil hp_sp.isPath qU hπ_sub_ne
  have hdrop_eq' : (p.dropUntil s₀ hs₀P).support.filter qU = π_sub := hdrop_eq
  have ht₀P : t₀ ∈ (p.dropUntil s₀ hs₀P).support := by
    have : t₀ ∈ (p.dropUntil s₀ hs₀P).support.filter qU := hdrop_eq' ▸ List.getLast_mem hπ_sub_ne
    exact (List.mem_filter.mp this).1
  have hne_drop : (p.dropUntil s₀ hs₀P).support.filter qU ≠ [] := hdrop_eq'.symm ▸ hπ_sub_ne
  have hsuf_nil := filter_dropUntil_last_eq_nil (hp_sp.isPath.dropUntil hs₀P) qU hne_drop
  have ht₀_eq : ((p.dropUntil s₀ hs₀P).support.filter qU).getLast hne_drop = t₀ := by
    simp only [t₀]; congr 1
  -- Show `π = π_sub.map Subtype.val`!
  set π := (List.range n).flatMap fun d => L.filter fun v => decide (distNat G s₀.1 v = d)
  have hπ_eq : π = π_sub.map Subtype.val := by
    have hmem_π : ∀ v, v ∈ π ↔ v ∈ π_sub.map Subtype.val := fun v => by
      simp only [π, List.mem_flatMap, List.mem_range, List.mem_filter, decide_eq_true_eq,
        List.mem_map]
      refine ⟨fun ⟨_, _, hvL, _⟩ => ⟨⟨v, hL_V v hvL⟩, (hπ_sub_mem _).mpr ((hL_iff _).mp hvL),
        rfl⟩,
        fun ⟨z, hz, heq⟩ => heq ▸ ⟨G.induced.dist s₀ z, ?_, (hL_iff z).mpr ((hπ_sub_mem z).mp hz),
          distNat_eq_dist s₀.2 z.2 (hConn s₀ z)⟩⟩
      obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (hConn s₀ z)
      have hc := List.Nodup.length_le_card (isShortestPath_iff.mpr hq).isPath.support_nodup
      rw [Walk.length_support, hcard_eq] at hc
      dsimp only [n, vs, G] at hc ⊢; omega
    have hnd_π : π.Nodup := List.nodup_flatMap.mpr ⟨fun _ _ => hL_nd.filter _,
      (List.pairwise_lt_range (n := n)).imp fun {d₁ d₂} hlt v hv1 hv2 => by
        have h1 := decide_eq_true_eq.mp (List.mem_filter.mp hv1).2
        have h2 := decide_eq_true_eq.mp (List.mem_filter.mp hv2).2; omega⟩
    have hord_π : π.Pairwise (fun a b => distNat G s₀.1 a ≤ distNat G s₀.1 b) := by
      rw [List.pairwise_flatMap]
      refine ⟨fun d _ => ?_, ?_⟩
      · rw [List.pairwise_iff_getElem]
        intro i j hi hj _
        have h1 := decide_eq_true_eq.mp (List.mem_filter.mp (List.getElem_mem hi)).2
        have h2 := decide_eq_true_eq.mp (List.mem_filter.mp (List.getElem_mem hj)).2
        omega
      · rw [List.pairwise_iff_getElem]
        intro i j hi hj hij a ha b hb
        have h1 := decide_eq_true_eq.mp (List.mem_filter.mp ha).2
        have h2 := decide_eq_true_eq.mp (List.mem_filter.mp hb).2
        simp only [List.getElem_range] at h1 h2; omega
    have hord_map : (π_sub.map Subtype.val).Pairwise (fun a b => distNat G s₀.1 a ≤
      distNat G s₀.1 b) := by
      rw [List.pairwise_map]
      have hsub_drop : π_sub.Sublist (p.dropUntil s₀ hs₀P).support :=
        hdrop_eq' ▸ List.filter_sublist
      exact (((hp_sp.dropUntil hs₀P).support_pairwise_dist_lt G.induced).sublist
        hsub_drop).imp_of_mem fun {a b} _ _ hlt => by
          rw [distNat_eq_dist s₀.2 a.2 (hConn s₀ a), distNat_eq_dist s₀.2 b.2 (hConn s₀ b)]
          exact le_of_lt hlt
    -- Wait: `distNat G s₀.1` is injective on `π_sub.map Subtype.val`, so `≤` on both gives
    -- equality!
    have hinj_dist : ∀ a ∈ π, ∀ b ∈ π, distNat G s₀.1 a = distNat G s₀.1 b → a = b := by
      intro a ha b hb hdeq
      obtain ⟨za, hza, rfl⟩ := List.mem_map.mp ((hmem_π a).mp ha)
      obtain ⟨zb, hzb, rfl⟩ := List.mem_map.mp ((hmem_π b).mp hb)
      have hza_d : za ∈ (p.dropUntil s₀ hs₀P).support :=
        (List.mem_filter.mp (hdrop_eq'.symm ▸ hza)).1
      have hzb_d : zb ∈ (p.dropUntil s₀ hs₀P).support :=
        (List.mem_filter.mp (hdrop_eq'.symm ▸ hzb)).1
      rw [distNat_eq_dist s₀.2 za.2 (hConn s₀ za),
        distNat_eq_dist s₀.2 zb.2 (hConn s₀ zb)] at hdeq
      exact congrArg Subtype.val (eq_of_mem_support_shortest_of_dist_eq
        (hp_sp.dropUntil hs₀P) hza_d hzb_d hdeq)
    have hperm :=
        (List.perm_ext_iff_of_nodup hnd_π (hπ_sub_nd.map fun _ _ h => Subtype.ext h)).mpr hmem_π
    -- Prove equality of two sorted nodup lists with injective key `distNat G s₀.1`:
    have hstrict : ∀ (l₁ l₂ : List ℕ), l₁.Perm l₂ →
        l₁.Pairwise (fun a b => distNat G s₀.1 a ≤ distNat G s₀.1 b) →
        l₂.Pairwise (fun a b => distNat G s₀.1 a ≤ distNat G s₀.1 b) →
        (∀ a ∈ l₁, ∀ b ∈ l₁, distNat G s₀.1 a = distNat G s₀.1 b → a = b) → l₁ = l₂ := by
      intro l₁; induction l₁ with
      | nil => intro l₂ hp _ _ _; exact (List.perm_nil.mp hp.symm).symm
      | cons a l₁ ih =>
        intro l₂ hp ho1 ho2 hinj
        cases l₂ with
        | nil => exact absurd (List.perm_nil.mp hp) (List.cons_ne_nil _ _)
        | cons b l₂ =>
          have ha_mem : a ∈ b :: l₂ := hp.subset List.mem_cons_self
          have hb_mem : b ∈ a :: l₁ := hp.symm.subset List.mem_cons_self
          have hle1 : distNat G s₀.1 b ≤ distNat G s₀.1 a :=
            (List.mem_cons.mp ha_mem).elim (fun h => h ▸ le_rfl)
              ((List.pairwise_cons.mp ho2).1 a)
          have hle2 : distNat G s₀.1 a ≤ distNat G s₀.1 b :=
            (List.mem_cons.mp hb_mem).elim (fun h => h ▸ le_rfl)
              ((List.pairwise_cons.mp ho1).1 b)
          have hab : a = b := hinj a List.mem_cons_self b hb_mem (le_antisymm hle2 hle1)
          subst hab
          exact congrArg (List.cons a) (ih l₂ (hp.cons_inv) (List.pairwise_cons.mp ho1).2
            (List.pairwise_cons.mp ho2).2 (fun x hx y hy =>
              hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)))
    exact hstrict π (π_sub.map Subtype.val) hperm hord_π hord_map hinj_dist
  -- Check `piOk`:
  have hπ_len : π.length = L.length := by
    rw [hπ_eq]
    exact ((List.perm_ext_iff_of_nodup (hπ_sub_nd.map fun _ _ h => Subtype.ext h) hL_nd).mpr
      fun v => ⟨fun hv => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hv
        exact (hL_iff z).mpr ((hπ_sub_mem z).mp hz),
        fun hv => List.mem_map.mpr ⟨⟨v, hL_V v hv⟩, (hπ_sub_mem _).mpr ((hL_iff _).mp hv),
          rfl⟩⟩).length_eq
  have hπ_head : π.headD 0 = s₀.1 := by
    rw [hπ_eq]; cases h : π_sub with | nil => exact (hπ_sub_ne h).elim | cons a _ => simp [s₀, h]
  have hπ_last : π.reverse.headD 0 = t₀.1 := by
    rw [hπ_eq, ← List.map_reverse]
    have hne' : π_sub.reverse ≠ [] := by simp [hπ_sub_ne]
    cases h : π_sub.reverse with
    | nil => exact (hne' h).elim
    | cons a _ =>
      have ha : a = t₀ := by have := List.head_reverse hne'; simpa [h, t₀] using this
      simp [ha]
  have hπ_sum : (((π.zip π.tail).map fun pq => distNat G pq.1 pq.2).foldl (· + ·) 0) =
      distNat G s₀.1 t₀.1 := by
    rw [foldl_add_zero_eq_sum, hπ_eq, ← List.map_tail, List.zip_map, List.map_map]
    have hcongr : (π_sub.zip π_sub.tail).map
        ((fun pq : ℕ × ℕ => distNat G pq.1 pq.2) ∘ Prod.map Subtype.val Subtype.val) =
        (π_sub.zip π_sub.tail).map (fun pq => G.induced.dist pq.1 pq.2) :=
      List.map_congr_left fun pq _ => distNat_eq_dist pq.1.2 pq.2.2 (hConn pq.1 pq.2)
    rw [hcongr, distNat_eq_dist s₀.2 t₀.2 (hConn s₀ t₀)]
    have h1 := dist_sum_of_sublist_shortest G.induced (hp_sp.dropUntil hs₀P)
      hne_drop List.filter_sublist
    simpa [hdrop_eq', s₀, t₀] using h1
  -- Extract true prefix, suffix, and middle segments of `p`:
  set p_pre := p.takeUntil s₀ hs₀P
  set p_mid := (p.dropUntil s₀ hs₀P).takeUntil t₀ ht₀P
  set p_suf := (p.dropUntil s₀ hs₀P).dropUntil t₀ ht₀P
  have hpre_out : ∀ w ∈ p_pre.support.dropLast, w ∉ Uset := fun w hw hwU => by
    have : w ∈ p_pre.support.dropLast.filter qU := List.mem_filter.mpr ⟨hw, decide_eq_true hwU⟩
    rw [hpre_nil] at this; simp at this
  have hsuf_out : ∀ w ∈ p_suf.support.tail, w ∉ Uset := fun w hw hwU => by
    have : w ∈ p_suf.support.tail.filter qU := List.mem_filter.mpr ⟨hw, decide_eq_true hwU⟩
    have hnil' : p_suf.support.tail.filter qU = [] := by
      have hcong : ∀ (t₁ t₂ : {z // z ∈ G.vertices}) (ht₁ : t₁ ∈ (p.dropUntil s₀ hs₀P).support)
          (ht₂ : t₂ ∈ (p.dropUntil s₀ hs₀P).support), t₁ = t₂ →
          ((p.dropUntil s₀ hs₀P).dropUntil t₁ ht₁).support.tail.filter qU =
          ((p.dropUntil s₀ hs₀P).dropUntil t₂ ht₂).support.tail.filter qU := by
        rintro _ _ _ _ rfl; rfl
      exact (hcong _ _ _ _ ht₀_eq).symm.trans hsuf_nil
    rw [hnil'] at this; simp at this
  have hpre_len : p_pre.length ≤ 2 :=
    cluster_modulator_dist_to_U_le_two hUmod (hp_sp.takeUntil hs₀P) fun i hi =>
      hpre_out _ (by
        have hdl := List.dropLast_append_getLast (Walk.support_ne_nil p_pre)
        have hlen_dl : p_pre.support.dropLast.length = p_pre.length := by
          rw [List.length_dropLast, Walk.length_support]; omega
        have hget : p_pre.support.dropLast[i]'(by omega) = p_pre.getVert i := by
          rw [Walk.getVert_eq_support_getElem p_pre (le_of_lt hi)]
          have h1 := congrArg (fun l => l[i]?) hdl
          rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega),
            List.getElem?_eq_getElem (by rw [Walk.length_support]; omega)] at h1
          exact Option.some.inj h1
        exact hget ▸ List.getElem_mem (by omega))
  have hsuf_len : p_suf.length ≤ 2 := by
    have hrev := cluster_modulator_dist_to_U_le_two hUmod
      (((hp_sp.dropUntil hs₀P).dropUntil ht₀P).reverse) fun i hi => by
        rw [Walk.length_reverse] at hi; rw [Walk.getVert_reverse _ i]
        refine hsuf_out _ ?_
        have hne_t : p_suf.getVert (p_suf.length - i) ≠ t₀ := fun heq => by
          have h1 := ((hp_sp.dropUntil hs₀P).dropUntil ht₀P).dist_getVert
            (by omega : p_suf.length - i ≤ p_suf.length)
          rw [heq, SimpleGraph.dist_self] at h1
          dsimp only [p_suf] at h1 ⊢; omega
        have hm := Walk.getVert_mem_support p_suf (p_suf.length - i)
        rw [walk_support_eq_cons p_suf] at hm
        exact (List.mem_cons.mp hm).resolve_left hne_t
    simpa [Walk.length_reverse] using hrev
  let pre := p_pre.support.dropLast.map Subtype.val
  let suf := p_suf.support.tail.map Subtype.val
  -- Helper: for any consecutive `(a, b)` in `π_sub`, its subpath of `p` has length ∈ [1, 3] and
  -- internal vertices outside `Uset`:
  have hconsec_sub : ∀ a b, (a, b) ∈ π_sub.zip π_sub.tail →
      ∃ ha : a ∈ p.support, ∃ hb : b ∈ (p.dropUntil a ha).support,
        let q := (p.dropUntil a ha).takeUntil b hb
        1 ≤ q.length ∧ q.length ≤ 3 ∧ q.length = G.induced.dist a b ∧
        ∀ w ∈ q.support, w ≠ a → w ≠ b → w ∉ Uset := by
    intro a b hab
    obtain ⟨l₁, l₂, hl⟩ := mem_zip_tail_iff.mp hab
    have hres := filter_split_consec hp_sp.isPath qU hl
    set ha : a ∈ p.support :=
      (List.mem_filter.mp (hl ▸ List.mem_append_right _ List.mem_cons_self)).1
    set hb : b ∈ (p.dropUntil a ha).support := by
      have hqa : qU a = true :=
        (List.mem_filter.mp (hl ▸ List.mem_append_right _ List.mem_cons_self)).2
      obtain ⟨hsplit, hhead⟩ := filter_split_of_take_drop hp_sp.isPath qU ha hqa
      have hcat := congrArg (List.filter qU) hsplit; rw [List.filter_append] at hcat
      cases hB : (p.dropUntil a ha).support.filter qU with
      | nil => simp [hB] at hhead
      | cons a' tlB =>
        rw [hB] at hhead; simp only [List.head?_cons, Option.some.injEq] at hhead
        subst a'
        obtain ⟨_, htl⟩ := append_split_nodup (hl ▸ hπ_sub_nd)
          (hl.symm.trans (hcat.trans (by rw [hB])))
        exact (List.mem_filter.mp (by
          rw [hB, htl]; exact List.mem_cons_of_mem _ List.mem_cons_self)).1
    let q := (p.dropUntil a ha).takeUntil b hb
    have hq_sp : IsShortestPath G.induced q := (hp_sp.dropUntil ha).takeUntil hb
    have hq_dist : q.length = G.induced.dist a b := isShortestPath_iff.mp hq_sp
    have hne_ab : a ≠ b := by
      rw [hl] at hπ_sub_nd
      exact fun h =>
          (List.nodup_cons.mp (List.nodup_append.mp hπ_sub_nd).2.1).1 (h ▸ List.mem_cons_self)
    have hq_pos : 1 ≤ q.length := by
      cases hq : q with | nil => exact (hne_ab rfl).elim | cons _ _ => simp
    have hq_int : ∀ w ∈ q.support, w ≠ a → w ≠ b → w ∉ Uset := fun w hw hwa hwb hwU => by
      have hdl := List.dropLast_append_getLast (Walk.support_ne_nil q)
      rw [Walk.getLast_support] at hdl
      have hw_dl : w ∈ q.support.dropLast := by
        rw [← hdl, List.mem_append] at hw; exact hw.resolve_right (by simpa using hwb)
      have : w ∈ q.support.dropLast.filter qU := List.mem_filter.mpr ⟨hw_dl, decide_eq_true hwU⟩
      have hfa : q.support.dropLast.filter qU = [a] := hres.1
      rw [hfa] at this; exact hwa (List.mem_singleton.mp this)
    have hq_le3 : q.length ≤ 3 := by
      by_contra hgt; push Not at hgt
      have hget_int : ∀ i, 0 < i → i < q.length → q.getVert i ∉ Uset := fun i hi0 hiq =>
        hq_int _ (Walk.getVert_mem_support q i)
          (fun h => by
            have := hq_sp.dist_getVert (le_of_lt hiq)
            rw [h, SimpleGraph.dist_self] at this; omega)
          (fun h => by
            have := hq_sp.dist_getVert (le_of_lt hiq)
            rw [h, ← hq_dist] at this; omega)
      exact cluster_modulator_shortest_no_three_outside hUmod hq_sp (by omega)
        (hget_int 1 (by omega) (by omega)) (hget_int 2 (by omega) (by omega))
        (hget_int 3 (by omega) (by omega))
    exact ⟨ha, hb, hq_pos, hq_le3, hq_dist, hq_int⟩
  have hπ_consec : ((π.zip π.tail).all fun pq =>
      let d := distNat G pq.1 pq.2; decide (1 ≤ d) && decide (d ≤ 3)) = true := by
    rw [List.all_eq_true]
    intro pq hpq
    rw [hπ_eq, ← List.map_tail, List.zip_map, List.mem_map] at hpq
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hpq
    obtain ⟨_, _, h1, h3, hd, _⟩ := hconsec_sub a b hab
    dsimp only [Prod.map]
    rw [distNat_eq_dist a.2 b.2 (hConn a b)]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hd ▸ h1, hd ▸ h3⟩
  -- Verify `pre ∈ shortPrefixes`, `suf ∈ shortSuffixes`:
  have hpre_mem : pre ∈ shortPrefixes G U s₀.1 := by
    have hpre_aux : ∀ {u v : {z // z ∈ G.vertices}} (q : G.induced.Walk u v),
        IsShortestPath G.induced q → (∀ w ∈ q.support.dropLast, w ∉ Uset) → q.length ≤ 2 →
        q.support.dropLast.map Subtype.val ∈ shortPrefixes G U v.1 := by
      intro u v q hq hq_out hq_len
      rw [shortPrefixes_eq]
      cases q with
      | nil => simp
      | @cons _ y _ huy q1 =>
        cases q1 with
        | nil =>
          have hu_notU : u ∉ Uset := hq_out u (by simp)
          simp only [Walk.support_cons, Walk.support_nil,
            List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
            List.map_cons, List.map_nil]
          exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨u.1,
            List.mem_filter.mpr ⟨(hrem_iff u.1).mpr ⟨u.2, hu_notU⟩,
              (Graph.adjBool_eq_true_iff G _ _).mpr huy⟩, rfl⟩))
        | @cons _ z _ hyz q2 =>
          cases q2 with
          | nil =>
            have hnot_adj : ¬G.induced.Adj u v := fun h => by
              have hd := G.induced.dist_le (Walk.cons h Walk.nil)
              rw [← isShortestPath_iff.mp hq] at hd; simp at hd
            have hu_notU : u ∉ Uset := hq_out u (by simp)
            have hy_notU : y ∉ Uset := hq_out y (by simp)
            simp only [Walk.support_cons, Walk.support_nil,
              List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
              List.map_cons, List.map_nil]
            refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨y.1,
              List.mem_filter.mpr ⟨(hrem_iff y.1).mpr ⟨y.2, hy_notU⟩,
                (Graph.adjBool_eq_true_iff G _ _).mpr hyz⟩,
              List.mem_map.mpr ⟨u.1, List.mem_filter.mpr ⟨(hrem_iff u.1).mpr ⟨u.2, hu_notU⟩,
                by simp only [Bool.and_eq_true, Graph.adjBool_eq_true_iff, Bool.not_eq_eq_eq_not,
                  Bool.not_true, Graph.adjBool_eq_false_iff]; exact ⟨huy, hnot_adj⟩⟩, rfl⟩⟩)
          | cons _ _ => simp at hq_len
    exact hpre_aux p_pre (hp_sp.takeUntil hs₀P) hpre_out hpre_len
  have hsuf_mem : suf ∈ shortSuffixes G U t₀.1 := by
    have hsuf_aux : ∀ {u v : {z // z ∈ G.vertices}} (q : G.induced.Walk u v),
        IsShortestPath G.induced q → (∀ w ∈ q.support.tail, w ∉ Uset) → q.length ≤ 2 →
        q.support.tail.map Subtype.val ∈ shortSuffixes G U u.1 := by
      intro u v q hq hq_out hq_len
      rw [shortSuffixes_eq]
      cases q with
      | nil => simp
      | @cons _ y _ huy q1 =>
        cases q1 with
        | nil =>
          have hv_notU : v ∉ Uset := hq_out v (by simp)
          simp only [Walk.support_cons, Walk.support_nil, List.tail_cons,
            List.map_cons, List.map_nil]
          exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨v.1,
            List.mem_filter.mpr ⟨(hrem_iff v.1).mpr ⟨v.2, hv_notU⟩,
              (Graph.adjBool_eq_true_iff G _ _).mpr huy⟩, rfl⟩))
        | @cons _ z _ hyz q2 =>
          cases q2 with
          | nil =>
            have hnot_adj : ¬G.induced.Adj u v := fun h => by
              have hd := G.induced.dist_le (Walk.cons h Walk.nil)
              rw [← isShortestPath_iff.mp hq] at hd; simp at hd
            have hy_notU : y ∉ Uset := hq_out y (by simp)
            have hv_notU : v ∉ Uset := hq_out v (by simp)
            simp only [Walk.support_cons, Walk.support_nil, List.tail_cons,
              List.map_cons, List.map_nil]
            refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨y.1,
              List.mem_filter.mpr ⟨(hrem_iff y.1).mpr ⟨y.2, hy_notU⟩,
                (Graph.adjBool_eq_true_iff G _ _).mpr huy⟩,
              List.mem_map.mpr ⟨v.1, List.mem_filter.mpr ⟨(hrem_iff v.1).mpr ⟨v.2, hv_notU⟩,
                by simp only [Bool.and_eq_true, Graph.adjBool_eq_true_iff, Bool.not_eq_eq_eq_not,
                  Bool.not_true, Graph.adjBool_eq_false_iff]; exact ⟨hyz, hnot_adj⟩⟩, rfl⟩⟩)
          | cons _ _ => simp at hq_len
    exact hsuf_aux p_suf ((hp_sp.dropUntil hs₀P).dropUntil ht₀P) hsuf_out hsuf_len
  -- Now prove `clusterCheckPreSuf = true`!
  refine ⟨m, hm_lt, ?_⟩
  rw [clusterCheckMask_eq]
  dsimp only
  rw [show connectedBool x.graph = true from hct]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    decide_eq_false (show ¬(x.graph.distinctVertices.length ≤ 1) from hn1),
    decide_eq_false (show x.target ≠ 0 from hk0), hUisEmp]
  rw [show L.isEmpty = false from hLisEmp]
  simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  have hπ_sum' : (((π.zip π.tail).map fun pq => distNat G pq.1 pq.2).foldl (· + ·) 0) =
      distNat G s₀.1 (π.reverse.headD 0) := by
    rw [hπ_last]; exact hπ_sum
  have hsuf_mem' : suf ∈ shortSuffixes G U (π.reverse.headD 0) := by
    rw [hπ_last]; exact hsuf_mem
  refine ⟨s₀.1, (hL_iff s₀).mpr ((hπ_sub_mem s₀).mp (List.head_mem hπ_sub_ne)),
    ⟨⟨⟨⟨hπ_len, hπ_head⟩, hπ_sum'⟩, hπ_consec⟩, pre, hpre_mem, suf, hsuf_mem', ?_⟩⟩
  change clusterCheckPreSuf G k U L R₁ R₂ π (2 ^ U.length) pre suf = true
  rw [clusterCheckPreSuf_eq]
  dsimp only
  rw [hπ_head, hπ_last]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  -- Part (a) `lenOk`:
  have hstart : (pre ++ [s₀.1]).headD 0 = u₀.1 := by
    have hcat : p_pre.support.dropLast ++ [s₀] = p_pre.support := by simp
    have hm : pre ++ [s₀.1] = p_pre.support.map Subtype.val := by
      rw [← hcat, List.map_append, List.map_singleton]
    have hm' := congrArg (fun l => l.headD 0) hm
    rw [walk_support_eq_cons p_pre, List.map_cons, List.headD_cons] at hm'
    exact hm'
  have hfinish : ([t₀.1] ++ suf).reverse.headD 0 = v₀.1 := by
    have hcat : [t₀.1] ++ suf = p_suf.support.map Subtype.val := by
      rw [walk_support_eq_cons p_suf, List.map_cons]; rfl
    have hrev := congrArg List.reverse hcat
    rw [← List.map_reverse] at hrev
    have hlast : p_suf.support.reverse.head (by simp [Walk.support_ne_nil]) = v₀ := by
      rw [List.head_reverse, Walk.getLast_support]
    cases hr : p_suf.support.reverse with
    | nil => simp [Walk.support_ne_nil] at hr
    | cons b _ =>
      have hb : b = v₀ := by simpa [hr] using hlast
      have hm' := congrArg (fun l => l.headD 0) hrev
      simp only [hr, hb, List.map_cons, List.headD_cons] at hm'
      exact hm'
  have hlenOk : pre.length + distNat G s₀.1 t₀.1 + suf.length = distNat G u₀.1 v₀.1 := by
    rw [distNat_eq_dist s₀.2 t₀.2 (hConn s₀ t₀), distNat_eq_dist u₀.2 v₀.2 (hConn u₀ v₀)]
    have hlen_pre : pre.length = p_pre.length := by
      simp [pre, List.length_dropLast, Walk.length_support]
    have hlen_suf : suf.length = p_suf.length := by
      simp [suf, Walk.length_support]
    have hplen : p.length = p_pre.length + p_mid.length + p_suf.length := by
      have h1 := congrArg Walk.length (Walk.take_spec p hs₀P)
      have h2 := congrArg Walk.length (Walk.take_spec (p.dropUntil s₀ hs₀P) ht₀P)
      simp only [Walk.length_append] at h1 h2
      dsimp only [p_pre, p_mid, p_suf] at h1 h2 ⊢; omega
    rw [hlen_pre, hlen_suf, ← isShortestPath_iff.mp hp_sp,
      ← isShortestPath_iff.mp ((hp_sp.dropUntil hs₀P).takeUntil ht₀P), hplen]
  -- Part (b) `deltaOk`:
  have hdeltaOk : (if k = 1 then
      (U.all fun u => decide (clusterDeltaNat G L R₁ R₂ u ≤ 1)) &&
      ((G.distinctVertices.filter fun v => decide (v ∉ U)).all fun u =>
        decide (clusterDeltaNat G L R₁ R₂ u ≤ 2))
    else G.distinctVertices.all fun u => decide (clusterDeltaNat G L R₁ R₂ u ≤ k)) = true := by
    have hLset_eq : ({z : {w // w ∈ G.vertices} | z.1 ∈ L}) = Lset := Set.ext hL_iff
    have hR1set_eq : ({z : {w // w ∈ G.vertices} | z.1 ∈ R₁}) = R₁set := Set.ext hR1_iff
    have hR2set_eq : ({z : {w // w ∈ G.vertices} | z.1 ∈ R₂}) = R₂set := Set.ext hR2_iff
    split_ifs with hk1
    · have hk1' : x.target = 1 := hk1
      rw [hk1'] at hp_ecc
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      refine ⟨fun u hu => ?_, fun u hu => ?_⟩
      · have huV := hUV u hu
        have hle : ((clusterDeltaNat G L R₁ R₂ u : ℕ) : ℕ∞) ≤ 1 := by
          rw [clusterDeltaNat_eq hConn hL_V hR1_V hR2_V hL_ne huV, hLset_eq, hR1set_eq,
            hR2set_eq, clusterDelta_eq_edist_on_modulator hConn hUmod p hu]
          obtain ⟨s, hs, hd⟩ := hasEccentricityLe_iff.mp hp_ecc ⟨u, huV⟩
          rw [edistSet_eq_iInf]
          exact (biInf_le (fun x => G.induced.edist _ x) hs).trans hd
        exact_mod_cast hle
      · obtain ⟨huV, _⟩ := (hrem_iff u).mp hu
        have hle : ((clusterDeltaNat G L R₁ R₂ u : ℕ) : ℕ∞) ≤ 2 := by
          rw [clusterDeltaNat_eq hConn hL_V hR1_V hR2_V hL_ne huV, hLset_eq, hR1set_eq, hR2set_eq]
          exact clusterDelta_le_two_of_ecc_one hConn hUmod ⟨wU, hwU, hwP⟩ hp_ecc ⟨u, huV⟩
        exact_mod_cast hle
    · have hk2 : 2 ≤ k := by omega
      rw [List.all_eq_true]
      intro u hu
      have huV := Graph.mem_distinctVertices.mp hu
      rw [decide_eq_true_eq]
      have hle : ((clusterDeltaNat G L R₁ R₂ u : ℕ) : ℕ∞) ≤ k := by
        rw [clusterDeltaNat_eq hConn hL_V hR1_V hR2_V hL_ne huV, hLset_eq, hR1set_eq, hR2set_eq]
        by_cases huU : (⟨u, huV⟩ : {w // w ∈ G.vertices}) ∈ Uset
        · rw [clusterDelta_eq_edist_on_modulator hConn hUmod p huU]
          obtain ⟨s, hs, hd⟩ := hasEccentricityLe_iff.mp hp_ecc ⟨u, huV⟩
          rw [edistSet_eq_iInf]
          exact (biInf_le (fun x => G.induced.edist _ x) hs).trans hd
        · rw [clusterDelta_eq_edist_outside_modulator hConn hUmod p ⟨wU, hwU, hwP⟩ huU]
          obtain ⟨s, hs, hd⟩ := hasEccentricityLe_iff.mp hp_ecc ⟨u, huV⟩
          by_cases hsN : s ∈ clusterClosedNbhd G.induced Uset ⟨u, huV⟩
          · let r := (p.takeUntil s hs).reverse.append (p.takeUntil wU hwP)
            have hr_sub : ∀ z ∈ r.support, z ∈ p.support := fun z hz => by
              rcases (Walk.mem_support_append_iff _ _).mp hz with h1 | h2
              · rw [Walk.support_reverse, List.mem_reverse] at h1
                exact Walk.support_takeUntil_subset_support p hs h1
              · exact Walk.support_takeUntil_subset_support p hwP h2
            obtain ⟨d, hdm, hd1, hd2⟩ := r.exists_boundary_dart
              (clusterClosedNbhd G.induced Uset ⟨u, huV⟩) hsN
              (fun h => (mem_clusterClosedNbhd_iff.mp h).1 hwU)
            have htP : d.snd ∈ P :=
              hr_sub d.snd
                (Walk.snd_mem_support_of_mem_edges r (Walk.edge_mem_edges_of_mem_darts hdm))
            refine (edistSet_le_of_mem (S := P \ clusterClosedNbhd G.induced Uset ⟨u, huV⟩)
              ⟨htP, hd2⟩).trans ?_
            have hle2 : G.induced.edist ⟨u, huV⟩ d.snd ≤ 2 := by
              rcases (mem_clusterClosedNbhd_iff.mp hd1).2 with heq | hud1
              · rw [← heq]
                exact ((SimpleGraph.edist_le_one_iff_adj_or_eq).mpr (Or.inl d.adj)).trans
                  (by norm_num)
              · exact (SimpleGraph.edist_triangle.trans (add_le_add
                  ((SimpleGraph.edist_le_one_iff_adj_or_eq).mpr (Or.inl hud1))
                  ((SimpleGraph.edist_le_one_iff_adj_or_eq).mpr (Or.inl d.adj)))).trans
                  (by norm_num)
            exact hle2.trans (by exact_mod_cast hk2)
          · exact (edistSet_le_of_mem (S := P \ clusterClosedNbhd G.induced Uset ⟨u, huV⟩)
              ⟨hs, hsN⟩).trans hd
      exact_mod_cast hle
  -- Decompose every vertex `w ∈ p.support \ Lset` into `pre`, `suf`, or a unique consecutive
  -- segment `seg_ab`:
  have hp_decomp : ∀ w ∈ p.support, w ∉ Uset →
      w.1 ∈ pre ++ suf ∨
      ∃ a b, (a, b) ∈ π_sub.zip π_sub.tail ∧ 2 ≤ G.induced.dist a b ∧
        ∃ ha : a ∈ p.support, ∃ hb : b ∈ (p.dropUntil a ha).support,
          w ∈ ((p.dropUntil a ha).takeUntil b hb).support ∧ w ≠ a ∧ w ≠ b := by
    intro w hwP hwU
    -- Walk along `p`: either `w` is before `s₀` (in `pre`), after `t₀` (in `suf`), or between
    -- `s₀` and `t₀`!
    have hsplit_s : p.support = p_pre.support.dropLast ++ (p.dropUntil s₀ hs₀P).support :=
      (filter_split_of_take_drop hp_sp.isPath qU hs₀P (decide_eq_true
        (mem_clusterPathL_iff.mp ((hπ_sub_mem s₀).mp (List.head_mem hπ_sub_ne))).2)).1
    rw [hsplit_s, List.mem_append] at hwP
    rcases hwP with hw_pre | hw_drop
    · exact Or.inl (List.mem_append_left _ (List.mem_map.mpr ⟨w, hw_pre, rfl⟩))
    · have hsplit_t : (p.dropUntil s₀ hs₀P).support = p_mid.support ++ p_suf.support.tail := by
        have := congrArg Walk.support (Walk.take_spec (p.dropUntil s₀ hs₀P) ht₀P)
        rw [Walk.support_append] at this; exact this.symm
      rw [hsplit_t, List.mem_append] at hw_drop
      rcases hw_drop with hw_mid | hw_suf
      · right
        -- Find the last `a ∈ π_sub` at or before `w` along `p_mid`:
        -- Simply induct on `π_sub` along the `dropUntil` chain!
        have hmid_mem : ∀ (l : List {z // z ∈ G.vertices}) (a : {z // z ∈ G.vertices})
            (ha : a ∈ p.support),
            (p.dropUntil a ha).support.filter qU = a :: l →
            (hl : l ≠ []) →
            let t := l.getLast hl
            ∀ (ht : t ∈ (p.dropUntil a ha).support),
              w ∈ ((p.dropUntil a ha).takeUntil t ht).support →
              ∃ a' b', (a', b') ∈ (a :: l).zip (a :: l).tail ∧ 2 ≤ G.induced.dist a' b' ∧
                ∃ ha' : a' ∈ p.support, ∃ hb' : b' ∈ (p.dropUntil a' ha').support,
                  w ∈ ((p.dropUntil a' ha').takeUntil b' hb').support ∧ w ≠ a' ∧ w ≠ b' := by
          intro l; induction l with
          | nil => intro _ _ _ hne; exact (hne rfl).elim
          | cons b l' ih =>
            intro a ha hfl hl t ht hw_in
            have hqb : qU b = true :=
              (List.mem_filter.mp (hfl ▸ List.mem_cons_of_mem _ List.mem_cons_self)).2
            have hb : b ∈ (p.dropUntil a ha).support :=
              (List.mem_filter.mp (hfl ▸ List.mem_cons_of_mem _ List.mem_cons_self)).1
            -- Split `(p.dropUntil a ha).support` at `b`!
            have hwb_or : w ∈ ((p.dropUntil a ha).takeUntil b hb).support ∨
                w ∈ ((p.dropUntil a ha).dropUntil b hb).support := by
              have h2 := congrArg Walk.support (Walk.take_spec (p.dropUntil a ha) hb)
              rw [Walk.support_append] at h2
              have hw_da : w ∈ (p.dropUntil a ha).support :=
                Walk.support_takeUntil_subset_support _ ht hw_in
              rw [← h2, List.mem_append] at hw_da
              exact hw_da.imp id List.mem_of_mem_tail
            rcases hwb_or with hw_ab | hw_after
            · have ha_f : a ∈ (p.dropUntil a ha).support.filter qU := by
                rw [hfl]; exact List.mem_cons_self
              have hwa : w ≠ a := fun h =>
                hwU (h ▸ decide_eq_true_eq.mp (List.mem_filter.mp ha_f).2)
              have hwb : w ≠ b := fun h => hwU (h ▸ decide_eq_true_eq.mp hqb)
              have hq_sp := (hp_sp.dropUntil ha).takeUntil hb
              have hd2 : 2 ≤ G.induced.dist a b := by
                rw [← isShortestPath_iff.mp hq_sp]
                by_contra hlt; push Not at hlt
                have hsup_len : ((p.dropUntil a ha).takeUntil b hb).support.length ≤ 2 := by
                  rw [Walk.length_support]; omega
                cases hq : ((p.dropUntil a ha).takeUntil b hb) with
                | nil => exact hwa (by simpa using hw_ab)
                | @cons _ c _ _ q' =>
                  cases q' with
                  | nil =>
                    simp only [hq, Walk.support_cons, Walk.support_nil, List.mem_cons,
                      List.not_mem_nil, or_false] at hw_ab
                    rcases hw_ab with h1 | h2
                    · exact hwa h1
                    · exact hwb h2
                  | cons _ _ => simp [hq] at hsup_len
              exact ⟨a, b, List.mem_cons_self, hd2, ha, hb, hw_ab, hwa, hwb⟩
            · cases l' with
              | nil =>
                -- `b = t`, and `w ∈ takeUntil t` and `w ∈ dropUntil t`, so `w = t = b`,
                -- contradicting `hwU`!
                have hbt : t = b := by simp [t]
                have hnd := (hp_sp.isPath.dropUntil ha).support_nodup
                have h2 := congrArg Walk.support (Walk.take_spec (p.dropUntil a ha) ht)
                rw [Walk.support_append] at h2; rw [← h2] at hnd
                have hwt : w = t := by
                  have hcong : ∀ (x y : {z // z ∈ G.vertices})
                      (hx : x ∈ (p.dropUntil a ha).support) (hy : y ∈ (p.dropUntil a ha).support),
                      x = y → w ∈ ((p.dropUntil a ha).dropUntil x hx).support →
                      w ∈ ((p.dropUntil a ha).dropUntil y hy).support := by
                    rintro _ _ _ _ rfl; exact id
                  have hwa' := hcong b t hb ht hbt.symm hw_after
                  rw [walk_support_eq_cons ((p.dropUntil a ha).dropUntil t ht)] at hwa'
                  rcases List.mem_cons.mp hwa' with rfl | htl
                  · rfl
                  · exfalso; exact (List.nodup_append.mp hnd).2.2 w hw_in w htl rfl
                exact (hwU (hwt ▸ hbt ▸ decide_eq_true_eq.mp hqb)).elim
              | cons c l'' =>
                have hdrop_b : (p.dropUntil b
                  (Walk.support_dropUntil_subset_support p ha hb)).support.filter qU =
                    b :: c :: l'' := by
                  have hres := filter_split_consec (hp_sp.isPath.dropUntil ha) qU
                    (show (p.dropUntil a ha).support.filter qU = [] ++ a :: b :: (c :: l'')
                      from hfl)
                  simp only [Walk.dropUntil_first] at hres
                  rw [dropUntil_dropUntil_of_isPath hp_sp.isPath ha hb] at hres
                  exact hres.2
                have hne_cl : c :: l'' ≠ [] := List.cons_ne_nil _ _
                have ht_eq : t = (c :: l'').getLast hne_cl := by simp [t]
                have hbP : b ∈ p.support := Walk.support_dropUntil_subset_support p ha hb
                have ht_in_b : (c :: l'').getLast hne_cl ∈ (p.dropUntil b hbP).support := by
                  have : t ∈ (p.dropUntil b hbP).support.filter qU := by
                    rw [hdrop_b, ht_eq]; exact List.mem_cons_of_mem _ (List.getLast_mem hne_cl)
                  rw [← ht_eq]; exact (List.mem_filter.mp this).1
                have hw_in_b : w ∈ ((p.dropUntil b hbP).takeUntil _ ht_in_b).support := by
                  rw [dropUntil_dropUntil_of_isPath hp_sp.isPath ha hb] at hw_after
                  -- `w ∈ takeUntil t` and `w ∈ dropUntil b`, so `w ∈ (dropUntil b).takeUntil t`!
                  have hsplit_t :=
                    congrArg Walk.support (Walk.take_spec (p.dropUntil b hbP) ht_in_b)
                  rw [Walk.support_append] at hsplit_t
                  rw [← hsplit_t, List.mem_append] at hw_after
                  rcases hw_after with h1 | h2
                  · exact h1
                  · -- If `w ∈ (dropUntil t).tail`, contradicts `w ∈ takeUntil t` by `Nodup`!
                    exfalso
                    have hnd := (hp_sp.isPath.dropUntil ha).support_nodup
                    have hst := congrArg Walk.support (Walk.take_spec (p.dropUntil a ha) ht)
                    rw [Walk.support_append] at hst; rw [← hst] at hnd
                    have htail_sub : ((p.dropUntil b hbP).dropUntil _ ht_in_b).support.tail =
                        ((p.dropUntil a ha).dropUntil t ht).support.tail := by
                      have h2' := dropUntil_dropUntil_of_isPath hp_sp.isPath ha ht
                      have h3' := dropUntil_dropUntil_of_isPath hp_sp.isPath hbP ht_in_b
                      have hcong : ∀ (t₁ t₂ : {z // z ∈ G.vertices})
                          (ht₁ : t₁ ∈ p.support) (ht₂ : t₂ ∈ p.support), t₁ = t₂ →
                          (p.dropUntil t₁ ht₁).support.tail =
                            (p.dropUntil t₂ ht₂).support.tail := by
                        rintro _ _ _ _ rfl; rfl
                      rw [h3', h2']
                      exact hcong _ _ _ _ ht_eq.symm
                    rw [htail_sub] at h2
                    exact (List.nodup_append.mp hnd).2.2 w hw_in w h2 rfl
                obtain ⟨a', b', hab', hd2', ha', hb', hw', hwa', hwb'⟩ :=
                  ih b hbP hdrop_b hne_cl ht_in_b hw_in_b
                exact ⟨a', b', List.mem_cons_of_mem _ hab', hd2', ha', hb', hw', hwa', hwb'⟩
        cases hπ_c : π_sub with
        | nil => exact (hπ_sub_ne hπ_c).elim
        | cons a₀ l₀ =>
          cases hl₀ : l₀ with
          | nil =>
            have hs_eq : s₀ = a₀ := by simp [s₀, hπ_c]
            have ht_eq : t₀ = a₀ := by simp [t₀, hπ_c, hl₀]
            have hw_eq : w = s₀ := by
              have : p_mid.length = 0 := by
                rw [isShortestPath_iff.mp ((hp_sp.dropUntil hs₀P).takeUntil ht₀P), hs_eq, ht_eq,
                  SimpleGraph.dist_self]
              have hlen0 : ∀ {a b : {z // z ∈ G.vertices}} (q : G.induced.Walk a b),
                  q.length = 0 → ∀ z ∈ q.support, z = a := by
                rintro _ _ (_ | _) h z hz
                · exact List.mem_singleton.mp hz
                · simp at h
              exact hlen0 p_mid this w hw_mid
            exact (hwU (hw_eq ▸
              (mem_clusterPathL_iff.mp ((hπ_sub_mem s₀).mp (List.head_mem hπ_sub_ne))).2)).elim
          | cons b₀ l₁ =>
            have hs_eq : s₀ = a₀ := by simp [s₀, hπ_c]
            have hdrop_s : (p.dropUntil s₀ hs₀P).support.filter qU = s₀ :: b₀ :: l₁ := by
              rw [hdrop_eq', hπ_c, hl₀, hs_eq]
            have ht_eq : t₀ = (b₀ :: l₁).getLast (List.cons_ne_nil _ _) := by
              simp [t₀, hπ_c, hl₀]
            obtain ⟨a', b', hab', hd2', ha', hb', hw', hwa', hwb'⟩ :=
              hmid_mem (b₀ :: l₁) s₀ hs₀P hdrop_s (List.cons_ne_nil _ _) (ht_eq ▸ ht₀P)
                (by
                  have hcong : ∀ (t₁ t₂ : {z // z ∈ G.vertices})
                      (ht₁ : t₁ ∈ (p.dropUntil s₀ hs₀P).support)
                      (ht₂ : t₂ ∈ (p.dropUntil s₀ hs₀P).support), t₁ = t₂ →
                      w ∈ ((p.dropUntil s₀ hs₀P).takeUntil t₁ ht₁).support →
                      w ∈ ((p.dropUntil s₀ hs₀P).takeUntil t₂ ht₂).support := by
                    rintro _ _ _ _ rfl; exact id
                  exact hcong _ _ _ _ ht_eq hw_mid)
            refine ⟨a', b', ?_, hd2', ha', hb', hw', hwa', hwb'⟩
            rw [← hs_eq]; exact hab'
      · exact Or.inl (List.mem_append_right _ (List.mem_map.mpr ⟨w, hw_suf, rfl⟩))
  -- Helper: for any `(a, b) ∈ π_sub.zip π_sub.tail` with `d ≥ 2`, the true internal segment
  -- `seg_ab` lies in `clusterFilterK1 G k U L R₁ R₂ (clusterCands G U a.1 b.1)`!
  have htrue_seg : ∀ a b, (a, b) ∈ π_sub.zip π_sub.tail → 2 ≤ G.induced.dist a b →
      ∃ seg ∈ clusterFilterK1 G k U L R₁ R₂ (clusterCands G U a.1 b.1),
        (∀ w, w.1 ∈ seg ↔ ∃ ha : a ∈ p.support, ∃ hb : b ∈ (p.dropUntil a ha).support,
          w ∈ ((p.dropUntil a ha).takeUntil b hb).support ∧ w ≠ a ∧ w ≠ b) := by
    intro a b hab hd2
    obtain ⟨ha, hb, _, hq3, hqd, hq_int⟩ := hconsec_sub a b hab
    set q := (p.dropUntil a ha).takeUntil b hb
    let seg : List ℕ := q.support.tail.dropLast.map Subtype.val
    have hseg_in_cands : seg ∈ clusterCands G U a.1 b.1 := by
      have hcand_aux : ∀ {a b : {z // z ∈ G.vertices}} (q : G.induced.Walk a b),
          IsShortestPath G.induced q → 2 ≤ q.length → q.length ≤ 3 →
          (∀ w ∈ q.support, w ≠ a → w ≠ b → w ∉ Uset) →
          q.support.tail.dropLast.map Subtype.val ∈ clusterCands G U a.1 b.1 := by
        intro a b q hq_sp hq2 hq3 hq_int
        have hqd := isShortestPath_iff.mp hq_sp
        rw [clusterCands_eq, distNat_eq_dist a.2 b.2 (hConn a b)]
        cases q with
        | nil => simp at hq2
        | @cons _ x _ hax q1 =>
          cases q1 with
          | nil => simp at hq2
          | @cons _ y _ hxy q2 =>
            cases q2 with
            | nil =>
              have hd_eq : G.induced.dist a b = 2 := by simp [← hqd]
              have hx_notU : x ∉ Uset := hq_int x (by simp) (fun h => hax.ne h.symm)
                (fun h => hxy.ne h)
              simp only [hd_eq, beq_self_eq_true, ↓reduceIte, Walk.support_cons, Walk.support_nil,
                List.tail_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
                List.dropLast_singleton, List.map_cons, List.map_nil]
              exact List.mem_map.mpr ⟨x.1, List.mem_filter.mpr ⟨(hrem_iff x.1).mpr ⟨x.2, hx_notU⟩,
                by simp only [Bool.and_eq_true, Graph.adjBool_eq_true_iff]
                   exact ⟨hax, hxy⟩⟩, rfl⟩
            | @cons _ z _ hyz q3 =>
              cases q3 with
              | nil =>
                have hd_eq : G.induced.dist a b = 3 := by simp [← hqd]
                have hx_notU : x ∉ Uset := hq_int x (by simp) (fun h => hax.ne h.symm)
                  (fun h => by
                    have h1 := hq_sp.dist_getVert (show 1 ≤ 3 by omega)
                    rw [show (Walk.cons hax (Walk.cons hxy (Walk.cons hyz Walk.nil))).getVert 1 = x
                      from rfl, h, ← hqd] at h1; simp at h1)
                have hy_notU : y ∉ Uset := hq_int y (by simp)
                  (fun h => by
                    have h2 := hq_sp.dist_getVert (show 2 ≤ 3 by omega)
                    rw [show (Walk.cons hax (Walk.cons hxy (Walk.cons hyz Walk.nil))).getVert 2 = y
                      from rfl, h, SimpleGraph.dist_self] at h2; omega)
                  (fun h => hyz.ne h)
                simp only [hd_eq, show (3 == 2) = false by decide, Bool.false_eq_true, ↓reduceIte,
                  beq_self_eq_true, Walk.support_cons, Walk.support_nil, List.tail_cons,
                  List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
                  List.map_cons, List.map_nil]
                exact List.mem_flatMap.mpr ⟨x.1, (hrem_iff x.1).mpr ⟨x.2, hx_notU⟩,
                  List.mem_map.mpr ⟨y.1, List.mem_filter.mpr ⟨(hrem_iff y.1).mpr ⟨y.2, hy_notU⟩,
                    by simp only [Bool.and_eq_true, Graph.adjBool_eq_true_iff]
                       exact ⟨⟨hax, hxy⟩, hyz⟩⟩, rfl⟩⟩
              | cons _ _ => simp only [Walk.length_cons] at hq3; omega
      exact hcand_aux q ((hp_sp.dropUntil ha).takeUntil hb) (by omega) hq3 hq_int
    have hseg_iff : ∀ w : {z // z ∈ G.vertices}, w.1 ∈ seg ↔
        ∃ ha' : a ∈ p.support, ∃ hb' : b ∈ (p.dropUntil a ha').support,
          w ∈ ((p.dropUntil a ha').takeUntil b hb').support ∧ w ≠ a ∧ w ≠ b := by
      intro w
      have hq_tail_ne : q.support.tail ≠ [] := by
        intro he
        have hl := congrArg List.length (walk_support_eq_cons q)
        rw [he, Walk.length_support] at hl
        simp only [List.length_cons, List.length_nil] at hl
        dsimp only [q] at hqd; omega
      have hsup_eq : q.support = a :: (q.support.tail.dropLast) ++ [b] := by
        have h1 := walk_support_eq_cons q
        have h2 := List.dropLast_append_getLast hq_tail_ne
        have hlast_t : q.support.tail.getLast hq_tail_ne = b := by
          have h := List.getLast_cons hq_tail_ne (a := a)
          have h' : (a :: q.support.tail).getLast (List.cons_ne_nil _ _) =
              q.support.getLast (Walk.support_ne_nil q) := by
            congr 1; exact h1.symm
          rw [Walk.getLast_support] at h'
          exact h.symm.trans h'
        have h2' : a :: q.support.tail = a :: (q.support.tail.dropLast ++ [b]) :=
          congrArg (List.cons a) (h2.symm.trans (congrArg (fun x => q.support.tail.dropLast ++ [x])
            hlast_t))
        exact h1.trans h2'
      refine ⟨fun hw => ?_, fun ⟨_, _, hw, hwa, hwb⟩ => ?_⟩
      · obtain ⟨w', hw', hweq⟩ := List.mem_map.mp hw
        have hww : w' = w := Subtype.ext hweq; subst hww
        have hmem : w' ∈ q.support := by rw [hsup_eq]; simp [hw']
        have hnd := ((hp_sp.dropUntil ha).takeUntil hb).isPath.support_nodup
        rw [hsup_eq] at hnd
        have hwa : w' ≠ a := fun h => (List.nodup_cons.mp hnd).1
          (Eq.subst (motive := fun x => x ∈ q.support.tail.dropLast ++ [b]) h
            (List.mem_append_left [b] hw'))
        have hwb : w' ≠ b := fun h =>
          (List.nodup_append.mp (List.nodup_cons.mp hnd).2).2.2 w' hw' b List.mem_cons_self h
        exact ⟨ha, hb, hmem, hwa, hwb⟩
      · rw [hsup_eq, List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton] at hw
        exact List.mem_map.mpr ⟨w, (hw.resolve_left hwa).resolve_right hwb, rfl⟩
    refine ⟨seg, ?_, hseg_iff⟩
    rw [clusterFilterK1_eq]
    split_ifs with hk1
    swap
    · exact hseg_in_cands
    have hk1' : x.target = 1 := decide_eq_true_eq.mp hk1
    refine List.mem_filter.mpr ⟨hseg_in_cands, List.all_eq_true.mpr fun z hz => ?_⟩
    simp only [Bool.or_eq_true, Bool.not_eq_true']
    by_cases hany : (clusterCands G U a.1 b.1).any (hitsClosedNbhd G z) = true
    · right
      obtain ⟨hzV, hzU⟩ := (hrem_iff z).mp (List.mem_filter.mp hz).1
      have hLset_eq : ({w : {v // v ∈ G.vertices} | w.1 ∈ L}) = Lset := Set.ext hL_iff
      have hR1set_eq : ({w : {v // v ∈ G.vertices} | w.1 ∈ R₁}) = R₁set := Set.ext hR1_iff
      have hR2set_eq : ({w : {v // v ∈ G.vertices} | w.1 ∈ R₂}) = R₂set := Set.ext hR2_iff
      have hdz2 : clusterDelta G.induced Lset R₁set R₂set ⟨z, hzV⟩ = 2 := by
        have h1 := decide_eq_true_eq.mp (List.mem_filter.mp hz).2
        have h2 := clusterDeltaNat_eq hConn hL_V hR1_V hR2_V hL_ne hzV
        rw [hLset_eq, hR1set_eq, hR2set_eq] at h2; rw [← h2, h1]; rfl
      have hdz_out := clusterDelta_eq_edist_outside_modulator hConn hUmod p ⟨wU, hwU, hwP⟩
        (show (⟨z, hzV⟩ : {w // w ∈ G.vertices}) ∉ Uset from hzU)
      have hhitP : ∃ w ∈ P, w ∈ clusterClosedNbhd G.induced Uset ⟨z, hzV⟩ := by
        obtain ⟨w, hwP', hdw⟩ := hasEccentricityLe_iff.mp hp_ecc ⟨z, hzV⟩
        by_cases hwK : w ∈ clusterClosedNbhd G.induced Uset ⟨z, hzV⟩
        · exact ⟨w, hwP', hwK⟩
        · exfalso
          have hle1 : edistSet G.induced ⟨z, hzV⟩ (P \ clusterClosedNbhd G.induced Uset ⟨z,
            hzV⟩) ≤ 1 := by
            rw [edistSet_eq_iInf]
            have hdw' : G.induced.edist ⟨z, hzV⟩ w ≤ 1 := by rw [hk1'] at hdw; simpa using hdw
            exact (biInf_le (fun x => G.induced.edist _ x)
              (show w ∈ P \ clusterClosedNbhd G.induced Uset ⟨z, hzV⟩ from ⟨hwP', hwK⟩)).trans hdw'
          rw [← hdz_out, hdz2] at hle1; exact absurd hle1 (by decide)
      obtain ⟨w, hwP', hwK⟩ := hhitP
      -- Extract endpoints `x', y' ∈ K(z)` of `s'` adjacent to `a` and `b`:
      obtain ⟨s', hs', hx'hit⟩ := List.any_eq_true.mp hany
      obtain ⟨x', y', hx'U, hy'U, hax', hy'b, hx'K, hy'K⟩ :
          ∃ x' y' : {v // v ∈ G.vertices}, x' ∉ Uset ∧ y' ∉ Uset ∧
            G.induced.Adj a x' ∧ G.induced.Adj y' b ∧
            x' ∈ clusterClosedNbhd G.induced Uset ⟨z, hzV⟩ ∧
            y' ∈ clusterClosedNbhd G.induced Uset ⟨z, hzV⟩ := by
        rw [clusterCands_eq] at hs'
        have hmemK : ∀ (u₁ u₂ : {v // v ∈ G.vertices}), u₁ ∉ Uset → u₂ ∉ Uset →
            (u₁ = u₂ ∨ G.induced.Adj u₁ u₂) →
            u₁ ∈ clusterClosedNbhd G.induced Uset ⟨z, hzV⟩ →
            u₂ ∈ clusterClosedNbhd G.induced Uset ⟨z, hzV⟩ := by
          intro u₁ u₂ hu₁ hu₂ h12 hu₁K
          refine mem_clusterClosedNbhd_iff.mpr ⟨hu₂, ?_⟩
          rcases h12 with rfl | hadj
          · exact (mem_clusterClosedNbhd_iff.mp hu₁K).2
          · rcases (mem_clusterClosedNbhd_iff.mp hu₁K).2 with rfl | hzu1
            · exact Or.inr hadj
            · exact (cluster_modulator_adj_trans hUmod hzU hu₁ hu₂ hzu1 hadj).imp Eq.symm id
        split_ifs at hs' with hd2' hd3'
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs'
          obtain ⟨huRem, huAdj⟩ := List.mem_filter.mp hu
          obtain ⟨huV, huU⟩ := (hrem_iff u).mp huRem
          simp only [Bool.and_eq_true] at huAdj
          have hhit : u = z ∨ G.induced.Adj ⟨u, huV⟩ ⟨z, hzV⟩ := by
            simp only [hitsClosedNbhd_eq, List.any_cons, List.any_nil, Bool.or_false,
              Bool.or_eq_true, decide_eq_true_eq] at hx'hit
            exact hx'hit.imp id (Graph.adjBool_eq_true_iff G _ _).mp
          have huK : (⟨u, huV⟩ : {v // v ∈ G.vertices}) ∈ clusterClosedNbhd G.induced Uset ⟨z,
            hzV⟩ :=
            mem_clusterClosedNbhd_iff.mpr ⟨huU, hhit.imp (fun h => Subtype.ext h) (fun h => h.symm)⟩
          exact ⟨⟨u, huV⟩, ⟨u, huV⟩, huU, huU,
            (Graph.adjBool_eq_true_iff G _ _).mp huAdj.1,
            (Graph.adjBool_eq_true_iff G _ _).mp huAdj.2, huK, huK⟩
        · obtain ⟨u, hu, hflat⟩ := List.mem_flatMap.mp hs'
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hflat
          obtain ⟨huV, huU⟩ := (hrem_iff u).mp hu
          obtain ⟨hvRem, hvAdj⟩ := List.mem_filter.mp hv
          obtain ⟨hvV, hvU⟩ := (hrem_iff v).mp hvRem
          simp only [Bool.and_eq_true] at hvAdj
          have huv : G.induced.Adj ⟨u, huV⟩ ⟨v, hvV⟩ :=
            (Graph.adjBool_eq_true_iff G _ _).mp hvAdj.1.2
          simp only [hitsClosedNbhd_eq, List.any_cons, List.any_nil, Bool.or_false,
            Bool.or_eq_true, decide_eq_true_eq] at hx'hit
          have huK_or_hvK : (⟨u,
            huV⟩ : {v // v ∈ G.vertices}) ∈ clusterClosedNbhd G.induced Uset ⟨z, hzV⟩ ∨
              (⟨v, hvV⟩ : {v // v ∈ G.vertices}) ∈ clusterClosedNbhd G.induced Uset ⟨z, hzV⟩ := by
            rcases hx'hit with (rfl | hadj) | (rfl | hadj)
            · exact Or.inl (mem_clusterClosedNbhd_iff.mpr ⟨huU, Or.inl rfl⟩)
            · exact Or.inl (mem_clusterClosedNbhd_iff.mpr
                ⟨huU, Or.inr ((Graph.adjBool_eq_true_iff G _ _).mp hadj).symm⟩)
            · exact Or.inr (mem_clusterClosedNbhd_iff.mpr ⟨hvU, Or.inl rfl⟩)
            · exact Or.inr (mem_clusterClosedNbhd_iff.mpr
                ⟨hvU, Or.inr ((Graph.adjBool_eq_true_iff G _ _).mp hadj).symm⟩)
          rcases huK_or_hvK with huK | hvK
          · exact ⟨⟨u, huV⟩, ⟨v, hvV⟩, huU, hvU,
              (Graph.adjBool_eq_true_iff G _ _).mp hvAdj.1.1,
              (Graph.adjBool_eq_true_iff G _ _).mp hvAdj.2, huK,
                hmemK _ _ huU hvU (Or.inr huv) huK⟩
          · exact ⟨⟨u, huV⟩, ⟨v, hvV⟩, huU, hvU,
              (Graph.adjBool_eq_true_iff G _ _).mp hvAdj.1.1,
              (Graph.adjBool_eq_true_iff G _ _).mp hvAdj.2,
                hmemK _ _ hvU huU (Or.inr huv.symm) hvK, hvK⟩
        · simp at hs'
      -- Show `w` MUST lie in `q.support` (otherwise shortcutting through `x'` or `y'` beats
      -- `p`!):
      have hw_in_q : w ∈ q.support := by
        have hsp1 := (filter_split_of_take_drop hp_sp.isPath qU ha
          (decide_eq_true (mem_clusterPathL_iff.mp ((hπ_sub_mem a).mp
            (List.of_mem_zip hab).1)).2)).1
        have hsp2 : (p.dropUntil a ha).support =
          q.support ++ ((p.dropUntil a ha).dropUntil b hb).support.tail := by
          have := congrArg Walk.support (Walk.take_spec (p.dropUntil a ha) hb)
          rw [Walk.support_append] at this; exact this.symm
        change w ∈ p.support at hwP'
        rw [hsp1, hsp2, List.mem_append, List.mem_append] at hwP'
        rcases hwP' with hw_before | hw_q | hw_after
        · exfalso
          -- `w` precedes `a` on `p`, so `d(w, b) = d(w, a) + d(a, b) ≥ 1 + 2 = 3`,
          -- yet `w, y' ∈ K(z)` gives `d(w, b) ≤ d(w, y') + d(y', b) ≤ 1 + 1 = 2`!
          have hwb_le2 : G.induced.dist w b ≤ 2 := by
            have hwy : G.induced.dist w y' ≤ 1 := by
              by_cases heq : w = y'
              · simp [heq]
              · have hadj : G.induced.Adj w y' := by
                  rcases (mem_clusterClosedNbhd_iff.mp hwK).2 with rfl | hzw
                  · rcases (mem_clusterClosedNbhd_iff.mp hy'K).2 with rfl | hzy
                    · exact (heq rfl).elim
                    · exact hzy
                  · rcases (mem_clusterClosedNbhd_iff.mp hy'K).2 with rfl | hzy
                    · exact hzw.symm
                    · exact (cluster_modulator_adj_trans hUmod
                        (mem_clusterClosedNbhd_iff.mp hwK).1 hzU
                        (mem_clusterClosedNbhd_iff.mp hy'K).1 hzw.symm hzy).resolve_left heq
                exact (G.induced.dist_le (Walk.cons hadj Walk.nil)).trans (by simp)
            exact (SimpleGraph.Reachable.dist_triangle_left (hConn w y') b).trans
              (add_le_add hwy (G.induced.dist_le (Walk.cons hy'b Walk.nil)))
          have hwa_pos : 1 ≤ G.induced.dist w a := by
            have hne : w ≠ a :=
              fun h => (mem_clusterClosedNbhd_iff.mp hwK).1
                (h ▸ (mem_clusterPathL_iff.mp ((hπ_sub_mem a).mp (List.of_mem_zip hab).1)).2)
            exact dist_pos_of_reachable_ne (hConn w a) hne
          have hwb_ge3 : 3 ≤ G.induced.dist w b := by
            have htake_b : b ∈ (p.dropUntil a ha).support := hb
            have hsub_wa : [w, a, b].Sublist p.support := by
              have h1 : [w].Sublist (p.takeUntil a ha).support.dropLast :=
                List.singleton_sublist.mpr hw_before
              have h2 : [a, b].Sublist (p.dropUntil a ha).support := by
                rw [walk_support_eq_cons (p.dropUntil a ha)]
                have hne_ab : a ≠ b := fun h => by
                  rw [h, SimpleGraph.dist_self] at hd2; omega
                have hb_tl : b ∈ (p.dropUntil a ha).support.tail := by
                  rw [walk_support_eq_cons] at hb; exact (List.mem_cons.mp
                    hb).resolve_left hne_ab.symm
                exact List.Sublist.cons_cons a (List.singleton_sublist.mpr hb_tl)
              simpa [hsp1] using h1.append h2
            have hsum :=
                dist_sum_of_sublist_shortest G.induced hp_sp (List.cons_ne_nil _ _) hsub_wa
            have hsum2 := dist_sum_of_sublist_shortest G.induced hp_sp (List.cons_ne_nil w [b])
              ((List.Sublist.cons_cons w
                (List.Sublist.cons a (List.Sublist.refl [b]))).trans hsub_wa)
            simp only [List.head_cons, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
              List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              List.getLast_cons_cons, List.getLast_singleton] at hsum hsum2
            omega
          omega
        · exact hw_q
        · exfalso
          -- `b` precedes `w` on `p`, so `d(a, w) ≥ d(a, b) + 1 ≥ 3`, yet `d(a, w) ≤ d(a, x') +
          -- d(x', w) ≤ 2`!
          have haw_le2 : G.induced.dist a w ≤ 2 := by
            have hxw : G.induced.dist x' w ≤ 1 := by
              by_cases heq : x' = w
              · simp [heq]
              · have hadj : G.induced.Adj x' w := by
                  rcases (mem_clusterClosedNbhd_iff.mp hx'K).2 with rfl | hzx
                  · rcases (mem_clusterClosedNbhd_iff.mp hwK).2 with rfl | hzw
                    · exact (heq rfl).elim
                    · exact hzw
                  · rcases (mem_clusterClosedNbhd_iff.mp hwK).2 with rfl | hzw
                    · exact hzx.symm
                    · exact (cluster_modulator_adj_trans hUmod
                        (mem_clusterClosedNbhd_iff.mp hx'K).1 hzU
                        (mem_clusterClosedNbhd_iff.mp hwK).1 hzx.symm hzw).resolve_left heq
                exact (G.induced.dist_le (Walk.cons hadj Walk.nil)).trans (by simp)
            exact (SimpleGraph.Reachable.dist_triangle_left (hConn a x') w).trans
              (add_le_add (G.induced.dist_le (Walk.cons hax' Walk.nil)) hxw)
          have hbw_pos : 1 ≤ G.induced.dist b w := by
            have hne : b ≠ w :=
              fun h => (mem_clusterClosedNbhd_iff.mp hwK).1
                (h ▸ (mem_clusterPathL_iff.mp ((hπ_sub_mem b).mp
                  (List.mem_of_mem_tail (List.of_mem_zip hab).2))).2)
            exact dist_pos_of_reachable_ne (hConn b w) hne
          have haw_ge3 : 3 ≤ G.induced.dist a w := by
            have hsub_bw : [b, w].Sublist ((p.dropUntil a ha).dropUntil b hb).support := by
              rw [walk_support_eq_cons]
              exact List.Sublist.cons_cons b (List.singleton_sublist.mpr hw_after)
            have hsub_abw : [a, b, w].Sublist (p.dropUntil a ha).support := by
              have h2 : (q.support.dropLast ++ ((p.dropUntil a ha).dropUntil b hb).support) =
                  (p.dropUntil a ha).support := by
                have := congrArg Walk.support (Walk.take_spec (p.dropUntil a ha) hb)
                rw [Walk.support_append] at this
                have hdl := List.dropLast_append_getLast (Walk.support_ne_nil q)
                rw [Walk.getLast_support] at hdl
                rw [← hdl, List.append_assoc, List.singleton_append,
                  ← walk_support_eq_cons] at this
                exact this
              have ha_dl : a ∈ q.support.dropLast := by
                have hdl := List.dropLast_append_getLast (Walk.support_ne_nil q)
                rw [Walk.getLast_support] at hdl
                have ha_q : a ∈ q.support := Walk.start_mem_support q
                rw [← hdl, List.mem_append] at ha_q
                exact ha_q.resolve_right (fun h => by
                  rw [List.mem_singleton.mp h, SimpleGraph.dist_self] at hd2; omega)
              rw [← h2]; exact (List.singleton_sublist.mpr ha_dl).append hsub_bw
            have hsum := dist_sum_of_sublist_shortest G.induced (hp_sp.dropUntil ha)
              (List.cons_ne_nil _ _) hsub_abw
            simp only [List.head_cons, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
              List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              List.getLast_cons_cons, List.getLast_singleton, SimpleGraph.dist_self,
                zero_add] at hsum
            omega
          omega
      have hw_seg : w.1 ∈ seg := (hseg_iff w).mpr ⟨ha, hb, hw_in_q,
        fun h => (mem_clusterClosedNbhd_iff.mp hwK).1
          (h ▸ (mem_clusterPathL_iff.mp ((hπ_sub_mem a).mp (List.of_mem_zip hab).1)).2),
        fun h => (mem_clusterClosedNbhd_iff.mp hwK).1
          (h ▸ (mem_clusterPathL_iff.mp ((hπ_sub_mem b).mp
            (List.mem_of_mem_tail (List.of_mem_zip hab).2))).2)⟩
      rw [hitsClosedNbhd_eq]
      refine List.any_eq_true.mpr ⟨w.1, hw_seg, ?_⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact (mem_clusterClosedNbhd_iff.mp hwK).2.imp (fun h => congrArg Subtype.val h)
        (fun h => (Graph.adjBool_eq_true_iff G _ _).mpr h.symm)
    · left; exact Bool.eq_false_iff.mpr hany
  -- Now assemble `k1Ok` and `cscBoolOfPad`!
  refine ⟨⟨⟨by rw [hstart, hfinish]; exact hlenOk, hdeltaOk⟩, ?_⟩, ?_⟩
  · -- `k1Ok`:
    simp only [Bool.or_eq_true, Bool.not_eq_true']
    by_cases hk1 : k = 1
    · right
      rw [show x.target = 1 from hk1] at hp_ecc
      rw [hk1]
      rw [List.all_eq_true]; intro z hz
      obtain ⟨hzV, hzU⟩ := (hrem_iff z).mp (List.mem_filter.mp hz).1
      have hLset_eq : ({w : {v // v ∈ G.vertices} | w.1 ∈ L}) = Lset := Set.ext hL_iff
      have hR1set_eq : ({w : {v // v ∈ G.vertices} | w.1 ∈ R₁}) = R₁set := Set.ext hR1_iff
      have hR2set_eq : ({w : {v // v ∈ G.vertices} | w.1 ∈ R₂}) = R₂set := Set.ext hR2_iff
      have hdz2 : clusterDelta G.induced Lset R₁set R₂set ⟨z, hzV⟩ = 2 := by
        have h1 := decide_eq_true_eq.mp (List.mem_filter.mp hz).2
        have h2 := clusterDeltaNat_eq hConn hL_V hR1_V hR2_V hL_ne hzV
        rw [hLset_eq, hR1set_eq, hR2set_eq] at h2; rw [← h2, h1]; rfl
      have hdz_out := clusterDelta_eq_edist_outside_modulator hConn hUmod p ⟨wU, hwU, hwP⟩
        (show (⟨z, hzV⟩ : {w // w ∈ G.vertices}) ∉ Uset from hzU)
      obtain ⟨w, hwP', hwK⟩ : ∃ w ∈ P, w ∈ clusterClosedNbhd G.induced Uset ⟨z, hzV⟩ := by
        obtain ⟨w, hwP', hdw⟩ := hasEccentricityLe_iff.mp hp_ecc ⟨z, hzV⟩
        by_cases hwK : w ∈ clusterClosedNbhd G.induced Uset ⟨z, hzV⟩
        · exact ⟨w, hwP', hwK⟩
        · exfalso
          have hle1 : edistSet G.induced ⟨z, hzV⟩ (P \ clusterClosedNbhd G.induced Uset ⟨z,
            hzV⟩) ≤ 1 := by
            rw [edistSet_eq_iInf]
            exact (biInf_le (fun x => G.induced.edist _ x)
              (show w ∈ P \ clusterClosedNbhd G.induced Uset ⟨z, hzV⟩ from ⟨hwP', hwK⟩)).trans hdw
          rw [← hdz_out, hdz2] at hle1; exact absurd hle1 (by decide)
      simp only [Bool.or_eq_true]
      rcases hp_decomp w hwP' (mem_clusterClosedNbhd_iff.mp hwK).1 with
        hw_ps | ⟨a, b, hab, hd2, ha, hb, hwq, hwa, hwb⟩
      · left
        rw [hitsClosedNbhd_eq]
        refine List.any_eq_true.mpr ⟨w.1, hw_ps, ?_⟩
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact (mem_clusterClosedNbhd_iff.mp hwK).2.imp (fun h => congrArg Subtype.val h)
          (fun h => (Graph.adjBool_eq_true_iff G _ _).mpr h.symm)
      · right
        obtain ⟨seg, hseg_fc, hseg_iff⟩ := htrue_seg a b hab hd2
        rw [hk1] at hseg_fc
        have hpq_act : (a.1, b.1) ∈ (π.zip π.tail).filter fun pq => decide (2 ≤
          distNat G pq.1 pq.2) := by
          refine List.mem_filter.mpr ⟨?_,
            decide_eq_true (by rwa [distNat_eq_dist a.2 b.2 (hConn a b)])⟩
          rw [hπ_eq, ← List.map_tail, List.zip_map]; exact List.mem_map.mpr ⟨(a, b), hab, rfl⟩
        refine List.any_eq_true.mpr ⟨(a.1, b.1), hpq_act, ?_⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
          List.all_eq_true]
        refine ⟨fun hemp => by simp [hemp] at hseg_fc, fun seg' hseg' => ?_⟩
        have hseg_hit : hitsClosedNbhd G z seg = true := by
          rw [hitsClosedNbhd_eq]
          refine List.any_eq_true.mpr ⟨w.1, (hseg_iff w).mpr ⟨ha, hb, hwq, hwa, hwb⟩, ?_⟩
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          exact (mem_clusterClosedNbhd_iff.mp hwK).2.imp (fun h => congrArg Subtype.val h)
            (fun h => (Graph.adjBool_eq_true_iff G _ _).mpr h.symm)
        have hseg_cand : seg ∈ clusterCands G U a.1 b.1 := by
          rw [clusterFilterK1_eq] at hseg_fc; simp only [decide_true, ↓reduceIte] at hseg_fc
          exact (List.mem_filter.mp hseg_fc).1
        rw [clusterFilterK1_eq] at hseg'; simp only [decide_true, ↓reduceIte] at hseg'
        have hall := List.all_eq_true.mp (List.mem_filter.mp hseg').2 z hz
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at hall
        exact hall.resolve_left (by
          simp only [List.any_eq_false, Bool.not_eq_true, not_forall, Bool.not_eq_false]
          exact ⟨seg, hseg_cand, hseg_hit⟩)
    · left; exact decide_eq_false hk1
  · -- `cscBoolOfPad ⟨reqs, groups⟩ (2 ^ U.length) = true`:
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
      refine List.mem_toFinset.mpr ?_
      rcases List.mem_append.mp hr' with h1 | h2
      · have hsub : R₁.Sublist U := by
          simpa [R₁, map_fst_zipIdx_eq] using (List.filter_sublist (l := U.zipIdx)
            (p := fun p => m.testBit (2 * p.2) && !m.testBit (2 * p.2 + 1))).map Prod.fst
        exact hsub.subset (List.mem_filter.mp h1).1
      · have hsub : R₂.Sublist U := by
          simpa [R₂, map_fst_zipIdx_eq] using (List.filter_sublist (l := U.zipIdx)
            (p := fun p => !m.testBit (2 * p.2) && m.testBit (2 * p.2 + 1))).map Prod.fst
        exact hsub.subset (List.mem_filter.mp h2).1
    rw [cscBoolOfPad_eq_true_iff _ (Nat.pow_le_pow_right (by decide) hnum_le),
      mem_ConstrainedSetCover_iff]
    -- Build `chosen` from `htrue_seg` for each active pair:
    have hact_eq : activePairs =
        ((π_sub.zip π_sub.tail).filter fun pq => decide (2 ≤ G.induced.dist pq.1 pq.2)).map
          (fun pq => (pq.1.1, pq.2.1)) := by
      simp only [activePairs, hπ_eq, ← List.map_tail, List.zip_map, List.filter_map]
      congr 1
      refine List.filter_congr fun pq _ => ?_
      simp [Prod.map, distNat_eq_dist pq.1.2 pq.2.2 (hConn pq.1 pq.2)]
    let fseg (pq : {z // z ∈ G.vertices} × {z // z ∈ G.vertices}) : List ℕ :=
      if h : pq ∈ π_sub.zip π_sub.tail ∧ 2 ≤ G.induced.dist pq.1 pq.2 then
        let seg := (htrue_seg pq.1 pq.2 h.1 h.2).choose
        (R₁.filter fun r => seg.any fun w => G.adjBool w r) ++
        (R₂.filter fun r => seg.any fun w => decide (distNat G w r ≤ 2))
      else []
    let actSub := (π_sub.zip π_sub.tail).filter fun pq => decide (2 ≤ G.induced.dist pq.1 pq.2)
    refine ⟨actSub.map fseg, ?_, ?_⟩
    · rw [show groups = actSub.map (fun pq =>
          (clusterFilterK1 G k U L R₁ R₂ (clusterCands G U pq.1.1 pq.2.1)).map fun seg =>
            (R₁.filter fun r => seg.any fun w => G.adjBool w r) ++
            (R₂.filter fun r => seg.any fun w => decide (distNat G w r ≤ 2))) by
          simp [groups, actSub, hact_eq, List.map_map, Function.comp_def]]
      suffices ∀ (l : List ({z // z ∈ G.vertices} × {z // z ∈ G.vertices})),
          (∀ pq ∈ l, pq ∈ π_sub.zip π_sub.tail ∧ 2 ≤ G.induced.dist pq.1 pq.2) →
          List.Forall₂ (· ∈ ·) (l.map fseg) (l.map fun pq =>
            (clusterFilterK1 G k U L R₁ R₂ (clusterCands G U pq.1.1 pq.2.1)).map fun seg =>
              (R₁.filter fun r => seg.any fun w => G.adjBool w r) ++
              (R₂.filter fun r => seg.any fun w => decide (distNat G w r ≤ 2))) by
        exact this actSub fun pq hpq =>
          let h := List.mem_filter.mp hpq; ⟨h.1, decide_eq_true_eq.mp h.2⟩
      intro l; induction l with
      | nil => intro _; exact List.Forall₂.nil
      | cons pq tl ih =>
        intro hl
        have hpq' := hl pq List.mem_cons_self
        refine List.Forall₂.cons ?_ (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
        simp only [fseg, dite_eq_left hpq']
        exact List.mem_map.mpr ⟨_, (htrue_seg pq.1 pq.2 hpq'.1 hpq'.2).choose_spec.1, rfl⟩
    · intro r hr
      rcases List.mem_append.mp hr with hr1 | hr2
      · obtain ⟨hrR1, hcond⟩ := List.mem_filter.mp hr1
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
        have hrV := hR1_V r hrR1
        have hr_spec := (hR1_iff ⟨r, hrV⟩).mp hrR1
        -- Since `edistSet r P = 1`, there is `w ∈ P` with `G.Adj w r`!
        have hex_w : ∃ w ∈ P, G.induced.Adj w ⟨r, hrV⟩ := by
          have h1 : edistSet G.induced ⟨r, hrV⟩ P = 1 := (mem_clusterPathR_iff.mp hr_spec).2
          obtain ⟨w, hwP, hmin⟩ :=
            exists_minimalFor_of_wellFoundedLT (· ∈ P) (fun x => G.induced.edist ⟨r, hrV⟩ x)
              ⟨wU, hwP⟩
          have hed : G.induced.edist ⟨r, hrV⟩ w = 1 := by
            refine le_antisymm ?_ (h1 ▸ edistSet_le_of_mem hwP)
            rw [← h1, edistSet_eq_iInf]
            refine le_iInf fun s => le_iInf fun hs => ?_
            by_contra hlt
            push Not at hlt
            exact not_le_of_gt hlt (hmin hs hlt.le)
          exact ⟨w, hwP, (SimpleGraph.edist_eq_one_iff_adj.mp hed).symm⟩
        obtain ⟨w, hwP', hwr⟩ := hex_w
        have hw_notU : w ∉ Uset := fun hwU => by
          have hle1 : ((minDistList G r L : ℕ) : ℕ∞) ≤ 1 := by
            rw [minDistList_eq_edistSet hConn hrV hL_V hL_ne]
            exact (edistSet_le_of_mem ((hL_iff w).mpr (mem_clusterPathL_iff.mpr ⟨hwP', hwU⟩))).trans
              ((SimpleGraph.edist_le_one_iff_adj_or_eq).mpr (Or.inl hwr.symm))
          have : minDistList G r L ≤ 1 := by exact_mod_cast hle1
          omega
        rcases hp_decomp w hwP' hw_notU with hw_ps | ⟨a, b, hab, hd2, ha, hb, hwq, hwa, hwb⟩
        · exfalso
          have : ((pre ++ suf).any fun x => G.adjBool x r) = true :=
            List.any_eq_true.mpr ⟨w.1, hw_ps, (Graph.adjBool_eq_true_iff G _ _).mpr hwr⟩
          simp [this] at hcond
        · refine ⟨fseg (a, b), List.mem_map.mpr ⟨(a, b), List.mem_filter.mpr ⟨hab,
          decide_eq_true hd2⟩, rfl⟩, ?_⟩
          simp only [fseg, dite_eq_left (And.intro hab hd2)]
          refine List.mem_append_left _ (List.mem_filter.mpr ⟨hrR1, List.any_eq_true.mpr ⟨w.1, ?_,
            (Graph.adjBool_eq_true_iff G _ _).mpr hwr⟩⟩)
          exact ((htrue_seg a b hab hd2).choose_spec.2 w).mpr ⟨ha, hb, hwq, hwa, hwb⟩
      · obtain ⟨hrR2, hcond⟩ := List.mem_filter.mp hr2
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
        have hrV := hR2_V r hrR2
        have hr_spec := (hR2_iff ⟨r, hrV⟩).mp hrR2
        have hex_w : ∃ w ∈ P, G.induced.edist w ⟨r, hrV⟩ ≤ 2 := by
          have h2 : edistSet G.induced ⟨r, hrV⟩ P = 2 := (mem_clusterPathR_iff.mp hr_spec).2
          obtain ⟨w, hwP, hmin⟩ :=
            exists_minimalFor_of_wellFoundedLT (· ∈ P) (fun x => G.induced.edist ⟨r, hrV⟩ x)
              ⟨wU, hwP⟩
          have hed : G.induced.edist ⟨r, hrV⟩ w = 2 := by
            refine le_antisymm ?_ (h2 ▸ edistSet_le_of_mem hwP)
            rw [← h2, edistSet_eq_iInf]
            refine le_iInf fun s => le_iInf fun hs => ?_
            by_contra hlt
            push Not at hlt
            exact not_le_of_gt hlt (hmin hs hlt.le)
          exact ⟨w, hwP, SimpleGraph.edist_comm (u := w) (v := ⟨r, hrV⟩) ▸ hed.le⟩
        obtain ⟨w, hwP', hwr⟩ := hex_w
        have hw_notU : w ∉ Uset := fun hwU => by
          have hle2 : ((minDistList G r L : ℕ) : ℕ∞) ≤ 2 := by
            rw [minDistList_eq_edistSet hConn hrV hL_V hL_ne]
            exact (edistSet_le_of_mem ((hL_iff w).mpr (mem_clusterPathL_iff.mpr ⟨hwP', hwU⟩))).trans
              (SimpleGraph.edist_comm (u := w) (v := ⟨r, hrV⟩) ▸ hwr)
          have : minDistList G r L ≤ 2 := by exact_mod_cast hle2
          omega
        have hwr_nat : distNat G w.1 r ≤ 2 := by
          rw [distNat_eq_dist w.2 hrV (hConn w ⟨r, hrV⟩)]
          rw [← SimpleGraph.Reachable.coe_dist_eq_edist (hConn w ⟨r, hrV⟩)] at hwr
          exact_mod_cast hwr
        rcases hp_decomp w hwP' hw_notU with hw_ps | ⟨a, b, hab, hd2, ha, hb, hwq, hwa, hwb⟩
        · exfalso
          have : ((pre ++ suf).any fun x => decide (distNat G x r ≤ 2)) = true :=
            List.any_eq_true.mpr ⟨w.1, hw_ps, decide_eq_true hwr_nat⟩
          simp [this] at hcond
        · refine ⟨fseg (a, b), List.mem_map.mpr ⟨(a, b), List.mem_filter.mpr ⟨hab,
          decide_eq_true hd2⟩, rfl⟩, ?_⟩
          simp only [fseg, dite_eq_left (And.intro hab hd2)]
          refine List.mem_append_right _ (List.mem_filter.mpr ⟨hrR2, List.any_eq_true.mpr ⟨w.1,
            ?_,
            decide_eq_true hwr_nat⟩⟩)
          exact ((htrue_seg a b hab hd2).choose_spec.2 w).mpr ⟨ha, hb, hwq, hwa, hwb⟩

end Papers.arxiv_2008_07898
