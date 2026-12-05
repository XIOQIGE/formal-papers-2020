module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.PointLocationStep
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic `O(N)`-Build / `O(log N)`-Query Kirkpatrick Planar Point Location

Assembles Kirkpatrick's (1983) hierarchical triangulation coarsening (`buildKirkpatrickM`) and
worst-case `O(log N)` planar point location (`queryKirkpatrickM`) on any conforming planar
triangulation `P : PlanarTri` of a super-triangle `Ω = (verts[0], verts[1], verts[2])` with
compact active vertex list `P.active = List.range P.verts.size`.

Each coarsening round runs in `≤ 200 * N` ticks, removes an independent set `I` of interior
vertices of degree `≤ 8` satisfying `50 * |I| ≥ N - 3`, compacts `verts` to `N' = N - |I|`, and
records `≤ 8` child triangle indices per coarse triangle. Telescoping gives `≤ 12000 * N + 1`
total build ticks and `≤ 35 * Nat.log 2 N + 35` levels, yielding `≤ 350 * Nat.log 2 N + 360`
worst-case query ticks.

## Main definitions
* `KirkpatrickLevel`, `KirkpatrickDAG`: hierarchical triangle DAG (`≤ 8` children per node).
* `coarsenStepM`: one deterministic `O(N)` coarsening and vertex-compaction round.
* `buildKirkpatrickM`: deterministic `O(N)` Kirkpatrick hierarchy builder.
* `queryKirkpatrickM`: deterministic `O(log N)` worst-case point-location query.

## Main results
* `coarsenStepM_spec`: validity, compaction, `50 * (N - N') ≥ N - 3`, and `≤ 8` child covering.
* `buildKirkpatrickM_spec`: `≤ 12000 * N + 1` build ticks, `≤ 35 * Nat.log 2 N + 35` levels, and
  deterministic `≤ 350 * Nat.log 2 N + 360`-tick worst-case point location for every
  `q ∈ ClosedTri Ω`.
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 1: Vertex compaction validity and one `O(N)` coarsening round -/

/-- Remapping a valid `PlanarTri` by an injective vertex compaction map fixing `0, 1, 2` preserves
`PlanarTri.Valid` with `active = List.range newVerts.size`. -/
private theorem compactPlanarTri_valid {P : PlanarTri} (hP : P.Valid)
    {newVerts : Array Point2D} {newIdx : Array ℕ}
    (hsz_eq : newVerts.size = P.active.length)
    (h012 : newIdx[0]! = 0 ∧ newIdx[1]! = 1 ∧ newIdx[2]! = 2)
    (hmap_lt : ∀ v ∈ P.active, newIdx[v]! < newVerts.size)
    (hmap_pt : ∀ v ∈ P.active, newVerts[newIdx[v]!]! = P.verts[v]!)
    (hmap_inj : ∀ u ∈ P.active, ∀ v ∈ P.active, newIdx[u]! = newIdx[v]! → u = v) :
    let P' : PlanarTri := {
      verts := newVerts
      active := List.range newVerts.size
      tris := P.tris.map fun t ↦ (newIdx[t.1]!, newIdx[t.2.1]!, newIdx[t.2.2]!)
    }
    P'.Valid := by
  dsimp only
  have hge3 : 3 ≤ newVerts.size := by rw [hsz_eq]; exact hP.active_ge3
  have hsurj : ∀ u' < newVerts.size, ∃ v ∈ P.active, newIdx[v]! = u' := by
    have hnd_img : (P.active.map fun v ↦ newIdx[v]!).Nodup :=
      List.Nodup.map_on (fun a ha b hb h ↦ hmap_inj a ha b hb h) hP.2.2.1
    have hsub : (P.active.map fun v ↦ newIdx[v]!).toFinset ⊆
        (List.range newVerts.size).toFinset := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      exact List.mem_toFinset.mpr (List.mem_range.mpr (hmap_lt v hv))
    have hcard : (P.active.map fun v ↦ newIdx[v]!).toFinset.card =
        (List.range newVerts.size).toFinset.card := by
      rw [List.toFinset_card_of_nodup hnd_img, List.toFinset_card_of_nodup List.nodup_range,
        List.length_map, List.length_range, hsz_eq]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
    intro u' hu'
    have hm : u' ∈ (P.active.map fun v ↦ newIdx[v]!).toFinset := by
      rw [heq]; exact List.mem_toFinset.mpr (List.mem_range.mpr hu')
    exact List.mem_map.mp (List.mem_toFinset.mp hm)
  have hv0 : newVerts[0]! = P.verts[0]! := by
    have h := hmap_pt 0 hP.2.2.2.2.1.1; rwa [h012.1] at h
  have hv1 : newVerts[1]! = P.verts[1]! := by
    have h := hmap_pt 1 hP.2.2.2.2.1.2.1; rwa [h012.2.1] at h
  have hv2 : newVerts[2]! = P.verts[2]! := by
    have h := hmap_pt 2 hP.2.2.2.2.1.2.2; rwa [h012.2.2] at h
  have htri_pt : ∀ i < P.tris.size,
      let t := P.tris[i]!
      let t' := (P.tris.map fun t ↦ (newIdx[t.1]!, newIdx[t.2.1]!, newIdx[t.2.2]!))[i]!
      newVerts[t'.1]! = P.verts[t.1]! ∧ newVerts[t'.2.1]! = P.verts[t.2.1]! ∧
      newVerts[t'.2.2]! = P.verts[t.2.2]! := by
    intro i hi
    have htv := hP.2.2.2.2.2.2.2.2.2.1 i hi
    have hget : (P.tris.map fun t ↦ (newIdx[t.1]!, newIdx[t.2.1]!, newIdx[t.2.2]!))[i]! =
        (newIdx[P.tris[i]!.1]!, newIdx[P.tris[i]!.2.1]!, newIdx[P.tris[i]!.2.2]!) := by
      rw [getElem!_pos _ i (by simp [hi]), Array.getElem_map, getElem!_pos P.tris i hi]
    dsimp only; rw [hget]
    exact ⟨hmap_pt _ htv.1, hmap_pt _ htv.2.1, hmap_pt _ htv.2.2.1⟩
  refine ⟨hge3, by rw [hv0, hv1, hv2]; exact hP.2.1, List.nodup_range,
    fun v hv ↦ List.mem_range.mp hv,
    ⟨List.mem_range.mpr (by omega), List.mem_range.mpr (by omega), List.mem_range.mpr (by omega)⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u' hu' v' hv' heq
    obtain ⟨u, hu, rfl⟩ := hsurj u' (List.mem_range.mp hu')
    obtain ⟨v, hv, rfl⟩ := hsurj v' (List.mem_range.mp hv')
    rw [hmap_pt u hu, hmap_pt v hv] at heq
    rw [hP.2.2.2.2.2.1 u hu v hv heq]
  · intro v' hv' h0 h1 h2
    obtain ⟨v, hv, rfl⟩ := hsurj v' (List.mem_range.mp hv')
    rw [hv0, hv1, hv2, hmap_pt v hv]
    exact hP.2.2.2.2.2.2.1 v hv (fun h ↦ h0 (by rw [h, h012.1]))
      (fun h ↦ h1 (by rw [h, h012.2.1])) (fun h ↦ h2 (by rw [h, h012.2.2]))
  · intro v' hv'
    obtain ⟨v, hv, rfl⟩ := hsurj v' (List.mem_range.mp hv')
    obtain ⟨i, hi, hvi⟩ := hP.2.2.2.2.2.2.2.1 v hv
    refine ⟨i, by simp [hi], ?_⟩
    rw [getElem!_pos _ i (by simp [hi]), Array.getElem_map, ← getElem!_pos P.tris i hi]
    rcases hvi with h | h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (Or.inl (by rw [h]))
    · exact Or.inr (Or.inr (by rw [h]))
  · simp [List.length_range, hsz_eq, hP.2.2.2.2.2.2.2.2.1]
  · intro i hi
    simp only [Array.size_map] at hi
    have htv := hP.2.2.2.2.2.2.2.2.2.1 i hi
    have hget : (P.tris.map fun t ↦ (newIdx[t.1]!, newIdx[t.2.1]!, newIdx[t.2.2]!))[i]! =
        (newIdx[P.tris[i]!.1]!, newIdx[P.tris[i]!.2.1]!, newIdx[P.tris[i]!.2.2]!) := by
      rw [getElem!_pos _ i (by simp [hi]), Array.getElem_map, getElem!_pos P.tris i hi]
    dsimp only; rw [hget]
    refine ⟨List.mem_range.mpr (hmap_lt _ htv.1), List.mem_range.mpr (hmap_lt _ htv.2.1),
      List.mem_range.mpr (hmap_lt _ htv.2.2.1),
      fun h ↦ htv.2.2.2.1 (hmap_inj _ htv.1 _ htv.2.1 h),
      fun h ↦ htv.2.2.2.2.1 (hmap_inj _ htv.2.1 _ htv.2.2.1 h),
      fun h ↦ htv.2.2.2.2.2.1 (hmap_inj _ htv.2.2.1 _ htv.1 h), ?_⟩
    rw [hmap_pt _ htv.1, hmap_pt _ htv.2.1, hmap_pt _ htv.2.2.1]
    exact htv.2.2.2.2.2.2
  · intro i j hi hj hne
    simp only [Array.size_map] at hi hj
    obtain ⟨hi1, hi2, hi3⟩ := htri_pt i hi
    obtain ⟨hj1, hj2, hj3⟩ := htri_pt j hj
    rw [hi1, hi2, hi3, hj1, hj2, hj3]
    exact hP.2.2.2.2.2.2.2.2.2.2.1 i j hi hj hne
  · intro q hq
    rw [hv0, hv1, hv2] at hq
    obtain ⟨i, hi, hqi⟩ := hP.2.2.2.2.2.2.2.2.2.2.2.1 q hq
    obtain ⟨hi1, hi2, hi3⟩ := htri_pt i hi
    exact ⟨i, by simp [hi], by rw [hi1, hi2, hi3]; exact hqi⟩
  · intro u' v'
    let f : ℕ × ℕ → ℕ × ℕ := fun p ↦ (newIdx[p.1]!, newIdx[p.2]!)
    have hde_map : trisDirectedEdges (P.tris.map fun t ↦
          (newIdx[t.1]!, newIdx[t.2.1]!, newIdx[t.2.2]!)).toList =
        (trisDirectedEdges P.tris.toList).map f := by
      rw [Array.toList_map]
      clear hsurj htri_pt
      induction P.tris.toList with
      | nil => rfl
      | cons t ts ih =>
        simp only [trisDirectedEdges_eq, List.map_cons, List.flatMap_cons, List.map_append,
          List.map_nil, f] at ih ⊢
        rw [ih]
    have hall_act : ∀ p ∈ trisDirectedEdges P.tris.toList, p.1 ∈ P.active ∧ p.2 ∈ P.active := by
      intro p hp
      obtain ⟨t, ht, hpt⟩ := List.mem_flatMap.mp hp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      have hi' : i < P.tris.size := by simpa using hi
      have htv := hP.2.2.2.2.2.2.2.2.2.1 i hi'
      rw [getElem!_pos P.tris i hi'] at htv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
      rcases hpt with rfl | rfl | rfl
      · exact ⟨htv.1, htv.2.1⟩
      · exact ⟨htv.2.1, htv.2.2.1⟩
      · exact ⟨htv.2.2.1, htv.1⟩
    rw [hde_map]
    by_cases hlt : u' < newVerts.size ∧ v' < newVerts.size
    · obtain ⟨u, hu, rfl⟩ := hsurj u' hlt.1
      obtain ⟨v, hv, rfl⟩ := hsurj v' hlt.2
      have hcnt_eq : ∀ (a b : ℕ), a ∈ P.active → b ∈ P.active →
          ((trisDirectedEdges P.tris.toList).map f).count (newIdx[a]!, newIdx[b]!) =
          (trisDirectedEdges P.tris.toList).count (a, b) := by
        intro a b ha hb
        have hgo : ∀ (L : List (ℕ × ℕ)), (∀ p ∈ L, p.1 ∈ P.active ∧ p.2 ∈ P.active) →
            (L.map f).count (newIdx[a]!, newIdx[b]!) = L.count (a, b) := by
          intro L; induction L with
          | nil => intro _; rfl
          | cons p ps ih =>
            rcases p with ⟨p1, p2⟩
            intro hact_L
            have hp := hact_L (p1, p2) (List.mem_cons_self ..)
            simp only [List.map_cons, List.count_cons, ih fun q hq ↦
              hact_L q (List.mem_cons_of_mem _ hq), beq_iff_eq, Prod.mk.injEq, f]
            have hiff : (newIdx[p1]! = newIdx[a]! ∧ newIdx[p2]! = newIdx[b]!) ↔
                (p1 = a ∧ p2 = b) :=
              ⟨fun ⟨h1, h2⟩ ↦ ⟨hmap_inj _ hp.1 _ ha h1, hmap_inj _ hp.2 _ hb h2⟩,
               fun ⟨h1, h2⟩ ↦ ⟨by rw [h1], by rw [h2]⟩⟩
            by_cases h : p1 = a ∧ p2 = b
            · simp only [h.1, h.2, and_self, ↓reduceIte]
            · have h' : ¬ (newIdx[p1]! = newIdx[a]! ∧ newIdx[p2]! = newIdx[b]!) := mt hiff.mp h
              simp only [h, h', ↓reduceIte]
        exact hgo _ hall_act
      have hre012 : ringDirectedEdges [0, 1, 2] = [(0, 1), (1, 2), (2, 0)] := by decide
      have hre_eq : ∀ (a b : ℕ), a ∈ P.active → b ∈ P.active →
          (ringDirectedEdges [0, 1, 2]).count (newIdx[a]!, newIdx[b]!) =
          (ringDirectedEdges [0, 1, 2]).count (a, b) := by
        intro a b ha hb
        have h0 : 0 = newIdx[a]! ↔ 0 = a :=
          ⟨fun h ↦ (hmap_inj a ha 0 hP.2.2.2.2.1.1 (h.symm.trans h012.1.symm)).symm,
           fun h ↦ by rw [← h, h012.1]⟩
        have h1 : 1 = newIdx[a]! ↔ 1 = a :=
          ⟨fun h ↦ (hmap_inj a ha 1 hP.2.2.2.2.1.2.1 (h.symm.trans h012.2.1.symm)).symm,
           fun h ↦ by rw [← h, h012.2.1]⟩
        have h2 : 2 = newIdx[a]! ↔ 2 = a :=
          ⟨fun h ↦ (hmap_inj a ha 2 hP.2.2.2.2.1.2.2 (h.symm.trans h012.2.2.symm)).symm,
           fun h ↦ by rw [← h, h012.2.2]⟩
        have k0 : 0 = newIdx[b]! ↔ 0 = b :=
          ⟨fun h ↦ (hmap_inj b hb 0 hP.2.2.2.2.1.1 (h.symm.trans h012.1.symm)).symm,
           fun h ↦ by rw [← h, h012.1]⟩
        have k1 : 1 = newIdx[b]! ↔ 1 = b :=
          ⟨fun h ↦ (hmap_inj b hb 1 hP.2.2.2.2.1.2.1 (h.symm.trans h012.2.1.symm)).symm,
           fun h ↦ by rw [← h, h012.2.1]⟩
        have k2 : 2 = newIdx[b]! ↔ 2 = b :=
          ⟨fun h ↦ (hmap_inj b hb 2 hP.2.2.2.2.1.2.2 (h.symm.trans h012.2.2.symm)).symm,
           fun h ↦ by rw [← h, h012.2.2]⟩
        rw [hre012]
        simp only [List.count_cons, List.count_nil, beq_iff_eq, Prod.mk.injEq, h0, h1, h2, k0, k1,
          k2]
      rw [hcnt_eq u v hu hv, hcnt_eq v u hv hu, hre_eq u v hu hv, hre_eq v u hv hu]
      exact hP.2.2.2.2.2.2.2.2.2.2.2.2 u v
    · have hzero_t : ∀ a b, ¬ (a < newVerts.size ∧ b < newVerts.size) →
          ((trisDirectedEdges P.tris.toList).map f).count (a, b) = 0 := by
        intro a b hnot
        refine List.count_eq_zero.mpr fun hm ↦ ?_
        obtain ⟨p, hp, hpf⟩ := List.mem_map.mp hm
        have hpa := hall_act p hp
        have ha : newIdx[p.1]! = a := congrArg Prod.fst hpf
        have hb : newIdx[p.2]! = b := congrArg Prod.snd hpf
        exact hnot ⟨ha ▸ hmap_lt _ hpa.1, hb ▸ hmap_lt _ hpa.2⟩
      have hre012 : ringDirectedEdges [0, 1, 2] = [(0, 1), (1, 2), (2, 0)] := by decide
      have hzero_r : ∀ a b, ¬ (a < newVerts.size ∧ b < newVerts.size) →
          (ringDirectedEdges [0, 1, 2]).count (a, b) = 0 := by
        intro a b hnot
        refine List.count_eq_zero.mpr fun hm ↦ ?_
        rw [hre012] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hnot ⟨by omega, by omega⟩
      rw [hzero_t u' v' hlt, hzero_t v' u' (fun h ↦ hlt ⟨h.2, h.1⟩),
        hzero_r u' v' hlt, hzero_r v' u' (fun h ↦ hlt ⟨h.2, h.1⟩)]

/-- Collect surviving triangles (those avoiding `I`) in `tris.size` ticks, pairing each with
its singleton child list `[id]`. -/
def collectSurvTrisM (tris : Array (ℕ × ℕ × ℕ)) (inI : Array Bool) :
    TimeM ℕ (Array (ℕ × ℕ × ℕ) × Array (List ℕ)) :=
  let rec loop : ℕ → Array (ℕ × ℕ × ℕ) → Array (List ℕ) →
      TimeM ℕ (Array (ℕ × ℕ × ℕ) × Array (List ℕ))
    | 0, ts, ch => pure (ts, ch)
    | k + 1, ts, ch => do
      TimeM.tick 1
      let id := tris.size - 1 - k
      let t := tris[id]!
      if !inI[t.1]! && !inI[t.2.1]! && !inI[t.2.2]! then
        loop k (ts.push t) (ch.push [id])
      else
        loop k ts ch
  loop tris.size #[] #[]

/-- Append a list of replacement triangles `rep` all sharing child list `childIds`. -/
def appendRepTrisM (rep : List (ℕ × ℕ × ℕ)) (childIds : List ℕ)
    (ts : Array (ℕ × ℕ × ℕ)) (ch : Array (List ℕ)) :
    TimeM ℕ (Array (ℕ × ℕ × ℕ) × Array (List ℕ)) :=
  match rep with
  | [] => pure (ts, ch)
  | t :: rest => do
    TimeM.tick 1
    appendRepTrisM rest childIds (ts.push t) (ch.push childIds)

/-- Reconstruct and re-triangulate the star of every removed vertex `w ∈ I`. -/
noncomputable def processIndepSetM (P : PlanarTri) (inc : Array (List ℕ)) (I : List ℕ)
    (ts : Array (ℕ × ℕ × ℕ)) (ch : Array (List ℕ)) :
    TimeM ℕ (Array (ℕ × ℕ × ℕ) × Array (List ℕ)) :=
  match I with
  | [] => pure (ts, ch)
  | w :: rest => do
    let ring ← reconstructRingM P.tris w inc[w]!
    let rep ← triangulateStarM P.verts P.verts[w]! ring
    let (ts1, ch1) ← appendRepTrisM rep inc[w]! ts ch
    processIndepSetM P inc rest ts1 ch1

/-- Remap all triangle vertex indices through `newIdx` in `tris.size` ticks. -/
def remapTrisM (tris : Array (ℕ × ℕ × ℕ)) (newIdx : Array ℕ) : TimeM ℕ (Array (ℕ × ℕ × ℕ)) :=
  let rec loop : ℕ → Array (ℕ × ℕ × ℕ) → TimeM ℕ (Array (ℕ × ℕ × ℕ))
    | 0, acc => pure acc
    | k + 1, acc => do
      TimeM.tick 1
      let id := tris.size - 1 - k
      let t := tris[id]!
      loop k (acc.push (newIdx[t.1]!, newIdx[t.2.1]!, newIdx[t.2.2]!))
  loop tris.size #[]

/-- Perform one deterministic `O(N)` Kirkpatrick coarsening round on `P`, returning the compacted
coarser triangulation `P'` and the child-triangle index array `children` (`≤ 8` children per
triangle in `P'`). -/
noncomputable def coarsenStepM (P : PlanarTri) : TimeM ℕ (PlanarTri × Array (List ℕ)) := do
  let inc ← buildIncidenceM P.verts.size P.tris
  let (I, inI) ← selectIndepSetM P.verts.size P.tris inc
  let (newVerts, newIdx) ← buildCompactMapM P.verts inI
  let (survTs, survCh) ← collectSurvTrisM P.tris inI
  let (uncompTs, ch) ← processIndepSetM P inc I survTs survCh
  let compTs ← remapTrisM uncompTs newIdx
  let P' : PlanarTri := {
    verts := newVerts
    active := List.range newVerts.size
    tris := compTs
  }
  pure (P', ch)

private abbrev ChildCoverOk (P : PlanarTri) (ts : Array (ℕ × ℕ × ℕ)) (ch : Array (List ℕ)) : Prop :=
  ∀ j < ts.size, ch[j]!.length ≤ 8 ∧ (∀ id ∈ ch[j]!, id < P.tris.size) ∧
    ∀ q : Point2D,
      q ∈ ClosedTri P.verts[ts[j]!.1]! P.verts[ts[j]!.2.1]! P.verts[ts[j]!.2.2]! →
      ∃ id ∈ ch[j]!,
        q ∈ ClosedTri P.verts[P.tris[id]!.1]! P.verts[P.tris[id]!.2.1]!
          P.verts[P.tris[id]!.2.2]!

private theorem collectSurvTrisM_spec (P : PlanarTri) (inI : Array Bool)
    (I : List ℕ) (hini : ∀ v < inI.size, inI[v]! = true ↔ v ∈ I)
    (ht_lt : ∀ id < P.tris.size, P.tris[id]!.1 < inI.size ∧ P.tris[id]!.2.1 < inI.size ∧
      P.tris[id]!.2.2 < inI.size) :
    let res := (collectSurvTrisM P.tris inI).ret
    let survIds := (List.range P.tris.size).filter fun id ↦
      I.all fun w ↦ !triHasVertBool w P.tris[id]!
    (collectSurvTrisM P.tris inI).time = P.tris.size ∧
    res.1.toList = survIds.map (fun id ↦ P.tris[id]!) ∧
    res.2.size = res.1.size ∧
    ChildCoverOk P res.1 res.2 := by
  have hcond_iff : ∀ id < P.tris.size,
      (!inI[P.tris[id]!.1]! && !inI[P.tris[id]!.2.1]! && !inI[P.tris[id]!.2.2]!) =
      (I.all fun w ↦ !triHasVertBool w P.tris[id]!) := by
    intro id hid
    have hlt := ht_lt id hid
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      List.all_eq_true, triHasVertBool_eq_true, triHasVert_iff, hini _ hlt.1, hini _ hlt.2.1,
      hini _ hlt.2.2]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩ w hw (rfl | rfl | rfl) <;> [exact h1 hw; exact h2 hw; exact h3 hw]
    · intro hall; exact ⟨⟨fun h ↦ hall _ h (Or.inl rfl), fun h ↦ hall _ h (Or.inr (Or.inl rfl))⟩,
        fun h ↦ hall _ h (Or.inr (Or.inr rfl))⟩
  have hloop : ∀ (k : ℕ) (hk : k ≤ P.tris.size) (ts : Array (ℕ × ℕ × ℕ)) (ch : Array (List ℕ)),
      ts.toList = ((List.range (P.tris.size - k)).filter fun id ↦
        I.all fun w ↦ !triHasVertBool w P.tris[id]!).map (fun id ↦ P.tris[id]!) →
      ch.size = ts.size →
      (∀ j < ts.size, ch[j]!.length ≤ 8 ∧ (∀ id ∈ ch[j]!, id < P.tris.size) ∧
        ∀ q : Point2D,
          q ∈ ClosedTri P.verts[ts[j]!.1]! P.verts[ts[j]!.2.1]! P.verts[ts[j]!.2.2]! →
          ∃ id ∈ ch[j]!,
            q ∈ ClosedTri P.verts[P.tris[id]!.1]! P.verts[P.tris[id]!.2.1]!
              P.verts[P.tris[id]!.2.2]!) →
      let res := (collectSurvTrisM.loop P.tris inI k ts ch).ret
      let full := (List.range P.tris.size).filter fun id ↦
        I.all fun w ↦ !triHasVertBool w P.tris[id]!
      (collectSurvTrisM.loop P.tris inI k ts ch).time = k ∧
      res.1.toList = full.map (fun id ↦ P.tris[id]!) ∧
      res.2.size = res.1.size ∧
      ∀ j < res.1.size, res.2[j]!.length ≤ 8 ∧ (∀ id ∈ res.2[j]!, id < P.tris.size) ∧
        ∀ q : Point2D,
          q ∈ ClosedTri P.verts[res.1[j]!.1]! P.verts[res.1[j]!.2.1]! P.verts[res.1[j]!.2.2]! →
          ∃ id ∈ res.2[j]!,
            q ∈ ClosedTri P.verts[P.tris[id]!.1]! P.verts[P.tris[id]!.2.1]!
              P.verts[P.tris[id]!.2.2]! := by
    intro k; induction k with
    | zero =>
      intro _ ts ch htl hsz hinv
      simp only [collectSurvTrisM.loop, TimeM.time_pure, TimeM.ret_pure, Nat.sub_zero] at htl hinv ⊢
      exact ⟨trivial, htl, hsz, hinv⟩
    | succ k ih =>
      intro hk ts ch htl hsz hinv
      set id := P.tris.size - 1 - k
      have hid : id < P.tris.size := by omega
      have hrng : List.range (P.tris.size - k) = List.range (P.tris.size - (k + 1)) ++ [id] := by
        rw [show P.tris.size - k = (P.tris.size - (k + 1)) + 1 by omega, List.range_succ,
          show P.tris.size - (k + 1) = id by omega]
      simp only [collectSurvTrisM.loop, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
      cases hc : (!inI[P.tris[id]!.1]! && !inI[P.tris[id]!.2.1]! && !inI[P.tris[id]!.2.2]!) with
      | true =>
        simp only [↓reduceIte]
        have hflt : (List.range (P.tris.size - k)).filter (fun j ↦
              I.all fun w ↦ !triHasVertBool w P.tris[j]!) =
            ((List.range (P.tris.size - (k + 1))).filter fun j ↦
              I.all fun w ↦ !triHasVertBool w P.tris[j]!) ++ [id] := by
          rw [hrng, List.filter_append]; simp [← hcond_iff id hid, hc]
        have hrec := ih (by omega) (ts.push P.tris[id]!) (ch.push [id])
          (by rw [hflt, List.map_append, List.map_singleton, Array.toList_push, htl])
          (by simp [hsz])
          (fun j hj ↦ by
            rw [Array.size_push] at hj
            by_cases hlt : j < ts.size
            · rw [getElem!_pos _ j (by rw [Array.size_push]; omega),
                getElem!_pos _ j (by rw [Array.size_push]; omega),
                Array.getElem_push_lt (by omega), Array.getElem_push_lt hlt,
                ← getElem!_pos ch j (by omega), ← getElem!_pos ts j hlt]
              exact hinv j hlt
            · have hjeq : j = ts.size := by omega
              subst hjeq
              have hch_last : (ch.push [id])[ts.size]! = [id] := by
                rw [hsz.symm, getElem!_pos _ ch.size (by simp), Array.getElem_push_eq]
              have hts_last : (ts.push P.tris[id]!)[ts.size]! = P.tris[id]! := by
                rw [getElem!_pos _ ts.size (by simp), Array.getElem_push_eq]
              rw [hch_last, hts_last]
              refine ⟨by simp, fun x hx ↦ by simp at hx; omega, fun q hq ↦
                ⟨id, List.mem_singleton.mpr rfl, hq⟩⟩)
        have ht_rec := hrec.1
        dsimp only [id] at ht_rec
        exact ⟨by omega, hrec.2⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hflt : (List.range (P.tris.size - k)).filter (fun j ↦
              I.all fun w ↦ !triHasVertBool w P.tris[j]!) =
            (List.range (P.tris.size - (k + 1))).filter fun j ↦
              I.all fun w ↦ !triHasVertBool w P.tris[j]! := by
          rw [hrng, List.filter_append]; simp [← hcond_iff id hid, hc]
        have hrec := ih (by omega) ts ch (by rw [hflt]; exact htl) hsz hinv
        exact ⟨by omega, hrec.2⟩
  exact hloop P.tris.size le_rfl #[] #[] (by simp) rfl (fun _ h ↦ by simp at h)

private theorem appendRepTrisM_spec (P : PlanarTri) (rep : List (ℕ × ℕ × ℕ)) (childIds : List ℕ)
    (ts : Array (ℕ × ℕ × ℕ)) (ch : Array (List ℕ)) (hsz : ch.size = ts.size)
    (hch_len : childIds.length ≤ 8) (hch_lt : ∀ id ∈ childIds, id < P.tris.size)
    (hcov_old : ChildCoverOk P ts ch)
    (hcov_new : ∀ t ∈ rep, ∀ q : Point2D,
      q ∈ ClosedTri P.verts[t.1]! P.verts[t.2.1]! P.verts[t.2.2]! →
      ∃ id ∈ childIds,
        q ∈ ClosedTri P.verts[P.tris[id]!.1]! P.verts[P.tris[id]!.2.1]!
          P.verts[P.tris[id]!.2.2]!) :
    let res := (appendRepTrisM rep childIds ts ch).ret
    (appendRepTrisM rep childIds ts ch).time = rep.length ∧
    res.1.toList = ts.toList ++ rep ∧
    res.2.size = res.1.size ∧
    ChildCoverOk P res.1 res.2 := by
  induction rep generalizing ts ch with
  | nil =>
    exact ⟨by simp [appendRepTrisM], by simp [appendRepTrisM], hsz, hcov_old⟩
  | cons t rest ih =>
    simp only [appendRepTrisM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, List.length_cons]
    have hrec := ih (ts.push t) (ch.push childIds) (by simp [hsz])
      (fun j hj ↦ by
        rw [Array.size_push] at hj
        by_cases hlt : j < ts.size
        · rw [getElem!_pos _ j (by rw [Array.size_push]; omega),
            getElem!_pos _ j (by rw [Array.size_push]; omega),
            Array.getElem_push_lt (by omega), Array.getElem_push_lt hlt,
            ← getElem!_pos ch j (by omega), ← getElem!_pos ts j hlt]
          exact hcov_old j hlt
        · have hjeq : j = ts.size := by omega
          subst hjeq
          have hch_last : (ch.push childIds)[ts.size]! = childIds := by
            rw [hsz.symm, getElem!_pos _ ch.size (by simp), Array.getElem_push_eq]
          have hts_last : (ts.push t)[ts.size]! = t := by
            rw [getElem!_pos _ ts.size (by simp), Array.getElem_push_eq]
          rw [hch_last, hts_last]
          exact ⟨hch_len, hch_lt, hcov_new t (List.mem_cons_self ..)⟩)
      (fun t' ht' ↦ hcov_new t' (List.mem_cons_of_mem _ ht'))
    refine ⟨by omega, ?_, hrec.2.2.1, hrec.2.2.2⟩
    rw [hrec.2.1, Array.toList_push, List.append_assoc, List.singleton_append]

private theorem processIndepSetM_spec {P : PlanarTri} (hP : P.Valid)
    {inc : Array (List ℕ)}
    (hinc_nd : ∀ v < P.verts.size, inc[v]!.Nodup)
    (hinc_iff : ∀ v < P.verts.size, ∀ id,
      id ∈ inc[v]! ↔ id < P.tris.size ∧ triHasVert v P.tris[id]!)
    (W : List ℕ)
    (hW : ∀ w ∈ W, w ∈ P.active ∧ w ≠ 0 ∧ w ≠ 1 ∧ w ≠ 2 ∧ inc[w]!.length ≤ 8)
    (ts : Array (ℕ × ℕ × ℕ)) (ch : Array (List ℕ)) (hsz : ch.size = ts.size)
    (hcov : ChildCoverOk P ts ch) :
    let rings : ℕ → List ℕ := fun w ↦ (reconstructRingM P.tris w inc[w]!).ret
    let res := (processIndepSetM P inc W ts ch).ret
    (processIndepSetM P inc W ts ch).time ≤ 152 * W.length ∧
    res.1.toList =
      ts.toList ++ W.flatMap (fun w ↦ (triangulateStarM P.verts P.verts[w]! (rings w)).ret) ∧
    res.2.size = res.1.size ∧
    ChildCoverOk P res.1 res.2 := by
  induction W generalizing ts ch with
  | nil =>
    exact ⟨by simp [processIndepSetM], by simp [processIndepSetM], hsz, hcov⟩
  | cons w rest ih =>
    obtain ⟨hw_act, hw0, hw1, hw2, hw_deg⟩ := hW w (List.mem_cons_self ..)
    have hw_lt : w < P.verts.size := hP.2.2.2.1 w hw_act
    have hr := reconstructRingM_spec hP hw_act hw0 hw1 hw2 (hinc_nd w hw_lt) (hinc_iff w hw_lt)
    set ring := (reconstructRingM P.tris w inc[w]!).ret
    have hts := triangulateStarM_spec P.verts P.verts[w]! ring hr.2.2.2.1
      (fun u hu ↦ hP.2.2.2.1 u (hr.2.2.2.2.1 u hu).1) hr.2.2.2.2.2.1
    set rep := (triangulateStarM P.verts P.verts[w]! ring).ret
    have hcov_rep : ∀ t ∈ rep, ∀ q : Point2D,
        q ∈ ClosedTri P.verts[t.1]! P.verts[t.2.1]! P.verts[t.2.2]! →
        ∃ id ∈ inc[w]!,
          q ∈ ClosedTri P.verts[P.tris[id]!.1]! P.verts[P.tris[id]!.2.1]!
            P.verts[P.tris[id]!.2.2]! := by
      intro t ht q hqt
      have hst : q ∈ StarUnion P.verts[w]! (ring.map fun u ↦ P.verts[u]!) :=
        (hts.2.2.2.2.1 q).mp ⟨t, ht, hqt⟩
      obtain ⟨⟨k, hk⟩, hqk⟩ := hst
      simp only [List.length_map] at hk
      have hr3 : 3 ≤ ring.length := hr.2.2.1
      have hmem_re : (ring[k], ring[(k + 1) % ring.length]'(Nat.mod_lt _ (by omega))) ∈
          ringDirectedEdges ring := by
        simp only [ringDirectedEdges_eq, List.mem_map, List.mem_range]
        exact ⟨k, hk, by
          rw [getElem!_pos ring k hk,
            getElem!_pos ring ((k + 1) % ring.length) (Nat.mod_lt _ (by omega))]⟩
      have hmem_f := hr.2.2.2.2.2.2.mem_iff.mpr hmem_re
      obtain ⟨id, hid_f, hid_eq⟩ := List.mem_map.mp hmem_f
      simp only [List.mem_filter, List.mem_range, triHasVertBool_eq_true] at hid_f
      have hid_inc : id ∈ inc[w]! := (hinc_iff w hw_lt id).mpr hid_f
      refine ⟨id, hid_inc, ?_⟩
      rw [← (rotTriTo_geom P.verts w P.tris[id]!).2.1, rotTriTo_fst hid_f.2,
        congrArg Prod.fst hid_eq, congrArg Prod.snd hid_eq]
      simpa only [List.getElem_map, List.length_map] using hqk
    have happ := appendRepTrisM_spec P rep inc[w]! ts ch hsz hw_deg
      (fun id hid ↦ ((hinc_iff w hw_lt id).mp hid).1) hcov hcov_rep
    set res1 := (appendRepTrisM rep inc[w]! ts ch).ret
    have hrec := ih (fun x hx ↦ hW x (List.mem_cons_of_mem _ hx))
      res1.1 res1.2 happ.2.2.1 happ.2.2.2
    simp only [processIndepSetM, TimeM.time_bind, TimeM.ret_bind, List.length_cons,
      List.flatMap_cons]
    have ht1 : (reconstructRingM P.tris w inc[w]!).time ≤ 72 := by nlinarith [hr.1, hw_deg]
    have ht2 : (triangulateStarM P.verts P.verts[w]! ring).time ≤ 72 := by
      have : ring.length ≤ 8 := by omega
      nlinarith [hts.1, this]
    have ht3 : (appendRepTrisM rep inc[w]! ts ch).time ≤ 8 := by
      have : rep.length = ring.length - 2 := hts.2.1
      omega
    have ht_rec := hrec.1
    dsimp only [ring, rep, res1] at ht1 ht2 ht3 ht_rec
    refine ⟨by omega, ?_, hrec.2.2.1, hrec.2.2.2⟩
    rw [hrec.2.1, happ.2.1, List.append_assoc]

private theorem remapTrisM_spec (tris : Array (ℕ × ℕ × ℕ)) (newIdx : Array ℕ) :
    (remapTrisM tris newIdx).time = tris.size ∧
    (remapTrisM tris newIdx).ret =
      tris.map fun t ↦ (newIdx[t.1]!, newIdx[t.2.1]!, newIdx[t.2.2]!) := by
  have hloop : ∀ (k : ℕ) (hk : k ≤ tris.size) (acc : Array (ℕ × ℕ × ℕ)),
      acc.toList = ((List.range (tris.size - k)).map fun id ↦
        (newIdx[tris[id]!.1]!, newIdx[tris[id]!.2.1]!, newIdx[tris[id]!.2.2]!)) →
      (remapTrisM.loop tris newIdx k acc).time = k ∧
      (remapTrisM.loop tris newIdx k acc).ret.toList =
        ((List.range tris.size).map fun id ↦
          (newIdx[tris[id]!.1]!, newIdx[tris[id]!.2.1]!, newIdx[tris[id]!.2.2]!)) := by
    intro k; induction k with
    | zero =>
      intro _ acc hacc
      simp only [remapTrisM.loop, TimeM.time_pure, TimeM.ret_pure, Nat.sub_zero] at hacc ⊢
      exact ⟨trivial, hacc⟩
    | succ k ih =>
      intro hk acc hacc
      set id := tris.size - 1 - k
      have hrng : List.range (tris.size - k) = List.range (tris.size - (k + 1)) ++ [id] := by
        rw [show tris.size - k = (tris.size - (k + 1)) + 1 by omega, List.range_succ,
          show tris.size - (k + 1) = id by omega]
      simp only [remapTrisM.loop, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
      have hrec := ih (by omega)
        (acc.push (newIdx[tris[id]!.1]!, newIdx[tris[id]!.2.1]!, newIdx[tris[id]!.2.2]!))
        (by rw [hrng, List.map_append, List.map_singleton, Array.toList_push, hacc])
      have ht_rec := hrec.1
      dsimp only [id] at ht_rec
      exact ⟨by omega, hrec.2⟩
  have hres := hloop tris.size le_rfl #[] (by simp)
  refine ⟨hres.1, Array.toList_inj.mp ?_⟩
  simp only [remapTrisM]
  rw [hres.2, Array.toList_map]
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.length_map, List.length_range] at hi1
  simp only [List.getElem_map, List.getElem_range]
  rw [getElem!_pos tris i hi1]; rfl

/-- Full specification of one deterministic `O(N)` Kirkpatrick coarsening round `coarsenStepM`. -/
theorem coarsenStepM_spec {P : PlanarTri} (hP : P.Valid)
    (hact : P.active = List.range P.verts.size) :
    let res := (coarsenStepM P).ret
    let P' := res.1
    let ch := res.2
    (coarsenStepM P).time ≤ 200 * P.verts.size ∧
    P'.Valid ∧
    P'.active = List.range P'.verts.size ∧
    P'.verts[0]! = P.verts[0]! ∧ P'.verts[1]! = P.verts[1]! ∧ P'.verts[2]! = P.verts[2]! ∧
    P'.verts.size ≤ P.verts.size ∧
    P.verts.size - 3 ≤ 50 * (P.verts.size - P'.verts.size) ∧
    ch.size = P'.tris.size ∧
    ∀ j < P'.tris.size,
      ch[j]!.length ≤ 8 ∧
      (∀ id ∈ ch[j]!, id < P.tris.size) ∧
      ∀ q : Point2D,
        q ∈ ClosedTri P'.verts[P'.tris[j]!.1]! P'.verts[P'.tris[j]!.2.1]!
          P'.verts[P'.tris[j]!.2.2]! →
        ∃ id ∈ ch[j]!,
          q ∈ ClosedTri P.verts[P.tris[id]!.1]! P.verts[P.tris[id]!.2.1]!
            P.verts[P.tris[id]!.2.2]! := by
  set N := P.verts.size
  have hN3 : 3 ≤ N := hP.1
  have heuler : P.tris.size = 2 * N - 5 := by
    have := hP.2.2.2.2.2.2.2.2.1; rw [hact, List.length_range] at this; exact this
  have hinc := buildIncidenceM_spec (N := N) (tris := P.tris) (fun id hid ↦ by
    have htv := hP.2.2.2.2.2.2.2.2.2.1 id hid
    exact ⟨hP.2.2.2.1 _ htv.1, hP.2.2.2.1 _ htv.2.1, hP.2.2.2.1 _ htv.2.2.1,
      htv.2.2.2.1, htv.2.2.2.2.1, htv.2.2.2.2.2.1⟩)
  set inc := (buildIncidenceM N P.tris).ret
  have hsel := selectIndepSetM_spec hP hact (fun v hv ↦ (hinc.2.2 v hv).1)
    (fun v hv ↦ (hinc.2.2 v hv).2.1)
  set I := (selectIndepSetM N P.tris inc).ret.1
  set inI := (selectIndepSetM N P.tris inc).ret.2
  have h012_false : inI[0]! = false ∧ inI[1]! = false ∧ inI[2]! = false := by
    refine ⟨?_, ?_, ?_⟩
    · refine Bool.eq_false_iff.mpr fun ht ↦
        (hsel.2.2.2.2.1 0 ((hsel.2.2.2.1 0 (by omega)).mp ht)).2.1 rfl
    · refine Bool.eq_false_iff.mpr fun ht ↦
        (hsel.2.2.2.2.1 1 ((hsel.2.2.2.1 1 (by omega)).mp ht)).2.2.1 rfl
    · refine Bool.eq_false_iff.mpr fun ht ↦
        (hsel.2.2.2.2.1 2 ((hsel.2.2.2.1 2 (by omega)).mp ht)).2.2.2.1 rfl
  have hcmp := buildCompactMapM_spec P.verts inI ⟨hN3, h012_false⟩
  set newVerts := (buildCompactMapM P.verts inI).ret.1
  set newIdx := (buildCompactMapM P.verts inI).ret.2
  have hinI_sz : inI.size = N := hsel.2.2.1
  have hsurv := collectSurvTrisM_spec P inI I (fun v hv ↦ hsel.2.2.2.1 v (by omega))
    (fun id hid ↦ by
      have htv := hP.2.2.2.2.2.2.2.2.2.1 id hid
      exact ⟨by have := hP.2.2.2.1 _ htv.1; omega, by have := hP.2.2.2.1 _ htv.2.1; omega,
        by have := hP.2.2.2.1 _ htv.2.2.1; omega⟩)
  set survTs := (collectSurvTrisM P.tris inI).ret.1
  set survCh := (collectSurvTrisM P.tris inI).ret.2
  have hproc := processIndepSetM_spec hP (fun v hv ↦ (hinc.2.2 v hv).1)
    (fun v hv ↦ (hinc.2.2 v hv).2.1) I hsel.2.2.2.2.1 survTs survCh hsurv.2.2.1 hsurv.2.2.2
  set uncompTs := (processIndepSetM P inc I survTs survCh).ret.1
  set ch := (processIndepSetM P inc I survTs survCh).ret.2
  have hrem := remapTrisM_spec uncompTs newIdx
  -- Uncompacted triangulation satisfies `PlanarTri.Valid` by `coarsen_preserves_valid`:
  set rings : ℕ → List ℕ := fun w ↦ (reconstructRingM P.tris w inc[w]!).ret
  have hrings : ∀ w ∈ I,
      (rings w).Nodup ∧ 3 ≤ (rings w).length ∧
      (∀ u ∈ rings w, u ∈ P.active ∧ u ≠ w) ∧
      StarRing P.verts[w]! ((rings w).map fun u ↦ P.verts[u]!) ∧
      (((List.range P.tris.size).filter fun id ↦ triHasVertBool w P.tris[id]!).map fun id ↦
        ((rotTriTo w P.tris[id]!).2.1, (rotTriTo w P.tris[id]!).2.2)).Perm
        (ringDirectedEdges (rings w)) := by
    intro w hw
    obtain ⟨hw_act, hw0, hw1, hw2, _⟩ := hsel.2.2.2.2.1 w hw
    have hw_lt : w < N := hP.2.2.2.1 w hw_act
    have hr := reconstructRingM_spec hP hw_act hw0 hw1 hw2
      (hinc.2.2 w hw_lt).1 (hinc.2.2 w hw_lt).2.1
    exact ⟨hr.2.2.2.1, hr.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2⟩
  set P_uncomp : PlanarTri := {
    verts := P.verts
    active := P.active.filter fun v ↦ !I.contains v
    tris := uncompTs
  }
  have hPuncomp_v : P_uncomp.Valid :=
    coarsen_preserves_valid hP hsel.2.1
      (fun w hw ↦ ⟨(hsel.2.2.2.2.1 w hw).1, (hsel.2.2.2.2.1 w hw).2.1,
        (hsel.2.2.2.2.1 w hw).2.2.1, (hsel.2.2.2.2.1 w hw).2.2.2.1⟩)
      hsel.2.2.2.2.2.1 rings hrings
      (by rw [hproc.2.1, hsurv.2.1])
  -- Show `P_uncomp.active = (List.range N).filter fun v ↦ !inI[v]!`:
  have hact_eq : P_uncomp.active = (List.range N).filter fun v ↦ !inI[v]! := by
    simp only [P_uncomp, hact]
    apply List.filter_congr
    intro v hv
    have hvN := List.mem_range.mp hv
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_eq_mem,
      decide_eq_true_eq]
    exact not_congr (hsel.2.2.2.1 v hvN).symm
  have hsz_uncomp : newVerts.size = P_uncomp.active.length := by
    rw [hcmp.2.1, hact_eq]
  have hN'_add : newVerts.size + I.length = N := by
    have hnd_ui : (P_uncomp.active ++ I).Nodup := by
      rw [List.nodup_append]
      refine ⟨hP.2.2.1.filter _, hsel.2.1, fun v hv1 _ hv2 heq ↦ ?_⟩
      subst heq
      simp only [P_uncomp, List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        List.contains_eq_mem, decide_eq_true_eq] at hv1
      exact hv1.2 hv2
    have hpm : (P_uncomp.active ++ I).Perm P.active := by
      refine (List.perm_ext_iff_of_nodup hnd_ui hP.2.2.1).mpr fun x ↦ ?_
      simp only [P_uncomp, List.mem_append, List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff,
        ne_eq, List.contains_eq_mem, decide_eq_true_eq]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ (hsel.2.2.2.2.1 x h2).1), fun hx ↦ by
        by_cases hxI : x ∈ I
        · exact Or.inr hxI
        · exact Or.inl ⟨hx, hxI⟩⟩
    have hlen_p := hpm.length_eq
    rw [List.length_append, hact, List.length_range] at hlen_p
    omega
  have hP'_v : ({
      verts := newVerts
      active := List.range newVerts.size
      tris := (remapTrisM uncompTs newIdx).ret
    } : PlanarTri).Valid := by
    rw [hrem.2]
    exact compactPlanarTri_valid hPuncomp_v hsz_uncomp
      ⟨hcmp.2.2.2.1, hcmp.2.2.2.2.1, hcmp.2.2.2.2.2.1⟩
      (fun v hv ↦ by
        rw [hact_eq, List.mem_filter, List.mem_range, Bool.not_eq_true'] at hv
        exact (hcmp.2.2.2.2.2.2.2.1 v hv.1 hv.2).1)
      (fun v hv ↦ by
        rw [hact_eq, List.mem_filter, List.mem_range, Bool.not_eq_true'] at hv
        exact (hcmp.2.2.2.2.2.2.2.1 v hv.1 hv.2).2)
      (fun u hu v hv heq ↦ by
        rw [hact_eq, List.mem_filter, List.mem_range, Bool.not_eq_true'] at hu hv
        exact hcmp.2.2.2.2.2.2.2.2 u hu.1 v hv.1 hu.2 hv.2 heq)
  have huncomp_sz : uncompTs.size ≤ 2 * N := by
    have := hPuncomp_v.2.2.2.2.2.2.2.2.1
    change uncompTs.size = 2 * P_uncomp.active.length - 5 at this
    omega
  have hsel_lb := hsel.2.2.2.2.2.2
  have ht_inc := hinc.1
  have ht_sel := hsel.1
  have ht_cmp := hcmp.1
  have ht_surv := hsurv.1
  have ht_proc := hproc.1
  have ht_rem := hrem.1
  have hN'_add' := hN'_add
  dsimp only [newVerts, I, inI, inc, N] at hN'_add' hsel_lb
  dsimp only [N] at hN'_add ht_inc ht_sel ht_cmp ht_surv ht_proc ht_rem heuler huncomp_sz
  simp only [coarsenStepM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure]
  refine ⟨?_, hP'_v, trivial, ?_, ?_, ?_, by omega, by omega, by rw [hrem.2, Array.size_map,
    hproc.2.2.1], ?_⟩
  · have hI_le : I.length ≤ P.verts.size := by omega
    change (buildIncidenceM P.verts.size P.tris).time +
      ((selectIndepSetM P.verts.size P.tris inc).time +
        ((buildCompactMapM P.verts inI).time +
          ((collectSurvTrisM P.tris inI).time +
            ((processIndepSetM P inc I survTs survCh).time +
              ((remapTrisM uncompTs newIdx).time + 0))))) ≤ 200 * P.verts.size
    omega
  · have h0 := hcmp.2.2.2.2.2.2.2.1 0 (by omega) h012_false.1
    rw [hcmp.2.2.2.1] at h0; exact h0.2
  · have h1 := hcmp.2.2.2.2.2.2.2.1 1 (by omega) h012_false.2.1
    rw [hcmp.2.2.2.2.1] at h1; exact h1.2
  · have h2 := hcmp.2.2.2.2.2.2.2.1 2 (by omega) h012_false.2.2
    rw [hcmp.2.2.2.2.2.1] at h2; exact h2.2
  · intro j hj
    rw [hrem.2, Array.size_map] at hj
    have hcov_j := hproc.2.2.2 j hj
    refine ⟨hcov_j.1, hcov_j.2.1, fun q hq ↦ ?_⟩
    have htv := hPuncomp_v.2.2.2.2.2.2.2.2.2.1 j hj
    have hget : (remapTrisM uncompTs newIdx).ret[j]! =
        (newIdx[uncompTs[j]!.1]!, newIdx[uncompTs[j]!.2.1]!, newIdx[uncompTs[j]!.2.2]!) := by
      rw [hrem.2, getElem!_pos _ j (by simp [hj]), Array.getElem_map, getElem!_pos uncompTs j hj]
    rw [hget] at hq
    have hpt1 : newVerts[newIdx[uncompTs[j]!.1]!]! = P.verts[uncompTs[j]!.1]! := by
      have h1 : uncompTs[j]!.1 ∈ (List.range N).filter fun v ↦ !inI[v]! := by
        rw [← hact_eq]; exact htv.1
      rw [List.mem_filter, List.mem_range, Bool.not_eq_true'] at h1
      exact (hcmp.2.2.2.2.2.2.2.1 _ h1.1 h1.2).2
    have hpt2 : newVerts[newIdx[uncompTs[j]!.2.1]!]! = P.verts[uncompTs[j]!.2.1]! := by
      have h2 : uncompTs[j]!.2.1 ∈ (List.range N).filter fun v ↦ !inI[v]! := by
        rw [← hact_eq]; exact htv.2.1
      rw [List.mem_filter, List.mem_range, Bool.not_eq_true'] at h2
      exact (hcmp.2.2.2.2.2.2.2.1 _ h2.1 h2.2).2
    have hpt3 : newVerts[newIdx[uncompTs[j]!.2.2]!]! = P.verts[uncompTs[j]!.2.2]! := by
      have h3 : uncompTs[j]!.2.2 ∈ (List.range N).filter fun v ↦ !inI[v]! := by
        rw [← hact_eq]; exact htv.2.2.1
      rw [List.mem_filter, List.mem_range, Bool.not_eq_true'] at h3
      exact (hcmp.2.2.2.2.2.2.2.1 _ h3.1 h3.2).2
    rw [hpt1, hpt2, hpt3] at hq
    exact hcov_j.2.2 q hq

/-! ### Section 2: Kirkpatrick hierarchy (`buildKirkpatrickM`) and `O(log N)` query -/

/-- One coarsened level of a Kirkpatrick point-location DAG. -/
structure KirkpatrickLevel where
  /-- Compacted vertex coordinates at this coarse level. -/
  verts : Array Point2D
  /-- Triangles at this coarse level. -/
  tris : Array (ℕ × ℕ × ℕ)
  /-- For each triangle `j < tris.size`, its `≤ 8` overlapping child triangle indices in the next
  finer level. -/
  children : Array (List ℕ)

/-- Hierarchical Kirkpatrick planar point-location DAG over a base triangulation `base`. -/
structure KirkpatrickDAG where
  /-- Finest (input) conforming triangulation `P`. -/
  base : PlanarTri
  /-- Coarse levels ordered from coarsest (top, 1 triangle `Ω`) down to level 1. -/
  levels : List KirkpatrickLevel

/-- Structural recursion building Kirkpatrick levels coarsest-first. -/
noncomputable def buildKirkpatrickAuxM :
    ℕ → PlanarTri → List KirkpatrickLevel → TimeM ℕ (List KirkpatrickLevel)
  | 0, _, acc => pure acc
  | fuel + 1, P, acc => do
    TimeM.tick 1
    if P.verts.size ≤ 3 then
      pure acc
    else
      let (P', ch) ← coarsenStepM P
      let lvl : KirkpatrickLevel := { verts := P'.verts, tris := P'.tris, children := ch }
      buildKirkpatrickAuxM fuel P' (lvl :: acc)

/-- Build a Kirkpatrick point-location DAG on a conforming triangulation `P` in deterministic
`O(P.verts.size)` time. -/
noncomputable def buildKirkpatrickM (P : PlanarTri) : TimeM ℕ KirkpatrickDAG := do
  let levels ← buildKirkpatrickAuxM P.verts.size P []
  pure { base := P, levels }

/-- Scan a child index list `cids` on target triangulation `(verts, tris)` for the first triangle
containing `q`. -/
noncomputable def findChildTriM (verts : Array Point2D) (tris : Array (ℕ × ℕ × ℕ))
    (q : Point2D) : List ℕ → TimeM ℕ ℕ
  | [] => pure 0
  | cid :: rest => do
    TimeM.tick 1
    let t := tris[cid]!
    if triContainsBool verts[t.1]! verts[t.2.1]! verts[t.2.2]! q then
      pure cid
    else
      findChildTriM verts tris q rest

/-- Descend through `levels` from triangle index `cur` down to `base`. -/
noncomputable def descendLevelsM (base : PlanarTri) :
    List KirkpatrickLevel → ℕ → Point2D → TimeM ℕ ℕ
  | [], cur, _ => pure cur
  | [lvl], cur, q => do
    TimeM.tick 1
    findChildTriM base.verts base.tris q lvl.children[cur]!
  | lvl :: nextLvl :: rest, cur, q => do
    TimeM.tick 1
    let nxt ← findChildTriM nextLvl.verts nextLvl.tris q lvl.children[cur]!
    descendLevelsM base (nextLvl :: rest) nxt q

/-- Locate a query point `q ∈ ClosedTri Ω` in deterministic `O(log N)` worst-case time, returning
an index `i < dag.base.tris.size` with `q ∈ ClosedTri dag.base.tris[i]!`. -/
noncomputable def queryKirkpatrickM (dag : KirkpatrickDAG) (q : Point2D) : TimeM ℕ ℕ :=
  descendLevelsM dag.base dag.levels 0 q

/-- Level-chain invariant connecting a coarsest-first list of `KirkpatrickLevel`s down to `base`. -/
private def LevelChainValid (base : PlanarTri) : List KirkpatrickLevel → Prop
  | [] => True
  | [lvl] =>
      lvl.children.size = lvl.tris.size ∧
      ∀ j < lvl.tris.size,
        lvl.children[j]!.length ≤ 8 ∧
        (∀ id ∈ lvl.children[j]!, id < base.tris.size) ∧
        ∀ q : Point2D,
          q ∈ ClosedTri lvl.verts[lvl.tris[j]!.1]! lvl.verts[lvl.tris[j]!.2.1]!
            lvl.verts[lvl.tris[j]!.2.2]! →
          ∃ id ∈ lvl.children[j]!,
            q ∈ ClosedTri base.verts[base.tris[id]!.1]! base.verts[base.tris[id]!.2.1]!
              base.verts[base.tris[id]!.2.2]!
  | lvl :: nextLvl :: rest =>
      (lvl.children.size = lvl.tris.size ∧
        ∀ j < lvl.tris.size,
          lvl.children[j]!.length ≤ 8 ∧
          (∀ id ∈ lvl.children[j]!, id < nextLvl.tris.size) ∧
          ∀ q : Point2D,
            q ∈ ClosedTri lvl.verts[lvl.tris[j]!.1]! lvl.verts[lvl.tris[j]!.2.1]!
              lvl.verts[lvl.tris[j]!.2.2]! →
            ∃ id ∈ lvl.children[j]!,
              q ∈ ClosedTri nextLvl.verts[nextLvl.tris[id]!.1]!
                nextLvl.verts[nextLvl.tris[id]!.2.1]! nextLvl.verts[nextLvl.tris[id]!.2.2]!) ∧
      LevelChainValid base (nextLvl :: rest)

private theorem findChildTriM_spec (verts : Array Point2D) (tris : Array (ℕ × ℕ × ℕ))
    (q : Point2D) (cids : List ℕ)
    (hex : ∃ id ∈ cids, q ∈ ClosedTri verts[tris[id]!.1]! verts[tris[id]!.2.1]!
      verts[tris[id]!.2.2]!) :
    (findChildTriM verts tris q cids).time ≤ cids.length ∧
    (findChildTriM verts tris q cids).ret ∈ cids ∧
    q ∈ ClosedTri verts[tris[(findChildTriM verts tris q cids).ret]!.1]!
      verts[tris[(findChildTriM verts tris q cids).ret]!.2.1]!
      verts[tris[(findChildTriM verts tris q cids).ret]!.2.2]! := by
  induction cids with
  | nil => rcases hex with ⟨_, hm, _⟩; simp at hm
  | cons cid rest ih =>
    simp only [findChildTriM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, List.length_cons]
    by_cases hhit : triContainsBool verts[tris[cid]!.1]! verts[tris[cid]!.2.1]!
        verts[tris[cid]!.2.2]! q = true
    · simp only [hhit, ↓reduceIte, TimeM.time_pure, TimeM.ret_pure]
      exact ⟨by omega, List.mem_cons_self .., (triContainsBool_eq_true ..).mp hhit⟩
    · have hf : triContainsBool verts[tris[cid]!.1]! verts[tris[cid]!.2.1]!
          verts[tris[cid]!.2.2]! q = false := Bool.eq_false_iff.mpr hhit
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hex' : ∃ id ∈ rest, q ∈ ClosedTri verts[tris[id]!.1]! verts[tris[id]!.2.1]!
          verts[tris[id]!.2.2]! := by
        obtain ⟨id, hid, hq⟩ := hex
        rcases List.mem_cons.mp hid with rfl | hr
        · exact (hhit ((triContainsBool_eq_true ..).mpr hq)).elim
        · exact ⟨id, hr, hq⟩
      have hrec := ih hex'
      exact ⟨by omega, List.mem_cons_of_mem _ hrec.2.1, hrec.2.2⟩

private theorem descendLevelsM_spec (base : PlanarTri) (lvls : List KirkpatrickLevel)
    (cur : ℕ) (q : Point2D)
    (hcur : match lvls with
      | [] => cur < base.tris.size ∧
          q ∈ ClosedTri base.verts[base.tris[cur]!.1]! base.verts[base.tris[cur]!.2.1]!
            base.verts[base.tris[cur]!.2.2]!
      | lvl :: _ => cur < lvl.tris.size ∧
          q ∈ ClosedTri lvl.verts[lvl.tris[cur]!.1]! lvl.verts[lvl.tris[cur]!.2.1]!
            lvl.verts[lvl.tris[cur]!.2.2]!)
    (hvalid : LevelChainValid base lvls) :
    (descendLevelsM base lvls cur q).time ≤ 9 * lvls.length ∧
    (descendLevelsM base lvls cur q).ret < base.tris.size ∧
    q ∈ ClosedTri base.verts[base.tris[(descendLevelsM base lvls cur q).ret]!.1]!
      base.verts[base.tris[(descendLevelsM base lvls cur q).ret]!.2.1]!
      base.verts[base.tris[(descendLevelsM base lvls cur q).ret]!.2.2]! := by
  induction lvls generalizing cur with
  | nil =>
    simp only [descendLevelsM, TimeM.time_pure, TimeM.ret_pure, List.length_nil]
    exact ⟨by omega, hcur.1, hcur.2⟩
  | cons lvl rest ih =>
    cases rest with
    | nil =>
      obtain ⟨_, hcov⟩ := hvalid
      obtain ⟨hcur_lt, hq_cur⟩ := hcur
      obtain ⟨hlen8, hlt_base, hmem_base⟩ := hcov cur hcur_lt
      have hf := findChildTriM_spec base.verts base.tris q lvl.children[cur]! (hmem_base q hq_cur)
      simp only [descendLevelsM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick,
        List.length_singleton]
      exact ⟨by omega, hlt_base _ hf.2.1, hf.2.2⟩
    | cons nextLvl tl =>
      obtain ⟨⟨_, hcov⟩, hrest⟩ := hvalid
      obtain ⟨hcur_lt, hq_cur⟩ := hcur
      obtain ⟨hlen8, hlt_next, hmem_next⟩ := hcov cur hcur_lt
      have hf := findChildTriM_spec nextLvl.verts nextLvl.tris q lvl.children[cur]!
        (hmem_next q hq_cur)
      have hrec := ih (findChildTriM nextLvl.verts nextLvl.tris q lvl.children[cur]!).ret
        ⟨hlt_next _ hf.2.1, hf.2.2⟩ hrest
      simp only [descendLevelsM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick,
        List.length_cons] at hrec ⊢
      exact ⟨by omega, hrec.2.1, hrec.2.2⟩

private theorem depth_le_log_of_pow_bound {d N : ℕ} (hN : 3 ≤ N)
    (hpow : 1 ≤ d → 50 ^ (d - 1) ≤ 49 ^ (d - 1) * (N - 3)) :
    d ≤ 35 * Nat.log 2 N + 35 := by
  by_cases hd0 : d = 0
  · omega
  · have hd1 : 1 ≤ d := by omega
    have hp := hpow hd1
    have hstep : 2 * 49 ^ 35 ≤ 50 ^ 35 := by decide
    set q := (d - 1) / 35
    have hq_le : 35 * q ≤ d - 1 := Nat.mul_div_le (d - 1) 35
    have h2q : 2 ^ q * 49 ^ (35 * q) ≤ 50 ^ (35 * q) := by
      rw [pow_mul, pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left hstep q
    have hrem : 49 ^ (d - 1 - 35 * q) ≤ 50 ^ (d - 1 - 35 * q) :=
      Nat.pow_le_pow_left (by omega) _
    have hprod : 2 ^ q * 49 ^ (d - 1) ≤ 50 ^ (d - 1) := by
      have h1 : 2 ^ q * 49 ^ (35 * q) * 49 ^ (d - 1 - 35 * q) ≤
          50 ^ (35 * q) * 50 ^ (d - 1 - 35 * q) := Nat.mul_le_mul h2q hrem
      rw [mul_assoc, ← pow_add, ← pow_add, Nat.add_sub_of_le hq_le] at h1
      exact h1
    have h49_pos : 0 < 49 ^ (d - 1) := by positivity
    have h2q_le : 2 ^ q ≤ N - 3 := by
      have h1 : 2 ^ q * 49 ^ (d - 1) ≤ (N - 3) * 49 ^ (d - 1) := by
        calc 2 ^ q * 49 ^ (d - 1) ≤ 50 ^ (d - 1) := hprod
          _ ≤ 49 ^ (d - 1) * (N - 3) := hp
          _ = (N - 3) * 49 ^ (d - 1) := Nat.mul_comm ..
      exact Nat.le_of_mul_le_mul_right h1 h49_pos
    have hq_log : q ≤ Nat.log 2 N :=
      Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hd_mod : d - 1 ≤ 35 * q + 34 := by omega
    omega

/-- **Main Kirkpatrick Planar Point-Location Theorem**:
Given any conforming planar triangulation `P : PlanarTri` of `Ω = (verts[0], verts[1], verts[2])`
with `P.Valid` and `P.active = List.range P.verts.size`, `buildKirkpatrickM P` builds a
`KirkpatrickDAG` in deterministic `≤ 12000 * P.verts.size + 1` ticks with
`≤ 35 * Nat.log 2 P.verts.size + 35` levels such that for every `q ∈ ClosedTri Ω`,
`queryKirkpatrickM dag q` runs in deterministic `≤ 350 * Nat.log 2 P.verts.size + 360` worst-case
ticks and returns a base triangle index `i < P.tris.size` containing `q`. -/
theorem buildKirkpatrickM_spec {P : PlanarTri} (hP : P.Valid)
    (hact : P.active = List.range P.verts.size) :
    let dag := (buildKirkpatrickM P).ret
    (buildKirkpatrickM P).time ≤ 12000 * P.verts.size + 1 ∧
    dag.base = P ∧
    dag.levels.length ≤ 35 * Nat.log 2 P.verts.size + 35 ∧
    ∀ q ∈ ClosedTri P.verts[0]! P.verts[1]! P.verts[2]!,
      (queryKirkpatrickM dag q).time ≤ 350 * Nat.log 2 P.verts.size + 360 ∧
      (queryKirkpatrickM dag q).ret < P.tris.size ∧
      q ∈ ClosedTri P.verts[P.tris[(queryKirkpatrickM dag q).ret]!.1]!
        P.verts[P.tris[(queryKirkpatrickM dag q).ret]!.2.1]!
        P.verts[P.tris[(queryKirkpatrickM dag q).ret]!.2.2]! := by
  -- Induction on `fuel` tracking the chain from `P_cur` down through `acc` to `P`:
  have haux : ∀ (fuel : ℕ) (P_cur : PlanarTri) (acc : List KirkpatrickLevel),
      P_cur.Valid → P_cur.active = List.range P_cur.verts.size →
      P_cur.verts.size ≤ fuel →
      P_cur.verts[0]! = P.verts[0]! → P_cur.verts[1]! = P.verts[1]! →
      P_cur.verts[2]! = P.verts[2]! →
      LevelChainValid P acc →
      (match acc with
       | [] => P_cur = P
       | top :: _ => top.verts = P_cur.verts ∧ top.tris = P_cur.tris) →
      let lvls := (buildKirkpatrickAuxM fuel P_cur acc).ret
      (buildKirkpatrickAuxM fuel P_cur acc).time ≤ 12000 * (P_cur.verts.size - 3) + 1 ∧
      acc.length ≤ lvls.length ∧
      (1 ≤ lvls.length - acc.length →
        50 ^ (lvls.length - acc.length - 1) ≤
        49 ^ (lvls.length - acc.length - 1) * (P_cur.verts.size - 3)) ∧
      LevelChainValid P lvls ∧
      (match lvls with
       | [] => P.tris.size = 1 ∧ ∀ q ∈ ClosedTri P.verts[0]! P.verts[1]! P.verts[2]!,
           q ∈ ClosedTri P.verts[P.tris[0]!.1]! P.verts[P.tris[0]!.2.1]! P.verts[P.tris[0]!.2.2]!
       | top :: _ => top.tris.size = 1 ∧ ∀ q ∈ ClosedTri P.verts[0]! P.verts[1]! P.verts[2]!,
           q ∈ ClosedTri top.verts[top.tris[0]!.1]! top.verts[top.tris[0]!.2.1]!
             top.verts[top.tris[0]!.2.2]!) := by
    intro fuel; induction fuel with
    | zero =>
      intro P_cur _ hPc _ hle; have := hPc.1; omega
    | succ fuel ih =>
      intro P_cur acc hPc hact_c hle hv0 hv1 hv2 hchain htop
      have hNc3 : 3 ≤ P_cur.verts.size := hPc.1
      simp only [buildKirkpatrickAuxM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
      by_cases hbase : P_cur.verts.size ≤ 3
      · simp only [hbase, ↓reduceIte, TimeM.time_pure, TimeM.ret_pure]
        have hN3 : P_cur.verts.size = 3 := by omega
        have hts1 : P_cur.tris.size = 1 := by
          have := hPc.2.2.2.2.2.2.2.2.1; rw [hact_c, List.length_range, hN3] at this; exact this
        have hcov0 : ∀ q ∈ ClosedTri P.verts[0]! P.verts[1]! P.verts[2]!,
            q ∈ ClosedTri P_cur.verts[P_cur.tris[0]!.1]! P_cur.verts[P_cur.tris[0]!.2.1]!
              P_cur.verts[P_cur.tris[0]!.2.2]! := by
          intro q hq
          rw [← hv0, ← hv1, ← hv2] at hq
          obtain ⟨i, hi, hqi⟩ := hPc.2.2.2.2.2.2.2.2.2.2.2.1 q hq
          have hi0 : i = 0 := by omega
          subst hi0; exact hqi
        refine ⟨by omega, le_rfl, fun h ↦ by omega, hchain, ?_⟩
        cases acc with
        | nil =>
          dsimp only at htop ⊢; subst htop; exact ⟨hts1, hcov0⟩
        | cons top rest =>
          dsimp only at htop ⊢
          obtain ⟨htv, htt⟩ := htop
          rw [htv, htt]; exact ⟨hts1, hcov0⟩
      · simp only [hbase, ↓reduceIte, TimeM.time_bind, TimeM.ret_bind]
        have hcs := coarsenStepM_spec hPc hact_c
        set P' := (coarsenStepM P_cur).ret.1
        set ch := (coarsenStepM P_cur).ret.2
        set lvl : KirkpatrickLevel := { verts := P'.verts, tris := P'.tris, children := ch }
        have hN'_ge3 : 3 ≤ P'.verts.size := hcs.2.1.1
        have h50 : P_cur.verts.size - 3 ≤ 50 * (P_cur.verts.size - P'.verts.size) :=
          hcs.2.2.2.2.2.2.2.1
        have hN'_le : P'.verts.size ≤ P_cur.verts.size := hcs.2.2.2.2.2.2.1
        have hdrop_pos : 1 ≤ P_cur.verts.size - P'.verts.size := by omega
        have hN'_lt : P'.verts.size < P_cur.verts.size := by omega
        have hchain' : LevelChainValid P (lvl :: acc) := by
          cases acc with
          | nil =>
            dsimp only at htop; subst htop
            exact ⟨hcs.2.2.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.2.2⟩
          | cons top rest =>
            obtain ⟨htv, htt⟩ := htop
            refine ⟨⟨hcs.2.2.2.2.2.2.2.2.1, ?_⟩, hchain⟩
            intro j hj
            rw [htv, htt]
            exact hcs.2.2.2.2.2.2.2.2.2 j hj
        have hrec := ih P' (lvl :: acc) hcs.2.1 hcs.2.2.1 (by omega)
          (hcs.2.2.2.1.trans hv0) (hcs.2.2.2.2.1.trans hv1) (hcs.2.2.2.2.2.1.trans hv2)
          hchain' ⟨rfl, rfl⟩
        simp only [List.length_cons] at hrec
        have hstep_time : 1 + (coarsenStepM P_cur).time ≤
            12000 * (P_cur.verts.size - P'.verts.size) := by
          have h1 := hcs.1
          have h3 : P_cur.verts.size ≤ 53 * (P_cur.verts.size - P'.verts.size) := by omega
          omega
        have hrec_t : (buildKirkpatrickAuxM fuel P' (lvl :: acc)).time ≤
            12000 * (P'.verts.size - 3) + 1 := hrec.1
        have hrec_l : acc.length + 1 ≤ (buildKirkpatrickAuxM fuel P' (lvl :: acc)).ret.length :=
          hrec.2.1
        have hrec_t' : (buildKirkpatrickAuxM fuel (coarsenStepM P_cur).ret.1
            ({ verts := (coarsenStepM P_cur).ret.1.verts,
               tris := (coarsenStepM P_cur).ret.1.tris,
               children := (coarsenStepM P_cur).ret.2 } :: acc)).time ≤
            12000 * (P'.verts.size - 3) + 1 := hrec_t
        have hrec_l' : acc.length + 1 ≤
            (buildKirkpatrickAuxM fuel (coarsenStepM P_cur).ret.1
              ({ verts := (coarsenStepM P_cur).ret.1.verts,
                 tris := (coarsenStepM P_cur).ret.1.tris,
                 children := (coarsenStepM P_cur).ret.2 } :: acc)).ret.length := hrec_l
        refine ⟨by omega, by omega, fun h1 ↦ ?_, hrec.2.2.2.1, hrec.2.2.2.2⟩
        set lvls := (buildKirkpatrickAuxM fuel P' (lvl :: acc)).ret
        by_cases h0 : lvls.length = acc.length + 1
        · have heq0 : lvls.length - acc.length - 1 = 0 := by omega
          rw [heq0, pow_zero, pow_zero, one_mul]; omega
        · have hge1 : 1 ≤ lvls.length - (acc.length + 1) := by omega
          have hp' := hrec.2.2.1 hge1
          have hidx : lvls.length - acc.length - 1 = (lvls.length - (acc.length + 1) - 1) + 1 := by
            omega
          have hshrink : 50 * (P'.verts.size - 3) ≤ 49 * (P_cur.verts.size - 3) := by omega
          rw [hidx, pow_succ, pow_succ]
          calc 50 ^ (lvls.length - (acc.length + 1) - 1) * 50
              ≤ 49 ^ (lvls.length - (acc.length + 1) - 1) * (P'.verts.size - 3) * 50 :=
                Nat.mul_le_mul_right 50 hp'
            _ = 49 ^ (lvls.length - (acc.length + 1) - 1) * (50 * (P'.verts.size - 3)) := by ring
            _ ≤ 49 ^ (lvls.length - (acc.length + 1) - 1) * (49 * (P_cur.verts.size - 3)) :=
                Nat.mul_le_mul_left _ hshrink
            _ = 49 ^ (lvls.length - (acc.length + 1) - 1) * 49 * (P_cur.verts.size - 3) := by ring
  have hres := haux P.verts.size P [] hP hact le_rfl rfl rfl rfl trivial rfl
  simp only [buildKirkpatrickM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure,
    List.length_nil, Nat.sub_zero] at hres ⊢
  set lvls := (buildKirkpatrickAuxM P.verts.size P []).ret
  have hdepth : lvls.length ≤ 35 * Nat.log 2 P.verts.size + 35 :=
    depth_le_log_of_pow_bound hP.1 hres.2.2.1
  refine ⟨by omega, trivial, hdepth, fun q hq ↦ ?_⟩
  have htop_of : ∀ (L : List KirkpatrickLevel),
      (match L with
        | [] => P.tris.size = 1 ∧
            ∀ r ∈ ClosedTri P.verts[0]! P.verts[1]! P.verts[2]!,
              r ∈ ClosedTri P.verts[P.tris[0]!.1]! P.verts[P.tris[0]!.2.1]! P.verts[P.tris[0]!.2.2]!
        | top :: _ => top.tris.size = 1 ∧
            ∀ r ∈ ClosedTri P.verts[0]! P.verts[1]! P.verts[2]!,
              r ∈ ClosedTri top.verts[top.tris[0]!.1]! top.verts[top.tris[0]!.2.1]!
                top.verts[top.tris[0]!.2.2]!) →
      match L with
      | [] => 0 < P.tris.size ∧
          q ∈ ClosedTri P.verts[P.tris[0]!.1]! P.verts[P.tris[0]!.2.1]! P.verts[P.tris[0]!.2.2]!
      | lvl :: _ => 0 < lvl.tris.size ∧
          q ∈ ClosedTri lvl.verts[lvl.tris[0]!.1]! lvl.verts[lvl.tris[0]!.2.1]!
            lvl.verts[lvl.tris[0]!.2.2]! := by
    intro L hL; cases L with
    | nil => exact ⟨by omega, hL.2 q hq⟩
    | cons top _ => exact ⟨by omega, hL.2 q hq⟩
  have hd := descendLevelsM_spec P lvls 0 q (htop_of lvls hres.2.2.2.2) hres.2.2.2.1
  exact ⟨by simp only [queryKirkpatrickM]; omega, hd.2.1, hd.2.2⟩

end

end Papers.arxiv_2007_08123
