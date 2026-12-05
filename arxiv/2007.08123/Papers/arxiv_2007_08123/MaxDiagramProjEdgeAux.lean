module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.MaxDiagramProjCells
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Directed-Ring, Sum-Reindexing & Geometric Bisector Edge Helpers

Helper lemmas supporting the three-band directed half-edge balance theorem
`allCellPolys_edge_balance` in `MaxDiagramProjEdge.lean`:
- duplicate-free counts and 4-band classification of `ringDirectedEdges (ps ++ suf)`,
- range-sum reindexing across two disjoint injective index maps,
- geometric bisector edge membership `bisector_mem_ringDirectedEdges`,
- exact edge counts of `projBotChain` and `projHypChain`, and unit-step jump telescoping.

## Main results
* `ringDirectedEdges_nodup`, `ringDirectedEdges_count_eq_ite`, `ringDirectedEdges_mem_iff`
* `list_count_flatMap_eq_sum`, `list_sum_range_ite_unique`, `list_sum_range_eq_sum_two_inj`
* `ringDirectedEdges_append_bands`
* `bisector_mem_ringDirectedEdges`
* `projBotChain_zip_count`, `projHypChain_zip_count`, `unitStep_jump_sum`
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-- `ringDirectedEdges L` has no duplicate directed edges whenever `L.Nodup`. -/
theorem ringDirectedEdges_nodup {L : List ℕ} (hnd : L.Nodup) :
    (ringDirectedEdges L).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ heq
  apply Fin.ext; dsimp only
  have h1 : r₁ < L.length := by simpa [ringDirectedEdges_eq] using hr₁
  have h2 : r₂ < L.length := by simpa [ringDirectedEdges_eq] using hr₂
  simp only [ringDirectedEdges_eq, List.getElem_map, List.getElem_range] at heq
  have hfst : L[r₁]! = L[r₂]! := congrArg Prod.fst heq
  rw [getElem!_pos L r₁ h1, getElem!_pos L r₂ h2] at hfst
  exact (List.Nodup.getElem_inj_iff hnd).mp hfst

/-- For a nodup vertex ring `L`, the multiplicity of `e` in `ringDirectedEdges L` is `0` or `1`. -/
theorem ringDirectedEdges_count_eq_ite {L : List ℕ} (hnd : L.Nodup) (e : ℕ × ℕ) :
    (ringDirectedEdges L).count e = if e ∈ ringDirectedEdges L then 1 else 0 := by
  by_cases h : e ∈ ringDirectedEdges L
  · simp only [h, ↓reduceIte]; exact List.count_eq_one_of_mem (ringDirectedEdges_nodup hnd) h
  · simp only [h, ↓reduceIte]; exact List.count_eq_zero_of_not_mem h

/-- Membership characterization for `ringDirectedEdges L`. -/
theorem ringDirectedEdges_mem_iff (L : List ℕ) (e : ℕ × ℕ) :
    e ∈ ringDirectedEdges L ↔
      ∃ r, r < L.length ∧ L[r]! = e.1 ∧ L[(r + 1) % L.length]! = e.2 := by
  simp only [ringDirectedEdges_eq, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨r, hr, heq⟩
    exact ⟨r, hr, congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  · rintro ⟨r, hr, h1, h2⟩
    exact ⟨r, hr, Prod.ext h1 h2⟩

/-- Counting an element in a `flatMap` equals the sum of counts over the outer list. -/
theorem list_count_flatMap_eq_sum {α β : Type*} [BEq α]
    (L : List β) (f : β → List α) (x : α) :
    (L.flatMap f).count x = (L.map fun b ↦ (f b).count x).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih => simp [List.flatMap_cons, List.count_append, ih]

private theorem list_sum_map_range (k : ℕ) (f : ℕ → ℕ) :
    ((List.range k).map f).sum = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

/-- Sum of an indicator over `List.range k` when at most one index satisfies `P`. -/
theorem list_sum_range_ite_unique (k : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (huniq : ∀ i₁ < k, ∀ i₂ < k, P i₁ → P i₂ → i₁ = i₂) :
    ((List.range k).map fun i ↦ if P i then (1 : ℕ) else 0).sum =
      if ∃ i < k, P i then 1 else 0 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rw [ih (fun i₁ h1 i₂ h2 p1 p2 ↦ huniq i₁ (by omega) i₂ (by omega) p1 p2)]
    by_cases hm : P m
    · have hno : ¬∃ i < m, P i := by
        rintro ⟨i, hi, hpi⟩
        have := huniq i (by omega) m (by omega) hpi hm
        omega
      have hex : ∃ i < m + 1, P i := ⟨m, by omega, hm⟩
      simp only [hm, hno, hex, ↓reduceIte, zero_add]
    · have hex_iff : (∃ i < m + 1, P i) ↔ ∃ i < m, P i := by
        constructor
        · rintro ⟨i, hi, hpi⟩
          have hne : i ≠ m := fun h ↦ hm (h ▸ hpi)
          exact ⟨i, by omega, hpi⟩
        · rintro ⟨i, hi, hpi⟩; exact ⟨i, by omega, hpi⟩
      simp only [hm, hex_iff, ↓reduceIte, add_zero]

/-- Reindex a range sum over two disjoint injective maps when `f` vanishes outside their images. -/
theorem list_sum_range_eq_sum_two_inj {k p q : ℕ} (f g₁ g₂ : ℕ → ℕ)
    (h1_lt : ∀ j < p, g₁ j < k) (h2_lt : ∀ j < q, g₂ j < k)
    (h1_inj : ∀ j₁ < p, ∀ j₂ < p, g₁ j₁ = g₁ j₂ → j₁ = j₂)
    (h2_inj : ∀ j₁ < q, ∀ j₂ < q, g₂ j₁ = g₂ j₂ → j₁ = j₂)
    (hdisj : ∀ j₁ < p, ∀ j₂ < q, g₁ j₁ ≠ g₂ j₂)
    (hzero : ∀ i < k, (∀ j < p, g₁ j ≠ i) → (∀ j < q, g₂ j ≠ i) → f i = 0) :
    ((List.range k).map f).sum =
      ((List.range p).map fun j ↦ f (g₁ j)).sum + ((List.range q).map fun j ↦ f (g₂ j)).sum := by
  classical
  rw [list_sum_map_range, list_sum_map_range, list_sum_map_range]
  set S₁ : Finset ℕ := (Finset.range p).image g₁
  set S₂ : Finset ℕ := (Finset.range q).image g₂
  have hsub : S₁ ∪ S₂ ⊆ Finset.range k := by
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_range.mpr (h1_lt j (Finset.mem_range.mp hj))
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_range.mpr (h2_lt j (Finset.mem_range.mp hj))
  have hdj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hi1
    obtain ⟨j₂, hj₂, heq⟩ := Finset.mem_image.mp hi2
    exact hdisj j₁ (Finset.mem_range.mp hj₁) j₂ (Finset.mem_range.mp hj₂) heq.symm
  have hsum_eq : ∑ i ∈ Finset.range k, f i = ∑ i ∈ S₁ ∪ S₂, f i := by
    symm
    apply Finset.sum_subset hsub
    intro i hi hnot
    exact hzero i (Finset.mem_range.mp hi)
      (fun j hj heq ↦ hnot (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, heq⟩)))
      (fun j hj heq ↦ hnot (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, heq⟩)))
  rw [hsum_eq, Finset.sum_union hdj,
    Finset.sum_image (fun a ha b hb h ↦ h1_inj a (Finset.mem_range.mp ha) b
      (Finset.mem_range.mp hb) h),
    Finset.sum_image (fun a ha b hb h ↦ h2_inj a (Finset.mem_range.mp ha) b
      (Finset.mem_range.mp hb) h)]

private theorem list_append_getElem!_edge (ps suf : List ℕ) (s : ℕ) (hs : s < (ps ++ suf).length) :
    (ps ++ suf)[s]! = if s < ps.length then ps[s]! else suf[s - ps.length]! := by
  rw [getElem!_pos (ps ++ suf) s hs]
  split_ifs with hlt
  · rw [List.getElem_append_left hlt, getElem!_pos ps s hlt]
  · rw [List.getElem_append_right (by omega),
      getElem!_pos suf (s - ps.length) (by rw [List.length_append] at hs; omega)]

/-- Exact 4-band classification of directed edges in `ringDirectedEdges (ps ++ suf)` when all
vertices in `ps` are `≥ compOff` and all vertices in `suf` are `< compOff`. -/
theorem ringDirectedEdges_append_bands {ps suf : List ℕ} {compOff : ℕ}
    (hps : 0 < ps.length) (hsuf : 0 < suf.length)
    (hge : ∀ v ∈ ps, compOff ≤ v) (hlt : ∀ v ∈ suf, v < compOff) (u v : ℕ) :
    (compOff ≤ u → compOff ≤ v →
      ((u, v) ∈ ringDirectedEdges (ps ++ suf) ↔
        ∃ r, r + 1 < ps.length ∧ ps[r]! = u ∧ ps[r + 1]! = v)) ∧
    (compOff ≤ u → v < compOff →
      ((u, v) ∈ ringDirectedEdges (ps ++ suf) ↔ ps[ps.length - 1]! = u ∧ suf[0]! = v)) ∧
    (u < compOff → compOff ≤ v →
      ((u, v) ∈ ringDirectedEdges (ps ++ suf) ↔ suf[suf.length - 1]! = u ∧ ps[0]! = v)) ∧
    (u < compOff → v < compOff →
      ((u, v) ∈ ringDirectedEdges (ps ++ suf) ↔ (u, v) ∈ suf.zip suf.tail)) := by
  have hps_ge : ∀ r, r < ps.length → compOff ≤ ps[r]! := fun r hr ↦
    hge ps[r]! (by rw [getElem!_pos ps r hr]; exact List.getElem_mem _)
  have hsuf_lt : ∀ s, s < suf.length → suf[s]! < compOff := fun s hs ↦
    hlt suf[s]! (by rw [getElem!_pos suf s hs]; exact List.getElem_mem _)
  have hlen : (ps ++ suf).length = ps.length + suf.length := List.length_append
  have hzip_iff : ∀ e : ℕ × ℕ, e ∈ suf.zip suf.tail ↔
      ∃ s, s + 1 < suf.length ∧ suf[s]! = e.1 ∧ suf[s + 1]! = e.2 := by
    intro e
    rw [List.mem_iff_getElem]
    simp only [List.length_zip, List.length_tail]
    constructor
    · rintro ⟨s, hs, heq⟩
      have hs1 : s + 1 < suf.length := by omega
      rw [List.getElem_zip, List.getElem_tail] at heq
      refine ⟨s, hs1, ?_, ?_⟩
      · rw [getElem!_pos suf s (by omega)]; exact congrArg Prod.fst heq
      · rw [getElem!_pos suf (s + 1) hs1]; exact congrArg Prod.snd heq
    · rintro ⟨s, hs1, h1, h2⟩
      refine ⟨s, by omega, ?_⟩
      rw [List.getElem_zip, List.getElem_tail]
      rw [getElem!_pos suf s (by omega)] at h1
      rw [getElem!_pos suf (s + 1) hs1] at h2
      exact Prod.ext h1 h2
  refine ⟨fun hu hv ↦ ?_, fun hu hv ↦ ?_, fun hu hv ↦ ?_, fun hu hv ↦ ?_⟩
  · rw [ringDirectedEdges_mem_iff]
    constructor
    · rintro ⟨r, hr, h1, h2⟩
      rw [list_append_getElem!_edge ps suf r hr] at h1
      rw [list_append_getElem!_edge ps suf ((r + 1) % (ps ++ suf).length)
        (Nat.mod_lt _ (by omega))] at h2
      have hrp : r < ps.length := by
        by_contra h; simp only [h, ↓reduceIte] at h1
        have := hsuf_lt (r - ps.length) (by omega); omega
      simp only [hrp, ↓reduceIte] at h1
      have hr1 : r + 1 < ps.length := by
        have hm : (r + 1) % (ps ++ suf).length = r + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hm] at h2
        by_contra h; simp only [h, ↓reduceIte] at h2
        have := hsuf_lt (r + 1 - ps.length) (by omega); omega
      rw [Nat.mod_eq_of_lt (by omega)] at h2; simp only [hr1, ↓reduceIte] at h2
      exact ⟨r, hr1, h1, h2⟩
    · rintro ⟨r, hr1, h1, h2⟩
      refine ⟨r, by omega, ?_, ?_⟩
      · rw [list_append_getElem!_edge ps suf r (by omega)]; simp only [show r < ps.length by omega,
          ↓reduceIte]; exact h1
      · rw [list_append_getElem!_edge ps suf ((r + 1) % (ps ++ suf).length)
          (Nat.mod_lt _ (by omega)), Nat.mod_eq_of_lt (by omega)]
        simp only [hr1, ↓reduceIte]; exact h2
  · rw [ringDirectedEdges_mem_iff]
    constructor
    · rintro ⟨r, hr, h1, h2⟩
      rw [list_append_getElem!_edge ps suf r hr] at h1
      rw [list_append_getElem!_edge ps suf ((r + 1) % (ps ++ suf).length)
        (Nat.mod_lt _ (by omega))] at h2
      have hrp : r < ps.length := by
        by_contra h; simp only [h, ↓reduceIte] at h1
        have := hsuf_lt (r - ps.length) (by omega); omega
      simp only [hrp, ↓reduceIte] at h1
      have hm : (r + 1) % (ps ++ suf).length = r + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hm] at h2
      have hge1 : ¬(r + 1 < ps.length) := by
        intro h; simp only [h, ↓reduceIte] at h2
        have := hps_ge (r + 1) h; omega
      simp only [hge1, ↓reduceIte] at h2
      have hreq : r = ps.length - 1 := by omega
      have hsub0 : r + 1 - ps.length = 0 := by omega
      rw [hreq] at h1; rw [hsub0] at h2; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨ps.length - 1, by omega, ?_, ?_⟩
      · rw [list_append_getElem!_edge ps suf (ps.length - 1) (by omega)]
        simp only [show ps.length - 1 < ps.length by omega, ↓reduceIte]; exact h1
      · rw [list_append_getElem!_edge ps suf ((ps.length - 1 + 1) % (ps ++ suf).length)
          (Nat.mod_lt _ (by omega)),
          show ps.length - 1 + 1 = ps.length by omega, Nat.mod_eq_of_lt (by omega)]
        simp only [lt_self_iff_false, ↓reduceIte, Nat.sub_self]; exact h2
  · rw [ringDirectedEdges_mem_iff]
    constructor
    · rintro ⟨r, hr, h1, h2⟩
      rw [list_append_getElem!_edge ps suf r hr] at h1
      rw [list_append_getElem!_edge ps suf ((r + 1) % (ps ++ suf).length)
        (Nat.mod_lt _ (by omega))] at h2
      have hrp : ¬(r < ps.length) := by
        intro h; simp only [h, ↓reduceIte] at h1; have := hps_ge r h; omega
      simp only [hrp, ↓reduceIte] at h1
      have hlast : r + 1 = (ps ++ suf).length := by
        by_contra hlt'
        have hm : (r + 1) % (ps ++ suf).length = r + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hm] at h2; simp only [show ¬(r + 1 < ps.length) by omega, ↓reduceIte] at h2
        have := hsuf_lt (r + 1 - ps.length) (by omega); omega
      rw [hlast, Nat.mod_self] at h2; simp only [hps, ↓reduceIte] at h2
      rw [show r - ps.length = suf.length - 1 by omega] at h1; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨(ps ++ suf).length - 1, by omega, ?_, ?_⟩
      · rw [list_append_getElem!_edge ps suf ((ps ++ suf).length - 1) (by omega)]
        simp only [show ¬((ps ++ suf).length - 1 < ps.length) by omega, ↓reduceIte,
          show (ps ++ suf).length - 1 - ps.length = suf.length - 1 by omega]
        exact h1
      · rw [list_append_getElem!_edge ps suf (((ps ++ suf).length - 1 + 1) % (ps ++ suf).length)
          (Nat.mod_lt _ (by omega)),
          show (ps ++ suf).length - 1 + 1 = (ps ++ suf).length by omega, Nat.mod_self]
        simp only [hps, ↓reduceIte]; exact h2
  · rw [ringDirectedEdges_mem_iff, hzip_iff]
    constructor
    · rintro ⟨r, hr, h1, h2⟩
      rw [list_append_getElem!_edge ps suf r hr] at h1
      rw [list_append_getElem!_edge ps suf ((r + 1) % (ps ++ suf).length)
        (Nat.mod_lt _ (by omega))] at h2
      have hrp : ¬(r < ps.length) := by
        intro h; simp only [h, ↓reduceIte] at h1; have := hps_ge r h; omega
      simp only [hrp, ↓reduceIte] at h1
      have hlt' : r + 1 < (ps ++ suf).length := by
        by_contra hge'
        have heq : r + 1 = (ps ++ suf).length := by omega
        rw [heq, Nat.mod_self] at h2; simp only [hps, ↓reduceIte] at h2
        have := hps_ge 0 hps; omega
      rw [Nat.mod_eq_of_lt hlt'] at h2
      simp only [show ¬(r + 1 < ps.length) by omega, ↓reduceIte] at h2
      refine ⟨r - ps.length, by omega, h1, ?_⟩
      rwa [show r - ps.length + 1 = r + 1 - ps.length by omega]
    · rintro ⟨s, hs1, h1, h2⟩
      refine ⟨ps.length + s, by omega, ?_, ?_⟩
      · rw [list_append_getElem!_edge ps suf (ps.length + s) (by omega)]
        simp only [show ¬(ps.length + s < ps.length) by omega, ↓reduceIte,
          show ps.length + s - ps.length = s by omega]
        exact h1
      · rw [list_append_getElem!_edge ps suf ((ps.length + s + 1) % (ps ++ suf).length)
          (Nat.mod_lt _ (by omega)), Nat.mod_eq_of_lt (by omega)]
        simp only [show ¬(ps.length + s + 1 < ps.length) by omega, ↓reduceIte,
          show ps.length + s + 1 - ps.length = s + 1 by omega]
        exact h2

/-- Geometric helper: if `v₁ ≠ v₂` are two interior (`OpenTri Δ₁`) vertices of a valid convex cell
polygon `poly` such that `IsValidCellEdge R A B i V[v₁]! V[v₂]!`, then `(v₁, v₂)` MUST be a
consecutive directed edge of `poly` (`(v₁, v₂) ∈ ringDirectedEdges poly`). -/
theorem bisector_mem_ringDirectedEdges {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    (hHull : IsPerturbedLowerHull R tris)
    (hf_in : ∀ f < fplus.size, fplus[f]! ∈ tris.toList)
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    {V : Array Point2D} {A B : ℝ} {i v₁ v₂ : ℕ} {poly : List ℕ}
    (hinj_V : ∀ u < V.size, ∀ v < V.size, V[u]! = V[v]! → u = v)
    (hlen : 3 ≤ poly.length) (hnd : poly.Nodup)
    (hv_ok : ∀ v ∈ poly, v < V.size ∧ V[v]! ∈ ClosedTri (0, 0) (1, 0) (0, 1) ∧
      ∀ m < R.size, ellMax A B R[m]! V[v]! ≤ ellMax A B R[i]! V[v]!)
    (hint_dv : ∀ v ∈ poly, V[v]! ∈ OpenTri (0, 0) (1, 0) (0, 1) →
      ∃ f < fplus.size, projDenom A B (triDualVert R fplus[f]!) ≠ 0 ∧
        V[v]! = projQ A B (triDualVert R fplus[f]!) ∧
        diagramFn R[i]! (triDualVert R fplus[f]!) =
          diagramFn R[fplus[f]!.1]! (triDualVert R fplus[f]!))
    (hedges : ∀ r < poly.length,
      IsValidCellEdge R A B i V[poly[r]!]! V[poly[(r + 1) % poly.length]!]!)
    (hm1 : v₁ ∈ poly) (hm2 : v₂ ∈ poly) (hne : v₁ ≠ v₂)
    (ho1 : V[v₁]! ∈ OpenTri (0, 0) (1, 0) (0, 1))
    (ho2 : V[v₂]! ∈ OpenTri (0, 0) (1, 0) (0, 1))
    (hve : IsValidCellEdge R A B i V[v₁]! V[v₂]!) :
    (v₁, v₂) ∈ ringDirectedEdges poly := by
  obtain ⟨r, hr, hr_eq⟩ := List.mem_iff_getElem.mp hm1
  obtain ⟨s, hs, hs_eq⟩ := List.mem_iff_getElem.mp hm2
  rw [ringDirectedEdges_mem_iff]
  refine ⟨r, hr, by rw [getElem!_pos poly r hr, hr_eq], ?_⟩
  set t := (r + 1) % poly.length
  have ht : t < poly.length := Nat.mod_lt _ (by omega)
  by_cases hts : t = s
  · rw [hts, getElem!_pos poly s hs, hs_eq]
  · exfalso
    have hrt : r ≠ t := by
      have : r + 1 < poly.length ∨ r + 1 = poly.length := by omega
      rcases this with h | h
      · have : t = r + 1 := Nat.mod_eq_of_lt h; omega
      · have : t = 0 := by simp [t, h]
        omega
    have hmt : poly[t]! ∈ poly := by rw [getElem!_pos poly t ht]; exact List.getElem_mem _
    have hpr : poly[r]! = v₁ := by rw [getElem!_pos poly r hr, hr_eq]
    have hP12 : V[v₁]! ≠ V[v₂]! := fun h ↦ hne (hinj_V _ (hv_ok _ hm1).1 _ (hv_ok _ hm2).1 h)
    have hP2t : V[v₂]! ≠ V[poly[t]!]! := fun h ↦ by
      have heq := hinj_V _ (hv_ok _ hm2).1 _ (hv_ok _ hmt).1 h
      rw [← hs_eq, getElem!_pos poly t ht] at heq
      exact hts ((List.Nodup.getElem_inj_iff hnd).mp heq).symm
    have hPt1 : V[poly[t]!]! ≠ V[v₁]! := fun h ↦ by
      have heq := hinj_V _ (hv_ok _ hmt).1 _ (hv_ok _ hm1).1 h
      rw [getElem!_pos poly t ht, ← hr_eq] at heq
      exact hrt ((List.Nodup.getElem_inj_iff hnd).mp heq).symm
    have hnn1 : 0 ≤ cross2D V[v₁]! V[v₂]! V[poly[t]!]! :=
      hve.2.1 _ (hv_ok _ hmt).2.1 (hv_ok _ hmt).2.2
    have hnn2 : 0 ≤ cross2D V[v₁]! V[poly[t]!]! V[v₂]! := by
      have he := hedges r hr
      rw [hpr] at he
      exact he.2.1 _ (hv_ok _ hm2).2.1 (hv_ok _ hm2).2.2
    have hcol : cross2D V[v₁]! V[v₂]! V[poly[t]!]! = 0 := by
      simp only [cross2D_eq] at hnn1 hnn2 ⊢; linarith
    have hcol_bet : (∃ α : ℝ, 0 < α ∧ α < 1 ∧
        V[v₁]! = ((1 - α) * (V[v₂]!).1 + α * (V[poly[t]!]!).1,
                  (1 - α) * (V[v₂]!).2 + α * (V[poly[t]!]!).2)) ∨
      (∃ α : ℝ, 0 < α ∧ α < 1 ∧
        V[v₂]! = ((1 - α) * (V[v₁]!).1 + α * (V[poly[t]!]!).1,
                  (1 - α) * (V[v₁]!).2 + α * (V[poly[t]!]!).2)) ∨
      (∃ α : ℝ, 0 < α ∧ α < 1 ∧
        V[poly[t]!]! = ((1 - α) * (V[v₁]!).1 + α * (V[v₂]!).1,
                        (1 - α) * (V[v₁]!).2 + α * (V[v₂]!).2)) := by
      have hdx : (V[v₂]!).1 - (V[v₁]!).1 ≠ 0 ∨ (V[v₂]!).2 - (V[v₁]!).2 ≠ 0 := by
        by_contra h; push Not at h; exact hP12 (Prod.ext (by linarith) (by linarith))
      have hpar : ∃ lam : ℝ, (V[poly[t]!]!).1 = (V[v₁]!).1 + lam * ((V[v₂]!).1 - (V[v₁]!).1) ∧
          (V[poly[t]!]!).2 = (V[v₁]!).2 + lam * ((V[v₂]!).2 - (V[v₁]!).2) := by
        simp only [cross2D_eq] at hcol
        rcases hdx with hx | hy
        · refine ⟨((V[poly[t]!]!).1 - (V[v₁]!).1) / ((V[v₂]!).1 - (V[v₁]!).1),
            by field_simp [hx]; ring, by field_simp [hx]; linarith⟩
        · refine ⟨((V[poly[t]!]!).2 - (V[v₁]!).2) / ((V[v₂]!).2 - (V[v₁]!).2),
            by field_simp [hy]; linarith, by field_simp [hy]; ring⟩
      obtain ⟨lam, hlx, hly⟩ := hpar
      have hl0 : lam ≠ 0 := fun h ↦ hPt1 (Prod.ext (by rw [hlx, h]; ring) (by rw [hly, h]; ring))
      have hl1 : lam ≠ 1 := fun h ↦
        hP2t (Prod.ext (by rw [hlx, h]; ring) (by rw [hly, h]; ring)).symm
      rcases lt_or_gt_of_ne hl0 with hl_neg | hl_pos
      · left
        refine ⟨1 / (1 - lam), div_pos one_pos (by linarith),
          (div_lt_one (by linarith)).mpr (by linarith), Prod.ext ?_ ?_⟩
        · rw [hlx]; field_simp [(by linarith : 1 - lam ≠ 0)]; ring
        · rw [hly]; field_simp [(by linarith : 1 - lam ≠ 0)]; ring
      · rcases lt_or_gt_of_ne hl1 with hl_lt1 | hl_gt1
        · right; right; exact ⟨lam, hl_pos, hl_lt1, Prod.ext (by linarith) (by linarith)⟩
        · right; left
          refine ⟨1 / lam, div_pos one_pos hl_pos, (div_lt_one hl_pos).mpr hl_gt1, Prod.ext ?_ ?_⟩
          · rw [hlx]; field_simp [hl_pos.ne']; ring
          · rw [hly]; field_simp [hl_pos.ne']; ring
    rcases hcol_bet with ⟨α, hα0, hα1, h1⟩ | ⟨α, hα0, hα1, h2⟩ | ⟨α, hα0, hα1, ht'⟩
    · obtain ⟨f, hf, hpd, hfeq, hti⟩ := hint_dv v₁ hm1 ho1
      rw [hfeq] at h1
      exact hP2t (dualVert_not_strict_between hHull hf_in hf_pos hf hpd hti hα0 hα1
        (hv_ok _ hm2).2.2 (hv_ok _ hmt).2.2 h1)
    · obtain ⟨f, hf, hpd, hfeq, hti⟩ := hint_dv v₂ hm2 ho2
      rw [hfeq] at h2
      exact hPt1.symm (dualVert_not_strict_between hHull hf_in hf_pos hf hpd hti hα0 hα1
        (hv_ok _ hm1).2.2 (hv_ok _ hmt).2.2 h2)
    · have hot : V[poly[t]!]! ∈ OpenTri (0, 0) (1, 0) (0, 1) := by
        rw [ht']; simp only [openTri_eq, Set.mem_ofPred_eq, cross2D_eq] at ho1 ho2 ⊢
        exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
      obtain ⟨f, hf, hpd, hfeq, hti⟩ := hint_dv poly[t]! hmt hot
      rw [hfeq] at ht'
      exact hP12 (dualVert_not_strict_between hHull hf_in hf_pos hf hpd hti hα0 hα1
        (hv_ok _ hm1).2.2 (hv_ok _ hm2).2.2 ht')

private theorem list_zip_append_left_eq {α β : Type*} : ∀ (A B : List α) (C : List β),
    A.length = C.length → (A ++ B).zip C = A.zip C
  | [], _, [], _ => by simp
  | _ :: _, _, [], h => by simp at h
  | [], _, _ :: _, h => by simp at h
  | a :: A, B, c :: C, h => by
    simp only [List.cons_append, List.zip_cons_cons]
    congr 1
    exact list_zip_append_left_eq A B C (by simpa using h)

private theorem chain_zip_count {s t a n : ℕ} (hn : 0 < n) (e : ℕ × ℕ) :
    let L := s :: ((List.range n).map (fun j ↦ a + j) ++ [t])
    (L.zip L.tail).count e =
      (if (s, a) = e then 1 else 0) +
      ((List.range (n - 1)).map fun j ↦ if (a + j, a + (j + 1)) = e then 1 else 0).sum +
      (if (a + (n - 1), t) = e then 1 else 0) := by
  have hgen : ∀ (a n : ℕ), 0 < n →
      let M := (List.range n).map (fun j ↦ a + j)
      (M.zip (M.tail ++ [t])).count e =
        ((List.range (n - 1)).map fun j ↦ if (a + j, a + (j + 1)) = e then 1 else 0).sum +
        (if (a + (n - 1), t) = e then 1 else 0) := by
    intro a n; induction n generalizing a with
    | zero => intro h; omega
    | succ m ih =>
      intro _
      cases m with
      | zero => simp [List.range_one, List.count_singleton, beq_iff_eq]
      | succ m' =>
        have hM : (List.range (m' + 2)).map (fun j ↦ a + j) =
            a :: (List.range (m' + 1)).map (fun j ↦ (a + 1) + j) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          congr 1; simp only [Function.comp_def]; apply List.map_congr_left
          intro j _; omega
        have hM2 : (List.range (m' + 1)).map (fun j ↦ (a + 1) + j) =
            (a + 1) :: ((List.range (m' + 1)).map (fun j ↦ (a + 1) + j)).tail := by
          rw [List.range_succ_eq_map, List.map_cons, List.tail_cons, Nat.add_zero]
        have hrec := ih (a + 1) (by omega)
        dsimp only at hrec ⊢
        rw [hM, List.tail_cons]
        have hzip : (a :: (List.range (m' + 1)).map (fun j ↦ (a + 1) + j)).zip
              ((List.range (m' + 1)).map (fun j ↦ (a + 1) + j) ++ [t]) =
            (a, a + 1) :: ((List.range (m' + 1)).map (fun j ↦ (a + 1) + j)).zip
              (((List.range (m' + 1)).map (fun j ↦ (a + 1) + j)).tail ++ [t]) := by
          conv_lhs => rhs; rw [hM2, List.cons_append]
          rfl
        rw [hzip, List.count_cons, hrec]; simp only [beq_iff_eq]
        have hr : (List.range (m' + 1)).map (fun j ↦ if (a + j, a + (j + 1)) = e then 1 else 0) =
            (if (a, a + 1) = e then 1 else 0) ::
              (List.range m').map
                (fun j ↦ if (a + 1 + j, a + 1 + (j + 1)) = e then 1 else 0) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          simp only [Nat.add_zero, Function.comp_def]
          congr 1; apply List.map_congr_left
          intro j _; simp only [show a + (j + 1) = a + 1 + j by omega,
            show a + (j + 1 + 1) = a + 1 + (j + 1) by omega]
        simp only [Nat.add_sub_cancel] at hr ⊢
        rw [hr, List.sum_cons, show a + 1 + m' = a + (m' + 1) by omega]
        omega
  dsimp only
  set M := (List.range n).map (fun j ↦ a + j)
  have hM : M = a :: M.tail := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [M, List.range_succ_eq_map, List.map_cons, List.tail_cons, Nat.add_zero]
  have hzip : (s :: (M ++ [t])).zip (s :: (M ++ [t])).tail =
      (s, a) :: M.zip (M.tail ++ [t]) := by
    rw [List.tail_cons]
    conv_lhs => rhs; rw [hM, List.cons_append]
    rw [List.zip_cons_cons, list_zip_append_left_eq M [t] (M.tail ++ [t]) (by simp [M]; omega)]
  rw [hzip, List.count_cons, hgen a n hn]; simp only [beq_iff_eq]; omega

/-- Exact edge count of `(projBotChain p).zip (projBotChain p).tail` when `0 < p`. -/
theorem projBotChain_zip_count {p : ℕ} (hp : 0 < p) (e : ℕ × ℕ) :
    ((projBotChain p).zip (projBotChain p).tail).count e =
      (if (3, 6) = e then 1 else 0) +
      ((List.range (p - 1)).map fun j ↦ if (6 + j, 6 + (j + 1)) = e then 1 else 0).sum +
      (if (6 + (p - 1), 4) = e then 1 else 0) := by
  simpa [projBotChain_eq] using chain_zip_count (s := 3) (t := 4) (a := 6) hp e

/-- Exact edge count of `(projHypChain p q').zip (projHypChain p q').tail` when `0 < q'`. -/
theorem projHypChain_zip_count {p q' : ℕ} (hq' : 0 < q') (e : ℕ × ℕ) :
    ((projHypChain p q').zip (projHypChain p q').tail).count e =
      (if (4, 6 + p) = e then 1 else 0) +
      ((List.range (q' - 1)).map fun m ↦ if (6 + p + m, 6 + p + (m + 1)) = e then 1 else 0).sum +
      (if (6 + p + (q' - 1), 5) = e then 1 else 0) := by
  simpa [projHypChain_eq] using chain_zip_count (s := 4) (t := 5) (a := 6 + p) hq' e

/-- Telescoping jump-sum identity for a `0`-starting, unit-step monotone index array `idx`. -/
theorem unitStep_jump_sum {idx : Array ℕ} {a len : ℕ}
    (hlen : 0 < len) (h0 : idx[0]! = 0)
    (hstep : ∀ j, j + 1 < len → idx[j + 1]! = idx[j]! ∨ idx[j + 1]! = idx[j]! + 1) (e : ℕ × ℕ) :
    ((List.range (len - 1)).map fun j ↦
      if idx[j]! = idx[j + 1]! then (0 : ℕ)
      else if (a + idx[j]!, a + idx[j + 1]!) = e then 1 else 0).sum =
    ((List.range idx[len - 1]!).map fun m ↦ if (a + m, a + (m + 1)) = e then 1 else 0).sum := by
  induction len with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [h0]
    | succ m' =>
      have hrec := ih (by omega) (fun j hj ↦ hstep j (by omega))
      simp only [Nat.add_sub_cancel] at hrec ⊢
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        hrec]
      rcases hstep m' (by omega) with heq | hinc
      · rw [heq]; simp
      · rw [hinc, List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
        have hne : ¬(idx[m']! = idx[m']! + 1) := by omega
        simp only [hne, ↓reduceIte]

end

end Papers.arxiv_2007_08123
