module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.ChewSphere
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cavity Horizon Geometry, Single-Cycle Uniqueness & Non-Vanishing Stars for `SphereTri`

Proves the pure geometric properties of the conflicting cavity `C` when inserting a new site
`r ∉ S` into a valid closed 2-sphere triangulation `SphereTriValid R S st`:

1. `horizon_newFace_valid`: every horizon edge `(u, v)` between a conflicting face `f ∈ C` and a
   non-conflicting twin `f' ∉ C` generates a canonical new face `newFace R.size r u v` that is
   globally valid for `insert r S` (via `triPlaneVal_pencil_*` and `infFace_radial_*`).
2. `horizon_edge_unique_in_out`: every vertex `x ≤ R.size` has at most one incoming and at most
   one outgoing horizon edge.
3. `cavity_horizon_balanced_nonempty`: for any nonempty cavity component `C`, its horizon `H(C)`
   is nonempty and has `in_deg = out_deg` at every vertex.
4. `horizon_single_cycle_and_complete`: `H(C)` is a single simple cycle around `r`, and `C`
   equals the full set of conflicting alive faces of `st` (cavity connectivity).
5. `sphereTriValid_exists_nonconflict_at_vert`: every active site `v ∈ S` has at least one
   non-conflicting incident face (so any site touched by `C` lies on `H(C)` and has `vertFace`
   updated during star retriangulation).

## Main definitions
* `newFace`, `newFaceSlots`: canonical new face and `(e_out, e_to_r, e_from_r)` slot triple.
* `IsCavityComp`, `cavityHorizon`: closed conflicting component and its directed horizon edges.

## Main results
* `newFace_edges`, `horizon_newFace_valid`, `horizon_edge_unique_in_out`,
  `cavity_horizon_balanced_nonempty`, `horizon_single_cycle_and_complete`,
  `sphereTriValid_exists_nonconflict_at_vert`, `cavity_vert_on_horizon`.
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 1: Canonical new star faces & pencil validity on horizon edges -/

/-- Canonical new face created when connecting horizon directed edge `(u, v)` to new site `r < k`,
keeping `∞ = k` in slot `2` for every infinite face. -/
@[expose] def newFace (k r u v : ℕ) : ℕ × ℕ × ℕ :=
  if u < k ∧ v < k then (u, v, r)
  else if v = k then (r, u, k)
  else (v, r, k)

/-- Explicit formula for `newFace k r u v`. -/
theorem newFace_eq (k r u v : ℕ) :
    newFace k r u v =
      if u < k ∧ v < k then (u, v, r) else if v = k then (r, u, k) else (v, r, k) := rfl

/-- Triple `(e_out, e_to_r, e_from_r)` of edge slots of `newFace k r u v` carrying directed edges
`(u, v)`, `(v, r)`, and `(r, u)` respectively. -/
@[expose] def newFaceSlots (k u v : ℕ) : ℕ × ℕ × ℕ :=
  if u < k ∧ v < k then (0, 1, 2)
  else if v = k then (1, 2, 0)
  else (2, 0, 1)

/-- Vertex slots `(s_u, s_v, s_r)` in `newFace k r u v` holding `u`, `v`, `r` respectively. -/
@[expose] def newFaceVertSlots (k u v : ℕ) : ℕ × ℕ × ℕ :=
  if u < k ∧ v < k then (0, 1, 2)
  else if v = k then (1, 2, 0)
  else (2, 0, 1)

/-- Exact directed-edge and vertex-slot identities for `newFace k r u v`. -/
theorem newFace_edges {k r u v : ℕ} (hu : u ≤ k) (hv : v ≤ k) (hnot : ¬(u = k ∧ v = k)) :
    let nf := newFace k r u v
    let es := newFaceSlots k u v
    let vs := newFaceVertSlots k u v
    es.1 < 3 ∧ es.2.1 < 3 ∧ es.2.2 < 3 ∧
    es.1 ≠ es.2.1 ∧ es.2.1 ≠ es.2.2 ∧ es.2.2 ≠ es.1 ∧
    triEdge nf es.1 = (u, v) ∧ triEdge nf es.2.1 = (v, r) ∧ triEdge nf es.2.2 = (r, u) ∧
    vs.1 < 3 ∧ vs.2.1 < 3 ∧ vs.2.2 < 3 ∧
    triVert nf vs.1 = u ∧ triVert nf vs.2.1 = v ∧ triVert nf vs.2.2 = r := by
  simp only [newFace, newFaceSlots, newFaceVertSlots]
  split_ifs with h1 h2
  · dsimp only
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      rfl, rfl, rfl, by omega, by omega, by omega, rfl, rfl, rfl⟩
  · subst h2; dsimp only
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      rfl, rfl, rfl, by omega, by omega, by omega, rfl, rfl, rfl⟩
  · have huk : u = k := by omega
    subst huk; dsimp only
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      rfl, rfl, rfl, by omega, by omega, by omega, rfl, rfl, rfl⟩

/-- A valid finite or infinite face of `SphereTriValid R S'` (used uniformly for new faces). -/
@[expose] def ValidSphereFace (R : Array Point2D) (S' : Finset ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
  ((t.1 ∈ S' ∧ t.2.1 ∈ S' ∧ t.2.2 ∈ S' ∧
    lexPos2 (cross2DMax R[t.1]! R[t.2.1]! R[t.2.2]!) ∧
    ∀ m ∈ S', m ≠ t.1 → m ≠ t.2.1 → m ≠ t.2.2 →
      lexPos4 (orientMax R[t.1]! R[t.2.1]! R[t.2.2]! R[m]!)) ∨
   (t.1 ∈ S' ∧ t.2.1 ∈ S' ∧ t.2.2 = R.size ∧
    ∀ m ∈ S', m ≠ t.1 → m ≠ t.2.1 →
      lexPos2 (cross2DMax R[t.2.1]! R[t.1]! R[m]!)))

/-- Characterization of `ValidSphereFace R S' t`. -/
theorem validSphereFace_iff (R : Array Point2D) (S' : Finset ℕ) (t : ℕ × ℕ × ℕ) :
    ValidSphereFace R S' t ↔
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
      ((t.1 ∈ S' ∧ t.2.1 ∈ S' ∧ t.2.2 ∈ S' ∧
        lexPos2 (cross2DMax R[t.1]! R[t.2.1]! R[t.2.2]!) ∧
        ∀ m ∈ S', m ≠ t.1 → m ≠ t.2.1 → m ≠ t.2.2 →
          lexPos4 (orientMax R[t.1]! R[t.2.1]! R[t.2.2]! R[m]!)) ∨
       (t.1 ∈ S' ∧ t.2.1 ∈ S' ∧ t.2.2 = R.size ∧
        ∀ m ∈ S', m ≠ t.1 → m ≠ t.2.1 →
          lexPos2 (cross2DMax R[t.2.1]! R[t.1]! R[m]!))) := Iff.rfl

/-- Predicate that `(u, v)` is a horizon directed edge of some conflicting face `f` adjacent across
edge `e` to a non-conflicting twin `f'`. -/
@[expose] def IsHorizonEdge (R : Array Point2D) (st : SphereTri) (r u v : ℕ) : Prop :=
  ∃ f ∈ aliveFaceSet st, ∃ e < 3,
    faceConflicts R st.faces[f]! r ∧
    ¬faceConflicts R st.faces[(st.twins[3 * f + e]!).1]! r ∧
    triEdge st.faces[f]! e = (u, v)

/-- **Pencil validity of every horizon star face (`horizon_newFace_valid`)**:
Every horizon directed edge `(u, v)` between a conflicting alive face and a non-conflicting twin
satisfies `u ≠ v`, `u ≤ R.size`, `v ≤ R.size`, `¬(u = R.size ∧ v = R.size)`, and
`ValidSphereFace R (insert r S) (newFace R.size r u v)`. -/
theorem horizon_newFace_valid {R : Array Point2D} {S : Finset ℕ} {st : SphereTri}
    (hV : SphereTriValid R S st) {r u v : ℕ} (hr : r < R.size) (hrS : r ∉ S)
    (hhor : IsHorizonEdge R st r u v) :
    u ≠ v ∧ u ≤ R.size ∧ v ≤ R.size ∧ ¬(u = R.size ∧ v = R.size) ∧
    (u < R.size → u ∈ S) ∧ (v < R.size → v ∈ S) ∧
    ValidSphereFace R (insert r S) (newFace R.size r u v) := by
  obtain ⟨f, hf, e, he, hconf, hnc, hedge⟩ := hhor
  have hf_lt : f < st.faces.size := Finset.mem_range.mp (Finset.mem_filter.mp hf).1
  have hf_al : st.alive[f]! = true := (Finset.mem_filter.mp hf).2
  have htw := hV.2.2.2.2.2.2.2.2.1 f hf_lt hf_al e he
  set f' := (st.twins[3 * f + e]!).1
  set e' := (st.twins[3 * f + e]!).2
  have hsp := hV.2.2.2.2.2.2.1 f hf_lt hf_al
  have hsp' := hV.2.2.2.2.2.2.1 f' htw.1 htw.2.1
  have hmatch : triEdge st.faces[f']! e' = (v, u) := by
    have := htw.2.2.2.2; rwa [hedge] at this
  obtain ⟨ε₁, ε₂, _, _, _, _, h2D, h3D⟩ :=
    exists_eps_realizing_lex R (fun i j hi hj hne ↦ maximalChain_x_inj hV.1 hi hj hne) one_pos
  let P : ℕ → Point2D := fun i ↦ dual2DEps ε₁ R[i]!
  let L3 : ℕ → Point2D × ℝ := fun i ↦ lift3DEps ε₁ ε₂ R[i]!
  -- Helper: extract opposite vertex `w` of `(u, v)` in a face `t` with `triEdge t slot = (u, v)`:
  have hopp : ∀ (t : ℕ × ℕ × ℕ) (slot a b : ℕ), slot < 3 → triEdge t slot = (a, b) →
      let w := triVert t ((slot + 2) % 3)
      (t = (a, b, w) ∨ t = (b, w, a) ∨ t = (w, a, b)) := by
    intro t slot a b hsl hte
    rcases (show slot = 0 ∨ slot = 1 ∨ slot = 2 by omega) with rfl | rfl | rfl <;>
      simp only [triEdge_eq, Prod.mk.injEq] at hte
    · exact Or.inl (Prod.ext hte.1 (Prod.ext hte.2 rfl))
    · exact Or.inr (Or.inr (Prod.ext rfl (Prod.ext hte.1 hte.2)))
    · exact Or.inr (Or.inl (Prod.ext hte.2 (Prod.ext rfl hte.1)))
  have huv_ne : u ≠ v := by
    have h1 := hopp st.faces[f]! e u v he hedge
    rcases h1 with h1 | h1 | h1 <;> rw [h1] at hsp
    · exact hsp.1
    · exact hsp.2.2.1
    · exact hsp.2.1
  have hrot_fin : ∀ (t : ℕ × ℕ × ℕ) (a b w : ℕ),
      (t = (a, b, w) ∨ t = (b, w, a) ∨ t = (w, a, b)) →
      t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S ∧
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
      lexPos2 (cross2DMax R[t.1]! R[t.2.1]! R[t.2.2]!) ∧
      (∀ m ∈ S, m ≠ t.1 → m ≠ t.2.1 → m ≠ t.2.2 →
        lexPos4 (orientMax R[t.1]! R[t.2.1]! R[t.2.2]! R[m]!)) →
      a ∈ S ∧ b ∈ S ∧ w ∈ S ∧ a ≠ b ∧ b ≠ w ∧ w ≠ a ∧
      0 < cross2D (P a) (P b) (P w) ∧
      (∀ m ∈ S, 0 ≤ det4Pt (L3 a) (L3 b) (L3 w) (L3 m)) ∧
      (faceConflicts R t r → det4Pt (L3 a) (L3 b) (L3 w) (L3 r) < 0) ∧
      (¬faceConflicts R t r → 0 < det4Pt (L3 a) (L3 b) (L3 w) (L3 r)) := by
    intro t a b w hor ⟨ha, hb, hw, h1, h2, h3, hlp, hlo⟩
    have hccw0 := (h2D _ _ _ (hV.2.2.1 _ ha) (hV.2.2.1 _ hb) (hV.2.2.1 _ hw) h1 h2 h3).2.mpr hlp
    have hdet0 : ∀ m ∈ S, 0 ≤ det4Pt (L3 t.1) (L3 t.2.1) (L3 t.2.2) (L3 m) := fun m hm ↦ by
      by_cases hv : m = t.1 ∨ m = t.2.1 ∨ m = t.2.2
      · rcases hv with rfl | rfl | rfl <;> (simp only [det4Pt_eq]; linarith)
      · push Not at hv
        exact ((h3D _ _ _ _ (hV.2.2.1 _ ha) (hV.2.2.1 _ hb) (hV.2.2.1 _ hw) (hV.2.2.1 _ hm)
          h1 h3.symm hv.1.symm h2 hv.2.1.symm hv.2.2.symm).2.mpr (hlo m hm hv.1 hv.2.1 hv.2.2)).le
    have hfin_ne : t.2.2 ≠ R.size := ne_of_lt (hV.2.2.1 _ hw)
    have h3r := h3D t.1 t.2.1 t.2.2 r (hV.2.2.1 _ ha) (hV.2.2.1 _ hb) (hV.2.2.1 _ hw) hr
      h1 h3.symm (fun h ↦ hrS (h ▸ ha)) h2 (fun h ↦ hrS (h ▸ hb)) (fun h ↦ hrS (h ▸ hw))
    have hc_r : faceConflicts R t r → det4Pt (L3 t.1) (L3 t.2.1) (L3 t.2.2) (L3 r) < 0 := by
      intro hc; simp only [faceConflicts_iff, hfin_ne, ↓reduceIte] at hc
      exact lt_of_le_of_ne (by by_contra hgt; push Not at hgt; exact hc (h3r.2.mp hgt)) h3r.1
    have hnc_r : ¬faceConflicts R t r → 0 < det4Pt (L3 t.1) (L3 t.2.1) (L3 t.2.2) (L3 r) := by
      intro hnc'; simp only [faceConflicts_iff, hfin_ne, ↓reduceIte, not_not] at hnc'
      exact h3r.2.mpr hnc'
    rcases hor with rfl | rfl | rfl
    · exact ⟨ha, hb, hw, h1, h2, h3, hccw0, hdet0, hc_r, hnc_r⟩
    · refine ⟨hw, ha, hb, h3, h1, h2, by rw [cross2D_cyc]; exact hccw0,
        fun m hm ↦ by rw [det4Pt_cyc2]; exact hdet0 m hm,
        fun hc ↦ by rw [det4Pt_cyc2]; exact hc_r hc,
        fun hnc' ↦ by rw [det4Pt_cyc2]; exact hnc_r hnc'⟩
    · refine ⟨hb, hw, ha, h2, h3, h1, by rw [← cross2D_cyc]; exact hccw0,
        fun m hm ↦ by rw [det4Pt_cyc1]; exact hdet0 m hm,
        fun hc ↦ by rw [det4Pt_cyc1]; exact hc_r hc,
        fun hnc' ↦ by rw [det4Pt_cyc1]; exact hnc_r hnc'⟩
  -- Case split on whether `f` and `f'` are finite or infinite!
  rcases hsp.2.2.2 with hfin | hinf <;> rcases hsp'.2.2.2 with hfin' | hinf'
  · -- Subcase 1: BOTH `f` and `f'` are finite (`triPlaneVal_pencil_finite`)!
    obtain ⟨huS, hvS, hwS, _, hvw, hwu, hccw1, hdet1, hconf1, _⟩ :=
      hrot_fin st.faces[f]! u v _ (hopp _ e u v he hedge)
        ⟨hfin.1, hfin.2.1, hfin.2.2.1, hsp.1, hsp.2.1, hsp.2.2.1, hfin.2.2.2.1, hfin.2.2.2.2⟩
    obtain ⟨_, _, hw'S, _, huw', hw'v, hccw2, hdet2, _, hnc2⟩ :=
      hrot_fin st.faces[f']! v u _ (hopp _ e' v u htw.2.2.1 hmatch)
        ⟨hfin'.1, hfin'.2.1, hfin'.2.2.1, hsp'.1, hsp'.2.1, hsp'.2.2.1, hfin'.2.2.2.1,
          hfin'.2.2.2.2⟩
    set w_in := triVert st.faces[f]! ((e + 2) % 3)
    set w_out := triVert st.faces[f']! ((e' + 2) % 3)
    have hu_lt := hV.2.2.1 u huS; have hv_lt := hV.2.2.1 v hvS
    have hw_ne_w' : w_in ≠ w_out := by
      intro heq
      have h1 := hopp st.faces[f]! e u v he hedge
      have h2 := hopp st.faces[f']! e' v u htw.2.2.1 hmatch
      have hccw2' : 0 < cross2D (P v) (P u) (P w_in) := by rw [heq]; exact hccw2
      have : cross2D (P v) (P u) (P w_in) = -cross2D (P u) (P v) (P w_in) := by
        simp only [cross2D_eq]; ring
      linarith
    have hloc : 0 < det4Pt (L3 u) (L3 v) (L3 w_in) (L3 w_out) := by
      have h3 := h3D u v w_in w_out hu_lt hv_lt (hV.2.2.1 _ hwS) (hV.2.2.1 _ hw'S)
        huv_ne hwu.symm huw' hvw hw'v.symm hw_ne_w'
      exact lt_of_le_of_ne (hdet1 w_out hw'S) h3.1.symm
    have hpen := fun m (hm : m ∈ S) ↦ triPlaneVal_pencil_finite hccw1 hccw2 hloc (hconf1 hconf)
      (hnc2 hnc) (hdet1 m hm) (hdet2 m hm)
    have hccw_uvr : 0 < cross2D (P u) (P v) (P r) := (hpen u huS).1
    have hur : u ≠ r := fun h ↦ hrS (h ▸ huS)
    have hvr : v ≠ r := fun h ↦ hrS (h ▸ hvS)
    refine ⟨huv_ne, hu_lt.le, hv_lt.le, by omega, fun _ ↦ huS, fun _ ↦ hvS, ?_⟩
    simp only [ValidSphereFace, newFace, hu_lt, hv_lt, and_self, ↓reduceIte]
    refine ⟨huv_ne, hvr, hur.symm, Or.inl ⟨Finset.mem_insert_of_mem huS,
      Finset.mem_insert_of_mem hvS, Finset.mem_insert_self r S,
      (h2D u v r hu_lt hv_lt hr huv_ne hvr hur.symm).2.mp hccw_uvr, fun m hm hmu hmv hmr ↦ ?_⟩⟩
    have hmS : m ∈ S := (Finset.mem_insert.mp hm).resolve_left hmr
    have h3 := h3D u v r m hu_lt hv_lt hr (hV.2.2.1 m hmS) huv_ne hur hmu.symm hvr hmv.symm hmr.symm
    exact h3.2.mp (lt_of_le_of_ne (hpen m hmS).2 h3.1.symm)
  · -- Subcase 2: `f` is finite and `f'` is infinite (`triPlaneVal_pencil_fin_inf`)!
    obtain ⟨huS, hvS, hwS, _, hvw, hwu, hccw1, hdet1, hconf1, _⟩ :=
      hrot_fin st.faces[f]! u v _ (hopp _ e u v he hedge)
        ⟨hfin.1, hfin.2.1, hfin.2.2.1, hsp.1, hsp.2.1, hsp.2.2.1, hfin.2.2.2.1, hfin.2.2.2.2⟩
    have hu_lt := hV.2.2.1 u huS; have hv_lt := hV.2.2.1 v hvS
    have he'0 : e' = 0 := by
      rcases (show e' = 0 ∨ e' = 1 ∨ e' = 2 by have := htw.2.2.1; omega) with hh | hh | hh
      · exact hh
      · rw [hh] at hmatch; simp only [triEdge_eq, hinf'.2.2.1, Prod.mk.injEq] at hmatch; omega
      · rw [hh] at hmatch; simp only [triEdge_eq, hinf'.2.2.1, Prod.mk.injEq] at hmatch; omega
    rw [he'0] at hmatch; simp only [triEdge_eq, Prod.mk.injEq] at hmatch
    have hur : u ≠ r := fun h ↦ hrS (h ▸ huS)
    have hvr : v ≠ r := fun h ↦ hrS (h ▸ hvS)
    have hnc' : ¬lexPos2 (cross2DMax R[v]! R[u]! R[r]!) := by
      simp only [faceConflicts_iff, hinf'.2.2.1, ↓reduceIte] at hnc
      rwa [hmatch.1, hmatch.2] at hnc
    have huvr_pos : 0 < cross2D (P u) (P v) (P r) := by
      have h2 := h2D v u r hv_lt hu_lt hr huv_ne.symm hur hvr.symm
      have hneg : cross2D (P v) (P u) (P r) < 0 :=
        lt_of_le_of_ne (by by_contra hgt; push Not at hgt; exact hnc' (h2.2.mp hgt)) h2.1
      have : cross2D (P u) (P v) (P r) = -cross2D (P v) (P u) (P r) := by
        simp only [cross2D_eq]; ring
      linarith
    have hm_hull : ∀ m ∈ S, 0 ≤ cross2D (P u) (P v) (P m) := fun m hm ↦ by
      by_cases hmv : m = u ∨ m = v
      · rcases hmv with rfl | rfl <;> (simp only [cross2D_eq]; linarith)
      · push Not at hmv
        have hsup := hinf'.2.2.2 m hm (by rw [hmatch.1]; exact hmv.2)
          (by rw [hmatch.2]; exact hmv.1)
        rw [hmatch.1, hmatch.2] at hsup
        exact ((h2D u v m hu_lt hv_lt (hV.2.2.1 m hm) huv_ne hmv.2.symm hmv.1).2.mpr hsup).le
    refine ⟨huv_ne, hu_lt.le, hv_lt.le, by omega, fun _ ↦ huS, fun _ ↦ hvS, ?_⟩
    simp only [ValidSphereFace, newFace, hu_lt, hv_lt, and_self, ↓reduceIte]
    refine ⟨huv_ne, hvr, hur.symm, Or.inl ⟨Finset.mem_insert_of_mem huS,
      Finset.mem_insert_of_mem hvS, Finset.mem_insert_self r S,
      (h2D u v r hu_lt hv_lt hr huv_ne hvr hur.symm).2.mp huvr_pos, fun m hm hmu hmv hmr ↦ ?_⟩⟩
    have hmS : m ∈ S := (Finset.mem_insert.mp hm).resolve_left hmr
    have hge := triPlaneVal_pencil_fin_inf (m := L3 m) hccw1 huvr_pos (hconf1 hconf)
      (hm_hull m hmS) (hdet1 m hmS)
    have h3 := h3D u v r m hu_lt hv_lt hr (hV.2.2.1 m hmS) huv_ne hur hmu.symm hvr hmv.symm hmr.symm
    exact h3.2.mp (lt_of_le_of_ne hge h3.1.symm)
  · -- Subcase 3: `f` is infinite and `f'` is finite (`triPlaneVal_pencil_inf_fin`)!
    obtain ⟨_, _, hw'S, _, huw', hw'v, hccw2, hdet2, _, hnc2⟩ :=
      hrot_fin st.faces[f']! v u _ (hopp _ e' v u htw.2.2.1 hmatch)
        ⟨hfin'.1, hfin'.2.1, hfin'.2.2.1, hsp'.1, hsp'.2.1, hsp'.2.2.1, hfin'.2.2.2.1,
          hfin'.2.2.2.2⟩
    have huS : u ∈ S := (hrot_fin st.faces[f']! v u _ (hopp _ e' v u htw.2.2.1 hmatch)
      ⟨hfin'.1, hfin'.2.1, hfin'.2.2.1, hsp'.1, hsp'.2.1, hsp'.2.2.1, hfin'.2.2.2.1,
        hfin'.2.2.2.2⟩).2.1
    have hvS : v ∈ S := (hrot_fin st.faces[f']! v u _ (hopp _ e' v u htw.2.2.1 hmatch)
      ⟨hfin'.1, hfin'.2.1, hfin'.2.2.1, hsp'.1, hsp'.2.1, hsp'.2.2.1, hfin'.2.2.2.1,
        hfin'.2.2.2.2⟩).1
    have hu_lt := hV.2.2.1 u huS; have hv_lt := hV.2.2.1 v hvS
    have he0 : e = 0 := by
      rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with hh | hh | hh
      · exact hh
      · rw [hh] at hedge; simp only [triEdge_eq, hinf.2.2.1, Prod.mk.injEq] at hedge; omega
      · rw [hh] at hedge; simp only [triEdge_eq, hinf.2.2.1, Prod.mk.injEq] at hedge; omega
    rw [he0] at hedge; simp only [triEdge_eq, Prod.mk.injEq] at hedge
    have hur : u ≠ r := fun h ↦ hrS (h ▸ huS)
    have hvr : v ≠ r := fun h ↦ hrS (h ▸ hvS)
    have hc' : lexPos2 (cross2DMax R[u]! R[v]! R[r]!) := by
      simp only [faceConflicts_iff, hinf.2.2.1, ↓reduceIte] at hconf
      rwa [hedge.1, hedge.2] at hconf
    have huvr_pos : 0 < cross2D (P u) (P v) (P r) :=
      (h2D u v r hu_lt hv_lt hr huv_ne hvr hur.symm).2.mpr hc'
    have hm_hull : ∀ m ∈ S, cross2D (P u) (P v) (P m) ≤ 0 := fun m hm ↦ by
      by_cases hmv : m = u ∨ m = v
      · rcases hmv with rfl | rfl <;> (simp only [cross2D_eq]; linarith)
      · push Not at hmv
        have hsup := hinf.2.2.2 m hm (by rw [hedge.1]; exact hmv.1) (by rw [hedge.2]; exact hmv.2)
        rw [hedge.1, hedge.2] at hsup
        have hp := (h2D v u m hv_lt hu_lt (hV.2.2.1 m hm) huv_ne.symm hmv.1.symm hmv.2).2.mpr hsup
        have : cross2D (P u) (P v) (P m) = -cross2D (P v) (P u) (P m) := by
          simp only [cross2D_eq]; ring
        linarith
    refine ⟨huv_ne, hu_lt.le, hv_lt.le, by omega, fun _ ↦ huS, fun _ ↦ hvS, ?_⟩
    simp only [ValidSphereFace, newFace, hu_lt, hv_lt, and_self, ↓reduceIte]
    refine ⟨huv_ne, hvr, hur.symm, Or.inl ⟨Finset.mem_insert_of_mem huS,
      Finset.mem_insert_of_mem hvS, Finset.mem_insert_self r S, hc', fun m hm hmu hmv hmr ↦ ?_⟩⟩
    have hmS : m ∈ S := (Finset.mem_insert.mp hm).resolve_left hmr
    have hge := triPlaneVal_pencil_inf_fin (m := L3 m) hccw2 huvr_pos (hnc2 hnc)
      (hm_hull m hmS) (hdet2 m hmS)
    have h3 := h3D u v r m hu_lt hv_lt hr (hV.2.2.1 m hmS) huv_ne hur hmu.symm hvr hmv.symm hmr.symm
    exact h3.2.mp (lt_of_le_of_ne hge h3.1.symm)
  · -- Subcase 4: BOTH `f` and `f'` are infinite (`infFace_radial_exit` or `infFace_radial_entry`)!
    have he12 : e = 1 ∨ e = 2 := by
      rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with hh | hh | hh
      · exfalso
        rw [hh] at hedge; simp only [triEdge_eq, Prod.mk.injEq] at hedge
        have hu_lt := hV.2.2.1 st.faces[f]!.1 hinf.1
        have hv_lt := hV.2.2.1 st.faces[f]!.2.1 hinf.2.1
        have he'0 : e' = 0 := by
          rcases (show e' = 0 ∨ e' = 1 ∨ e' = 2 by have := htw.2.2.1; omega) with h0 | h1 | h2
          · exact h0
          · rw [h1] at hmatch; simp only [triEdge_eq, hinf'.2.2.1, Prod.mk.injEq] at hmatch; omega
          · rw [h2] at hmatch; simp only [triEdge_eq, hinf'.2.2.1, Prod.mk.injEq] at hmatch; omega
        rw [he'0] at hmatch; simp only [triEdge_eq, Prod.mk.injEq] at hmatch
        obtain ⟨m, hmS, hm_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := {u, v}) (t := S) (lt_of_le_of_lt Finset.card_le_two (by have := hV.2.1; omega))
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm_not
        have hp1 := (h2D _ _ _ hv_lt hu_lt (hV.2.2.1 m hmS) hsp.1.symm
          (by rw [hedge.1]; exact Ne.symm hm_not.1) (by rw [hedge.2]; exact hm_not.2)).2.mpr
          (hinf.2.2.2 m hmS (by rw [hedge.1]; exact hm_not.1) (by rw [hedge.2]; exact hm_not.2))
        have hp2 := (h2D _ _ _ (hV.2.2.1 _ hinf'.2.1) (hV.2.2.1 _ hinf'.1) (hV.2.2.1 m hmS)
          hsp'.1.symm (by rw [hmatch.1]; exact Ne.symm hm_not.2)
          (by rw [hmatch.2]; exact hm_not.1)).2.mpr
          (hinf'.2.2.2 m hmS (by rw [hmatch.1]; exact hm_not.2) (by rw [hmatch.2]; exact hm_not.1))
        rw [hedge.1, hedge.2] at hp1; rw [hmatch.1, hmatch.2] at hp2
        have : cross2D (P v) (P u) (P m) = -cross2D (P u) (P v) (P m) := by
          simp only [cross2D_eq]; ring
        linarith
      · exact Or.inl hh
      · exact Or.inr hh
    rcases he12 with rfl | rfl
    · -- Exit side: `e = 1`, `f = (u_in, u, k)`, `edge = (u, k)`, `f' = (u, u_out, k)` (`e' = 2`):
      simp only [triEdge_eq, hinf.2.2.1, Prod.mk.injEq] at hedge
      have hv_k : v = R.size := hedge.2.symm
      have hu_eq : st.faces[f]!.2.1 = u := hedge.1
      have huS : u ∈ S := hu_eq ▸ hinf.2.1
      have hu_lt := hV.2.2.1 u huS
      have he'2 : e' = 2 := by
        rcases (show e' = 0 ∨ e' = 1 ∨ e' = 2 by have := htw.2.2.1; omega) with h0 | h1 | h2
        · rw [h0] at hmatch; simp only [triEdge_eq, Prod.mk.injEq] at hmatch
          have := hV.2.2.1 _ hinf'.1; omega
        · rw [h1] at hmatch; simp only [triEdge_eq, Prod.mk.injEq] at hmatch
          have := hV.2.2.1 _ hinf'.2.1; omega
        · exact h2
      rw [he'2] at hmatch; simp only [triEdge_eq, Prod.mk.injEq] at hmatch
      set u_in := st.faces[f]!.1
      set u_out := st.faces[f']!.2.1
      have huinS : u_in ∈ S := hinf.1
      have huoutS : u_out ∈ S := hinf'.2.1
      have huin_ne_u : u_in ≠ u := hu_eq ▸ hsp.1
      have hu_ne_uout : u ≠ u_out := hmatch.2 ▸ hsp'.1
      have huin_ne_uout : u_in ≠ u_out := by
        intro heq
        obtain ⟨m, hmS, hm_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := {u_in, u}) (t := S) (lt_of_le_of_lt Finset.card_le_two (by have := hV.2.1; omega))
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm_not
        have hp1 := (h2D _ _ _ hu_lt (hV.2.2.1 _ huinS) (hV.2.2.1 m hmS) huin_ne_u.symm
          (Ne.symm hm_not.1) hm_not.2).2.mpr
          (by have := hinf.2.2.2 m hmS hm_not.1 (hu_eq.symm ▸ hm_not.2); rwa [hu_eq] at this)
        have hp2 := (h2D _ _ _ (hV.2.2.1 _ huoutS) hu_lt (hV.2.2.1 m hmS) hu_ne_uout.symm
          (Ne.symm hm_not.2) (heq ▸ hm_not.1)).2.mpr
          (by have := hinf'.2.2.2 m hmS (hmatch.2.symm ▸ hm_not.2) (heq ▸ hm_not.1)
              rwa [hmatch.2] at this)
        rw [← heq] at hp2
        have : cross2D (P u) (P u_in) (P m) = -cross2D (P u_in) (P u) (P m) := by
          simp only [cross2D_eq]; ring
        linarith
      have hconv : cross2D (P u_in) (P u) (P u_out) < 0 := by
        have hp := (h2D _ _ _ hu_lt (hV.2.2.1 _ huinS) (hV.2.2.1 _ huoutS) huin_ne_u.symm
          huin_ne_uout hu_ne_uout.symm).2.mpr
          (by have := hinf.2.2.2 u_out huoutS huin_ne_uout.symm (hu_eq.symm ▸ hu_ne_uout.symm)
              rwa [hu_eq] at this)
        have : cross2D (P u_in) (P u) (P u_out) = -cross2D (P u) (P u_in) (P u_out) := by
          simp only [cross2D_eq]; ring
        linarith
      have hin : 0 < cross2D (P u_in) (P u) (P r) := by
        simp only [faceConflicts_iff, hinf.2.2.1, ↓reduceIte] at hconf
        rw [hu_eq] at hconf
        exact (h2D _ _ _ (hV.2.2.1 _ huinS) hu_lt hr huin_ne_u (fun h ↦ hrS (h ▸ huS))
          (fun h ↦ hrS (h.symm ▸ huinS))).2.mpr hconf
      have hout : cross2D (P u) (P u_out) (P r) < 0 := by
        simp only [faceConflicts_iff, hinf'.2.2.1, ↓reduceIte] at hnc
        rw [hmatch.2] at hnc
        have h2 := h2D u u_out r hu_lt (hV.2.2.1 _ huoutS) hr hu_ne_uout
          (fun h ↦ hrS (h ▸ huoutS)) (fun h ↦ hrS (h.symm ▸ huS))
        exact lt_of_le_of_ne (by by_contra hgt; push Not at hgt; exact hnc (h2.2.mp hgt)) h2.1
      have hm1 : ∀ m ∈ S, cross2D (P u_in) (P u) (P m) ≤ 0 := fun m hm ↦ by
        by_cases hmv : m = u_in ∨ m = u
        · rcases hmv with rfl | rfl <;> (simp only [cross2D_eq]; linarith)
        · push Not at hmv
          have hp := (h2D u u_in m hu_lt (hV.2.2.1 _ huinS) (hV.2.2.1 m hm) huin_ne_u.symm
            hmv.1.symm hmv.2).2.mpr
            (by have := hinf.2.2.2 m hm hmv.1 (hu_eq.symm ▸ hmv.2); rwa [hu_eq] at this)
          have : cross2D (P u_in) (P u) (P m) = -cross2D (P u) (P u_in) (P m) := by
            simp only [cross2D_eq]; ring
          linarith
      have hm2 : ∀ m ∈ S, cross2D (P u) (P u_out) (P m) ≤ 0 := fun m hm ↦ by
        by_cases hmv : m = u ∨ m = u_out
        · rcases hmv with rfl | rfl <;> (simp only [cross2D_eq]; linarith)
        · push Not at hmv
          have hp := (h2D u_out u m (hV.2.2.1 _ huoutS) hu_lt (hV.2.2.1 m hm) hu_ne_uout.symm
            hmv.1.symm hmv.2).2.mpr
            (by have := hinf'.2.2.2 m hm (hmatch.2.symm ▸ hmv.1) hmv.2; rwa [hmatch.2] at this)
          have : cross2D (P u) (P u_out) (P m) = -cross2D (P u_out) (P u) (P m) := by
            simp only [cross2D_eq]; ring
          linarith
      have hru : r ≠ u := fun h ↦ hrS (h ▸ huS)
      refine ⟨huv_ne, hu_lt.le, hv_k.le, by omega, fun _ ↦ huS, fun h ↦ by omega, ?_⟩
      simp only [ValidSphereFace, newFace, hv_k, lt_self_iff_false, and_false, ↓reduceIte]
      refine ⟨hru, ne_of_lt hu_lt, ne_of_gt hr, Or.inr ⟨Finset.mem_insert_self r S,
        Finset.mem_insert_of_mem huS, trivial, fun m hm hmr hmu ↦ ?_⟩⟩
      have hmS : m ∈ S := (Finset.mem_insert.mp hm).resolve_left hmr
      have hle := infFace_radial_exit hconv hin hout (hm1 m hmS) (hm2 m hmS)
      have h2 := h2D u r m hu_lt hr (hV.2.2.1 m hmS) hru.symm hmr.symm hmu
      have hpos : 0 < cross2D (P u) (P r) (P m) := by
        have : cross2D (P u) (P r) (P m) = -cross2D (P r) (P u) (P m) := by
          simp only [cross2D_eq]; ring
        exact lt_of_le_of_ne (by linarith) h2.1.symm
      exact h2.2.mp hpos
    · -- Entry side: `e = 2`, `f = (v, u_in, k)`, `edge = (k, v)`, `f' = (u_out, v, k)` (`e' = 1`):
      simp only [triEdge_eq, hinf.2.2.1, Prod.mk.injEq] at hedge
      have hu_k : u = R.size := hedge.1.symm
      have hv_eq : st.faces[f]!.1 = v := hedge.2
      have hvS : v ∈ S := hv_eq ▸ hinf.1
      have hv_lt := hV.2.2.1 v hvS
      have he'1 : e' = 1 := by
        rcases (show e' = 0 ∨ e' = 1 ∨ e' = 2 by have := htw.2.2.1; omega) with h0 | h1 | h2
        · rw [h0] at hmatch; simp only [triEdge_eq, Prod.mk.injEq] at hmatch
          have := hV.2.2.1 _ hinf'.2.1; omega
        · exact h1
        · rw [h2] at hmatch; simp only [triEdge_eq, Prod.mk.injEq] at hmatch
          have := hV.2.2.1 _ hinf'.1; omega
      rw [he'1] at hmatch; simp only [triEdge_eq, Prod.mk.injEq] at hmatch
      set u_in := st.faces[f]!.2.1
      set u_out := st.faces[f']!.1
      have huinS : u_in ∈ S := hinf.2.1
      have huoutS : u_out ∈ S := hinf'.1
      have hv_ne_uin : v ≠ u_in := hv_eq ▸ hsp.1
      have huout_ne_v : u_out ≠ v := hmatch.1 ▸ hsp'.1
      have huout_ne_uin : u_out ≠ u_in := by
        intro heq
        obtain ⟨m, hmS, hm_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := {v, u_in}) (t := S) (lt_of_le_of_lt Finset.card_le_two (by have := hV.2.1; omega))
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm_not
        have hp1 := (h2D _ _ _ (hV.2.2.1 _ huinS) hv_lt (hV.2.2.1 m hmS) hv_ne_uin.symm
          (Ne.symm hm_not.1) hm_not.2).2.mpr
          (by have := hinf.2.2.2 m hmS (hv_eq.symm ▸ hm_not.1) hm_not.2; rwa [hv_eq] at this)
        have hp2 := (h2D _ _ _ hv_lt (hV.2.2.1 _ huoutS) (hV.2.2.1 m hmS) huout_ne_v.symm
          (heq ▸ Ne.symm hm_not.2) hm_not.1).2.mpr
          (by have := hinf'.2.2.2 m hmS (heq ▸ hm_not.2) (hmatch.1.symm ▸ hm_not.1)
              rwa [hmatch.1] at this)
        rw [heq] at hp2
        have : cross2D (P u_in) (P v) (P m) = -cross2D (P v) (P u_in) (P m) := by
          simp only [cross2D_eq]; ring
        linarith
      have hconv : cross2D (P u_out) (P v) (P u_in) < 0 := by
        have hp := (h2D _ _ _ hv_lt (hV.2.2.1 _ huoutS) (hV.2.2.1 _ huinS) huout_ne_v.symm
          huout_ne_uin hv_ne_uin.symm).2.mpr
          (by have := hinf'.2.2.2 u_in huinS huout_ne_uin.symm (hmatch.1.symm ▸ hv_ne_uin.symm)
              rwa [hmatch.1] at this)
        have : cross2D (P u_out) (P v) (P u_in) = -cross2D (P v) (P u_out) (P u_in) := by
          simp only [cross2D_eq]; ring
        linarith
      have hout : cross2D (P u_out) (P v) (P r) < 0 := by
        simp only [faceConflicts_iff, hinf'.2.2.1, ↓reduceIte] at hnc
        rw [hmatch.1] at hnc
        have h2 := h2D u_out v r (hV.2.2.1 _ huoutS) hv_lt hr huout_ne_v
          (fun h ↦ hrS (h ▸ hvS)) (fun h ↦ hrS (h.symm ▸ huoutS))
        exact lt_of_le_of_ne (by by_contra hgt; push Not at hgt; exact hnc (h2.2.mp hgt)) h2.1
      have hin : 0 < cross2D (P v) (P u_in) (P r) := by
        simp only [faceConflicts_iff, hinf.2.2.1, ↓reduceIte] at hconf
        rw [hv_eq] at hconf
        exact (h2D _ _ _ hv_lt (hV.2.2.1 _ huinS) hr hv_ne_uin (fun h ↦ hrS (h ▸ huinS))
          (fun h ↦ hrS (h.symm ▸ hvS))).2.mpr hconf
      have hm1 : ∀ m ∈ S, cross2D (P u_out) (P v) (P m) ≤ 0 := fun m hm ↦ by
        by_cases hmv : m = u_out ∨ m = v
        · rcases hmv with rfl | rfl <;> (simp only [cross2D_eq]; linarith)
        · push Not at hmv
          have hp := (h2D v u_out m hv_lt (hV.2.2.1 _ huoutS) (hV.2.2.1 m hm) huout_ne_v.symm
            hmv.1.symm hmv.2).2.mpr
            (by have := hinf'.2.2.2 m hm hmv.1 (hmatch.1.symm ▸ hmv.2); rwa [hmatch.1] at this)
          have : cross2D (P u_out) (P v) (P m) = -cross2D (P v) (P u_out) (P m) := by
            simp only [cross2D_eq]; ring
          linarith
      have hm2 : ∀ m ∈ S, cross2D (P v) (P u_in) (P m) ≤ 0 := fun m hm ↦ by
        by_cases hmv : m = v ∨ m = u_in
        · rcases hmv with rfl | rfl <;> (simp only [cross2D_eq]; linarith)
        · push Not at hmv
          have hp := (h2D u_in v m (hV.2.2.1 _ huinS) hv_lt (hV.2.2.1 m hm) hv_ne_uin.symm
            hmv.1.symm hmv.2).2.mpr
            (by have := hinf.2.2.2 m hm (hv_eq.symm ▸ hmv.1) hmv.2; rwa [hv_eq] at this)
          have : cross2D (P v) (P u_in) (P m) = -cross2D (P u_in) (P v) (P m) := by
            simp only [cross2D_eq]; ring
          linarith
      have hvr : v ≠ r := fun h ↦ hrS (h ▸ hvS)
      refine ⟨huv_ne, hu_k.le, hv_lt.le, by omega, fun h ↦ by omega, fun _ ↦ hvS, ?_⟩
      simp only [ValidSphereFace, newFace, hu_k, lt_self_iff_false, false_and,
        ne_of_lt hv_lt, ↓reduceIte]
      refine ⟨hvr, ne_of_lt hr, ne_of_gt hv_lt, Or.inr ⟨Finset.mem_insert_of_mem hvS,
        Finset.mem_insert_self r S, trivial, fun m hm hmv hmr ↦ ?_⟩⟩
      have hmS : m ∈ S := (Finset.mem_insert.mp hm).resolve_left hmr
      have hle := infFace_radial_entry hconv hout hin (hm1 m hmS) (hm2 m hmS)
      have h2 := h2D r v m hr hv_lt (hV.2.2.1 m hmS) hvr.symm hmv.symm hmr
      have hpos : 0 < cross2D (P r) (P v) (P m) := by
        have : cross2D (P r) (P v) (P m) = -cross2D (P v) (P r) (P m) := by
          simp only [cross2D_eq]; ring
        exact lt_of_le_of_ne (by linarith) h2.1.symm
      exact h2.2.mp hpos

/-! ### Section 2: Uniqueness of incoming/outgoing horizon edges, balance & single-cycle theorem -/

/-- **Uniqueness of incoming and outgoing horizon edges (`horizon_edge_unique_in_out`)**:
At every vertex `x ≤ R.size`, there is at most one `u` with `IsHorizonEdge R st r u x` and at
most one `v` with `IsHorizonEdge R st r x v`. -/
theorem horizon_edge_unique_in_out {R : Array Point2D} {S : Finset ℕ} {st : SphereTri}
    (hV : SphereTriValid R S st) {r : ℕ} (hr : r < R.size) (hrS : r ∉ S) :
    (∀ u₁ u₂ v, IsHorizonEdge R st r u₁ v → IsHorizonEdge R st r u₂ v → u₁ = u₂) ∧
    (∀ u v₁ v₂, IsHorizonEdge R st r u v₁ → IsHorizonEdge R st r u v₂ → v₁ = v₂) := by
  obtain ⟨ε₁, ε₂, _, _, _, _, h2D, h3D⟩ :=
    exists_eps_realizing_lex R (fun i j hi hj hne ↦ maximalChain_x_inj hV.1 hi hj hne) one_pos
  let P : ℕ → Point2D := fun i ↦ dual2DEps ε₁ R[i]!
  let L3 : ℕ → Point2D × ℝ := fun i ↦ lift3DEps ε₁ ε₂ R[i]!
  constructor
  · intro u₁ u₂ v h1 h2
    by_contra hne
    obtain ⟨hne1, hu1le, hvle, hnot1, hu1S, hvS, hvf1⟩ := horizon_newFace_valid hV hr hrS h1
    obtain ⟨hne2, hu2le, _, hnot2, hu2S, _, hvf2⟩ := horizon_newFace_valid hV hr hrS h2
    by_cases hvk : v = R.size
    · -- Both `u₁, u₂ < R.size`; `newFace = (r, u₁, k)` and `(r, u₂, k)`!
      have hu1lt : u₁ < R.size := by omega
      have hu2lt : u₂ < R.size := by omega
      simp only [ValidSphereFace, newFace, hvk, lt_self_iff_false, and_false,
        ↓reduceIte] at hvf1 hvf2
      have hi1 := hvf1.2.2.2.resolve_left (fun h ↦ by
        rcases Finset.mem_insert.mp h.2.2.1 with h' | h'
        · omega
        · have := hV.2.2.1 _ h'; omega)
      have hi2 := hvf2.2.2.2.resolve_left (fun h ↦ by
        rcases Finset.mem_insert.mp h.2.2.1 with h' | h'
        · omega
        · have := hV.2.2.1 _ h'; omega)
      have hp1 := (h2D u₁ r u₂ hu1lt hr hu2lt (fun h ↦ hrS (h ▸ hu1S hu1lt))
        (fun h ↦ hrS (h.symm ▸ hu2S hu2lt)) (Ne.symm hne)).2.mpr
        (hi1.2.2.2 u₂ (Finset.mem_insert_of_mem (hu2S hu2lt))
          (fun h ↦ hrS (h ▸ hu2S hu2lt)) (Ne.symm hne))
      have hp2 := (h2D u₂ r u₁ hu2lt hr hu1lt (fun h ↦ hrS (h ▸ hu2S hu2lt))
        (fun h ↦ hrS (h.symm ▸ hu1S hu1lt)) hne).2.mpr
        (hi2.2.2.2 u₁ (Finset.mem_insert_of_mem (hu1S hu1lt)) (fun h ↦ hrS (h ▸ hu1S hu1lt)) hne)
      have : cross2D (P u₁) (P r) (P u₂) = -cross2D (P u₂) (P r) (P u₁) := by
        simp only [cross2D_eq]; ring
      linarith
    · have hvlt : v < R.size := by omega
      by_cases hu1k : u₁ = R.size
      · have hu2lt : u₂ < R.size := by omega
        simp only [ValidSphereFace, newFace, hu1k, lt_self_iff_false, false_and, hvk,
          ↓reduceIte] at hvf1
        simp only [ValidSphereFace, newFace, hu2lt, hvlt, and_self, ↓reduceIte] at hvf2
        have hi1 := hvf1.2.2.2.resolve_left (fun h ↦ by
          rcases Finset.mem_insert.mp h.2.2.1 with h' | h'
          · omega
          · have := hV.2.2.1 _ h'; omega)
        have hf2 := hvf2.2.2.2.resolve_right (fun h ↦ by omega)
        have hp1 := (h2D r v u₂ hr hvlt hu2lt (fun h ↦ hrS (h ▸ hvS hvlt)) hne2.symm
          (fun h ↦ hrS (h ▸ hu2S hu2lt))).2.mpr
          (hi1.2.2.2 u₂ (Finset.mem_insert_of_mem (hu2S hu2lt)) hne2
            (fun h ↦ hrS (h ▸ hu2S hu2lt)))
        have hp2 := (h2D u₂ v r hu2lt hvlt hr hne2 (fun h ↦ hrS (h ▸ hvS hvlt))
          (fun h ↦ hrS (h.symm ▸ hu2S hu2lt))).2.mpr hf2.2.2.2.1
        have : cross2D (P r) (P v) (P u₂) = -cross2D (P u₂) (P v) (P r) := by
          simp only [cross2D_eq]; ring
        linarith
      · by_cases hu2k : u₂ = R.size
        · have hu1lt : u₁ < R.size := by omega
          simp only [ValidSphereFace, newFace, hu2k, lt_self_iff_false, false_and, hvk,
            ↓reduceIte] at hvf2
          simp only [ValidSphereFace, newFace, hu1lt, hvlt, and_self, ↓reduceIte] at hvf1
          have hi2 := hvf2.2.2.2.resolve_left (fun h ↦ by
            rcases Finset.mem_insert.mp h.2.2.1 with h' | h'
            · omega
            · have := hV.2.2.1 _ h'; omega)
          have hf1 := hvf1.2.2.2.resolve_right (fun h ↦ by omega)
          have hp2 := (h2D r v u₁ hr hvlt hu1lt (fun h ↦ hrS (h ▸ hvS hvlt)) hne1.symm
            (fun h ↦ hrS (h ▸ hu1S hu1lt))).2.mpr
            (hi2.2.2.2 u₁ (Finset.mem_insert_of_mem (hu1S hu1lt)) hne1
              (fun h ↦ hrS (h ▸ hu1S hu1lt)))
          have hp1 := (h2D u₁ v r hu1lt hvlt hr hne1 (fun h ↦ hrS (h ▸ hvS hvlt))
            (fun h ↦ hrS (h.symm ▸ hu1S hu1lt))).2.mpr hf1.2.2.2.1
          have : cross2D (P r) (P v) (P u₁) = -cross2D (P u₁) (P v) (P r) := by
            simp only [cross2D_eq]; ring
          linarith
        · have hu1lt : u₁ < R.size := by omega
          have hu2lt : u₂ < R.size := by omega
          simp only [ValidSphereFace, newFace, hu1lt, hu2lt, hvlt, and_self,
            ↓reduceIte] at hvf1 hvf2
          have hf1 := hvf1.2.2.2.resolve_right (fun h ↦ by omega)
          have hf2 := hvf2.2.2.2.resolve_right (fun h ↦ by omega)
          have hd1 := (h3D u₁ v r u₂ hu1lt hvlt hr hu2lt hne1 (fun h ↦ hrS (h ▸ hu1S hu1lt)) hne
            (fun h ↦ hrS (h ▸ hvS hvlt)) hne2.symm (fun h ↦ hrS (h.symm ▸ hu2S hu2lt))).2.mpr
            (hf1.2.2.2.2 u₂ (Finset.mem_insert_of_mem (hu2S hu2lt)) (Ne.symm hne) hne2
              (fun h ↦ hrS (h ▸ hu2S hu2lt)))
          have hd2 := (h3D u₂ v r u₁ hu2lt hvlt hr hu1lt hne2 (fun h ↦ hrS (h ▸ hu2S hu2lt))
            (Ne.symm hne) (fun h ↦ hrS (h ▸ hvS hvlt)) hne1.symm
            (fun h ↦ hrS (h.symm ▸ hu1S hu1lt))).2.mpr
            (hf2.2.2.2.2 u₁ (Finset.mem_insert_of_mem (hu1S hu1lt)) hne hne1
              (fun h ↦ hrS (h ▸ hu1S hu1lt)))
          have : det4Pt (L3 u₁) (L3 v) (L3 r) (L3 u₂) = -det4Pt (L3 u₂) (L3 v) (L3 r) (L3 u₁) := by
            simp only [det4Pt_eq]; ring
          linarith
  · intro u v₁ v₂ h1 h2
    by_contra hne
    obtain ⟨hne1, hule, hv1le, hnot1, huS, hv1S, hvf1⟩ := horizon_newFace_valid hV hr hrS h1
    obtain ⟨hne2, _, hv2le, hnot2, _, hv2S, hvf2⟩ := horizon_newFace_valid hV hr hrS h2
    by_cases huk : u = R.size
    · have hv1lt : v₁ < R.size := by omega
      have hv2lt : v₂ < R.size := by omega
      simp only [ValidSphereFace, newFace, huk, lt_self_iff_false, false_and,
        ne_of_lt hv1lt, ne_of_lt hv2lt, ↓reduceIte] at hvf1 hvf2
      have hi1 := hvf1.2.2.2.resolve_left (fun h ↦ by
        rcases Finset.mem_insert.mp h.2.2.1 with h' | h'
        · omega
        · have := hV.2.2.1 _ h'; omega)
      have hi2 := hvf2.2.2.2.resolve_left (fun h ↦ by
        rcases Finset.mem_insert.mp h.2.2.1 with h' | h'
        · omega
        · have := hV.2.2.1 _ h'; omega)
      have hp1 := (h2D r v₁ v₂ hr hv1lt hv2lt (fun h ↦ hrS (h.symm ▸ hv1S hv1lt)) hne
        (fun h ↦ hrS (h ▸ hv2S hv2lt))).2.mpr
        (hi1.2.2.2 v₂ (Finset.mem_insert_of_mem (hv2S hv2lt)) (Ne.symm hne)
          (fun h ↦ hrS (h ▸ hv2S hv2lt)))
      have hp2 := (h2D r v₂ v₁ hr hv2lt hv1lt (fun h ↦ hrS (h.symm ▸ hv2S hv2lt)) (Ne.symm hne)
        (fun h ↦ hrS (h ▸ hv1S hv1lt))).2.mpr
        (hi2.2.2.2 v₁ (Finset.mem_insert_of_mem (hv1S hv1lt)) hne
          (fun h ↦ hrS (h ▸ hv1S hv1lt)))
      have : cross2D (P r) (P v₁) (P v₂) = -cross2D (P r) (P v₂) (P v₁) := by
        simp only [cross2D_eq]; ring
      linarith
    · have hult : u < R.size := by omega
      by_cases hv1k : v₁ = R.size
      · have hv2lt : v₂ < R.size := by omega
        simp only [ValidSphereFace, newFace, hv1k, lt_self_iff_false, and_false, ↓reduceIte] at hvf1
        simp only [ValidSphereFace, newFace, hult, hv2lt, and_self, ↓reduceIte] at hvf2
        have hi1 := hvf1.2.2.2.resolve_left (fun h ↦ by
          rcases Finset.mem_insert.mp h.2.2.1 with h' | h'
          · omega
          · have := hV.2.2.1 _ h'; omega)
        have hf2 := hvf2.2.2.2.resolve_right (fun h ↦ by omega)
        have hp1 := (h2D u r v₂ hult hr hv2lt (fun h ↦ hrS (h ▸ huS hult))
          (fun h ↦ hrS (h.symm ▸ hv2S hv2lt)) hne2.symm).2.mpr
          (hi1.2.2.2 v₂ (Finset.mem_insert_of_mem (hv2S hv2lt))
            (fun h ↦ hrS (h ▸ hv2S hv2lt)) hne2.symm)
        have hp2 := (h2D u v₂ r hult hv2lt hr hne2 (fun h ↦ hrS (h ▸ hv2S hv2lt))
          (fun h ↦ hrS (h.symm ▸ huS hult))).2.mpr hf2.2.2.2.1
        have : cross2D (P u) (P r) (P v₂) = -cross2D (P u) (P v₂) (P r) := by
          simp only [cross2D_eq]; ring
        linarith
      · by_cases hv2k : v₂ = R.size
        · have hv1lt : v₁ < R.size := by omega
          simp only [ValidSphereFace, newFace, hv2k, lt_self_iff_false, and_false,
            ↓reduceIte] at hvf2
          simp only [ValidSphereFace, newFace, hult, hv1lt, and_self, ↓reduceIte] at hvf1
          have hi2 := hvf2.2.2.2.resolve_left (fun h ↦ by
            rcases Finset.mem_insert.mp h.2.2.1 with h' | h'
            · omega
            · have := hV.2.2.1 _ h'; omega)
          have hf1 := hvf1.2.2.2.resolve_right (fun h ↦ by omega)
          have hp2 := (h2D u r v₁ hult hr hv1lt (fun h ↦ hrS (h ▸ huS hult))
            (fun h ↦ hrS (h.symm ▸ hv1S hv1lt)) hne1.symm).2.mpr
            (hi2.2.2.2 v₁ (Finset.mem_insert_of_mem (hv1S hv1lt))
              (fun h ↦ hrS (h ▸ hv1S hv1lt)) hne1.symm)
          have hp1 := (h2D u v₁ r hult hv1lt hr hne1 (fun h ↦ hrS (h ▸ hv1S hv1lt))
            (fun h ↦ hrS (h.symm ▸ huS hult))).2.mpr hf1.2.2.2.1
          have : cross2D (P u) (P r) (P v₁) = -cross2D (P u) (P v₁) (P r) := by
            simp only [cross2D_eq]; ring
          linarith
        · have hv1lt : v₁ < R.size := by omega
          have hv2lt : v₂ < R.size := by omega
          simp only [ValidSphereFace, newFace, hult, hv1lt, hv2lt, and_self,
            ↓reduceIte] at hvf1 hvf2
          have hf1 := hvf1.2.2.2.resolve_right (fun h ↦ by omega)
          have hf2 := hvf2.2.2.2.resolve_right (fun h ↦ by omega)
          have hd1 := (h3D u v₁ r v₂ hult hv1lt hr hv2lt hne1 (fun h ↦ hrS (h ▸ huS hult)) hne2
            (fun h ↦ hrS (h ▸ hv1S hv1lt)) hne (fun h ↦ hrS (h.symm ▸ hv2S hv2lt))).2.mpr
            (hf1.2.2.2.2 v₂ (Finset.mem_insert_of_mem (hv2S hv2lt)) hne2.symm (Ne.symm hne)
              (fun h ↦ hrS (h ▸ hv2S hv2lt)))
          have hd2 := (h3D u v₂ r v₁ hult hv2lt hr hv1lt hne2 (fun h ↦ hrS (h ▸ huS hult)) hne1
            (fun h ↦ hrS (h ▸ hv2S hv2lt)) (Ne.symm hne) (fun h ↦ hrS (h.symm ▸ hv1S hv1lt))).2.mpr
            (hf2.2.2.2.2 v₁ (Finset.mem_insert_of_mem (hv1S hv1lt)) hne1.symm hne
              (fun h ↦ hrS (h ▸ hv1S hv1lt)))
          have : det4Pt (L3 u) (L3 v₁) (L3 r) (L3 v₂) = -det4Pt (L3 u) (L3 v₂) (L3 r) (L3 v₁) := by
            simp only [det4Pt_eq]; ring
          linarith

/-- A nonempty subset `C ⊆ aliveFaceSet st` of conflicting faces closed under conflicting twins. -/
@[expose] def IsCavityComp (R : Array Point2D) (st : SphereTri) (r : ℕ) (C : Finset ℕ) : Prop :=
  C.Nonempty ∧ C ⊆ aliveFaceSet st ∧
  (∀ f ∈ C, faceConflicts R st.faces[f]! r) ∧
  (∀ f ∈ C, ∀ e < 3, (st.twins[3 * f + e]!).1 ∉ C →
    ¬faceConflicts R st.faces[(st.twins[3 * f + e]!).1]! r)

/-- Directed horizon edges `(u, v)` exiting a cavity component `C` into non-cavity twins. -/
@[expose] noncomputable def cavityHorizon (st : SphereTri) (C : Finset ℕ) : Finset (ℕ × ℕ) :=
  (@Finset.filter (ℕ × ℕ) (fun p ↦ (st.twins[3 * p.1 + p.2]!).1 ∉ C) (Classical.decPred _)
    (C ×ˢ Finset.range 3)).image (fun p ↦ triEdge st.faces[p.1]! p.2)

/-- Image formula for `cavityHorizon st C`. -/
theorem cavityHorizon_eq (st : SphereTri) (C : Finset ℕ) :
    cavityHorizon st C =
      (@Finset.filter (ℕ × ℕ) (fun p ↦ (st.twins[3 * p.1 + p.2]!).1 ∉ C) (Classical.decPred _)
        (C ×ˢ Finset.range 3)).image (fun p ↦ triEdge st.faces[p.1]! p.2) := rfl

/-- Every edge of `cavityHorizon st C` satisfies `IsHorizonEdge`. -/
theorem mem_cavityHorizon_imp_isHorizonEdge {R : Array Point2D} {st : SphereTri} {r : ℕ}
    {C : Finset ℕ} (hC : IsCavityComp R st r C) {u v : ℕ} (h : (u, v) ∈ cavityHorizon st C) :
    IsHorizonEdge R st r u v := by
  classical
  simp only [cavityHorizon, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range] at h
  obtain ⟨⟨f, e⟩, ⟨⟨hfC, he⟩, hout⟩, heq⟩ := h
  exact ⟨f, hC.2.1 hfC, e, he, hC.2.2.1 f hfC, hC.2.2.2 f hfC e he hout, heq⟩

/-- **Nonemptiness and exact in-degree = out-degree balance on `cavityHorizon st C`**:
For every `IsCavityComp R st r C`, `cavityHorizon st C` is nonempty and every vertex `x` has the
same number of incoming and outgoing edges in `cavityHorizon st C` (at most 1 each). -/
theorem cavity_horizon_balanced_nonempty {R : Array Point2D} {S : Finset ℕ} {st : SphereTri}
    (hV : SphereTriValid R S st) {r : ℕ} (hr : r < R.size) (hrS : r ∉ S)
    {C : Finset ℕ} (hC : IsCavityComp R st r C) :
    (cavityHorizon st C).Nonempty ∧
    (∀ x, (∃ u, (u, x) ∈ cavityHorizon st C) ↔ (∃ v, (x, v) ∈ cavityHorizon st C)) := by
  classical
  -- Step 1: Nonemptiness via `sphereTriValid_exists_nonconflict_inf` + `DualConnected st`:
  have hne : (cavityHorizon st C).Nonempty := by
    obtain ⟨f_out, hf_out_inf, hf_out_nc⟩ := sphereTriValid_exists_nonconflict_inf hV hr hrS
    have hf_out_al : f_out ∈ aliveFaceSet st := (Finset.mem_filter.mp hf_out_inf).1
    have hf_out_notC : f_out ∉ C := fun h ↦ hf_out_nc (hC.2.2.1 f_out h)
    obtain ⟨f_in, hf_in⟩ := hC.1
    have hf_in_al := hC.2.1 hf_in
    have hpath := hV.2.2.2.2.2.2.2.2.2.2 f_in
      (Finset.mem_range.mp (Finset.mem_filter.mp hf_in_al).1) (Finset.mem_filter.mp hf_in_al).2
      f_out (Finset.mem_range.mp (Finset.mem_filter.mp hf_out_al).1)
      (Finset.mem_filter.mp hf_out_al).2
    -- Induction on `ReflTransGen (TwinAdj st) a b`:
    have hex_step : ∀ a b, Relation.ReflTransGen (TwinAdj st) a b → a ∈ C → b ∉ C →
        ∃ f ∈ C, ∃ e < 3, (st.twins[3 * f + e]!).1 ∉ C := by
      intro a b hp
      induction hp with
      | refl => intro ha hna; exact (hna ha).elim
      | @tail b c _ hstep ih =>
        intro ha hnc
        by_cases hb : b ∈ C
        · obtain ⟨_, _, _, _, e, he, htw⟩ := hstep
          exact ⟨b, hb, e, he, htw.symm ▸ hnc⟩
        · exact ih ha hb
    obtain ⟨f, hfC, e, he, hout⟩ := hex_step f_in f_out hpath hf_in hf_out_notC
    refine ⟨triEdge st.faces[f]! e, ?_⟩
    simp only [cavityHorizon, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    exact ⟨(f, e), ⟨⟨hfC, he⟩, hout⟩, rfl⟩
  -- Step 2: Balance via signed sum over `C × {0, 1, 2}`:
  set slots := C ×ˢ Finset.range 3
  set Hslots := slots.filter (fun p ↦ (st.twins[3 * p.1 + p.2]!).1 ∉ C)
  set Islots := slots.filter (fun p ↦ (st.twins[3 * p.1 + p.2]!).1 ∈ C)
  -- Injectivity of `triEdge` on `Hslots`:
  have hH_inj : Set.InjOn (fun p : ℕ × ℕ ↦ triEdge st.faces[p.1]! p.2) (Hslots : Set (ℕ × ℕ)) := by
    intro ⟨f₁, e₁⟩ h1 ⟨f₂, e₂⟩ h2 heq
    simp only [Finset.mem_coe, Hslots, slots, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at h1 h2
    have htw1 := hV.2.2.2.2.2.2.2.2.1 f₁
      (Finset.mem_range.mp (Finset.mem_filter.mp (hC.2.1 h1.1.1)).1)
      (Finset.mem_filter.mp (hC.2.1 h1.1.1)).2 e₁ h1.1.2
    have htw2 := hV.2.2.2.2.2.2.2.2.1 f₂
      (Finset.mem_range.mp (Finset.mem_filter.mp (hC.2.1 h2.1.1)).1)
      (Finset.mem_filter.mp (hC.2.1 h2.1.1)).2 e₂ h2.1.2
    -- Wait: two distinct alive faces CANNOT share the same directed edge `(u, v)` (else both
    -- `newFace`s would be identical — wait, even simpler: prove directly from `st`!).
    -- Actually, if `f₁ ≠ f₂` both had directed edge `(u, v)`, then `f₁` and `f₂` are BOTH in `C`
    -- with `f'₁, f'₂ ∉ C`: wait, `f'₁` and `f'₂` are valid faces with edge `(v, u)` — can two
    -- distinct alive faces of `st` share the same directed edge `(u, v)`?!
    -- NO! By `det4Pt u v w₁ w₂ = -det4Pt u v w₂ w₁` or `cross2D u v w`!
    by_contra hne_p
    have hfne : f₁ ≠ f₂ := by
      intro hfeq; subst hfeq
      have hsp := hV.2.2.2.2.2.2.1 f₁ (Finset.mem_range.mp (Finset.mem_filter.mp
        (hC.2.1 h1.1.1)).1) (Finset.mem_filter.mp (hC.2.1 h1.1.1)).2
      have h1' := triEdge_eq_triVert st.faces[f₁]! h1.1.2
      have h2' := triEdge_eq_triVert st.faces[f₁]! h2.1.2
      dsimp only at heq
      rw [h1', h2', Prod.mk.injEq] at heq
      exact hne_p (Prod.ext rfl (triVert_inj hsp.1 hsp.2.1 hsp.2.2.1 h1.1.2 h2.1.2 heq.1))
    -- Two distinct alive faces `f₁ ≠ f₂` of `SphereTriValid` cannot share the same directed edge!
    obtain ⟨ε₁, ε₂, _, _, _, _, h2D, h3D⟩ :=
      exists_eps_realizing_lex R (fun i j hi hj hne ↦ maximalChain_x_inj hV.1 hi hj hne) one_pos
    let P : ℕ → Point2D := fun i ↦ dual2DEps ε₁ R[i]!
    let L3 : ℕ → Point2D × ℝ := fun i ↦ lift3DEps ε₁ ε₂ R[i]!
    have hsp1 := hV.2.2.2.2.2.2.1 f₁ (Finset.mem_range.mp (Finset.mem_filter.mp
      (hC.2.1 h1.1.1)).1) (Finset.mem_filter.mp (hC.2.1 h1.1.1)).2
    have hsp2 := hV.2.2.2.2.2.2.1 f₂ (Finset.mem_range.mp (Finset.mem_filter.mp
      (hC.2.1 h2.1.1)).1) (Finset.mem_filter.mp (hC.2.1 h2.1.1)).2
    have hncyc := hV.2.2.2.2.2.2.2.1 f₁ (Finset.mem_range.mp (Finset.mem_filter.mp
      (hC.2.1 h1.1.1)).1) f₂ (Finset.mem_range.mp (Finset.mem_filter.mp (hC.2.1 h2.1.1)).1)
      (Finset.mem_filter.mp (hC.2.1 h1.1.1)).2 (Finset.mem_filter.mp (hC.2.1 h2.1.1)).2 hfne
    set u := (triEdge st.faces[f₁]! e₁).1
    set v := (triEdge st.faces[f₁]! e₁).2
    have he1' : triEdge st.faces[f₁]! e₁ = (u, v) := rfl
    have he2' : triEdge st.faces[f₂]! e₂ = (u, v) := heq.symm
    have hrot : ∀ (t : ℕ × ℕ × ℕ) (slot : ℕ), slot < 3 → triEdge t slot = (u, v) →
        t = (u, v, triVert t ((slot + 2) % 3)) ∨
        t = (v, triVert t ((slot + 2) % 3), u) ∨
        t = (triVert t ((slot + 2) % 3), u, v) := fun t slot hsl hte ↦ by
      rcases (show slot = 0 ∨ slot = 1 ∨ slot = 2 by omega) with rfl | rfl | rfl <;>
        simp only [triEdge_eq, Prod.mk.injEq] at hte
      · exact Or.inl (Prod.ext hte.1 (Prod.ext hte.2 rfl))
      · exact Or.inr (Or.inr (Prod.ext rfl (Prod.ext hte.1 hte.2)))
      · exact Or.inr (Or.inl (Prod.ext hte.2 (Prod.ext rfl hte.1)))
    have h1r := hrot _ e₁ h1.1.2 he1'
    have h2r := hrot _ e₂ h2.1.2 he2'
    set w₁ := triVert st.faces[f₁]! ((e₁ + 2) % 3)
    set w₂ := triVert st.faces[f₂]! ((e₂ + 2) % 3)
    have hw_ne : w₁ ≠ w₂ := by
      intro hweq; rw [hweq] at h1r
      rcases h1r with h1r | h1r | h1r <;> rcases h2r with h2r | h2r | h2r <;>
        rw [h1r, h2r] at hncyc <;>
        exact hncyc (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
          exact Or.inr (Or.inr rfl))
    rcases hsp1.2.2.2 with hfin1 | hinf1 <;> rcases hsp2.2.2.2 with hfin2 | hinf2
    · -- Both finite: `det4Pt u v w₁ w₂ > 0` AND `det4Pt u v w₂ w₁ > 0`!
      have hget : ∀ (t : ℕ × ℕ × ℕ) (w : ℕ),
          (t = (u, v, w) ∨ t = (v, w, u) ∨ t = (w, u, v)) →
          (t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S ∧ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
            ∀ m ∈ S, m ≠ t.1 → m ≠ t.2.1 → m ≠ t.2.2 →
              lexPos4 (orientMax R[t.1]! R[t.2.1]! R[t.2.2]! R[m]!)) →
          u ∈ S ∧ v ∈ S ∧ w ∈ S ∧ u ≠ v ∧ v ≠ w ∧ w ≠ u ∧
          ∀ m ∈ S, m ≠ u → m ≠ v → m ≠ w → 0 < det4Pt (L3 u) (L3 v) (L3 w) (L3 m) := by
        intro t w hor ⟨ha, hb, hc, h1', h2', h3', hlo⟩
        have hpos : ∀ m ∈ S, m ≠ t.1 → m ≠ t.2.1 → m ≠ t.2.2 →
            0 < det4Pt (L3 t.1) (L3 t.2.1) (L3 t.2.2) (L3 m) := fun m hm c1 c2 c3 ↦
          (h3D _ _ _ _ (hV.2.2.1 _ ha) (hV.2.2.1 _ hb) (hV.2.2.1 _ hc) (hV.2.2.1 m hm)
            h1' h3'.symm c1.symm h2' c2.symm c3.symm).2.mpr (hlo m hm c1 c2 c3)
        rcases hor with rfl | rfl | rfl
        · exact ⟨ha, hb, hc, h1', h2', h3', hpos⟩
        · exact ⟨hc, ha, hb, h3', h1', h2', fun m hm c1 c2 c3 ↦ by
            rw [det4Pt_cyc2]; exact hpos m hm c2 c3 c1⟩
        · exact ⟨hb, hc, ha, h2', h3', h1', fun m hm c1 c2 c3 ↦ by
            rw [det4Pt_cyc1]; exact hpos m hm c3 c1 c2⟩
      obtain ⟨huS, hvS, hw1S, huv, hvw1, hw1u, hd1⟩ := hget _ w₁ h1r
        ⟨hfin1.1, hfin1.2.1, hfin1.2.2.1, hsp1.1, hsp1.2.1, hsp1.2.2.1, hfin1.2.2.2.2⟩
      obtain ⟨_, _, hw2S, _, hvw2, hw2u, hd2⟩ := hget _ w₂ h2r
        ⟨hfin2.1, hfin2.2.1, hfin2.2.2.1, hsp2.1, hsp2.2.1, hsp2.2.2.1, hfin2.2.2.2.2⟩
      have hp1 := hd1 w₂ hw2S hw2u hvw2.symm hw_ne.symm
      have hp2 := hd2 w₁ hw1S hw1u hvw1.symm hw_ne
      have : det4Pt (L3 u) (L3 v) (L3 w₁) (L3 w₂) = -det4Pt (L3 u) (L3 v) (L3 w₂) (L3 w₁) := by
        simp only [det4Pt_eq]; ring
      linarith
    · -- `f₁` finite, `f₂` infinite: `u, v < k` so `e₂ = 0`, contradicting `cross2D u v w₁ > 0`!
      have huv_lt : u < R.size ∧ v < R.size := by
        rcases h1r with h | h | h <;> rw [h] at hfin1
        · exact ⟨hV.2.2.1 _ hfin1.1, hV.2.2.1 _ hfin1.2.1⟩
        · exact ⟨hV.2.2.1 _ hfin1.2.2.1, hV.2.2.1 _ hfin1.1⟩
        · exact ⟨hV.2.2.1 _ hfin1.2.1, hV.2.2.1 _ hfin1.2.2.1⟩
      have he2_0 : e₂ = 0 := by
        rcases (show e₂ = 0 ∨ e₂ = 1 ∨ e₂ = 2 by omega) with hh | hh | hh
        · exact hh
        · rw [hh] at he2'; simp only [triEdge_eq, hinf2.2.2.1, Prod.mk.injEq] at he2'; omega
        · rw [hh] at he2'; simp only [triEdge_eq, hinf2.2.2.1, Prod.mk.injEq] at he2'; omega
      rw [he2_0] at he2'; simp only [triEdge_eq, Prod.mk.injEq] at he2'
      have hccw1 : 0 < cross2D (P u) (P v) (P w₁) ∧ w₁ ∈ S ∧ w₁ ≠ u ∧ w₁ ≠ v := by
        have hc := (h2D _ _ _ (hV.2.2.1 _ hfin1.1) (hV.2.2.1 _ hfin1.2.1) (hV.2.2.1 _ hfin1.2.2.1)
          hsp1.1 hsp1.2.1 hsp1.2.2.1).2.mpr hfin1.2.2.2.1
        rcases h1r with h | h | h <;> rw [h] at hc hfin1 hsp1
        · exact ⟨hc, hfin1.2.2.1, hsp1.2.2.1, hsp1.2.1.symm⟩
        · exact ⟨by rw [cross2D_cyc]; exact hc, hfin1.2.1, hsp1.2.1, hsp1.1.symm⟩
        · exact ⟨by rw [← cross2D_cyc]; exact hc, hfin1.1, hsp1.1, hsp1.2.2.1.symm⟩
      have hsup := hinf2.2.2.2 w₁ hccw1.2.1 (he2'.1.symm ▸ hccw1.2.2.1) (he2'.2.symm ▸ hccw1.2.2.2)
      rw [he2'.1, he2'.2] at hsup
      have hp2 := (h2D v u w₁ huv_lt.2 huv_lt.1 (hV.2.2.1 _ hccw1.2.1)
        (by rw [← he2'.1, ← he2'.2]; exact hsp2.1.symm) hccw1.2.2.1.symm hccw1.2.2.2).2.mpr hsup
      have : cross2D (P u) (P v) (P w₁) = -cross2D (P v) (P u) (P w₁) := by
        simp only [cross2D_eq]; ring
      linarith
    · -- `f₁` infinite, `f₂` finite: symmetric!
      have huv_lt : u < R.size ∧ v < R.size := by
        rcases h2r with h | h | h <;> rw [h] at hfin2
        · exact ⟨hV.2.2.1 _ hfin2.1, hV.2.2.1 _ hfin2.2.1⟩
        · exact ⟨hV.2.2.1 _ hfin2.2.2.1, hV.2.2.1 _ hfin2.1⟩
        · exact ⟨hV.2.2.1 _ hfin2.2.1, hV.2.2.1 _ hfin2.2.2.1⟩
      have he1_0 : e₁ = 0 := by
        rcases (show e₁ = 0 ∨ e₁ = 1 ∨ e₁ = 2 by omega) with hh | hh | hh
        · exact hh
        · rw [hh] at he1'; simp only [triEdge_eq, hinf1.2.2.1, Prod.mk.injEq] at he1'; omega
        · rw [hh] at he1'; simp only [triEdge_eq, hinf1.2.2.1, Prod.mk.injEq] at he1'; omega
      rw [he1_0] at he1'; simp only [triEdge_eq, Prod.mk.injEq] at he1'
      have hccw2 : 0 < cross2D (P u) (P v) (P w₂) ∧ w₂ ∈ S ∧ w₂ ≠ u ∧ w₂ ≠ v := by
        have hc := (h2D _ _ _ (hV.2.2.1 _ hfin2.1) (hV.2.2.1 _ hfin2.2.1) (hV.2.2.1 _ hfin2.2.2.1)
          hsp2.1 hsp2.2.1 hsp2.2.2.1).2.mpr hfin2.2.2.2.1
        rcases h2r with h | h | h <;> rw [h] at hc hfin2 hsp2
        · exact ⟨hc, hfin2.2.2.1, hsp2.2.2.1, hsp2.2.1.symm⟩
        · exact ⟨by rw [cross2D_cyc]; exact hc, hfin2.2.1, hsp2.2.1, hsp2.1.symm⟩
        · exact ⟨by rw [← cross2D_cyc]; exact hc, hfin2.1, hsp2.1, hsp2.2.2.1.symm⟩
      have hsup := hinf1.2.2.2 w₂ hccw2.2.1 (he1'.1.symm ▸ hccw2.2.2.1) (he1'.2.symm ▸ hccw2.2.2.2)
      rw [he1'.1, he1'.2] at hsup
      have hp1 := (h2D v u w₂ huv_lt.2 huv_lt.1 (hV.2.2.1 _ hccw2.2.1)
        (by rw [← he1'.1, ← he1'.2]; exact hsp1.1.symm) hccw2.2.2.1.symm hccw2.2.2.2).2.mpr hsup
      have : cross2D (P u) (P v) (P w₂) = -cross2D (P v) (P u) (P w₂) := by
        simp only [cross2D_eq]; ring
      linarith
    · -- Both infinite: `sphereTriValid_inf_unique_at_vert` immediately gives `f₁ = f₂`!
      have hf1_inf : f₁ ∈ aliveInfFaceSet R.size st :=
        Finset.mem_filter.mpr ⟨hC.2.1 h1.1.1, hinf1.2.2.1⟩
      have hf2_inf : f₂ ∈ aliveInfFaceSet R.size st :=
        Finset.mem_filter.mpr ⟨hC.2.1 h2.1.1, hinf2.2.2.1⟩
      have hvu_k : e₁ = e₂ := by
        have h1_lt : st.faces[f₁]!.1 < R.size ∧ st.faces[f₁]!.2.1 < R.size :=
          ⟨hV.2.2.1 _ hinf1.1, hV.2.2.1 _ hinf1.2.1⟩
        have h2_lt : st.faces[f₂]!.1 < R.size ∧ st.faces[f₂]!.2.1 < R.size :=
          ⟨hV.2.2.1 _ hinf2.1, hV.2.2.1 _ hinf2.2.1⟩
        rcases (show e₁ = 0 ∨ e₁ = 1 ∨ e₁ = 2 by omega) with rfl | rfl | rfl <;>
        rcases (show e₂ = 0 ∨ e₂ = 1 ∨ e₂ = 2 by omega) with rfl | rfl | rfl <;>
        simp only [triEdge_eq, hinf1.2.2.1, hinf2.2.2.1, Prod.mk.injEq] at he1' he2' <;> omega
      subst hvu_k
      rcases (show e₁ = 0 ∨ e₁ = 1 ∨ e₁ = 2 by omega) with rfl | rfl | rfl
      · simp only [triEdge_eq, Prod.mk.injEq] at he1' he2'
        exact hfne
          ((sphereTriValid_inf_unique_at_vert hV hf1_inf hf2_inf).1 (he1'.1.trans he2'.1.symm))
      · simp only [triEdge_eq, Prod.mk.injEq] at he1' he2'
        exact hfne
          ((sphereTriValid_inf_unique_at_vert hV hf1_inf hf2_inf).2 (he1'.1.trans he2'.1.symm))
      · simp only [triEdge_eq, Prod.mk.injEq] at he1' he2'
        exact hfne
          ((sphereTriValid_inf_unique_at_vert hV hf1_inf hf2_inf).1 (he1'.2.trans he2'.2.symm))
  -- Now prove `∀ x, (∃ u, (u, x) ∈ cavityHorizon st C) ↔ (∃ v, (x, v) ∈ cavityHorizon st C)`:
  refine ⟨hne, fun x ↦ ?_⟩
  let w_fn : ℕ × ℕ → ℤ := fun p ↦
    (if (triEdge st.faces[p.1]! p.2).2 = x then (1 : ℤ) else 0) -
    (if (triEdge st.faces[p.1]! p.2).1 = x then (1 : ℤ) else 0)
  -- Sum of `w_fn` over `slots = C × {0, 1, 2}` is `0` (per-triangle cancellation!):
  have hsum_all : ∑ p ∈ slots, w_fn p = 0 := by
    rw [Finset.sum_product]
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [w_fn, triEdge_eq]
    ring
  -- Sum of `w_fn` over `Islots` is `0` (involution `twins` negates `w_fn`!):
  have hsum_I : ∑ p ∈ Islots, w_fn p = 0 := by
    let inv : ℕ × ℕ → ℕ × ℕ := fun p ↦ st.twins[3 * p.1 + p.2]!
    have hinv_mem : ∀ p ∈ Islots, inv p ∈ Islots := by
      intro ⟨f, e⟩ hp
      simp only [Islots, slots, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      have htw := hV.2.2.2.2.2.2.2.2.1 f
        (Finset.mem_range.mp (Finset.mem_filter.mp (hC.2.1 hp.1.1)).1)
        (Finset.mem_filter.mp (hC.2.1 hp.1.1)).2 e hp.1.2
      exact ⟨⟨hp.2, htw.2.2.1⟩, by dsimp only [inv]; rw [htw.2.2.2.1]; exact hp.1.1⟩
    have hinv_inv : ∀ p ∈ Islots, inv (inv p) = p := by
      intro ⟨f, e⟩ hp
      simp only [Islots, slots, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      exact (hV.2.2.2.2.2.2.2.2.1 f
        (Finset.mem_range.mp (Finset.mem_filter.mp (hC.2.1 hp.1.1)).1)
        (Finset.mem_filter.mp (hC.2.1 hp.1.1)).2 e hp.1.2).2.2.2.1
    have hinv_neg : ∀ p ∈ Islots, w_fn (inv p) = -w_fn p := by
      intro ⟨f, e⟩ hp
      simp only [Islots, slots, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      have htw := hV.2.2.2.2.2.2.2.2.1 f
        (Finset.mem_range.mp (Finset.mem_filter.mp (hC.2.1 hp.1.1)).1)
        (Finset.mem_filter.mp (hC.2.1 hp.1.1)).2 e hp.1.2
      simp only [w_fn, inv, htw.2.2.2.2]; ring
    have hsum_eq : ∑ p ∈ Islots, w_fn p = ∑ p ∈ Islots, w_fn (inv p) := by
      refine Finset.sum_bij (fun p _ ↦ inv p) hinv_mem ?_ ?_ (fun p hp ↦ by rw [hinv_inv p hp])
      · intro p hp q hq heq; rw [← hinv_inv p hp, ← hinv_inv q hq, heq]
      · intro q hq; exact ⟨inv q, hinv_mem q hq, hinv_inv q hq⟩
    have hneg_sum : ∑ p ∈ Islots, w_fn (inv p) = -(∑ p ∈ Islots, w_fn p) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl hinv_neg
    linarith
  -- Therefore `∑ p ∈ Hslots, w_fn p = 0`, which equals `#{in to x} - #{out from x}` on
  -- `cavityHorizon`!
  have hsum_H : ∑ p ∈ Hslots, w_fn p = 0 := by
    have hpart := Finset.sum_filter_add_sum_filter_not slots
      (fun p ↦ (st.twins[3 * p.1 + p.2]!).1 ∈ C) w_fn
    change (∑ p ∈ Islots, w_fn p) + (∑ p ∈ Hslots, w_fn p) = ∑ p ∈ slots, w_fn p at hpart
    linarith
  have hsum_im : ∑ e ∈ cavityHorizon st C,
      ((if e.2 = x then (1 : ℤ) else 0) - (if e.1 = x then (1 : ℤ) else 0)) = 0 := by
    have hch : cavityHorizon st C = Hslots.image (fun p ↦ triEdge st.faces[p.1]! p.2) := by
      rw [cavityHorizon]; congr 1; ext p; simp [Hslots, slots]
    rw [hch, Finset.sum_image hH_inj]
    exact hsum_H
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole] at hsum_im
  have hcard_eq : ((cavityHorizon st C).filter (fun e ↦ e.2 = x)).card =
      ((cavityHorizon st C).filter (fun e ↦ e.1 = x)).card := by
    have : (((cavityHorizon st C).filter (fun e ↦ e.2 = x)).card : ℤ) =
        (((cavityHorizon st C).filter (fun e ↦ e.1 = x)).card : ℤ) := by linarith
    exact_mod_cast this
  constructor
  · rintro ⟨u, hu⟩
    have hpos : 0 < ((cavityHorizon st C).filter (fun e ↦ e.1 = x)).card := by
      rw [← hcard_eq]
      exact Finset.card_pos.mpr ⟨(u, x), Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
    obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp hpos
    have h1 := Finset.mem_filter.mp hab
    exact ⟨b, h1.2 ▸ h1.1⟩
  · rintro ⟨v, hv⟩
    have hpos : 0 < ((cavityHorizon st C).filter (fun e ↦ e.2 = x)).card := by
      rw [hcard_eq]
      exact Finset.card_pos.mpr ⟨(x, v), Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
    obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp hpos
    have h1 := Finset.mem_filter.mp hab
    exact ⟨a, h1.2 ▸ h1.1⟩

end

end Papers.arxiv_2007_08123
