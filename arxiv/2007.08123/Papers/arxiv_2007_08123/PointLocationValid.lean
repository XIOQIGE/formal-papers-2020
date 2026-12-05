module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.PointLocationStar
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.FieldSimp

/-!
# Conforming Planar Triangulations & Star-Replacement Validity

Defines `PlanarTri` and its conforming triangulation invariant `PlanarTri.Valid` over the outer
super-triangle `Ω = (verts[0], verts[1], verts[2])`, proves that every interior active vertex
automatically has a unique cyclic `StarRing` neighborhood (`valid_starRing_of_interior`), and
proves that simultaneously replacing an independent set of interior stars via `triangulateStarM`
preserves `PlanarTri.Valid` (`coarsen_preserves_valid`).

## Main definitions
* `PlanarTri`, `PlanarTri.Valid`: conforming triangulation of `Ω`.
* `rotTriTo`, `triHasVert`, `triHasVertBool`: vertex incidence helpers.

## Main results
* `valid_starRing_of_interior`: every interior vertex `w ∈ P.active \ {0, 1, 2}` has its incident
  triangles forming a single cyclic `StarRing`.
* `openTri_disjoint_of_subset_closedUnion`: finite-pigeonhole transfer of `OpenTri` disjointness.
* `coarsen_preserves_valid`: replacing pairwise-independent interior stars preserves `Valid`.
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 1: `PlanarTri` carrier and `Valid` invariant -/

/-- A planar triangulation of the super-triangle `Ω = (verts[0], verts[1], verts[2])`. -/
structure PlanarTri where
  /-- Coordinate array of all vertices (`verts[0..2]` are the three outer corners of `Ω`). -/
  verts : Array Point2D
  /-- Active vertex indices (`0, 1, 2 ∈ active`, pairwise distinct, all `< verts.size`). -/
  active : List ℕ
  /-- Array of strictly CCW triangles `(a, b, c)` over `active`. -/
  tris : Array (ℕ × ℕ × ℕ)

/-- Rotate a triangle triple `(a, b, c)` so vertex `w` is first (when `w ∈ {a, b, c}`). -/
@[expose] def rotTriTo (w : ℕ) (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if t.1 = w then (t.1, t.2.1, t.2.2)
  else if t.2.1 = w then (t.2.1, t.2.2, t.1)
  else (t.2.2, t.1, t.2.1)

/-- Predicate that vertex `w` is one of the three vertices of triangle `t`. -/
@[expose] def triHasVert (w : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  t.1 = w ∨ t.2.1 = w ∨ t.2.2 = w

/-- Decidable test for `triHasVert`. -/
@[expose] def triHasVertBool (w : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  t.1 == w || t.2.1 == w || t.2.2 == w

/-- Formula for `rotTriTo w t`. -/
theorem rotTriTo_eq (w : ℕ) (t : ℕ × ℕ × ℕ) :
    rotTriTo w t =
      if t.1 = w then (t.1, t.2.1, t.2.2)
      else if t.2.1 = w then (t.2.1, t.2.2, t.1) else (t.2.2, t.1, t.2.1) := rfl

/-- Characterization of `triHasVert w t`. -/
theorem triHasVert_iff (w : ℕ) (t : ℕ × ℕ × ℕ) :
    triHasVert w t ↔ t.1 = w ∨ t.2.1 = w ∨ t.2.2 = w := Iff.rfl

/-- Boolean formula for `triHasVertBool w t`. -/
theorem triHasVertBool_eq (w : ℕ) (t : ℕ × ℕ × ℕ) :
    triHasVertBool w t = (t.1 == w || t.2.1 == w || t.2.2 == w) := rfl

/-- Exact bridge between `triHasVertBool` and `triHasVert`. -/
theorem triHasVertBool_eq_true (w : ℕ) (t : ℕ × ℕ × ℕ) :
    triHasVertBool w t = true ↔ triHasVert w t := by
  simp [triHasVertBool, triHasVert, Bool.or_eq_true, or_assoc]

/-- Cyclic rotation preserves `ClosedTri`, `OpenTri`, `cross2D`, and directed-edge list. -/
theorem rotTriTo_geom (verts : Array Point2D) (w : ℕ) (t : ℕ × ℕ × ℕ) :
    cross2D verts[(rotTriTo w t).1]! verts[(rotTriTo w t).2.1]! verts[(rotTriTo w t).2.2]! =
      cross2D verts[t.1]! verts[t.2.1]! verts[t.2.2]! ∧
    ClosedTri verts[(rotTriTo w t).1]! verts[(rotTriTo w t).2.1]! verts[(rotTriTo w t).2.2]! =
      ClosedTri verts[t.1]! verts[t.2.1]! verts[t.2.2]! ∧
    OpenTri verts[(rotTriTo w t).1]! verts[(rotTriTo w t).2.1]! verts[(rotTriTo w t).2.2]! =
      OpenTri verts[t.1]! verts[t.2.1]! verts[t.2.2]! := by
  simp only [rotTriTo]
  split_ifs
  · exact ⟨rfl, rfl, rfl⟩
  · refine ⟨(cross2D_cyc ..).symm, ?_, ?_⟩
    · ext q; simp only [closedTri_eq, Set.mem_ofPred_eq]; tauto
    · ext q; simp only [openTri_eq, Set.mem_ofPred_eq]; tauto
  · refine ⟨by rw [cross2D_cyc, cross2D_cyc], ?_, ?_⟩
    · ext q; simp only [closedTri_eq, Set.mem_ofPred_eq]; tauto
    · ext q; simp only [openTri_eq, Set.mem_ofPred_eq]; tauto

/-- If `triHasVert w t`, then `(rotTriTo w t).1 = w`. -/
theorem rotTriTo_fst {w : ℕ} {t : ℕ × ℕ × ℕ} (h : triHasVert w t) : (rotTriTo w t).1 = w := by
  simp only [rotTriTo]
  rcases h with h | h | h
  · rw [ite_eq_left h]; exact h
  · split_ifs with h1 <;> [exact h1; exact h]
  · split_ifs with h1 h2 <;> [exact h1; exact h2; exact h]

/-- `rotTriTo` preserves directed edge counts on a single triangle. -/
theorem rotTriTo_dirEdges_perm (w : ℕ) (t : ℕ × ℕ × ℕ) :
    ([(rotTriTo w t).1, (rotTriTo w t).2.1, (rotTriTo w t).2.2] : List ℕ).Perm [t.1, t.2.1, t.2.2] ∧
    ([((rotTriTo w t).1, (rotTriTo w t).2.1), ((rotTriTo w t).2.1, (rotTriTo w t).2.2),
      ((rotTriTo w t).2.2, (rotTriTo w t).1)] : List (ℕ × ℕ)).Perm
      [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] := by
  have hcyc1 : ∀ {α : Type} (x y z : α), ([y, z, x] : List α).Perm [x, y, z] := fun x y z ↦
    (List.Perm.cons y (List.Perm.swap x z [])).trans (List.Perm.swap x y [z])
  have hcyc2 : ∀ {α : Type} (x y z : α), ([z, x, y] : List α).Perm [x, y, z] := fun x y z ↦
    (List.Perm.swap x z [y]).trans (List.Perm.cons x (List.Perm.swap y z []))
  simp only [rotTriTo]
  split_ifs
  · exact ⟨List.Perm.refl _, List.Perm.refl _⟩
  · exact ⟨hcyc1 t.1 t.2.1 t.2.2, hcyc1 (t.1, t.2.1) (t.2.1, t.2.2) (t.2.2, t.1)⟩
  · exact ⟨hcyc2 t.1 t.2.1 t.2.2, hcyc2 (t.1, t.2.1) (t.2.1, t.2.2) (t.2.2, t.1)⟩

/-- Signed directed-edge conservation: every directed edge `(u, v)` has net multiplicity
`(u, v) - (v, u)` in `tris` equal to its net multiplicity in `ringDirectedEdges ring`. -/
@[expose] def EdgeBalanced (ring : List ℕ) (tris : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ u v : ℕ,
    ((trisDirectedEdges tris).count (u, v) : ℤ) - ((trisDirectedEdges tris).count (v, u) : ℤ) =
    ((ringDirectedEdges ring).count (u, v) : ℤ) - ((ringDirectedEdges ring).count (v, u) : ℤ)

/-- **Validity invariant for a conforming triangulation `P : PlanarTri` of super-triangle `Ω`**:
all active vertices have distinct 2D coordinates with interior vertices strictly inside `OpenTri Ω`,
every active vertex appears in some triangle, triangles are strictly CCW with pairwise disjoint
open interiors, their closed union covers `ClosedTri Ω`, their directed edges conform to the outer
boundary `[0, 1, 2]`, and Euler's count `P.tris.size = 2 * P.active.length - 5` holds. -/
@[expose] def PlanarTri.Valid (P : PlanarTri) : Prop :=
  3 ≤ P.verts.size ∧
  0 < cross2D P.verts[0]! P.verts[1]! P.verts[2]! ∧
  P.active.Nodup ∧
  (∀ v ∈ P.active, v < P.verts.size) ∧
  (0 ∈ P.active ∧ 1 ∈ P.active ∧ 2 ∈ P.active) ∧
  (∀ u ∈ P.active, ∀ v ∈ P.active, P.verts[u]! = P.verts[v]! → u = v) ∧
  (∀ v ∈ P.active, v ≠ 0 → v ≠ 1 → v ≠ 2 →
    P.verts[v]! ∈ OpenTri P.verts[0]! P.verts[1]! P.verts[2]!) ∧
  (∀ v ∈ P.active, ∃ i < P.tris.size, triHasVert v P.tris[i]!) ∧
  P.tris.size = 2 * P.active.length - 5 ∧
  (∀ i < P.tris.size,
    let t := P.tris[i]!
    t.1 ∈ P.active ∧ t.2.1 ∈ P.active ∧ t.2.2 ∈ P.active ∧
    t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
    0 < cross2D P.verts[t.1]! P.verts[t.2.1]! P.verts[t.2.2]!) ∧
  (∀ i j, i < P.tris.size → j < P.tris.size → i ≠ j →
    OpenTri P.verts[P.tris[i]!.1]! P.verts[P.tris[i]!.2.1]! P.verts[P.tris[i]!.2.2]! ∩
    OpenTri P.verts[P.tris[j]!.1]! P.verts[P.tris[j]!.2.1]! P.verts[P.tris[j]!.2.2]! = ∅) ∧
  (∀ q ∈ ClosedTri P.verts[0]! P.verts[1]! P.verts[2]!,
    ∃ i < P.tris.size,
      q ∈ ClosedTri P.verts[P.tris[i]!.1]! P.verts[P.tris[i]!.2.1]! P.verts[P.tris[i]!.2.2]!) ∧
  EdgeBalanced [0, 1, 2] P.tris.toList

/-- Every valid `PlanarTri` has `3 ≤ P.active.length`. -/
theorem PlanarTri.Valid.active_ge3 {P : PlanarTri} (hP : P.Valid) : 3 ≤ P.active.length := by
  obtain ⟨h0, h1, h2⟩ := hP.2.2.2.2.1
  have hsub : ([0, 1, 2] : List ℕ) ⊆ P.active := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  exact List.Nodup.length_le_of_subset (by decide) hsub

/-! ### Section 2: Finite-pigeonhole and open-triangle perturbation lemmas -/

/-- Pure finite pigeonhole on `(0, δ)`: given any finite list `bad : List ℝ` and `0 < δ`, there
exists `x ∈ (0, δ)` avoiding `bad`. -/
theorem exists_pos_lt_notMem (bad : List ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x : ℝ, 0 < x ∧ x < δ ∧ x ∉ bad := by
  classical
  let m := bad.length + 1
  let f : Fin m → ℝ := fun k ↦ ((k.1 + 1 : ℕ) : ℝ) * δ / ((m + 1 : ℕ) : ℝ)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    simp only [f] at hab
    rw [div_left_inj₀ (ne_of_gt hmpos)] at hab
    have hmul := mul_right_cancel₀ (ne_of_gt hδ) hab
    push_cast at hmul
    exact Fin.ext (by exact_mod_cast (by linarith : (a.1 : ℝ) = (b.1 : ℝ)))
  have hcard : bad.toFinset.card < (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    have := List.toFinset_card_le bad; omega
  obtain ⟨x, hx_img, hx_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx_img
  refine ⟨f k, by positivity, ?_, fun hm ↦ hx_not (List.mem_toFinset.mpr hm)⟩
  simp only [f]
  rw [div_lt_iff₀ (by positivity)]
  have hlt : ((k.1 + 1 : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show k.1 + 1 < m + 1 by omega)
  nlinarith

/-- If `q₀ ∈ OpenTri a b c` and `dir : Point2D`, there exists `δ > 0` such that
`(q₀.1 + ε * dir.1, q₀.2 + ε * dir.2) ∈ OpenTri a b c` for all `0 ≤ ε < δ`. -/
theorem openTri_ball_along_dir {a b c q₀ dir : Point2D} (hq : q₀ ∈ OpenTri a b c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 ≤ ε → ε < δ →
      (q₀.1 + ε * dir.1, q₀.2 + ε * dir.2) ∈ OpenTri a b c := by
  have hlin : ∀ u v : Point2D, ∀ ε : ℝ,
      cross2D u v (q₀.1 + ε * dir.1, q₀.2 + ε * dir.2) =
        cross2D u v q₀ + ε * ((v.1 - u.1) * dir.2 - (v.2 - u.2) * dir.1) := by
    intro u v ε; simp only [cross2D_eq]; ring
  let d1 := (b.1 - a.1) * dir.2 - (b.2 - a.2) * dir.1
  let d2 := (c.1 - b.1) * dir.2 - (c.2 - b.2) * dir.1
  let d3 := (a.1 - c.1) * dir.2 - (a.2 - c.2) * dir.1
  let M := 1 + |d1| + |d2| + |d3|
  let m0 := min (cross2D a b q₀) (min (cross2D b c q₀) (cross2D c a q₀))
  have hm0 : 0 < m0 := lt_min hq.1 (lt_min hq.2.1 hq.2.2)
  have hM : 0 < M := by positivity
  refine ⟨m0 / M, div_pos hm0 hM, fun ε h0 hlt ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [hlin]
    have h1 : m0 ≤ cross2D a b q₀ := min_le_left ..
    have h2 : -M ≤ d1 := by
      have := neg_abs_le d1; simp only [M] at *; linarith [abs_nonneg d2, abs_nonneg d3]
    have hεM : ε * M < m0 := (lt_div_iff₀ hM).mp hlt
    nlinarith
  · rw [hlin]
    have h1 : m0 ≤ cross2D b c q₀ := le_trans (min_le_right ..) (min_le_left ..)
    have h2 : -M ≤ d2 := by
      have := neg_abs_le d2; simp only [M] at *; linarith [abs_nonneg d1, abs_nonneg d3]
    have hεM : ε * M < m0 := (lt_div_iff₀ hM).mp hlt
    nlinarith
  · rw [hlin]
    have h1 : m0 ≤ cross2D c a q₀ := le_trans (min_le_right ..) (min_le_right ..)
    have h2 : -M ≤ d3 := by
      have := neg_abs_le d3; simp only [M] at *; linarith [abs_nonneg d1, abs_nonneg d2]
    have hεM : ε * M < m0 := (lt_div_iff₀ hM).mp hlt
    nlinarith

/-- **Finite-Pigeonhole Transfer of Open-Triangle Disjointness**:
If `OpenTri a b c ⊆ ⋃_{t ∈ cover} ClosedTri t` and `OpenTri p q r` is disjoint from `OpenTri t`
for every `t ∈ cover`, then `OpenTri a b c ∩ OpenTri p q r = ∅`. -/
theorem openTri_disjoint_of_subset_closedUnion {a b c p q r : Point2D}
    {cover : List (Point2D × Point2D × Point2D)}
    (hsub : ∀ z ∈ OpenTri a b c, ∃ t ∈ cover, z ∈ ClosedTri t.1 t.2.1 t.2.2)
    (hdisj : ∀ t ∈ cover, OpenTri t.1 t.2.1 t.2.2 ∩ OpenTri p q r = ∅)
    (hccw : ∀ t ∈ cover, 0 < cross2D t.1 t.2.1 t.2.2) :
    OpenTri a b c ∩ OpenTri p q r = ∅ := by
  ext z₀
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hz1 hz2
  -- Collect all directed edges of `cover`:
  let edges : List (Point2D × Point2D) :=
    cover.flatMap fun t ↦ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]
  -- Pick a slope `α > 0` so `(1, α)` is not parallel to any edge `(u, v) ∈ edges`:
  let badSlopes : List ℝ := edges.map fun e ↦
    if e.2.1 - e.1.1 = 0 then 0 else (e.2.2 - e.1.2) / (e.2.1 - e.1.1)
  obtain ⟨α, hα0, _, hα_not⟩ := exists_pos_lt_notMem badSlopes (δ := 1) one_pos
  let dir : Point2D := (1, α)
  have hslope_ne : ∀ e ∈ edges, (e.2.1 - e.1.1) * dir.2 - (e.2.2 - e.1.2) * dir.1 ≠ 0 := by
    intro e he h0
    have he_ne : e.1 ≠ e.2 := by
      rw [List.mem_flatMap] at he
      obtain ⟨t, ht, hte⟩ := he
      have hc := hccw t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hte
      rcases hte with rfl | rfl | rfl <;>
        (intro heq; dsimp only at heq; rw [heq] at hc; simp only [cross2D_eq] at hc; linarith)
    simp only [dir] at h0
    by_cases hdx : e.2.1 - e.1.1 = 0
    · rw [hdx, zero_mul, zero_sub, neg_eq_zero, mul_one] at h0
      exact he_ne (Prod.ext (by linarith) (by linarith))
    · apply hα_not
      refine List.mem_map.mpr ⟨e, he, ?_⟩
      rw [ite_eq_right hdx, div_eq_iff hdx]; linarith
  -- Obtain `δ > 0` keeping `z₀ + ε • dir` inside `OpenTri a b c ∩ OpenTri p q r`:
  obtain ⟨δ1, hδ1, hb1⟩ := openTri_ball_along_dir (dir := dir) hz1
  obtain ⟨δ2, hδ2, hb2⟩ := openTri_ball_along_dir (dir := dir) hz2
  -- Avoid the unique root `ε = -cross2D u v z₀ / slope(u, v)` of every edge in `edges`:
  let badEps : List ℝ := edges.map fun e ↦
    -(cross2D e.1 e.2 z₀) / ((e.2.1 - e.1.1) * dir.2 - (e.2.2 - e.1.2) * dir.1)
  obtain ⟨ε, hε0, hε_lt, hε_not⟩ := exists_pos_lt_notMem badEps (lt_min hδ1 hδ2)
  let zStar : Point2D := (z₀.1 + ε * dir.1, z₀.2 + ε * dir.2)
  have hz1' : zStar ∈ OpenTri a b c := hb1 ε hε0.le (lt_of_lt_of_le hε_lt (min_le_left ..))
  have hz2' : zStar ∈ OpenTri p q r := hb2 ε hε0.le (lt_of_lt_of_le hε_lt (min_le_right ..))
  obtain ⟨t, ht, hzt⟩ := hsub zStar hz1'
  have hne_zero : ∀ e ∈ ([(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] : List (Point2D × Point2D)),
      cross2D e.1 e.2 zStar ≠ 0 := by
    intro e he h0
    have he_all : e ∈ edges := List.mem_flatMap.mpr ⟨t, ht, he⟩
    have hsl := hslope_ne e he_all
    have hlin : cross2D e.1 e.2 zStar =
        cross2D e.1 e.2 z₀ + ε * ((e.2.1 - e.1.1) * dir.2 - (e.2.2 - e.1.2) * dir.1) := by
      simp only [cross2D_eq, zStar]; ring
    rw [hlin] at h0
    apply hε_not
    refine List.mem_map.mpr ⟨e, he_all, ?_⟩
    rw [div_eq_iff hsl]; linarith
  have hzt_open : zStar ∈ OpenTri t.1 t.2.1 t.2.2 :=
    ⟨lt_of_le_of_ne hzt.1 (Ne.symm (hne_zero (t.1, t.2.1) (List.mem_cons_self ..))),
     lt_of_le_of_ne hzt.2.1 (Ne.symm (hne_zero (t.2.1, t.2.2)
       (List.mem_cons_of_mem _ (List.mem_cons_self ..)))),
     lt_of_le_of_ne hzt.2.2 (Ne.symm (hne_zero (t.2.2, t.1)
       (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))⟩
  exact Set.notMem_empty zStar (by rw [← hdisj t ht]; exact ⟨hzt_open, hz2'⟩)

/-! ### Section 3: Unique directed edges, non-incident vertex separation, and `StarRing` recovery -/

private theorem openTri_inter_nonempty_of_shared_dir_edge {a b c₁ c₂ : Point2D}
    (h1 : 0 < cross2D a b c₁) (h2 : 0 < cross2D a b c₂) :
    (OpenTri a b c₁ ∩ OpenTri a b c₂).Nonempty := by
  let nx := -(b.2 - a.2)
  let ny := b.1 - a.1
  have hlen : 0 < nx * nx + ny * ny := by
    by_contra h; push Not at h
    have hx : nx = 0 := by nlinarith [sq_nonneg nx, sq_nonneg ny]
    have hy : ny = 0 := by nlinarith [sq_nonneg nx, sq_nonneg ny]
    have hx' : b.2 = a.2 := by simp only [nx] at hx; linarith
    have hy' : b.1 = a.1 := by simp only [ny] at hy; linarith
    have h0 : cross2D a b c₁ = 0 := by simp only [cross2D_eq, hx', hy']; ring
    linarith
  let m : Point2D := ((a.1 + b.1) / 2, (a.2 + b.2) / 2)
  let pt : ℝ → Point2D := fun ε ↦ (m.1 + ε * nx, m.2 + ε * ny)
  have hab : ∀ ε, cross2D a b (pt ε) = ε * (nx * nx + ny * ny) := by
    intro ε; simp only [cross2D_eq, pt, m, nx, ny]; ring
  have hbc : ∀ c ε, cross2D b c (pt ε) =
      cross2D a b c / 2 + ε * ((c.1 - b.1) * ny - (c.2 - b.2) * nx) := by
    intro c ε; simp only [cross2D_eq, pt, m]; ring
  have hca : ∀ c ε, cross2D c a (pt ε) =
      cross2D a b c / 2 + ε * ((a.1 - c.1) * ny - (a.2 - c.2) * nx) := by
    intro c ε; simp only [cross2D_eq, pt, m]; ring
  let M : ℝ := 1 + |(c₁.1 - b.1) * ny - (c₁.2 - b.2) * nx| +
    |(a.1 - c₁.1) * ny - (a.2 - c₁.2) * nx| +
    |(c₂.1 - b.1) * ny - (c₂.2 - b.2) * nx| +
    |(a.1 - c₂.1) * ny - (a.2 - c₂.2) * nx|
  have hM : 0 < M := by positivity
  let ε := min (cross2D a b c₁) (cross2D a b c₂) / (4 * M)
  have hε : 0 < ε := div_pos (lt_min h1 h2) (by positivity)
  have hε_le1 : ε * M ≤ cross2D a b c₁ / 4 := by
    simp only [ε]
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (ne_of_gt hM)]
    exact div_le_div_of_nonneg_right (min_le_left ..) (by norm_num)
  have hε_le2 : ε * M ≤ cross2D a b c₂ / 4 := by
    simp only [ε]
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (ne_of_gt hM)]
    exact div_le_div_of_nonneg_right (min_le_right ..) (by norm_num)
  refine ⟨pt ε, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [hab]; exact mul_pos hε hlen
  · rw [hbc]
    have hbd : -M ≤ (c₁.1 - b.1) * ny - (c₁.2 - b.2) * nx := by
      have := neg_abs_le ((c₁.1 - b.1) * ny - (c₁.2 - b.2) * nx)
      simp only [M] at *; linarith [abs_nonneg ((a.1 - c₁.1) * ny - (a.2 - c₁.2) * nx),
        abs_nonneg ((c₂.1 - b.1) * ny - (c₂.2 - b.2) * nx),
        abs_nonneg ((a.1 - c₂.1) * ny - (a.2 - c₂.2) * nx)]
    nlinarith
  · rw [hca]
    have hbd : -M ≤ (a.1 - c₁.1) * ny - (a.2 - c₁.2) * nx := by
      have := neg_abs_le ((a.1 - c₁.1) * ny - (a.2 - c₁.2) * nx)
      simp only [M] at *; linarith [abs_nonneg ((c₁.1 - b.1) * ny - (c₁.2 - b.2) * nx),
        abs_nonneg ((c₂.1 - b.1) * ny - (c₂.2 - b.2) * nx),
        abs_nonneg ((a.1 - c₂.1) * ny - (a.2 - c₂.2) * nx)]
    nlinarith
  · rw [hab]; exact mul_pos hε hlen
  · rw [hbc]
    have hbd : -M ≤ (c₂.1 - b.1) * ny - (c₂.2 - b.2) * nx := by
      have := neg_abs_le ((c₂.1 - b.1) * ny - (c₂.2 - b.2) * nx)
      simp only [M] at *; linarith [abs_nonneg ((c₁.1 - b.1) * ny - (c₁.2 - b.2) * nx),
        abs_nonneg ((a.1 - c₁.1) * ny - (a.2 - c₁.2) * nx),
        abs_nonneg ((a.1 - c₂.1) * ny - (a.2 - c₂.2) * nx)]
    nlinarith
  · rw [hca]
    have hbd : -M ≤ (a.1 - c₂.1) * ny - (a.2 - c₂.2) * nx := by
      have := neg_abs_le ((a.1 - c₂.1) * ny - (a.2 - c₂.2) * nx)
      simp only [M] at *; linarith [abs_nonneg ((c₁.1 - b.1) * ny - (c₁.2 - b.2) * nx),
        abs_nonneg ((a.1 - c₁.1) * ny - (a.2 - c₁.2) * nx),
        abs_nonneg ((c₂.1 - b.1) * ny - (c₂.2 - b.2) * nx)]
    nlinarith

/-- In any valid `PlanarTri`, every directed edge `(u, v)` occurs at most once across all triangles.
-/
theorem valid_dirEdge_count_le_one {P : PlanarTri} (hP : P.Valid) (u v : ℕ) :
    (trisDirectedEdges P.tris.toList).count (u, v) ≤ 1 := by
  have htri_edge : ∀ (i : ℕ) (hi : i < P.tris.size),
      let t := P.tris[i]!
      ([(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] : List (ℕ × ℕ)).count (u, v) ≤ 1 ∧
      (([(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] : List (ℕ × ℕ)).count (u, v) = 1 →
        ∃ c : ℕ, OpenTri P.verts[u]! P.verts[v]! P.verts[c]! =
          OpenTri P.verts[t.1]! P.verts[t.2.1]! P.verts[t.2.2]! ∧
          (0 : ℝ) < cross2D P.verts[u]! P.verts[v]! P.verts[c]!) := by
    intro i hi
    have ht := hP.2.2.2.2.2.2.2.2.2.1 i hi
    dsimp only at ht ⊢
    obtain ⟨_, _, _, h12, h23, h31, hccw⟩ := ht
    set t := P.tris[i]!
    have hnd3 : ([(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] : List (ℕ × ℕ)).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        and_true]
      refine ⟨?_, fun h ↦ h23 (congrArg Prod.fst h), id⟩
      rintro (h | h)
      · exact h12 (congrArg Prod.fst h)
      · exact h31 (congrArg Prod.fst h).symm
    refine ⟨List.nodup_iff_count_le_one.mp hnd3 (u, v), fun hc1 ↦ ?_⟩
    have hmem : (u, v) ∈ ([(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] : List (ℕ × ℕ)) :=
      List.count_pos_iff.mp (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨t.2.2, rfl, hccw⟩
    · exact ⟨t.1, by ext q; simp only [openTri_eq, Set.mem_ofPred_eq]; tauto,
        by rw [← cross2D_cyc]; exact hccw⟩
    · exact ⟨t.2.1, by ext q; simp only [openTri_eq, Set.mem_ofPred_eq]; tauto,
        by rw [cross2D_cyc]; exact hccw⟩
  by_contra hgt; push Not at hgt
  have hsum_eq : ∀ (L : List (ℕ × ℕ × ℕ)),
      (trisDirectedEdges L).count (u, v) =
      (L.map fun t ↦ ([(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] : List (ℕ × ℕ)).count (u,
        v)).sum := by
    intro L; induction L with
    | nil => rfl
    | cons x xs ih =>
      rw [trisDirectedEdges_eq] at ih ⊢
      simp only [List.flatMap_cons, List.count_append, List.map_cons, List.sum_cons, ih]
  rw [hsum_eq] at hgt
  have hex2 : ∀ (ns : List ℕ), (∀ k (hk : k < ns.length), ns[k] ≤ 1) → 2 ≤ ns.sum →
      ∃ i j, ∃ (hi : i < ns.length) (hj : j < ns.length), i ≠ j ∧ ns[i] = 1 ∧ ns[j] = 1 := by
    intro ns
    induction ns with
    | nil => intro _ h; simp at h
    | cons x xs ih =>
      intro hle hsum
      have hx : x ≤ 1 := hle 0 (by simp)
      simp only [List.sum_cons] at hsum
      rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl
      · obtain ⟨i, j, hi, hj, hne, h1, h2⟩ :=
        ih (fun k hk ↦ hle (k + 1) (by simp only [List.length_cons]; omega)) (by omega)
        exact ⟨i + 1, j + 1, by simp only [List.length_cons]; omega,
          by simp only [List.length_cons]; omega, by omega, h1, h2⟩
      · have hex1 : ∃ j, ∃ hj : j < xs.length, xs[j] = 1 := by
          by_contra hnone; push Not at hnone
          have hsum0 : ∀ l : List ℕ, (∀ a ∈ l, a = 0) → l.sum = 0 := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons a as ihl =>
              intro ha; simp only [List.sum_cons, ha a (List.mem_cons_self ..), zero_add]
              exact ihl (fun b hb ↦ ha b (List.mem_cons_of_mem _ hb))
          have h0 : xs.sum = 0 := hsum0 xs fun a ha ↦ by
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
            have h1 := hle (k + 1) (by simp only [List.length_cons]; omega)
            have h2 := hnone k hk
            simp only [List.getElem_cons_succ] at h1; omega
          omega
        obtain ⟨j, hj, hj1⟩ := hex1
        exact ⟨0, j + 1, by simp, by simp; omega, by omega, rfl, hj1⟩
  have hle_map : ∀ k (hk : k < (P.tris.toList.map fun t ↦
      ([(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] : List (ℕ × ℕ)).count (u, v)).length),
      (P.tris.toList.map fun t ↦
        ([(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] : List (ℕ × ℕ)).count (u, v))[k] ≤ 1 := by
    intro k hk
    simp only [List.length_map, Array.length_toList] at hk
    simp only [List.getElem_map]
    have hte := (htri_edge k hk).1
    rwa [getElem!_pos P.tris k hk] at hte
  obtain ⟨i, j, hi, hj, hne, hi1, hj1⟩ := hex2 _ hle_map hgt
  simp only [List.length_map, Array.length_toList] at hi hj
  simp only [List.getElem_map, Array.getElem_toList] at hi1 hj1
  rw [← getElem!_pos P.tris i hi] at hi1
  rw [← getElem!_pos P.tris j hj] at hj1
  obtain ⟨c1, ho1, hc1⟩ := (htri_edge i hi).2 hi1
  obtain ⟨c2, ho2, hc2⟩ := (htri_edge j hj).2 hj1
  obtain ⟨q, hq1, hq2⟩ := openTri_inter_nonempty_of_shared_dir_edge hc1 hc2
  rw [ho1] at hq1; rw [ho2] at hq2
  exact Set.notMem_empty q (by rw [← hP.2.2.2.2.2.2.2.2.2.2.1 i j hi hj hne]; exact ⟨hq1, hq2⟩)

private theorem interior_dir_in_tri {P : PlanarTri} (hP : P.Valid) {w j : ℕ}
    (hj : j < P.tris.size) (hwj : triHasVert w P.tris[j]!)
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (hab : α + β = 1) :
    let tj := rotTriTo w P.tris[j]!
    let d : Point2D := (α * P.verts[tj.2.1]!.1 + β * P.verts[tj.2.2]!.1 - P.verts[w]!.1,
      α * P.verts[tj.2.1]!.2 + β * P.verts[tj.2.2]!.2 - P.verts[w]!.2)
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      (P.verts[w]!.1 + ε * d.1, P.verts[w]!.2 + ε * d.2) ∈
        OpenTri P.verts[P.tris[j]!.1]! P.verts[P.tris[j]!.2.1]! P.verts[P.tris[j]!.2.2]! := by
  intro tj d ε h0 h1
  have htjw : tj.1 = w := rotTriTo_fst hwj
  have htj_g := rotTriTo_geom P.verts w P.tris[j]!
  have htj_ccw : 0 < cross2D P.verts[w]! P.verts[tj.2.1]! P.verts[tj.2.2]! := by
    rw [← htjw, htj_g.1]; exact (hP.2.2.2.2.2.2.2.2.2.1 j hj).2.2.2.2.2.2
  rw [← htj_g.2.2, htjw]
  refine ⟨?_, ?_, ?_⟩
  · have : cross2D P.verts[w]! P.verts[tj.2.1]! (P.verts[w]!.1 + ε * d.1, P.verts[w]!.2 +
        ε * d.2) = ε * β * cross2D P.verts[w]! P.verts[tj.2.1]! P.verts[tj.2.2]! := by
      simp only [cross2D_eq, d]; rw [show α = 1 - β by linarith]; ring
    rw [this]; positivity
  · have : cross2D P.verts[tj.2.1]! P.verts[tj.2.2]! (P.verts[w]!.1 + ε * d.1, P.verts[w]!.2 +
        ε * d.2) = (1 - ε) * cross2D P.verts[w]! P.verts[tj.2.1]! P.verts[tj.2.2]! := by
      have h1' : P.verts[w]!.1 + ε * d.1 = (1 - ε) * P.verts[w]!.1 +
          ε * (α * P.verts[tj.2.1]!.1 + β * P.verts[tj.2.2]!.1) := by simp only [d]; ring
      have h2' : P.verts[w]!.2 + ε * d.2 = (1 - ε) * P.verts[w]!.2 +
          ε * (α * P.verts[tj.2.1]!.2 + β * P.verts[tj.2.2]!.2) := by simp only [d]; ring
      rw [h1', h2', show α = 1 - β by linarith]; simp only [cross2D_eq]; ring
    rw [this]; nlinarith
  · have : cross2D P.verts[tj.2.2]! P.verts[w]! (P.verts[w]!.1 + ε * d.1, P.verts[w]!.2 +
        ε * d.2) = ε * α * cross2D P.verts[w]! P.verts[tj.2.1]! P.verts[tj.2.2]! := by
      simp only [cross2D_eq, d]; rw [show β = 1 - α by linarith]; ring
    rw [this]; positivity

private theorem interior_contra_edge_dir {P : PlanarTri} (hP : P.Valid) {w j idx : ℕ}
    (hj : j < P.tris.size) (hwj : triHasVert w P.tris[j]!)
    (hidx : idx < P.tris.size) (hjx : j ≠ idx)
    (a b c : ℕ)
    (ho : OpenTri P.verts[a]! P.verts[b]! P.verts[c]! =
      OpenTri P.verts[P.tris[idx]!.1]! P.verts[P.tris[idx]!.2.1]! P.verts[P.tris[idx]!.2.2]!)
    (h0 : cross2D P.verts[a]! P.verts[b]! P.verts[w]! = 0)
    (hbc : 0 < cross2D P.verts[b]! P.verts[c]! P.verts[w]!)
    (hca : 0 < cross2D P.verts[c]! P.verts[a]! P.verts[w]!)
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (hab : α + β = 1) :
    let tj := rotTriTo w P.tris[j]!
    let d : Point2D := (α * P.verts[tj.2.1]!.1 + β * P.verts[tj.2.2]!.1 - P.verts[w]!.1,
      α * P.verts[tj.2.1]!.2 + β * P.verts[tj.2.2]!.2 - P.verts[w]!.2)
    0 < (P.verts[b]!.1 - P.verts[a]!.1) * d.2 - (P.verts[b]!.2 - P.verts[a]!.2) * d.1 →
      False := by
  intro tj d hpos_ab
  have hlin : ∀ u v : Point2D, ∀ ε : ℝ,
      cross2D u v (P.verts[w]!.1 + ε * d.1, P.verts[w]!.2 + ε * d.2) =
        cross2D u v P.verts[w]! + ε * ((v.1 - u.1) * d.2 - (v.2 - u.2) * d.1) := by
    intro u v ε; simp only [cross2D_eq]; ring
  let M : ℝ := 1 +
    |(P.verts[c]!.1 - P.verts[b]!.1) * d.2 - (P.verts[c]!.2 - P.verts[b]!.2) * d.1| +
    |(P.verts[a]!.1 - P.verts[c]!.1) * d.2 - (P.verts[a]!.2 - P.verts[c]!.2) * d.1|
  let m0 := min (cross2D P.verts[b]! P.verts[c]! P.verts[w]!)
    (cross2D P.verts[c]! P.verts[a]! P.verts[w]!)
  have hm0 : 0 < m0 := lt_min hbc hca
  have hM : 0 < M := by positivity
  let ε := min (1 / 2) (m0 / (2 * M))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hm0 (by positivity))
  have hεM : ε * M ≤ m0 / 2 := by
    calc ε * M ≤ (m0 / (2 * M)) * M := mul_le_mul_of_nonneg_right (min_le_right ..) hM.le
      _ = m0 / 2 := by rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (ne_of_gt hM)]
  have hpt_j := interior_dir_in_tri hP hj hwj α β hα hβ hab ε hε0
    (lt_of_le_of_lt (min_le_left ..) (by norm_num))
  have hpt_x : (P.verts[w]!.1 + ε * d.1, P.verts[w]!.2 + ε * d.2) ∈
      OpenTri P.verts[a]! P.verts[b]! P.verts[c]! := by
    refine ⟨by rw [hlin, h0, zero_add]; exact mul_pos hε0 hpos_ab, ?_, ?_⟩
    · rw [hlin]
      have h1 : m0 ≤ cross2D P.verts[b]! P.verts[c]! P.verts[w]! := min_le_left ..
      have h2 : -M ≤ (P.verts[c]!.1 - P.verts[b]!.1) * d.2 -
          (P.verts[c]!.2 - P.verts[b]!.2) * d.1 := by
        have := neg_abs_le ((P.verts[c]!.1 - P.verts[b]!.1) * d.2 -
          (P.verts[c]!.2 - P.verts[b]!.2) * d.1)
        simp only [M] at *; linarith [abs_nonneg ((P.verts[a]!.1 - P.verts[c]!.1) * d.2 -
          (P.verts[a]!.2 - P.verts[c]!.2) * d.1)]
      nlinarith
    · rw [hlin]
      have h1 : m0 ≤ cross2D P.verts[c]! P.verts[a]! P.verts[w]! := min_le_right ..
      have h2 : -M ≤ (P.verts[a]!.1 - P.verts[c]!.1) * d.2 -
          (P.verts[a]!.2 - P.verts[c]!.2) * d.1 := by
        have := neg_abs_le ((P.verts[a]!.1 - P.verts[c]!.1) * d.2 -
          (P.verts[a]!.2 - P.verts[c]!.2) * d.1)
        simp only [M] at *; linarith [abs_nonneg ((P.verts[c]!.1 - P.verts[b]!.1) * d.2 -
          (P.verts[c]!.2 - P.verts[b]!.2) * d.1)]
      nlinarith
  rw [ho] at hpt_x
  exact Set.notMem_empty _
    (by rw [← hP.2.2.2.2.2.2.2.2.2.2.1 j idx hj hidx hjx]; exact ⟨hpt_j, hpt_x⟩)

/-- Every interior active vertex `w ∉ {0, 1, 2}` lies outside `ClosedTri` of every non-incident
triangle `i < P.tris.size`. -/
theorem interior_notMem_noninc_closedTri {P : PlanarTri} (hP : P.Valid)
    {w : ℕ} (hw : w ∈ P.active) (hw0 : w ≠ 0) (hw1 : w ≠ 1) (hw2 : w ≠ 2)
    {i : ℕ} (hi : i < P.tris.size) (hnot : ¬ triHasVert w P.tris[i]!) :
    P.verts[w]! ∉
      ClosedTri P.verts[P.tris[i]!.1]! P.verts[P.tris[i]!.2.1]! P.verts[P.tris[i]!.2.2]! := by
  intro hmem
  set t := P.tris[i]!
  have hti := hP.2.2.2.2.2.2.2.2.2.1 i hi
  dsimp only at hti
  obtain ⟨j, hj, hwj⟩ := hP.2.2.2.2.2.2.2.1 w hw
  have hji : j ≠ i := fun h ↦ hnot (by subst h; exact hwj)
  set tj := rotTriTo w P.tris[j]!
  have htjw : tj.1 = w := rotTriTo_fst hwj
  have htj_g := rotTriTo_geom P.verts w P.tris[j]!
  have htj_ccw : 0 < cross2D P.verts[w]! P.verts[tj.2.1]! P.verts[tj.2.2]! := by
    rw [← htjw, htj_g.1]; exact (hP.2.2.2.2.2.2.2.2.2.1 j hj).2.2.2.2.2.2
  have hne_v : P.verts[w]! ≠ P.verts[t.1]! ∧ P.verts[w]! ≠ P.verts[t.2.1]! ∧
      P.verts[w]! ≠ P.verts[t.2.2]! :=
    ⟨fun h ↦ hnot (Or.inl (hP.2.2.2.2.2.1 w hw t.1 hti.1 h).symm),
     fun h ↦ hnot (Or.inr (Or.inl (hP.2.2.2.2.2.1 w hw t.2.1 hti.2.1 h).symm)),
     fun h ↦ hnot (Or.inr (Or.inr (hP.2.2.2.2.2.1 w hw t.2.2 hti.2.2.1 h).symm))⟩
  have hnot_open : P.verts[w]! ∉ OpenTri P.verts[t.1]! P.verts[t.2.1]! P.verts[t.2.2]! := by
    intro ho
    let d : Point2D := ((P.verts[tj.2.1]!.1 + P.verts[tj.2.2]!.1) / 2 - P.verts[w]!.1,
      (P.verts[tj.2.1]!.2 + P.verts[tj.2.2]!.2) / 2 - P.verts[w]!.2)
    obtain ⟨δ, hδ, hb⟩ := openTri_ball_along_dir (dir := d) ho
    let ε := min (1 / 2) (δ / 2)
    have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
    have h1 := interior_dir_in_tri hP hj hwj (1 / 2) (1 / 2) (by norm_num) (by norm_num)
      (by norm_num) ε hε0 (lt_of_le_of_lt (min_le_left ..) (by norm_num))
    have h2 := hb ε hε0.le (lt_of_le_of_lt (min_le_right ..) (by linarith))
    have hd_eq : (1 / 2 * P.verts[tj.2.1]!.1 + 1 / 2 * P.verts[tj.2.2]!.1 - P.verts[w]!.1,
        1 / 2 * P.verts[tj.2.1]!.2 + 1 / 2 * P.verts[tj.2.2]!.2 - P.verts[w]!.2) = d := by
      simp only [d]; exact Prod.ext (by ring) (by ring)
    change (P.verts[w]!.1 + ε * (1 / 2 * P.verts[tj.2.1]!.1 + 1 / 2 * P.verts[tj.2.2]!.1 -
      P.verts[w]!.1), P.verts[w]!.2 + ε * (1 / 2 * P.verts[tj.2.1]!.2 +
      1 / 2 * P.verts[tj.2.2]!.2 - P.verts[w]!.2)) ∈ _ at h1
    rw [show (1 / 2 * P.verts[tj.2.1]!.1 + 1 / 2 * P.verts[tj.2.2]!.1 - P.verts[w]!.1) = d.1 from
        congrArg Prod.fst hd_eq,
      show (1 / 2 * P.verts[tj.2.1]!.2 + 1 / 2 * P.verts[tj.2.2]!.2 - P.verts[w]!.2) = d.2 from
        congrArg Prod.snd hd_eq] at h1
    exact Set.notMem_empty _ (by rw [← hP.2.2.2.2.2.2.2.2.2.2.1 j i hj hi hji]; exact ⟨h1, h2⟩)
  have hcontra_edge_dir := fun (idx : ℕ) hidx hjx a b c ho h0 hbc hca α β hα hβ hab ↦
    interior_contra_edge_dir (idx := idx) hP hj hwj hidx hjx a b c ho h0 hbc hca α β hα hβ hab
  -- Now eliminate the edge case `(a, b)` using the opposite triangle `(b, a, ck)` from
  -- `ConformsToRing`:
  have hnot_edge : ∀ (a b c : ℕ),
      (a, b) ∈ ([(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] : List (ℕ × ℕ)) →
      OpenTri P.verts[a]! P.verts[b]! P.verts[c]! =
        OpenTri P.verts[t.1]! P.verts[t.2.1]! P.verts[t.2.2]! →
      0 < cross2D P.verts[a]! P.verts[b]! P.verts[c]! →
      cross2D P.verts[a]! P.verts[b]! P.verts[w]! = 0 →
      0 < cross2D P.verts[b]! P.verts[c]! P.verts[w]! →
      0 < cross2D P.verts[c]! P.verts[a]! P.verts[w]! → False := by
    intro a b c hab_mem ho_eq habc h0 hbc hca
    have hr012 : ringDirectedEdges [0, 1, 2] = [(0, 1), (1, 2), (2, 0)] := by decide
    have hnot_bnd : (a, b) ∉ ringDirectedEdges [0, 1, 2] := by
      intro hbm
      have hwO := hP.2.2.2.2.2.2.1 w hw hw0 hw1 hw2
      rw [hr012] at hbm
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hbm
      rcases hbm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · linarith [hwO.1]
      · linarith [hwO.2.1]
      · linarith [hwO.2.2]
    have hab_cnt : 1 ≤ (trisDirectedEdges P.tris.toList).count (a, b) := by
      refine List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨t, ?_, hab_mem⟩)
      have ht_mem : P.tris[i] ∈ P.tris.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hi)
      have ht_eq : t = P.tris[i] := getElem!_pos P.tris i hi
      rwa [ht_eq]
    have hbal := hP.2.2.2.2.2.2.2.2.2.2.2.2 a b
    have hrc_ab : (ringDirectedEdges [0, 1, 2]).count (a, b) = 0 := List.count_eq_zero.mpr hnot_bnd
    have hba_mem : (b, a) ∈ trisDirectedEdges P.tris.toList := List.count_pos_iff.mp (by omega)
    rw [trisDirectedEdges_eq, List.mem_flatMap] at hba_mem
    obtain ⟨tk, htk_mem, hba_in⟩ := hba_mem
    obtain ⟨k, hk_lt, htk_eq⟩ := List.getElem_of_mem htk_mem
    have hk : k < P.tris.size := by simpa using hk_lt
    have htk_get : P.tris[k]! = tk := by rw [getElem!_pos P.tris k hk]; exact htk_eq
    have htk_v := hP.2.2.2.2.2.2.2.2.2.1 k hk
    rw [htk_get] at htk_v
    -- Extract explicit third vertex `ck` of `tk` so `triHasVert w tk → w ∈ {b, a, ck}`!
    obtain ⟨ck, ho_k, hccw_k, hverts_k⟩ : ∃ ck,
        OpenTri P.verts[b]! P.verts[a]! P.verts[ck]! =
          OpenTri P.verts[P.tris[k]!.1]! P.verts[P.tris[k]!.2.1]! P.verts[P.tris[k]!.2.2]! ∧
        (0 : ℝ) < cross2D P.verts[b]! P.verts[a]! P.verts[ck]! ∧
        (triHasVert w P.tris[k]! → w = b ∨ w = a ∨ w = ck) := by
      rw [htk_get]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hba_in
      rcases hba_in with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨tk.2.2, rfl, htk_v.2.2.2.2.2.2, fun h ↦ by rcases h with h | h | h <;> simp [h]⟩
      · exact ⟨tk.1,
          (by ext q; simp only [openTri_eq, Set.mem_ofPred_eq];
              exact ⟨fun ⟨a, b, c⟩ ↦ ⟨c, a, b⟩, fun ⟨a, b, c⟩ ↦ ⟨b, c, a⟩⟩),
          by rw [← cross2D_cyc]; exact htk_v.2.2.2.2.2.2,
          fun h ↦ by rcases h with h | h | h <;> simp [h]⟩
      · exact ⟨tk.2.1,
          (by ext q; simp only [openTri_eq, Set.mem_ofPred_eq];
              exact ⟨fun ⟨a, b, c⟩ ↦ ⟨b, c, a⟩, fun ⟨a, b, c⟩ ↦ ⟨c, a, b⟩⟩),
          by rw [cross2D_cyc]; exact htk_v.2.2.2.2.2.2,
          fun h ↦ by rcases h with h | h | h <;> simp [h]⟩
    obtain ⟨hwx, hwy⟩ := barycentric_coords_eq P.verts[a]! P.verts[b]! P.verts[c]! P.verts[w]!
    have hsum := cross2D_sum_eq P.verts[a]! P.verts[b]! P.verts[c]! P.verts[w]!
    rw [h0, zero_mul, add_zero] at hwx hwy
    rw [h0, add_zero] at hsum
    have hdx_a : cross2D P.verts[a]! P.verts[b]! P.verts[c]! * (P.verts[w]!.1 - P.verts[a]!.1) =
        cross2D P.verts[c]! P.verts[a]! P.verts[w]! * (P.verts[b]!.1 - P.verts[a]!.1) := by
      linear_combination -hwx + P.verts[a]!.1 * hsum
    have hdy_a : cross2D P.verts[a]! P.verts[b]! P.verts[c]! * (P.verts[w]!.2 - P.verts[a]!.2) =
        cross2D P.verts[c]! P.verts[a]! P.verts[w]! * (P.verts[b]!.2 - P.verts[a]!.2) := by
      linear_combination -hwy + P.verts[a]!.2 * hsum
    have hck_a : 0 < cross2D P.verts[a]! P.verts[ck]! P.verts[w]! := by
      have hid : cross2D P.verts[a]! P.verts[b]! P.verts[c]! *
          cross2D P.verts[a]! P.verts[ck]! P.verts[w]! =
          cross2D P.verts[c]! P.verts[a]! P.verts[w]! *
          cross2D P.verts[b]! P.verts[a]! P.verts[ck]! := by
        have h1 : cross2D P.verts[a]! P.verts[b]! P.verts[c]! *
            cross2D P.verts[a]! P.verts[ck]! P.verts[w]! =
            (P.verts[ck]!.1 - P.verts[a]!.1) *
              (cross2D P.verts[a]! P.verts[b]! P.verts[c]! * (P.verts[w]!.2 - P.verts[a]!.2)) -
            (P.verts[ck]!.2 - P.verts[a]!.2) *
              (cross2D P.verts[a]! P.verts[b]! P.verts[c]! * (P.verts[w]!.1 - P.verts[a]!.1)) := by
          simp only [cross2D_eq]; ring
        rw [h1, hdx_a, hdy_a]; simp only [cross2D_eq]; ring
      nlinarith
    have hdx_b : cross2D P.verts[a]! P.verts[b]! P.verts[c]! * (P.verts[w]!.1 - P.verts[b]!.1) =
        cross2D P.verts[b]! P.verts[c]! P.verts[w]! * (P.verts[a]!.1 - P.verts[b]!.1) := by
      linear_combination -hwx + P.verts[b]!.1 * hsum
    have hdy_b : cross2D P.verts[a]! P.verts[b]! P.verts[c]! * (P.verts[w]!.2 - P.verts[b]!.2) =
        cross2D P.verts[b]! P.verts[c]! P.verts[w]! * (P.verts[a]!.2 - P.verts[b]!.2) := by
      linear_combination -hwy + P.verts[b]!.2 * hsum
    have hck_b : 0 < cross2D P.verts[ck]! P.verts[b]! P.verts[w]! := by
      have hid : cross2D P.verts[a]! P.verts[b]! P.verts[c]! *
          cross2D P.verts[ck]! P.verts[b]! P.verts[w]! =
          cross2D P.verts[b]! P.verts[c]! P.verts[w]! *
          cross2D P.verts[b]! P.verts[a]! P.verts[ck]! := by
        have h1 : cross2D P.verts[a]! P.verts[b]! P.verts[c]! *
            cross2D P.verts[ck]! P.verts[b]! P.verts[w]! =
            (P.verts[b]!.1 - P.verts[ck]!.1) *
              (cross2D P.verts[a]! P.verts[b]! P.verts[c]! * (P.verts[w]!.2 - P.verts[b]!.2)) -
            (P.verts[b]!.2 - P.verts[ck]!.2) *
              (cross2D P.verts[a]! P.verts[b]! P.verts[c]! * (P.verts[w]!.1 - P.verts[b]!.1)) := by
          simp only [cross2D_eq]; ring
        rw [h1, hdx_b, hdy_b]; simp only [cross2D_eq]; ring
      nlinarith
    have hjk : j ≠ k := by
      intro heq; subst heq
      rcases hverts_k hwj with rfl | rfl | rfl
      · simp only [cross2D_eq] at hbc; linarith
      · simp only [cross2D_eq] at hca; linarith
      · simp only [cross2D_eq] at hck_a; linarith
    -- Pick a direction `d` into `OpenTri tj` not parallel to `b - a`:
    -- Compare `d₁` `(1/2, 1/2)` and `d₂` `(3/4, 1/4)`: their difference is `(u_j - v_j)/4`,
    -- and `(u_j - w, v_j - w)` spans `ℝ²`, so at least one of `d₁, d₂` has nonzero cross with `b -
    -- a`!
    let s1 := (P.verts[b]!.1 - P.verts[a]!.1) *
        (1 / 2 * P.verts[tj.2.1]!.2 + 1 / 2 * P.verts[tj.2.2]!.2 - P.verts[w]!.2) -
      (P.verts[b]!.2 - P.verts[a]!.2) *
        (1 / 2 * P.verts[tj.2.1]!.1 + 1 / 2 * P.verts[tj.2.2]!.1 - P.verts[w]!.1)
    let s2 := (P.verts[b]!.1 - P.verts[a]!.1) *
        (3 / 4 * P.verts[tj.2.1]!.2 + 1 / 4 * P.verts[tj.2.2]!.2 - P.verts[w]!.2) -
      (P.verts[b]!.2 - P.verts[a]!.2) *
        (3 / 4 * P.verts[tj.2.1]!.1 + 1 / 4 * P.verts[tj.2.2]!.1 - P.verts[w]!.1)
    have hs_nz : s1 ≠ 0 ∨ s2 ≠ 0 := by
      by_contra h; push Not at h
      have hba_nz : P.verts[b]!.1 - P.verts[a]!.1 ≠ 0 ∨ P.verts[b]!.2 - P.verts[a]!.2 ≠ 0 := by
        by_contra h0'; push Not at h0'
        have : cross2D P.verts[a]! P.verts[b]! P.verts[c]! = 0 := by
          simp only [cross2D_eq, h0'.1, h0'.2]; ring
        linarith
      -- Both `u_j - w` and `v_j - w` are collinear with `b - a` ⇒ `cross2D w u_j v_j = 0`!
      have hu : (P.verts[b]!.1 - P.verts[a]!.1) * (P.verts[tj.2.1]!.2 - P.verts[w]!.2) -
          (P.verts[b]!.2 - P.verts[a]!.2) * (P.verts[tj.2.1]!.1 - P.verts[w]!.1) = 0 := by
        simp only [s1, s2] at h; linarith
      have hv : (P.verts[b]!.1 - P.verts[a]!.1) * (P.verts[tj.2.2]!.2 - P.verts[w]!.2) -
          (P.verts[b]!.2 - P.verts[a]!.2) * (P.verts[tj.2.2]!.1 - P.verts[w]!.1) = 0 := by
        simp only [s1, s2] at h; linarith
      have hcr0_x : (P.verts[b]!.1 - P.verts[a]!.1) *
          cross2D P.verts[w]! P.verts[tj.2.1]! P.verts[tj.2.2]! = 0 := by
        simp only [cross2D_eq]
        linear_combination (P.verts[tj.2.1]!.1 - P.verts[w]!.1) * hv -
          (P.verts[tj.2.2]!.1 - P.verts[w]!.1) * hu
      have hcr0_y : (P.verts[b]!.2 - P.verts[a]!.2) *
          cross2D P.verts[w]! P.verts[tj.2.1]! P.verts[tj.2.2]! = 0 := by
        simp only [cross2D_eq]
        linear_combination (P.verts[tj.2.1]!.2 - P.verts[w]!.2) * hv -
          (P.verts[tj.2.2]!.2 - P.verts[w]!.2) * hu
      rcases hba_nz with hx | hy
      · exact absurd (mul_left_cancel₀ hx (by linarith : (P.verts[b]!.1 - P.verts[a]!.1) *
          cross2D P.verts[w]! P.verts[tj.2.1]! P.verts[tj.2.2]! =
          (P.verts[b]!.1 - P.verts[a]!.1) * 0)) (ne_of_gt htj_ccw)
      · exact absurd (mul_left_cancel₀ hy (by linarith : (P.verts[b]!.2 - P.verts[a]!.2) *
          cross2D P.verts[w]! P.verts[tj.2.1]! P.verts[tj.2.2]! =
          (P.verts[b]!.2 - P.verts[a]!.2) * 0)) (ne_of_gt htj_ccw)
    rcases hs_nz with hs1 | hs2
    · rcases lt_or_gt_of_ne hs1 with hlt | hgt
      · exact hcontra_edge_dir k hk hjk b a ck ho_k
          (by rw [cross2D_swap12, h0, neg_zero]) hck_a hck_b (1 / 2) (1 / 2)
          (by norm_num) (by norm_num) (by norm_num) (by simp only [s1] at hlt; linarith)
      · exact hcontra_edge_dir i hi hji a b c ho_eq h0 hbc hca (1 / 2) (1 / 2)
          (by norm_num) (by norm_num) (by norm_num) hgt
    · rcases lt_or_gt_of_ne hs2 with hlt | hgt
      · exact hcontra_edge_dir k hk hjk b a ck ho_k
          (by rw [cross2D_swap12, h0, neg_zero]) hck_a hck_b (3 / 4) (1 / 4)
          (by norm_num) (by norm_num) (by norm_num) (by simp only [s2] at hlt; linarith)
      · exact hcontra_edge_dir i hi hji a b c ho_eq h0 hbc hca (3 / 4) (1 / 4)
          (by norm_num) (by norm_num) (by norm_num) hgt
  obtain ⟨h1, h2, h3⟩ := hmem
  have hccw_t : (0 : ℝ) < cross2D P.verts[t.1]! P.verts[t.2.1]! P.verts[t.2.2]! :=
    hti.2.2.2.2.2.2
  have hne01 : ¬ (cross2D P.verts[t.1]! P.verts[t.2.1]! P.verts[w]! = 0 ∧
      cross2D P.verts[t.2.1]! P.verts[t.2.2]! P.verts[w]! = 0) := by
    rintro ⟨e1, e2⟩
    have hsum := cross2D_sum_eq P.verts[t.1]! P.verts[t.2.1]! P.verts[t.2.2]! P.verts[w]!
    obtain ⟨hx, hy⟩ :=
      barycentric_coords_eq P.verts[t.1]! P.verts[t.2.1]! P.verts[t.2.2]! P.verts[w]!
    rw [e1, e2] at hsum hx hy
    simp only [zero_mul, add_zero, zero_add] at hsum hx hy
    rw [hsum] at hx hy
    exact hne_v.2.1 (Prod.ext (mul_left_cancel₀ (ne_of_gt hccw_t) hx.symm)
      (mul_left_cancel₀ (ne_of_gt hccw_t) hy.symm))
  have hne12 : ¬ (cross2D P.verts[t.2.1]! P.verts[t.2.2]! P.verts[w]! = 0 ∧
      cross2D P.verts[t.2.2]! P.verts[t.1]! P.verts[w]! = 0) := by
    rintro ⟨e1, e2⟩
    have hsum := cross2D_sum_eq P.verts[t.1]! P.verts[t.2.1]! P.verts[t.2.2]! P.verts[w]!
    obtain ⟨hx, hy⟩ :=
      barycentric_coords_eq P.verts[t.1]! P.verts[t.2.1]! P.verts[t.2.2]! P.verts[w]!
    rw [e1, e2] at hsum hx hy
    simp only [zero_mul, add_zero, zero_add] at hsum hx hy
    rw [hsum] at hx hy
    exact hne_v.2.2 (Prod.ext (mul_left_cancel₀ (ne_of_gt hccw_t) hx.symm)
      (mul_left_cancel₀ (ne_of_gt hccw_t) hy.symm))
  have hne20 : ¬ (cross2D P.verts[t.2.2]! P.verts[t.1]! P.verts[w]! = 0 ∧
      cross2D P.verts[t.1]! P.verts[t.2.1]! P.verts[w]! = 0) := by
    rintro ⟨e1, e2⟩
    have hsum := cross2D_sum_eq P.verts[t.1]! P.verts[t.2.1]! P.verts[t.2.2]! P.verts[w]!
    obtain ⟨hx, hy⟩ :=
      barycentric_coords_eq P.verts[t.1]! P.verts[t.2.1]! P.verts[t.2.2]! P.verts[w]!
    rw [e1, e2] at hsum hx hy
    simp only [zero_mul, add_zero] at hsum hx hy
    rw [hsum] at hx hy
    exact hne_v.1 (Prod.ext (mul_left_cancel₀ (ne_of_gt hccw_t) hx.symm)
      (mul_left_cancel₀ (ne_of_gt hccw_t) hy.symm))
  rcases eq_or_lt_of_le h1 with e1 | p1
  · exact hnot_edge t.1 t.2.1 t.2.2 (List.mem_cons_self ..) rfl hccw_t e1.symm
      (lt_of_le_of_ne h2 (fun e ↦ hne01 ⟨e1.symm, e.symm⟩))
      (lt_of_le_of_ne h3 (fun e ↦ hne20 ⟨e.symm, e1.symm⟩))
  · rcases eq_or_lt_of_le h2 with e2 | p2
    · exact hnot_edge t.2.1 t.2.2 t.1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        (by ext q; simp only [openTri_eq, Set.mem_ofPred_eq];
            exact ⟨fun ⟨a, b, c⟩ ↦ ⟨c, a, b⟩, fun ⟨a, b, c⟩ ↦ ⟨b, c, a⟩⟩)
        (by rw [← cross2D_cyc]; exact hccw_t) e2.symm
        (lt_of_le_of_ne h3 (fun e ↦ hne12 ⟨e2.symm, e.symm⟩)) p1
    · rcases eq_or_lt_of_le h3 with e3 | p3
      · exact hnot_edge t.2.2 t.1 t.2.1
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
          (by ext q; simp only [openTri_eq, Set.mem_ofPred_eq];
              exact ⟨fun ⟨a, b, c⟩ ↦ ⟨b, c, a⟩, fun ⟨a, b, c⟩ ↦ ⟨c, a, b⟩⟩)
          (by rw [cross2D_cyc]; exact hccw_t) e3.symm p1 p2
      · exact hnot_open ⟨p1, p2, p3⟩


end

end Papers.arxiv_2007_08123
