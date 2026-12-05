module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.MaxDualTri
public import Papers.arxiv_2007_08123.PlanarTriAngle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed 2-Sphere Triangulation Invariant for Perturbed 3D Lower Hulls

Provides the closed 2-sphere representation `SphereTri` and its validity invariant
`SphereTriValid R S st` over any subset `S ⊆ Finset.range R.size` (`3 ≤ S.card`) of a maximal
chain `R`. Faces are oriented triples `(a, b, c)`: finite lower-hull faces have `a, b, c ∈ S`,
while infinite convex-hull faces are canonically oriented as `(u, v, R.size)` (`u, v ∈ S`) with
edge `(u, v)` matched to the finite hull boundary edge `(v, u)`.

## Main definitions
* `SphereTri`: face array, symmetric half-edge `twins`, `alive` mask, and per-vertex incident face
  pointer `vertFace`.
* `triVert`, `faceConflicts`, `faceConflictsBool`: vertex-slot lookup and conflict predicates.
* `DualConnected`, `SphereTriValid`: closed 2-sphere validity invariant for `T(S)`.
* `nextAroundVert`: one-step twin walk around an active vertex `v ∈ S`.
* `initSphereTriM`, `extractFinFacesM`: base 4-face tetrahedron and `O(F)` finite-face extraction.

## Main results
* `openTri_disjoint_of_globalMax`: distinct globally valid lifted faces have disjoint `OpenTri`.
* `star_angle_sum_le_two_pi`, `ccw_cycle_angle_sum_ge_two_pi`, `halfplane_angle_sum_le_pi`:
  complex-angle bounds around a vertex.
* `sphereTriValid_fin_card_le`, `sphereTriValid_inf_card_le`, `sphereTriValid_alive_card_le`:
  `|F_fin| ≤ 2 |S|`, `|F_inf| ≤ |S|`, and `|F_alive| ≤ 3 |S|`.
* `sphereTriValid_star_single_cycle`: cyclic twin walk visits every alive face incident to `v ∈ S`.
* `sphereTriValid_seed_on_nbr`: Lemma 6 + `cone_linear_max_le` guarantee a conflicting face in the
  star of an `x`-neighbor `w ∈ S` of `r ∉ S`.
* `sphereTriValid_exists_nonconflict_inf`: every `r ∉ S` leaves at least one infinite face intact.
* `initSphereTriM_spec`, `extractFinFacesM_spec`: base validity and `IsPerturbedLowerHull` bridge.
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 1: Closed 2-sphere state, conflict predicates & validity invariant -/

/-- Closed 2-sphere triangulation state on a subset of sites `S ⊆ {0, ..., k - 1}` with sentinel
`∞ = k` stored in slot `2` of every infinite face `(u, v, k)`. -/
structure SphereTri where
  /-- Face triples `(a, b, c)`: finite (`a, b, c < k`) or infinite (`a, b < k, c = k`). -/
  faces : Array (ℕ × ℕ × ℕ)
  /-- Symmetric half-edge twins (`twins.size = 3 * faces.size`). -/
  twins : Array (ℕ × ℕ)
  /-- Alive flag per face (`alive.size = faces.size`). -/
  alive : Array Bool
  /-- Incident alive face `(f, slot)` for each active site `v < k` (`vertFace.size = k`). -/
  vertFace : Array (ℕ × ℕ)

/-- Vertex at slot `s ∈ {0, 1, 2}` of a triangle triple `t = (a, b, c)`. -/
@[expose] def triVert (t : ℕ × ℕ × ℕ) : ℕ → ℕ
  | 0 => t.1
  | 1 => t.2.1
  | _ => t.2.2

/-- Exact conflict predicate between a sphere face `t` (finite or canonical infinite `(u, v, k)`)
and a candidate new site `r < R.size`. -/
@[expose] def faceConflicts (R : Array Point2D) (t : ℕ × ℕ × ℕ) (r : ℕ) : Prop :=
  if t.2.2 = R.size then lexPos2 (cross2DMax R[t.1]! R[t.2.1]! R[r]!)
  else ¬lexPos4 (orientMax R[t.1]! R[t.2.1]! R[t.2.2]! R[r]!)

/-- Explicit case formula for `triVert t s`. -/
theorem triVert_eq (t : ℕ × ℕ × ℕ) (s : ℕ) :
    triVert t s = match s with | 0 => t.1 | 1 => t.2.1 | _ => t.2.2 := by
  cases s with | zero => rfl | succ n => cases n <;> rfl

/-- Characterization of `faceConflicts R t r`. -/
theorem faceConflicts_iff (R : Array Point2D) (t : ℕ × ℕ × ℕ) (r : ℕ) :
    faceConflicts R t r ↔
      if t.2.2 = R.size then lexPos2 (cross2DMax R[t.1]! R[t.2.1]! R[r]!)
      else ¬lexPos4 (orientMax R[t.1]! R[t.2.1]! R[t.2.2]! R[r]!) := Iff.rfl

/-- Decidable Boolean conflict test for `faceConflicts`. -/
noncomputable def faceConflictsBool (R : Array Point2D) (t : ℕ × ℕ × ℕ) (r : ℕ) : Bool :=
  if t.2.2 == R.size then lexPos2Bool (cross2DMax R[t.1]! R[t.2.1]! R[r]!)
  else !lexPos4Bool (orientMax R[t.1]! R[t.2.1]! R[t.2.2]! R[r]!)

/-- Exact bridge between `faceConflictsBool` and `faceConflicts`. -/
theorem faceConflictsBool_eq_true (R : Array Point2D) (t : ℕ × ℕ × ℕ) (r : ℕ) :
    faceConflictsBool R t r = true ↔ faceConflicts R t r := by
  simp only [faceConflictsBool, faceConflicts, beq_iff_eq]
  split_ifs
  · exact lexPos2Bool_eq_true _
  · cases h : lexPos4Bool (orientMax R[t.1]! R[t.2.1]! R[t.2.2]! R[r]!) <;>
      simp [← lexPos4Bool_eq_true, h]

/-- Single-step twin adjacency between two alive faces in `st`. -/
@[expose] def TwinAdj (st : SphereTri) (f₁ f₂ : ℕ) : Prop :=
  f₁ < st.faces.size ∧ st.alive[f₁]! = true ∧
  f₂ < st.faces.size ∧ st.alive[f₂]! = true ∧
  ∃ e < 3, (st.twins[3 * f₁ + e]!).1 = f₂

/-- Dual connectivity: every pair of alive faces is connected by a finite twin-edge path. -/
@[expose] def DualConnected (st : SphereTri) : Prop :=
  ∀ f₁ < st.faces.size, st.alive[f₁]! = true →
  ∀ f₂ < st.faces.size, st.alive[f₂]! = true →
    Relation.ReflTransGen (TwinAdj st) f₁ f₂

/-- Exact validity invariant of a closed 2-sphere triangulation `st` representing the perturbed
3D lower hull of active site subset `S ⊆ Finset.range R.size` (`3 ≤ S.card`). -/
@[expose] def SphereTriValid (R : Array Point2D) (S : Finset ℕ) (st : SphereTri) : Prop :=
  IsMaximalChain R.toList ∧
  3 ≤ S.card ∧
  (∀ m ∈ S, m < R.size) ∧
  st.twins.size = 3 * st.faces.size ∧
  st.alive.size = st.faces.size ∧
  st.vertFace.size = R.size ∧
  (∀ f < st.faces.size, st.alive[f]! = true →
    let t := st.faces[f]!
    t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
    ((t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S ∧
      lexPos2 (cross2DMax R[t.1]! R[t.2.1]! R[t.2.2]!) ∧
      ∀ m ∈ S, m ≠ t.1 → m ≠ t.2.1 → m ≠ t.2.2 →
        lexPos4 (orientMax R[t.1]! R[t.2.1]! R[t.2.2]! R[m]!)) ∨
     (t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 = R.size ∧
      ∀ m ∈ S, m ≠ t.1 → m ≠ t.2.1 →
        lexPos2 (cross2DMax R[t.2.1]! R[t.1]! R[m]!)))) ∧
  (∀ f₁ < st.faces.size, ∀ f₂ < st.faces.size,
    st.alive[f₁]! = true → st.alive[f₂]! = true → f₁ ≠ f₂ →
    ¬triCycEq st.faces[f₁]! st.faces[f₂]!) ∧
  (∀ f < st.faces.size, st.alive[f]! = true → ∀ e < 3,
    let tw := st.twins[3 * f + e]!
    tw.1 < st.faces.size ∧ st.alive[tw.1]! = true ∧ tw.2 < 3 ∧
    st.twins[3 * tw.1 + tw.2]! = (f, e) ∧
    triEdge st.faces[tw.1]! tw.2 = ((triEdge st.faces[f]! e).2, (triEdge st.faces[f]! e).1)) ∧
  (∀ v ∈ S,
    let vf := st.vertFace[v]!
    vf.1 < st.faces.size ∧ st.alive[vf.1]! = true ∧ vf.2 < 3 ∧
    triVert st.faces[vf.1]! vf.2 = v) ∧
  DualConnected st

/-- Set of alive face indices in `st`. -/
@[expose] def aliveFaceSet (st : SphereTri) : Finset ℕ :=
  (Finset.range st.faces.size).filter (fun f ↦ st.alive[f]! = true)

/-- Set of alive finite face indices in `st`. -/
@[expose] def aliveFinFaceSet (k : ℕ) (st : SphereTri) : Finset ℕ :=
  (aliveFaceSet st).filter (fun f ↦ st.faces[f]!.2.2 < k)

/-- Set of alive infinite face indices in `st`. -/
@[expose] def aliveInfFaceSet (k : ℕ) (st : SphereTri) : Finset ℕ :=
  (aliveFaceSet st).filter (fun f ↦ st.faces[f]!.2.2 = k)

/-- Set of alive faces incident to vertex `v`. -/
@[expose] noncomputable def vertStarSet (st : SphereTri) (v : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun f ↦ triHasVert v st.faces[f]!) (Classical.decPred _) (aliveFaceSet st)

/-- Degree of vertex `v` (number of alive faces incident to `v`). -/
@[expose] noncomputable def vertDeg (st : SphereTri) (v : ℕ) : ℕ :=
  (vertStarSet st v).card

/-- Advance one step around vertex `v = triVert st.faces[f]! s` by crossing outgoing edge `s`
of face `f` into its twin `(f', e')`, where `v` appears at slot `(e' + 1) % 3`. -/
@[expose] def nextAroundVert (st : SphereTri) (p : ℕ × ℕ) : ℕ × ℕ :=
  let tw := st.twins[3 * p.1 + p.2]!
  (tw.1, (tw.2 + 1) % 3)

/-- Filter formula for `aliveFaceSet st`. -/
theorem aliveFaceSet_eq (st : SphereTri) :
    aliveFaceSet st = (Finset.range st.faces.size).filter (fun f ↦ st.alive[f]! = true) := rfl

/-- Filter formula for `aliveFinFaceSet k st`. -/
theorem aliveFinFaceSet_eq (k : ℕ) (st : SphereTri) :
    aliveFinFaceSet k st = (aliveFaceSet st).filter (fun f ↦ st.faces[f]!.2.2 < k) := rfl

/-- Filter formula for `vertStarSet st v`. -/
theorem vertStarSet_eq (st : SphereTri) (v : ℕ) :
    vertStarSet st v =
      @Finset.filter ℕ (fun f ↦ triHasVert v st.faces[f]!) (Classical.decPred _)
        (aliveFaceSet st) := rfl

/-- `vertDeg st v` equals `(vertStarSet st v).card`. -/
theorem vertDeg_eq (st : SphereTri) (v : ℕ) : vertDeg st v = (vertStarSet st v).card := rfl

/-- Formula for `nextAroundVert st p`. -/
theorem nextAroundVert_eq (st : SphereTri) (p : ℕ × ℕ) :
    nextAroundVert st p =
      let tw := st.twins[3 * p.1 + p.2]!
      (tw.1, (tw.2 + 1) % 3) := rfl

/-- Exact relation between `triEdge t e` and `triVert t`. -/
theorem triEdge_eq_triVert (t : ℕ × ℕ × ℕ) {e : ℕ} (he : e < 3) :
    triEdge t e = (triVert t e, triVert t ((e + 1) % 3)) := by
  rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl <;> rfl

/-- Exact relation between `triHasVert v t` and `∃ s < 3, triVert t s = v`. -/
theorem triHasVert_iff_exists_slot (v : ℕ) (t : ℕ × ℕ × ℕ) :
    triHasVert v t ↔ ∃ s < 3, triVert t s = v := by
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- If `t` has distinct vertices and `triVert t s₁ = triVert t s₂` (`s₁, s₂ < 3`), `s₁ = s₂`. -/
theorem triVert_inj {t : ℕ × ℕ × ℕ} (h1 : t.1 ≠ t.2.1) (h2 : t.2.1 ≠ t.2.2) (h3 : t.2.2 ≠ t.1)
    {s₁ s₂ : ℕ} (hs₁ : s₁ < 3) (hs₂ : s₂ < 3) (heq : triVert t s₁ = triVert t s₂) :
    s₁ = s₂ := by
  rcases (show s₁ = 0 ∨ s₁ = 1 ∨ s₁ = 2 by omega) with rfl | rfl | rfl <;>
  rcases (show s₂ = 0 ∨ s₂ = 1 ∨ s₂ = 2 by omega) with rfl | rfl | rfl <;>
  simp only [triVert] at heq <;> omega

/-! ### Section 2: Perturbed lower-hull geometry, OpenTri disjointness & angle-sum bounds -/

/-- Cyclic invariance of `det4Pt` (two steps). -/
theorem det4Pt_cyc2 (a b c d : Point2D × ℝ) : det4Pt c a b d = det4Pt a b c d := by
  simp only [det4Pt_eq]; ring

/-- On a maximal chain `R`, distinct indices have distinct `x`-coordinates. -/
theorem maximalChain_x_inj {R : Array Point2D} (hchain : IsMaximalChain R.toList)
    {i j : ℕ} (hi : i < R.size) (hj : j < R.size) (hne : i ≠ j) : R[i]!.1 ≠ R[j]!.1 := by
  have hiL : i < R.toList.length := by simpa using hi
  have hjL : j < R.toList.length := by simpa using hj
  rw [getElem!_pos R i hi, getElem!_pos R j hj]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ne_of_lt (hchain i j hiL hjL hlt).1
  · exact ne_of_gt (hchain j i hjL hiL hgt).1

/-- Any two non-cyclically-equivalent strictly CCW lifted lower-hull triangles have disjoint
open interiors in the 2D projection. -/
theorem openTri_disjoint_of_globalMax {a₁ b₁ c₁ a₂ b₂ c₂ : Point2D × ℝ}
    (h1 : 0 < cross2D a₁.1 b₁.1 c₁.1) (h2 : 0 < cross2D a₂.1 b₂.1 c₂.1)
    (h1_ge : 0 ≤ det4Pt a₁ b₁ c₁ a₂ ∧ 0 ≤ det4Pt a₁ b₁ c₁ b₂ ∧ 0 ≤ det4Pt a₁ b₁ c₁ c₂)
    (h2_ge : 0 ≤ det4Pt a₂ b₂ c₂ a₁ ∧ 0 ≤ det4Pt a₂ b₂ c₂ b₁ ∧ 0 ≤ det4Pt a₂ b₂ c₂ c₁)
    (h1_strict : 0 < det4Pt a₁ b₁ c₁ a₂ ∨ 0 < det4Pt a₁ b₁ c₁ b₂ ∨ 0 < det4Pt a₁ b₁ c₁ c₂) :
    OpenTri a₁.1 b₁.1 c₁.1 ∩ OpenTri a₂.1 b₂.1 c₂.1 = ∅ := by
  ext X; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hX1 hX2
  have h1_le : ∀ p : Point2D × ℝ, 0 ≤ det4Pt a₁ b₁ c₁ p → triPlaneVal a₁ b₁ c₁ p.1 ≤ p.2 := by
    intro p hp; rw [det4Pt_eq_cross2D_mul_sub _ _ _ _ _ (ne_of_gt h1)] at hp; nlinarith
  have h1_lt : ∀ p : Point2D × ℝ, 0 < det4Pt a₁ b₁ c₁ p → triPlaneVal a₁ b₁ c₁ p.1 < p.2 := by
    intro p hp; rw [det4Pt_eq_cross2D_mul_sub _ _ _ _ _ (ne_of_gt h1)] at hp; nlinarith
  have h2_le : ∀ p : Point2D × ℝ, 0 ≤ det4Pt a₂ b₂ c₂ p → triPlaneVal a₂ b₂ c₂ p.1 ≤ p.2 := by
    intro p hp; rw [det4Pt_eq_cross2D_mul_sub _ _ _ _ _ (ne_of_gt h2)] at hp; nlinarith
  -- Barycentric expansion of `triPlaneVal a₁ b₁ c₁` on `a₂, b₂, c₂` and vice versa:
  have hlin : ∀ (u v w : Point2D × ℝ) (p q r : Point2D × ℝ) (Y : Point2D),
      cross2D u.1 v.1 w.1 ≠ 0 → cross2D p.1 q.1 r.1 ≠ 0 →
      cross2D p.1 q.1 r.1 * triPlaneVal u v w Y =
        cross2D q.1 r.1 Y * triPlaneVal u v w p.1 +
        cross2D r.1 p.1 Y * triPlaneVal u v w q.1 +
        cross2D p.1 q.1 Y * triPlaneVal u v w r.1 := by
    intro u v w p q r Y hu hp
    simp only [triPlaneVal_eq]
    field_simp [hu, hp]
    simp only [cross2D_eq]; ring
  have hE1 := hlin a₁ b₁ c₁ a₂ b₂ c₂ X (ne_of_gt h1) (ne_of_gt h2)
  have hE2 := hlin a₂ b₂ c₂ a₁ b₁ c₁ X (ne_of_gt h2) (ne_of_gt h1)
  have hT2 : cross2D a₂.1 b₂.1 c₂.1 * triPlaneVal a₂ b₂ c₂ X =
      cross2D b₂.1 c₂.1 X * a₂.2 + cross2D c₂.1 a₂.1 X * b₂.2 +
      cross2D a₂.1 b₂.1 X * c₂.2 := by
    simp only [triPlaneVal_eq]; field_simp [ne_of_gt h2]
  have hT1 : cross2D a₁.1 b₁.1 c₁.1 * triPlaneVal a₁ b₁ c₁ X =
      cross2D b₁.1 c₁.1 X * a₁.2 + cross2D c₁.1 a₁.1 X * b₁.2 +
      cross2D a₁.1 b₁.1 X * c₁.2 := by
    simp only [triPlaneVal_eq]; field_simp [ne_of_gt h1]
  have hle_21 : triPlaneVal a₂ b₂ c₂ X ≤ triPlaneVal a₁ b₁ c₁ X := by
    have h1a := h2_le a₁ h2_ge.1
    have h1b := h2_le b₁ h2_ge.2.1
    have h1c := h2_le c₁ h2_ge.2.2
    have hmul : cross2D a₁.1 b₁.1 c₁.1 * triPlaneVal a₂ b₂ c₂ X ≤
        cross2D a₁.1 b₁.1 c₁.1 * triPlaneVal a₁ b₁ c₁ X := by
      rw [hE2, hT1]; nlinarith [hX1.1, hX1.2.1, hX1.2.2]
    nlinarith
  have hlt_12 : triPlaneVal a₁ b₁ c₁ X < triPlaneVal a₂ b₂ c₂ X := by
    have h2a := h1_le a₂ h1_ge.1
    have h2b := h1_le b₂ h1_ge.2.1
    have h2c := h1_le c₂ h1_ge.2.2
    have hmul : cross2D a₂.1 b₂.1 c₂.1 * triPlaneVal a₁ b₁ c₁ X <
        cross2D a₂.1 b₂.1 c₂.1 * triPlaneVal a₂ b₂ c₂ X := by
      rw [hE1, hT2]
      rcases h1_strict with hs | hs | hs
      · have := h1_lt a₂ hs; nlinarith [hX2.1, hX2.2.1, hX2.2.2]
      · have := h1_lt b₂ hs; nlinarith [hX2.1, hX2.2.1, hX2.2.2]
      · have := h1_lt c₂ hs; nlinarith [hX2.1, hX2.2.1, hX2.2.2]
    nlinarith
  linarith

/-- Any two non-cyclically-equivalent triples of distinct vertices that are both strictly CCW
cannot share the same 3-element vertex set (since odd permutations reverse `cross2D`). -/
theorem exists_not_mem_of_not_triCycEq {t₁ t₂ : ℕ × ℕ × ℕ} {P : ℕ → Point2D}
    (h1 : 0 < cross2D (P t₁.1) (P t₁.2.1) (P t₁.2.2))
    (h2 : 0 < cross2D (P t₂.1) (P t₂.2.1) (P t₂.2.2))
    (hnc : ¬triCycEq t₁ t₂) :
    (t₂.1 ≠ t₁.1 ∧ t₂.1 ≠ t₁.2.1 ∧ t₂.1 ≠ t₁.2.2) ∨
    (t₂.2.1 ≠ t₁.1 ∧ t₂.2.1 ≠ t₁.2.1 ∧ t₂.2.1 ≠ t₁.2.2) ∨
    (t₂.2.2 ≠ t₁.1 ∧ t₂.2.2 ≠ t₁.2.1 ∧ t₂.2.2 ≠ t₁.2.2) := by
  by_contra h
  push Not at h
  rcases h with ⟨hA, hB, hC⟩
  have hne1 : t₂.1 ≠ t₂.2.1 := fun he ↦ by rw [he] at h2; simp only [cross2D_eq] at h2; linarith
  have hne2 : t₂.2.1 ≠ t₂.2.2 := fun he ↦ by rw [he] at h2; simp only [cross2D_eq] at h2; linarith
  have hne3 : t₂.2.2 ≠ t₂.1 := fun he ↦ by rw [he] at h2; simp only [cross2D_eq] at h2; linarith
  have ha : t₂.1 = t₁.1 ∨ t₂.1 = t₁.2.1 ∨ t₂.1 = t₁.2.2 := by tauto
  have hb : t₂.2.1 = t₁.1 ∨ t₂.2.1 = t₁.2.1 ∨ t₂.2.1 = t₁.2.2 := by tauto
  have hc : t₂.2.2 = t₁.1 ∨ t₂.2.2 = t₁.2.1 ∨ t₂.2.2 = t₁.2.2 := by tauto
  rcases t₁ with ⟨a1, b1, c1⟩; rcases t₂ with ⟨a2, b2, c2⟩
  dsimp only at h1 h2 hnc hne1 hne2 hne3 ha hb hc
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    try (first | exact hne1 rfl | exact hne2 rfl | exact hne3 rfl |
      exact hnc (Or.inl rfl) | exact hnc (Or.inr (Or.inl rfl)) |
      exact hnc (Or.inr (Or.inr rfl)))
  all_goals
    simp only [cross2D_eq] at h1 h2; linarith

/-- Helper: minimum positive radius over a list of triangles around `O`. -/
private theorem exists_min_pos_radius {O : Point2D} (L : List (Point2D × Point2D))
    (hccw : ∀ p ∈ L, 0 < cross2D O p.1 p.2) :
    ∃ r > 0, ∀ p ∈ L, ∀ θ : ℝ, 0 < θ → θ < 2 * Real.pi → ∀ ε : ℝ, 0 < ε → ε < r →
      (∃ I ∈ triIntervals O p.1 p.2, I.1 < θ ∧ θ < I.2) →
      (O.1 + ε * Real.cos θ, O.2 + ε * Real.sin θ) ∈ OpenTri O p.1 p.2 := by
  induction L with
  | nil => exact ⟨1, one_pos, fun _ h ↦ by simp at h⟩
  | cons hd tl ih =>
    have hhd := hccw hd List.mem_cons_self
    obtain ⟨r1, hr1, hsec⟩ := sector_trig_strict hhd
    obtain ⟨r2, hr2, htl⟩ := ih (fun p hp ↦ hccw p (List.mem_cons_of_mem _ hp))
    refine ⟨min r1 r2, lt_min hr1 hr2, fun p hp θ hθ0 hθ2 ε hε0 hεr ⟨I, hI, hI1, hI2⟩ ↦ ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp'
    · have hlt1 : ε < r1 := lt_of_lt_of_le hεr (min_le_left _ _)
      refine (hsec θ hθ0 hθ2 ε hε0 hlt1).1 ?_
      simp only [triIntervals_eq] at hI
      split_ifs at hI with hle
      · simp only [List.mem_singleton] at hI; subst hI
        left; exact ⟨hI1, lt_min hθ2 hI2⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hI
        rcases hI with rfl | rfl
        · left; exact ⟨hI1, lt_min hI2 (by linarith)⟩
        · right; exact ⟨by linarith, hI1, hI2⟩
    · exact htl p hp' θ hθ0 hθ2 ε hε0 (lt_of_lt_of_le hεr (min_le_right _ _)) ⟨I, hI, hI1, hI2⟩

/-- Helper: if two open intervals from `triIntervals` of open-disjoint triangles around `O`
shared a point `θ ∈ (0, 2π)`, the corresponding triangles would overlap. -/
private theorem triIntervals_flatMap_disjoint {O : Point2D} (L : List (Point2D × Point2D))
    (hccw : ∀ p ∈ L, 0 < cross2D O p.1 p.2)
    (hdisj : ∀ i j (hi : i < L.length) (hj : j < L.length), i ≠ j →
      OpenTri O L[i].1 L[i].2 ∩ OpenTri O L[j].1 L[j].2 = ∅) :
    let IV := L.flatMap fun p ↦ triIntervals O p.1 p.2
    ∀ i j (hi : i < IV.length) (hj : j < IV.length), i ≠ j →
      ∀ θ : ℝ, ¬(IV[i].1 < θ ∧ θ < IV[i].2 ∧ IV[j].1 < θ ∧ θ < IV[j].2) := by
  intro IV
  obtain ⟨r, hr, hrad⟩ := exists_min_pos_radius L hccw
  -- Map each index of `IV` back to its source triangle index in `L`:
  have hdecomp : ∀ (M : List (Point2D × Point2D)),
      (∀ p ∈ M, 0 < cross2D O p.1 p.2) →
      (∀ i j (hi : i < M.length) (hj : j < M.length), i ≠ j →
        OpenTri O M[i].1 M[i].2 ∩ OpenTri O M[j].1 M[j].2 = ∅) →
      (∀ p ∈ M, ∀ θ : ℝ, 0 < θ → θ < 2 * Real.pi →
        (∃ I ∈ triIntervals O p.1 p.2, I.1 < θ ∧ θ < I.2) →
        (O.1 + (r / 2) * Real.cos θ, O.2 + (r / 2) * Real.sin θ) ∈ OpenTri O p.1 p.2) →
      let JM := M.flatMap fun p ↦ triIntervals O p.1 p.2
      ∀ i j (hi : i < JM.length) (hj : j < JM.length), i ≠ j →
        ∀ θ : ℝ, ¬(JM[i].1 < θ ∧ θ < JM[i].2 ∧ JM[j].1 < θ ∧ θ < JM[j].2) := by
    intro M
    induction M with
    | nil => intro _ _ _ JM i _ hi; simp [JM] at hi
    | cons hd tl ih =>
      intro hM_ccw hM_disj hM_rad JM i j hi hj hne θ ⟨hi1, hi2, hj1, hj2⟩
      have hhd_ccw := hM_ccw hd List.mem_cons_self
      set A := triIntervals O hd.1 hd.2
      set B := tl.flatMap fun p ↦ triIntervals O p.1 p.2
      have hJM : JM = A ++ B := rfl
      have hJM_len : JM.length = A.length + B.length := by simp [hJM]
      have hA_disj : ∀ a b (ha : a < A.length) (hb : b < A.length), a ≠ b →
          ∀ x : ℝ, ¬(A[a].1 < x ∧ x < A[a].2 ∧ A[b].1 < x ∧ x < A[b].2) := by
        have hαA := arg0_bounds (toC hd.1 - toC O)
        have hα := ccwAngle_bounds hhd_ccw
        intro a b ha hb hab x ⟨h1, h2, h3, h4⟩
        simp only [A, triIntervals_eq] at ha hb h1 h2 h3 h4
        split_ifs at ha hb h1 h2 h3 h4 with hle
        · simp only [List.length_singleton] at ha hb; omega
        · simp only [List.length_cons, List.length_nil] at ha hb
          rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
          rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
          · exact hab rfl
          · simp at h1 h2 h3 h4; linarith
          · simp at h1 h2 h3 h4; linarith
          · exact hab rfl
      have hB_disj := ih (fun p hp ↦ hM_ccw p (List.mem_cons_of_mem _ hp))
        (fun a b ha hb hab ↦ hM_disj (a + 1) (b + 1) (by simp; omega) (by simp; omega)
          (by omega))
        (fun p hp ↦ hM_rad p (List.mem_cons_of_mem _ hp))
      have hAB_contra : ∀ (a : ℕ) (ha : a < A.length) (b : ℕ) (hb : b < B.length),
          A[a].1 < θ → θ < A[a].2 → B[b].1 < θ → θ < B[b].2 → False := by
        intro a ha b hb h1 h2 h3 h4
        have hvA := triIntervals_valid hhd_ccw A[a] (List.getElem_mem ha)
        have hθ0 : 0 < θ := lt_of_le_of_lt hvA.1 h1
        have hθ2 : θ < 2 * Real.pi := lt_of_lt_of_le h2 hvA.2.2
        have hmem_B : B[b] ∈ tl.flatMap fun p ↦ triIntervals O p.1 p.2 := List.getElem_mem hb
        obtain ⟨q, hq_mem, hq_I⟩ := List.mem_flatMap.mp hmem_B
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq_mem
        have hp1 := hM_rad hd List.mem_cons_self θ hθ0 hθ2 ⟨A[a], List.getElem_mem ha, h1, h2⟩
        have hp2 := hM_rad tl[k] (List.mem_cons_of_mem _ (List.getElem_mem hk)) θ hθ0 hθ2
          ⟨B[b], hq_I, h3, h4⟩
        have hdis := hM_disj 0 (k + 1) (by simp) (by simp; omega) (by omega)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hdis
        have : (O.1 + (r / 2) * Real.cos θ, O.2 + (r / 2) * Real.sin θ) ∈
            OpenTri O hd.1 hd.2 ∩ OpenTri O tl[k].1 tl[k].2 := ⟨hp1, hp2⟩
        rw [hdis] at this; exact this
      by_cases hiA : i < A.length <;> by_cases hjA : j < A.length
      · have hgi : JM[i] = A[i] := List.getElem_append_left hiA
        have hgj : JM[j] = A[j] := List.getElem_append_left hjA
        rw [hgi] at hi1 hi2; rw [hgj] at hj1 hj2
        exact hA_disj i j hiA hjA hne θ ⟨hi1, hi2, hj1, hj2⟩
      · have hjB : j - A.length < B.length := by omega
        have hgi : JM[i] = A[i] := List.getElem_append_left hiA
        have hgj : JM[j] = B[j - A.length] := List.getElem_append_right (Nat.le_of_not_lt hjA)
        rw [hgi] at hi1 hi2; rw [hgj] at hj1 hj2
        exact hAB_contra i hiA (j - A.length) hjB hi1 hi2 hj1 hj2
      · have hiB : i - A.length < B.length := by omega
        have hgi : JM[i] = B[i - A.length] := List.getElem_append_right (Nat.le_of_not_lt hiA)
        have hgj : JM[j] = A[j] := List.getElem_append_left hjA
        rw [hgi] at hi1 hi2; rw [hgj] at hj1 hj2
        exact hAB_contra j hjA (i - A.length) hiB hj1 hj2 hi1 hi2
      · have hiB : i - A.length < B.length := by omega
        have hjB : j - A.length < B.length := by omega
        have hgi : JM[i] = B[i - A.length] := List.getElem_append_right (Nat.le_of_not_lt hiA)
        have hgj : JM[j] = B[j - A.length] := List.getElem_append_right (Nat.le_of_not_lt hjA)
        rw [hgi] at hi1 hi2; rw [hgj] at hj1 hj2
        exact hB_disj (i - A.length) (j - A.length) hiB hjB (by omega) θ ⟨hi1, hi2, hj1, hj2⟩
  exact hdecomp L hccw hdisj (fun p hp θ hθ0 hθ2 ↦ hrad p hp θ hθ0 hθ2 (r / 2) (by linarith)
    (by linarith))

/-- Open-disjoint CCW triangles sharing a common vertex `O` have interior angles summing to at most
`2π`. -/
theorem star_angle_sum_le_two_pi {O : Point2D} (L : List (Point2D × Point2D))
    (hccw : ∀ p ∈ L, 0 < cross2D O p.1 p.2)
    (hdisj : ∀ i j (hi : i < L.length) (hj : j < L.length), i ≠ j →
      OpenTri O L[i].1 L[i].2 ∩ OpenTri O L[j].1 L[j].2 = ∅) :
    (L.map fun p ↦ ccwAngle O p.1 p.2).sum ≤ 2 * Real.pi := by
  set IV := L.flatMap fun p ↦ triIntervals O p.1 p.2
  have hsum_eq : (IV.map fun q ↦ q.2 - q.1).sum = (L.map fun p ↦ ccwAngle O p.1 p.2).sum := by
    induction L with
    | nil => simp [IV]
    | cons hd tl ih =>
      simp only [IV, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, triIntervals_sum]
      congr 1
      exact ih (fun p hp ↦ hccw p (List.mem_cons_of_mem _ hp))
        (fun i j hi hj hne ↦ hdisj (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega))
  rw [← hsum_eq]
  refine open_intervals_sum_le (by linarith [Real.pi_pos]) IV ?_
    (triIntervals_flatMap_disjoint L hccw hdisj)
  intro q hq
  obtain ⟨p, hp, hq'⟩ := List.mem_flatMap.mp hq
  exact triIntervals_valid (hccw p hp) q hq'

/-- If every open-disjoint CCW triangle `(O, A, B)` around `O` lies in the closed half-plane
`{X | cross2D O W X ≤ 0}` (`W ≠ O`), then their angles at `O` sum to at most `π`. -/
theorem halfplane_angle_sum_le_pi {O W : Point2D} (hWO : W ≠ O) (L : List (Point2D × Point2D))
    (hccw : ∀ p ∈ L, 0 < cross2D O p.1 p.2)
    (hhp : ∀ p ∈ L, cross2D O W p.1 ≤ 0 ∧ cross2D O W p.2 ≤ 0)
    (hdisj : ∀ i j (hi : i < L.length) (hj : j < L.length), i ≠ j →
      OpenTri O L[i].1 L[i].2 ∩ OpenTri O L[j].1 L[j].2 = ∅) :
    (L.map fun p ↦ ccwAngle O p.1 p.2).sum ≤ Real.pi := by
  have hW_ne : toC W - toC O ≠ 0 := by
    intro h0
    exact hWO (Prod.ext (sub_eq_zero.mp (congrArg Complex.re h0))
      (sub_eq_zero.mp (congrArg Complex.im h0)))
  have hden : 0 < (W.1 - O.1) ^ 2 + (W.2 - O.2) ^ 2 := by
    by_contra hle
    have h1 : W.1 - O.1 = 0 := by nlinarith [sq_nonneg (W.1 - O.1), sq_nonneg (W.2 - O.2)]
    have h2 : W.2 - O.2 = 0 := by nlinarith [sq_nonneg (W.1 - O.1), sq_nonneg (W.2 - O.2)]
    exact hWO (Prod.ext (by linarith) (by linarith))
  -- Rotate by `rotAround O W` so `O ↦ (0, 0)` and `W ↦ (1, 0)`:
  let rot := rotAround O W
  have hrotO : rot O = (0, 0) := by simp [rot, rotAround_eq]
  have hrotW : rot W = (1, 0) := by
    simp only [rot, rotAround_eq, div_self hW_ne, Complex.one_re, Complex.one_im]
  let L' : List (Point2D × Point2D) := L.map fun p ↦ (rot p.1, rot p.2)
  have hL'_ccw : ∀ q ∈ L', 0 < cross2D (0, 0) q.1 q.2 := by
    intro q hq; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    rw [← hrotO, rotAround_cross2D hW_ne]; exact div_pos (hccw p hp) hden
  have hL'_disj : ∀ i j (hi : i < L'.length) (hj : j < L'.length), i ≠ j →
      OpenTri (0, 0) L'[i].1 L'[i].2 ∩ OpenTri (0, 0) L'[j].1 L'[j].2 = ∅ := by
    intro i j hi hj hne
    have hi' : i < L.length := by simpa [L'] using hi
    have hj' : j < L.length := by simpa [L'] using hj
    ext Y; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hY1 hY2
    -- Inverse rotation `invRot Y = O + (W - O) * Y`:
    let zX : ℂ := toC O + (toC W - toC O) * toC Y
    let X : Point2D := (zX.re, zX.im)
    have hrotX : rot X = Y := by
      have htoC : toC X = zX := Complex.ext rfl rfl
      simp only [rot, rotAround_eq, htoC, zX, add_sub_cancel_left, mul_div_cancel_left₀ _ hW_ne]
      exact Prod.ext rfl rfl
    have hmem : ∀ p : Point2D × Point2D, Y ∈ OpenTri (0, 0) (rot p.1) (rot p.2) →
        X ∈ OpenTri O p.1 p.2 := by
      intro p ⟨c1, c2, c3⟩
      rw [← hrotO] at c1 c3; rw [← hrotX] at c1 c2 c3
      rw [rotAround_cross2D hW_ne] at c1 c2 c3
      exact ⟨(div_pos_iff_of_pos_right hden).mp c1,
        (div_pos_iff_of_pos_right hden).mp c2, (div_pos_iff_of_pos_right hden).mp c3⟩
    have hgi : L'[i] = (rot L[i].1, rot L[i].2) := by simp [L']
    have hgj : L'[j] = (rot L[j].1, rot L[j].2) := by simp [L']
    rw [hgi] at hY1; rw [hgj] at hY2
    have hX : X ∈ OpenTri O L[i].1 L[i].2 ∩ OpenTri O L[j].1 L[j].2 :=
      ⟨hmem L[i] hY1, hmem L[j] hY2⟩
    rw [hdisj i j hi' hj' hne] at hX; exact hX
  have hL'_sum : (L'.map fun q ↦ ccwAngle (0, 0) q.1 q.2).sum =
      (L.map fun p ↦ ccwAngle O p.1 p.2).sum := by
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun p _ ↦ ?_
    simp only [Function.comp_apply]
    rw [← hrotO]; exact rotAround_ccwAngle hW_ne
  -- Every triangle in `L'` has both vertices in `{y ≤ 0}`, so `OpenTri` is disjoint from `{y > 0}`:
  have hL'_neg : ∀ q ∈ L', ∀ Y ∈ OpenTri (0, 0) q.1 q.2, Y.2 < 0 := by
    intro q hq Y hY
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    have hhp1 : (rot p.1).2 ≤ 0 := by
      have h1 : cross2D (0, 0) (1, 0) (rot p.1) = (rot p.1).2 := by simp [cross2D_eq]
      rw [← h1, ← hrotO, ← hrotW, rotAround_cross2D hW_ne]
      exact div_nonpos_of_nonpos_of_nonneg (hhp p hp).1 hden.le
    have hhp2 : (rot p.2).2 ≤ 0 := by
      have h2 : cross2D (0, 0) (1, 0) (rot p.2) = (rot p.2).2 := by simp [cross2D_eq]
      rw [← h2, ← hrotO, ← hrotW, rotAround_cross2D hW_ne]
      exact div_nonpos_of_nonpos_of_nonneg (hhp p hp).2 hden.le
    have hcpos := hL'_ccw (rot p.1, rot p.2) hq
    have h0 : (rot p.1).2 ≠ 0 ∨ (rot p.2).2 ≠ 0 := by
      by_contra hboth; push Not at hboth
      simp only [cross2D_eq, hboth.1, hboth.2] at hcpos; linarith
    have hsum := cross2D_sum_eq (0, 0) (rot p.1) (rot p.2) Y
    have hby := (barycentric_coords_eq (0, 0) (rot p.1) (rot p.2) Y).2
    have hneg : cross2D (rot p.2) (0, 0) Y * (rot p.1).2 +
        cross2D (0, 0) (rot p.1) Y * (rot p.2).2 < 0 := by
      rcases h0 with h0 | h0
      · have hlt : (rot p.1).2 < 0 := lt_of_le_of_ne hhp1 h0
        nlinarith [hY.1, hY.2.2]
      · have hlt : (rot p.2).2 < 0 := lt_of_le_of_ne hhp2 h0
        nlinarith [hY.1, hY.2.2]
    nlinarith
  -- Prepend `(0, π)` to `IV` (disjoint from all intervals in `IV` because `sin θ > 0` on `(0, π)`):
  set IV := L'.flatMap fun q ↦ triIntervals (0, 0) q.1 q.2
  obtain ⟨r, hr, hrad⟩ := exists_min_pos_radius L' hL'_ccw
  have hIV_disj := triIntervals_flatMap_disjoint L' hL'_ccw hL'_disj
  have hpi_disj : ∀ I ∈ IV, ∀ θ : ℝ, ¬(0 < θ ∧ θ < Real.pi ∧ I.1 < θ ∧ θ < I.2) := by
    intro I hI θ ⟨h0, hpi, hI1, hI2⟩
    obtain ⟨q, hq, hqI⟩ := List.mem_flatMap.mp hI
    have hmem := hrad q hq θ h0 (by linarith [Real.pi_pos]) (r / 2) (by linarith) (by linarith)
      ⟨I, hqI, hI1, hI2⟩
    have hneg := hL'_neg q hq _ hmem
    have hpos : 0 < (r / 2) * Real.sin θ :=
      mul_pos (by linarith) (Real.sin_pos_of_pos_of_lt_pi h0 hpi)
    simp only [zero_add] at hneg
    linarith
  have hall := open_intervals_sum_le (W := 2 * Real.pi) (by linarith [Real.pi_pos])
    ((0, Real.pi) :: IV)
    (fun q hq ↦ by
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨le_rfl, Real.pi_pos, by linarith [Real.pi_pos]⟩
      · obtain ⟨p, hp, hpq⟩ := List.mem_flatMap.mp hq'
        exact triIntervals_valid (hL'_ccw p hp) q hpq)
    (fun i j hi hj hne θ ⟨hi1, hi2, hj1, hj2⟩ ↦ by
      cases i with
      | zero =>
        cases j with
        | zero => exact hne rfl
        | succ j' =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hi1 hi2 hj1 hj2
          exact hpi_disj (IV[j']'(by simp at hj; omega)) (List.getElem_mem _) θ
            ⟨hi1, hi2, hj1, hj2⟩
      | succ i' =>
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hi1 hi2 hj1 hj2
          exact hpi_disj (IV[i']'(by simp at hi; omega)) (List.getElem_mem _) θ
            ⟨hj1, hj2, hi1, hi2⟩
        | succ j' =>
          simp only [List.getElem_cons_succ] at hi1 hi2 hj1 hj2
          exact hIV_disj i' j' (by simp at hi; omega) (by simp at hj; omega) (by omega) θ
            ⟨hi1, hi2, hj1, hj2⟩)
  have hIV_sum : (IV.map fun q ↦ q.2 - q.1).sum =
      (L'.map fun q ↦ ccwAngle (0, 0) q.1 q.2).sum := by
    have hgen : ∀ M : List (Point2D × Point2D),
        ((M.flatMap fun q ↦ triIntervals (0, 0) q.1 q.2).map fun q ↦ q.2 - q.1).sum =
        (M.map fun q ↦ ccwAngle (0, 0) q.1 q.2).sum := fun M ↦ by
      induction M with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, triIntervals_sum, ih]
    exact hgen L'
  simp only [List.map_cons, List.sum_cons, sub_zero] at hall
  linarith

/-- Any nonempty cyclic chain of strictly CCW rays `(O, v_0, v_1), ..., (O, v_{m-1}, v_0)`
around `O` has total interior angle `≥ 2π`. -/
theorem ccw_cycle_angle_sum_ge_two_pi {O : Point2D} (V : List Point2D) (hne : 0 < V.length)
    (hccw : ∀ i (hi : i < V.length), 0 < cross2D O V[i] V[(i + 1) % V.length]!) :
    2 * Real.pi ≤
      ((List.range V.length).map fun i ↦ ccwAngle O V[i]! V[(i + 1) % V.length]!).sum := by
  have hv_ne : ∀ i (hi : i < V.length), toC V[i]! - toC O ≠ 0 := fun i hi ↦ by
    rw [getElem!_pos V i hi]; exact (toC_sub_ne_zero (hccw i hi)).1
  -- Telescoping product of `z_i = (V[i+1] - O) / (V[i] - O)` equals `1`:
  let z : ℕ → ℂ := fun i ↦ (toC V[(i + 1) % V.length]! - toC O) / (toC V[i]! - toC O)
  have hprod_aux : ∀ k ≤ V.length,
      ((List.range k).map z).prod * (toC V[0]! - toC O) =
        toC V[k % V.length]! - toC O := by
    intro k hk; induction k with
    | zero => simp [Nat.zero_mod]
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, mul_comm _ (z m), mul_assoc, ih (by omega)]
      have hmod : m % V.length = m := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      exact div_mul_cancel₀ _ (hv_ne m (by omega))
  have hprod1 : ((List.range V.length).map z).prod = 1 := by
    have h := hprod_aux V.length le_rfl
    rw [Nat.mod_self] at h
    exact mul_right_cancel₀ (hv_ne 0 hne) (by rw [h, one_mul])
  -- Product of norms `‖z_i‖` is `1` and `∏ (z_i / ‖z_i‖) = exp (i * ∑ arg z_i)`:
  have harg_eq : ∀ i < V.length, (z i).arg = ccwAngle O V[i]! V[(i + 1) % V.length]! :=
    fun i _ ↦ rfl
  have hpos_arg : ∀ i < V.length, 0 < (z i).arg := fun i hi ↦ by
    rw [harg_eq i hi, getElem!_pos V i hi]
    exact (ccwAngle_bounds (hccw i hi)).1
  have hsum_pos : 0 < ((List.range V.length).map fun i ↦ (z i).arg).sum := by
    have hsub : ∀ k ≤ V.length, 0 < k → 0 < ((List.range k).map fun i ↦ (z i).arg).sum := by
      intro k hk hkp; induction k with
      | zero => omega
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
        have h1 := hpos_arg m (by omega)
        by_cases hm : m = 0
        · subst hm; simpa using h1
        · linarith [ih (by omega) (by omega)]
    exact hsub V.length le_rfl hne
  have hpolar : ∀ (L : List ℕ),
      (L.map z).prod =
        (((L.map fun i ↦ ‖z i‖).prod : ℝ) : ℂ) *
          Complex.exp (((L.map fun i ↦ (z i).arg).sum : ℝ) * Complex.I) := by
    intro L; induction L with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, ih]
      have h1 := (Complex.norm_mul_exp_arg_mul_I (z hd)).symm
      rw [Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
      calc z hd * (((tl.map fun i ↦ ‖z i‖).prod : ℂ) *
              Complex.exp (((tl.map fun i ↦ (z i).arg).sum : ℝ) * Complex.I))
          = ((‖z hd‖ : ℂ) * Complex.exp ((z hd).arg * Complex.I)) *
              (((tl.map fun i ↦ ‖z i‖).prod : ℂ) *
                Complex.exp (((tl.map fun i ↦ (z i).arg).sum : ℝ) * Complex.I)) := by rw [← h1]
        _ = (‖z hd‖ : ℂ) * ((tl.map fun i ↦ ‖z i‖).prod : ℂ) *
              (Complex.exp ((z hd).arg * Complex.I) *
                Complex.exp (((tl.map fun i ↦ (z i).arg).sum : ℝ) * Complex.I)) := by ring
  have hp := hpolar (List.range V.length)
  rw [hprod1] at hp
  have hnorm_prod : ((List.range V.length).map fun i ↦ ‖z i‖).prod = 1 := by
    have hn := congrArg (‖·‖) hp
    simp only [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, mul_one] at hn
    have hnn : 0 ≤ ((List.range V.length).map fun i ↦ ‖z i‖).prod :=
      List.prod_nonneg fun x hx ↦ by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact norm_nonneg _
    rw [abs_of_nonneg hnn] at hn
    exact hn.symm
  rw [hnorm_prod, Complex.ofReal_one, one_mul, ← Complex.exp_zero] at hp
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hp.symm
  have hm_re : ((List.range V.length).map fun i ↦ (z i).arg).sum = m * (2 * Real.pi) := by
    have him := congrArg Complex.im hm
    simp [Complex.mul_im] at him
    linarith
  have hm_pos : (1 : ℤ) ≤ m := by
    by_contra hle; push Not at hle
    have hm0 : (m : ℝ) ≤ 0 := by exact_mod_cast Int.le_of_lt_add_one hle
    have hpi := Real.pi_pos
    nlinarith
  have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  have hpi := Real.pi_pos
  change 2 * Real.pi ≤ ((List.range V.length).map fun i ↦ (z i).arg).sum
  nlinarith

/-! ### Section 3: Face-count bounds, cyclic star completeness & seed existence -/

/-- Exact face-count upper bound: every valid closed 2-sphere triangulation `st` on `S` has
at most `2 * S.card` alive finite faces. -/
theorem sphereTriValid_fin_card_le {R : Array Point2D} {S : Finset ℕ} {st : SphereTri}
    (hV : SphereTriValid R S st) :
    (aliveFinFaceSet R.size st).card ≤ 2 * S.card := by
  classical
  obtain ⟨ε₁, ε₂, _, _, _, _, h2D, h3D⟩ :=
    exists_eps_realizing_lex R (fun i j hi hj hne ↦ maximalChain_x_inj hV.1 hi hj hne) one_pos
  let P : ℕ → Point2D := fun i ↦ dual2DEps ε₁ R[i]!
  let L3 : ℕ → Point2D × ℝ := fun i ↦ lift3DEps ε₁ ε₂ R[i]!
  have hF_prop : ∀ f ∈ aliveFinFaceSet R.size st,
      let t := st.faces[f]!
      t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S ∧
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
      0 < cross2D (P t.1) (P t.2.1) (P t.2.2) ∧
      ∀ m ∈ S, m ≠ t.1 → m ≠ t.2.1 → m ≠ t.2.2 →
        0 < det4Pt (L3 t.1) (L3 t.2.1) (L3 t.2.2) (L3 m) := by
    intro f hf
    have hf_a := (Finset.mem_filter.mp hf).1
    have hf_fin : st.faces[f]!.2.2 < R.size := (Finset.mem_filter.mp hf).2
    have hf_lt : f < st.faces.size := Finset.mem_range.mp (Finset.mem_filter.mp hf_a).1
    have hf_al : st.alive[f]! = true := (Finset.mem_filter.mp hf_a).2
    have hspec := hV.2.2.2.2.2.2.1 f hf_lt hf_al
    rcases hspec.2.2.2 with hfin | hinf
    · refine ⟨hfin.1, hfin.2.1, hfin.2.2.1, hspec.1, hspec.2.1, hspec.2.2.1, ?_, ?_⟩
      · exact (h2D _ _ _ (hV.2.2.1 _ hfin.1) (hV.2.2.1 _ hfin.2.1) (hV.2.2.1 _ hfin.2.2.1)
          hspec.1 hspec.2.1 hspec.2.2.1).2.mpr hfin.2.2.2.1
      · intro m hm h1 h2 h3
        exact (h3D _ _ _ _ (hV.2.2.1 _ hfin.1) (hV.2.2.1 _ hfin.2.1) (hV.2.2.1 _ hfin.2.2.1)
          (hV.2.2.1 _ hm) hspec.1 hspec.2.2.1.symm h1.symm hspec.2.1 h2.symm h3.symm).2.mpr
          (hfin.2.2.2.2 m hm h1 h2 h3)
    · omega
  have hF_disj : ∀ f₁ ∈ aliveFinFaceSet R.size st, ∀ f₂ ∈ aliveFinFaceSet R.size st, f₁ ≠ f₂ →
      OpenTri (P st.faces[f₁]!.1) (P st.faces[f₁]!.2.1) (P st.faces[f₁]!.2.2) ∩
      OpenTri (P st.faces[f₂]!.1) (P st.faces[f₂]!.2.1) (P st.faces[f₂]!.2.2) = ∅ := by
    intro f₁ hf₁ f₂ hf₂ hne
    have h1 := hF_prop f₁ hf₁; have h2 := hF_prop f₂ hf₂
    have hf₁_a := (Finset.mem_filter.mp hf₁).1; have hf₂_a := (Finset.mem_filter.mp hf₂).1
    have hnc := hV.2.2.2.2.2.2.2.1 f₁ (Finset.mem_range.mp (Finset.mem_filter.mp hf₁_a).1)
      f₂ (Finset.mem_range.mp (Finset.mem_filter.mp hf₂_a).1)
      (Finset.mem_filter.mp hf₁_a).2 (Finset.mem_filter.mp hf₂_a).2 hne
    have hdet_ge : ∀ t₁ t₂ : ℕ × ℕ × ℕ,
        (t₁.1 ∈ S ∧ t₁.2.1 ∈ S ∧ t₁.2.2 ∈ S ∧
          ∀ m ∈ S, m ≠ t₁.1 → m ≠ t₁.2.1 → m ≠ t₁.2.2 →
            0 < det4Pt (L3 t₁.1) (L3 t₁.2.1) (L3 t₁.2.2) (L3 m)) →
        (t₂.1 ∈ S ∧ t₂.2.1 ∈ S ∧ t₂.2.2 ∈ S) →
        0 ≤ det4Pt (L3 t₁.1) (L3 t₁.2.1) (L3 t₁.2.2) (L3 t₂.1) ∧
        0 ≤ det4Pt (L3 t₁.1) (L3 t₁.2.1) (L3 t₁.2.2) (L3 t₂.2.1) ∧
        0 ≤ det4Pt (L3 t₁.1) (L3 t₁.2.1) (L3 t₁.2.2) (L3 t₂.2.2) := by
      intro t₁ t₂ ht1 ht2
      have h0 : ∀ m ∈ S, 0 ≤ det4Pt (L3 t₁.1) (L3 t₁.2.1) (L3 t₁.2.2) (L3 m) := fun m hm ↦ by
        by_cases h : m = t₁.1 ∨ m = t₁.2.1 ∨ m = t₁.2.2
        · rcases h with rfl | rfl | rfl <;> (simp only [det4Pt_eq]; linarith)
        · push Not at h; exact (ht1.2.2.2 m hm h.1 h.2.1 h.2.2).le
      exact ⟨h0 _ ht2.1, h0 _ ht2.2.1, h0 _ ht2.2.2⟩
    have hstrict := exists_not_mem_of_not_triCycEq h1.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.1 hnc
    refine openTri_disjoint_of_globalMax h1.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.1
      (hdet_ge _ _ ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.2.2.2.2⟩ ⟨h2.1, h2.2.1, h2.2.2.1⟩)
      (hdet_ge _ _ ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.2.2.2.2⟩ ⟨h1.1, h1.2.1, h1.2.2.1⟩) ?_
    rcases hstrict with h | h | h
    · exact Or.inl (h1.2.2.2.2.2.2.2 _ h2.1 h.1 h.2.1 h.2.2)
    · exact Or.inr (Or.inl (h1.2.2.2.2.2.2.2 _ h2.2.1 h.1 h.2.1 h.2.2))
    · exact Or.inr (Or.inr (h1.2.2.2.2.2.2.2 _ h2.2.2.1 h.1 h.2.1 h.2.2))
  -- Double-count interior angles: `π * |F_fin| = ∑_{v ∈ S} (angle sum at v) ≤ 2π |S|`:
  let angAt : ℕ → ℕ → ℝ := fun f v ↦
    let t := st.faces[f]!
    if t.1 = v then ccwAngle (P t.1) (P t.2.1) (P t.2.2)
    else if t.2.1 = v then ccwAngle (P t.2.1) (P t.2.2) (P t.1)
    else if t.2.2 = v then ccwAngle (P t.2.2) (P t.1) (P t.2.1)
    else 0
  have hsum_face : ∀ f ∈ aliveFinFaceSet R.size st, ∑ v ∈ S, angAt f v = Real.pi := by
    intro f hf
    have h1 := hF_prop f hf
    set t := st.faces[f]!
    have hsub : ({t.1, t.2.1, t.2.2} : Finset ℕ) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> [exact h1.1; exact h1.2.1; exact h1.2.2.1]
    rw [← Finset.sum_subset hsub (fun x _ hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [angAt, t, Ne.symm hx.1, Ne.symm hx.2.1, Ne.symm hx.2.2])]
    rw [Finset.sum_insert (by simp [h1.2.2.2.1, h1.2.2.2.2.2.1.symm]),
      Finset.sum_insert (by simp [h1.2.2.2.2.1]), Finset.sum_singleton]
    have h_a : angAt f t.1 = ccwAngle (P t.1) (P t.2.1) (P t.2.2) := by simp [angAt, t]
    have h_b : angAt f t.2.1 = ccwAngle (P t.2.1) (P t.2.2) (P t.1) := by
      simp [angAt, t, h1.2.2.2.1]
    have h_c : angAt f t.2.2 = ccwAngle (P t.2.2) (P t.1) (P t.2.1) := by
      simp [angAt, t, h1.2.2.2.2.2.1.symm, h1.2.2.2.2.1]
    rw [h_a, h_b, h_c, ← add_assoc]
    exact ccwAngle_tri_sum h1.2.2.2.2.2.2.1
  have hsum_vert : ∀ v ∈ S, ∑ f ∈ aliveFinFaceSet R.size st, angAt f v ≤ 2 * Real.pi := by
    intro v _
    let Fv := (aliveFinFaceSet R.size st).filter (fun f ↦ triHasVert v st.faces[f]!)
    have hsub : Fv ⊆ aliveFinFaceSet R.size st := Finset.filter_subset _ _
    rw [← Finset.sum_subset hsub (fun f hf hnot ↦ by
      have hnot' : ¬triHasVert v st.faces[f]! := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hf, h⟩)
      simp only [triHasVert_iff, not_or] at hnot'
      simp [angAt, hnot'.1, hnot'.2.1, hnot'.2.2])]
    let pairOf : ℕ → Point2D × Point2D := fun f ↦
      let t := rotTriTo v st.faces[f]!
      (P t.2.1, P t.2.2)
    let L := Fv.toList.map pairOf
    have hL_sum : ∑ f ∈ Fv, angAt f v = (L.map fun p ↦ ccwAngle (P v) p.1 p.2).sum := by
      have hsum_list : ∑ f ∈ Fv, angAt f v = (Fv.toList.map fun f ↦ angAt f v).sum := by
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      rw [hsum_list, List.map_map]
      congr 1
      refine List.map_congr_left fun f hf ↦ ?_
      have hfm : f ∈ Fv := Finset.mem_toList.mp hf
      have h1 := hF_prop f (Finset.mem_filter.mp hfm).1
      have hhv := (Finset.mem_filter.mp hfm).2
      simp only [Function.comp_apply, angAt, pairOf, rotTriTo_eq]
      rcases hhv with h | h | h
      · rw [← h]; simp
      · rw [← h]; simp [h1.2.2.2.1]
      · rw [← h]; simp [h1.2.2.2.2.2.1.symm, h1.2.2.2.2.1]
    rw [hL_sum]
    refine star_angle_sum_le_two_pi L ?_ ?_
    · intro p hp
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hp
      have hfm : f ∈ Fv := Finset.mem_toList.mp hf
      have h1 := hF_prop f (Finset.mem_filter.mp hfm).1
      have hhv := (Finset.mem_filter.mp hfm).2
      simp only [pairOf, rotTriTo_eq]
      rcases hhv with h | h | h
      · rw [← h]; simp only [↓reduceIte]; exact h1.2.2.2.2.2.2.1
      · rw [← h]; simp only [h1.2.2.2.1, ↓reduceIte]; rw [← cross2D_cyc]; exact h1.2.2.2.2.2.2.1
      · rw [← h]; simp only [h1.2.2.2.2.2.1.symm, h1.2.2.2.2.1, ↓reduceIte]
        rw [cross2D_cyc]; exact h1.2.2.2.2.2.2.1
    · intro i j hi hj hne
      have hi' : i < Fv.toList.length := by simpa [L] using hi
      have hj' : j < Fv.toList.length := by simpa [L] using hj
      have hfne : Fv.toList[i] ≠ Fv.toList[j] := fun heq ↦
        hne ((List.Nodup.getElem_inj_iff (Finset.nodup_toList Fv)).mp heq)
      have hgi : L[i] = pairOf Fv.toList[i] := by simp [L]
      have hgj : L[j] = pairOf Fv.toList[j] := by simp [L]
      rw [hgi, hgj]
      have hOT_rot : ∀ f ∈ Fv,
          OpenTri (P v) (pairOf f).1 (pairOf f).2 =
            OpenTri (P st.faces[f]!.1) (P st.faces[f]!.2.1) (P st.faces[f]!.2.2) := by
        intro f hf
        have h1 := hF_prop f (Finset.mem_filter.mp hf).1
        have hhv := (Finset.mem_filter.mp hf).2
        simp only [pairOf, rotTriTo_eq]
        rcases hhv with h | h | h
        · rw [← h]; simp only [↓reduceIte]
        · rw [← h]; simp only [h1.2.2.2.1, ↓reduceIte]
          ext X; simp only [openTri_eq, Set.mem_ofPred_eq]; tauto
        · rw [← h]; simp only [h1.2.2.2.2.2.1.symm, h1.2.2.2.2.1, ↓reduceIte]
          ext X; simp only [openTri_eq, Set.mem_ofPred_eq]; tauto
      have hmi : Fv.toList[i] ∈ Fv := Finset.mem_toList.mp (List.getElem_mem hi')
      have hmj : Fv.toList[j] ∈ Fv := Finset.mem_toList.mp (List.getElem_mem hj')
      rw [hOT_rot _ hmi, hOT_rot _ hmj]
      exact hF_disj _ (Finset.mem_filter.mp hmi).1 _ (Finset.mem_filter.mp hmj).1 hfne
  have htot : ((aliveFinFaceSet R.size st).card : ℝ) * Real.pi ≤ (S.card : ℝ) * (2 * Real.pi) := by
    calc ((aliveFinFaceSet R.size st).card : ℝ) * Real.pi
        = ∑ f ∈ aliveFinFaceSet R.size st, Real.pi := by simp
      _ = ∑ f ∈ aliveFinFaceSet R.size st, ∑ v ∈ S, angAt f v :=
          Finset.sum_congr rfl (fun f hf ↦ (hsum_face f hf).symm)
      _ = ∑ v ∈ S, ∑ f ∈ aliveFinFaceSet R.size st, angAt f v := Finset.sum_comm
      _ ≤ ∑ _v ∈ S, (2 * Real.pi) := Finset.sum_le_sum hsum_vert
      _ = (S.card : ℝ) * (2 * Real.pi) := by simp
  have hpi := Real.pi_pos
  have hreal : ((aliveFinFaceSet R.size st).card : ℝ) ≤ (2 * S.card : ℕ) := by
    push_cast; nlinarith
  exact_mod_cast hreal

/-- Exact infinite-face upper bound: every valid closed 2-sphere triangulation `st` on `S` has
at most `S.card` alive infinite faces (at most one `(u, ?, k)` per `u ∈ S`). -/
theorem sphereTriValid_inf_card_le {R : Array Point2D} {S : Finset ℕ} {st : SphereTri}
    (hV : SphereTriValid R S st) :
    (aliveInfFaceSet R.size st).card ≤ S.card := by
  obtain ⟨ε₁, _, _, _, _, _, h2D, _⟩ :=
    exists_eps_realizing_lex R (fun i j hi hj hne ↦ maximalChain_x_inj hV.1 hi hj hne) one_pos
  refine Finset.card_le_card_of_injOn (fun f ↦ st.faces[f]!.1) ?_ ?_
  · intro f hf
    have hfa := (Finset.mem_filter.mp hf).1
    have hinf := (Finset.mem_filter.mp hf).2
    have hsp := hV.2.2.2.2.2.2.1 f (Finset.mem_range.mp (Finset.mem_filter.mp hfa).1)
      (Finset.mem_filter.mp hfa).2
    rcases hsp.2.2.2 with hfin | hinf'
    · have := hV.2.2.1 _ hfin.2.2.1; omega
    · exact hinf'.1
  · intro f₁ hf₁ f₂ hf₂ heq
    dsimp only at heq
    by_contra hne
    have h1a := (Finset.mem_filter.mp hf₁).1; have h1e := (Finset.mem_filter.mp hf₁).2
    have h2a := (Finset.mem_filter.mp hf₂).1; have h2e := (Finset.mem_filter.mp hf₂).2
    have hsp1 := hV.2.2.2.2.2.2.1 f₁ (Finset.mem_range.mp (Finset.mem_filter.mp h1a).1)
      (Finset.mem_filter.mp h1a).2
    have hsp2 := hV.2.2.2.2.2.2.1 f₂ (Finset.mem_range.mp (Finset.mem_filter.mp h2a).1)
      (Finset.mem_filter.mp h2a).2
    have hi1 : st.faces[f₁]!.1 ∈ S ∧ st.faces[f₁]!.2.1 ∈ S ∧ st.faces[f₁]!.2.2 = R.size ∧
        ∀ m ∈ S, m ≠ st.faces[f₁]!.1 → m ≠ st.faces[f₁]!.2.1 →
          lexPos2 (cross2DMax R[st.faces[f₁]!.2.1]! R[st.faces[f₁]!.1]! R[m]!) := by
      rcases hsp1.2.2.2 with hfin | hinf
      · have := hV.2.2.1 _ hfin.2.2.1; omega
      · exact hinf
    have hi2 : st.faces[f₂]!.1 ∈ S ∧ st.faces[f₂]!.2.1 ∈ S ∧ st.faces[f₂]!.2.2 = R.size ∧
        ∀ m ∈ S, m ≠ st.faces[f₂]!.1 → m ≠ st.faces[f₂]!.2.1 →
          lexPos2 (cross2DMax R[st.faces[f₂]!.2.1]! R[st.faces[f₂]!.1]! R[m]!) := by
      rcases hsp2.2.2.2 with hfin | hinf
      · have := hV.2.2.1 _ hfin.2.2.1; omega
      · exact hinf
    have hne_v : st.faces[f₁]!.2.1 ≠ st.faces[f₂]!.2.1 := by
      intro hv
      have hsame : st.faces[f₁]! = st.faces[f₂]! := Prod.ext heq (Prod.ext hv (by omega))
      exact hV.2.2.2.2.2.2.2.1 f₁ (Finset.mem_range.mp (Finset.mem_filter.mp h1a).1)
        f₂ (Finset.mem_range.mp (Finset.mem_filter.mp h2a).1)
        (Finset.mem_filter.mp h1a).2 (Finset.mem_filter.mp h2a).2 hne (Or.inl hsame)
    have hp1 := (h2D _ _ _ (hV.2.2.1 _ hi1.2.1) (hV.2.2.1 _ hi1.1) (hV.2.2.1 _ hi2.2.1)
      hsp1.1.symm (by rw [heq]; exact hsp2.1) hne_v.symm).2.mpr
      (hi1.2.2.2 _ hi2.2.1 (by rw [heq]; exact hsp2.1.symm) hne_v.symm)
    have hp2 := (h2D _ _ _ (hV.2.2.1 _ hi2.2.1) (hV.2.2.1 _ hi2.1) (hV.2.2.1 _ hi1.2.1)
      hsp2.1.symm (by rw [← heq]; exact hsp1.1) hne_v).2.mpr
      (hi2.2.2.2 _ hi1.2.1 (by rw [← heq]; exact hsp1.1.symm) hne_v)
    rw [← heq] at hp2
    have hanti : cross2D (dual2DEps ε₁ R[st.faces[f₁]!.2.1]!) (dual2DEps ε₁ R[st.faces[f₁]!.1]!)
          (dual2DEps ε₁ R[st.faces[f₂]!.2.1]!) =
        -cross2D (dual2DEps ε₁ R[st.faces[f₂]!.2.1]!) (dual2DEps ε₁ R[st.faces[f₁]!.1]!)
          (dual2DEps ε₁ R[st.faces[f₁]!.2.1]!) := by
      simp only [cross2D_eq]; ring
    linarith

/-- Total alive face count upper bound: `|aliveFaceSet st| ≤ 3 * S.card`. -/
theorem sphereTriValid_alive_card_le {R : Array Point2D} {S : Finset ℕ} {st : SphereTri}
    (hV : SphereTriValid R S st) :
    (aliveFaceSet st).card ≤ 3 * S.card := by
  have hunion : aliveFaceSet st ⊆ aliveFinFaceSet R.size st ∪ aliveInfFaceSet R.size st := by
    intro f hf
    have hsp := hV.2.2.2.2.2.2.1 f (Finset.mem_range.mp (Finset.mem_filter.mp hf).1)
      (Finset.mem_filter.mp hf).2
    rcases hsp.2.2.2 with hfin | hinf
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf, hV.2.2.1 _ hfin.2.2.1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf, hinf.2.2.1⟩)
  have hle := le_trans (Finset.card_le_card hunion) (Finset.card_union_le _ _)
  have h1 := sphereTriValid_fin_card_le hV
  have h2 := sphereTriValid_inf_card_le hV
  omega

/-- Every valid closed 2-sphere triangulation has at most one alive infinite face `(u, ?, k)`
and at most one alive infinite face `(?, u, k)` per vertex `u ∈ S`. -/
theorem sphereTriValid_inf_unique_at_vert {R : Array Point2D} {S : Finset ℕ} {st : SphereTri}
    (hV : SphereTriValid R S st) {f₁ f₂ : ℕ}
    (hf₁ : f₁ ∈ aliveInfFaceSet R.size st) (hf₂ : f₂ ∈ aliveInfFaceSet R.size st) :
    (st.faces[f₁]!.1 = st.faces[f₂]!.1 → f₁ = f₂) ∧
    (st.faces[f₁]!.2.1 = st.faces[f₂]!.2.1 → f₁ = f₂) := by
  obtain ⟨ε₁, _, _, _, _, _, h2D, _⟩ :=
    exists_eps_realizing_lex R (fun i j hi hj hne ↦ maximalChain_x_inj hV.1 hi hj hne) one_pos
  have getInf : ∀ f ∈ aliveInfFaceSet R.size st,
      f < st.faces.size ∧ st.alive[f]! = true ∧
      st.faces[f]!.1 ∈ S ∧ st.faces[f]!.2.1 ∈ S ∧ st.faces[f]!.2.2 = R.size ∧
      st.faces[f]!.1 ≠ st.faces[f]!.2.1 ∧
      ∀ m ∈ S, m ≠ st.faces[f]!.1 → m ≠ st.faces[f]!.2.1 →
        lexPos2 (cross2DMax R[st.faces[f]!.2.1]! R[st.faces[f]!.1]! R[m]!) := by
    intro f hf
    have hfa := (Finset.mem_filter.mp hf).1
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hfa).1
    have hal := (Finset.mem_filter.mp hfa).2
    have hsp := hV.2.2.2.2.2.2.1 f hlt hal
    rcases hsp.2.2.2 with hfin | hinf
    · have := hV.2.2.1 _ hfin.2.2.1; have := (Finset.mem_filter.mp hf).2; omega
    · exact ⟨hlt, hal, hinf.1, hinf.2.1, hinf.2.2.1, hsp.1, hinf.2.2.2⟩
  obtain ⟨hlt1, hal1, ha1, hb1, hk1, hne1, hsup1⟩ := getInf f₁ hf₁
  obtain ⟨hlt2, hal2, ha2, hb2, hk2, hne2, hsup2⟩ := getInf f₂ hf₂
  constructor
  · intro heq; by_contra hne
    have hbv : st.faces[f₁]!.2.1 ≠ st.faces[f₂]!.2.1 := fun hv ↦
      hV.2.2.2.2.2.2.2.1 f₁ hlt1 f₂ hlt2 hal1 hal2 hne
        (Or.inl (Prod.ext heq (Prod.ext hv (by omega))))
    have hp1 := (h2D _ _ _ (hV.2.2.1 _ hb1) (hV.2.2.1 _ ha1) (hV.2.2.1 _ hb2)
      hne1.symm (by rw [heq]; exact hne2) hbv.symm).2.mpr
      (hsup1 _ hb2 (by rw [heq]; exact hne2.symm) hbv.symm)
    have hp2 := (h2D _ _ _ (hV.2.2.1 _ hb2) (hV.2.2.1 _ ha2) (hV.2.2.1 _ hb1)
      hne2.symm (by rw [← heq]; exact hne1) hbv).2.mpr
      (hsup2 _ hb1 (by rw [← heq]; exact hne1.symm) hbv)
    rw [← heq] at hp2
    have : cross2D (dual2DEps ε₁ R[st.faces[f₁]!.2.1]!) (dual2DEps ε₁ R[st.faces[f₁]!.1]!)
          (dual2DEps ε₁ R[st.faces[f₂]!.2.1]!) =
        -cross2D (dual2DEps ε₁ R[st.faces[f₂]!.2.1]!) (dual2DEps ε₁ R[st.faces[f₁]!.1]!)
          (dual2DEps ε₁ R[st.faces[f₁]!.2.1]!) := by simp only [cross2D_eq]; ring
    linarith
  · intro heq; by_contra hne
    have hav : st.faces[f₁]!.1 ≠ st.faces[f₂]!.1 := fun hv ↦
      hV.2.2.2.2.2.2.2.1 f₁ hlt1 f₂ hlt2 hal1 hal2 hne
        (Or.inl (Prod.ext hv (Prod.ext heq (by omega))))
    have hp1 := (h2D _ _ _ (hV.2.2.1 _ hb1) (hV.2.2.1 _ ha1) (hV.2.2.1 _ ha2)
      hne1.symm hav (by rw [heq]; exact hne2)).2.mpr
      (hsup1 _ ha2 hav.symm (by rw [heq]; exact hne2))
    have hp2 := (h2D _ _ _ (hV.2.2.1 _ hb2) (hV.2.2.1 _ ha2) (hV.2.2.1 _ ha1)
      hne2.symm hav.symm (by rw [← heq]; exact hne1)).2.mpr
      (hsup2 _ ha1 hav (by rw [← heq]; exact hne1))
    rw [← heq] at hp2
    have : cross2D (dual2DEps ε₁ R[st.faces[f₁]!.2.1]!) (dual2DEps ε₁ R[st.faces[f₁]!.1]!)
          (dual2DEps ε₁ R[st.faces[f₂]!.1]!) =
        -cross2D (dual2DEps ε₁ R[st.faces[f₁]!.2.1]!) (dual2DEps ε₁ R[st.faces[f₂]!.1]!)
          (dual2DEps ε₁ R[st.faces[f₁]!.1]!) := by simp only [cross2D_eq]; ring
    linarith

/-- Any two distinct alive finite faces of a valid `SphereTri` have disjoint `OpenTri` under any
realization `(ε₁, ε₂)` agreeing with `cross2DMax` and `orientMax`. -/
theorem sphereTriValid_fin_openTri_disjoint {R : Array Point2D} {S : Finset ℕ} {st : SphereTri}
    (hV : SphereTriValid R S st) {ε₁ ε₂ : ℝ}
    (h2D : ∀ i j l, i < R.size → j < R.size → l < R.size → i ≠ j → j ≠ l → l ≠ i →
      cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ≠ 0 ∧
      (0 < cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ↔
        lexPos2 (cross2DMax R[i]! R[j]! R[l]!)))
    (h3D : ∀ i j l m, i < R.size → j < R.size → l < R.size → m < R.size →
      i ≠ j → i ≠ l → i ≠ m → j ≠ l → j ≠ m → l ≠ m →
      det4Pt (lift3DEps ε₁ ε₂ R[i]!) (lift3DEps ε₁ ε₂ R[j]!)
        (lift3DEps ε₁ ε₂ R[l]!) (lift3DEps ε₁ ε₂ R[m]!) ≠ 0 ∧
      (0 < det4Pt (lift3DEps ε₁ ε₂ R[i]!) (lift3DEps ε₁ ε₂ R[j]!)
        (lift3DEps ε₁ ε₂ R[l]!) (lift3DEps ε₁ ε₂ R[m]!) ↔
        lexPos4 (orientMax R[i]! R[j]! R[l]! R[m]!)))
    {f₁ f₂ : ℕ} (hf₁ : f₁ ∈ aliveFinFaceSet R.size st) (hf₂ : f₂ ∈ aliveFinFaceSet R.size st)
    (hne : f₁ ≠ f₂) :
    OpenTri (dual2DEps ε₁ R[st.faces[f₁]!.1]!) (dual2DEps ε₁ R[st.faces[f₁]!.2.1]!)
      (dual2DEps ε₁ R[st.faces[f₁]!.2.2]!) ∩
    OpenTri (dual2DEps ε₁ R[st.faces[f₂]!.1]!) (dual2DEps ε₁ R[st.faces[f₂]!.2.1]!)
      (dual2DEps ε₁ R[st.faces[f₂]!.2.2]!) = ∅ := by
  let P : ℕ → Point2D := fun i ↦ dual2DEps ε₁ R[i]!
  let L3 : ℕ → Point2D × ℝ := fun i ↦ lift3DEps ε₁ ε₂ R[i]!
  have hget : ∀ f ∈ aliveFinFaceSet R.size st,
      let t := st.faces[f]!
      t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S ∧
      0 < cross2D (P t.1) (P t.2.1) (P t.2.2) ∧
      ∀ m ∈ S, m ≠ t.1 → m ≠ t.2.1 → m ≠ t.2.2 →
        0 < det4Pt (L3 t.1) (L3 t.2.1) (L3 t.2.2) (L3 m) := by
    intro f hf
    have hfa := (Finset.mem_filter.mp hf).1
    have hsp := hV.2.2.2.2.2.2.1 f (Finset.mem_range.mp (Finset.mem_filter.mp hfa).1)
      (Finset.mem_filter.mp hfa).2
    rcases hsp.2.2.2 with hfin | hinf
    · refine ⟨hfin.1, hfin.2.1, hfin.2.2.1,
        (h2D _ _ _ (hV.2.2.1 _ hfin.1) (hV.2.2.1 _ hfin.2.1) (hV.2.2.1 _ hfin.2.2.1)
          hsp.1 hsp.2.1 hsp.2.2.1).2.mpr hfin.2.2.2.1,
        fun m hm h1 h2 h3 ↦ (h3D _ _ _ _ (hV.2.2.1 _ hfin.1) (hV.2.2.1 _ hfin.2.1)
          (hV.2.2.1 _ hfin.2.2.1) (hV.2.2.1 _ hm) hsp.1 hsp.2.2.1.symm h1.symm
          hsp.2.1 h2.symm h3.symm).2.mpr (hfin.2.2.2.2 m hm h1 h2 h3)⟩
    · have := (Finset.mem_filter.mp hf).2; omega
  have h1 := hget f₁ hf₁; have h2 := hget f₂ hf₂
  have hf₁_a := (Finset.mem_filter.mp hf₁).1; have hf₂_a := (Finset.mem_filter.mp hf₂).1
  have hnc := hV.2.2.2.2.2.2.2.1 f₁ (Finset.mem_range.mp (Finset.mem_filter.mp hf₁_a).1)
    f₂ (Finset.mem_range.mp (Finset.mem_filter.mp hf₂_a).1)
    (Finset.mem_filter.mp hf₁_a).2 (Finset.mem_filter.mp hf₂_a).2 hne
  have hge : ∀ t₁ t₂ : ℕ × ℕ × ℕ,
      (∀ m ∈ S, m ≠ t₁.1 → m ≠ t₁.2.1 → m ≠ t₁.2.2 →
        0 < det4Pt (L3 t₁.1) (L3 t₁.2.1) (L3 t₁.2.2) (L3 m)) →
      (t₂.1 ∈ S ∧ t₂.2.1 ∈ S ∧ t₂.2.2 ∈ S) →
      0 ≤ det4Pt (L3 t₁.1) (L3 t₁.2.1) (L3 t₁.2.2) (L3 t₂.1) ∧
      0 ≤ det4Pt (L3 t₁.1) (L3 t₁.2.1) (L3 t₁.2.2) (L3 t₂.2.1) ∧
      0 ≤ det4Pt (L3 t₁.1) (L3 t₁.2.1) (L3 t₁.2.2) (L3 t₂.2.2) := by
    intro t₁ t₂ ht1 ht2
    have h0 : ∀ m ∈ S, 0 ≤ det4Pt (L3 t₁.1) (L3 t₁.2.1) (L3 t₁.2.2) (L3 m) := fun m hm ↦ by
      by_cases h : m = t₁.1 ∨ m = t₁.2.1 ∨ m = t₁.2.2
      · rcases h with rfl | rfl | rfl <;> (simp only [det4Pt_eq]; linarith)
      · push Not at h; exact (ht1 m hm h.1 h.2.1 h.2.2).le
    exact ⟨h0 _ ht2.1, h0 _ ht2.2.1, h0 _ ht2.2.2⟩
  have hstr := exists_not_mem_of_not_triCycEq h1.2.2.2.1 h2.2.2.2.1 hnc
  refine openTri_disjoint_of_globalMax h1.2.2.2.1 h2.2.2.2.1
    (hge _ _ h1.2.2.2.2 ⟨h2.1, h2.2.1, h2.2.2.1⟩)
    (hge _ _ h2.2.2.2.2 ⟨h1.1, h1.2.1, h1.2.2.1⟩) ?_
  rcases hstr with h | h | h
  · exact Or.inl (h1.2.2.2.2 _ h2.1 h.1 h.2.1 h.2.2)
  · exact Or.inr (Or.inl (h1.2.2.2.2 _ h2.2.1 h.1 h.2.1 h.2.2))
  · exact Or.inr (Or.inr (h1.2.2.2.2 _ h2.2.2.1 h.1 h.2.1 h.2.2))

end

end Papers.arxiv_2007_08123
