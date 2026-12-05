module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.PointLocationGeom
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Star-Shaped Polygon Triangulator (`triangulateStarM`)

Deterministic `O(d²)` star-polygon ear-clipping triangulator `triangulateStarM` built on the
algebraic `StarRing` invariants from `PointLocationGeom`.

## Main definitions
* `ringDirectedEdges`, `trisDirectedEdges`, `ConformsToRing`, `StarUnion`
* `triangulateStarM`: deterministic `O(d²)` star-polygon triangulator (`O(1)` for `d ≤ 8`).

## Main results
* `starRing_eraseIdx`: deleting a valid ear vertex preserves `StarRing w`.
* `triangulateStarM_spec`: produces `d - 2` strictly CCW triangles with pairwise disjoint open
  interiors, exact closed union equal to `StarUnion`, and directed-edge balance `ConformsToRing`.
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 3: Deleting an ear preserves `StarRing`, and deterministic `triangulateStarM` -/

private theorem list_map_eraseIdx {α β : Type} (f : α → β) (l : List α) (i : ℕ) :
    (l.eraseIdx i).map f = (l.map f).eraseIdx i := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => simp [List.eraseIdx, ih]

private theorem prev_succ_mod {n i : ℕ} (hn : 2 ≤ n) (hi : i < n) :
    ((i + n - 1) % n + 1) % n = i := by
  by_cases hi0 : i = 0
  · subst hi0
    have h1 : (0 + n - 1) % n = n - 1 := by rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [h1, show n - 1 + 1 = n by omega, Nat.mod_self]
  · have h1 : (i + n - 1) % n = i - 1 := by
      rw [show i + n - 1 = i - 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi]

/-- Deleting an ear vertex `i` with `0 < cross2D w P[i-1] P[i+1]` preserves `StarRing w`. -/
theorem starRing_eraseIdx {w : Point2D} {P : List Point2D} (hs : StarRing w P)
    (hd4 : 4 ≤ P.length) (i : Fin P.length)
    (hspan : 0 < cross2D w (P[(i.1 + P.length - 1) % P.length]'(Nat.mod_lt _ (by omega)))
      (P[(i.1 + 1) % P.length]'(Nat.mod_lt _ (by omega)))) :
    StarRing w (P.eraseIdx i.1) := by
  let n := P.length
  have hlen : (P.eraseIdx i.1).length = n - 1 := by rw [List.length_eraseIdx_of_lt i.2]
  have hget : ∀ k (hk : k < n - 1), (P.eraseIdx i.1)[k]'(by omega) =
      if k < i.1 then P[k]'(by omega) else P[k + 1]'(by omega) := by
    intro k hk
    by_cases hki : k < i.1 <;> simp [List.getElem_eraseIdx, hki]
  obtain ⟨h3, hccw, rot, hrot, hpw⟩ := hs
  refine ⟨by omega, fun k hk ↦ ?_, ?_⟩
  · have hk' : k < n - 1 := by omega
    have hnext_lt : (k + 1) % (P.eraseIdx i.1).length < n - 1 := by
      rw [hlen]; exact Nat.mod_lt _ (by omega)
    have hmod_eq : (k + 1) % (P.eraseIdx i.1).length = (k + 1) % (n - 1) := by rw [hlen]
    have h2eq : (P.eraseIdx i.1)[(k + 1) % (P.eraseIdx i.1).length]'(Nat.mod_lt _ (by omega)) =
        (P.eraseIdx i.1)[(k + 1) % (n - 1)]'(by rw [hlen]; exact Nat.mod_lt _ (by omega)) := by
      congr 1
    rw [h2eq, hget k hk', hget ((k + 1) % (n - 1)) (Nat.mod_lt _ (by omega))]
    by_cases hki : k < i.1
    · rw [ite_eq_left hki]
      by_cases hnext_eq : k + 1 = i.1
      · by_cases hil : i.1 < n - 1
        · have hm' : (k + 1) % (n - 1) = i.1 := by rw [hnext_eq]; exact Nat.mod_eq_of_lt hil
          have hnot : ¬ (k + 1) % (n - 1) < i.1 := by omega
          rw [ite_eq_right hnot]
          have hprev : (i.1 + n - 1) % n = k := by
            rw [show i.1 + n - 1 = k + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hnxt : (i.1 + 1) % n = (k + 1) % (n - 1) + 1 := by
            rw [hm', Nat.mod_eq_of_lt (by omega)]
          have hP1 : P[(i.1 + n - 1) % n]'(Nat.mod_lt _ (by omega)) = P[k]'(by omega) := by
            congr 1
          have hP2 : P[(i.1 + 1) % n]'(Nat.mod_lt _ (by omega)) =
              P[(k + 1) % (n - 1) + 1]'(by omega) := by congr 1
          rw [← hP1, ← hP2]; exact hspan
        · have hi_last : i.1 = n - 1 := by omega
          have hm' : (k + 1) % (n - 1) = 0 := by rw [show k + 1 = n - 1 by omega, Nat.mod_self]
          have hlt0 : (k + 1) % (n - 1) < i.1 := by omega
          rw [ite_eq_left hlt0]
          have hprev : (i.1 + n - 1) % n = k := by
            rw [show i.1 + n - 1 = k + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hnxt : (i.1 + 1) % n = (k + 1) % (n - 1) := by
            rw [hm', show i.1 + 1 = n by omega, Nat.mod_self]
          have hP1 : P[(i.1 + n - 1) % n]'(Nat.mod_lt _ (by omega)) = P[k]'(by omega) := by
            congr 1
          have hP2 : P[(i.1 + 1) % n]'(Nat.mod_lt _ (by omega)) =
              P[(k + 1) % (n - 1)]'(by omega) := by congr 1
          rw [← hP1, ← hP2]; exact hspan
      · have hm' : (k + 1) % (n - 1) = k + 1 := Nat.mod_eq_of_lt (by omega)
        have hlt1 : (k + 1) % (n - 1) < i.1 := by omega
        rw [ite_eq_left hlt1]
        have hstep := hccw k (by omega)
        have hmodn : (k + 1) % n = k + 1 := Nat.mod_eq_of_lt (by omega)
        have hP2 : P[(k + 1) % n]'(Nat.mod_lt _ (by omega)) =
            P[(k + 1) % (n - 1)]'(by omega) := by congr 1; omega
        rw [← hP2]; exact hstep
    · rw [ite_eq_right hki]
      by_cases hkl : k + 1 < n - 1
      · have hm' : (k + 1) % (n - 1) = k + 1 := Nat.mod_eq_of_lt hkl
        have hnot : ¬ (k + 1) % (n - 1) < i.1 := by omega
        rw [ite_eq_right hnot]
        have hstep := hccw (k + 1) (by omega)
        have hmodn : (k + 1 + 1) % n = k + 1 + 1 := Nat.mod_eq_of_lt (by omega)
        have hP2 : P[(k + 1 + 1) % n]'(Nat.mod_lt _ (by omega)) =
            P[(k + 1) % (n - 1) + 1]'(by omega) := by congr 1; omega
        rw [← hP2]; exact hstep
      · have hk_eq : k = n - 2 := by omega
        have hm' : (k + 1) % (n - 1) = 0 := by rw [show k + 1 = n - 1 by omega, Nat.mod_self]
        by_cases hi0 : i.1 = 0
        · have hnot : ¬ (k + 1) % (n - 1) < i.1 := by omega
          rw [ite_eq_right hnot]
          have hprev : (i.1 + n - 1) % n = k + 1 := by
            rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          have hnxt : (i.1 + 1) % n = (k + 1) % (n - 1) + 1 := by
            rw [hi0, hm', Nat.mod_eq_of_lt (by omega)]
          have hP1 : P[(i.1 + n - 1) % n]'(Nat.mod_lt _ (by omega)) = P[k + 1]'(by omega) := by
            congr 1
          have hP2 : P[(i.1 + 1) % n]'(Nat.mod_lt _ (by omega)) =
              P[(k + 1) % (n - 1) + 1]'(by omega) := by congr 1
          rw [← hP1, ← hP2]; exact hspan
        · have hlt0 : (k + 1) % (n - 1) < i.1 := by omega
          rw [ite_eq_left hlt0]
          have hstep := hccw (k + 1) (by omega)
          have hmodn : (k + 1 + 1) % n = 0 := by rw [show k + 1 + 1 = n by omega, Nat.mod_self]
          have hP2 : P[(k + 1 + 1) % n]'(Nat.mod_lt _ (by omega)) =
              P[(k + 1) % (n - 1)]'(by omega) := by congr 1; omega
          rw [← hP2]; exact hstep
  · let rot' := if i.1 < rot then rot - 1 else if rot < n - 1 then rot else 0
    have hrot'_lt : rot' < (P.eraseIdx i.1).length := by
      simp only [rot', hlen]; split_ifs <;> omega
    refine ⟨rot', hrot'_lt, ?_⟩
    have hsub : ((P.eraseIdx i.1).rotate rot').Sublist (P.rotate rot) := by
      have heq : (P.eraseIdx i.1).rotate rot' = (P.rotate rot).eraseIdx ((i.1 + n - rot) % n) := by
        apply List.ext_getElem
        · have hpos_lt : (i.1 + n - rot) % n < (P.rotate rot).length := by
            rw [List.length_rotate]; exact Nat.mod_lt _ (by omega)
          rw [List.length_rotate, List.length_eraseIdx_of_lt hpos_lt, List.length_rotate, hlen]
        · intro k hk1 hk2
          rw [List.length_rotate, hlen] at hk1
          have hmod_r : (k + rot') % (P.eraseIdx i.1).length = (k + rot') % (n - 1) := by rw [hlen]
          set pos := (i.1 + n - rot) % n
          rw [List.getElem_rotate, List.getElem_eraseIdx, List.getElem_eraseIdx]
          have hpos_lt : pos < n := Nat.mod_lt _ (by omega)
          by_cases hkp : k < pos
          · simp only [List.getElem_rotate]
            have hidx_eq : (if (k + rot') % (n - 1) < i.1 then (k + rot') % (n - 1)
                else (k + rot') % (n - 1) + 1) = (k + rot) % n := by
              simp only [pos, rot'] at hkp ⊢
              by_cases hir : i.1 < rot
              · rw [ite_eq_left hir]
                have hpos_v : (i.1 + n - rot) % n = i.1 + n - rot := Nat.mod_eq_of_lt (by omega)
                rw [hpos_v] at hkp
                by_cases hkr : k + (rot - 1) < n - 1
                · rw [Nat.mod_eq_of_lt hkr, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
                  omega
                · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                    ite_eq_left (by omega), Nat.mod_eq_sub_mod (by omega),
                    Nat.mod_eq_of_lt (by omega)]
                  omega
              · rw [ite_eq_right hir]
                have hpos_v : (i.1 + n - rot) % n = i.1 - rot := by
                  rw [show i.1 + n - rot = i.1 - rot + n by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega)]
                rw [hpos_v] at hkp
                have hrl : rot < n - 1 := by omega
                rw [ite_eq_left hrl, Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega),
                  Nat.mod_eq_of_lt (by omega)]
            split_ifs with hlt
            · congr 1; rw [hmod_r] at hlt ⊢; rw [ite_eq_left hlt] at hidx_eq; exact hidx_eq
            · congr 1; rw [hmod_r] at hlt ⊢; rw [ite_eq_right hlt] at hidx_eq; exact hidx_eq
          · simp only [List.getElem_rotate]
            have hidx_eq : (if (k + rot') % (n - 1) < i.1 then (k + rot') % (n - 1)
                else (k + rot') % (n - 1) + 1) = (k + 1 + rot) % n := by
              simp only [pos, rot'] at hkp ⊢
              by_cases hir : i.1 < rot
              · rw [ite_eq_left hir]
                have hpos_v : (i.1 + n - rot) % n = i.1 + n - rot := Nat.mod_eq_of_lt (by omega)
                rw [hpos_v] at hkp
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                  ite_eq_right (by omega), Nat.mod_eq_sub_mod (by omega),
                  Nat.mod_eq_of_lt (by omega)]
                omega
              · rw [ite_eq_right hir]
                have hpos_v : (i.1 + n - rot) % n = i.1 - rot := by
                  rw [show i.1 + n - rot = i.1 - rot + n by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega)]
                rw [hpos_v] at hkp
                by_cases hrl : rot < n - 1
                · rw [ite_eq_left hrl]
                  by_cases hkr : k + rot < n - 1
                  · rw [Nat.mod_eq_of_lt hkr, ite_eq_right (by omega),
                      Nat.mod_eq_of_lt (by omega)]
                    omega
                  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                      ite_eq_left (by omega), Nat.mod_eq_sub_mod (by omega),
                      Nat.mod_eq_of_lt (by omega)]
                    omega
                · rw [ite_eq_right hrl, add_zero, Nat.mod_eq_of_lt (by omega),
                    ite_eq_left (by omega), Nat.mod_eq_sub_mod (by omega),
                    Nat.mod_eq_of_lt (by omega)]
                  omega
            split_ifs with hlt
            · congr 1; rw [hmod_r] at hlt ⊢; rw [ite_eq_left hlt] at hidx_eq; exact hidx_eq
            · congr 1; rw [hmod_r] at hlt ⊢; rw [ite_eq_right hlt] at hidx_eq; exact hidx_eq
      rw [heq]; exact List.eraseIdx_sublist _ _
    exact hpw.sublist (hsub.map _)

/-- Directed edge multiset equality helper: boundary edges of a triangulation of a ring `ring`. -/
@[expose] def ringDirectedEdges (ring : List ℕ) : List (ℕ × ℕ) :=
  (List.range ring.length).map fun i ↦ (ring[i]!, ring[(i + 1) % ring.length]!)

/-- Directed edges of a triangle list (3 directed edges per CCW triangle). -/
@[expose] def trisDirectedEdges (tris : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) :=
  tris.flatMap fun t ↦ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]

/-- List formula for `ringDirectedEdges ring`. -/
theorem ringDirectedEdges_eq (ring : List ℕ) :
    ringDirectedEdges ring =
      (List.range ring.length).map fun i ↦ (ring[i]!, ring[(i + 1) % ring.length]!) := rfl
/-- List formula for `trisDirectedEdges tris`. -/
theorem trisDirectedEdges_eq (tris : List (ℕ × ℕ × ℕ)) :
    trisDirectedEdges tris = tris.flatMap fun t ↦ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] :=
  rfl

/-- Net directed edge balance: every boundary edge `(u, v)` of `ring` has
`count (u, v) - count (v, u) = 1`,
every internal edge has `count (u, v) = count (v, u)`, and every triangle vertex belongs to `ring`.
Equivalently, `trisDirectedEdges tris` plus reverse internal edges equals `ringDirectedEdges ring`
plus matched internal pairs! Here we express it cleanly via exact signed edge-count conservation. -/
@[expose] def ConformsToRing (ring : List ℕ) (tris : List (ℕ × ℕ × ℕ)) : Prop :=
  (∀ t ∈ tris, t.1 ∈ ring ∧ t.2.1 ∈ ring ∧ t.2.2 ∈ ring ∧ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧
    t.2.2 ≠ t.1) ∧
  ∀ u v : ℕ,
    ((trisDirectedEdges tris).count (u, v) : ℤ) - ((trisDirectedEdges tris).count (v, u) : ℤ) =
    ((ringDirectedEdges ring).count (u, v) : ℤ) - ((ringDirectedEdges ring).count (v, u) : ℤ)

/-- Helper: search for the first index `i < ring.length` forming a valid star-preserving ear. -/
private noncomputable def findStarEarLoopM (verts : Array Point2D) (w : Point2D)
    (ring : List ℕ) : ℕ → TimeM ℕ (Option ℕ)
  | 0 => pure none
  | idx + 1 => do
      TimeM.tick 1
      let n := ring.length
      let ip := (idx + n - 1) % n
      let inx := (idx + 1) % n
      let a := verts[ring[ip]!]!
      let b := verts[ring[idx]!]!
      let c := verts[ring[inx]!]!
      if (0 : ℝ) < cross2D w a c ∧ (0 : ℝ) < cross2D a b c then
        pure (some idx)
      else
        findStarEarLoopM verts w ring idx

/-- Deterministic `O(d²)` star-polygon triangulator: given center `w` and cyclic vertex-index list
`ring` of length `d ≥ 3` forming a `StarRing w`, produces `d - 2` strictly CCW triangles. -/
noncomputable def triangulateStarAuxM (verts : Array Point2D) (w : Point2D) :
    ℕ → List ℕ → TimeM ℕ (List (ℕ × ℕ × ℕ))
  | 0, _ => pure []
  | fuel + 1, ring => do
      TimeM.tick 1
      let n := ring.length
      if n ≤ 3 then
        if n = 3 then
          pure [(ring[0]!, ring[1]!, ring[2]!)]
        else
          pure []
      else
        let ear? ← findStarEarLoopM verts w ring n
        match ear? with
        | some i =>
            let ip := (i + n - 1) % n
            let inx := (i + 1) % n
            let rest ← triangulateStarAuxM verts w fuel (ring.eraseIdx i)
            pure ((ring[ip]!, ring[i]!, ring[inx]!) :: rest)
        | none =>
            -- Only reachable when `n = 4` with an antipodal diagonal through `w`!
            if (0 : ℝ) < cross2D verts[ring[0]!]! verts[ring[1]!]! verts[ring[2]!]! ∧
               (0 : ℝ) < cross2D verts[ring[2]!]! verts[ring[3]!]! verts[ring[0]!]! then
              pure [(ring[0]!, ring[1]!, ring[2]!), (ring[2]!, ring[3]!, ring[0]!)]
            else
              pure [(ring[1]!, ring[2]!, ring[3]!), (ring[3]!, ring[0]!, ring[1]!)]

/-- Deterministic star-polygon triangulation entry point (`O(d²)` ticks, `O(1)` for `d ≤ 8`). -/
noncomputable def triangulateStarM (verts : Array Point2D) (w : Point2D) (ring : List ℕ) :
    TimeM ℕ (List (ℕ × ℕ × ℕ)) :=
  triangulateStarAuxM verts w ring.length ring

private theorem findStarEarLoopM_spec (verts : Array Point2D) (w : Point2D) (ring : List ℕ) :
    ∀ k ≤ ring.length,
      (findStarEarLoopM verts w ring k).time ≤ k ∧
      match (findStarEarLoopM verts w ring k).ret with
      | none => ∀ idx < k,
          ¬ ((0 : ℝ) < cross2D w verts[ring[(idx + ring.length - 1) % ring.length]!]!
                verts[ring[(idx + 1) % ring.length]!]! ∧
             (0 : ℝ) < cross2D verts[ring[(idx + ring.length - 1) % ring.length]!]!
                verts[ring[idx]!]! verts[ring[(idx + 1) % ring.length]!]!)
      | some i => i < k ∧
          (0 : ℝ) < cross2D w verts[ring[(i + ring.length - 1) % ring.length]!]!
            verts[ring[(i + 1) % ring.length]!]! ∧
          (0 : ℝ) < cross2D verts[ring[(i + ring.length - 1) % ring.length]!]!
            verts[ring[i]!]! verts[ring[(i + 1) % ring.length]!]! := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [findStarEarLoopM]
  | succ k ih =>
    intro hk
    simp only [findStarEarLoopM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
    by_cases hcond :
        (0 : ℝ) < cross2D w verts[ring[(k + ring.length - 1) % ring.length]!]!
            verts[ring[(k + 1) % ring.length]!]! ∧
        (0 : ℝ) < cross2D verts[ring[(k + ring.length - 1) % ring.length]!]!
            verts[ring[k]!]! verts[ring[(k + 1) % ring.length]!]!
    · rw [ite_eq_left hcond]
      simp only [TimeM.time_pure, TimeM.ret_pure, add_zero]
      exact ⟨by omega, by omega, hcond.1, hcond.2⟩
    · simp only [hcond, ↓reduceIte]
      have hrec := ih (by omega)
      refine ⟨by omega, ?_⟩
      cases hret : (findStarEarLoopM verts w ring k).ret with
      | none =>
        rw [hret] at hrec
        intro idx hidx
        rcases eq_or_lt_of_le (show idx ≤ k by omega) with rfl | hlt
        · exact hcond
        · exact hrec.2 idx hlt
      | some i =>
        rw [hret] at hrec
        exact ⟨by omega, hrec.2.2.1, hrec.2.2.2⟩

/-- Star region union `⋃_i ClosedTri w P[i] P[i+1]`. -/
@[expose] def StarUnion (w : Point2D) (P : List Point2D) : Set Point2D :=
  {q | ∃ i : Fin P.length,
    q ∈ ClosedTri w P[i.1] (P[(i.1 + 1) % P.length]'(Nat.mod_lt _ (by have := i.2; omega)))}

/-- Open angular sector disjointness: in a `StarRing w P`, if `q` satisfies
`0 < cross2D w P[a] q` and `0 < cross2D P[b] w q` where `a, b` are consecutive (`b = a + 1 mod n`)
with `0 < cross2D w P[a] P[b]`, then `q` cannot lie in `ClosedTri w P[k] P[k+1]` for any `k ≠ a`. -/
private theorem starRing_sector_disjoint {w : Point2D} {P : List Point2D} (hs : StarRing w P)
    (a k : Fin P.length) (hne : k ≠ a)
    {q : Point2D} (hq1 : 0 < cross2D w P[a.1] q)
    (hq2 : 0 < cross2D (P[(a.1 + 1) % P.length]'(Nat.mod_lt _ (by have := hs.1; omega))) w q) :
    q ∉ ClosedTri w P[k.1] (P[(k.1 + 1) % P.length]'(Nat.mod_lt _ (by have := hs.1; omega))) := by
  intro hmem
  let n := P.length
  have h3 := hs.1
  -- Rotate the plane so `P[a] - w` lies on the positive `x`-axis!
  set pa := P[a.1]
  have hpa_ne : pa ≠ w := hs.ne_center (List.getElem_mem ..)
  let dx := pa.1 - w.1
  let dy := pa.2 - w.2
  have hpos : 0 < dx * dx + dy * dy := by
    by_contra h; push Not at h
    exact hpa_ne (Prod.ext (by nlinarith [sq_nonneg dx, sq_nonneg dy])
      (by nlinarith [sq_nonneg dx, sq_nonneg dy]))
  set rotPt : Point2D → Point2D := fun u ↦
    (dx * (u.1 - w.1) + dy * (u.2 - w.2), -dy * (u.1 - w.1) + dx * (u.2 - w.2))
  have hcr_rot : ∀ u v : Point2D,
      cross2D (0, 0) (rotPt u) (rotPt v) = (dx * dx + dy * dy) * cross2D w u v := by
    intro u v; simp only [rotPt, cross2D_eq]; ring
  have hcr0_eq : ∀ u v : Point2D, cross0 u v = cross2D (0, 0) u v := fun u v ↦ by
    simp only [cross0_eq, cross2D_eq]; ring
  set Q := (P.map rotPt).rotate a.1
  have hQ_len : Q.length = n := by simp [Q, n]
  have hQ_sr : StarRing (0, 0) Q := (starRing_rotatePlane hs dx dy hpos).rotate a.1
  have hQ_get : ∀ j (hj : j < n), Q[j]'(by omega) =
      rotPt (P[(j + a.1) % n]'(Nat.mod_lt _ (by omega))) := by
    intro j hj; simp [Q, n, List.getElem_rotate]
  have hQ0_x : (0 : ℝ) < (Q[0]'(by omega)).1 := by
    rw [hQ_get 0 (by omega)]
    have hP0 : P[(0 + a.1) % n]'(Nat.mod_lt _ (by omega)) = pa := by
      congr 1; rw [zero_add]; exact Nat.mod_eq_of_lt a.2
    rw [hP0]; exact hpos
  have hQ0_y : (Q[0]'(by omega)).2 = 0 := by
    rw [hQ_get 0 (by omega)]
    have hP0 : P[(0 + a.1) % n]'(Nat.mod_lt _ (by omega)) = pa := by
      congr 1; rw [zero_add]; exact Nat.mod_eq_of_lt a.2
    rw [hP0]; simp only [rotPt, pa, dx, dy]; ring
  have hQ_pw : Q.Pairwise angLt := by
    obtain ⟨_, _, r, hr, hpwr⟩ := hQ_sr
    have hpw_r : (Q.rotate r).Pairwise angLt := by
      have hmap0 : (Q.rotate r).map (fun u : Point2D ↦ (u.1 - (0, 0).1, u.2 - (0, 0).2)) =
          Q.rotate r := by simp
      rwa [hmap0] at hpwr
    have hr0 : r = 0 := by
      by_contra hr_ne
      have hQ_len_r : (Q.rotate r).length = Q.length := List.length_rotate Q r
      have hidx : Q.length - r < (Q.rotate r).length := by omega
      have hlt : angLt ((Q.rotate r)[0]'(by omega)) ((Q.rotate r)[Q.length - r]'hidx) :=
        (List.pairwise_iff_getElem.mp hpw_r) 0 (Q.length - r) (by omega) hidx (by omega)
      have hQ0_eq : (Q.rotate r)[Q.length - r]'hidx = Q[0]'(by omega) := by
        rw [List.getElem_rotate]; congr 1
        rw [Nat.sub_add_cancel hr.le, Nat.mod_self]
      rw [hQ0_eq] at hlt
      have hQ0U : isUpperVec (Q[0]'(by omega)) := Or.inr ⟨hQ0_y, hQ0_x⟩
      rcases hlt with ⟨_, h0L⟩ | ⟨hu, _, hcr⟩ | ⟨_, h0L, _⟩
      · exact h0L hQ0U
      · simp only [cross0_eq, hQ0_y] at hcr; rcases hu with hu2 | ⟨hu2, _⟩ <;> nlinarith
      · exact h0L hQ0U
    subst hr0; simpa only [List.rotate_zero] using hpw_r
  -- `q' = rotPt q` satisfies `0 < cross0 Q[0] q'` (so `q'.2 > 0`, upper!) and
  -- `0 < cross0 q' Q[1]` (so `angLt q' Q[1]`!).
  set q' := rotPt q
  have hq'_y : (0 : ℝ) < q'.2 := by
    have h1 := hcr_rot pa q
    have h0 : rotPt pa = (dx * dx + dy * dy, 0) := by
      simp only [rotPt, dx, dy]; exact Prod.ext rfl (by ring)
    have hmul : (0 : ℝ) < (dx * dx + dy * dy) * cross2D w pa q := mul_pos hpos hq1
    rw [h0] at h1
    change cross2D (0, 0) (dx * dx + dy * dy, 0) q' = (dx * dx + dy * dy) * cross2D w pa q at h1
    have h2 : cross2D (0, 0) (dx * dx + dy * dy, 0) q' = (dx * dx + dy * dy) * q'.2 := by
      simp only [cross2D_eq]; ring
    nlinarith
  have hQ1_y : (0 : ℝ) < (Q[1]'(by omega)).2 := by
    have hc := hQ_sr.2.1 0 (by omega)
    have hQ1_eq : Q[(0 + 1) % Q.length]'(Nat.mod_lt _ (by omega)) = Q[1]'(by omega) := by
      congr 1; exact Nat.mod_eq_of_lt (by omega)
    rw [hQ1_eq] at hc
    simp only [cross2D_eq, sub_zero, hQ0_y] at hc; nlinarith [hQ0_x]
  have hq'_lt1 : (0 : ℝ) < cross0 q' (Q[1]'(by omega)) := by
    have h1 := hcr_rot q (P[(a.1 + 1) % n]'(Nat.mod_lt _ (by omega)))
    have hq2' : (0 : ℝ) < cross2D w q (P[(a.1 + 1) % n]'(Nat.mod_lt _ (by omega))) := by
      have : cross2D w q (P[(a.1 + 1) % n]'(Nat.mod_lt _ (by omega))) =
          cross2D (P[(a.1 + 1) % n]'(Nat.mod_lt _ (by omega))) w q := (cross2D_cyc ..).symm
      linarith
    rw [hQ_get 1 (by omega), hcr0_eq]
    have hPeq : P[(1 + a.1) % n]'(Nat.mod_lt _ (by omega)) =
        P[(a.1 + 1) % n]'(Nat.mod_lt _ (by omega)) := by congr 1; rw [Nat.add_comm]
    rw [hPeq, h1]
    exact mul_pos hpos hq2'
  -- So `angLt q' Q[1]`!
  have hang_q1 : angLt q' (Q[1]'(by omega)) :=
    Or.inr (Or.inl ⟨Or.inl hq'_y, Or.inl hQ1_y, hq'_lt1⟩)
  -- Locate `k` as `jk = (k + n - a) % n` (`1 ≤ jk < n`):
  set jk := (k.1 + n - a.1) % n
  have hjk_lt : jk < n := Nat.mod_lt _ (by omega)
  have hjk_map : (jk + a.1) % n = k.1 := by
    simp only [jk]
    rw [Nat.mod_add_mod, show k.1 + n - a.1 + a.1 = k.1 + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
  have hjk_pos : 1 ≤ jk := by
    by_contra h0; push Not at h0
    have hjk0 : jk = 0 := by omega
    rw [hjk0, zero_add, Nat.mod_eq_of_lt a.2] at hjk_map
    exact hne (Fin.ext hjk_map.symm)
  -- `q ∈ ClosedTri w P[k] P[k+1]` gives `0 ≤ cross0 Q[jk] q'` and `0 ≤ cross0 q' Q[(jk+1)%n]`!
  have hmem_jk : (0 : ℝ) ≤ cross0 (Q[jk]'(by omega)) q' ∧
      (0 : ℝ) ≤ cross0 q' (Q[(jk + 1) % n]'(by rw [hQ_len]; exact Nat.mod_lt _ (by omega))) := by
    have h1 := hcr_rot (P[k.1]) q
    have h2 := hcr_rot q (P[(k.1 + 1) % n]'(Nat.mod_lt _ (by omega)))
    have hmem2 : (0 : ℝ) ≤ cross2D w q (P[(k.1 + 1) % n]'(Nat.mod_lt _ (by omega))) := by
      have : cross2D w q (P[(k.1 + 1) % n]'(Nat.mod_lt _ (by omega))) =
          cross2D (P[(k.1 + 1) % n]'(Nat.mod_lt _ (by omega))) w q := (cross2D_cyc ..).symm
      linarith [hmem.2.2]
    rw [hQ_get jk hjk_lt, hQ_get ((jk + 1) % n) (Nat.mod_lt _ (by omega)), hcr0_eq, hcr0_eq]
    have hnxt : ((jk + 1) % n + a.1) % n = (k.1 + 1) % n := by
      rw [Nat.mod_add_mod, show jk + 1 + a.1 = jk + a.1 + 1 by omega,
        Nat.add_mod, hjk_map, Nat.add_mod_mod]
    have hP1 : P[(jk + a.1) % n]'(Nat.mod_lt _ (by omega)) = P[k.1] := by congr 1
    have hP2 : P[((jk + 1) % n + a.1) % n]'(Nat.mod_lt _ (by omega)) =
        P[(k.1 + 1) % n]'(Nat.mod_lt _ (by omega)) := by congr 1
    rw [hP1, hP2, h1, h2]
    exact ⟨mul_nonneg hpos.le hmem.1, mul_nonneg hpos.le hmem2⟩
  -- Since `1 ≤ jk`, `angLt q' Q[1]` and `(jk = 1 ∨ angLt Q[1] Q[jk])` implies `angLt q' Q[jk]`!
  have hq'_ne : q' ≠ (0, 0) := fun h ↦ by rw [h] at hq'_y; linarith
  have hQne : ∀ j (hj : j < n), Q[j]'(by omega) ≠ (0, 0) := fun j hj ↦
    hQ_sr.ne_center (List.getElem_mem ..)
  have hang_qjk : angLt q' (Q[jk]'(by omega)) := by
    rcases eq_or_lt_of_le hjk_pos with h1 | hgt1
    · have hQ1 : Q[jk]'(by omega) = Q[1]'(by omega) := by congr 1; exact h1.symm
      rw [hQ1]; exact hang_q1
    · exact angLt_trans hq'_ne (hQne 1 (by omega)) (hQne jk hjk_lt) hang_q1
        ((List.pairwise_iff_getElem.mp hQ_pw) 1 jk (by omega) (by omega) hgt1)
  have hjk1_lt : (jk + 1) % n < Q.length := by rw [hQ_len]; exact Nat.mod_lt _ (by omega)
  rcases hang_qjk with ⟨_, hjkL⟩ | ⟨_, _, hcr⟩ | ⟨hqL, _, _⟩
  · by_cases hkl : jk + 1 < n
    · have hQ_next : Q[(jk + 1) % n]'hjk1_lt = Q[jk + 1]'(by omega) := by
        congr 1; exact Nat.mod_eq_of_lt hkl
      have hjk1L : ¬ isUpperVec (Q[(jk + 1) % n]'hjk1_lt) := by
        rw [hQ_next]
        have hlt := (List.pairwise_iff_getElem.mp hQ_pw) jk (jk + 1)
          (by omega) (by omega) (by omega)
        rcases hlt with ⟨hU, _⟩ | ⟨hU, _, _⟩ | ⟨_, hL, _⟩
        · exact (hjkL hU).elim
        · exact (hjkL hU).elim
        · exact hL
      have hcr_step : (0 : ℝ) < cross0 (Q[jk]'(by omega)) (Q[(jk + 1) % n]'hjk1_lt) := by
        have hc := hQ_sr.2.1 jk (by omega)
        have hQ_m : Q[(jk + 1) % Q.length]'(Nat.mod_lt _ (by omega)) = Q[(jk + 1) % n]'hjk1_lt := by
          congr 1; rw [hQ_len]
        rw [hQ_m, ← hcr0_eq] at hc; exact hc
      have h2 : cross0 (Q[jk]'(by omega)) (Q[(jk + 1) % n]'hjk1_lt) * q'.2 =
          cross0 q' (Q[(jk + 1) % n]'hjk1_lt) * (Q[jk]'(by omega)).2 +
          cross0 (Q[jk]'(by omega)) q' * (Q[(jk + 1) % n]'hjk1_lt).2 := by
        simp only [cross0_eq]; ring
      have hy1 : (Q[jk]'(by omega)).2 ≤ 0 := by
        simp only [isUpperVec_iff, not_or, not_and, not_lt] at hjkL; exact hjkL.1
      have hy2 : (Q[(jk + 1) % n]'hjk1_lt).2 ≤ 0 := by
        simp only [isUpperVec_iff, not_or, not_and, not_lt] at hjk1L; exact hjk1L.1
      nlinarith [hmem_jk.1, hmem_jk.2]
    · have hm0 : (jk + 1) % n = 0 := by rw [show jk + 1 = n by omega, Nat.mod_self]
      have h2 := hmem_jk.2; simp only [hm0, cross0_eq, hQ0_y] at h2
      nlinarith
  · simp only [cross0_eq] at hcr hmem_jk; linarith [hmem_jk.1]
  · exact hqL (Or.inl hq'_y)

/-- Directed-edge balance conservation when clipping one ear `(ring[ip], ring[i], ring[inx])`. -/
private theorem conformsToRing_cons_ear {ring : List ℕ} {i : ℕ} (h4 : 4 ≤ ring.length)
    (hi : i < ring.length) (hnd : ring.Nodup) {rest : List (ℕ × ℕ × ℕ)}
    (hrest : ConformsToRing (ring.eraseIdx i) rest) :
    let n := ring.length
    let ip := (i + n - 1) % n
    let inx := (i + 1) % n
    ConformsToRing ring ((ring[ip]!, ring[i]!, ring[inx]!) :: rest) := by
  dsimp only
  set n := ring.length
  set ip := (i + n - 1) % n
  set inx := (i + 1) % n
  have hip_lt : ip < n := Nat.mod_lt _ (by omega)
  have hinx_lt : inx < n := Nat.mod_lt _ (by omega)
  have hsub_mem : ∀ x ∈ ring.eraseIdx i, x ∈ ring := fun x hx ↦
    (List.eraseIdx_sublist ring i).subset hx
  have hip_ne_i : ip ≠ i := by
    simp only [ip]
    by_cases h0 : i = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show i + n - 1 =
      i - 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  have hi_ne_inx : i ≠ inx := by
    simp only [inx]
    by_cases hl : i + 1 < n
    · rw [Nat.mod_eq_of_lt hl]; omega
    · rw [show i + 1 = n by omega, Nat.mod_self]; omega
  have hinx_ne_ip : inx ≠ ip := by
    simp only [ip, inx]
    by_cases h0 : i = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · by_cases hl : i + 1 < n
      · rw [Nat.mod_eq_of_lt hl, show i + n - 1 = i - 1 + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]; omega
      · rw [show i + 1 = n by omega, Nat.mod_self, show i + n - 1 = i - 1 + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  constructor
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | htr
    · rw [getElem!_pos ring ip hip_lt, getElem!_pos ring i hi, getElem!_pos ring inx hinx_lt]
      refine ⟨List.getElem_mem .., List.getElem_mem .., List.getElem_mem .., ?_, ?_, ?_⟩
      · intro h; exact hip_ne_i ((List.Nodup.getElem_inj_iff hnd).mp h)
      · intro h; exact hi_ne_inx ((List.Nodup.getElem_inj_iff hnd).mp h)
      · intro h; exact hinx_ne_ip ((List.Nodup.getElem_inj_iff hnd).mp h)
    · obtain ⟨h1, h2, h3, h4', h5, h6⟩ := hrest.1 t htr
      exact ⟨hsub_mem _ h1, hsub_mem _ h2, hsub_mem _ h3, h4', h5, h6⟩
  · intro u v
    -- `trisDirectedEdges ((a, b, c) :: rest) = [(a,b), (b,c), (c,a)] ++ trisDirectedEdges rest`!
    -- And `ringDirectedEdges ring` differs from `ringDirectedEdges (ring.eraseIdx i)` by replacing
    -- single edge `(a, c)` with the two edges `(a, b), (b, c)`!
    set a := ring[ip]!
    set b := ring[i]!
    set c := ring[inx]!
    have htri_cnt : ∀ x y : ℕ,
        (trisDirectedEdges ((a, b, c) :: rest)).count (x, y) =
        ([(a, b), (b, c), (c, a)] : List (ℕ × ℕ)).count (x, y) +
        (trisDirectedEdges rest).count (x, y) := by
      intro x y; simp only [trisDirectedEdges, List.flatMap_cons, List.count_append]
    -- Relate `ringDirectedEdges ring` and `ringDirectedEdges (ring.eraseIdx i)` via permutation!
    have hring_perm : (ringDirectedEdges ring).Perm
        ((a, b) :: (b, c) :: ((ringDirectedEdges (ring.eraseIdx i)).erase (a, c))) ∧
        (a, c) ∈ ringDirectedEdges (ring.eraseIdx i) := by
      -- Express both edge lists as `ring.zip (ring.rotate 1)`!
      have hzip : ∀ L : List ℕ, 2 ≤ L.length →
          ringDirectedEdges L = L.zip (L.rotate 1) := by
        intro L hL
        apply List.ext_getElem
        · simp only [ringDirectedEdges, List.length_map, List.length_range, List.length_zip,
            List.length_rotate, min_self]
        · intro k hk1 hk2
          simp only [ringDirectedEdges, List.getElem_map, List.getElem_range, List.getElem_zip,
            List.getElem_rotate]
          rw [getElem!_pos L k (by simpa [ringDirectedEdges] using hk1),
            getElem!_pos L ((k + 1) % L.length) (Nat.mod_lt _ (by omega))]
      -- Rotate so `i` is at index `1` (`ip` at `0`, `inx` at `2`)!
      have hrot_perm : ∀ L : List ℕ, ∀ r : ℕ,
          (L.zip (L.rotate 1)).Perm ((L.rotate r).zip ((L.rotate r).rotate 1)) := by
        intro L r
        have h1 : (L.rotate r).zip ((L.rotate r).rotate 1) = (L.zip (L.rotate 1)).rotate r := by
          apply List.ext_getElem
          · simp
          · intro k hk1 hk2
            simp only [List.getElem_zip, List.getElem_rotate, List.length_zip, List.length_rotate,
              min_self]
            have hm : ((k + 1) % L.length + r) % L.length =
                ((k + r) % L.length + 1) % L.length := by
              rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
            rw [Prod.mk.injEq]
            exact ⟨rfl, by congr 1⟩
        rw [h1]; exact (List.rotate_perm _ r).symm
      rw [hzip ring (by omega),
        hzip (ring.eraseIdx i) (by rw [List.length_eraseIdx_of_lt hi]; omega)]
      -- Rotate `ring` by `ip` so it starts `a :: b :: c :: tl`, and `ring.eraseIdx i` by `ip'`
      -- so it starts `a :: c :: tl`!
      set tl := (ring.rotate ip).drop 3
      have hring_rot : ring.rotate ip = a :: b :: c :: tl := by
        have hlen_r : (ring.rotate ip).length = n := List.length_rotate ring ip
        have h0 : (ring.rotate ip)[0]'(by omega) = a := by
          rw [List.getElem_rotate]; change ring[(0 + ip) % n]'(Nat.mod_lt _ (by omega)) = ring[ip]!
          rw [getElem!_pos ring ip hip_lt]; congr 1; rw [zero_add, Nat.mod_eq_of_lt hip_lt]
        have h1 : (ring.rotate ip)[1]'(by omega) = b := by
          rw [List.getElem_rotate]; change ring[(1 + ip) % n]'(Nat.mod_lt _ (by omega)) = ring[i]!
          rw [getElem!_pos ring i hi]; congr 1
          rw [Nat.add_comm]; exact prev_succ_mod (by omega) hi
        have h2 : (ring.rotate ip)[2]'(by omega) = c := by
          rw [List.getElem_rotate]; change ring[(2 + ip) % n]'(Nat.mod_lt _ (by omega)) = ring[inx]!
          rw [getElem!_pos ring inx hinx_lt]; congr 1
          simp only [ip, inx]
          by_cases hi0 : i = 0
          · subst hi0
            have h1' : (0 + n - 1) % n = n - 1 := by
              rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
            rw [h1', show 2 + (n - 1) = 1 + n by omega, Nat.add_mod_right]
          · have h1' : (i + n - 1) % n = i - 1 := by
              rw [show i + n - 1 = i - 1 + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [h1', show 2 + (i - 1) = i + 1 by omega]
        match hr : ring.rotate ip with
        | [] => simp [hr] at hlen_r; omega
        | [x] => simp [hr] at hlen_r; omega
        | [x, y] => simp [hr] at hlen_r; omega
        | x :: y :: z :: rest' =>
          simp only [hr] at h0 h1 h2
          simp only [tl, hr, List.drop_succ_cons, List.drop_zero, List.getElem_cons_zero,
            List.getElem_cons_succ] at h0 h1 h2 ⊢
          rw [h0, h1, h2]
      -- And `ring.eraseIdx i` rotated by `if i = 0 then n - 2 else i - 1` equals `a :: c :: tl`!
      set ip' := if i = 0 then n - 2 else i - 1
      have herase_rot : (ring.eraseIdx i).rotate ip' = a :: c :: tl := by
        have h1 : (ring.eraseIdx i).rotate ip' = (ring.rotate ip).eraseIdx 1 := by
          apply List.ext_getElem
          · have hlen_e : (ring.eraseIdx i).length = n - 1 := List.length_eraseIdx_of_lt hi
            have hlen_r : (ring.rotate ip).length = n := List.length_rotate ring ip
            rw [List.length_rotate, hlen_e, List.length_eraseIdx_of_lt (by omega), hlen_r]
          · intro k hk1 hk2
            have hlen_e : (ring.eraseIdx i).length = n - 1 := List.length_eraseIdx_of_lt hi
            rw [List.length_rotate, hlen_e] at hk1
            rw [List.getElem_rotate, List.getElem_eraseIdx, List.getElem_eraseIdx]
            by_cases hk0 : k = 0
            · subst hk0
              simp only [Nat.zero_lt_one, ↓reduceDIte, List.getElem_rotate]
              by_cases hi0 : i = 0
              · have hip'_v : ip' = n - 2 := by simp [ip', hi0]
                have hip_v : ip = n - 1 := by
                  simp only [ip, hi0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
                have hmod_e : (0 + ip') % (ring.eraseIdx i).length = n - 2 := by
                  rw [hlen_e, hip'_v, zero_add]; exact Nat.mod_eq_of_lt (by omega)
                have hnot : ¬ ((0 + ip') % (ring.eraseIdx i).length < i) := by omega
                simp only [hnot, ↓reduceDIte]
                congr 1; rw [hmod_e, zero_add, hip_v, Nat.mod_eq_of_lt (by omega)]; omega
              · have hip'_v : ip' = i - 1 := by simp [ip', hi0]
                have hip_v : ip = i - 1 := by
                  simp only [ip]; rw [show i + n - 1 = i - 1 + n by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega)]
                have hmod_e : (0 + ip') % (ring.eraseIdx i).length = i - 1 := by
                  rw [hlen_e, hip'_v, zero_add]; exact Nat.mod_eq_of_lt (by omega)
                have hlt : (0 + ip') % (ring.eraseIdx i).length < i := by omega
                simp only [hlt, ↓reduceDIte]
                congr 1; rw [hmod_e, zero_add, hip_v, Nat.mod_eq_of_lt (by omega)]
            · simp only [show ¬(k < 1) by omega, ↓reduceDIte, List.getElem_rotate]
              by_cases hi0 : i = 0
              · have hip'_v : ip' = n - 2 := by simp [ip', hi0]
                have hip_v : ip = n - 1 := by
                  simp only [ip, hi0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
                have hmod_e : (k + ip') % (ring.eraseIdx i).length = k - 1 := by
                  rw [hlen_e, hip'_v, Nat.mod_eq_sub_mod (by omega),
                    show k + (n - 2) - (n - 1) = k - 1 by omega]
                  exact Nat.mod_eq_of_lt (by omega)
                have hnot : ¬ ((k + ip') % (ring.eraseIdx i).length < i) := by omega
                simp only [hnot, ↓reduceDIte]
                congr 1
                rw [hmod_e, hip_v, Nat.mod_eq_sub_mod (by omega),
                  show k + 1 + (n - 1) - n = k by omega, Nat.mod_eq_of_lt (by omega)]
                omega
              · have hip'_v : ip' = i - 1 := by simp [ip', hi0]
                have hip_v : ip = i - 1 := by
                  simp only [ip]; rw [show i + n - 1 = i - 1 + n by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega)]
                by_cases hkn : k + (i - 1) < n - 1
                · have hmod_e : (k + ip') % (ring.eraseIdx i).length = k + (i - 1) := by
                    rw [hlen_e, hip'_v]; exact Nat.mod_eq_of_lt hkn
                  have hnot : ¬ ((k + ip') % (ring.eraseIdx i).length < i) := by omega
                  simp only [hnot, ↓reduceDIte]
                  congr 1; rw [hmod_e, hip_v, Nat.mod_eq_of_lt (by omega)]; omega
                · have hmod_e : (k + ip') % (ring.eraseIdx i).length = k + (i - 1) - (n - 1) := by
                    rw [hlen_e, hip'_v, Nat.mod_eq_sub_mod (by omega)]
                    exact Nat.mod_eq_of_lt (by omega)
                  have hlt : (k + ip') % (ring.eraseIdx i).length < i := by omega
                  simp only [hlt, ↓reduceDIte]
                  congr 1
                  rw [hmod_e, hip_v, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                  omega
        rw [h1, hring_rot]; rfl
      -- Compute `zip (rotate 1)` on `a :: b :: c :: tl` vs `a :: c :: tl`!
      have hzip_step : ∀ x y z : ℕ, ∀ ys : List ℕ,
          (x :: y :: z :: ys).zip ((x :: y :: z :: ys).rotate 1) =
            (x, y) :: (y, z) :: ((z :: ys).zip (ys ++ [x])) ∧
          (x :: z :: ys).zip ((x :: z :: ys).rotate 1) =
            (x, z) :: ((z :: ys).zip (ys ++ [x])) := by
        intro x y z ys
        simp [List.rotate_cons_succ, List.rotate_zero]
      have hp1 := hrot_perm ring ip
      rw [hring_rot, (hzip_step a b c tl).1] at hp1
      have hp2' := hrot_perm (ring.eraseIdx i) ip'
      rw [herase_rot, (hzip_step a b c tl).2] at hp2'
      have hmem_ac : (a, c) ∈ (ring.eraseIdx i).zip ((ring.eraseIdx i).rotate 1) :=
        hp2'.mem_iff.mpr (List.mem_cons_self ..)
      refine ⟨?_, hmem_ac⟩
      have her := (hp2'.erase (a, c))
      simp only [List.erase_cons_head] at her
      exact hp1.trans (List.Perm.cons (a, b) (List.Perm.cons (b, c) her.symm))
    have hrc_cnt : ∀ x y : ℕ,
        ((ringDirectedEdges ring).count (x, y) : ℤ) +
          (if (x, y) = (a, c) then 1 else 0) =
        ((ringDirectedEdges (ring.eraseIdx i)).count (x, y) : ℤ) +
          (if (x, y) = (a, b) then 1 else 0) + (if (x, y) = (b, c) then 1 else 0) := by
      intro x y
      rw [hring_perm.1.count_eq]
      simp only [List.count_cons, List.count_erase]
      have hm := List.count_pos_iff.mpr hring_perm.2
      have h1s : ((x, y) = (a, b)) ↔ ((a, b) = (x, y)) := eq_comm
      have h2s : ((x, y) = (b, c)) ↔ ((b, c) = (x, y)) := eq_comm
      have h3s : ((x, y) = (a, c)) ↔ ((a, c) = (x, y)) := eq_comm
      by_cases h1 : (a, b) = (x, y) <;> by_cases h2 : (b, c) = (x, y) <;>
        by_cases h3 : (a, c) = (x, y)
      all_goals
        simp only [h1, h2, h3, h1s, h2s, h3s, beq_iff_eq, ↓reduceIte]
        try rw [h3] at hm
        omega
    have hbase := hrest.2 u v
    rw [htri_cnt u v, htri_cnt v u]
    have h1 := hrc_cnt u v
    have h2 := hrc_cnt v u
    have hswap1 : ((a, c) = (u, v)) ↔ ((c, a) = (v, u)) := by
      constructor <;> (rintro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
    have hswap2 : ((a, c) = (v, u)) ↔ ((c, a) = (u, v)) := by
      constructor <;> (rintro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
    have h1s : ((u, v) = (a, b)) ↔ ((a, b) = (u, v)) := eq_comm
    have h2s : ((u, v) = (b, c)) ↔ ((b, c) = (u, v)) := eq_comm
    have h3s : ((u, v) = (a, c)) ↔ ((c, a) = (v, u)) := by rw [eq_comm]; exact hswap1
    have h4s : ((v, u) = (a, b)) ↔ ((a, b) = (v, u)) := eq_comm
    have h5s : ((v, u) = (b, c)) ↔ ((b, c) = (v, u)) := eq_comm
    have h6s : ((v, u) = (a, c)) ↔ ((c, a) = (u, v)) := by rw [eq_comm]; exact hswap2
    simp only [h1s, h2s, h3s, h4s, h5s, h6s] at h1 h2
    simp only [List.count_cons, List.count_nil, beq_iff_eq]
    split_ifs at h1 h2 ⊢ <;> omega

/-- Edge correspondence between `P : List Point2D` (`4 ≤ P.length`) and `P' := P.eraseIdx i`:
index `kn := if i = 0 then P.length - 2 else i - 1` carries the bridged edge `(P[ip], P[inx])`,
and every other edge of `P'` corresponds bijectively to an edge `j ∉ {ip, i}` of `P`. -/
private theorem starRing_eraseIdx_edges {P : List Point2D} (h4 : 4 ≤ P.length)
    {i : ℕ} (hi : i < P.length) :
    let n := P.length
    let ip := (i + n - 1) % n
    let inx := (i + 1) % n
    let P' := P.eraseIdx i
    let kn := if i = 0 then n - 2 else i - 1
    ∃ hlen' : P'.length = n - 1,
    ∃ hkn : kn < P'.length,
      (P'[kn]'hkn, P'[(kn + 1) % P'.length]'(Nat.mod_lt _ (by omega))) =
        (P[ip]'(Nat.mod_lt _ (by omega)), P[inx]'(Nat.mod_lt _ (by omega))) ∧
      (∀ k (hk : k < P'.length), k ≠ kn →
        ∃ j : Fin P.length, j.1 ≠ ip ∧ j.1 ≠ i ∧
          (P'[k]'hk, P'[(k + 1) % P'.length]'(Nat.mod_lt _ (by omega))) =
          (P[j.1], P[(j.1 + 1) % P.length]'(Nat.mod_lt _ (by omega)))) ∧
      (∀ j : Fin P.length, j.1 ≠ ip → j.1 ≠ i →
        ∃ k : Fin P'.length,
          (P'[k.1], P'[(k.1 + 1) % P'.length]'(Nat.mod_lt _ (by omega))) =
          (P[j.1], P[(j.1 + 1) % P.length]'(Nat.mod_lt _ (by omega)))) := by
  dsimp only
  have hlen' : (P.eraseIdx i).length = P.length - 1 := List.length_eraseIdx_of_lt hi
  have hkn : (if i = 0 then P.length - 2 else i - 1) < (P.eraseIdx i).length := by
    rw [hlen']; split_ifs <;> omega
  have hget' : ∀ m (hm : m < (P.eraseIdx i).length), (P.eraseIdx i)[m]'hm =
      if m < i then P[m]'(by omega) else P[m + 1]'(by omega) := by
    intro m hm; by_cases hmi : m < i <;> simp [List.getElem_eraseIdx, hmi]
  have hget_eq : ∀ m (hm : m < (P.eraseIdx i).length) j (hj : j < P.length),
      (if m < i then m else m + 1) = j → (P.eraseIdx i)[m]'hm = P[j]'hj := by
    intro m hm j hj heq
    rw [List.getElem_eraseIdx]
    by_cases hmi : m < i
    · simp only [hmi, ↓reduceDIte]; rw [ite_eq_left hmi] at heq; congr 1
    · simp only [hmi, ↓reduceDIte]; rw [ite_eq_right hmi] at heq; congr 1
  refine ⟨hlen', hkn, ?_, ?_, ?_⟩
  · rw [Prod.mk.injEq]
    by_cases hi0 : i = 0
    · have hkn_v : (if i = 0 then P.length - 2 else i - 1) = P.length - 2 := ite_eq_left hi0
      have hmod_v : ((if i = 0 then P.length - 2 else i - 1) + 1) % (P.eraseIdx i).length = 0 := by
        rw [hkn_v, hlen', show P.length - 2 + 1 = P.length - 1 by omega, Nat.mod_self]
      have hip_v : (i + P.length - 1) % P.length = P.length - 1 := by
        rw [hi0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
      have hinx_v : (i + 1) % P.length = 1 := by rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
      exact ⟨hget_eq _ hkn _ _ (by rw [hkn_v, hip_v]; split_ifs <;> omega),
        hget_eq _ (Nat.mod_lt _ (by omega)) _ _ (by rw [hmod_v, hinx_v]; split_ifs <;> omega)⟩
    · have hkn_v : (if i = 0 then P.length - 2 else i - 1) = i - 1 := ite_eq_right hi0
      have hip_v : (i + P.length - 1) % P.length = i - 1 := by
        rw [show i + P.length - 1 = i - 1 + P.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      by_cases hil : i < P.length - 1
      · have hmod_v : ((if i = 0 then P.length - 2 else i - 1) + 1) % (P.eraseIdx i).length =
        i := by
          rw [hkn_v, hlen', show i - 1 + 1 = i by omega]; exact Nat.mod_eq_of_lt hil
        have hinx_v : (i + 1) % P.length = i + 1 := Nat.mod_eq_of_lt (by omega)
        exact ⟨hget_eq _ hkn _ _ (by rw [hkn_v, hip_v]; split_ifs <;> omega),
          hget_eq _ (Nat.mod_lt _ (by omega)) _ _ (by rw [hmod_v, hinx_v]; split_ifs <;> omega)⟩
      · have hmod_v : ((if i = 0 then P.length - 2 else i - 1) + 1) % (P.eraseIdx i).length =
        0 := by
          rw [hkn_v, hlen', show i - 1 + 1 = P.length - 1 by omega, Nat.mod_self]
        have hinx_v : (i + 1) % P.length = 0 := by
          rw [show i + 1 = P.length by omega, Nat.mod_self]
        exact ⟨hget_eq _ hkn _ _ (by rw [hkn_v, hip_v]; split_ifs <;> omega),
          hget_eq _ (Nat.mod_lt _ (by omega)) _ _ (by rw [hmod_v, hinx_v]; split_ifs <;> omega)⟩
  · intro k hk hne
    have hk_n : k < P.length - 1 := by omega
    by_cases hki : k < i
    · have hne_im1 : k + 1 ≠ i := by intro h; apply hne; split_ifs <;> omega
      have hmod_v : (k + 1) % (P.eraseIdx i).length = k + 1 := by
        rw [hlen']; exact Nat.mod_eq_of_lt (by omega)
      have hip_ne : k ≠ (i + P.length - 1) % P.length := by
        intro h; apply hne
        by_cases hi0 : i = 0
        · omega
        · rw [ite_eq_right hi0]; rw [show i + P.length - 1 = i - 1 + P.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h; exact h
      refine ⟨⟨k, by omega⟩, hip_ne, show k ≠ i by omega, ?_⟩
      dsimp only; rw [Prod.mk.injEq]
      exact ⟨hget_eq k hk k (by omega) (by rw [ite_eq_left hki]),
        hget_eq _ (Nat.mod_lt _ (by omega)) _ _ (by
          rw [hmod_v, Nat.mod_eq_of_lt (by omega)]; split_ifs <;> omega)⟩
    · by_cases hkl : k + 1 < P.length - 1
      · have hmod_v : (k + 1) % (P.eraseIdx i).length = k + 1 := by
          rw [hlen']; exact Nat.mod_eq_of_lt hkl
        have hip_ne : k + 1 ≠ (i + P.length - 1) % P.length := by
          by_cases hi0 : i = 0
          · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [show i + P.length - 1 = i - 1 + P.length by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]; omega
        refine ⟨⟨k + 1, by omega⟩, hip_ne, show k + 1 ≠ i by omega, ?_⟩
        dsimp only; rw [Prod.mk.injEq]
        exact ⟨hget_eq k hk (k + 1) (by omega) (by rw [ite_eq_right hki]),
          hget_eq _ (Nat.mod_lt _ (by omega)) _ _ (by
            rw [hmod_v, Nat.mod_eq_of_lt (by omega)]; split_ifs <;> omega)⟩
      · have hk_eq : k = P.length - 2 := by omega
        have hi_pos : i ≠ 0 := by intro hi0; apply hne; rw [ite_eq_left hi0]; exact hk_eq
        have hmod_v : (k + 1) % (P.eraseIdx i).length = 0 := by
          rw [hlen', show k + 1 = P.length - 1 by omega, Nat.mod_self]
        have hip_ne : k + 1 ≠ (i + P.length - 1) % P.length := by
          rw [show i + P.length - 1 = i - 1 + P.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]; omega
        refine ⟨⟨k + 1, by omega⟩, hip_ne, show k + 1 ≠ i by omega, ?_⟩
        dsimp only; rw [Prod.mk.injEq]
        exact ⟨hget_eq k hk (k + 1) (by omega) (by rw [ite_eq_right hki]),
          hget_eq _ (Nat.mod_lt _ (by omega)) _ _ (by
            rw [hmod_v, show k + 1 + 1 = P.length by omega, Nat.mod_self]; split_ifs <;> omega)⟩
  · intro j hjip hji
    let k := if j.1 < i then j.1 else j.1 - 1
    have hk_lt : k < (P.eraseIdx i).length := by simp only [k, hlen']; split_ifs <;> omega
    refine ⟨⟨k, hk_lt⟩, ?_⟩
    rw [hget' k hk_lt, hget' ((k + 1) % (P.eraseIdx i).length) (Nat.mod_lt _ (by omega)),
      Prod.mk.injEq]
    by_cases hji_lt : j.1 < i
    · have hk_v : k = j.1 := ite_eq_left hji_lt
      have hne_im1 : j.1 + 1 ≠ i := by
        intro h; apply hjip
        rw [show i + P.length - 1 = j.1 + P.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have hmod_v : (k + 1) % (P.eraseIdx i).length = j.1 + 1 := by
        rw [hk_v, hlen']; exact Nat.mod_eq_of_lt (by omega)
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      exact ⟨by congr 1, by congr 1; rw [hmod_v, Nat.mod_eq_of_lt (by omega)]⟩
    · have hk_v : k = j.1 - 1 := ite_eq_right hji_lt
      rw [ite_eq_right (by omega)]
      by_cases hjl : j.1 + 1 < P.length
      · have hmod_v : (k + 1) % (P.eraseIdx i).length = j.1 := by
          rw [hk_v, hlen', show j.1 - 1 + 1 = j.1 by omega]; exact Nat.mod_eq_of_lt (by omega)
        rw [ite_eq_right (by omega)]
        exact ⟨by congr 1; rw [hk_v]; omega, by congr 1; rw [hmod_v, Nat.mod_eq_of_lt hjl]⟩
      · have hjeq : j.1 = P.length - 1 := by omega
        have hi_pos : i ≠ 0 := by
          intro hi0; apply hjip; rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]; exact hjeq
        have hmod_v : (k + 1) % (P.eraseIdx i).length = 0 := by
          rw [hk_v, hlen', show j.1 - 1 + 1 = P.length - 1 by omega, Nat.mod_self]
        rw [ite_eq_left (by omega)]
        exact ⟨by congr 1; rw [hk_v]; omega,
          by congr 1; rw [hmod_v, show j.1 + 1 = P.length by omega, Nat.mod_self]⟩

private theorem starEar_none_spec (verts : Array Point2D) (w : Point2D) (r : List ℕ)
    (h4 : 4 ≤ r.length) (hr_nd : r.Nodup) (hsr : StarRing w (r.map (fun idx ↦ verts[idx]!)))
    (hno_ear : ∀ idx < r.length,
      ¬ ((0 : ℝ) < cross2D w verts[r[(idx + r.length - 1) % r.length]!]!
            verts[r[(idx + 1) % r.length]!]! ∧
         (0 : ℝ) < cross2D verts[r[(idx + r.length - 1) % r.length]!]!
            verts[r[idx]!]! verts[r[(idx + 1) % r.length]!]!)) :
    let tris :=
      if (0 : ℝ) < cross2D verts[r[0]!]! verts[r[1]!]! verts[r[2]!]! ∧
         (0 : ℝ) < cross2D verts[r[2]!]! verts[r[3]!]! verts[r[0]!]! then
        [(r[0]!, r[1]!, r[2]!), (r[2]!, r[3]!, r[0]!)]
      else
        [(r[1]!, r[2]!, r[3]!), (r[3]!, r[0]!, r[1]!)]
    tris.length = r.length - 2 ∧
    (∀ t ∈ tris, 0 < cross2D verts[t.1]! verts[t.2.1]! verts[t.2.2]!) ∧
    (∀ a b (ha : a < tris.length) (hb : b < tris.length), a ≠ b →
      OpenTri verts[tris[a].1]! verts[tris[a].2.1]! verts[tris[a].2.2]! ∩
      OpenTri verts[tris[b].1]! verts[tris[b].2.1]! verts[tris[b].2.2]! = ∅) ∧
    (∀ q : Point2D,
      (∃ t ∈ tris, q ∈ ClosedTri verts[t.1]! verts[t.2.1]! verts[t.2.2]!) ↔
      q ∈ StarUnion w (r.map (fun idx ↦ verts[idx]!))) ∧
    ConformsToRing r tris := by
  dsimp only
  set P := r.map (fun idx ↦ verts[idx]!)
  have hP_len : P.length = r.length := List.length_map _
  have hgetP : ∀ k (hk : k < r.length), P[k]'(by omega) = verts[r[k]!]! := fun k hk ↦ by
    simp [P, getElem!_pos r k hk]
  rcases starRing_exists_step hsr (by omega) with ⟨i, hsp_i, hear_i⟩ |
      ⟨hn4, j, t, ht0, ht1, hwx, hwy⟩
  · exfalso
    have hi' : i.1 < r.length := by omega
    have h1 : P[(i.1 + P.length - 1) % P.length]'(Nat.mod_lt _ (by omega)) =
        verts[r[(i.1 + r.length - 1) % r.length]!]! := by
      rw [← hgetP _ (Nat.mod_lt _ (by omega))]; congr 1; simp only [hP_len]
    have h2 : P[(i.1 + 1) % P.length]'(Nat.mod_lt _ (by omega)) =
        verts[r[(i.1 + 1) % r.length]!]! := by
      rw [← hgetP _ (Nat.mod_lt _ (by omega))]; congr 1; simp only [hP_len]
    have h3 : P[i.1] = verts[r[i.1]!]! := hgetP i.1 hi'
    rw [h1, h2] at hsp_i
    rw [h1, h3, h2] at hear_i
    exact hno_ear i.1 hi' ⟨hsp_i, hear_i⟩
  · have hr4 : r.length = 4 := by omega
    have hc01 : (0 : ℝ) < cross2D w verts[r[0]!]! verts[r[1]!]! := by
      simpa [hgetP 0 (by omega), hgetP 1 (by omega), hP_len, hr4] using hsr.2.1 0 (by omega)
    have hc12 : (0 : ℝ) < cross2D w verts[r[1]!]! verts[r[2]!]! := by
      simpa [hgetP 1 (by omega), hgetP 2 (by omega), hP_len, hr4] using hsr.2.1 1 (by omega)
    have hc23 : (0 : ℝ) < cross2D w verts[r[2]!]! verts[r[3]!]! := by
      simpa [hgetP 2 (by omega), hgetP 3 (by omega), hP_len, hr4] using hsr.2.1 2 (by omega)
    have hc30 : (0 : ℝ) < cross2D w verts[r[3]!]! verts[r[0]!]! := by
      simpa [hgetP 3 (by omega), hgetP 0 (by omega), hP_len, hr4] using hsr.2.1 3 (by omega)
    have hanti_case : ∀ (a b c d : ℕ),
        OpenTri verts[r[a]!]! verts[r[b]!]! verts[r[c]!]! ∩
          OpenTri verts[r[c]!]! verts[r[d]!]! verts[r[a]!]! = ∅ := by
      intro a b c d
      ext q; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false,
        openTri_eq, Set.mem_ofPred_eq]
      rintro ⟨⟨_, _, hca⟩, ⟨_, _, hac⟩⟩
      have := cross2D_swap12 verts[r[c]!]! verts[r[a]!]! q
      linarith
    have hconf4 : ∀ (rot4 : Bool),
        ConformsToRing r (if rot4 then [(r[0]!, r[1]!, r[2]!), (r[2]!, r[3]!, r[0]!)]
          else [(r[1]!, r[2]!, r[3]!), (r[3]!, r[0]!, r[1]!)]) := by
      intro rot4
      have hmem4 : ∀ k (hk : k < 4), r[k]! ∈ r := fun k hk ↦ by
        rw [getElem!_pos r k (by omega)]; exact List.getElem_mem ..
      have hne4 : ∀ x y (hx : x < 4) (hy : y < 4), x ≠ y → r[x]! ≠ r[y]! := by
        intro x y hx hy hne heq
        rw [getElem!_pos r x (by omega), getElem!_pos r y (by omega)] at heq
        exact hne ((List.Nodup.getElem_inj_iff hr_nd).mp heq)
      have hre : ringDirectedEdges r =
          [(r[0]!, r[1]!), (r[1]!, r[2]!), (r[2]!, r[3]!), (r[3]!, r[0]!)] := by
        simp [ringDirectedEdges, hr4, List.range_succ]
      cases rot4
      · constructor
        · intro tri htri
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
            or_false] at htri
          rcases htri with rfl | rfl
          · exact ⟨hmem4 1 (by omega), hmem4 2 (by omega), hmem4 3 (by omega),
              hne4 1 2 (by omega) (by omega) (by omega),
              hne4 2 3 (by omega) (by omega) (by omega),
              hne4 3 1 (by omega) (by omega) (by omega)⟩
          · exact ⟨hmem4 3 (by omega), hmem4 0 (by omega), hmem4 1 (by omega),
              hne4 3 0 (by omega) (by omega) (by omega),
              hne4 0 1 (by omega) (by omega) (by omega),
              hne4 1 3 (by omega) (by omega) (by omega)⟩
        · intro u v
          simp only [Bool.false_eq_true, ↓reduceIte, trisDirectedEdges, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, hre,
            List.count_cons, List.count_nil]
          have he13 : ((r[3]!, r[1]!) == (u, v)) = ((r[1]!, r[3]!) == (v, u)) := by
            apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; constructor <;>
              (rintro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
          have he31 : ((r[1]!, r[3]!) == (u, v)) = ((r[3]!, r[1]!) == (v, u)) := by
            apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; constructor <;>
              (rintro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
          rw [he13, he31]; omega
      · constructor
        · intro tri htri
          simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at htri
          rcases htri with rfl | rfl
          · exact ⟨hmem4 0 (by omega), hmem4 1 (by omega), hmem4 2 (by omega),
              hne4 0 1 (by omega) (by omega) (by omega),
              hne4 1 2 (by omega) (by omega) (by omega),
              hne4 2 0 (by omega) (by omega) (by omega)⟩
          · exact ⟨hmem4 2 (by omega), hmem4 3 (by omega), hmem4 0 (by omega),
              hne4 2 3 (by omega) (by omega) (by omega),
              hne4 3 0 (by omega) (by omega) (by omega),
              hne4 0 2 (by omega) (by omega) (by omega)⟩
        · intro u v
          simp only [↓reduceIte, trisDirectedEdges, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.cons_append, List.nil_append, hre,
            List.count_cons, List.count_nil]
          have he02 : ((r[2]!, r[0]!) == (u, v)) = ((r[0]!, r[2]!) == (v, u)) := by
            apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; constructor <;>
              (rintro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
          have he20 : ((r[0]!, r[2]!) == (u, v)) = ((r[2]!, r[0]!) == (v, u)) := by
            apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; constructor <;>
              (rintro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
          rw [he02, he20]; omega
    by_cases h02 :
        (0 : ℝ) < cross2D verts[r[0]!]! verts[r[1]!]! verts[r[2]!]! ∧
        (0 : ℝ) < cross2D verts[r[2]!]! verts[r[3]!]! verts[r[0]!]!
    · rw [ite_eq_left h02]
      have hw02_eq : cross2D w verts[r[0]!]! verts[r[2]!]! = 0 := by
        rcases lt_trichotomy (cross2D w verts[r[0]!]! verts[r[2]!]!) 0 with hlt | heq | hgt
        · exfalso
          have h3e := hno_ear 3 (by omega)
          have hpos20 : (0 : ℝ) < cross2D w verts[r[2]!]! verts[r[0]!]! := by
            rw [cross2D_swap23]; linarith
          simp only [hr4] at h3e
          exact h3e ⟨hpos20, h02.2⟩
        · exact heq
        · exfalso
          have h1e := hno_ear 1 (by omega)
          simp only [hr4] at h1e
          exact h1e ⟨hgt, h02.1⟩
      have hsum02 : cross2D verts[r[0]!]! verts[r[1]!]! verts[r[2]!]! =
          cross2D w verts[r[0]!]! verts[r[1]!]! + cross2D w verts[r[1]!]! verts[r[2]!]! := by
        have := cross2D_sum_eq verts[r[0]!]! verts[r[1]!]! verts[r[2]!]! w
        have h1 : cross2D verts[r[1]!]! verts[r[2]!]! w =
          cross2D w verts[r[1]!]! verts[r[2]!]! := (cross2D_cyc ..).symm
        have h2 : cross2D verts[r[2]!]! verts[r[0]!]! w =
          cross2D w verts[r[2]!]! verts[r[0]!]! := (cross2D_cyc ..).symm
        have h3 : cross2D verts[r[0]!]! verts[r[1]!]! w =
          cross2D w verts[r[0]!]! verts[r[1]!]! := (cross2D_cyc ..).symm
        have h4 : cross2D w verts[r[2]!]! verts[r[0]!]! =
            -cross2D w verts[r[0]!]! verts[r[2]!]! := cross2D_swap23 ..
        linarith
      let t0 := cross2D w verts[r[0]!]! verts[r[1]!]! /
        cross2D verts[r[0]!]! verts[r[1]!]! verts[r[2]!]!
      have ht0_pos : (0 : ℝ) < t0 := div_pos hc01 h02.1
      have ht0_lt1 : t0 < (1 : ℝ) := by rw [div_lt_one h02.1]; linarith
      have hw02_coords :
          w.1 = ((1 : ℝ) - t0) * verts[r[0]!]!.1 + t0 * verts[r[2]!]!.1 ∧
          w.2 = ((1 : ℝ) - t0) * verts[r[0]!]!.2 + t0 * verts[r[2]!]!.2 := by
        obtain ⟨hx, hy⟩ := barycentric_coords_eq verts[r[0]!]! verts[r[1]!]! verts[r[2]!]! w
        have h1 : cross2D verts[r[1]!]! verts[r[2]!]! w =
          cross2D w verts[r[1]!]! verts[r[2]!]! := (cross2D_cyc ..).symm
        have h2 : cross2D verts[r[2]!]! verts[r[0]!]! w = 0 := by
          rw [← cross2D_cyc, cross2D_swap23, hw02_eq, neg_zero]
        have h3 : cross2D verts[r[0]!]! verts[r[1]!]! w =
          cross2D w verts[r[0]!]! verts[r[1]!]! := (cross2D_cyc ..).symm
        rw [h1, h2, h3, zero_mul, add_zero] at hx hy
        have h1mt : (1 : ℝ) - t0 = cross2D w verts[r[1]!]! verts[r[2]!]! /
            cross2D verts[r[0]!]! verts[r[1]!]! verts[r[2]!]! := by
          have hd : cross2D verts[r[0]!]! verts[r[1]!]! verts[r[2]!]! ≠ 0 := ne_of_gt h02.1
          simp only [t0]; rw [one_sub_div hd, div_left_inj₀ hd]; linarith
        constructor
        · rw [h1mt]; simp only [t0]
          have hd : cross2D verts[r[0]!]! verts[r[1]!]! verts[r[2]!]! ≠ 0 := ne_of_gt h02.1
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]; linarith
        · rw [h1mt]; simp only [t0]
          have hd : cross2D verts[r[0]!]! verts[r[1]!]! verts[r[2]!]! ≠ 0 := ne_of_gt h02.1
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]; linarith
      have hu1 :=
        (closedTri_antipodal_eq ht0_pos ht0_lt1 hw02_coords.1 hw02_coords.2 hc01 hc12).2
      have hu2 := (closedTri_antipodal_eq (show (0 : ℝ) < (1 : ℝ) - t0 by linarith)
        (show (1 : ℝ) - t0 < (1 : ℝ) by linarith) (by linarith [hw02_coords.1])
        (by linarith [hw02_coords.2]) hc23 hc30).2
      refine ⟨by simp [hr4], ?_, ?_, ?_, by simpa using hconf4 true⟩
      · intro tri htri; simp only [List.mem_cons, List.not_mem_nil, or_false] at htri
        rcases htri with rfl | rfl <;> [exact h02.1; exact h02.2]
      · intro a b ha hb hne
        simp only [List.length_cons, List.length_nil] at ha hb
        have hdj := hanti_case 0 1 2 3
        rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
          rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
        · exact (hne rfl).elim
        · exact hdj
        · rw [Set.inter_comm]; exact hdj
        · exact (hne rfl).elim
      · intro q
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, StarUnion, Set.mem_ofPred_eq]
        have hun : (q ∈ ClosedTri verts[r[0]!]! verts[r[1]!]! verts[r[2]!]! ∨
            q ∈ ClosedTri verts[r[2]!]! verts[r[3]!]! verts[r[0]!]!) ↔
            (q ∈ ClosedTri w verts[r[0]!]! verts[r[1]!]! ∨
             q ∈ ClosedTri w verts[r[1]!]! verts[r[2]!]! ∨
             q ∈ ClosedTri w verts[r[2]!]! verts[r[3]!]! ∨
             q ∈ ClosedTri w verts[r[3]!]! verts[r[0]!]!) := by
          rw [hu1, hu2]; simp only [Set.mem_union]; tauto
        rw [hun]
        constructor
        · rintro (h | h | h | h)
          · exact ⟨⟨0, by omega⟩, by simpa [hgetP 0 (by omega), hgetP 1 (by omega), hP_len,
            hr4] using h⟩
          · exact ⟨⟨1, by omega⟩, by simpa [hgetP 1 (by omega), hgetP 2 (by omega), hP_len,
            hr4] using h⟩
          · exact ⟨⟨2, by omega⟩, by simpa [hgetP 2 (by omega), hgetP 3 (by omega), hP_len,
            hr4] using h⟩
          · exact ⟨⟨3, by omega⟩, by simpa [hgetP 3 (by omega), hgetP 0 (by omega), hP_len,
            hr4] using h⟩
        · rintro ⟨⟨k, hk⟩, hq⟩
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
          · exact Or.inl (by simpa [hgetP 0 (by omega), hgetP 1 (by omega), hP_len, hr4] using hq)
          · exact Or.inr (Or.inl (by simpa [hgetP 1 (by omega), hgetP 2 (by omega), hP_len,
            hr4] using hq))
          · exact Or.inr (Or.inr (Or.inl (by simpa [hgetP 2 (by omega), hgetP 3 (by omega),
            hP_len, hr4] using hq)))
          · exact Or.inr (Or.inr (Or.inr (by simpa [hgetP 3 (by omega), hgetP 0 (by omega),
            hP_len, hr4] using hq)))
    · rw [ite_eq_right h02]
      have hj1 : j.1 = 1 := by
        by_contra hjne
        have hj0 : j.1 = 0 := by omega
        have hPj0 : P[j.1] = verts[r[0]!]! := by rw [← hgetP 0 (by omega)]; congr 1
        have hPj2 : P[j.1 + 2]'(by omega) = verts[r[2]!]! := by
          rw [← hgetP 2 (by omega)]; congr 1; omega
        rw [hPj0, hPj2] at hwx hwy
        have h1 := (closedTri_antipodal_eq ht0 ht1 hwx hwy hc01 hc12).1
        have h2 := (closedTri_antipodal_eq (show 0 < 1 - t by linarith)
          (show 1 - t < 1 by linarith) (by linarith) (by linarith) hc23 hc30).1
        exact h02 ⟨h1, h2⟩
      have hPj1 : P[j.1] = verts[r[1]!]! := by rw [← hgetP 1 (by omega)]; congr 1
      have hPj3 : P[j.1 + 2]'(by omega) = verts[r[3]!]! := by
        rw [← hgetP 3 (by omega)]; congr 1; omega
      rw [hPj1, hPj3] at hwx hwy
      have ha1 := closedTri_antipodal_eq ht0 ht1 hwx hwy hc12 hc23
      have ha2 := closedTri_antipodal_eq (show 0 < 1 - t by linarith)
        (show 1 - t < 1 by linarith) (by linarith) (by linarith) hc30 hc01
      refine ⟨by simp [hr4], ?_, ?_, ?_, by simpa using hconf4 false⟩
      · intro tri htri; simp only [List.mem_cons, List.not_mem_nil, or_false] at htri
        rcases htri with rfl | rfl <;> [exact ha1.1; exact ha2.1]
      · intro a b ha hb hne
        simp only [List.length_cons, List.length_nil] at ha hb
        have hdj := hanti_case 1 2 3 0
        rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
          rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
        · exact (hne rfl).elim
        · exact hdj
        · rw [Set.inter_comm]; exact hdj
        · exact (hne rfl).elim
      · intro q
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, StarUnion, Set.mem_ofPred_eq]
        have hun : (q ∈ ClosedTri verts[r[1]!]! verts[r[2]!]! verts[r[3]!]! ∨
            q ∈ ClosedTri verts[r[3]!]! verts[r[0]!]! verts[r[1]!]!) ↔
            (q ∈ ClosedTri w verts[r[1]!]! verts[r[2]!]! ∨
             q ∈ ClosedTri w verts[r[2]!]! verts[r[3]!]! ∨
             q ∈ ClosedTri w verts[r[3]!]! verts[r[0]!]! ∨
             q ∈ ClosedTri w verts[r[0]!]! verts[r[1]!]!) := by
          rw [ha1.2, ha2.2]; simp only [Set.mem_union]; tauto
        rw [hun]
        constructor
        · rintro (h | h | h | h)
          · exact ⟨⟨1, by omega⟩, by simpa [hgetP 1 (by omega), hgetP 2 (by omega), hP_len,
            hr4] using h⟩
          · exact ⟨⟨2, by omega⟩, by simpa [hgetP 2 (by omega), hgetP 3 (by omega), hP_len,
            hr4] using h⟩
          · exact ⟨⟨3, by omega⟩, by simpa [hgetP 3 (by omega), hgetP 0 (by omega), hP_len,
            hr4] using h⟩
          · exact ⟨⟨0, by omega⟩, by simpa [hgetP 0 (by omega), hgetP 1 (by omega), hP_len,
            hr4] using h⟩
        · rintro ⟨⟨k, hk⟩, hq⟩
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inr (by simpa [hgetP 0 (by omega), hgetP 1 (by omega),
            hP_len, hr4] using hq)))
          · exact Or.inl (by simpa [hgetP 1 (by omega), hgetP 2 (by omega), hP_len, hr4] using hq)
          · exact Or.inr (Or.inl (by simpa [hgetP 2 (by omega), hgetP 3 (by omega), hP_len,
            hr4] using hq))
          · exact Or.inr (Or.inr (Or.inl (by simpa [hgetP 3 (by omega), hgetP 0 (by omega),
            hP_len, hr4] using hq)))

/-- **Main Specification of `triangulateStarM`**:
Given a vertex table `verts`, an interior point `w`, and a cyclic vertex-index list `ring`
(`ring.length ≥ 3`, `ring.Nodup`, all indices `< verts.size`) whose points satisfy `StarRing w`,
`triangulateStarM verts w ring` runs in `≤ ring.length ^ 2 + ring.length` ticks and returns
`ring.length - 2` strictly CCW triangles with pairwise disjoint open interiors, whose closed union
equals `StarUnion w (ring.map (fun idx ↦ verts[idx]!))`, and satisfying `ConformsToRing ring`. -/
theorem triangulateStarM_spec (verts : Array Point2D) (w : Point2D) (ring : List ℕ)
    (hnd : ring.Nodup) (hbnd : ∀ idx ∈ ring, idx < verts.size)
    (hs : StarRing w (ring.map (fun idx ↦ verts[idx]!))) :
    let tris := (triangulateStarM verts w ring).ret
    (triangulateStarM verts w ring).time ≤ ring.length * ring.length + ring.length ∧
    tris.length = ring.length - 2 ∧
    (∀ t ∈ tris, 0 < cross2D verts[t.1]! verts[t.2.1]! verts[t.2.2]!) ∧
    (∀ a b (ha : a < tris.length) (hb : b < tris.length), a ≠ b →
      OpenTri verts[tris[a].1]! verts[tris[a].2.1]! verts[tris[a].2.2]! ∩
      OpenTri verts[tris[b].1]! verts[tris[b].2.1]! verts[tris[b].2.2]! = ∅) ∧
    (∀ q : Point2D,
      (∃ t ∈ tris, q ∈ ClosedTri verts[t.1]! verts[t.2.1]! verts[t.2.2]!) ↔
      q ∈ StarUnion w (ring.map (fun idx ↦ verts[idx]!))) ∧
    ConformsToRing ring tris := by
  have haux : ∀ (fuel : ℕ) (r : List ℕ), r.length ≤ fuel → r.Nodup →
      (∀ idx ∈ r, idx < verts.size) → StarRing w (r.map (fun idx ↦ verts[idx]!)) →
      let tris := (triangulateStarAuxM verts w fuel r).ret
      (triangulateStarAuxM verts w fuel r).time ≤ r.length * r.length + r.length ∧
      tris.length = r.length - 2 ∧
      (∀ t ∈ tris, 0 < cross2D verts[t.1]! verts[t.2.1]! verts[t.2.2]!) ∧
      (∀ a b (ha : a < tris.length) (hb : b < tris.length), a ≠ b →
        OpenTri verts[tris[a].1]! verts[tris[a].2.1]! verts[tris[a].2.2]! ∩
        OpenTri verts[tris[b].1]! verts[tris[b].2.1]! verts[tris[b].2.2]! = ∅) ∧
      (∀ q : Point2D,
        (∃ t ∈ tris, q ∈ ClosedTri verts[t.1]! verts[t.2.1]! verts[t.2.2]!) ↔
        q ∈ StarUnion w (r.map (fun idx ↦ verts[idx]!))) ∧
      ConformsToRing r tris := by
    intro fuel
    induction fuel with
    | zero => intro r hf _ _ hsr; have := hsr.1; simp at this; omega
    | succ f ih =>
      intro r hf hr_nd hr_bnd hsr
      set P := r.map (fun idx ↦ verts[idx]!)
      have hP_len : P.length = r.length := List.length_map _
      have h3 : 3 ≤ r.length := by have := hsr.1; omega
      simp only [triangulateStarAuxM, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      by_cases hle3 : r.length ≤ 3
      · have hr3 : r.length = 3 := by omega
        simp only [hle3, ↓reduceIte]
        simp only [hr3, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure, add_zero]
        have hP0 : P[0]'(by omega) = verts[r[0]!]! := by
          simp [P, getElem!_pos r 0 (by omega)]
        have hP1 : P[1]'(by omega) = verts[r[1]!]! := by
          simp [P, getElem!_pos r 1 (by omega)]
        have hP2 : P[2]'(by omega) = verts[r[2]!]! := by
          simp [P, getElem!_pos r 2 (by omega)]
        have hc01 : (0 : ℝ) < cross2D w verts[r[0]!]! verts[r[1]!]! := by
          simpa [hP0, hP1, hP_len, hr3] using hsr.2.1 0 (by omega)
        have hc12 : (0 : ℝ) < cross2D w verts[r[1]!]! verts[r[2]!]! := by
          simpa [hP1, hP2, hP_len, hr3] using hsr.2.1 1 (by omega)
        have hc20 : (0 : ℝ) < cross2D w verts[r[2]!]! verts[r[0]!]! := by
          simpa [hP2, hP0, hP_len, hr3] using hsr.2.1 2 (by omega)
        obtain ⟨hccw3, hunion3⟩ := closedTri_star3_eq hc01 hc12 hc20
        refine ⟨by omega, by simp [hr3],
          fun t ht ↦ by simp only [List.mem_singleton] at ht; subst ht; exact hccw3,
          fun a b ha hb hne ↦ by simp at ha hb; omega, fun q ↦ ?_, ?_⟩
        · simp only [List.mem_singleton, exists_eq_left, StarUnion, Set.mem_ofPred_eq]
          rw [hunion3]
          simp only [Set.mem_union]
          constructor
          · rintro ((h | h) | h)
            · exact ⟨⟨0, by omega⟩, by simpa [hP0, hP1, hP_len, hr3] using h⟩
            · exact ⟨⟨1, by omega⟩, by simpa [hP1, hP2, hP_len, hr3] using h⟩
            · exact ⟨⟨2, by omega⟩, by simpa [hP2, hP0, hP_len, hr3] using h⟩
          · rintro ⟨⟨k, hk⟩, hq⟩
            rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
            · exact Or.inl (Or.inl (by simpa [hP0, hP1, hP_len, hr3] using hq))
            · exact Or.inl (Or.inr (by simpa [hP1, hP2, hP_len, hr3] using hq))
            · exact Or.inr (by simpa [hP2, hP0, hP_len, hr3] using hq)
        · constructor
          · intro t ht; simp only [List.mem_singleton] at ht; subst ht
            rw [getElem!_pos r 0 (by omega), getElem!_pos r 1 (by omega),
              getElem!_pos r 2 (by omega)]
            exact ⟨List.getElem_mem .., List.getElem_mem .., List.getElem_mem ..,
              fun h ↦ by have := (List.Nodup.getElem_inj_iff hr_nd).mp h; omega,
              fun h ↦ by have := (List.Nodup.getElem_inj_iff hr_nd).mp h; omega,
              fun h ↦ by have := (List.Nodup.getElem_inj_iff hr_nd).mp h; omega⟩
          · intro u v
            have heq : trisDirectedEdges [(r[0]!, r[1]!, r[2]!)] = ringDirectedEdges r := by
              simp [trisDirectedEdges, ringDirectedEdges, hr3, List.range_succ]
            rw [heq]
      · have h4 : 4 ≤ r.length := by omega
        simp only [hle3, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind]
        have hfind := findStarEarLoopM_spec verts w r r.length le_rfl
        rcases Option.eq_none_or_eq_some (findStarEarLoopM verts w r r.length).ret with
          hear | ⟨i, hear⟩
        · simp only [hear] at hfind ⊢
          obtain ⟨ht_f, hno_ear⟩ := hfind
          have hns := starEar_none_spec verts w r h4 hr_nd hsr hno_ear
          dsimp only at hns
          have hret_none : (if (0 : ℝ) < cross2D verts[r[0]!]! verts[r[1]!]! verts[r[2]!]! ∧
              (0 : ℝ) < cross2D verts[r[2]!]! verts[r[3]!]! verts[r[0]!]! then
              (pure [(r[0]!, r[1]!, r[2]!), (r[2]!, r[3]!, r[0]!)] : TimeM ℕ (List (ℕ × ℕ × ℕ)))
            else pure [(r[1]!, r[2]!, r[3]!), (r[3]!, r[0]!, r[1]!)]).ret =
            (if (0 : ℝ) < cross2D verts[r[0]!]! verts[r[1]!]! verts[r[2]!]! ∧
              (0 : ℝ) < cross2D verts[r[2]!]! verts[r[3]!]! verts[r[0]!]! then
              [(r[0]!, r[1]!, r[2]!), (r[2]!, r[3]!, r[0]!)]
            else [(r[1]!, r[2]!, r[3]!), (r[3]!, r[0]!, r[1]!)]) := by
            split_ifs <;> rfl
          have htime_none : (if (0 : ℝ) < cross2D verts[r[0]!]! verts[r[1]!]! verts[r[2]!]! ∧
              (0 : ℝ) < cross2D verts[r[2]!]! verts[r[3]!]! verts[r[0]!]! then
              (pure [(r[0]!, r[1]!, r[2]!), (r[2]!, r[3]!, r[0]!)] : TimeM ℕ (List (ℕ × ℕ × ℕ)))
            else pure [(r[1]!, r[2]!, r[3]!), (r[3]!, r[0]!, r[1]!)]).time = 0 := by
            split_ifs <;> rfl
          simp only [hret_none, htime_none]
          exact ⟨by have hsq : r.length ≤ r.length * r.length := Nat.le_mul_self _; omega, hns⟩
        · simp only [hear] at hfind ⊢
          obtain ⟨ht_f, hi_lt, hspan_i, hear_i⟩ := hfind
          set ip := (i + r.length - 1) % r.length
          set inx := (i + 1) % r.length
          have hip_lt : ip < r.length := Nat.mod_lt _ (by omega)
          have hinx_lt : inx < r.length := Nat.mod_lt _ (by omega)
          have hgetP : ∀ k (hk : k < r.length), P[k]'(by omega) = verts[r[k]!]! := fun k hk ↦ by
            simp [P, getElem!_pos r k hk]
          have hPa_eq : P[ip]'(by omega) = verts[r[ip]!]! := hgetP ip hip_lt
          have hPb_eq : P[i]'(by omega) = verts[r[i]!]! := hgetP i hi_lt
          have hPc_eq : P[inx]'(by omega) = verts[r[inx]!]! := hgetP inx hinx_lt
          have hsr' : StarRing w ((r.eraseIdx i).map (fun idx ↦ verts[idx]!)) := by
            rw [list_map_eraseIdx]
            refine starRing_eraseIdx hsr (by omega) ⟨i, by omega⟩ ?_
            have h1 : P[(i + P.length - 1) % P.length]'(Nat.mod_lt _ (by omega)) =
                verts[r[ip]!]! := by rw [← hPa_eq]; congr 1; simp only [ip, hP_len]
            have h2 : P[(i + 1) % P.length]'(Nat.mod_lt _ (by omega)) =
                verts[r[inx]!]! := by rw [← hPc_eq]; congr 1; simp only [inx, hP_len]
            rw [h1, h2]; exact hspan_i
          have hrec := ih (r.eraseIdx i) (by rw [List.length_eraseIdx_of_lt hi_lt]; omega)
            (hr_nd.sublist (List.eraseIdx_sublist r i))
            (fun idx hidx ↦ hr_bnd idx ((List.eraseIdx_sublist r i).subset hidx)) hsr'
          dsimp only at hrec
          simp only [TimeM.ret_bind, TimeM.time_bind]
          have hlen_e : (r.eraseIdx i).length = r.length - 1 := List.length_eraseIdx_of_lt hi_lt
          have htime : 1 + ((findStarEarLoopM verts w r r.length).time +
              (triangulateStarAuxM verts w f (r.eraseIdx i)).time) ≤
              r.length * r.length + r.length := by
            have h1 := hrec.1; rw [hlen_e] at h1
            have hsq : (r.length - 1) * (r.length - 1) + 2 * r.length =
                r.length * r.length + 1 := by
              zify [show 1 ≤ r.length by omega]; ring
            omega
          have hip_succ : (ip + 1) % P.length = i := by
            rw [hP_len]; exact prev_succ_mod (by omega) hi_lt
          have hPip_nxt : P[(ip + 1) % P.length]'(Nat.mod_lt _ (by omega)) = verts[r[i]!]! := by
            rw [← hPb_eq]; congr 1
          have hPi_nxt : P[(i + 1) % P.length]'(Nat.mod_lt _ (by omega)) = verts[r[inx]!]! := by
            rw [← hPc_eq]; congr 1; simp only [inx, hP_len]
          have hwab : (0 : ℝ) < cross2D w verts[r[ip]!]! verts[r[i]!]! := by
            have hc := hsr.2.1 ip (by omega)
            rwa [hPa_eq, hPip_nxt] at hc
          have hwbc : (0 : ℝ) < cross2D w verts[r[i]!]! verts[r[inx]!]! := by
            have hc := hsr.2.1 i (by omega)
            rwa [hPb_eq, hPi_nxt] at hc
          have hquad := closedTri_quad_eq hwab hwbc hspan_i hear_i
          obtain ⟨hP'_len, hkn_lt, hkn_ep, hother_P', hold_P'⟩ :=
            starRing_eraseIdx_edges (P := P) (by omega) (i := i) (by omega)
          have hP'_eq : (r.eraseIdx i).map (fun idx ↦ verts[idx]!) = P.eraseIdx i :=
            list_map_eraseIdx ..
          have hipP : (i + P.length - 1) % P.length = ip := by simp only [ip, hP_len]
          have hinxP : (i + 1) % P.length = inx := by simp only [inx, hP_len]
          have hkn_ep' :
              ((P.eraseIdx i)[if i = 0 then P.length - 2 else i - 1]'hkn_lt,
               (P.eraseIdx i)[((if i = 0 then P.length - 2 else i - 1) + 1) %
                  (P.eraseIdx i).length]'(Nat.mod_lt _ (by omega))) =
              (verts[r[ip]!]!, verts[r[inx]!]!) := by
            rw [hkn_ep, Prod.mk.injEq, ← hPa_eq, ← hPc_eq]
            exact ⟨by congr 1, by congr 1⟩
          have hstar_step : ∀ q : Point2D,
              (q ∈ ClosedTri verts[r[ip]!]! verts[r[i]!]! verts[r[inx]!]! ∨
                q ∈ StarUnion w (P.eraseIdx i)) ↔
              q ∈ StarUnion w P := by
            intro q
            have hq_quad : q ∈ ClosedTri verts[r[ip]!]! verts[r[i]!]! verts[r[inx]!]! ∨
                q ∈ ClosedTri w verts[r[ip]!]! verts[r[inx]!]! ↔
                q ∈ ClosedTri w verts[r[ip]!]! verts[r[i]!]! ∨
                q ∈ ClosedTri w verts[r[i]!]! verts[r[inx]!]! := by
              have := Set.ext_iff.mp hquad q; simpa only [Set.mem_union] using this
            let kn := if i = 0 then P.length - 2 else i - 1
            constructor
            · rintro (hear_q | ⟨k, hk_q⟩)
              · rcases hq_quad.mp (Or.inl hear_q) with h1 | h2
                · exact ⟨⟨ip, by omega⟩, by rwa [hPa_eq, hPip_nxt]⟩
                · exact ⟨⟨i, by omega⟩, by rwa [hPb_eq, hPi_nxt]⟩
              · by_cases hkeq : k.1 = kn
                · have hk1 : (P.eraseIdx i)[k.1] = verts[r[ip]!]! := by
                    have : (P.eraseIdx i)[k.1] = (P.eraseIdx i)[kn]'hkn_lt := by congr 1
                    rw [this]; exact congrArg Prod.fst hkn_ep'
                  have hk2 : (P.eraseIdx i)[(k.1 + 1) % (P.eraseIdx i).length]'(Nat.mod_lt _
                      (by omega)) = verts[r[inx]!]! := by
                    have : (P.eraseIdx i)[(k.1 + 1) % (P.eraseIdx i).length]'(Nat.mod_lt _
                        (by omega)) = (P.eraseIdx i)[(kn + 1) % (P.eraseIdx i).length]'(Nat.mod_lt
                        _ (by omega)) := by congr 1; rw [hkeq]
                    rw [this]; exact congrArg Prod.snd hkn_ep'
                  rw [hk1, hk2] at hk_q
                  rcases hq_quad.mp (Or.inr hk_q) with h1 | h2
                  · exact ⟨⟨ip, by omega⟩, by rwa [hPa_eq, hPip_nxt]⟩
                  · exact ⟨⟨i, by omega⟩, by rwa [hPb_eq, hPi_nxt]⟩
                · obtain ⟨j, _, _, heq⟩ := hother_P' k.1 k.2 hkeq
                  rw [Prod.mk.injEq] at heq
                  exact ⟨j, by rwa [heq.1, heq.2] at hk_q⟩
            · rintro ⟨j, hj_q⟩
              by_cases hjip : j.1 = ip
              · have hPj : P[j.1] = verts[r[ip]!]! := by rw [← hPa_eq]; congr 1
                have hPjn : P[(j.1 + 1) % P.length]'(Nat.mod_lt _ (by omega)) = verts[r[i]!]! := by
                  rw [← hPip_nxt]; congr 1; rw [hjip]
                have h1 : q ∈ ClosedTri w verts[r[ip]!]! verts[r[i]!]! := by
                  rwa [hPj, hPjn] at hj_q
                rcases hq_quad.mpr (Or.inl h1) with hL | hR
                · exact Or.inl hL
                · refine Or.inr ⟨⟨kn, hkn_lt⟩, ?_⟩
                  have hkn1 : (P.eraseIdx i)[kn]'hkn_lt = verts[r[ip]!]! :=
                    congrArg Prod.fst hkn_ep'
                  have hkn2 : (P.eraseIdx i)[(kn + 1) % (P.eraseIdx i).length]'(Nat.mod_lt _
                      (by omega)) = verts[r[inx]!]! := congrArg Prod.snd hkn_ep'
                  dsimp only; rwa [hkn1, hkn2]
              · by_cases hji : j.1 = i
                · have hPj : P[j.1] = verts[r[i]!]! := by rw [← hPb_eq]; congr 1
                  have hPjn : P[(j.1 + 1) % P.length]'(Nat.mod_lt _ (by omega)) =
                      verts[r[inx]!]! := by rw [← hPi_nxt]; congr 1; rw [hji]
                  have h2 : q ∈ ClosedTri w verts[r[i]!]! verts[r[inx]!]! := by
                    rwa [hPj, hPjn] at hj_q
                  rcases hq_quad.mpr (Or.inr h2) with hL | hR
                  · exact Or.inl hL
                  · refine Or.inr ⟨⟨kn, hkn_lt⟩, ?_⟩
                    have hkn1 : (P.eraseIdx i)[kn]'hkn_lt = verts[r[ip]!]! :=
                      congrArg Prod.fst hkn_ep'
                    have hkn2 : (P.eraseIdx i)[(kn + 1) % (P.eraseIdx i).length]'(Nat.mod_lt _
                        (by omega)) = verts[r[inx]!]! := congrArg Prod.snd hkn_ep'
                    dsimp only; rwa [hkn1, hkn2]
                · obtain ⟨k, hk⟩ := hold_P' j (by rw [hipP]; exact hjip) hji
                  rw [Prod.mk.injEq] at hk
                  exact Or.inr ⟨k, by rwa [hk.1, hk.2]⟩
          -- Disjointness of `OpenTri(ear)` from every `t ∈ rest`:
          have hear_disj : ∀ t ∈ (triangulateStarAuxM verts w f (r.eraseIdx i)).ret,
              OpenTri verts[r[ip]!]! verts[r[i]!]! verts[r[inx]!]! ∩
              OpenTri verts[t.1]! verts[t.2.1]! verts[t.2.2]! = ∅ := by
            intro t ht
            ext q; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
            intro hq_ear hq_t
            have hq_st : q ∈ StarUnion w (P.eraseIdx i) := by
              rw [← hP'_eq]
              exact (hrec.2.2.2.2.1 q).mp ⟨t, ht, openTri_subset_closedTri _ _ _ hq_t⟩
            obtain ⟨hsec1, hsec2, hneg_ac⟩ := openTri_ear_sector hwab hwbc hspan_i hear_i hq_ear
            obtain ⟨k, hk_q⟩ := hq_st
            let kn := if i = 0 then P.length - 2 else i - 1
            by_cases hkeq : k.1 = kn
            · have hk1 : (P.eraseIdx i)[k.1] = verts[r[ip]!]! := by
                have : (P.eraseIdx i)[k.1] = (P.eraseIdx i)[kn]'hkn_lt := by congr 1
                rw [this]; exact congrArg Prod.fst hkn_ep'
              have hk2 : (P.eraseIdx i)[(k.1 + 1) % (P.eraseIdx i).length]'(Nat.mod_lt _
                  (by omega)) = verts[r[inx]!]! := by
                have : (P.eraseIdx i)[(k.1 + 1) % (P.eraseIdx i).length]'(Nat.mod_lt _
                    (by omega)) = (P.eraseIdx i)[(kn + 1) % (P.eraseIdx i).length]'(Nat.mod_lt _
                    (by omega)) := by congr 1; rw [hkeq]
                rw [this]; exact congrArg Prod.snd hkn_ep'
              rw [hk1, hk2] at hk_q
              linarith [hk_q.2.1]
            · have hsrP' : StarRing w (P.eraseIdx i) := by rw [← hP'_eq]; exact hsr'
              have hkn1 : (P.eraseIdx i)[kn]'hkn_lt = verts[r[ip]!]! :=
                congrArg Prod.fst hkn_ep'
              have hkn2 : (P.eraseIdx i)[(kn + 1) % (P.eraseIdx i).length]'(Nat.mod_lt _
                  (by omega)) = verts[r[inx]!]! := congrArg Prod.snd hkn_ep'
              exact starRing_sector_disjoint hsrP' ⟨kn, hkn_lt⟩ k
                (fun h ↦ hkeq (congrArg Fin.val h))
                (by dsimp only; rw [hkn1]; exact hsec1)
                (by dsimp only; rw [hkn2]; exact hsec2) hk_q
          simp only [TimeM.ret_pure, TimeM.time_pure, add_zero]
          refine ⟨htime, ?_, ?_, ?_, ?_, ?_⟩
          · rw [List.length_cons, hrec.2.1, hlen_e]; omega
          · intro t ht
            rcases List.mem_cons.mp ht with rfl | htr
            · exact hear_i
            · exact hrec.2.2.1 t htr
          · rintro (_ | a') (_ | b') ha hb hne
            · exact (hne rfl).elim
            · exact hear_disj _ (List.getElem_mem (by simp at hb; omega))
            · rw [Set.inter_comm]; exact hear_disj _ (List.getElem_mem (by simp at ha; omega))
            · exact hrec.2.2.2.1 a' b' (by simp at ha; omega) (by simp at hb; omega) (by omega)
          · intro q
            rw [← hstar_step q, ← hP'_eq, ← hrec.2.2.2.2.1 q]; simp only [List.mem_cons,
              exists_eq_or_imp]; rfl
          · exact conformsToRing_cons_ear h4 hi_lt hr_nd hrec.2.2.2.2.2
  exact haux ring.length ring le_rfl hnd hbnd hs

end

end Papers.arxiv_2007_08123
