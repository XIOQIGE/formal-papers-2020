module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.MaxDiagramProjEdge
public import Papers.arxiv_2007_08123.PointLocation
public import Papers.arxiv_2007_08123.MaxProjAnnulus
import Papers.arxiv_2007_08123.PlanarTriEuler
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projective Max Power Diagram Triangulation & `O(k)`-Build / `O(log k)`-Query Structure

Completes the projective compactification of the maximization power diagram into a conforming
`PlanarTri` over `Ω = ((-1, -1), (3, -1), (-1, 3))` (`buildProjTriM`, verified via
`planarTri_euler_count`, `allCellPolys_edge_balance`, `outerAnnulusTris_spec`, and
`cellPoly_geom_valid`), and connects it to Kirkpatrick's deterministic `O(N)`-build /
`O(log N)`-query point-location DAG (`PointLocation.lean`) to yield `MaxRigidStruct`:
given any `IsPerturbedLowerHull R tris` of a maximal chain `R`, `buildMaxRigidFromTriM` builds
a deterministic `O(log k)`-query maximization structure in deterministic `O(k)` ticks.

## Main definitions
* `pushTriListM`, `emitOnePolyFanM`, `emitCellFanTrisM`, `appendOuterAnnulusM`: `O(k)` triangle
  emission.
* `buildProjTriM`: full deterministic `O(k)` projective triangulation builder.
* `MaxRigidStruct`: dispatched maximization query structure (`small`, `collinear`, `general`).
* `buildMaxRigidFromTriM`, `queryMaxRigidM`: deterministic `O(k)` builder and `O(log k)` query.

## Main results
* `buildProjTriM_spec`: `PlanarTri.Valid P`, `P.active = List.range P.verts.size`,
  `P.verts.size ≤ 4 * R.size + 4`, `O(k)` build time, cell-triangle `ellMax` optimality, and
  outer-annulus disjointness from `OpenTri Δ₁`.
* `buildMaxRigidFromTriM_spec`: deterministic `≤ 50000 * R.size + 50000` build time and
  `≤ 350 * Nat.log 2 R.size + 1500` worst-case query time maximizing `shiftedProduct a b` over `R`.
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 1: `O(k)` triangle emission & list-indexing helpers -/

/-- Append a list of triangles to an array in `L.length` ticks. -/
def pushTriListM : List (ℕ × ℕ × ℕ) → Array (ℕ × ℕ × ℕ) → TimeM ℕ (Array (ℕ × ℕ × ℕ))
  | [], acc => pure acc
  | t :: rest, acc => do
    TimeM.tick 1
    pushTriListM rest (acc.push t)

private theorem pushTriListM_spec (L : List (ℕ × ℕ × ℕ)) (acc : Array (ℕ × ℕ × ℕ)) :
    (pushTriListM L acc).time = L.length ∧
    (pushTriListM L acc).ret.toList = acc.toList ++ L := by
  induction L generalizing acc with
  | nil => simp [pushTriListM]
  | cons t rest ih =>
    simp only [pushTriListM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, List.length_cons]
    have hrec := ih (acc.push t)
    rw [hrec.1, hrec.2, Array.toList_push, List.append_assoc, List.singleton_append]
    exact ⟨by omega, rfl⟩

/-- Emit the fan triangulation `fanTris poly` for site `site` in `(fanTris poly).length` ticks,
appending triangles to `tris` and parallel site IDs to `triSite`. -/
def emitOnePolyFanM (site : ℕ) (poly : List ℕ) (tris : Array (ℕ × ℕ × ℕ))
    (triSite : Array ℕ) : TimeM ℕ (Array (ℕ × ℕ × ℕ) × Array ℕ) :=
  match poly with
  | v₀ :: v₁ :: v₂ :: rest =>
    let rec loop : ℕ → ℕ → List ℕ → Array (ℕ × ℕ × ℕ) → Array ℕ →
        TimeM ℕ (Array (ℕ × ℕ × ℕ) × Array ℕ)
      | a, b, [], accT, accS => do
        TimeM.tick 1
        pure (accT.push (v₀, a, b), accS.push site)
      | a, b, c :: tl, accT, accS => do
        TimeM.tick 1
        loop b c tl (accT.push (v₀, a, b)) (accS.push site)
    loop v₁ v₂ rest tris triSite
  | _ => pure (tris, triSite)

private theorem emitOnePolyFanM_spec (site : ℕ) (poly : List ℕ)
    (tris : Array (ℕ × ℕ × ℕ)) (triSite : Array ℕ) :
    let res := (emitOnePolyFanM site poly tris triSite).ret
    (emitOnePolyFanM site poly tris triSite).time = (fanTris poly).length ∧
    res.1.toList = tris.toList ++ fanTris poly ∧
    res.2.toList = triSite.toList ++ List.replicate (fanTris poly).length site := by
  have hloop : ∀ (v₀ : ℕ) (rest : List ℕ) (a b : ℕ) (accT : Array (ℕ × ℕ × ℕ)) (accS : Array ℕ),
      let r := (emitOnePolyFanM.loop site v₀ a b rest accT accS).ret
      (emitOnePolyFanM.loop site v₀ a b rest accT accS).time =
        (fanTris (v₀ :: a :: b :: rest)).length ∧
      r.1.toList = accT.toList ++ fanTris (v₀ :: a :: b :: rest) ∧
      r.2.toList = accS.toList ++ List.replicate (fanTris (v₀ :: a :: b :: rest)).length site := by
    intro v₀ rest; induction rest with
    | nil =>
      intro a b accT accS
      simp [emitOnePolyFanM.loop, fanTris_pair, fanTris_cons3, Array.toList_push]
    | cons c tl ih =>
      intro a b accT accS
      have hrec := ih b c (accT.push (v₀, a, b)) (accS.push site)
      simp only [emitOnePolyFanM.loop, fanTris_cons3,
        TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick,
        List.length_cons, List.replicate_succ] at hrec ⊢
      rw [hrec.1, hrec.2.1, hrec.2.2, Array.toList_push, Array.toList_push,
        List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append]
      exact ⟨by omega, rfl, rfl⟩
  match poly with
  | [] => simp [emitOnePolyFanM, fanTris_nil]
  | [_] => simp [emitOnePolyFanM, fanTris_singleton]
  | [_, _] => simp [emitOnePolyFanM, fanTris_pair]
  | v₀ :: v₁ :: v₂ :: rest => exact hloop v₀ rest v₁ v₂ tris triSite

/-- Emit all cell fan triangles across `polys` together with their parallel owning-site array. -/
def emitCellFanTrisM (polys : Array (List ℕ)) : TimeM ℕ (Array (ℕ × ℕ × ℕ) × Array ℕ) :=
  let rec loop : ℕ → Array (ℕ × ℕ × ℕ) → Array ℕ → TimeM ℕ (Array (ℕ × ℕ × ℕ) × Array ℕ)
    | 0, accT, accS => pure (accT, accS)
    | r + 1, accT, accS => do
      TimeM.tick 1
      let i := polys.size - 1 - r
      let (accT', accS') ← emitOnePolyFanM i polys[i]! accT accS
      loop r accT' accS'
  loop polys.size #[] #[]

/-- Exact indexed decomposition of a `flatMap` of `fanTris` and parallel `replicate` site IDs. -/
private theorem flatMap_fanTris_decomp (polys : Array (List ℕ)) :
    ∀ (k : ℕ), k ≤ polys.size →
      let T := (List.range k).flatMap (fun i ↦ fanTris polys[i]!)
      let S := (List.range k).flatMap (fun i ↦ List.replicate (fanTris polys[i]!).length i)
      T.length = S.length ∧
      ∃ f : ℕ → ℕ × ℕ,
        (∀ idx < T.length,
          let (i, pos) := f idx
          i < k ∧ pos < (fanTris polys[i]!).length ∧
          T[idx]! = (fanTris polys[i]!)[pos]! ∧ S[idx]! = i) ∧
        (∀ idx₁ < T.length, ∀ idx₂ < T.length, f idx₁ = f idx₂ → idx₁ = idx₂) := by
  intro k; induction k with
  | zero =>
    intro _
    exact ⟨rfl, fun _ ↦ (0, 0), fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  | succ m ih =>
    intro hm
    obtain ⟨hlen, f, hf, hinj⟩ := ih (by omega)
    dsimp only at hlen hf hinj ⊢
    set Tm := (List.range m).flatMap (fun i ↦ fanTris polys[i]!)
    set Sm := (List.range m).flatMap (fun i ↦ List.replicate (fanTris polys[i]!).length i)
    set F := fanTris polys[m]!
    have hT : (List.range (m + 1)).flatMap (fun i ↦ fanTris polys[i]!) = Tm ++ F := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hS : (List.range (m + 1)).flatMap (fun i ↦ List.replicate (fanTris polys[i]!).length i) =
        Sm ++ List.replicate F.length m := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [hT, hS]
    refine ⟨by simp [hlen],
      fun idx ↦ if idx < Tm.length then f idx else (m, idx - Tm.length), ?_, ?_⟩
    · intro idx hidx
      rw [List.length_append] at hidx
      by_cases hlt : idx < Tm.length
      · simp only [hlt, ↓reduceIte]
        have h1 := hf idx hlt
        refine ⟨by omega, h1.2.1, ?_, ?_⟩
        · rw [getElem!_pos (Tm ++ F) idx (by rw [List.length_append]; omega),
            List.getElem_append_left hlt, ← getElem!_pos Tm idx hlt]
          exact h1.2.2.1
        · rw [getElem!_pos (Sm ++ List.replicate F.length m) idx (by simp; omega),
            List.getElem_append_left (by omega), ← getElem!_pos Sm idx (by omega)]
          exact h1.2.2.2
      · simp only [hlt, ↓reduceIte]
        have hpos : idx - Tm.length < (fanTris polys[m]!).length := by
          dsimp only [F] at hidx; omega
        refine ⟨by omega, hpos, ?_, ?_⟩
        · rw [getElem!_pos (Tm ++ F) idx (by rw [List.length_append]; omega),
            List.getElem_append_right (by omega), getElem!_pos F (idx - Tm.length) (by omega)]
        · rw [getElem!_pos (Sm ++ List.replicate F.length m) idx (by simp; omega),
            List.getElem_append_right (by omega), List.getElem_replicate]
    · intro idx₁ h1 idx₂ h2 heq
      by_cases hlt1 : idx₁ < Tm.length <;> by_cases hlt2 : idx₂ < Tm.length
      · simp only [hlt1, hlt2, ↓reduceIte] at heq
        exact hinj idx₁ hlt1 idx₂ hlt2 heq
      · simp only [hlt1, hlt2, ↓reduceIte] at heq
        have hltm := (hf idx₁ hlt1).1
        have hfst := congrArg Prod.fst heq; dsimp only at hfst; omega
      · simp only [hlt1, hlt2, ↓reduceIte] at heq
        have hltm := (hf idx₂ hlt2).1
        have hfst := congrArg Prod.fst heq; dsimp only at hfst; omega
      · simp only [hlt1, hlt2, ↓reduceIte] at heq
        have hsnd := congrArg Prod.snd heq; dsimp only at hsnd; omega

private theorem emitCellFanTrisM_spec (polys : Array (List ℕ)) :
    let res := (emitCellFanTrisM polys).ret
    (emitCellFanTrisM polys).time = polys.size + res.1.size ∧
    res.1.toList = (List.range polys.size).flatMap (fun i ↦ fanTris polys[i]!) ∧
    res.2.toList =
      (List.range polys.size).flatMap (fun i ↦ List.replicate (fanTris polys[i]!).length i) ∧
    res.1.toList = polys.toList.flatMap fanTris := by
  have hloop : ∀ (r : ℕ) (hr : r ≤ polys.size) (accT : Array (ℕ × ℕ × ℕ)) (accS : Array ℕ),
      let res := (emitCellFanTrisM.loop polys r accT accS).ret
      let suff := (List.range polys.size).drop (polys.size - r)
      (emitCellFanTrisM.loop polys r accT accS).time = r + (res.1.size - accT.size) ∧
      res.1.toList = accT.toList ++ suff.flatMap (fun i ↦ fanTris polys[i]!) ∧
      res.2.toList = accS.toList ++
        suff.flatMap (fun i ↦ List.replicate (fanTris polys[i]!).length i) := by
    intro r; induction r with
    | zero =>
      intro _ accT accS
      simp [emitCellFanTrisM.loop, List.drop_eq_nil_of_le]
    | succ r ih =>
      intro hr accT accS
      set i := polys.size - 1 - r
      have h1 := emitOnePolyFanM_spec i polys[i]! accT accS
      set t1 := (emitOnePolyFanM i polys[i]! accT accS).ret.1
      set s1 := (emitOnePolyFanM i polys[i]! accT accS).ret.2
      have hrec := ih (by omega) t1 s1
      simp only [emitCellFanTrisM.loop, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick] at hrec ⊢
      have hdrop : (List.range polys.size).drop (polys.size - (r + 1)) =
          i :: (List.range polys.size).drop (polys.size - r) := by
        have hidx : polys.size - (r + 1) = i := by omega
        have hidx1 : i + 1 = polys.size - r := by omega
        rw [hidx, ← hidx1]
        have hlt : i < (List.range polys.size).length := by simp; omega
        rw [List.drop_eq_getElem_cons hlt, List.getElem_range]
      have ht1_sz : t1.size = accT.size + (fanTris polys[i]!).length := by
        have := congrArg List.length h1.2.1
        simp only [Array.length_toList, List.length_append] at this; exact this
      have hres_ge : t1.size ≤ (emitCellFanTrisM.loop polys r t1 s1).ret.1.size := by
        have := congrArg List.length hrec.2.1
        simp only [Array.length_toList, List.length_append] at this; omega
      have htime : (emitOnePolyFanM i polys[i]! accT accS).time = (fanTris polys[i]!).length :=
        h1.1
      have htime2 : (emitCellFanTrisM.loop polys r t1 s1).time =
          r + ((emitCellFanTrisM.loop polys r t1 s1).ret.1.size - t1.size) := hrec.1
      refine ⟨by dsimp only [i, t1, s1] at htime htime2 ht1_sz hres_ge ⊢; omega, ?_, ?_⟩
      · change (emitCellFanTrisM.loop polys r t1 s1).ret.1.toList = _
        rw [hrec.2.1, h1.2.1, hdrop, List.flatMap_cons, List.append_assoc]
      · change (emitCellFanTrisM.loop polys r t1 s1).ret.2.toList = _
        rw [hrec.2.2, h1.2.2, hdrop, List.flatMap_cons, List.append_assoc]
  have h0 := hloop polys.size le_rfl #[] #[]
  simp only [emitCellFanTrisM, Nat.sub_self, List.drop_zero, Array.size_empty, Nat.sub_zero,
    List.nil_append] at h0 ⊢
  have hlist : polys.toList = (List.range polys.size).map (fun i ↦ polys[i]!) := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
    rw [getElem!_pos polys i (by simpa using hi)]
  refine ⟨h0.1, h0.2.1, h0.2.2, ?_⟩
  rw [h0.2.1, hlist, List.flatMap_map]

/-- Append the `(p + q' + 6)` outer-annulus triangles `outerAnnulusTris` in `O(p + q')` ticks. -/
def appendOuterAnnulusM (p q' : ℕ) (tris : Array (ℕ × ℕ × ℕ)) :
    TimeM ℕ (Array (ℕ × ℕ × ℕ)) := do
  TimeM.tick (p + q' + 6)
  let O := outerAnnulusTris (projBotChain p) (projHypChain p q')
  pushTriListM O tris

private theorem appendOuterAnnulusM_spec (p q' : ℕ) (tris : Array (ℕ × ℕ × ℕ)) :
    (appendOuterAnnulusM p q' tris).time = 2 * (p + q' + 6) ∧
    (appendOuterAnnulusM p q' tris).ret.toList =
      tris.toList ++ outerAnnulusTris (projBotChain p) (projHypChain p q') := by
  have h1 := pushTriListM_spec (outerAnnulusTris (projBotChain p) (projHypChain p q')) tris
  have hlen : (outerAnnulusTris (projBotChain p) (projHypChain p q')).length = p + q' + 6 := by
    simp [outerAnnulusTris_eq, stripTris_length, projBotChain_eq, projHypChain_eq]; omega
  simp only [appendOuterAnnulusM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
  exact ⟨by omega, h1.2⟩

/-! ### Section 2: Geometric & combinatorial helpers for `buildProjTriM_spec` -/

private theorem mem_fanTris_of_mem {poly : List ℕ} (h3 : 3 ≤ poly.length) {v : ℕ} (hv : v ∈ poly) :
    ∃ t ∈ fanTris poly, triHasVert v t := by
  match poly with
  | [] => simp at h3
  | [_] => simp at h3
  | [_, _] => simp at h3
  | [v₀, v₁, v₂] =>
    refine ⟨(v₀, v₁, v₂), by simp [fanTris_pair, fanTris_cons3], ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> simp [triHasVert_iff]
  | v₀ :: v₁ :: v₂ :: v₃ :: rest =>
    rcases List.mem_cons.mp hv with rfl | hv1
    · exact ⟨(v, v₁, v₂), by simp [fanTris_cons3], Or.inl rfl⟩
    · rcases List.mem_cons.mp hv1 with rfl | hrest
      · exact ⟨(v₀, v, v₂), by simp [fanTris_cons3], Or.inr (Or.inl rfl)⟩
      · obtain ⟨t, ht, htv⟩ := mem_fanTris_of_mem (poly := v₀ :: v₂ :: v₃ :: rest) (by simp)
          (List.mem_cons_of_mem _ hrest)
        exact ⟨t, by rw [fanTris_cons3]; exact List.mem_cons_of_mem _ ht, htv⟩

private theorem fanTris_edgeBalanced_flatMap : ∀ (L : List (List ℕ)),
    (∀ P ∈ L, 3 ≤ P.length) →
    ∀ u v : ℕ,
      ((trisDirectedEdges (L.flatMap fanTris)).count (u, v) : ℤ) -
        ((trisDirectedEdges (L.flatMap fanTris)).count (v, u) : ℤ) =
      ((L.flatMap ringDirectedEdges).count (u, v) : ℤ) -
        ((L.flatMap ringDirectedEdges).count (v, u) : ℤ)
  | [], _, _, _ => by simp [trisDirectedEdges]
  | P :: rest, h3, u, v => by
    have hP := fanTris_edgeBalanced P (h3 P List.mem_cons_self) u v
    have hR := fanTris_edgeBalanced_flatMap rest (fun Q hQ ↦ h3 Q (List.mem_cons_of_mem _ hQ)) u v
    simp only [List.flatMap_cons, trisDirectedEdges_eq, List.flatMap_append, List.count_append,
      Nat.cast_add] at hP hR ⊢
    linarith

private theorem openTri_subset_openDelta {A B C X : Point2D}
    (hA : A ∈ ClosedTri (0, 0) (1, 0) (0, 1))
    (hB : B ∈ ClosedTri (0, 0) (1, 0) (0, 1))
    (hC : C ∈ ClosedTri (0, 0) (1, 0) (0, 1))
    (hccw : 0 < cross2D A B C) (hX : X ∈ OpenTri A B C) :
    X ∈ OpenTri (0, 0) (1, 0) (0, 1) := by
  have hsum := cross2D_sum_eq A B C X
  obtain ⟨hx, hy⟩ := barycentric_coords_eq A B C X
  have hα : 0 < cross2D B C X := hX.2.1
  have hβ : 0 < cross2D C A X := hX.2.2
  have hγ : 0 < cross2D A B X := hX.1
  have hA1 : 0 ≤ A.1 := by have := hA.2.2; simp only [cross2D_eq] at this; linarith
  have hA2 : 0 ≤ A.2 := by have := hA.1; simp only [cross2D_eq] at this; linarith
  have hA3 : 0 ≤ 1 - A.1 - A.2 := by have := hA.2.1; simp only [cross2D_eq] at this; linarith
  have hB1 : 0 ≤ B.1 := by have := hB.2.2; simp only [cross2D_eq] at this; linarith
  have hB2 : 0 ≤ B.2 := by have := hB.1; simp only [cross2D_eq] at this; linarith
  have hB3 : 0 ≤ 1 - B.1 - B.2 := by have := hB.2.1; simp only [cross2D_eq] at this; linarith
  have hC1 : 0 ≤ C.1 := by have := hC.2.2; simp only [cross2D_eq] at this; linarith
  have hC2 : 0 ≤ C.2 := by have := hC.1; simp only [cross2D_eq] at this; linarith
  have hC3 : 0 ≤ 1 - C.1 - C.2 := by have := hC.2.1; simp only [cross2D_eq] at this; linarith
  have hX1 : 0 < X.1 := by
    by_contra hle; push Not at hle
    have h0 : cross2D A B C * X.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hccw.le hle
    have hA0 : A.1 = 0 := by nlinarith
    have hB0 : B.1 = 0 := by nlinarith
    have hC0 : C.1 = 0 := by nlinarith
    have : cross2D A B C = 0 := by simp only [cross2D_eq, hA0, hB0, hC0]; ring
    linarith
  have hX2 : 0 < X.2 := by
    by_contra hle; push Not at hle
    have h0 : cross2D A B C * X.2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hccw.le hle
    have hA0 : A.2 = 0 := by nlinarith
    have hB0 : B.2 = 0 := by nlinarith
    have hC0 : C.2 = 0 := by nlinarith
    have : cross2D A B C = 0 := by simp only [cross2D_eq, hA0, hB0, hC0]; ring
    linarith
  have hX3 : 0 < 1 - X.1 - X.2 := by
    by_contra hle; push Not at hle
    have hlin : cross2D A B C * (1 - X.1 - X.2) =
        cross2D B C X * (1 - A.1 - A.2) + cross2D C A X * (1 - B.1 - B.2) +
        cross2D A B X * (1 - C.1 - C.2) := by linarith
    have h0 : cross2D A B C * (1 - X.1 - X.2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hccw.le hle
    have hA0 : 1 - A.1 - A.2 = 0 := by nlinarith
    have hB0 : 1 - B.1 - B.2 = 0 := by nlinarith
    have hC0 : 1 - C.1 - C.2 = 0 := by nlinarith
    have : cross2D A B C = 0 := by
      simp only [cross2D_eq]
      rw [show A.2 = 1 - A.1 by linarith, show B.2 = 1 - B.1 by linarith,
        show C.2 = 1 - C.1 by linarith]; ring
    linarith
  exact ⟨by simp only [cross2D_eq]; linarith, by simp only [cross2D_eq]; linarith,
    by simp only [cross2D_eq]; linarith⟩

private theorem ellMax_le_on_closedTri {A B : ℝ} {r₁ r₂ a b c X : Point2D}
    (hccw : 0 < cross2D a b c) (hX : X ∈ ClosedTri a b c)
    (ha : ellMax A B r₁ a ≤ ellMax A B r₂ a)
    (hb : ellMax A B r₁ b ≤ ellMax A B r₂ b)
    (hc : ellMax A B r₁ c ≤ ellMax A B r₂ c) :
    ellMax A B r₁ X ≤ ellMax A B r₂ X := by
  have heq : ∀ (r p : Point2D),
      ellMax A B r p = (r.1 - A - 1) * (r.2 - B - 1) +
        ((r.2 - B - 1) - (r.1 - A - 1) * (r.2 - B - 1)) * p.1 +
        ((r.1 - A - 1) - (r.1 - A - 1) * (r.2 - B - 1)) * p.2 := fun r p ↦ by
    simp only [ellMax_eq]; ring
  rw [heq r₁ X, heq r₂ X]
  rw [heq r₁ a, heq r₂ a] at ha
  rw [heq r₁ b, heq r₂ b] at hb
  rw [heq r₁ c, heq r₂ c] at hc
  exact affine_le_on_closedTri hccw hX ha hb hc

private theorem sum_starSlots_card_le (fplus : Array (ℕ × ℕ × ℕ)) (k : ℕ) :
    ((List.range k).map fun i ↦ (starSlots fplus i).card).sum ≤ 3 * fplus.size := by
  have hsum : ((List.range k).map fun i ↦ (starSlots fplus i).card).sum =
      ∑ i ∈ Finset.range k, (starSlots fplus i).card := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, Finset.sum_range_succ, ih]
  rw [hsum]
  have hdj : Set.PairwiseDisjoint (↑(Finset.range k) : Set ℕ) (starSlots fplus) := by
    intro i _ j _ hij
    change Disjoint (starSlots fplus i) (starSlots fplus j)
    rw [Finset.disjoint_left]
    intro sl h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    exact hij (e1.symm.trans e2)
  rw [← Finset.card_biUnion hdj]
  calc ((Finset.range k).biUnion (starSlots fplus)).card
      ≤ (Finset.univ : Finset (Fin fplus.size × Fin 3)).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = 3 * fplus.size := by simp [Nat.mul_comm]

/-- No two distinct directed half-edges in `fplus` share the same ordered vertex pair `(u, v)`. -/
private theorem fplus_dirEdge_unique {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    (hH : IsPerturbedLowerHull R tris)
    (hf_in : ∀ f < fplus.size, fplus[f]! ∈ tris.toList)
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    (hf_nodup : ∀ f₁ < fplus.size, ∀ f₂ < fplus.size, f₁ ≠ f₂ → ¬triCycEq fplus[f₁]! fplus[f₂]!) :
    ∀ f₁ < fplus.size, ∀ f₂ < fplus.size, ∀ e₁ < 3, ∀ e₂ < 3,
      triEdge fplus[f₁]! e₁ = triEdge fplus[f₂]! e₂ → f₁ = f₂ ∧ e₁ = e₂ := by
  intro f₁ hf₁ f₂ hf₂ e₁ he₁ e₂ he₂ hed
  by_cases hfeq : f₁ = f₂
  · subst hfeq
    have hsp := hH.2.2.2.2.2.1 fplus[f₁]! (hf_in f₁ hf₁)
    refine ⟨rfl, ?_⟩
    rcases (show e₁ = 0 ∨ e₁ = 1 ∨ e₁ = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show e₂ = 0 ∨ e₂ = 1 ∨ e₂ = 2 by omega) with rfl | rfl | rfl <;>
      simp only [triEdge_eq, Prod.mk.injEq] at hed <;> omega
  · exfalso
    -- Both triangles share directed edge `(u, v)` on their positive-area CCW `dual2D` triangles,
    -- so a point slightly to the left of the midpoint of `(dual2D u, dual2D v)` lies in BOTH open
    -- triangles, contradicting `fplus_openTri_disjoint`!
    obtain ⟨idx₁, hidx₁, heq₁⟩ := List.mem_iff_getElem.mp (hf_in f₁ hf₁)
    obtain ⟨idx₂, hidx₂, heq₂⟩ := List.mem_iff_getElem.mp (hf_in f₂ hf₂)
    have hi₁ : idx₁ < tris.size := by simpa using hidx₁
    have hi₂ : idx₂ < tris.size := by simpa using hidx₂
    have ht₁ : tris[idx₁]! = fplus[f₁]! := by rw [getElem!_pos tris idx₁ hi₁]; exact heq₁
    have ht₂ : tris[idx₂]! = fplus[f₂]! := by rw [getElem!_pos tris idx₂ hi₂]; exact heq₂
    have hidx_ne : idx₁ ≠ idx₂ := fun h ↦ by
      subst h; have : fplus[f₁]! = fplus[f₂]! := ht₁.symm.trans ht₂
      exact hf_nodup f₁ hf₁ f₂ hf₂ hfeq (Or.inl this)
    -- Extract `(u, v, w₁)` and `(u, v, w₂)` as cyclic rotations of `fplus[f₁]!` and `fplus[f₂]!`:
    have hrot : ∀ (t : ℕ × ℕ × ℕ) (e : ℕ), e < 3 →
        let u := (triEdge t e).1; let v := (triEdge t e).2; let w := triOpp t e
        cross2D (dual2D R[u]!) (dual2D R[v]!) (dual2D R[w]!) =
          cross2D (dual2D R[t.1]!) (dual2D R[t.2.1]!) (dual2D R[t.2.2]!) ∧
        OpenTri (dual2D R[u]!) (dual2D R[v]!) (dual2D R[w]!) =
          OpenTri (dual2D R[t.1]!) (dual2D R[t.2.1]!) (dual2D R[t.2.2]!) := by
      intro t e he
      rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl <;>
        simp only [triEdge_eq, triOpp_eq]
      · exact ⟨trivial, trivial⟩
      · refine ⟨by simp only [cross2D_eq]; ring, ?_⟩
        ext p; simp only [openTri_eq, Set.mem_ofPred_eq]; tauto
      · refine ⟨by simp only [cross2D_eq]; ring, ?_⟩
        ext p; simp only [openTri_eq, Set.mem_ofPred_eq]; tauto
    have hr1 := hrot fplus[f₁]! e₁ he₁
    have hr2 := hrot fplus[f₂]! e₂ he₂
    dsimp only at hr1 hr2
    rw [← hed] at hr2
    set A := dual2D R[(triEdge fplus[f₁]! e₁).1]!
    set B := dual2D R[(triEdge fplus[f₁]! e₁).2]!
    set C₁ := dual2D R[triOpp fplus[f₁]! e₁]!
    set C₂ := dual2D R[triOpp fplus[f₂]! e₂]!
    have hcr1 : 0 < cross2D A B C₁ := by rw [hr1.1]; exact hf_pos f₁ hf₁
    have hcr2 : 0 < cross2D A B C₂ := by rw [hr2.1]; exact hf_pos f₂ hf₂
    have hAB2 : 0 < (B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2 := by
      have hne : B.1 - A.1 ≠ 0 ∨ B.2 - A.2 ≠ 0 := by
        by_contra h; push Not at h
        have : cross2D A B C₁ = 0 := by simp only [cross2D_eq, h.1, h.2]; ring
        linarith
      rcases hne with hx | hy <;> positivity
    let n : Point2D := (-(B.2 - A.2), B.1 - A.1)
    let pOf : ℝ → Point2D := fun δ ↦ ((A.1 + B.1) / 2 + δ * n.1, (A.2 + B.2) / 2 + δ * n.2)
    have hpos_open : ∀ C : Point2D, 0 < cross2D A B C →
        ∃ d > 0, ∀ δ, 0 < δ → δ < d → pOf δ ∈ OpenTri A B C := by
      intro C hC
      have hlin1 : ∀ δ, cross2D A B (pOf δ) = δ * ((B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2) := fun δ ↦ by
        simp only [cross2D_eq, pOf, n]; ring
      have hlin2 : ∀ δ, cross2D B C (pOf δ) =
          cross2D A B C / 2 + δ * ((C.1 - B.1) * n.2 - (C.2 - B.2) * n.1) := fun δ ↦ by
        simp only [cross2D_eq, pOf, n]; ring
      have hlin3 : ∀ δ, cross2D C A (pOf δ) =
          cross2D A B C / 2 + δ * ((A.1 - C.1) * n.2 - (A.2 - C.2) * n.1) := fun δ ↦ by
        simp only [cross2D_eq, pOf, n]; ring
      set K := |(C.1 - B.1) * n.2 - (C.2 - B.2) * n.1| +
        |(A.1 - C.1) * n.2 - (A.2 - C.2) * n.1| + 1
      have hK : 0 < K := by positivity
      refine ⟨cross2D A B C / (2 * K), div_pos hC (by linarith), fun δ hδ0 hδd ↦ ?_⟩
      have hδK : δ * K < cross2D A B C / 2 := by
        have h1 := (lt_div_iff₀ (show (0 : ℝ) < 2 * K by linarith)).mp hδd
        linarith
      refine ⟨by rw [hlin1]; exact mul_pos hδ0 hAB2, ?_, ?_⟩
      · rw [hlin2]
        have h1 : -((C.1 - B.1) * n.2 - (C.2 - B.2) * n.1) ≤
            |(C.1 - B.1) * n.2 - (C.2 - B.2) * n.1| := neg_le_abs _
        have h2 : |(C.1 - B.1) * n.2 - (C.2 - B.2) * n.1| ≤ K := by
          linarith [abs_nonneg ((A.1 - C.1) * n.2 - (A.2 - C.2) * n.1)]
        nlinarith
      · rw [hlin3]
        have h1 : -((A.1 - C.1) * n.2 - (A.2 - C.2) * n.1) ≤
            |(A.1 - C.1) * n.2 - (A.2 - C.2) * n.1| := neg_le_abs _
        have h2 : |(A.1 - C.1) * n.2 - (A.2 - C.2) * n.1| ≤ K := by
          linarith [abs_nonneg ((C.1 - B.1) * n.2 - (C.2 - B.2) * n.1)]
        nlinarith
    obtain ⟨d1, hd1, hp1⟩ := hpos_open C₁ hcr1
    obtain ⟨d2, hd2, hp2⟩ := hpos_open C₂ hcr2
    set δ := min d1 d2 / 2
    have hδ0 : 0 < δ := by positivity
    have hm1 : pOf δ ∈ OpenTri (dual2D R[tris[idx₁]!.1]!) (dual2D R[tris[idx₁]!.2.1]!)
        (dual2D R[tris[idx₁]!.2.2]!) := by
      rw [ht₁, ← hr1.2]
      exact hp1 δ hδ0 (lt_of_lt_of_le (half_lt_self (lt_min hd1 hd2)) (min_le_left ..))
    have hm2 : pOf δ ∈ OpenTri (dual2D R[tris[idx₂]!.1]!) (dual2D R[tris[idx₂]!.2.1]!)
        (dual2D R[tris[idx₂]!.2.2]!) := by
      rw [ht₂, ← hr2.2]
      exact hp2 δ hδ0 (lt_of_lt_of_le (half_lt_self (lt_min hd1 hd2)) (min_le_right ..))
    exact fplus_openTri_disjoint hH hi₁ hi₂ hidx_ne (by rw [ht₁]; exact hf_pos f₁ hf₁)
      (by rw [ht₂]; exact hf_pos f₂ hf₂) hm1 hm2

/-! ### Section 3: Complete projective triangulation `buildProjTriM` & verification -/

/-- Build the complete conforming projective triangulation `(A_top, B_top, P, triSite, nCellTris)`
of super-triangle `Ω = ((-1, -1), (3, -1), (-1, 3))` in deterministic `O(k)` ticks. -/
noncomputable def buildProjTriM (R : Array Point2D) (fplus : Array (ℕ × ℕ × ℕ))
    (twins : Array (Option (ℕ × ℕ))) :
    TimeM ℕ (ℝ × ℝ × PlanarTri × Array ℕ × ℕ) := do
  let cc ← buildCoplanarCompsM R fplus twins
  let hc ← extractHullChainsM R.size fplus twins
  let B_top ← computeBTopM R cc.compVerts
  let hits ← computeUpperHitsM R hc.upper B_top
  let A_top ← computeATopM R cc.compVerts hits
  let hyp ← dedupLowerHypM R hc.lower
  let V ← assembleVertsM A_top B_top R hc.upper hyp.1 cc.compVerts
  let bt ← buildBdyTablesM R.size hc.upper hc.lower hyp.2
  let compOff := 6 + hc.upper.size + hyp.1.size
  let polys ← buildAllCellPolysM R.size fplus.size compOff twins cc.compId hc.anyFace bt.1 bt.2
  let (cellTris, triSite) ← emitCellFanTrisM polys
  let allTris ← appendOuterAnnulusM hc.upper.size hyp.1.size cellTris
  pure (A_top, B_top, { verts := V, active := List.range V.size, tris := allTris },
    triSite, cellTris.size)

/-- Non-duplicating `ret` decomposition of `buildProjTriM`. -/
private theorem buildProjTriM_ret_eq (R : Array Point2D) (fplus : Array (ℕ × ℕ × ℕ))
    (twins : Array (Option (ℕ × ℕ))) :
    let cc := (buildCoplanarCompsM R fplus twins).ret
    let hc := (extractHullChainsM R.size fplus twins).ret
    let B_top := (computeBTopM R cc.compVerts).ret
    let hits := (computeUpperHitsM R hc.upper B_top).ret
    let A_top := (computeATopM R cc.compVerts hits).ret
    let hyp := (dedupLowerHypM R hc.lower).ret
    let V := (assembleVertsM A_top B_top R hc.upper hyp.1 cc.compVerts).ret
    let compOff := 6 + hc.upper.size + hyp.1.size
    let bt := (buildBdyTablesM R.size hc.upper hc.lower hyp.2).ret
    let polys := (buildAllCellPolysM R.size fplus.size compOff twins cc.compId hc.anyFace
      bt.1 bt.2).ret
    let em := (emitCellFanTrisM polys).ret
    let allTris := (appendOuterAnnulusM hc.upper.size hyp.1.size em.1).ret
    (buildProjTriM R fplus twins).ret =
      (A_top, B_top, { verts := V, active := List.range V.size, tris := allTris },
        em.2, em.1.size) := by
  dsimp only [buildProjTriM]
  simp only [TimeM.ret_bind, TimeM.ret_pure]

/-- Helper: signed directed-edge conservation combining cell fans and the outer annulus. -/
private theorem projTri_edgeBalanced_aux {polys : Array (List ℕ)}
    {cellTris allTris : Array (ℕ × ℕ × ℕ)} {p q' : ℕ}
    (hlen : ∀ Q ∈ polys.toList, 3 ≤ Q.length)
    (hemit : trisDirectedEdges cellTris.toList =
      trisDirectedEdges (polys.toList.flatMap fanTris))
    (hann : allTris.toList = cellTris.toList ++
      outerAnnulusTris (projBotChain p) (projHypChain p q'))
    (hO_bal : ∀ u v : ℕ,
      (trisDirectedEdges (outerAnnulusTris (projBotChain p) (projHypChain p q'))).count (u, v) +
        (if (v, u) = (0, 1) then 1 else 0) + (if (v, u) = (1, 2) then 1 else 0) +
        (if (v, u) = (2, 0) then 1 else 0) +
        ((projBotChain p).zip (projBotChain p).tail).count (u, v) +
        ((projHypChain p q').zip (projHypChain p q').tail).count (u, v) +
        (if (u, v) = (5, 3) then 1 else 0) =
      (trisDirectedEdges (outerAnnulusTris (projBotChain p) (projHypChain p q'))).count (v, u) +
        (if (u, v) = (0, 1) then 1 else 0) + (if (u, v) = (1, 2) then 1 else 0) +
        (if (u, v) = (2, 0) then 1 else 0) +
        ((projBotChain p).zip (projBotChain p).tail).count (v, u) +
        ((projHypChain p q').zip (projHypChain p q').tail).count (v, u) +
        (if (v, u) = (5, 3) then 1 else 0))
    (hE_bal : ∀ u v : ℕ,
      (polys.toList.flatMap ringDirectedEdges).count (u, v) +
        (((projBotChain p).zip (projBotChain p).tail ++
          (projHypChain p q').zip (projHypChain p q').tail ++ [(5, 3)]).count (v, u)) =
      (polys.toList.flatMap ringDirectedEdges).count (v, u) +
        (((projBotChain p).zip (projBotChain p).tail ++
          (projHypChain p q').zip (projHypChain p q').tail ++ [(5, 3)]).count (u, v))) :
    EdgeBalanced [0, 1, 2] allTris.toList := by
  intro u v
  set O := outerAnnulusTris (projBotChain p) (projHypChain p q')
  rw [hann, trisDirectedEdges_eq, List.flatMap_append, List.count_append, List.count_append,
    Nat.cast_add, Nat.cast_add]
  have hcell_bal := fanTris_edgeBalanced_flatMap polys.toList hlen u v
  rw [← hemit] at hcell_bal
  have hring_012 : ∀ e : ℕ × ℕ, (ringDirectedEdges [0, 1, 2]).count e =
      (if (0, 1) = e then 1 else 0) + (if (1, 2) = e then 1 else 0) +
      (if (2, 0) = e then 1 else 0) := fun e ↦ by
    rw [show ringDirectedEdges [0, 1, 2] = [(0, 1), (1, 2), (2, 0)] by decide]
    simp only [List.count_cons, List.count_nil, beq_iff_eq]; omega
  have hO := hO_bal u v
  have hE := hE_bal u v
  simp only [List.count_append, List.count_singleton, beq_iff_eq] at hE
  have hflip : ∀ a b : ℕ, (if (a, b) = (u, v) then (1 : ℕ) else 0) =
      (if (u, v) = (a, b) then 1 else 0) := fun a b ↦ by
    have h : ((a, b) = (u, v)) ↔ ((u, v) = (a, b)) := eq_comm
    simp only [h]
  have hflip' : ∀ a b : ℕ, (if (a, b) = (v, u) then (1 : ℕ) else 0) =
      (if (v, u) = (a, b) then 1 else 0) := fun a b ↦ by
    have h : ((a, b) = (v, u)) ↔ ((v, u) = (a, b)) := eq_comm
    simp only [h]
  rw [hring_012 (u, v), hring_012 (v, u), hflip 0 1, hflip 1 2, hflip 2 0,
    hflip' 0 1, hflip' 1 2, hflip' 2 0]
  rw [hflip 5 3, hflip' 5 3] at hE
  change ((trisDirectedEdges cellTris.toList).count (u, v) : ℤ) +
      ((trisDirectedEdges O).count (u, v) : ℤ) -
    (((trisDirectedEdges cellTris.toList).count (v, u) : ℤ) +
      ((trisDirectedEdges O).count (v, u) : ℤ)) = _
  have hE_z : ((polys.toList.flatMap ringDirectedEdges).count (u, v) : ℤ) +
      ((((projBotChain p).zip (projBotChain p).tail).count (v, u) : ℤ) +
        (((projHypChain p q').zip (projHypChain p q').tail).count (v, u) : ℤ) +
        ((if (v, u) = (5, 3) then (1 : ℕ) else 0) : ℤ)) =
      ((polys.toList.flatMap ringDirectedEdges).count (v, u) : ℤ) +
      ((((projBotChain p).zip (projBotChain p).tail).count (u, v) : ℤ) +
        (((projHypChain p q').zip (projHypChain p q').tail).count (u, v) : ℤ) +
        ((if (u, v) = (5, 3) then (1 : ℕ) else 0) : ℤ)) := by
    exact_mod_cast hE
  have hO_z : ((trisDirectedEdges O).count (u, v) : ℤ) +
      ((if (v, u) = (0, 1) then (1 : ℕ) else 0) : ℤ) +
      ((if (v, u) = (1, 2) then (1 : ℕ) else 0) : ℤ) +
      ((if (v, u) = (2, 0) then (1 : ℕ) else 0) : ℤ) +
      (((projBotChain p).zip (projBotChain p).tail).count (u, v) : ℤ) +
      (((projHypChain p q').zip (projHypChain p q').tail).count (u, v) : ℤ) +
      ((if (u, v) = (5, 3) then (1 : ℕ) else 0) : ℤ) =
      ((trisDirectedEdges O).count (v, u) : ℤ) +
      ((if (u, v) = (0, 1) then (1 : ℕ) else 0) : ℤ) +
      ((if (u, v) = (1, 2) then (1 : ℕ) else 0) : ℤ) +
      ((if (u, v) = (2, 0) then (1 : ℕ) else 0) : ℤ) +
      (((projBotChain p).zip (projBotChain p).tail).count (v, u) : ℤ) +
      (((projHypChain p q').zip (projHypChain p q').tail).count (v, u) : ℤ) +
      ((if (v, u) = (5, 3) then (1 : ℕ) else 0) : ℤ) := by
    exact_mod_cast hO
  push_cast at hE_z hO_z ⊢
  linarith

/-- Abstract `PlanarTri.Valid` core with free array variables (avoids kernel `whnf` unfolding of
nested `TimeM.ret` chains). -/
private theorem projTri_valid_core {R : Array Point2D} {A_top B_top : ℝ}
    {V : Array Point2D} {polys : Array (List ℕ)} {cellTris allTris : Array (ℕ × ℕ × ℕ)}
    {p q' : ℕ}
    (hk3 : 3 ≤ R.size)
    (hV_ge : 6 + p + q' ≤ V.size)
    (hV0 : V[0]! = (-1, -1)) (hV1 : V[1]! = (3, -1)) (hV2 : V[2]! = (-1, 3))
    (hV_inj : ∀ u < V.size, ∀ v < V.size, V[u]! = V[v]! → u = v)
    (hV_delta : ∀ v < V.size, 3 ≤ v → V[v]! ∈ ClosedTri (0, 0) (1, 0) (0, 1))
    (hcomp_used : ∀ v < V.size, 6 + p + q' ≤ v → ∃ i < R.size, v ∈ polys[i]!)
    (hO_verts_lt : ∀ t ∈ outerAnnulusTris (projBotChain p) (projHypChain p q'),
      t.1 < V.size ∧ t.2.1 < V.size ∧ t.2.2 < V.size)
    (hO_pos : ∀ t ∈ outerAnnulusTris (projBotChain p) (projHypChain p q'),
      0 < cross2D V[t.1]! V[t.2.1]! V[t.2.2]!)
    (hO_out : ∀ t ∈ outerAnnulusTris (projBotChain p) (projHypChain p q'),
      ∀ X ∈ ClosedTri V[t.1]! V[t.2.1]! V[t.2.2]!, X ∉ OpenTri (0, 0) (1, 0) (0, 1))
    (hO_disj : ∀ i j (h1 : i < (outerAnnulusTris (projBotChain p) (projHypChain p q')).length)
      (h2 : j < (outerAnnulusTris (projBotChain p) (projHypChain p q')).length), i ≠ j →
      OpenTri V[(outerAnnulusTris (projBotChain p) (projHypChain p q'))[i].1]!
        V[(outerAnnulusTris (projBotChain p) (projHypChain p q'))[i].2.1]!
        V[(outerAnnulusTris (projBotChain p) (projHypChain p q'))[i].2.2]! ∩
      OpenTri V[(outerAnnulusTris (projBotChain p) (projHypChain p q'))[j].1]!
        V[(outerAnnulusTris (projBotChain p) (projHypChain p q'))[j].2.1]!
        V[(outerAnnulusTris (projBotChain p) (projHypChain p q'))[j].2.2]! = ∅)
    (hO_cov : ∀ X ∈ ClosedTri (-1, -1) (3, -1) (-1, 3), X ∉ OpenTri (0, 0) (1, 0) (0, 1) →
      ∃ t ∈ outerAnnulusTris (projBotChain p) (projHypChain p q'),
        X ∈ ClosedTri V[t.1]! V[t.2.1]! V[t.2.2]!)
    (hpsz : polys.size = R.size)
    (hemit_1 : cellTris.toList = (List.range polys.size).flatMap (fun i ↦ fanTris polys[i]!))
    (hann_eq : allTris.toList =
      cellTris.toList ++ outerAnnulusTris (projBotChain p) (projHypChain p q'))
    (hP_bal : EdgeBalanced [0, 1, 2] allTris.toList)
    (hCG_poly : ∀ i < R.size,
      3 ≤ polys[i]!.length ∧
      (∀ v ∈ polys[i]!, v < V.size ∧ V[v]! ∈ ClosedTri (0, 0) (1, 0) (0, 1)) ∧
      (∀ t ∈ fanTris polys[i]!,
        t.1 ∈ polys[i]! ∧ t.2.1 ∈ polys[i]! ∧ t.2.2 ∈ polys[i]! ∧
        t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
        0 < cross2D V[t.1]! V[t.2.1]! V[t.2.2]! ∧
        ∀ m < R.size, m ≠ i → ∀ X ∈ OpenTri V[t.1]! V[t.2.1]! V[t.2.2]!,
          ellMax A_top B_top R[m]! X < ellMax A_top B_top R[i]! X) ∧
      (∀ j₁ j₂ (h1 : j₁ < (fanTris polys[i]!).length) (h2 : j₂ < (fanTris polys[i]!).length),
        j₁ ≠ j₂ →
        OpenTri V[(fanTris polys[i]!)[j₁].1]! V[(fanTris polys[i]!)[j₁].2.1]!
          V[(fanTris polys[i]!)[j₁].2.2]! ∩
        OpenTri V[(fanTris polys[i]!)[j₂].1]! V[(fanTris polys[i]!)[j₂].2.1]!
          V[(fanTris polys[i]!)[j₂].2.2]! = ∅) ∧
      (∀ X ∈ OpenTri (0, 0) (1, 0) (0, 1),
        (∀ m < R.size, ellMax A_top B_top R[m]! X ≤ ellMax A_top B_top R[i]! X) →
        ∃ t ∈ fanTris polys[i]!, X ∈ ClosedTri V[t.1]! V[t.2.1]! V[t.2.2]!)) :
    PlanarTri.Valid { verts := V, active := List.range V.size, tris := allTris } := by
  set O := outerAnnulusTris (projBotChain p) (projHypChain p q')
  have hV_ge6 : 6 ≤ V.size := by omega
  obtain ⟨_, fMap, hfMap, hfMap_inj⟩ := flatMap_fanTris_decomp polys polys.size le_rfl
  dsimp only at hfMap hfMap_inj
  have hcell_len : cellTris.size =
      ((List.range polys.size).flatMap (fun i ↦ fanTris polys[i]!)).length := by
    rw [← Array.length_toList, hemit_1]
  have hcell_get : ∀ tid < cellTris.size,
      (fMap tid).1 < R.size ∧ (fMap tid).2 < (fanTris polys[(fMap tid).1]!).length ∧
      cellTris[tid]! = (fanTris polys[(fMap tid).1]!)[(fMap tid).2]! ∧
      cellTris[tid]! ∈ fanTris polys[(fMap tid).1]! := by
    intro tid htid
    have hm := hfMap tid (by omega)
    have hiR : (fMap tid).1 < R.size := by rw [← hpsz]; exact hm.1
    have hct : cellTris[tid]! = (fanTris polys[(fMap tid).1]!)[(fMap tid).2]! := by
      rw [getElem!_pos cellTris tid htid, ← Array.getElem_toList (h := htid),
        ← getElem!_pos cellTris.toList tid (by simpa using htid), hemit_1]
      exact hm.2.2.1
    refine ⟨hiR, hm.2.1, hct, ?_⟩
    rw [hct, getElem!_pos (fanTris polys[(fMap tid).1]!) _ hm.2.1]; exact List.getElem_mem _
  have hall_sz : allTris.size = cellTris.size + O.length := by
    rw [← Array.length_toList, hann_eq, List.length_append, Array.length_toList]
  have hall_get_lt : ∀ tid < cellTris.size, allTris[tid]! = cellTris[tid]! := fun tid htid ↦ by
    have hlt : tid < allTris.size := by omega
    rw [getElem!_pos allTris tid hlt, ← Array.getElem_toList (h := hlt),
      ← getElem!_pos allTris.toList tid (by simpa using hlt), hann_eq,
      getElem!_pos (cellTris.toList ++ O) tid
        (by rw [List.length_append, Array.length_toList]; omega),
      List.getElem_append_left (by simpa using htid), Array.getElem_toList,
      getElem!_pos cellTris tid htid]
  have hall_get_ge : ∀ tid (h1 : cellTris.size ≤ tid) (h2 : tid < allTris.size),
      allTris[tid]! = O[tid - cellTris.size]'(by omega) := fun tid h1 h2 ↦ by
    rw [getElem!_pos allTris tid h2, ← Array.getElem_toList (h := h2),
      ← getElem!_pos allTris.toList tid (by simpa using h2), hann_eq,
      getElem!_pos (cellTris.toList ++ O) tid
        (by rw [List.length_append, Array.length_toList]; omega),
      List.getElem_append_right (by simpa using h1)]
    simp only [Array.length_toList]
  have hP_Ω : (0 : ℝ) < cross2D V[0]! V[1]! V[2]! := by
    rw [hV0, hV1, hV2]; simp only [cross2D_eq]; norm_num
  have hP_int : ∀ v ∈ List.range V.size, v ≠ 0 → v ≠ 1 → v ≠ 2 →
      V[v]! ∈ OpenTri V[0]! V[1]! V[2]! := by
    intro v hv h0 h1 h2
    rw [hV0, hV1, hV2]
    exact closedDelta_subset_openOmega (hV_delta v (List.mem_range.mp hv) (by omega))
  have hP_used : ∀ v ∈ List.range V.size, ∃ tid < allTris.size, triHasVert v allTris[tid]! := by
    intro v hv
    have hv_lt : v < V.size := List.mem_range.mp hv
    have hO_hit : ∀ t ∈ O, triHasVert v t → ∃ tid < allTris.size, triHasVert v allTris[tid]! := by
      intro t ht htv
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
      refine ⟨cellTris.size + j, by omega, ?_⟩
      rw [hall_get_ge (cellTris.size + j) (by omega) (by omega)]; simpa using htv
    by_cases h6 : v < 6
    · rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · exact hO_hit (0, 1, 4) (by simp [O, outerAnnulusTris_eq]) (Or.inl rfl)
      · exact hO_hit (0, 1, 4) (by simp [O, outerAnnulusTris_eq]) (Or.inr (Or.inl rfl))
      · exact hO_hit (1, 2, 5) (by simp [O, outerAnnulusTris_eq]) (Or.inr (Or.inl rfl))
      · exact hO_hit (2, 0, 3) (by simp [O, outerAnnulusTris_eq]) (Or.inr (Or.inr rfl))
      · exact hO_hit (0, 1, 4) (by simp [O, outerAnnulusTris_eq]) (Or.inr (Or.inr rfl))
      · exact hO_hit (1, 2, 5) (by simp [O, outerAnnulusTris_eq]) (Or.inr (Or.inr rfl))
    · by_cases hB' : v < 6 + p
      · set j := v - 6
        have hj1 : j + 1 < (projBotChain p).length := by simp [projBotChain_eq]; omega
        have hmem : (0, (projBotChain p)[j + 1]'hj1, (projBotChain p)[j]'(by omega)) ∈ O := by
          simp only [O, outerAnnulusTris_eq, List.mem_append]
          left; left; left; rw [stripTris_mem_iff]; exact ⟨j, hj1, rfl⟩
        have hget : (projBotChain p)[j + 1]'hj1 = v := by
          simp only [projBotChain_eq]
          rw [List.getElem_append_left (by simp; omega), List.getElem_cons_succ,
            List.getElem_map, List.getElem_range]; omega
        exact hO_hit _ hmem (Or.inr (Or.inl hget))
      · by_cases hH' : v < 6 + p + q'
        · set m := v - (6 + p)
          have hm1 : m + 1 < (projHypChain p q').length := by simp [projHypChain_eq]; omega
          have hmem : (1, (projHypChain p q')[m + 1]'hm1,
              (projHypChain p q')[m]'(by omega)) ∈ O := by
            simp only [O, outerAnnulusTris_eq, List.mem_append]
            left; right; rw [stripTris_mem_iff]; exact ⟨m, hm1, rfl⟩
          have hget : (projHypChain p q')[m + 1]'hm1 = v := by
            simp only [projHypChain_eq]
            rw [List.getElem_append_left (by simp; omega), List.getElem_cons_succ,
              List.getElem_map, List.getElem_range]; omega
          exact hO_hit _ hmem (Or.inr (Or.inl hget))
        · obtain ⟨i, hi, hv_mem⟩ := hcomp_used v hv_lt (by omega)
          obtain ⟨t, ht_fan, htv⟩ := mem_fanTris_of_mem (hCG_poly i hi).1 hv_mem
          have ht_in : t ∈ cellTris.toList := by
            rw [hemit_1, List.mem_flatMap]
            exact ⟨i, List.mem_range.mpr (by rw [hpsz]; exact hi), ht_fan⟩
          obtain ⟨tid, htid, rfl⟩ := List.mem_iff_getElem.mp ht_in
          have htid' : tid < cellTris.size := by simpa using htid
          refine ⟨tid, by omega, ?_⟩
          rw [hall_get_lt tid htid', getElem!_pos cellTris tid htid']; exact htv
  have hP_tris : ∀ tid < allTris.size,
      let t := allTris[tid]!
      t.1 ∈ List.range V.size ∧ t.2.1 ∈ List.range V.size ∧ t.2.2 ∈ List.range V.size ∧
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
      0 < cross2D V[t.1]! V[t.2.1]! V[t.2.2]! := by
    intro tid htid
    by_cases hlt : tid < cellTris.size
    · have hcg := hcell_get tid hlt
      have hgi := hCG_poly (fMap tid).1 hcg.1
      have htf := hgi.2.2.1 cellTris[tid]! hcg.2.2.2
      dsimp only; rw [hall_get_lt tid hlt]
      exact ⟨List.mem_range.mpr (hgi.2.1 _ htf.1).1,
        List.mem_range.mpr (hgi.2.1 _ htf.2.1).1,
        List.mem_range.mpr (hgi.2.1 _ htf.2.2.1).1,
        htf.2.2.2.1, htf.2.2.2.2.1, htf.2.2.2.2.2.1, htf.2.2.2.2.2.2.1⟩
    · dsimp only; rw [hall_get_ge tid (by omega) htid]
      set t := O[tid - cellTris.size]'(by omega)
      have ht_mem : t ∈ O := List.getElem_mem _
      have hv := hO_verts_lt t ht_mem
      have hpos := hO_pos t ht_mem
      have hne1 : t.1 ≠ t.2.1 := fun h ↦ by rw [h] at hpos; simp only [cross2D_eq] at hpos; linarith
      have hne2 : t.2.1 ≠ t.2.2 :=
        fun h ↦ by rw [h] at hpos; simp only [cross2D_eq] at hpos; linarith
      have hne3 : t.2.2 ≠ t.1 := fun h ↦ by rw [h] at hpos; simp only [cross2D_eq] at hpos; linarith
      exact ⟨List.mem_range.mpr hv.1, List.mem_range.mpr hv.2.1, List.mem_range.mpr hv.2.2,
        hne1, hne2, hne3, hpos⟩
  have hP_disj : ∀ i₁ i₂, i₁ < allTris.size → i₂ < allTris.size → i₁ ≠ i₂ →
      OpenTri V[allTris[i₁]!.1]! V[allTris[i₁]!.2.1]! V[allTris[i₁]!.2.2]! ∩
      OpenTri V[allTris[i₂]!.1]! V[allTris[i₂]!.2.1]! V[allTris[i₂]!.2.2]! = ∅ := by
    intro i₁ i₂ h1 h2 hne
    have hcell_sub_delta : ∀ tid < cellTris.size, ∀ X,
        X ∈ OpenTri V[cellTris[tid]!.1]! V[cellTris[tid]!.2.1]! V[cellTris[tid]!.2.2]! →
        X ∈ OpenTri (0, 0) (1, 0) (0, 1) := by
      intro tid htid X hX
      have hcg := hcell_get tid htid
      have hgi := hCG_poly (fMap tid).1 hcg.1
      have htf := hgi.2.2.1 cellTris[tid]! hcg.2.2.2
      exact openTri_subset_openDelta (hgi.2.1 _ htf.1).2 (hgi.2.1 _ htf.2.1).2
        (hgi.2.1 _ htf.2.2.1).2 htf.2.2.2.2.2.2.1 hX
    by_cases hc1 : i₁ < cellTris.size <;> by_cases hc2 : i₂ < cellTris.size
    · rw [hall_get_lt i₁ hc1, hall_get_lt i₂ hc2]
      have hg1 := hcell_get i₁ hc1; have hg2 := hcell_get i₂ hc2
      by_cases hsame : (fMap i₁).1 = (fMap i₂).1
      · have hpos_ne : (fMap i₁).2 ≠ (fMap i₂).2 := fun hp ↦
          hne (hfMap_inj i₁ (by omega) i₂ (by omega) (Prod.ext hsame hp))
        have hgi := hCG_poly (fMap i₁).1 hg1.1
        rw [hg1.2.2.1, hg2.2.2.1, ← hsame]
        have hlt1 := hg1.2.1
        have hlt2 : (fMap i₂).2 < (fanTris polys[(fMap i₁).1]!).length := by
          rw [hsame]; exact hg2.2.1
        rw [getElem!_pos (fanTris polys[(fMap i₁).1]!) _ hlt1,
          getElem!_pos (fanTris polys[(fMap i₁).1]!) _ hlt2]
        exact hgi.2.2.2.1 (fMap i₁).2 (fMap i₂).2 hlt1 hlt2 hpos_ne
      · ext X; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hX1 hX2
        have hgi1 := hCG_poly (fMap i₁).1 hg1.1
        have hgi2 := hCG_poly (fMap i₂).1 hg2.1
        have hl1 := (hgi1.2.2.1 cellTris[i₁]! hg1.2.2.2).2.2.2.2.2.2.2 (fMap i₂).1 hg2.1
          (Ne.symm hsame) X hX1
        have hl2 := (hgi2.2.2.1 cellTris[i₂]! hg2.2.2.2).2.2.2.2.2.2.2 (fMap i₁).1 hg1.1
          hsame X hX2
        linarith
    · rw [hall_get_lt i₁ hc1, hall_get_ge i₂ (by omega) h2]
      ext X; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hX1 hX2
      exact hO_out _ (List.getElem_mem _) X ⟨hX2.1.le, hX2.2.1.le, hX2.2.2.le⟩
        (hcell_sub_delta i₁ hc1 X hX1)
    · rw [hall_get_ge i₁ (by omega) h1, hall_get_lt i₂ hc2]
      ext X; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hX1 hX2
      exact hO_out _ (List.getElem_mem _) X ⟨hX1.1.le, hX1.2.1.le, hX1.2.2.le⟩
        (hcell_sub_delta i₂ hc2 X hX2)
    · rw [hall_get_ge i₁ (by omega) h1, hall_get_ge i₂ (by omega) h2]
      exact hO_disj (i₁ - cellTris.size) (i₂ - cellTris.size) (by omega) (by omega) (by omega)
  have hP_cov : ∀ X ∈ ClosedTri V[0]! V[1]! V[2]!,
      ∃ tid < allTris.size,
        X ∈ ClosedTri V[allTris[tid]!.1]! V[allTris[tid]!.2.1]! V[allTris[tid]!.2.2]! := by
    intro X hX
    rw [hV0, hV1, hV2] at hX
    by_cases hopen : X ∈ OpenTri (0, 0) (1, 0) (0, 1)
    · have hne : (Finset.univ : Finset (Fin R.size)).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      obtain ⟨iStar, _, hmax⟩ :=
        Finset.exists_max_image (Finset.univ : Finset (Fin R.size))
          (fun m : Fin R.size ↦ ellMax A_top B_top R[m.1]! X) hne
      obtain ⟨t, ht_fan, hXt⟩ := (hCG_poly iStar.1 iStar.2).2.2.2.2 X hopen
        (fun m hm ↦ hmax ⟨m, hm⟩ (Finset.mem_univ _))
      have ht_in : t ∈ cellTris.toList := by
        rw [hemit_1, List.mem_flatMap]
        exact ⟨iStar.1, List.mem_range.mpr (by rw [hpsz]; exact iStar.2), ht_fan⟩
      obtain ⟨tid, htid, rfl⟩ := List.mem_iff_getElem.mp ht_in
      have htid' : tid < cellTris.size := by simpa using htid
      refine ⟨tid, by omega, ?_⟩
      rw [hall_get_lt tid htid', getElem!_pos cellTris tid htid']; exact hXt
    · obtain ⟨t, htO, hXt⟩ := hO_cov X hX hopen
      have htO' : t ∈ O := htO
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp htO'
      have hj_lt : cellTris.size + j < allTris.size := by omega
      refine ⟨cellTris.size + j, hj_lt, ?_⟩
      rw [hall_get_ge (cellTris.size + j) (by omega) hj_lt]; simpa using hXt
  have hP_euler : allTris.size = 2 * (List.range V.size).length - 5 :=
    planarTri_euler_count (P := { verts := V, active := List.range V.size, tris := allTris })
      hP_Ω List.nodup_range
      ⟨List.mem_range.mpr (by omega), List.mem_range.mpr (by omega),
        List.mem_range.mpr (by omega)⟩
      (fun u hu v hv h ↦ hV_inj u (List.mem_range.mp hu) v (List.mem_range.mp hv) h)
      hP_int hP_used hP_tris hP_disj hP_cov hP_bal
  refine ⟨by dsimp only; omega, by simpa using hP_Ω, List.nodup_range,
    fun _ h ↦ List.mem_range.mp h,
    ⟨List.mem_range.mpr (by omega), List.mem_range.mpr (by omega),
      List.mem_range.mpr (by omega)⟩,
    fun u hu v hv h ↦ hV_inj u (List.mem_range.mp hu) v (List.mem_range.mp hv) h,
    hP_int, hP_used, hP_euler, hP_tris, hP_disj, hP_cov, hP_bal⟩

/-- Helper proving `PlanarTri.Valid P` for the triangulation constructed by `buildProjTriM`. -/
private theorem buildProjTriM_valid {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    {twins : Array (Option (ℕ × ℕ))}
    (hHull : IsPerturbedLowerHull R tris)
    (hnoncol : ∃ i < R.size, ∃ j < R.size, ∃ l < R.size,
      cross2D (dual2D R[i]!) (dual2D R[j]!) (dual2D R[l]!) ≠ 0)
    (hf_in : ∀ f < fplus.size, fplus[f]! ∈ tris.toList)
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    (hf_mem : ∀ t ∈ tris.toList,
      0 < cross2D (dual2D R[t.1]!) (dual2D R[t.2.1]!) (dual2D R[t.2.2]!) →
      ∃ f < fplus.size, fplus[f]! = t)
    (hf_nodup : ∀ f₁ < fplus.size, ∀ f₂ < fplus.size, f₁ ≠ f₂ → ¬triCycEq fplus[f₁]! fplus[f₂]!)
    (htw : ∀ f < fplus.size, ∀ e < 3,
      (∀ f' e', twins[3 * f + e]! = some (f', e') ↔
        f' < fplus.size ∧ e' < 3 ∧
          triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1)) ∧
      (twins[3 * f + e]! = none ↔
        ∀ f' < fplus.size, ∀ e' < 3,
          triEdge fplus[f']! e' ≠ ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1))) :
    let cc := (buildCoplanarCompsM R fplus twins).ret
    let hc := (extractHullChainsM R.size fplus twins).ret
    let B_top := (computeBTopM R cc.compVerts).ret
    let hits := (computeUpperHitsM R hc.upper B_top).ret
    let A_top := (computeATopM R cc.compVerts hits).ret
    let hyp := (dedupLowerHypM R hc.lower).ret
    let V := (assembleVertsM A_top B_top R hc.upper hyp.1 cc.compVerts).ret
    let compOff := 6 + hc.upper.size + hyp.1.size
    let bt := (buildBdyTablesM R.size hc.upper hc.lower hyp.2).ret
    let polys := (buildAllCellPolysM R.size fplus.size compOff twins cc.compId hc.anyFace
      bt.1 bt.2).ret
    let em := (emitCellFanTrisM polys).ret
    let allTris := (appendOuterAnnulusM hc.upper.size hyp.1.size em.1).ret
    PlanarTri.Valid { verts := V, active := List.range V.size, tris := allTris } := by
  intro cc hc B_top hits A_top hyp V compOff bt polys em allTris
  have htw_fwd : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      f' < fplus.size ∧ e' < 3 ∧
      triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1) :=
    fun f hf e he f' e' h ↦ (htw f hf e he).1 f' e' |>.mp h
  have htw_symm : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      twins[3 * f' + e']! = some (f, e) := by
    intro f hf e he f' e' h
    have h1 := htw_fwd f hf e he f' e' h
    exact (htw f' h1.1 e' h1.2.1).1 f e |>.mpr ⟨hf, he, by rw [h1.2.2]⟩
  have hcc := buildCoplanarCompsM_spec R fplus twins hf_pos htw_fwd htw_symm
  have hPV := projVerts_valid hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  have hCG := cellPoly_geom_valid hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  have hEB := allCellPolys_edge_balance hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  dsimp only at hPV hCG hEB
  have hV := assembleVertsM_spec A_top B_top R hc.upper hyp.1 cc.compVerts
  set p := hc.upper.size
  set q' := hyp.1.size
  have hall := buildAllCellPolysM_time_ret R.size fplus.size compOff twins cc.compId hc.anyFace
    bt.1 bt.2
  dsimp only at hall
  have hemit := emitCellFanTrisM_spec polys
  have hann := appendOuterAnnulusM_spec p q' em.1
  have hO_spec := outerAnnulusTris_spec hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hV.2.2.2.2.2.1
    hV.2.2.2.2.2.2.1 hV.2.2.2.2.2.2.2.1 hPV.2.2.1 hPV.2.2.2.1 hPV.2.2.2.2.1 hPV.2.2.2.2.2.1
    hPV.2.2.2.2.2.2.1 hPV.2.2.2.2.2.2.2.1 (fun j hj ↦ (hPV.2.2.2.2.2.2.2.2.1 j hj).2)
    hPV.2.2.2.2.2.2.2.2.2.1 (fun j hj ↦ (hPV.2.2.2.2.2.2.2.2.2.2.1 j hj).2)
    hPV.2.2.2.2.2.2.2.2.2.2.2
  dsimp only at hO_spec
  have hV_ge : 6 + p + q' ≤ V.size := by rw [hV.2.1]; omega
  refine projTri_valid_core hHull.1 hV_ge hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hPV.1 hPV.2.1
    (fun v hv hvc ↦ by
      set c := v - compOff
      have hc_lt : c < cc.compVerts.size := by rw [hV.2.1] at hv; omega
      obtain ⟨f, hf, hcf⟩ := hcc.2.2.2.2.1 c hc_lt
      set i := (triEdge fplus[f]! 0).1
      have hi : i < R.size := (hHull.2.2.2.2.2.1 fplus[f]! (hf_in f hf)).1
      have hcgi := hCG i hi; rw [← hall.2.2 i hi] at hcgi
      refine ⟨i, hi, ?_⟩
      rw [show v = compOff + c by omega]
      exact hcgi.2.2.2.2.2.2.2.1 c hc_lt ⟨(⟨f, hf⟩, ⟨0, by omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hcf⟩)
    (fun t ht ↦ by
      simp only [outerAnnulusTris_eq, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at ht
      rcases ht with (((ht | rfl) | ht) | rfl | rfl | rfl)
      · rw [stripTris_mem_iff] at ht; obtain ⟨j, hj, rfl⟩ := ht
        have h1 := (hPV.2.2.2.2.2.2.2.2.1 j (by change j < (projBotChain p).length; omega)).1
        have h2 := (hPV.2.2.2.2.2.2.2.2.1 (j + 1) hj).1
        rw [getElem!_pos (projBotChain p) j (by omega)] at h1
        rw [getElem!_pos (projBotChain p) (j + 1) hj] at h2
        exact ⟨by dsimp only; omega, h2, h1⟩
      · dsimp only; exact ⟨by omega, by omega, by omega⟩
      · rw [stripTris_mem_iff] at ht; obtain ⟨j, hj, rfl⟩ := ht
        have h1 := (hPV.2.2.2.2.2.2.2.2.2.2.1 j
          (by change j < (projHypChain p q').length; omega)).1
        have h2 := (hPV.2.2.2.2.2.2.2.2.2.2.1 (j + 1) hj).1
        rw [getElem!_pos (projHypChain p q') j (by omega)] at h1
        rw [getElem!_pos (projHypChain p q') (j + 1) hj] at h2
        exact ⟨by dsimp only; omega, h2, h1⟩
      · dsimp only; exact ⟨by omega, by omega, by omega⟩
      · dsimp only; exact ⟨by omega, by omega, by omega⟩
      · dsimp only; exact ⟨by omega, by omega, by omega⟩)
    hO_spec.1 hO_spec.2.1 hO_spec.2.2.1 hO_spec.2.2.2 hall.2.1 hemit.2.1 hann.2
    (projTri_edgeBalanced_aux
      (fun Q hQ ↦ by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hQ
        have hi' : i < R.size := by rw [← hall.2.1]; simpa using hi
        have hgi := (hCG i hi').2.1
        rw [← hall.2.2 i hi', getElem!_pos polys i (by omega)] at hgi
        exact hgi)
      (congrArg trisDirectedEdges hemit.2.2.2) hann.2
      (outerAnnulusTris_edge_count_eq hPV.2.2.1 hPV.2.2.2.1 hPV.2.2.2.2.1
        hPV.2.2.2.2.2.1 hPV.2.2.2.2.2.2.1 hPV.2.2.2.2.2.2.2.1)
      hEB)
    (fun i hi ↦ by
      have hgi := hCG i hi; rw [← hall.2.2 i hi] at hgi
      exact ⟨hgi.2.1, fun v hv ↦ ⟨(hgi.2.2.2.1 v hv).1, (hgi.2.2.2.1 v hv).2.1⟩,
        hgi.2.2.2.2.1, hgi.2.2.2.2.2.1, hgi.2.2.2.2.2.2.1⟩)

/-- **Complete Verification of `buildProjTriM`**: produces a valid conforming `PlanarTri`
`P` with `P.active = List.range P.verts.size` and `P.verts.size ≤ 4 * R.size + 4` in deterministic
`O(R.size)` ticks (`≤ 100 * R.size + 30`), such that every cell triangle `tid < nCellTris` is
globally `ellMax`-optimal for site `triSite[tid]!` on its closed triangle and every outer-annulus
triangle `tid ≥ nCellTris` is disjoint from `OpenTri Δ₁`. -/
theorem buildProjTriM_spec {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    {twins : Array (Option (ℕ × ℕ))}
    (hHull : IsPerturbedLowerHull R tris)
    (hnoncol : ∃ i < R.size, ∃ j < R.size, ∃ l < R.size,
      cross2D (dual2D R[i]!) (dual2D R[j]!) (dual2D R[l]!) ≠ 0)
    (hf_in : ∀ f < fplus.size, fplus[f]! ∈ tris.toList)
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    (hf_mem : ∀ t ∈ tris.toList,
      0 < cross2D (dual2D R[t.1]!) (dual2D R[t.2.1]!) (dual2D R[t.2.2]!) →
      ∃ f < fplus.size, fplus[f]! = t)
    (hf_nodup : ∀ f₁ < fplus.size, ∀ f₂ < fplus.size, f₁ ≠ f₂ → ¬triCycEq fplus[f₁]! fplus[f₂]!)
    (hf_sz : fplus.size ≤ tris.size)
    (htw : ∀ f < fplus.size, ∀ e < 3,
      (∀ f' e', twins[3 * f + e]! = some (f', e') ↔
        f' < fplus.size ∧ e' < 3 ∧
          triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1)) ∧
      (twins[3 * f + e]! = none ↔
        ∀ f' < fplus.size, ∀ e' < 3,
          triEdge fplus[f']! e' ≠ ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1))) :
    let res := (buildProjTriM R fplus twins).ret
    let A_top := res.1
    let B_top := res.2.1
    let P := res.2.2.1
    let triSite := res.2.2.2.1
    let nCellTris := res.2.2.2.2
    (buildProjTriM R fplus twins).time ≤ 100 * R.size + 30 ∧
    P.Valid ∧
    P.active = List.range P.verts.size ∧
    P.verts.size ≤ 4 * R.size + 4 ∧
    P.verts[0]! = (-1, -1) ∧ P.verts[1]! = (3, -1) ∧ P.verts[2]! = (-1, 3) ∧
    R[R.size - 1]!.1 < A_top + 1 ∧ R[0]!.2 < B_top + 1 ∧
    nCellTris ≤ P.tris.size ∧
    triSite.size = nCellTris ∧
    (∀ tid < nCellTris,
      triSite[tid]! < R.size ∧
      ∀ X ∈ ClosedTri P.verts[P.tris[tid]!.1]! P.verts[P.tris[tid]!.2.1]!
          P.verts[P.tris[tid]!.2.2]!,
        ∀ m < R.size, ellMax A_top B_top R[m]! X ≤ ellMax A_top B_top R[triSite[tid]!]! X) ∧
    (∀ tid, nCellTris ≤ tid → tid < P.tris.size →
      ∀ X ∈ ClosedTri P.verts[P.tris[tid]!.1]! P.verts[P.tris[tid]!.2.1]!
          P.verts[P.tris[tid]!.2.2]!,
        X ∉ OpenTri (0, 0) (1, 0) (0, 1)) := by
  have hP_valid : (buildProjTriM R fplus twins).ret.2.2.1.Valid := by
    rw [buildProjTriM_ret_eq]
    exact buildProjTriM_valid hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  have htw_fwd : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      f' < fplus.size ∧ e' < 3 ∧
      triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1) :=
    fun f hf e he f' e' h ↦ (htw f hf e he).1 f' e' |>.mp h
  have htw_symm : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      twins[3 * f' + e']! = some (f, e) := by
    intro f hf e he f' e' h
    have h1 := htw_fwd f hf e he f' e' h
    exact (htw f' h1.1 e' h1.2.1).1 f e |>.mpr ⟨hf, he, by rw [h1.2.2]⟩
  have hcc := buildCoplanarCompsM_spec R fplus twins hf_pos htw_fwd htw_symm
  have hhc := extractHullChainsM_spec hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  have hbt_val := hullChains_bdy_tables_valid hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  have hPV := projVerts_valid hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  have hCG := cellPoly_geom_valid hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  dsimp only at hPV hCG
  set cc := (buildCoplanarCompsM R fplus twins).ret
  set hc := (extractHullChainsM R.size fplus twins).ret
  have hB := computeBTopM_spec R cc.compVerts
  set B_top := (computeBTopM R cc.compVerts).ret
  have hH := computeUpperHitsM_spec R hc.upper B_top
  set hits := (computeUpperHitsM R hc.upper B_top).ret
  have hA := computeATopM_spec R cc.compVerts hits
  set A_top := (computeATopM R cc.compVerts hits).ret
  have hD := dedupLowerHypM_spec hHull.2.1 hhc.2.2.2.2.2.2.2.1
    (fun j hj ↦ ⟨(hhc.2.2.2.2.2.2.2.2.2.2.2.1 j hj).1,
      (hhc.2.2.2.2.2.2.2.2.2.2.2.1 j hj).2.1⟩) hbt_val.2.2.2.2
  set hyp := (dedupLowerHypM R hc.lower).ret
  have hV := assembleVertsM_spec A_top B_top R hc.upper hyp.1 cc.compVerts
  set V := (assembleVertsM A_top B_top R hc.upper hyp.1 cc.compVerts).ret
  set p := hc.upper.size
  set q := hc.lower.size
  set q' := hyp.1.size
  set compOff := 6 + p + q'
  have hbt := buildBdyTablesM_spec (k := R.size) (upper := hc.upper) (lower := hc.lower)
    (lowerHypIdx := hyp.2)
    (fun j hj ↦ ⟨(hhc.2.2.2.2.2.1 j hj).2.1, by have := hhc.2.2.2.2.2.1 j hj; omega⟩)
    (fun j hj ↦ ⟨by have := hhc.2.2.2.2.2.2.2.2.2.2.2.1 j hj; omega,
      (hhc.2.2.2.2.2.2.2.2.2.2.2.1 j hj).2.1⟩)
    (fun j₁ h1 j₂ h2 h ↦ by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd h (ne_of_gt (hbt_val.1 j₁ j₂ hlt h2).1)
      · exact absurd h (ne_of_lt (hbt_val.1 j₂ j₁ hgt h1).1))
    (fun j₁ h1 j₂ h2 h ↦ by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd h (ne_of_gt (hbt_val.1 j₁ j₂ hlt h2).2)
      · exact absurd h (ne_of_lt (hbt_val.1 j₂ j₁ hgt h1).2))
    (fun j₁ h1 j₂ h2 h ↦ by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd h (ne_of_lt (hbt_val.2.1 j₁ j₂ hlt h2).1)
      · exact absurd h (ne_of_gt (hbt_val.2.1 j₂ j₁ hgt h1).1))
    (fun j₁ h1 j₂ h2 h ↦ by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd h (ne_of_lt (hbt_val.2.1 j₁ j₂ hlt h2).2)
      · exact absurd h (ne_of_gt (hbt_val.2.1 j₂ j₁ hgt h1).2))
    hbt_val.2.2.1 hbt_val.2.2.2.1
  set bt := (buildBdyTablesM R.size hc.upper hc.lower hyp.2).ret
  have hall := buildAllCellPolysM_time_ret R.size fplus.size compOff twins cc.compId hc.anyFace
    bt.1 bt.2
  dsimp only at hall
  set polys := (buildAllCellPolysM R.size fplus.size compOff twins cc.compId hc.anyFace
    bt.1 bt.2).ret
  have hemit := emitCellFanTrisM_spec polys
  set cellTris := (emitCellFanTrisM polys).ret.1
  set triSite := (emitCellFanTrisM polys).ret.2
  have hann := appendOuterAnnulusM_spec p q' cellTris
  set allTris := (appendOuterAnnulusM p q' cellTris).ret
  set O := outerAnnulusTris (projBotChain p) (projHypChain p q')
  have hk3 : 3 ≤ R.size := hHull.1
  have hf_le : fplus.size ≤ 2 * R.size := le_trans hf_sz hHull.2.2.1
  have hp_le : p ≤ R.size - 1 := hhc.2.2.1
  have hq_le : q ≤ R.size - 1 := hhc.2.2.2.2.2.2.2.2.1
  have hq'_le : q' ≤ q := hD.2.2.2.1
  have hV_sz : V.size ≤ 4 * R.size + 4 := by
    have := hV.2.1; have := hcc.2.2.1; omega
  obtain ⟨hlen_cs, fMap, hfMap, _⟩ := flatMap_fanTris_decomp polys polys.size le_rfl
  dsimp only at hlen_cs hfMap
  have hcell_len : cellTris.size =
      ((List.range polys.size).flatMap (fun i ↦ fanTris polys[i]!)).length := by
    rw [← Array.length_toList, hemit.2.1]
  have hts_sz : triSite.size = cellTris.size := by
    rw [← Array.length_toList, hemit.2.2.1, ← hlen_cs, ← hemit.2.1, Array.length_toList]
  have hall_sz : allTris.size = cellTris.size + O.length := by
    rw [← Array.length_toList, hann.2, List.length_append, Array.length_toList]
  have hall_get_lt : ∀ tid < cellTris.size, allTris[tid]! = cellTris[tid]! := fun tid htid ↦ by
    have hlt : tid < allTris.size := by omega
    rw [getElem!_pos allTris tid hlt, ← Array.getElem_toList (h := hlt),
      ← getElem!_pos allTris.toList tid (by simpa using hlt), hann.2,
      getElem!_pos (cellTris.toList ++ O) tid
        (by rw [List.length_append, Array.length_toList]; omega),
      List.getElem_append_left (by simpa using htid), Array.getElem_toList,
      getElem!_pos cellTris tid htid]
  have hall_get_ge : ∀ tid (h1 : cellTris.size ≤ tid) (h2 : tid < allTris.size),
      allTris[tid]! = O[tid - cellTris.size]'(by omega) := fun tid h1 h2 ↦ by
    rw [getElem!_pos allTris tid h2, ← Array.getElem_toList (h := h2),
      ← getElem!_pos allTris.toList tid (by simpa using h2), hann.2,
      getElem!_pos (cellTris.toList ++ O) tid
        (by rw [List.length_append, Array.length_toList]; omega),
      List.getElem_append_right (by simpa using h1)]
    simp only [Array.length_toList]
  have hO_spec := outerAnnulusTris_spec hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hV.2.2.2.2.2.1
    hV.2.2.2.2.2.2.1 hV.2.2.2.2.2.2.2.1 hPV.2.2.1 hPV.2.2.2.1 hPV.2.2.2.2.1 hPV.2.2.2.2.2.1
    hPV.2.2.2.2.2.2.1 hPV.2.2.2.2.2.2.2.1 (fun j hj ↦ (hPV.2.2.2.2.2.2.2.2.1 j hj).2)
    hPV.2.2.2.2.2.2.2.2.2.1 (fun j hj ↦ (hPV.2.2.2.2.2.2.2.2.2.2.1 j hj).2)
    hPV.2.2.2.2.2.2.2.2.2.2.2
  dsimp only at hO_spec
  have hcell_le : cellTris.size ≤ 2 * V.size := by
    have heul : allTris.size = 2 * V.size - 5 := by
      have h := hP_valid
      rw [buildProjTriM_ret_eq] at h
      have he := h.2.2.2.2.2.2.2.2.1
      simpa only [List.length_range] using he
    omega
  have hall_time_le : (buildAllCellPolysM R.size fplus.size compOff twins cc.compId hc.anyFace
      bt.1 bt.2).time ≤ 9 * fplus.size + 6 * R.size := by
    rw [hall.1]
    have hle_map : ∀ (L : List ℕ) (f g : ℕ → ℕ), (∀ x ∈ L, f x ≤ g x) →
        (L.map f).sum ≤ (L.map g).sum := by
      intro L f g hfg; induction L with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (hfg a List.mem_cons_self)
          (ih fun x hx ↦ hfg x (List.mem_cons_of_mem _ hx))
    have h1 := hle_map (List.range R.size)
      (fun i ↦
        (buildCellPolyM R.size fplus.size compOff twins cc.compId hc.anyFace bt.1 bt.2 i).time)
      (fun i ↦ 3 * (starSlots fplus i).card + 6)
      (fun i hi ↦ (hCG i (List.mem_range.mp hi)).1)
    have hsum_lin : ∀ k, ((List.range k).map fun i ↦ 3 * (starSlots fplus i).card + 6).sum =
        3 * ((List.range k).map fun i ↦ (starSlots fplus i).card).sum + 6 * k := by
      intro k; induction k with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, ih]; omega
    rw [hsum_lin R.size] at h1
    have hcards := sum_starSlots_card_le fplus R.size
    omega
  have htotal_time : (buildProjTriM R fplus twins).time ≤ 100 * R.size + 30 := by
    simp only [buildProjTriM, TimeM.time_bind, TimeM.time_pure]
    have t1 : (buildCoplanarCompsM R fplus twins).time ≤ 7 * fplus.size := hcc.1
    have t2 : (extractHullChainsM R.size fplus twins).time ≤ 6 * R.size + 4 * fplus.size := hhc.1
    have t3 : (computeBTopM R cc.compVerts).time = cc.compVerts.size + 1 := hB.1
    have t4 : (computeUpperHitsM R hc.upper B_top).time = p := hH.1
    have t5 : (computeATopM R cc.compVerts hits).time = cc.compVerts.size + hits.size + 1 := hA.1
    have t6 : (dedupLowerHypM R hc.lower).time = q := hD.1
    have t7 : (assembleVertsM A_top B_top R hc.upper hyp.1 cc.compVerts).time =
        compOff + cc.compVerts.size := hV.1
    have t8 : (buildBdyTablesM R.size hc.upper hc.lower hyp.2).time =
        2 * R.size + 2 * p + 2 * q := hbt.1
    have t9 := hall_time_le
    have t10 : (emitCellFanTrisM polys).time = polys.size + cellTris.size := hemit.1
    have t11 : (appendOuterAnnulusM p q' cellTris).time = 2 * (p + q' + 6) := hann.1
    have hcsz : cc.compVerts.size ≤ fplus.size := hcc.2.2.1
    have hhits : hits.size = p := hH.2.1
    have hpsz : polys.size = R.size := hall.2.1
    dsimp only [cc, hc, B_top, hits, A_top, hyp, V, p, q, q', compOff, bt, polys, cellTris] at *
    omega
  have hcell_le_all : cellTris.size ≤ allTris.size := by omega
  rw [buildProjTriM_ret_eq]
  refine ⟨htotal_time,
    buildProjTriM_valid hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw,
    rfl, hV_sz,
    hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1, hA.2.1, hB.2.1, hcell_le_all, hts_sz, ?_, ?_⟩
  · intro tid htid
    change tid < cellTris.size at htid
    have hm := hfMap tid (by omega)
    have hiR : (fMap tid).1 < R.size := by rw [← hall.2.1]; exact hm.1
    have hct : cellTris[tid]! = (fanTris polys[(fMap tid).1]!)[(fMap tid).2]! := by
      rw [getElem!_pos cellTris tid htid, ← Array.getElem_toList (h := htid),
        ← getElem!_pos cellTris.toList tid (by simpa using htid), hemit.2.1]
      exact hm.2.2.1
    have hts : triSite[tid]! = (fMap tid).1 := by
      have htid_ts : tid < triSite.size := by omega
      rw [getElem!_pos triSite tid htid_ts, ← Array.getElem_toList (h := htid_ts),
        ← getElem!_pos triSite.toList tid (by rw [Array.length_toList]; exact htid_ts), hemit.2.2.1]
      exact hm.2.2.2
    have hcmem : cellTris[tid]! ∈ fanTris polys[(fMap tid).1]! := by
      rw [hct, getElem!_pos (fanTris polys[(fMap tid).1]!) _ hm.2.1]; exact List.getElem_mem _
    have hgi := hCG (fMap tid).1 hiR; rw [← hall.2.2 _ hiR] at hgi
    have htf := hgi.2.2.2.2.1 cellTris[tid]! hcmem
    refine ⟨by rw [hts]; exact hiR, fun X hX m hm' ↦ ?_⟩
    rw [hts]
    change X ∈ ClosedTri V[allTris[tid]!.1]! V[allTris[tid]!.2.1]! V[allTris[tid]!.2.2]! at hX
    rw [hall_get_lt tid htid] at hX
    exact ellMax_le_on_closedTri htf.2.2.2.2.2.2.1 hX
      ((hgi.2.2.2.1 _ htf.1).2.2 m hm')
      ((hgi.2.2.2.1 _ htf.2.1).2.2 m hm')
      ((hgi.2.2.2.1 _ htf.2.2.1).2.2 m hm')
  · intro tid h1 h2 X hX
    change X ∈ ClosedTri V[allTris[tid]!.1]! V[allTris[tid]!.2.1]! V[allTris[tid]!.2.2]! at hX
    rw [hall_get_ge tid h1 h2] at hX
    exact hO_spec.2.1 _ (List.getElem_mem _) X hX

/-! ### Section 4: `MaxRigidStruct` — `O(k)` build & `O(log k)` query -/

/-- Rigid-subset maximization data structure supporting `O(log k)` worst-case deterministic queries
of `argmax_{r ∈ R} (r.1 - a)(r.2 - b)` for all `(a, b)` with `a ≤ r.1` and `b ≤ r.2`. -/
inductive MaxRigidStruct where
  /-- Small maximal chain (`k < 3`): direct comparison over `≤ 2` sites. -/
  | small (R : Array Point2D) (orig : Array Point2D)
  /-- Collinear maximal chain (`k ≥ 3`): `O(log k)` binary search (`collinearMaxSearchM`). -/
  | collinear (R : Array Point2D) (orig : Array Point2D)
  /-- Non-collinear maximal chain (`k ≥ 3`): projective triangulation + Kirkpatrick DAG. -/
  | general (orig : Array Point2D) (A_top B_top : ℝ) (dag : KirkpatrickDAG) (triSite : Array ℕ)

/-- Build `MaxRigidStruct` from a maximal chain `R` (with parallel original points `orig`) and its
perturbed lower-hull triangulation `tris` in deterministic `O(R.size)` ticks. -/
noncomputable def buildMaxRigidFromTriM (R orig : Array Point2D) (tris : Array (ℕ × ℕ × ℕ)) :
    TimeM ℕ MaxRigidStruct := do
  if R.size < 3 then
    pure (.small R orig)
  else
    let isCol ← isCollinearChainM R
    if isCol then
      pure (.collinear R orig)
    else
      let fplus ← filterTypeFPlusM R tris
      let twins ← buildHalfEdgeTwinsM R.size fplus
      let (A_top, B_top, P, triSite, _) ← buildProjTriM R fplus twins
      let dag ← buildKirkpatrickM P
      pure (.general orig A_top B_top dag triSite)

/-- Deterministic `O(log k)` worst-case query returning an original point maximizing
`(r.1 - a) * (r.2 - b)` over all `r ∈ R`. -/
noncomputable def queryMaxRigidM (ds : MaxRigidStruct) (a b : ℝ) : TimeM ℕ Point2D :=
  match ds with
  | .small R orig => do
    TimeM.tick 1
    if 2 ≤ R.size then
      if diagramFn R[0]! (a, b) ≤ diagramFn R[1]! (a, b) then pure orig[1]! else pure orig[0]!
    else
      pure orig[0]!
  | .collinear R orig => do
    let idx ← collinearMaxSearchM R a b
    pure orig[idx]!
  | .general orig A_top B_top dag triSite => do
    let tid ← queryKirkpatrickM dag (projQ A_top B_top (a, b))
    pure orig[triSite[tid]!]!

/-- **Complete Verification of `buildMaxRigidFromTriM` and `queryMaxRigidM`**:
Given any nonempty maximal chain `R` (`orig.size = R.size`) and (when `3 ≤ R.size`) a valid
perturbed lower-hull triangulation `IsPerturbedLowerHull R tris`, `buildMaxRigidFromTriM` runs in
`≤ 50000 * R.size + 50000` ticks and produces `ds : MaxRigidStruct` such that for every
query `(a, b)` with `a ≤ R[m]!.1 ∧ b ≤ R[m]!.2` for all `m < R.size`, `queryMaxRigidM ds a b` runs
in deterministic `≤ 350 * Nat.log 2 R.size + 1500` ticks and returns `orig[i*]!` for an index
`i* < R.size` maximizing `shiftedProduct a b R[m]!` over all `m < R.size`. -/
theorem buildMaxRigidFromTriM_spec {R orig : Array Point2D} {tris : Array (ℕ × ℕ × ℕ)}
    (hpos : 0 < R.size) (horig : orig.size = R.size)
    (hchain : IsMaximalChain R.toList)
    (hHull_of_ge3 : 3 ≤ R.size → IsPerturbedLowerHull R tris) :
    let ds := (buildMaxRigidFromTriM R orig tris).ret
    (buildMaxRigidFromTriM R orig tris).time ≤ 50000 * R.size + 50000 ∧
    ∀ (a b : ℝ), (∀ m < R.size, a ≤ R[m]!.1 ∧ b ≤ R[m]!.2) →
      (queryMaxRigidM ds a b).time ≤ 350 * Nat.log 2 R.size + 1500 ∧
      ∃ iStar < R.size,
        (queryMaxRigidM ds a b).ret = orig[iStar]! ∧
        ∀ m < R.size, shiftedProduct a b R[m]! ≤ shiftedProduct a b R[iStar]! := by
  by_cases hlt3 : R.size < 3
  · simp only [buildMaxRigidFromTriM, hlt3, ↓reduceIte, TimeM.time_pure, TimeM.ret_pure]
    refine ⟨by omega, fun a b _ ↦ ?_⟩
    simp only [queryMaxRigidM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
    by_cases h2 : 2 ≤ R.size
    · have hsz2 : R.size = 2 := by omega
      simp only [h2, ↓reduceIte]
      split_ifs with hle
      · simp only [TimeM.time_pure, TimeM.ret_pure]
        refine ⟨by omega, 1, by omega, rfl, fun m hm ↦ ?_⟩
        rw [shiftedProduct_le_iff_diagramFn]
        rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
        · exact hle
        · exact le_rfl
      · simp only [TimeM.time_pure, TimeM.ret_pure]
        refine ⟨by omega, 0, by omega, rfl, fun m hm ↦ ?_⟩
        rw [shiftedProduct_le_iff_diagramFn]
        rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
        · exact le_rfl
        · exact (lt_of_not_ge hle).le
    · have hsz1 : R.size = 1 := by omega
      simp only [h2, ↓reduceIte, TimeM.time_pure, TimeM.ret_pure]
      refine ⟨by omega, 0, by omega, rfl, fun m hm ↦ ?_⟩
      have hm0 : m = 0 := by omega
      subst hm0; exact le_rfl
  · have hge3 : 3 ≤ R.size := by omega
    have hHull := hHull_of_ge3 hge3
    have hcol_sp := isCollinearChainM_spec R
    simp only [buildMaxRigidFromTriM, hlt3, ↓reduceIte, TimeM.time_bind, TimeM.ret_bind]
    by_cases hcol : (isCollinearChainM R).ret = true
    · simp only [hcol, ↓reduceIte, TimeM.time_pure, TimeM.ret_pure]
      refine ⟨by have := hcol_sp.1; omega, fun a b _ ↦ ?_⟩
      have hall_col := hcol_sp.2.mp hcol
      have hsrch := collinearMaxSearchM_spec hpos hchain hall_col a b
      simp only [queryMaxRigidM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, add_zero]
      refine ⟨by omega, (collinearMaxSearchM R a b).ret, hsrch.2.1, rfl, fun m hm ↦ ?_⟩
      rw [shiftedProduct_le_iff_diagramFn]
      exact hsrch.2.2 m hm
    · have hcol_f : (isCollinearChainM R).ret = false := Bool.eq_false_iff.mpr hcol
      have hnoncol : ∃ i < R.size, ∃ j < R.size, ∃ l < R.size,
          cross2D (dual2D R[i]!) (dual2D R[j]!) (dual2D R[l]!) ≠ 0 := by
        have hnot : ¬∀ i < R.size,
            cross2D (dual2D R[0]!) (dual2D R[R.size - 1]!) (dual2D R[i]!) = 0 := fun hall ↦
          hcol (hcol_sp.2.mpr hall)
        push Not at hnot
        obtain ⟨l, hl, hne⟩ := hnot
        exact ⟨0, by omega, R.size - 1, by omega, l, hl, hne⟩
      have hfsp := filterTypeFPlusM_spec R tris hHull
      set fplus := (filterTypeFPlusM R tris).ret
      have hf_in : ∀ f < fplus.size, fplus[f]! ∈ tris.toList := fun f hf ↦ by
        have hm : fplus[f]! ∈ fplus.toList := by
          rw [getElem!_pos fplus f hf]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hf)
        exact (hfsp.2.2.1 fplus[f]!).mp hm |>.1
      have hf_pos : ∀ f < fplus.size,
          0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!)
            (dual2D R[fplus[f]!.2.2]!) := fun f hf ↦ by
        have hm : fplus[f]! ∈ fplus.toList := by
          rw [getElem!_pos fplus f hf]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hf)
        exact (hfsp.2.2.1 fplus[f]!).mp hm |>.2
      have hf_mem : ∀ t ∈ tris.toList,
          0 < cross2D (dual2D R[t.1]!) (dual2D R[t.2.1]!) (dual2D R[t.2.2]!) →
          ∃ f < fplus.size, fplus[f]! = t := fun t ht hp ↦ by
        have hm := (hfsp.2.2.1 t).mpr ⟨ht, hp⟩
        obtain ⟨f, hf, hfeq⟩ := List.mem_iff_getElem.mp hm
        exact ⟨f, by simpa using hf, by rw [getElem!_pos fplus f (by simpa using hf)]; exact hfeq⟩
      have hf_bnd : ∀ f < fplus.size, fplus[f]!.1 < R.size ∧ fplus[f]!.2.1 < R.size ∧
          fplus[f]!.2.2 < R.size ∧ fplus[f]!.1 ≠ fplus[f]!.2.1 ∧
          fplus[f]!.2.1 ≠ fplus[f]!.2.2 ∧ fplus[f]!.2.2 ≠ fplus[f]!.1 := fun f hf ↦ by
        have h := hHull.2.2.2.2.2.1 fplus[f]! (hf_in f hf)
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
      have htw_sp := buildHalfEdgeTwinsM_spec R.size fplus hf_bnd
        (fplus_dirEdge_unique hHull hf_in hf_pos hfsp.2.2.2)
      set twins := (buildHalfEdgeTwinsM R.size fplus).ret
      have hproj := buildProjTriM_spec hHull hnoncol hf_in hf_pos hf_mem hfsp.2.2.2 hfsp.2.1
        htw_sp.2.2
      set resP := (buildProjTriM R fplus twins).ret
      set A_top := resP.1; set B_top := resP.2.1; set P := resP.2.2.1
      set triSite := resP.2.2.2.1; set nCellTris := resP.2.2.2.2
      have hkp := buildKirkpatrickM_spec hproj.2.1 hproj.2.2.1
      set dag := (buildKirkpatrickM P).ret
      simp only [hcol_f, Bool.false_eq_true, ↓reduceIte, TimeM.time_bind, TimeM.ret_bind,
        TimeM.time_pure, TimeM.ret_pure, add_zero]
      have htime_all : (isCollinearChainM R).time + (filterTypeFPlusM R tris).time +
          (buildHalfEdgeTwinsM R.size fplus).time + (buildProjTriM R fplus twins).time +
          (buildKirkpatrickM P).time ≤ 50000 * R.size + 50000 := by
        have t1 : (isCollinearChainM R).time = R.size := hcol_sp.1
        have t2 : (filterTypeFPlusM R tris).time = tris.size := hfsp.1
        have t3 : (buildHalfEdgeTwinsM R.size fplus).time ≤ 4 * R.size + 12 * fplus.size :=
          htw_sp.1
        have t4 : (buildProjTriM R fplus twins).time ≤ 100 * R.size + 30 := hproj.1
        have t5 : (buildKirkpatrickM P).time ≤ 12000 * P.verts.size + 1 := hkp.1
        have hs1 : tris.size ≤ 2 * R.size := hHull.2.2.1
        have hs2 : fplus.size ≤ tris.size := hfsp.2.1
        have hs3 : P.verts.size ≤ 4 * R.size + 4 := hproj.2.2.2.1
        omega
      have htime_goal : (isCollinearChainM R).time +
          ((filterTypeFPlusM R tris).time +
            ((buildHalfEdgeTwinsM R.size fplus).time +
              ((buildProjTriM R fplus twins).time + (buildKirkpatrickM P).time))) ≤
          50000 * R.size + 50000 := by omega
      refine ⟨htime_goal, fun a b hbd ↦ ?_⟩
      have ha_lt : a < A_top + 1 :=
        lt_of_le_of_lt (hbd (R.size - 1) (by omega)).1 hproj.2.2.2.2.2.2.2.1
      have hb_lt : b < B_top + 1 :=
        lt_of_le_of_lt (hbd 0 (by omega)).2 hproj.2.2.2.2.2.2.2.2.1
      have hq_open : projQ A_top B_top (a, b) ∈ OpenTri (0, 0) (1, 0) (0, 1) :=
        projQ_mem_openDelta_lt ha_lt hb_lt
      have hq_cl : projQ A_top B_top (a, b) ∈ ClosedTri (0, 0) (1, 0) (0, 1) :=
        ⟨hq_open.1.le, hq_open.2.1.le, hq_open.2.2.le⟩
      have hq_Ω : projQ A_top B_top (a, b) ∈ ClosedTri P.verts[0]! P.verts[1]! P.verts[2]! := by
        rw [hproj.2.2.2.2.1, hproj.2.2.2.2.2.1, hproj.2.2.2.2.2.2.1]
        have ho := closedDelta_subset_openOmega hq_cl
        exact ⟨ho.1.le, ho.2.1.le, ho.2.2.le⟩
      have hq_kp := hkp.2.2.2 (projQ A_top B_top (a, b)) hq_Ω
      set tid := (queryKirkpatrickM dag (projQ A_top B_top (a, b))).ret
      have htid_cell : tid < nCellTris := by
        by_contra hge
        exact hproj.2.2.2.2.2.2.2.2.2.2.2.2 tid (by omega) hq_kp.2.1 _ hq_kp.2.2 hq_open
      have hopt := hproj.2.2.2.2.2.2.2.2.2.2.2.1 tid htid_cell
      have hlog_le : Nat.log 2 P.verts.size ≤ Nat.log 2 R.size + 3 := by
        have hPsz : P.verts.size ≤ 4 * R.size + 4 := hproj.2.2.2.1
        have hle8 : P.verts.size ≤ 8 * R.size := by omega
        have h1 : Nat.log 2 P.verts.size ≤ Nat.log 2 (8 * R.size) := Nat.log_mono_right hle8
        have h2 : Nat.log 2 (8 * R.size) = Nat.log 2 R.size + 3 := by
          rw [show 8 * R.size = R.size * 2 * 2 * 2 by ring,
            Nat.log_mul_base (by omega) (by omega),
            Nat.log_mul_base (by omega) (by omega),
            Nat.log_mul_base (by omega) (by omega)]
        omega
      have hq_t : (queryKirkpatrickM dag (projQ A_top B_top (a, b))).time ≤
          350 * Nat.log 2 R.size + 1500 := by
        have ht : (queryKirkpatrickM dag (projQ A_top B_top (a, b))).time ≤
            350 * Nat.log 2 P.verts.size + 360 := hq_kp.1
        omega
      change (queryMaxRigidM (.general orig A_top B_top dag triSite) a b).time ≤
          350 * Nat.log 2 R.size + 1500 ∧
        ∃ iStar < R.size,
          (queryMaxRigidM (.general orig A_top B_top dag triSite) a b).ret = orig[iStar]! ∧
          ∀ m < R.size, shiftedProduct a b R[m]! ≤ shiftedProduct a b R[iStar]!
      simp only [queryMaxRigidM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure,
        TimeM.ret_pure, add_zero]
      refine ⟨hq_t, triSite[tid]!, hopt.1, rfl, fun m hm ↦ ?_⟩
      rw [shiftedProduct_le_iff_diagramFn]
      have hden : 0 < projDenom A_top B_top (a, b) := projDenom_pos ha_lt hb_lt.le
      have hsub := ellMax_sub_eq_diagramFn_sub (A := A_top) (B := B_top)
        R[m]! R[triSite[tid]!]! (a, b) hden.ne'
      have hel := hopt.2 (projQ A_top B_top (a, b)) hq_kp.2.2 m hm
      nlinarith

end

end Papers.arxiv_2007_08123
