module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.MaxDualTwins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Coplanar Component Merging on Type F+ Dual Triangulations

Given the Type F+ triangulation `fplus` (`MaxDualTri.lean`) and its half-edge twin table `twins`
(`MaxDualTwins.lean`) for a non-collinear maximal chain `R`:

* `buildCoplanarCompsM`: deterministic `O(k)` iterative DFS partitioning `fplus` into connected
  components of coplanar Type F+ faces (`(orientMax ...).1 = 0`), assigning each component a
  canonical index `cid < compVerts.size` and its exact unperturbed dual vertex `dualVert`.

## Main definitions
* `CoplanarComps`: component IDs `compId : Array ℕ` and dual vertices `compVerts : Array Point2D`.
* `triDualVert`, `CoplanarAdj`: unperturbed dual vertex and coplanar twin adjacency predicate.
* `buildCoplanarCompsM`: deterministic `O(fplus.size)` coplanar-component DFS.

## Main results
* `dualVert_eq_of_coplanarAdj`, `coplanarAdj_of_dualVert_eq`: equivalence between `CoplanarAdj`
  and `dualVert` equality across twin Type F+ half-edges.
* `buildCoplanarCompsM_spec`: `≤ 7 * fplus.size` runtime, exact `dualVert` agreement, surjectivity
  onto `compVerts`, and invariance across `CoplanarAdj`.
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-- Output of merging coplanar Type F+ faces sharing the same unperturbed dual vertex. -/
structure CoplanarComps where
  /-- Component index `compId[f] < compVerts.size` for each Type F+ face `f < fplus.size`. -/
  compId : Array ℕ
  /-- Exact unperturbed dual vertex `compVerts[c]` for each component `c`. -/
  compVerts : Array Point2D

/-- Unperturbed dual vertex of a triangle triple `t` on maximal chain `R`. -/
@[expose] noncomputable def triDualVert (R : Array Point2D) (t : ℕ × ℕ × ℕ) : Point2D :=
  dualVert R[t.1]! R[t.2.1]! R[t.2.2]!

/-- Formula for `triDualVert R t`. -/
theorem triDualVert_eq (R : Array Point2D) (t : ℕ × ℕ × ℕ) :
    triDualVert R t = dualVert R[t.1]! R[t.2.1]! R[t.2.2]! := rfl

/-- Coplanarity predicate between two Type F+ faces `f` and `f'` across twin edge `(e, e')`. -/
@[expose] def CoplanarAdj (R : Array Point2D) (fplus : Array (ℕ × ℕ × ℕ))
    (twins : Array (Option (ℕ × ℕ))) (f f' : ℕ) : Prop :=
  ∃ e < 3, ∃ e' < 3,
    twins[3 * f + e]! = some (f', e') ∧
    (orientMax R[fplus[f]!.1]! R[fplus[f]!.2.1]! R[fplus[f]!.2.2]!
      R[triOpp fplus[f']! e']!).1 = 0

/-- Helper: inspect one half-edge `e` of face `f` and enqueue an unvisited coplanar twin. -/
private noncomputable def visitEdgeCoplanar (R : Array Point2D) (fplus : Array (ℕ × ℕ × ℕ))
    (twins : Array (Option (ℕ × ℕ))) (cid f e : ℕ)
    (st : List ℕ) (comp : Array (Option ℕ)) : List ℕ × Array (Option ℕ) :=
  match twins[3 * f + e]! with
  | none => (st, comp)
  | some (f', e') =>
    let t := fplus[f]!
    if comp[f']!.isNone &&
        decide ((orientMax R[t.1]! R[t.2.1]! R[t.2.2]! R[triOpp fplus[f']! e']!).1 = 0) then
      (f' :: st, comp.set! f' (some cid))
    else
      (st, comp)

/-- Fuel-threaded iterative DFS labeling a single coplanar component in `4` ticks per face. -/
private noncomputable def dfsCompM (R : Array Point2D) (fplus : Array (ℕ × ℕ × ℕ))
    (twins : Array (Option (ℕ × ℕ))) (cid : ℕ) :
    ℕ → List ℕ → Array (Option ℕ) → TimeM ℕ (ℕ × Array (Option ℕ))
  | 0, _, comp => pure (0, comp)
  | fuel + 1, [], comp => pure (fuel + 1, comp)
  | fuel + 1, f :: st, comp => do
    TimeM.tick 4
    let (st1, comp1) := visitEdgeCoplanar R fplus twins cid f 0 st comp
    let (st2, comp2) := visitEdgeCoplanar R fplus twins cid f 1 st1 comp1
    let (st3, comp3) := visitEdgeCoplanar R fplus twins cid f 2 st2 comp2
    dfsCompM R fplus twins cid fuel st3 comp3

private def mkNoneArrM (n : ℕ) : TimeM ℕ (Array (Option ℕ)) :=
  let rec loop : ℕ → Array (Option ℕ) → TimeM ℕ (Array (Option ℕ))
    | 0, acc => pure acc
    | k + 1, acc => do TimeM.tick 1; loop k (acc.push none)
  loop n #[]

private def unwrapCompArrM (comp : Array (Option ℕ)) : TimeM ℕ (Array ℕ) :=
  let rec loop : ℕ → Array ℕ → TimeM ℕ (Array ℕ)
    | 0, acc => pure acc
    | k + 1, acc => do
      TimeM.tick 1
      let i := comp.size - 1 - k
      loop k (acc.push (comp[i]!.getD 0))
  loop comp.size #[]

/-- Outer loop launching `dfsCompM` from each unlabeled face `f < fplus.size`. -/
private noncomputable def buildCoplanarLoopM (R : Array Point2D) (fplus : Array (ℕ × ℕ × ℕ))
    (twins : Array (Option (ℕ × ℕ))) :
    ℕ → ℕ → Array (Option ℕ) → Array Point2D → TimeM ℕ (Array (Option ℕ) × Array Point2D)
  | 0, _, comp, verts => pure (comp, verts)
  | r + 1, fuel, comp, verts => do
    TimeM.tick 1
    let f := fplus.size - 1 - r
    if comp[f]!.isNone then
      let cid := verts.size
      let verts' := verts.push (triDualVert R fplus[f]!)
      let comp0 := comp.set! f (some cid)
      let (fuel', comp') ← dfsCompM R fplus twins cid fuel [f] comp0
      buildCoplanarLoopM R fplus twins r fuel' comp' verts'
    else
      buildCoplanarLoopM R fplus twins r fuel comp verts

/-- Deterministic `O(fplus.size)` DFS merging all edge-connected coplanar Type F+ faces. -/
noncomputable def buildCoplanarCompsM (R : Array Point2D) (fplus : Array (ℕ × ℕ × ℕ))
    (twins : Array (Option (ℕ × ℕ))) : TimeM ℕ CoplanarComps := do
  let comp0 ← mkNoneArrM fplus.size
  let (compOpt, verts) ← buildCoplanarLoopM R fplus twins fplus.size fplus.size comp0 #[]
  let compId ← unwrapCompArrM compOpt
  pure { compId, compVerts := verts }

private theorem array_set!_get!_c {α : Type*} [Inhabited α] (a : Array α) (i j : ℕ) (v : α)
    (hj : j < a.size) :
    (a.set! i v)[j]! = if i = j then v else a[j]! := by
  have hsz : (a.set! i v).size = a.size := by simp [Array.set!]
  rw [getElem!_pos (a.set! i v) j (by omega)]
  simp only [Array.set!, Array.getElem_setIfInBounds (hj := hj)]
  by_cases heq : i = j
  · simp [heq]
  · simp only [heq, ↓reduceIte, getElem!_pos a j hj]

private def countNone (a : Array (Option ℕ)) : ℕ :=
  (a.toList.filter Option.isNone).length

private theorem countNone_set_some (a : Array (Option ℕ)) (idx cid : ℕ)
    (hidx : idx < a.size) (hnone : a[idx]! = none) :
    countNone (a.set! idx (some cid)) + 1 = countNone a := by
  have hlist : ∀ (L : List (Option ℕ)) (i : ℕ) (hi : i < L.length),
      L[i] = none →
      ((L.set i (some cid)).filter Option.isNone).length + 1 =
        (L.filter Option.isNone).length := by
    intro L; induction L with
    | nil => intro i hi _; simp at hi
    | cons hd tl ih =>
      intro i hi hget
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at hget
        subst hget; simp [List.set]
      | succ i' =>
        simp only [List.getElem_cons_succ] at hget
        have h := ih i' (by simpa using hi) hget
        simp only [List.set, List.filter_cons]
        cases hd <;> simp <;> omega
  have h1 : (a.set! idx (some cid)).toList = a.toList.set idx (some cid) := by
    rw [Array.set!, Array.toList_setIfInBounds]
  unfold countNone
  rw [h1]
  apply hlist a.toList idx (by simpa using hidx)
  rw [Array.getElem_toList, ← getElem!_pos a idx hidx]; exact hnone

private theorem countNone_mkNoneArrM (n : ℕ) :
    (mkNoneArrM n).time = n ∧
    (mkNoneArrM n).ret.size = n ∧
    countNone (mkNoneArrM n).ret = n ∧
    ∀ i < n, (mkNoneArrM n).ret[i]! = none := by
  have hloop : ∀ (k : ℕ) (acc : Array (Option ℕ)),
      (∀ i < acc.size, acc[i]! = none) → countNone acc = acc.size →
      (mkNoneArrM.loop k acc).time = k ∧
      (mkNoneArrM.loop k acc).ret.size = acc.size + k ∧
      countNone (mkNoneArrM.loop k acc).ret = acc.size + k ∧
      ∀ i < acc.size + k, (mkNoneArrM.loop k acc).ret[i]! = none := by
    intro k; induction k with
    | zero =>
      intro acc hacc hcn
      simp only [mkNoneArrM.loop, TimeM.time_pure, TimeM.ret_pure, add_zero]
      exact ⟨trivial, trivial, hcn, hacc⟩
    | succ k ih =>
      intro acc hacc hcn
      simp only [mkNoneArrM.loop, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
      have hpush : ∀ i < (acc.push none).size, (acc.push none)[i]! = none := by
        intro i hi
        rw [getElem!_pos (acc.push none) i hi]; rw [Array.size_push] at hi
        by_cases hlt : i < acc.size
        · rw [Array.getElem_push_lt hlt, ← getElem!_pos acc i hlt]; exact hacc i hlt
        · have heq : i = acc.size := by omega
          subst heq; exact Array.getElem_push_eq
      have hcn' : countNone (acc.push none) = (acc.push none).size := by
        unfold countNone; rw [Array.toList_push, List.filter_append]; simp [countNone] at hcn ⊢
        omega
      have hrec := ih (acc.push none) hpush hcn'
      rw [Array.size_push] at hrec
      exact ⟨by omega, by omega, by omega, fun i hi ↦ hrec.2.2.2 i (by omega)⟩
  simpa [mkNoneArrM] using hloop n #[] (fun _ h ↦ by simp at h) (by simp [countNone])

private theorem unwrapCompArrM_spec (comp : Array (Option ℕ)) :
    (unwrapCompArrM comp).time = comp.size ∧
    (unwrapCompArrM comp).ret.size = comp.size ∧
    ∀ i < comp.size, (unwrapCompArrM comp).ret[i]! = comp[i]!.getD 0 := by
  have hloop : ∀ (k : ℕ) (hk : k ≤ comp.size) (acc : Array ℕ),
      acc.size = comp.size - k →
      (∀ i < acc.size, acc[i]! = comp[i]!.getD 0) →
      (unwrapCompArrM.loop comp k acc).time = k ∧
      (unwrapCompArrM.loop comp k acc).ret.size = comp.size ∧
      ∀ i < comp.size, (unwrapCompArrM.loop comp k acc).ret[i]! = comp[i]!.getD 0 := by
    intro k; induction k with
    | zero =>
      intro _ acc hsz hacc
      simp only [unwrapCompArrM.loop, TimeM.time_pure, TimeM.ret_pure, Nat.sub_zero] at *
      exact ⟨trivial, hsz, fun i hi ↦ hacc i (by omega)⟩
    | succ k ih =>
      intro hk acc hsz hacc
      set i0 := comp.size - 1 - k
      simp only [unwrapCompArrM.loop, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
      have hacc' : ∀ i < (acc.push (comp[i0]!.getD 0)).size,
          (acc.push (comp[i0]!.getD 0))[i]! = comp[i]!.getD 0 := by
        intro i hi
        rw [getElem!_pos (acc.push _) i hi]; rw [Array.size_push] at hi
        by_cases hlt : i < acc.size
        · rw [Array.getElem_push_lt hlt, ← getElem!_pos acc i hlt]; exact hacc i hlt
        · have heq : i = acc.size := by omega
          subst heq; rw [Array.getElem_push_eq]; congr 2; omega
      have hrec := ih (by omega) (acc.push (comp[i0]!.getD 0))
        (by rw [Array.size_push]; omega) hacc'
      exact ⟨by have := hrec.1; dsimp only [i0] at this ⊢; omega, hrec.2⟩
  exact hloop comp.size le_rfl #[] (by simp) (fun _ h ↦ by simp at h)

/-- Cyclic rotation of a triangle triple so that edge `e` becomes edge `0`. -/
private def rotTri (t : ℕ × ℕ × ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (t.1, t.2.1, t.2.2)
  | 1 => (t.2.1, t.2.2, t.1)
  | _ => (t.2.2, t.1, t.2.1)

private theorem rotTri_props (R : Array Point2D) (t : ℕ × ℕ × ℕ) (e : ℕ) (he : e < 3) :
    let r := rotTri t e
    (r.1, r.2.1) = triEdge t e ∧
    r.2.2 = triOpp t e ∧
    dualVert R[r.1]! R[r.2.1]! R[r.2.2]! = dualVert R[t.1]! R[t.2.1]! R[t.2.2]! ∧
    cross2D (dual2D R[r.1]!) (dual2D R[r.2.1]!) (dual2D R[r.2.2]!) =
      cross2D (dual2D R[t.1]!) (dual2D R[t.2.1]!) (dual2D R[t.2.2]!) ∧
    ∀ w : Point2D, (orientMax R[r.1]! R[r.2.1]! R[r.2.2]! w).1 =
      (orientMax R[t.1]! R[t.2.1]! R[t.2.2]! w).1 := by
  have hcyc_or : ∀ x y z w : Point2D, (orientMax y z x w).1 = (orientMax x y z w).1 :=
    fun _ _ _ _ ↦ by simp only [orientMax_eq, det4Pt_eq]; ring
  rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl
  · exact ⟨rfl, rfl, rfl, rfl, fun _ ↦ rfl⟩
  · exact ⟨rfl, rfl, dualVert_cyc1 .., by simp only [rotTri]; rw [← cross2D_cyc],
      fun w ↦ by simp only [rotTri]; exact hcyc_or ..⟩
  · exact ⟨rfl, rfl, dualVert_cyc2 .., by simp only [rotTri]; rw [← cross2D_cyc, ← cross2D_cyc],
      fun w ↦ by simp only [rotTri]; rw [hcyc_or, hcyc_or]⟩

/-- Helper: cyclic equivalence of `(orientMax ...).1 = 0` with `dualVert` equality across twin
Type F+ edges. -/
theorem dualVert_eq_of_coplanarAdj {R : Array Point2D} {fplus : Array (ℕ × ℕ × ℕ)}
    {twins : Array (Option (ℕ × ℕ))}
    (hpos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    (htw : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      f' < fplus.size ∧ e' < 3 ∧
      triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1))
    {f f' : ℕ} (hf : f < fplus.size) (hadj : CoplanarAdj R fplus twins f f') :
    f' < fplus.size ∧ triDualVert R fplus[f]! = triDualVert R fplus[f']! := by
  obtain ⟨e, he, e', he', hteq, hor0⟩ := hadj
  have htw' := htw f hf e he f' e' hteq
  refine ⟨htw'.1, ?_⟩
  have hr1 := rotTri_props R fplus[f]! e he
  have hr2 := rotTri_props R fplus[f']! e' he'
  set r1 := rotTri fplus[f]! e
  set r2 := rotTri fplus[f']! e'
  have hmatch : r2.1 = r1.2.1 ∧ r2.2.1 = r1.1 := by
    have h := htw'.2.2
    rw [← hr1.1, ← hr2.1] at h
    simpa [Prod.mk.injEq] using h
  have hD1 : cross2D (dual2D R[r1.1]!) (dual2D R[r1.2.1]!) (dual2D R[r1.2.2]!) ≠ 0 := by
    rw [hr1.2.2.2.1]; exact ne_of_gt (hpos f hf)
  have hD2 : cross2D (dual2D R[r1.2.1]!) (dual2D R[r1.1]!) (dual2D R[r2.2.2]!) ≠ 0 := by
    rw [← hmatch.1, ← hmatch.2, hr2.2.2.2.1]; exact ne_of_gt (hpos f' htw'.1)
  have hor' : (orientMax R[r1.1]! R[r1.2.1]! R[r1.2.2]! R[r2.2.2]!).1 = 0 := by
    rw [hr1.2.2.2.2, hr2.2.1]; exact hor0
  dsimp only [triDualVert]
  rw [← hr1.2.2.1, ← hr2.2.2.1, hmatch.1, hmatch.2]
  exact (dualVert_eq_iff_orientMax_zero hD1 hD2).mpr hor'

/-- Converse: two twin Type F+ faces with equal `dualVert` satisfy `CoplanarAdj`. -/
theorem coplanarAdj_of_dualVert_eq {R : Array Point2D} {fplus : Array (ℕ × ℕ × ℕ)}
    {twins : Array (Option (ℕ × ℕ))}
    (hpos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    (htw : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      f' < fplus.size ∧ e' < 3 ∧
      triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1))
    {f f' e e' : ℕ} (hf : f < fplus.size) (he : e < 3)
    (hteq : twins[3 * f + e]! = some (f', e'))
    (hdv : triDualVert R fplus[f]! = triDualVert R fplus[f']!) :
    CoplanarAdj R fplus twins f f' := by
  have htw' := htw f hf e he f' e' hteq
  refine ⟨e, he, e', htw'.2.1, hteq, ?_⟩
  have hr1 := rotTri_props R fplus[f]! e he
  have hr2 := rotTri_props R fplus[f']! e' htw'.2.1
  set r1 := rotTri fplus[f]! e
  set r2 := rotTri fplus[f']! e'
  have hmatch : r2.1 = r1.2.1 ∧ r2.2.1 = r1.1 := by
    have h := htw'.2.2
    rw [← hr1.1, ← hr2.1] at h
    simpa [Prod.mk.injEq] using h
  have hD1 : cross2D (dual2D R[r1.1]!) (dual2D R[r1.2.1]!) (dual2D R[r1.2.2]!) ≠ 0 := by
    rw [hr1.2.2.2.1]; exact ne_of_gt (hpos f hf)
  have hD2 : cross2D (dual2D R[r1.2.1]!) (dual2D R[r1.1]!) (dual2D R[r2.2.2]!) ≠ 0 := by
    rw [← hmatch.1, ← hmatch.2, hr2.2.2.2.1]; exact ne_of_gt (hpos f' htw'.1)
  have hdv' : dualVert R[r1.1]! R[r1.2.1]! R[r1.2.2]! =
      dualVert R[r1.2.1]! R[r1.1]! R[r2.2.2]! := by
    rw [hr1.2.2.1, ← hmatch.1, ← hmatch.2, hr2.2.2.1]; exact hdv
  rw [← hr2.2.1, ← hr1.2.2.2.2]
  exact (dualVert_eq_iff_orientMax_zero hD1 hD2).mp hdv'

/-- **Specification of `buildCoplanarCompsM`**: runs in `≤ 7 * fplus.size` ticks, labels every
Type F+ face `f < fplus.size` with `compId[f]! < compVerts.size` matching `triDualVert R fplus[f]!`,
and assigns identical component IDs across every `CoplanarAdj` edge. -/
theorem buildCoplanarCompsM_spec (R : Array Point2D) (fplus : Array (ℕ × ℕ × ℕ))
    (twins : Array (Option (ℕ × ℕ)))
    (hpos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    (htw : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      f' < fplus.size ∧ e' < 3 ∧
      triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1))
    (htw_symm : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      twins[3 * f' + e']! = some (f, e)) :
    let res := (buildCoplanarCompsM R fplus twins).ret
    (buildCoplanarCompsM R fplus twins).time ≤ 7 * fplus.size ∧
    res.compId.size = fplus.size ∧
    res.compVerts.size ≤ fplus.size ∧
    (∀ f < fplus.size,
      res.compId[f]! < res.compVerts.size ∧
      res.compVerts[res.compId[f]!]! = triDualVert R fplus[f]!) ∧
    (∀ c < res.compVerts.size, ∃ f < fplus.size, res.compId[f]! = c) ∧
    (∀ f < fplus.size, ∀ f', CoplanarAdj R fplus twins f f' →
      res.compId[f]! = res.compId[f']!) := by
  have hvisit : ∀ (cid f e : ℕ) (st : List ℕ) (comp : Array (Option ℕ)) (q : Point2D),
      f < fplus.size → e < 3 → comp.size = fplus.size →
      triDualVert R fplus[f]! = q →
      (∀ x ∈ st, x < fplus.size ∧ comp[x]! = some cid) →
      (∀ x < fplus.size, ∀ c, comp[x]! = some c → c = cid → triDualVert R fplus[x]! = q) →
      let p := visitEdgeCoplanar R fplus twins cid f e st comp
      p.2.size = fplus.size ∧
      countNone p.2 + p.1.length = countNone comp + st.length ∧
      (∀ x < fplus.size, ∀ c, comp[x]! = some c → p.2[x]! = some c) ∧
      (∀ x < fplus.size, ∀ c, p.2[x]! = some c → comp[x]! = some c ∨ (c = cid ∧ comp[x]! = none)) ∧
      (∀ x ∈ p.1, x < fplus.size ∧ p.2[x]! = some cid) ∧
      (∀ x ∈ st, x ∈ p.1) ∧
      (∀ x < fplus.size, comp[x]! = none → p.2[x]! = some cid → x ∈ p.1) ∧
      (∀ x < fplus.size, ∀ c, p.2[x]! = some c → c = cid → triDualVert R fplus[x]! = q) ∧
      (∀ f' e', twins[3 * f + e]! = some (f', e') →
        (orientMax R[fplus[f]!.1]! R[fplus[f]!.2.1]! R[fplus[f]!.2.2]!
          R[triOpp fplus[f']! e']!).1 = 0 →
        p.2[f']!.isSome = true ∧ (comp[f']! = none → f' ∈ p.1 ∧ p.2[f']! = some cid)) := by
    intro cid f e st comp q hf he hsz hfq hst hdv
    dsimp only [visitEdgeCoplanar]
    cases hteq : twins[3 * f + e]! with
    | none =>
      refine ⟨hsz, rfl, fun _ _ _ h ↦ h, fun _ _ _ h ↦ Or.inl h, hst, fun _ h ↦ h,
        fun _ _ h1 h2 ↦ by rw [h1] at h2; simp at h2, hdv, fun _ _ h ↦ by simp at h⟩
    | some fe' =>
      rcases fe' with ⟨f', e'⟩
      have htw' := htw f hf e he f' e' hteq
      dsimp only
      split_ifs with hcond
      · rw [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at hcond
        have hadj : CoplanarAdj R fplus twins f f' := ⟨e, he, e', htw'.2.1, hteq, hcond.2⟩
        have hdv' := (dualVert_eq_of_coplanarAdj hpos htw hf hadj).2
        have hcn := countNone_set_some comp f' cid (by omega) hcond.1
        refine ⟨by simp [hsz], by simp only [List.length_cons]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx c hxc
          rw [array_set!_get!_c comp f' x (some cid) (by omega)]
          split_ifs with heq
          · subst heq; rw [hcond.1] at hxc; simp at hxc
          · exact hxc
        · intro x hx c hxc
          rw [array_set!_get!_c comp f' x (some cid) (by omega)] at hxc
          split_ifs at hxc with heq
          · subst heq; simp only [Option.some.injEq] at hxc; exact Or.inr ⟨hxc.symm, hcond.1⟩
          · exact Or.inl hxc
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxs
          · refine ⟨htw'.1, ?_⟩
            rw [array_set!_get!_c comp x x (some cid) (by omega)]; simp
          · have hxlt := (hst x hxs).1
            refine ⟨hxlt, ?_⟩
            rw [array_set!_get!_c comp f' x (some cid) (by omega)]
            split_ifs with heq
            · rfl
            · exact (hst x hxs).2
        · intro x hx; exact List.mem_cons_of_mem _ hx
        · intro x hx hxn hxs
          rw [array_set!_get!_c comp f' x (some cid) (by omega)] at hxs
          split_ifs at hxs with heq
          · subst heq; exact List.mem_cons_self ..
          · rw [hxn] at hxs; simp at hxs
        · intro x hx c hxc hcid
          rw [array_set!_get!_c comp f' x (some cid) (by omega)] at hxc
          split_ifs at hxc with heq
          · subst heq; rw [← hdv', hfq]
          · exact hdv x hx c hxc hcid
        · intro f'' e'' hteq'' _
          simp only [Option.some.injEq, Prod.mk.injEq] at hteq''
          rcases hteq'' with ⟨rfl, rfl⟩
          have hget : (comp.set! f' (some cid))[f']! = some cid := by
            rw [array_set!_get!_c comp f' f' (some cid) (by omega)]; simp
          exact ⟨by rw [hget]; rfl, fun _ ↦ ⟨List.mem_cons_self .., hget⟩⟩
      · refine ⟨hsz, rfl, fun _ _ _ h ↦ h, fun _ _ _ h ↦ Or.inl h, hst, fun _ h ↦ h,
          fun _ _ h1 h2 ↦ by rw [h1] at h2; simp at h2, hdv,
          fun f'' e'' hteq'' hor0 ↦ ?_⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hteq''
        rcases hteq'' with ⟨rfl, rfl⟩
        have hnot_none : comp[f']! ≠ none := by
          intro hnone
          apply hcond
          rw [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq]
          exact ⟨hnone, hor0⟩
        exact ⟨Option.isSome_iff_ne_none.mpr hnot_none, fun h ↦ (hnot_none h).elim⟩
  have hdfs : ∀ (fuel : ℕ) (cid : ℕ) (q : Point2D) (st : List ℕ) (comp : Array (Option ℕ)),
      comp.size = fplus.size →
      countNone comp + st.length ≤ fuel →
      (∀ x ∈ st, x < fplus.size ∧ comp[x]! = some cid) →
      (∀ x < fplus.size, ∀ c, comp[x]! = some c → c = cid → triDualVert R fplus[x]! = q) →
      (∀ x < fplus.size, comp[x]! = some cid → x ∉ st →
        ∀ y, CoplanarAdj R fplus twins x y → comp[y]! = some cid) →
      (∀ x < fplus.size, ∀ c, comp[x]! = some c → c ≠ cid →
        ∀ y, CoplanarAdj R fplus twins x y → comp[y]! = some c) →
      let r := (dfsCompM R fplus twins cid fuel st comp).ret
      (dfsCompM R fplus twins cid fuel st comp).time + 4 * r.1 = 4 * fuel ∧
      r.2.size = fplus.size ∧
      countNone r.2 ≤ r.1 ∧
      (∀ x < fplus.size, ∀ c, comp[x]! = some c → r.2[x]! = some c) ∧
      (∀ x < fplus.size, ∀ c, r.2[x]! = some c → comp[x]! = some c ∨ (c = cid ∧ comp[x]! = none)) ∧
      (∀ x < fplus.size, ∀ c, r.2[x]! = some c → c = cid → triDualVert R fplus[x]! = q) ∧
      (∀ x < fplus.size, ∀ c, r.2[x]! = some c →
        ∀ y, CoplanarAdj R fplus twins x y → r.2[y]! = some c) := by
    intro fuel; induction fuel with
    | zero =>
      intro cid q st comp hsz hle hst hdv hcl_cid hcl_oth
      have hst0 : st = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hst0
      simp only [dfsCompM, TimeM.time_pure, TimeM.ret_pure, mul_zero, add_zero]
      refine ⟨trivial, hsz, by omega, fun _ _ _ h ↦ h, fun _ _ _ h ↦ Or.inl h, hdv,
        fun x hx c hxc y hadj ↦ ?_⟩
      by_cases hc : c = cid
      · subst hc; exact hcl_cid x hx hxc (by simp) y hadj
      · exact hcl_oth x hx c hxc hc y hadj
    | succ fuel ih =>
      intro cid q st comp hsz hle hst hdv hcl_cid hcl_oth
      cases st with
      | nil =>
        simp only [dfsCompM, TimeM.time_pure, TimeM.ret_pure, zero_add]
        refine ⟨trivial, hsz, by simpa using hle, fun _ _ _ h ↦ h, fun _ _ _ h ↦ Or.inl h, hdv,
          fun x hx c hxc y hadj ↦ ?_⟩
        by_cases hc : c = cid
        · subst hc; exact hcl_cid x hx hxc (by simp) y hadj
        · exact hcl_oth x hx c hxc hc y hadj
      | cons f st' =>
        simp only [dfsCompM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
        have hf_mem := hst f (List.mem_cons_self ..)
        have hfq : triDualVert R fplus[f]! = q := hdv f hf_mem.1 cid hf_mem.2 rfl
        have hst'_spec : ∀ x ∈ st', x < fplus.size ∧ comp[x]! = some cid :=
          fun x hx ↦ hst x (List.mem_cons_of_mem _ hx)
        have hv0 := hvisit cid f 0 st' comp q hf_mem.1 (by omega) hsz hfq hst'_spec hdv
        set p1 := visitEdgeCoplanar R fplus twins cid f 0 st' comp
        have hv1 := hvisit cid f 1 p1.1 p1.2 q hf_mem.1 (by omega) hv0.1 hfq hv0.2.2.2.2.1
          hv0.2.2.2.2.2.2.2.1
        set p2 := visitEdgeCoplanar R fplus twins cid f 1 p1.1 p1.2
        have hv2 := hvisit cid f 2 p2.1 p2.2 q hf_mem.1 (by omega) hv1.1 hfq hv1.2.2.2.2.1
          hv1.2.2.2.2.2.2.2.1
        set p3 := visitEdgeCoplanar R fplus twins cid f 2 p2.1 p2.2
        have hmono03 : ∀ x < fplus.size, ∀ c, comp[x]! = some c → p3.2[x]! = some c :=
          fun x hx c h ↦ hv2.2.2.1 x hx c (hv1.2.2.1 x hx c (hv0.2.2.1 x hx c h))
        have hnew03 : ∀ x < fplus.size, ∀ c, p3.2[x]! = some c →
            comp[x]! = some c ∨ (c = cid ∧ comp[x]! = none) := by
          intro x hx c h3
          rcases hv2.2.2.2.1 x hx c h3 with h2 | ⟨hc_eq, h2n⟩
          · rcases hv1.2.2.2.1 x hx c h2 with h1 | ⟨hc_eq, h1n⟩
            · exact hv0.2.2.2.1 x hx c h1
            · cases hc0 : comp[x]! with
              | none => exact Or.inr ⟨hc_eq, rfl⟩
              | some c0 => rw [hv0.2.2.1 x hx c0 hc0] at h1n; simp at h1n
          · cases hc0 : comp[x]! with
            | none => exact Or.inr ⟨hc_eq, rfl⟩
            | some c0 => rw [hv1.2.2.1 x hx c0 (hv0.2.2.1 x hx c0 hc0)] at h2n; simp at h2n
        have hcl_oth3 : ∀ x < fplus.size, ∀ c, p3.2[x]! = some c → c ≠ cid →
            ∀ y, CoplanarAdj R fplus twins x y → p3.2[y]! = some c := by
          intro x hx c hxc hne y hadj
          have hxc0 : comp[x]! = some c := by
            rcases hnew03 x hx c hxc with h | ⟨hc_eq, _⟩
            · exact h
            · exact (hne hc_eq).elim
          have hy := (dualVert_eq_of_coplanarAdj hpos htw hx hadj).1
          exact hmono03 y hy c (hcl_oth x hx c hxc0 hne y hadj)
        have hcl_cid3 : ∀ x < fplus.size, p3.2[x]! = some cid → x ∉ p3.1 →
            ∀ y, CoplanarAdj R fplus twins x y → p3.2[y]! = some cid := by
          intro x hx hxc hx_not y hadj
          have hy := (dualVert_eq_of_coplanarAdj hpos htw hx hadj).1
          by_cases hxf : x = f
          · subst hxf
            obtain ⟨e, he, e', he', hteq, hor0⟩ := hadj
            have hstep : p3.2[y]!.isSome = true ∧
                (comp[y]! = none → p3.2[y]! = some cid) := by
              rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl
              · have ha := hv0.2.2.2.2.2.2.2.2 y e' hteq hor0
                cases hcy : comp[y]! with
                | none =>
                  have hy1 := (ha.2 hcy).2
                  have hy3 := hv2.2.2.1 y hy cid (hv1.2.2.1 y hy cid hy1)
                  exact ⟨by rw [hy3]; rfl, fun _ ↦ hy3⟩
                | some c0 =>
                  have hy3 := hmono03 y hy c0 hcy
                  exact ⟨by rw [hy3]; rfl, fun h ↦ by simp at h⟩
              · have ha := hv1.2.2.2.2.2.2.2.2 y e' hteq hor0
                cases hcy : comp[y]! with
                | none =>
                  cases hcy1 : p1.2[y]! with
                  | none =>
                    have hy2 := (ha.2 hcy1).2
                    have hy3 := hv2.2.2.1 y hy cid hy2
                    exact ⟨by rw [hy3]; rfl, fun _ ↦ hy3⟩
                  | some c1 =>
                    rcases hv0.2.2.2.1 y hy c1 hcy1 with hc0 | ⟨hc1_eq, _⟩
                    · rw [hcy] at hc0; simp at hc0
                    · subst hc1_eq
                      have hy3 := hv2.2.2.1 y hy c1 (hv1.2.2.1 y hy c1 hcy1)
                      exact ⟨by rw [hy3]; rfl, fun _ ↦ hy3⟩
                | some c0 =>
                  have hy3 := hmono03 y hy c0 hcy
                  exact ⟨by rw [hy3]; rfl, fun h ↦ by simp at h⟩
              · have ha := hv2.2.2.2.2.2.2.2.2 y e' hteq hor0
                cases hcy : comp[y]! with
                | none =>
                  cases hcy2 : p2.2[y]! with
                  | none =>
                    have hy3 := (ha.2 hcy2).2
                    exact ⟨by rw [hy3]; rfl, fun _ ↦ hy3⟩
                  | some c2 =>
                    rcases hv1.2.2.2.1 y hy c2 hcy2 with hcy1 | ⟨hc2_eq, _⟩
                    · rcases hv0.2.2.2.1 y hy c2 hcy1 with hc0 | ⟨hc2_eq, _⟩
                      · rw [hcy] at hc0; simp at hc0
                      · subst hc2_eq
                        have hy3 := hv2.2.2.1 y hy c2 hcy2
                        exact ⟨by rw [hy3]; rfl, fun _ ↦ hy3⟩
                    · subst hc2_eq
                      have hy3 := hv2.2.2.1 y hy c2 hcy2
                      exact ⟨by rw [hy3]; rfl, fun _ ↦ hy3⟩
                | some c0 =>
                  have hy3 := hmono03 y hy c0 hcy
                  exact ⟨by rw [hy3]; rfl, fun h ↦ by simp at h⟩
            cases hcy : comp[y]! with
            | none => exact hstep.2 hcy
            | some c0 =>
              by_cases hc0 : c0 = cid
              · subst hc0; exact hmono03 y hy c0 hcy
              · exfalso
                have hdv_yx := (dualVert_eq_of_coplanarAdj hpos htw hx
                  ⟨e, he, e', he', hteq, hor0⟩).2.symm
                have hsym : CoplanarAdj R fplus twins y x :=
                  coplanarAdj_of_dualVert_eq hpos htw hy he' (htw_symm x hx e he y e' hteq) hdv_yx
                have hf_c0 := hcl_oth y hy c0 hcy hc0 x hsym
                rw [hf_mem.2] at hf_c0; simp at hf_c0; exact hc0 hf_c0.symm
          · have hx_not_st' : x ∉ st' := fun hm ↦
              hx_not (hv2.2.2.2.2.2.1 x (hv1.2.2.2.2.2.1 x (hv0.2.2.2.2.2.1 x hm)))
            have hxc0 : comp[x]! = some cid := by
              rcases hnew03 x hx cid hxc with h | ⟨_, hxn⟩
              · exact h
              · exfalso; apply hx_not
                cases hp1x : p1.2[x]! with
                | some c1 =>
                  rcases hv0.2.2.2.1 x hx c1 hp1x with h0 | ⟨hc1_eq, _⟩
                  · rw [hxn] at h0; simp at h0
                  · subst hc1_eq
                    exact hv2.2.2.2.2.2.1 x (hv1.2.2.2.2.2.1 x (hv0.2.2.2.2.2.2.1 x hx hxn hp1x))
                | none =>
                  cases hp2x : p2.2[x]! with
                  | some c2 =>
                    rcases hv1.2.2.2.1 x hx c2 hp2x with h1 | ⟨hc2_eq, _⟩
                    · rw [hp1x] at h1; simp at h1
                    · subst hc2_eq
                      exact hv2.2.2.2.2.2.1 x (hv1.2.2.2.2.2.2.1 x hx hp1x hp2x)
                  | none =>
                    exact hv2.2.2.2.2.2.2.1 x hx hp2x hxc
            exact hmono03 y hy cid (hcl_cid x hx hxc0 (by simp [hxf, hx_not_st']) y hadj)
        have hle3 : countNone p3.2 + p3.1.length ≤ fuel := by
          simp only [List.length_cons] at hle
          have h0 := hv0.2.1; have h1 := hv1.2.1; have h2 := hv2.2.1
          dsimp only [p1, p2, p3] at h0 h1 h2 ⊢; omega
        have hrec := ih cid q p3.1 p3.2 hv2.1 hle3 hv2.2.2.2.2.1
          hv2.2.2.2.2.2.2.2.1 hcl_cid3 hcl_oth3
        refine ⟨by have := hrec.1; dsimp only [p1, p2, p3] at this ⊢; omega,
          hrec.2.1, hrec.2.2.1,
          fun x hx c h ↦ hrec.2.2.2.1 x hx c (hmono03 x hx c h),
          fun x hx c h ↦ ?_,
          hrec.2.2.2.2.2.1, hrec.2.2.2.2.2.2⟩
        rcases hrec.2.2.2.2.1 x hx c h with h3 | ⟨hc_eq, h3n⟩
        · exact hnew03 x hx c h3
        · cases hc0 : comp[x]! with
          | none => exact Or.inr ⟨hc_eq, rfl⟩
          | some c0 => rw [hmono03 x hx c0 hc0] at h3n; simp at h3n
  have hloop : ∀ (r : ℕ) (hr : r ≤ fplus.size) (fuel : ℕ)
      (comp : Array (Option ℕ)) (verts : Array Point2D),
      comp.size = fplus.size →
      countNone comp ≤ fuel →
      verts.size + r ≤ fplus.size →
      (∀ f < fplus.size - r, comp[f]!.isSome = true) →
      (∀ f < fplus.size, ∀ c, comp[f]! = some c →
        c < verts.size ∧ verts[c]! = triDualVert R fplus[f]!) →
      (∀ c < verts.size, ∃ f < fplus.size, comp[f]! = some c) →
      (∀ f < fplus.size, ∀ c, comp[f]! = some c →
        ∀ y, CoplanarAdj R fplus twins f y → comp[y]! = some c) →
      let out := (buildCoplanarLoopM R fplus twins r fuel comp verts).ret
      (buildCoplanarLoopM R fplus twins r fuel comp verts).time ≤ r + 4 * fuel ∧
      out.1.size = fplus.size ∧
      out.2.size ≤ fplus.size ∧
      (∀ f < fplus.size, out.1[f]!.isSome = true) ∧
      (∀ f < fplus.size, ∀ c, out.1[f]! = some c →
        c < out.2.size ∧ out.2[c]! = triDualVert R fplus[f]!) ∧
      (∀ c < out.2.size, ∃ f < fplus.size, out.1[f]! = some c) ∧
      (∀ f < fplus.size, ∀ c, out.1[f]! = some c →
        ∀ y, CoplanarAdj R fplus twins f y → out.1[y]! = some c) := by
    intro r; induction r with
    | zero =>
      intro _ fuel comp verts hsz _ hvsz hdone hdv hsurj hcl
      simp only [buildCoplanarLoopM, TimeM.time_pure, TimeM.ret_pure, Nat.sub_zero, add_zero] at *
      exact ⟨by omega, hsz, hvsz, hdone, hdv, hsurj, hcl⟩
    | succ r ih =>
      intro hr fuel comp verts hsz hfuel hvsz hdone hdv hsurj hcl
      set f := fplus.size - 1 - r
      have hf : f < fplus.size := by omega
      simp only [buildCoplanarLoopM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
      split_ifs with hnone
      · simp only [TimeM.time_bind, TimeM.ret_bind]
        have hf_none : comp[f]! = none := Option.isNone_iff_eq_none.mp hnone
        set cid := verts.size
        set verts' := verts.push (triDualVert R fplus[f]!)
        set comp0 := comp.set! f (some cid)
        have hcomp0_sz : comp0.size = fplus.size := by simp [comp0, hsz]
        have hcn0 : countNone comp0 + 1 = countNone comp :=
          countNone_set_some comp f cid (by omega) hf_none
        have hst0 : ∀ x ∈ ([f] : List ℕ), x < fplus.size ∧ comp0[x]! = some cid := by
          intro x hx
          rcases List.mem_singleton.mp hx with rfl
          refine ⟨hf, ?_⟩
          rw [array_set!_get!_c comp f f (some cid) (by omega)]; simp
        have hdv0 : ∀ x < fplus.size, ∀ c, comp0[x]! = some c → c = cid →
            triDualVert R fplus[x]! = triDualVert R fplus[f]! := by
          intro x hx c hxc hc
          rw [array_set!_get!_c comp f x (some cid) (by omega)] at hxc
          split_ifs at hxc with heq
          · subst heq; rfl
          · have hlt := (hdv x hx c hxc).1; omega
        have hcl_cid0 : ∀ x < fplus.size, comp0[x]! = some cid → x ∉ ([f] : List ℕ) →
            ∀ y, CoplanarAdj R fplus twins x y → comp0[y]! = some cid := by
          intro x hx hxc hx_not
          rw [array_set!_get!_c comp f x (some cid) (by omega)] at hxc
          have hne : f ≠ x := fun h ↦ hx_not (by simp [h])
          simp only [hne, ↓reduceIte] at hxc
          have hlt := (hdv x hx cid hxc).1; omega
        have hcl_oth0 : ∀ x < fplus.size, ∀ c, comp0[x]! = some c → c ≠ cid →
            ∀ y, CoplanarAdj R fplus twins x y → comp0[y]! = some c := by
          intro x hx c hxc hne y hadj
          rw [array_set!_get!_c comp f x (some cid) (by omega)] at hxc
          split_ifs at hxc with heq
          · simp only [Option.some.injEq] at hxc; exact (hne hxc.symm).elim
          · have hy := (dualVert_eq_of_coplanarAdj hpos htw hx hadj).1
            have hyc := hcl x hx c hxc y hadj
            rw [array_set!_get!_c comp f y (some cid) (by omega)]
            split_ifs with heqy
            · subst heqy; rw [hf_none] at hyc; simp at hyc
            · exact hyc
        have h_dfs := hdfs fuel cid (triDualVert R fplus[f]!) [f] comp0 hcomp0_sz (by simp; omega)
          hst0 hdv0 hcl_cid0 hcl_oth0
        set dfsOut := (dfsCompM R fplus twins cid fuel [f] comp0).ret
        have hdone' : ∀ x < fplus.size - r, dfsOut.2[x]!.isSome = true := by
          intro x hx
          by_cases hxf : x = f
          · subst hxf
            have hf0 : comp0[f]! = some cid := by
              rw [array_set!_get!_c comp f f (some cid) (by omega)]; simp
            rw [h_dfs.2.2.2.1 f hf cid hf0]; rfl
          · have hlt : x < fplus.size - (r + 1) := by omega
            obtain ⟨c, hxc⟩ := Option.isSome_iff_exists.mp (hdone x hlt)
            have hx0 : comp0[x]! = some c := by
              rw [array_set!_get!_c comp f x (some cid) (by omega)]
              simp [Ne.symm hxf, hxc]
            rw [h_dfs.2.2.2.1 x (by omega) c hx0]; rfl
        have hdv' : ∀ x < fplus.size, ∀ c, dfsOut.2[x]! = some c →
            c < verts'.size ∧ verts'[c]! = triDualVert R fplus[x]! := by
          intro x hx c hxc
          have hv'_sz : verts'.size = cid + 1 := by simp [verts', cid]
          rcases h_dfs.2.2.2.2.1 x hx c hxc with h0 | ⟨rfl, _⟩
          · rw [array_set!_get!_c comp f x (some cid) (by omega)] at h0
            split_ifs at h0 with heq
            · subst heq; simp only [Option.some.injEq] at h0; subst h0
              refine ⟨by omega, ?_⟩
              rw [getElem!_pos verts' cid (by omega)]; exact Array.getElem_push_eq
            · have hprev := hdv x hx c h0
              refine ⟨by omega, ?_⟩
              rw [getElem!_pos verts' c (by omega), Array.getElem_push_lt hprev.1,
                ← getElem!_pos verts c hprev.1]
              exact hprev.2
          · refine ⟨by omega, ?_⟩
            rw [getElem!_pos verts' cid (by omega), Array.getElem_push_eq]
            exact (h_dfs.2.2.2.2.2.1 x hx cid hxc rfl).symm
        have hsurj' : ∀ c < verts'.size, ∃ x < fplus.size, dfsOut.2[x]! = some c := by
          intro c hc
          have hv'_sz : verts'.size = cid + 1 := by simp [verts', cid]
          by_cases hcc : c = cid
          · subst hcc
            have hf0 : comp0[f]! = some cid := by
              rw [array_set!_get!_c comp f f (some cid) (by omega)]; simp
            exact ⟨f, hf, h_dfs.2.2.2.1 f hf cid hf0⟩
          · obtain ⟨x, hx, hxc⟩ := hsurj c (by omega)
            have hxf : f ≠ x := by intro heq; subst heq; rw [hf_none] at hxc; simp at hxc
            have hx0 : comp0[x]! = some c := by
              rw [array_set!_get!_c comp f x (some cid) (by omega)]; simp [hxf, hxc]
            exact ⟨x, hx, h_dfs.2.2.2.1 x hx c hx0⟩
        have hrec := ih (by omega) dfsOut.1 dfsOut.2 verts' h_dfs.2.1 h_dfs.2.2.1
          (by simp only [verts', Array.size_push]; omega) hdone' hdv' hsurj' h_dfs.2.2.2.2.2.2
        refine ⟨?_, hrec.2⟩
        have ht1 := h_dfs.1; have ht2 := hrec.1
        dsimp only [f, cid, verts', comp0, dfsOut] at ht1 ht2 ⊢; omega
      · have hdone' : ∀ x < fplus.size - r, comp[x]!.isSome = true := by
          intro x hx
          by_cases hxf : x = f
          · subst hxf
            cases hcf : comp[f]! with
            | none => exact (hnone (Option.isNone_iff_eq_none.mpr hcf)).elim
            | some _ => rfl
          · exact hdone x (by omega)
        have hrec := ih (by omega) fuel comp verts hsz hfuel (by omega) hdone' hdv hsurj hcl
        exact ⟨by have := hrec.1; omega, hrec.2⟩
  have hmk := countNone_mkNoneArrM fplus.size
  set comp0 := (mkNoneArrM fplus.size).ret
  have hlp := hloop fplus.size le_rfl fplus.size comp0 #[] hmk.2.1 (by omega) (by simp)
    (fun _ h ↦ by omega)
    (fun x hx _ hxc ↦ by rw [hmk.2.2.2 x hx] at hxc; simp at hxc)
    (fun _ h ↦ by simp at h)
    (fun x hx _ hxc ↦ by rw [hmk.2.2.2 x hx] at hxc; simp at hxc)
  set lpOut := (buildCoplanarLoopM R fplus twins fplus.size fplus.size comp0 #[]).ret
  have hunw := unwrapCompArrM_spec lpOut.1
  simp only [buildCoplanarCompsM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure]
  have hgetId : ∀ x < fplus.size, ∀ c, lpOut.1[x]! = some c →
      (unwrapCompArrM lpOut.1).ret[x]! = c := by
    intro x hx c hxc
    rw [hunw.2.2 x (by omega), hxc]; rfl
  refine ⟨?_, ?_, hlp.2.2.1, ?_, ?_, ?_⟩
  · have t1 := hmk.1; have t2 := hlp.1; have t3 := hunw.1; have hsz1 := hlp.2.1
    dsimp only [comp0, lpOut] at t1 t2 t3 hsz1 ⊢; omega
  · rw [hunw.2.1, hlp.2.1]
  · intro f hf
    obtain ⟨c, hfc⟩ := Option.isSome_iff_exists.mp (hlp.2.2.2.1 f hf)
    rw [hgetId f hf c hfc]
    exact hlp.2.2.2.2.1 f hf c hfc
  · intro c hc
    obtain ⟨f, hf, hfc⟩ := hlp.2.2.2.2.2.1 c hc
    exact ⟨f, hf, hgetId f hf c hfc⟩
  · intro f hf f' hadj
    have hf' := (dualVert_eq_of_coplanarAdj hpos htw hf hadj).1
    obtain ⟨c, hfc⟩ := Option.isSome_iff_exists.mp (hlp.2.2.2.1 f hf)
    have hf'c := hlp.2.2.2.2.2.2 f hf c hfc f' hadj
    rw [hgetId f hf c hfc, hgetId f' hf' c hf'c]

end

end Papers.arxiv_2007_08123
