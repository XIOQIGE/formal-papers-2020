module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.LinearMinIndex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic `O(n)` AGSS Crimson Selection (`selectCrimsonM`)

Classifies empty vs non-empty cavities in `O(n)` ticks, extracts small cavities (`|K(g)| ≤ 480`)
via `walkUpCavM` + `collectDownCavM`, bucket-sorts by decreasing extended-root depth, and
greedily marks `M(g)` to select `≥ n / 960` Crimson vertices.

## Main definitions
* `CrimsonChoice`, `extRootDepth`, `selectCrimsonM`.

## Main results
* `selectCrimsonM_spec`: `O(n)` tick bound (`≤ 1500 * H.size`), `H.size ≤ 960 * selected.length`,
  and either all empty cavities (Path A) or pairwise-disjoint `M(g)` (Path B).
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section


/-- Output of deterministic `O(n)` Crimson selection. -/
structure CrimsonChoice where
  /-- `true` for Fast Path A (all selected gaps have empty cavity), `false` for Path B. -/
  isFastPath : Bool
  /-- Selected Crimson gaps (`⊆ sp.redGaps`, `Nodup`, `H.size ≤ 960 * selected.length`). -/
  selected : List ℕ
  /-- Boolean indicator of size `sp.gapRed.size`: `isCrim[g]! = true ↔ g ∈ selected`. -/
  isCrim : Array Bool
  /-- In Path B, `rootMap[id]! = some g` iff `g ∈ selected` and `id` is `cavRoot(g)`. -/
  rootMap : Array (Option ℕ)

private noncomputable def classifyGapsM (H : Array Point2D) (sp : BlueRedSplit) (tbl : TriTable) :
    List ℕ → List ℕ → List ℕ → TimeM ℕ (List ℕ × List ℕ)
  | [], empAcc, neAcc => pure (empAcc.reverse, neAcc.reverse)
  | g :: gs, empAcc, neAcc => do
      TimeM.tick 1
      let p := sp.gapPt H g
      let isEmpty := match tbl.bndTri[g]! with
        | none => true
        | some bid =>
            let nd := tbl.nodes[bid]!
            lexPosBool (orient3D sp.H_B[nd.l]! sp.H_B[nd.m]! sp.H_B[nd.r]! p)
      if isEmpty then classifyGapsM H sp tbl gs (g :: empAcc) neAcc
      else classifyGapsM H sp tbl gs empAcc (g :: neAcc)

private def setBoolsM : List ℕ → Array Bool → TimeM ℕ (Array Bool)
  | [], arr => pure arr
  | g :: gs, arr => do
      TimeM.tick 1
      setBoolsM gs (arr.set! g true)

private def allUnmarkedM (marked : Array Bool) : List ℕ → TimeM ℕ Bool
  | [] => pure true
  | id :: rest => do
      TimeM.tick 1
      if marked[id]! then pure false else allUnmarkedM marked rest

private noncomputable def extractCandsM (H : Array Point2D) (sp : BlueRedSplit) (tbl : TriTable) :
    List ℕ → Array (List (ℕ × ℕ × List ℕ)) → TimeM ℕ (Array (List (ℕ × ℕ × List ℕ)))
  | [], buckets => pure buckets
  | g :: gs, buckets => do
      TimeM.tick 1
      let p := sp.gapPt H g
      match tbl.bndTri[g]! with
      | none => extractCandsM H sp tbl gs buckets
      | some bid =>
          let hId? ← walkUpCavM tbl.nodes sp.H_B p 480 bid
          match hId? with
          | none => extractCandsM H sp tbl gs buckets
          | some hid =>
              let cav? ← collectDownCavM tbl.nodes sp.H_B p 480 [hid] []
              match cav? with
              | none => extractCandsM H sp tbl gs buckets
              | some cav =>
                  let (extIds, extDep) := match tbl.nodes[hid]!.parent with
                    | none => (cav, tbl.nodes[hid]!.depth)
                    | some pid => (pid :: cav, tbl.nodes[pid]!.depth)
                  let buckets' := buckets.set! extDep ((g, hid, extIds) :: buckets[extDep]!)
                  extractCandsM H sp tbl gs buckets'

private def flattenBucketsDescM (buckets : Array (List (ℕ × ℕ × List ℕ))) :
    ℕ → List (ℕ × ℕ × List ℕ) → TimeM ℕ (List (ℕ × ℕ × List ℕ))
  | 0, acc => pure acc
  | d + 1, acc => do
      TimeM.tick 1
      flattenBucketsDescM buckets d (acc ++ buckets[d]!)

private def greedyMarkM :
    List (ℕ × ℕ × List ℕ) → Array Bool → Array Bool → Array (Option ℕ) → List ℕ →
      TimeM ℕ (List ℕ × Array Bool × Array (Option ℕ))
  | [], _, isCrim, rootMap, sel => pure (sel.reverse, isCrim, rootMap)
  | (g, hid, extIds) :: rest, marked, isCrim, rootMap, sel => do
      TimeM.tick 1
      let ok ← allUnmarkedM marked extIds
      if ok then
        let marked' ← setBoolsM extIds marked
        greedyMarkM rest marked' (isCrim.set! g true) (rootMap.set! hid (some g)) (g :: sel)
      else
        greedyMarkM rest marked isCrim rootMap sel

/-- Deterministic `O(n)` Crimson selection on `(H, sp, tbl)`. -/
noncomputable def selectCrimsonM (H : Array Point2D) (sp : BlueRedSplit) (tbl : TriTable) :
    TimeM ℕ CrimsonChoice := do
  let (emptyList, neList) ← classifyGapsM H sp tbl sp.redGaps [] []
  if H.size ≤ 20 * emptyList.length then
    TimeM.tick sp.gapRed.size
    let isCrim ← setBoolsM emptyList (Array.replicate sp.gapRed.size false)
    pure { isFastPath := true, selected := emptyList, isCrim,
           rootMap := Array.replicate tbl.nodes.size none }
  else
    let numN := tbl.nodes.size
    TimeM.tick (numN + sp.gapRed.size)
    let buckets0 := Array.replicate (numN + 1) []
    let buckets ← extractCandsM H sp tbl neList buckets0
    let cands ← flattenBucketsDescM buckets (numN + 1) []
    let (selected, isCrim, rootMap) ←
      greedyMarkM cands (Array.replicate numN false)
        (Array.replicate sp.gapRed.size false) (Array.replicate numN none) []
    pure { isFastPath := false, selected, isCrim, rootMap }

private theorem setBoolsM_spec :
    ∀ (xs : List ℕ) (arr : Array Bool),
      (setBoolsM xs arr).time = xs.length ∧
      (setBoolsM xs arr).ret.size = arr.size ∧
      (∀ i < arr.size, (setBoolsM xs arr).ret[i]! = (arr[i]! || decide (i ∈ xs))) := by
  intro xs
  induction xs with
  | nil => intro arr; simp [setBoolsM]
  | cons x xs ih =>
    intro arr
    have hrec := ih (arr.set! x true)
    simp only [setBoolsM, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, List.length_cons,
      Array.set!_eq_setIfInBounds, Array.size_setIfInBounds] at hrec ⊢
    refine ⟨by omega, hrec.2.1, ?_⟩
    intro i hi
    rw [hrec.2.2 i hi]
    by_cases hix : i = x
    · subst hix
      rw [getElem!_pos _ i (by simp [hi]), Array.getElem_setIfInBounds_self (by simp [hi])]
      simp
    · rw [getElem!_pos _ i (by simp [hi]),
        Array.getElem_setIfInBounds_ne (by simp [hi]) (Ne.symm hix),
        ← getElem!_pos arr i hi]
      simp [hix]

private theorem allUnmarkedM_spec (marked : Array Bool) :
    ∀ xs : List ℕ,
      (allUnmarkedM marked xs).time ≤ xs.length ∧
      ((allUnmarkedM marked xs).ret = true ↔ ∀ id ∈ xs, marked[id]! = false) := by
  intro xs
  induction xs with
  | nil => simp [allUnmarkedM]
  | cons id rest ih =>
    simp only [allUnmarkedM, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, List.length_cons]
    cases hm : marked[id]! with
    | true =>
      simp only [↓reduceIte, TimeM.time_pure, TimeM.ret_pure, Bool.false_eq_true, false_iff,
        not_forall]
      exact ⟨by omega, ⟨id, List.mem_cons_self .., by simp [hm]⟩⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨by omega, ?_⟩
      rw [ih.2]
      constructor
      · intro h x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hm
        · exact h x hx'
      · intro h x hx; exact h x (List.mem_cons_of_mem _ hx)

private theorem classifyGapsM_spec {H : Array Point2D} (hH : IsLowerLeftConvexChain H.toList)
    {sp : BlueRedSplit} (hsp : sp.Valid H)
    {T_B : ArcTri} (hvt : T_B.Valid sp.H_B.size 0 (sp.H_B.size - 1))
    (hlc : T_B.LocallyConvex sp.H_B) (hpos : T_B.numTris > 0) :
    let tbl := (indexArcTriM sp.H_B.size T_B).ret
    let isNE : ℕ → Bool := fun g ↦ (T_B.cavRoot sp.H_B (sp.gapPt H g) g).isSome
    ∀ (gs empAcc neAcc : List ℕ), (∀ g ∈ gs, g ∈ sp.redGaps) →
      (classifyGapsM H sp tbl gs empAcc neAcc).time = gs.length ∧
      (classifyGapsM H sp tbl gs empAcc neAcc).ret.1 =
        empAcc.reverse ++ gs.filter (fun g ↦ !isNE g) ∧
      (classifyGapsM H sp tbl gs empAcc neAcc).ret.2 =
        neAcc.reverse ++ gs.filter isNE := by
  dsimp only
  have htbl := indexArcTriM_spec hvt
  dsimp only at htbl
  set tbl := (indexArcTriM sp.H_B.size T_B).ret
  have hszB := hsp.1
  intro gs
  induction gs with
  | nil => intro empAcc neAcc _; simp [classifyGapsM]
  | cons g gs ih =>
    intro empAcc neAcc hmem
    have hg := hmem g (List.mem_cons_self ..)
    have hgs := BlueRedSplit.gap_mem_spec hsp hg
    have hch := BlueRedSplit.insertGap_chain hH hsp hg
    obtain ⟨bid, hbid, hblt, hbt⟩ := htbl.2.2.2.2.2.2.2.2.2 g (by omega) hpos
    have hb_iff := (ArcTri.bndTriOf_inCavity_iff (by omega) hch T_B 0 (sp.H_B.size - 1) hvt hlc
      (Nat.zero_le _) (by omega)).2 _ _ _ hbt
    have hcr := ArcTri.cavRoot_spec (by omega) hch T_B 0 (sp.H_B.size - 1) hvt hlc
      (Nat.zero_le _) (by omega)
    have hisEmp_eq : lexPosBool (orient3D sp.H_B[tbl.nodes[bid]!.l]! sp.H_B[tbl.nodes[bid]!.m]!
        sp.H_B[tbl.nodes[bid]!.r]! (sp.gapPt H g)) =
        !(T_B.cavRoot sp.H_B (sp.gapPt H g) g).isSome := by
      cases hroot : T_B.cavRoot sp.H_B (sp.gapPt H g) g with
      | none =>
        have hno : ¬ inCavity sp.H_B[tbl.nodes[bid]!.l]! sp.H_B[tbl.nodes[bid]!.m]!
            sp.H_B[tbl.nodes[bid]!.r]! (sp.gapPt H g) :=
          hcr.1 hroot _ _ _ hb_iff.1
        simp [lexPosBool_eq_true, show lexPos (orient3D sp.H_B[tbl.nodes[bid]!.l]!
          sp.H_B[tbl.nodes[bid]!.m]! sp.H_B[tbl.nodes[bid]!.r]! (sp.gapPt H g)) by
          simpa [inCavity_iff] using hno]
      | some u =>
        have hspec := hcr.2 u.1 u.2.1 u.2.2 hroot
        have hc : inCavity sp.H_B[tbl.nodes[bid]!.l]! sp.H_B[tbl.nodes[bid]!.m]!
            sp.H_B[tbl.nodes[bid]!.r]! (sp.gapPt H g) :=
          hb_iff.2.mpr ⟨u.1, u.2.1, u.2.2, hspec.1, hspec.2.1⟩
        simp only [Option.isSome_some, Bool.not_true, Bool.eq_false_iff, ne_eq, lexPosBool_eq_true]
        exact hc
    simp only [classifyGapsM, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, hbid, hisEmp_eq]
    cases hne : (T_B.cavRoot sp.H_B (sp.gapPt H g) g).isSome <;>
      simp only [hne, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
        List.filter_cons, List.length_cons]
    · have := ih (g :: empAcc) neAcc (fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx))
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at this
      exact ⟨by omega, this.2.1, this.2.2⟩
    · have := ih empAcc (g :: neAcc) (fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx))
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at this
      exact ⟨by omega, this.2.1, this.2.2⟩

private theorem allIds_mono_sel {P Q : ℕ → Prop} (h : ∀ i, P i → Q i) :
    ∀ {t : TagArcTri}, t.AllIds P → t.AllIds Q := by
  intro t
  induction t with
  | edge _ _ => intro _; trivial
  | tri id _ _ _ L R ihL ihR => rintro ⟨h1, h2, h3⟩; exact ⟨h id h1, ihL h2, ihR h3⟩

/-- Extended cavity root depth: `depth(parent(h(g)))` if `h(g)` has a parent, else `0`. -/
@[expose] noncomputable def extRootDepth (H : Array Point2D) (sp : BlueRedSplit) (T_B : ArcTri)
    (g : ℕ) : ℕ :=
  match T_B.cavRoot sp.H_B (sp.gapPt H g) g with
  | none => 0
  | some (ra, rb, rc) =>
      match T_B.triParent ra rb rc with
      | none => T_B.triDepth ra rb rc
      | some (pa, pb, pc) => T_B.triDepth pa pb pc

/-- Ancestor-chain containment for extended cavities `M(g₁), M(g₂)`: if `M(g₁) ∩ M(g₂) ≠ ∅` and
`extRootDepth g₁ ≥ extRootDepth g₂`, then the extended root `h_M(g₁)` lies in `M(g₂)`! -/
private theorem extCav_root_mem_other {H : Array Point2D}
    (hH : IsLowerLeftConvexChain H.toList) {sp : BlueRedSplit} (hsp : sp.Valid H)
    {T_B : ArcTri} (hvt : T_B.Valid sp.H_B.size 0 (sp.H_B.size - 1))
    (hlc : T_B.LocallyConvex sp.H_B)
    {g₁ g₂ : ℕ} (hg1 : g₁ ∈ sp.redGaps) (hg2 : g₂ ∈ sp.redGaps)
    {r1 r2 u : ℕ × ℕ × ℕ}
    (hr1 : T_B.cavRoot sp.H_B (sp.gapPt H g₁) g₁ = some r1)
    (hr2 : T_B.cavRoot sp.H_B (sp.gapPt H g₂) g₂ = some r2)
    (hdep : extRootDepth H sp T_B g₂ ≤ extRootDepth H sp T_B g₁)
    (hu1 : T_B.extCavMem sp.H_B (sp.gapPt H g₁) g₁ u)
    (hu2 : T_B.extCavMem sp.H_B (sp.gapPt H g₂) g₂ u) :
    let hm1 : ℕ × ℕ × ℕ := (T_B.triParent r1.1 r1.2.1 r1.2.2).getD r1
    T_B.extCavMem sp.H_B (sp.gapPt H g₂) g₂ hm1 := by
  dsimp only
  have hszB := hsp.1
  have hgs1 := BlueRedSplit.gap_mem_spec hsp hg1
  have hgs2 := BlueRedSplit.gap_mem_spec hsp hg2
  have hch1 := BlueRedSplit.insertGap_chain hH hsp hg1
  have hch2 := BlueRedSplit.insertGap_chain hH hsp hg2
  have hsp1 := (ArcTri.cavRoot_spec (by omega) hch1 T_B 0 (sp.H_B.size - 1) hvt hlc
    (Nat.zero_le _) (by omega)).2 r1.1 r1.2.1 r1.2.2 hr1
  have hsp2 := (ArcTri.cavRoot_spec (by omega) hch2 T_B 0 (sp.H_B.size - 1) hvt hlc
    (Nat.zero_le _) (by omega)).2 r2.1 r2.2.1 r2.2.2 hr2
  -- Helper: walking upward via `triParent` stays inside `extCavMem g` until reaching `hm(g)`:
  have hpar_dep : ∀ {a b c pa pb pc : ℕ}, T_B.HasTri a b c →
      T_B.triParent a b c = some (pa, pb, pc) →
      T_B.HasTri pa pb pc ∧ T_B.triDepth pa pb pc + 1 = T_B.triDepth a b c := by
    intro a b c pa pb pc ht hp
    have htbl := indexArcTriM_spec hvt
    dsimp only at htbl
    obtain ⟨id, hlt, ha, hb, hc⟩ := htbl.2.2.2.2.2.2.2.1 a b c ht
    have hnd := htbl.2.2.2.2.2.1 id hlt
    rw [ha, hb, hc] at hnd
    cases hnp : (indexArcTriM sp.H_B.size T_B).ret.nodes[id]!.parent with
    | none => rw [hnp] at hnd; simp [hp] at hnd
    | some pid =>
      rw [hnp] at hnd
      have hpeq := Option.some.inj (hp.symm.trans hnd.2.2.2)
      simp only [Prod.mk.injEq] at hpeq
      have hpnd := htbl.2.2.2.2.2.1 pid hnd.2.2.1
      -- Depth drops by 1 directly from `MatchesTable`:
      have hstep : (indexArcTriM sp.H_B.size T_B).ret.nodes[pid]!.depth + 1 =
          (indexArcTriM sp.H_B.size T_B).ret.nodes[id]!.depth := by
        have hds : ∀ (t : TagArcTri) (p : Option ℕ) (d : ℕ),
            t.MatchesTable (indexArcTriM sp.H_B.size T_B).ret.nodes p d →
            (match p with
              | none => True
              | some q => (indexArcTriM sp.H_B.size T_B).ret.nodes[q]!.depth + 1 = d) →
            t.AllIds (fun x ↦ match (indexArcTriM sp.H_B.size T_B).ret.nodes[x]!.parent with
              | none => True | some q => (indexArcTriM sp.H_B.size T_B).ret.nodes[q]!.depth + 1 =
                (indexArcTriM sp.H_B.size T_B).ret.nodes[x]!.depth) := by
          intro t
          induction t with
          | edge _ _ => intro _ _ _ _; trivial
          | tri tid _ _ _ L R ihL ihR =>
            intro p d ⟨_, htn, hmL, hmR⟩ hpd'
            exact ⟨by simpa [htn] using hpd',
              ihL (some tid) (d + 1) hmL (by simp [htn]),
              ihR (some tid) (d + 1) hmR (by simp [htn])⟩
        by_contra hne
        apply htbl.2.2.2.2.2.2.2.2.1 id hlt
        apply allIds_mono_sel _ (hds _ none 0 htbl.2.2.2.2.1 trivial)
        intro x hx hxe; subst hxe; rw [hnp] at hx; exact hne hx
      rcases hpeq with ⟨rfl, rfl, rfl⟩
      exact ⟨hpnd.1, by omega⟩
  -- Iterated parent helper for `extCavMem`:
  let iterP : ℕ → ℕ × ℕ × ℕ → Option (ℕ × ℕ × ℕ) :=
    Nat.rec (fun x ↦ some x) (fun _ ih x ↦ (ih x).bind (fun v ↦ T_B.triParent v.1 v.2.1 v.2.2))
  have hiter_ext : ∀ (g : ℕ) (hg : g ∈ sp.redGaps) (rg : ℕ × ℕ × ℕ)
      (hrg : T_B.cavRoot sp.H_B (sp.gapPt H g) g = some rg)
      (x : ℕ × ℕ × ℕ) (hx : T_B.extCavMem sp.H_B (sp.gapPt H g) g x),
      let hmg := (T_B.triParent rg.1 rg.2.1 rg.2.2).getD rg
      let dg := extRootDepth H sp T_B g
      dg ≤ T_B.triDepth x.1 x.2.1 x.2.2 ∧
      ∀ k ≤ T_B.triDepth x.1 x.2.1 x.2.2 - dg,
        ∃ v, iterP k x = some v ∧ T_B.extCavMem sp.H_B (sp.gapPt H g) g v ∧
          T_B.triDepth v.1 v.2.1 v.2.2 + k = T_B.triDepth x.1 x.2.1 x.2.2 ∧
          (k = T_B.triDepth x.1 x.2.1 x.2.2 - dg → v = hmg) := by
    intro g hg rg hrg x hx
    dsimp only
    have hgs := BlueRedSplit.gap_mem_spec hsp hg
    have hch := BlueRedSplit.insertGap_chain hH hsp hg
    have hspg := (ArcTri.cavRoot_spec (by omega) hch T_B 0 (sp.H_B.size - 1) hvt hlc
      (Nat.zero_le _) (by omega)).2 rg.1 rg.2.1 rg.2.2 hrg
    have hdg_eq : extRootDepth H sp T_B g =
        T_B.triDepth ((T_B.triParent rg.1 rg.2.1 rg.2.2).getD rg).1
          ((T_B.triParent rg.1 rg.2.1 rg.2.2).getD rg).2.1
          ((T_B.triParent rg.1 rg.2.1 rg.2.2).getD rg).2.2 := by
      simp only [extRootDepth, hrg]
      cases T_B.triParent rg.1 rg.2.1 rg.2.2 <;> rfl
    have hstep_up : ∀ v, T_B.extCavMem sp.H_B (sp.gapPt H g) g v →
        extRootDepth H sp T_B g ≤ T_B.triDepth v.1 v.2.1 v.2.2 ∧
        (T_B.triDepth v.1 v.2.1 v.2.2 = extRootDepth H sp T_B g →
          v = (T_B.triParent rg.1 rg.2.1 rg.2.2).getD rg) ∧
        (extRootDepth H sp T_B g < T_B.triDepth v.1 v.2.1 v.2.2 →
          ∃ p, T_B.triParent v.1 v.2.1 v.2.2 = some p ∧
            T_B.extCavMem sp.H_B (sp.gapPt H g) g p ∧
            T_B.triDepth p.1 p.2.1 p.2.2 + 1 = T_B.triDepth v.1 v.2.1 v.2.2) := by
      intro v hv
      rcases hv with ⟨htv, hcv⟩ | ⟨ra, rb, rc, hrg', hvp⟩
      · have hdv := (hspg.2.2.1 v.1 v.2.1 v.2.2 htv hcv).2.2.2
        cases hpr : T_B.triParent rg.1 rg.2.1 rg.2.2 with
        | none =>
          have hdg : extRootDepth H sp T_B g = T_B.triDepth rg.1 rg.2.1 rg.2.2 := by
            simp [extRootDepth, hrg, hpr]
          refine ⟨by omega, fun hdeq ↦ ?_, fun hlt ↦ ?_⟩
          · rcases hspg.2.2.2 v.1 v.2.1 v.2.2 htv hcv with ⟨h1, h2, h3⟩ | ⟨pa, pb, pc, hp, htP, hcP⟩
            · exact Prod.ext h1 (Prod.ext h2 h3)
            · have := (hpar_dep htv hp).2
              have := (hspg.2.2.1 pa pb pc htP hcP).2.2.2; omega
          · rcases hspg.2.2.2 v.1 v.2.1 v.2.2 htv hcv with ⟨h1, h2, h3⟩ | ⟨pa, pb, pc, hp, htP, hcP⟩
            · rw [h1, h2, h3] at hlt; omega
            · exact ⟨(pa, pb, pc), hp, Or.inl ⟨htP, hcP⟩, (hpar_dep htv hp).2⟩
        | some pr =>
          rcases pr with ⟨pa, pb, pc⟩
          have hpr_dep := hpar_dep hspg.1 hpr
          have hdg : extRootDepth H sp T_B g = T_B.triDepth pa pb pc := by
            simp [extRootDepth, hrg, hpr]
          refine ⟨by omega, fun hdeq ↦ by omega, fun hlt ↦ ?_⟩
          rcases hspg.2.2.2 v.1 v.2.1 v.2.2 htv hcv with ⟨h1, h2, h3⟩ | ⟨qa, qb, qc, hp, htP, hcP⟩
          · have hveq : v = rg := Prod.ext h1 (Prod.ext h2 h3)
            rw [hveq]
            exact ⟨(pa, pb, pc), hpr, Or.inr ⟨rg.1, rg.2.1, rg.2.2, hrg, hpr⟩, hpr_dep.2⟩
          · exact ⟨(qa, qb, qc), hp, Or.inl ⟨htP, hcP⟩, (hpar_dep htv hp).2⟩
      · have heq : (ra, rb, rc) = rg := Option.some.inj (hrg'.symm.trans hrg)
        have hvp' : T_B.triParent rg.1 rg.2.1 rg.2.2 = some v := by
          rcases rg with ⟨rg1, rg2, rg3⟩
          simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩; exact hvp
        have hdg : extRootDepth H sp T_B g = T_B.triDepth v.1 v.2.1 v.2.2 := by
          simp [extRootDepth, hrg, hvp']
        exact ⟨by omega, fun _ ↦ by simp [hvp'], fun hlt ↦ by omega⟩
    have hsu_x := (hstep_up x hx).1
    refine ⟨hsu_x, ?_⟩
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨x, rfl, hx, by omega, fun heq ↦ (hstep_up x hx).2.1 (by omega)⟩
    | succ k ih =>
      intro hk
      obtain ⟨v, hit, hv, hdv, _⟩ := ih (by omega)
      obtain ⟨p, hvp, hp_mem, hdp⟩ := (hstep_up v hv).2.2 (by omega)
      refine ⟨p, ?_, hp_mem, by omega, fun heq ↦ (hstep_up p hp_mem).2.1 (by omega)⟩
      change (iterP k x).bind (fun w ↦ T_B.triParent w.1 w.2.1 w.2.2) = some p
      rw [hit]; exact hvp
  obtain ⟨hd1, hit1⟩ := hiter_ext g₁ hg1 r1 hr1 u hu1
  obtain ⟨hd2, hit2⟩ := hiter_ext g₂ hg2 r2 hr2 u hu2
  let k := T_B.triDepth u.1 u.2.1 u.2.2 - extRootDepth H sp T_B g₁
  obtain ⟨v1, he1, _, _, hv1_eq⟩ := hit1 k le_rfl
  obtain ⟨v2, he2, hv2_mem, _, _⟩ := hit2 k (by omega)
  have h12 : v1 = v2 := Option.some.inj (he1.symm.trans he2)
  rw [hv1_eq rfl] at h12
  exact h12 ▸ hv2_mem

/-- **Main Specification of `selectCrimsonM`**:
Runs in `≤ 1500 * H.size` ticks, selects a `Nodup` subset `selected ⊆ sp.redGaps` with
`H.size ≤ 960 * selected.length`, sets `isCrim[g]! = true ↔ g ∈ selected`, and guarantees:
- If `isFastPath = true`: every `g ∈ selected` has EMPTY cavity in `T_B`.
- If `isFastPath = false`: every `g ∈ selected` has NON-EMPTY cavity in `T_B`, `selected` has
  pairwise-disjoint extended cavities `M(g) = K(g) ∪ {parent(h(g))}`, and `rootMap[id]! = some g`
  iff `g ∈ selected` and `id` is `cavRoot(g)`. -/
theorem selectCrimsonM_spec {H : Array Point2D} (hH : IsLowerLeftConvexChain H.toList)
    (hn : 40 ≤ H.size) {T_B : ArcTri}
    (hvt : T_B.Valid (splitBlueRedM H).ret.H_B.size 0 ((splitBlueRedM H).ret.H_B.size - 1))
    (hlc : T_B.LocallyConvex (splitBlueRedM H).ret.H_B) :
    let sp := (splitBlueRedM H).ret
    let tbl := (indexArcTriM sp.H_B.size T_B).ret
    let ch := (selectCrimsonM H sp tbl).ret
    (selectCrimsonM H sp tbl).time ≤ 1500 * H.size ∧
    ch.selected.Nodup ∧
    (∀ g ∈ ch.selected, g ∈ sp.redGaps) ∧
    H.size ≤ 960 * ch.selected.length ∧
    ch.isCrim.size = sp.gapRed.size ∧
    (∀ g < sp.gapRed.size, ch.isCrim[g]! = true ↔ g ∈ ch.selected) ∧
    ch.rootMap.size = tbl.nodes.size ∧
    (ch.isFastPath = true →
      ∀ g ∈ ch.selected, ∀ a b c, T_B.HasTri a b c →
        ¬ inCavity sp.H_B[a]! sp.H_B[b]! sp.H_B[c]! (sp.gapPt H g)) ∧
    (ch.isFastPath = false →
      (∀ g ∈ ch.selected, (T_B.cavRoot sp.H_B (sp.gapPt H g) g).isSome) ∧
      (∀ g₁ ∈ ch.selected, ∀ g₂ ∈ ch.selected, g₁ ≠ g₂ →
        ∀ u, ¬(T_B.extCavMem sp.H_B (sp.gapPt H g₁) g₁ u ∧
               T_B.extCavMem sp.H_B (sp.gapPt H g₂) g₂ u)) ∧
      (∀ id < tbl.nodes.size, ∀ g, ch.rootMap[id]! = some g ↔
        g ∈ ch.selected ∧
        T_B.cavRoot sp.H_B (sp.gapPt H g) g =
          some (tbl.nodes[id]!.l, tbl.nodes[id]!.m, tbl.nodes[id]!.r))) := by
  dsimp only
  have hsp : (splitBlueRedM H).ret.Valid H := BlueRedSplit.valid_of_splitBlueRedM hH hn
  have hpack := exists_small_isolated_cavities hH hn hvt hlc
  dsimp only at hpack
  generalize hsp_eq : (splitBlueRedM H).ret = sp at hvt hlc hsp hpack ⊢
  clear hsp_eq
  have hszB := hsp.1
  have hB2 := hsp.2.1
  have hgap_sz := hsp.2.2.2.2.2.2.1
  have htbl := indexArcTriM_spec hvt
  dsimp only at htbl
  set tbl := (indexArcTriM sp.H_B.size T_B).ret
  have hB_lb : 3 ≤ sp.H_B.size := by
    have hstep_le : ∀ k (hk : k < sp.origB.size), sp.origB[k] ≤ 2 * k := by
      intro k
      induction k with
      | zero => intro hk; have := hsp.2.2.2.2.1; rw [getElem!_pos sp.origB 0 hk] at this; omega
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have hg := hsp.2.2.2.2.2.2.2.2.2.2.1 k hk
        cases hgk : sp.gapRed[k]! with
        | none => rw [hgk] at hg; dsimp only at hg; omega
        | some r => rw [hgk] at hg; dsimp only at hg; omega
    have hlast := hstep_le (sp.origB.size - 1) (by omega)
    have hl_eq := hsp.2.2.2.2.2.1
    rw [getElem!_pos sp.origB (sp.origB.size - 1) (by omega)] at hl_eq
    omega
  have hT_pos : T_B.numTris > 0 := by have := ArcTri.numTris_eq hvt; omega
  have hred_len : sp.redGaps.length ≤ sp.gapRed.size := by
    have hnd : sp.redGaps.Nodup := hsp.2.2.2.2.2.2.2.2.2.2.2.2.imp (fun h ↦ h.ne)
    have hsub : sp.redGaps ⊆ List.range sp.gapRed.size := by
      intro g hg; exact List.mem_range.mpr ((hsp.2.2.2.2.2.2.2.2.2.2.2.1 g).mp hg).1
    simpa using List.Nodup.length_le_of_subset hnd hsub
  have hcls := classifyGapsM_spec hH hsp hvt hlc hT_pos sp.redGaps [] [] (fun _ h ↦ h)
  dsimp only at hcls
  have hcls_t : (classifyGapsM H sp tbl sp.redGaps [] []).time = sp.redGaps.length := hcls.1
  set isNE : ℕ → Bool := fun g ↦ (T_B.cavRoot sp.H_B (sp.gapPt H g) g).isSome
  set emptyList := sp.redGaps.filter (fun g ↦ !isNE g)
  set neList := sp.redGaps.filter isNE
  have hemp_eq : (classifyGapsM H sp tbl sp.redGaps [] []).ret.1 = emptyList := by
    simpa using hcls.2.1
  have hne_eq : (classifyGapsM H sp tbl sp.redGaps [] []).ret.2 = neList := by
    simpa using hcls.2.2
  have hred_nd : sp.redGaps.Nodup := hsp.2.2.2.2.2.2.2.2.2.2.2.2.imp (fun h ↦ h.ne)
  have hB_le : 2 * sp.H_B.size ≤ H.size + 4 := hsp.2.2.1
  have hN_le : tbl.nodes.size = sp.H_B.size - 2 := by
    have := ArcTri.numTris_eq hvt; omega
  have hgap_le : sp.gapRed.size = sp.H_B.size - 1 :=
    Nat.eq_sub_of_add_eq (hgap_sz.trans hszB.symm)
  simp only [selectCrimsonM, TimeM.ret_bind, TimeM.time_bind, hemp_eq, hne_eq]
  split_ifs with hfast
  · -- Fast Path A: `H.size ≤ 20 * emptyList.length`
    have hsb := setBoolsM_spec emptyList (Array.replicate sp.gapRed.size false)
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, TimeM.ret_pure, TimeM.time_pure,
      add_zero]
    have hemp_le : emptyList.length ≤ sp.redGaps.length := List.length_filter_le _ _
    refine ⟨by omega, hred_nd.filter _, fun g hg ↦ (List.mem_filter.mp hg).1, by omega,
      by simpa using hsb.2.1, ?_, by simp, ?_, fun h ↦ by simp at h⟩
    · intro g hg
      rw [hsb.2.2 g (by simpa using hg)]
      simp [hg]
    · intro _ g hg a b c ht
      have hg_red := (List.mem_filter.mp hg).1
      have hne_f : (T_B.cavRoot sp.H_B (sp.gapPt H g) g).isSome = false := by
        simpa [isNE] using (List.mem_filter.mp hg).2
      have hnone : T_B.cavRoot sp.H_B (sp.gapPt H g) g = none :=
        Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hne_f)
      have hgs := BlueRedSplit.gap_mem_spec hsp hg_red
      have hch := BlueRedSplit.insertGap_chain hH hsp hg_red
      exact (ArcTri.cavRoot_spec (by omega) hch T_B 0 (sp.H_B.size - 1) hvt hlc
        (Nat.zero_le _) (by omega)).1 hnone a b c ht
  · -- Path B: `¬ (H.size ≤ 20 * emptyList.length)`
    -- Obtain `I_small` from `exists_small_isolated_cavities` (`LinearMinPack.lean`):
    obtain ⟨I_small, hIs_nd, hIs_ne, hIs_sz, hIs_cav, hIs_disj⟩ := hpack.resolve_left hfast
    -- Prove properties of `extractCandsM`, `flattenBucketsDescM`, and `greedyMarkM`:
    set numN := tbl.nodes.size
    let validCand : ℕ × ℕ × List ℕ → ℕ → Prop := fun c dep ↦
      c.1 ∈ neList ∧ c.2.1 < numN ∧
      T_B.cavRoot sp.H_B (sp.gapPt H c.1) c.1 =
        some (tbl.nodes[c.2.1]!.l, tbl.nodes[c.2.1]!.m, tbl.nodes[c.2.1]!.r) ∧
      extRootDepth H sp T_B c.1 = dep ∧
      c.2.2.length ≤ 481 ∧
      (∀ id ∈ c.2.2, id < numN) ∧
      (∀ id, id ∈ c.2.2 ↔ id < numN ∧
        T_B.extCavMem sp.H_B (sp.gapPt H c.1) c.1
          (tbl.nodes[id]!.l, tbl.nodes[id]!.m, tbl.nodes[id]!.r))
    have hextr : ∀ (gs : List ℕ) (b : Array (List (ℕ × ℕ × List ℕ))),
        (∀ g ∈ gs, g ∈ neList) → b.size = numN + 1 →
        (∀ d < b.size, ∀ c ∈ b[d]!, validCand c d) →
        let b' := (extractCandsM H sp tbl gs b).ret
        (extractCandsM H sp tbl gs b).time ≤ 961 * gs.length ∧
        b'.size = numN + 1 ∧
        (∀ d < b'.size, ∀ c ∈ b'[d]!, validCand c d) ∧
        (∀ d < b.size, ∀ c ∈ b[d]!, c ∈ b'[d]!) ∧
        (∀ g ∈ gs, (T_B.cavList sp.H_B (sp.gapPt H g)).length ≤ 480 →
          ∃ d < b'.size, ∃ hid extIds, (g, hid, extIds) ∈ b'[d]!) := by
      intro gs
      induction gs with
      | nil =>
        intro b _ hb hvb
        exact ⟨by simp [extractCandsM], hb, hvb, fun _ _ _ h ↦ h, fun _ h ↦ nomatch h⟩
      | cons g gs ih =>
        intro b hmem hb hvb
        have hg_ne := hmem g (List.mem_cons_self ..)
        have hg_red := (List.mem_filter.mp hg_ne).1
        have hgs := BlueRedSplit.gap_mem_spec hsp hg_red
        have hch := BlueRedSplit.insertGap_chain hH hsp hg_red
        obtain ⟨bid, hbid, hblt, hbt⟩ := htbl.2.2.2.2.2.2.2.2.2 g (by omega) hT_pos
        have hne_s : (T_B.cavRoot sp.H_B (sp.gapPt H g) g).isSome = true :=
          (List.mem_filter.mp hg_ne).2
        cases hcr_g : T_B.cavRoot sp.H_B (sp.gapPt H g) g with
        | none => simp [hcr_g] at hne_s
        | some rg =>
          rcases rg with ⟨ra, rb, rc⟩
          have hb_iff := (ArcTri.bndTriOf_inCavity_iff (by omega) hch T_B 0 (sp.H_B.size - 1)
            hvt hlc (Nat.zero_le _) (by omega)).2 _ _ _ hbt
          have hcr_sp := (ArcTri.cavRoot_spec (by omega) hch T_B 0 (sp.H_B.size - 1) hvt hlc
            (Nat.zero_le _) (by omega)).2 ra rb rc hcr_g
          have hbid_cav : inCavity sp.H_B[tbl.nodes[bid]!.l]! sp.H_B[tbl.nodes[bid]!.m]!
              sp.H_B[tbl.nodes[bid]!.r]! (sp.gapPt H g) :=
            hb_iff.2.mpr ⟨ra, rb, rc, hcr_sp.1, hcr_sp.2.1⟩
          have hwup := walkUpCavM_spec hH hsp hvt hlc hg_red hcr_g 480 bid hblt hbid_cav
          have hwup_t := walkUpCavM_time tbl.nodes sp.H_B (sp.gapPt H g) 480 bid
          simp only [extractCandsM, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, hbid,
            List.length_cons]
          cases hw : (walkUpCavM tbl.nodes sp.H_B (sp.gapPt H g) 480 bid).ret with
          | none =>
            dsimp only
            have hrec := ih b (fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx)) hb hvb
            refine ⟨by omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
            intro g0 hg0 hsmall
            rcases List.mem_cons.mp hg0 with heq_g | hg0'
            · subst g0
              -- Impossible: `|K(g)| ≤ 480` implies `depth(bid) - depth(ra,rb,rc) < 480`, so
              -- `walkUpCavM` cannot return `none`!
              exfalso
              have hdep_lt : T_B.triDepth tbl.nodes[bid]!.l tbl.nodes[bid]!.m tbl.nodes[bid]!.r -
                  T_B.triDepth ra rb rc < 480 := by
                -- Walk `k = 0 .. d` via `triParent` yields `d + 1` distinct elements in `cavList`:
                let d := T_B.triDepth tbl.nodes[bid]!.l tbl.nodes[bid]!.m tbl.nodes[bid]!.r -
                  T_B.triDepth ra rb rc
                let iterP : ℕ → ℕ × ℕ × ℕ → Option (ℕ × ℕ × ℕ) :=
                  Nat.rec (fun x ↦ some x)
                    (fun _ ih x ↦ (ih x).bind (fun v ↦ T_B.triParent v.1 v.2.1 v.2.2))
                have hpath : ∀ m ≤ d, ∃ v, iterP m (tbl.nodes[bid]!.l, tbl.nodes[bid]!.m,
                    tbl.nodes[bid]!.r) = some v ∧
                    T_B.HasTri v.1 v.2.1 v.2.2 ∧
                    inCavity sp.H_B[v.1]! sp.H_B[v.2.1]! sp.H_B[v.2.2]! (sp.gapPt H g) ∧
                    T_B.triDepth v.1 v.2.1 v.2.2 + m =
                      T_B.triDepth tbl.nodes[bid]!.l tbl.nodes[bid]!.m tbl.nodes[bid]!.r := by
                  intro m
                  induction m with
                  | zero => intro _; exact ⟨_, rfl, hb_iff.1, hbid_cav, by dsimp only; omega⟩
                  | succ m ihm =>
                    intro hm
                    obtain ⟨v, hv_it, hv_t, hv_c, hv_d⟩ := ihm (by omega)
                    have hv_ne : ¬(v.1 = ra ∧ v.2.1 = rb ∧ v.2.2 = rc) := by
                      rintro ⟨h1, h2, h3⟩; rw [h1, h2, h3] at hv_d; omega
                    rcases hcr_sp.2.2.2 v.1 v.2.1 v.2.2 hv_t hv_c with heq | ⟨pa, pb, pc, hp, htP,
                      hcP⟩
                    · exact (hv_ne heq).elim
                    · -- `depth(pa,pb,pc) + 1 = depth(v)`:
                      have hd_step : T_B.triDepth pa pb pc + 1 = T_B.triDepth v.1 v.2.1 v.2.2 := by
                        obtain ⟨idv, hltv, ha, hb', hc'⟩ :=
                          htbl.2.2.2.2.2.2.2.1 v.1 v.2.1 v.2.2 hv_t
                        have hndv := htbl.2.2.2.2.2.1 idv hltv
                        rw [ha, hb', hc'] at hndv
                        cases hnp : tbl.nodes[idv]!.parent with
                        | none => rw [hnp] at hndv; simp [hp] at hndv
                        | some pid =>
                          rw [hnp] at hndv
                          have hpeq := Option.some.inj (hp.symm.trans hndv.2.2.2)
                          simp only [Prod.mk.injEq] at hpeq
                          have hpnd := htbl.2.2.2.2.2.1 pid hndv.2.2.1
                          have hds : tbl.nodes[pid]!.depth + 1 = tbl.nodes[idv]!.depth := by
                            have haux : ∀ (t : TagArcTri) (p : Option ℕ) (dp : ℕ),
                                t.MatchesTable tbl.nodes p dp →
                                (match p with | none => True | some q => tbl.nodes[q]!.depth + 1 =
                                  dp) →
                                t.AllIds (fun x ↦ match tbl.nodes[x]!.parent with
                                  | none => True | some q => tbl.nodes[q]!.depth + 1 =
                                    tbl.nodes[x]!.depth) := by
                              intro t
                              induction t with
                              | edge _ _ => intro _ _ _ _; trivial
                              | tri tid _ _ _ L R ihL ihR =>
                                intro p dp ⟨_, htn, hmL, hmR⟩ hpd'
                                exact ⟨by simpa [htn] using hpd',
                                  ihL (some tid) (dp + 1) hmL (by simp [htn]),
                                  ihR (some tid) (dp + 1) hmR (by simp [htn])⟩
                            by_contra hne
                            apply htbl.2.2.2.2.2.2.2.2.1 idv hltv
                            apply allIds_mono_sel _ (haux _ none 0 htbl.2.2.2.2.1 trivial)
                            intro x hx hxe; subst hxe; rw [hnp] at hx; exact hne hx
                          rcases hpeq with ⟨rfl, rfl, rfl⟩
                          omega
                      exact ⟨(pa, pb, pc), by
                        change (iterP m _).bind (fun w ↦ T_B.triParent w.1 w.2.1 w.2.2) = _
                        rw [hv_it]; exact hp, htP, hcP, by dsimp only; omega⟩
                let chain := (List.range (d + 1)).map (fun m ↦
                  (iterP m (tbl.nodes[bid]!.l, tbl.nodes[bid]!.m, tbl.nodes[bid]!.r)).getD (0, 0,
                    0))
                have hch_nd : chain.Nodup := by
                  rw [List.nodup_map_iff_inj_on List.nodup_range]
                  intro m1 hm1 m2 hm2 heq
                  obtain ⟨v1, hv1, _, _, hd1⟩ := hpath m1 (by have := List.mem_range.mp hm1; omega)
                  obtain ⟨v2, hv2, _, _, hd2⟩ := hpath m2 (by have := List.mem_range.mp hm2; omega)
                  simp only [hv1, hv2, Option.getD_some] at heq
                  rw [heq] at hd1; omega
                have hch_sub : chain ⊆ T_B.cavList sp.H_B (sp.gapPt H g) := by
                  intro x hx
                  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
                  have hm' := List.mem_range.mp hm
                  obtain ⟨v, hv_it, hv_t, hv_c, _⟩ := hpath m (by omega)
                  simp only [hv_it, Option.getD_some]
                  exact ArcTri.mem_cavList_iff.mpr ⟨hv_t, hv_c⟩
                have hle_cav := List.Nodup.length_le_of_subset hch_nd hch_sub
                simp only [chain, List.length_map, List.length_range] at hle_cav
                omega
              obtain ⟨hid, hh⟩ := hwup.2 hdep_lt
              rw [hw] at hh; simp at hh
            · exact hrec.2.2.2.2 g0 hg0' hsmall
          | some hid =>
            dsimp only
            simp only [TimeM.ret_bind, TimeM.time_bind]
            obtain ⟨hhid_lt, hla, hmb, hrc⟩ := hwup.1 hid hw
            have hdn_t := collectDownCavM_time tbl.nodes sp.H_B (sp.gapPt H g) 480 [hid] []
            obtain ⟨sub, hrsub, hmsub, hst, _⟩ := TagArcTri.exists_subtree_of_id
              (by rw [htbl.2.1]; exact hvt) htbl.2.2.2.2.1 hid
              (htbl.2.2.2.2.2.2.2.2.1 hid hhid_lt)
            have hsub_cav := subCavIds_exact hH hsp hvt hlc hg_red hcr_g hhid_lt ⟨hla, hmb, hrc⟩
              hrsub hmsub (by rw [← htbl.2.1]; exact hst)
            dsimp only at hsub_cav
            have hcd := collectDownCavM_spec tbl.nodes sp.H_B (sp.gapPt H g) 480 [sub] []
              (fun s hs ↦ by
                simp only [List.mem_singleton] at hs; subst s
                exact ⟨_, _, hmsub⟩)
              (fun s hs ↦ by
                simp only [List.mem_singleton] at hs; subst s
                cases sub with
                | edge _ _ => simp [TagArcTri.rootId_edge] at hrsub
                | tri tid a b c L R =>
                  simp only [TagArcTri.rootId_tri, Option.some.injEq] at hrsub; subst tid
                  rcases hmsub with ⟨_, hnd, _, _⟩
                  have ha : a = ra := by rw [← hla, hnd]
                  have hb' : b = rb := by rw [← hmb, hnd]
                  have hc' : c = rc := by rw [← hrc, hnd]
                  exact ⟨hid, a, b, c, L, R, rfl, by rw [ha, hb', hc']; exact hcr_sp.2.1⟩)
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filterMap_cons,
              List.filterMap_nil, hrsub] at hcd
            cases hcav : (collectDownCavM tbl.nodes sp.H_B (sp.gapPt H g) 480 [hid] []).ret with
            | none =>
              dsimp only
              have hrec := ih b (fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx)) hb hvb
              refine ⟨by omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
              intro g0 hg0 hsmall
              rcases List.mem_cons.mp hg0 with heq_g | hg0'
              · subst g0; exfalso
                have h1 := hcd.1 (by omega)
                rw [hcav] at h1; simp at h1
              · exact hrec.2.2.2.2 g0 hg0' hsmall
            | some cav =>
              dsimp only
              have hlen_le : (subCavIds sp.H_B (sp.gapPt H g) sub).length ≤ 480 := by
                by_contra hgt; push Not at hgt
                have := hcd.2 hgt; rw [hcav] at this; simp at this
              have hcav_eq : cav = (subCavIds sp.H_B (sp.gapPt H g) sub).reverse := by
                have := hcd.1 hlen_le; rw [hcav] at this
                simpa using Option.some.inj this
              let extPair := match tbl.nodes[hid]!.parent with
                | none => (cav, tbl.nodes[hid]!.depth)
                | some pid => (pid :: cav, tbl.nodes[pid]!.depth)
              set extIds := extPair.1
              set extDep := extPair.2
              have hdep_eq : extRootDepth H sp T_B g = extDep := by
                have hnd_h := htbl.2.2.2.2.2.1 hid hhid_lt
                simp only [extRootDepth, hcr_g, extDep, extPair]
                cases hnp : tbl.nodes[hid]!.parent with
                | none =>
                  rw [hnp] at hnd_h
                  have htp : T_B.triParent ra rb rc = none := by
                    rw [← hla, ← hmb, ← hrc]; exact hnd_h.2.2
                  rw [htp, ← hla, ← hmb, ← hrc]; exact hnd_h.2.1.symm
                | some pid =>
                  rw [hnp] at hnd_h
                  have htp : T_B.triParent ra rb rc =
                      some (tbl.nodes[pid]!.l, tbl.nodes[pid]!.m, tbl.nodes[pid]!.r) := by
                    rw [← hla, ← hmb, ← hrc]; exact hnd_h.2.2.2
                  rw [htp]
                  exact (htbl.2.2.2.2.2.1 pid hnd_h.2.2.1).2.1.symm
              -- Depth `< numN` (since `T_B` has `numN` triangles, every depth `< numN`):
              have hdep_lt : extDep < numN + 1 := by
                have hdep_bnd : ∀ (t : TagArcTri) (p : Option ℕ) (d : ℕ),
                    t.MatchesTable tbl.nodes p d →
                    t.AllIds (fun x ↦ tbl.nodes[x]!.depth < d + t.numTris) := by
                  intro t
                  induction t with
                  | edge _ _ => intro _ _ _; trivial
                  | tri tid _ _ _ L R ihL ihR =>
                    intro p d ⟨_, htn, hmL, hmR⟩
                    refine ⟨by simp [htn, TagArcTri.numTris_tri],
                      allIds_mono_sel (fun x hx ↦ by simp only [TagArcTri.numTris_tri]; omega)
                        (ihL _ _ hmL),
                      allIds_mono_sel (fun x hx ↦ by simp only [TagArcTri.numTris_tri]; omega)
                        (ihR _ _ hmR)⟩
                have hall_d := hdep_bnd tbl.tag none 0 htbl.2.2.2.2.1
                have hlt_any : ∀ x < numN, tbl.nodes[x]!.depth < numN := by
                  intro x hx
                  by_contra hge
                  apply htbl.2.2.2.2.2.2.2.2.1 x hx
                  apply allIds_mono_sel _ hall_d
                  intro y hy hyx; subst hyx
                  rw [TagArcTri.numTris_eraseTag, htbl.2.1, ← htbl.2.2.1] at hy
                  omega
                have hnd_h := htbl.2.2.2.2.2.1 hid hhid_lt
                dsimp only [extDep, extPair]
                cases hnp : tbl.nodes[hid]!.parent with
                | none => dsimp only; have := hlt_any hid hhid_lt; omega
                | some pid =>
                  rw [hnp] at hnd_h; dsimp only
                  have := hlt_any pid hnd_h.2.2.1; omega
              have hvc : validCand (g, hid, extIds) extDep := by
                have hnd_h := htbl.2.2.2.2.2.1 hid hhid_lt
                refine ⟨hg_ne, hhid_lt, by rw [hla, hmb, hrc]; exact hcr_g, hdep_eq, ?_, ?_, ?_⟩
                · dsimp only [extIds, extPair]
                  cases tbl.nodes[hid]!.parent <;> simp [hcav_eq] <;> omega
                · intro id hid_m
                  dsimp only [extIds, extPair] at hid_m
                  cases hnp : tbl.nodes[hid]!.parent with
                  | none =>
                    rw [hnp] at hid_m; rw [hcav_eq, List.mem_reverse] at hid_m
                    exact (hsub_cav.2.1 id).mp hid_m |>.1
                  | some pid =>
                    rw [hnp] at hid_m hnd_h
                    rcases List.mem_cons.mp hid_m with rfl | hid_c
                    · exact hnd_h.2.2.1
                    · rw [hcav_eq, List.mem_reverse] at hid_c
                      exact (hsub_cav.2.1 id).mp hid_c |>.1
                · intro id
                  dsimp only [extIds, extPair]
                  cases hnp : tbl.nodes[hid]!.parent with
                  | none =>
                    rw [hnp] at hnd_h
                    have htp : T_B.triParent ra rb rc = none := by
                      rw [← hla, ← hmb, ← hrc]; exact hnd_h.2.2
                    rw [hcav_eq, List.mem_reverse, hsub_cav.2.1 id]
                    constructor
                    · rintro ⟨hlt, hc⟩
                      exact ⟨hlt, Or.inl ⟨(htbl.2.2.2.2.2.1 id hlt).1, hc⟩⟩
                    · rintro ⟨hlt, ⟨_, hc⟩ | ⟨r1, r2, r3, hr', hp'⟩⟩
                      · exact ⟨hlt, hc⟩
                      · have heq := Option.some.inj (hr'.symm.trans hcr_g)
                        simp only [Prod.mk.injEq] at heq
                        rcases heq with ⟨rfl, rfl, rfl⟩
                        rw [htp] at hp'; simp at hp'
                  | some pid =>
                    rw [hnp] at hnd_h
                    have htp : T_B.triParent ra rb rc =
                        some (tbl.nodes[pid]!.l, tbl.nodes[pid]!.m, tbl.nodes[pid]!.r) := by
                      rw [← hla, ← hmb, ← hrc]; exact hnd_h.2.2.2
                    rw [List.mem_cons, hcav_eq, List.mem_reverse, hsub_cav.2.1 id]
                    constructor
                    · rintro (rfl | ⟨hlt, hc⟩)
                      · exact ⟨hnd_h.2.2.1, Or.inr ⟨ra, rb, rc, hcr_g, htp⟩⟩
                      · exact ⟨hlt, Or.inl ⟨(htbl.2.2.2.2.2.1 id hlt).1, hc⟩⟩
                    · rintro ⟨hlt, ⟨_, hc⟩ | ⟨r1, r2, r3, hr', hp'⟩⟩
                      · exact Or.inr ⟨hlt, hc⟩
                      · left
                        have heq := Option.some.inj (hr'.symm.trans hcr_g)
                        simp only [Prod.mk.injEq] at heq
                        rcases heq with ⟨rfl, rfl, rfl⟩
                        rw [htp] at hp'
                        have hpeq := Option.some.inj hp'
                        simp only [Prod.mk.injEq] at hpeq
                        exact htbl.2.2.2.2.2.2.1 id pid hlt hnd_h.2.2.1
                          hpeq.1.symm hpeq.2.1.symm hpeq.2.2.symm
              set b1 := b.set! extDep ((g, hid, extIds) :: b[extDep]!)
              have hb1_sz : b1.size = numN + 1 := by simp [b1, Array.set!_eq_setIfInBounds, hb]
              have hvb1 : ∀ d < b1.size, ∀ c ∈ b1[d]!, validCand c d := by
                intro d hd c hc
                simp only [b1, Array.set!_eq_setIfInBounds] at hc
                by_cases hde : d = extDep
                · rw [hde] at hc hd ⊢
                  rw [getElem!_pos _ extDep (by simp [hb]; omega),
                    Array.getElem_setIfInBounds_self (by simp [hb]; omega)] at hc
                  rcases List.mem_cons.mp hc with rfl | hc'
                  · exact hvc
                  · exact hvb extDep (by omega) c hc'
                · rw [getElem!_pos _ d (by simp [hb]; omega),
                    Array.getElem_setIfInBounds_ne (by simp [hb]; omega) (Ne.symm hde),
                    ← getElem!_pos b d (by omega)] at hc
                  exact hvb d (by omega) c hc
              have hrec := ih b1 (fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx)) hb1_sz hvb1
              refine ⟨by omega, hrec.2.1, hrec.2.2.1, ?_, ?_⟩
              · intro d hd c hc
                apply hrec.2.2.2.1 d (by omega) c
                simp only [b1, Array.set!_eq_setIfInBounds]
                by_cases hde : d = extDep
                · rw [hde] at hc hd ⊢
                  rw [getElem!_pos _ extDep (by simp [hb]; omega),
                    Array.getElem_setIfInBounds_self (by simp [hb]; omega)]
                  exact List.mem_cons_of_mem _ hc
                · rw [getElem!_pos _ d (by simp [hb]; omega),
                    Array.getElem_setIfInBounds_ne (by simp [hb]; omega) (Ne.symm hde),
                    ← getElem!_pos b d (by omega)]
                  exact hc
              · intro g0 hg0 hsmall
                rcases List.mem_cons.mp hg0 with heq_g | hg0'
                · subst g0
                  refine ⟨extDep, by omega, hid, extIds, ?_⟩
                  apply hrec.2.2.2.1 extDep (by omega)
                  simp only [b1, Array.set!_eq_setIfInBounds]
                  rw [getElem!_pos _ extDep (by simp [hb]; omega),
                    Array.getElem_setIfInBounds_self (by simp [hb]; omega)]
                  exact List.mem_cons_self ..
                · exact hrec.2.2.2.2 g0 hg0' hsmall
    -- Now apply `hextr` to `neList`:
    have he := hextr neList (Array.replicate (numN + 1) []) (fun _ h ↦ h) (by simp)
      (fun d hd c hc ↦ by
        rw [getElem!_pos _ d hd, Array.getElem_replicate] at hc; simp at hc)
    dsimp only at he
    set buckets := (extractCandsM H sp tbl neList (Array.replicate (numN + 1) [])).ret
    -- Prove `flattenBucketsDescM` produces `cands` in decreasing `extRootDepth` order with all
    -- bucket entries and length `≤ neList.length`:
    have hflat : ∀ (d : ℕ) (hd : d ≤ numN + 1) (acc : List (ℕ × ℕ × List ℕ)),
        (∀ c ∈ acc, ∃ dp, d ≤ dp ∧ dp < numN + 1 ∧ validCand c dp) →
        acc.Pairwise (fun c1 c2 ↦ extRootDepth H sp T_B c2.1 ≤ extRootDepth H sp T_B c1.1) →
        let res := (flattenBucketsDescM buckets d acc).ret
        (flattenBucketsDescM buckets d acc).time = d ∧
        res.Pairwise (fun c1 c2 ↦ extRootDepth H sp T_B c2.1 ≤ extRootDepth H sp T_B c1.1) ∧
        (∀ c ∈ res, ∃ dp < numN + 1, validCand c dp) ∧
        (∀ c, c ∈ res ↔ c ∈ acc ∨ ∃ dp < d, c ∈ buckets[dp]!) := by
      intro d
      induction d with
      | zero =>
        intro _ acc hacc hpw
        exact ⟨by simp [flattenBucketsDescM], hpw,
          fun c hc ↦ let ⟨dp, _, hlt, hv⟩ := hacc c hc; ⟨dp, hlt, hv⟩,
          fun c ↦ by simp [flattenBucketsDescM]⟩
      | succ d ih =>
        intro hd acc hacc hpw
        have hbd : ∀ c ∈ buckets[d]!, validCand c d := he.2.2.1 d (by omega)
        have hacc' : ∀ c ∈ acc ++ buckets[d]!, ∃ dp, d ≤ dp ∧ dp < numN + 1 ∧ validCand c dp := by
          intro c hc
          rcases List.mem_append.mp hc with h1 | h2
          · obtain ⟨dp, hge, hlt, hv⟩ := hacc c h1; exact ⟨dp, by omega, hlt, hv⟩
          · exact ⟨d, le_rfl, by omega, hbd c h2⟩
        have hpw' : (acc ++ buckets[d]!).Pairwise
            (fun c1 c2 ↦ extRootDepth H sp T_B c2.1 ≤ extRootDepth H sp T_B c1.1) := by
          rw [List.pairwise_append]
          refine ⟨hpw, ?_, ?_⟩
          · rw [List.pairwise_iff_getElem]
            intro i j hi hj _
            have h1 := (hbd _ (List.getElem_mem hi)).2.2.2.1
            have h2 := (hbd _ (List.getElem_mem hj)).2.2.2.1
            omega
          · intro c1 hc1 c2 hc2
            obtain ⟨dp1, hge1, _, hv1⟩ := hacc c1 hc1
            have h2 := (hbd c2 hc2).2.2.2.1
            have h1 := hv1.2.2.2.1
            omega
        have hrec := ih (by omega) (acc ++ buckets[d]!) hacc' hpw'
        simp only [flattenBucketsDescM, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind]
        refine ⟨by omega, hrec.2.1, hrec.2.2.1, ?_⟩
        intro c
        rw [hrec.2.2.2 c, List.mem_append]
        constructor
        · rintro ((h1 | h2) | ⟨dp, hlt, h3⟩)
          · exact Or.inl h1
          · exact Or.inr ⟨d, by omega, h2⟩
          · exact Or.inr ⟨dp, by omega, h3⟩
        · rintro (h1 | ⟨dp, hlt, h2⟩)
          · exact Or.inl (Or.inl h1)
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
            · exact Or.inr ⟨dp, hlt', h2⟩
            · exact Or.inl (Or.inr h2)
    have hfl := hflat (numN + 1) le_rfl [] (fun _ h ↦ nomatch h) List.Pairwise.nil
    dsimp only at hfl
    set cands := (flattenBucketsDescM buckets (numN + 1) []).ret
    -- Also bound `cands.length ≤ neList.length` (each `g ∈ neList` pushes at most 1 element):
    have hcands_len : cands.length ≤ neList.length := by
      have hset_list_sum : ∀ (L : List (List (ℕ × ℕ × List ℕ))) (idx : ℕ) (x : ℕ × ℕ × List ℕ),
          ((L.set idx (x :: L[idx]!)).map List.length).sum ≤ (L.map List.length).sum + 1 := by
        intro L
        induction L with
        | nil => intro _ _; simp
        | cons a as ihl =>
          intro idx x
          cases idx with
          | zero => simp; omega
          | succ j =>
            simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
            have hge : (a :: as)[j + 1]! = as[j]! := by simp
            rw [hge]
            have := ihl j x; omega
      have hsum_b : ∀ (gs : List ℕ) (b : Array (List (ℕ × ℕ × List ℕ))), b.size = numN + 1 →
          ((extractCandsM H sp tbl gs b).ret.toList.map List.length).sum ≤
            (b.toList.map List.length).sum + gs.length := by
        intro gs
        induction gs with
        | nil => intro b _; simp [extractCandsM]
        | cons g gs ih =>
          intro b hb
          simp only [extractCandsM, TimeM.ret_bind, List.length_cons]
          cases tbl.bndTri[g]! with
          | none => dsimp only; have := ih b hb; omega
          | some bid =>
            dsimp only; simp only [TimeM.ret_bind]
            cases (walkUpCavM tbl.nodes sp.H_B (sp.gapPt H g) 480 bid).ret with
            | none => dsimp only; have := ih b hb; omega
            | some hid =>
              dsimp only; simp only [TimeM.ret_bind]
              cases (collectDownCavM tbl.nodes sp.H_B (sp.gapPt H g) 480 [hid] []).ret with
              | none => dsimp only; have := ih b hb; omega
              | some cav =>
                dsimp only
                set extPair := match tbl.nodes[hid]!.parent with
                  | none => (cav, tbl.nodes[hid]!.depth)
                  | some pid => (pid :: cav, tbl.nodes[pid]!.depth)
                have hrec := ih (b.set! extPair.2 ((g, hid, extPair.1) :: b[extPair.2]!))
                  (by simp [Array.set!_eq_setIfInBounds, hb])
                have hset_sum :
                    (((b.set! extPair.2 ((g, hid, extPair.1) :: b[extPair.2]!)).toList).map
                      List.length).sum ≤ (b.toList.map List.length).sum + 1 := by
                  rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]
                  have hge : b[extPair.2]! = b.toList[extPair.2]! := by
                    by_cases hlt : extPair.2 < b.size
                    · rw [getElem!_pos b extPair.2 hlt, getElem!_pos b.toList extPair.2
                        (by simpa using hlt)]
                      rfl
                    · rw [getElem!_neg b extPair.2 hlt, getElem!_neg b.toList extPair.2
                        (by simpa using hlt)]
                  rw [hge]
                  exact hset_list_sum b.toList extPair.2 (g, hid, extPair.1)
                omega
      have hflat_len : ∀ d (hd : d ≤ numN + 1) (acc : List (ℕ × ℕ × List ℕ)),
          (flattenBucketsDescM buckets d acc).ret.length ≤
            acc.length + ((buckets.toList.take d).map List.length).sum := by
        intro d
        induction d with
        | zero => intro _ acc; simp [flattenBucketsDescM]
        | succ d ih =>
          intro hd acc
          simp only [flattenBucketsDescM, TimeM.ret_bind]
          have h1 := ih (by omega) (acc ++ buckets[d]!)
          have htake : buckets.toList.take (d + 1) =
              buckets.toList.take d ++ [buckets.toList[d]'(by simp [he.2.1]; omega)] :=
            List.take_succ_eq_append_getElem (by simp [he.2.1]; omega)
          have hget : buckets[d]! = buckets.toList[d]'(by simp [he.2.1]; omega) := by
            simp [he.2.1, show d < numN + 1 by omega]
          have hlen_app : (acc ++ buckets[d]!).length =
              acc.length + (buckets.toList[d]'(by simp [he.2.1]; omega)).length := by
            rw [List.length_append, hget]
          rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          omega
      have h1 := hflat_len (numN + 1) le_rfl []
      have h2 : (buckets.toList.map List.length).sum ≤
          ((Array.replicate (numN + 1) ([] : List (ℕ × ℕ × List ℕ))).toList.map
            List.length).sum + neList.length :=
        hsum_b neList (Array.replicate (numN + 1) []) (by simp)
      have h0 : ((Array.replicate (numN + 1) ([] : List (ℕ × ℕ × List ℕ))).toList.map
          List.length).sum = 0 := by
        simp [Array.toList_replicate]
      rw [List.take_of_length_le (by simp [he.2.1])] at h1
      rw [h0] at h2
      simp only [List.length_nil, zero_add] at h1 h2
      exact le_trans h1 h2
    -- Prove `greedyMarkM` invariants:
    have hgr : ∀ (cs : List (ℕ × ℕ × List ℕ)) (marked : Array Bool) (isCrim : Array Bool)
        (rootMap : Array (Option ℕ)) (sel : List ℕ),
        cs.Pairwise (fun c1 c2 ↦ extRootDepth H sp T_B c2.1 ≤ extRootDepth H sp T_B c1.1) →
        (∀ c ∈ cs, ∃ dp < numN + 1, validCand c dp) →
        marked.size = numN → isCrim.size = sp.gapRed.size → rootMap.size = numN →
        sel.Nodup →
        (∀ g ∈ sel, g ∈ neList) →
        (∀ g ∈ sel, ∀ c ∈ cs, extRootDepth H sp T_B c.1 ≤ extRootDepth H sp T_B g) →
        (∀ id < numN, marked[id]! = true ↔
          ∃ g ∈ sel, T_B.extCavMem sp.H_B (sp.gapPt H g) g
            (tbl.nodes[id]!.l, tbl.nodes[id]!.m, tbl.nodes[id]!.r)) →
        (∀ g < sp.gapRed.size, isCrim[g]! = true ↔ g ∈ sel) →
        (∀ id < numN, ∀ g, rootMap[id]! = some g ↔
          g ∈ sel ∧ T_B.cavRoot sp.H_B (sp.gapPt H g) g =
            some (tbl.nodes[id]!.l, tbl.nodes[id]!.m, tbl.nodes[id]!.r)) →
        (∀ g₁ ∈ sel, ∀ g₂ ∈ sel, g₁ ≠ g₂ →
          ∀ u, ¬(T_B.extCavMem sp.H_B (sp.gapPt H g₁) g₁ u ∧
                 T_B.extCavMem sp.H_B (sp.gapPt H g₂) g₂ u)) →
        let res := (greedyMarkM cs marked isCrim rootMap sel).ret
        (greedyMarkM cs marked isCrim rootMap sel).time ≤ 963 * cs.length ∧
        res.1.Nodup ∧ (∀ g ∈ res.1, g ∈ neList) ∧
        res.2.1.size = sp.gapRed.size ∧
        (∀ g < sp.gapRed.size, res.2.1[g]! = true ↔ g ∈ res.1) ∧
        res.2.2.size = numN ∧
        (∀ id < numN, ∀ g, res.2.2[id]! = some g ↔
          g ∈ res.1 ∧ T_B.cavRoot sp.H_B (sp.gapPt H g) g =
            some (tbl.nodes[id]!.l, tbl.nodes[id]!.m, tbl.nodes[id]!.r)) ∧
        (∀ g₁ ∈ res.1, ∀ g₂ ∈ res.1, g₁ ≠ g₂ →
          ∀ u, ¬(T_B.extCavMem sp.H_B (sp.gapPt H g₁) g₁ u ∧
                 T_B.extCavMem sp.H_B (sp.gapPt H g₂) g₂ u)) ∧
        (∀ g ∈ sel, g ∈ res.1) ∧
        (∀ c ∈ cs, c.1 ∈ res.1 ∨
          ∃ g' ∈ res.1, extRootDepth H sp T_B c.1 ≤ extRootDepth H sp T_B g' ∧
            ∃ u, T_B.extCavMem sp.H_B (sp.gapPt H g') g' u ∧
                 T_B.extCavMem sp.H_B (sp.gapPt H c.1) c.1 u) := by
      intro cs
      induction cs with
      | nil =>
        intro marked isCrim rootMap sel _ _ _ hisz hrmsz hnd hne _ _ his hrm hdisj
        simp only [greedyMarkM, TimeM.time_pure, TimeM.ret_pure, List.length_nil, Nat.mul_zero]
        exact ⟨le_rfl, List.nodup_reverse.mpr hnd, fun g hg ↦ hne g (List.mem_reverse.mp hg), hisz,
          fun g hg ↦ by rw [his g hg, List.mem_reverse], hrmsz,
          fun id hid g ↦ by rw [hrm id hid g, List.mem_reverse],
          fun g1 h1 g2 h2 hne' ↦ hdisj g1 (List.mem_reverse.mp h1) g2 (List.mem_reverse.mp h2) hne',
          fun g hg ↦ List.mem_reverse.mpr hg, fun _ h ↦ nomatch h⟩
      | cons c rest ih =>
        rcases c with ⟨g, hid, extIds⟩
        intro marked isCrim rootMap sel hpw hvc hmsz hisz hrmsz hnd hne hdep_ge hmk his hrm hdisj
        obtain ⟨dp, _, hg_ne, hhid_lt, hcr_g, _, hext_len, hext_lt, hext_iff⟩ :=
          hvc (g, hid, extIds) (List.mem_cons_self ..)
        dsimp only at hext_len
        have hpw_r := (List.pairwise_cons.mp hpw).2
        have hpw_g := (List.pairwise_cons.mp hpw).1
        have hvc_r : ∀ c ∈ rest, ∃ dp < numN + 1, validCand c dp :=
          fun c hc ↦ hvc c (List.mem_cons_of_mem _ hc)
        have hau := allUnmarkedM_spec marked extIds
        simp only [greedyMarkM, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, List.length_cons]
        cases hok : (allUnmarkedM marked extIds).ret with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hrec := ih marked isCrim rootMap sel hpw_r hvc_r hmsz hisz hrmsz hnd hne
            (fun x hx y hy ↦ hdep_ge x hx y (List.mem_cons_of_mem _ hy)) hmk his hrm hdisj
          refine ⟨by omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1,
            hrec.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.2.1, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · right
            have hnot_all : ¬ ∀ id ∈ extIds, marked[id]! = false := by
              rw [← hau.2, hok]; simp
            push Not at hnot_all
            obtain ⟨id, hid_m, hid_t⟩ := hnot_all
            have hid_true : marked[id]! = true := by
              cases hm : marked[id]! with
              | true => rfl
              | false => exact (hid_t hm).elim
            obtain ⟨g', hg'sel, hmem_g'⟩ := (hmk id (hext_lt id hid_m)).mp hid_true
            exact ⟨g', hrec.2.2.2.2.2.2.2.2.1 g' hg'sel,
              hdep_ge g' hg'sel (g, hid, extIds) (List.mem_cons_self ..),
              (tbl.nodes[id]!.l, tbl.nodes[id]!.m, tbl.nodes[id]!.r),
              hmem_g', ((hext_iff id).mp hid_m).2⟩
          · exact hrec.2.2.2.2.2.2.2.2.2 c hc'
        | true =>
          simp only [↓reduceIte, TimeM.time_bind, TimeM.ret_bind]
          have hall_f := hau.2.mp hok
          have hsb := setBoolsM_spec extIds marked
          -- `g` is disjoint from every `g' ∈ sel` on `extCavMem` (and `g ∉ sel`!):
          have hdisj_g : ∀ g' ∈ sel, ∀ u,
              ¬(T_B.extCavMem sp.H_B (sp.gapPt H g) g u ∧
                T_B.extCavMem sp.H_B (sp.gapPt H g') g' u) := by
            intro g' hg' u ⟨h1, h2⟩
            have hut : T_B.HasTri u.1 u.2.1 u.2.2 := by
              rcases h1 with ⟨ht, _⟩ | ⟨ra, rb, rc, hrg, hp⟩
              · exact ht
              · have hrg' := Option.some.inj (hrg.symm.trans hcr_g)
                simp only [Prod.mk.injEq] at hrg'
                rcases hrg' with ⟨rfl, rfl, rfl⟩
                have hnd_h := htbl.2.2.2.2.2.1 hid hhid_lt
                cases hnp : tbl.nodes[hid]!.parent with
                | none => rw [hnp] at hnd_h; simp [hp] at hnd_h
                | some pid =>
                  rw [hnp] at hnd_h
                  have := Option.some.inj (hp.symm.trans hnd_h.2.2.2)
                  rw [this]; exact (htbl.2.2.2.2.2.1 pid hnd_h.2.2.1).1
            obtain ⟨id, hid_lt, ha, hb', hc'⟩ := htbl.2.2.2.2.2.2.2.1 u.1 u.2.1 u.2.2 hut
            have hueq : (tbl.nodes[id]!.l, tbl.nodes[id]!.m, tbl.nodes[id]!.r) = u :=
              Prod.ext ha (Prod.ext hb' hc')
            have hid_in : id ∈ extIds := (hext_iff id).mpr ⟨hid_lt, hueq.symm ▸ h1⟩
            have hmk_t : marked[id]! = true := (hmk id hid_lt).mpr ⟨g', hg', hueq.symm ▸ h2⟩
            have hmk_f : marked[id]! = false := hall_f id hid_in
            rw [hmk_t] at hmk_f; simp at hmk_f
          have hg_not_sel : g ∉ sel := by
            intro hg_s
            have hgs' := BlueRedSplit.gap_mem_spec hsp (List.mem_filter.mp hg_ne).1
            have hch' := BlueRedSplit.insertGap_chain hH hsp (List.mem_filter.mp hg_ne).1
            have hsp_g := (ArcTri.cavRoot_spec (by omega) hch' T_B 0 (sp.H_B.size - 1) hvt hlc
              (Nat.zero_le _) (by omega)).2 _ _ _ hcr_g
            exact hdisj_g g hg_s (tbl.nodes[hid]!.l, tbl.nodes[hid]!.m, tbl.nodes[hid]!.r)
              ⟨Or.inl ⟨hsp_g.1, hsp_g.2.1⟩, Or.inl ⟨hsp_g.1, hsp_g.2.1⟩⟩
          have hg_lt_gap : g < sp.gapRed.size :=
            ((hsp.2.2.2.2.2.2.2.2.2.2.2.1 g).mp (List.mem_filter.mp hg_ne).1).1
          have hrec := ih (setBoolsM extIds marked).ret (isCrim.set! g true)
            (rootMap.set! hid (some g)) (g :: sel) hpw_r hvc_r
            (by rw [hsb.2.1, hmsz]) (by simp [Array.set!_eq_setIfInBounds, hisz])
            (by simp [Array.set!_eq_setIfInBounds, hrmsz])
            (List.nodup_cons.mpr ⟨hg_not_sel, hnd⟩)
            (fun x hx ↦ by
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact hg_ne
              · exact hne x hx')
            (fun x hx y hy ↦ by
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact hpw_g y hy
              · exact hdep_ge x hx' y (List.mem_cons_of_mem _ hy))
            (fun id hid_lt ↦ by
              rw [hsb.2.2 id (by omega), Bool.or_eq_true, decide_eq_true_eq, hmk id hid_lt,
                hext_iff id]
              constructor
              · rintro (⟨g', hg', hm'⟩ | ⟨_, hm⟩)
                · exact ⟨g', List.mem_cons_of_mem _ hg', hm'⟩
                · exact ⟨g, List.mem_cons_self .., hm⟩
              · rintro ⟨g', hg', hm'⟩
                rcases List.mem_cons.mp hg' with rfl | hg''
                · exact Or.inr ⟨hid_lt, hm'⟩
                · exact Or.inl ⟨g', hg'', hm'⟩)
            (fun x hx ↦ by
              simp only [Array.set!_eq_setIfInBounds]
              by_cases hxg : x = g
              · subst hxg
                rw [getElem!_pos _ x (by simp [hisz, hx]),
                  Array.getElem_setIfInBounds_self (by simp [hisz, hx])]
                simp
              · rw [getElem!_pos _ x (by simp [hisz, hx]),
                  Array.getElem_setIfInBounds_ne (by simp [hisz, hx]) (Ne.symm hxg),
                  ← getElem!_pos isCrim x (by omega), his x hx]
                simp [hxg])
            (fun id hid_lt g0 ↦ by
              simp only [Array.set!_eq_setIfInBounds]
              by_cases hih : id = hid
              · subst hih
                rw [getElem!_pos _ id (by simp [hrmsz, hid_lt]),
                  Array.getElem_setIfInBounds_self (by simp [hrmsz, hid_lt])]
                constructor
                · intro hs; have := Option.some.inj hs; subst g0
                  exact ⟨List.mem_cons_self .., hcr_g⟩
                · rintro ⟨hg0, hcr0⟩
                  rcases List.mem_cons.mp hg0 with rfl | hg0'
                  · rfl
                  · exfalso
                    have hgs0 := BlueRedSplit.gap_mem_spec hsp (List.mem_filter.mp (hne g0 hg0')).1
                    have hch0 := BlueRedSplit.insertGap_chain hH hsp
                      (List.mem_filter.mp (hne g0 hg0')).1
                    have hsp0 := (ArcTri.cavRoot_spec (by omega) hch0 T_B 0 (sp.H_B.size - 1)
                      hvt hlc (Nat.zero_le _) (by omega)).2 _ _ _ hcr0
                    have hgs' := BlueRedSplit.gap_mem_spec hsp (List.mem_filter.mp hg_ne).1
                    have hch' := BlueRedSplit.insertGap_chain hH hsp (List.mem_filter.mp hg_ne).1
                    have hsp_g := (ArcTri.cavRoot_spec (by omega) hch' T_B 0 (sp.H_B.size - 1)
                      hvt hlc (Nat.zero_le _) (by omega)).2 _ _ _ hcr_g
                    exact hdisj_g g0 hg0' (tbl.nodes[id]!.l, tbl.nodes[id]!.m, tbl.nodes[id]!.r)
                      ⟨Or.inl ⟨hsp_g.1, hsp_g.2.1⟩, Or.inl ⟨hsp0.1, hsp0.2.1⟩⟩
              · rw [getElem!_pos _ id (by simp [hrmsz, hid_lt]),
                  Array.getElem_setIfInBounds_ne (by simp [hrmsz, hid_lt]) (Ne.symm hih),
                  ← getElem!_pos rootMap id (by omega), hrm id hid_lt g0]
                constructor
                · rintro ⟨h1, h2⟩; exact ⟨List.mem_cons_of_mem _ h1, h2⟩
                · rintro ⟨h1, h2⟩
                  rcases List.mem_cons.mp h1 with rfl | h1'
                  · exfalso
                    have heq := Option.some.inj (h2.symm.trans hcr_g)
                    simp only [Prod.mk.injEq] at heq
                    exact hih (htbl.2.2.2.2.2.2.1 id hid hid_lt hhid_lt heq.1 heq.2.1 heq.2.2)
                  · exact ⟨h1', h2⟩)
            (fun g1 h1 g2 h2 hne' u ⟨hu1, hu2⟩ ↦ by
              rcases List.mem_cons.mp h1 with rfl | h1' <;>
              rcases List.mem_cons.mp h2 with rfl | h2'
              · exact hne' rfl
              · exact hdisj_g g2 h2' u ⟨hu1, hu2⟩
              · exact hdisj_g g1 h1' u ⟨hu2, hu1⟩
              · exact hdisj g1 h1' g2 h2' hne' u ⟨hu1, hu2⟩)
          refine ⟨by omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1,
            hrec.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.1,
            fun x hx ↦ hrec.2.2.2.2.2.2.2.2.1 x (List.mem_cons_of_mem _ hx), ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact Or.inl (hrec.2.2.2.2.2.2.2.2.1 g (List.mem_cons_self ..))
          · exact hrec.2.2.2.2.2.2.2.2.2 c hc'
    have hgre := hgr cands (Array.replicate numN false) (Array.replicate sp.gapRed.size false)
      (Array.replicate numN none) [] hfl.2.1 hfl.2.2.1 (by simp) (by simp) (by simp)
      List.nodup_nil (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
      (fun id hid ↦ by
        rw [getElem!_pos _ id (by simp [hid]), Array.getElem_replicate]; simp)
      (fun g hg ↦ by
        rw [getElem!_pos _ g (by simp [hg]), Array.getElem_replicate]; simp)
      (fun id hid g ↦ by
        rw [getElem!_pos _ id (by simp [hid]), Array.getElem_replicate]; simp)
      (fun _ h ↦ nomatch h)
    dsimp only at hgre
    set res := (greedyMarkM cands (Array.replicate numN false)
      (Array.replicate sp.gapRed.size false) (Array.replicate numN none) []).ret
    -- Injective charging `I_small → res.1` proving `I_small.length ≤ res.1.length`:
    have hcharge : I_small.length ≤ res.1.length := by
      classical
      have hmap_ex : ∀ g ∈ I_small, ∃ c ∈ res.1,
          ∃ rc, T_B.cavRoot sp.H_B (sp.gapPt H c) c = some rc ∧
            T_B.extCavMem sp.H_B (sp.gapPt H g) g ((T_B.triParent rc.1 rc.2.1 rc.2.2).getD rc) := by
        intro g hg
        have hg_ne := hIs_ne g hg
        obtain ⟨dp, hdp, hid, extIds, hmem_b⟩ := he.2.2.2.2 g hg_ne (hIs_cav g hg)
        have hmem_c : (g, hid, extIds) ∈ cands :=
          (hfl.2.2.2 _).mpr (Or.inr ⟨dp, by rw [← he.2.1]; exact hdp, hmem_b⟩)
        rcases hgre.2.2.2.2.2.2.2.2.2 _ hmem_c with hg_sel | ⟨c, hc_sel, hdep, u, hu_c, hu_g⟩
        · have hne_g : (T_B.cavRoot sp.H_B (sp.gapPt H g) g).isSome = true :=
            (List.mem_filter.mp hg_ne).2
          cases hcr : T_B.cavRoot sp.H_B (sp.gapPt H g) g with
          | none => simp [hcr] at hne_g
          | some rg =>
            refine ⟨g, hg_sel, rg, hcr, ?_⟩
            cases hpr : T_B.triParent rg.1 rg.2.1 rg.2.2 with
            | none =>
              have hgs := BlueRedSplit.gap_mem_spec hsp (List.mem_filter.mp hg_ne).1
              have hch := BlueRedSplit.insertGap_chain hH hsp (List.mem_filter.mp hg_ne).1
              have hsp_g := (ArcTri.cavRoot_spec (by omega) hch T_B 0 (sp.H_B.size - 1) hvt hlc
                (Nat.zero_le _) (by omega)).2 rg.1 rg.2.1 rg.2.2 hcr
              exact Or.inl ⟨hsp_g.1, hsp_g.2.1⟩
            | some pr => exact Or.inr ⟨rg.1, rg.2.1, rg.2.2, hcr, hpr⟩
        · have hc_ne := hgre.2.2.1 c hc_sel
          have hne_c : (T_B.cavRoot sp.H_B (sp.gapPt H c) c).isSome = true :=
            (List.mem_filter.mp hc_ne).2
          have hne_g : (T_B.cavRoot sp.H_B (sp.gapPt H g) g).isSome = true :=
            (List.mem_filter.mp hg_ne).2
          cases hcrc : T_B.cavRoot sp.H_B (sp.gapPt H c) c with
          | none => simp [hcrc] at hne_c
          | some rc =>
            cases hcrg : T_B.cavRoot sp.H_B (sp.gapPt H g) g with
            | none => simp [hcrg] at hne_g
            | some rg =>
              exact ⟨c, hc_sel, rc, hcrc,
                extCav_root_mem_other hH hsp hvt hlc
                  (List.mem_filter.mp hc_ne).1 (List.mem_filter.mp hg_ne).1
                  hcrc hcrg hdep hu_c hu_g⟩
      let φ : ℕ → ℕ := fun g ↦
        if h : g ∈ I_small then (hmap_ex g h).choose else 0
      have hφ_mem : ∀ g ∈ I_small, φ g ∈ res.1 := fun g hg ↦ by
        simp only [φ, dite_eq_left hg]; exact (hmap_ex g hg).choose_spec.1
      have hφ_inj : ∀ g₁ ∈ I_small, ∀ g₂ ∈ I_small, φ g₁ = φ g₂ → g₁ = g₂ := by
        intro g₁ h1 g₂ h2 heq
        by_contra hne'
        have hs1 := (hmap_ex g₁ h1).choose_spec
        have hs2 := (hmap_ex g₂ h2).choose_spec
        have hc_eq : (hmap_ex g₁ h1).choose = (hmap_ex g₂ h2).choose := by
          simpa [φ, dite_eq_left h1, dite_eq_left h2] using heq
        obtain ⟨rc1, hrc1, hm1⟩ := hs1.2
        obtain ⟨rc2, hrc2, hm2⟩ := hs2.2
        rw [← hc_eq] at hrc2
        have hrc_eq : rc1 = rc2 := Option.some.inj (hrc1.symm.trans hrc2)
        rw [hrc_eq] at hm1
        exact hIs_disj g₁ h1 g₂ h2 hne' _ ⟨hm1, hm2⟩
      have hmap_nd : (I_small.map φ).Nodup := (List.nodup_map_iff_inj_on hIs_nd).mpr hφ_inj
      have hmap_sub : I_small.map φ ⊆ res.1 := fun x hx ↦ by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx; exact hφ_mem g hg
      have := List.Nodup.length_le_of_subset hmap_nd hmap_sub
      rwa [List.length_map] at this
    have hne_le : neList.length ≤ sp.redGaps.length := List.length_filter_le _ _
    have he_t : (extractCandsM H sp tbl neList (Array.replicate (numN + 1) [])).time ≤
        961 * neList.length := he.1
    have hfl_t : (flattenBucketsDescM buckets (numN + 1) []).time = numN + 1 := hfl.1
    have hgre_t : (greedyMarkM cands (Array.replicate numN false)
        (Array.replicate sp.gapRed.size false) (Array.replicate numN none) []).time ≤
        963 * cands.length := hgre.1
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, TimeM.ret_pure, TimeM.time_pure,
      add_zero]
    refine ⟨?_, hgre.2.1, fun g hg ↦ (List.mem_filter.mp (hgre.2.2.1 g hg)).1, ?_,
      hgre.2.2.2.1, hgre.2.2.2.2.1, hgre.2.2.2.2.2.1, fun h ↦ by simp at h, fun _ ↦ ?_⟩
    · change (classifyGapsM H sp tbl sp.redGaps [] []).time +
        ((numN + sp.gapRed.size) +
        ((extractCandsM H sp tbl neList (Array.replicate (numN + 1) [])).time +
        ((flattenBucketsDescM buckets (numN + 1) []).time +
        (greedyMarkM cands (Array.replicate numN false) (Array.replicate sp.gapRed.size false)
          (Array.replicate numN none) []).time))) ≤ 1500 * H.size
      omega
    · change H.size ≤ 960 * res.1.length
      omega
    · exact ⟨fun g hg ↦ (List.mem_filter.mp (hgre.2.2.1 g hg)).2, hgre.2.2.2.2.2.2.2.1,
        hgre.2.2.2.2.2.2.1⟩

end

end Papers.arxiv_2007_08123
