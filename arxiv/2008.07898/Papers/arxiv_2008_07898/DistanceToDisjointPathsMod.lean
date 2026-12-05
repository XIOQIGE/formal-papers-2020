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

public import CslibFrontier.Computability.Complexity.Parameterized
public import Papers.arxiv_2008_07898.Complexity
public import Papers.arxiv_2008_07898.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# FPT Modulator Search for Distance to Disjoint Paths (Section 3.4 of arXiv:2008.07898)

This module proves that computing a disjoint-paths modulator `U ⊆ V(G)` of size
`|U| ≤ distanceToDisjointPaths G` belongs to `ComputableInFPTTime` parameterized by
`distanceToDisjointPaths G`, using 4-way degree-`≥ 3` branching and deterministic cycle-component
deletion via `computableInFPTTime_firstWitness` (Lemma `alg:modulator-to-disjoint-paths`,
`main.tex:289–310`).
-/

public section

namespace Papers.arxiv_2008_07898

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Degree-`≥ 3` Branching and Cycle-Component Detection in `G \ U` -/

/-- Pick one of four vertices according to two branch bits `(b0, b1)`. -/
def pick4 (b0 b1 : Bool) (u v1 v2 v3 : ℕ) : ℕ :=
  if b0 then (if b1 then v3 else v1) else (if b1 then v2 else u)

/-- One BFS step restricted to remaining vertices `rem : List ℕ`. -/
def remBfsStep (G : Cslib.Complexity.Graph) (rem : List ℕ) (acc : List ℕ) : List ℕ :=
  rem.filter fun v => decide (v ∈ acc) || acc.any fun w => G.adjBool w v

/-- Equation lemma for `remBfsStep`. -/
theorem remBfsStep_eq (G : Cslib.Complexity.Graph) (rem acc : List ℕ) :
    remBfsStep G rem acc =
      rem.filter fun v => decide (v ∈ acc) || acc.any fun w => G.adjBool w v := by rfl

/-- Vertices reachable from `u` inside `G[rem]` (for `u ∈ rem`). -/
def reachableInRem (G : Cslib.Complexity.Graph) (rem : List ℕ) (u : ℕ) : List ℕ :=
  (remBfsStep G rem)^[rem.length] [u]

/-- Find a vertex to add to `U` for the disjoint-paths modulator search:
- If some `u ∈ G \ U` has `≥ 3` neighbors `v1, v2, v3` in `G \ U`, return `some (pick4 b0 b1 u v1 v2
v3)`.
- Otherwise (`G \ U` has max degree `≤ 2`), if some `u ∈ G \ U` lies in a cycle component (every
  vertex in `reachableInRem G rem u` has degree `2` in `G \ U`), return `some u`.
- Otherwise (`G \ U` is already a disjoint union of paths), return `none`. -/
def firstDPPick (G : Cslib.Complexity.Graph) (U : List ℕ) (b0 b1 : Bool) : Option ℕ :=
  let rem := G.distinctVertices.filter fun v => decide (v ∉ U)
  match rem.findSome? fun u =>
    let nbrs := rem.filter fun v => decide (v ≠ u) && G.adjBool u v
    if decide (3 ≤ nbrs.length) then
      some (pick4 b0 b1 u (nbrs.getD 0 0) (nbrs.getD 1 0) (nbrs.getD 2 0))
    else none with
  | some x => some x
  | none =>
    rem.findSome? fun u =>
      let comp := reachableInRem G rem u
      if comp.all fun w => decide ((rem.filter fun z => decide (z ≠ w) && G.adjBool w z).length =
        2) then
        some u
      else none

/-- Candidate disjoint-paths modulator probe for bitmask index `r : ℕ`. -/
def disjointPathsModProbe (G : Cslib.Complexity.Graph) (r : ℕ) : Option (List ℕ) :=
  let b := r.size / 2
  let U := (List.range b).foldl
    (fun U i =>
      match firstDPPick G U (r.testBit (2 * i)) (r.testBit (2 * i + 1)) with
      | none => U | some v => v :: U) []
  if (firstDPPick G U false false).isSome then none else some U


/-- Equation lemma for `pick4`. -/
theorem pick4_eq (b0 b1 : Bool) (u v1 v2 v3 : ℕ) :
    pick4 b0 b1 u v1 v2 v3 =
      if b0 then (if b1 then v3 else v1) else (if b1 then v2 else u) := by rfl

/-- Equation lemma for `reachableInRem`. -/
theorem reachableInRem_eq (G : Cslib.Complexity.Graph) (rem : List ℕ) (u : ℕ) :
    reachableInRem G rem u = (remBfsStep G rem)^[rem.length] [u] := by rfl

/-- Equation lemma for `firstDPPick`. -/
theorem firstDPPick_eq (G : Cslib.Complexity.Graph) (U : List ℕ) (b0 b1 : Bool) :
    firstDPPick G U b0 b1 =
      let rem := G.distinctVertices.filter fun v => decide (v ∉ U)
      match rem.findSome? fun u =>
        let nbrs := rem.filter fun v => decide (v ≠ u) && G.adjBool u v
        if decide (3 ≤ nbrs.length) then
          some (pick4 b0 b1 u (nbrs.getD 0 0) (nbrs.getD 1 0) (nbrs.getD 2 0))
        else none with
      | some x => some x
      | none =>
        rem.findSome? fun u =>
          let comp := reachableInRem G rem u
          if comp.all fun w =>
              decide ((rem.filter fun z => decide (z ≠ w) && G.adjBool w z).length = 2) then
            some u
          else none := by rfl

/-- Equation lemma for `disjointPathsModProbe`. -/
theorem disjointPathsModProbe_eq (G : Cslib.Complexity.Graph) (r : ℕ) :
    disjointPathsModProbe G r =
      let b := r.size / 2
      let U := (List.range b).foldl
        (fun U i =>
          match firstDPPick G U (r.testBit (2 * i)) (r.testBit (2 * i + 1)) with
          | none => U | some v => v :: U) []
      if (firstDPPick G U false false).isSome then none else some U := by rfl

/-! ### 2. Soundness and Completeness of `disjointPathsModProbe` -/

theorem foldl_firstSome_eq {α β : Type} (l : List α) (g : α → Option β) :
    ∀ acc : Option β,
      l.foldl (fun a x => if a.isSome then a else g x) acc =
        match acc with
        | some v => some v
        | none => l.findSome? g := by
  induction l with
  | nil => intro acc; cases acc <;> rfl
  | cons a l ih =>
    intro acc
    cases acc with
    | some v => simpa [List.foldl] using ih (some v)
    | none =>
      simp only [List.foldl_cons, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        List.findSome?_cons]
      rw [ih (g a)]
      cases g a <;> rfl

private lemma findSome_eq_none_iff {α β : Type} {l : List α} {g : α → Option β} :
    l.findSome? g = none ↔ ∀ x ∈ l, g x = none := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.findSome?_cons, List.mem_cons, forall_eq_or_imp]
    cases h : g a with
    | none => simp [ih]
    | some v => simp

theorem findSome_eq_some {α β : Type} {l : List α} {g : α → Option β} {v : β}
    (h : l.findSome? g = some v) : ∃ x ∈ l, g x = some v := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.findSome?_cons] at h
    cases hg : g a with
    | none =>
      rw [hg] at h
      obtain ⟨x, hx, hgx⟩ := ih h
      exact ⟨x, List.mem_cons_of_mem _ hx, hgx⟩
    | some w =>
      rw [hg] at h
      injection h with hw
      exact ⟨a, List.mem_cons_self, hw ▸ hg⟩

private lemma remBfsStep_subset (G : Cslib.Complexity.Graph) (rem : List ℕ) (acc : List ℕ) :
    ∀ x ∈ remBfsStep G rem acc, x ∈ rem := fun _ hx => (List.mem_filter.mp hx).1

private lemma reachableInRem_spec (G : Cslib.Complexity.Graph) (rem : List ℕ) (hnd : rem.Nodup)
    (hV : ∀ v ∈ rem, v ∈ G.vertices) {u : ℕ} (hu : u ∈ rem) :
    let comp := reachableInRem G rem u
    let H := G.induced.induce {x : {v // v ∈ G.vertices} | x.1 ∈ rem}
    ∀ x : {v // v ∈ G.vertices}, (hx : x.1 ∈ rem) →
      (x.1 ∈ comp ↔ H.Reachable ⟨⟨u, hV u hu⟩, hu⟩ ⟨x, hx⟩) := by
  classical
  set H := G.induced.induce {x : {v // v ∈ G.vertices} | x.1 ∈ rem}
  have hstep_sub : ∀ (t : ℕ) (acc : List ℕ), (∀ v ∈ acc, v ∈ rem) →
      ∀ v ∈ ((remBfsStep G rem)^[t] acc), v ∈ rem := by
    intro t; induction t with
    | zero => intro acc h; exact h
    | succ t ih =>
      intro acc h v hv
      rw [Function.iterate_succ_apply'] at hv
      exact remBfsStep_subset G rem _ v hv
  have hstep_reach : ∀ (t : ℕ) (w : ℕ) (hw : w ∈ rem),
      w ∈ ((remBfsStep G rem)^[t] [u]) → H.Reachable ⟨⟨u, hV u hu⟩, hu⟩ ⟨⟨w, hV w hw⟩, hw⟩ := by
    intro t; induction t with
    | zero =>
      intro w hw hmem
      have hwu : w = u := List.mem_singleton.mp hmem
      subst hwu; exact Reachable.rfl
    | succ t ih =>
      intro w hw hmem
      rw [Function.iterate_succ_apply'] at hmem
      obtain ⟨_, hcond⟩ := List.mem_filter.mp hmem
      rcases Bool.or_eq_true _ _ |>.mp hcond with h1 | h2
      · exact ih w hw (decide_eq_true_eq.mp h1)
      · obtain ⟨y, hy, hay⟩ := List.any_eq_true.mp h2
        have hy_rem : y ∈ rem := hstep_sub t [u] (by simpa using hu) y hy
        have hry := ih y hy_rem hy
        exact hry.trans (Adj.reachable ((Graph.adjBool_eq_true_iff G _ _).mp hay))
  have hwalk_in : ∀ (d : ℕ) (w : {v // v ∈ G.vertices}) (hw : w.1 ∈ rem)
      (p : H.Walk ⟨⟨u, hV u hu⟩, hu⟩ ⟨w, hw⟩), p.length ≤ d →
      w.1 ∈ ((remBfsStep G rem)^[d] [u]) := by
    intro d; induction d with
    | zero =>
      intro w hw p hp
      cases p with
      | nil => simp
      | cons _ _ => simp at hp
    | succ d ih =>
      intro w hw p hp
      rw [Function.iterate_succ_apply']
      refine List.mem_filter.mpr ⟨hw, Bool.or_eq_true _ _ |>.mpr ?_⟩
      cases hr : p.reverse with
      | nil =>
        have hlen0 : p.length = 0 := by
          have := Walk.length_reverse p; rw [hr] at this; exact this.symm
        exact Or.inl (decide_eq_true (ih ⟨u, hV u hu⟩ hu p (by omega)))
      | @cons _ prev _ hwp r_tail =>
        have hprev_len : r_tail.reverse.length ≤ d := by
          have := Walk.length_reverse p
          rw [hr, Walk.length_cons] at this
          rw [Walk.length_reverse]
          omega
        have hprev_in := ih prev.1 prev.2 r_tail.reverse hprev_len
        exact Or.inr (List.any_eq_true.mpr ⟨prev.1.1, hprev_in,
          (Graph.adjBool_eq_true_iff G _ _).mpr hwp.symm⟩)
  dsimp only
  intro x hx
  refine ⟨fun hm => hstep_reach rem.length x.1 hx hm, fun hreach => ?_⟩
  obtain ⟨p⟩ := hreach
  let q := p.toPath
  have hq_len : q.1.length ≤ rem.length := by
    have hnd_q := q.2.support_nodup
    have hlen_s : q.1.support.length = q.1.length + 1 := Walk.length_support _
    have hcard_le : (q.1.support.map (fun z => z.1.1)).length ≤ rem.length := by
      have hnd_m : (q.1.support.map (fun z => z.1.1)).Nodup :=
        List.Nodup.map (fun _ _ h => Subtype.ext (Subtype.ext h)) hnd_q
      rw [← List.toFinset_card_of_nodup hnd_m, ← List.toFinset_card_of_nodup hnd]
      exact Finset.card_le_card fun z hz => by
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
        exact List.mem_toFinset.mpr y.2
    simp at hcard_le; omega
  exact hwalk_in rem.length x hx q.1 hq_len

private lemma firstDPPick_eq_none_iff (G : Cslib.Complexity.Graph) (U : List ℕ) :
    firstDPPick G U false false = none ↔
      IsModulator IsDisjointPaths G.induced {x : {v // v ∈ G.vertices} | x.1 ∈ U} := by
  classical
  unfold firstDPPick
  dsimp only
  set rem := G.distinctVertices.filter fun v => decide (v ∉ U)
  have hrem_nd : rem.Nodup := G.nodup_distinctVertices.filter _
  have hrem_iff : ∀ v, v ∈ rem ↔ v ∈ G.vertices ∧ v ∉ U := fun v => by
    simp [rem, Graph.mem_distinctVertices]
  set H := G.induced.induce ({x : {v // v ∈ G.vertices} | x.1 ∈ U}ᶜ)
  -- Identify `H` with `G.induced.induce {x | x.1 ∈ rem}`!
  have hdeg_eq : ∀ u : {v // v ∈ G.vertices}, (hu : u.1 ∉ U) →
      H.degree ⟨u, hu⟩ = (rem.filter fun v => decide (v ≠ u.1) && G.adjBool u.1 v).length := by
    intro u hu
    rw [← card_neighborFinset_eq_degree, ← List.toFinset_card_of_nodup (hrem_nd.filter _)]
    refine Finset.card_bij (fun x _ => x.1.1) (fun x hx => ?_)
      (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
      (fun v hv => ?_)
    · have hadj : G.induced.Adj u x.1 := (mem_neighborFinset H ⟨u, hu⟩ x).mp hx
      have hne : x.1.1 ≠ u.1 := fun h => hadj.ne (Subtype.ext h.symm)
      have hadj' : G.toSimpleGraph.Adj u.1 x.1.1 := Graph.induced_adj.mp hadj
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨(hrem_iff x.1.1).mpr ⟨x.1.2, x.2⟩,
        by simp [hne, (Graph.adjBool_eq_true_iff G _ _).mpr hadj']⟩)
    · obtain ⟨hv_rem, hcond⟩ := List.mem_filter.mp (List.mem_toFinset.mp hv)
      obtain ⟨hvV, hvU⟩ := (hrem_iff v).mp hv_rem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨⟨⟨v, hvV⟩, hvU⟩, (mem_neighborFinset H ⟨u,
        hu⟩ _).mpr ((Graph.adjBool_eq_true_iff G _ _).mp hcond.2), rfl⟩
  trans ((rem.findSome? (fun u =>
        if decide (3 ≤ (rem.filter fun v => decide (v ≠ u) && G.adjBool u v).length) then
          some (pick4 false false u
            ((rem.filter fun v => decide (v ≠ u) && G.adjBool u v).getD 0 0)
            ((rem.filter fun v => decide (v ≠ u) && G.adjBool u v).getD 1 0)
            ((rem.filter fun v => decide (v ≠ u) && G.adjBool u v).getD 2 0))
        else none) = none) ∧
      (rem.findSome? (fun u =>
        if (reachableInRem G rem u).all (fun w =>
            decide ((rem.filter fun z => decide (z ≠ w) && G.adjBool w z).length = 2)) then
          some u
        else none) = none))
  · split <;> simp_all
  rw [findSome_eq_none_iff, findSome_eq_none_iff, isModulator_iff,
    isDisjointPaths_iff_finite]
  constructor
  · rintro ⟨h1, h2⟩
    have hdeg2 : ∀ x : ↥({x : {v // v ∈ G.vertices} | x.1 ∈ U}ᶜ), H.degree x ≤ 2 := fun x => by
      have hx_rem : x.1.1 ∈ rem := (hrem_iff x.1.1).mpr ⟨x.1.2, x.2⟩
      have h1x := h1 x.1.1 hx_rem
      rw [hdeg_eq x.1 x.2]
      by_contra hgt; push Not at hgt
      have h3 : 3 ≤ (rem.filter fun v => decide (v ≠ x.1.1) && G.adjBool x.1.1 v).length := by
        omega
      simp only [decide_eq_true h3, ↓reduceIte, reduceCtorEq] at h1x
    refine ⟨?_, hdeg2⟩
    intro v c hc
    have hv_rem : v.1.1 ∈ rem := (hrem_iff v.1.1).mpr ⟨v.1.2, v.2⟩
    have h2v := h2 v.1.1 hv_rem
    have hall2 : ∀ w : ↥({x : {v // v ∈ G.vertices} | x.1 ∈ U}ᶜ), H.Reachable v w →
      H.degree w = 2 := by
      have hc_deg2 : ∀ w ∈ c.support, H.degree w = 2 := fun w hw => by
        let c' := c.rotate w hw
        have hc' : c'.IsCycle := (Walk.isCycle_rotate hw).mpr hc
        have hlen3 := hc'.three_le_length
        have h1e : H.Adj w (c'.getVert 1) := by
          have := c'.adj_getVert_succ (show 0 < c'.length by omega)
          rw [Walk.getVert_zero] at this; exact this
        have h2e : H.Adj w (c'.getVert (c'.length - 1)) := by
          have := c'.adj_getVert_succ (show c'.length - 1 < c'.length by omega)
          rw [show c'.length - 1 + 1 = c'.length by omega, Walk.getVert_length] at this
          exact this.symm
        have hne12 : c'.getVert 1 ≠ c'.getVert (c'.length - 1) := by
          intro heq
          have hnd := hc'.support_nodup
          have hg1 : c'.getVert 1 =
            c'.support.tail[0]'(by rw [List.length_tail, Walk.length_support]; omega) := by
            rw [Walk.getVert_eq_support_getElem c' (by omega), List.getElem_tail]
          have hg2 : c'.getVert (c'.length - 1) =
              c'.support.tail[c'.length -
                2]'(by rw [List.length_tail, Walk.length_support]; omega) := by
            rw [Walk.getVert_eq_support_getElem c' (by omega), List.getElem_tail]
            congr 1; omega
          rw [hg1, hg2] at heq; have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
        have hge2 : 2 ≤ H.degree w := by
          rw [← card_neighborFinset_eq_degree, ← Finset.card_pair hne12]
          refine Finset.card_le_card fun z hz => ?_
          rw [mem_neighborFinset]
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact h1e
          · rw [Finset.mem_singleton.mp hz']; exact h2e
        have := hdeg2 w; omega
      -- Show `∀ w, H.Reachable v w → w ∈ c.support`!
      have hclosed : ∀ w ∈ c.support, ∀ z, H.Adj w z → z ∈ c.support := by
        intro w hw z hwz
        let c' := c.rotate w hw
        have hc' : c'.IsCycle := (Walk.isCycle_rotate hw).mpr hc
        have hlen3 := hc'.three_le_length
        have h1e : H.Adj w (c'.getVert 1) := by
          have := c'.adj_getVert_succ (show 0 < c'.length by omega)
          rw [Walk.getVert_zero] at this; exact this
        have h2e : H.Adj w (c'.getVert (c'.length - 1)) := by
          have := c'.adj_getVert_succ (show c'.length - 1 < c'.length by omega)
          rw [show c'.length - 1 + 1 = c'.length by omega, Walk.getVert_length] at this
          exact this.symm
        have hne12 : c'.getVert 1 ≠ c'.getVert (c'.length - 1) := by
          intro heq
          have hnd := hc'.support_nodup
          have hg1 : c'.getVert 1 =
            c'.support.tail[0]'(by rw [List.length_tail, Walk.length_support]; omega) := by
            rw [Walk.getVert_eq_support_getElem c' (by omega), List.getElem_tail]
          have hg2 : c'.getVert (c'.length - 1) =
              c'.support.tail[c'.length -
                2]'(by rw [List.length_tail, Walk.length_support]; omega) := by
            rw [Walk.getVert_eq_support_getElem c' (by omega), List.getElem_tail]
            congr 1; omega
          rw [hg1, hg2] at heq; have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
        have hpair : ({c'.getVert 1, c'.getVert (c'.length - 1)} : Finset _) = H.neighborFinset w :=
          Finset.eq_of_subset_of_card_le
            (fun y hy => by
              rw [mem_neighborFinset]; rcases Finset.mem_insert.mp hy with rfl | hy'
              · exact h1e
              · rw [Finset.mem_singleton.mp hy']; exact h2e)
            (by rw [card_neighborFinset_eq_degree, hc_deg2 w hw, Finset.card_pair hne12])
        have hz_pair : z ∈ ({c'.getVert 1, c'.getVert (c'.length - 1)} : Finset _) :=
          hpair ▸ (mem_neighborFinset H w z).mpr hwz
        rcases Finset.mem_insert.mp hz_pair with rfl | hz'
        · exact (Walk.mem_support_rotate_iff c w hw).mp (Walk.getVert_mem_support c' 1)
        · rw [Finset.mem_singleton.mp hz']
          exact (Walk.mem_support_rotate_iff c w hw).mp
            (Walk.getVert_mem_support c' (c'.length - 1))
      intro w ⟨q⟩
      have hmem : w ∈ c.support := by
        suffices ∀ {x y : ↥({x : {v // v ∈ G.vertices} | x.1 ∈ U}ᶜ)} (r : H.Walk x y),
            x ∈ c.support → y ∈ c.support from this q (Walk.start_mem_support c)
        intro x y r; induction r with
        | nil => exact id
        | cons hxy _ ih => intro hx; exact ih (hclosed _ hx _ hxy)
      exact hc_deg2 w hmem
    -- Now `reachableInRem G rem v.1.1` has all vertices of degree 2, contradicting `h2v`!
    have hcomp_all : (reachableInRem G rem v.1.1).all
        (fun w => decide ((rem.filter fun z => decide (z ≠ w) && G.adjBool w z).length = 2)) =
          true := by
      rw [List.all_eq_true]
      intro w hw
      have hw_rem : w ∈ rem := by
        have hsub : ∀ (t : ℕ) (acc : List ℕ), (∀ z ∈ acc, z ∈ rem) →
          ∀ z ∈ (remBfsStep G rem)^[t] acc, z ∈ rem := by
          intro t; induction t with
          | zero => intro _ h; exact h
          | succ t iht =>
            intro _ h z hz
            rw [Function.iterate_succ_apply'] at hz
            exact remBfsStep_subset G rem _ z hz
        exact hsub rem.length [v.1.1] (by simpa using hv_rem) w hw
      obtain ⟨hwV, hwU⟩ := (hrem_iff w).mp hw_rem
      have hreach_vw : (G.induced.induce {x : {v // v ∈ G.vertices} | x.1 ∈ rem}).Reachable
          ⟨v.1, hv_rem⟩ ⟨⟨w, hwV⟩, hw_rem⟩ :=
        (reachableInRem_spec G rem hrem_nd (fun z hz => ((hrem_iff z).mp hz).1) hv_rem ⟨w,
          hwV⟩ hw_rem).mp hw
      have hreach_H : H.Reachable v ⟨⟨w, hwV⟩, hwU⟩ := by
        obtain ⟨q⟩ := hreach_vw
        let f : (G.induced.induce {x : {v // v ∈ G.vertices} | x.1 ∈ rem}) →g H :=
          ⟨fun x => ⟨x.1, ((hrem_iff x.1.1).mp x.2).2⟩, fun h => h⟩
        exact ⟨q.map f⟩
      rw [decide_eq_true_eq, ← hdeg_eq ⟨w, hwV⟩ hwU]
      exact hall2 ⟨⟨w, hwV⟩, hwU⟩ hreach_H
    simp only [hcomp_all, ↓reduceIte, reduceCtorEq] at h2v
  · rintro ⟨hacyc, hdeg2⟩
    constructor
    · intro u hu
      obtain ⟨huV, huU⟩ := (hrem_iff u).mp hu
      have hle2 := hdeg2 ⟨⟨u, huV⟩, huU⟩
      rw [hdeg_eq ⟨u, huV⟩ huU] at hle2
      have hle2' : (rem.filter fun v => decide (v ≠ u) && G.adjBool u v).length ≤ 2 := hle2
      have hnot3 : ¬(3 ≤ (rem.filter fun v => decide (v ≠ u) && G.adjBool u v).length) := by omega
      simp only [decide_eq_false hnot3, Bool.false_eq_true, ↓reduceIte]
    · intro u hu
      obtain ⟨huV, huU⟩ := (hrem_iff u).mp hu
      suffices ¬(reachableInRem G rem u).all
          (fun w => decide ((rem.filter fun z => decide (z ≠ w) && G.adjBool w z).length = 2)) =
            true by
        have hf_all := Bool.eq_false_iff.mpr this
        simp only [hf_all, Bool.false_eq_true, ↓reduceIte]
      intro hall
      let K : Finset ↥({x : {v // v ∈ G.vertices} | x.1 ∈ U}ᶜ) :=
        Finset.univ.filter fun x => x.1.1 ∈ reachableInRem G rem u
      have huK : (⟨⟨u, huV⟩, huU⟩ : ↥({x : {v // v ∈ G.vertices} | x.1 ∈ U}ᶜ)) ∈ K := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact (reachableInRem_spec G rem hrem_nd (fun z hz => ((hrem_iff z).mp hz).1) hu ⟨u,
          huV⟩ hu).mpr Reachable.rfl
      let HK : SimpleGraph K := H.induce (K : Set _)
      have hHK_conn : HK.Connected := by
        have : Nonempty K := ⟨⟨_, huK⟩⟩
        have hr0 : ∀ x : K, HK.Reachable ⟨⟨⟨u, huV⟩, huU⟩, huK⟩ x := fun x => by
          have hx_rem : x.1.1.1 ∈ rem := (hrem_iff x.1.1.1).mpr ⟨x.1.1.2, x.1.2⟩
          have hreach_rem :=
            (reachableInRem_spec G rem hrem_nd (fun z hz =>
                ((hrem_iff z).mp hz).1) hu x.1.1 hx_rem).mp
            (Finset.mem_filter.mp x.2).2
          obtain ⟨q⟩ := hreach_rem
          have hmap : ∀ {a b : ↥{x : {v // v ∈ G.vertices} | x.1 ∈ rem}}
              (r : (G.induced.induce {x : {v // v ∈ G.vertices} | x.1 ∈ rem}).Walk a b)
              (ha : a.1.1 ∈ reachableInRem G rem u) (hb : b.1.1 ∈ reachableInRem G rem u),
              HK.Reachable ⟨⟨a.1, ((hrem_iff a.1.1).mp a.2).2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
                ⟨⟨b.1, ((hrem_iff b.1.1).mp b.2).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  hb⟩⟩ := by
            intro a b r; induction r with
            | nil => intro _ _; exact Reachable.rfl
            | @cons a b c hab r' ih =>
              intro ha' hc'
              have hb' : b.1.1 ∈ reachableInRem G rem u :=
                (reachableInRem_spec G rem hrem_nd (fun z hz =>
                    ((hrem_iff z).mp hz).1) hu b.1 b.2).mpr
                  (((reachableInRem_spec G rem hrem_nd (fun z hz =>
                      ((hrem_iff z).mp hz).1) hu a.1 a.2).mp ha').trans hab.reachable)
              have hab' : HK.Adj
                  ⟨⟨a.1, ((hrem_iff a.1.1).mp a.2).2⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩⟩
                  ⟨⟨b.1, ((hrem_iff b.1.1).mp b.2).2⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'⟩⟩ := hab
              exact hab'.reachable.trans (ih hb' hc')
          exact hmap q ((reachableInRem_spec G rem hrem_nd (fun z hz =>
              ((hrem_iff z).mp hz).1) hu ⟨u, huV⟩ hu).mpr Reachable.rfl)
            (Finset.mem_filter.mp x.2).2
        exact ⟨fun x y => (hr0 x).symm.trans (hr0 y)⟩
      have hHK_tree : HK.IsTree := ⟨hHK_conn, hacyc.induce _⟩
      -- Every vertex of `HK` has degree `2` in `HK` (same neighbors as in `H`, since `K` is a
      -- connected component)!
      have hHK_deg2 : ∀ x : K, HK.degree x = 2 := fun x => by
        have hx_comp : x.1.1.1 ∈ reachableInRem G rem u := (Finset.mem_filter.mp x.2).2
        have hx_rem : x.1.1.1 ∈ rem := (hrem_iff x.1.1.1).mpr ⟨x.1.1.2, x.1.2⟩
        have hH_deg_x : H.degree x.1 = 2 := by
          rw [hdeg_eq x.1.1 x.1.2]
          exact decide_eq_true_eq.mp (List.all_eq_true.mp hall x.1.1.1 hx_comp)
        have hbij : (HK.neighborFinset x).card = (H.neighborFinset x.1).card := by
          refine Finset.card_bij (fun y _ => y.1)
            (fun y hy => (mem_neighborFinset H x.1 y.1).mpr ((mem_neighborFinset HK x y).mp hy))
            (fun _ _ _ _ h => Subtype.ext h) (fun y hy => ?_)
          have hadj : H.Adj x.1 y := (mem_neighborFinset H x.1 y).mp hy
          have hy_rem : y.1.1 ∈ rem := (hrem_iff y.1.1).mpr ⟨y.1.2, y.2⟩
          have hy_comp : y.1.1 ∈ reachableInRem G rem u :=
            (reachableInRem_spec G rem hrem_nd (fun z hz =>
                ((hrem_iff z).mp hz).1) hu y.1 hy_rem).mpr
              (((reachableInRem_spec G rem hrem_nd (fun z hz =>
                  ((hrem_iff z).mp hz).1) hu x.1.1 hx_rem).mp hx_comp).trans
                (Adj.reachable hadj))
          exact ⟨⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_comp⟩⟩,
            (mem_neighborFinset HK x _).mpr hadj, rfl⟩
        rw [← card_neighborFinset_eq_degree, hbij, card_neighborFinset_eq_degree, hH_deg_x]
      have hsum := HK.sum_degrees_eq_twice_card_edges
      have hedge := hHK_tree.card_edgeFinset
      simp only [hHK_deg2, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Fintype.card_coe] at hsum
      rw [Fintype.card_coe] at hedge
      have hKpos : 1 ≤ K.card := Finset.card_pos.mpr ⟨_, huK⟩
      omega

theorem firstDPPick_some_mem (G : Cslib.Complexity.Graph) (U : List ℕ) (b0 b1 : Bool) {v : ℕ}
    (h : firstDPPick G U b0 b1 = some v) : v ∈ G.vertices ∧ v ∉ U := by
  unfold firstDPPick at h
  dsimp only at h
  set rem := G.distinctVertices.filter fun v => decide (v ∉ U)
  have hrem_iff : ∀ x, x ∈ rem ↔ x ∈ G.vertices ∧ x ∉ U := fun x => by
    simp [rem, Graph.mem_distinctVertices]
  cases hf : rem.findSome? (fun u =>
      if decide (3 ≤ (rem.filter fun v => decide (v ≠ u) && G.adjBool u v).length) then
        some (pick4 b0 b1 u ((rem.filter fun v => decide (v ≠ u) && G.adjBool u v).getD 0 0)
          ((rem.filter fun v => decide (v ≠ u) && G.adjBool u v).getD 1 0)
          ((rem.filter fun v => decide (v ≠ u) && G.adjBool u v).getD 2 0))
      else none) with
  | some x =>
    rw [hf] at h; injection h with hxv; subst hxv
    obtain ⟨u, hu, h1⟩ := findSome_eq_some hf
    split_ifs at h1 with hlen
    injection h1 with h1'; subst h1'
    have hlen3 : 3 ≤ (rem.filter fun v => decide (v ≠ u) && G.adjBool u v).length :=
      decide_eq_true_eq.mp hlen
    set nbrs := rem.filter fun v => decide (v ≠ u) && G.adjBool u v
    have hmem_getD : ∀ i < 3, nbrs.getD i 0 ∈ rem := fun i hi => by
      have hi' : i < nbrs.length := by
        have : nbrs.length = (rem.filter fun v => decide (v ≠ u) && G.adjBool u v).length := rfl
        omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
      exact (List.mem_filter.mp (List.getElem_mem hi')).1
    have hv_rem : pick4 b0 b1 u (nbrs.getD 0 0) (nbrs.getD 1 0) (nbrs.getD 2 0) ∈ rem := by
      unfold pick4; split_ifs
      · exact hmem_getD 2 (by decide)
      · exact hmem_getD 0 (by decide)
      · exact hmem_getD 1 (by decide)
      · exact hu
    exact (hrem_iff _).mp hv_rem
  | none =>
    rw [hf] at h
    obtain ⟨u, hu, h1⟩ := findSome_eq_some h
    split_ifs at h1 with hc
    injection h1 with h1'; subst h1'
    exact (hrem_iff u).mp hu

theorem disjointPathsModProbe_some_spec {G : Cslib.Complexity.Graph} {r : ℕ} {U : List ℕ}
    (h : disjointPathsModProbe G r = some U) :
    U.Nodup ∧ (∀ v ∈ U, v ∈ G.vertices) ∧
      IsModulator IsDisjointPaths G.induced {x : {v // v ∈ G.vertices} | x.1 ∈ U} ∧
      U.length ≤ r.size / 2 := by
  unfold disjointPathsModProbe at h
  dsimp only at h
  set b := r.size / 2
  set step : List ℕ → ℕ → List ℕ := fun U i =>
    match firstDPPick G U (r.testBit (2 * i)) (r.testBit (2 * i + 1)) with
    | none => U | some v => v :: U
  have hinv : ∀ (l : List ℕ) (U₀ : List ℕ),
      U₀.Nodup → (∀ v ∈ U₀, v ∈ G.vertices) →
      (l.foldl step U₀).Nodup ∧ (∀ v ∈ l.foldl step U₀, v ∈ G.vertices) ∧
      (l.foldl step U₀).length ≤ U₀.length + l.length := by
    intro l; induction l with
    | nil => intro U₀ hnd hV; exact ⟨hnd, hV, by simp⟩
    | cons i l ih =>
      intro U₀ hnd hV
      simp only [List.foldl_cons, List.length_cons]
      have hst : (step U₀ i).Nodup ∧ (∀ v ∈ step U₀ i, v ∈ G.vertices) ∧
          (step U₀ i).length ≤ U₀.length + 1 := by
        dsimp only [step]
        cases hp : firstDPPick G U₀ (r.testBit (2 * i)) (r.testBit (2 * i + 1)) with
        | none => exact ⟨hnd, hV, by dsimp only; omega⟩
        | some v =>
          obtain ⟨hvV, hvU⟩ := firstDPPick_some_mem G U₀ _ _ hp
          exact ⟨List.nodup_cons.mpr ⟨hvU, hnd⟩,
            fun w hw => (List.mem_cons.mp hw).elim (· ▸ hvV) (hV w), by simp⟩
      obtain ⟨h1, h2, h3⟩ := ih (step U₀ i) hst.1 hst.2.1
      exact ⟨h1, h2, by omega⟩
  obtain ⟨hnd, hV, hlen⟩ := hinv (List.range b) [] List.nodup_nil (by simp)
  split_ifs at h with hsome
  injection h with hU
  have hnone : firstDPPick G U false false = none :=
    Option.not_isSome_iff_eq_none.mp (by rw [← hU]; simpa using hsome)
  rw [firstDPPick_eq_none_iff] at hnone
  exact ⟨hU ▸ hnd, hU ▸ hV, hnone, by rw [← hU]; simpa using hlen⟩

theorem disjointPathsModProbe_exists_witness (G : Cslib.Complexity.Graph) :
    ∃ r ≤ 2 ^ (2 * distanceToDisjointPaths G.induced +
      1) - 1, (disjointPathsModProbe G r).isSome := by
  classical
  set p := distanceToDisjointPaths G.induced
  obtain ⟨C₀, hC₀mod, hC₀card⟩ := exists_finset_isModulator_isDisjointPaths G.induced
  have hC₀p : C₀.card ≤ p := le_of_eq hC₀card
  suffices ∀ (k : ℕ) (U : List ℕ) (C : Finset {v // v ∈ G.vertices}),
      U.Nodup → (∀ v ∈ U, ∃ hv : v ∈ G.vertices, (⟨v, hv⟩ : {x // x ∈ G.vertices}) ∈ C) →
      IsModulator IsDisjointPaths G.induced (C : Set {v // v ∈ G.vertices}) →
      C.card - U.length ≤ k →
      ∃ code < 2 ^ (2 * k),
        let step := fun U i =>
          match firstDPPick G U (code.testBit (2 * i)) (code.testBit (2 * i + 1)) with
          | none => U | some v => v :: U
        IsModulator IsDisjointPaths G.induced
          {x : {v // v ∈ G.vertices} | x.1 ∈ (List.range k).foldl step U} by
    obtain ⟨code, hcode_lt, hmod⟩ :=
      this p [] C₀ List.nodup_nil (by simp) hC₀mod (by simpa using hC₀p)
    let r := 2 ^ (2 * p) + code
    have hr_le : r ≤ 2 ^ (2 * p + 1) - 1 := by
      have hp1 : 1 ≤ 2 ^ (2 * p + 1) := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ]; omega
    have hr_size : r.size = 2 * p + 1 := by
      refine le_antisymm (Nat.size_le.mpr (by rw [pow_succ]; omega)) ?_
      by_contra hlt; push Not at hlt
      have : r < 2 ^ (2 * p) := Nat.size_le.mp (by omega)
      omega
    have hr_div : r.size / 2 = p := by rw [hr_size]; omega
    have hbit_eq : ∀ i < p, r.testBit (2 * i) = code.testBit (2 * i) ∧
        r.testBit (2 * i + 1) = code.testBit (2 * i + 1) := fun i hi => by
      have hpow : ∀ j < 2 * p, (2 ^ (2 * p) + code).testBit j = code.testBit j := fun j hj => by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hdiv : (2 ^ (2 * p) + code) / 2 ^ j = 2 ^ (2 * p - j) + code / 2 ^ j := by
          rw [show 2 ^ (2 * p) = 2 ^ (2 * p - j) * 2 ^ j from by
              rw [← pow_add, Nat.sub_add_cancel (le_of_lt hj)],
            add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j), add_comm]
        rw [hdiv, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod,
          Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega)), zero_add, Nat.mod_mod]
      exact ⟨hpow _ (by omega), hpow _ (by omega)⟩
    have hfold_eq : ∀ m ≤ p, ∀ U₀ : List ℕ,
        (List.range m).foldl (fun U i =>
          match firstDPPick G U (r.testBit (2 * i)) (r.testBit (2 * i + 1)) with
          | none => U | some v => v :: U) U₀ =
        (List.range m).foldl (fun U i =>
          match firstDPPick G U (code.testBit (2 * i)) (code.testBit (2 * i + 1)) with
          | none => U | some v => v :: U) U₀ := by
      intro m hm; induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro U₀
        rw [List.range_succ, List.foldl_append, List.foldl_append, ih (by omega)]
        simp only [List.foldl_cons, List.foldl_nil, (hbit_eq m (by omega)).1,
          (hbit_eq m (by omega)).2]
    refine ⟨r, hr_le, ?_⟩
    unfold disjointPathsModProbe
    dsimp only
    rw [hr_div, hfold_eq p le_rfl []]
    have hnone : firstDPPick G _ false false = none := (firstDPPick_eq_none_iff G _).mpr hmod
    simp [hnone]
  intro k; induction k with
  | zero =>
    intro U C hnd hUC hCmod hcard
    refine ⟨0, by decide, ?_⟩
    simp only [List.range_zero, List.foldl_nil]
    have hUle : U.length ≤ (Finset.univ.filter fun x : {v // v ∈ G.vertices} => x.1 ∈ U).card := by
      have hnd' : (U.attach.map fun x => (⟨x.1, (hUC x.1 x.2).1⟩ : {v // v ∈ G.vertices})).Nodup :=
        List.Nodup.map
          (fun _ _ h => Subtype.ext (congrArg (Subtype.val : {v // v ∈ G.vertices} → ℕ) h))
          (List.nodup_attach.mpr hnd)
      have hlen_eq : U.length =
          (U.attach.map fun x => (⟨x.1,
            (hUC x.1 x.2).1⟩ : {v // v ∈ G.vertices})).toFinset.card := by
        rw [List.toFinset_card_of_nodup hnd']; simp
      rw [hlen_eq]
      refine Finset.card_le_card fun x hx => ?_
      rw [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨⟨v, hv⟩, _, rfl⟩ := hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    have hsub' : (Finset.univ.filter fun x : {v // v ∈ G.vertices} => x.1 ∈ U) ⊆ C := fun x hx =>
      (hUC x.1 (Finset.mem_filter.mp hx).2).2
    have heq := Finset.eq_of_subset_of_card_le hsub' (by omega)
    have hset : (C : Set {v // v ∈ G.vertices}) = {x | x.1 ∈ U} := by
      ext x; rw [← heq]; simp
    exact hset ▸ hCmod
  | succ k ih =>
    intro U C hnd hUC hCmod hcard
    set rem := G.distinctVertices.filter fun v => decide (v ∉ U)
    have hrem_nd : rem.Nodup := G.nodup_distinctVertices.filter _
    have hrem_iff : ∀ v, v ∈ rem ↔ v ∈ G.vertices ∧ v ∉ U := fun v => by
      simp [rem, Graph.mem_distinctVertices]
    -- Case 1: `firstDPPick G U false false = none` (`U` is already a modulator!).
    cases h0 : firstDPPick G U false false with
    | none =>
      have hmod := (firstDPPick_eq_none_iff G U).mp h0
      have hstay : ∀ m, (List.range m).foldl (fun U' i =>
          match firstDPPick G U' ((0 : ℕ).testBit (2 * i)) ((0 : ℕ).testBit (2 * i + 1)) with
          | none => U' | some v => v :: U') U = U := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm =>
          rw [List.range_succ, List.foldl_append, ihm]
          simp only [List.foldl_cons, List.foldl_nil, Nat.zero_testBit, h0]
      refine ⟨0, by positivity, ?_⟩
      dsimp only
      rw [hstay (k + 1)]
      exact hmod
    | some _ =>
      -- Case 2: Check whether the degree-`≥ 3` branch fired or the cycle branch fired!
      cases hf : rem.findSome? (fun u =>
          if decide (3 ≤ (rem.filter fun v => decide (v ≠ u) && G.adjBool u v).length) then
            some (pick4 false false u
              ((rem.filter fun v => decide (v ≠ u) && G.adjBool u v).getD 0 0)
              ((rem.filter fun v => decide (v ≠ u) && G.adjBool u v).getD 1 0)
              ((rem.filter fun v => decide (v ≠ u) && G.adjBool u v).getD 2 0))
          else none) with
      | some u =>
        obtain ⟨u', hu, h1⟩ := findSome_eq_some hf
        split_ifs at h1 with hlen
        injection h1 with h1'; dsimp only [pick4] at h1'; subst h1'
        have hlen3 : 3 ≤ (rem.filter fun v => decide (v ≠ u') && G.adjBool u' v).length :=
          decide_eq_true_eq.mp hlen
        set nbrs := rem.filter fun v => decide (v ≠ u') && G.adjBool u' v
        set v1 := nbrs.getD 0 0; set v2 := nbrs.getD 1 0; set v3 := nbrs.getD 2 0
        have hmem_i : ∀ i < 3, nbrs.getD i 0 ∈ nbrs := fun i hi => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact List.getElem_mem (by omega)
        have hne_ij : ∀ i j, i < 3 → j < 3 → i ≠ j → nbrs.getD i 0 ≠ nbrs.getD j 0 :=
          fun i j hi hj hij heq => by
          simp only [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (show i < nbrs.length by omega),
            List.getElem?_eq_getElem (show j < nbrs.length by omega), Option.getD_some] at heq
          exact hij ((List.Nodup.getElem_inj_iff (hrem_nd.filter _)).mp heq)
        obtain ⟨huV, huU⟩ := (hrem_iff u').mp hu
        have hv1_m := List.mem_filter.mp (hmem_i 0 (by decide))
        have hv2_m := List.mem_filter.mp (hmem_i 1 (by decide))
        have hv3_m := List.mem_filter.mp (hmem_i 2 (by decide))
        obtain ⟨hv1V, hv1U⟩ := (hrem_iff v1).mp hv1_m.1
        obtain ⟨hv2V, hv2U⟩ := (hrem_iff v2).mp hv2_m.1
        obtain ⟨hv3V, hv3U⟩ := (hrem_iff v3).mp hv3_m.1
        have hmemC : (⟨u', huV⟩ : {x // x ∈ G.vertices}) ∈ C ∨
            (⟨v1, hv1V⟩ : {x // x ∈ G.vertices}) ∈ C ∨
            (⟨v2, hv2V⟩ : {x // x ∈ G.vertices}) ∈ C ∨
            (⟨v3, hv3V⟩ : {x // x ∈ G.vertices}) ∈ C := by
          by_contra hnone; push Not at hnone
          have hdeg2 :=
            (isDisjointPaths_iff_finite.mp (isModulator_iff.mp hCmod)).2 ⟨⟨u', huV⟩, hnone.1⟩
          have hadj1 : G.induced.Adj ⟨u', huV⟩ ⟨v1, hv1V⟩ :=
            (Graph.adjBool_eq_true_iff G _ _).mp (Bool.and_eq_true _ _ |>.mp hv1_m.2).2
          have hadj2 : G.induced.Adj ⟨u', huV⟩ ⟨v2, hv2V⟩ :=
            (Graph.adjBool_eq_true_iff G _ _).mp (Bool.and_eq_true _ _ |>.mp hv2_m.2).2
          have hadj3 : G.induced.Adj ⟨u', huV⟩ ⟨v3, hv3V⟩ :=
            (Graph.adjBool_eq_true_iff G _ _).mp (Bool.and_eq_true _ _ |>.mp hv3_m.2).2
          have hsub : ({⟨⟨v1, hv1V⟩, hnone.2.1⟩, ⟨⟨v2, hv2V⟩, hnone.2.2.1⟩,
              ⟨⟨v3, hv3V⟩, hnone.2.2.2⟩}
                : Finset _) ⊆ (G.induced.induce (C : Set _)ᶜ).neighborFinset ⟨⟨u', huV⟩,
                  hnone.1⟩ := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rw [mem_neighborFinset]; rcases hz with rfl | rfl | rfl <;> assumption
          have hc3 : ({⟨⟨v1, hv1V⟩, hnone.2.1⟩, ⟨⟨v2, hv2V⟩, hnone.2.2.1⟩,
              ⟨⟨v3, hv3V⟩, hnone.2.2.2⟩} : Finset ↥(C : Set {x // x ∈ G.vertices})ᶜ).card = 3 := by
            have h12 : v1 ≠ v2 := hne_ij 0 1 (by decide) (by decide) (by decide)
            have h13 : v1 ≠ v3 := hne_ij 0 2 (by decide) (by decide) (by decide)
            have h23 : v2 ≠ v3 := hne_ij 1 2 (by decide) (by decide) (by decide)
            rw [Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, not_or]
              exact ⟨h12, h13⟩),
              Finset.card_pair (by simp only [ne_eq, Subtype.mk.injEq]; exact h23)]
          have h3 : 3 ≤ (G.induced.induce (C : Set _)ᶜ).degree ⟨⟨u', huV⟩, hnone.1⟩ := by
            rw [← card_neighborFinset_eq_degree, ← hc3]; exact Finset.card_le_card hsub
          omega
        obtain ⟨b0, b1, hvV, hvU, hvC⟩ : ∃ b0 b1,
            let v := pick4 b0 b1 u' v1 v2 v3
            ∃ hv : v ∈ G.vertices, v ∉ U ∧ (⟨v, hv⟩ : {x // x ∈ G.vertices}) ∈ C := by
          rcases hmemC with hA | hB | hC | hD
          · exact ⟨false, false, huV, huU, hA⟩
          · exact ⟨true, false, hv1V, hv1U, hB⟩
          · exact ⟨false, true, hv2V, hv2U, hC⟩
          · exact ⟨true, true, hv3V, hv3U, hD⟩
        set v := pick4 b0 b1 u' v1 v2 v3
        have hpick_eq : firstDPPick G U b0 b1 = some v := by
          unfold firstDPPick
          dsimp only
          have hfs : rem.findSome? (fun u₀ =>
              if decide (3 ≤ (rem.filter fun v' => decide (v' ≠ u₀) && G.adjBool u₀ v').length) then
                some (pick4 b0 b1 u₀
                  ((rem.filter fun v' => decide (v' ≠ u₀) && G.adjBool u₀ v').getD 0 0)
                  ((rem.filter fun v' => decide (v' ≠ u₀) && G.adjBool u₀ v').getD 1 0)
                  ((rem.filter fun v' => decide (v' ≠ u₀) && G.adjBool u₀ v').getD 2 0))
              else none) = some v := by
            suffices ∀ (l : List ℕ) (x : ℕ),
                l.findSome? (fun u₀ =>
                  if decide
                      (3 ≤ (rem.filter fun v' => decide (v' ≠ u₀) && G.adjBool u₀ v').length) then
                    some (pick4 false false u₀
                      ((rem.filter fun v' => decide (v' ≠ u₀) && G.adjBool u₀ v').getD 0 0)
                      ((rem.filter fun v' => decide (v' ≠ u₀) && G.adjBool u₀ v').getD 1 0)
                      ((rem.filter fun v' => decide (v' ≠ u₀) && G.adjBool u₀ v').getD 2 0))
                  else none) = some x →
                l.findSome? (fun u₀ =>
                  if decide
                      (3 ≤ (rem.filter fun v' => decide (v' ≠ u₀) && G.adjBool u₀ v').length) then
                    some (pick4 b0 b1 u₀
                      ((rem.filter fun v' => decide (v' ≠ u₀) && G.adjBool u₀ v').getD 0 0)
                      ((rem.filter fun v' => decide (v' ≠ u₀) && G.adjBool u₀ v').getD 1 0)
                      ((rem.filter fun v' => decide (v' ≠ u₀) && G.adjBool u₀ v').getD 2 0))
                  else none) =
                  some (pick4 b0 b1 x ((rem.filter fun v' => decide (v' ≠
                    x) && G.adjBool x v').getD 0 0)
                    ((rem.filter fun v' => decide (v' ≠ x) && G.adjBool x v').getD 1 0)
                    ((rem.filter fun v' => decide (v' ≠ x) && G.adjBool x v').getD 2 0)) by
              exact this rem u' hf
            intro l; induction l with
            | nil => intro _ h; simp at h
            | cons a tl ih_l =>
              intro x h
              simp only [List.findSome?_cons] at h ⊢
              split_ifs at h ⊢ with hcond
              · injection h with hax; dsimp only [pick4] at hax; subst hax; rfl
              · exact ih_l x h
          rw [show G.distinctVertices.filter (fun v => decide (v ∉ U)) = rem from rfl, hfs]
        -- Recurse on `v :: U`!
        have hcard_lt : C.card - (v :: U).length ≤ k := by
          have hU_lt : U.length < C.card := by
            have hsub_fin : (U.attach.map fun x => (⟨x.1,
              (hUC x.1 x.2).1⟩ : {x // x ∈ G.vertices})).toFinset ⊆
                C.erase ⟨v, hvV⟩ := fun x hx => by
              obtain ⟨⟨y, hy⟩, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
              refine Finset.mem_erase.mpr ⟨fun heq => ?_, (hUC y hy).2⟩
              have hyeq : y = v := congrArg (Subtype.val : {x // x ∈ G.vertices} → ℕ) heq
              exact hvU (hyeq ▸ hy)
            have hnd' : (U.attach.map fun x => (⟨x.1,
              (hUC x.1 x.2).1⟩ : {x // x ∈ G.vertices})).Nodup :=
              List.Nodup.map (fun _ _ h => Subtype.ext
                (congrArg (Subtype.val : {x // x ∈ G.vertices} → ℕ) h))
                (List.nodup_attach.mpr hnd)
            have hle_er := Finset.card_le_card hsub_fin
            rw [List.toFinset_card_of_nodup hnd', List.length_map, List.length_attach,
              Finset.card_erase_of_mem hvC] at hle_er
            have := Finset.card_pos.mpr ⟨_, hvC⟩; omega
          simp only [List.length_cons]; omega
        obtain ⟨code', hcode'_lt, hmod'⟩ := ih (v :: U) C (List.nodup_cons.mpr ⟨hvU, hnd⟩)
          (fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ ⟨hvV, hvC⟩) (hUC w)) hCmod hcard_lt
        let code := (if b0 then 1 else 0) + 2 * ((if b1 then 1 else 0) + 2 * code')
        have hcode_lt : code < 2 ^ (2 * (k + 1)) := by
          have hpow : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
            rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
          dsimp only [code]; split_ifs <;> omega
        have hb0_eq : code.testBit 0 = b0 := by
          dsimp only [code]; cases b0 <;> simp [Nat.testBit_zero]
        have hb1_eq : code.testBit 1 = b1 := by
          dsimp only [code]; cases b0 <;> cases b1 <;> simp [Nat.testBit_succ,
            Nat.testBit_zero] <;> omega
        have hshift : ∀ j, code.testBit (j + 2) = code'.testBit j := fun j => by
          have hdiv : code / 4 = code' := by dsimp only [code]; split_ifs <;> omega
          rw [← hdiv, show (4 : ℕ) = 2 ^ 2 by decide, Nat.testBit_div_two_pow,
            show j + 2 = 2 + j by omega]
        have hfold_shift : (List.range (k + 1)).foldl
            (fun U' i => match firstDPPick G U' (code.testBit (2 * i)) (code.testBit (2 * i +
              1)) with
              | none => U' | some x => x :: U') U =
            (List.range k).foldl
              (fun U' i => match firstDPPick G U' (code'.testBit (2 * i)) (code'.testBit (2 * i +
                1)) with
                | none => U' | some x => x :: U') (v :: U) := by
          rw [List.range_succ_eq_map, List.foldl_cons]
          simp only [hb0_eq, hb1_eq, hpick_eq]
          rw [List.foldl_map]
          congr 1; funext U' i
          rw [show 2 * (i + 1) = 2 * i + 2 by omega,
            show 2 * i + 2 + 1 = (2 * i + 1) + 2 by omega, hshift, hshift]
        exact ⟨code, hcode_lt, by dsimp only; rw [hfold_shift]; exact hmod'⟩
      | none =>
        -- Cycle-component branch! `firstDPPick G U b0 b1 = some u` deterministically for ALL `(b0,
        -- b1)`!
        unfold firstDPPick at h0
        dsimp only at h0
        rw [show G.distinctVertices.filter (fun v => decide (v ∉ U)) = rem from rfl, hf] at h0
        obtain ⟨u, hu, h1⟩ := findSome_eq_some h0
        split_ifs at h1 with hall2
        injection h1 with h1'; subst h1'
        obtain ⟨huV, huU⟩ := (hrem_iff u).mp hu
        have hpick_all : ∀ b0 b1, firstDPPick G U b0 b1 = some u := fun b0 b1 => by
          unfold firstDPPick
          dsimp only
          have hnone_b : rem.findSome? (fun u' =>
              if decide (3 ≤ (rem.filter fun v' => decide (v' ≠ u') && G.adjBool u' v').length) then
                some (pick4 b0 b1 u'
                  ((rem.filter fun v' => decide (v' ≠ u') && G.adjBool u' v').getD 0 0)
                  ((rem.filter fun v' => decide (v' ≠ u') && G.adjBool u' v').getD 1 0)
                  ((rem.filter fun v' => decide (v' ≠ u') && G.adjBool u' v').getD 2 0))
              else none) = none := by
            rw [findSome_eq_none_iff] at hf ⊢
            intro u' hu'
            have hfu := hf u' hu'
            by_cases h3 : 3 ≤ (rem.filter fun v' => decide (v' ≠ u') && G.adjBool u' v').length
            · simp only [decide_eq_true h3, ↓reduceIte, reduceCtorEq] at hfu
            · simp only [decide_eq_false h3, Bool.false_eq_true, ↓reduceIte]
          rw [show G.distinctVertices.filter (fun v => decide (v ∉ U)) = rem from rfl, hnone_b]
          exact h0
        -- Show `C` intersects `comp := reachableInRem G rem u` at some `w` (otherwise `comp` is a
        -- cycle in `G \ C`)!
        set comp := reachableInRem G rem u
        have hC_hits_comp : ∃ w : {x // x ∈ G.vertices}, w.1 ∈ comp ∧ w ∈ C := by
          by_contra hnone; push Not at hnone
          let K : Finset ↥(C : Set {x // x ∈ G.vertices})ᶜ :=
            Finset.univ.filter fun x => x.1.1 ∈ comp
          have huK : (⟨⟨u, huV⟩, fun h => hnone ⟨u,
            huV⟩ ((reachableInRem_spec G rem hrem_nd (fun z hz => ((hrem_iff z).mp hz).1) hu ⟨u,
              huV⟩ hu).mpr Reachable.rfl) h⟩ :
              ↥(C : Set {x // x ∈ G.vertices})ᶜ) ∈ K :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (reachableInRem_spec G rem hrem_nd (fun z hz => ((hrem_iff z).mp hz).1) hu ⟨u,
                huV⟩ hu).mpr Reachable.rfl⟩
          let HK : SimpleGraph K := (G.induced.induce (C : Set _)ᶜ).induce (K : Set _)
          have hHK_conn : HK.Connected := by
            have : Nonempty K := ⟨⟨_, huK⟩⟩
            have hr0 : ∀ x : K, HK.Reachable ⟨_, huK⟩ x := fun x => by
              have hx_comp : x.1.1.1 ∈ comp := (Finset.mem_filter.mp x.2).2
              have hx_rem : x.1.1.1 ∈ rem := by
                have hsub : ∀ (t : ℕ) (acc : List ℕ), (∀ z ∈ acc, z ∈ rem) →
                  ∀ z ∈ (remBfsStep G rem)^[t] acc, z ∈ rem := by
                  intro t; induction t with
                  | zero => intro _ h; exact h
                  | succ t iht =>
                    intro _ h z hz
                    rw [Function.iterate_succ_apply'] at hz
                    exact remBfsStep_subset G rem _ z hz
                exact hsub rem.length [u]
                  (fun z hz => (List.mem_singleton.mp hz) ▸ hu) _ hx_comp
              have hreach_rem :=
                (reachableInRem_spec G rem hrem_nd (fun z hz =>
                    ((hrem_iff z).mp hz).1) hu x.1.1 hx_rem).mp hx_comp
              obtain ⟨q⟩ := hreach_rem
              have hmap : ∀ {a b : ↥{x : {v // v ∈ G.vertices} | x.1 ∈ rem}}
                  (r : (G.induced.induce {x : {v // v ∈ G.vertices} | x.1 ∈ rem}).Walk a b)
                  (ha : a.1.1 ∈ comp) (hb : b.1.1 ∈ comp),
                  HK.Reachable ⟨⟨a.1, hnone a.1 ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
                    ⟨⟨b.1, hnone b.1 hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩ := by
                intro a b r; induction r with
                | nil => intro _ _; exact Reachable.rfl
                | @cons a b c hab r' ih =>
                  intro ha' hc'
                  have hb' : b.1.1 ∈ comp :=
                    (reachableInRem_spec G rem hrem_nd (fun z hz =>
                        ((hrem_iff z).mp hz).1) hu b.1 b.2).mpr
                      (((reachableInRem_spec G rem hrem_nd (fun z hz =>
                          ((hrem_iff z).mp hz).1) hu a.1 a.2).mp ha').trans hab.reachable)
                  have hab' : HK.Adj
                      ⟨⟨a.1, hnone a.1 ha'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩⟩
                      ⟨⟨b.1, hnone b.1 hb'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'⟩⟩ := hab
                  exact hab'.reachable.trans (ih hb' hc')
              exact hmap q ((reachableInRem_spec G rem hrem_nd (fun z hz =>
                  ((hrem_iff z).mp hz).1) hu ⟨u, huV⟩ hu).mpr Reachable.rfl) hx_comp
            exact ⟨fun x y => (hr0 x).symm.trans (hr0 y)⟩
          have hHK_tree : HK.IsTree :=
            ⟨hHK_conn, (isDisjointPaths_iff_finite.mp (isModulator_iff.mp hCmod)).1.induce _⟩
          have hHK_deg2 : ∀ x : K, HK.degree x = 2 := fun x => by
            have hx_comp : x.1.1.1 ∈ comp := (Finset.mem_filter.mp x.2).2
            have hlen2 : (rem.filter fun z => decide (z ≠ x.1.1.1) && G.adjBool x.1.1.1 z).length =
              2 :=
              decide_eq_true_eq.mp (List.all_eq_true.mp hall2 x.1.1.1 hx_comp)
            have hx_rem : x.1.1.1 ∈ rem := by
              have hsub : ∀ (t : ℕ) (acc : List ℕ), (∀ z ∈ acc, z ∈ rem) →
                ∀ z ∈ (remBfsStep G rem)^[t] acc, z ∈ rem := by
                intro t; induction t with
                | zero => intro _ h; exact h
                | succ t iht =>
                  intro _ h z hz
                  rw [Function.iterate_succ_apply'] at hz
                  exact remBfsStep_subset G rem _ z hz
              exact hsub rem.length [u]
                (fun z hz => (List.mem_singleton.mp hz) ▸ hu) _ hx_comp
            rw [← card_neighborFinset_eq_degree, ← hlen2,
              ← List.toFinset_card_of_nodup (hrem_nd.filter _)]
            refine Finset.card_bij (fun y _ => y.1.1.1) (fun y hy => ?_)
              (fun _ _ _ _ h => Subtype.ext (Subtype.ext (Subtype.ext h)))
              (fun z hz => ?_)
            · have hadj : G.induced.Adj x.1.1 y.1.1 := (mem_neighborFinset HK x y).mp hy
              have hadj' : G.toSimpleGraph.Adj x.1.1.1 y.1.1.1 := Graph.induced_adj.mp hadj
              have hy_comp : y.1.1.1 ∈ comp := (Finset.mem_filter.mp y.2).2
              have hy_rem : y.1.1.1 ∈ rem := by
                have hsub : ∀ (t : ℕ) (acc : List ℕ), (∀ z ∈ acc, z ∈ rem) →
                  ∀ z ∈ (remBfsStep G rem)^[t] acc, z ∈ rem := by
                  intro t; induction t with
                  | zero => intro _ h; exact h
                  | succ t iht =>
                    intro _ h z hz
                    rw [Function.iterate_succ_apply'] at hz
                    exact remBfsStep_subset G rem _ z hz
                exact hsub rem.length [u]
                  (fun z hz => (List.mem_singleton.mp hz) ▸ hu) _ hy_comp
              exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hy_rem,
                by simp [show y.1.1.1 ≠ x.1.1.1 from fun h => hadj.ne (Subtype.ext h.symm),
                  (Graph.adjBool_eq_true_iff G _ _).mpr hadj']⟩)
            · obtain ⟨hz_rem, hcond⟩ := List.mem_filter.mp (List.mem_toFinset.mp hz)
              obtain ⟨hzV, _⟩ := (hrem_iff z).mp hz_rem
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              have hadj : G.induced.Adj x.1.1 ⟨z, hzV⟩ :=
                (Graph.adjBool_eq_true_iff G _ _).mp hcond.2
              have hz_comp : z ∈ comp :=
                (reachableInRem_spec G rem hrem_nd (fun y hy => ((hrem_iff y).mp hy).1) hu ⟨z,
                  hzV⟩ hz_rem).mpr
                  (((reachableInRem_spec G rem hrem_nd (fun y hy =>
                      ((hrem_iff y).mp hy).1) hu x.1.1 hx_rem).mp hx_comp).trans
                    (Adj.reachable hadj))
              exact ⟨⟨⟨⟨z, hzV⟩, hnone ⟨z, hzV⟩ hz_comp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hz_comp⟩⟩,
                (mem_neighborFinset HK x _).mpr hadj, rfl⟩
          have hsum := HK.sum_degrees_eq_twice_card_edges
          have hedge := hHK_tree.card_edgeFinset
          simp only [hHK_deg2, Finset.sum_const, Finset.card_univ, smul_eq_mul,
            Fintype.card_coe] at hsum
          rw [Fintype.card_coe] at hedge
          have hKpos : 1 ≤ K.card := Finset.card_pos.mpr ⟨_, huK⟩
          omega
        -- Swap `w ∈ C ∩ comp` for `u ∈ comp`: let `C' := insert ⟨u, huV⟩ (C.erase w)`!
        obtain ⟨w, hw_comp, hwC⟩ := hC_hits_comp
        let C' : Finset {x // x ∈ G.vertices} := insert ⟨u, huV⟩ (C.erase w)
        have hC'_card : C'.card ≤ C.card := by
          have := Finset.card_insert_le (⟨u, huV⟩ : {x // x ∈ G.vertices}) (C.erase w)
          rw [Finset.card_erase_of_mem hwC] at this
          have := Finset.card_pos.mpr ⟨_, hwC⟩; dsimp only [C']; omega
        have hUC' : ∀ z ∈ U, ∃ hz : z ∈ G.vertices, (⟨z, hz⟩ : {x // x ∈ G.vertices}) ∈ C' :=
          fun z hz => by
          obtain ⟨hzV, hzC⟩ := hUC z hz
          have hzw : (⟨z, hzV⟩ : {x // x ∈ G.vertices}) ≠ w := fun h => by
            have hw_rem : w.1 ∈ rem := by
              have hsub : ∀ (t : ℕ) (acc : List ℕ), (∀ y ∈ acc, y ∈ rem) →
                ∀ y ∈ (remBfsStep G rem)^[t] acc, y ∈ rem := by
                intro t; induction t with
                | zero => intro _ h; exact h
                | succ t iht =>
                  intro _ h y hy
                  rw [Function.iterate_succ_apply'] at hy
                  exact remBfsStep_subset G rem _ y hy
              exact hsub rem.length [u]
                (fun y hy => (List.mem_singleton.mp hy) ▸ hu) _ hw_comp
            exact ((hrem_iff w.1).mp hw_rem).2 (congrArg Subtype.val h ▸ hz)
          exact ⟨hzV, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzw, hzC⟩)⟩
        have hC'_mod : IsModulator IsDisjointPaths G.induced (C' : Set {x // x ∈ G.vertices}) := by
          rw [isModulator_iff, isDisjointPaths_iff_finite]
          have hdeg_le2_C' : ∀ x : ↥(C' : Set {x // x ∈ G.vertices})ᶜ,
              (G.induced.induce (C' : Set _)ᶜ).degree x ≤ 2 := fun x => by
            have hxU : x.1.1 ∉ U := fun hm => x.2 (hUC' x.1.1 hm).2
            have hx_rem : x.1.1 ∈ rem := (hrem_iff x.1.1).mpr ⟨x.1.2, hxU⟩
            have hle_rem : (G.induced.induce (C' : Set _)ᶜ).degree x ≤
                (rem.filter fun z => decide (z ≠ x.1.1) && G.adjBool x.1.1 z).length := by
              rw [← card_neighborFinset_eq_degree, ← List.toFinset_card_of_nodup (hrem_nd.filter _)]
              refine Finset.card_le_card_of_injOn (fun y => y.1.1) (fun y hy => ?_)
                (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
              have hadj : G.induced.Adj x.1 y.1 :=
                (mem_neighborFinset _ x y).mp (Finset.mem_coe.mp hy)
              have hadj' : G.toSimpleGraph.Adj x.1.1 y.1.1 := Graph.induced_adj.mp hadj
              have hyU : y.1.1 ∉ U := fun hm => y.2 (hUC' y.1.1 hm).2
              exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_filter.mpr
                ⟨(hrem_iff y.1.1).mpr ⟨y.1.2, hyU⟩, by simp [show y.1.1 ≠
                  x.1.1 from fun h => hadj.ne (Subtype.ext h.symm),
                  (Graph.adjBool_eq_true_iff G _ _).mpr hadj']⟩))
            have hnot3 : ¬(3 ≤
              (rem.filter fun z => decide (z ≠ x.1.1) && G.adjBool x.1.1 z).length) := by
              rw [findSome_eq_none_iff] at hf
              have hfx := hf x.1.1 hx_rem
              intro h3
              simp only [decide_eq_true h3, ↓reduceIte, reduceCtorEq] at hfx
            omega
          refine ⟨?_, hdeg_le2_C'⟩
          intro x c hc
          have hxU : x.1.1 ∉ U := fun hm => x.2 (hUC' x.1.1 hm).2
          have hx_rem : x.1.1 ∈ rem := (hrem_iff x.1.1).mpr ⟨x.1.2, hxU⟩
          have hc_rem : ∀ y ∈ c.support, y.1.1 ∈ rem := fun y _ =>
            (hrem_iff y.1.1).mpr ⟨y.1.2, fun hm => y.2 (hUC' y.1.1 hm).2⟩
          by_cases hx_comp : x.1.1 ∈ comp
          · have hreach_xu : (G.induced.induce {z : {v // v ∈ G.vertices} | z.1 ∈ rem}).Reachable
                ⟨x.1, hx_rem⟩ ⟨⟨u, huV⟩, hu⟩ :=
              ((reachableInRem_spec G rem hrem_nd (fun z hz =>
                  ((hrem_iff z).mp hz).1) hu x.1 hx_rem).mp hx_comp).symm
            obtain ⟨q⟩ := hreach_xu
            have hex_exit : ∀ {a b : ↥{z : {v // v ∈ G.vertices} | z.1 ∈ rem}}
                (r : (G.induced.induce {z : {v // v ∈ G.vertices} | z.1 ∈ rem}).Walk a b),
                (∃ y ∈ c.support, y.1 = a.1) → (∀ y ∈ c.support, y.1 ≠ b.1) →
                ∃ y ∈ c.support, ∃ z : {v // v ∈ G.vertices}, z.1 ∈ rem ∧
                  (∀ w ∈ c.support, w.1 ≠ z) ∧ G.induced.Adj y.1 z := by
              intro a b r; induction r with
              | nil => rintro ⟨y, hy, hya⟩ hnb; exact (hnb y hy hya).elim
              | @cons a b d hab r' ih =>
                intro ha hnd
                by_cases hb : ∃ y ∈ c.support, y.1 = b.1
                · exact ih hb hnd
                · obtain ⟨y, hy, hya⟩ := ha
                  exact ⟨y, hy, b.1, b.2, fun w hw hwb => hb ⟨w, hw, hwb⟩, hya ▸ hab⟩
            obtain ⟨y, hy, z, hz_rem, hz_not_c, hyz⟩ :=
              hex_exit q ⟨x, Walk.start_mem_support c, rfl⟩
              (fun y _ hyu => y.2 (hyu ▸ Finset.mem_insert_self _ _))
            let c' := c.rotate y hy
            have hc' : c'.IsCycle := (Walk.isCycle_rotate hy).mpr hc
            have hlen3 := hc'.three_le_length
            have h1e := c'.adj_getVert_succ (show 0 < c'.length by omega)
            have h2e := c'.adj_getVert_succ (show c'.length - 1 < c'.length by omega)
            rw [Walk.getVert_zero] at h1e
            rw [show c'.length - 1 + 1 = c'.length by omega, Walk.getVert_length] at h2e
            have hne12 : (c'.getVert 1).1 ≠ (c'.getVert (c'.length - 1)).1 := by
              intro heq
              have hnd := hc'.support_nodup
              have hg1 : c'.getVert 1 =
                c'.support.tail[0]'(by rw [List.length_tail, Walk.length_support]; omega) := by
                rw [Walk.getVert_eq_support_getElem c' (by omega), List.getElem_tail]
              have hg2 : c'.getVert (c'.length - 1) =
                  c'.support.tail[c'.length -
                    2]'(by rw [List.length_tail, Walk.length_support]; omega) := by
                rw [Walk.getVert_eq_support_getElem c' (by omega), List.getElem_tail]
                congr 1; omega
              have := (List.Nodup.getElem_inj_iff hnd).mp (hg1 ▸ hg2 ▸ Subtype.ext heq); omega
            have h1_c : c'.getVert 1 ∈ c.support :=
              (Walk.mem_support_rotate_iff c y hy).mp (Walk.getVert_mem_support c' 1)
            have h2_c : c'.getVert (c'.length - 1) ∈ c.support :=
              (Walk.mem_support_rotate_iff c y hy).mp (Walk.getVert_mem_support c' (c'.length - 1))
            have h3_rem : 3 ≤
              (rem.filter fun v => decide (v ≠ y.1.1) && G.adjBool y.1.1 v).length := by
              rw [← List.toFinset_card_of_nodup (hrem_nd.filter _)]
              have hsub : ({(c'.getVert 1).1.1, (c'.getVert (c'.length - 1)).1.1, z.1} : Finset ℕ) ⊆
                  (rem.filter fun v => decide (v ≠ y.1.1) && G.adjBool y.1.1 v).toFinset := by
                intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rw [List.mem_toFinset, List.mem_filter]
                rcases ht with rfl | rfl | rfl
                · have h1e' : G.toSimpleGraph.Adj y.1.1 (c'.getVert 1).1.1 :=
                    Graph.induced_adj.mp h1e
                  exact ⟨hc_rem _ h1_c, by simp [show (c'.getVert 1).1.1 ≠
                    y.1.1 from fun h => h1e.ne (Subtype.ext (Subtype.ext h.symm)),
                    (Graph.adjBool_eq_true_iff G _ _).mpr h1e']⟩
                · have h2e' : G.toSimpleGraph.Adj y.1.1 (c'.getVert (c'.length - 1)).1.1 :=
                    Graph.induced_adj.mp h2e.symm
                  exact ⟨hc_rem _ h2_c, by simp [show (c'.getVert (c'.length - 1)).1.1 ≠
                    y.1.1 from fun h => h2e.symm.ne (Subtype.ext (Subtype.ext h.symm)),
                    (Graph.adjBool_eq_true_iff G _ _).mpr h2e']⟩
                · have hyz' : G.toSimpleGraph.Adj y.1.1 z.1 := Graph.induced_adj.mp hyz
                  exact ⟨hz_rem, by simp [show z.1 ≠
                    y.1.1 from fun h => hyz.ne (Subtype.ext h.symm),
                    (Graph.adjBool_eq_true_iff G _ _).mpr hyz']⟩
              have h12 : (c'.getVert 1).1.1 ≠ (c'.getVert (c'.length - 1)).1.1 :=
                fun h => hne12 (Subtype.ext h)
              have h1z : (c'.getVert 1).1.1 ≠ z.1 :=
                fun h => hz_not_c _ h1_c (Subtype.ext h)
              have h2z : (c'.getVert (c'.length - 1)).1.1 ≠ z.1 :=
                fun h => hz_not_c _ h2_c (Subtype.ext h)
              have hc3 : ({(c'.getVert 1).1.1, (c'.getVert (c'.length -
                1)).1.1, z.1} : Finset ℕ).card = 3 := by
                rw [Finset.card_insert_of_notMem (by simp [h12, h1z]), Finset.card_pair h2z]
              exact hc3 ▸ Finset.card_le_card hsub
            rw [findSome_eq_none_iff] at hf
            have hfy := hf y.1.1 (hc_rem y hy)
            simp only [decide_eq_true h3_rem, ↓reduceIte, reduceCtorEq] at hfy
          · have hc_not_C : ∀ y ∈ c.support, y.1 ∉ C := by
              intro y hy hyC
              have hyw : y.1 = w := by
                by_contra hne
                exact y.2 (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hyC⟩))
              have hreach_xy : (G.induced.induce {z : {v // v ∈ G.vertices} | z.1 ∈ rem}).Reachable
                  ⟨x.1, hx_rem⟩ ⟨y.1, hc_rem y hy⟩ := by
                have hmap : ∀ {a b : ↥(C' : Set {v // v ∈ G.vertices})ᶜ}
                    (r : (G.induced.induce (C' : Set _)ᶜ).Walk a b),
                    (G.induced.induce {z : {v // v ∈ G.vertices} | z.1 ∈ rem}).Reachable
                      ⟨a.1, (hrem_iff a.1.1).mpr ⟨a.1.2, fun hm => a.2 (hUC' a.1.1 hm).2⟩⟩
                      ⟨b.1, (hrem_iff b.1.1).mpr ⟨b.1.2, fun hm => b.2 (hUC' b.1.1 hm).2⟩⟩ := by
                  intro a b r; induction r with
                  | nil => exact Reachable.rfl
                  | @cons u₁ u₂ u₃ hab _ ih =>
                    have hab' : (G.induced.induce {z : {v // v ∈ G.vertices} | z.1 ∈ rem}).Adj
                        ⟨u₁.1, (hrem_iff u₁.1.1).mpr ⟨u₁.1.2, fun hm => u₁.2 (hUC' u₁.1.1 hm).2⟩⟩
                        ⟨u₂.1, (hrem_iff u₂.1.1).mpr ⟨u₂.1.2, fun hm => u₂.2 (hUC' u₂.1.1 hm).2⟩⟩ :=
                      hab
                    exact hab'.reachable.trans ih
                exact hmap (c.takeUntil y hy)
              have hreach_uy : (G.induced.induce {z : {v // v ∈ G.vertices} | z.1 ∈ rem}).Reachable
                  ⟨⟨u, huV⟩, hu⟩ ⟨y.1, hc_rem y hy⟩ :=
                (reachableInRem_spec G rem hrem_nd (fun z hz =>
                    ((hrem_iff z).mp hz).1) hu y.1 (hc_rem y hy)).mp
                  (hyw ▸ hw_comp)
              exact hx_comp ((reachableInRem_spec G rem hrem_nd (fun z hz =>
                  ((hrem_iff z).mp hz).1) hu x.1 hx_rem).mpr
                (hreach_uy.trans hreach_xy.symm))
            have hlift : ∀ {a b : ↥(C' : Set {v // v ∈ G.vertices})ᶜ}
                (r : (G.induced.induce (C' : Set _)ᶜ).Walk a b)
                (hr : ∀ y ∈ r.support, y.1 ∉ C),
                ∃ rC : (G.induced.induce (C : Set _)ᶜ).Walk ⟨a.1, hr a (Walk.start_mem_support r)⟩
                  ⟨b.1, hr b (Walk.end_mem_support r)⟩,
                  rC.support.map Subtype.val = r.support.map Subtype.val ∧
                  rC.edges.map (Sym2.map Subtype.val) = r.edges.map (Sym2.map Subtype.val) := by
              intro a b r; induction r with
              | nil =>
                intro hr
                exact ⟨Walk.nil, rfl, rfl⟩
              | @cons a b d hab r' ih =>
                intro hr
                obtain ⟨rC', hsp', hed'⟩ := ih (fun y hy => hr y (List.mem_cons_of_mem _ hy))
                have hab' : (G.induced.induce (C : Set _)ᶜ).Adj
                    ⟨a.1, hr a (Walk.start_mem_support (Walk.cons hab r'))⟩
                    ⟨b.1, hr b (List.mem_cons_of_mem _ (Walk.start_mem_support r'))⟩ := hab
                refine ⟨Walk.cons hab' rC', ?_, ?_⟩
                · simp [hsp']
                · simp [hed']
            obtain ⟨cC, hspC, hedC⟩ := hlift c hc_not_C
            have hcC_cycle : cC.IsCycle := by
              refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
              · have hnd_e : (c.edges.map (Sym2.map Subtype.val)).Nodup := by
                  rw [List.nodup_map_iff (Sym2.map.injective Subtype.val_injective)]
                  exact hc.edges_nodup
                rw [← hedC] at hnd_e
                exact List.Nodup.of_map _ hnd_e
              · intro hnil; rw [hnil] at hedC
                have := hc.ne_nil
                cases c with
                | nil => exact this rfl
                | cons _ _ => simp at hedC
              · have hnd_s : (c.support.tail.map Subtype.val).Nodup := by
                  rw [List.nodup_map_iff Subtype.val_injective]
                  exact hc.support_nodup
                have htail : cC.support.tail.map Subtype.val = c.support.tail.map Subtype.val := by
                  rw [List.map_tail, hspC, ← List.map_tail]
                rw [← htail] at hnd_s
                exact List.Nodup.of_map _ hnd_s
            exact (isDisjointPaths_iff_finite.mp (isModulator_iff.mp hCmod)).1 cC hcC_cycle
        -- Now recurse on `u :: U` with `C'`!
        have hcard_lt : C'.card - (u :: U).length ≤ k := by
          have hU_lt : U.length < C'.card := by
            have hsub_fin : (U.attach.map fun x => (⟨x.1,
              (hUC' x.1 x.2).1⟩ : {x // x ∈ G.vertices})).toFinset ⊆
                C'.erase ⟨u, huV⟩ := fun x hx => by
              obtain ⟨⟨y, hy⟩, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
              refine Finset.mem_erase.mpr ⟨fun heq => ?_, (hUC' y hy).2⟩
              have hyeq : y = u := congrArg (Subtype.val : {x // x ∈ G.vertices} → ℕ) heq
              exact huU (hyeq ▸ hy)
            have hnd' : (U.attach.map fun x => (⟨x.1,
              (hUC' x.1 x.2).1⟩ : {x // x ∈ G.vertices})).Nodup :=
              List.Nodup.map (fun _ _ h => Subtype.ext
                (congrArg (Subtype.val : {x // x ∈ G.vertices} → ℕ) h))
                (List.nodup_attach.mpr hnd)
            have hle_er := Finset.card_le_card hsub_fin
            rw [List.toFinset_card_of_nodup hnd', List.length_map, List.length_attach,
              Finset.card_erase_of_mem (Finset.mem_insert_self _ _)] at hle_er
            have : 0 < C'.card := Finset.card_pos.mpr ⟨⟨u, huV⟩, Finset.mem_insert_self _ _⟩
            dsimp only [C'] at *; omega
          simp only [List.length_cons]; omega
        obtain ⟨code', hcode'_lt, hmod'⟩ := ih (u :: U) C' (List.nodup_cons.mpr ⟨huU, hnd⟩)
          (fun z hz => (List.mem_cons.mp hz).elim (fun h => h ▸ ⟨huV,
            Finset.mem_insert_self _ _⟩) (hUC' z))
          hC'_mod hcard_lt
        let code := 4 * code'
        have hcode_lt : code < 2 ^ (2 * (k + 1)) := by
          have hpow : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
            rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
          dsimp only [code]; omega
        have hshift : ∀ j, code.testBit (j + 2) = code'.testBit j := fun j => by
          have hdiv : code / 4 = code' := by dsimp only [code]; omega
          rw [← hdiv, show (4 : ℕ) = 2 ^ 2 by decide, Nat.testBit_div_two_pow,
            show j + 2 = 2 + j by omega]
        have hfold_shift : (List.range (k + 1)).foldl
            (fun U' i => match firstDPPick G U' (code.testBit (2 * i)) (code.testBit (2 * i +
              1)) with
              | none => U' | some x => x :: U') U =
            (List.range k).foldl
              (fun U' i => match firstDPPick G U' (code'.testBit (2 * i)) (code'.testBit (2 * i +
                1)) with
                | none => U' | some x => x :: U') (u :: U) := by
          rw [List.range_succ_eq_map, List.foldl_cons, hpick_all, List.foldl_map]
          congr 1; funext U' i
          rw [show 2 * (i + 1) = 2 * i + 2 by omega,
            show 2 * i + 2 + 1 = (2 * i + 1) + 2 by omega, hshift, hshift]
        exact ⟨code, hcode_lt, by dsimp only; rw [hfold_shift]; exact hmod'⟩

/-! ### 3. Polynomial-Time Computability and FPT Modulator Search -/

theorem computableInPolyTime_remBfsStep :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List ℕ) × List ℕ =>
        remBfsStep p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) (encList encNat)) (encList encNat) := by
  unfold remBfsStep
  refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
  refine ComputableInPolyTime.bool_or' ?_ ?_
  · exact ComputableInPolyTime.decide_mem (by fun_prop) (by fun_prop)
  · refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
    exact Graph.computableInPolyTime_adjBool_comp (by fun_prop) (by fun_prop) (by fun_prop)


end Papers.arxiv_2008_07898
