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

public import Papers.arxiv_2008_07898.ConstrainedSetCover
public import Papers.arxiv_2008_07898.DistanceToDisjointPathsMod
public import Papers.arxiv_2008_07898.DistanceToDisjointPathsSeg

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# Padded CSC Verification Kernel for Distance to Disjoint Paths (Section 3.4)

This module defines the computable candidate-segment enumerator (`dpCandSegs`) and padded CSC
verification kernel (`dpCheckTuple`) implementing Steps 1–6 of Subsection 3.4 of Kučera–Suchý
(`arXiv:2008.07898`, `main.tex:952–1005`), and proves exact soundness (`dpCheckTuple_sound`) and
completeness (`dpCheckTuple_complete`) against `MESP`, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2008_07898

open SimpleGraph Cslib.Complexity

/-! ### 1. Shortest-Path Reconstruction Inside `G[rem]` and Candidate Segments -/

/-- Distance from `s` to `v` inside `G[rem]`, capped at `rem.length` (returns `rem.length` iff
unreachable). -/
def remDistNat (G : Cslib.Complexity.Graph) (rem : List ℕ) (s v : ℕ) : ℕ :=
  ((List.range rem.length).filter fun r => decide (v ∉ (remBfsStep G rem)^[r] [s])).length

/-- One greedy predecessor step from `t` back toward `s` inside `G[rem]`. -/
def remPathStep (G : Cslib.Complexity.Graph) (rem : List ℕ) (s : ℕ) (acc : List ℕ) : List ℕ :=
  let cur := acc.headD 0
  if decide (cur = s) then acc
  else
    let d := remDistNat G rem s cur
    match rem.find? fun w => decide (w ≠
      cur) && G.adjBool w cur && decide (remDistNat G rem s w + 1 = d) with
    | some w => w :: acc
    | none => acc

/-- Greedy shortest path from `s` to `t` inside `G[rem]` (unique simple path when `G[rem]` is
acyclic and `t` is reachable from `s`). -/
def remPath (G : Cslib.Complexity.Graph) (rem : List ℕ) (s t : ℕ) : List ℕ :=
  (remPathStep G rem s)^[rem.length] [t]

/-- Boolean check that `seg` is a genuine internal candidate segment between `a` and `b` in `G`
avoiding `cHat` (i.e. inside `rem = V \ cHat`) of length `d_G(a, b) - 2` (`seg.length = d - 1`). -/
def isCandSegBool (G : Cslib.Complexity.Graph) (rem : List ℕ) (a b : ℕ) (seg : List ℕ) : Bool :=
  let d := distNat G a b
  decide (2 ≤ d) && decide (seg.length + 1 = d) &&
  (seg.all fun w => decide (w ∈ rem)) &&
  G.adjBool a (seg.headD 0) && G.adjBool (seg.getLastD 0) b &&
  ((seg.zip seg.tail).all fun pq => decide (pq.1 ≠ pq.2) && G.adjBool pq.1 pq.2)

/-- All candidate segments in `S(a, b)` for `a, b ∈ cHat` (`rem = V \ cHat`):
`[[]]` when `d_G(a, b) = 1`, else all valid `remPath`s between `(w₁, w₂) ∈ rem × rem`. -/
def dpCandSegs (G : Cslib.Complexity.Graph) (cHatL : List ℕ) (a b : ℕ) : List (List ℕ) :=
  let d := distNat G a b
  if decide (d ≤ 1) then
    if G.adjBool a b then [[]] else []
  else
    let rem := G.distinctVertices.filter fun v => decide (v ∉ cHatL)
    (rem.flatMap fun w1 =>
      (rem.filter fun w2 => G.adjBool a w1 && G.adjBool w2 b).map fun w2 =>
          remPath G rem w1 w2).filter
      fun seg => isCandSegBool G rem a b seg

/-! ### 2. Padded CSC Verification Kernel (`dpCheckTuple`) -/

/-- Effective eccentricity cap `min k n` computed in unary-friendly form. -/
def kEff (x : MESPInstance) : ℕ :=
  ((List.range x.graph.distinctVertices.length).filter fun i => decide (i < x.target)).length

/-- Decoded distance profile `δ(z) ∈ {0, ..., k_eff}` from bitmask `mask`, forcing `δ(s) = δ(t) =
0`. -/
def dpDeltaVal (cHatL : List ℕ) (mask kE s t z : ℕ) : ℕ :=
  if decide (z = s) || decide (z = t) then 0
  else
    let idx := (cHatL.zipIdx.find? fun p => decide (p.1 = z)).map Prod.snd |>.getD 0
    ((List.range kE).filter fun j => mask.testBit (idx * kE + j)).length

/-- Estimated distance `d_G^δ(v, cHatL)` computed as a `ℕ` (bounded by `n + k_eff`). -/
def dpEstDist (G : Cslib.Complexity.Graph) (cHatL : List ℕ) (mask kE s t v : ℕ) : ℕ :=
  let bound := G.distinctVertices.length + kE + 1
  cHatL.foldl (fun acc z => min acc (distNat G v z + dpDeltaVal cHatL mask kE s t z)) bound

/-- Filtered candidate segments for consecutive letter pair `(a, b)` (Steps 2(a)–(b)). -/
def dpFilteredSegs (G : Cslib.Complexity.Graph) (cHatL : List ℕ) (mask kE s t a b : ℕ) :
    List (List ℕ) :=
  let cands := dpCandSegs G cHatL a b
  let K := (cands.flatten).filter fun u => decide (dpEstDist G cHatL mask kE s t u = kE + 1)
  let surv := cands.filter fun seg =>
    K.all fun u => seg.any fun w => decide (distNat G u w ≤ kE)
  let nec := surv.filter fun seg =>
    decide (2 ≤ (seg.filter fun u => decide (dpEstDist G cHatL mask kE s t u = kE + 1)).length)
  match nec with
  | [] => surv
  | seg :: _ => if nec.all fun s' => decide (s' = seg) then [seg] else []

/-- Padded CSC verification kernel for `(x, C)` with guess `mask` and CSC table size `pad`. -/
def dpCheckTuple (q : MESPInstance × List ℕ) (mask pad : ℕ) : Bool :=
  let x := q.1; let G := x.graph; let C := q.2; let vs := G.distinctVertices
  if !connectedBool G then false
  else if decide (vs.length ≤ 1) then true
  else if decide (vs.length ≤ x.target) then true
  else
    let kE := kEff x
    vs.any fun s =>
      vs.any fun t =>
        let cHatL := C ++ (if decide (s ∈ C) then [] else [s]) ++
          (if decide (t ∈ C) || decide (t = s) then [] else [t])
        let L := cHatL.filter fun z => decide (dpDeltaVal cHatL mask kE s t z = 0)
        let π := (List.range vs.length).flatMap fun d => L.filter fun z => decide (distNat G s z =
          d)
        let pairs := π.zip π.tail
        let sumD := (pairs.map fun pq => distNat G pq.1 pq.2).foldl (· + ·) 0
        let piOk := decide (π.length = L.length) && decide (π.headD 0 = s) &&
          decide (π.getLastD 0 = t) && decide (sumD = distNat G s t) &&
          pairs.all fun pq => decide (1 ≤ distNat G pq.1 pq.2)
        if !piOk then false
        else
          let rawGroups := pairs.map fun pq => dpCandSegs G cHatL pq.1 pq.2
          let filtGroups := pairs.map fun pq => dpFilteredSegs G cHatL mask kE s t pq.1 pq.2
          let bigOk := vs.all fun v =>
            !decide (kE + 1 < dpEstDist G cHatL mask kE s t v) ||
            filtGroups.any fun grp => decide (grp.length = 1) && grp.any fun seg => decide (v ∈ seg)
          let U := vs.filter fun v =>
            decide (v ∉ cHatL) && decide (dpEstDist G cHatL mask kE s t v = kE + 1) &&
            !(rawGroups.any fun grp => grp.any fun seg => decide (v ∈ seg))
          let R_cHat := cHatL.filter fun z =>
            decide (z ∉ L) && L.all fun l => decide (dpDeltaVal cHatL mask kE s t z < distNat G z l)
          let R := R_cHat ++ U
          let cscGroups := filtGroups.map fun grp =>
            grp.map fun seg =>
              (R_cHat.filter fun z => seg.any fun w => decide (distNat G z w ≤
                dpDeltaVal cHatL mask kE s t z)) ++
              (U.filter fun v => seg.any fun w => decide (distNat G v w ≤ kE))
          bigOk && decide (U.length ≤ 2 * (π.length - 1)) && decide (R.length ≤ 2 * C.length + 2) &&
            cscBoolOfPad ⟨R, cscGroups⟩ pad

/-- Equation lemma for `remDistNat`. -/
theorem remDistNat_eq (G : Cslib.Complexity.Graph) (rem : List ℕ) (s v : ℕ) :
    remDistNat G rem s v =
      ((List.range rem.length).filter fun r => decide (v ∉ (remBfsStep G rem)^[r] [s])).length :=
  by rfl

/-- Equation lemma for `remPathStep`. -/
theorem remPathStep_eq (G : Cslib.Complexity.Graph) (rem : List ℕ) (s : ℕ) (acc : List ℕ) :
    remPathStep G rem s acc =
      let cur := acc.headD 0
      if decide (cur = s) then acc
      else
        let d := remDistNat G rem s cur
        match rem.find? fun w =>
            decide (w ≠ cur) && G.adjBool w cur && decide (remDistNat G rem s w + 1 = d) with
        | some w => w :: acc
        | none => acc := by rfl

/-- Equation lemma for `remPath`. -/
theorem remPath_eq (G : Cslib.Complexity.Graph) (rem : List ℕ) (s t : ℕ) :
    remPath G rem s t = (remPathStep G rem s)^[rem.length] [t] := by rfl

/-- Equation lemma for `isCandSegBool`. -/
theorem isCandSegBool_eq (G : Cslib.Complexity.Graph) (rem : List ℕ) (a b : ℕ) (seg : List ℕ) :
    isCandSegBool G rem a b seg =
      let d := distNat G a b
      decide (2 ≤ d) && decide (seg.length + 1 = d) &&
      (seg.all fun w => decide (w ∈ rem)) &&
      G.adjBool a (seg.headD 0) && G.adjBool (seg.getLastD 0) b &&
      ((seg.zip seg.tail).all fun pq => decide (pq.1 ≠ pq.2) && G.adjBool pq.1 pq.2) := by rfl

/-- Equation lemma for `dpCandSegs`. -/
theorem dpCandSegs_eq (G : Cslib.Complexity.Graph) (cHatL : List ℕ) (a b : ℕ) :
    dpCandSegs G cHatL a b =
      let d := distNat G a b
      if decide (d ≤ 1) then
        if G.adjBool a b then [[]] else []
      else
        let rem := G.distinctVertices.filter fun v => decide (v ∉ cHatL)
        (rem.flatMap fun w1 =>
          (rem.filter fun w2 => G.adjBool a w1 && G.adjBool w2 b).map fun w2 =>
            remPath G rem w1 w2).filter fun seg => isCandSegBool G rem a b seg := by rfl

/-- Equation lemma for `kEff`. -/
theorem kEff_eq (x : MESPInstance) :
    kEff x =
      ((List.range x.graph.distinctVertices.length).filter fun i => decide (i < x.target)).length :=
  by rfl

/-- Equation lemma for `dpDeltaVal`. -/
theorem dpDeltaVal_eq (cHatL : List ℕ) (mask kE s t z : ℕ) :
    dpDeltaVal cHatL mask kE s t z =
      if decide (z = s) || decide (z = t) then 0
      else
        let idx := (cHatL.zipIdx.find? fun p => decide (p.1 = z)).map Prod.snd |>.getD 0
        ((List.range kE).filter fun j => mask.testBit (idx * kE + j)).length := by rfl

/-- Equation lemma for `dpEstDist`. -/
theorem dpEstDist_eq (G : Cslib.Complexity.Graph) (cHatL : List ℕ) (mask kE s t v : ℕ) :
    dpEstDist G cHatL mask kE s t v =
      let bound := G.distinctVertices.length + kE + 1
      cHatL.foldl (fun acc z => min acc (distNat G v z + dpDeltaVal cHatL mask kE s t z)) bound :=
  by rfl

/-- Equation lemma for `dpFilteredSegs`. -/
theorem dpFilteredSegs_eq (G : Cslib.Complexity.Graph) (cHatL : List ℕ) (mask kE s t a b : ℕ) :
    dpFilteredSegs G cHatL mask kE s t a b =
      let cands := dpCandSegs G cHatL a b
      let K := (cands.flatten).filter fun u => decide (dpEstDist G cHatL mask kE s t u = kE + 1)
      let surv := cands.filter fun seg =>
        K.all fun u => seg.any fun w => decide (distNat G u w ≤ kE)
      let nec := surv.filter fun seg =>
        decide (2 ≤ (seg.filter fun u => decide (dpEstDist G cHatL mask kE s t u = kE + 1)).length)
      match nec with
      | [] => surv
      | seg :: _ => if nec.all fun s' => decide (s' = seg) then [seg] else [] := by rfl

/-- Equation lemma for `dpCheckTuple`. -/
theorem dpCheckTuple_eq (q : MESPInstance × List ℕ) (mask pad : ℕ) :
    dpCheckTuple q mask pad =
      let x := q.1; let G := x.graph; let C := q.2; let vs := G.distinctVertices
      if !connectedBool G then false
      else if decide (vs.length ≤ 1) then true
      else if decide (vs.length ≤ x.target) then true
      else
        let kE := kEff x
        vs.any fun s =>
          vs.any fun t =>
            let cHatL := C ++ (if decide (s ∈ C) then [] else [s]) ++
              (if decide (t ∈ C) || decide (t = s) then [] else [t])
            let L := cHatL.filter fun z => decide (dpDeltaVal cHatL mask kE s t z = 0)
            let π := (List.range vs.length).flatMap fun d =>
              L.filter fun z => decide (distNat G s z = d)
            let pairs := π.zip π.tail
            let sumD := (pairs.map fun pq => distNat G pq.1 pq.2).foldl (· + ·) 0
            let piOk := decide (π.length = L.length) && decide (π.headD 0 = s) &&
              decide (π.getLastD 0 = t) && decide (sumD = distNat G s t) &&
              pairs.all fun pq => decide (1 ≤ distNat G pq.1 pq.2)
            if !piOk then false
            else
              let rawGroups := pairs.map fun pq => dpCandSegs G cHatL pq.1 pq.2
              let filtGroups := pairs.map fun pq => dpFilteredSegs G cHatL mask kE s t pq.1 pq.2
              let bigOk := vs.all fun v =>
                !decide (kE + 1 < dpEstDist G cHatL mask kE s t v) ||
                filtGroups.any fun grp =>
                  decide (grp.length = 1) && grp.any fun seg => decide (v ∈ seg)
              let U := vs.filter fun v =>
                decide (v ∉ cHatL) && decide (dpEstDist G cHatL mask kE s t v = kE + 1) &&
                !(rawGroups.any fun grp => grp.any fun seg => decide (v ∈ seg))
              let R_cHat := cHatL.filter fun z =>
                decide (z ∉ L) && L.all fun l =>
                  decide (dpDeltaVal cHatL mask kE s t z < distNat G z l)
              let R := R_cHat ++ U
              let cscGroups := filtGroups.map fun grp =>
                grp.map fun seg =>
                  (R_cHat.filter fun z => seg.any fun w =>
                    decide (distNat G z w ≤ dpDeltaVal cHatL mask kE s t z)) ++
                  (U.filter fun v => seg.any fun w => decide (distNat G v w ≤ kE))
              bigOk && decide (U.length ≤ 2 * (π.length - 1)) &&
                decide (R.length ≤ 2 * C.length + 2) &&
                cscBoolOfPad ⟨R, cscGroups⟩ pad := by rfl

/-! ### 3. Exact Proofs of Candidate-Segment Enumeration -/

private lemma kEff_eq_min (x : MESPInstance) :
    kEff x = min x.target x.graph.distinctVertices.length := by
  unfold kEff
  have h : ∀ n k, ((List.range n).filter fun i => decide (i < k)).length = min k n := by
    intro n k
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih]
      simp only [List.filter_cons, List.filter_nil]
      split_ifs with hlt
      · simp only [List.length_singleton]; have := decide_eq_true_eq.mp hlt; omega
      · simp only [List.length_nil]
        have : ¬(n < k) := fun h => hlt (decide_eq_true h); omega
  exact h _ _

private lemma remDistNat_spec (G : Cslib.Complexity.Graph) (rem : List ℕ) (hnd : rem.Nodup)
    (hV : ∀ v ∈ rem, v ∈ G.vertices) {s v : ℕ} (hs : s ∈ rem) (hv : v ∈ rem) :
    let H := G.induced.induce {x : {w // w ∈ G.vertices} | x.1 ∈ rem}
    (H.Reachable ⟨⟨s, hV s hs⟩, hs⟩ ⟨⟨v, hV v hv⟩, hv⟩ →
      remDistNat G rem s v = H.dist ⟨⟨s, hV s hs⟩, hs⟩ ⟨⟨v, hV v hv⟩, hv⟩) ∧
    (¬H.Reachable ⟨⟨s, hV s hs⟩, hs⟩ ⟨⟨v, hV v hv⟩, hv⟩ → remDistNat G rem s v = rem.length) := by
  classical
  set H := G.induced.induce {x : {w // w ∈ G.vertices} | x.1 ∈ rem}
  have hlayer : ∀ r, v ∈ (remBfsStep G rem)^[r] [s] ↔
      ∃ p : H.Walk ⟨⟨s, hV s hs⟩, hs⟩ ⟨⟨v, hV v hv⟩, hv⟩, p.length ≤ r := by
    -- Exact BFS layer characterization in `H`:
    have hgen : ∀ r x (hx : x ∈ rem),
        x ∈ (remBfsStep G rem)^[r] [s] ↔
          ∃ p : H.Walk ⟨⟨s, hV s hs⟩, hs⟩ ⟨⟨x, hV x hx⟩, hx⟩, p.length ≤ r := by
      intro r; induction r with
      | zero =>
        intro x hx; simp only [Function.iterate_zero, id_eq, List.mem_singleton]
        constructor
        · rintro rfl; exact ⟨Walk.nil, le_rfl⟩
        · rintro ⟨p, hp⟩
          cases p with
          | nil => rfl
          | cons _ _ => simp at hp
      | succ r ih =>
        intro x hx
        rw [Function.iterate_succ_apply', remBfsStep_eq, List.mem_filter]
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
        constructor
        · rintro ⟨_, hm | ⟨w, hw, hwx⟩⟩
          · obtain ⟨p, hp⟩ := (ih x hx).mp hm
            exact ⟨p, hp.trans (Nat.le_succ r)⟩
          · have hw_rem : w ∈ rem := by
              cases r with
              | zero =>
                simp only [Function.iterate_zero, id_eq, List.mem_singleton] at hw
                exact hw ▸ hs
              | succ r' =>
                rw [Function.iterate_succ_apply', remBfsStep_eq] at hw
                exact (List.mem_filter.mp hw).1
            obtain ⟨p, hp⟩ := (ih w hw_rem).mp hw
            have hadj : H.Adj ⟨⟨w, hV w hw_rem⟩, hw_rem⟩ ⟨⟨x, hV x hx⟩, hx⟩ :=
              (Graph.adjBool_eq_true_iff G _ _).mp hwx
            exact ⟨p.concat hadj, by rw [Walk.length_concat]; omega⟩
        · rintro ⟨p, hp⟩
          refine ⟨hx, ?_⟩
          cases hr : p.reverse with
          | nil => left; exact (ih s hs).mpr ⟨Walk.nil, Nat.zero_le r⟩
          | @cons _ w _ hxw q_rev =>
            have hqlen : q_rev.reverse.length ≤ r := by
              rw [Walk.length_reverse]
              have := Walk.length_reverse p; rw [hr] at this; simp only [Walk.length_cons] at this
              omega
            right
            refine ⟨w.1.1, (ih w.1.1 w.2).mpr ⟨q_rev.reverse, hqlen⟩,
              (Graph.adjBool_eq_true_iff G _ _).mpr hxw.symm⟩
    exact fun r => hgen r v hv
  have hcount : ∀ (n m : ℕ) (P : ℕ → Prop) [DecidablePred P],
      m ≤ n → (∀ r < n, P r ↔ r < m) →
      ((List.range n).filter fun r => decide (P r)).length = m := by
    intro n m P _ hmn hP
    have hfilt : (List.range n).filter (fun r => decide (P r)) = List.range m := by
      induction n generalizing m with
      | zero =>
        have hm0 : m = 0 := by omega
        subst hm0; rfl
      | succ n ih =>
        rw [List.range_succ, List.filter_append]
        by_cases hlt : n < m
        · have hm1 : m = n + 1 := by omega
          subst hm1
          rw [List.range_succ, show (List.range n).filter (fun r => decide (P r)) =
            List.range n from
            ih n le_rfl (fun r hr => by rw [hP r (by omega)]; constructor <;> intro <;> omega)]
          simp [(hP n (by omega)).mpr (by omega)]
        · have hmn' : m ≤ n := by omega
          rw [ih m hmn' (fun r hr => hP r (by omega))]
          simp [show ¬P n from fun h => hlt ((hP n (by omega)).mp h)]
    rw [hfilt, List.length_range]
  constructor
  · intro hreach
    have hd_lt : H.dist ⟨⟨s, hV s hs⟩, hs⟩ ⟨⟨v, hV v hv⟩, hv⟩ < rem.length := by
      obtain ⟨p, hp⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist hreach
      have hnd_p := (isShortestPath_iff.mpr hp).isPath.support_nodup
      have hsub : (p.support.map fun z => z.1.1).toFinset ⊆ rem.toFinset := fun z hz => by
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
        exact List.mem_toFinset.mpr y.2
      have hc := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup (hnd_p.map (fun _ _ h => Subtype.ext (Subtype.ext h))),
        List.toFinset_card_of_nodup hnd, List.length_map, Walk.length_support, hp] at hc
      omega
    refine hcount rem.length _ _ (le_of_lt hd_lt) fun r _ => ?_
    rw [hlayer r]
    constructor
    · intro hno; by_contra hge; push Not at hge
      obtain ⟨p, hp⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist hreach
      exact hno ⟨p, hp.trans_le hge⟩
    · rintro hlt ⟨p, hp⟩
      have := H.dist_le p; omega
  · intro hno
    unfold remDistNat
    have hall : ∀ r ∈ List.range rem.length, decide (v ∉ (remBfsStep G rem)^[r] [s]) = true :=
      fun r _ => by
      rw [decide_eq_true_eq, hlayer r]
      rintro ⟨p, _⟩; exact hno ⟨p⟩
    rw [List.filter_eq_self.mpr hall, List.length_range]

private lemma remPath_spec (G : Cslib.Complexity.Graph) (rem : List ℕ) (hnd : rem.Nodup)
    (hV : ∀ v ∈ rem, v ∈ G.vertices) {s t : ℕ} (hs : s ∈ rem) (ht : t ∈ rem) :
    let H := G.induced.induce {x : {w // w ∈ G.vertices} | x.1 ∈ rem}
    H.Reachable ⟨⟨s, hV s hs⟩, hs⟩ ⟨⟨t, hV t ht⟩, ht⟩ →
    ∃ p : H.Walk ⟨⟨s, hV s hs⟩, hs⟩ ⟨⟨t, hV t ht⟩, ht⟩,
      IsShortestPath H p ∧ remPath G rem s t = p.support.map (fun z => z.1.1) := by
  classical
  dsimp only
  intro hreach
  set H := G.induced.induce {x : {w // w ∈ G.vertices} | x.1 ∈ rem}
  have hstep : ∀ (m : ℕ) (x : ℕ) (hx : x ∈ rem) (p : H.Walk ⟨⟨x, hV x hx⟩, hx⟩ ⟨⟨t, hV t ht⟩, ht⟩),
      H.Reachable ⟨⟨s, hV s hs⟩, hs⟩ ⟨⟨x, hV x hx⟩, hx⟩ →
      H.dist ⟨⟨s, hV s hs⟩, hs⟩ ⟨⟨x, hV x hx⟩, hx⟩ ≤ m →
      ∃ q : H.Walk ⟨⟨s, hV s hs⟩, hs⟩ ⟨⟨x, hV x hx⟩, hx⟩,
        IsShortestPath H q ∧
        (remPathStep G rem s)^[m] (p.support.map fun z => z.1.1) =
          (q.append p).support.map (fun z => z.1.1) := by
    intro m; induction m with
    | zero =>
      intro x hx p hrx hd0
      have hxs : x = s := by
        have := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp (Nat.le_zero.mp
          hd0)).resolve_right
          (not_not.mpr hrx)
        exact congrArg (fun z => z.1.1) this.symm
      subst hxs
      refine ⟨Walk.nil, isShortestPath_iff.mpr (by simp), by simp⟩
    | succ m ih =>
      intro x hx p hrx hdm
      by_cases hxs : x = s
      · subst hxs
        have hfix : ∀ r, (remPathStep G rem x)^[r] (p.support.map fun z => z.1.1) =
            p.support.map (fun z => z.1.1) := by
          intro r; induction r with
          | zero => rfl
          | succ r ihr =>
            rw [Function.iterate_succ_apply', ihr]
            unfold remPathStep
            have hh : (p.support.map fun z => z.1.1).headD 0 = x := by
              rw [walk_support_eq_cons p]; rfl
            rw [hh]; dsimp only; simp only [decide_true, ↓reduceIte]
        exact ⟨Walk.nil, isShortestPath_iff.mpr (by simp), by rw [hfix]; simp⟩
      · have hd_pos : 1 ≤ H.dist ⟨⟨s, hV s hs⟩, hs⟩ ⟨⟨x, hV x hx⟩, hx⟩ :=
          dist_pos_of_reachable_ne hrx (fun h => hxs (congrArg (fun z => z.1.1) h.symm))
        obtain ⟨q₀, hq₀⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist hrx
        cases hqr : q₀.reverse with
        | nil =>
          have := walk_eq_of_length_zero (p := q₀.reverse) (by rw [hqr]; rfl)
          exact (hxs (congrArg (fun z => z.1.1) this)).elim
        | @cons _ y _ hxy q_rest =>
          have hdy : H.dist ⟨⟨s, hV s hs⟩, hs⟩ y + 1 =
            H.dist ⟨⟨s, hV s hs⟩, hs⟩ ⟨⟨x, hV x hx⟩, hx⟩ := by
            have h1 := Walk.length_reverse q₀; rw [hqr] at h1; simp at h1
            have hle1 : H.dist ⟨⟨s, hV s hs⟩, hs⟩ y ≤ q_rest.length := by
              have := H.dist_le q_rest.reverse; rwa [Walk.length_reverse] at this
            have htri :=
              SimpleGraph.Reachable.dist_triangle_left q_rest.reverse.reachable ⟨⟨x, hV x hx⟩, hx⟩
            have h2 : H.dist y ⟨⟨x, hV x hx⟩, hx⟩ ≤ 1 := by
              simpa using H.dist_le (Walk.cons hxy.symm Walk.nil)
            omega
          -- Therefore `rem.find?` in `remPathStep` MUST return `some w` with `H.Adj w x` and `dist
          -- s w + 1 = dist s x`!
          have hex : ∃ w ∈ rem, (decide (w ≠ x) && G.adjBool w x &&
              decide (remDistNat G rem s w + 1 = remDistNat G rem s x)) = true := by
            refine ⟨y.1.1, y.2, ?_⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨fun h => hxy.ne (Subtype.ext (Subtype.ext h.symm)),
              (Graph.adjBool_eq_true_iff G _ _).mpr hxy.symm⟩, ?_⟩
            rw [(remDistNat_spec G rem hnd hV hs y.2).1 q_rest.reverse.reachable,
              (remDistNat_spec G rem hnd hV hs hx).1 hrx]
            exact hdy
          have hfind_some : (rem.find? fun w => decide (w ≠ x) && G.adjBool w x &&
              decide (remDistNat G rem s w + 1 = remDistNat G rem s x)).isSome :=
            List.find?_isSome.mpr ⟨_, hex.choose_spec.1, hex.choose_spec.2⟩
          cases hfd : rem.find? (fun w => decide (w ≠ x) && G.adjBool w x &&
              decide (remDistNat G rem s w + 1 = remDistNat G rem s x)) with
          | none => rw [hfd] at hfind_some; simp at hfind_some
          | some w =>
            have hw_rem : w ∈ rem := List.mem_of_find?_eq_some hfd
            have hw_spec := List.find?_some hfd
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hw_spec
            have hwx : H.Adj ⟨⟨w, hV w hw_rem⟩, hw_rem⟩ ⟨⟨x, hV x hx⟩, hx⟩ :=
              (Graph.adjBool_eq_true_iff G _ _).mp hw_spec.1.2
            have hrw : H.Reachable ⟨⟨s, hV s hs⟩, hs⟩ ⟨⟨w, hV w hw_rem⟩, hw_rem⟩ := by
              by_contra hno
              have hd_w := (remDistNat_spec G rem hnd hV hs hw_rem).2 hno
              have hd_x : remDistNat G rem s x = H.dist ⟨⟨s, hV s hs⟩, hs⟩ ⟨⟨x, hV x hx⟩, hx⟩ :=
                (remDistNat_spec G rem hnd hV hs hx).1 hrx
              rw [hd_w, hd_x] at hw_spec
              have hd_lt : H.dist ⟨⟨s, hV s hs⟩, hs⟩ ⟨⟨x, hV x hx⟩, hx⟩ < rem.length := by
                have hnd_q := (isShortestPath_iff.mpr hq₀).isPath.support_nodup
                have hsub : (q₀.support.map fun z => z.1.1).toFinset ⊆ rem.toFinset :=
                  fun z hz => by
                  obtain ⟨z', _, rfl⟩ :=
                    List.mem_map.mp (List.mem_toFinset.mp hz); exact List.mem_toFinset.mpr z'.2
                have hc := Finset.card_le_card hsub
                rw [List.toFinset_card_of_nodup (hnd_q.map (fun _ _ h =>
                    Subtype.ext (Subtype.ext h))),
                  List.toFinset_card_of_nodup hnd, List.length_map, Walk.length_support, hq₀] at hc
                omega
              have hcontra := hw_spec.2
              omega
            have hdw : H.dist ⟨⟨s, hV s hs⟩, hs⟩ ⟨⟨w, hV w hw_rem⟩, hw_rem⟩ + 1 =
                H.dist ⟨⟨s, hV s hs⟩, hs⟩ ⟨⟨x, hV x hx⟩, hx⟩ := by
              rw [(remDistNat_spec G rem hnd hV hs hw_rem).1 hrw,
                (remDistNat_spec G rem hnd hV hs hx).1 hrx] at hw_spec
              exact hw_spec.2
            have hstep_eq : remPathStep G rem s (p.support.map fun z => z.1.1) =
                ((Walk.cons hwx p).support.map fun z => z.1.1) := by
              unfold remPathStep
              have hh : (p.support.map fun z => z.1.1).headD 0 = x := by
                rw [walk_support_eq_cons p]; rfl
              rw [hh]; dsimp only
              rw [decide_eq_false hxs]
              simp only [Bool.false_eq_true, ↓reduceIte, hfd, Walk.support_cons, List.map_cons]
            rw [Function.iterate_succ_apply, hstep_eq]
            obtain ⟨q', hq'sp, hq'eq⟩ := ih w hw_rem (Walk.cons hwx p) hrw (by omega)
            refine ⟨q'.concat hwx, ?_, ?_⟩
            · rw [isShortestPath_iff, Walk.length_concat, isShortestPath_iff.mp hq'sp, hdw]
            · rw [hq'eq]; congr 1
              rw [Walk.support_append, Walk.support_append, Walk.support_concat,
                Walk.support_cons, List.tail_cons, List.append_assoc, walk_support_eq_cons p]; rfl
  have hd_le : H.dist ⟨⟨s, hV s hs⟩, hs⟩ ⟨⟨t, hV t ht⟩, ht⟩ ≤ rem.length := by
    obtain ⟨p, hp⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist hreach
    have hnd_p := (isShortestPath_iff.mpr hp).isPath.support_nodup
    have hsub : (p.support.map fun z => z.1.1).toFinset ⊆ rem.toFinset := fun z hz => by
      obtain ⟨z', _, rfl⟩ :=
        List.mem_map.mp (List.mem_toFinset.mp hz); exact List.mem_toFinset.mpr z'.2
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup (hnd_p.map (fun _ _ h => Subtype.ext (Subtype.ext h))),
      List.toFinset_card_of_nodup hnd, List.length_map, Walk.length_support, hp] at hc
    omega
  obtain ⟨q, hqsp, hqeq⟩ := hstep rem.length t ht Walk.nil hreach hd_le
  exact ⟨q, hqsp, by simpa [remPath] using hqeq⟩

private lemma list_getLastD_eq_getLast {α : Type*} {l : List α} (h : l ≠ []) (d : α) :
    l.getLastD d = l.getLast h := by
  induction l with
  | nil => exact (h rfl).elim
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => exact ih (List.cons_ne_nil y ys)

/-- Soundness of `isCandSegBool`: every accepted `seg` yields a genuine shortest `a`-`b` walk
whose internal vertices lie in `rem`. -/
private lemma walk_of_isCandSegBool {G : Cslib.Complexity.Graph} (hConn : G.induced.Connected)
    {rem : List ℕ} (hrem_V : ∀ v ∈ rem, v ∈ G.vertices) {a b : ℕ} (ha : a ∈ G.vertices)
    (hb : b ∈ G.vertices) {seg : List ℕ} (h : isCandSegBool G rem a b seg = true) :
    ∃ q : G.induced.Walk ⟨a, ha⟩ ⟨b, hb⟩,
      IsShortestPath G.induced q ∧
      q.support.map Subtype.val = a :: seg ++ [b] ∧
      (∀ w ∈ q.support, w.1 ≠ a → w.1 ≠ b → w.1 ∈ rem) ∧
      (∀ w, w ∈ seg ↔
        ∃ hw : w ∈ G.vertices, (⟨w, hw⟩ : {v // v ∈ G.vertices}) ∈ q.support ∧ w ≠ a ∧ w ≠ b) := by
  unfold isCandSegBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hd2, hlen⟩, hall_rem⟩, hadj_a⟩, hadj_b⟩, hchain⟩ := h
  -- Construct walk along `seg` from `seg.headD 0` to `seg.getLastD 0`:
  have hseg_ne : seg ≠ [] := by intro he; simp [he] at hlen; omega
  have hwalk_seg : ∀ (l : List ℕ) (hl : l ≠ []) (hl_rem : ∀ w ∈ l, w ∈ rem)
      (hl_adj : ∀ pq ∈ l.zip l.tail, pq.1 ≠ pq.2 ∧ G.adjBool pq.1 pq.2 = true),
      ∃ r : G.induced.Walk ⟨l.head hl, hrem_V _ (hl_rem _ (List.head_mem hl))⟩
        ⟨l.getLast hl, hrem_V _ (hl_rem _ (List.getLast_mem hl))⟩,
        r.length + 1 = l.length ∧ r.support.map Subtype.val = l := by
    intro l; induction l with
    | nil => intro h0; exact (h0 rfl).elim
    | cons x xs ih =>
      intro _ hl_rem hl_adj
      cases xs with
      | nil => exact ⟨Walk.nil, rfl, rfl⟩
      | cons y ys =>
        have hne' : y :: ys ≠ [] := List.cons_ne_nil y ys
        obtain ⟨r', hr'len, hr'supp⟩ := ih hne' (fun w hw => hl_rem w (List.mem_cons_of_mem _ hw))
          (fun pq hpq => hl_adj pq (by
            simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]
            exact Or.inr hpq))
        have hxy_adj : G.induced.Adj ⟨x, hrem_V _ (hl_rem x List.mem_cons_self)⟩
            ⟨y, hrem_V _ (hl_rem y (List.mem_cons_of_mem _ List.mem_cons_self))⟩ :=
          (Graph.adjBool_eq_true_iff G _ _).mp (hl_adj (x, y) (by simp)).2
        refine ⟨Walk.cons hxy_adj r',
          by change r'.length + 1 + 1 = (y :: ys).length + 1; omega,
          by change x :: r'.support.map Subtype.val = x :: y :: ys; rw [hr'supp]⟩
  obtain ⟨r, hrlen, hrsupp⟩ := hwalk_seg seg hseg_ne hall_rem hchain
  have hhead : seg.headD 0 = seg.head hseg_ne := by
    cases seg with | nil => exact (hseg_ne rfl).elim | cons _ _ => rfl
  have hlast : seg.getLastD 0 = seg.getLast hseg_ne := list_getLastD_eq_getLast hseg_ne 0
  rw [hhead] at hadj_a; rw [hlast] at hadj_b
  have ha1 : G.induced.Adj ⟨a, ha⟩ ⟨seg.head hseg_ne,
    hrem_V _ (hall_rem _ (List.head_mem hseg_ne))⟩ :=
    (Graph.adjBool_eq_true_iff G _ _).mp hadj_a
  have hb1 : G.induced.Adj ⟨seg.getLast hseg_ne,
    hrem_V _ (hall_rem _ (List.getLast_mem hseg_ne))⟩ ⟨b, hb⟩ :=
    (Graph.adjBool_eq_true_iff G _ _).mp hadj_b
  let q : G.induced.Walk ⟨a, ha⟩ ⟨b, hb⟩ := Walk.cons ha1 (r.concat hb1)
  have hqlen : q.length = distNat G a b := by
    simp only [q, Walk.length_cons, Walk.length_concat]; omega
  have hqsp : IsShortestPath G.induced q := by
    rw [isShortestPath_iff, hqlen, distNat_eq_dist ha hb (hConn _ _)]
  have hqsupp : q.support.map Subtype.val = a :: seg ++ [b] := by
    simp [q, Walk.support_concat, hrsupp]
  refine ⟨q, hqsp, hqsupp, fun w hw hwa hwb => ?_, fun w => ?_⟩
  · have hwm : w.1 ∈ a :: seg ++ [b] := hqsupp ▸ List.mem_map_of_mem (f := Subtype.val) hw
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hwm
    exact hall_rem w.1 ((hwm.resolve_left hwa).resolve_right hwb)
  · constructor
    · intro hw
      refine ⟨hrem_V w (hall_rem w hw), ?_, ?_, ?_⟩
      · have : w ∈ q.support.map Subtype.val := by rw [hqsupp]; simp [hw]
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp this
        exact hz
      · intro hwa; subst hwa
        have hnd := hqsp.isPath.support_nodup
        have hnd_m : (q.support.map Subtype.val).Nodup := hnd.map Subtype.val_injective
        rw [hqsupp, List.cons_append, List.nodup_cons] at hnd_m
        exact hnd_m.1 (List.mem_append_left _ hw)
      · intro hwb; subst hwb
        have hnd := hqsp.isPath.support_nodup
        have hnd_m : (q.support.map Subtype.val).Nodup := hnd.map Subtype.val_injective
        rw [hqsupp, List.cons_append, List.nodup_cons] at hnd_m
        exact (List.nodup_append.mp hnd_m.2).2.2 w hw w (List.mem_singleton_self w) rfl
    · rintro ⟨hwV, hwq, hwa, hwb⟩
      have hwm : w ∈ a :: seg ++ [b] := hqsupp ▸ List.mem_map_of_mem (f := Subtype.val) hwq
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at hwm
      exact (hwm.resolve_left hwa).resolve_right hwb

/-- Completeness of `dpCandSegs`: when `G[rem]` is acyclic (e.g. `C ⊆ cHatL`), every true shortest
`a`-`b` walk avoiding `cHatL` internally appears in `dpCandSegs G cHatL a b`. -/
private lemma mem_dpCandSegs_of_walk {G : Cslib.Complexity.Graph} (hConn : G.induced.Connected)
    {cHatL : List ℕ} (hAcyc : (G.induced.induce {x : {v // v ∈ G.vertices} | x.1 ∈
      (G.distinctVertices.filter fun v => decide (v ∉ cHatL))}).IsAcyclic)
    {a b : ℕ} (ha : a ∈ G.vertices) (hb : b ∈ G.vertices) (hab : a ≠ b)
    {q : G.induced.Walk ⟨a, ha⟩ ⟨b, hb⟩} (hq_sp : IsShortestPath G.induced q)
    (hq_int : ∀ w ∈ q.support, w.1 ≠ a → w.1 ≠ b → w.1 ∉ cHatL) :
    ∃ seg ∈ dpCandSegs G cHatL a b,
      q.support.map Subtype.val = a :: seg ++ [b] ∧
      ∀ w, w ∈ seg ↔
        ∃ hw : w ∈ G.vertices, (⟨w, hw⟩ : {v // v ∈ G.vertices}) ∈ q.support ∧ w ≠ a ∧ w ≠ b := by
  classical
  unfold dpCandSegs
  have hd_eq : distNat G a b = G.induced.dist ⟨a, ha⟩ ⟨b, hb⟩ :=
    distNat_eq_dist ha hb (hConn _ _)
  have hqlen : q.length = distNat G a b := (isShortestPath_iff.mp hq_sp).trans hd_eq.symm
  by_cases hd1 : distNat G a b ≤ 1
  · simp only [decide_eq_true hd1, ↓reduceIte]
    have hpos : 1 ≤ q.length := by
      rw [isShortestPath_iff.mp hq_sp]
      exact dist_pos_of_reachable_ne (hConn _ _) (fun h => hab (congrArg Subtype.val h))
    have h1 : q.length = 1 := by omega
    cases q with
    | nil => simp at h1
    | @cons _ y _ hay q' =>
      cases q' with
      | cons _ _ => simp at h1
      | nil =>
        have habj : G.adjBool a b = true := (Graph.adjBool_eq_true_iff G _ _).mpr hay
        refine ⟨[], by simp [habj], by simp, fun w => ?_⟩
        simp only [List.not_mem_nil, false_iff, not_exists, not_and, Walk.support_cons,
          Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro _ (h | h) hwa hwb
        · exact hwa (congrArg Subtype.val h)
        · exact hwb (congrArg Subtype.val h)
  · push Not at hd1
    have hd2 : 2 ≤ distNat G a b := by omega
    simp only [show ¬(distNat G a b ≤ 1) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
    set rem := G.distinctVertices.filter fun v => decide (v ∉ cHatL)
    have hrem_nd : rem.Nodup := G.nodup_distinctVertices.filter _
    have hrem_V : ∀ v ∈ rem, v ∈ G.vertices := fun v hv =>
      Graph.mem_distinctVertices.mp (List.mem_filter.mp hv).1
    -- Extract internal subpath `q_int : w₁ → w₂` inside `H = G[rem]`!
    cases hq0 : q with
    | nil => simp [hq0] at hqlen; omega
    | @cons _ w1 _ haw1 q1 =>
      cases hq1r : q1.reverse with
      | nil =>
        have := Walk.length_reverse q1; rw [hq1r] at this
        simp only [Walk.length_nil] at this; rw [hq0, Walk.length_cons] at hqlen; omega
      | @cons _ w2 _ hbw2 q_int_rev =>
        let q_int : G.induced.Walk w1 w2 := q_int_rev.reverse
        have hq1_eq : q1 = q_int.append (Walk.cons hbw2.symm Walk.nil) := by
          have := congrArg Walk.reverse hq1r; simpa [q_int, Walk.reverse_cons] using this
        have hqi_path : q_int.IsPath :=
          Walk.IsPath.of_append_left (hq1_eq ▸ Walk.IsPath.of_cons (hq0 ▸ hq_sp.isPath))
        have hqi_supp : ∀ z : {v // v ∈ G.vertices}, z ∈ q_int.support ↔
          z ∈ q.support ∧ z.1 ≠ a ∧ z.1 ≠ b := fun z => by
          have hnd := hq_sp.isPath.support_nodup
          rw [hq0, hq1_eq, Walk.support_cons, Walk.support_append] at hnd ⊢
          simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons,
            List.mem_append, List.not_mem_nil, or_false]
          refine ⟨fun hz => ⟨Or.inr (Or.inl hz),
              fun h => (List.nodup_cons.mp hnd).1
                ((Subtype.ext h : z = ⟨a, ha⟩) ▸ List.mem_append_left _ hz),
              fun h => (List.nodup_append.mp (List.nodup_cons.mp hnd).2).2.2 ⟨b, hb⟩
                ((Subtype.ext h : z = ⟨b, hb⟩) ▸ hz)
                ⟨b, hb⟩ (by simp [Walk.support_cons, Walk.support_nil]) rfl⟩,
            fun ⟨h1, h2, h3⟩ => h1.elim (fun h => (h2 (congrArg Subtype.val h)).elim)
              (fun h => h.elim id (fun h' => (h3 (congrArg Subtype.val h')).elim))⟩
        have hqi_rem : ∀ z ∈ q_int.support, z.1 ∈ rem := fun z hz => by
          have h := (hqi_supp z).mp hz
          exact List.mem_filter.mpr ⟨Graph.mem_distinctVertices.mpr z.2,
            decide_eq_true (hq_int z h.1 h.2.1 h.2.2)⟩
        have hw1_rem : w1.1 ∈ rem := hqi_rem w1 (Walk.start_mem_support _)
        have hw2_rem : w2.1 ∈ rem := hqi_rem w2 (Walk.end_mem_support _)
        set H := G.induced.induce {x : {v // v ∈ G.vertices} | x.1 ∈ rem}
        let qH : H.Walk ⟨w1, hw1_rem⟩ ⟨w2, hw2_rem⟩ := q_int.induce _ hqi_rem
        have hqH_supp : qH.support.map Subtype.val = q_int.support := by
          have hmap : ∀ (l : List {z // z ∈ G.vertices})
              (hl : ∀ z ∈ l, z ∈ {x : {v // v ∈ G.vertices} | x.1 ∈ rem}),
              (l.attachWith _ hl).map Subtype.val = l := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons _ _ ih =>
              intro hl
              simp only [List.attachWith_cons, List.map_cons]
              exact congrArg _ (ih _)
          simp only [qH, Walk.support_induce]
          exact hmap _ _
        have hqH_path : qH.IsPath := by
          rw [Walk.isPath_def]; exact List.Nodup.of_map Subtype.val
            (hqH_supp ▸ hqi_path.support_nodup)
        obtain ⟨rH, hrH_sp, hrH_eq⟩ :=
          remPath_spec G rem hrem_nd hrem_V hw1_rem hw2_rem qH.reachable
        have hrH_eq_qH : rH = qH := by
          have := hAcyc.subsingleton_path ⟨w1, hw1_rem⟩ ⟨w2, hw2_rem⟩
          exact congrArg Subtype.val
            (Subsingleton.elim (⟨rH, hrH_sp.isPath⟩ : H.Path _ _) ⟨qH, hqH_path⟩)
        have hseg_eq : remPath G rem w1.1 w2.1 = q_int.support.map Subtype.val := by
          rw [hrH_eq, hrH_eq_qH, ← hqH_supp, List.map_map]; rfl
        -- Verify `isCandSegBool G rem a b (remPath G rem w1.1 w2.1) = true`!
        have hvalid : isCandSegBool G rem a b (remPath G rem w1.1 w2.1) = true := by
          rw [hseg_eq]; unfold isCandSegBool
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
          have hlen_qi : q_int.length + 2 = q.length := by
            have := congrArg Walk.length hq1_eq
            rw [Walk.length_append] at this; simp [hq0] at this ⊢; omega
          have hhead_qi : (q_int.support.map Subtype.val).headD 0 = w1.1 := by
            rw [walk_support_eq_cons q_int]; rfl
          have hlast_qi : (q_int.support.map Subtype.val).getLastD 0 = w2.1 := by
            have hne_s : (q_int.support.map Subtype.val) ≠ [] := by
              simp only [ne_eq, List.map_eq_nil_iff]; exact Walk.support_ne_nil q_int
            rw [list_getLastD_eq_getLast hne_s 0, List.getLast_map, Walk.getLast_support]
          refine ⟨⟨⟨⟨⟨hd2, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
          · rw [List.length_map, Walk.length_support]; omega
          · intro w hw; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw; exact hqi_rem z hz
          · rw [hhead_qi]; exact (Graph.adjBool_eq_true_iff G _ _).mpr haw1
          · rw [hlast_qi]; exact (Graph.adjBool_eq_true_iff G _ _).mpr hbw2.symm
          · intro pq hpq
            have hidx_eq : ∀ {u v : {z // z ∈ G.vertices}} (r : G.induced.Walk u v), r.IsPath →
                ∀ pq ∈ (r.support.map Subtype.val).zip (r.support.map Subtype.val).tail,
                  pq.1 ≠ pq.2 ∧ G.adjBool pq.1 pq.2 = true := by
              intro u v r; induction r with
              | nil => intro _ _ h; simp at h
              | @cons x y z hxy r' ih =>
                intro hr' pq hpq
                rw [Walk.support_cons, List.map_cons, List.tail_cons, walk_support_eq_cons r',
                  List.map_cons, List.zip_cons_cons, List.mem_cons] at hpq
                rcases hpq with rfl | hpq'
                · exact ⟨fun h => hxy.ne (Subtype.ext h),
                    (Graph.adjBool_eq_true_iff G _ _).mpr hxy⟩
                · exact ih (Walk.IsPath.of_cons hr') pq
                    (by rwa [walk_support_eq_cons r', List.map_cons, List.tail_cons])
            exact hidx_eq q_int hqi_path pq hpq
        refine ⟨remPath G rem w1.1 w2.1, List.mem_filter.mpr ⟨List.mem_flatMap.mpr
          ⟨w1.1, hw1_rem, List.mem_map.mpr ⟨w2.1, List.mem_filter.mpr ⟨hw2_rem,
            Bool.and_eq_true _ _ |>.mpr ⟨(Graph.adjBool_eq_true_iff G _ _).mpr haw1,
              (Graph.adjBool_eq_true_iff G _ _).mpr hbw2.symm⟩⟩, rfl⟩⟩, hvalid⟩, ?_, fun w => ?_⟩
        · rw [hq1_eq, hseg_eq]; simp [Walk.support_append]
        · rw [hseg_eq, List.mem_map]
          constructor
          · rintro ⟨z, hz, rfl⟩
            have h := (hqi_supp z).mp hz
            exact ⟨z.2, hq0 ▸ h.1, h.2.1, h.2.2⟩
          · rintro ⟨hwV, hwq, hwa, hwb⟩
            exact ⟨⟨w, hwV⟩, (hqi_supp ⟨w, hwV⟩).mpr ⟨hq0.symm ▸ hwq, hwa, hwb⟩, rfl⟩

/-! ### 4. Shared Helpers and Soundness of `dpCheckTuple` -/

lemma kEff_eq_min_val (x : MESPInstance) :
    kEff x = min x.target x.graph.distinctVertices.length :=
  kEff_eq_min x

lemma foldl_add_eq_sum (l : List ℕ) (init : ℕ) :
    l.foldl (· + ·) init = init + l.sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, List.sum_cons]; omega

lemma dpDeltaVal_le_kE (cHatL : List ℕ) (mask kE s t z : ℕ) :
    dpDeltaVal cHatL mask kE s t z ≤ kE := by
  unfold dpDeltaVal
  split_ifs
  · exact Nat.zero_le kE
  · exact (List.length_filter_le _ _).trans (by simp)

private lemma foldl_min_spec {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc z => min acc (f z)) init ≤ init ∧
    (∀ z ∈ l, l.foldl (fun acc z => min acc (f z)) init ≤ f z) ∧
    (l.foldl (fun acc z => min acc (f z)) init = init ∨
      ∃ z ∈ l, l.foldl (fun acc z => min acc (f z)) init = f z) := by
  induction l generalizing init with
  | nil => exact ⟨le_rfl, fun _ h => by simp at h, Or.inl rfl⟩
  | cons x xs ih =>
    have ⟨h1, h2, h3⟩ := ih (min init (f x))
    refine ⟨h1.trans (min_le_left _ _), fun z hz => ?_, ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hzs
      · exact h1.trans (min_le_right _ _)
      · exact h2 z hzs
    · rcases h3 with heq | ⟨z, hz, heq⟩
      · rcases min_choice init (f x) with hm | hm
        · exact Or.inl (heq.trans hm)
        · exact Or.inr ⟨x, List.mem_cons_self, heq.trans hm⟩
      · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, heq⟩

lemma dpEstDist_spec {G : Cslib.Complexity.Graph} (hConn : G.induced.Connected)
    {cHatL : List ℕ} {mask kE s t v : ℕ} (hs : s ∈ cHatL)
    (hv : v ∈ G.vertices) (hsV : s ∈ G.vertices) :
    (∀ z ∈ cHatL, dpEstDist G cHatL mask kE s t v ≤
      distNat G v z + dpDeltaVal cHatL mask kE s t z) ∧
    (∃ z ∈ cHatL, dpEstDist G cHatL mask kE s t v =
      distNat G v z + dpDeltaVal cHatL mask kE s t z) := by
  unfold dpEstDist
  have ⟨_, hle, hor⟩ :=
    foldl_min_spec cHatL (fun z => distNat G v z + dpDeltaVal cHatL mask kE s t z)
    (G.distinctVertices.length + kE + 1)
  refine ⟨hle, hor.resolve_left ?_⟩
  intro heq
  have hlt : distNat G v s + dpDeltaVal cHatL mask kE s t s < G.distinctVertices.length + kE +
    1 := by
    have hd : distNat G v s = G.induced.dist ⟨v, hv⟩ ⟨s, hsV⟩ :=
      distNat_eq_dist hv hsV (hConn _ _)
    have hds : dpDeltaVal cHatL mask kE s t s = 0 := by simp [dpDeltaVal]
    obtain ⟨p, hp⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (hConn ⟨v, hv⟩ ⟨s, hsV⟩)
    have hnd := (isShortestPath_iff.mpr hp).isPath.support_nodup
    have hc := Finset.card_le_card (show
      (p.support.map Subtype.val).toFinset ⊆ G.distinctVertices.toFinset from
      fun z hz => by
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
        exact List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr y.2))
    rw [List.toFinset_card_of_nodup (hnd.map Subtype.val_injective),
      List.toFinset_card_of_nodup G.nodup_distinctVertices, List.length_map, Walk.length_support,
        hp] at hc
    omega
  have := hle s hs; omega

lemma dpFilteredSegs_subset {G : Cslib.Complexity.Graph} {cHatL : List ℕ}
    {mask kE s t a b : ℕ} {seg : List ℕ}
    (h : seg ∈ dpFilteredSegs G cHatL mask kE s t a b) :
    seg ∈ dpCandSegs G cHatL a b ∧
      ∀ u ∈ ((dpCandSegs G cHatL a b).flatten).filter
        (fun u => decide (dpEstDist G cHatL mask kE s t u = kE + 1)),
        ∃ w ∈ seg, distNat G u w ≤ kE := by
  unfold dpFilteredSegs at h
  set cands := dpCandSegs G cHatL a b
  set K := cands.flatten.filter fun u => decide (dpEstDist G cHatL mask kE s t u = kE + 1)
  set surv := cands.filter fun s' => K.all fun u => s'.any fun w => decide (distNat G u w ≤ kE)
  set nec := surv.filter fun s' =>
    decide (2 ≤ (s'.filter fun u => decide (dpEstDist G cHatL mask kE s t u = kE + 1)).length)
  have hsurv : seg ∈ surv := by
    change seg ∈ match nec with
      | [] => surv
      | s0 :: _ => if nec.all (fun s' => decide (s' = s0)) then [s0] else [] at h
    cases hnec : nec with
    | nil => rwa [hnec] at h
    | cons s0 rest =>
      rw [hnec] at h; dsimp only at h
      split_ifs at h with hall
      · simp only [List.mem_singleton] at h; subst h
        exact (List.mem_filter.mp (hnec ▸ List.mem_cons_self)).1
      · simp at h
  obtain ⟨hmem, hall⟩ := List.mem_filter.mp hsurv
  refine ⟨hmem, fun u hu => ?_⟩
  obtain ⟨w, hw, hdw⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall u hu)
  exact ⟨w, hw, decide_eq_true_eq.mp hdw⟩

lemma walk_of_mem_dpCandSegs {G : Cslib.Complexity.Graph} (hConn : G.induced.Connected)
    {cHatL : List ℕ} {a b : ℕ} (ha : a ∈ G.vertices) (hb : b ∈ G.vertices)
    (hd : 1 ≤ distNat G a b) {seg : List ℕ} (hmem : seg ∈ dpCandSegs G cHatL a b) :
    ∃ q : G.induced.Walk ⟨a, ha⟩ ⟨b, hb⟩,
      IsShortestPath G.induced q ∧
      q.support.map Subtype.val = a :: seg ++ [b] ∧
      (∀ w ∈ q.support, w.1 ≠ a → w.1 ≠ b → w.1 ∉ cHatL) ∧
      (∀ w, w ∈ seg ↔
        ∃ hw : w ∈ G.vertices, (⟨w, hw⟩ : {v // v ∈ G.vertices}) ∈ q.support ∧ w ≠ a ∧ w ≠ b) := by
  unfold dpCandSegs at hmem
  by_cases hd1 : distNat G a b ≤ 1
  · simp only [decide_eq_true hd1, ↓reduceIte] at hmem
    split_ifs at hmem with hadj
    · simp only [List.mem_singleton] at hmem; subst hmem
      have hay : G.induced.Adj ⟨a, ha⟩ ⟨b, hb⟩ := (Graph.adjBool_eq_true_iff G _ _).mp hadj
      let q : G.induced.Walk ⟨a, ha⟩ ⟨b, hb⟩ := Walk.cons hay Walk.nil
      refine ⟨q, isShortestPath_iff.mpr
          (by rw [← distNat_eq_dist ha hb (hConn _ _)]; simp [q]; omega),
        by simp [q], fun w hw hwa hwb => ?_, fun w => ?_⟩
      · simp only [q, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hw
        rcases hw with rfl | rfl <;> [exact (hwa rfl).elim; exact (hwb rfl).elim]
      · simp only [q, List.not_mem_nil, false_iff, not_exists, not_and, Walk.support_cons,
          Walk.support_nil, List.mem_cons, or_false]
        rintro _ (h | h) hwa hwb
        · exact hwa (congrArg Subtype.val h)
        · exact hwb (congrArg Subtype.val h)
    · simp at hmem
  · simp only [decide_eq_false hd1, Bool.false_eq_true, ↓reduceIte] at hmem
    obtain ⟨_, hvalid⟩ := List.mem_filter.mp hmem
    set rem := G.distinctVertices.filter fun v => decide (v ∉ cHatL)
    have hrem_V : ∀ v ∈ rem, v ∈ G.vertices := fun v hv =>
      Graph.mem_distinctVertices.mp (List.mem_filter.mp hv).1
    obtain ⟨q, hqsp, hqsupp, hqrem, hqmem⟩ := walk_of_isCandSegBool hConn hrem_V ha hb hvalid
    exact ⟨q, hqsp, hqsupp, fun w hw hwa hwb =>
      decide_eq_true_eq.mp (List.mem_filter.mp (hqrem w hw hwa hwb)).2, hqmem⟩

lemma mem_dpCandSegs_of_walk_pub {G : Cslib.Complexity.Graph} (hConn : G.induced.Connected)
    {cHatL : List ℕ} (hAcyc : (G.induced.induce {x : {v // v ∈ G.vertices} | x.1 ∈
      (G.distinctVertices.filter fun v => decide (v ∉ cHatL))}).IsAcyclic)
    {a b : ℕ} (ha : a ∈ G.vertices) (hb : b ∈ G.vertices) (hab : a ≠ b)
    {q : G.induced.Walk ⟨a, ha⟩ ⟨b, hb⟩} (hq_sp : IsShortestPath G.induced q)
    (hq_int : ∀ w ∈ q.support, w.1 ≠ a → w.1 ≠ b → w.1 ∉ cHatL) :
    ∃ seg ∈ dpCandSegs G cHatL a b,
      q.support.map Subtype.val = a :: seg ++ [b] ∧
      ∀ w, w ∈ seg ↔
        ∃ hw : w ∈ G.vertices, (⟨w, hw⟩ : {v // v ∈ G.vertices}) ∈ q.support ∧ w ≠ a ∧ w ≠ b :=
  mem_dpCandSegs_of_walk hConn hAcyc ha hb hab hq_sp hq_int

private lemma stitch_walks {G : Cslib.Complexity.Graph} (hConn : G.induced.Connected)
    {cHatL : List ℕ} :
    ∀ (l : List ℕ) (hl : l ≠ []) (hlV : ∀ z ∈ l, z ∈ G.vertices)
      (segs : List (List ℕ)),
      List.Forall₂ (fun pq seg => 1 ≤ distNat G pq.1 pq.2 ∧ seg ∈ dpCandSegs G cHatL pq.1 pq.2)
        (l.zip l.tail) segs →
      ∃ p : G.induced.Walk ⟨l.head hl, hlV _ (List.head_mem hl)⟩ ⟨l.getLast hl,
        hlV _ (List.getLast_mem hl)⟩,
        p.length = ((l.zip l.tail).map fun pq => distNat G pq.1 pq.2).sum ∧
        (∀ z ∈ l, ∃ hz, (⟨z, hz⟩ : {v // v ∈ G.vertices}) ∈ p.support) ∧
        (∀ seg ∈ segs, ∀ w ∈ seg, ∃ hw, (⟨w, hw⟩ : {v // v ∈ G.vertices}) ∈ p.support) := by
  intro l
  induction l with
  | nil => intro h0; exact (h0 rfl).elim
  | cons a xs ih =>
    intro hl hlV segs hfor
    cases xs with
    | nil =>
      simp only [List.tail_cons, List.zip_nil_right, List.forall₂_nil_left_iff] at hfor
      subst hfor
      refine ⟨Walk.nil, by simp, fun z hz => ?_, fun _ h => by simp at h⟩
      simp only [List.mem_singleton] at hz; subst hz; exact ⟨hlV z List.mem_cons_self, by simp⟩
    | cons b ys =>
      have hne' : b :: ys ≠ [] := List.cons_ne_nil b ys
      simp only [List.tail_cons, List.zip_cons_cons, List.forall₂_cons_left_iff] at hfor
      obtain ⟨seg, segs', ⟨hd1, hseg⟩, hfor', rfl⟩ := hfor
      have haV : a ∈ G.vertices := hlV a List.mem_cons_self
      have hbV : b ∈ G.vertices := hlV b (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨q, hqsp, _, _, hqmem⟩ := walk_of_mem_dpCandSegs hConn haV hbV hd1 hseg
      obtain ⟨p'₀, hp'len, hp'l, hp's⟩ :=
        ih hne' (fun z hz => hlV z (List.mem_cons_of_mem _ hz)) segs' hfor'
      let p' : G.induced.Walk ⟨b, hbV⟩ ⟨(a :: b :: ys).getLast hl, hlV _ (List.getLast_mem hl)⟩ :=
        p'₀
      refine ⟨q.append p', ?_, fun z hz => ?_, fun s' hs' w hw => ?_⟩
      · refine (Walk.length_append q p').trans ?_
        rw [isShortestPath_iff.mp hqsp, ← distNat_eq_dist haV hbV (hConn _ _),
          show p'.length = _ from hp'len]
        simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
      · rcases List.mem_cons.mp hz with rfl | hzs
        · exact ⟨haV, (Walk.mem_support_append_iff q p').mpr (Or.inl (Walk.start_mem_support q))⟩
        · obtain ⟨hzV, hzp⟩ := hp'l z hzs
          exact ⟨hzV, (Walk.mem_support_append_iff q p').mpr (Or.inr hzp)⟩
      · rcases List.mem_cons.mp hs' with rfl | hs's
        · obtain ⟨hwV, hwq, _, _⟩ := (hqmem w).mp hw
          exact ⟨hwV, (Walk.mem_support_append_iff q p').mpr (Or.inl hwq)⟩
        · obtain ⟨hwV, hwp⟩ := hp's s' hs's w hw
          exact ⟨hwV, (Walk.mem_support_append_iff q p').mpr (Or.inr hwp)⟩

/-- **Soundness of `dpCheckTuple`**: if `dpCheckTuple (x, C) mask pad = true` with
`2 ^ (2 * C.length + 2) ≤ pad`, then `x ∈ MESP`. -/
theorem dpCheckTuple_sound {x : MESPInstance} {C : List ℕ} {mask pad : ℕ}
    (hC_V : ∀ v ∈ C, v ∈ x.graph.vertices)
    (hpad : 2 ^ (2 * C.length + 2) ≤ pad)
    (h : dpCheckTuple (x, C) mask pad = true) : x ∈ MESP := by
  classical
  unfold dpCheckTuple at h; dsimp only at h
  set G := x.graph; set vs := G.distinctVertices
  by_cases hconn : connectedBool G = true
  · simp only [hconn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    have hGconn : G.induced.Connected := (connectedBool_eq_true_iff G).mp hconn
    rw [mem_MESP_iff]
    refine ⟨hGconn, ?_⟩
    by_cases hn1 : vs.length ≤ 1
    · obtain ⟨v₀⟩ := hGconn.nonempty
      rw [hasMESP_iff]
      refine ⟨v₀, v₀, Walk.nil, isShortestPath_iff.mpr (by simp),
        hasEccentricityLe_iff.mpr fun u => ?_⟩
      have huv : u = v₀ := by
        by_contra hne
        have hsub : ({u.1, v₀.1} : Finset ℕ) ⊆ vs.toFinset := fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          exact List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr
            (hz.elim (· ▸ u.2) (· ▸ v₀.2)))
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair (fun heq => hne (Subtype.ext heq)),
          List.toFinset_card_of_nodup G.nodup_distinctVertices] at hc
        change 2 ≤ vs.length at hc
        omega
      exact ⟨v₀, by simp, by simp [huv]⟩
    · simp only [decide_eq_false hn1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hnk : vs.length ≤ x.target
      · obtain ⟨v₀⟩ := hGconn.nonempty
        rw [hasMESP_iff]
        refine ⟨v₀, v₀, Walk.nil, isShortestPath_iff.mpr (by simp),
          hasEccentricityLe_iff.mpr fun u => ?_⟩
        refine ⟨v₀, by simp, ?_⟩
        rw [← SimpleGraph.Reachable.coe_dist_eq_edist (hGconn u v₀)]
        obtain ⟨p, hp⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (hGconn u v₀)
        have hnd_p := (isShortestPath_iff.mpr hp).isPath.support_nodup
        have hc := Finset.card_le_card (show (p.support.map Subtype.val).toFinset ⊆ vs.toFinset from
          fun z hz => by
          obtain ⟨y, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
          exact List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr y.2))
        rw [List.toFinset_card_of_nodup (hnd_p.map Subtype.val_injective),
          List.toFinset_card_of_nodup G.nodup_distinctVertices, List.length_map,
            Walk.length_support, hp] at hc
        change G.induced.dist u v₀ + 1 ≤ vs.length at hc
        exact Nat.cast_le.mpr (by omega)
      · simp only [decide_eq_false hnk, Bool.false_eq_true, ↓reduceIte] at h
        have hkE : kEff x = x.target := by
          rw [kEff_eq_min]; change min x.target vs.length = x.target; omega
        obtain ⟨s, hs_vs, h1⟩ := List.any_eq_true.mp h
        obtain ⟨t, ht_vs, h2⟩ := List.any_eq_true.mp h1
        have hsV : s ∈ G.vertices := Graph.mem_distinctVertices.mp hs_vs
        have htV : t ∈ G.vertices := Graph.mem_distinctVertices.mp ht_vs
        set cHatL := C ++ (if decide (s ∈ C) then [] else [s]) ++
          (if decide (t ∈ C) || decide (t = s) then [] else [t])
        set L := cHatL.filter fun z => decide (dpDeltaVal cHatL mask (kEff x) s t z = 0)
        set π := (List.range vs.length).flatMap fun d => L.filter fun z => decide (distNat G s z =
          d)
        set pairs := π.zip π.tail
        set sumD := (pairs.map fun pq => distNat G pq.1 pq.2).foldl (· + ·) 0
        set piOk := decide (π.length = L.length) && decide (π.headD 0 = s) &&
          decide (π.getLastD 0 = t) && decide (sumD = distNat G s t) &&
          pairs.all fun pq => decide (1 ≤ distNat G pq.1 pq.2)
        have hpiOk : piOk = true := by
          by_contra hf
          have hpf : piOk = false := Bool.eq_false_iff.mpr hf
          rw [hpf] at h2; simp at h2
        simp only [hpiOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          decide_eq_true_eq] at h2
        obtain ⟨⟨⟨hbigOk, _⟩, hRlen⟩, hcsc⟩ := h2
        simp only [piOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hpiOk
        obtain ⟨⟨⟨⟨hπlen, hπhead⟩, hπlast⟩, hsumD⟩, hpairs_pos⟩ := hpiOk
        have hcHat_V : ∀ z ∈ cHatL, z ∈ G.vertices := fun z hz => by
          simp only [cHatL, List.mem_append] at hz
          rcases hz with (hC | hS) | hT
          · exact hC_V z hC
          · split_ifs at hS
            · simp at hS
            · simp only [List.mem_singleton] at hS; exact hS ▸ hsV
          · split_ifs at hT
            · simp at hT
            · simp only [List.mem_singleton] at hT; exact hT ▸ htV
        have hcHat_iff : ∀ z, z ∈ cHatL ↔ z ∈ C ∨ z = s ∨ z = t := fun z => by
          simp only [cHatL, List.mem_append]; constructor
          · rintro ((hC | hS) | hT)
            · exact Or.inl hC
            · split_ifs at hS
              · simp at hS
              · simp only [List.mem_singleton] at hS; exact Or.inr (Or.inl hS)
            · split_ifs at hT
              · simp at hT
              · simp only [List.mem_singleton] at hT; exact Or.inr (Or.inr hT)
          · rintro (hC | hzs | hzt)
            · exact Or.inl (Or.inl hC)
            · by_cases hzC : z ∈ C
              · exact Or.inl (Or.inl hzC)
              · exact Or.inl (Or.inr (by rw [← hzs]; simp [hzC]))
            · by_cases hzC : z ∈ C
              · exact Or.inl (Or.inl hzC)
              · by_cases hzs : z = s
                · exact Or.inl (Or.inr (by rw [← hzs]; simp [hzC]))
                · exact Or.inr (by rw [← hzt]; simp [hzC, hzs])
        have hs_cHat : s ∈ cHatL := (hcHat_iff s).mpr (Or.inr (Or.inl rfl))
        have hL_π : ∀ z ∈ L, z ∈ π := fun z hz => by
          have hzV := hcHat_V z (List.mem_filter.mp hz).1
          have hlt : distNat G s z < vs.length := by
            rw [distNat_eq_dist hsV hzV (hGconn _ _)]
            obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist
              (hGconn ⟨s, hsV⟩ ⟨z, hzV⟩)
            have hnd := (isShortestPath_iff.mpr hq).isPath.support_nodup
            have hc := Finset.card_le_card (show
              (q.support.map Subtype.val).toFinset ⊆ vs.toFinset from fun w hw => by
              obtain ⟨y, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
              exact List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr y.2))
            rw [List.toFinset_card_of_nodup (hnd.map Subtype.val_injective),
              List.toFinset_card_of_nodup G.nodup_distinctVertices, List.length_map,
                Walk.length_support, hq] at hc
            change G.induced.dist ⟨s, hsV⟩ ⟨z, hzV⟩ + 1 ≤ vs.length at hc
            omega
          exact List.mem_flatMap.mpr ⟨distNat G s z, List.mem_range.mpr hlt,
            List.mem_filter.mpr ⟨hz, decide_eq_true rfl⟩⟩
        have hπ_V : ∀ z ∈ π, z ∈ G.vertices := fun z hz => by
          obtain ⟨_, _, hzL⟩ := List.mem_flatMap.mp hz
          exact hcHat_V z (List.mem_filter.mp (List.mem_filter.mp hzL).1).1
        have hπ_ne : π ≠ [] := fun he => by
          have hsL : s ∈ L := List.mem_filter.mpr ⟨hs_cHat, by simp [dpDeltaVal]⟩
          have := hL_π s hsL; simp [he] at this
        have hhead_eq : π.head hπ_ne = s := by
          revert hπhead hπ_ne
          cases π with
          | nil => intro _ h; exact (h rfl).elim
          | cons _ _ => intro hh _; exact hh
        have hlast_eq : π.getLast hπ_ne = t := by
          rw [← hπlast]; exact (list_getLastD_eq_getLast hπ_ne 0).symm
        set rawGroups := pairs.map fun pq => dpCandSegs G cHatL pq.1 pq.2
        set filtGroups := pairs.map fun pq => dpFilteredSegs G cHatL mask (kEff x) s t pq.1 pq.2
        set U := vs.filter fun v =>
          decide (v ∉ cHatL) && decide (dpEstDist G cHatL mask (kEff x) s t v = kEff x + 1) &&
          !(rawGroups.any fun grp => grp.any fun seg => decide (v ∈ seg))
        set R_cHat := cHatL.filter fun z =>
          decide (z ∉ L) && L.all fun l =>
              decide (dpDeltaVal cHatL mask (kEff x) s t z < distNat G z l)
        set R := R_cHat ++ U
        let satOf (seg : List ℕ) : List ℕ :=
          (R_cHat.filter fun z => seg.any fun w => decide (distNat G z w ≤
            dpDeltaVal cHatL mask (kEff x) s t z)) ++
          (U.filter fun v => seg.any fun w => decide (distNat G v w ≤ kEff x))
        set cscGroups := filtGroups.map fun grp => grp.map satOf
        have hpad_ok : 2 ^ (⟨R, cscGroups⟩ : CSCInstance).numReqs ≤ pad := by
          have hnr : (⟨R, cscGroups⟩ : CSCInstance).numReqs ≤ R.length := by
            rw [CSCInstance.numReqs_eq_length,
              ← List.toFinset_card_of_nodup (CSCInstance.nodup_distinctReqs _)]
            exact (Finset.card_le_card fun z hz =>
              List.mem_toFinset.mpr (CSCInstance.mem_distinctReqs.mp
                (List.mem_toFinset.mp hz))).trans (List.toFinset_card_le R)
          exact (Nat.pow_le_pow_right (by decide) (hnr.trans hRlen)).trans hpad
        obtain ⟨chosen, hfor_ch, hcov⟩ :=
          mem_ConstrainedSetCover_iff.mp ((cscBoolOfPad_eq_true_iff ⟨R, cscGroups⟩ hpad_ok).mp hcsc)
        have hpull : ∀ (ps : List (ℕ × ℕ)) (cs : List (List ℕ)),
            List.Forall₂ (· ∈ ·) cs (ps.map fun pq =>
                (dpFilteredSegs G cHatL mask (kEff x) s t pq.1 pq.2).map satOf) →
            ∃ segs : List (List ℕ),
              cs = segs.map satOf ∧
              List.Forall₂ (fun pq seg =>
                  seg ∈ dpFilteredSegs G cHatL mask (kEff x) s t pq.1 pq.2) ps segs := by
          intro ps; induction ps with
          | nil => intro cs hc; cases hc; exact ⟨[], rfl, List.Forall₂.nil⟩
          | cons pq ps ih =>
            intro cs hc
            cases hc with
            | cons hhd htl =>
              obtain ⟨seg, hseg_in, rfl⟩ := List.mem_map.mp hhd
              obtain ⟨segs, rfl, hfor_s⟩ := ih _ htl
              exact ⟨seg :: segs, rfl, List.Forall₂.cons hseg_in hfor_s⟩
        rw [show ({reqs := R, groups := cscGroups} : CSCInstance).groups =
          pairs.map (fun pq =>
            (dpFilteredSegs G cHatL mask (kEff x) s t pq.1 pq.2).map satOf) by
            simp [cscGroups, filtGroups, List.map_map]] at hfor_ch
        obtain ⟨segs, hchosen_eq, hfor_filt⟩ := hpull pairs chosen hfor_ch
        have hfor_cands : List.Forall₂
            (fun pq seg => 1 ≤ distNat G pq.1 pq.2 ∧
              seg ∈ dpCandSegs G cHatL pq.1 pq.2) pairs segs := by
          have hpos_for : ∀ (ps : List (ℕ × ℕ)) (ss : List (List ℕ)),
              (∀ pq ∈ ps, 1 ≤ distNat G pq.1 pq.2) →
              List.Forall₂ (fun pq seg =>
                  seg ∈ dpFilteredSegs G cHatL mask (kEff x) s t pq.1 pq.2) ps ss →
              List.Forall₂ (fun pq seg => 1 ≤ distNat G pq.1 pq.2 ∧
                seg ∈ dpCandSegs G cHatL pq.1 pq.2) ps ss := by
            intro ps; induction ps with
            | nil => intro ss _ h; cases h; exact List.Forall₂.nil
            | cons pq ps ih =>
              intro ss hp h; cases h with
              | cons hhd htl =>
                exact List.Forall₂.cons ⟨hp pq List.mem_cons_self, (dpFilteredSegs_subset hhd).1⟩
                  (ih _ (fun q hq => hp q (List.mem_cons_of_mem _ hq)) htl)
          exact hpos_for pairs segs (fun pq hpq => hpairs_pos pq hpq) hfor_filt
        obtain ⟨p_raw, hp_len, hp_π, hp_segs⟩ :=
          stitch_walks hGconn π hπ_ne hπ_V segs hfor_cands
        let p : G.induced.Walk ⟨s, hsV⟩ ⟨t, htV⟩ :=
          p_raw.copy (Subtype.ext hhead_eq) (Subtype.ext hlast_eq)
        have hp_sp : IsShortestPath G.induced p := by
          rw [isShortestPath_iff, Walk.length_copy, hp_len, ← zero_add (List.sum _),
            ← foldl_add_eq_sum,
            show (pairs.map fun pq => distNat G pq.1 pq.2).foldl (· + ·) 0 = sumD from rfl,
            hsumD, distNat_eq_dist hsV htV (hGconn _ _)]
        have hmem_p_of_π : ∀ z ∈ π, ∃ hz, (⟨z, hz⟩ : {v // v ∈ G.vertices}) ∈ p.support :=
          fun z hz => by
          obtain ⟨hzV, hzp⟩ := hp_π z hz; exact ⟨hzV, by simpa [p] using hzp⟩
        have hmem_p_of_segs : ∀ seg ∈ segs, ∀ w ∈ seg, ∃ hw, (⟨w,
          hw⟩ : {v // v ∈ G.vertices}) ∈ p.support :=
          fun seg hseg w hw => by
            obtain ⟨hwV, hwp⟩ := hp_segs seg hseg w hw; exact ⟨hwV, by simpa [p] using hwp⟩
        have hdelta_cov : ∀ (z : ℕ) (hz : z ∈ cHatL), ∃ w ∈ p.support,
            G.induced.edist ⟨z, hcHat_V z hz⟩ w ≤ (dpDeltaVal cHatL mask (kEff x) s t z : ℕ∞) := by
          intro z hz
          by_cases hzL : z ∈ L
          · obtain ⟨_, hzp⟩ := hmem_p_of_π z (hL_π z hzL)
            exact ⟨⟨z, hcHat_V z hz⟩, hzp, by simp⟩
          · by_cases hnear : ∃ l ∈ L, distNat G z l ≤ dpDeltaVal cHatL mask (kEff x) s t z
            · obtain ⟨l, hlL, hdl⟩ := hnear
              obtain ⟨hlV, hlp⟩ := hmem_p_of_π l (hL_π l hlL)
              refine ⟨⟨l, hlV⟩, hlp, ?_⟩
              rw [← SimpleGraph.Reachable.coe_dist_eq_edist (hGconn _ _),
                ← distNat_eq_dist (hcHat_V z hz) hlV (hGconn _ _)]
              exact Nat.cast_le.mpr hdl
            · push Not at hnear
              have hzR : z ∈ R :=
                List.mem_append_left U (List.mem_filter.mpr ⟨hz, Bool.and_eq_true _ _ |>.mpr
                ⟨decide_eq_true hzL, List.all_eq_true.mpr fun l hl => decide_eq_true (hnear l hl)⟩⟩)
              obtain ⟨c, hc_in, hzc⟩ := hcov z hzR
              rw [hchosen_eq] at hc_in
              obtain ⟨seg, hseg_in, rfl⟩ := List.mem_map.mp hc_in
              rcases List.mem_append.mp hzc with hz1 | hz2
              · obtain ⟨w, hw_seg, hdw⟩ := List.any_eq_true.mp (List.mem_filter.mp hz1).2
                obtain ⟨hwV, hwp⟩ := hmem_p_of_segs seg hseg_in w hw_seg
                refine ⟨⟨w, hwV⟩, hwp, ?_⟩
                rw [← SimpleGraph.Reachable.coe_dist_eq_edist (hGconn _ _),
                  ← distNat_eq_dist (hcHat_V z hz) hwV (hGconn _ _)]
                exact Nat.cast_le.mpr (decide_eq_true_eq.mp hdw)
              · exact (decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp
                  ((Bool.and_eq_true _ _).mp (List.mem_filter.mp
                    (List.mem_filter.mp hz2).1).2).1).1 hz).elim
        rw [hasMESP_iff]
        refine ⟨⟨s, hsV⟩, ⟨t, htV⟩, p, hp_sp, hasEccentricityLe_iff.mpr fun v => ?_⟩
        set d := dpEstDist G cHatL mask (kEff x) s t v.1
        by_cases hd_le : d ≤ kEff x
        · obtain ⟨z, hz, hdz⟩ :
              ∃ z ∈ cHatL, d = distNat G v.1 z + dpDeltaVal cHatL mask (kEff x) s t z :=
            (dpEstDist_spec hGconn hs_cHat v.2 hsV).2
          obtain ⟨w, hwp, hzw⟩ := hdelta_cov z hz
          refine ⟨w, hwp, ?_⟩
          calc G.induced.edist v w
              ≤ G.induced.edist v ⟨z, hcHat_V z hz⟩ + G.induced.edist ⟨z, hcHat_V z hz⟩ w :=
                G.induced.edist_triangle
            _ ≤ (distNat G v.1 z : ℕ∞) + (dpDeltaVal cHatL mask (kEff x) s t z : ℕ∞) := by
                rw [← SimpleGraph.Reachable.coe_dist_eq_edist (hGconn _ _),
                  ← distNat_eq_dist v.2 (hcHat_V z hz) (hGconn _ _)]
                exact add_le_add le_rfl hzw
            _ = (d : ℕ∞) := by rw [hdz]; norm_cast
            _ ≤ (x.target : ℕ∞) := by rw [← hkE]; exact Nat.cast_le.mpr hd_le
        · by_cases hd_gt : kEff x + 1 < d
          · have hv_vs : v.1 ∈ vs := Graph.mem_distinctVertices.mpr v.2
            have hbv := List.all_eq_true.mp hbigOk v.1 hv_vs
            have hgt' : decide (kEff x + 1 < dpEstDist G cHatL mask (kEff x) s t v.1) = true :=
              decide_eq_true hd_gt
            simp only [hgt', Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
              decide_eq_true_eq] at hbv
            obtain ⟨grp, hgrp_in, hgrp1, seg, hseg_in, hv_seg⟩ := hbv
            have hseg_in_segs : seg ∈ segs := by
              have hget_in : ∀ (ps : List (ℕ × ℕ)) (ss : List (List ℕ)),
                  List.Forall₂ (fun pq s' =>
                      s' ∈ dpFilteredSegs G cHatL mask (kEff x) s t pq.1 pq.2) ps ss →
                  ∀ g ∈ ps.map (fun pq => dpFilteredSegs G cHatL mask (kEff x) s t pq.1 pq.2),
                    g.length = 1 → ∀ s' ∈ g, s' ∈ ss := by
                intro ps; induction ps with
                | nil => intro ss _ g hg; simp at hg
                | cons pq ps ih =>
                  intro ss h g hg hgl s' hs'
                  cases h with
                  | cons hhd htl =>
                    rcases List.mem_cons.mp hg with rfl | hgs
                    · cases hg0 : dpFilteredSegs G cHatL mask (kEff x) s t pq.1 pq.2 with
                      | nil => simp [hg0] at hgl
                      | cons a0 rest =>
                        cases rest with
                        | cons _ _ => simp [hg0] at hgl
                        | nil =>
                          dsimp only at hs'
                          rw [hg0] at hhd hs'
                          simp only [List.mem_singleton] at hhd hs'
                          exact List.mem_cons.mpr (Or.inl (hs'.trans hhd.symm))
                    · exact List.mem_cons_of_mem _ (ih _ htl g hgs hgl s' hs')
              exact hget_in pairs segs hfor_filt grp hgrp_in hgrp1 seg hseg_in
            obtain ⟨_, hvp⟩ := hmem_p_of_segs seg hseg_in_segs v.1 hv_seg
            exact ⟨v, hvp, by simp⟩
          · have hd_eq : d = kEff x + 1 := by omega
            have hv_notC : v.1 ∉ cHatL := fun hvC => by
              have h1 : d ≤ distNat G v.1 v.1 + dpDeltaVal cHatL mask (kEff x) s t v.1 :=
                (dpEstDist_spec hGconn hs_cHat v.2 hsV).1 v.1 hvC
              have h2 : distNat G v.1 v.1 = 0 := by rw [distNat_eq_dist v.2 v.2 (hGconn _ _)]; simp
              have h3 := dpDeltaVal_le_kE cHatL mask (kEff x) s t v.1
              omega
            by_cases hv_raw : rawGroups.any (fun grp => grp.any fun seg => decide (v.1 ∈ seg)) =
              true
            · have hsat_raw : ∀ (ps : List (ℕ × ℕ)) (ss : List (List ℕ)),
                  List.Forall₂ (fun pq s' =>
                      s' ∈ dpFilteredSegs G cHatL mask (kEff x) s t pq.1 pq.2) ps ss →
                  (ps.map fun pq => dpCandSegs G cHatL pq.1 pq.2).any
                    (fun grp => grp.any fun seg => decide (v.1 ∈ seg)) = true →
                  ∃ s' ∈ ss, ∃ w ∈ s', distNat G v.1 w ≤ kEff x := by
                intro ps; induction ps with
                | nil => intro _ _ h; simp at h
                | cons pq ps ih =>
                  intro ss h hraw
                  cases h with
                  | cons hhd htl =>
                    simp only [List.map_cons, List.any_cons, Bool.or_eq_true] at hraw
                    rcases hraw with hcur | hrest
                    · obtain ⟨seg₀, hseg₀, hv₀⟩ := List.any_eq_true.mp hcur
                      have hvK : v.1 ∈ ((dpCandSegs G cHatL pq.1 pq.2).flatten).filter
                          (fun u => decide (dpEstDist G cHatL mask (kEff x) s t u = kEff x + 1)) :=
                        List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨seg₀, hseg₀,
                          decide_eq_true_eq.mp hv₀⟩,
                          decide_eq_true hd_eq⟩
                      obtain ⟨w, hw, hdw⟩ := (dpFilteredSegs_subset hhd).2 v.1 hvK
                      exact ⟨_, List.mem_cons_self, w, hw, hdw⟩
                    · obtain ⟨s', hs', w, hw, hdw⟩ := ih _ htl hrest
                      exact ⟨s', List.mem_cons_of_mem _ hs', w, hw, hdw⟩
              obtain ⟨seg, hseg_in, w, hw_seg, hdw⟩ := hsat_raw pairs segs hfor_filt hv_raw
              obtain ⟨hwV, hwp⟩ := hmem_p_of_segs seg hseg_in w hw_seg
              refine ⟨⟨w, hwV⟩, hwp, ?_⟩
              rw [← SimpleGraph.Reachable.coe_dist_eq_edist (hGconn _ _),
                ← distNat_eq_dist v.2 hwV (hGconn _ _), ← hkE]
              exact Nat.cast_le.mpr hdw
            · have hd_eq' : dpEstDist G cHatL mask (kEff x) s t v.1 = kEff x + 1 := hd_eq
              have hvU : v.1 ∈ U := List.mem_filter.mpr ⟨Graph.mem_distinctVertices.mpr v.2,
                by simp [hv_notC, hd_eq', hv_raw]⟩
              obtain ⟨c, hc_in, hvc⟩ := hcov v.1 (List.mem_append_right R_cHat hvU)
              rw [hchosen_eq] at hc_in
              obtain ⟨seg, hseg_in, rfl⟩ := List.mem_map.mp hc_in
              rcases List.mem_append.mp hvc with hv1 | hv2
              · exact (hv_notC (List.mem_filter.mp (List.mem_filter.mp hv1).1).1).elim
              · obtain ⟨w, hw_seg, hdw⟩ := List.any_eq_true.mp (List.mem_filter.mp hv2).2
                obtain ⟨hwV, hwp⟩ := hmem_p_of_segs seg hseg_in w hw_seg
                refine ⟨⟨w, hwV⟩, hwp, ?_⟩
                rw [← SimpleGraph.Reachable.coe_dist_eq_edist (hGconn _ _),
                  ← distNat_eq_dist v.2 hwV (hGconn _ _), ← hkE]
                exact Nat.cast_le.mpr (decide_eq_true_eq.mp hdw)
  · simp [hconn] at h

end Papers.arxiv_2008_07898
