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
public import Papers.arxiv_2008_07898.DistanceToCluster
public import Papers.arxiv_2008_07898.DistanceToClusterMod
public import Papers.arxiv_2008_07898.ModularWidth

import CslibFrontier.Computability.Complexity.FineGrained.ExhaustiveSearch
import CslibFrontier.Computability.Complexity.FineGrained.Padding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# FPT Algorithm for MESP Parameterized by Distance to Cluster Graph (Section 3.3 of
arXiv:2008.07898)

This module proves that `MESP` belongs to `Cslib.Complexity.FPT` parameterized by
`clusterVertexDeletionNumber` (Theorem `th:distance-to-cluster--complexity`, `main.tex:741–756`),
under standard Lean axioms, by combining the FPT cluster-modulator finder in
`DistanceToClusterMod` with a padded CSC-based decision procedure (`clusterCheckMask`,
`MESP_withClusterMod_mem_FPT`, `MESP_cluster_mem_FPT`).
-/

public section

namespace Papers.arxiv_2008_07898

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Executable Padded CSC-Based MESP Decider Given a Cluster Modulator -/

/-- Minimum `distNat G u v` over `v ∈ S`, saturating at `G.distinctVertices.length + 1` for
`S = []`. -/
def minDistList (G : Cslib.Complexity.Graph) (u : ℕ) (S : List ℕ) : ℕ :=
  S.foldl (fun acc v => min acc (distNat G u v)) (G.distinctVertices.length + 1)

/-- Executable distance estimator `δ(u)` (saturated at `n + 3`). -/
def clusterDeltaNat (G : Cslib.Complexity.Graph) (L R₁ R₂ : List ℕ) (u : ℕ) : ℕ :=
  min (minDistList G u L) (min (minDistList G u R₁ + 1) (minDistList G u R₂ + 2))

/-- Executable candidate set `C(a, b)` of `1`- or `2`-vertex sequences in `V \ U` forming a
shortest `a`-`b` path of length `2` or `3`. -/
def clusterCands (G : Cslib.Complexity.Graph) (U : List ℕ) (a b : ℕ) : List (List ℕ) :=
  let rem := G.distinctVertices.filter fun v => decide (v ∉ U)
  if distNat G a b == 2 then
    (rem.filter fun x => G.adjBool a x && G.adjBool x b).map fun x => [x]
  else if distNat G a b == 3 then
    rem.flatMap fun x =>
      (rem.filter fun y => G.adjBool a x && G.adjBool x y && G.adjBool y b).map fun y => [x, y]
  else []

/-- Closed-neighborhood hit test `w ∈ N_G[z]` inside `V \ U`. -/
def hitsClosedNbhd (G : Cslib.Complexity.Graph) (z : ℕ) (seg : List ℕ) : Bool :=
  seg.any fun w => decide (w = z) || G.adjBool w z

/-- Filtering `cands` when `k = 1` (Corollary `th:distance-to-cluster--remove-candidates-when-k-1`,
using closed neighborhood `N_G[z] \ U`). -/
def clusterFilterK1 (G : Cslib.Complexity.Graph) (k : ℕ) (U L R₁ R₂ : List ℕ)
    (cands : List (List ℕ)) : List (List ℕ) :=
  if decide (k = 1) then
    let rem := G.distinctVertices.filter fun v => decide (v ∉ U)
    let d2 := rem.filter fun z => decide (clusterDeltaNat G L R₁ R₂ z = 2)
    cands.filter fun seg =>
      d2.all fun z => !(cands.any (hitsClosedNbhd G z)) || hitsClosedNbhd G z seg
  else cands

/-- All valid `≤ 2`-vertex prefixes in `V \ U` before `s`. -/
def shortPrefixes (G : Cslib.Complexity.Graph) (U : List ℕ) (s : ℕ) : List (List ℕ) :=
  let rem := G.distinctVertices.filter fun v => decide (v ∉ U)
  [[]] ++
  (rem.filter fun x => G.adjBool x s).map (fun x => [x]) ++
  (rem.filter fun y => G.adjBool y s).flatMap fun y =>
    (rem.filter fun x => G.adjBool x y && !G.adjBool x s).map fun x => [x, y]

/-- All valid `≤ 2`-vertex suffixes in `V \ U` after `t`. -/
def shortSuffixes (G : Cslib.Complexity.Graph) (U : List ℕ) (t : ℕ) : List (List ℕ) :=
  let rem := G.distinctVertices.filter fun v => decide (v ∉ U)
  [[]] ++
  (rem.filter fun x => G.adjBool t x).map (fun x => [x]) ++
  (rem.filter fun x => G.adjBool t x).flatMap fun x =>
    (rem.filter fun y => G.adjBool x y && !G.adjBool t y).map fun y => [x, y]

/-- Build the CSC instance for fixed `(L, R₁, R₂, π, pre, suf)` and test it using unary table size
`N`, together with the unconditional `δ`-bound and `k = 1` coverage checks. -/
def clusterCheckPreSuf (G : Cslib.Complexity.Graph) (k : ℕ) (U L R₁ R₂ π : List ℕ)
    (N : ℕ) (pre suf : List ℕ) : Bool :=
  let s := π.headD 0
  let t := π.reverse.headD 0
  let start := (pre ++ [s]).headD 0
  let finish := ([t] ++ suf).reverse.headD 0
  let lenOk := decide (pre.length + distNat G s t + suf.length = distNat G start finish)
  let activePairs := (π.zip π.tail).filter fun pq => decide (2 ≤ distNat G pq.1 pq.2)
  let rem := G.distinctVertices.filter fun v => decide (v ∉ U)
  let d2 := rem.filter fun z => decide (clusterDeltaNat G L R₁ R₂ z = 2)
  let deltaOk :=
    if decide (k = 1) then
      (U.all fun u => decide (clusterDeltaNat G L R₁ R₂ u ≤ 1)) &&
      (rem.all fun u => decide (clusterDeltaNat G L R₁ R₂ u ≤ 2))
    else G.distinctVertices.all fun u => decide (clusterDeltaNat G L R₁ R₂ u ≤ k)
  let k1Ok := !decide (k = 1) || d2.all fun z =>
    hitsClosedNbhd G z (pre ++ suf) ||
      activePairs.any fun pq =>
        let fc := clusterFilterK1 G k U L R₁ R₂ (clusterCands G U pq.1 pq.2)
        !fc.isEmpty && fc.all (hitsClosedNbhd G z)
  let reqs :=
    (R₁.filter fun r =>
      decide (1 < minDistList G r L) && !((pre ++ suf).any fun w => G.adjBool w r)) ++
    (R₂.filter fun r =>
      decide (2 < minDistList G r L) && !((pre ++ suf).any fun w => decide (distNat G w r ≤ 2)))
  let groups := activePairs.map fun pq =>
    (clusterFilterK1 G k U L R₁ R₂ (clusterCands G U pq.1 pq.2)).map fun seg =>
      (R₁.filter fun r => seg.any fun w => G.adjBool w r) ++
      (R₂.filter fun r => seg.any fun w => decide (distNat G w r ≤ 2))
  lenOk && deltaOk && k1Ok && cscBoolOfPad ⟨reqs, groups⟩ N

/-- Check a single `2|U|`-bit assignment `m` encoding `(L, R₁, R₂)` given unary DP table size
`N`. -/
def clusterCheckMask (q : MESPInstance × List ℕ) (m : ℕ) (N : ℕ) : Bool :=
  let G := q.1.graph
  let k := q.1.target
  let U := q.2
  let vs := G.distinctVertices
  let n := vs.length
  if !connectedBool G then false
  else if decide (n ≤ 1) then true
  else if decide (k = 0) then
    vs.any fun s => vs.any fun t => decide (distNat G s t = n - 1)
  else if U.isEmpty then
    vs.any fun s => vs.any fun t => isMESPPathBool G k (if s == t then [s] else [s, t])
  else
    let L := ((U.zipIdx).filter fun p => !m.testBit (2 * p.2) && !m.testBit (2 * p.2 + 1)).map
      Prod.fst
    let R₁ := ((U.zipIdx).filter fun p => m.testBit (2 * p.2) && !m.testBit (2 * p.2 + 1)).map
      Prod.fst
    let R₂ := ((U.zipIdx).filter fun p => !m.testBit (2 * p.2) && m.testBit (2 * p.2 + 1)).map
      Prod.fst
    if L.isEmpty then false
    else L.any fun s =>
      let π := (List.range n).flatMap fun d => L.filter fun v => decide (distNat G s v = d)
      let t := π.reverse.headD 0
      let sumD := ((π.zip π.tail).map fun pq => distNat G pq.1 pq.2).foldl (· + ·) 0
      let piOk := decide (π.length = L.length) && decide (π.headD 0 = s) &&
        decide (sumD = distNat G s t) &&
        (π.zip π.tail).all fun pq =>
          let d := distNat G pq.1 pq.2
          decide (1 ≤ d) && decide (d ≤ 3)
      piOk &&
        (shortPrefixes G U s).any fun pre =>
          (shortSuffixes G U t).any fun suf =>
            clusterCheckPreSuf G k U L R₁ R₂ π N pre suf

/-- Equation lemma for `minDistList`. -/
theorem minDistList_eq_foldl (G : Cslib.Complexity.Graph) (u : ℕ) (S : List ℕ) :
    minDistList G u S =
      S.foldl (fun acc v => min acc (distNat G u v)) (G.distinctVertices.length + 1) := by rfl

/-- Equation lemma for `clusterDeltaNat`. -/
theorem clusterDeltaNat_eq_min (G : Cslib.Complexity.Graph) (L R₁ R₂ : List ℕ) (u : ℕ) :
    clusterDeltaNat G L R₁ R₂ u =
      min (minDistList G u L) (min (minDistList G u R₁ + 1) (minDistList G u R₂ + 2)) := by rfl

/-- Equation lemma for `hitsClosedNbhd`. -/
theorem hitsClosedNbhd_eq (G : Cslib.Complexity.Graph) (z : ℕ) (seg : List ℕ) :
    hitsClosedNbhd G z seg = seg.any fun w => decide (w = z) || G.adjBool w z := by rfl

/-- Equation lemma for `clusterCands`. -/
theorem clusterCands_eq (G : Cslib.Complexity.Graph) (U : List ℕ) (a b : ℕ) :
    clusterCands G U a b =
      let rem := G.distinctVertices.filter fun v => decide (v ∉ U)
      if distNat G a b == 2 then
        (rem.filter fun x => G.adjBool a x && G.adjBool x b).map fun x => [x]
      else if distNat G a b == 3 then
        rem.flatMap fun x =>
          (rem.filter fun y => G.adjBool a x && G.adjBool x y && G.adjBool y b).map fun y => [x, y]
      else [] := by rfl

/-- Equation lemma for `clusterFilterK1`. -/
theorem clusterFilterK1_eq (G : Cslib.Complexity.Graph) (k : ℕ) (U L R₁ R₂ : List ℕ)
    (cands : List (List ℕ)) :
    clusterFilterK1 G k U L R₁ R₂ cands =
      if decide (k = 1) then
        let rem := G.distinctVertices.filter fun v => decide (v ∉ U)
        let d2 := rem.filter fun z => decide (clusterDeltaNat G L R₁ R₂ z = 2)
        cands.filter fun seg =>
          d2.all fun z => !(cands.any (hitsClosedNbhd G z)) || hitsClosedNbhd G z seg
      else cands := by rfl

/-- Equation lemma for `shortPrefixes`. -/
theorem shortPrefixes_eq (G : Cslib.Complexity.Graph) (U : List ℕ) (s : ℕ) :
    shortPrefixes G U s =
      let rem := G.distinctVertices.filter fun v => decide (v ∉ U)
      [[]] ++
      (rem.filter fun x => G.adjBool x s).map (fun x => [x]) ++
      (rem.filter fun y => G.adjBool y s).flatMap fun y =>
        (rem.filter fun x => G.adjBool x y && !G.adjBool x s).map fun x => [x, y] := by rfl

/-- Equation lemma for `shortSuffixes`. -/
theorem shortSuffixes_eq (G : Cslib.Complexity.Graph) (U : List ℕ) (t : ℕ) :
    shortSuffixes G U t =
      let rem := G.distinctVertices.filter fun v => decide (v ∉ U)
      [[]] ++
      (rem.filter fun x => G.adjBool t x).map (fun x => [x]) ++
      (rem.filter fun x => G.adjBool t x).flatMap fun x =>
        (rem.filter fun y => G.adjBool x y && !G.adjBool t y).map fun y => [x, y] := by rfl

/-- Equation lemma for `clusterCheckPreSuf`. -/
theorem clusterCheckPreSuf_eq (G : Cslib.Complexity.Graph) (k : ℕ) (U L R₁ R₂ π : List ℕ)
    (N : ℕ) (pre suf : List ℕ) :
    clusterCheckPreSuf G k U L R₁ R₂ π N pre suf =
      let s := π.headD 0
      let t := π.reverse.headD 0
      let start := (pre ++ [s]).headD 0
      let finish := ([t] ++ suf).reverse.headD 0
      let lenOk := decide (pre.length + distNat G s t + suf.length = distNat G start finish)
      let activePairs := (π.zip π.tail).filter fun pq => decide (2 ≤ distNat G pq.1 pq.2)
      let rem := G.distinctVertices.filter fun v => decide (v ∉ U)
      let d2 := rem.filter fun z => decide (clusterDeltaNat G L R₁ R₂ z = 2)
      let deltaOk :=
        if decide (k = 1) then
          (U.all fun u => decide (clusterDeltaNat G L R₁ R₂ u ≤ 1)) &&
          (rem.all fun u => decide (clusterDeltaNat G L R₁ R₂ u ≤ 2))
        else G.distinctVertices.all fun u => decide (clusterDeltaNat G L R₁ R₂ u ≤ k)
      let k1Ok := !decide (k = 1) || d2.all fun z =>
        hitsClosedNbhd G z (pre ++ suf) ||
          activePairs.any fun pq =>
            let fc := clusterFilterK1 G k U L R₁ R₂ (clusterCands G U pq.1 pq.2)
            !fc.isEmpty && fc.all (hitsClosedNbhd G z)
      let reqs :=
        (R₁.filter fun r =>
          decide (1 < minDistList G r L) && !((pre ++ suf).any fun w => G.adjBool w r)) ++
        (R₂.filter fun r =>
          decide (2 < minDistList G r L) && !((pre ++ suf).any fun w => decide (distNat G w r ≤ 2)))
      let groups := activePairs.map fun pq =>
        (clusterFilterK1 G k U L R₁ R₂ (clusterCands G U pq.1 pq.2)).map fun seg =>
          (R₁.filter fun r => seg.any fun w => G.adjBool w r) ++
          (R₂.filter fun r => seg.any fun w => decide (distNat G w r ≤ 2))
      lenOk && deltaOk && k1Ok && cscBoolOfPad ⟨reqs, groups⟩ N := by rfl

/-- Equation lemma for `clusterCheckMask`. -/
theorem clusterCheckMask_eq (q : MESPInstance × List ℕ) (m N : ℕ) :
    clusterCheckMask q m N =
      let G := q.1.graph; let k := q.1.target; let U := q.2
      let vs := G.distinctVertices; let n := vs.length
      if !connectedBool G then false
      else if decide (n ≤ 1) then true
      else if decide (k = 0) then
        vs.any fun s => vs.any fun t => decide (distNat G s t = n - 1)
      else if U.isEmpty then
        vs.any fun s => vs.any fun t => isMESPPathBool G k (if s == t then [s] else [s, t])
      else
        let L := ((U.zipIdx).filter fun p => !m.testBit (2 * p.2) && !m.testBit (2 * p.2 + 1)).map
          Prod.fst
        let R₁ := ((U.zipIdx).filter fun p => m.testBit (2 * p.2) && !m.testBit (2 * p.2 + 1)).map
          Prod.fst
        let R₂ := ((U.zipIdx).filter fun p => !m.testBit (2 * p.2) && m.testBit (2 * p.2 + 1)).map
          Prod.fst
        if L.isEmpty then false
        else L.any fun s =>
          let π := (List.range n).flatMap fun d => L.filter fun v => decide (distNat G s v = d)
          let t := π.reverse.headD 0
          let sumD := ((π.zip π.tail).map fun pq => distNat G pq.1 pq.2).foldl (· + ·) 0
          let piOk := decide (π.length = L.length) && decide (π.headD 0 = s) &&
            decide (sumD = distNat G s t) &&
            (π.zip π.tail).all fun pq =>
              let d := distNat G pq.1 pq.2
              decide (1 ≤ d) && decide (d ≤ 3)
          piOk &&
            (shortPrefixes G U s).any fun pre =>
              (shortSuffixes G U t).any fun suf =>
                clusterCheckPreSuf G k U L R₁ R₂ π N pre suf := by rfl

/-! ### 2. Distance-Estimator Correspondence -/

private lemma enat_cast_min (a b : ℕ) :
    ((min a b : ℕ) : ℕ∞) = min (a : ℕ∞) (b : ℕ∞) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (Nat.cast_le.mpr h)]
  · rw [min_eq_right h, min_eq_right (Nat.cast_le.mpr h)]

private lemma enat_min_add_right (a b c : ℕ∞) :
    min a b + c = min (a + c) (b + c) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (add_le_add h le_rfl)]
  · rw [min_eq_right h, min_eq_right (add_le_add h le_rfl)]

private lemma minDistList_eq {G : Cslib.Complexity.Graph} (hConn : G.induced.Connected)
    {u : ℕ} (hu : u ∈ G.vertices) {S : List ℕ} (hS : ∀ v ∈ S, v ∈ G.vertices) :
    ((minDistList G u S : ℕ) : ℕ∞) =
      min ((G.distinctVertices.length + 1 : ℕ) : ℕ∞)
        (edistSet G.induced ⟨u, hu⟩ {x | x.1 ∈ S}) := by
  unfold minDistList
  suffices ∀ (l : List ℕ) (init : ℕ), (∀ v ∈ l, v ∈ G.vertices) →
      ((l.foldl (fun acc v => min acc (distNat G u v)) init : ℕ) : ℕ∞) =
        min (init : ℕ∞) (edistSet G.induced ⟨u, hu⟩ {x | x.1 ∈ l}) from
    this S (G.distinctVertices.length + 1) hS
  intro l; induction l with
  | nil => intro init _; rw [show {x : {v // v ∈ G.vertices} | x.1 ∈ ([] : List ℕ)} =
    ∅ by ext; simp, edistSet_empty]; simp
  | cons v l ih =>
    intro init hl
    have hv := hl v List.mem_cons_self
    rw [List.foldl_cons, ih _ (fun w hw => hl w (List.mem_cons_of_mem _ hw))]
    have hdist : ((distNat G u v : ℕ) : ℕ∞) = G.induced.edist ⟨u, hu⟩ ⟨v, hv⟩ := by
      rw [distNat_eq_dist hu hv (hConn ⟨u, hu⟩ ⟨v, hv⟩),
        ← SimpleGraph.Reachable.coe_dist_eq_edist (hConn ⟨u, hu⟩ ⟨v, hv⟩)]
    have hed : edistSet G.induced ⟨u, hu⟩ {x | x.1 ∈ v :: l} =
        min (G.induced.edist ⟨u, hu⟩ ⟨v, hv⟩) (edistSet G.induced ⟨u, hu⟩ {x | x.1 ∈ l}) := by
      simp only [edistSet_eq_iInf]
      refine le_antisymm
        (le_min (biInf_le (fun x => G.induced.edist ⟨u, hu⟩ x) (by simp))
          (le_iInf fun x => le_iInf fun hx =>
            biInf_le (fun y => G.induced.edist ⟨u, hu⟩ y) (List.mem_cons_of_mem _ hx)))
        (le_iInf fun x => le_iInf fun hx => ?_)
      rcases List.mem_cons.mp hx with hxv | hxl
      · rw [show x = ⟨v, hv⟩ from Subtype.ext hxv]; exact min_le_left _ _
      · exact (min_le_right _ _).trans (biInf_le (fun y => G.induced.edist ⟨u, hu⟩ y) hxl)
    rw [hed, ← hdist, enat_cast_min, min_assoc]

/-- Vertex count equality `Fintype.card {z // z ∈ G.vertices} = G.distinctVertices.length`. -/
theorem card_vertices_eq (G : Cslib.Complexity.Graph) :
    Fintype.card {z // z ∈ G.vertices} = G.distinctVertices.length := by
  rw [← List.toFinset_card_of_nodup G.nodup_distinctVertices]
  exact Finset.card_bij (fun z _ => z.1) (fun z _ => List.mem_toFinset.mpr
    (Graph.mem_distinctVertices.mpr z.2)) (fun _ _ _ _ h => Subtype.ext h)
    (fun w hw => ⟨⟨w, Graph.mem_distinctVertices.mp (List.mem_toFinset.mp hw)⟩,
      Finset.mem_univ _, rfl⟩)

/-- Exact correspondence between `minDistList` and `edistSet` when `S ≠ []`. -/
theorem minDistList_eq_edistSet {G : Cslib.Complexity.Graph} (hConn : G.induced.Connected)
    {u : ℕ} (hu : u ∈ G.vertices) {S : List ℕ} (hS : ∀ v ∈ S, v ∈ G.vertices) (hne : S ≠ []) :
    ((minDistList G u S : ℕ) : ℕ∞) = edistSet G.induced ⟨u, hu⟩ {x | x.1 ∈ S} := by
  rw [minDistList_eq hConn hu hS]
  refine min_eq_right ?_
  cases hS' : S with
  | nil => exact (hne hS').elim
  | cons v _ =>
    have hv := hS v (hS' ▸ List.mem_cons_self)
    rw [edistSet_eq_iInf]
    refine (biInf_le (fun x => G.induced.edist ⟨u, hu⟩ x)
      (show (⟨v, hv⟩ : {z // z ∈ G.vertices}) ∈ {x | x.1 ∈ v :: _} by simp)).trans ?_
    rw [← SimpleGraph.Reachable.coe_dist_eq_edist (hConn ⟨u, hu⟩ ⟨v, hv⟩)]
    obtain ⟨p, hp⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (hConn ⟨u, hu⟩ ⟨v, hv⟩)
    have hc := List.Nodup.length_le_card (isShortestPath_iff.mpr hp).isPath.support_nodup
    rw [Walk.length_support, card_vertices_eq] at hc
    exact_mod_cast (by omega : G.induced.dist ⟨u, hu⟩ ⟨v, hv⟩ ≤ G.distinctVertices.length + 1)

/-- Exact correspondence between `clusterDeltaNat` and `clusterDelta` when `L ≠ []`. -/
theorem clusterDeltaNat_eq {G : Cslib.Complexity.Graph} (hConn : G.induced.Connected)
    {L R₁ R₂ : List ℕ} (hL : ∀ v ∈ L, v ∈ G.vertices) (hR1 : ∀ v ∈ R₁, v ∈ G.vertices)
    (hR2 : ∀ v ∈ R₂, v ∈ G.vertices) (hLne : L ≠ []) {u : ℕ} (hu : u ∈ G.vertices) :
    ((clusterDeltaNat G L R₁ R₂ u : ℕ) : ℕ∞) =
      clusterDelta G.induced {x | x.1 ∈ L} {x | x.1 ∈ R₁} {x | x.1 ∈ R₂} ⟨u, hu⟩ := by
  unfold clusterDeltaNat; rw [clusterDelta_eq]
  simp only [enat_cast_min, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  rw [minDistList_eq_edistSet hConn hu hL hLne, minDistList_eq hConn hu hR1,
    minDistList_eq hConn hu hR2]
  have hLle : edistSet G.induced ⟨u, hu⟩ {x | x.1 ∈ L} ≤ (G.distinctVertices.length : ℕ∞) := by
    cases hL' : L with
    | nil => exact (hLne hL').elim
    | cons v _ =>
      have hv := hL v (hL' ▸ List.mem_cons_self)
      rw [edistSet_eq_iInf]
      refine (biInf_le (fun x => G.induced.edist ⟨u, hu⟩ x)
        (show (⟨v, hv⟩ : {z // z ∈ G.vertices}) ∈ {x | x.1 ∈ v :: _} by simp)).trans ?_
      rw [← SimpleGraph.Reachable.coe_dist_eq_edist (hConn ⟨u, hu⟩ ⟨v, hv⟩)]
      obtain ⟨p, hp⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (hConn ⟨u, hu⟩ ⟨v, hv⟩)
      have hc := List.Nodup.length_le_card (isShortestPath_iff.mpr hp).isPath.support_nodup
      rw [Walk.length_support, card_vertices_eq] at hc
      exact_mod_cast (by omega : G.induced.dist ⟨u, hu⟩ ⟨v, hv⟩ ≤ G.distinctVertices.length)
  have h1 : min ((G.distinctVertices.length +
    1 : ℕ) : ℕ∞) (edistSet G.induced ⟨u, hu⟩ {x | x.1 ∈ R₁}) + 1 =
      min ((G.distinctVertices.length + 2 : ℕ) : ℕ∞) (edistSet G.induced ⟨u, hu⟩ {x | x.1 ∈ R₁} +
        1) := by
    rw [enat_min_add_right]; congr 1
  have h2 : min ((G.distinctVertices.length +
    1 : ℕ) : ℕ∞) (edistSet G.induced ⟨u, hu⟩ {x | x.1 ∈ R₂}) + 2 =
      min ((G.distinctVertices.length + 3 : ℕ) : ℕ∞) (edistSet G.induced ⟨u, hu⟩ {x | x.1 ∈ R₂} +
        2) := by
    rw [enat_min_add_right]; congr 1
  rw [h1, h2]
  have ha : edistSet G.induced ⟨u, hu⟩ {x | x.1 ∈ L} ≤ (G.distinctVertices.length + 2 : ℕ) :=
    hLle.trans (by exact_mod_cast (by omega : G.distinctVertices.length ≤
      G.distinctVertices.length + 2))
  have hb : edistSet G.induced ⟨u, hu⟩ {x | x.1 ∈ L} ≤ (G.distinctVertices.length + 3 : ℕ) :=
    hLle.trans (by exact_mod_cast (by omega : G.distinctVertices.length ≤
      G.distinctVertices.length + 3))
  refine le_antisymm
    (le_min (min_le_left _ _) (le_min
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
    (le_min (min_le_left _ _) (le_min
      (le_min ((min_le_left _ _).trans ha) ((min_le_right _ _).trans (min_le_left _ _)))
      (le_min ((min_le_left _ _).trans hb) ((min_le_right _ _).trans (min_le_right _ _)))))


end Papers.arxiv_2008_07898
