module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avraham N. Trahtman, "Some new Features and
   Algorithms for the Study of DFA", arXiv:2011.05575, https://arxiv.org/abs/2011.05575.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05575.Defs
public import CslibFrontier.Algorithms.WordRAM.DFS.Programs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Level Circular Digraph Layout Specification (Section 4)

This module defines the discrete and 2D Euclidean two-level circular SCC layout of Section 4 of
Trahtman (arXiv:2011.05575, `main.tex:292-392`), together with bridges from both complete DFAs
(`Cslib.FLTS`) and non-complete DFAs (`PartialDFA`) to `Cslib.Algorithms.WordRAM.DFS.Graph`.

The linear-time and linear-space Word-RAM implementation and proof of Lemma 1 are
given in `Papers.arxiv_2011_05575.Visualization`.

## Main definitions

- `PartialDFA.toDFSGraph`, `fltsToDFSGraph`: CSR graph representations accepting arbitrary
  complete or non-complete deterministic finite automata (`main.tex:389-391`).
- `visCompIdx`, `visSCCSize`, `visLocalIdx`, `visSCCRank`, `visOuterIdx`, `visEdgeShift`,
  `visEdgeMult`, `visualizationWords`: discrete layout coordinates (size-ordered outer-circle SCC
  ranks, intra-SCC circular slots, SCC sizes, and loop/parallel-edge shift offsets).
- `twoLevelCircularLayout`: 2D Euclidean vertex coordinates placing SCC circles on an outer circle
  in nondecreasing size order and each SCC's vertices on its inner circle (`main.tex:319-326`,
  `359-374`).

## Main results

- `visOuterIdx_eq_iff`: two vertices share an outer-circle SCC iff they are strongly connected.
- `visSCCSize_le_of_visOuterIdx_lt`: outer-circle SCCs are ordered by nondecreasing size.
- `visLocalIdx_lt_visCompSize`, `visLocalIdx_inj_on_scc`: vertices of each SCC occupy distinct
  slots on its inner circle.
- `visEdgeShift_lt_visEdgeMult`, `visEdgeShift_strictMono_same_target`: parallel edges and
  self-loops from the same origin receive distinct shift offsets.
- `twoLevelCircularLayout_injective`: distinct vertices receive distinct 2D coordinates.
- `twoLevelCircularLayout_sameSCC_sqDist_le`, `twoLevelCircularLayout_diffSCC_sqDist_gt`: every
  inter-SCC pair is strictly farther apart than every intra-SCC pair (`main.tex:364-373`).
-/

public section

namespace Papers.arxiv_2011_05575

open Cslib.Algorithms.Lean.DFS
open Cslib.Algorithms.WordRAM.DFS

/-! ### Bridges from complete and partial DFAs to CSR graphs (`main.tex:389-391`) -/

/-- Transition graph of a partial (possibly non-complete) DFA on `Fin n` over alphabet `Fin d` as a
`Cslib.Algorithms.WordRAM.DFS.Graph` (recording defined transitions in letter order so edge color
is recovered from its letter index without text labels, `main.tex:375-378, 389-391`). -/
@[expose] def PartialDFA.toDFSGraph {n d : ℕ} (M : PartialDFA (Fin n) (Fin d)) : Graph where
  n := n
  adj u := (List.finRange d).filterMap fun a => M.step u a

/-- Transition graph of a complete DFA (`Cslib.FLTS`) on `Fin n` over alphabet `Fin d` as a
`Cslib.Algorithms.WordRAM.DFS.Graph`. -/
@[expose] def fltsToDFSGraph {n d : ℕ} (A : Cslib.FLTS (Fin n) (Fin d)) : Graph where
  n := n
  adj u := (List.finRange d).map fun a => A.tr u a

theorem fltsToDFSGraph_eq_ofFLTS {n d : ℕ} (A : Cslib.FLTS (Fin n) (Fin d)) :
    (PartialDFA.ofFLTS A).toDFSGraph = fltsToDFSGraph A := by
  unfold PartialDFA.toDFSGraph fltsToDFSGraph
  congr 1
  funext u
  simp [PartialDFA.ofFLTS_step]

theorem csrOffset_add_lt_m (G : Graph) (u : Fin G.n) {j : ℕ} (hj : j < (G.adj u).length) :
    csrOffset G.adj u.val + j < G.m := by
  have h1 := csrOffset_succ G.adj u.isLt
  simp only [Fin.eta] at h1
  have h2 := csrOffset_mono G.adj (by omega : u.val + 1 ≤ G.n)
  unfold Graph.m; omega

theorem PartialDFA.toDFSGraph_m_le {n d : ℕ} (M : PartialDFA (Fin n) (Fin d)) :
    M.toDFSGraph.m ≤ n * d := by
  have hle : ∀ u : Fin M.toDFSGraph.n, (M.toDFSGraph.adj u).length ≤ d := fun u => by
    unfold PartialDFA.toDFSGraph
    calc ((List.finRange d).filterMap fun a => M.step u a).length
        ≤ (List.finRange d).length := List.length_filterMap_le _ _
      _ = d := List.length_finRange
  have hn : M.toDFSGraph.n = n := rfl
  have hsum : ∀ k ≤ n, csrOffset M.toDFSGraph.adj k ≤ k * d := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [csrOffset_succ M.toDFSGraph.adj (by omega)]
      have h1 := ih (by omega)
      have h2 := hle ⟨k, by omega⟩
      have hmul : (k + 1) * d = k * d + d := by ring
      omega
  exact hsum n le_rfl

theorem fltsToDFSGraph_m {n d : ℕ} (A : Cslib.FLTS (Fin n) (Fin d)) :
    (fltsToDFSGraph A).m = n * d := by
  have hn : (fltsToDFSGraph A).n = n := rfl
  have hsum : ∀ k ≤ n, csrOffset (fltsToDFSGraph A).adj k = k * d := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [csrOffset_succ (fltsToDFSGraph A).adj (by omega), ih (by omega)]
      have hlen : ((fltsToDFSGraph A).adj ⟨k, by omega⟩).length = d := by
        simp [fltsToDFSGraph]
      rw [hlen]
      ring
  exact hsum n le_rfl

/-! ### Discrete two-level circular layout specification -/

/-- Kosaraju SCC component index of vertex `u` in `G`. -/
@[expose] def visCompIdx (G : Graph) (u : Fin G.n) : ℕ :=
  indexComponents (sccs G.adj (List.finRange G.n)) u

/-- Number of strongly connected components of `G`. -/
@[expose] def visNumSCCs (G : Graph) : ℕ :=
  (sccs G.adj (List.finRange G.n)).length

/-- Number of vertices in SCC component `c` (`0` if `c ≥ visNumSCCs G`). -/
@[expose] def visSCCSize (G : Graph) (c : ℕ) : ℕ :=
  ((List.finRange G.n).filter fun u => decide (visCompIdx G u = c)).length

/-- Intra-SCC circular index `0, …, visSCCSize G (visCompIdx G u) - 1` of vertex `u`
(`main.tex:361`). -/
@[expose] def visLocalIdx (G : Graph) (u : Fin G.n) : ℕ :=
  (((List.finRange G.n).take u.val).filter fun v => decide (visCompIdx G v = visCompIdx G u)).length

/-- Counting-sort bucket count: number of nonempty SCCs of size `s`. -/
@[expose] def visSizeBucket (G : Graph) (s : ℕ) : ℕ :=
  ((List.range G.n).filter fun c => decide (0 < visSCCSize G c ∧ visSCCSize G c = s)).length

/-- Counting-sort bucket start offset: number of nonempty SCCs of size strictly less than `s`. -/
@[expose] def visSizeStart (G : Graph) (s : ℕ) : ℕ :=
  ((List.range s).map (visSizeBucket G)).sum

/-- Size-sorted outer-circle rank of SCC component `c` (`main.tex:359-360`): SCCs are ordered by
nondecreasing size, breaking ties by Kosaraju component index. -/
@[expose] def visSCCRank (G : Graph) (c : ℕ) : ℕ :=
  if 0 < visSCCSize G c then
    visSizeStart G (visSCCSize G c) +
      ((List.range c).filter fun c' =>
        decide (0 < visSCCSize G c' ∧ visSCCSize G c' = visSCCSize G c)).length
  else
    0

/-- Outer-circle SCC rank assigned to vertex `u`. -/
@[expose] def visOuterIdx (G : Graph) (u : Fin G.n) : ℕ :=
  visSCCRank G (visCompIdx G u)

/-- Size of the SCC containing vertex `u`. -/
@[expose] def visCompSize (G : Graph) (u : Fin G.n) : ℕ :=
  visSCCSize G (visCompIdx G u)

/-- Zero-based shift index of the `k`-th outgoing edge of vertex `u` among all edges from `u` to
the same target `(G.adj u)[k]` (covering both self-loops and parallel edges, `main.tex:380-382`). -/
@[expose] def visEdgeShift (G : Graph) (u : Fin G.n) (k : ℕ) (hk : k < (G.adj u).length) : ℕ :=
  ((G.adj u).take k).count ((G.adj u)[k])

/-- Total multiplicity of outgoing edges from `u` to `(G.adj u)[k]` (`main.tex:380-382`). -/
@[expose] def visEdgeMult (G : Graph) (u : Fin G.n) (k : ℕ) (hk : k < (G.adj u).length) : ℕ :=
  (G.adj u).count ((G.adj u)[k])

/-- Concatenated edge shift offsets in CSR edge order (`m` words). -/
def visEdgeShiftWords (G : Graph) : List ℕ :=
  (List.finRange G.n).flatMap fun u =>
    (List.finRange (G.adj u).length).map fun k => visEdgeShift G u k.val k.isLt

/-- Concatenated edge multiplicities in CSR edge order (`m` words). -/
def visEdgeMultWords (G : Graph) : List ℕ :=
  (List.finRange G.n).flatMap fun u =>
    (List.finRange (G.adj u).length).map fun k => visEdgeMult G u k.val k.isLt

/-- Full discrete layout output computed by the Section 4 Word-RAM visualization algorithm:
`outerIdx[0..n) ++ localIdx[0..n) ++ compSize[0..n) ++ edgeShift[0..m) ++ edgeMult[0..m)`
(`3 * n + 2 * m` words). -/
def visualizationWords (G : Graph) : List ℕ :=
  (List.finRange G.n).map (visOuterIdx G) ++
  (List.finRange G.n).map (visLocalIdx G) ++
  (List.finRange G.n).map (visCompSize G) ++
  visEdgeShiftWords G ++
  visEdgeMultWords G

/-! ### Mathematical properties of the discrete layout -/

theorem visCompIdx_lt_numSCCs (G : Graph) (u : Fin G.n) :
    visCompIdx G u < visNumSCCs G :=
  (isSCCCondensation_sccs (adj := G.adj) List.mem_finRange).indexComponents_lt u

theorem visNumSCCs_le_n (G : Graph) : visNumSCCs G ≤ G.n := by
  simpa [visNumSCCs] using
    (isSCCCondensation_sccs (adj := G.adj) List.mem_finRange).length_le_card

theorem visCompIdx_lt_n (G : Graph) (u : Fin G.n) : visCompIdx G u < G.n :=
  lt_of_lt_of_le (visCompIdx_lt_numSCCs G u) (visNumSCCs_le_n G)

theorem visCompIdx_eq_iff (G : Graph) (u v : Fin G.n) :
    visCompIdx G u = visCompIdx G v ↔ StronglyConnected G.adj u v :=
  (isSCCCondensation_sccs (adj := G.adj) List.mem_finRange).indexComponents_eq_iff u v

theorem visSCCSize_pos_iff (G : Graph) (c : ℕ) :
    0 < visSCCSize G c ↔ c < visNumSCCs G := by
  have hcond := isSCCCondensation_sccs (adj := G.adj) (vs := List.finRange G.n) List.mem_finRange
  unfold visSCCSize
  rw [List.length_pos_iff_exists_mem]
  constructor
  · rintro ⟨u, hu⟩
    simp only [List.mem_filter, decide_eq_true_eq] at hu
    rw [← hu.2]
    exact visCompIdx_lt_numSCCs G u
  · intro hc
    have hne : (sccs G.adj (List.finRange G.n))[c] ≠ [] :=
      hcond.ne_nil _ (List.getElem_mem hc)
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hne
    refine ⟨u, List.mem_filter.mpr ⟨List.mem_finRange u, decide_eq_true ?_⟩⟩
    exact indexComponents_eq_of_mem hcond.nodup_flatten hc hu

theorem visSCCSize_le_n (G : Graph) (c : ℕ) : visSCCSize G c ≤ G.n := by
  unfold visSCCSize
  calc ((List.finRange G.n).filter _).length ≤ (List.finRange G.n).length :=
        List.length_filter_le _ _
    _ = G.n := List.length_finRange

theorem visCompSize_pos (G : Graph) (u : Fin G.n) : 0 < visCompSize G u :=
  (visSCCSize_pos_iff G (visCompIdx G u)).mpr (visCompIdx_lt_numSCCs G u)

theorem visCompSize_le_n (G : Graph) (u : Fin G.n) : visCompSize G u ≤ G.n :=
  visSCCSize_le_n G (visCompIdx G u)

private theorem length_filter_take_lt_of_mem {α : Type*} (p : α → Bool) (l : List α)
    {k : ℕ} (hk : k < l.length) (hp : p l[k] = true) :
    ((l.take k).filter p).length < (l.filter p).length := by
  have hsplit : l = l.take k ++ l[k] :: l.drop (k + 1) := by
    conv_lhs => rw [← List.take_append_drop k l]
    rw [List.drop_eq_getElem_cons hk]
  conv_rhs => rw [hsplit, List.filter_append, List.filter_cons, hp]
  simp only [↓reduceIte, List.length_append, List.length_cons]
  omega

private theorem length_filter_take_mono {α : Type*} (p : α → Bool) (l : List α)
    {a b : ℕ} (hab : a ≤ b) :
    ((l.take a).filter p).length ≤ ((l.take b).filter p).length := by
  have htake : l.take a = (l.take b).take a := by
    rw [List.take_take, Nat.min_eq_left hab]
  rw [htake]
  have hsplit := (List.take_append_drop a (l.take b)).symm
  conv_rhs => rw [hsplit, List.filter_append, List.length_append]
  omega

theorem visLocalIdx_lt_visCompSize (G : Graph) (u : Fin G.n) :
    visLocalIdx G u < visCompSize G u := by
  unfold visLocalIdx visCompSize visSCCSize
  have hu : u.val < (List.finRange G.n).length := by simp
  have hp : decide (visCompIdx G (List.finRange G.n)[u.val] = visCompIdx G u) = true := by
    simp
  exact length_filter_take_lt_of_mem _ (List.finRange G.n) hu hp

theorem visLocalIdx_strictMono_on_scc (G : Graph) {u v : Fin G.n}
    (hcomp : visCompIdx G u = visCompIdx G v) (hlt : u.val < v.val) :
    visLocalIdx G u < visLocalIdx G v := by
  unfold visLocalIdx
  rw [hcomp]
  let l := (List.finRange G.n).take v.val
  have hu_lt : u.val < l.length := by
    simp only [l, List.length_take, List.length_finRange]
    omega
  have htake_u : (List.finRange G.n).take u.val = l.take u.val := by
    simp only [l, List.take_take, Nat.min_eq_left (le_of_lt hlt)]
  have hp : decide (visCompIdx G l[u.val] = visCompIdx G v) = true := by
    simp [l, hcomp]
  rw [htake_u]
  exact length_filter_take_lt_of_mem _ l hu_lt hp

theorem visLocalIdx_inj_on_scc (G : Graph) {u v : Fin G.n}
    (hcomp : visCompIdx G u = visCompIdx G v) (hloc : visLocalIdx G u = visLocalIdx G v) :
    u = v := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · exact absurd hloc (ne_of_lt (visLocalIdx_strictMono_on_scc G hcomp hlt))
  · exact absurd hloc.symm (ne_of_lt (visLocalIdx_strictMono_on_scc G hcomp.symm hgt))

theorem visSizeStart_zero (G : Graph) : visSizeStart G 0 = 0 := rfl

theorem visSizeStart_succ (G : Graph) (s : ℕ) :
    visSizeStart G (s + 1) = visSizeStart G s + visSizeBucket G s := by
  simp [visSizeStart, List.range_succ]

theorem visSCCSize_eq_filter_length (G : Graph) (c : ℕ) :
    visSCCSize G c = ((List.finRange G.n).filter fun v => decide (visCompIdx G v = c)).length :=
  rfl

theorem visLocalIdx_eq_take_filter_length (G : Graph) (u : Fin G.n) :
    visLocalIdx G u =
      (((List.finRange G.n).take u.val).filter
        fun v => decide (visCompIdx G v = visCompIdx G u)).length :=
  rfl

theorem visSCCRank_of_pos (G : Graph) {c : ℕ} (hpos : 0 < visSCCSize G c) :
    visSCCRank G c = visSizeStart G (visSCCSize G c) +
      ((List.range c).filter fun c' =>
        decide (0 < visSCCSize G c' ∧ visSCCSize G c' = visSCCSize G c)).length := by
  unfold visSCCRank
  simp only [hpos, ↓reduceIte]

theorem visEdgeShift_eq_take_count (G : Graph) (u : Fin G.n) {k : ℕ}
    (hk : k < (G.adj u).length) :
    visEdgeShift G u k hk = ((G.adj u).take k).count ((G.adj u)[k]) :=
  rfl

theorem visSizeStart_mono (G : Graph) {a b : ℕ} (hab : a ≤ b) :
    visSizeStart G a ≤ visSizeStart G b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, visSizeStart_succ]
    omega

theorem visSizeStart_n_succ (G : Graph) : visSizeStart G (G.n + 1) = visNumSCCs G := by
  -- Every component `c < visNumSCCs G` falls in a unique size bucket `s ∈ 0..G.n`.
  have hsum : ∀ k ≤ G.n + 1,
      visSizeStart G k =
        ((List.range G.n).filter fun c =>
          decide (0 < visSCCSize G c ∧ visSCCSize G c < k)).length := by
    intro k hk
    induction k with
    | zero => simp [visSizeStart]
    | succ k ih =>
      rw [visSizeStart_succ, ih (by omega)]
      unfold visSizeBucket
      clear ih hk
      induction (List.range G.n) with
      | nil => simp
      | cons c cs ihc =>
        simp only [List.filter_cons]
        by_cases hpos : 0 < visSCCSize G c
        · by_cases hlt : visSCCSize G c < k
          · have h1 : decide (0 < visSCCSize G c ∧ visSCCSize G c < k) = true :=
              decide_eq_true ⟨hpos, hlt⟩
            have h2 : decide (0 < visSCCSize G c ∧ visSCCSize G c = k) = false :=
              decide_eq_false (by omega)
            have h3 : decide (0 < visSCCSize G c ∧ visSCCSize G c < k + 1) = true :=
              decide_eq_true ⟨hpos, by omega⟩
            simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, List.length_cons]
            omega
          · by_cases heq : visSCCSize G c = k
            · have h1 : decide (0 < visSCCSize G c ∧ visSCCSize G c < k) = false :=
                decide_eq_false (by omega)
              have h2 : decide (0 < visSCCSize G c ∧ visSCCSize G c = k) = true :=
                decide_eq_true ⟨hpos, heq⟩
              have h3 : decide (0 < visSCCSize G c ∧ visSCCSize G c < k + 1) = true :=
                decide_eq_true ⟨hpos, by omega⟩
              simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, List.length_cons]
              omega
            · have h1 : decide (0 < visSCCSize G c ∧ visSCCSize G c < k) = false :=
                decide_eq_false (by omega)
              have h2 : decide (0 < visSCCSize G c ∧ visSCCSize G c = k) = false :=
                decide_eq_false (by omega)
              have h3 : decide (0 < visSCCSize G c ∧ visSCCSize G c < k + 1) = false :=
                decide_eq_false (by omega)
              simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
              exact ihc
        · have h1 : decide (0 < visSCCSize G c ∧ visSCCSize G c < k) = false :=
            decide_eq_false (by omega)
          have h2 : decide (0 < visSCCSize G c ∧ visSCCSize G c = k) = false :=
            decide_eq_false (by omega)
          have h3 : decide (0 < visSCCSize G c ∧ visSCCSize G c < k + 1) = false :=
            decide_eq_false (by omega)
          simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
          exact ihc
  rw [hsum (G.n + 1) le_rfl]
  have hfilt : ((List.range G.n).filter fun c =>
      decide (0 < visSCCSize G c ∧ visSCCSize G c < G.n + 1)) =
      (List.range G.n).filter fun c => decide (c < visNumSCCs G) := by
    congr 1
    funext c
    simp only [decide_eq_decide]
    rw [visSCCSize_pos_iff]
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, Nat.lt_succ_of_le (visSCCSize_le_n G c)⟩
  rw [hfilt]
  have hnum_le := visNumSCCs_le_n G
  have htake : (List.range G.n).take (visNumSCCs G) = List.range (visNumSCCs G) := by
    rw [List.take_range, Nat.min_eq_left hnum_le]
  have hsplit : List.range G.n = List.range (visNumSCCs G) ++
      (List.range G.n).drop (visNumSCCs G) := by
    rw [← htake, List.take_append_drop]
  rw [hsplit, List.filter_append, List.length_append]
  have hleft : (List.range (visNumSCCs G)).filter (fun c => decide (c < visNumSCCs G)) =
      List.range (visNumSCCs G) :=
    List.filter_eq_self.mpr fun c hc => decide_eq_true (List.mem_range.mp hc)
  have hright : ((List.range G.n).drop (visNumSCCs G)).filter
      (fun c => decide (c < visNumSCCs G)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    simp only [List.getElem_drop, List.getElem_range, decide_eq_true_eq]
    omega
  rw [hleft, hright, List.length_range, List.length_nil, Nat.add_zero]

theorem visSCCRank_lt_of_size_lt (G : Graph) {c₁ c₂ : ℕ}
    (hc₁ : c₁ < visNumSCCs G) (hc₂ : c₂ < visNumSCCs G)
    (hlt : visSCCSize G c₁ < visSCCSize G c₂) :
    visSCCRank G c₁ < visSCCRank G c₂ := by
  have hpos₁ : 0 < visSCCSize G c₁ := (visSCCSize_pos_iff G c₁).mpr hc₁
  have hpos₂ : 0 < visSCCSize G c₂ := (visSCCSize_pos_iff G c₂).mpr hc₂
  have hc₁_lt : c₁ < G.n := lt_of_lt_of_le hc₁ (visNumSCCs_le_n G)
  unfold visSCCRank
  simp only [hpos₁, hpos₂, ↓reduceIte]
  have htake : List.range c₁ = (List.range G.n).take c₁ := by
    rw [List.take_range, Nat.min_eq_left (le_of_lt hc₁_lt)]
  have hmem_lt : ((List.range c₁).filter fun c' =>
      decide (0 < visSCCSize G c' ∧ visSCCSize G c' = visSCCSize G c₁)).length <
      visSizeBucket G (visSCCSize G c₁) := by
    unfold visSizeBucket
    rw [htake]
    have hc₁_len : c₁ < (List.range G.n).length := by simpa using hc₁_lt
    exact length_filter_take_lt_of_mem _ (List.range G.n) hc₁_len
      (by simp [hpos₁])
  have hmono : visSizeStart G (visSCCSize G c₁ + 1) ≤ visSizeStart G (visSCCSize G c₂) :=
    visSizeStart_mono G (Nat.succ_le_of_lt hlt)
  rw [visSizeStart_succ] at hmono
  omega

theorem visSCCRank_lt_of_size_eq (G : Graph) {c₁ c₂ : ℕ}
    (hc₁ : c₁ < visNumSCCs G) (hc₂ : c₂ < visNumSCCs G)
    (heq : visSCCSize G c₁ = visSCCSize G c₂) (hlt : c₁ < c₂) :
    visSCCRank G c₁ < visSCCRank G c₂ := by
  have hpos₁ : 0 < visSCCSize G c₁ := (visSCCSize_pos_iff G c₁).mpr hc₁
  have hpos₂ : 0 < visSCCSize G c₂ := (visSCCSize_pos_iff G c₂).mpr hc₂
  unfold visSCCRank
  simp only [hpos₂, ↓reduceIte, heq]
  have htake : List.range c₁ = (List.range c₂).take c₁ := by
    rw [List.take_range, Nat.min_eq_left (le_of_lt hlt)]
  rw [htake]
  have hc₁_len : c₁ < (List.range c₂).length := by simpa using hlt
  have hlt_filt := length_filter_take_lt_of_mem
    (fun c' => decide (0 < visSCCSize G c' ∧ visSCCSize G c' = visSCCSize G c₂))
    (List.range c₂) hc₁_len (by simp [hpos₂, heq])
  omega

theorem visSCCRank_lt_numSCCs (G : Graph) {c : ℕ} (hc : c < visNumSCCs G) :
    visSCCRank G c < visNumSCCs G := by
  have hpos : 0 < visSCCSize G c := (visSCCSize_pos_iff G c).mpr hc
  have hc_lt : c < G.n := lt_of_lt_of_le hc (visNumSCCs_le_n G)
  unfold visSCCRank
  simp only [hpos, ↓reduceIte]
  have htake : List.range c = (List.range G.n).take c := by
    rw [List.take_range, Nat.min_eq_left (le_of_lt hc_lt)]
  have hmem_lt : ((List.range c).filter fun c' =>
      decide (0 < visSCCSize G c' ∧ visSCCSize G c' = visSCCSize G c)).length <
      visSizeBucket G (visSCCSize G c) := by
    unfold visSizeBucket
    rw [htake]
    exact length_filter_take_lt_of_mem _ (List.range G.n) (by simpa using hc_lt) (by simp [hpos])
  have hle : visSizeStart G (visSCCSize G c + 1) ≤ visSizeStart G (G.n + 1) :=
    visSizeStart_mono G (Nat.add_le_add_right (visSCCSize_le_n G c) 1)
  rw [visSizeStart_succ, visSizeStart_n_succ] at hle
  omega

theorem visSCCRank_inj (G : Graph) {c₁ c₂ : ℕ} (hc₁ : c₁ < visNumSCCs G)
    (hc₂ : c₂ < visNumSCCs G) (hrank : visSCCRank G c₁ = visSCCRank G c₂) : c₁ = c₂ := by
  by_contra hne
  rcases lt_trichotomy (visSCCSize G c₁) (visSCCSize G c₂) with hlt | heq | hgt
  · exact absurd hrank (ne_of_lt (visSCCRank_lt_of_size_lt G hc₁ hc₂ hlt))
  · rcases Nat.lt_or_gt_of_ne hne with h1 | h2
    · exact absurd hrank (ne_of_lt (visSCCRank_lt_of_size_eq G hc₁ hc₂ heq h1))
    · exact absurd hrank.symm (ne_of_lt (visSCCRank_lt_of_size_eq G hc₂ hc₁ heq.symm h2))
  · exact absurd hrank.symm (ne_of_lt (visSCCRank_lt_of_size_lt G hc₂ hc₁ hgt))

/-- Two vertices receive the same outer-circle SCC index iff they are strongly connected
(`main.tex:354-362`). -/
theorem visOuterIdx_eq_iff (G : Graph) (u v : Fin G.n) :
    visOuterIdx G u = visOuterIdx G v ↔ StronglyConnected G.adj u v := by
  rw [← visCompIdx_eq_iff]
  constructor
  · exact visSCCRank_inj G (visCompIdx_lt_numSCCs G u) (visCompIdx_lt_numSCCs G v)
  · intro h; simp [visOuterIdx, h]

/-- Outer-circle SCCs are ordered in nondecreasing order of component size (`main.tex:359-360`). -/
theorem visCompSize_le_of_visOuterIdx_lt (G : Graph) {u v : Fin G.n}
    (hlt : visOuterIdx G u < visOuterIdx G v) :
    visCompSize G u ≤ visCompSize G v := by
  by_contra hgt
  push Not at hgt
  have := visSCCRank_lt_of_size_lt G (visCompIdx_lt_numSCCs G v) (visCompIdx_lt_numSCCs G u) hgt
  unfold visOuterIdx at hlt
  omega

theorem visOuterIdx_lt_numSCCs (G : Graph) (u : Fin G.n) :
    visOuterIdx G u < visNumSCCs G :=
  visSCCRank_lt_numSCCs G (visCompIdx_lt_numSCCs G u)

/-- Every outgoing edge's shift offset is strictly less than the multiplicity of edges with the
same endpoints (`main.tex:380-382`). -/
theorem visEdgeShift_lt_visEdgeMult (G : Graph) (u : Fin G.n) {k : ℕ} (hk : k < (G.adj u).length) :
    visEdgeShift G u k hk < visEdgeMult G u k hk := by
  unfold visEdgeShift visEdgeMult
  set v := (G.adj u)[k]
  have hsplit : G.adj u = (G.adj u).take k ++ v :: (G.adj u).drop (k + 1) := by
    conv_lhs => rw [← List.take_append_drop k (G.adj u)]
    rw [List.drop_eq_getElem_cons hk]
  conv_rhs => rw [hsplit]
  rw [List.count_append, List.count_cons_self]
  omega

/-- Parallel edges (and self-loops) sharing the same source `u` and target `v` receive strictly
increasing, distinct shift offsets (`main.tex:380-382`). -/
theorem visEdgeShift_strictMono_same_target (G : Graph) (u : Fin G.n) {k₁ k₂ : ℕ}
    (hk₁ : k₁ < (G.adj u).length) (hk₂ : k₂ < (G.adj u).length) (hlt : k₁ < k₂)
    (htgt : (G.adj u)[k₁] = (G.adj u)[k₂]) :
    visEdgeShift G u k₁ hk₁ < visEdgeShift G u k₂ hk₂ := by
  unfold visEdgeShift
  rw [htgt]
  set v := (G.adj u)[k₂]
  set pref := (G.adj u).take k₂
  have hk₁_lt : k₁ < pref.length := by
    simp only [pref, List.length_take]; omega
  have htake : (G.adj u).take k₁ = pref.take k₁ := by
    simp only [pref, List.take_take, Nat.min_eq_left (le_of_lt hlt)]
  have hget : pref[k₁] = v := by
    simp only [pref, v, List.getElem_take, htgt]
  rw [htake]
  have hsplit : pref = pref.take k₁ ++ v :: pref.drop (k₁ + 1) := by
    conv_lhs => rw [← List.take_append_drop k₁ pref]
    rw [List.drop_eq_getElem_cons hk₁_lt, hget]
  conv_rhs => rw [hsplit]
  rw [List.count_append, List.count_cons_self]
  omega

theorem length_visEdgeShiftWords (G : Graph) : (visEdgeShiftWords G).length = G.m := by
  have hsum : ∀ k ≤ G.n,
      (((List.finRange G.n).take k).flatMap fun u =>
        (List.finRange (G.adj u).length).map fun j => visEdgeShift G u j.val j.isLt).length =
        csrOffset G.adj k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_len : k < (List.finRange G.n).length := by simpa using hk
      rw [List.take_add_one, List.getElem?_eq_getElem hk_len, Option.toList_some,
        List.flatMap_append, List.length_append, ih (by omega), csrOffset_succ G.adj (by omega)]
      simp
  have h := hsum G.n le_rfl
  rwa [List.take_of_length_le (by simp)] at h

theorem length_visEdgeMultWords (G : Graph) : (visEdgeMultWords G).length = G.m := by
  have hsum : ∀ k ≤ G.n,
      (((List.finRange G.n).take k).flatMap fun u =>
        (List.finRange (G.adj u).length).map fun j => visEdgeMult G u j.val j.isLt).length =
        csrOffset G.adj k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_len : k < (List.finRange G.n).length := by simpa using hk
      rw [List.take_add_one, List.getElem?_eq_getElem hk_len, Option.toList_some,
        List.flatMap_append, List.length_append, ih (by omega), csrOffset_succ G.adj (by omega)]
      simp
  have h := hsum G.n le_rfl
  rwa [List.take_of_length_le (by simp)] at h

theorem length_visualizationWords (G : Graph) :
    (visualizationWords G).length = 3 * G.n + 2 * G.m := by
  simp only [visualizationWords, List.length_append, List.length_map, List.length_finRange,
    length_visEdgeShiftWords, length_visEdgeMultWords]
  omega

theorem getElem_visEdgeShiftWords (G : Graph) (u : Fin G.n) {k : ℕ} (hk : k < (G.adj u).length) :
    (visEdgeShiftWords G)[csrOffset G.adj u.val + k]'(by
      rw [length_visEdgeShiftWords]
      have h1 := csrOffset_succ G.adj u.isLt
      simp only [Fin.eta] at h1
      have h2 := csrOffset_mono G.adj (by omega : u.val + 1 ≤ G.n)
      unfold Graph.m; omega) = visEdgeShift G u k hk := by
  have hsplit : List.finRange G.n =
      (List.finRange G.n).take u.val ++ u :: (List.finRange G.n).drop (u.val + 1) := by
    conv_lhs => rw [← List.take_append_drop u.val (List.finRange G.n)]
    rw [List.drop_eq_getElem_cons (by simp)]
    simp
  have hlen_pref : (((List.finRange G.n).take u.val).flatMap fun v =>
      (List.finRange (G.adj v).length).map fun j => visEdgeShift G v j.val j.isLt).length =
      csrOffset G.adj u.val := by
    have hsum : ∀ r ≤ G.n,
        (((List.finRange G.n).take r).flatMap fun v =>
          (List.finRange (G.adj v).length).map fun j => visEdgeShift G v j.val j.isLt).length =
          csrOffset G.adj r := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hr), Option.toList_some,
          List.flatMap_append, List.length_append, ih (by omega), csrOffset_succ G.adj (by omega)]
        simp
    exact hsum u.val (le_of_lt u.isLt)
  have hopt : (visEdgeShiftWords G)[csrOffset G.adj u.val + k]? = some (visEdgeShift G u k hk) := by
    unfold visEdgeShiftWords
    rw [hsplit, List.flatMap_append, List.flatMap_cons,
      List.getElem?_append_right (by rw [hlen_pref]; omega), hlen_pref,
      Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa using hk)]
    simp [hk]
  exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hopt)

theorem getElem_visEdgeMultWords (G : Graph) (u : Fin G.n) {k : ℕ} (hk : k < (G.adj u).length) :
    (visEdgeMultWords G)[csrOffset G.adj u.val + k]'(by
      rw [length_visEdgeMultWords]
      have h1 := csrOffset_succ G.adj u.isLt
      simp only [Fin.eta] at h1
      have h2 := csrOffset_mono G.adj (by omega : u.val + 1 ≤ G.n)
      unfold Graph.m; omega) = visEdgeMult G u k hk := by
  have hsplit : List.finRange G.n =
      (List.finRange G.n).take u.val ++ u :: (List.finRange G.n).drop (u.val + 1) := by
    conv_lhs => rw [← List.take_append_drop u.val (List.finRange G.n)]
    rw [List.drop_eq_getElem_cons (by simp)]
    simp
  have hlen_pref : (((List.finRange G.n).take u.val).flatMap fun v =>
      (List.finRange (G.adj v).length).map fun j => visEdgeMult G v j.val j.isLt).length =
      csrOffset G.adj u.val := by
    have hsum : ∀ r ≤ G.n,
        (((List.finRange G.n).take r).flatMap fun v =>
          (List.finRange (G.adj v).length).map fun j => visEdgeMult G v j.val j.isLt).length =
          csrOffset G.adj r := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hr), Option.toList_some,
          List.flatMap_append, List.length_append, ih (by omega), csrOffset_succ G.adj (by omega)]
        simp
    exact hsum u.val (le_of_lt u.isLt)
  have hopt : (visEdgeMultWords G)[csrOffset G.adj u.val + k]? = some (visEdgeMult G u k hk) := by
    unfold visEdgeMultWords
    rw [hsplit, List.flatMap_append, List.flatMap_cons,
      List.getElem?_append_right (by rw [hlen_pref]; omega), hlen_pref,
      Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa using hk)]
    simp [hk]
  exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hopt)

theorem getElem_visualizationWords_outer (G : Graph) (u : Fin G.n) :
    (visualizationWords G)[u.val]'(by rw [length_visualizationWords]; omega) =
      visOuterIdx G u := by
  unfold visualizationWords
  simp only [List.append_assoc]
  rw [List.getElem_append_left (by simp)]
  simp

theorem getElem_visualizationWords_inner (G : Graph) (u : Fin G.n) :
    (visualizationWords G)[G.n + u.val]'(by rw [length_visualizationWords]; omega) =
      visLocalIdx G u := by
  unfold visualizationWords
  simp only [List.append_assoc]
  rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp)]
  simp

theorem getElem_visualizationWords_size (G : Graph) (u : Fin G.n) :
    (visualizationWords G)[2 * G.n + u.val]'(by rw [length_visualizationWords]; omega) =
      visCompSize G u := by
  unfold visualizationWords
  simp only [List.append_assoc]
  rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega),
    List.getElem_append_left (by simp; omega)]
  simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
  congr 1; ext; simp only [Fin.val_cast]; omega

theorem getElem_visualizationWords_shift (G : Graph) (u : Fin G.n) {k : ℕ}
    (hk : k < (G.adj u).length) :
    (visualizationWords G)[3 * G.n + (csrOffset G.adj u.val + k)]'(by
      rw [length_visualizationWords]
      have h1 := csrOffset_succ G.adj u.isLt
      simp only [Fin.eta] at h1
      have h2 := csrOffset_mono G.adj (by omega : u.val + 1 ≤ G.n)
      unfold Graph.m; omega) = visEdgeShift G u k hk := by
  have hk_lt : csrOffset G.adj u.val + k < G.m := by
    have h1 := csrOffset_succ G.adj u.isLt
    simp only [Fin.eta] at h1
    have h2 := csrOffset_mono G.adj (by omega : u.val + 1 ≤ G.n)
    unfold Graph.m; omega
  unfold visualizationWords
  simp only [List.append_assoc]
  rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega),
    List.getElem_append_right (by simp; omega),
    List.getElem_append_left (by rw [length_visEdgeShiftWords]; simp; omega)]
  simp only [List.length_map, List.length_finRange]
  have hidx : 3 * G.n + (csrOffset G.adj u.val + k) - G.n - G.n - G.n =
      csrOffset G.adj u.val + k := by omega
  simp only [hidx]
  exact getElem_visEdgeShiftWords G u hk

theorem getElem_visualizationWords_mult (G : Graph) (u : Fin G.n) {k : ℕ}
    (hk : k < (G.adj u).length) :
    (visualizationWords G)[3 * G.n + G.m + (csrOffset G.adj u.val + k)]'(by
      rw [length_visualizationWords]
      have h1 := csrOffset_succ G.adj u.isLt
      simp only [Fin.eta] at h1
      have h2 := csrOffset_mono G.adj (by omega : u.val + 1 ≤ G.n)
      unfold Graph.m; omega) = visEdgeMult G u k hk := by
  have hk_lt : csrOffset G.adj u.val + k < G.m := by
    have h1 := csrOffset_succ G.adj u.isLt
    simp only [Fin.eta] at h1
    have h2 := csrOffset_mono G.adj (by omega : u.val + 1 ≤ G.n)
    unfold Graph.m; omega
  unfold visualizationWords
  simp only [List.append_assoc]
  rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega),
    List.getElem_append_right (by simp; omega),
    List.getElem_append_right (by rw [length_visEdgeShiftWords]; simp; omega)]
  simp only [List.length_map, List.length_finRange, length_visEdgeShiftWords]
  have hidx : 3 * G.n + G.m + (csrOffset G.adj u.val + k) - G.n - G.n - G.n - G.m =
      csrOffset G.adj u.val + k := by omega
  simp only [hidx]
  exact getElem_visEdgeMultWords G u hk

/-! ### 2D Euclidean two-level circular layout (`main.tex:319-326`, `359-374`) -/

/-- Exact rational parametrization `u(t) = ((1 - t²) / (1 + t²), 2t / (1 + t²))` of the unit circle
`x² + y² = 1` in `ℚ × ℚ`. -/
def unitCirclePt (t : ℚ) : ℚ × ℚ :=
  ((1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2))

/-- Squared Euclidean distance on `ℚ × ℚ`. -/
def sqDist2D (p q : ℚ × ℚ) : ℚ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

theorem unitCirclePt_norm_sq (t : ℚ) :
    (unitCirclePt t).1 ^ 2 + (unitCirclePt t).2 ^ 2 = 1 := by
  unfold unitCirclePt
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  field_simp
  ring

theorem sqDist2D_unitCirclePt (t₁ t₂ : ℚ) :
    sqDist2D (unitCirclePt t₁) (unitCirclePt t₂) =
      4 * (t₁ - t₂) ^ 2 / ((1 + t₁ ^ 2) * (1 + t₂ ^ 2)) := by
  unfold sqDist2D unitCirclePt
  have h1 : 1 + t₁ ^ 2 ≠ 0 := by positivity
  have h2 : 1 + t₂ ^ 2 ≠ 0 := by positivity
  field_simp
  ring

theorem unitCirclePt_injective : Function.Injective unitCirclePt := by
  intro t₁ t₂ hEq
  have hsq : sqDist2D (unitCirclePt t₁) (unitCirclePt t₂) = 0 := by
    unfold sqDist2D; rw [hEq]; ring
  rw [sqDist2D_unitCirclePt] at hsq
  have hpos : (0 : ℚ) < (1 + t₁ ^ 2) * (1 + t₂ ^ 2) := by positivity
  have hnum : 4 * (t₁ - t₂) ^ 2 = 0 := by
    have := (div_eq_zero_iff.mp hsq).resolve_right (ne_of_gt hpos)
    exact this
  nlinarith

/-- Outer circle radius `R_out = 8 * K + 1` separating distinct SCC unit inner circles. -/
def visOuterRadius (G : Graph) : ℚ :=
  8 * (visNumSCCs G : ℚ) + 1

/-- Center of the inner circle for the `r`-th SCC on the outer circle of radius
`visOuterRadius G`. -/
def visOuterCenter (G : Graph) (r : ℕ) : ℚ × ℚ :=
  let pt := unitCirclePt ((r : ℚ) / (visNumSCCs G : ℚ))
  (visOuterRadius G * pt.1, visOuterRadius G * pt.2)

theorem visOuterCenter_on_circle (G : Graph) (r : ℕ) :
    (visOuterCenter G r).1 ^ 2 + (visOuterCenter G r).2 ^ 2 = (visOuterRadius G) ^ 2 := by
  unfold visOuterCenter
  dsimp only
  have h1 := unitCirclePt_norm_sq ((r : ℚ) / (visNumSCCs G : ℚ))
  calc (visOuterRadius G * (unitCirclePt _).1) ^ 2 + (visOuterRadius G * (unitCirclePt _).2) ^ 2
      = (visOuterRadius G) ^ 2 * ((unitCirclePt _).1 ^ 2 + (unitCirclePt _).2 ^ 2) := by ring
    _ = (visOuterRadius G) ^ 2 := by rw [h1, mul_one]

/-- 2D Euclidean two-level circular layout of `G` (`main.tex:319-326`, `359-374`):
places vertex `u` on the unit inner circle centered at `visOuterCenter G (visOuterIdx G u)` at
rational circle parameter `visLocalIdx G u / visCompSize G u`. -/
def twoLevelCircularLayout (G : Graph) (u : Fin G.n) : ℚ × ℚ :=
  let c := visOuterCenter G (visOuterIdx G u)
  let pt := unitCirclePt ((visLocalIdx G u : ℚ) / (visCompSize G u : ℚ))
  (c.1 + pt.1, c.2 + pt.2)

theorem twoLevelCircularLayout_on_inner_circle (G : Graph) (u : Fin G.n) :
    sqDist2D (twoLevelCircularLayout G u) (visOuterCenter G (visOuterIdx G u)) = 1 := by
  unfold sqDist2D twoLevelCircularLayout
  dsimp only
  have h1 := unitCirclePt_norm_sq ((visLocalIdx G u : ℚ) / (visCompSize G u : ℚ))
  linarith [show ((visOuterCenter G (visOuterIdx G u)).1 + (unitCirclePt _).1 -
      (visOuterCenter G (visOuterIdx G u)).1) ^ 2 +
      ((visOuterCenter G (visOuterIdx G u)).2 + (unitCirclePt _).2 -
      (visOuterCenter G (visOuterIdx G u)).2) ^ 2 =
      (unitCirclePt ((visLocalIdx G u : ℚ) / (visCompSize G u : ℚ))).1 ^ 2 +
      (unitCirclePt ((visLocalIdx G u : ℚ) / (visCompSize G u : ℚ))).2 ^ 2 by ring]

private theorem sqDist_outerCenters_gt (G : Graph) {r₁ r₂ : ℕ}
    (hr₁ : r₁ < visNumSCCs G) (hr₂ : r₂ < visNumSCCs G) (hne : r₁ ≠ r₂) :
    64 < sqDist2D (visOuterCenter G r₁) (visOuterCenter G r₂) := by
  let K : ℚ := (visNumSCCs G : ℚ)
  have hK_pos : (0 : ℚ) < K := by
    dsimp only [K]
    have : 0 < visNumSCCs G := by omega
    exact_mod_cast this
  let t₁ : ℚ := (r₁ : ℚ) / K
  let t₂ : ℚ := (r₂ : ℚ) / K
  have ht₁_lt : t₁ < 1 := by
    have : (r₁ : ℚ) < K := by dsimp only [K]; exact_mod_cast hr₁
    exact (div_lt_one hK_pos).mpr this
  have ht₂_lt : t₂ < 1 := by
    have : (r₂ : ℚ) < K := by dsimp only [K]; exact_mod_cast hr₂
    exact (div_lt_one hK_pos).mpr this
  have ht₁_nn : 0 ≤ t₁ := by positivity
  have ht₂_nn : 0 ≤ t₂ := by positivity
  have hden_lt : (1 + t₁ ^ 2) * (1 + t₂ ^ 2) < 4 := by
    have h1 : 1 + t₁ ^ 2 < 2 := by nlinarith
    have h2 : 1 + t₂ ^ 2 < 2 := by nlinarith
    have h1_pos : 0 < 1 + t₁ ^ 2 := by positivity
    nlinarith
  have hdiff_ge : (1 : ℚ) ≤ ((r₁ : ℚ) - (r₂ : ℚ)) ^ 2 := by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : (r₁ : ℚ) + 1 ≤ (r₂ : ℚ) := by exact_mod_cast hlt
      nlinarith
    · have : (r₂ : ℚ) + 1 ≤ (r₁ : ℚ) := by exact_mod_cast hgt
      nlinarith
  have htdiff_ge : 1 / K ^ 2 ≤ (t₁ - t₂) ^ 2 := by
    have heq : (t₁ - t₂) ^ 2 = ((r₁ : ℚ) - (r₂ : ℚ)) ^ 2 / K ^ 2 := by
      simp only [t₁, t₂]; field_simp
    rw [heq]
    exact div_le_div_of_nonneg_right hdiff_ge (by positivity)
  have hsq_unit : 1 / K ^ 2 < sqDist2D (unitCirclePt t₁) (unitCirclePt t₂) := by
    rw [sqDist2D_unitCirclePt]
    have hden_pos : 0 < (1 + t₁ ^ 2) * (1 + t₂ ^ 2) := by positivity
    rw [div_lt_div_iff₀ (by positivity) hden_pos]
    have h4 : (1 + t₁ ^ 2) * (1 + t₂ ^ 2) < 4 * ((t₁ - t₂) ^ 2 * K ^ 2) := by
      have hKsq : (1 : ℚ) ≤ (t₁ - t₂) ^ 2 * K ^ 2 := by
        have := (div_le_iff₀ (by positivity : (0 : ℚ) < K ^ 2)).mp htdiff_ge
        linarith
      nlinarith
    linarith
  have hscale : sqDist2D (visOuterCenter G r₁) (visOuterCenter G r₂) =
      (visOuterRadius G) ^ 2 * sqDist2D (unitCirclePt t₁) (unitCirclePt t₂) := by
    unfold sqDist2D visOuterCenter
    dsimp only
    ring
  rw [hscale]
  have hR_gt : 8 * K < visOuterRadius G := by unfold visOuterRadius; linarith
  have hR_pos : 0 < visOuterRadius G := by unfold visOuterRadius; positivity
  have h1 : (visOuterRadius G) ^ 2 * (1 / K ^ 2) <
      (visOuterRadius G) ^ 2 * sqDist2D (unitCirclePt t₁) (unitCirclePt t₂) :=
    mul_lt_mul_of_pos_left hsq_unit (by positivity)
  have h2 : (64 : ℚ) < (visOuterRadius G) ^ 2 * (1 / K ^ 2) := by
    have hKsq_pos : 0 < K ^ 2 := by positivity
    have : 64 * K ^ 2 < (visOuterRadius G) ^ 2 := by nlinarith
    rw [mul_one_div, lt_div_iff₀ hKsq_pos]
    linarith
  linarith

/-- Vertices in the same SCC lie on the same unit inner circle, so their squared Euclidean distance
is at most `4` (distance `≤ 2`, `main.tex:364-369`). -/
theorem twoLevelCircularLayout_sameSCC_sqDist_le (G : Graph) {u v : Fin G.n}
    (hscc : StronglyConnected G.adj u v) :
    sqDist2D (twoLevelCircularLayout G u) (twoLevelCircularLayout G v) ≤ 4 := by
  have hout : visOuterIdx G u = visOuterIdx G v := (visOuterIdx_eq_iff G u v).mpr hscc
  unfold sqDist2D twoLevelCircularLayout
  rw [hout]
  dsimp only
  set p₁ := unitCirclePt ((visLocalIdx G u : ℚ) / (visCompSize G u : ℚ))
  set p₂ := unitCirclePt ((visLocalIdx G v : ℚ) / (visCompSize G v : ℚ))
  have h1 : p₁.1 ^ 2 + p₁.2 ^ 2 = 1 := unitCirclePt_norm_sq _
  have h2 : p₂.1 ^ 2 + p₂.2 ^ 2 = 1 := unitCirclePt_norm_sq _
  have hsimp : (visOuterCenter G (visOuterIdx G v)).1 + p₁.1 -
      ((visOuterCenter G (visOuterIdx G v)).1 + p₂.1) = p₁.1 - p₂.1 := by ring
  have hsimp2 : (visOuterCenter G (visOuterIdx G v)).2 + p₁.2 -
      ((visOuterCenter G (visOuterIdx G v)).2 + p₂.2) = p₁.2 - p₂.2 := by ring
  rw [hsimp, hsimp2]
  nlinarith [sq_nonneg (p₁.1 + p₂.1), sq_nonneg (p₁.2 + p₂.2)]

/-- Vertices in distinct SCCs have squared Euclidean distance strictly greater than `36` (distance
`> 6`), strictly longer than every intra-SCC distance (`≤ 2`, `main.tex:371-373`). -/
theorem twoLevelCircularLayout_diffSCC_sqDist_gt (G : Graph) {u v : Fin G.n}
    (hdiff : ¬ StronglyConnected G.adj u v) :
    36 < sqDist2D (twoLevelCircularLayout G u) (twoLevelCircularLayout G v) := by
  have hout_ne : visOuterIdx G u ≠ visOuterIdx G v := fun h =>
    hdiff ((visOuterIdx_eq_iff G u v).mp h)
  have hcenter := sqDist_outerCenters_gt G (visOuterIdx_lt_numSCCs G u)
    (visOuterIdx_lt_numSCCs G v) hout_ne
  unfold sqDist2D twoLevelCircularLayout at *
  set c₁ := visOuterCenter G (visOuterIdx G u)
  set c₂ := visOuterCenter G (visOuterIdx G v)
  set p₁ := unitCirclePt ((visLocalIdx G u : ℚ) / (visCompSize G u : ℚ))
  set p₂ := unitCirclePt ((visLocalIdx G v : ℚ) / (visCompSize G v : ℚ))
  set dx := c₁.1 - c₂.1
  set dy := c₁.2 - c₂.2
  set ex := p₁.1 - p₂.1
  set ey := p₁.2 - p₂.2
  have hp₁ : p₁.1 ^ 2 + p₁.2 ^ 2 = 1 := unitCirclePt_norm_sq _
  have hp₂ : p₂.1 ^ 2 + p₂.2 ^ 2 = 1 := unitCirclePt_norm_sq _
  have he_sq : ex ^ 2 + ey ^ 2 ≤ 4 := by
    have : ex ^ 2 + ey ^ 2 = (p₁.1 - p₂.1) ^ 2 + (p₁.2 - p₂.2) ^ 2 := rfl
    nlinarith [sq_nonneg (p₁.1 + p₂.1), sq_nonneg (p₁.2 + p₂.2)]
  set S := dx ^ 2 + dy ^ 2
  set E := ex ^ 2 + ey ^ 2
  set T := dx * ex + dy * ey
  have hcs : T ^ 2 ≤ S * E := by
    have hdiff : S * E - T ^ 2 = (dx * ey - dy * ex) ^ 2 := by
      simp only [S, E, T]; ring
    linarith [sq_nonneg (dx * ey - dy * ex)]
  have hgoal_eq : (c₁.1 + p₁.1 - (c₂.1 + p₂.1)) ^ 2 +
      (c₁.2 + p₁.2 - (c₂.2 + p₂.2)) ^ 2 = S + 2 * T + E := by
    simp only [S, E, T, dx, dy, ex, ey]; ring
  rw [hgoal_eq]
  have hS_gt : 64 < S := hcenter
  have hE_nn : 0 ≤ E := by simp only [E]; positivity
  have hE_le : E ≤ 4 := he_sq
  have hident : (S + E - 36) ^ 2 - 4 * (S * E) =
      (S - 64) * (S - 16) + (4 - E) * (2 * S - E + 68) := by ring
  have hterm1 : 0 < (S - 64) * (S - 16) := mul_pos (by linarith) (by linarith)
  have hterm2 : 0 ≤ (4 - E) * (2 * S - E + 68) := mul_nonneg (by linarith) (by linarith)
  have hsq_lt : (2 * T) ^ 2 < (S + E - 36) ^ 2 := by linarith
  by_contra hle
  push Not at hle
  have hpos_rhs : 0 < S + E - 36 := by linarith
  have hneg : S + E - 36 ≤ -(2 * T) := by linarith
  have hsq_ge : (S + E - 36) ^ 2 ≤ (2 * T) ^ 2 := by
    have : (-(2 * T)) ^ 2 = (2 * T) ^ 2 := by ring
    rw [← this]
    simpa only [sq] using mul_self_le_mul_self (le_of_lt hpos_rhs) hneg
  linarith

/-- Distinct vertices always map to distinct 2D points under `twoLevelCircularLayout`
(`main.tex:359-362`). -/
theorem twoLevelCircularLayout_injective (G : Graph) :
    Function.Injective (twoLevelCircularLayout G) := by
  intro u v hEq
  by_cases hscc : StronglyConnected G.adj u v
  · have hcomp : visCompIdx G u = visCompIdx G v := (visCompIdx_eq_iff G u v).mpr hscc
    have hout : visOuterIdx G u = visOuterIdx G v := (visOuterIdx_eq_iff G u v).mpr hscc
    have hsize : visCompSize G u = visCompSize G v := by simp [visCompSize, hcomp]
    unfold twoLevelCircularLayout at hEq
    rw [hout, hsize] at hEq
    have hpt : unitCirclePt ((visLocalIdx G u : ℚ) / (visCompSize G v : ℚ)) =
        unitCirclePt ((visLocalIdx G v : ℚ) / (visCompSize G v : ℚ)) := by
      have h1 := congrArg Prod.fst hEq
      have h2 := congrArg Prod.snd hEq
      dsimp only at h1 h2
      exact Prod.ext (by linarith) (by linarith)
    have hdiv := unitCirclePt_injective hpt
    have hsz_ne : (visCompSize G v : ℚ) ≠ 0 := by
      have : 0 < visCompSize G v := visCompSize_pos G v
      exact_mod_cast ne_of_gt this
    have hloc_q : (visLocalIdx G u : ℚ) = (visLocalIdx G v : ℚ) :=
      (div_left_inj₀ hsz_ne).mp hdiv
    have hloc : visLocalIdx G u = visLocalIdx G v := by exact_mod_cast hloc_q
    exact visLocalIdx_inj_on_scc G hcomp hloc
  · exfalso
    have hgt := twoLevelCircularLayout_diffSCC_sqDist_gt G hscc
    rw [hEq] at hgt
    unfold sqDist2D at hgt
    linarith

end Papers.arxiv_2011_05575
