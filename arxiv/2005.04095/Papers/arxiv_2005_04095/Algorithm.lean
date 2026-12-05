module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Dinh Thanh, Huynh Thi Thanh Binh, Do
   Dinh Dac, Nguyen Binh Long, Le Minh Hai Phong, "A Heuristic Based on Randomized Greedy
   Algorithms for the Clustered Shortest-Path Tree Problem", arXiv:2005.04095,
   https://arxiv.org/abs/2005.04095, DOI: https://doi.org/10.1109/CEC.2019.8790070. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Order.WithBot
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2005_04095.Reward
public import Papers.arxiv_2005_04095.Structure
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Algorithm 1 (NRGA): Formalization, Loop Invariant, and Exact Feasibility

This module formalizes Algorithm 1 (`alg:Structure_NRGA`,
`main.tex`, lines 331–376) and Section 4.1–4.2
(`main.tex:201–245`) of Pham Dinh Thanh et al., *A Heuristic Based on Randomized Greedy Algorithms
for the Clustered Shortest-Path Tree Problem* (`arXiv:2005.04095`).

Both deterministic execution traces (parameterized over any valid inter-cluster edge selection and
argmin tie-breaking rule) and the exact probabilistic `PMF` semantics sampling `h` uniformly on
`rgaWeightRange` and `(a, b)` from `rgaPMF` are formalized.

## Main definitions

- `Papers.arxiv_2005_04095.NRGAStage`: execution state `(visited, cur, tree, dis, root, tempEdge)`
  corresponding 1-to-1 to `(V \ Q, cur, T, dis, Root, temporaryEdge)` in Algorithm 1.
- `Papers.arxiv_2005_04095.nrgaInit`: Step 1 initialization on the root cluster
  (`main.tex:337–342`).
- `Papers.arxiv_2005_04095.nrgaRelax`: Step 2.1–2.2 cluster distance relaxation
  (`main.tex:346–364`).
- `Papers.arxiv_2005_04095.nrgaExtend` and `nrgaStep`: Step 2.3–2.4 argmin cluster selection
  and shortest-path tree attachment (`main.tex:366–370`).
- `Papers.arxiv_2005_04095.nrgaRun`: full `k - 1`-iteration execution of Algorithm 1.
- `Papers.arxiv_2005_04095.NRGAInv`: loop invariant capturing partial-tree validity, shortest-path
  subtrees, exact root distances, and frontier coverage.
- `Papers.arxiv_2005_04095.nrgaStepPMF`, `nrgaIteratePMF`, and `nrgaTreePMF`: exact probabilistic
  Markov-chain semantics of NRGA using `Cslib.Probability.PMF.uniformOfFinset` and `rgaPMF`.

## Main results

- `Papers.arxiv_2005_04095.nrgaInit_inv`: initialization establishes `NRGAInv`.
- `Papers.arxiv_2005_04095.nrgaStep_preserves_inv`: each iteration preserves `NRGAInv` and adds
  exactly one cluster to `visited`.
- `Papers.arxiv_2005_04095.nrgaRun_isCluSPTSolution`: for every connected graph with connected
  clusters and nonnegative weights, Algorithm 1 terminates in `k - 1` iterations and always
  produces a valid CluSPT spanning tree whose intra-cluster subtrees are shortest-path trees rooted
  at `root[i]` with exact root distances `dis[i] = d_T(s, root[i])`.
- `Papers.arxiv_2005_04095.nrgaTreePMF_support_isCluSPTSolution` and
  `nrgaTreePMF_prob_isCluSPTSolution`: with probability `1`, the randomized execution `nrgaTreePMF`
  outputs a valid CluSPT solution.
-/

public section

namespace Papers.arxiv_2005_04095

open SimpleGraph

section StageAndStep

variable {V ι : Type*}

/-- Execution snapshot of Algorithm 1 (`alg:Structure_NRGA`, `main.tex:331–374`), recording the
set of visited clusters (`univ \ Q`), current cluster `cur`, partial spanning tree `tree`, cluster
distances `dis : ι → WithTop ℝ`, local roots `root`, and candidate attachment edges `tempEdge`. -/
@[ext]
structure NRGAStage (V ι : Type*) where
  /-- Set of clusters already added to the partial tree (complement of `Q`). -/
  visited : Finset ι
  /-- Most recently added cluster (`cur` in Algorithm 1). -/
  cur : ι
  /-- Partial tree built on the visited clusters (`T` in Algorithm 1). -/
  tree : SimpleGraph V
  /-- Upper bound `dis[i]` on distance from source `s` to cluster `V_i` (`⊤` for `+∞`). -/
  dis : ι → WithTop ℝ
  /-- Local root `Root[i]` of cluster `V_i`. -/
  root : ι → V
  /-- Candidate connecting edge `temporaryEdge[i] = (a, b)` for unvisited clusters `i ∈ Q`. -/
  tempEdge : ι → Option (V × V)

/-- A shortest-path-tree oracle for each cluster `V_i` and root `r ∈ V_i`
(`Find_Shortest_Path_Tree` in `main.tex:340, 368, 376`). -/
def IsClusterSPTOracle (G : SimpleGraph V) (w : Sym2 V → ℝ) (P : ClusterPartition V ι)
    (spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i)) : Prop :=
  ∀ (i : ι) (r : V) (hr : r ∈ P.clusterSet i),
    IsShortestPathTree (G.induce (P.clusterSet i))
      (inducedWeight w (P.clusterSet i)) ⟨r, hr⟩ (spt i r hr)

/-- Canonical existence of a cluster SPT oracle whenever every induced cluster subgraph is
connected and weights are nonnegative. -/
noncomputable def defaultClusterSPT [Finite V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {P : ClusterPartition V ι}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    (hclu : ∀ i : ι, (G.induce (P.clusterSet i)).Connected)
    (i : ι) (r : V) (hr : r ∈ P.clusterSet i) : SimpleGraph (P.clusterSet i) :=
  (exists_isShortestPathTree (hclu i) (inducedWeight_nonneg hw (P.clusterSet i)) ⟨r, hr⟩).choose

theorem defaultClusterSPT_isOracle [Finite V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {P : ClusterPartition V ι}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    (hclu : ∀ i : ι, (G.induce (P.clusterSet i)).Connected) :
    IsClusterSPTOracle G w P (defaultClusterSPT hw hclu) :=
  fun i r hr ↦
    (exists_isShortestPathTree (hclu i) (inducedWeight_nonneg hw (P.clusterSet i))
      ⟨r, hr⟩).choose_spec

/-- Step 1 of Algorithm 1 (`main.tex:337–342`): initialize the tree with the shortest-path tree of
the root cluster containing `s`, set `dis[cur] = 0` and `dis[i] = +∞` for `i ≠ cur`, and mark
only the root cluster visited. -/
def nrgaInit [DecidableEq ι] (P : ClusterPartition V ι) (s : V)
    (spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i)) :
    NRGAStage V ι where
  visited := {P.rootCluster s}
  cur := P.rootCluster s
  tree := embedInduced (P.clusterSet (P.rootCluster s))
    (spt (P.rootCluster s) s (P.mem_rootCluster s))
  dis := fun i ↦ if i = P.rootCluster s then (0 : ℝ) else ⊤
  root := fun _ ↦ s
  tempEdge := fun _ ↦ none

@[simp]
theorem nrgaInit_visited [DecidableEq ι] (P : ClusterPartition V ι) (s : V)
    (spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i)) :
    (nrgaInit P s spt).visited = {P.rootCluster s} := by
  rfl

@[simp]
theorem nrgaInit_cur [DecidableEq ι] (P : ClusterPartition V ι) (s : V)
    (spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i)) :
    (nrgaInit P s spt).cur = P.rootCluster s := by
  rfl

@[simp]
theorem nrgaInit_root [DecidableEq ι] (P : ClusterPartition V ι) (s : V)
    (spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i)) (i : ι) :
    (nrgaInit P s spt).root i = s := by
  rfl

@[simp]
theorem nrgaInit_dis_self [DecidableEq ι] (P : ClusterPartition V ι) (s : V)
    (spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i)) :
    (nrgaInit P s spt).dis (P.rootCluster s) = (0 : ℝ) := by
  simp [nrgaInit]

theorem nrgaInit_dis_of_ne [DecidableEq ι] (P : ClusterPartition V ι) (s : V)
    (spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i))
    {i : ι} (hi : i ≠ P.rootCluster s) :
    (nrgaInit P s spt).dis i = ⊤ := by
  simp [nrgaInit, hi]

@[simp]
theorem nrgaInit_tempEdge [DecidableEq ι] (P : ClusterPartition V ι) (s : V)
    (spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i)) (i : ι) :
    (nrgaInit P s spt).tempEdge i = none := by
  rfl

/-- Admissibility of an inter-cluster edge selection map `edgeChoice : ι → Option (V × V)` at
stage `st`: for every unvisited cluster `i ∉ st.visited`, if an edge exists between `V_{st.cur}`
and `V_i` then `edgeChoice i = some (a, b)` selects such an edge; otherwise `edgeChoice i = none`
(`main.tex:213, 349–356`). -/
def IsValidEdgeChoice (G : SimpleGraph V) (P : ClusterPartition V ι) (visited : Finset ι)
    (cur : ι) (edgeChoice : ι → Option (V × V)) : Prop :=
  ∀ i ∉ visited,
    (∀ a b, edgeChoice i = some (a, b) →
      a ∈ P.clusterSet cur ∧ b ∈ P.clusterSet i ∧ G.Adj a b) ∧
    ((∃ a ∈ P.clusterSet cur, ∃ b ∈ P.clusterSet i, G.Adj a b) →
      (edgeChoice i).isSome)

theorem IsValidEdgeChoice.mem_of_eq_some {G : SimpleGraph V} {P : ClusterPartition V ι}
    {visited : Finset ι} {cur : ι} {edgeChoice : ι → Option (V × V)}
    (h : IsValidEdgeChoice G P visited cur edgeChoice) {i : ι} (hi : i ∉ visited)
    {a b : V} (hab : edgeChoice i = some (a, b)) :
    a ∈ P.clusterSet cur ∧ b ∈ P.clusterSet i ∧ G.Adj a b :=
  (h i hi).1 a b hab

theorem IsValidEdgeChoice.isSome_of_exists {G : SimpleGraph V} {P : ClusterPartition V ι}
    {visited : Finset ι} {cur : ι} {edgeChoice : ι → Option (V × V)}
    (h : IsValidEdgeChoice G P visited cur edgeChoice) {i : ι} (hi : i ∉ visited)
    (hex : ∃ a ∈ P.clusterSet cur, ∃ b ∈ P.clusterSet i, G.Adj a b) :
    (edgeChoice i).isSome :=
  (h i hi).2 hex

/-- Canonical admissible inter-cluster edge selector choosing an arbitrary connecting edge
whenever one exists between `V_cur` and `V_i` (`main.tex:213, 349–356`). -/
noncomputable def defaultChooseEdge (G : SimpleGraph V) (P : ClusterPartition V ι)
    (visited : Finset ι) (cur : ι) (i : ι) : Option (V × V) := by
  classical
  exact if _ : i ∉ visited then
    if h : ∃ a ∈ P.clusterSet cur, ∃ b ∈ P.clusterSet i, G.Adj a b then
      some (h.choose, h.choose_spec.2.choose)
    else none
  else none

/-- `defaultChooseEdge` satisfies `IsValidEdgeChoice`. -/
theorem defaultChooseEdge_valid (G : SimpleGraph V) (P : ClusterPartition V ι)
    (visited : Finset ι) (cur : ι) :
    IsValidEdgeChoice G P visited cur (defaultChooseEdge G P visited cur) := by
  classical
  intro i hi
  simp only [defaultChooseEdge, hi, not_false_eq_true, ↓reduceDIte]
  split_ifs with h
  · refine ⟨fun a b hab ↦ ?_, fun _ ↦ rfl⟩
    have hpair := Option.some.inj hab
    have ha : a = h.choose := (Prod.mk.inj hpair).1.symm
    have hb : b = h.choose_spec.2.choose := (Prod.mk.inj hpair).2.symm
    subst ha hb
    exact ⟨h.choose_spec.1, h.choose_spec.2.choose_spec.1, h.choose_spec.2.choose_spec.2⟩
  · exact ⟨fun _ _ hne ↦ (nomatch hne), fun hex ↦ absurd hex h⟩

/-- Step 2.2 of Algorithm 1 (`main.tex:214, 358–363`): relax `dis[i]`, `Root[i]`, and
`temporaryEdge[i]` for every unvisited cluster `i ∉ st.visited` using `edgeChoice i`. -/
noncomputable def nrgaRelax [DecidableEq ι] (w : Sym2 V → ℝ) (st : NRGAStage V ι)
    (edgeChoice : ι → Option (V × V)) : NRGAStage V ι := by
  classical
  exact
    { visited := st.visited
      cur := st.cur
      tree := st.tree
      dis := fun i ↦
        if i ∉ st.visited then
          match edgeChoice i, st.dis st.cur with
          | some (a, b), (dCur : ℝ) =>
            let cand : WithTop ℝ := ↑(dCur + st.tree.vertexDist w (st.root st.cur) a + w s(a, b))
            if cand < st.dis i then cand else st.dis i
          | _, _ => st.dis i
        else st.dis i
      root := fun i ↦
        if i ∉ st.visited then
          match edgeChoice i, st.dis st.cur with
          | some (a, b), (dCur : ℝ) =>
            let cand : WithTop ℝ := ↑(dCur + st.tree.vertexDist w (st.root st.cur) a + w s(a, b))
            if cand < st.dis i then b else st.root i
          | _, _ => st.root i
        else st.root i
      tempEdge := fun i ↦
        if i ∉ st.visited then
          match edgeChoice i, st.dis st.cur with
          | some (a, b), (dCur : ℝ) =>
            let cand : WithTop ℝ := ↑(dCur + st.tree.vertexDist w (st.root st.cur) a + w s(a, b))
            if cand < st.dis i then some (a, b) else st.tempEdge i
          | _, _ => st.tempEdge i
        else st.tempEdge i }

@[simp]
theorem nrgaRelax_visited [DecidableEq ι] (w : Sym2 V → ℝ) (st : NRGAStage V ι)
    (edgeChoice : ι → Option (V × V)) :
    (nrgaRelax w st edgeChoice).visited = st.visited := by
  classical
  rfl

@[simp]
theorem nrgaRelax_cur [DecidableEq ι] (w : Sym2 V → ℝ) (st : NRGAStage V ι)
    (edgeChoice : ι → Option (V × V)) :
    (nrgaRelax w st edgeChoice).cur = st.cur := by
  classical
  rfl

@[simp]
theorem nrgaRelax_tree [DecidableEq ι] (w : Sym2 V → ℝ) (st : NRGAStage V ι)
    (edgeChoice : ι → Option (V × V)) :
    (nrgaRelax w st edgeChoice).tree = st.tree := by
  classical
  rfl

theorem nrgaRelax_dis_of_mem [DecidableEq ι] (w : Sym2 V → ℝ) (st : NRGAStage V ι)
    (edgeChoice : ι → Option (V × V)) {i : ι} (hi : i ∈ st.visited) :
    (nrgaRelax w st edgeChoice).dis i = st.dis i := by
  classical
  simp [nrgaRelax, hi]

theorem nrgaRelax_dis_le [DecidableEq ι] (w : Sym2 V → ℝ) (st : NRGAStage V ι)
    (edgeChoice : ι → Option (V × V)) (i : ι) :
    (nrgaRelax w st edgeChoice).dis i ≤ st.dis i := by
  classical
  by_cases hi : i ∉ st.visited
  · simp only [nrgaRelax, hi, not_false_eq_true, ↓reduceIte]
    cases edgeChoice i with
    | none => exact le_rfl
    | some e =>
      rcases e with ⟨a, b⟩
      cases st.dis st.cur with
      | top => exact le_rfl
      | coe dCur =>
        dsimp only
        by_cases hlt :
            (↑(dCur + st.tree.vertexDist w (st.root st.cur) a + w s(a, b)) : WithTop ℝ) < st.dis i
        · simp only [hlt, ↓reduceIte]
          exact hlt.le
        · simp only [hlt, ↓reduceIte]
          exact le_rfl
  · simp only [nrgaRelax, hi, ↓reduceIte, le_rfl]

theorem nrgaRelax_of_some_lt [DecidableEq ι] (w : Sym2 V → ℝ) (st : NRGAStage V ι)
    (edgeChoice : ι → Option (V × V)) {i : ι} (hi : i ∉ st.visited)
    {a b : V} (hch : edgeChoice i = some (a, b)) {dCur : ℝ} (hdCur : st.dis st.cur = ↑dCur)
    (hlt : (↑(dCur + st.tree.vertexDist w (st.root st.cur) a + w s(a, b)) : WithTop ℝ) <
      st.dis i) :
    (nrgaRelax w st edgeChoice).dis i =
        ↑(dCur + st.tree.vertexDist w (st.root st.cur) a + w s(a, b)) ∧
      (nrgaRelax w st edgeChoice).root i = b ∧
      (nrgaRelax w st edgeChoice).tempEdge i = some (a, b) := by
  classical
  simp only [nrgaRelax, hi, not_false_eq_true, ↓reduceIte, hch, hdCur, hlt, and_self]

theorem nrgaRelax_of_some_not_lt [DecidableEq ι] (w : Sym2 V → ℝ) (st : NRGAStage V ι)
    (edgeChoice : ι → Option (V × V)) {i : ι} (hi : i ∉ st.visited)
    {a b : V} (hch : edgeChoice i = some (a, b)) {dCur : ℝ} (hdCur : st.dis st.cur = ↑dCur)
    (hnot : ¬ ((↑(dCur + st.tree.vertexDist w (st.root st.cur) a + w s(a, b)) : WithTop ℝ) <
      st.dis i)) :
    (nrgaRelax w st edgeChoice).dis i = st.dis i ∧
      (nrgaRelax w st edgeChoice).root i = st.root i ∧
      (nrgaRelax w st edgeChoice).tempEdge i = st.tempEdge i := by
  classical
  simp only [nrgaRelax, hi, not_false_eq_true, ↓reduceIte, hch, hdCur, hnot, and_self]

/-- `next` minimizes `st.dis` among all unvisited clusters (`argmin_{i ∈ Q} dis[i]` in
`main.tex:217, 366`). -/
def IsMinUnvisited (st : NRGAStage V ι) (next : ι) : Prop :=
  next ∉ st.visited ∧ ∀ j : ι, j ∉ st.visited → st.dis next ≤ st.dis j

theorem IsMinUnvisited.notMem {st : NRGAStage V ι} {next : ι} (h : IsMinUnvisited st next) :
    next ∉ st.visited :=
  h.1

theorem IsMinUnvisited.dis_le {st : NRGAStage V ι} {next : ι} (h : IsMinUnvisited st next)
    {j : ι} (hj : j ∉ st.visited) : st.dis next ≤ st.dis j :=
  h.2 j hj

theorem exists_isMinUnvisited [Fintype ι] [DecidableEq ι] (st : NRGAStage V ι)
    (hne : (Finset.univ \ st.visited).Nonempty) :
    ∃ next : ι, IsMinUnvisited st next := by
  obtain ⟨next, hmem, hmin⟩ := Finset.exists_min_image (Finset.univ \ st.visited) st.dis hne
  refine ⟨next, (Finset.mem_sdiff.mp hmem).2, fun j hj ↦ ?_⟩
  exact hmin j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)

/-- Canonical `argmin_{i ∈ Q} dis[i]` selector. -/
noncomputable def defaultChooseMin [Fintype ι] [DecidableEq ι] (s : V)
    (P : ClusterPartition V ι) (st : NRGAStage V ι) : ι :=
  if hne : (Finset.univ \ st.visited).Nonempty then
    (exists_isMinUnvisited st hne).choose
  else P.rootCluster s

theorem defaultChooseMin_spec [Fintype ι] [DecidableEq ι] (s : V)
    (P : ClusterPartition V ι) (st : NRGAStage V ι)
    (hne : (Finset.univ \ st.visited).Nonempty) :
    IsMinUnvisited st (defaultChooseMin s P st) := by
  simp only [defaultChooseMin, hne, ↓reduceDIte]
  exact (exists_isMinUnvisited st hne).choose_spec

/-- Step 2.3 of Algorithm 1 (`main.tex:217–219, 366–369`): attach the selected cluster `next`
via `temporaryEdge[next]` and its intra-cluster shortest-path tree rooted at `Root[next]`. -/
noncomputable def nrgaExtend [DecidableEq ι] (P : ClusterPartition V ι)
    (spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i))
    (st : NRGAStage V ι) (next : ι) : NRGAStage V ι := by
  classical
  exact
    match st.tempEdge next with
    | some (a, b) =>
      if hb : b ∈ P.clusterSet next then
        { visited := insert next st.visited
          cur := next
          tree := glueTrees st.tree (embedInduced (P.clusterSet next) (spt next b hb)) a b
          dis := st.dis
          root := st.root
          tempEdge := st.tempEdge }
      else st
    | none => st

/-- One complete iteration of the `while Q ≠ ∅` loop of Algorithm 1 (`main.tex:343–370`). -/
noncomputable def nrgaStep [DecidableEq ι] (w : Sym2 V → ℝ) (P : ClusterPartition V ι)
    (spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i))
    (chooseMin : NRGAStage V ι → ι) (edgeChoice : ι → Option (V × V))
    (st : NRGAStage V ι) : NRGAStage V ι :=
  let st1 := nrgaRelax w st edgeChoice
  nrgaExtend P spt st1 (chooseMin st1)

/-- Execute `n` iterations of the `while` loop of Algorithm 1 (`main.tex:343–370`). -/
noncomputable def nrgaIterate [DecidableEq ι] (w : Sym2 V → ℝ) (P : ClusterPartition V ι)
    (spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i))
    (chooseEdge : NRGAStage V ι → ι → Option (V × V))
    (chooseMin : NRGAStage V ι → ι) : ℕ → NRGAStage V ι → NRGAStage V ι
  | 0, st => st
  | n + 1, st =>
    nrgaIterate w P spt chooseEdge chooseMin n
      (nrgaStep w P spt chooseMin (chooseEdge st) st)

/-- Full execution of Algorithm 1 (NRGA), running `k - 1` iterations from `nrgaInit`
(`main.tex:331–374`). -/
noncomputable def nrgaRun [Fintype ι] [DecidableEq ι] (w : Sym2 V → ℝ)
    (P : ClusterPartition V ι) (s : V)
    (spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i))
    (chooseEdge : NRGAStage V ι → ι → Option (V × V))
    (chooseMin : NRGAStage V ι → ι) : NRGAStage V ι :=
  nrgaIterate w P spt chooseEdge chooseMin (Fintype.card ι - 1) (nrgaInit P s spt)

@[simp]
theorem nrgaExtend_dis [DecidableEq ι] (P : ClusterPartition V ι)
    (spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i))
    (st : NRGAStage V ι) (next : ι) :
    (nrgaExtend P spt st next).dis = st.dis := by
  classical
  cases h : st.tempEdge next with
  | none => simp [nrgaExtend, h]
  | some e =>
    rcases e with ⟨a, b⟩
    by_cases hb : b ∈ P.clusterSet next <;> simp [nrgaExtend, h, hb]

@[simp]
theorem nrgaExtend_root [DecidableEq ι] (P : ClusterPartition V ι)
    (spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i))
    (st : NRGAStage V ι) (next : ι) :
    (nrgaExtend P spt st next).root = st.root := by
  classical
  cases h : st.tempEdge next with
  | none => simp [nrgaExtend, h]
  | some e =>
    rcases e with ⟨a, b⟩
    by_cases hb : b ∈ P.clusterSet next <;> simp [nrgaExtend, h, hb]

@[simp]
theorem nrgaExtend_tempEdge [DecidableEq ι] (P : ClusterPartition V ι)
    (spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i))
    (st : NRGAStage V ι) (next : ι) :
    (nrgaExtend P spt st next).tempEdge = st.tempEdge := by
  classical
  cases h : st.tempEdge next with
  | none => simp [nrgaExtend, h]
  | some e =>
    rcases e with ⟨a, b⟩
    by_cases hb : b ∈ P.clusterSet next <;> simp [nrgaExtend, h, hb]

theorem nrgaExtend_visited_of_some [DecidableEq ι] (P : ClusterPartition V ι)
    (spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i))
    (st : NRGAStage V ι) {next : ι} {a b : V} (htemp : st.tempEdge next = some (a, b))
    (hb : b ∈ P.clusterSet next) :
    (nrgaExtend P spt st next).visited = insert next st.visited ∧
      (nrgaExtend P spt st next).cur = next := by
  classical
  simp [nrgaExtend, htemp, hb]

theorem nrgaExtend_visited_of_card_eq_succ [DecidableEq ι] (P : ClusterPartition V ι)
    (spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i))
    (st : NRGAStage V ι) {next : ι}
    (hcard : (nrgaExtend P spt st next).visited.card = st.visited.card + 1) :
    (nrgaExtend P spt st next).visited = insert next st.visited ∧
      (nrgaExtend P spt st next).cur = next := by
  classical
  cases h : st.tempEdge next with
  | none =>
    simp [nrgaExtend, h] at hcard
  | some e =>
    rcases e with ⟨a, b⟩
    by_cases hb : b ∈ P.clusterSet next
    · exact nrgaExtend_visited_of_some P spt st h hb
    · simp [nrgaExtend, h, hb] at hcard

theorem nrgaStep_eq [DecidableEq ι] (w : Sym2 V → ℝ) (P : ClusterPartition V ι)
    (spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i))
    (chooseMin : NRGAStage V ι → ι) (edgeChoice : ι → Option (V × V)) (st : NRGAStage V ι) :
    nrgaStep w P spt chooseMin edgeChoice st =
      nrgaExtend P spt (nrgaRelax w st edgeChoice) (chooseMin (nrgaRelax w st edgeChoice)) := by
  rfl

@[simp]
theorem nrgaIterate_zero [DecidableEq ι] (w : Sym2 V → ℝ) (P : ClusterPartition V ι)
    (spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i))
    (chooseEdge : NRGAStage V ι → ι → Option (V × V)) (chooseMin : NRGAStage V ι → ι)
    (st : NRGAStage V ι) :
    nrgaIterate w P spt chooseEdge chooseMin 0 st = st := by
  rfl

@[simp]
theorem nrgaIterate_succ [DecidableEq ι] (w : Sym2 V → ℝ) (P : ClusterPartition V ι)
    (spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i))
    (chooseEdge : NRGAStage V ι → ι → Option (V × V)) (chooseMin : NRGAStage V ι → ι)
    (n : ℕ) (st : NRGAStage V ι) :
    nrgaIterate w P spt chooseEdge chooseMin (n + 1) st =
      nrgaIterate w P spt chooseEdge chooseMin n
        (nrgaStep w P spt chooseMin (chooseEdge st) st) := by
  rfl

theorem nrgaRun_eq [Fintype ι] [DecidableEq ι] (w : Sym2 V → ℝ) (P : ClusterPartition V ι)
    (s : V) (spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i))
    (chooseEdge : NRGAStage V ι → ι → Option (V × V)) (chooseMin : NRGAStage V ι → ι) :
    nrgaRun w P s spt chooseEdge chooseMin =
      nrgaIterate w P spt chooseEdge chooseMin (Fintype.card ι - 1) (nrgaInit P s spt) := by
  rfl

end StageAndStep

section LoopInvariant

variable {V ι : Type*}

/-- Loop invariant of Algorithm 1 (`alg:Structure_NRGA`, `main.tex:331–374`). -/
structure NRGAInv (G : SimpleGraph V) (w : Sym2 V → ℝ) (P : ClusterPartition V ι) (s : V)
    (st : NRGAStage V ι) : Prop where
  /-- The current cluster belongs to `visited`. -/
  cur_mem : st.cur ∈ st.visited
  /-- The root cluster belongs to `visited`. -/
  rootCluster_mem : P.rootCluster s ∈ st.visited
  /-- The local root of the root cluster is the source vertex `s`. -/
  root_rootCluster : st.root (P.rootCluster s) = s
  /-- Every edge of the partial tree belongs to `G`. -/
  tree_le : st.tree ≤ G
  /-- All edges of the partial tree stay inside the visited clusters. -/
  tree_edges : ∀ ⦃x y : V⦄, st.tree.Adj x y →
    x ∈ P.unionSet st.visited ∧ y ∈ P.unionSet st.visited
  /-- The partial tree restricted to the visited vertices is a tree. -/
  tree_isTree : (st.tree.induce (P.unionSet st.visited)).IsTree
  /-- Every visited cluster's local root belongs to that cluster. -/
  root_mem : ∀ i ∈ st.visited, st.root i ∈ P.clusterSet i
  /-- Each visited cluster's induced subtree is a shortest-path tree rooted at `st.root i`. -/
  cluster_spt : ∀ (i : ι) (hi : i ∈ st.visited),
    IsShortestPathTree (G.induce (P.clusterSet i))
      (inducedWeight w (P.clusterSet i)) ⟨st.root i, root_mem i hi⟩
      (st.tree.induce (P.clusterSet i))
  /-- For every visited cluster, `dis[i]` equals `d_T(s, root[i])`. -/
  dis_visited : ∀ i ∈ st.visited, st.dis i = ↑(st.tree.vertexDist w s (st.root i))
  /-- Exact additive path-length decomposition inside every visited cluster. -/
  dist_decomp : ∀ i ∈ st.visited, ∀ u ∈ P.clusterSet i,
    st.tree.vertexDist w s u =
      st.tree.vertexDist w s (st.root i) + st.tree.vertexDist w (st.root i) u
  /-- For every visited cluster, `st.root i` is the genuine local root in the partial tree. -/
  localRoot_inv : ∀ (i : ι) (hi : i ∈ st.visited),
    st.root i = s ∨
      (tree_isTree.parent ⟨s, P.clusterSet_subset_unionSet rootCluster_mem (P.mem_rootCluster s)⟩
        ⟨st.root i, P.clusterSet_subset_unionSet hi (root_mem i hi)⟩).1 ∉ P.clusterSet i
  /-- Specification of `dis[i]`, `Root[i]`, and `temporaryEdge[i]` for unvisited clusters
  `i ∈ Q`. -/
  unvisited_spec : ∀ i ∉ st.visited,
    (st.dis i = ⊤ ∧ st.tempEdge i = none) ∨
    (∃ a b, st.tempEdge i = some (a, b) ∧ a ∈ P.unionSet st.visited ∧ b ∈ P.clusterSet i ∧
      st.root i = b ∧ G.Adj a b ∧ st.dis i = ↑(st.tree.vertexDist w s a + w s(a, b)))
  /-- Frontier coverage: every edge from a previously scanned visited cluster `j ≠ cur` to an
  unvisited cluster `i ∉ visited` has already made `dis[i]` finite. -/
  frontier_covered : ∀ j ∈ st.visited, j ≠ st.cur → ∀ i ∉ st.visited,
    ∀ a ∈ P.clusterSet j, ∀ b ∈ P.clusterSet i, G.Adj a b → st.dis i ≠ ⊤

/-- Initialization (`nrgaInit`) satisfies `NRGAInv` (`main.tex:337–342`). -/
theorem nrgaInit_inv [DecidableEq ι] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    {P : ClusterPartition V ι} (s : V)
    {spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i)}
    (hspt : IsClusterSPTOracle G w P spt) :
    NRGAInv G w P s (nrgaInit P s spt) := by
  let c₀ := P.rootCluster s
  let T0 := embedInduced (P.clusterSet c₀) (spt c₀ s (P.mem_rootCluster s))
  have hunion : P.unionSet ({c₀} : Finset ι) = P.clusterSet c₀ := by
    ext x; simp
  have hT0_le : T0 ≤ G := embedInduced_le (hspt c₀ s (P.mem_rootCluster s)).isSpanningTree.1
  have hwT0 : ∀ ⦃a b : V⦄, T0.Adj a b → 0 ≤ w s(a, b) := fun _ _ h ↦ hw (hT0_le h)
  have hT0_tree : (T0.induce (P.unionSet {c₀})).IsTree := by
    rw [hunion, embedInduced_induce]
    exact (hspt c₀ s (P.mem_rootCluster s)).isSpanningTree.2
  refine
    { cur_mem := Finset.mem_singleton_self c₀
      rootCluster_mem := Finset.mem_singleton_self c₀
      root_rootCluster := rfl
      tree_le := hT0_le
      tree_edges := fun x y hxy ↦ by
        have hm := embedInduced_adj_mem hxy
        exact ⟨P.clusterSet_subset_unionSet (Finset.mem_singleton_self c₀) hm.1,
          P.clusterSet_subset_unionSet (Finset.mem_singleton_self c₀) hm.2⟩
      tree_isTree := hT0_tree
      root_mem := fun i hi ↦ by
        rw [Finset.mem_singleton.mp hi]
        exact P.mem_rootCluster s
      cluster_spt := fun i hi ↦ by
        have hci : i = c₀ := Finset.mem_singleton.mp hi
        subst hci
        change IsShortestPathTree _ _ ⟨s, P.mem_rootCluster s⟩ (T0.induce (P.clusterSet c₀))
        rw [embedInduced_induce]
        exact hspt c₀ s (P.mem_rootCluster s)
      dis_visited := fun i hi ↦ by
        have hci : i = c₀ := Finset.mem_singleton.mp hi
        subst hci
        change (if c₀ = c₀ then (0 : WithTop ℝ) else ⊤) = ↑(T0.vertexDist w s s)
        simp only [↓reduceIte]
        rw [SimpleGraph.vertexDist_self hwT0]
        rfl
      dist_decomp := fun i hi u _ ↦ by
        have hci : i = c₀ := Finset.mem_singleton.mp hi
        subst hci
        change T0.vertexDist w s u = T0.vertexDist w s s + T0.vertexDist w s u
        rw [SimpleGraph.vertexDist_self hwT0, zero_add]
      localRoot_inv := fun i hi ↦ by
        have hci : i = c₀ := Finset.mem_singleton.mp hi
        subst hci
        exact Or.inl rfl
      unvisited_spec := fun i hi ↦ by
        have hne : i ≠ c₀ := fun h ↦ hi (Finset.mem_singleton.mpr h)
        exact Or.inl ⟨by simp [nrgaInit, c₀, hne], rfl⟩
      frontier_covered := fun j hj hne ↦ absurd (Finset.mem_singleton.mp hj) hne }

/-- Helper: under `NRGAInv`, after `nrgaRelax`, `visited`, `cur`, `tree`, and all visited fields
are unchanged, unvisited specs are preserved, and now EVERY visited cluster (including `cur`) has
its outgoing edges to unvisited clusters covered by finite `dis`. -/
private theorem nrgaRelax_props [DecidableEq ι] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {P : ClusterPartition V ι} {s : V} {st : NRGAStage V ι}
    (hinv : NRGAInv G w P s st) {edgeChoice : ι → Option (V × V)}
    (hvalid : IsValidEdgeChoice G P st.visited st.cur edgeChoice) :
    let st1 := nrgaRelax w st edgeChoice
    st1.visited = st.visited ∧ st1.cur = st.cur ∧ st1.tree = st.tree ∧
      (∀ i ∈ st.visited, st1.dis i = st.dis i ∧ st1.root i = st.root i) ∧
      (∀ i ∉ st.visited,
        (st1.dis i = ⊤ ∧ st1.tempEdge i = none) ∨
        (∃ a b, st1.tempEdge i = some (a, b) ∧ a ∈ P.unionSet st.visited ∧ b ∈ P.clusterSet i ∧
          st1.root i = b ∧ G.Adj a b ∧ st1.dis i = ↑(st.tree.vertexDist w s a + w s(a, b)))) ∧
      (∀ j ∈ st.visited, ∀ i ∉ st.visited,
        ∀ a ∈ P.clusterSet j, ∀ b ∈ P.clusterSet i, G.Adj a b → st1.dis i ≠ ⊤) := by
  classical
  intro st1
  have hdis_cur : st.dis st.cur = ↑(st.tree.vertexDist w s (st.root st.cur)) :=
    hinv.dis_visited st.cur hinv.cur_mem
  refine ⟨rfl, rfl, rfl, fun i hi ↦ ?_, fun i hi ↦ ?_, fun j hj i hi a ha b hb hab ↦ ?_⟩
  · simp [st1, nrgaRelax, hi]
  · simp only [st1, nrgaRelax, hi, not_false_eq_true, ↓reduceIte, hdis_cur]
    cases hch : edgeChoice i with
    | none => exact hinv.unvisited_spec i hi
    | some e =>
      rcases e with ⟨a, b⟩
      obtain ⟨ha_cur, hb_i, hab_G⟩ := (hvalid i hi).1 a b hch
      have hdecomp := hinv.dist_decomp st.cur hinv.cur_mem a ha_cur
      by_cases hlt :
          (↑(st.tree.vertexDist w s (st.root st.cur) +
            st.tree.vertexDist w (st.root st.cur) a + w s(a, b)) : WithTop ℝ) < st.dis i
      · simp only [hlt, ↓reduceIte]
        refine Or.inr ⟨a, b, rfl, P.clusterSet_subset_unionSet hinv.cur_mem ha_cur, hb_i, rfl,
          hab_G, ?_⟩
        rw [← hdecomp]
      · simp only [hlt, ↓reduceIte]
        exact hinv.unvisited_spec i hi
  · by_cases hjc : j = st.cur
    · subst hjc
      have hsome : (edgeChoice i).isSome := (hvalid i hi).2 ⟨a, ha, b, hb, hab⟩
      obtain ⟨⟨a', b'⟩, hch⟩ := Option.isSome_iff_exists.mp hsome
      simp only [st1, nrgaRelax, hi, not_false_eq_true, ↓reduceIte, hdis_cur, hch]
      by_cases hlt :
          (↑(st.tree.vertexDist w s (st.root st.cur) +
            st.tree.vertexDist w (st.root st.cur) a' + w s(a', b')) : WithTop ℝ) < st.dis i
      · simp only [hlt, ↓reduceIte]
        exact WithTop.coe_ne_top
      · simp only [hlt, ↓reduceIte]
        intro htop
        rw [htop] at hlt
        exact hlt (WithTop.coe_lt_top _)
    · have hne_top : st.dis i ≠ ⊤ := hinv.frontier_covered j hj hjc i hi a ha b hb hab
      simp only [st1, nrgaRelax, hi, not_false_eq_true, ↓reduceIte, hdis_cur]
      cases hch : edgeChoice i with
      | none => exact hne_top
      | some e =>
        rcases e with ⟨a', b'⟩
        by_cases hlt :
            (↑(st.tree.vertexDist w s (st.root st.cur) +
              st.tree.vertexDist w (st.root st.cur) a' + w s(a', b')) : WithTop ℝ) < st.dis i
        · simp only [hlt, ↓reduceIte]
          exact WithTop.coe_ne_top
        · simp only [hlt, ↓reduceIte]
          exact hne_top

/-- Helper: under `G.Connected`, if `st.visited` is nonempty and proper, there is an edge from
some visited cluster to some unvisited cluster. -/
private theorem exists_cut_cluster_edge [Finite V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} (hG : G.Connected) {P : ClusterPartition V ι}
    {S : Finset ι} (hSne : S.Nonempty) (hQne : (Finset.univ \ S).Nonempty) :
    ∃ j ∈ S, ∃ i ∉ S, ∃ a ∈ P.clusterSet j, ∃ b ∈ P.clusterSet i, G.Adj a b := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let Sverts : Finset V := Finset.univ.filter (fun x : V ↦ P.clusterOf x ∈ S)
  have hVne : Sverts.Nonempty := by
    obtain ⟨j, hj⟩ := hSne
    obtain ⟨x, hx⟩ := P.clusterSet_nonempty j
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.mem_clusterSet_iff.mp hx ▸ hj⟩⟩
  have hVproper : Sverts ≠ Finset.univ := by
    obtain ⟨i, hi⟩ := hQne
    have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
    obtain ⟨y, hy⟩ := P.clusterSet_nonempty i
    intro heq
    have hyin : y ∈ Sverts := heq ▸ Finset.mem_univ y
    exact hiS (P.mem_clusterSet_iff.mp hy ▸ (Finset.mem_filter.mp hyin).2)
  obtain ⟨e, heG, a, ha, b, hb, rfl⟩ := SimpleGraph.exists_isOutgoingEdge hG hVne hVproper
  have hadj : G.Adj a b := (SimpleGraph.mem_edgeSet G).mp heG
  have haS : P.clusterOf a ∈ S := (Finset.mem_filter.mp ha).2
  have hbS : P.clusterOf b ∉ S := fun h ↦ hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  exact ⟨P.clusterOf a, haS, P.clusterOf b, hbS, a, P.mem_clusterSet_self a,
    b, P.mem_clusterSet_self b, hadj⟩

/-- Each iteration of Algorithm 1 (`nrgaStep`) preserves `NRGAInv` and increases `visited.card` by
exactly `1` whenever unvisited clusters remain (`main.tex:343–370`). -/
theorem nrgaStep_preserves_inv [Finite V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} (hG : G.Connected) {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    {P : ClusterPartition V ι} {s : V}
    {spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i)}
    (hspt : IsClusterSPTOracle G w P spt)
    {chooseMin : NRGAStage V ι → ι}
    (hmin : ∀ st, (Finset.univ \ st.visited).Nonempty → IsMinUnvisited st (chooseMin st))
    {st : NRGAStage V ι} (hinv : NRGAInv G w P s st)
    (hQne : (Finset.univ \ st.visited).Nonempty)
    {edgeChoice : ι → Option (V × V)}
    (hvalid : IsValidEdgeChoice G P st.visited st.cur edgeChoice) :
    let st' := nrgaStep w P spt chooseMin edgeChoice st
    NRGAInv G w P s st' ∧ st'.visited.card = st.visited.card + 1 := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  intro st'
  let st1 := nrgaRelax w st edgeChoice
  obtain ⟨hvis1, hcur1, htree1, hold1, hunvis1, hcov1⟩ := nrgaRelax_props hinv hvalid
  have hQ1ne : (Finset.univ \ st1.visited).Nonempty := hvis1 ▸ hQne
  let next := chooseMin st1
  have hnext_min : IsMinUnvisited st1 next := hmin st1 hQ1ne
  have hnext_notVis : next ∉ st.visited := hvis1 ▸ hnext_min.1
  -- By connectivity of `G` and full frontier coverage `hcov1`, some unvisited cluster has
  -- finite `st1.dis`, hence the minimum `st1.dis next` is finite.
  have hnext_ne_top : st1.dis next ≠ ⊤ := by
    obtain ⟨j, hj, i, hi, a, ha, b, hb, hab⟩ :=
      exists_cut_cluster_edge hG ⟨st.cur, hinv.cur_mem⟩ hQne
    have hi_fin : st1.dis i ≠ ⊤ := hcov1 j hj i hi a ha b hb hab
    have hle : st1.dis next ≤ st1.dis i := hnext_min.2 i (hvis1 ▸ hi)
    intro htop
    rw [htop] at hle
    exact hi_fin (top_le_iff.mp hle)
  -- Unpack the valid attachment edge `some (a, b)` for `next`.
  have hnext_spec := hunvis1 next hnext_notVis
  have hnext_some : ∃ a b, st1.tempEdge next = some (a, b) ∧ a ∈ P.unionSet st.visited ∧
      b ∈ P.clusterSet next ∧ st1.root next = b ∧ G.Adj a b ∧
      st1.dis next = ↑(st.tree.vertexDist w s a + w s(a, b)) := by
    rcases hnext_spec with ⟨htop, -⟩ | hsome
    · exact absurd htop hnext_ne_top
    · exact hsome
  obtain ⟨a, b, htemp_next, haU, hb_next, hroot_next, hab_G, hdis_next⟩ := hnext_some
  -- Unfold `st'` into explicit glued-tree fields.
  let T_new := embedInduced (P.clusterSet next) (spt next b hb_next)
  have hT_new_le : T_new ≤ G := embedInduced_le (hspt next b hb_next).isSpanningTree.1
  have hT_new_edges : ∀ ⦃x y : V⦄, T_new.Adj x y → x ∈ P.clusterSet next ∧ y ∈ P.clusterSet next :=
    fun _ _ h ↦ embedInduced_adj_mem h
  have hT_new_tree : (T_new.induce (P.clusterSet next)).IsTree := by
    rw [embedInduced_induce]
    exact (hspt next b hb_next).isSpanningTree.2
  have hst'_eq : st' =
      { visited := insert next st.visited
        cur := next
        tree := glueTrees st.tree T_new a b
        dis := st1.dis
        root := st1.root
        tempEdge := st1.tempEdge } := by
    change nrgaExtend P spt st1 next = _
    simp only [nrgaExtend, htemp_next, hb_next, ↓reduceDIte, T_new]
    have hv1 : st1.visited = st.visited := hvis1
    have ht1 : st1.tree = st.tree := htree1
    rw [hv1, ht1]
  have hdisj : Disjoint (P.unionSet st.visited) (P.clusterSet next) := by
    rw [Set.disjoint_left]
    intro x hxU hxnext
    have hcx : P.clusterOf x = next := P.mem_clusterSet_iff.mp hxnext
    have hxin : P.clusterOf x ∈ st.visited := P.mem_unionSet_iff.mp hxU
    rw [hcx] at hxin
    exact hnext_notVis hxin
  have hunion : P.unionSet st.visited ∪ P.clusterSet next =
      P.unionSet (insert next st.visited) := by
    ext x
    simp only [Set.mem_union, ClusterPartition.mem_unionSet_iff,
      ClusterPartition.mem_clusterSet_iff, Finset.mem_insert]
    tauto
  have htree'_le : glueTrees st.tree T_new a b ≤ G :=
    glueTrees_le hinv.tree_le hT_new_le hab_G
  have hw'_tree : ∀ ⦃x y : V⦄, (glueTrees st.tree T_new a b).Adj x y → 0 ≤ w s(x, y) :=
    fun _ _ h ↦ hw (htree'_le h)
  have htree'_edges : ∀ ⦃x y : V⦄, (glueTrees st.tree T_new a b).Adj x y →
      x ∈ P.unionSet (insert next st.visited) ∧ y ∈ P.unionSet (insert next st.visited) := by
    intro x y hxy
    rw [← hunion]
    exact glueTrees_edges_subset hinv.tree_edges hT_new_edges haU hb_next hxy
  have htree'_isTree_union : ((glueTrees st.tree T_new a b).induce
      (P.unionSet st.visited ∪ P.clusterSet next)).IsTree :=
    glueTrees_isTree_union hdisj hinv.tree_edges hT_new_edges hinv.tree_isTree hT_new_tree
      haU hb_next
  have htree'_isTree : ((glueTrees st.tree T_new a b).induce
      (P.unionSet (insert next st.visited))).IsTree := by
    rw [← hunion]
    exact htree'_isTree_union
  have hsU : s ∈ P.unionSet st.visited :=
    P.clusterSet_subset_unionSet hinv.rootCluster_mem (P.mem_rootCluster s)
  have hroot'_mem : ∀ i ∈ insert next st.visited, st1.root i ∈ P.clusterSet i := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hiold
    · rw [hroot_next]; exact hb_next
    · rw [(hold1 i hiold).2]; exact hinv.root_mem i hiold
  have hparent_glue_old : ∀ (x : V) (hx : x ∈ P.unionSet st.visited), x ≠ s →
      (htree'_isTree.parent ⟨s, P.clusterSet_subset_unionSet
          (Finset.mem_insert_of_mem hinv.rootCluster_mem) (P.mem_rootCluster s)⟩
        ⟨x, P.mem_unionSet_iff.mpr (Finset.mem_insert_of_mem (P.mem_unionSet_iff.mp hx))⟩).1 =
        (hinv.tree_isTree.parent ⟨s, hsU⟩ ⟨x, hx⟩).1 := by
    intro x hx hxs
    let inc : st.tree.induce (P.unionSet st.visited) →g
        (glueTrees st.tree T_new a b).induce (P.unionSet (insert next st.visited)) :=
      { toFun := fun u ↦ ⟨u.1, P.mem_unionSet_iff.mpr
          (Finset.mem_insert_of_mem (P.mem_unionSet_iff.mp u.2))⟩
        map_rel' := fun h ↦ glueTrees_adj_iff.mpr (Or.inl h) }
    have hinc_inj : Function.Injective inc :=
      fun _ _ h ↦ Subtype.ext (congrArg (fun z : P.unionSet (insert next st.visited) ↦ z.1) h)
    let sNew : P.unionSet (insert next st.visited) :=
      ⟨s, P.clusterSet_subset_unionSet (Finset.mem_insert_of_mem hinv.rootCluster_mem)
        (P.mem_rootCluster s)⟩
    have hsNew_eq : inc ⟨s, hsU⟩ = sNew := Subtype.ext rfl
    have hpar_old_ne : (⟨x, hx⟩ : P.unionSet st.visited) ≠ ⟨s, hsU⟩ := fun h ↦
      hxs (congrArg Subtype.val h)
    have hlen_old := hinv.tree_isTree.length_pathTo_parent ⟨s, hsU⟩ hpar_old_ne
    let y0 := hinv.tree_isTree.parent ⟨s, hsU⟩ ⟨x, hx⟩
    have hadj_old : (st.tree.induce (P.unionSet st.visited)).Adj ⟨x, hx⟩ y0 :=
      hinv.tree_isTree.adj_parent ⟨s, hsU⟩ hpar_old_ne
    have hadj_new : ((glueTrees st.tree T_new a b).induce
        (P.unionSet (insert next st.visited))).Adj (inc ⟨x, hx⟩) (inc y0) :=
      inc.map_rel hadj_old
    have hlen_map : ∀ (u : P.unionSet st.visited),
        (htree'_isTree.pathTo sNew (inc u)).length =
          (hinv.tree_isTree.pathTo ⟨s, hsU⟩ u).length := by
      intro u
      have hu_eq : ((hinv.tree_isTree.pathTo ⟨s, hsU⟩ u).map inc).copy rfl hsNew_eq =
          htree'_isTree.pathTo sNew (inc u) :=
        htree'_isTree.eq_pathTo sNew
          (by simpa using (hinv.tree_isTree.isPath_pathTo ⟨s, hsU⟩ u).map hinc_inj)
      rw [← hu_eq, Walk.length_copy, Walk.length_map]
    rcases (htree'_isTree.adj_iff_parent sNew).mp hadj_new with ⟨-, hpx⟩ | ⟨hyne, hpy⟩
    · exact congrArg Subtype.val hpx
    · have h1 := htree'_isTree.length_pathTo_parent sNew hyne
      rw [hpy, hlen_map, hlen_map] at h1
      dsimp only [y0] at h1
      omega
  have hparent_glue_bridge :
      (htree'_isTree.parent ⟨s, P.clusterSet_subset_unionSet
          (Finset.mem_insert_of_mem hinv.rootCluster_mem) (P.mem_rootCluster s)⟩
        ⟨b, P.clusterSet_subset_unionSet (Finset.mem_insert_self next st.visited) hb_next⟩).1 =
        a := by
    let inc : st.tree.induce (P.unionSet st.visited) →g
        (glueTrees st.tree T_new a b).induce (P.unionSet (insert next st.visited)) :=
      { toFun := fun u ↦ ⟨u.1, P.mem_unionSet_iff.mpr
          (Finset.mem_insert_of_mem (P.mem_unionSet_iff.mp u.2))⟩
        map_rel' := fun h ↦ glueTrees_adj_iff.mpr (Or.inl h) }
    have hinc_inj : Function.Injective inc :=
      fun _ _ h ↦ Subtype.ext (congrArg (fun z : P.unionSet (insert next st.visited) ↦ z.1) h)
    have hab_ne : a ≠ b := fun h ↦ Set.disjoint_left.mp hdisj haU (h ▸ hb_next)
    have hba_adj : ((glueTrees st.tree T_new a b).induce
        (P.unionSet (insert next st.visited))).Adj
        ⟨b, P.clusterSet_subset_unionSet (Finset.mem_insert_self next st.visited) hb_next⟩
        (inc ⟨a, haU⟩) :=
      glueTrees_adj_iff.mpr (Or.inr (Or.inr ((SimpleGraph.edge_adj a b b a).mpr
        ⟨Or.inr ⟨rfl, rfl⟩, hab_ne.symm⟩)))
    let pa := (hinv.tree_isTree.pathTo ⟨s, hsU⟩ ⟨a, haU⟩).map inc
    have hpa_path : pa.IsPath := (hinv.tree_isTree.isPath_pathTo _ _).map hinc_inj
    have hb_not_pa : ⟨b, P.clusterSet_subset_unionSet (Finset.mem_insert_self next st.visited)
        hb_next⟩ ∉ pa.support := by
      intro hmem
      rw [Walk.support_map] at hmem
      obtain ⟨u, -, hu⟩ := List.mem_map.mp hmem
      have heq : u.1 = b := congrArg Subtype.val hu
      exact Set.disjoint_left.mp hdisj u.2 (heq ▸ hb_next)
    let sNew : P.unionSet (insert next st.visited) :=
      ⟨s, P.clusterSet_subset_unionSet (Finset.mem_insert_of_mem hinv.rootCluster_mem)
        (P.mem_rootCluster s)⟩
    have hsNew_eq : inc ⟨s, hsU⟩ = sNew := Subtype.ext rfl
    have hpb_path : (Walk.cons hba_adj pa).IsPath := hpa_path.cons hb_not_pa
    have hpb_eq : (Walk.cons hba_adj pa).copy rfl hsNew_eq = htree'_isTree.pathTo sNew _ :=
      htree'_isTree.eq_pathTo sNew (by simpa using hpb_path)
    have hlen_a : (htree'_isTree.pathTo sNew (inc ⟨a, haU⟩)).length = pa.length := by
      have ha_eq : pa.copy rfl hsNew_eq = htree'_isTree.pathTo sNew (inc ⟨a, haU⟩) :=
        htree'_isTree.eq_pathTo sNew (by simpa using hpa_path)
      rw [← ha_eq, Walk.length_copy]
    have hlen_b : (htree'_isTree.pathTo sNew ⟨b, P.clusterSet_subset_unionSet
        (Finset.mem_insert_self next st.visited) hb_next⟩).length = pa.length + 1 := by
      rw [← hpb_eq, Walk.length_copy, Walk.length_cons]
    rcases (htree'_isTree.adj_iff_parent sNew).mp hba_adj with ⟨-, hpb⟩ | ⟨hane, hpa'⟩
    · exact congrArg Subtype.val hpb
    · have h1 := htree'_isTree.length_pathTo_parent sNew hane
      rw [hpa', hlen_a, hlen_b] at h1
      omega
  rw [hst'_eq]
  refine ⟨?_, Finset.card_insert_of_notMem hnext_notVis⟩
  refine
    { cur_mem := Finset.mem_insert_self next st.visited
      rootCluster_mem := Finset.mem_insert_of_mem hinv.rootCluster_mem
      root_rootCluster := by rw [(hold1 _ hinv.rootCluster_mem).2, hinv.root_rootCluster]
      tree_le := htree'_le
      tree_edges := htree'_edges
      tree_isTree := htree'_isTree
      root_mem := hroot'_mem
      cluster_spt := fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | hiold
        · rw [glueTrees_induce_right hdisj hinv.tree_edges haU, embedInduced_induce]
          have hsub : (⟨st1.root next, hroot'_mem next hi⟩ : P.clusterSet next) = ⟨b, hb_next⟩ :=
            Subtype.ext hroot_next
          rw [hsub]
          exact hspt next b hb_next
        · rw [glueTrees_induce_subset_left hdisj (P.clusterSet_subset_unionSet hiold)
            hT_new_edges hb_next]
          have hsub : (⟨st1.root i, hroot'_mem i hi⟩ : P.clusterSet i) =
              ⟨st.root i, hinv.root_mem i hiold⟩ := Subtype.ext (hold1 i hiold).2
          rw [hsub]
          exact hinv.cluster_spt i hiold
      dis_visited := fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | hiold
        · rw [hdis_next, hroot_next,
            glueTrees_vertexDist_bridge hdisj hinv.tree_edges hT_new_edges hinv.tree_isTree
              hT_new_tree haU hb_next hw'_tree hsU]
        · rw [(hold1 i hiold).1, (hold1 i hiold).2, hinv.dis_visited i hiold,
            glueTrees_vertexDist_left hdisj hinv.tree_edges hT_new_edges hinv.tree_isTree
              hT_new_tree haU hb_next hw'_tree hsU
              (P.clusterSet_subset_unionSet hiold (hinv.root_mem i hiold))]
      dist_decomp := fun i hi u hu ↦ by
        rcases Finset.mem_insert.mp hi with rfl | hiold
        · rw [hroot_next,
            glueTrees_vertexDist_cross hdisj hinv.tree_edges hT_new_edges hinv.tree_isTree
              hT_new_tree haU hb_next hw'_tree hsU hu,
            glueTrees_vertexDist_bridge hdisj hinv.tree_edges hT_new_edges hinv.tree_isTree
              hT_new_tree haU hb_next hw'_tree hsU,
            glueTrees_vertexDist_right hdisj hinv.tree_edges hT_new_edges hinv.tree_isTree
              hT_new_tree haU hb_next hw'_tree hb_next hu]
        · rw [(hold1 i hiold).2,
            glueTrees_vertexDist_left hdisj hinv.tree_edges hT_new_edges hinv.tree_isTree
              hT_new_tree haU hb_next hw'_tree hsU (P.clusterSet_subset_unionSet hiold hu),
            glueTrees_vertexDist_left hdisj hinv.tree_edges hT_new_edges hinv.tree_isTree
              hT_new_tree haU hb_next hw'_tree hsU
              (P.clusterSet_subset_unionSet hiold (hinv.root_mem i hiold)),
            glueTrees_vertexDist_left hdisj hinv.tree_edges hT_new_edges hinv.tree_isTree
              hT_new_tree haU hb_next hw'_tree
              (P.clusterSet_subset_unionSet hiold (hinv.root_mem i hiold))
              (P.clusterSet_subset_unionSet hiold hu)]
          exact hinv.dist_decomp i hiold u hu
      localRoot_inv := fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | hiold
        · right
          have hsub : (⟨st1.root next, P.clusterSet_subset_unionSet hi (hroot'_mem next hi)⟩ :
              P.unionSet (insert next st.visited)) =
              ⟨b, P.clusterSet_subset_unionSet (Finset.mem_insert_self next st.visited) hb_next⟩ :=
            Subtype.ext hroot_next
          rw [hsub, hparent_glue_bridge]
          exact Set.disjoint_left.mp hdisj haU
        · rcases hinv.localRoot_inv i hiold with hsr | hpar
          · exact Or.inl ((hold1 i hiold).2.trans hsr)
          · right
            by_cases hsr : st1.root i = s
            · exact absurd ((hold1 i hiold).2.symm.trans hsr) (by
                intro heq
                have := hinv.tree_isTree.parent_self ⟨s, hsU⟩
                have hsub : (⟨st.root i, P.clusterSet_subset_unionSet hiold
                    (hinv.root_mem i hiold)⟩ : P.unionSet st.visited) = ⟨s, hsU⟩ :=
                  Subtype.ext heq
                rw [hsub, this] at hpar
                exact hpar (heq ▸ hinv.root_mem i hiold))
            · have hsub : (⟨st1.root i, P.clusterSet_subset_unionSet hi (hroot'_mem i hi)⟩ :
                  P.unionSet (insert next st.visited)) =
                  ⟨st.root i, P.mem_unionSet_iff.mpr
                    (Finset.mem_insert_of_mem (P.mem_unionSet_iff.mp
                      (P.clusterSet_subset_unionSet hiold (hinv.root_mem i hiold))))⟩ :=
                Subtype.ext (hold1 i hiold).2
              rw [hsub, hparent_glue_old (st.root i)
                (P.clusterSet_subset_unionSet hiold (hinv.root_mem i hiold))
                ((hold1 i hiold).2 ▸ hsr)]
              exact hpar
      unvisited_spec := fun i hi ↦ by
        have hiold : i ∉ st.visited := fun h ↦ hi (Finset.mem_insert_of_mem h)
        rcases hunvis1 i hiold with htop | ⟨a', b', hte, ha'U, hb', hr', hab', hdis'⟩
        · exact Or.inl htop
        · refine Or.inr ⟨a', b', hte,
            P.mem_unionSet_iff.mpr (Finset.mem_insert_of_mem (P.mem_unionSet_iff.mp ha'U)),
            hb', hr', hab', ?_⟩
          rw [hdis', glueTrees_vertexDist_left hdisj hinv.tree_edges hT_new_edges
            hinv.tree_isTree hT_new_tree haU hb_next hw'_tree hsU ha'U]
      frontier_covered := fun j hj hjne i hi a' ha' b' hb' hab' ↦ by
        have hjold : j ∈ st.visited := (Finset.mem_insert.mp hj).resolve_left hjne
        have hiold : i ∉ st.visited := fun h ↦ hi (Finset.mem_insert_of_mem h)
        exact hcov1 j hjold i hiold a' ha' b' hb' hab' }

/-- Inductive invariant preservation across `n ≤ k - 1` iterations of Algorithm 1. -/
theorem nrgaIterate_inv [Finite V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} (hG : G.Connected) {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    {P : ClusterPartition V ι} {s : V}
    {spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i)}
    (hspt : IsClusterSPTOracle G w P spt)
    {chooseEdge : NRGAStage V ι → ι → Option (V × V)}
    (hedge : ∀ st, IsValidEdgeChoice G P st.visited st.cur (chooseEdge st))
    {chooseMin : NRGAStage V ι → ι}
    (hmin : ∀ st, (Finset.univ \ st.visited).Nonempty → IsMinUnvisited st (chooseMin st)) :
    ∀ (n : ℕ) (st : NRGAStage V ι), NRGAInv G w P s st →
      st.visited.card + n ≤ Fintype.card ι →
      let st' := nrgaIterate w P spt chooseEdge chooseMin n st
      NRGAInv G w P s st' ∧ st'.visited.card = st.visited.card + n := by
  intro n
  induction n with
  | zero =>
    intro st hinv _
    exact ⟨hinv, rfl⟩
  | succ n ih =>
    intro st hinv hle
    have hQne : (Finset.univ \ st.visited).Nonempty := by
      have hlt : st.visited.card < (Finset.univ : Finset ι).card := by
        rw [Finset.card_univ]
        omega
      rw [Finset.sdiff_nonempty]
      intro hsub
      exact absurd (Finset.card_le_card hsub) (not_le.mpr hlt)
    obtain ⟨hinv1, hcard1⟩ :=
      nrgaStep_preserves_inv hG hw hspt hmin hinv hQne (hedge st)
    obtain ⟨hinv2, hcard2⟩ := ih _ hinv1 (by omega)
    refine ⟨hinv2, ?_⟩
    change (nrgaIterate w P spt chooseEdge chooseMin n
      (nrgaStep w P spt chooseMin (chooseEdge st) st)).visited.card = st.visited.card + (n + 1)
    omega

/-- Extract full CluSPT feasibility, intra-cluster SPT optimality, and exact local-root/distance
correspondence from `NRGAInv` once `visited = Finset.univ`. -/
theorem nrgaInv_final_isCluSPTSolution [Fintype ι]
    {G : SimpleGraph V} {w : Sym2 V → ℝ} {P : ClusterPartition V ι} {s : V}
    {st : NRGAStage V ι} (hinv : NRGAInv G w P s st) (hfull : st.visited = Finset.univ) :
    ∃ (hSol : IsCluSPTSolution G P st.tree),
      (∀ i : ι, localRoot hSol s i = st.root i) ∧
      (∀ i : ι, IsShortestPathTree (G.induce (P.clusterSet i))
        (inducedWeight w (P.clusterSet i))
        ⟨st.root i, hinv.root_mem i (hfull ▸ Finset.mem_univ i)⟩
        (st.tree.induce (P.clusterSet i))) ∧
      (∀ i : ι, st.dis i = ↑(st.tree.vertexDist w s (st.root i))) := by
  have htree_univ : (st.tree.induce Set.univ).IsTree := by
    have h := hinv.tree_isTree
    rwa [hfull, P.unionSet_univ] at h
  have hT_tree : st.tree.IsTree := isTree_of_isTree_induce_univ htree_univ
  have hSol : IsCluSPTSolution G P st.tree :=
    isCluSPTSolution_iff.mpr ⟨⟨hinv.tree_le, hT_tree⟩, fun i ↦
      (hinv.cluster_spt i (hfull ▸ Finset.mem_univ i)).isSpanningTree.2.connected⟩
  refine ⟨hSol, fun i ↦ ?_, fun i ↦ hinv.cluster_spt i (hfull ▸ Finset.mem_univ i),
    fun i ↦ hinv.dis_visited i (hfull ▸ Finset.mem_univ i)⟩
  have hi : i ∈ st.visited := hfull ▸ Finset.mem_univ i
  refine (localRoot_unique hSol s i ⟨hinv.root_mem i hi, ?_⟩).symm
  rcases hinv.localRoot_inv i hi with hsr | hpar
  · exact Or.inl hsr
  · right
    let iso : st.tree.induce (P.unionSet st.visited) ≃g st.tree :=
      { toFun := Subtype.val
        invFun := fun x ↦ ⟨x, by rw [hfull, P.unionSet_univ]; trivial⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    let s0 : P.unionSet st.visited :=
      ⟨s, P.clusterSet_subset_unionSet hinv.rootCluster_mem (P.mem_rootCluster s)⟩
    let u0 : P.unionSet st.visited :=
      ⟨st.root i, P.clusterSet_subset_unionSet hi (hinv.root_mem i hi)⟩
    by_cases hsr : st.root i = s
    · exact absurd hsr (by
        intro heq
        have hself := hinv.tree_isTree.parent_self s0
        have hsub : u0 = s0 := Subtype.ext heq
        change (hinv.tree_isTree.parent s0 u0).1 ∉ P.clusterSet i at hpar
        rw [hsub, hself] at hpar
        exact hpar (show s ∈ P.clusterSet i from heq ▸ hinv.root_mem i hi))
    · have hlen_iso : ∀ u : P.unionSet st.visited,
          (hT_tree.pathTo s u.1).length = (hinv.tree_isTree.pathTo s0 u).length := by
        intro u
        have hpeq : ((hinv.tree_isTree.pathTo s0 u).map iso.toHom).copy rfl rfl =
            hT_tree.pathTo s u.1 :=
          hT_tree.eq_pathTo s
            (by simpa using (hinv.tree_isTree.isPath_pathTo s0 u).map iso.injective)
        rw [← hpeq, Walk.length_copy, Walk.length_map]
      have hu0_ne : u0 ≠ s0 := fun h ↦ hsr (congrArg Subtype.val h)
      have hadj0 : st.tree.Adj u0.1 (hinv.tree_isTree.parent s0 u0).1 :=
        hinv.tree_isTree.adj_parent s0 hu0_ne
      rcases (hT_tree.adj_iff_parent s).mp hadj0 with ⟨-, hpeq⟩ | ⟨hpne, hpeq⟩
      · exact hpeq ▸ hpar
      · have h1 := hT_tree.length_pathTo_parent s hpne
        have h2 := hinv.tree_isTree.length_pathTo_parent s0 hu0_ne
        rw [hpeq, hlen_iso, hlen_iso] at h1
        omega

/-- **Main Correctness Theorem for Algorithm 1 (NRGA, `main.tex:331–374`)**:
For every finite connected nonnegatively weighted simple graph `G` and cluster partition `P` whose
induced subgraphs `G[V_i]` are connected, Algorithm 1 terminates in `|ι| - 1` iterations and
always produces a valid feasible CluSPT spanning tree `T`, for *any* valid inter-cluster edge
selection policy (in particular any realization of RGA) and *any* argmin tie-breaker. -/
theorem nrgaRun_isCluSPTSolution [Finite V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} (hG : G.Connected) {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    {P : ClusterPartition V ι} (s : V)
    {spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i)}
    (hspt : IsClusterSPTOracle G w P spt)
    {chooseEdge : NRGAStage V ι → ι → Option (V × V)}
    (hedge : ∀ st, IsValidEdgeChoice G P st.visited st.cur (chooseEdge st))
    {chooseMin : NRGAStage V ι → ι}
    (hmin : ∀ st, (Finset.univ \ st.visited).Nonempty → IsMinUnvisited st (chooseMin st)) :
    let final := nrgaRun w P s spt chooseEdge chooseMin
    final.visited = Finset.univ ∧
      ∃ (hSol : IsCluSPTSolution G P final.tree),
        (∀ i : ι, localRoot hSol s i = final.root i) ∧
        (∀ i : ι, IsShortestPathTree (G.induce (P.clusterSet i))
          (inducedWeight w (P.clusterSet i)) ⟨localRoot hSol s i, localRoot_mem hSol s i⟩
          (final.tree.induce (P.clusterSet i))) ∧
        (∀ i : ι, final.dis i = ↑(final.tree.vertexDist w s (final.root i))) := by
  intro final
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨P.rootCluster s⟩
  have hinit := nrgaInit_inv hw s hspt
  have hinit_card : (nrgaInit P s spt).visited.card = 1 := Finset.card_singleton _
  obtain ⟨hinv, hcard⟩ := nrgaIterate_inv hG hw hspt hedge hmin (Fintype.card ι - 1)
    (nrgaInit P s spt) hinit (by omega)
  have hcard' : final.visited.card = Fintype.card ι := by
    change (nrgaIterate w P spt chooseEdge chooseMin (Fintype.card ι - 1)
      (nrgaInit P s spt)).visited.card = Fintype.card ι
    omega
  have hinv' : NRGAInv G w P s final := hinv
  have hfull : final.visited = Finset.univ := Finset.eq_univ_of_card final.visited hcard'
  obtain ⟨hSol, hroots, hspts, hdis⟩ := nrgaInv_final_isCluSPTSolution hinv' hfull
  refine ⟨hfull, hSol, hroots, fun i ↦ ?_, hdis⟩
  have hsub : (⟨localRoot hSol s i, localRoot_mem hSol s i⟩ : P.clusterSet i) =
      ⟨final.root i, hinv'.root_mem i (hfull ▸ Finset.mem_univ i)⟩ := Subtype.ext (hroots i)
  rw [hsub]
  exact hspts i

end LoopInvariant

section ProbabilisticSemantics

variable {V ι : Type*}

/-- Probabilistic RGA edge selection for a single unvisited cluster `i ∉ st.visited`
(`main.tex:229–245, 346–356`): sample `h` uniformly from `rgaWeightRange P (univ \ st.visited) i`,
then sample `(a, b)` from `rgaPMF` on `interClusterEdges G P st.cur i` with score `rgaScore` and
greediness parameter `γ` (returning `none` when no edge connects `V_{st.cur}` and `V_i`). -/
noncomputable def nrgaChooseEdgePMF [Fintype V] [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : Sym2 V → ℝ}
    (hwpos : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b))
    (P : ClusterPartition V ι) (st : NRGAStage V ι) (γ : ℝ)
    (hTreeLe : st.tree ≤ G) (i : ι) : PMF (Option (V × V)) :=
  if hi : i ∉ st.visited then
    let Q := Finset.univ \ st.visited
    let E' := interClusterEdges G P st.cur i
    if hE' : E'.Nonempty then
      (Cslib.Probability.PMF.uniformOfFinset (rgaWeightRange P Q i)
        (rgaWeightRange_nonempty (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩))).bind fun h ↦
          if hh : h ∈ rgaWeightRange P Q i then
            (rgaPMF E' hE'
              (rgaScore G w P (st.tree.vertexDist w (st.root st.cur)) (h : ℝ))
              (fun e he ↦ by
                have hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b) := fun _ _ hab ↦ (hwpos hab).le
                have hwT : ∀ ⦃a b : V⦄, st.tree.Adj a b → 0 ≤ w s(a, b) :=
                  fun _ _ hab ↦ hw0 (hTreeLe hab)
                exact rgaScore_pos hw0 P (Nat.cast_pos.mpr (pos_of_mem_rgaWeightRange hh))
                  (SimpleGraph.vertexDist_nonneg hwT _ _)
                  (hwpos (mem_interClusterEdges_iff.mp he).2.2))
              γ).map some
          else PMF.pure none
    else PMF.pure none
  else PMF.pure none

/-- Independent product distribution over `edgeChoice : ι → Option (V × V)` across a list of
cluster indices. -/
noncomputable def nrgaSampleChoicesListPMF [Fintype V] [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : Sym2 V → ℝ}
    (hwpos : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b))
    (P : ClusterPartition V ι) (st : NRGAStage V ι) (γ : ℝ)
    (hTreeLe : st.tree ≤ G) : List ι → PMF (ι → Option (V × V))
  | [] => PMF.pure (fun _ ↦ none)
  | i :: L =>
    (nrgaSampleChoicesListPMF G hwpos P st γ hTreeLe L).bind fun f ↦
      (nrgaChooseEdgePMF G hwpos P st γ hTreeLe i).map fun opt ↦
        Function.update f i opt

/-- Support characterization of `nrgaChooseEdgePMF`: every outcome in the support is a valid edge
selection for cluster `i`. -/
private theorem nrgaChooseEdgePMF_support [Fintype V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ℝ}
    (hwpos : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b))
    {P : ClusterPartition V ι} {st : NRGAStage V ι} (γ : ℝ)
    (hTreeLe : st.tree ≤ G) {i : ι} (hi : i ∉ st.visited) {opt : Option (V × V)}
    (hopt : opt ∈ (nrgaChooseEdgePMF G hwpos P st γ hTreeLe i).support) :
    (∀ a b, opt = some (a, b) → a ∈ P.clusterSet st.cur ∧ b ∈ P.clusterSet i ∧ G.Adj a b) ∧
    ((∃ a ∈ P.clusterSet st.cur, ∃ b ∈ P.clusterSet i, G.Adj a b) → opt.isSome) := by
  simp only [nrgaChooseEdgePMF, hi, not_false_eq_true, ↓reduceDIte] at hopt
  by_cases hE' : (interClusterEdges G P st.cur i).Nonempty
  · simp only [hE', ↓reduceDIte, PMF.mem_support_bind_iff] at hopt
    obtain ⟨h, hh_supp, hopt'⟩ := hopt
    have hh : h ∈ rgaWeightRange P (Finset.univ \ st.visited) i :=
      (Cslib.Probability.PMF.mem_support_uniformOfFinset_iff _ _).mp hh_supp
    simp only [hh, ↓reduceDIte, PMF.mem_support_map_iff] at hopt'
    obtain ⟨e, he_supp, rfl⟩ := hopt'
    have he : e ∈ interClusterEdges G P st.cur i := (mem_support_rgaPMF_iff _ _ _ _ _ _).mp he_supp
    obtain ⟨h1, h2, h3⟩ := mem_interClusterEdges_iff.mp he
    refine ⟨fun a b hab ↦ ?_, fun _ ↦ rfl⟩
    have heq : e = (a, b) := Option.some.inj hab
    subst heq
    exact ⟨P.mem_clusterSet_iff.mpr h1, P.mem_clusterSet_iff.mpr h2, h3⟩
  · simp only [hE', ↓reduceDIte, PMF.support_pure, Set.mem_singleton_iff] at hopt
    subst hopt
    refine ⟨fun _ _ h ↦ (nomatch h), fun ⟨a, ha, b, hb, hab⟩ ↦ ?_⟩
    exact absurd ⟨(a, b), mem_interClusterEdges_iff.mpr
      ⟨P.mem_clusterSet_iff.mp ha, P.mem_clusterSet_iff.mp hb, hab⟩⟩ hE'

/-- Support characterization of `nrgaSampleChoicesListPMF`: when `L` covers all clusters, every
sampled choice function in the support satisfies `IsValidEdgeChoice`. -/
private theorem nrgaSampleChoicesListPMF_support [Fintype V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ℝ}
    (hwpos : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b))
    {P : ClusterPartition V ι} {st : NRGAStage V ι} (γ : ℝ)
    (hTreeLe : st.tree ≤ G) (L : List ι) :
    ∀ {f : ι → Option (V × V)},
      f ∈ (nrgaSampleChoicesListPMF G hwpos P st γ hTreeLe L).support →
      ∀ i ∈ L, i ∉ st.visited →
        (∀ a b, f i = some (a, b) → a ∈ P.clusterSet st.cur ∧ b ∈ P.clusterSet i ∧ G.Adj a b) ∧
        ((∃ a ∈ P.clusterSet st.cur, ∃ b ∈ P.clusterSet i, G.Adj a b) → (f i).isSome) := by
  induction L with
  | nil =>
    intro _ _ i hi
    simp at hi
  | cons j L ih =>
    intro f hf i hi hnotVis
    simp only [nrgaSampleChoicesListPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hf
    obtain ⟨g, hg, opt, hopt, rfl⟩ := hf
    by_cases hij : i = j
    · subst hij
      simpa only [Function.update_self] using nrgaChooseEdgePMF_support hwpos γ hTreeLe hnotVis hopt
    · rw [Function.update_of_ne hij]
      have hiL : i ∈ L := (List.mem_cons.mp hi).resolve_left hij
      exact ih hg i hiL hnotVis

/-- One randomized iteration of Algorithm 1 (NRGA) as a Markov transition `PMF (NRGAStage V ι)`
(`main.tex:343–370`). -/
noncomputable def nrgaStepPMF [Fintype V] [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : Sym2 V → ℝ}
    (hwpos : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b))
    (P : ClusterPartition V ι)
    (spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i))
    (chooseMin : NRGAStage V ι → ι) (γ : ℝ) (st : NRGAStage V ι) : PMF (NRGAStage V ι) := by
  classical
  exact if hTreeLe : st.tree ≤ G then
    let allClusters : List ι := List.ofFn (Fintype.equivFin ι).symm
    (nrgaSampleChoicesListPMF G hwpos P st γ hTreeLe allClusters).map fun edgeChoice ↦
      nrgaStep w P spt chooseMin edgeChoice st
  else PMF.pure st

/-- Iterate the randomized NRGA Markov kernel `n` times. -/
noncomputable def nrgaIteratePMF [Fintype V] [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : Sym2 V → ℝ}
    (hwpos : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b))
    (P : ClusterPartition V ι)
    (spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i))
    (chooseMin : NRGAStage V ι → ι) (γ : ℝ) : ℕ → NRGAStage V ι → PMF (NRGAStage V ι)
  | 0, st => PMF.pure st
  | n + 1, st =>
    (nrgaStepPMF G hwpos P spt chooseMin γ st).bind
      (nrgaIteratePMF G hwpos P spt chooseMin γ n)

/-- Output spanning-tree distribution `PMF (SimpleGraph V)` produced by Algorithm 1 (NRGA)
(`main.tex:331–374`). -/
noncomputable def nrgaTreePMF [Fintype V] [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : Sym2 V → ℝ}
    (hwpos : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b))
    (P : ClusterPartition V ι) (s : V)
    (spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i))
    (chooseMin : NRGAStage V ι → ι) (γ : ℝ) : PMF (SimpleGraph V) :=
  (nrgaIteratePMF G hwpos P spt chooseMin γ (Fintype.card ι - 1) (nrgaInit P s spt)).map
    NRGAStage.tree

/-- Inductive support soundness for `nrgaIteratePMF`. -/
private theorem nrgaIteratePMF_support_inv [Fintype V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {w : Sym2 V → ℝ}
    (hwpos : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b))
    {P : ClusterPartition V ι} {s : V}
    {spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i)}
    (hspt : IsClusterSPTOracle G w P spt)
    {chooseMin : NRGAStage V ι → ι}
    (hmin : ∀ st, (Finset.univ \ st.visited).Nonempty → IsMinUnvisited st (chooseMin st))
    (γ : ℝ) :
    ∀ (n : ℕ) (st : NRGAStage V ι), NRGAInv G w P s st →
      st.visited.card + n ≤ Fintype.card ι →
      ∀ st' ∈ (nrgaIteratePMF G hwpos P spt chooseMin γ n st).support,
        NRGAInv G w P s st' ∧ st'.visited.card = st.visited.card + n := by
  have hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b) := fun _ _ hab ↦ (hwpos hab).le
  intro n
  induction n with
  | zero =>
    intro st hinv _ st' hst'
    simp only [nrgaIteratePMF, PMF.support_pure, Set.mem_singleton_iff] at hst'
    subst hst'
    exact ⟨hinv, rfl⟩
  | succ n ih =>
    intro st hinv hle st' hst'
    simp only [nrgaIteratePMF, PMF.mem_support_bind_iff] at hst'
    obtain ⟨st1, hst1, hst'⟩ := hst'
    simp only [nrgaStepPMF, hinv.tree_le, ↓reduceDIte, PMF.mem_support_map_iff] at hst1
    obtain ⟨edgeChoice, hchoice_supp, rfl⟩ := hst1
    have hvalid : IsValidEdgeChoice G P st.visited st.cur edgeChoice := by
      intro i hi
      have hmem : i ∈ List.ofFn (Fintype.equivFin ι).symm := by
        rw [List.mem_ofFn]
        exact ⟨Fintype.equivFin ι i, (Fintype.equivFin ι).symm_apply_apply i⟩
      exact nrgaSampleChoicesListPMF_support hwpos γ hinv.tree_le _ hchoice_supp i hmem hi
    have hQne : (Finset.univ \ st.visited).Nonempty := by
      have hlt : st.visited.card < (Finset.univ : Finset ι).card := by
        rw [Finset.card_univ]
        omega
      rw [Finset.sdiff_nonempty]
      intro hsub
      exact absurd (Finset.card_le_card hsub) (not_le.mpr hlt)
    obtain ⟨hinv1, hcard1⟩ := nrgaStep_preserves_inv hG hw0 hspt hmin hinv hQne hvalid
    obtain ⟨hinv2, hcard2⟩ := ih _ hinv1 (by omega) st' hst'
    exact ⟨hinv2, by omega⟩

/-- **Probabilistic Support Soundness of Algorithm 1 (NRGA)**: every spanning tree `T` in the
support of `nrgaTreePMF` is a valid feasible CluSPT solution (`main.tex:331–374`). -/
theorem nrgaTreePMF_support_isCluSPTSolution [Fintype V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {w : Sym2 V → ℝ}
    (hwpos : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b))
    {P : ClusterPartition V ι} (s : V)
    {spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i)}
    (hspt : IsClusterSPTOracle G w P spt)
    {chooseMin : NRGAStage V ι → ι}
    (hmin : ∀ st, (Finset.univ \ st.visited).Nonempty → IsMinUnvisited st (chooseMin st))
    (γ : ℝ) {T : SimpleGraph V}
    (hT : T ∈ (nrgaTreePMF G hwpos P s spt chooseMin γ).support) :
    IsCluSPTSolution G P T := by
  have hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b) := fun _ _ hab ↦ (hwpos hab).le
  simp only [nrgaTreePMF, PMF.mem_support_map_iff] at hT
  obtain ⟨st, hst, rfl⟩ := hT
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨P.rootCluster s⟩
  have hinit := nrgaInit_inv hw0 s hspt
  have hinit_card : (nrgaInit P s spt).visited.card = 1 := Finset.card_singleton _
  obtain ⟨hinv, hcard⟩ := nrgaIteratePMF_support_inv hG hwpos hspt hmin γ (Fintype.card ι - 1)
    (nrgaInit P s spt) hinit (by omega) st hst
  have hfull : st.visited = Finset.univ := Finset.eq_univ_of_card st.visited (by omega)
  exact (nrgaInv_final_isCluSPTSolution hinv hfull).choose

/-- **Probability-1 Feasibility of Algorithm 1 (NRGA)**: the randomized execution `nrgaTreePMF`
outputs a feasible CluSPT spanning tree with probability `1`. -/
theorem nrgaTreePMF_prob_isCluSPTSolution [Fintype V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {w : Sym2 V → ℝ}
    (hwpos : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b))
    {P : ClusterPartition V ι} (s : V)
    {spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i)}
    (hspt : IsClusterSPTOracle G w P spt)
    {chooseMin : NRGAStage V ι → ι}
    (hmin : ∀ st, (Finset.univ \ st.visited).Nonempty → IsMinUnvisited st (chooseMin st))
    (γ : ℝ) :
    (nrgaTreePMF G hwpos P s spt chooseMin γ).toOuterMeasure
      {T : SimpleGraph V | IsCluSPTSolution G P T} = 1 := by
  let p := nrgaTreePMF G hwpos P s spt chooseMin γ
  rw [PMF.toOuterMeasure_apply]
  have heq : (∑' T : SimpleGraph V,
      {T : SimpleGraph V | IsCluSPTSolution G P T}.indicator p T) = ∑' T : SimpleGraph V, p T := by
    refine tsum_congr fun T ↦ ?_
    by_cases hT : T ∈ p.support
    · exact Set.indicator_of_mem (nrgaTreePMF_support_isCluSPTSolution hG hwpos s hspt hmin γ hT) _
    · have hp0 : p T = 0 := (PMF.mem_support_iff p T).not.mp hT |> not_not.mp
      by_cases hmem : IsCluSPTSolution G P T
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem, hp0]
  rw [heq, p.tsum_coe]

end ProbabilisticSemantics

end Papers.arxiv_2005_04095
