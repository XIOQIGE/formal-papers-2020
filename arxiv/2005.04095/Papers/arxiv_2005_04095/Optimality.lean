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

public import Papers.arxiv_2005_04095.Algorithm
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exactness Regimes, Suboptimality, and Non-Degenerate Witnesses for NRGA

This module establishes the sharp optimality regimes of Algorithm 1 (NRGA,
`main.tex`, Sections 4 and 6), demonstrates strict suboptimality
at `k = 3` clusters explaining the authors' concluding observation (`main.tex:444`), and provides
an unconditional non-degenerate 4-cluster witness jointly satisfying all standing hypotheses of the
main theorems.

## Main results

- `Papers.arxiv_2005_04095.nrgaRun_optimal_single_cluster`: when `k = 1`, NRGA outputs a
  globally optimal CluSPT solution (the shortest-path tree from `s`).
- `Papers.arxiv_2005_04095.nrgaRun_optimal_singleton_clusters`: when every cluster is a
  singleton (`Function.Injective P.clusterOf`), NRGA reduces identically to Dijkstra's algorithm
  and outputs a globally optimal CluSPT solution.
- `Papers.arxiv_2005_04095.nrgaRun_greedy_optimal_two_clusters`: when `k = 2`, the random
  multiplier is forced to `h = |V_2|` and deterministic greedy selection minimizing `rgaScore`
  outputs a globally optimal CluSPT solution.
- `Papers.arxiv_2005_04095.nrga_suboptimal_three_clusters`: on a 5-vertex, 3-cluster positive
  weighted graph where every inter-cluster cut has at most one edge, every execution of NRGA
  outputs a strictly suboptimal CluSPT solution (cost `208` vs. `111`), directly reflecting the
  Step 2.2 distance-only update remarked in Section 6 (`main.tex:444`).
- `Papers.arxiv_2005_04095.nrga_nondegenerate_four_cluster_witness`: unconditional witness on
  an 8-vertex, 4-cluster positively weighted graph with competing inter-cluster edges confirming
  joint satisfiability of all standing hypotheses of the main theorems.
-/

public section

namespace Papers.arxiv_2005_04095

open SimpleGraph

section SingleCluster

variable {V ι : Type*}

/-- When there is only a single cluster (`Fintype.card ι = 1`), Algorithm 1 terminates in `0`
iterations and produces a globally optimal CluSPT solution (the shortest-path tree from `s`). -/
theorem nrgaRun_optimal_single_cluster [Fintype V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} (hG : G.Connected) {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    {P : ClusterPartition V ι} (hcard : Fintype.card ι = 1) (s : V)
    {spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i)}
    (hspt : IsClusterSPTOracle G w P spt)
    {chooseEdge : NRGAStage V ι → ι → Option (V × V)}
    (hedge : ∀ st, IsValidEdgeChoice G P st.visited st.cur (chooseEdge st))
    {chooseMin : NRGAStage V ι → ι}
    (hmin : ∀ st, (Finset.univ \ st.visited).Nonempty → IsMinUnvisited st (chooseMin st)) :
    IsOptimalCluSPT G w P s (nrgaRun w P s spt chooseEdge chooseMin).tree := by
  obtain ⟨-, hSol, -, hspts, -⟩ :=
    nrgaRun_isCluSPTSolution hG hw s hspt hedge hmin
  refine isOptimalCluSPT_iff.mpr ⟨hSol, fun T' hT' ↦ ?_⟩
  let c₀ := P.rootCluster s
  have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  have hclu_univ : P.clusterSet c₀ = Set.univ := by
    ext x
    simp [P.mem_clusterSet_iff, Subsingleton.elim (P.clusterOf x) c₀]
  have hwT : ∀ ⦃a b : V⦄, (nrgaRun w P s spt chooseEdge chooseMin).tree.Adj a b → 0 ≤ w s(a, b) :=
    fun _ _ h ↦ hw (hSol.isSpanningTree.1 h)
  have hG0 : (G.induce (P.clusterSet c₀)).Connected :=
    (hSol.cluster_connected c₀).mono (fun _ _ h ↦ hSol.isSpanningTree.1 h)
  rw [cluSPTCost_eq_sum, cluSPTCost_eq_sum]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hv : v ∈ P.clusterSet c₀ := hclu_univ ▸ Set.mem_univ v
  have hs_mem : s ∈ P.clusterSet c₀ := P.mem_rootCluster s
  have hdist_eq : (nrgaRun w P s spt chooseEdge chooseMin).tree.vertexDist w s v =
      G.vertexDist w s v := by
    have h1 := vertexDist_eq_induce_of_edges_subset
      (T := (nrgaRun w P s spt chooseEdge chooseMin).tree) (U := P.clusterSet c₀)
      (fun _ _ _ ↦ ⟨hclu_univ ▸ Set.mem_univ _, hclu_univ ▸ Set.mem_univ _⟩)
      hwT hs_mem hv ((hSol.cluster_connected c₀) ⟨s, hs_mem⟩ ⟨v, hv⟩)
    have h2 := vertexDist_eq_induce_of_edges_subset (T := G) (U := P.clusterSet c₀)
      (fun _ _ _ ↦ ⟨hclu_univ ▸ Set.mem_univ _, hclu_univ ▸ Set.mem_univ _⟩)
      hw hs_mem hv (hG0 ⟨s, hs_mem⟩ ⟨v, hv⟩)
    have hspt0 := hspts c₀
    have hlr : localRoot hSol s c₀ = s := localRoot_rootCluster hSol s
    have hsub_s : (⟨localRoot hSol s c₀, localRoot_mem hSol s c₀⟩ : P.clusterSet c₀) =
        ⟨s, hs_mem⟩ := Subtype.ext hlr
    rw [hsub_s] at hspt0
    rw [h1, h2, hspt0.vertexDist_eq ⟨v, hv⟩]
  rw [hdist_eq]
  exact vertexDist_le_of_le hT'.isSpanningTree.1 hw (hT'.isSpanningTree.2.connected s v)

end SingleCluster

section SingletonClusters

variable {V ι : Type*}

/-- Dijkstra loop invariant maintained by NRGA when every cluster is a singleton. -/
private structure DijkstraSingletonInv (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (P : ClusterPartition V ι) (s : V) (st : NRGAStage V ι) : Prop where
  visited_exact : ∀ j ∈ st.visited, ∀ v ∈ P.clusterSet j, st.dis j = ↑(G.vertexDist w s v)
  frontier_le : ∀ j ∈ st.visited, j ≠ st.cur → ∀ i ∉ st.visited,
    ∀ u ∈ P.clusterSet j, ∀ v ∈ P.clusterSet i, G.Adj u v →
      st.dis i ≤ ↑(G.vertexDist w s u + w s(u, v))

/-- Boundary edge extraction along a walk `p : G.Walk s t` leaving a vertex subset `S`. -/
private theorem exists_boundary_edge_of_walk {G : SimpleGraph V}
    {w : Sym2 V → ℝ} (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    {S : Set V} {s : V} :
    ∀ {u t : V} (pref : G.Walk s u) (q : G.Walk u t), u ∈ S → t ∉ S →
      ∃ a ∈ S, ∃ b ∉ S, G.Adj a b ∧
        G.vertexDist w s a + w s(a, b) ≤
          SimpleGraph.walkLength w pref + SimpleGraph.walkLength w q := by
  intro u t pref q
  induction q with
  | nil =>
    intro hu ht
    exact absurd hu ht
  | @cons u x t hadj q ih =>
    intro hu ht
    by_cases hx : x ∈ S
    · obtain ⟨a, ha, b, hb, hab, hle⟩ := ih (pref.append hadj.toWalk) hx ht
      refine ⟨a, ha, b, hb, hab, ?_⟩
      rw [SimpleGraph.walkLength_append, SimpleGraph.walkLength_toWalk] at hle
      rw [SimpleGraph.walkLength_cons]
      linarith
    · refine ⟨u, hu, x, hx, hadj, ?_⟩
      have hdu : G.vertexDist w s u ≤ SimpleGraph.walkLength w pref :=
        SimpleGraph.vertexDist_le hw pref
      have hq0 : 0 ≤ SimpleGraph.walkLength w q := SimpleGraph.walkLength_nonneg w hw q
      rw [SimpleGraph.walkLength_cons]
      linarith

/-- Step preservation of `DijkstraSingletonInv` under `nrgaStep` when `P.clusterOf` is injective
(all clusters are singletons). -/
private theorem nrgaStep_preserves_dijkstra [Finite V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} (hG : G.Connected) {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    {P : ClusterPartition V ι} (hinj : Function.Injective P.clusterOf) {s : V}
    {spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i)}
    (hspt : IsClusterSPTOracle G w P spt)
    {chooseMin : NRGAStage V ι → ι}
    (hmin : ∀ st, (Finset.univ \ st.visited).Nonempty → IsMinUnvisited st (chooseMin st))
    {st : NRGAStage V ι} (hinv : NRGAInv G w P s st)
    (hdijk : DijkstraSingletonInv G w P s st)
    (hQne : (Finset.univ \ st.visited).Nonempty)
    {edgeChoice : ι → Option (V × V)}
    (hvalid : IsValidEdgeChoice G P st.visited st.cur edgeChoice) :
    DijkstraSingletonInv G w P s (nrgaStep w P spt chooseMin edgeChoice st) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let st1 := nrgaRelax w st edgeChoice
  let st' := nrgaStep w P spt chooseMin edgeChoice st
  obtain ⟨hinv', hcard'⟩ := nrgaStep_preserves_inv hG hw hspt hmin hinv hQne hvalid
  have hsingleton : ∀ {i : ι} {x y : V}, x ∈ P.clusterSet i → y ∈ P.clusterSet i → x = y :=
    fun hx hy ↦ hinj ((P.mem_clusterSet_iff.mp hx).trans (P.mem_clusterSet_iff.mp hy).symm)
  have hcur_dis : st.dis st.cur = ↑(G.vertexDist w s (st.root st.cur)) :=
    hdijk.visited_exact st.cur hinv.cur_mem (st.root st.cur) (hinv.root_mem st.cur hinv.cur_mem)
  have hwT : ∀ ⦃a b : V⦄, st.tree.Adj a b → 0 ≤ w s(a, b) := fun _ _ h ↦ hw (hinv.tree_le h)
  have hst1_vis : st1.visited = st.visited := nrgaRelax_visited w st edgeChoice
  have hst1_front : ∀ j ∈ st.visited, ∀ i ∉ st.visited,
      ∀ u ∈ P.clusterSet j, ∀ v ∈ P.clusterSet i, G.Adj u v →
        st1.dis i ≤ ↑(G.vertexDist w s u + w s(u, v)) := by
    intro j hj i hi u hu v hv hab
    by_cases hjc : j = st.cur
    · subst hjc
      have hu_eq : u = st.root st.cur := hsingleton hu (hinv.root_mem st.cur hj)
      have hsome : (edgeChoice i).isSome := hvalid.isSome_of_exists hi ⟨u, hu, v, hv, hab⟩
      obtain ⟨⟨a, b⟩, hch⟩ := Option.isSome_iff_exists.mp hsome
      obtain ⟨ha_cur, hb_i, -⟩ := hvalid.mem_of_eq_some hi hch
      have ha_eq : a = st.root st.cur := hsingleton ha_cur (hinv.root_mem st.cur hj)
      have hb_eq : b = v := hsingleton hb_i hv
      subst ha_eq hb_eq
      rw [hu_eq]
      by_cases hlt :
          (↑(G.vertexDist w s (st.root st.cur) + st.tree.vertexDist w (st.root st.cur)
              (st.root st.cur) + w s(st.root st.cur, b)) : WithTop ℝ) < st.dis i
      · have hrel := (nrgaRelax_of_some_lt w st edgeChoice hi hch hcur_dis hlt).1
        rw [SimpleGraph.vertexDist_self hwT, add_zero] at hrel
        exact hrel.le
      · have hrel := (nrgaRelax_of_some_not_lt w st edgeChoice hi hch hcur_dis hlt).1
        rw [SimpleGraph.vertexDist_self hwT, add_zero] at hlt
        exact hrel.le.trans (le_of_not_gt hlt)
    · exact (nrgaRelax_dis_le w st edgeChoice i).trans
        (hdijk.frontier_le j hj hjc i hi u hu v hv hab)
  let next := chooseMin st1
  have hnext_min : IsMinUnvisited st1 next := hmin st1 (hst1_vis ▸ hQne)
  have hnext_notVis : next ∉ st.visited := hst1_vis ▸ hnext_min.notMem
  have hst'_eq : st' = nrgaExtend P spt st1 next := nrgaStep_eq w P spt chooseMin edgeChoice st
  have hcard_ext : (nrgaExtend P spt st1 next).visited.card = st1.visited.card + 1 := by
    rw [hst1_vis, ← hst'_eq]
    exact hcard'
  obtain ⟨hst'_vis_ext, hst'_cur_ext⟩ := nrgaExtend_visited_of_card_eq_succ P spt st1 hcard_ext
  have hst'_vis : st'.visited = insert next st.visited := by
    rw [hst'_eq, hst'_vis_ext, hst1_vis]
  have hst'_cur : st'.cur = next := by
    rw [hst'_eq, hst'_cur_ext]
  have hst'_dis : st'.dis = st1.dis := by
    rw [hst'_eq, nrgaExtend_dis]
  have hnext_exact : ∀ v ∈ P.clusterSet next, st1.dis next = ↑(G.vertexDist w s v) := by
    intro v hv
    have hv_eq : v = st'.root next :=
      hsingleton hv (hinv'.root_mem next (hst'_vis ▸ Finset.mem_insert_self next st.visited))
    have hle : st1.dis next ≤ ↑(G.vertexDist w s v) := by
      obtain ⟨p, -, hp_len⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw (hG s v)
      have hsU : s ∈ P.unionSet st.visited :=
        P.clusterSet_subset_unionSet hinv.rootCluster_mem (P.mem_rootCluster s)
      have hvU : v ∉ P.unionSet st.visited := fun h ↦
        hnext_notVis (P.mem_clusterSet_iff.mp hv ▸ P.mem_unionSet_iff.mp h)
      obtain ⟨a, haU, b, hbU, hab, hbound⟩ := exists_boundary_edge_of_walk hw Walk.nil p hsU hvU
      rw [SimpleGraph.walkLength_nil, zero_add, hp_len] at hbound
      let j := P.clusterOf a
      let i := P.clusterOf b
      have hj : j ∈ st.visited := P.mem_unionSet_iff.mp haU
      have hi : i ∉ st.visited := fun h ↦ hbU (P.mem_unionSet_iff.mpr h)
      have hdis_i : st1.dis i ≤ ↑(G.vertexDist w s a + w s(a, b)) :=
        hst1_front j hj i hi a (P.mem_clusterSet_self a) b (P.mem_clusterSet_self b) hab
      exact (hnext_min.dis_le (hst1_vis ▸ hi)).trans (hdis_i.trans (WithTop.coe_le_coe.mpr hbound))
    have hge : ↑(G.vertexDist w s v) ≤ st1.dis next := by
      have hdis' := hinv'.dis_visited next (hst'_vis ▸ Finset.mem_insert_self next st.visited)
      rw [hst'_dis, ← hv_eq] at hdis'
      rw [hdis']
      refine WithTop.coe_le_coe.mpr (vertexDist_le_of_le hinv'.tree_le hw ?_)
      have hreach_ind := hinv'.tree_isTree.connected
        ⟨s, P.clusterSet_subset_unionSet hinv'.rootCluster_mem (P.mem_rootCluster s)⟩
        ⟨v, P.clusterSet_subset_unionSet (hst'_vis ▸ Finset.mem_insert_self next st.visited) hv⟩
      obtain ⟨p⟩ := hreach_ind
      exact ⟨p.map (SimpleGraph.Embedding.induce _).toHom⟩
    exact le_antisymm hle hge
  refine ⟨fun j hj v hv ↦ ?_, fun j hj hjne i hi u hu v hv hab ↦ ?_⟩
  · rw [hst'_dis]
    rw [hst'_vis] at hj
    rcases Finset.mem_insert.mp hj with rfl | hjold
    · exact hnext_exact v hv
    · rw [nrgaRelax_dis_of_mem w st edgeChoice hjold]
      exact hdijk.visited_exact j hjold v hv
  · rw [hst'_dis]
    rw [hst'_vis] at hj hi
    have hjold : j ∈ st.visited := (Finset.mem_insert.mp hj).resolve_left (hst'_cur ▸ hjne)
    have hiold : i ∉ st.visited := fun h ↦ hi (Finset.mem_insert_of_mem h)
    exact hst1_front j hjold i hiold u hu v hv hab

/-- **Exactness of NRGA for Singleton Clusters (Reduction to Dijkstra's Algorithm)**:
When every cluster has size `1` (`Function.Injective P.clusterOf`), Algorithm 1 reduces to
Dijkstra's algorithm and produces a globally optimal CluSPT (shortest-path tree of `G`). -/
theorem nrgaRun_optimal_singleton_clusters [Fintype V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} (hG : G.Connected) {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    {P : ClusterPartition V ι} (hinj : Function.Injective P.clusterOf) (s : V)
    {spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i)}
    (hspt : IsClusterSPTOracle G w P spt)
    {chooseEdge : NRGAStage V ι → ι → Option (V × V)}
    (hedge : ∀ st, IsValidEdgeChoice G P st.visited st.cur (chooseEdge st))
    {chooseMin : NRGAStage V ι → ι}
    (hmin : ∀ st, (Finset.univ \ st.visited).Nonempty → IsMinUnvisited st (chooseMin st)) :
    IsOptimalCluSPT G w P s (nrgaRun w P s spt chooseEdge chooseMin).tree := by
  have hind : ∀ (n : ℕ) (st : NRGAStage V ι), NRGAInv G w P s st →
      DijkstraSingletonInv G w P s st → st.visited.card + n ≤ Fintype.card ι →
      DijkstraSingletonInv G w P s (nrgaIterate w P spt chooseEdge chooseMin n st) := by
    intro n
    induction n with
    | zero =>
      intro st _ hdijk _
      rw [nrgaIterate_zero]
      exact hdijk
    | succ n ih =>
      intro st hinv hdijk hle
      rw [nrgaIterate_succ]
      have hQne : (Finset.univ \ st.visited).Nonempty := by
        have hlt : st.visited.card < (Finset.univ : Finset ι).card := by
          rw [Finset.card_univ]; omega
        rw [Finset.sdiff_nonempty]
        intro hsub
        exact absurd (Finset.card_le_card hsub) (not_le.mpr hlt)
      obtain ⟨hinv1, hcard1⟩ := nrgaStep_preserves_inv hG hw hspt hmin hinv hQne (hedge st)
      have hdijk1 := nrgaStep_preserves_dijkstra hG hw hinj hspt hmin hinv hdijk hQne (hedge st)
      exact ih _ hinv1 hdijk1 (by omega)
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨P.rootCluster s⟩
  have hinit := nrgaInit_inv hw s hspt
  have hinit_dijk : DijkstraSingletonInv G w P s (nrgaInit P s spt) := by
    refine ⟨fun j hj v hv ↦ ?_, fun j hj hne ↦ ?_⟩
    · rw [nrgaInit_visited] at hj
      have hjc : j = P.rootCluster s := Finset.mem_singleton.mp hj
      subst hjc
      have hvs : v = s := hinj
        ((P.mem_clusterSet_iff.mp hv).trans (P.mem_clusterSet_iff.mp (P.mem_rootCluster s)).symm)
      subst hvs
      rw [nrgaInit_dis_self, SimpleGraph.vertexDist_self hw]
    · rw [nrgaInit_visited] at hj
      rw [nrgaInit_cur] at hne
      exact absurd (Finset.mem_singleton.mp hj) hne
  have hfinal_dijk : DijkstraSingletonInv G w P s (nrgaRun w P s spt chooseEdge chooseMin) := by
    rw [nrgaRun_eq]
    refine hind (Fintype.card ι - 1) (nrgaInit P s spt) hinit hinit_dijk ?_
    rw [nrgaInit_visited, Finset.card_singleton]
    omega
  obtain ⟨hfull, hSol, hroots, -, hdis⟩ := nrgaRun_isCluSPTSolution hG hw s hspt hedge hmin
  refine isOptimalCluSPT_iff.mpr ⟨hSol, fun T' hT' ↦ ?_⟩
  rw [cluSPTCost_eq_sum, cluSPTCost_eq_sum]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  let i := P.clusterOf v
  have hv_mem : v ∈ P.clusterSet i := P.mem_clusterSet_self v
  have hv_root : (nrgaRun w P s spt chooseEdge chooseMin).root i = v := by
    have hr := localRoot_mem hSol s i
    rw [hroots i] at hr
    exact hinj ((P.mem_clusterSet_iff.mp hr).trans (P.mem_clusterSet_iff.mp hv_mem).symm)
  have hdis1 := hdis i
  have hdis2 := hfinal_dijk.visited_exact i (hfull ▸ Finset.mem_univ i) v hv_mem
  rw [hv_root] at hdis1
  have hdist_eq : (nrgaRun w P s spt chooseEdge chooseMin).tree.vertexDist w s v =
      G.vertexDist w s v := WithTop.coe_injective (hdis1.symm.trans hdis2)
  rw [hdist_eq]
  exact vertexDist_le_of_le hT'.isSpanningTree.1 hw (hT'.isSpanningTree.2.connected s v)

end SingletonClusters

section TwoClusters

variable {V ι : Type*}

/-- **Exactness of Greedy NRGA for Two Clusters (`k = 2`)**:
When `Fintype.card ι = 2`, the random multiplier range `rgaWeightRange` collapses to the singleton
`{|V_{c₁}|}`, and choosing a candidate edge `(a*, b*) ∈ E(V_{c₀}, V_{c₁})` minimizing `rgaScore`
(the deterministic greedy `γ → -∞` limit of `rgaPMF`) yields a globally optimal CluSPT solution! -/
theorem nrgaRun_greedy_optimal_two_clusters [Fintype V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} (hG : G.Connected) {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    {P : ClusterPartition V ι} (hcard : Fintype.card ι = 2) (s : V)
    {spt : ∀ (i : ι) (r : V), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i)}
    (hspt : IsClusterSPTOracle G w P spt)
    {chooseEdge : NRGAStage V ι → ι → Option (V × V)}
    (hedge : ∀ st, IsValidEdgeChoice G P st.visited st.cur (chooseEdge st))
    {chooseMin : NRGAStage V ι → ι}
    (hmin : ∀ st, (Finset.univ \ st.visited).Nonempty → IsMinUnvisited st (chooseMin st))
    (hgreedy : ∀ (i : ι), i ≠ P.rootCluster s → ∀ a b,
      chooseEdge (nrgaInit P s spt) i = some (a, b) →
      ∀ u ∈ P.clusterSet (P.rootCluster s), ∀ v ∈ P.clusterSet i, G.Adj u v →
        rgaScore G w P ((nrgaInit P s spt).tree.vertexDist w s) ((P.clusterFinset i).card : ℝ)
          (a, b) ≤
        rgaScore G w P ((nrgaInit P s spt).tree.vertexDist w s) ((P.clusterFinset i).card : ℝ)
          (u, v)) :
    IsOptimalCluSPT G w P s (nrgaRun w P s spt chooseEdge chooseMin).tree := by
  classical
  let c₀ := P.rootCluster s
  obtain ⟨c₁, hc₁_ne⟩ : ∃ c₁ : ι, c₁ ≠ c₀ := by
    by_contra hall
    push Not at hall
    have hsub : Subsingleton ι := ⟨fun x y ↦ (hall x).trans (hall y).symm⟩
    have := Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  have huniv_two : (Finset.univ : Finset ι) = {c₀, c₁} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
    rw [Finset.card_pair hc₁_ne.symm, Finset.card_univ, hcard]
  have htwo_cases : ∀ i : ι, i = c₀ ∨ i = c₁ := fun i ↦ by
    have : i ∈ ({c₀, c₁} : Finset ι) := huniv_two ▸ Finset.mem_univ i
    exact Finset.mem_insert.mp this |>.imp id Finset.mem_singleton.mp
  let st0 := nrgaInit P s spt
  let final := nrgaRun w P s spt chooseEdge chooseMin
  obtain ⟨-, hSol, hroots, hspts, hdis⟩ := nrgaRun_isCluSPTSolution hG hw s hspt hedge hmin
  have hc₁_notVis : c₁ ∉ st0.visited := by
    rw [nrgaInit_visited, Finset.mem_singleton]
    exact hc₁_ne
  have hex_edge : ∃ a ∈ P.clusterSet c₀, ∃ b ∈ P.clusterSet c₁, G.Adj a b := by
    have hSne : (P.clusterFinset c₀).Nonempty := P.clusterFinset_nonempty c₀
    have hSproper : P.clusterFinset c₀ ≠ Finset.univ := by
      obtain ⟨y, hy⟩ := P.clusterSet_nonempty c₁
      intro heq
      have hyin : y ∈ P.clusterFinset c₀ := heq ▸ Finset.mem_univ y
      exact hc₁_ne ((P.mem_clusterSet_iff.mp hy).symm.trans (P.mem_clusterFinset_iff.mp hyin))
    obtain ⟨e, heG, a, ha, b, hb, rfl⟩ := SimpleGraph.exists_isOutgoingEdge hG hSne hSproper
    have ha0 : P.clusterOf a = c₀ := P.mem_clusterFinset_iff.mp ha
    have hb1 : P.clusterOf b = c₁ := by
      rcases htwo_cases (P.clusterOf b) with h | h
      · exact absurd (P.mem_clusterFinset_iff.mpr h) hb
      · exact h
    exact ⟨a, P.mem_clusterSet_iff.mpr ha0, b, P.mem_clusterSet_iff.mpr hb1,
      (SimpleGraph.mem_edgeSet G).mp heG⟩
  have hst0_cur : st0.cur = c₀ := nrgaInit_cur P s spt
  obtain ⟨⟨a0, b0⟩, hch⟩ := Option.isSome_iff_exists.mp
    ((hedge st0).isSome_of_exists hc₁_notVis (hst0_cur ▸ hex_edge))
  obtain ⟨ha0_c0, hb0_c1, hab0_G⟩ := (hedge st0).mem_of_eq_some hc₁_notVis hch
  rw [hst0_cur] at ha0_c0
  have hfinal_eq : final = nrgaStep w P spt chooseMin (chooseEdge st0) st0 := by
    dsimp only [final]
    rw [nrgaRun_eq, hcard, show 2 - 1 = 1 from rfl, nrgaIterate_succ, nrgaIterate_zero]
  have hst0_dis_cur : st0.dis st0.cur = ↑(0 : ℝ) := by
    rw [hst0_cur]
    exact nrgaInit_dis_self P s spt
  have hst0_dis_c1 : st0.dis c₁ = ⊤ := nrgaInit_dis_of_ne P s spt hc₁_ne
  have hst0_root_cur : st0.root st0.cur = s := nrgaInit_root P s spt st0.cur
  let st1 := nrgaRelax w st0 (chooseEdge st0)
  have hlt1 : (↑((0 : ℝ) + st0.tree.vertexDist w (st0.root st0.cur) a0 + w s(a0, b0)) :
      WithTop ℝ) < st0.dis c₁ := by
    rw [hst0_dis_c1]
    exact WithTop.coe_lt_top _
  obtain ⟨hst1_dis_c1, hst1_root_c1, hst1_temp_c1⟩ :=
    nrgaRelax_of_some_lt w st0 (chooseEdge st0) hc₁_notVis hch hst0_dis_cur hlt1
  rw [hst0_root_cur, zero_add] at hst1_dis_c1
  have hnext_eq : chooseMin st1 = c₁ := by
    have hQ1 : (Finset.univ \ st1.visited).Nonempty := ⟨c₁, Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ c₁, by rw [nrgaRelax_visited]; exact hc₁_notVis⟩⟩
    have hnot := (hmin st1 hQ1).notMem
    rw [nrgaRelax_visited, nrgaInit_visited, Finset.mem_singleton] at hnot
    rcases htwo_cases (chooseMin st1) with h | h
    · exact absurd h hnot
    · exact h
  have hfinal_root_c1 : final.root c₁ = b0 := by
    rw [hfinal_eq, nrgaStep_eq, nrgaExtend_root]
    exact hst1_root_c1
  have hfinal_dis_c1 : final.dis c₁ = ↑(st0.tree.vertexDist w s a0 + w s(a0, b0)) := by
    rw [hfinal_eq, nrgaStep_eq, nrgaExtend_dis]
    exact hst1_dis_c1
  have hfinal_dist_b0 :
      final.tree.vertexDist w s b0 = st0.tree.vertexDist w s a0 + w s(a0, b0) := by
    have h1 := hdis c₁
    rw [hfinal_root_c1, hfinal_dis_c1] at h1
    exact WithTop.coe_injective h1.symm
  have hcost_final : cluSPTCost w s final.tree =
      costSPT G w P s +
        rgaScore G w P (st0.tree.vertexDist w s) ((P.clusterFinset c₁).card : ℝ) (a0, b0) := by
    rw [cluSPTCost_eq_of_forall_spt hSol hw s hspts]
    have hsum2 : ∀ f : ι → ℝ, ∑ i : ι, f i = f c₀ + f c₁ := fun f ↦ by
      rw [← Finset.sum_pair hc₁_ne.symm, ← huniv_two]
    rw [hsum2, localRoot_rootCluster hSol s, hroots c₁, hfinal_root_c1, hfinal_dist_b0,
      SimpleGraph.vertexDist_self (fun _ _ h ↦ hw (hSol.isSpanningTree.1 h)), mul_zero, zero_add,
      rgaScore_eq]
  refine isOptimalCluSPT_iff.mpr ⟨hSol, fun T' hT' ↦ ?_⟩
  have hlb := cluSPTCost_lower_bound_costSPT hT' hw s
  have hsum2 : ∀ f : ι → ℝ, ∑ i : ι, f i = f c₀ + f c₁ := fun f ↦ by
    rw [← Finset.sum_pair hc₁_ne.symm, ← huniv_two]
  rw [hsum2, localRoot_rootCluster hT' s,
    SimpleGraph.vertexDist_self (fun _ _ h ↦ hw (hT'.isSpanningTree.1 h)),
    mul_zero, zero_add] at hlb
  let r₁ := localRoot hT' s c₁
  have hr₁_spec := localRoot_spec hT' s c₁
  have hr₁_ne_s : r₁ ≠ s := fun h ↦ by
    have h1 : P.clusterOf r₁ = c₁ := P.mem_clusterSet_iff.mp hr₁_spec.mem
    rw [h] at h1
    exact hc₁_ne (h1.symm.trans (P.mem_clusterSet_iff.mp (P.mem_rootCluster s)))
  let p₁ := hT'.isSpanningTree.2.parent s r₁
  have hp₁_not_c1 : p₁ ∉ P.clusterSet c₁ := hr₁_spec.root_or_parent.resolve_left hr₁_ne_s
  have hp₁_c0 : p₁ ∈ P.clusterSet c₀ := by
    rcases htwo_cases (P.clusterOf p₁) with h | h
    · exact P.mem_clusterSet_iff.mpr h
    · exact absurd (P.mem_clusterSet_iff.mpr h) hp₁_not_c1
  have hadj_T' : T'.Adj p₁ r₁ := (hT'.isSpanningTree.2.adj_parent s hr₁_ne_s).symm
  have hadj_G : G.Adj p₁ r₁ := hT'.isSpanningTree.1 hadj_T'
  have hwT' : ∀ ⦃a b : V⦄, T'.Adj a b → 0 ≤ w s(a, b) := fun _ _ h ↦ hw (hT'.isSpanningTree.1 h)
  have hdist_r1_ge : st0.tree.vertexDist w s p₁ + w s(p₁, r₁) ≤ T'.vertexDist w s r₁ := by
    have htree' := hT'.isSpanningTree.2
    have hp1_path : (Walk.cons hadj_T'.symm (htree'.pathTo s p₁)).IsPath := by
      refine (htree'.isPath_pathTo s p₁).cons fun hmem ↦ ?_
      have hlen_p := htree'.length_pathTo_parent s hr₁_ne_s
      have hlen_le : (htree'.pathTo s r₁).length ≤ (htree'.pathTo s p₁).length := by
        have hsub : ((htree'.pathTo s p₁).dropUntil r₁ hmem).IsPath :=
          (htree'.isPath_pathTo s p₁).dropUntil hmem
        have heq := htree'.eq_pathTo s hsub
        rw [← heq]
        exact Walk.length_dropUntil_le_length (htree'.pathTo s p₁) hmem
      dsimp only [p₁] at hlen_le
      omega
    have hpath_r1 : htree'.pathTo s r₁ = Walk.cons hadj_T'.symm (htree'.pathTo s p₁) :=
      (htree'.eq_pathTo s hp1_path).symm
    have hdist_add : T'.vertexDist w s r₁ = T'.vertexDist w s p₁ + w s(p₁, r₁) := by
      rw [SimpleGraph.vertexDist_comm (G := T'),
        vertexDist_eq_walkLength_of_isTree htree' hwT' _ (htree'.isPath_pathTo s r₁),
        hpath_r1, SimpleGraph.walkLength_cons, Sym2.eq_swap,
        ← vertexDist_eq_walkLength_of_isTree htree' hwT' _ (htree'.isPath_pathTo s p₁),
        SimpleGraph.vertexDist_comm (G := T'), add_comm]
    have hdist_p1 : st0.tree.vertexDist w s p₁ ≤ T'.vertexDist w s p₁ := by
      have h1 := vertexDist_eq_localRoot_add_induce hT' hwT' s c₀ hp₁_c0
      have hsub_lr : (⟨localRoot hT' s c₀, localRoot_mem hT' s c₀⟩ : P.clusterSet c₀) =
          ⟨s, P.mem_rootCluster s⟩ := Subtype.ext (localRoot_rootCluster hT' s)
      rw [hsub_lr, localRoot_rootCluster hT' s, SimpleGraph.vertexDist_self hwT', zero_add] at h1
      have hst0_inv := nrgaInit_inv hw s hspt
      have hc0_vis : c₀ ∈ st0.visited := by
        rw [nrgaInit_visited]
        exact Finset.mem_singleton_self c₀
      have h2 := vertexDist_eq_induce_of_edges_subset (T := st0.tree) (U := P.clusterSet c₀)
        (fun _ _ h ↦ by
          have hm := hst0_inv.tree_edges h
          rw [nrgaInit_visited] at hm
          exact ⟨by simpa [c₀] using hm.1, by simpa [c₀] using hm.2⟩)
        (fun _ _ h ↦ hw (hst0_inv.tree_le h)) (P.mem_rootCluster s) hp₁_c0
        ((hst0_inv.cluster_spt c₀ hc0_vis).isSpanningTree.2.connected _ _)
      have hspt0 := hst0_inv.cluster_spt c₀ hc0_vis
      have hsub_s : (⟨st0.root c₀, hst0_inv.root_mem c₀ hc0_vis⟩ : P.clusterSet c₀) =
          ⟨s, P.mem_rootCluster s⟩ := Subtype.ext (nrgaInit_root P s spt c₀)
      rw [hsub_s] at hspt0
      rw [h1, h2, hspt0.vertexDist_eq ⟨p₁, hp₁_c0⟩]
      exact vertexDist_le_of_le
        (H := T'.induce (P.clusterSet c₀)) (G := G.induce (P.clusterSet c₀))
        (fun _ _ h ↦ hT'.isSpanningTree.1 h)
        (inducedWeight_nonneg hw _)
        ((hT'.cluster_connected c₀) ⟨s, P.mem_rootCluster s⟩ ⟨p₁, hp₁_c0⟩)
    linarith
  have hgreedy_le := hgreedy c₁ hc₁_ne a0 b0 hch p₁ hp₁_c0 r₁ hr₁_spec.mem hadj_G
  rw [rgaScore_eq] at hcost_final
  rw [rgaScore_eq, rgaScore_eq] at hgreedy_le
  have hcard_nn : (0 : ℝ) ≤ ((P.clusterFinset c₁).card : ℝ) := Nat.cast_nonneg _
  have hmul_le : ((P.clusterFinset c₁).card : ℝ) * (st0.tree.vertexDist w s p₁ + w s(p₁, r₁)) ≤
      ((P.clusterFinset c₁).card : ℝ) * T'.vertexDist w s r₁ :=
    mul_le_mul_of_nonneg_left hdist_r1_ge hcard_nn
  dsimp only [st0, final, r₁] at hcost_final hmul_le hgreedy_le
  linarith

end TwoClusters

section SuboptimalityWitness

/-- 5-vertex, 3-cluster graph demonstrating strict suboptimality of NRGA (`main.tex:444`):
clusters are `V_0 = {0}` (source `0`), `V_1 = {1}`, `V_2 = {2, 3, 4}` with edges
`(0, 1): 1`, `(0, 2): 2`, `(1, 3): 2`, `(2, 3): 100`, `(3, 4): 1`. -/
private def suboptGraph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4)

private def suboptWeight : Sym2 (Fin 5) → ℝ :=
  Sym2.lift ⟨fun u v ↦
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 1
    else if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then 2
    else if (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) then 2
    else if (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then 100
    else 1,
    fun u v ↦ by
      dsimp only
      fin_cases u <;> fin_cases v <;> norm_num⟩

private def suboptPartition : ClusterPartition (Fin 5) (Fin 3) where
  clusterOf
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | 3 => 2
    | 4 => 2
  surjective i := by
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- The globally better CluSPT tree `T*` on `suboptGraph` using bridge `(1, 3)` instead of `(0, 2)`:
edges `(0, 1)`, `(1, 3)`, `(2, 3)`, `(3, 4)`, achieving total cost `0 + 1 + 103 + 3 + 4 = 111`. -/
private def suboptOptTree : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4)

private theorem suboptPartition_mem (v : Fin 5) (i : Fin 3) :
    v ∈ suboptPartition.clusterSet i ↔ suboptPartition.clusterOf v = i :=
  suboptPartition.mem_clusterSet_iff

private theorem suboptWeight_pos (a b : Fin 5) : 0 < suboptWeight s(a, b) := by
  dsimp only [suboptWeight, Sym2.lift_mk]
  split_ifs <;> norm_num

private theorem suboptGraph_connected : suboptGraph.Connected := by
  have h01 : suboptGraph.Adj 0 1 := by simp [suboptGraph]
  have h02 : suboptGraph.Adj 0 2 := by simp [suboptGraph]
  have h13 : suboptGraph.Adj 1 3 := by simp [suboptGraph]
  have h34 : suboptGraph.Adj 3 4 := by simp [suboptGraph]
  have hreach : ∀ v : Fin 5, suboptGraph.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h02.reachable
    · exact h01.reachable.trans h13.reachable
    · exact (h01.reachable.trans h13.reachable).trans h34.reachable
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

private theorem suboptGraph_cluster2_connected :
    (suboptGraph.induce (suboptPartition.clusterSet 2)).Connected := by
  have h23 : suboptGraph.Adj 2 3 := by simp [suboptGraph]
  have h34 : suboptGraph.Adj 3 4 := by simp [suboptGraph]
  have h2m : (2 : Fin 5) ∈ suboptPartition.clusterSet 2 := (suboptPartition_mem 2 2).mpr rfl
  have h3m : (3 : Fin 5) ∈ suboptPartition.clusterSet 2 := (suboptPartition_mem 3 2).mpr rfl
  have h4m : (4 : Fin 5) ∈ suboptPartition.clusterSet 2 := (suboptPartition_mem 4 2).mpr rfl
  have hr : ∀ x : suboptPartition.clusterSet 2,
      (suboptGraph.induce (suboptPartition.clusterSet 2)).Reachable ⟨3, h3m⟩ x := by
    rintro ⟨x, hx⟩
    rw [suboptPartition_mem] at hx
    have hx2 : x = 2 ∨ x = 3 ∨ x = 4 := by
      fin_cases x
      · exact absurd hx (by decide)
      · exact absurd hx (by decide)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases hx2 with rfl | rfl | rfl
    · exact (show (suboptGraph.induce _).Adj ⟨3, h3m⟩ ⟨2, h2m⟩ from h23.symm).reachable
    · exact SimpleGraph.Reachable.refl _
    · exact (show (suboptGraph.induce _).Adj ⟨3, h3m⟩ ⟨4, h4m⟩ from h34).reachable
  exact ⟨fun x y ↦ (hr x).symm.trans (hr y)⟩

private theorem suboptGraph_clusters_connected :
    ∀ i : Fin 3, (suboptGraph.induce (suboptPartition.clusterSet i)).Connected := by
  intro i
  fin_cases i
  · refine ⟨fun x y ↦ ?_⟩
    rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
    rw [suboptPartition_mem] at hx hy
    have hx0 : x = 0 := by fin_cases x <;> first | rfl | exact absurd hx (by decide)
    have hy0 : y = 0 := by fin_cases y <;> first | rfl | exact absurd hy (by decide)
    subst hx0 hy0
    exact SimpleGraph.Reachable.refl _
  · refine ⟨fun x y ↦ ?_⟩
    rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
    rw [suboptPartition_mem] at hx hy
    have hx1 : x = 1 := by fin_cases x <;> first | rfl | exact absurd hx (by decide)
    have hy1 : y = 1 := by fin_cases y <;> first | rfl | exact absurd hy (by decide)
    subst hx1 hy1
    exact SimpleGraph.Reachable.refl _
  · exact suboptGraph_cluster2_connected

private theorem suboptOptTree_feasible_and_cost :
    IsCluSPTSolution suboptGraph suboptPartition suboptOptTree ∧
      cluSPTCost suboptWeight 0 suboptOptTree = 111 := by
  classical
  have h2m : (2 : Fin 5) ∈ suboptPartition.clusterSet 2 := (suboptPartition_mem 2 2).mpr rfl
  have h3m : (3 : Fin 5) ∈ suboptPartition.clusterSet 2 := (suboptPartition_mem 3 2).mpr rfl
  have h4m : (4 : Fin 5) ∈ suboptPartition.clusterSet 2 := (suboptPartition_mem 4 2).mpr rfl
  have hle : suboptOptTree ≤ suboptGraph := by
    intro u v h
    rw [suboptOptTree, SimpleGraph.fromRel_adj] at h
    rcases h.2 with
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      simp [suboptGraph]
  have ht01 : suboptOptTree.Adj 0 1 := by simp [suboptOptTree]
  have ht13 : suboptOptTree.Adj 1 3 := by simp [suboptOptTree]
  have ht32 : suboptOptTree.Adj 3 2 := by simp [suboptOptTree]
  have ht34 : suboptOptTree.Adj 3 4 := by simp [suboptOptTree]
  have htree : suboptOptTree.IsTree := by
    have hconn : suboptOptTree.Connected := by
      have hr : ∀ v : Fin 5, suboptOptTree.Reachable 0 v := fun v ↦ by
        fin_cases v
        · exact SimpleGraph.Reachable.refl 0
        · exact ht01.reachable
        · exact (ht01.reachable.trans ht13.reachable).trans ht32.reachable
        · exact ht01.reachable.trans ht13.reachable
        · exact (ht01.reachable.trans ht13.reachable).trans ht34.reachable
      exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    let enum : Fin 4 → suboptOptTree.edgeSet := fun k ↦
      match k with
      | 0 => ⟨s(0, 1), (SimpleGraph.mem_edgeSet _).mpr ht01⟩
      | 1 => ⟨s(1, 3), (SimpleGraph.mem_edgeSet _).mpr ht13⟩
      | 2 => ⟨s(3, 2), (SimpleGraph.mem_edgeSet _).mpr ht32⟩
      | 3 => ⟨s(3, 4), (SimpleGraph.mem_edgeSet _).mpr ht34⟩
    have hf : Function.Bijective enum := by
      refine ⟨?_, ?_⟩
      · intro i j hij
        have hs := congrArg Subtype.val hij
        fin_cases i <;> fin_cases j <;> simp [enum] at hs ⊢
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ x y =>
          have hadj : suboptOptTree.Adj x y := (SimpleGraph.mem_edgeSet _).mp he
          rw [suboptOptTree, SimpleGraph.fromRel_adj] at hadj
          rcases hadj.2 with
            (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
            (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, Subtype.ext Sym2.eq_swap⟩
          · exact ⟨3, rfl⟩
          · exact ⟨0, Subtype.ext Sym2.eq_swap⟩
          · exact ⟨1, Subtype.ext Sym2.eq_swap⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, Subtype.ext Sym2.eq_swap⟩
    rw [← Nat.card_eq_of_bijective enum hf, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_fin, Fintype.card_fin]
  have hclu : ∀ i : Fin 3, (suboptOptTree.induce (suboptPartition.clusterSet i)).Connected := by
    intro i
    fin_cases i
    · refine ⟨fun x y ↦ ?_⟩
      rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
      rw [suboptPartition_mem] at hx hy
      have hx0 : x = 0 := by fin_cases x <;> first | rfl | exact absurd hx (by decide)
      have hy0 : y = 0 := by fin_cases y <;> first | rfl | exact absurd hy (by decide)
      subst hx0 hy0
      exact SimpleGraph.Reachable.refl _
    · refine ⟨fun x y ↦ ?_⟩
      rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
      rw [suboptPartition_mem] at hx hy
      have hx1 : x = 1 := by fin_cases x <;> first | rfl | exact absurd hx (by decide)
      have hy1 : y = 1 := by fin_cases y <;> first | rfl | exact absurd hy (by decide)
      subst hx1 hy1
      exact SimpleGraph.Reachable.refl _
    · have hr : ∀ x : suboptPartition.clusterSet 2,
          (suboptOptTree.induce (suboptPartition.clusterSet 2)).Reachable ⟨3, h3m⟩ x := by
        rintro ⟨x, hx⟩
        rw [suboptPartition_mem] at hx
        have hx2 : x = 2 ∨ x = 3 ∨ x = 4 := by
          fin_cases x
          · exact absurd hx (by decide)
          · exact absurd hx (by decide)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        rcases hx2 with rfl | rfl | rfl
        · exact (show (suboptOptTree.induce _).Adj ⟨3, h3m⟩ ⟨2, h2m⟩ from ht32).reachable
        · exact SimpleGraph.Reachable.refl _
        · exact (show (suboptOptTree.induce _).Adj ⟨3, h3m⟩ ⟨4, h4m⟩ from ht34).reachable
      exact ⟨fun x y ↦ (hr x).symm.trans (hr y)⟩
  have hwT : ∀ ⦃a b : Fin 5⦄, suboptOptTree.Adj a b → 0 ≤ suboptWeight s(a, b) :=
    fun a b _ ↦ (suboptWeight_pos a b).le
  have hd0 : suboptOptTree.vertexDist suboptWeight 0 0 = 0 := SimpleGraph.vertexDist_self hwT 0
  have hd1 : suboptOptTree.vertexDist suboptWeight 0 1 = 1 := by
    rw [vertexDist_eq_weight_of_adj_of_isTree htree hwT ht01]
    simp [suboptWeight]
  have hd3 : suboptOptTree.vertexDist suboptWeight 0 3 = 3 := by
    let p : suboptOptTree.Walk 0 3 := Walk.cons ht01 (Walk.cons ht13 Walk.nil)
    have hp : p.IsPath := Walk.IsPath.mk' (by simp [p])
    rw [vertexDist_eq_walkLength_of_isTree htree hwT p hp]
    simp [p, suboptWeight]
    norm_num
  have hd2 : suboptOptTree.vertexDist suboptWeight 0 2 = 103 := by
    let p : suboptOptTree.Walk 0 2 := Walk.cons ht01 (Walk.cons ht13 (Walk.cons ht32 Walk.nil))
    have hp : p.IsPath := Walk.IsPath.mk' (by simp [p])
    rw [vertexDist_eq_walkLength_of_isTree htree hwT p hp]
    simp [p, suboptWeight]
    norm_num
  have hd4 : suboptOptTree.vertexDist suboptWeight 0 4 = 4 := by
    let p : suboptOptTree.Walk 0 4 := Walk.cons ht01 (Walk.cons ht13 (Walk.cons ht34 Walk.nil))
    have hp : p.IsPath := Walk.IsPath.mk' (by simp [p])
    rw [vertexDist_eq_walkLength_of_isTree htree hwT p hp]
    simp [p, suboptWeight]
    norm_num
  refine ⟨isCluSPTSolution_iff.mpr ⟨⟨hle, htree⟩, hclu⟩, ?_⟩
  rw [cluSPTCost_eq_sum, Fin.sum_univ_five, hd0, hd1, hd2, hd3, hd4]
  norm_num

private theorem suboptGraph_costSPT_two :
    costSPT suboptGraph suboptWeight suboptPartition 2 = 201 := by
  classical
  have h23 : suboptGraph.Adj 2 3 := by simp [suboptGraph]
  have h34 : suboptGraph.Adj 3 4 := by simp [suboptGraph]
  have h2m : (2 : Fin 5) ∈ suboptPartition.clusterSet 2 := (suboptPartition_mem 2 2).mpr rfl
  have h3m : (3 : Fin 5) ∈ suboptPartition.clusterSet 2 := (suboptPartition_mem 3 2).mpr rfl
  have h4m : (4 : Fin 5) ∈ suboptPartition.clusterSet 2 := (suboptPartition_mem 4 2).mpr rfl
  have hw0 : ∀ ⦃a b : Fin 5⦄, suboptGraph.Adj a b → 0 ≤ suboptWeight s(a, b) :=
    fun a b _ ↦ (suboptWeight_pos a b).le
  let e3 : Fin 3 ≃ suboptPartition.clusterSet 2 :=
    { toFun := fun k ↦ match k with | 0 => ⟨2, h2m⟩ | 1 => ⟨3, h3m⟩ | 2 => ⟨4, h4m⟩
      invFun := fun u ↦ match u.1 with | 2 => 0 | 3 => 1 | _ => 2
      left_inv := fun k ↦ by fin_cases k <;> rfl
      right_inv := fun ⟨x, hx⟩ ↦ by
        rw [suboptPartition_mem] at hx
        fin_cases x <;> first | rfl | exact absurd hx (by decide) }
  have hG2_tree : (suboptGraph.induce (suboptPartition.clusterSet 2)).IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨suboptGraph_cluster2_connected, ?_⟩
    let enum2 : Fin 2 → (suboptGraph.induce (suboptPartition.clusterSet 2)).edgeSet := fun k ↦
      match k with
      | 0 => ⟨s(⟨2, h2m⟩, ⟨3, h3m⟩), (SimpleGraph.mem_edgeSet _).mpr h23⟩
      | 1 => ⟨s(⟨3, h3m⟩, ⟨4, h4m⟩), (SimpleGraph.mem_edgeSet _).mpr h34⟩
    have hf : Function.Bijective enum2 := by
      refine ⟨?_, ?_⟩
      · intro i j hij
        have hs := congrArg Subtype.val hij
        fin_cases i <;> fin_cases j <;> simp [enum2, Subtype.mk.injEq] at hs ⊢
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ x y =>
          have hadj : suboptGraph.Adj x.1 y.1 := (SimpleGraph.mem_edgeSet _).mp he
          have hx := suboptPartition.mem_clusterSet_iff.mp x.2
          have hy := suboptPartition.mem_clusterSet_iff.mp y.2
          rw [suboptGraph, SimpleGraph.fromRel_adj] at hadj
          rcases x with ⟨xv, hxv⟩; rcases y with ⟨yv, hyv⟩
          dsimp only at hx hy hadj
          rcases hadj.2 with
            (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
            (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
            first
            | (exact absurd hx (by decide))
            | (exact absurd hy (by decide))
            | exact ⟨0, rfl⟩
            | exact ⟨0, Subtype.ext Sym2.eq_swap⟩
            | exact ⟨1, rfl⟩
            | exact ⟨1, Subtype.ext Sym2.eq_swap⟩
    have hv3 : Nat.card (suboptPartition.clusterSet 2) = 3 := by
      rw [← Nat.card_eq_of_bijective e3 e3.bijective, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [← Nat.card_eq_of_bijective enum2 hf, Nat.card_eq_fintype_card, Fintype.card_fin, hv3]
  have hw2 := inducedWeight_nonneg hw0 (suboptPartition.clusterSet 2)
  have hd22 : (suboptGraph.induce (suboptPartition.clusterSet 2)).vertexDist
      (inducedWeight suboptWeight (suboptPartition.clusterSet 2)) ⟨2, h2m⟩ ⟨2, h2m⟩ = 0 :=
    SimpleGraph.vertexDist_self hw2 _
  have hd23 : (suboptGraph.induce (suboptPartition.clusterSet 2)).vertexDist
      (inducedWeight suboptWeight (suboptPartition.clusterSet 2)) ⟨2, h2m⟩ ⟨3, h3m⟩ = 100 := by
    rw [vertexDist_eq_weight_of_adj_of_isTree hG2_tree hw2
      (show (suboptGraph.induce (suboptPartition.clusterSet 2)).Adj ⟨2, h2m⟩ ⟨3, h3m⟩ from h23),
      inducedWeight_mk]
    simp [suboptWeight]
  have hd24 : (suboptGraph.induce (suboptPartition.clusterSet 2)).vertexDist
      (inducedWeight suboptWeight (suboptPartition.clusterSet 2)) ⟨2, h2m⟩ ⟨4, h4m⟩ = 101 := by
    let p : (suboptGraph.induce (suboptPartition.clusterSet 2)).Walk ⟨2, h2m⟩ ⟨4, h4m⟩ :=
      Walk.cons (show (suboptGraph.induce _).Adj ⟨2, h2m⟩ ⟨3, h3m⟩ from h23)
        (Walk.cons (show (suboptGraph.induce _).Adj ⟨3, h3m⟩ ⟨4, h4m⟩ from h34) Walk.nil)
    have hp : p.IsPath := Walk.IsPath.mk' (by simp [p, Subtype.mk.injEq])
    rw [vertexDist_eq_walkLength_of_isTree hG2_tree hw2 p hp]
    simp [p, inducedWeight_mk, suboptWeight]
    norm_num
  rw [costSPT_eq_sum]
  change ∑ u : suboptPartition.clusterSet 2,
    (suboptGraph.induce (suboptPartition.clusterSet 2)).vertexDist
      (inducedWeight suboptWeight (suboptPartition.clusterSet 2)) ⟨2, h2m⟩ u = 201
  rw [← Equiv.sum_comp e3, Fin.sum_univ_three]
  have he30 : e3 0 = ⟨2, h2m⟩ := rfl
  have he31 : e3 1 = ⟨3, h3m⟩ := rfl
  have he32 : e3 2 = ⟨4, h4m⟩ := rfl
  rw [he30, he31, he32, hd22, hd23, hd24]
  norm_num

private theorem suboptGraph_nrgaRun_cost
    (spt : ∀ (i : Fin 3) (r : Fin 5),
      r ∈ suboptPartition.clusterSet i → SimpleGraph (suboptPartition.clusterSet i))
    (hspt : IsClusterSPTOracle suboptGraph suboptWeight suboptPartition spt)
    (chooseEdge : NRGAStage (Fin 5) (Fin 3) → Fin 3 → Option (Fin 5 × Fin 5))
    (hedge : ∀ st, IsValidEdgeChoice suboptGraph suboptPartition st.visited st.cur (chooseEdge st))
    (chooseMin : NRGAStage (Fin 5) (Fin 3) → Fin 3)
    (hmin : ∀ st, (Finset.univ \ st.visited).Nonempty → IsMinUnvisited st (chooseMin st)) :
    cluSPTCost suboptWeight 0
        (nrgaRun suboptWeight suboptPartition 0 spt chooseEdge chooseMin).tree = 208 := by
  classical
  have h01 : suboptGraph.Adj 0 1 := by simp [suboptGraph]
  have h02 : suboptGraph.Adj 0 2 := by simp [suboptGraph]
  have h13 : suboptGraph.Adj 1 3 := by simp [suboptGraph]
  have h0m : (0 : Fin 5) ∈ suboptPartition.clusterSet 0 := (suboptPartition_mem 0 0).mpr rfl
  have h1m : (1 : Fin 5) ∈ suboptPartition.clusterSet 1 := (suboptPartition_mem 1 1).mpr rfl
  have h2m : (2 : Fin 5) ∈ suboptPartition.clusterSet 2 := (suboptPartition_mem 2 2).mpr rfl
  have h3m : (3 : Fin 5) ∈ suboptPartition.clusterSet 2 := (suboptPartition_mem 3 2).mpr rfl
  have hw0 : ∀ ⦃a b : Fin 5⦄, suboptGraph.Adj a b → 0 ≤ suboptWeight s(a, b) :=
    fun a b _ ↦ (suboptWeight_pos a b).le
  have hrc : suboptPartition.rootCluster 0 = 0 :=
    (suboptPartition.mem_clusterSet_iff.mp (suboptPartition.mem_rootCluster 0)).symm
  let st0 := nrgaInit suboptPartition 0 spt
  have hst0_vis : st0.visited = {0} := by
    rw [nrgaInit_visited, hrc]
  have hst0_cur : st0.cur = 0 := by
    rw [nrgaInit_cur, hrc]
  have hst0_dis0 : st0.dis 0 = ↑(0 : ℝ) := by
    rw [← hrc]
    exact nrgaInit_dis_self suboptPartition 0 spt
  have hst0_dis1 : st0.dis 1 = ⊤ := nrgaInit_dis_of_ne suboptPartition 0 spt (by rw [hrc]; decide)
  have hst0_dis2 : st0.dis 2 = ⊤ := nrgaInit_dis_of_ne suboptPartition 0 spt (by rw [hrc]; decide)
  have hst0_root0 : st0.root 0 = 0 := nrgaInit_root suboptPartition 0 spt 0
  have hch1 : chooseEdge st0 1 = some (0, 1) := by
    have hnot : (1 : Fin 3) ∉ st0.visited := by rw [hst0_vis]; decide
    have hex : ∃ a ∈ suboptPartition.clusterSet st0.cur,
        ∃ b ∈ suboptPartition.clusterSet 1, suboptGraph.Adj a b := by
      rw [hst0_cur]; exact ⟨0, h0m, 1, h1m, h01⟩
    obtain ⟨⟨a, b⟩, hab⟩ := Option.isSome_iff_exists.mp ((hedge st0).isSome_of_exists hnot hex)
    obtain ⟨ha, hb, -⟩ := (hedge st0).mem_of_eq_some hnot hab
    rw [hst0_cur, suboptPartition_mem] at ha
    rw [suboptPartition_mem] at hb
    have ha0 : a = 0 := by fin_cases a <;> first | rfl | exact absurd ha (by decide)
    have hb1 : b = 1 := by fin_cases b <;> first | rfl | exact absurd hb (by decide)
    subst ha0 hb1
    exact hab
  have hch2 : chooseEdge st0 2 = some (0, 2) := by
    have hnot : (2 : Fin 3) ∉ st0.visited := by rw [hst0_vis]; decide
    have hex : ∃ a ∈ suboptPartition.clusterSet st0.cur,
        ∃ b ∈ suboptPartition.clusterSet 2, suboptGraph.Adj a b := by
      rw [hst0_cur]; exact ⟨0, h0m, 2, h2m, h02⟩
    obtain ⟨⟨a, b⟩, hab⟩ := Option.isSome_iff_exists.mp ((hedge st0).isSome_of_exists hnot hex)
    obtain ⟨ha, hb, hadj⟩ := (hedge st0).mem_of_eq_some hnot hab
    rw [hst0_cur, suboptPartition_mem] at ha
    rw [suboptPartition_mem] at hb
    have ha0 : a = 0 := by fin_cases a <;> first | rfl | exact absurd ha (by decide)
    subst ha0
    have hb2 : b = 2 := by
      fin_cases b
      · exact absurd hb (by decide)
      · exact absurd hb (by decide)
      · rfl
      · exact absurd hadj (by simp [suboptGraph])
      · exact absurd hadj (by simp [suboptGraph])
    subst hb2
    exact hab
  have hst0_d00 : st0.tree.vertexDist suboptWeight 0 0 = 0 :=
    SimpleGraph.vertexDist_self (fun _ _ h ↦ hw0 ((nrgaInit_inv hw0 0 hspt).tree_le h)) 0
  have hw01 : suboptWeight s(0, 1) = 1 := by simp [suboptWeight]
  have hw02 : suboptWeight s(0, 2) = 2 := by simp [suboptWeight]
  have hw13 : suboptWeight s(1, 3) = 2 := by simp [suboptWeight]
  let st1_rel := nrgaRelax suboptWeight st0 (chooseEdge st0)
  have hrel1_1 := nrgaRelax_of_some_lt suboptWeight st0 (chooseEdge st0)
    (by rw [hst0_vis]; decide) hch1 (by rw [hst0_cur]; exact hst0_dis0)
    (by rw [hst0_dis1]; exact WithTop.coe_lt_top _)
  have hrel1_2 := nrgaRelax_of_some_lt suboptWeight st0 (chooseEdge st0)
    (by rw [hst0_vis]; decide) hch2 (by rw [hst0_cur]; exact hst0_dis0)
    (by rw [hst0_dis2]; exact WithTop.coe_lt_top _)
  rw [hst0_cur, hst0_root0, hst0_d00, hw01, zero_add, zero_add] at hrel1_1
  rw [hst0_cur, hst0_root0, hst0_d00, hw02, zero_add, zero_add] at hrel1_2
  have hrel1_dis1 : st1_rel.dis 1 = ↑(1 : ℝ) := hrel1_1.1
  have hrel1_dis2 : st1_rel.dis 2 = ↑(2 : ℝ) := hrel1_2.1
  have hmin1 : chooseMin st1_rel = 1 := by
    have hQ1 : (Finset.univ \ st1_rel.visited).Nonempty :=
      ⟨1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [nrgaRelax_visited, hst0_vis]; decide⟩⟩
    have hm := hmin st1_rel hQ1
    have hnot := hm.notMem
    rw [nrgaRelax_visited, hst0_vis] at hnot
    have hle1 : st1_rel.dis (chooseMin st1_rel) ≤ st1_rel.dis 1 :=
      hm.dis_le (by rw [nrgaRelax_visited, hst0_vis]; decide)
    generalize hc : chooseMin st1_rel = c at hnot hle1
    fin_cases c
    · exact absurd (Finset.mem_singleton_self 0) hnot
    · rfl
    · dsimp only at hle1
      change st1_rel.dis 2 ≤ st1_rel.dis 1 at hle1
      rw [hrel1_dis2, hrel1_dis1, WithTop.coe_le_coe] at hle1
      linarith
  let st1 := nrgaStep suboptWeight suboptPartition spt chooseMin (chooseEdge st0) st0
  have hst1_eq : st1 = nrgaExtend suboptPartition spt st1_rel 1 := by
    change nrgaStep suboptWeight suboptPartition spt chooseMin (chooseEdge st0) st0 = _
    rw [nrgaStep_eq, hmin1]
  obtain ⟨hst1_vis_raw, hst1_cur⟩ :=
    nrgaExtend_visited_of_some suboptPartition spt st1_rel hrel1_1.2.2 h1m
  have hst1_vis : st1.visited = {1, 0} := by
    rw [hst1_eq, hst1_vis_raw, nrgaRelax_visited, hst0_vis]
  have hst1_cur' : st1.cur = 1 := by rw [hst1_eq, hst1_cur]
  have hst1_dis1 : st1.dis 1 = ↑(1 : ℝ) := by rw [hst1_eq, nrgaExtend_dis, hrel1_dis1]
  have hst1_dis2 : st1.dis 2 = ↑(2 : ℝ) := by rw [hst1_eq, nrgaExtend_dis, hrel1_dis2]
  have hst1_root1 : st1.root 1 = 1 := by rw [hst1_eq, nrgaExtend_root, hrel1_1.2.1]
  have hst1_root2 : st1.root 2 = 2 := by rw [hst1_eq, nrgaExtend_root, hrel1_2.2.1]
  have hch2' : chooseEdge st1 2 = some (1, 3) := by
    have hnot : (2 : Fin 3) ∉ st1.visited := by rw [hst1_vis]; decide
    have hex : ∃ a ∈ suboptPartition.clusterSet st1.cur,
        ∃ b ∈ suboptPartition.clusterSet 2, suboptGraph.Adj a b := by
      rw [hst1_cur']; exact ⟨1, h1m, 3, h3m, h13⟩
    obtain ⟨⟨a, b⟩, hab⟩ := Option.isSome_iff_exists.mp ((hedge st1).isSome_of_exists hnot hex)
    obtain ⟨ha, hb, hadj⟩ := (hedge st1).mem_of_eq_some hnot hab
    rw [hst1_cur', suboptPartition_mem] at ha
    rw [suboptPartition_mem] at hb
    have ha1 : a = 1 := by fin_cases a <;> first | rfl | exact absurd ha (by decide)
    subst ha1
    have hb3 : b = 3 := by
      fin_cases b
      · exact absurd hb (by decide)
      · exact absurd hb (by decide)
      · exact absurd hadj (by simp [suboptGraph])
      · rfl
      · exact absurd hadj (by simp [suboptGraph])
    subst hb3
    exact hab
  have hst1_inv : NRGAInv suboptGraph suboptWeight suboptPartition 0 st1 :=
    (nrgaStep_preserves_inv suboptGraph_connected hw0 hspt hmin (nrgaInit_inv hw0 0 hspt)
      ⟨1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [hst0_vis]; decide⟩⟩ (hedge st0)).1
  have hst1_d11 : st1.tree.vertexDist suboptWeight 1 1 = 0 :=
    SimpleGraph.vertexDist_self (fun _ _ h ↦ hw0 (hst1_inv.tree_le h)) 1
  let st2_rel := nrgaRelax suboptWeight st1 (chooseEdge st1)
  have hnot_lt : ¬ ((↑((1 : ℝ) + st1.tree.vertexDist suboptWeight (st1.root st1.cur) 1 +
      suboptWeight s(1, 3)) : WithTop ℝ) < st1.dis 2) := by
    rw [hst1_cur', hst1_root1, hst1_d11, hw13, hst1_dis2, WithTop.coe_lt_coe]
    norm_num
  have hrel2_2 := nrgaRelax_of_some_not_lt suboptWeight st1 (chooseEdge st1)
    (by rw [hst1_vis]; decide) hch2' (by rw [hst1_cur']; exact hst1_dis1) hnot_lt
  have hmin2 : chooseMin st2_rel = 2 := by
    have hQ2 : (Finset.univ \ st2_rel.visited).Nonempty :=
      ⟨2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [nrgaRelax_visited, hst1_vis]; decide⟩⟩
    have hnot := (hmin st2_rel hQ2).notMem
    rw [nrgaRelax_visited, hst1_vis] at hnot
    generalize hc : chooseMin st2_rel = c at hnot
    fin_cases c
    · exact absurd (by decide : (0 : Fin 3) ∈ ({1, 0} : Finset (Fin 3))) hnot
    · exact absurd (by decide : (1 : Fin 3) ∈ ({1, 0} : Finset (Fin 3))) hnot
    · rfl
  let final := nrgaRun suboptWeight suboptPartition 0 spt chooseEdge chooseMin
  have hfinal_eq : final = nrgaExtend suboptPartition spt st2_rel 2 := by
    dsimp only [final]
    rw [nrgaRun_eq, Fintype.card_fin, show 3 - 1 = 2 from rfl, nrgaIterate_succ,
      nrgaIterate_succ, nrgaIterate_zero, nrgaStep_eq, hmin2]
  have hfinal_root2 : final.root 2 = 2 := by
    rw [hfinal_eq, nrgaExtend_root, hrel2_2.2.1, hst1_root2]
  have hfinal_dis1 : final.dis 1 = ↑(1 : ℝ) := by
    rw [hfinal_eq, nrgaExtend_dis, nrgaRelax_dis_of_mem suboptWeight st1 (chooseEdge st1)
      (by rw [hst1_vis]; decide), hst1_dis1]
  have hfinal_dis2 : final.dis 2 = ↑(2 : ℝ) := by
    rw [hfinal_eq, nrgaExtend_dis, hrel2_2.1, hst1_dis2]
  obtain ⟨-, hSol, hroots, hspts, hdis⟩ :=
    nrgaRun_isCluSPTSolution suboptGraph_connected hw0 0 hspt hedge hmin
  rw [cluSPTCost_eq_of_forall_spt hSol hw0 0 hspts, Fin.sum_univ_three]
  have hcard0 : (suboptPartition.clusterFinset 0).card = 1 := by
    have : suboptPartition.clusterFinset 0 = {0} := by
      ext x; rw [ClusterPartition.mem_clusterFinset_iff, Finset.mem_singleton]
      fin_cases x <;> decide
    rw [this, Finset.card_singleton]
  have hcard1 : (suboptPartition.clusterFinset 1).card = 1 := by
    have : suboptPartition.clusterFinset 1 = {1} := by
      ext x; rw [ClusterPartition.mem_clusterFinset_iff, Finset.mem_singleton]
      fin_cases x <;> decide
    rw [this, Finset.card_singleton]
  have hcard2 : (suboptPartition.clusterFinset 2).card = 3 := by
    have : suboptPartition.clusterFinset 2 = {2, 3, 4} := by
      ext x; rw [ClusterPartition.mem_clusterFinset_iff]
      fin_cases x <;> decide
    rw [this]; decide
  have hdist0 : final.tree.vertexDist suboptWeight 0 (localRoot hSol 0 0) = 0 := by
    rw [← hrc, localRoot_rootCluster hSol 0,
      SimpleGraph.vertexDist_self (fun _ _ h ↦ hw0 (hSol.isSpanningTree.1 h))]
  have hdist1 : final.tree.vertexDist suboptWeight 0 (localRoot hSol 0 1) = 1 := by
    rw [hroots 1]
    exact WithTop.coe_injective ((hdis 1).symm.trans hfinal_dis1)
  have hdist2 : final.tree.vertexDist suboptWeight 0 (localRoot hSol 0 2) = 2 := by
    rw [hroots 2]
    exact WithTop.coe_injective ((hdis 2).symm.trans hfinal_dis2)
  have hcost0 : costSPT suboptGraph suboptWeight suboptPartition (localRoot hSol 0 0) = 0 := by
    rw [← hrc, localRoot_rootCluster hSol 0, costSPT_eq_sum]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hu0 : u = ⟨0, suboptPartition.mem_clusterSet_self 0⟩ := by
      rcases u with ⟨x, hx⟩
      rw [suboptPartition_mem] at hx
      exact Subtype.ext (by fin_cases x <;> first | rfl | exact absurd hx (by decide))
    rw [hu0, SimpleGraph.vertexDist_self (inducedWeight_nonneg hw0 _)]
  have hcost1 : costSPT suboptGraph suboptWeight suboptPartition (localRoot hSol 0 1) = 0 := by
    have hr1 : localRoot hSol 0 1 = 1 := by
      have hm := localRoot_mem hSol 0 1
      rw [suboptPartition_mem] at hm
      generalize hx : localRoot hSol 0 1 = x at hm
      fin_cases x <;> first | rfl | exact absurd hm (by decide)
    rw [hr1, costSPT_eq_sum]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hu1 : u = ⟨1, suboptPartition.mem_clusterSet_self 1⟩ := by
      rcases u with ⟨x, hx⟩
      rw [suboptPartition_mem] at hx
      exact Subtype.ext (by fin_cases x <;> first | rfl | exact absurd hx (by decide))
    rw [hu1, SimpleGraph.vertexDist_self (inducedWeight_nonneg hw0 _)]
  have hcost2 : costSPT suboptGraph suboptWeight suboptPartition (localRoot hSol 0 2) = 201 := by
    rw [hroots 2, hfinal_root2]
    exact suboptGraph_costSPT_two
  rw [hcard0, hcard1, hcard2, hdist0, hdist1, hdist2, hcost0, hcost1, hcost2]
  norm_num

/-- **Strict Suboptimality of Algorithm 1 (NRGA) at `k = 3` Clusters (`main.tex:444`)**:
There exists a 5-vertex, 3-cluster positively weighted connected graph with connected clusters on
which *every* execution of Algorithm 1 (for any cluster SPT oracle, any valid edge-selection
policy, and any argmin tie-breaker) outputs a tree of CluSPT cost `208`, whereas there exists a
feasible CluSPT solution of strictly smaller cost `111`. This mathematically witnesses the authors'
remark in Section 6 (`main.tex:444`) that omitting `costSPT` from the Step 2.2 cluster-distance
update causes suboptimal attachment choices. -/
theorem nrga_suboptimal_three_clusters :
    ∃ (G : SimpleGraph (Fin 5)) (w : Sym2 (Fin 5) → ℝ) (P : ClusterPartition (Fin 5) (Fin 3))
      (s : Fin 5),
      G.Connected ∧
      (∀ ⦃a b : Fin 5⦄, G.Adj a b → 0 < w s(a, b)) ∧
      (∀ i : Fin 3, (G.induce (P.clusterSet i)).Connected) ∧
      (∃ Tstar : SimpleGraph (Fin 5), IsCluSPTSolution G P Tstar ∧ cluSPTCost w s Tstar = 111) ∧
      (∀ (spt : ∀ (i : Fin 3) (r : Fin 5), r ∈ P.clusterSet i → SimpleGraph (P.clusterSet i)),
        IsClusterSPTOracle G w P spt →
        ∀ (chooseEdge : NRGAStage (Fin 5) (Fin 3) → Fin 3 → Option (Fin 5 × Fin 5)),
          (∀ st, IsValidEdgeChoice G P st.visited st.cur (chooseEdge st)) →
          ∀ (chooseMin : NRGAStage (Fin 5) (Fin 3) → Fin 3),
            (∀ st, (Finset.univ \ st.visited).Nonempty → IsMinUnvisited st (chooseMin st)) →
            cluSPTCost w s (nrgaRun w P s spt chooseEdge chooseMin).tree = 208) :=
  ⟨suboptGraph, suboptWeight, suboptPartition, 0,
    suboptGraph_connected, fun a b _ ↦ suboptWeight_pos a b, suboptGraph_clusters_connected,
    ⟨suboptOptTree, suboptOptTree_feasible_and_cost⟩, suboptGraph_nrgaRun_cost⟩

end SuboptimalityWitness

section NonVacuityWitness

/-- Non-degenerate 8-vertex, 4-cluster weighted graph (`V = Fin 8`, `ι = Fin 4`, clusters
`{0, 1}`, `{2, 3}`, `{4, 5}`, `{6, 7}`) with two competing inter-cluster edges between clusters
`0` and `1` (modeled on the 4-cluster structure of Section 4.2, `main.tex:247–270`). -/
private def witnessGraph : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 5) ∨ (u = 6 ∧ v = 7) ∨
    (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 0 ∧ v = 4) ∨ (u = 3 ∧ v = 5) ∨ (u = 3 ∧ v = 6)

private def witnessWeight : Sym2 (Fin 8) → ℝ :=
  Sym2.lift ⟨fun u v ↦
    if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then 5
    else if (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) then 9
    else if (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) then 8
    else 2,
    fun u v ↦ by
      dsimp only
      fin_cases u <;> fin_cases v <;> norm_num⟩

private def witnessPartition : ClusterPartition (Fin 8) (Fin 4) where
  clusterOf
    | 0 => 0
    | 1 => 0
    | 2 => 1
    | 3 => 1
    | 4 => 2
    | 5 => 2
    | 6 => 3
    | 7 => 3
  surjective i := by
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨6, rfl⟩

private theorem witnessWeight_pos (a b : Fin 8) : 0 < witnessWeight s(a, b) := by
  dsimp only [witnessWeight, Sym2.lift_mk]
  split_ifs <;> norm_num

/-- **Unconditional Non-Degenerate 4-Cluster Joint-Hypothesis Witness**:
Simultaneously satisfies every standing hypothesis of `exists_isOptimalCluSPT`,
`nrgaRun_isCluSPTSolution`, `nrgaTreePMF_prob_isCluSPTSolution`, and `rgaProb_strictAnti_of_neg`
on an 8-vertex, 4-cluster positively weighted graph where every cluster has size `2`, clusters `0`
and `1` share `2` competing edges, and `nrgaTreePMF` with `γ = -2` outputs a feasible CluSPT
solution with probability `1`. -/
theorem nrga_nondegenerate_four_cluster_witness :
    ∃ (G : SimpleGraph (Fin 8)) (_ : DecidableRel G.Adj) (w : Sym2 (Fin 8) → ℝ)
      (P : ClusterPartition (Fin 8) (Fin 4)) (s : Fin 8)
      (_ : G.Connected) (hwpos : ∀ ⦃a b : Fin 8⦄, G.Adj a b → 0 < w s(a, b))
      (hclu : ∀ i : Fin 4, (G.induce (P.clusterSet i)).Connected),
      (∀ i : Fin 4, (P.clusterFinset i).card = 2) ∧
      2 ≤ (interClusterEdges G P 0 1).card ∧
      (∃ Topt : SimpleGraph (Fin 8), IsOptimalCluSPT G w P s Topt) ∧
      (nrgaTreePMF G hwpos P s
        (defaultClusterSPT (fun _ _ h ↦ (hwpos h).le) hclu)
        (defaultChooseMin s P) (-2)).toOuterMeasure
        {T : SimpleGraph (Fin 8) | IsCluSPTSolution G P T} = 1 := by
  classical
  have h01 : witnessGraph.Adj 0 1 := by simp [witnessGraph]
  have h23 : witnessGraph.Adj 2 3 := by simp [witnessGraph]
  have h45 : witnessGraph.Adj 4 5 := by simp [witnessGraph]
  have h67 : witnessGraph.Adj 6 7 := by simp [witnessGraph]
  have h02 : witnessGraph.Adj 0 2 := by simp [witnessGraph]
  have h13 : witnessGraph.Adj 1 3 := by simp [witnessGraph]
  have h04 : witnessGraph.Adj 0 4 := by simp [witnessGraph]
  have h36 : witnessGraph.Adj 3 6 := by simp [witnessGraph]
  have hG : witnessGraph.Connected := by
    have hr : ∀ v : Fin 8, witnessGraph.Reachable 0 v := fun v ↦ by
      fin_cases v
      · exact SimpleGraph.Reachable.refl 0
      · exact h01.reachable
      · exact h02.reachable
      · exact h02.reachable.trans h23.reachable
      · exact h04.reachable
      · exact h04.reachable.trans h45.reachable
      · exact (h02.reachable.trans h23.reachable).trans h36.reachable
      · exact ((h02.reachable.trans h23.reachable).trans h36.reachable).trans h67.reachable
    exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩
  have hwpos : ∀ ⦃a b : Fin 8⦄, witnessGraph.Adj a b → 0 < witnessWeight s(a, b) :=
    fun a b _ ↦ witnessWeight_pos a b
  have hpair_conn : ∀ (i : Fin 4) (u v : Fin 8),
      (hu : u ∈ witnessPartition.clusterSet i) → (hv : v ∈ witnessPartition.clusterSet i) →
      witnessGraph.Adj u v →
      (∀ x : Fin 8, witnessPartition.clusterOf x = i → x = u ∨ x = v) →
      (witnessGraph.induce (witnessPartition.clusterSet i)).Connected := by
    intro i u v hu hv huv hall
    have hr : ∀ x : witnessPartition.clusterSet i,
        (witnessGraph.induce (witnessPartition.clusterSet i)).Reachable ⟨u, hu⟩ x := by
      rintro ⟨x, hx⟩
      rcases hall x (witnessPartition.mem_clusterSet_iff.mp hx) with hxu | hxv
      · subst hxu
        exact SimpleGraph.Reachable.refl _
      · subst hxv
        exact (show (witnessGraph.induce _).Adj ⟨u, hu⟩ ⟨x, hx⟩ from huv).reachable
    exact ⟨fun x y ↦ (hr x).symm.trans (hr y)⟩
  have hclu : ∀ i : Fin 4, (witnessGraph.induce (witnessPartition.clusterSet i)).Connected := by
    intro i
    fin_cases i
    · exact hpair_conn 0 0 1 (witnessPartition.mem_clusterSet_iff.mpr rfl)
        (witnessPartition.mem_clusterSet_iff.mpr rfl) h01
        (fun x hx ↦ by
          fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx (by decide))
    · exact hpair_conn 1 2 3 (witnessPartition.mem_clusterSet_iff.mpr rfl)
        (witnessPartition.mem_clusterSet_iff.mpr rfl) h23
        (fun x hx ↦ by
          fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx (by decide))
    · exact hpair_conn 2 4 5 (witnessPartition.mem_clusterSet_iff.mpr rfl)
        (witnessPartition.mem_clusterSet_iff.mpr rfl) h45
        (fun x hx ↦ by
          fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx (by decide))
    · exact hpair_conn 3 6 7 (witnessPartition.mem_clusterSet_iff.mpr rfl)
        (witnessPartition.mem_clusterSet_iff.mpr rfl) h67
        (fun x hx ↦ by
          fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx (by decide))
  refine ⟨witnessGraph, Classical.decRel witnessGraph.Adj, witnessWeight, witnessPartition, 0,
    hG, hwpos, hclu, ?_, ?_, exists_isOptimalCluSPT witnessWeight hG hclu 0, ?_⟩
  · intro i
    fin_cases i
    · have : witnessPartition.clusterFinset 0 = {0, 1} := by
        ext x; rw [ClusterPartition.mem_clusterFinset_iff]; fin_cases x <;> decide
      change (witnessPartition.clusterFinset 0).card = 2
      rw [this]; decide
    · have : witnessPartition.clusterFinset 1 = {2, 3} := by
        ext x; rw [ClusterPartition.mem_clusterFinset_iff]; fin_cases x <;> decide
      change (witnessPartition.clusterFinset 1).card = 2
      rw [this]; decide
    · have : witnessPartition.clusterFinset 2 = {4, 5} := by
        ext x; rw [ClusterPartition.mem_clusterFinset_iff]; fin_cases x <;> decide
      change (witnessPartition.clusterFinset 2).card = 2
      rw [this]; decide
    · have : witnessPartition.clusterFinset 3 = {6, 7} := by
        ext x; rw [ClusterPartition.mem_clusterFinset_iff]; fin_cases x <;> decide
      change (witnessPartition.clusterFinset 3).card = 2
      rw [this]; decide
  · have hsub : ({(0, 2), (1, 3)} : Finset (Fin 8 × Fin 8)) ⊆
        interClusterEdges witnessGraph witnessPartition 0 1 := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact mem_interClusterEdges_iff.mpr ⟨rfl, rfl, h02⟩
      · rw [Finset.mem_singleton.mp he']
        exact mem_interClusterEdges_iff.mpr ⟨rfl, rfl, h13⟩
    calc 2 = ({(0, 2), (1, 3)} : Finset (Fin 8 × Fin 8)).card := by decide
      _ ≤ (interClusterEdges witnessGraph witnessPartition 0 1).card := Finset.card_le_card hsub
  · exact nrgaTreePMF_prob_isCluSPTSolution hG hwpos 0
      (defaultClusterSPT_isOracle (fun _ _ h ↦ (hwpos h).le) hclu)
      (defaultChooseMin_spec 0 witnessPartition) (-2)

end NonVacuityWitness

end Papers.arxiv_2005_04095
