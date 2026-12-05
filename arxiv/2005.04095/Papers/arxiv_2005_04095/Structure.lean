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

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2005_04095.Defs
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural Theory of Clustered Shortest-Path Trees

This module develops the graph-theoretic structure of feasible solutions to the Clustered
Shortest-Path Tree Problem (Section 2, `main.tex`, lines 126–170)
and the inductive tree-gluing machinery used by Algorithm 1 (NRGA, `main.tex:331–374`).

## Main definitions

- `Papers.arxiv_2005_04095.IsLocalRoot`: characterization of the local root `root[i]` of a
  connected cluster `S` in a spanning tree `T` rooted at `s` (`main.tex:136`).
- `Papers.arxiv_2005_04095.localRoot`: the unique local root of cluster `V_i` in a feasible
  CluSPT solution `T`.
- `Papers.arxiv_2005_04095.embedInduced`: embedding an induced-subgraph graph on `U : Set V`
  back into `SimpleGraph V`.
- `Papers.arxiv_2005_04095.glueTrees`: gluing two vertex-disjoint subtrees by a bridge edge
  `s(a, b)`.

## Main results

- `Papers.arxiv_2005_04095.IsCluSPTSolution.isTree_induce`: every cluster subgraph `T[V_i]` of
  a CluSPT solution is a tree.
- `Papers.arxiv_2005_04095.existsUnique_isLocalRoot`: every connected cluster in a rooted tree
  has a unique local root, which is the first vertex of the cluster along the unique path from the
  source to every vertex in the cluster (`main.tex:136`).
- `Papers.arxiv_2005_04095.vertexDist_eq_localRoot_add_induce`: exact path-length decomposition
  `d_T(s, v) = d_T(s, root[i]) + d_{T[V_i]}(root[i], v)` (`main.tex:138–146`).
- `Papers.arxiv_2005_04095.cluSPTCost_decomp` and `cluSPTCost_lower_bound_costSPT`: exact
  cluster-wise decomposition of the CluSPT objective and optimality of intra-cluster shortest-path
  trees.
- `Papers.arxiv_2005_04095.glueTrees_isTree_union`, `glueTrees_vertexDist_left`, and
  `glueTrees_vertexDist_cross`: tree preservation and exact distance formulas under bridge gluing.
- `Papers.arxiv_2005_04095.exists_isCluSPTSolution_iff` and `exists_isOptimalCluSPT`: exact
  feasibility characterization and existence of optimal CluSPT solutions on finite graphs.
-/

public section

namespace Papers.arxiv_2005_04095

open SimpleGraph

section InducedTree

variable {V ι : Type*}

/-- Every cluster-induced subgraph `T[V_i]` of a feasible CluSPT solution is itself a tree. -/
theorem IsCluSPTSolution.isTree_induce {G T : SimpleGraph V} {P : ClusterPartition V ι}
    (hT : IsCluSPTSolution G P T) (i : ι) :
    (T.induce (P.clusterSet i)).IsTree :=
  ⟨hT.cluster_connected i, hT.isSpanningTree.2.isAcyclic.induce (P.clusterSet i)⟩

end InducedTree

section LocalRoot

variable {V : Type*}

/-- In a tree `T` rooted at `s`, `r` is the *local root* of a vertex subset `S` if `r ∈ S` and
either `r = s` or the parent of `r` toward `s` lies outside `S` (`main.tex:136`). -/
structure IsLocalRoot (T : SimpleGraph V) (hT : T.IsTree) (s : V) (S : Set V) (r : V) : Prop where
  /-- The local root belongs to the cluster `S`. -/
  mem : r ∈ S
  /-- Either `r` is the global source `s`, or its parent in `T` lies outside `S`. -/
  root_or_parent : r = s ∨ hT.parent s r ∉ S

private theorem head?_support_eq {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support.head? = some u := by
  cases p <;> rfl

private theorem support_map_copy {U W : Type*} {G : SimpleGraph U} {H : SimpleGraph W}
    (f : G →g H) {u v u' v' : U} (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    ((p.copy hu hv).map f).support = (p.map f).support := by
  subst hu hv
  rfl

/-- Length of the unique path from `(hT.parent s)^[k] v` to `s` never increases. -/
private theorem length_pathTo_iterate_le {T : SimpleGraph V} (hT : T.IsTree) (s : V)
    (k : ℕ) (v : V) :
    (hT.pathTo s ((hT.parent s)^[k] v)).length ≤ (hT.pathTo s v).length := by
  induction k generalizing v with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    refine (ih _).trans ?_
    by_cases hv : v = s
    · rw [hv, hT.parent_self]
    · have h := hT.length_pathTo_parent s hv
      omega

/-- Every vertex in a connected subset `S` of a tree `T` climbs inside `S` via `hT.parent s` to
any local root `r` of `S`. -/
private theorem exists_parent_iterate_in_set {T : SimpleGraph V} (hT : T.IsTree) (s : V)
    {S : Set V} (hS : (T.induce S).Connected) {r : V} (hr : IsLocalRoot T hT s S r)
    {v : V} (hv : v ∈ S) :
    ∃ k : ℕ, (hT.parent s)^[k] v = r ∧ ∀ j ≤ k, (hT.parent s)^[j] v ∈ S := by
  let A : Set V := {x | ∃ k, (hT.parent s)^[k] x = r ∧ ∀ j ≤ k, (hT.parent s)^[j] x ∈ S}
  by_contra hnot
  have hrA : r ∈ A := ⟨0, rfl, fun j hj ↦ by rw [Nat.le_zero.mp hj]; exact hr.mem⟩
  obtain ⟨w⟩ := hS ⟨r, hr.mem⟩ ⟨v, hv⟩
  let w' : T.Walk r v := w.map (SimpleGraph.Embedding.induce S).toHom
  obtain ⟨d, hd, hd1, hd2⟩ := w'.exists_boundary_dart A hrA hnot
  have hd2S : d.snd ∈ S := by
    have hmem : d.snd ∈ (w.map (SimpleGraph.Embedding.induce S).toHom).support :=
      w'.dart_snd_mem_support_of_mem_darts hd
    rw [Walk.support_map] at hmem
    obtain ⟨x, -, hx⟩ := List.mem_map.mp hmem
    exact hx ▸ x.2
  rcases (hT.adj_iff_parent s).mp d.adj with ⟨hfst_ne, hpfst⟩ | ⟨_, hpsnd⟩
  · obtain ⟨k, hk, hmem⟩ := hd1
    rcases k with _ | k
    · simp only [Function.iterate_zero, id_eq] at hk
      subst hk
      rcases hr.root_or_parent with rfl | hpnot
      · exact hfst_ne rfl
      · exact hpnot (hpfst ▸ hd2S)
    · refine hd2 ⟨k, ?_, ?_⟩
      · rw [← hpfst, ← Function.iterate_succ_apply]
        exact hk
      · intro j hj
        rw [← hpfst, ← Function.iterate_succ_apply]
        exact hmem (j + 1) (Nat.succ_le_succ hj)
  · obtain ⟨k, hk, hmem⟩ := hd1
    refine hd2 ⟨k + 1, ?_, ?_⟩
    · rw [Function.iterate_succ_apply, hpsnd]
      exact hk
    · intro j hj
      rcases j with _ | j
      · simpa using hd2S
      · rw [Function.iterate_succ_apply, hpsnd]
        exact hmem j (Nat.le_of_succ_le_succ hj)

/-- Build a walk inside `T.induce S` by following `k` parent steps from `v`. -/
private noncomputable def parentClimbWalk {T : SimpleGraph V} (hT : T.IsTree) (s : V)
    (S : Set V) :
    ∀ (k : ℕ) (v : V), (∀ j < k, (hT.parent s)^[j] v ≠ s) →
      (hmem : ∀ j ≤ k, (hT.parent s)^[j] v ∈ S) →
      (T.induce S).Walk ⟨v, hmem 0 (Nat.zero_le k)⟩ ⟨(hT.parent s)^[k] v, hmem k le_rfl⟩
  | 0, _, _, _ => Walk.nil
  | k + 1, v, hne, hmem =>
    Walk.cons
      (show (T.induce S).Adj ⟨v, hmem 0 (Nat.zero_le _)⟩
          ⟨hT.parent s v, hmem 1 (Nat.succ_le_succ (Nat.zero_le _))⟩ from
        hT.adj_parent s (show v ≠ s from hne 0 (Nat.zero_lt_succ k)))
      (parentClimbWalk hT s S k (hT.parent s v)
        (fun j hj ↦ hne (j + 1) (Nat.succ_lt_succ hj))
        (fun j hj ↦ hmem (j + 1) (Nat.succ_le_succ hj)))

private theorem parentClimbWalk_support_pathTo_length {T : SimpleGraph V} (hT : T.IsTree) (s : V)
    (S : Set V) :
    ∀ (k : ℕ) (v : V) (hne : ∀ j < k, (hT.parent s)^[j] v ≠ s)
      (hmem : ∀ j ≤ k, (hT.parent s)^[j] v ∈ S),
      ((parentClimbWalk hT s S k v hne hmem).map
        (SimpleGraph.Embedding.induce S).toHom).support.Pairwise
        (fun x y ↦ (hT.pathTo s y).length < (hT.pathTo s x).length) := by
  intro k
  induction k with
  | zero =>
    intro v hne hmem
    simp [parentClimbWalk]
  | succ k ih =>
    intro v hne hmem
    have hv0 : v ≠ s := hne 0 (Nat.zero_lt_succ k)
    have hne' : ∀ j < k, (hT.parent s)^[j] (hT.parent s v) ≠ s :=
      fun j hj ↦ hne (j + 1) (Nat.succ_lt_succ hj)
    have hmem' : ∀ j ≤ k, (hT.parent s)^[j] (hT.parent s v) ∈ S :=
      fun j hj ↦ hmem (j + 1) (Nat.succ_le_succ hj)
    have iht := ih (hT.parent s v) hne' hmem'
    have hstep := hT.length_pathTo_parent s hv0
    let tailWalk := (parentClimbWalk hT s S k (hT.parent s v) hne' hmem').map
      (SimpleGraph.Embedding.induce S).toHom
    have htail_le : ∀ x ∈ tailWalk.support,
        (hT.pathTo s x).length ≤ (hT.pathTo s (hT.parent s v)).length := by
      intro x hx
      cases hs : tailWalk.support with
      | nil => rw [hs] at hx; simp at hx
      | cons hd tl =>
        have hhd : hd = hT.parent s v := by
          have h := head?_support_eq tailWalk
          rw [hs] at h
          exact Option.some.inj h
        rw [hs] at hx iht
        rcases List.mem_cons.mp hx with rfl | hxtl
        · rw [hhd]
        · rw [List.pairwise_cons] at iht
          exact (iht.1 x hxtl).le.trans (by rw [hhd])
    change (v :: tailWalk.support).Pairwise _
    rw [List.pairwise_cons]
    refine ⟨fun x hx ↦ ?_, iht⟩
    have hle := htail_le x hx
    omega

/-- The support of `hT.pathTo s r` has strictly decreasing `pathTo` lengths. -/
private theorem pathTo_support_pairwise_gt {T : SimpleGraph V} (hT : T.IsTree) (s : V) :
    ∀ (n : ℕ) (r : V), (hT.pathTo s r).length = n →
      (hT.pathTo s r).support.Pairwise
        (fun x y ↦ (hT.pathTo s y).length < (hT.pathTo s x).length) := by
  intro n
  induction n with
  | zero =>
    intro r hr
    cases hp : hT.pathTo s r with
    | nil => simp
    | cons _ _ => rw [hp] at hr; simp at hr
  | succ n ih =>
    intro r hr
    cases hp : hT.pathTo s r with
    | nil => rw [hp] at hr; simp at hr
    | @cons _ u _ hadj q =>
      have hq_path : q.IsPath := by
        have hfull := hT.isPath_pathTo s r
        rw [hp] at hfull
        exact hfull.of_cons
      have hq_eq : q = hT.pathTo s u := hT.eq_pathTo s hq_path
      have hu_len : (hT.pathTo s u).length = n := by
        rw [← hq_eq]
        rw [hp, Walk.length_cons] at hr
        omega
      have iht := ih u hu_len
      rw [Walk.support_cons, hq_eq, List.pairwise_cons]
      refine ⟨fun x hx ↦ ?_, iht⟩
      have hle : (hT.pathTo s x).length ≤ (hT.pathTo s u).length := by
        cases hs : (hT.pathTo s u).support with
        | nil => rw [hs] at hx; simp at hx
        | cons hd tl =>
          have hhd : hd = u := by
            have h := head?_support_eq (hT.pathTo s u)
            rw [hs] at h
            exact Option.some.inj h
          rw [hs] at hx iht
          rcases List.mem_cons.mp hx with rfl | hxtl
          · rw [hhd]
          · rw [List.pairwise_cons] at iht
            exact (iht.1 x hxtl).le.trans (by rw [hhd])
      omega

/-- Every connected subset `S` of a tree `T` rooted at `s` has a unique local root `r`
(`main.tex:136`). -/
theorem existsUnique_isLocalRoot {T : SimpleGraph V} (hT : T.IsTree) (s : V)
    {S : Set V} (hS : (T.induce S).Connected) :
    ∃! r : V, IsLocalRoot T hT s S r := by
  classical
  have hne : ∃ n : ℕ, ∃ x ∈ S, (hT.pathTo s x).length = n := by
    obtain ⟨⟨x, hx⟩⟩ := hS.nonempty
    exact ⟨(hT.pathTo s x).length, x, hx, rfl⟩
  let m := Nat.find hne
  obtain ⟨r, hrS, hrlen⟩ := Nat.find_spec hne
  have hmin : ∀ x ∈ S, m ≤ (hT.pathTo s x).length := fun x hx ↦
    Nat.find_min' hne ⟨x, hx, rfl⟩
  have hrlr : IsLocalRoot T hT s S r := by
    refine ⟨hrS, ?_⟩
    by_cases hrs : r = s
    · exact Or.inl hrs
    · refine Or.inr fun hpS ↦ ?_
      have h1 := hT.length_pathTo_parent s hrs
      have h2 := hmin (hT.parent s r) hpS
      omega
  refine ⟨r, hrlr, fun r' hr' ↦ ?_⟩
  obtain ⟨k, hk, -⟩ := exists_parent_iterate_in_set hT s hS hrlr hr'.mem
  obtain ⟨l, hl, -⟩ := exists_parent_iterate_in_set hT s hS hr' hrS
  have hle1 : (hT.pathTo s r).length ≤ (hT.pathTo s r').length :=
    hk ▸ length_pathTo_iterate_le hT s k r'
  have hle2 : (hT.pathTo s r').length ≤ (hT.pathTo s r).length :=
    hl ▸ length_pathTo_iterate_le hT s l r
  have heq_len : (hT.pathTo s r').length = (hT.pathTo s r).length := le_antisymm hle2 hle1
  rcases k with _ | k
  · simpa using hk
  · by_cases hr's : r' = s
    · have hiter : ∀ t : ℕ, (hT.parent s)^[t] s = s := fun t ↦ by
        induction t with
        | zero => rfl
        | succ t iht => rw [Function.iterate_succ_apply', iht, hT.parent_self]
      rw [hr's, hiter] at hk
      exact hr's.trans hk
    · have h1 := hT.length_pathTo_parent s hr's
      have h2 := length_pathTo_iterate_le hT s k (hT.parent s r')
      rw [← Function.iterate_succ_apply, hk] at h2
      omega

/-- The unique local root `root[i]` of cluster `V_i` in a feasible CluSPT solution `T` with source
`s` (`main.tex:136`). -/
noncomputable def localRoot {G T : SimpleGraph V} {ι : Type*} {P : ClusterPartition V ι}
    (hT : IsCluSPTSolution G P T) (s : V) (i : ι) : V :=
  (existsUnique_isLocalRoot hT.isSpanningTree.2 s (hT.cluster_connected i)).choose

theorem localRoot_spec {G T : SimpleGraph V} {ι : Type*} {P : ClusterPartition V ι}
    (hT : IsCluSPTSolution G P T) (s : V) (i : ι) :
    IsLocalRoot T hT.isSpanningTree.2 s (P.clusterSet i) (localRoot hT s i) :=
  (existsUnique_isLocalRoot hT.isSpanningTree.2 s (hT.cluster_connected i)).choose_spec.1

theorem localRoot_mem {G T : SimpleGraph V} {ι : Type*} {P : ClusterPartition V ι}
    (hT : IsCluSPTSolution G P T) (s : V) (i : ι) :
    localRoot hT s i ∈ P.clusterSet i :=
  (localRoot_spec hT s i).mem

theorem localRoot_unique {G T : SimpleGraph V} {ι : Type*} {P : ClusterPartition V ι}
    (hT : IsCluSPTSolution G P T) (s : V) (i : ι) {r : V}
    (hr : IsLocalRoot T hT.isSpanningTree.2 s (P.clusterSet i) r) :
    r = localRoot hT s i :=
  (existsUnique_isLocalRoot hT.isSpanningTree.2 s (hT.cluster_connected i)).choose_spec.2 r hr

/-- The local root of the root cluster is the source vertex `s` (`main.tex:134–136`). -/
@[simp]
theorem localRoot_rootCluster {G T : SimpleGraph V} {ι : Type*} {P : ClusterPartition V ι}
    (hT : IsCluSPTSolution G P T) (s : V) :
    localRoot hT s (P.rootCluster s) = s :=
  (localRoot_unique hT s (P.rootCluster s) ⟨P.mem_rootCluster s, Or.inl rfl⟩).symm

/-- For any connected subset `S` of a tree `T` rooted at `s` with local root `r` and any `v ∈ S`:
1. the unique path from `v` to `s` factors as the unique path inside `T[S]` from `v` to `r`
   followed by the unique path from `r` to `s`;
2. every vertex strictly after `r` on the path from `r` to `s` lies outside `S` (i.e., `r` is the
   first vertex of `S` along the unique path from `s` to `v`, `main.tex:136`). -/
theorem pathTo_eq_induce_append_pathTo {T : SimpleGraph V} (hT : T.IsTree) (s : V)
    {S : Set V} (hS : (T.induce S).Connected) {r : V} (hr : IsLocalRoot T hT s S r)
    {v : V} (hv : v ∈ S) :
    ∃ (q : (T.induce S).Walk ⟨v, hv⟩ ⟨r, hr.mem⟩), q.IsPath ∧
      hT.pathTo s v =
        ((q.map (SimpleGraph.Embedding.induce S).toHom).copy rfl rfl : T.Walk v r).append
          (hT.pathTo s r) ∧
      ∀ x ∈ (hT.pathTo s r).support, x ≠ r → x ∉ S := by
  classical
  have hex : ∃ k : ℕ, (hT.parent s)^[k] v = r ∧ ∀ j ≤ k, (hT.parent s)^[j] v ∈ S :=
    exists_parent_iterate_in_set hT s hS hr hv
  let k := Nat.find hex
  obtain ⟨hk_eq, hk_mem⟩ := Nat.find_spec hex
  have hne : ∀ j < k, (hT.parent s)^[j] v ≠ s := by
    intro j hj hjs
    have hIter_s : ∀ t, (hT.parent s)^[t] s = s := fun t ↦ by
      induction t with
      | zero => rfl
      | succ t ih => rw [Function.iterate_succ_apply', ih, hT.parent_self]
    have hrs : r = s := by
      have hdiff : (hT.parent s)^[k - j] ((hT.parent s)^[j] v) = (hT.parent s)^[k] v := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj.le]
      rw [hjs, hIter_s, hk_eq] at hdiff
      exact hdiff.symm
    have hle : k ≤ j := Nat.find_min' hex ⟨hrs ▸ hjs, fun i hi ↦ hk_mem i (hi.trans hj.le)⟩
    omega
  let q0 := parentClimbWalk hT s S k v hne hk_mem
  let q : (T.induce S).Walk ⟨v, hv⟩ ⟨r, hr.mem⟩ := q0.copy rfl (Subtype.ext hk_eq)
  have hsupp_q : (q.map (SimpleGraph.Embedding.induce S).toHom).support =
      (q0.map (SimpleGraph.Embedding.induce S).toHom).support :=
    support_map_copy (SimpleGraph.Embedding.induce S).toHom q0 rfl (Subtype.ext hk_eq)
  have hpair_q : (q.map (SimpleGraph.Embedding.induce S).toHom).support.Pairwise
      (fun x y ↦ (hT.pathTo s y).length < (hT.pathTo s x).length) := by
    rw [hsupp_q]
    exact parentClimbWalk_support_pathTo_length hT s S k v hne hk_mem
  have hpair_r : (hT.pathTo s r).support.Pairwise
      (fun x y ↦ (hT.pathTo s y).length < (hT.pathTo s x).length) :=
    pathTo_support_pairwise_gt hT s (hT.pathTo s r).length r rfl
  have hq_ge : ∀ x ∈ (q.map (SimpleGraph.Embedding.induce S).toHom).support,
      (hT.pathTo s r).length ≤ (hT.pathTo s x).length := by
    intro x hx
    have hxS : x ∈ S := by
      rw [Walk.support_map] at hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact y.2
    obtain ⟨m, hm, -⟩ := exists_parent_iterate_in_set hT s hS hr hxS
    exact hm ▸ length_pathTo_iterate_le hT s m x
  have hr_gt_tail : ∀ x ∈ (hT.pathTo s r).support.tail,
      (hT.pathTo s x).length < (hT.pathTo s r).length := by
    intro x hx
    cases hs : (hT.pathTo s r).support with
    | nil => rw [hs] at hx; simp at hx
    | cons hd tl =>
      have hhd : hd = r := by
        have h := head?_support_eq (hT.pathTo s r)
        rw [hs] at h
        exact Option.some.inj h
      rw [hs, List.tail_cons] at hx
      rw [hs, List.pairwise_cons] at hpair_r
      exact hhd ▸ hpair_r.1 x hx
  let qm : T.Walk v r := (q.map (SimpleGraph.Embedding.induce S).toHom).copy rfl rfl
  have hqm_supp : qm.support = (q.map (SimpleGraph.Embedding.induce S).toHom).support :=
    Walk.support_copy _ rfl rfl
  let full : T.Walk v s := qm.append (hT.pathTo s r)
  have hfull_pair : full.support.Pairwise
      (fun x y ↦ (hT.pathTo s y).length < (hT.pathTo s x).length) := by
    dsimp only [full]
    rw [Walk.support_append]
    refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
    · rw [hqm_supp]
      exact hpair_q
    · cases hs : (hT.pathTo s r).support with
      | nil => simp
      | cons hd tl =>
        rw [hs, List.pairwise_cons] at hpair_r
        exact hpair_r.2
    · intro x hx y hy
      rw [hqm_supp] at hx
      exact (hr_gt_tail y hy).trans_le (hq_ge x hx)
  have hfull_nodup : full.support.Nodup :=
    hfull_pair.imp (fun {a b} h hab ↦ by subst hab; exact lt_irrefl _ h)
  have hfull_path : full.IsPath := Walk.IsPath.mk' hfull_nodup
  have hfull_eq : hT.pathTo s v = full := (hT.eq_pathTo s hfull_path).symm
  have hq_path : q.IsPath := by
    have hmap_path : qm.IsPath := hfull_path.of_append_left
    exact Walk.IsPath.mk' (by
      have hnod := hmap_path.support_nodup
      rw [hqm_supp, Walk.support_map] at hnod
      exact List.Nodup.of_map _ hnod)
  refine ⟨q, hq_path, hfull_eq, fun x hx hxr hxS ↦ ?_⟩
  have hx_tail : x ∈ (hT.pathTo s r).support.tail := by
    cases hs : (hT.pathTo s r).support with
    | nil => rw [hs] at hx; simp at hx
    | cons hd tl =>
      have hhd : hd = r := by
        have h := head?_support_eq (hT.pathTo s r)
        rw [hs] at h
        exact Option.some.inj h
      rw [hs] at hx
      rcases List.mem_cons.mp hx with rfl | hxtl
      · exact absurd hhd hxr
      · exact hxtl
  have hlt := hr_gt_tail x hx_tail
  obtain ⟨m, hm, -⟩ := exists_parent_iterate_in_set hT s hS hr hxS
  have hge : (hT.pathTo s r).length ≤ (hT.pathTo s x).length :=
    hm ▸ length_pathTo_iterate_le hT s m x
  omega

/-- Exact distance decomposition inside any feasible CluSPT solution:
`d_T(s, v) = d_T(s, root[i]) + d_{T[V_i]}(root[i], v)` (`main.tex:138–146`). -/
theorem vertexDist_eq_localRoot_add_induce [Finite V] {ι : Type*}
    {G T : SimpleGraph V} {P : ClusterPartition V ι} (hT : IsCluSPTSolution G P T)
    {w : Sym2 V → ℝ} (hw : ∀ ⦃a b : V⦄, T.Adj a b → 0 ≤ w s(a, b))
    (s : V) (i : ι) {v : V} (hv : v ∈ P.clusterSet i) :
    T.vertexDist w s v = T.vertexDist w s (localRoot hT s i) +
      (T.induce (P.clusterSet i)).vertexDist (inducedWeight w (P.clusterSet i))
        ⟨localRoot hT s i, localRoot_mem hT s i⟩ ⟨v, hv⟩ := by
  have htree := hT.isSpanningTree.2
  have hTi := hT.isTree_induce i
  obtain ⟨q, hq_path, hpath_eq, -⟩ :=
    pathTo_eq_induce_append_pathTo htree s (hT.cluster_connected i) (localRoot_spec hT s i) hv
  have hdist_sv : T.vertexDist w s v =
      SimpleGraph.walkLength w (hT.isSpanningTree.2.pathTo s v) := by
    rw [SimpleGraph.vertexDist_comm]
    exact vertexDist_eq_walkLength_of_isTree htree hw _ (htree.isPath_pathTo s v)
  have hdist_sr : T.vertexDist w s (localRoot hT s i) =
      SimpleGraph.walkLength w (htree.pathTo s (localRoot hT s i)) := by
    rw [SimpleGraph.vertexDist_comm]
    exact vertexDist_eq_walkLength_of_isTree htree hw _ (htree.isPath_pathTo s _)
  have hdist_rv : (T.induce (P.clusterSet i)).vertexDist (inducedWeight w (P.clusterSet i))
      ⟨localRoot hT s i, localRoot_mem hT s i⟩ ⟨v, hv⟩ =
      SimpleGraph.walkLength (inducedWeight w (P.clusterSet i)) q := by
    rw [SimpleGraph.vertexDist_comm]
    exact vertexDist_eq_walkLength_of_isTree hTi (inducedWeight_nonneg hw _) q hq_path
  rw [hdist_sv, hpath_eq, SimpleGraph.walkLength_append]
  have hcopy : SimpleGraph.walkLength w
      (((q.map (SimpleGraph.Embedding.induce (P.clusterSet i)).toHom).copy rfl rfl :
        T.Walk v (localRoot hT s i))) =
      SimpleGraph.walkLength (inducedWeight w (P.clusterSet i)) q :=
    walkLength_map_induce w (P.clusterSet i) q
  rw [hcopy, ← hdist_sr, ← hdist_rv, add_comm]

/-- Exact cluster-wise decomposition of the CluSPT objective `∑ v, d_T(s, v)`
(`main.tex:138–165`). -/
theorem cluSPTCost_decomp [Fintype V] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G T : SimpleGraph V} {P : ClusterPartition V ι} (hT : IsCluSPTSolution G P T)
    {w : Sym2 V → ℝ} (hw : ∀ ⦃a b : V⦄, T.Adj a b → 0 ≤ w s(a, b)) (s : V) :
    cluSPTCost w s T =
      ∑ i : ι, (((P.clusterFinset i).card : ℝ) * T.vertexDist w s (localRoot hT s i) +
        ∑ v : P.clusterSet i,
          (T.induce (P.clusterSet i)).vertexDist (inducedWeight w (P.clusterSet i))
            ⟨localRoot hT s i, localRoot_mem hT s i⟩ v) := by
  rw [cluSPTCost_eq_sum, P.sum_eq_sum_clusterFinset]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hattach :
      ∑ v ∈ P.clusterFinset i, T.vertexDist w s v =
        ∑ v ∈ (P.clusterFinset i).attach,
          (T.vertexDist w s (localRoot hT s i) +
            (T.induce (P.clusterSet i)).vertexDist (inducedWeight w (P.clusterSet i))
              ⟨localRoot hT s i, localRoot_mem hT s i⟩
              ⟨v.1, P.mem_clusterSet_iff.mpr (P.mem_clusterFinset_iff.mp v.2)⟩) := by
    rw [← Finset.sum_attach (P.clusterFinset i) (fun v ↦ T.vertexDist w s v)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    exact vertexDist_eq_localRoot_add_induce hT hw s i
      (P.mem_clusterSet_iff.mpr (P.mem_clusterFinset_iff.mp v.2))
  rw [hattach, Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
  congr 1
  refine Finset.sum_bij
    (fun (v : {x // x ∈ P.clusterFinset i}) _ ↦
      (⟨v.1, P.mem_clusterSet_iff.mpr (P.mem_clusterFinset_iff.mp v.2)⟩ : P.clusterSet i))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ b _ hab ↦ Subtype.ext (congrArg (fun z : P.clusterSet i ↦ z.1) hab))
    (fun y _ ↦ ⟨⟨y.1, P.mem_clusterFinset_iff.mpr (P.mem_clusterSet_iff.mp y.2)⟩,
      Finset.mem_attach _ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Lower bound on the CluSPT objective in terms of cluster distances and `costSPT`: replacing
every cluster subtree by a shortest-path tree of `G[V_i]` rooted at `localRoot hT s i` never
increases the objective (`main.tex:206, 218, 239`). -/
theorem cluSPTCost_lower_bound_costSPT [Fintype V] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G T : SimpleGraph V} {P : ClusterPartition V ι} (hT : IsCluSPTSolution G P T)
    {w : Sym2 V → ℝ} (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) (s : V) :
    ∑ i : ι, (((P.clusterFinset i).card : ℝ) * T.vertexDist w s (localRoot hT s i) +
        costSPT G w P (localRoot hT s i)) ≤ cluSPTCost w s T := by
  have hwT : ∀ ⦃a b : V⦄, T.Adj a b → 0 ≤ w s(a, b) := fun _ _ h ↦ hw (hT.isSpanningTree.1 h)
  rw [cluSPTCost_decomp hT hwT s]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsub : T.induce (P.clusterSet i) ≤ G.induce (P.clusterSet i) := fun _ _ h ↦
    hT.isSpanningTree.1 h
  have hle := costSPT_le_sum_spanningTree hw (localRoot_mem hT s i) ⟨hsub, hT.isTree_induce i⟩
  linarith

/-- Exact objective formula when every cluster subtree `T[V_i]` is a shortest-path tree of
`G[V_i]` rooted at its local root (as constructed by Algorithm 1, `main.tex:340, 368`). -/
theorem cluSPTCost_eq_of_forall_spt [Fintype V] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G T : SimpleGraph V} {P : ClusterPartition V ι} (hT : IsCluSPTSolution G P T)
    {w : Sym2 V → ℝ} (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) (s : V)
    (hspt : ∀ i : ι, IsShortestPathTree (G.induce (P.clusterSet i))
      (inducedWeight w (P.clusterSet i)) ⟨localRoot hT s i, localRoot_mem hT s i⟩
      (T.induce (P.clusterSet i))) :
    cluSPTCost w s T =
      ∑ i : ι, (((P.clusterFinset i).card : ℝ) * T.vertexDist w s (localRoot hT s i) +
        costSPT G w P (localRoot hT s i)) := by
  have hwT : ∀ ⦃a b : V⦄, T.Adj a b → 0 ≤ w s(a, b) := fun _ _ h ↦ hw (hT.isSpanningTree.1 h)
  rw [cluSPTCost_decomp hT hwT s]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [costSPT_eq_sum_spt (localRoot_mem hT s i) (hspt i)]

end LocalRoot

section TreeGluing

variable {V : Type*}

/-- Embed a graph `H` on a vertex subset `U : Set V` into `SimpleGraph V` with no edges outside
`U`. -/
def embedInduced (U : Set V) (H : SimpleGraph U) : SimpleGraph V where
  Adj x y := ∃ (hx : x ∈ U) (hy : y ∈ U), H.Adj ⟨x, hx⟩ ⟨y, hy⟩
  symm := ⟨fun _ _ ⟨hx, hy, h⟩ ↦ ⟨hy, hx, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ ↦ H.ne_of_adj h rfl⟩

theorem embedInduced_adj_iff (U : Set V) (H : SimpleGraph U) {x y : V} :
    (embedInduced U H).Adj x y ↔ ∃ (hx : x ∈ U) (hy : y ∈ U), H.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
  rfl

theorem embedInduced_adj_mem {U : Set V} {H : SimpleGraph U} {x y : V}
    (h : (embedInduced U H).Adj x y) : x ∈ U ∧ y ∈ U :=
  ⟨h.1, h.2.1⟩

theorem embedInduced_induce (U : Set V) (H : SimpleGraph U) :
    (embedInduced U H).induce U = H := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  simp only [induce_adj, embedInduced_adj_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hx, hy, h⟩⟩

theorem embedInduced_le {G : SimpleGraph V} {U : Set V} {H : SimpleGraph U}
    (h : H ≤ G.induce U) : embedInduced U H ≤ G :=
  fun _ _ ⟨_, _, hab⟩ ↦ h hab

/-- If a graph `T` on `V` has all edges inside `U`, any walk starting in `U` stays in `U` and
lifts to a walk in `T.induce U` with the same weighted length. -/
private def liftWalkToInduce {T : SimpleGraph V} {U : Set V}
    (hU : ∀ ⦃x y : V⦄, T.Adj x y → x ∈ U ∧ y ∈ U) :
    ∀ {x y : V}, (hx : x ∈ U) → (hy : y ∈ U) → T.Walk x y → (T.induce U).Walk ⟨x, hx⟩ ⟨y, hy⟩
  | _, _, _, _, Walk.nil => Walk.nil
  | _, _, hx, hy, Walk.cons hadj q =>
    Walk.cons (show (T.induce U).Adj ⟨_, hx⟩ ⟨_, (hU hadj).2⟩ from hadj)
      (liftWalkToInduce hU (hU hadj).2 hy q)

private theorem walkLength_liftWalkToInduce {T : SimpleGraph V} {U : Set V}
    (hU : ∀ ⦃x y : V⦄, T.Adj x y → x ∈ U ∧ y ∈ U) (w : Sym2 V → ℝ) :
    ∀ {x y : V} (hx : x ∈ U) (hy : y ∈ U) (p : T.Walk x y),
      SimpleGraph.walkLength (inducedWeight w U) (liftWalkToInduce hU hx hy p) =
        SimpleGraph.walkLength w p
  | _, _, _, _, Walk.nil => rfl
  | _, _, hx, hy, Walk.cons hadj q => by
    simp only [liftWalkToInduce, SimpleGraph.walkLength_cons, inducedWeight_mk,
      walkLength_liftWalkToInduce hU w (hU hadj).2 hy q]

/-- When all edges of `T` lie inside `U`, shortest-path distance in `T` between vertices of `U`
agrees with shortest-path distance in `T.induce U`. -/
theorem vertexDist_eq_induce_of_edges_subset [Finite V] {T : SimpleGraph V} {U : Set V}
    (hU : ∀ ⦃x y : V⦄, T.Adj x y → x ∈ U ∧ y ∈ U)
    {w : Sym2 V → ℝ} (hw : ∀ ⦃a b : V⦄, T.Adj a b → 0 ≤ w s(a, b))
    {x y : V} (hx : x ∈ U) (hy : y ∈ U) (hr : (T.induce U).Reachable ⟨x, hx⟩ ⟨y, hy⟩) :
    T.vertexDist w x y = (T.induce U).vertexDist (inducedWeight w U) ⟨x, hx⟩ ⟨y, hy⟩ := by
  refine le_antisymm (vertexDist_le_induce hw U hr) ?_
  have hrT : T.Reachable x y := by
    obtain ⟨p⟩ := hr
    exact ⟨p.map (SimpleGraph.Embedding.induce U).toHom⟩
  obtain ⟨p, -, hp⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw hrT
  rw [← hp, ← walkLength_liftWalkToInduce hU w hx hy p]
  exact SimpleGraph.vertexDist_le (inducedWeight_nonneg hw U) (liftWalkToInduce hU hx hy p)

private theorem walkLength_map_induce_subset {G H : SimpleGraph V} {U W : Set V}
    (w : Sym2 V → ℝ) (f : G.induce U →g H.induce W) (hf : ∀ u, (f u).1 = u.1)
    {u v : U} (p : (G.induce U).Walk u v) :
    SimpleGraph.walkLength (inducedWeight w W) (p.map f) =
      SimpleGraph.walkLength (inducedWeight w U) p := by
  induction p with
  | nil => simp
  | cons h _ ih =>
    simp only [Walk.map_cons, SimpleGraph.walkLength_cons, inducedWeight_mk, hf, ih]

/-- Glue two vertex-disjoint subgraphs `T₁` and `T₂` by adding the bridge edge `s(a, b)`
(`main.tex:367–368`). -/
def glueTrees (T₁ T₂ : SimpleGraph V) (a b : V) : SimpleGraph V :=
  T₁ ⊔ T₂ ⊔ SimpleGraph.edge a b

theorem glueTrees_adj_iff {T₁ T₂ : SimpleGraph V} {a b x y : V} :
    (glueTrees T₁ T₂ a b).Adj x y ↔
      T₁.Adj x y ∨ T₂.Adj x y ∨ (SimpleGraph.edge a b).Adj x y := by
  simp [glueTrees, or_assoc]

theorem glueTrees_le {G T₁ T₂ : SimpleGraph V} {a b : V}
    (h₁ : T₁ ≤ G) (h₂ : T₂ ≤ G) (hab : G.Adj a b) :
    glueTrees T₁ T₂ a b ≤ G := by
  intro x y hxy
  rcases glueTrees_adj_iff.mp hxy with h | h | h
  · exact h₁ h
  · exact h₂ h
  · rcases (SimpleGraph.edge_adj a b x y).mp h with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
    · exact hab
    · exact hab.symm

theorem glueTrees_edges_subset {T₁ T₂ : SimpleGraph V} {A B : Set V} {a b : V}
    (h₁ : ∀ ⦃x y : V⦄, T₁.Adj x y → x ∈ A ∧ y ∈ A)
    (h₂ : ∀ ⦃x y : V⦄, T₂.Adj x y → x ∈ B ∧ y ∈ B)
    (ha : a ∈ A) (hb : b ∈ B) :
    ∀ ⦃x y : V⦄, (glueTrees T₁ T₂ a b).Adj x y → x ∈ A ∪ B ∧ y ∈ A ∪ B := by
  intro x y hxy
  rcases glueTrees_adj_iff.mp hxy with h | h | h
  · exact ⟨Set.mem_union_left B (h₁ h).1, Set.mem_union_left B (h₁ h).2⟩
  · exact ⟨Set.mem_union_right A (h₂ h).1, Set.mem_union_right A (h₂ h).2⟩
  · rcases (SimpleGraph.edge_adj a b x y).mp h with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
    · exact ⟨Set.mem_union_left B ha, Set.mem_union_right A hb⟩
    · exact ⟨Set.mem_union_right A hb, Set.mem_union_left B ha⟩

/-- Gluing leaves every induced subgraph inside `A` untouched. -/
theorem glueTrees_induce_subset_left {T₁ T₂ : SimpleGraph V} {A B C : Set V} {a b : V}
    (hdisj : Disjoint A B) (hCA : C ⊆ A)
    (h₂ : ∀ ⦃x y : V⦄, T₂.Adj x y → x ∈ B ∧ y ∈ B) (hb : b ∈ B) :
    (glueTrees T₁ T₂ a b).induce C = T₁.induce C := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  simp only [induce_adj, glueTrees_adj_iff]
  constructor
  · rintro (h | h | h)
    · exact h
    · exact absurd (h₂ h).1 (Set.disjoint_left.mp hdisj (hCA hx))
    · rcases (SimpleGraph.edge_adj a b x y).mp h with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
      · exact absurd hb (Set.disjoint_left.mp hdisj (hCA hy))
      · exact absurd hb (Set.disjoint_left.mp hdisj (hCA hx))
  · exact Or.inl

/-- Gluing leaves the induced subgraph on `B` equal to `T₂.induce B`. -/
theorem glueTrees_induce_right {T₁ T₂ : SimpleGraph V} {A B : Set V} {a b : V}
    (hdisj : Disjoint A B)
    (h₁ : ∀ ⦃x y : V⦄, T₁.Adj x y → x ∈ A ∧ y ∈ A) (ha : a ∈ A) :
    (glueTrees T₁ T₂ a b).induce B = T₂.induce B := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  simp only [induce_adj, glueTrees_adj_iff]
  constructor
  · rintro (h | h | h)
    · exact absurd (h₁ h).1 (Set.disjoint_right.mp hdisj hx)
    · exact h
    · rcases (SimpleGraph.edge_adj a b x y).mp h with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
      · exact absurd ha (Set.disjoint_right.mp hdisj hx)
      · exact absurd ha (Set.disjoint_right.mp hdisj hy)
  · exact fun h ↦ Or.inr (Or.inl h)

/-- Gluing two vertex-disjoint trees `T₁` on `A` and `T₂` on `B` by a single bridge edge `s(a, b)`
(`a ∈ A`, `b ∈ B`) produces a tree on `A ∪ B`. -/
theorem glueTrees_isTree_union [Finite V] {T₁ T₂ : SimpleGraph V} {A B : Set V} {a b : V}
    (hdisj : Disjoint A B)
    (h₁ : ∀ ⦃x y : V⦄, T₁.Adj x y → x ∈ A ∧ y ∈ A)
    (h₂ : ∀ ⦃x y : V⦄, T₂.Adj x y → x ∈ B ∧ y ∈ B)
    (hT₁ : (T₁.induce A).IsTree) (hT₂ : (T₂.induce B).IsTree)
    (ha : a ∈ A) (hb : b ∈ B) :
    ((glueTrees T₁ T₂ a b).induce (A ∪ B)).IsTree := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let T' := glueTrees T₁ T₂ a b
  have hab_ne : a ≠ b := fun h ↦ Set.disjoint_left.mp hdisj ha (h ▸ hb)
  have hab_adj : (T'.induce (A ∪ B)).Adj
      ⟨a, Set.mem_union_left B ha⟩ ⟨b, Set.mem_union_right A hb⟩ :=
    glueTrees_adj_iff.mpr (Or.inr (Or.inr ((SimpleGraph.edge_adj a b a b).mpr
      ⟨Or.inl ⟨rfl, rfl⟩, hab_ne⟩)))
  let hincA : T₁.induce A →g T'.induce (A ∪ B) :=
    { toFun := fun x ↦ ⟨x.1, Set.mem_union_left B x.2⟩
      map_rel' := fun h ↦ glueTrees_adj_iff.mpr (Or.inl h) }
  let hincB : T₂.induce B →g T'.induce (A ∪ B) :=
    { toFun := fun x ↦ ⟨x.1, Set.mem_union_right A x.2⟩
      map_rel' := fun h ↦ glueTrees_adj_iff.mpr (Or.inr (Or.inl h)) }
  have hreach_a : ∀ x : (A ∪ B : Set V),
      (T'.induce (A ∪ B)).Reachable x ⟨a, Set.mem_union_left B ha⟩ := by
    rintro ⟨x, hx | hx⟩
    · obtain ⟨p⟩ := hT₁.connected ⟨x, hx⟩ ⟨a, ha⟩
      exact ⟨(p.map hincA).copy rfl rfl⟩
    · obtain ⟨p⟩ := hT₂.connected ⟨x, hx⟩ ⟨b, hb⟩
      exact ⟨((p.map hincB).copy rfl rfl).append hab_adj.symm.toWalk⟩
  have _ : Nonempty (A ∪ B : Set V) := ⟨⟨a, Set.mem_union_left B ha⟩⟩
  have hconn : (T'.induce (A ∪ B)).Connected :=
    ⟨fun x y ↦ (hreach_a x).trans (hreach_a y).symm⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  let mapA : (T₁.induce A).edgeSet → (T'.induce (A ∪ B)).edgeSet := fun e ↦
    ⟨e.1.map (fun x ↦ ⟨x.1, Set.mem_union_left B x.2⟩), by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y => exact (SimpleGraph.mem_edgeSet _).mpr (glueTrees_adj_iff.mpr (Or.inl he))⟩
  let mapB : (T₂.induce B).edgeSet → (T'.induce (A ∪ B)).edgeSet := fun e ↦
    ⟨e.1.map (fun x ↦ ⟨x.1, Set.mem_union_right A x.2⟩), by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y =>
        exact (SimpleGraph.mem_edgeSet _).mpr (glueTrees_adj_iff.mpr (Or.inr (Or.inl he)))⟩
  let bridge : (T'.induce (A ∪ B)).edgeSet :=
    ⟨s(⟨a, Set.mem_union_left B ha⟩, ⟨b, Set.mem_union_right A hb⟩),
      (SimpleGraph.mem_edgeSet _).mpr hab_adj⟩
  let equiv : ((T₁.induce A).edgeSet ⊕ (T₂.induce B).edgeSet) ⊕ Unit →
      (T'.induce (A ∪ B)).edgeSet := fun z ↦
    match z with
    | Sum.inl (Sum.inl e) => mapA e
    | Sum.inl (Sum.inr e) => mapB e
    | Sum.inr () => bridge
  have hequiv_bij : Function.Bijective equiv := by
    refine ⟨?_, ?_⟩
    · intro z₁ z₂ h
      rcases z₁ with (⟨e₁, he₁⟩ | ⟨e₁, he₁⟩) | ⟨⟩ <;>
        rcases z₂ with (⟨e₂, he₂⟩ | ⟨e₂, he₂⟩) | ⟨⟩
      · induction e₁ using Sym2.ind with | _ x₁ y₁ =>
        induction e₂ using Sym2.ind with | _ x₂ y₂ =>
        have hs : s((⟨x₁.1, Set.mem_union_left B x₁.2⟩ : (A ∪ B : Set V)),
            ⟨y₁.1, Set.mem_union_left B y₁.2⟩) =
            s(⟨x₂.1, Set.mem_union_left B x₂.2⟩, ⟨y₂.1, Set.mem_union_left B y₂.2⟩) :=
          congrArg Subtype.val h
        simp only [Sym2.eq_iff, Subtype.mk.injEq] at hs
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact congrArg (Sum.inl ∘ Sum.inl)
            (Subtype.ext (by dsimp only; rw [Subtype.ext h1, Subtype.ext h2]))
        · exact congrArg (Sum.inl ∘ Sum.inl)
            (Subtype.ext (by dsimp only; rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]))
      · induction e₁ using Sym2.ind with | _ x₁ y₁ =>
        induction e₂ using Sym2.ind with | _ x₂ y₂ =>
        have hs : s((⟨x₁.1, Set.mem_union_left B x₁.2⟩ : (A ∪ B : Set V)),
            ⟨y₁.1, Set.mem_union_left B y₁.2⟩) =
            s(⟨x₂.1, Set.mem_union_right A x₂.2⟩, ⟨y₂.1, Set.mem_union_right A y₂.2⟩) :=
          congrArg Subtype.val h
        simp only [Sym2.eq_iff, Subtype.mk.injEq] at hs
        rcases hs with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact absurd (h1 ▸ x₁.2) (Set.disjoint_right.mp hdisj x₂.2)
        · exact absurd (h1 ▸ x₁.2) (Set.disjoint_right.mp hdisj y₂.2)
      · induction e₁ using Sym2.ind with | _ x₁ y₁ =>
        have hs : s((⟨x₁.1, Set.mem_union_left B x₁.2⟩ : (A ∪ B : Set V)),
            ⟨y₁.1, Set.mem_union_left B y₁.2⟩) =
            s(⟨a, Set.mem_union_left B ha⟩, ⟨b, Set.mem_union_right A hb⟩) :=
          congrArg Subtype.val h
        simp only [Sym2.eq_iff, Subtype.mk.injEq] at hs
        rcases hs with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact absurd (h2 ▸ y₁.2) (Set.disjoint_right.mp hdisj hb)
        · exact absurd (h1 ▸ x₁.2) (Set.disjoint_right.mp hdisj hb)
      · induction e₁ using Sym2.ind with | _ x₁ y₁ =>
        induction e₂ using Sym2.ind with | _ x₂ y₂ =>
        have hs : s((⟨x₁.1, Set.mem_union_right A x₁.2⟩ : (A ∪ B : Set V)),
            ⟨y₁.1, Set.mem_union_right A y₁.2⟩) =
            s(⟨x₂.1, Set.mem_union_left B x₂.2⟩, ⟨y₂.1, Set.mem_union_left B y₂.2⟩) :=
          congrArg Subtype.val h
        simp only [Sym2.eq_iff, Subtype.mk.injEq] at hs
        rcases hs with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact absurd (h1 ▸ x₁.2) (Set.disjoint_left.mp hdisj x₂.2)
        · exact absurd (h1 ▸ x₁.2) (Set.disjoint_left.mp hdisj y₂.2)
      · induction e₁ using Sym2.ind with | _ x₁ y₁ =>
        induction e₂ using Sym2.ind with | _ x₂ y₂ =>
        have hs : s((⟨x₁.1, Set.mem_union_right A x₁.2⟩ : (A ∪ B : Set V)),
            ⟨y₁.1, Set.mem_union_right A y₁.2⟩) =
            s(⟨x₂.1, Set.mem_union_right A x₂.2⟩, ⟨y₂.1, Set.mem_union_right A y₂.2⟩) :=
          congrArg Subtype.val h
        simp only [Sym2.eq_iff, Subtype.mk.injEq] at hs
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact congrArg (Sum.inl ∘ Sum.inr)
            (Subtype.ext (by dsimp only; rw [Subtype.ext h1, Subtype.ext h2]))
        · exact congrArg (Sum.inl ∘ Sum.inr)
            (Subtype.ext (by dsimp only; rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]))
      · induction e₁ using Sym2.ind with | _ x₁ y₁ =>
        have hs : s((⟨x₁.1, Set.mem_union_right A x₁.2⟩ : (A ∪ B : Set V)),
            ⟨y₁.1, Set.mem_union_right A y₁.2⟩) =
            s(⟨a, Set.mem_union_left B ha⟩, ⟨b, Set.mem_union_right A hb⟩) :=
          congrArg Subtype.val h
        simp only [Sym2.eq_iff, Subtype.mk.injEq] at hs
        rcases hs with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact absurd (h1 ▸ x₁.2) (Set.disjoint_left.mp hdisj ha)
        · exact absurd (h2 ▸ y₁.2) (Set.disjoint_left.mp hdisj ha)
      · induction e₂ using Sym2.ind with | _ x₂ y₂ =>
        have hs : s((⟨a, Set.mem_union_left B ha⟩ : (A ∪ B : Set V)),
            ⟨b, Set.mem_union_right A hb⟩) =
            s(⟨x₂.1, Set.mem_union_left B x₂.2⟩, ⟨y₂.1, Set.mem_union_left B y₂.2⟩) :=
          congrArg Subtype.val h
        simp only [Sym2.eq_iff, Subtype.mk.injEq] at hs
        rcases hs with ⟨-, h2⟩ | ⟨-, h2⟩
        · exact absurd (h2.symm ▸ y₂.2) (Set.disjoint_right.mp hdisj hb)
        · exact absurd (h2.symm ▸ x₂.2) (Set.disjoint_right.mp hdisj hb)
      · induction e₂ using Sym2.ind with | _ x₂ y₂ =>
        have hs : s((⟨a, Set.mem_union_left B ha⟩ : (A ∪ B : Set V)),
            ⟨b, Set.mem_union_right A hb⟩) =
            s(⟨x₂.1, Set.mem_union_right A x₂.2⟩, ⟨y₂.1, Set.mem_union_right A y₂.2⟩) :=
          congrArg Subtype.val h
        simp only [Sym2.eq_iff, Subtype.mk.injEq] at hs
        rcases hs with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact absurd (h1.symm ▸ x₂.2) (Set.disjoint_left.mp hdisj ha)
        · exact absurd (h1.symm ▸ y₂.2) (Set.disjoint_left.mp hdisj ha)
      · rfl
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y =>
        rcases glueTrees_adj_iff.mp ((SimpleGraph.mem_edgeSet _).mp he) with h | h | h
        · obtain ⟨hxA, hyA⟩ := h₁ h
          refine ⟨Sum.inl (Sum.inl ⟨s(⟨x.1, hxA⟩, ⟨y.1, hyA⟩), h⟩), Subtype.ext ?_⟩
          simp [equiv, mapA]
        · obtain ⟨hxB, hyB⟩ := h₂ h
          refine ⟨Sum.inl (Sum.inr ⟨s(⟨x.1, hxB⟩, ⟨y.1, hyB⟩), h⟩), Subtype.ext ?_⟩
          simp [equiv, mapB]
        · rcases (SimpleGraph.edge_adj a b x.1 y.1).mp h with ⟨⟨hx, hy⟩ | ⟨hx, hy⟩, -⟩
          · refine ⟨Sum.inr (), Subtype.ext ?_⟩
            simp only [equiv, bridge, Sym2.eq_iff]
            exact Or.inl ⟨Subtype.ext hx.symm, Subtype.ext hy.symm⟩
          · refine ⟨Sum.inr (), Subtype.ext ?_⟩
            simp only [equiv, bridge, Sym2.eq_iff]
            exact Or.inr ⟨Subtype.ext hy.symm, Subtype.ext hx.symm⟩
  have hcardA : Nat.card (T₁.induce A).edgeSet + 1 = Nat.card A :=
    (SimpleGraph.isTree_iff_connected_and_card.mp hT₁).2
  have hcardB : Nat.card (T₂.induce B).edgeSet + 1 = Nat.card B :=
    (SimpleGraph.isTree_iff_connected_and_card.mp hT₂).2
  have hcardE : Nat.card (T'.induce (A ∪ B)).edgeSet =
      Nat.card (T₁.induce A).edgeSet + Nat.card (T₂.induce B).edgeSet + 1 := by
    rw [← Nat.card_eq_of_bijective equiv hequiv_bij, Nat.card_sum, Nat.card_sum]
    have h1 : Nat.card Unit = 1 := Nat.card_unique
    omega
  have hcardU : Nat.card (A ∪ B : Set V) = Nat.card A + Nat.card B := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ← Set.toFinset_card, ← Set.toFinset_card, ← Set.toFinset_card,
      Set.toFinset_union, Finset.card_union_of_disjoint (Set.disjoint_toFinset.mpr hdisj)]
  dsimp only [T'] at hcardE
  omega

/-- Gluing preserves all distances between vertices inside `A`. -/
theorem glueTrees_vertexDist_left [Finite V] {T₁ T₂ : SimpleGraph V} {A B : Set V} {a b : V}
    (hdisj : Disjoint A B)
    (h₁ : ∀ ⦃x y : V⦄, T₁.Adj x y → x ∈ A ∧ y ∈ A)
    (h₂ : ∀ ⦃x y : V⦄, T₂.Adj x y → x ∈ B ∧ y ∈ B)
    (hT₁ : (T₁.induce A).IsTree) (hT₂ : (T₂.induce B).IsTree)
    (ha : a ∈ A) (hb : b ∈ B)
    {w : Sym2 V → ℝ} (hw : ∀ ⦃x y : V⦄, (glueTrees T₁ T₂ a b).Adj x y → 0 ≤ w s(x, y))
    {x y : V} (hx : x ∈ A) (hy : y ∈ A) :
    (glueTrees T₁ T₂ a b).vertexDist w x y = T₁.vertexDist w x y := by
  let T' := glueTrees T₁ T₂ a b
  have hT'_edges := glueTrees_edges_subset h₁ h₂ ha hb
  have hT'_tree := glueTrees_isTree_union hdisj h₁ h₂ hT₁ hT₂ ha hb
  have hw₁ : ∀ ⦃u v : V⦄, T₁.Adj u v → 0 ≤ w s(u, v) :=
    fun _ _ h ↦ hw (glueTrees_adj_iff.mpr (Or.inl h))
  rw [vertexDist_eq_induce_of_edges_subset hT'_edges hw (Set.mem_union_left B hx)
      (Set.mem_union_left B hy) (hT'_tree.connected _ _),
    vertexDist_eq_induce_of_edges_subset h₁ hw₁ hx hy (hT₁.connected _ _)]
  obtain ⟨p, hp_path, hp_len⟩ :=
    SimpleGraph.exists_isPath_walkLength_eq_vertexDist (inducedWeight_nonneg hw₁ A)
      (hT₁.connected ⟨x, hx⟩ ⟨y, hy⟩)
  let emb : T₁.induce A ↪g T'.induce (A ∪ B) :=
    { toFun := fun u ↦ ⟨u.1, Set.mem_union_left B u.2⟩
      inj' := fun _ _ h ↦ Subtype.ext (congrArg (fun z : (A ∪ B : Set V) ↦ z.1) h)
      map_rel_iff' := by
        intro u v
        simp only [induce_adj, T', glueTrees_adj_iff]
        constructor
        · rintro (h | h | h)
          · exact h
          · exact absurd (h₂ h).1 (Set.disjoint_left.mp hdisj u.2)
          · rcases (SimpleGraph.edge_adj a b u.1 v.1).mp h with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
            · exact absurd hb (Set.disjoint_left.mp hdisj v.2)
            · exact absurd hb (Set.disjoint_left.mp hdisj u.2)
        · exact Or.inl }
  let p' : (T'.induce (A ∪ B)).Walk ⟨x, Set.mem_union_left B hx⟩ ⟨y, Set.mem_union_left B hy⟩ :=
    (p.map emb.toHom).copy rfl rfl
  have hp'_path : p'.IsPath := by
    simpa [p'] using hp_path.map emb.injective
  rw [vertexDist_eq_walkLength_of_isTree hT'_tree (inducedWeight_nonneg hw _) p' hp'_path,
    ← hp_len]
  exact walkLength_map_induce_subset w emb.toHom (fun _ ↦ rfl) p

/-- Gluing is symmetric in the two subgraphs and bridge endpoints. -/
theorem glueTrees_comm (T₁ T₂ : SimpleGraph V) (a b : V) :
    glueTrees T₁ T₂ a b = glueTrees T₂ T₁ b a := by
  ext x y
  simp only [glueTrees_adj_iff, SimpleGraph.edge_adj]
  tauto

/-- Gluing preserves all distances between vertices inside `B`. -/
theorem glueTrees_vertexDist_right [Finite V] {T₁ T₂ : SimpleGraph V} {A B : Set V} {a b : V}
    (hdisj : Disjoint A B)
    (h₁ : ∀ ⦃x y : V⦄, T₁.Adj x y → x ∈ A ∧ y ∈ A)
    (h₂ : ∀ ⦃x y : V⦄, T₂.Adj x y → x ∈ B ∧ y ∈ B)
    (hT₁ : (T₁.induce A).IsTree) (hT₂ : (T₂.induce B).IsTree)
    (ha : a ∈ A) (hb : b ∈ B)
    {w : Sym2 V → ℝ} (hw : ∀ ⦃x y : V⦄, (glueTrees T₁ T₂ a b).Adj x y → 0 ≤ w s(x, y))
    {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
    (glueTrees T₁ T₂ a b).vertexDist w x y = T₂.vertexDist w x y := by
  rw [glueTrees_comm] at hw ⊢
  exact glueTrees_vertexDist_left hdisj.symm h₂ h₁ hT₂ hT₁ hb ha hw hx hy

/-- Exact cross-bridge distance formula in a glued tree:
`d_{T'}(x, y) = d_{T₁}(x, a) + w(a, b) + d_{T₂}(b, y)` for `x ∈ A` and `y ∈ B`
(`main.tex:214, 360`). -/
theorem glueTrees_vertexDist_cross [Finite V] {T₁ T₂ : SimpleGraph V} {A B : Set V} {a b : V}
    (hdisj : Disjoint A B)
    (h₁ : ∀ ⦃x y : V⦄, T₁.Adj x y → x ∈ A ∧ y ∈ A)
    (h₂ : ∀ ⦃x y : V⦄, T₂.Adj x y → x ∈ B ∧ y ∈ B)
    (hT₁ : (T₁.induce A).IsTree) (hT₂ : (T₂.induce B).IsTree)
    (ha : a ∈ A) (hb : b ∈ B)
    {w : Sym2 V → ℝ} (hw : ∀ ⦃x y : V⦄, (glueTrees T₁ T₂ a b).Adj x y → 0 ≤ w s(x, y))
    {x y : V} (hx : x ∈ A) (hy : y ∈ B) :
    (glueTrees T₁ T₂ a b).vertexDist w x y =
      T₁.vertexDist w x a + w s(a, b) + T₂.vertexDist w b y := by
  let T' := glueTrees T₁ T₂ a b
  have hT'_edges := glueTrees_edges_subset h₁ h₂ ha hb
  have hT'_tree := glueTrees_isTree_union hdisj h₁ h₂ hT₁ hT₂ ha hb
  have hw₁ : ∀ ⦃u v : V⦄, T₁.Adj u v → 0 ≤ w s(u, v) :=
    fun _ _ h ↦ hw (glueTrees_adj_iff.mpr (Or.inl h))
  have hw₂ : ∀ ⦃u v : V⦄, T₂.Adj u v → 0 ≤ w s(u, v) :=
    fun _ _ h ↦ hw (glueTrees_adj_iff.mpr (Or.inr (Or.inl h)))
  rw [vertexDist_eq_induce_of_edges_subset hT'_edges hw (Set.mem_union_left B hx)
      (Set.mem_union_right A hy) (hT'_tree.connected _ _),
    vertexDist_eq_induce_of_edges_subset h₁ hw₁ hx ha (hT₁.connected _ _),
    vertexDist_eq_induce_of_edges_subset h₂ hw₂ hb hy (hT₂.connected _ _)]
  obtain ⟨p₁, hp₁_path, hp₁_len⟩ :=
    SimpleGraph.exists_isPath_walkLength_eq_vertexDist (inducedWeight_nonneg hw₁ A)
      (hT₁.connected ⟨x, hx⟩ ⟨a, ha⟩)
  obtain ⟨p₂, hp₂_path, hp₂_len⟩ :=
    SimpleGraph.exists_isPath_walkLength_eq_vertexDist (inducedWeight_nonneg hw₂ B)
      (hT₂.connected ⟨b, hb⟩ ⟨y, hy⟩)
  have hab_ne : a ≠ b := fun h ↦ Set.disjoint_left.mp hdisj ha (h ▸ hb)
  have hab_adj : (T'.induce (A ∪ B)).Adj
      ⟨a, Set.mem_union_left B ha⟩ ⟨b, Set.mem_union_right A hb⟩ :=
    glueTrees_adj_iff.mpr (Or.inr (Or.inr ((SimpleGraph.edge_adj a b a b).mpr
      ⟨Or.inl ⟨rfl, rfl⟩, hab_ne⟩)))
  let incA : T₁.induce A →g T'.induce (A ∪ B) :=
    { toFun := fun u ↦ ⟨u.1, Set.mem_union_left B u.2⟩
      map_rel' := fun h ↦ glueTrees_adj_iff.mpr (Or.inl h) }
  let incB : T₂.induce B →g T'.induce (A ∪ B) :=
    { toFun := fun u ↦ ⟨u.1, Set.mem_union_right A u.2⟩
      map_rel' := fun h ↦ glueTrees_adj_iff.mpr (Or.inr (Or.inl h)) }
  have hincA_inj : Function.Injective incA :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun z : (A ∪ B : Set V) ↦ z.1) h)
  have hincB_inj : Function.Injective incB :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun z : (A ∪ B : Set V) ↦ z.1) h)
  let q₁ : (T'.induce (A ∪ B)).Walk ⟨x, Set.mem_union_left B hx⟩ ⟨a, Set.mem_union_left B ha⟩ :=
    (p₁.map incA).copy rfl rfl
  let q₂ : (T'.induce (A ∪ B)).Walk ⟨b, Set.mem_union_right A hb⟩ ⟨y, Set.mem_union_right A hy⟩ :=
    (p₂.map incB).copy rfl rfl
  let full := q₁.append (Walk.cons hab_adj q₂)
  have hfull_nodup : full.support.Nodup := by
    dsimp only [full, q₁, q₂]
    rw [Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_copy,
      Walk.support_copy]
    refine List.nodup_append.mpr ⟨(hp₁_path.map hincA_inj).support_nodup,
      (hp₂_path.map hincB_inj).support_nodup, fun u hu v hv huv ↦ ?_⟩
    subst huv
    rw [Walk.support_map] at hu hv
    obtain ⟨u₁, -, rfl⟩ := List.mem_map.mp hu
    obtain ⟨u₂, -, hu₂⟩ := List.mem_map.mp hv
    have heq : u₁.1 = u₂.1 := (congrArg Subtype.val hu₂).symm
    exact Set.disjoint_left.mp hdisj u₁.2 (heq ▸ u₂.2)
  have hfull_path : full.IsPath := Walk.IsPath.mk' hfull_nodup
  rw [vertexDist_eq_walkLength_of_isTree hT'_tree (inducedWeight_nonneg hw _) full hfull_path]
  have hlen1 : SimpleGraph.walkLength (inducedWeight w (A ∪ B)) q₁ =
      SimpleGraph.walkLength (inducedWeight w A) p₁ :=
    walkLength_map_induce_subset w incA (fun _ ↦ rfl) p₁
  have hlen2 : SimpleGraph.walkLength (inducedWeight w (A ∪ B)) q₂ =
      SimpleGraph.walkLength (inducedWeight w B) p₂ :=
    walkLength_map_induce_subset w incB (fun _ ↦ rfl) p₂
  dsimp only [full]
  rw [SimpleGraph.walkLength_append, SimpleGraph.walkLength_cons, inducedWeight_mk,
    hlen1, hlen2, hp₁_len, hp₂_len]
  ring

/-- Special case at the new local root `b`: `d_{T'}(x, b) = d_{T₁}(x, a) + w(a, b)`
(`main.tex:214, 360`). -/
theorem glueTrees_vertexDist_bridge [Finite V] {T₁ T₂ : SimpleGraph V} {A B : Set V} {a b : V}
    (hdisj : Disjoint A B)
    (h₁ : ∀ ⦃x y : V⦄, T₁.Adj x y → x ∈ A ∧ y ∈ A)
    (h₂ : ∀ ⦃x y : V⦄, T₂.Adj x y → x ∈ B ∧ y ∈ B)
    (hT₁ : (T₁.induce A).IsTree) (hT₂ : (T₂.induce B).IsTree)
    (ha : a ∈ A) (hb : b ∈ B)
    {w : Sym2 V → ℝ} (hw : ∀ ⦃x y : V⦄, (glueTrees T₁ T₂ a b).Adj x y → 0 ≤ w s(x, y))
    {x : V} (hx : x ∈ A) :
    (glueTrees T₁ T₂ a b).vertexDist w x b = T₁.vertexDist w x a + w s(a, b) := by
  have hw₂ : ∀ ⦃u v : V⦄, T₂.Adj u v → 0 ≤ w s(u, v) :=
    fun _ _ h ↦ hw (glueTrees_adj_iff.mpr (Or.inr (Or.inl h)))
  rw [glueTrees_vertexDist_cross hdisj h₁ h₂ hT₁ hT₂ ha hb hw hx hb,
    SimpleGraph.vertexDist_self hw₂, add_zero]

/-- If `T.induce Set.univ` is a tree, then `T` itself is a tree. -/
theorem isTree_of_isTree_induce_univ {T : SimpleGraph V} (h : (T.induce Set.univ).IsTree) :
    T.IsTree := by
  let iso : T.induce Set.univ ≃g T :=
    { toEquiv := Equiv.Set.univ V
      map_rel_iff' := Iff.rfl }
  exact iso.isTree_iff.mp h

end TreeGluing

section FeasibilityAndExistence

variable {V ι : Type*}

/-- Exact characterization of CluSPT feasibility: a clustered spanning tree exists if and only if
`G` is connected and every cluster-induced subgraph `G[V_i]` is connected (`main.tex:128–164`). -/
theorem exists_isCluSPTSolution_iff [Finite V] [Finite ι]
    {G : SimpleGraph V} {P : ClusterPartition V ι} :
    (∃ T : SimpleGraph V, IsCluSPTSolution G P T) ↔
      G.Connected ∧ ∀ i : ι, (G.induce (P.clusterSet i)).Connected := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Fintype ι := Fintype.ofFinite ι
  constructor
  · rintro ⟨T, hT⟩
    have hTG : T ≤ G := hT.isSpanningTree.1
    refine ⟨hT.isSpanningTree.2.connected.mono hTG, fun i ↦ ?_⟩
    exact (hT.cluster_connected i).mono (fun _ _ h ↦ hTG h)
  · rintro ⟨hG, hclu⟩
    obtain ⟨v₀⟩ := hG.nonempty
    let i₀ : ι := P.clusterOf v₀
    have hind : ∀ n : ℕ, n ≤ Fintype.card ι - 1 →
        ∃ (S : Finset ι) (T : SimpleGraph V),
          S.card = n + 1 ∧ T ≤ G ∧
          (∀ ⦃x y : V⦄, T.Adj x y → x ∈ P.unionSet S ∧ y ∈ P.unionSet S) ∧
          (T.induce (P.unionSet S)).IsTree ∧
          (∀ i ∈ S, (T.induce (P.clusterSet i)).Connected) := by
      intro n
      induction n with
      | zero =>
        intro _
        obtain ⟨x₀, hx₀⟩ := P.clusterSet_nonempty i₀
        obtain ⟨Ti, hTi⟩ := exists_isShortestPathTree (hclu i₀) (w := fun _ ↦ 0)
          (fun _ _ _ ↦ le_rfl) ⟨x₀, hx₀⟩
        let T0 := embedInduced (P.clusterSet i₀) Ti
        refine ⟨{i₀}, T0, Finset.card_singleton i₀, embedInduced_le hTi.isSpanningTree.1, ?_, ?_,
          ?_⟩
        · intro x y hxy
          have hm := embedInduced_adj_mem hxy
          exact ⟨P.clusterSet_subset_unionSet (Finset.mem_singleton_self i₀) hm.1,
            P.clusterSet_subset_unionSet (Finset.mem_singleton_self i₀) hm.2⟩
        · have hunion : P.unionSet ({i₀} : Finset ι) = P.clusterSet i₀ := by
            ext x; simp
          rw [hunion, embedInduced_induce]
          exact hTi.isSpanningTree.2
        · intro i hi
          rw [Finset.mem_singleton.mp hi, embedInduced_induce]
          exact hTi.isSpanningTree.2.connected
      | succ n ih =>
        intro hn
        obtain ⟨S, T, hScard, hTG, hTedges, hTtree, hTclu⟩ := ih (by omega)
        let Sverts : Finset V := Finset.univ.filter (fun x : V ↦ P.clusterOf x ∈ S)
        have hSne : Sverts.Nonempty := by
          obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
          obtain ⟨x, hx⟩ := P.clusterSet_nonempty i
          exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.mem_clusterSet_iff.mp hx ▸ hi⟩⟩
        have hSproper : Sverts ≠ Finset.univ := by
          have hcard_lt : S.card < Fintype.card ι := by omega
          obtain ⟨j, -, hjS⟩ : ∃ j ∈ (Finset.univ : Finset ι), j ∉ S := by
            by_contra hall
            push Not at hall
            have : Finset.univ ⊆ S := fun j hj ↦ hall j hj
            have := Finset.card_le_card this
            simp only [Finset.card_univ] at this
            omega
          obtain ⟨y, hy⟩ := P.clusterSet_nonempty j
          intro heq
          have hyin : y ∈ Sverts := by
            rw [heq]
            exact Finset.mem_univ y
          exact hjS (P.mem_clusterSet_iff.mp hy ▸ (Finset.mem_filter.mp hyin).2)
        obtain ⟨e, he⟩ := SimpleGraph.exists_isOutgoingEdge hG hSne hSproper
        obtain ⟨heG, a, haS, b, hbS, rfl⟩ := he
        have hadj : G.Adj a b := (SimpleGraph.mem_edgeSet G).mp heG
        have haU : a ∈ P.unionSet S := P.mem_unionSet_iff.mpr (Finset.mem_filter.mp haS).2
        have hbnot : P.clusterOf b ∉ S := fun hc ↦
          hbS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
        let j : ι := P.clusterOf b
        obtain ⟨Tj, hTj⟩ := exists_isShortestPathTree (hclu j) (w := fun _ ↦ 0)
          (fun _ _ _ ↦ le_rfl) ⟨b, P.mem_clusterSet_self b⟩
        let T2 := embedInduced (P.clusterSet j) Tj
        have hdisj : Disjoint (P.unionSet S) (P.clusterSet j) := by
          rw [Set.disjoint_left]
          intro x hxS hxj
          have hcx : P.clusterOf x = j := P.mem_clusterSet_iff.mp hxj
          have hxin : P.clusterOf x ∈ S := P.mem_unionSet_iff.mp hxS
          rw [hcx] at hxin
          exact hbnot hxin
        have hunion : P.unionSet S ∪ P.clusterSet j = P.unionSet (insert j S) := by
          ext x
          simp only [Set.mem_union, ClusterPartition.mem_unionSet_iff,
            ClusterPartition.mem_clusterSet_iff, Finset.mem_insert]
          tauto
        refine ⟨insert j S, glueTrees T T2 a b, ?_,
          glueTrees_le hTG (embedInduced_le hTj.isSpanningTree.1) hadj, ?_, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hbnot, hScard]
        · intro x y hxy
          rw [← hunion]
          exact glueTrees_edges_subset hTedges (fun _ _ h ↦ embedInduced_adj_mem h)
            haU (P.mem_clusterSet_self b) hxy
        · rw [← hunion]
          refine glueTrees_isTree_union hdisj hTedges (fun _ _ h ↦ embedInduced_adj_mem h)
            hTtree ?_ haU (P.mem_clusterSet_self b)
          rw [embedInduced_induce]
          exact hTj.isSpanningTree.2
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hiS
          · rw [glueTrees_induce_right hdisj hTedges haU, embedInduced_induce]
            exact hTj.isSpanningTree.2.connected
          · rw [glueTrees_induce_subset_left hdisj (P.clusterSet_subset_unionSet hiS)
              (fun _ _ h ↦ embedInduced_adj_mem h) (P.mem_clusterSet_self b)]
            exact hTclu i hiS
    have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
    obtain ⟨S, T, hScard, hTG, -, hTtree, hTclu⟩ := hind (Fintype.card ι - 1) le_rfl
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by omega)
    rw [hSuniv, P.unionSet_univ] at hTtree
    exact ⟨T, isCluSPTSolution_iff.mpr
      ⟨⟨hTG, isTree_of_isTree_induce_univ hTtree⟩, fun i ↦ hTclu i (hSuniv ▸ Finset.mem_univ i)⟩⟩

/-- Every finite connected weighted graph whose cluster-induced subgraphs are connected admits a
globally optimal CluSPT solution (`main.tex:148–169`). -/
theorem exists_isOptimalCluSPT [Fintype V] [Finite ι]
    {G : SimpleGraph V} (w : Sym2 V → ℝ) {P : ClusterPartition V ι}
    (hG : G.Connected) (hclu : ∀ i : ι, (G.induce (P.clusterSet i)).Connected) (s : V) :
    ∃ T : SimpleGraph V, IsOptimalCluSPT G w P s T := by
  classical
  have hne : (Finset.univ.filter (fun T : SimpleGraph V ↦ IsCluSPTSolution G P T)).Nonempty := by
    obtain ⟨T₀, hT₀⟩ := exists_isCluSPTSolution_iff.mpr ⟨hG, hclu⟩
    exact ⟨T₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT₀⟩⟩
  obtain ⟨T, hTmem, hTmin⟩ :=
    Finset.exists_min_image _ (cluSPTCost w s) hne
  exact ⟨T, isOptimalCluSPT_iff.mpr ⟨(Finset.mem_filter.mp hTmem).2, fun T' hT' ↦
    hTmin T' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'⟩)⟩⟩

end FeasibilityAndExistence

end Papers.arxiv_2005_04095
