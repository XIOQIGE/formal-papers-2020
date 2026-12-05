module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Gottesbüren, Michael Hamann, Sebastian
   Schlag, Dorothea Wagner, "Advanced Flow-Based Multilevel Hypergraph Partitioning",
   arXiv:2003.12110, https://arxiv.org/abs/2003.12110. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import PaperLib.Combinatorics.Hypergraph.Cut
public import TauCeti.Combinatorics.Network.SetFlow
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Preliminaries for Weighted HyperFlowCutter (`arXiv:2003.12110`, Section 2)

This module formalizes the foundational definitions and network-flow preliminaries from Section 2
(`sec:prelim`, `main.tex:160-196`) of Gottesbüren, Hamann, Schlag, and Wagner, *Advanced Flow-Based
Multilevel Hypergraph Partitioning* (`arXiv:2003.12110`).

We build directly on the canonical carriers `MultiHypergraph`
(`PaperLib.Combinatorics.Hypergraph.MultiHypergraph`), hypergraph terminal cuts and `k`-partitions
(`PaperLib.Combinatorics.Hypergraph.Cut`), and multi-terminal network flows (`TauCeti.SetFlow`,
`TauCeti.TerminalCut`).

## Main definitions

- `Papers.arxiv_2003_12110.starExpansion`: bipartite star expansion of a hypergraph, recalling
  `MultiHypergraph.leviGraph` (`main.tex:169`).
- `Papers.arxiv_2003_12110.restrictHypergraph`: induced hypergraph `H[V']` obtained by
  intersecting every hyperedge with `V'` (`main.tex:168`).
- `Papers.arxiv_2003_12110.setWeight`: additive set extension `f(X) = ∑ x ∈ X, f x`
  (`main.tex:171`).
- `Papers.arxiv_2003_12110.IsBalancedPartition`: `ε`-balanced `k`-way hypergraph partition
  (`main.tex:174-175`).
- `Papers.arxiv_2003_12110.connectedBlocks`, `hyperedgeConnectivity`, `connectivityMetric`:
  the connectivity objective `∑ e ∈ E, ω(e) (λ(e) - 1)` (`main.tex:176-178`).
- `Papers.arxiv_2003_12110.sourceReachable`, `targetReachable`, `HasAugmentingPath`:
  residual-network source/target reachability (`S_r`, `T_r`) and augmenting paths
  (`main.tex:186-188`).

## Main results

- `connectivityMetric_two_eq_cutVal`: for `k = 2`, the connectivity objective coincides with the
  weighted cut value.
- `setFlow_isMaximum_iff_not_hasAugmentingPath` and `setFlow_maxFlow_eq_minCut`: multi-terminal
  Ford–Fulkerson optimality and max-flow/min-cut duality (`main.tex:189-192`).
- `isLeast_sourceReachable` and `isGreatest_compl_targetReachable`: the source-side cut
  `(S_r, V \ S_r)` and target-side cut `(V \ T_r, T_r)` are the smallest and largest minimum
  `S`-`T` cuts (`main.tex:193-194`).
- `targetSideCut_reversed_counterexample`: counterexample showing that edges from `T_r` to
  `V \ T_r` (as written at `main.tex:193`) need not have capacity equal to the minimum `S`-`T` cut
  value; the minimum cut crosses from `V \ T_r` to `T_r`.
- `exists_unreached_vertex_in_maxFlow`: witness that `V \ (S_r ∪ T_r)` can be nonempty for a
  maximum flow (`main.tex:195`).
-/

public section

namespace Papers.arxiv_2003_12110

open Finset

/-! ### Section 2: Hypergraphs, Restrictions, Star Expansion, and Partitioning -/

section HypergraphPrelims

variable {V E K : Type*}

/-- The *star expansion* of a hypergraph `H` (`main.tex:169`), recalled 1:1 from
`MultiHypergraph.leviGraph`. -/
abbrev starExpansion (H : MultiHypergraph V E) : SimpleGraph (H.verts ⊕ H.edges) :=
  H.leviGraph

/-- The hypergraph `H[U] = (V ∩ U, {e ∩ U | e ∈ E})` induced by a vertex subset `U`
(`main.tex:168`), restricting every hyperedge's pins to `U`. -/
def restrictHypergraph [DecidableEq V] (H : MultiHypergraph V E) (U : Finset V) :
    MultiHypergraph V E where
  verts := H.verts ∩ U
  edges := H.edges
  inc e := H.inc e ∩ U
  inc_subset_verts e he := Finset.inter_subset_inter_right (H.inc_subset_verts he)
  inc_eq_empty_of_notMem e he := by rw [H.inc_eq_empty_of_notMem he, Finset.empty_inter]

/-- Vertex set of `restrictHypergraph H U`. -/
@[simp]
lemma restrictHypergraph_verts [DecidableEq V] (H : MultiHypergraph V E) (U : Finset V) :
    (restrictHypergraph H U).verts = H.verts ∩ U := by rfl

/-- Hyperedge index set of `restrictHypergraph H U`. -/
@[simp]
lemma restrictHypergraph_edges [DecidableEq V] (H : MultiHypergraph V E) (U : Finset V) :
    (restrictHypergraph H U).edges = H.edges := by rfl

/-- Pin set of `e` in `restrictHypergraph H U`. -/
@[simp]
lemma restrictHypergraph_inc [DecidableEq V] (H : MultiHypergraph V E) (U : Finset V) (e : E) :
    (restrictHypergraph H U).inc e = H.inc e ∩ U := by rfl

/-- Additive extension `f(X) = ∑ x ∈ X, f x` of a weight function to finite sets
(`main.tex:171`). -/
def setWeight [AddCommMonoid K] (f : V → K) (X : Finset V) : K :=
  ∑ x ∈ X, f x

/-- Explicit sum formula for `setWeight`. -/
lemma setWeight_eq_sum [AddCommMonoid K] (f : V → K) (X : Finset V) :
    setWeight f X = ∑ x ∈ X, f x := by rfl

/-- Weight of the empty set is zero. -/
@[simp]
lemma setWeight_empty [AddCommMonoid K] (f : V → K) : setWeight f ∅ = 0 := by
  simp [setWeight]

/-- Weight of a singleton `{v}` is `f v`. -/
@[simp]
lemma setWeight_singleton [AddCommMonoid K] (f : V → K) (v : V) : setWeight f {v} = f v := by
  simp [setWeight]

/-- Weight is additive over disjoint unions. -/
lemma setWeight_union [DecidableEq V] [AddCommMonoid K] (f : V → K) {X Y : Finset V}
    (hXY : Disjoint X Y) : setWeight f (X ∪ Y) = setWeight f X + setWeight f Y :=
  Finset.sum_union hXY

/-- Weight after inserting a fresh element `v ∉ X`. -/
lemma setWeight_insert [DecidableEq V] [AddCommMonoid K] (f : V → K) {X : Finset V} {v : V}
    (hv : v ∉ X) : setWeight f (insert v X) = f v + setWeight f X :=
  Finset.sum_insert hv

/-- Weight decomposition at a member `v ∈ X`. -/
lemma setWeight_erase_add [DecidableEq V] [AddCommMonoid K] (f : V → K) {X : Finset V} {v : V}
    (hv : v ∈ X) : setWeight f (X.erase v) + f v = setWeight f X :=
  Finset.sum_erase_add X f hv

/-- Weight is monotone with respect to subset inclusion for nonnegative weight functions. -/
@[gcongr]
lemma setWeight_mono [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K] {f : V → K}
    (hf : ∀ x, 0 ≤ f x) {X Y : Finset V} (hXY : X ⊆ Y) : setWeight f X ≤ setWeight f Y :=
  Finset.sum_le_sum_of_subset_of_nonneg hXY fun x _ _ ↦ hf x

/-- Weight of a disjoint union partitioned by a `k`-partition equals total vertex weight. -/
lemma sum_setWeight_isKPartition [AddCommMonoid K] {H : MultiHypergraph V E} {k : ℕ}
    {P : Fin k → Finset V} (hP : H.IsKPartition P) (f : V → K) :
    ∑ i : Fin k, setWeight f (P i) = setWeight f H.verts := by
  classical
  have hbi : Finset.univ.biUnion P = H.verts := by
    convert hP.2.2
  rw [setWeight, ← hbi, Finset.sum_biUnion]
  · rfl
  · intro i _ j _ hij
    exact hP.2.1 hij

/-- A `k`-way partition `P` of `H` is *`ε`-balanced* (`main.tex:174-175`) with respect to vertex
weights `φ` if `0 < k`, `ε ∈ [0, 1)`, `H.IsKPartition P`, and every block `P i` satisfies
`φ(P i) ≤ (1 + ε) * (φ(V) / k)`. -/
def IsBalancedPartition (H : MultiHypergraph V E) (φ : V → ℕ) (ε : ℝ) {k : ℕ}
    (P : Fin k → Finset V) : Prop :=
  0 < k ∧ H.IsKPartition P ∧ 0 ≤ ε ∧ ε < 1 ∧
    ∀ i : Fin k,
      ((setWeight φ (P i) : ℕ) : ℝ) ≤ (1 + ε) * (((setWeight φ H.verts : ℕ) : ℝ) / (k : ℝ))

/-- Characterization of `IsBalancedPartition`. -/
lemma isBalancedPartition_iff (H : MultiHypergraph V E) (φ : V → ℕ) (ε : ℝ) {k : ℕ}
    (P : Fin k → Finset V) :
    IsBalancedPartition H φ ε P ↔
      0 < k ∧ H.IsKPartition P ∧ 0 ≤ ε ∧ ε < 1 ∧
        ∀ i : Fin k,
          ((setWeight φ (P i) : ℕ) : ℝ) ≤
            (1 + ε) * (((setWeight φ H.verts : ℕ) : ℝ) / (k : ℝ)) :=
  Iff.rfl

/-- The set `Λ(e)` of blocks of `P` connected by hyperedge `e` (`main.tex:176`). -/
def connectedBlocks [DecidableEq V] (H : MultiHypergraph V E) {k : ℕ} (P : Fin k → Finset V)
    (e : E) : Finset (Fin k) :=
  Finset.univ.filter fun i ↦ (P i ∩ H.inc e).Nonempty

/-- Membership characterization of `connectedBlocks H P e`. -/
lemma mem_connectedBlocks_iff [DecidableEq V] {H : MultiHypergraph V E} {k : ℕ}
    {P : Fin k → Finset V} {e : E} {i : Fin k} :
    i ∈ connectedBlocks H P e ↔ ∃ v ∈ H.inc e, v ∈ P i := by
  simp only [connectedBlocks, Finset.mem_filter, Finset.mem_univ, true_and, Finset.Nonempty,
    Finset.mem_inter]
  exact ⟨fun ⟨v, hvP, hve⟩ ↦ ⟨v, hve, hvP⟩, fun ⟨v, hve, hvP⟩ ↦ ⟨v, hvP, hve⟩⟩

/-- The *connectivity* `λ(e) = |Λ(e)|` of hyperedge `e` with respect to `P` (`main.tex:177`). -/
def hyperedgeConnectivity [DecidableEq V] (H : MultiHypergraph V E) {k : ℕ}
    (P : Fin k → Finset V) (e : E) : ℕ :=
  #(connectedBlocks H P e)

/-- `hyperedgeConnectivity H P e` equals the cardinality of `connectedBlocks H P e`. -/
lemma hyperedgeConnectivity_eq_card [DecidableEq V] (H : MultiHypergraph V E) {k : ℕ}
    (P : Fin k → Finset V) (e : E) :
    hyperedgeConnectivity H P e = #(connectedBlocks H P e) := by rfl

/-- Any hyperedge with at least one pin has connectivity at least `1` under any `k`-partition. -/
theorem one_le_hyperedgeConnectivity_of_nonempty [DecidableEq V] {H : MultiHypergraph V E} {k : ℕ}
    {P : Fin k → Finset V} (hP : H.IsKPartition P) {e : E} (he : e ∈ H.edges)
    (hne : (H.inc e).Nonempty) : 1 ≤ hyperedgeConnectivity H P e := by
  obtain ⟨v, hv⟩ := hne
  have hvV : v ∈ H.verts := H.inc_subset_verts he hv
  have hbi : Finset.univ.biUnion P = H.verts := by
    convert hP.2.2
  rw [← hbi, Finset.mem_biUnion] at hvV
  obtain ⟨i, _, hvi⟩ := hvV
  exact Finset.one_le_card.mpr ⟨i, mem_connectedBlocks_iff.mpr ⟨v, hv, hvi⟩⟩

/-- The *connectivity metric* `∑ e ∈ E, ω(e) (λ(e) - 1)` (`main.tex:178`). -/
def connectivityMetric [DecidableEq V] (H : MultiHypergraph V E) (ω : E → ℕ) {k : ℕ}
    (P : Fin k → Finset V) : ℕ :=
  ∑ e ∈ H.edges, ω e * (hyperedgeConnectivity H P e - 1)

/-- Sum formula for `connectivityMetric`. -/
lemma connectivityMetric_eq_sum [DecidableEq V] (H : MultiHypergraph V E) (ω : E → ℕ) {k : ℕ}
    (P : Fin k → Finset V) :
    connectivityMetric H ω P = ∑ e ∈ H.edges, ω e * (hyperedgeConnectivity H P e - 1) := by rfl

private lemma hyperedgeConnectivity_two_sub_one_eq_one [DecidableEq V] {H : MultiHypergraph V E}
    {P : Fin 2 → Finset V} (hP : H.IsKPartition P) {e : E} (he : e ∈ H.edges) :
    (e ∈ H.cutEdges (P 0) → hyperedgeConnectivity H P e - 1 = 1) ∧
    (e ∉ H.cutEdges (P 0) → hyperedgeConnectivity H P e - 1 = 0) := by
  have hP1 : P 1 = H.verts \ P 0 := (MultiHypergraph.isKPartition_two_iff.mp hP).2.2.2
  have h0_iff : (0 : Fin 2) ∈ connectedBlocks H P e ↔ ∃ u ∈ H.inc e, u ∈ P 0 :=
    mem_connectedBlocks_iff
  have h1_iff : (1 : Fin 2) ∈ connectedBlocks H P e ↔ ∃ v ∈ H.inc e, v ∉ P 0 := by
    rw [mem_connectedBlocks_iff, hP1]
    exact ⟨fun ⟨v, hv, hv'⟩ ↦ ⟨v, hv, (Finset.mem_sdiff.mp hv').2⟩,
      fun ⟨v, hv, hv'⟩ ↦ ⟨v, hv, Finset.mem_sdiff.mpr ⟨H.inc_subset_verts he hv, hv'⟩⟩⟩
  have hcut : e ∈ H.cutEdges (P 0) ↔
      (0 : Fin 2) ∈ connectedBlocks H P e ∧ (1 : Fin 2) ∈ connectedBlocks H P e := by
    rw [MultiHypergraph.mem_cutEdges_iff, h0_iff, h1_iff, and_iff_right he]
  rw [hyperedgeConnectivity, hcut]
  by_cases h0 : (0 : Fin 2) ∈ connectedBlocks H P e <;>
    by_cases h1 : (1 : Fin 2) ∈ connectedBlocks H P e
  · have hEq : connectedBlocks H P e = Finset.univ := by
      ext i; fin_cases i <;> simp [h0, h1]
    simp [hEq]
  · have hEq : connectedBlocks H P e = {0} := by
      ext i; fin_cases i <;> simp [h0, h1]
    simp [hEq]
  · have hEq : connectedBlocks H P e = {1} := by
      ext i; fin_cases i <;> simp [h0, h1]
    simp [hEq]
  · have hEq : connectedBlocks H P e = ∅ := by
      ext i; fin_cases i <;> simp [h0, h1]
    simp [hEq]

/-- For a bipartition (`k = 2`), the connectivity metric equals the weighted hyperedge cut value. -/
theorem connectivityMetric_two_eq_cutVal [DecidableEq V] {H : MultiHypergraph V E} (ω : E → ℕ)
    {P : Fin 2 → Finset V} (hP : H.IsKPartition P) :
    connectivityMetric H ω P = H.cutVal ω (P 0) := by
  classical
  rw [connectivityMetric, MultiHypergraph.cutVal_def]
  have hfilter : H.edges.filter (· ∈ H.cutEdges (P 0)) = H.cutEdges (P 0) := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (H.cutEdges_subset_edges (P 0))]
  rw [← hfilter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hcase := hyperedgeConnectivity_two_sub_one_eq_one hP he
  by_cases hcut : e ∈ H.cutEdges (P 0)
  · simp [hcut, hcase.1 hcut]
  · simp [hcut, hcase.2 hcut]

end HypergraphPrelims

/-! ### Section 2: Maximum Flows, Residual Reachability, and Source/Target Cuts -/

section NetworkFlows

universe u v w

variable {V : Type u} {Q : V → V → Type v} {K : Type w}
variable [Fintype V] [∀ x y, Fintype (Q x y)]
variable [AddCommGroup K] [LinearOrder K]

/-- Source-reachable vertex set `S_r` in the residual network of a multi-terminal flow `f`
(`main.tex:186-187`). -/
noncomputable def sourceReachable {cap : TauCeti.Assignment Q K} {S T : Finset V}
    (f : TauCeti.SetFlow cap S T) : Finset V :=
  @Finset.filter V
    (fun v ↦ ∃ s ∈ S, TauCeti.PositiveReachable (TauCeti.residualCapacity 0 cap f.toFun) s v)
    (Classical.decPred _) Finset.univ

/-- Target-reachable vertex set `T_r` in the residual network of a multi-terminal flow `f`
(`main.tex:186-187`). -/
noncomputable def targetReachable {cap : TauCeti.Assignment Q K} {S T : Finset V}
    (f : TauCeti.SetFlow cap S T) : Finset V :=
  @Finset.filter V
    (fun v ↦ ∃ t ∈ T, TauCeti.PositiveReachable (TauCeti.residualCapacity 0 cap f.toFun) v t)
    (Classical.decPred _) Finset.univ

/-- Existence of an `S`-`T` augmenting path in the residual network of `f` (`main.tex:188`). -/
def HasAugmentingPath {cap : TauCeti.Assignment Q K} {S T : Finset V}
    (f : TauCeti.SetFlow cap S T) : Prop :=
  ∃ s ∈ S, ∃ t ∈ T, TauCeti.PositiveReachable (TauCeti.residualCapacity 0 cap f.toFun) s t

/-- Characterization of `HasAugmentingPath f`. -/
lemma hasAugmentingPath_iff {cap : TauCeti.Assignment Q K} {S T : Finset V}
    (f : TauCeti.SetFlow cap S T) :
    HasAugmentingPath f ↔
      ∃ s ∈ S, ∃ t ∈ T, TauCeti.PositiveReachable (TauCeti.residualCapacity 0 cap f.toFun) s t :=
  Iff.rfl

/-- Membership characterization of `sourceReachable f`. -/
lemma mem_sourceReachable_iff {cap : TauCeti.Assignment Q K} {S T : Finset V}
    (f : TauCeti.SetFlow cap S T) {v : V} :
    v ∈ sourceReachable f ↔
      ∃ s ∈ S, TauCeti.PositiveReachable (TauCeti.residualCapacity 0 cap f.toFun) s v := by
  classical
  simp [sourceReachable]

/-- Membership characterization of `targetReachable f`. -/
lemma mem_targetReachable_iff {cap : TauCeti.Assignment Q K} {S T : Finset V}
    (f : TauCeti.SetFlow cap S T) {v : V} :
    v ∈ targetReachable f ↔
      ∃ t ∈ T, TauCeti.PositiveReachable (TauCeti.residualCapacity 0 cap f.toFun) v t := by
  classical
  simp [targetReachable]

/-- Every source terminal belongs to `sourceReachable f`. -/
lemma subset_sourceReachable {cap : TauCeti.Assignment Q K} {S T : Finset V}
    (f : TauCeti.SetFlow cap S T) : S ⊆ sourceReachable f := fun s hs ↦
  (mem_sourceReachable_iff f).mpr ⟨s, hs, .refl _ s⟩

/-- Every target terminal belongs to `targetReachable f`. -/
lemma subset_targetReachable {cap : TauCeti.Assignment Q K} {S T : Finset V}
    (f : TauCeti.SetFlow cap S T) : T ⊆ targetReachable f := fun t ht ↦
  (mem_targetReachable_iff f).mpr ⟨t, ht, .refl _ t⟩

/-- `sourceReachable f` is closed under positive residual reachability. -/
lemma mem_sourceReachable_of_positiveReachable {cap : TauCeti.Assignment Q K} {S T : Finset V}
    (f : TauCeti.SetFlow cap S T) {u v : V} (hu : u ∈ sourceReachable f)
    (huv : TauCeti.PositiveReachable (TauCeti.residualCapacity 0 cap f.toFun) u v) :
    v ∈ sourceReachable f := by
  obtain ⟨s, hs, hsu⟩ := (mem_sourceReachable_iff f).mp hu
  exact (mem_sourceReachable_iff f).mpr ⟨s, hs, hsu.trans huv⟩

/-- `targetReachable f` is backward-closed under positive residual reachability. -/
lemma mem_targetReachable_of_positiveReachable {cap : TauCeti.Assignment Q K} {S T : Finset V}
    (f : TauCeti.SetFlow cap S T) {u v : V} (hv : v ∈ targetReachable f)
    (huv : TauCeti.PositiveReachable (TauCeti.residualCapacity 0 cap f.toFun) u v) :
    u ∈ targetReachable f := by
  obtain ⟨t, ht, hvt⟩ := (mem_targetReachable_iff f).mp hv
  exact (mem_targetReachable_iff f).mpr ⟨t, ht, huv.trans hvt⟩

/-- `f` has an augmenting path if and only if `sourceReachable f` and `targetReachable f` overlap.
-/
lemma hasAugmentingPath_iff_not_disjoint {cap : TauCeti.Assignment Q K} {S T : Finset V}
    (f : TauCeti.SetFlow cap S T) :
    HasAugmentingPath f ↔ ¬ Disjoint (sourceReachable f) (targetReachable f) := by
  rw [Finset.not_disjoint_iff]
  constructor
  · rintro ⟨s, hs, t, ht, hst⟩
    exact ⟨s, subset_sourceReachable f hs, (mem_targetReachable_iff f).mpr ⟨t, ht, hst⟩⟩
  · rintro ⟨v, hvS, hvT⟩
    obtain ⟨s, hs, hsv⟩ := (mem_sourceReachable_iff f).mp hvS
    obtain ⟨t, ht, hvt⟩ := (mem_targetReachable_iff f).mp hvT
    exact ⟨s, hs, t, ht, hsv.trans hvt⟩

section OrderedFlow

variable [IsOrderedAddMonoid K]

/-- A flow `f` between disjoint terminal sets is maximum if and only if its residual network has no
augmenting path (`main.tex:189-190`), recalling `TauCeti.SetFlow.tfae_isMaximum`. -/
theorem setFlow_isMaximum_iff_not_hasAugmentingPath {cap : TauCeti.Assignment Q K}
    {S T : Finset V} (hST : Disjoint S T) (f : TauCeti.SetFlow cap S T) :
    f.IsMaximum ↔ ¬ HasAugmentingPath f := by
  classical
  have h := (f.tfae_isMaximum hST).out 1 2
  simpa [HasAugmentingPath] using h

/-- For a maximum flow between disjoint terminal sets, `S_r` and `T_r` are disjoint. -/
theorem disjoint_sourceReachable_targetReachable_of_isMaximum {cap : TauCeti.Assignment Q K}
    {S T : Finset V} (hST : Disjoint S T) {f : TauCeti.SetFlow cap S T} (hf : f.IsMaximum) :
    Disjoint (sourceReachable f) (targetReachable f) := by
  by_contra h
  exact (setFlow_isMaximum_iff_not_hasAugmentingPath hST f).mp hf
    ((hasAugmentingPath_iff_not_disjoint f).mpr h)

variable [DecidableEq V]

/-- Multi-terminal max-flow/min-cut theorem (`main.tex:192`): for disjoint `S, T` and nonnegative
capacities, there exist a maximum `S`-`T` flow `f` and a minimum `S`-`T` cut `A` of equal value. -/
theorem setFlow_maxFlow_eq_minCut {cap : TauCeti.Assignment Q K} (hcap : 0 ≤ cap)
    {S T : Finset V} (hST : Disjoint S T) :
    ∃ (f : TauCeti.SetFlow cap S T) (A : Finset V),
      f.IsMaximum ∧
        TauCeti.TerminalCut.IsMinimum (fun X : Finset V ↦ TauCeti.arrowSum cap X Xᶜ) S T A ∧
        f.val = TauCeti.arrowSum cap A Aᶜ := by
  obtain ⟨f, A, hA, hval⟩ := TauCeti.SetFlow.exists_val_eq_arrowSum hST hcap
  refine ⟨f, A, f.isMaximum_of_val_eq_arrowSum hA hval, ?_, hval⟩
  rw [TauCeti.TerminalCut.isMinimum_iff]
  exact ⟨hA, fun B hB ↦ hval ▸ f.val_le_arrowSum hB⟩

/-- For a maximum flow `f` between disjoint terminal sets, an `S`-`T` cut `A` is minimum if and only
if its capacity equals `f.val`. -/
theorem isMinimum_cut_iff_val_eq {cap : TauCeti.Assignment Q K} {S T : Finset V}
    (hST : Disjoint S T) {f : TauCeti.SetFlow cap S T} (hf : f.IsMaximum) {A : Finset V} :
    TauCeti.TerminalCut.IsMinimum (fun X : Finset V ↦ TauCeti.arrowSum cap X Xᶜ) S T A ↔
      TauCeti.TerminalCut.IsAdmissible S T A ∧ f.val = TauCeti.arrowSum cap A Aᶜ := by
  rw [TauCeti.TerminalCut.isMinimum_iff]
  constructor
  · rintro ⟨hA, hmin⟩
    obtain ⟨B, hB, hval⟩ := hf.exists_val_eq_arrowSum hST
    exact ⟨hA, le_antisymm (f.val_le_arrowSum hA) ((hmin B hB).trans hval.ge)⟩
  · rintro ⟨hA, hval⟩
    exact ⟨hA, fun B hB ↦ hval ▸ f.val_le_arrowSum hB⟩

/-- Residual-closure characterization of minimum `S`-`T` cuts for a maximum `SetFlow` `f`:
`A` is a minimum `S`-`T` cut iff `IsAdmissible S T A` and `A` is closed under positive residual
reachability. -/
theorem isMinimum_cut_iff_residualClosed {cap : TauCeti.Assignment Q K} {S T : Finset V}
    (hST : Disjoint S T) {f : TauCeti.SetFlow cap S T} (hf : f.IsMaximum) {A : Finset V} :
    TauCeti.TerminalCut.IsMinimum (fun X : Finset V ↦ TauCeti.arrowSum cap X Xᶜ) S T A ↔
      TauCeti.TerminalCut.IsAdmissible S T A ∧
        ∀ u ∈ A, ∀ v,
          TauCeti.PositiveReachable (TauCeti.residualCapacity 0 cap f.toFun) u v → v ∈ A := by
  rw [isMinimum_cut_iff_val_eq hST hf]
  refine and_congr_right fun hA ↦ ?_
  rw [f.val_eq_arrowSum_iff hA]
  constructor
  · intro hzero u hu v huv
    refine huv.mem_of_mem (C := (A : Set V)) hu fun x y e hx he ↦ ?_
    by_contra hy
    exact he.ne' (hzero x hx y hy e)
  · intro hclosed u hu v hv e
    refine ((TauCeti.residualCapacity_nonneg f.mem_Icc u v e).eq_or_lt.resolve_right
      fun he ↦ hv ?_).symm
    exact hclosed u hu v (.single e he)

/-- **Source-side cut optimality (`main.tex:193-194`)**: for a maximum flow `f` between disjoint
terminal sets, the source-reachable set `S_r` is the least minimum `S`-`T` cut and has capacity
equal to `f.val`. -/
theorem isLeast_sourceReachable {cap : TauCeti.Assignment Q K} {S T : Finset V}
    (hST : Disjoint S T) {f : TauCeti.SetFlow cap S T} (hf : f.IsMaximum) :
    IsLeast
      {A : Finset V |
        TauCeti.TerminalCut.IsMinimum (fun X : Finset V ↦ TauCeti.arrowSum cap X Xᶜ) S T A}
      (sourceReachable f) ∧
      f.val = TauCeti.arrowSum cap (sourceReachable f) (sourceReachable f)ᶜ := by
  have hmin : TauCeti.TerminalCut.IsMinimum (fun X : Finset V ↦ TauCeti.arrowSum cap X Xᶜ)
      S T (sourceReachable f) := by
    rw [isMinimum_cut_iff_residualClosed hST hf]
    refine ⟨TauCeti.TerminalCut.isAdmissible_iff.mpr ⟨subset_sourceReachable f, ?_⟩,
      fun u hu v huv ↦ mem_sourceReachable_of_positiveReachable f hu huv⟩
    exact (disjoint_sourceReachable_targetReachable_of_isMaximum hST hf).mono_right
      (subset_targetReachable f)
  refine ⟨⟨hmin, fun A hA v hv ↦ ?_⟩, ((isMinimum_cut_iff_val_eq hST hf).mp hmin).2⟩
  obtain ⟨hAdm, hclosed⟩ := (isMinimum_cut_iff_residualClosed hST hf).mp hA
  obtain ⟨s, hs, hsv⟩ := (mem_sourceReachable_iff f).mp hv
  exact hclosed s (hAdm.subset hs) v hsv

/-- **Target-side cut optimality (`main.tex:193-194`, corrected edge orientation)**: for a maximum
flow `f` between disjoint terminal sets, `(V \ T_r, T_r)` is the greatest minimum `S`-`T` cut, and
the edges crossing from `V \ T_r` to `T_r` have total capacity equal to `f.val`. -/
theorem isGreatest_compl_targetReachable {cap : TauCeti.Assignment Q K} {S T : Finset V}
    (hST : Disjoint S T) {f : TauCeti.SetFlow cap S T} (hf : f.IsMaximum) :
    IsGreatest
      {A : Finset V |
        TauCeti.TerminalCut.IsMinimum (fun X : Finset V ↦ TauCeti.arrowSum cap X Xᶜ) S T A}
      (targetReachable f)ᶜ ∧
      f.val = TauCeti.arrowSum cap (targetReachable f)ᶜ (targetReachable f) := by
  have hmin : TauCeti.TerminalCut.IsMinimum (fun X : Finset V ↦ TauCeti.arrowSum cap X Xᶜ)
      S T (targetReachable f)ᶜ := by
    rw [isMinimum_cut_iff_residualClosed hST hf]
    refine ⟨TauCeti.TerminalCut.isAdmissible_iff.mpr ⟨?_, ?_⟩, fun u hu v huv ↦ ?_⟩
    · intro s hs
      rw [Finset.mem_compl]
      exact Finset.disjoint_left.mp (disjoint_sourceReachable_targetReachable_of_isMaximum hST hf)
        (subset_sourceReachable f hs)
    · rw [Finset.disjoint_left]
      intro v hv hvT
      exact (Finset.mem_compl.mp hv) (subset_targetReachable f hvT)
    · rw [Finset.mem_compl] at hu ⊢
      intro hv
      exact hu (mem_targetReachable_of_positiveReachable f hv huv)
  refine ⟨⟨hmin, fun A hA v hv ↦ ?_⟩, ?_⟩
  · rw [Finset.mem_compl]
    intro hvT
    obtain ⟨hAdm, hclosed⟩ := (isMinimum_cut_iff_residualClosed hST hf).mp hA
    obtain ⟨t, ht, hvt⟩ := (mem_targetReachable_iff f).mp hvT
    exact Finset.disjoint_left.mp hAdm.disjoint (hclosed v hv t hvt) ht
  · have hval := ((isMinimum_cut_iff_val_eq hST hf).mp hmin).2
    simpa [compl_compl] using hval

end OrderedFlow

end NetworkFlows

/-! ### Counterexample (`main.tex:193`) and Non-Empty Unreached Witness (`main.tex:195`) -/

section PrelimsWitnesses

private inductive TwoNodeArc : Fin 2 → Fin 2 → Type where
  | e01 : TwoNodeArc 0 1
  deriving DecidableEq

private instance instFintypeTwoNodeArc (x y : Fin 2) : Fintype (TwoNodeArc x y) :=
  match x, y with
  | 0, 1 => ⟨{.e01}, fun a ↦ by cases a; simp⟩
  | 0, 0 | 1, 0 | 1, 1 => ⟨∅, fun a ↦ by cases a⟩

private def twoNodeCap : TauCeti.Assignment TwoNodeArc ℤ
  | _, _, .e01 => 1

private def twoNodeFlow :
    TauCeti.SetFlow twoNodeCap ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2)) where
  toFun := twoNodeCap
  mem_Icc := ⟨fun _ _ a ↦ by cases a; decide, le_rfl⟩
  conserve v h0 h1 := by fin_cases v <;> simp_all
  excessAt_nonpos a ha := by
    fin_cases a
    · rw [TauCeti.excessAt_def]; decide
    · exact absurd ha (by decide)
  excessAt_nonneg b hb := by
    fin_cases b
    · exact absurd hb (by decide)
    · rw [TauCeti.excessAt_def]; decide

/-- **Counterexample to the reversed edge direction in `main.tex:193`**: on the 2-node network
`0 → 1` of capacity `1` with `S = {0}` and `T = {1}`, there exist nonnegative capacities and a
maximum flow `f` of value `1` with `T_r = {1}` such that the edges from `V \ T_r` to `T_r` have
capacity `1 = f.val`, whereas the edges from `T_r` to `V \ T_r` have capacity `0 ≠ f.val`. -/
theorem targetSideCut_reversed_counterexample :
    ∃ (Q : Fin 2 → Fin 2 → Type) (_ : ∀ u v, Fintype (Q u v))
      (cap : TauCeti.Assignment Q ℤ)
      (f : TauCeti.SetFlow cap ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2))),
      0 ≤ cap ∧ f.IsMaximum ∧ f.val = 1 ∧
        targetReachable f = ({1} : Finset (Fin 2)) ∧
        TauCeti.arrowSum cap (targetReachable f)ᶜ (targetReachable f) = 1 ∧
        TauCeti.arrowSum cap (targetReachable f) (targetReachable f)ᶜ = 0 := by
  refine ⟨TwoNodeArc, inferInstance, twoNodeCap, twoNodeFlow, twoNodeFlow.mem_Icc.1, ?_⟩
  have hval : twoNodeFlow.val = 1 := by
    rw [TauCeti.SetFlow.val_def, Finset.sum_singleton, TauCeti.excessAt_def]
    decide
  have hcut : TauCeti.arrowSum twoNodeCap ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2))ᶜ = 1 := by
    rw [TauCeti.arrowSum_eq_sum_ite]; decide
  have hmax : twoNodeFlow.IsMaximum :=
    twoNodeFlow.isMaximum_of_val_eq_arrowSum
      (TauCeti.TerminalCut.isAdmissible_iff.mpr (by decide)) (hval.trans hcut.symm)
  have hTr : targetReachable twoNodeFlow = ({1} : Finset (Fin 2)) := by
    ext v
    fin_cases v
    · simp only [mem_targetReachable_iff, Finset.mem_singleton, exists_eq_left,
        Fin.zero_eta, Fin.isValue, Fin.reduceEq, iff_false]
      exact hmax.not_positiveReachable (by decide) (Finset.mem_singleton_self 0)
        (Finset.mem_singleton_self 1)
    · exact ⟨fun _ ↦ Finset.mem_singleton_self 1,
        fun _ ↦ subset_targetReachable twoNodeFlow (Finset.mem_singleton_self 1)⟩
  refine ⟨hmax, hval, hTr, ?_, ?_⟩
  · rw [hTr, TauCeti.arrowSum_eq_sum_ite]; decide
  · rw [hTr, TauCeti.arrowSum_eq_sum_ite]; decide

private inductive ThreeNodeArc : Fin 3 → Fin 3 → Type where
  | e01 : ThreeNodeArc 0 1
  | e12 : ThreeNodeArc 1 2
  deriving DecidableEq

private instance instFintypeThreeNodeArc (x y : Fin 3) : Fintype (ThreeNodeArc x y) :=
  match x, y with
  | 0, 1 => ⟨{.e01}, fun a ↦ by cases a; simp⟩
  | 1, 2 => ⟨{.e12}, fun a ↦ by cases a; simp⟩
  | 0, 0 | 0, 2 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 => ⟨∅, fun a ↦ by cases a⟩

private def threeNodeCap : TauCeti.Assignment ThreeNodeArc ℤ
  | _, _, .e01 => 1
  | _, _, .e12 => 1

private def threeNodeFlow :
    TauCeti.SetFlow threeNodeCap ({0} : Finset (Fin 3)) ({2} : Finset (Fin 3)) where
  toFun := threeNodeCap
  mem_Icc := ⟨fun _ _ a ↦ by cases a <;> decide, le_rfl⟩
  conserve v h0 h2 := by
    fin_cases v
    · exact absurd (by decide : (0 : Fin 3) ∈ ({0} : Finset (Fin 3))) h0
    · rw [TauCeti.excessAt_def]; decide
    · exact absurd (by decide : (2 : Fin 3) ∈ ({2} : Finset (Fin 3))) h2
  excessAt_nonpos a ha := by
    fin_cases a
    · rw [TauCeti.excessAt_def]; decide
    · exact absurd ha (by decide)
    · exact absurd ha (by decide)
  excessAt_nonneg b hb := by
    fin_cases b
    · exact absurd hb (by decide)
    · exact absurd hb (by decide)
    · rw [TauCeti.excessAt_def]; decide

/-- **Witness for `main.tex:195`**: in a 3-node path `0 → 1 → 2` of capacity `1` saturated by a
maximum flow, vertex `1` belongs to neither `S_r` nor `T_r`, so `V \ (S_r ∪ T_r)` is nonempty. -/
theorem exists_unreached_vertex_in_maxFlow :
    ∃ (Q : Fin 3 → Fin 3 → Type) (_ : ∀ u v, Fintype (Q u v))
      (cap : TauCeti.Assignment Q ℤ)
      (f : TauCeti.SetFlow cap ({0} : Finset (Fin 3)) ({2} : Finset (Fin 3))),
      0 ≤ cap ∧ f.IsMaximum ∧ (1 : Fin 3) ∉ sourceReachable f ∧
        (1 : Fin 3) ∉ targetReachable f := by
  refine ⟨ThreeNodeArc, inferInstance, threeNodeCap, threeNodeFlow, threeNodeFlow.mem_Icc.1, ?_⟩
  have hval : threeNodeFlow.val = 1 := by
    rw [TauCeti.SetFlow.val_def, Finset.sum_singleton, TauCeti.excessAt_def]
    decide
  have hcut0 :
      TauCeti.arrowSum threeNodeCap ({0} : Finset (Fin 3)) ({0} : Finset (Fin 3))ᶜ = 1 := by
    rw [TauCeti.arrowSum_eq_sum_ite]; decide
  have hcut01 :
      TauCeti.arrowSum threeNodeCap ({0, 1} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3))ᶜ = 1 := by
    rw [TauCeti.arrowSum_eq_sum_ite]; decide
  have hmax : threeNodeFlow.IsMaximum :=
    threeNodeFlow.isMaximum_of_val_eq_arrowSum
      (TauCeti.TerminalCut.isAdmissible_iff.mpr (by decide)) (hval.trans hcut0.symm)
  have hdisj : Disjoint ({0} : Finset (Fin 3)) ({2} : Finset (Fin 3)) := by decide
  have hmin0 : TauCeti.TerminalCut.IsMinimum
      (fun X : Finset (Fin 3) ↦ TauCeti.arrowSum threeNodeCap X Xᶜ) {0} {2} {0} :=
    (isMinimum_cut_iff_val_eq hdisj hmax).mpr
      ⟨TauCeti.TerminalCut.isAdmissible_iff.mpr (by decide), hval.trans hcut0.symm⟩
  have hmin01 : TauCeti.TerminalCut.IsMinimum
      (fun X : Finset (Fin 3) ↦ TauCeti.arrowSum threeNodeCap X Xᶜ) {0} {2} {0, 1} :=
    (isMinimum_cut_iff_val_eq hdisj hmax).mpr
      ⟨TauCeti.TerminalCut.isAdmissible_iff.mpr (by decide), hval.trans hcut01.symm⟩
  refine ⟨hmax, ?_, ?_⟩
  · intro h1S
    have hsub := (isLeast_sourceReachable hdisj hmax).1.2 hmin0 h1S
    simp at hsub
  · intro h1T
    have hsub := (isGreatest_compl_targetReachable hdisj hmax).1.2 hmin01
      (show (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) by decide)
    exact (Finset.mem_compl.mp hsub) h1T

end PrelimsWitnesses

end Papers.arxiv_2003_12110
