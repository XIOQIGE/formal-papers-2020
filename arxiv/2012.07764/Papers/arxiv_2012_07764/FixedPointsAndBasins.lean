module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Guigues, "Concerning Iterative
   Graph Normalization and Maximum Weight Independent Sets", arXiv:2012.07764 (v1),
   https://arxiv.org/abs/2012.07764. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2012_07764.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Iterative Graph Normalization: Fixed Points, Clusters, and Basins of Attraction

Binary fixed points (§5.3.1), fixed clusters and their LP characterization (§5.3.1), 1D and
coupled fixed-point dynamics, repaired basin convergence, and the 21-vertex monotonicity
counterexample (§5.3.3) for `arXiv:2012.07764v1`, proved under standard Lean axioms.

## Main declarations
* `isFixedPt_actGraphNorm_of_isBinaryVec_iff`: binary fixed points coincide with maximal
  independent sets (`\ref{refthbinaryfparemis}`).
* `IsCluster`, `IsFixedCluster`, `isFixedCluster_iff_sum_eq_one`,
  `isFixedPt_graphNorm_iff_clusters`: cluster characterization of fixed points.
* `complete_cluster_isFixedCluster`, `P3_fixed_cluster_segment`, `isFixedCluster_of_isRegular`,
  `cycleGraph6_isFixedCluster`, `isRegularOfDegree_of_isFixedCluster_const`: fixed cluster
  examples and regularity classification (`\ref{ref_propfixedregular}`).
* `card_eq_two_of_isFixedCluster_of_degree_one`, `card_le_two_of_isFixedCluster_of_isTree`,
  `not_isFixedCluster_of_dangling_triangle`, `IsClusterLPFeasible`: structural obstructions and
  LP characterization.
* `step1D`, `compWeight`, `localTarget`, `graphNorm_eq_convex_comb_localTarget`,
  `basin_convergence_repaired`, `P3_taco_basin_monotone`, `basin_monotone_counterexample`:
  1D dynamics, coupled interpolation, repaired basin theorem, and 21-vertex counterexample.

## Source correspondence
* §5.3.1 `\ref{refthbinaryfparemis}` (L740--744, L1974--1987); L747--842;
  `\ref{ref_propfixedregular}` (L802--804, L1990--2005).
* §5.3.3 `\ref{sec_basins}` (L1043--1137); `\ref{ref_thmisbasin}` (L1120--1131, L2099--2112).

## Formalization Notes
* §5.3.3 Thm `\ref{ref_thmisbasin}` (L1120--1131): componentwise monotonicity on `S` fails in
  general under `x_i > 1/2` (`i ∈ S`) and `x_j < 1/(2 d_S)` (`j ∉ S`) alone (`21`-vertex
  counterexample `basin_monotone_counterexample`, where `x 0 = 10/11` drops to `103/114`);
  `basin_convergence_repaired` proves convergence to `indVec S` in the basin and monotonicity
  on `S` when `∀ i ∈ S, x i + compWeight G x i ≤ 1`.
-/

namespace Papers.arxiv_2012_07764

public section

open SimpleGraph Matrix

section BinaryFixedPoints

variable {V : Type*}

/-- Binary fixed points of activated graph normalization are precisely maximal independent sets. -/
theorem isFixedPt_actGraphNorm_of_isBinaryVec_iff [Fintype V] {G : SimpleGraph V}
    {h : ℝ → ℝ} {x : V → ℝ} (hx : IsBinaryVec x) (hxnorm : IsNormalizable G x)
    (hh : IsActivationFun h) :
    actGraphNorm G h x = x ↔ Maximal G.IsIndepSet (supp x) := by
  classical
  have hxbin := (isBinaryVec_iff x).mp hx
  have hnn : ∀ i, 0 ≤ x i := ((isNormalizable_def G x).mp hxnorm).1
  constructor
  · intro hfix
    have hind : G.IsIndepSet (supp x) := by
      intro i hi j hj hij_ne hij
      have hxi : x i = 1 := (hxbin i).resolve_left ((mem_supp_iff x i).mp hi).ne'
      have hxj : x j = 1 := (hxbin j).resolve_left ((mem_supp_iff x j).mp hj).ne'
      have hsum_ge : 1 ≤ ∑ k ∈ G.neighborFinset i, x k := by
        have hle := Finset.single_le_sum (fun k _ ↦ hnn k)
          ((G.mem_neighborFinset i j).mpr hij)
        linarith
      have hgn_le : graphNorm G x i ≤ 1 / 2 := by
        rw [graphNorm_apply, hxi]
        exact (div_le_iff₀ (by linarith : 0 < 1 + ∑ k ∈ G.neighborFinset i, x k)).mpr
          (by linarith)
      have hlt : actGraphNorm G h x i < 1 := by
        rw [actGraphNorm_apply]
        calc
          h (graphNorm G x i) ≤ h (1 / 2) :=
            hh.monoOn (hxnorm.graphNorm_mem_Icc i) ⟨by norm_num, by norm_num⟩ hgn_le
          _ < 1 := hh.map_half_lt_one
      have heq := congr_fun hfix i
      linarith
    have hxind : IsNormalizable G (indVec (supp x)) := by
      rwa [indVec_supp_eq_of_isBinaryVec hx]
    exact (isNormalizable_indVec_iff_maximal_isIndepSet hind).mp hxind
  · intro hmax
    ext i
    rcases hxbin i with hi0 | hi1
    · rw [hi0, actGraphNorm_apply, (hxnorm.graphNorm_eq_zero_iff i).mpr hi0, hh.map_zero]
    · have hiS : i ∈ supp x := (mem_supp_iff x i).mpr (by linarith)
      have hsum0 : ∑ j ∈ G.neighborFinset i, x j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hij := (G.mem_neighborFinset i j).mp hj
        have hjS : j ∉ supp x := fun hjmem ↦
          hmax.1 hiS hjmem (G.ne_of_adj hij) hij
        exact le_antisymm (not_lt.mp ((mem_supp_iff x j).not.mp hjS)) (hnn j)
      rw [actGraphNorm_apply, graphNorm_apply, hi1, hsum0, add_zero, div_one, hh.map_one]

end BinaryFixedPoints

section ClustersAndFixedClusters

variable {V : Type*}

/-- A weighted graph `(G, x)` is a cluster when `G` is connected and `x > 0` everywhere. -/
def IsCluster (G : SimpleGraph V) (x : V → ℝ) : Prop :=
  G.Connected ∧ ∀ i, 0 < x i

/-- Definitional equality for `IsCluster`. -/
theorem isCluster_def (G : SimpleGraph V) (x : V → ℝ) :
    IsCluster G x = (G.Connected ∧ ∀ i, 0 < x i) := by
  unfold IsCluster; rfl

/-- Equivalence form of `IsCluster`. -/
theorem isCluster_iff (G : SimpleGraph V) (x : V → ℝ) :
    IsCluster G x ↔ G.Connected ∧ ∀ i, 0 < x i := Iff.rfl

/-- A cluster's underlying graph is connected. -/
theorem IsCluster.connected {G : SimpleGraph V} {x : V → ℝ} (hC : IsCluster G x) :
    G.Connected :=
  hC.1

/-- Every vertex weight in a cluster is strictly positive. -/
theorem IsCluster.pos {G : SimpleGraph V} {x : V → ℝ} (hC : IsCluster G x) (i : V) :
    0 < x i :=
  hC.2 i

/-- Every cluster is normalizable. -/
theorem IsCluster.isNormalizable {G : SimpleGraph V} {x : V → ℝ} (hC : IsCluster G x) :
    IsNormalizable G x :=
  IsNormalizable.of_pos hC.2

/-- A weighted graph `(G, x)` is a fixed cluster when it is a cluster fixed by `graphNorm G`. -/
def IsFixedCluster [Fintype V] (G : SimpleGraph V) (x : V → ℝ) : Prop :=
  G.Connected ∧ (∀ i, 0 < x i) ∧ graphNorm G x = x

/-- Definitional equality for `IsFixedCluster`. -/
theorem isFixedCluster_def [Fintype V] (G : SimpleGraph V) (x : V → ℝ) :
    IsFixedCluster G x = (G.Connected ∧ (∀ i, 0 < x i) ∧ graphNorm G x = x) := by
  unfold IsFixedCluster; rfl

/-- Equivalence form of `IsFixedCluster`. -/
theorem isFixedCluster_iff [Fintype V] (G : SimpleGraph V) (x : V → ℝ) :
    IsFixedCluster G x ↔ G.Connected ∧ (∀ i, 0 < x i) ∧ graphNorm G x = x := Iff.rfl

/-- Characterization of `IsFixedCluster` via `IsCluster` and fixed-point equality. -/
theorem isFixedCluster_iff_isCluster [Fintype V] (G : SimpleGraph V) (x : V → ℝ) :
    IsFixedCluster G x ↔ IsCluster G x ∧ graphNorm G x = x := by
  rw [isFixedCluster_iff, isCluster_iff, and_assoc]

/-- Every fixed cluster is a cluster. -/
theorem IsFixedCluster.isCluster [Fintype V] {G : SimpleGraph V} {x : V → ℝ}
    (hfc : IsFixedCluster G x) : IsCluster G x :=
  ⟨hfc.1, hfc.2.1⟩

/-- A fixed cluster's underlying graph is connected. -/
theorem IsFixedCluster.connected [Fintype V] {G : SimpleGraph V} {x : V → ℝ}
    (hfc : IsFixedCluster G x) : G.Connected :=
  hfc.1

/-- Every vertex weight in a fixed cluster is strictly positive. -/
theorem IsFixedCluster.pos [Fintype V] {G : SimpleGraph V} {x : V → ℝ}
    (hfc : IsFixedCluster G x) (i : V) : 0 < x i :=
  hfc.2.1 i

/-- A fixed cluster is a fixed point of `graphNorm G`. -/
theorem IsFixedCluster.graphNorm_eq [Fintype V] {G : SimpleGraph V} {x : V → ℝ}
    (hfc : IsFixedCluster G x) : graphNorm G x = x :=
  hfc.2.2

/-- Every fixed cluster is normalizable. -/
theorem IsFixedCluster.isNormalizable [Fintype V] {G : SimpleGraph V} {x : V → ℝ}
    (hfc : IsFixedCluster G x) : IsNormalizable G x :=
  IsNormalizable.of_pos hfc.2.1

/-- Neighborhood-sum characterization of fixed clusters (`(A + I) x = 1` with `x > 0`). -/
theorem isFixedCluster_iff_sum_eq_one [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V → ℝ} :
    IsFixedCluster G x ↔
      G.Connected ∧ (∀ i, 0 < x i) ∧
        ∀ i, x i + ∑ j ∈ G.neighborFinset i, x j = 1 := by
  rw [isFixedCluster_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hpos, hfix⟩
    refine ⟨hpos, fun i ↦ ?_⟩
    have hnorm := (IsNormalizable.of_pos hpos).isFixedPt_graphNorm_iff.mp hfix i
    exact hnorm.resolve_left (hpos i).ne'
  · rintro ⟨hpos, hsum⟩
    exact ⟨hpos, (IsNormalizable.of_pos hpos).isFixedPt_graphNorm_iff.mpr fun i ↦
      Or.inr (hsum i)⟩

/-- Conditional neighborhood-sum characterization for a cluster. -/
theorem IsCluster.fixed_iff_sum_eq_one [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V → ℝ} (hC : IsCluster G x) :
    IsFixedCluster G x ↔ ∀ i, x i + ∑ j ∈ G.neighborFinset i, x j = 1 := by
  rw [isFixedCluster_iff_sum_eq_one]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hC.1, hC.2, h⟩⟩

/-- Matrix form `(A + I) x = 1` of fixed cluster characterization (`eqn_fixed_cluster`, L776). -/
theorem isFixedCluster_iff_shiftedAdjMatrix_mulVec [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ} :
    IsFixedCluster G x ↔
      G.Connected ∧ (∀ i, 0 < x i) ∧ shiftedAdjMatrix G *ᵥ x = 1 := by
  rw [isFixedCluster_iff_sum_eq_one]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [funext_iff, shiftedAdjMatrix_mulVec_apply, Pi.one_apply]

/-- Conditional matrix form of fixed cluster characterization for a cluster. -/
theorem IsCluster.fixed_iff_shiftedAdjMatrix_mulVec [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ} (hC : IsCluster G x) :
    IsFixedCluster G x ↔ shiftedAdjMatrix G *ᵥ x = 1 := by
  rw [isFixedCluster_iff_shiftedAdjMatrix_mulVec]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hC.1, hC.2, h⟩⟩

/-- A normalizable vector `x` is a fixed point of `graphNorm G` iff every connected component of
`G.induce (supp x)` forms a fixed cluster. -/
theorem isFixedPt_graphNorm_iff_clusters [Fintype V] {G : SimpleGraph V} {x : V → ℝ}
    (hx : IsNormalizable G x) :
    graphNorm G x = x ↔
      ∀ (c : (G.induce (supp x)).ConnectedComponent) [Fintype c],
        IsFixedCluster c.toSimpleGraph (fun j : c ↦ x j.val.val) := by
  classical
  let _ : Fintype (supp x) := Fintype.ofFinite (supp x)
  have hnn : ∀ i, 0 ≤ x i := ((isNormalizable_def G x).mp hx).1
  constructor
  · intro hfix c _
    refine ⟨c.connected_toSimpleGraph, fun j ↦ (mem_supp_iff x j.val.val).mp j.val.property, ?_⟩
    ext j
    rw [graphNorm_connectedComponent c (fun k : supp x ↦ x k.val) j,
      graphNorm_induce_supp G hnn j.val]
    exact congr_fun hfix j.val.val
  · intro hclust
    ext i
    by_cases hi : i ∈ supp x
    · let i' : supp x := ⟨i, hi⟩
      let c := (G.induce (supp x)).connectedComponentMk i'
      let _ : Fintype c := Fintype.ofFinite c
      let j : c := ⟨i', SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩
      have hfc := (hclust c).graphNorm_eq
      have hj := congr_fun hfc j
      rw [graphNorm_connectedComponent c (fun k : supp x ↦ x k.val) j,
        graphNorm_induce_supp G hnn i'] at hj
      exact hj
    · have hi0 : x i = 0 :=
        le_antisymm (not_lt.mp ((mem_supp_iff x i).not.mp hi)) (hnn i)
      rw [hi0, (hx.graphNorm_eq_zero_iff i).mpr hi0]

/-- Any strictly positive weight vector on the complete graph summing to `1` is a fixed
cluster (`IterativeGraphNormalization.tex` §5.3.1, L766). -/
theorem complete_cluster_isFixedCluster [Fintype V] [Nonempty V] {x : V → ℝ}
    (hpos : ∀ i, 0 < x i) (hsum : ∑ i, x i = 1) :
    IsFixedCluster (⊤ : SimpleGraph V) x := by
  classical
  rw [isFixedCluster_iff_sum_eq_one]
  refine ⟨⟨SimpleGraph.preconnected_top⟩, hpos, fun i ↦ ?_⟩
  rw [SimpleGraph.neighborFinset_top, show ({i}ᶜ : Finset V) = Finset.univ.erase i from
    by ext j; simp [Finset.mem_erase, ne_comm]]
  rw [Finset.add_sum_erase Finset.univ x (Finset.mem_univ i), hsum]

/-- Every singleton graph with unit weight `1` is a fixed cluster (L767--769). -/
theorem singleton_isFixedCluster [Fintype V] [Unique V] (G : SimpleGraph V) :
    IsFixedCluster G 1 := by
  have hG : G = ⊤ := Subsingleton.elim G ⊤
  subst hG
  exact complete_cluster_isFixedCluster (fun _ ↦ zero_lt_one) (by simp)

/-- On `P_3`, the open segments `(a, 1-a, 0)` and `(0, a, 1-a)` (`a ∈ (0, 1)`) are fixed
points whose unique cluster is the complete graph `K_2` (§5.3.1, L747--762). -/
theorem P3_fixed_cluster_segment {a : ℝ} (ha : a ∈ Set.Ioo 0 1) :
    let P3 := SimpleGraph.pathGraph 3
    let x₁ : Fin 3 → ℝ := ![a, 1 - a, 0]
    let x₂ : Fin 3 → ℝ := ![0, a, 1 - a]
    IsNormalizable P3 x₁ ∧ graphNorm P3 x₁ = x₁ ∧ supp x₁ = {0, 1} ∧
      (∀ [Fintype (supp x₁)],
        P3.induce (supp x₁) = ⊤ ∧
          IsFixedCluster (P3.induce (supp x₁)) (fun j : supp x₁ ↦ x₁ j.val)) ∧
    IsNormalizable P3 x₂ ∧ graphNorm P3 x₂ = x₂ ∧ supp x₂ = {1, 2} ∧
      (∀ [Fintype (supp x₂)],
        P3.induce (supp x₂) = ⊤ ∧
          IsFixedCluster (P3.induce (supp x₂)) (fun j : supp x₂ ↦ x₂ j.val)) := by
  classical
  intro P3 x₁ x₂
  have ha0 : 0 < a := ha.1
  have ha1 : 0 < 1 - a := sub_pos.mpr ha.2
  have hx₁_nn : ∀ i, 0 ≤ x₁ i := fun i ↦ by fin_cases i <;> simp [x₁] <;> linarith
  have hx₂_nn : ∀ i, 0 ≤ x₂ i := fun i ↦ by fin_cases i <;> simp [x₂] <;> linarith
  have hn₁ : P3.neighborFinset 0 = {1} := by
    ext j; fin_cases j <;> simp [P3, SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
  have hn₁1 : P3.neighborFinset 1 = {0, 2} := by
    ext j; fin_cases j <;> simp [P3, SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
  have hn₁2 : P3.neighborFinset 2 = {1} := by
    ext j; fin_cases j <;> simp [P3, SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
  have hx₁_norm : IsNormalizable P3 x₁ := by
    rw [isNormalizable_iff]
    refine ⟨hx₁_nn, fun i ↦ ?_⟩
    fin_cases i <;> dsimp
    · rw [hn₁]; simp [x₁]
    · rw [hn₁1, Finset.sum_pair (by decide)]; simp [x₁]
    · rw [hn₁2]; simp [x₁]; linarith
  have hx₂_norm : IsNormalizable P3 x₂ := by
    rw [isNormalizable_iff]
    refine ⟨hx₂_nn, fun i ↦ ?_⟩
    fin_cases i <;> dsimp
    · rw [hn₁]; simp [x₂]; linarith
    · rw [hn₁1, Finset.sum_pair (by decide)]; simp [x₂]
    · rw [hn₁2]; simp [x₂]
  have hfix₁ : graphNorm P3 x₁ = x₁ := by
    rw [hx₁_norm.isFixedPt_graphNorm_iff]
    intro i; fin_cases i <;> dsimp
    · right; rw [hn₁]; simp [x₁]
    · right; rw [hn₁1, Finset.sum_pair (by decide)]; simp [x₁]
    · left; simp [x₁]
  have hfix₂ : graphNorm P3 x₂ = x₂ := by
    rw [hx₂_norm.isFixedPt_graphNorm_iff]
    intro i; fin_cases i <;> dsimp
    · left; simp [x₂]
    · right; rw [hn₁1, Finset.sum_pair (by decide)]; simp [x₂]
    · right; rw [hn₁2]; simp [x₂]
  have hsupp₁ : supp x₁ = {0, 1} := by
    ext i; fin_cases i <;> simp [x₁, ha0, ha1]
  have hsupp₂ : supp x₂ = {1, 2} := by
    ext i; fin_cases i <;> simp [x₂, ha0, ha1]
  refine ⟨hx₁_norm, hfix₁, hsupp₁, ?_, hx₂_norm, hfix₂, hsupp₂, ?_⟩
  · intro _
    have hind₁ : P3.induce (supp x₁) = ⊤ := by
      ext u v
      have hu : u.val = 0 ∨ u.val = 1 := by simpa [hsupp₁] using u.property
      have hv : v.val = 0 ∨ v.val = 1 := by simpa [hsupp₁] using v.property
      simp only [SimpleGraph.induce_adj, SimpleGraph.top_adj, Subtype.ext_iff, ne_eq]
      rcases hu with hu0 | hu1 <;> rcases hv with hv0 | hv1 <;>
        simp_all [P3, SimpleGraph.pathGraph_adj]
    refine ⟨hind₁, ?_⟩
    have : Nonempty (supp x₁) := ⟨⟨0, hsupp₁ ▸ by simp⟩⟩
    refine ⟨hind₁ ▸ ⟨SimpleGraph.preconnected_top⟩,
      fun j ↦ (mem_supp_iff x₁ j.val).mp j.property, ?_⟩
    ext j
    rw [graphNorm_induce_supp P3 hx₁_nn j, congr_fun hfix₁ j.val]
  · intro _
    have hind₂ : P3.induce (supp x₂) = ⊤ := by
      ext u v
      have hu : u.val = 1 ∨ u.val = 2 := by simpa [hsupp₂] using u.property
      have hv : v.val = 1 ∨ v.val = 2 := by simpa [hsupp₂] using v.property
      simp only [SimpleGraph.induce_adj, SimpleGraph.top_adj, Subtype.ext_iff, ne_eq]
      rcases hu with hu1 | hu2 <;> rcases hv with hv1 | hv2 <;>
        simp_all [P3, SimpleGraph.pathGraph_adj]
    refine ⟨hind₂, ?_⟩
    have : Nonempty (supp x₂) := ⟨⟨1, hsupp₂ ▸ by simp⟩⟩
    refine ⟨hind₂ ▸ ⟨SimpleGraph.preconnected_top⟩,
      fun j ↦ (mem_supp_iff x₂ j.val).mp j.property, ?_⟩
    ext j
    rw [graphNorm_induce_supp P3 hx₂_nn j, congr_fun hfix₂ j.val]

/-- Every connected `d`-regular graph weighted constantly by `1 / (d + 1)` is a fixed cluster
(`IterativeGraphNormalization.tex` §5.3.1, L792--794). -/
theorem isFixedCluster_of_isRegular [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {d : ℕ} (hreg : G.IsRegularOfDegree d) {x : V → ℝ}
    (hx : ∀ i, x i = 1 / ((d : ℝ) + 1)) :
    IsFixedCluster G x := by
  rw [isFixedCluster_iff_sum_eq_one]
  refine ⟨hconn, fun i ↦ by rw [hx i]; positivity, fun i ↦ ?_⟩
  simp only [hx, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq i,
    nsmul_eq_mul]
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hd]
  ring

/-- The `6`-cycle `C_6` is `2`-regular, and every positive vector `![a, a, b, a, a, b]` with
`2 * a + b = 1` forms a fixed cluster (non-constant whenever `a ≠ b`; L796--799). -/
theorem cycleGraph6_isFixedCluster {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hsum : 2 * a + b = 1) :
    (SimpleGraph.cycleGraph 6).IsRegularOfDegree 2 ∧
      IsFixedCluster (SimpleGraph.cycleGraph 6) ![a, a, b, a, a, b] := by
  refine ⟨fun v ↦ SimpleGraph.cycleGraph_degree_three_le (n := 3) (v := v), ?_⟩
  rw [isFixedCluster_iff_sum_eq_one]
  refine ⟨SimpleGraph.connected_cycleGraph_add_one (n := 5),
    fun i ↦ by fin_cases i <;> assumption, fun i ↦ ?_⟩
  rw [SimpleGraph.cycleGraph_neighborFinset (n := 4)]
  have hne : i - 1 ≠ i + 1 := by fin_cases i <;> decide
  rw [Finset.sum_pair hne]
  fin_cases i <;> simp <;> linarith

/-- Explicit non-constant fixed cluster on `C_6`: `![1/4, 1/4, 1/2, 1/4, 1/4, 1/2]`. -/
theorem cycleGraph6_exists_nonconst_isFixedCluster :
    ∃ x : Fin 6 → ℝ, IsFixedCluster (SimpleGraph.cycleGraph 6) x ∧ ¬ ∃ c : ℝ, ∀ i, x i = c := by
  refine ⟨![1 / 4, 1 / 4, 1 / 2, 1 / 4, 1 / 4, 1 / 2],
    (cycleGraph6_isFixedCluster (by norm_num) (by norm_num) (by norm_num)).2, ?_⟩
  rintro ⟨c, hc⟩
  have h0 := hc 0
  have h2 := hc 2
  simp at h0 h2
  linarith

/-- Any fixed cluster with all-identical weights is regular. -/
theorem isRegularOfDegree_of_isFixedCluster_const [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x : V → ℝ} (hfc : IsFixedCluster G x)
    (hconst : ∃ a : ℝ, ∀ i, x i = a) :
    ∃ d : ℕ, G.IsRegularOfDegree d := by
  obtain ⟨a, ha⟩ := hconst
  obtain ⟨v₀⟩ := hfc.connected.nonempty
  have ha_pos : 0 < a := by simpa [ha v₀] using hfc.pos v₀
  have hsum := (isFixedCluster_iff_sum_eq_one.mp hfc).2.2
  have heq_one : ∀ u : V, a + (G.degree u : ℝ) * a = 1 := fun u ↦ by
    simpa [ha, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul] using
      hsum u
  refine ⟨G.degree v₀, fun v ↦ ?_⟩
  have hdiff : ((G.degree v : ℝ) - (G.degree v₀ : ℝ)) * a = 0 := by
    linarith [heq_one v, heq_one v₀]
  have hcast : (G.degree v : ℝ) = (G.degree v₀ : ℝ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right ha_pos.ne')
  exact Nat.cast_injective hcast

/-- A fixed cluster containing a vertex of degree `1` must be `K_2`
(`IterativeGraphNormalization.tex` §5.3.1, L808--817). -/
theorem card_eq_two_of_isFixedCluster_of_degree_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x : V → ℝ} (hfc : IsFixedCluster G x)
    (hdeg : ∃ i, G.degree i = 1) :
    Fintype.card V = 2 ∧ G = ⊤ := by
  classical
  obtain ⟨u, hu⟩ := hdeg
  obtain ⟨v, huv, hv_uniq⟩ := G.degree_eq_one_iff_existsUnique_adj.mp hu
  have hsum := (isFixedCluster_iff_sum_eq_one.mp hfc).2.2
  have hnu : G.neighborFinset u = {v} := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    exact ⟨hv_uniq w, by rintro rfl; exact huv⟩
  have huv_sum : x u + x v = 1 := by
    simpa [hnu] using hsum u
  have hu_mem_nv : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv.symm
  have hnv_sum : x v + (x u + ∑ j ∈ (G.neighborFinset v).erase u, x j) = 1 := by
    have h := hsum v
    rwa [← Finset.add_sum_erase (G.neighborFinset v) x hu_mem_nv] at h
  have hrem0 : ∑ j ∈ (G.neighborFinset v).erase u, x j = 0 := by linarith
  have hvw_only : ∀ w : V, G.Adj v w → w = u := by
    intro w hvw
    by_contra hwu
    have hw_mem : w ∈ (G.neighborFinset v).erase u :=
      Finset.mem_erase.mpr ⟨hwu, (G.mem_neighborFinset v w).mpr hvw⟩
    have hx_le := Finset.single_le_sum (fun j _ ↦ (hfc.pos j).le) hw_mem
    linarith [hfc.pos w]
  have hwalk : ∀ {a b : V}, (a = u ∨ a = v) → G.Walk a b → b = u ∨ b = v := by
    intro a b ha p
    induction p with
    | nil => exact ha
    | @cons a next b hadj _ ih =>
      refine ih ?_
      rcases ha with rfl | rfl
      · exact Or.inr (hv_uniq next hadj)
      · exact Or.inl (hvw_only next hadj)
  have hall : ∀ w : V, w = u ∨ w = v := fun w ↦
    Nonempty.elim (hfc.connected u w) fun p ↦ hwalk (Or.inl rfl) p
  have huv_ne : u ≠ v := G.ne_of_adj huv
  have huniv : (Finset.univ : Finset V) = {u, v} := by
    ext w
    simp [hall w]
  refine ⟨?_, ?_⟩
  · change (Finset.univ : Finset V).card = 2
    rw [huniv, Finset.card_pair huv_ne]
  · ext a b
    simp only [SimpleGraph.top_adj, ne_eq]
    constructor
    · exact G.ne_of_adj
    · intro hab
      rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl
      · exact False.elim (hab rfl)
      · exact huv
      · exact huv.symm
      · exact False.elim (hab rfl)

/-- No finite tree other than `K_1` and `K_2` can support a fixed cluster (L808--810). -/
theorem card_le_two_of_isFixedCluster_of_isTree [Fintype V] {G : SimpleGraph V}
    {x : V → ℝ} (hT : G.IsTree) (hfc : IsFixedCluster G x) :
    Fintype.card V ≤ 2 := by
  classical
  by_cases hnt : Nontrivial V
  · obtain ⟨v, hv⟩ := hT.exists_vert_degree_one_of_nontrivial
    exact (card_eq_two_of_isFixedCluster_of_degree_one hfc ⟨v, hv⟩).1.le
  · have hsub : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    exact le_trans (Fintype.card_le_one_iff_subsingleton.mpr hsub) (by decide)

/-- A graph containing a dangling triangle attached at `c` cannot form a fixed cluster
(`IterativeGraphNormalization.tex` §5.3.1, L819--820). -/
theorem not_isFixedCluster_of_dangling_triangle [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hdeg_a : G.neighborFinset a = {b, c})
    (hd : ∃ d ∉ ({a, b, c} : Finset V), G.Adj c d) (x : V → ℝ) :
    ¬ IsFixedCluster G x := by
  intro hfc
  obtain ⟨d, hd_not, hcd⟩ := hd
  have hsum := (isFixedCluster_iff_sum_eq_one.mp hfc).2.2
  have hbc_ne : b ≠ c := G.ne_of_adj hbc
  have hsum_a : x a + (x b + x c) = 1 := by
    have h := hsum a
    rwa [hdeg_a, Finset.sum_pair hbc_ne] at h
  have hda : d ≠ a := fun h ↦ hd_not (by simp [h])
  have hdb : d ≠ b := fun h ↦ hd_not (by simp [h])
  have hab_ne : a ≠ b := G.ne_of_adj hab
  have hsub : ({a, b, d} : Finset V) ⊆ G.neighborFinset c := by
    intro j hj
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hj
    rw [SimpleGraph.mem_neighborFinset]
    rcases hj with rfl | rfl | rfl
    · exact hca
    · exact hbc.symm
    · exact hcd
  have hle : ∑ j ∈ ({a, b, d} : Finset V), x j ≤ ∑ j ∈ G.neighborFinset c, x j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ (hfc.pos j).le
  have hsum_T : ∑ j ∈ ({a, b, d} : Finset V), x j = x a + (x b + x d) := by
    rw [Finset.sum_insert (by simp [hab_ne, hda.symm]), Finset.sum_pair hdb.symm]
  have hsum_c : x c + ∑ j ∈ G.neighborFinset c, x j = 1 := hsum c
  linarith [hfc.pos d]

/-- Linear program feasibility for fixed clusters: `(A + I) x + y = 1`, `x ≥ 0`, `y ≥ 0`. -/
def IsClusterLPFeasible [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ y i) ∧ shiftedAdjMatrix G *ᵥ x + y = 1

/-- Definitional equality for `IsClusterLPFeasible`. -/
theorem isClusterLPFeasible_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y : V → ℝ) :
    IsClusterLPFeasible G x y =
      ((∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ y i) ∧ shiftedAdjMatrix G *ᵥ x + y = 1) := by
  unfold IsClusterLPFeasible; rfl

/-- Equivalence form of `IsClusterLPFeasible`. -/
theorem isClusterLPFeasible_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y : V → ℝ) :
    IsClusterLPFeasible G x y ↔
      (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ y i) ∧ shiftedAdjMatrix G *ᵥ x + y = 1 := Iff.rfl

/-- The fixed-cluster LP is always feasible at `(x, y) = (0, 1)` (L835). -/
theorem isClusterLPFeasible_zero_one [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsClusterLPFeasible G 0 1 := by
  refine ⟨fun _ ↦ le_rfl, fun _ ↦ zero_le_one, ?_⟩
  rw [Matrix.mulVec_zero, zero_add]

/-- Every fixed cluster `x` yields an optimal LP solution `(x, 0)` with objective `0`
(L838--839). -/
theorem IsFixedCluster.isClusterLPFeasible_zero [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ} (hfc : IsFixedCluster G x) :
    IsClusterLPFeasible G x 0 ∧ ∑ i, (0 : V → ℝ) i = 0 := by
  refine ⟨⟨fun i ↦ (hfc.pos i).le, fun _ ↦ le_rfl, ?_⟩, Finset.sum_const_zero⟩
  rw [add_zero]
  exact (isFixedCluster_iff_shiftedAdjMatrix_mulVec.mp hfc).2.2

/-- Any LP-feasible pair `(x, y)` with objective `∑ i, y i = 0` satisfies `y = 0`. -/
theorem isClusterLPFeasible_eq_zero_of_sum_eq_zero [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V → ℝ}
    (hlp : IsClusterLPFeasible G x y) (hsum : ∑ i, y i = 0) : y = 0 := by
  ext i
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hlp.2.1 j).mp hsum i (Finset.mem_univ i)

/-- Any LP-feasible pair `(x, y)` on a connected graph with `x > 0` and objective `∑ i, y i = 0`
yields a fixed cluster (L840--842). -/
theorem isFixedCluster_of_isClusterLPFeasible [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V → ℝ}
    (hlp : IsClusterLPFeasible G x y) (hconn : G.Connected) (hxpos : ∀ i, 0 < x i)
    (hsum : ∑ i, y i = 0) :
    IsFixedCluster G x := by
  have hy0 : y = 0 := isClusterLPFeasible_eq_zero_of_sum_eq_zero hlp hsum
  rw [isFixedCluster_iff_shiftedAdjMatrix_mulVec]
  refine ⟨hconn, hxpos, ?_⟩
  have heq := hlp.2.2
  rwa [hy0, add_zero] at heq

/-- If a connected graph admits no fixed cluster, any LP-feasible solution with `x > 0` must have
strictly positive objective `∑ i, y i > 0` (L836--837). -/
theorem sum_pos_of_isClusterLPFeasible_of_not_isFixedCluster [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hnfc : ∀ x : V → ℝ, ¬ IsFixedCluster G x) {x y : V → ℝ}
    (hlp : IsClusterLPFeasible G x y) (hxpos : ∀ i, 0 < x i) :
    0 < ∑ i, y i ∧ ∃ i, 0 < y i := by
  have hnn : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ ↦ hlp.2.1 i
  have hne : ∑ i, y i ≠ 0 := fun h0 ↦
    hnfc x (isFixedCluster_of_isClusterLPFeasible hlp hconn hxpos h0)
  have hpos : 0 < ∑ i, y i := lt_of_le_of_ne hnn hne.symm
  refine ⟨hpos, ?_⟩
  by_contra! hle
  have hsum_le : ∑ i, y i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hle i
  linarith

end ClustersAndFixedClusters

section BasinsOfAttraction

/-- One-dimensional update map `f_r(x) = x / (x + r)` for fixed complementary weight `r`
(`IterativeGraphNormalization.tex` §5.3.3, L1068). -/
noncomputable def step1D (r x : ℝ) : ℝ := x / (x + r)

/-- Definitional equality for `step1D`. -/
theorem step1D_def (r : ℝ) : step1D r = fun x ↦ x / (x + r) := by
  unfold step1D; rfl

/-- Pointwise evaluation of `step1D`. -/
@[simp]
theorem step1D_apply (r x : ℝ) : step1D r x = x / (x + r) := by
  unfold step1D; rfl

private theorem step1D_nonneg {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) : 0 ≤ step1D r x := by
  rw [step1D_apply]
  exact div_nonneg hx (by linarith)

private theorem step1D_iterate_nonneg {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (k : ℕ) :
    0 ≤ (step1D r)^[k] x := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact step1D_nonneg hr ih

private theorem step1D_iterate_pos {r x : ℝ} (hr : 0 < r) (hx : 0 < x) (k : ℕ) :
    0 < (step1D r)^[k] x := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply', step1D_apply]
    exact div_pos ih (by linarith)

private theorem continuousAt_step1D {r L : ℝ} (hLr : L + r ≠ 0) :
    ContinuousAt (step1D r) L := by
  rw [step1D_def]
  exact continuousAt_id.div (continuousAt_id.add continuousAt_const) hLr

private theorem step1D_limit_eq {r x L : ℝ} (hLr : 0 < L + r)
    (htend : Filter.Tendsto (fun k ↦ (step1D r)^[k] x) Filter.atTop (nhds L)) :
    L * (L + r - 1) = 0 := by
  have hshift : Filter.Tendsto (fun k ↦ (step1D r)^[k + 1] x) Filter.atTop (nhds L) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr htend
  have hcomp : Filter.Tendsto (fun k ↦ step1D r ((step1D r)^[k] x)) Filter.atTop
      (nhds (step1D r L)) :=
    (continuousAt_step1D hLr.ne').tendsto.comp htend
  have hcomp' : Filter.Tendsto (fun k ↦ (step1D r)^[k + 1] x) Filter.atTop
      (nhds (step1D r L)) := by
    simpa only [Function.iterate_succ_apply'] using hcomp
  have hfix : L = step1D r L := tendsto_nhds_unique hshift hcomp'
  rw [step1D_apply] at hfix
  have hmul := (eq_div_iff hLr.ne').mp hfix
  linarith

/-- For `r ≥ 1` and `x ≥ 0`, the iterates `(step1D r)^[k] x` are antitone (L1089). -/
theorem step1D_antitone_of_one_le {r x : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x) :
    Antitone (fun k ↦ (step1D r)^[k] x) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hk := step1D_iterate_nonneg hr0 hx k
  rw [Function.iterate_succ_apply', step1D_apply]
  exact (div_le_iff₀ (by linarith)).mpr (by nlinarith)

/-- For `r ≥ 1` and `x ≥ 0`, `(step1D r)^[k] x` converges to `0` (L1089). -/
theorem tendsto_step1D_zero_of_one_le {r x : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x) :
    Filter.Tendsto (fun k ↦ (step1D r)^[k] x) Filter.atTop (nhds 0) := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hanti := step1D_antitone_of_one_le hr hx
  have hbdd : BddBelow (Set.range (fun k ↦ (step1D r)^[k] x)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact step1D_iterate_nonneg hr0 hx k⟩
  set L := ⨅ k, (step1D r)^[k] x
  have htend : Filter.Tendsto (fun k ↦ (step1D r)^[k] x) Filter.atTop (nhds L) :=
    tendsto_atTop_ciInf hanti hbdd
  have hL0 : 0 ≤ L := le_ciInf fun k ↦ step1D_iterate_nonneg hr0 hx k
  have hmul := step1D_limit_eq (by linarith : 0 < L + r) htend
  have hL_eq : L = 0 := by
    rcases mul_eq_zero.mp hmul with h0 | h1
    · exact h0
    · linarith
  rwa [← hL_eq]

private theorem step1D_iterate_le_one_sub {r x : ℝ} (hr : 0 < r) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1 - r) (k : ℕ) : (step1D r)^[k] x ≤ 1 - r := by
  induction k with
  | zero => exact hx1
  | succ k ih =>
    rw [Function.iterate_succ_apply', step1D_apply, div_le_iff₀
      (by linarith [step1D_iterate_nonneg hr hx0 k])]
    nlinarith [step1D_iterate_nonneg hr hx0 k]

private theorem one_sub_le_step1D_iterate {r x : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hx1 : 1 - r ≤ x) (k : ℕ) : 1 - r ≤ (step1D r)^[k] x := by
  induction k with
  | zero => exact hx1
  | succ k ih =>
    rw [Function.iterate_succ_apply', step1D_apply, le_div_iff₀ (by linarith)]
    nlinarith

/-- For `0 < r < 1` and `0 < x ≤ 1 - r`, `(step1D r)^[k] x` is monotone increasing (L1090). -/
theorem step1D_monotone_of_lt_one_le {r x : ℝ} (hr0 : 0 < r) (_hr1 : r < 1) (hx0 : 0 < x)
    (hx1 : x ≤ 1 - r) :
    Monotone (fun k ↦ (step1D r)^[k] x) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have hk0 := step1D_iterate_pos hr0 hx0 k
  have hk1 := step1D_iterate_le_one_sub hr0 hx0.le hx1 k
  rw [Function.iterate_succ_apply', step1D_apply, le_div_iff₀ (by linarith)]
  nlinarith

/-- For `0 < r < 1` and `1 - r ≤ x`, `(step1D r)^[k] x` is antitone (L1090). -/
theorem step1D_antitone_of_lt_one_ge {r x : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hx1 : 1 - r ≤ x) :
    Antitone (fun k ↦ (step1D r)^[k] x) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hk1 := one_sub_le_step1D_iterate hr0 hr1 hx1 k
  rw [Function.iterate_succ_apply', step1D_apply, div_le_iff₀ (by linarith)]
  nlinarith

/-- For `0 < r < 1` and `0 < x`, `(step1D r)^[k] x` converges to `1 - r` (L1090). -/
theorem tendsto_step1D_one_sub_of_lt_one {r x : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hx0 : 0 < x) :
    Filter.Tendsto (fun k ↦ (step1D r)^[k] x) Filter.atTop (nhds (1 - r)) := by
  rcases le_total x (1 - r) with hle | hge
  · have hmono := step1D_monotone_of_lt_one_le hr0 hr1 hx0 hle
    have hbdd : BddAbove (Set.range (fun k ↦ (step1D r)^[k] x)) :=
      ⟨1 - r, by rintro _ ⟨k, rfl⟩; exact step1D_iterate_le_one_sub hr0 hx0.le hle k⟩
    set L := ⨆ k, (step1D r)^[k] x
    have htend := tendsto_atTop_ciSup hmono hbdd
    have hL_pos : 0 < L := lt_of_lt_of_le hx0 (le_ciSup hbdd 0)
    have hmul := step1D_limit_eq (by linarith : 0 < L + r) htend
    have hL_eq : L = 1 - r := by rcases mul_eq_zero.mp hmul with h0 | h1 <;> linarith
    rwa [← hL_eq]
  · have hanti := step1D_antitone_of_lt_one_ge hr0 hr1 hge
    have hbdd : BddBelow (Set.range (fun k ↦ (step1D r)^[k] x)) :=
      ⟨1 - r, by rintro _ ⟨k, rfl⟩; exact one_sub_le_step1D_iterate hr0 hr1 hge k⟩
    set L := ⨅ k, (step1D r)^[k] x
    have htend := tendsto_atTop_ciInf hanti hbdd
    have hL_ge : 1 - r ≤ L := le_ciInf fun k ↦ one_sub_le_step1D_iterate hr0 hr1 hge k
    have hL_pos : 0 < L := lt_of_lt_of_le (sub_pos.mpr hr1) hL_ge
    have hmul := step1D_limit_eq (by linarith : 0 < L + r) htend
    have hL_eq : L = 1 - r := by rcases mul_eq_zero.mp hmul with h0 | h1 <;> linarith
    rwa [← hL_eq]

variable {V : Type*}

/-- Complementary weight `r_i = ∑_{j ∈ N(i)} x_j` of vertex `i`. -/
noncomputable def compWeight [Fintype V] (G : SimpleGraph V) (x : V → ℝ) (i : V) : ℝ :=
  by classical exact ∑ j ∈ G.neighborFinset i, x j

/-- Definitional equality for `compWeight` using classical decidability. -/
theorem compWeight_def_eq [Fintype V] (G : SimpleGraph V) (x : V → ℝ) :
    compWeight G x = fun i ↦ by classical exact ∑ j ∈ G.neighborFinset i, x j := by
  unfold compWeight; rfl

/-- Pointwise definitional equality for `compWeight` using classical decidability. -/
theorem compWeight_apply_eq [Fintype V] (G : SimpleGraph V) (x : V → ℝ) (i : V) :
    compWeight G x i = by classical exact ∑ j ∈ G.neighborFinset i, x j := by
  unfold compWeight; rfl

/-- Definitional equality for `compWeight` using an explicit `DecidableRel G.Adj` instance. -/
theorem compWeight_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    compWeight G x = fun i ↦ ∑ j ∈ G.neighborFinset i, x j := by
  funext i
  unfold compWeight
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp [SimpleGraph.mem_neighborFinset]

/-- Pointwise evaluation of `compWeight`. -/
@[simp]
theorem compWeight_apply [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ) (i : V) :
    compWeight G x i = ∑ j ∈ G.neighborFinset i, x j := by
  rw [compWeight_def]

/-- Local target `l_i = max(0, 1 - r_i)` for coupled normalization (`eqn_lik`, L1099). -/
noncomputable def localTarget [Fintype V] (G : SimpleGraph V) (x : V → ℝ) (i : V) : ℝ :=
  max 0 (1 - compWeight G x i)

/-- Definitional equality for `localTarget`. -/
theorem localTarget_def [Fintype V] (G : SimpleGraph V) (x : V → ℝ) :
    localTarget G x = fun i ↦ max 0 (1 - compWeight G x i) := by
  unfold localTarget; rfl

/-- Pointwise evaluation of `localTarget` in terms of `compWeight`. -/
@[simp]
theorem localTarget_apply [Fintype V] (G : SimpleGraph V) (x : V → ℝ) (i : V) :
    localTarget G x i = max 0 (1 - compWeight G x i) := by
  unfold localTarget; rfl

/-- Pointwise evaluation of `localTarget` using an explicit neighbor sum. -/
theorem localTarget_apply_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ) (i : V) :
    localTarget G x i = max 0 (1 - ∑ j ∈ G.neighborFinset i, x j) := by
  rw [localTarget_apply, compWeight_apply]

/-- Strict coupled update interpolation (L1105): when `0 < compWeight G x i` in addition to
`0 < x i`, the interpolation parameter satisfies `α ∈ (0, 1)`. -/
theorem graphNorm_eq_strict_convex_comb_localTarget [Fintype V] (G : SimpleGraph V) {x : V → ℝ}
    (_hx : IsNormalizable G x) {i : V} (hxi : 0 < x i) (hr_pos : 0 < compWeight G x i) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, graphNorm G x i = (1 - α) * x i + α * localTarget G x i := by
  classical
  set r := compWeight G x i
  have hden : 0 < x i + r := by linarith
  by_cases hr1 : r < 1
  · refine ⟨x i / (x i + r), ⟨div_pos hxi hden, (div_lt_one hden).mpr (by linarith)⟩, ?_⟩
    rw [localTarget_apply, max_eq_right (by linarith : 0 ≤ 1 - r), graphNorm_apply,
      ← compWeight_apply]
    change x i / (x i + r) = (1 - x i / (x i + r)) * x i + x i / (x i + r) * (1 - r)
    field_simp [hden.ne']
    ring
  · have hr1' : 1 ≤ r := not_lt.mp hr1
    have hgt1 : 1 < x i + r := by linarith
    refine ⟨1 - 1 / (x i + r), ⟨sub_pos.mpr ((div_lt_one hden).mpr hgt1), by
      have : 0 < 1 / (x i + r) := by positivity
      linarith⟩, ?_⟩
    rw [localTarget_apply, max_eq_left (by linarith : 1 - r ≤ 0), graphNorm_apply,
      ← compWeight_apply]
    change x i / (x i + r) = (1 - (1 - 1 / (x i + r))) * x i + (1 - 1 / (x i + r)) * 0
    field_simp [hden.ne']
    ring

/-- Coupled update interpolation (L1104--1106): when `IsNormalizable G x` and `0 < x i`,
`graphNorm G x i` is a convex combination `(1 - α) * x i + α * localTarget G x i` with
`α ∈ (0, 1]` (`α = 1` occurs when `compWeight G x i = 0`). -/
theorem graphNorm_eq_convex_comb_localTarget [Fintype V] (G : SimpleGraph V) {x : V → ℝ}
    (hx : IsNormalizable G x) {i : V} (hxi : 0 < x i) :
    ∃ α ∈ Set.Ioc (0 : ℝ) 1, graphNorm G x i = (1 - α) * x i + α * localTarget G x i := by
  classical
  have hnn : ∀ j, 0 ≤ x j := ((isNormalizable_def G x).mp hx).1
  have hr_nn : 0 ≤ compWeight G x i := by
    rw [compWeight_apply]
    exact Finset.sum_nonneg fun j _ ↦ hnn j
  rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
  · refine ⟨1, ⟨zero_lt_one, le_rfl⟩, ?_⟩
    rw [localTarget_apply, ← hr0, sub_zero, max_eq_right zero_le_one, sub_self, zero_mul,
      zero_add, one_mul, graphNorm_apply, ← compWeight_apply, ← hr0, add_zero, div_self hxi.ne']
  · obtain ⟨α, hα, heq⟩ := graphNorm_eq_strict_convex_comb_localTarget G hx hxi hr_pos
    exact ⟨α, ⟨hα.1, hα.2.le⟩, heq⟩

private theorem step1_le_step1D_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) :
    step1D 1 a ≤ step1D 1 b := by
  rw [step1D_apply, step1D_apply, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem tendsto_finset_sum_zero {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ ∑ i ∈ s, f i k) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [show (0 : ℝ) = 0 + 0 by norm_num]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Basin-of-attraction convergence theorem: under `Maximal G.IsIndepSet S`,
`2 ≤ subsetDensity G S`, `∀ i ∈ S, deg i ≤ dS` (`0 < dS`), `0 ≤ x`, `∀ i ∈ S, 1/2 < x i`, and
`∀ i ∉ S, x i < 1/(2 dS)`: (1) the basin is forward invariant; (2) weights outside `S` decrease
monotonically to `0`; (3) weights in `S` converge to `1` (`graphNormIter G k x → indVec S`); and
(4) weights in `S` are monotone increasing whenever `∀ i ∈ S, x i + compWeight G x i ≤ 1`. -/
theorem basin_convergence_repaired [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Set V} (hSmax : Maximal G.IsIndepSet S) (_hSc : (Sᶜ).Nonempty)
    (hdens : 2 ≤ subsetDensity G S) {dS : ℝ} (hdS_pos : 0 < dS)
    (hdeg : ∀ i ∈ S, (G.degree i : ℝ) ≤ dS) {x : V → ℝ} (hnn : ∀ i, 0 ≤ x i)
    (hxS : ∀ i ∈ S, 1 / 2 < x i) (hxSc : ∀ i ∉ S, x i < 1 / (2 * dS)) :
    (∀ k, (∀ i, 0 ≤ graphNormIter G k x i) ∧
      (∀ i ∈ S, 1 / 2 < graphNormIter G k x i) ∧
      (∀ i ∉ S, graphNormIter G k x i < 1 / (2 * dS))) ∧
    (∀ i ∉ S, Antitone (fun k ↦ graphNormIter G k x i) ∧
      Filter.Tendsto (fun k ↦ graphNormIter G k x i) Filter.atTop (nhds 0)) ∧
    (∀ i ∈ S, Filter.Tendsto (fun k ↦ graphNormIter G k x i) Filter.atTop (nhds 1)) ∧
    Filter.Tendsto (fun k ↦ graphNormIter G k x) Filter.atTop (nhds (indVec S)) ∧
    ((∀ i ∈ S, x i + compWeight G x i ≤ 1) →
      ∀ i ∈ S, Monotone (fun k ↦ graphNormIter G k x i)) := by
  classical
  have hcw_gt_one : ∀ y : V → ℝ, (∀ i, 0 ≤ y i) → (∀ i ∈ S, 1 / 2 < y i) →
      ∀ j ∉ S, 1 < compWeight G y j := by
    intro y hy_nn hyS j hj
    let Sfin : Finset V := Finset.univ.filter (· ∈ S)
    have hcard : 2 ≤ (G.neighborFinset j ∩ Sfin).card :=
      le_trans hdens (le_card_inter_of_subsetDensity G hj)
    have hne : (G.neighborFinset j ∩ Sfin).Nonempty :=
      Finset.card_pos.mp (by omega)
    have hsum_lt : ∑ _a ∈ G.neighborFinset j ∩ Sfin, (1 / 2 : ℝ) <
        ∑ a ∈ G.neighborFinset j ∩ Sfin, y a := by
      refine Finset.sum_lt_sum_of_nonempty hne fun a ha ↦ ?_
      have haS : a ∈ S := (Finset.mem_filter.mp (Finset.mem_inter.mp ha).2).2
      exact hyS a haS
    have hsum_const : (1 : ℝ) ≤ ∑ _a ∈ G.neighborFinset j ∩ Sfin, (1 / 2 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc2 : (2 : ℝ) ≤ (G.neighborFinset j ∩ Sfin).card := by exact_mod_cast hcard
      linarith
    have hsub : ∑ a ∈ G.neighborFinset j ∩ Sfin, y a ≤ ∑ a ∈ G.neighborFinset j, y a :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun a _ _ ↦ hy_nn a
    rw [compWeight_apply]
    linarith
  have hcw_lt_half : ∀ y : V → ℝ, (∀ i, 0 ≤ y i) → (∀ j ∉ S, y j < 1 / (2 * dS)) →
      ∀ i ∈ S, compWeight G y i < 1 / 2 := by
    intro y hy_nn hySc i hiS
    rw [compWeight_apply]
    by_cases hdeg0 : (G.neighborFinset i).Nonempty
    · have hsum_lt : ∑ j ∈ G.neighborFinset i, y j <
          ∑ _j ∈ G.neighborFinset i, (1 / (2 * dS) : ℝ) := by
        refine Finset.sum_lt_sum_of_nonempty hdeg0 fun j hj ↦ ?_
        have hij := (G.mem_neighborFinset i j).mp hj
        have hjS : j ∉ S := fun hjmem ↦ hSmax.1 hiS hjmem (G.ne_of_adj hij) hij
        exact hySc j hjS
      have hdeg_le : ∑ _j ∈ G.neighborFinset i, (1 / (2 * dS) : ℝ) ≤ 1 / 2 := by
        rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
        have h1 : (G.degree i : ℝ) * (1 / (2 * dS)) ≤ dS * (1 / (2 * dS)) :=
          mul_le_mul_of_nonneg_right (hdeg i hiS) (by positivity)
        have h2 : dS * (1 / (2 * dS)) = 1 / 2 := by field_simp [hdS_pos.ne']
        linarith
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hdeg0, Finset.sum_empty]
      norm_num
  have hxnorm : IsNormalizable G x := by
    rw [isNormalizable_def]
    refine ⟨hnn, fun i ↦ ?_⟩
    by_cases hi : i ∈ S
    · exact Or.inl (by linarith [hxS i hi])
    · let Sfin : Finset V := Finset.univ.filter (· ∈ S)
      have hcard : 2 ≤ (G.neighborFinset i ∩ Sfin).card :=
        le_trans hdens (le_card_inter_of_subsetDensity G hi)
      have hne : (G.neighborFinset i ∩ Sfin).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨j, hj⟩ := hne
      have hij := (G.mem_neighborFinset i j).mp (Finset.mem_inter.mp hj).1
      have hjS : j ∈ S := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2
      exact Or.inr ⟨j, hij, by linarith [hxS j hjS]⟩
  have hinv : ∀ k, (∀ i, 0 ≤ graphNormIter G k x i) ∧
      (∀ i ∈ S, 1 / 2 < graphNormIter G k x i) ∧
      (∀ i ∉ S, graphNormIter G k x i < 1 / (2 * dS)) := by
    intro k
    induction k with
    | zero =>
      rw [graphNormIter_zero]
      exact ⟨hnn, hxS, hxSc⟩
    | succ k ih =>
      rcases ih with ⟨hk_nn, hkS, hkSc⟩
      refine ⟨fun i ↦ ((isNormalizable_def G _).mp (hxnorm.graphNormIter (k + 1))).1 i,
        fun i hi ↦ ?_, fun j hj ↦ ?_⟩
      · rw [graphNormIter_succ, graphNorm_apply, ← compWeight_apply]
        have hcw := hcw_lt_half _ hk_nn hkSc i hi
        have hxi := hkS i hi
        have hcw_nn : 0 ≤ compWeight G (graphNormIter G k x) i := by
          rw [compWeight_apply]; exact Finset.sum_nonneg fun a _ ↦ hk_nn a
        exact (lt_div_iff₀ (by linarith)).mpr (by linarith)
      · rw [graphNormIter_succ, graphNorm_apply, ← compWeight_apply]
        have hcw := hcw_gt_one _ hk_nn hkS j hj
        have hxj_nn := hk_nn j
        have hstep_le : graphNormIter G k x j /
            (graphNormIter G k x j + compWeight G (graphNormIter G k x) j) ≤
            graphNormIter G k x j :=
          (div_le_iff₀ (by linarith)).mpr (by nlinarith)
        exact lt_of_le_of_lt hstep_le (hkSc j hj)
  have hanti_out : ∀ j ∉ S, Antitone (fun k ↦ graphNormIter G k x j) := by
    intro j hj
    refine antitone_nat_of_succ_le fun k ↦ ?_
    rcases hinv k with ⟨hk_nn, hkS, _⟩
    have hcw := hcw_gt_one _ hk_nn hkS j hj
    rw [graphNormIter_succ, graphNorm_apply, ← compWeight_apply]
    exact (div_le_iff₀ (by linarith [hk_nn j])).mpr (by nlinarith [hk_nn j])
  have htend_out : ∀ j ∉ S,
      Filter.Tendsto (fun k ↦ graphNormIter G k x j) Filter.atTop (nhds 0) := by
    intro j hj
    have hle_1d : ∀ k, graphNormIter G k x j ≤ (step1D 1)^[k] (x j) := by
      intro k
      induction k with
      | zero => simp [graphNormIter_zero]
      | succ k ih =>
        rcases hinv k with ⟨hk_nn, hkS, _⟩
        have hcw := hcw_gt_one _ hk_nn hkS j hj
        rw [graphNormIter_succ, graphNorm_apply, ← compWeight_apply,
          Function.iterate_succ_apply']
        have h1 : graphNormIter G k x j /
            (graphNormIter G k x j + compWeight G (graphNormIter G k x) j) ≤
            step1D 1 (graphNormIter G k x j) := by
          rw [step1D_apply]
          exact div_le_div_of_nonneg_left (hk_nn j) (by linarith [hk_nn j]) (by linarith)
        exact le_trans h1 (step1_le_step1D_one (hk_nn j)
          (step1D_iterate_nonneg zero_lt_one (hnn j) k) ih)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_step1D_zero_of_one_le le_rfl (hnn j))
      (fun k ↦ (hinv k).1 j) hle_1d
  have htend_in : ∀ i ∈ S,
      Filter.Tendsto (fun k ↦ graphNormIter G k x i) Filter.atTop (nhds 1) := by
    intro i hi
    have hcw_tend : Filter.Tendsto (fun k ↦ compWeight G (graphNormIter G k x) i)
        Filter.atTop (nhds 0) := by
      simp_rw [compWeight_apply]
      refine tendsto_finset_sum_zero (G.neighborFinset i) fun j hj ↦ ?_
      have hij := (G.mem_neighborFinset i j).mp hj
      have hjS : j ∉ S := fun hjmem ↦ hSmax.1 hi hjmem (G.ne_of_adj hij) hij
      exact htend_out j hjS
    have hlow_tend : Filter.Tendsto
        (fun k ↦ 1 / (1 + 2 * compWeight G (graphNormIter G k x) i))
        Filter.atTop (nhds 1) := by
      have hden : Filter.Tendsto (fun k ↦ 1 + 2 * compWeight G (graphNormIter G k x) i)
          Filter.atTop (nhds (1 + 2 * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul hcw_tend)
      simpa only [one_div, mul_zero, add_zero, inv_one] using hden.inv₀ (by norm_num)
    have hlow_le : ∀ k, 1 / (1 + 2 * compWeight G (graphNormIter G k x) i) ≤
        graphNormIter G (k + 1) x i := by
      intro k
      rcases hinv k with ⟨hk_nn, hkS, _⟩
      have hcw_nn : 0 ≤ compWeight G (graphNormIter G k x) i := by
        rw [compWeight_apply]; exact Finset.sum_nonneg fun j _ ↦ hk_nn j
      have hxi := hkS i hi
      rw [graphNormIter_succ, graphNorm_apply, ← compWeight_apply]
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hhi_le : ∀ k, graphNormIter G (k + 1) x i ≤ 1 := fun k ↦ by
      rw [graphNormIter_succ]
      exact (hxnorm.graphNormIter k).graphNorm_le_one i
    have hshift : Filter.Tendsto (fun k ↦ graphNormIter G (k + 1) x i)
        Filter.atTop (nhds 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_tend tendsto_const_nhds hlow_le hhi_le
    exact (Filter.tendsto_add_atTop_iff_nat 1).mp hshift
  have htend_vec :
      Filter.Tendsto (fun k ↦ graphNormIter G k x) Filter.atTop (nhds (indVec S)) := by
    rw [tendsto_pi_nhds]
    intro i
    by_cases hi : i ∈ S
    · rw [indVec_apply_mem hi]; exact htend_in i hi
    · rw [indVec_apply_notMem hi]; exact htend_out i hi
  refine ⟨hinv, fun j hj ↦ ⟨hanti_out j hj, htend_out j hj⟩, htend_in, htend_vec, ?_⟩
  intro hmono0
  have hsum_le : ∀ k, ∀ i ∈ S,
      graphNormIter G k x i + compWeight G (graphNormIter G k x) i ≤ 1 := by
    intro k
    induction k with
    | zero => simpa [graphNormIter_zero] using hmono0
    | succ k ih =>
      intro i hi
      rcases hinv k with ⟨hk_nn, hkS, _⟩
      have hcw_nn : 0 ≤ compWeight G (graphNormIter G k x) i := by
        rw [compWeight_apply]; exact Finset.sum_nonneg fun j _ ↦ hk_nn j
      have hxi_pos : 0 < graphNormIter G k x i := by linarith [hkS i hi]
      have hle_k : graphNormIter G k x i + compWeight G (graphNormIter G k x) i ≤ 1 := ih i hi
      have hnext_le : graphNormIter G (k + 1) x i + compWeight G (graphNormIter G k x) i ≤ 1 := by
        rw [graphNormIter_succ, graphNorm_apply, ← compWeight_apply]
        have hden : 0 < graphNormIter G k x i + compWeight G (graphNormIter G k x) i := by
          linarith
        have hstep : graphNormIter G k x i /
            (graphNormIter G k x i + compWeight G (graphNormIter G k x) i) ≤
            1 - compWeight G (graphNormIter G k x) i := by
          rw [div_le_iff₀ hden]
          nlinarith
        linarith
      have hcw_le : compWeight G (graphNormIter G (k + 1) x) i ≤
          compWeight G (graphNormIter G k x) i := by
        simp_rw [compWeight_apply]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hij := (G.mem_neighborFinset i j).mp hj
        have hjS : j ∉ S := fun hjmem ↦ hSmax.1 hi hjmem (G.ne_of_adj hij) hij
        exact hanti_out j hjS (Nat.le_succ k)
      linarith
  intro i hi
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have hle := hsum_le k i hi
  have hxi_pos : 0 < graphNormIter G k x i := by linarith [(hinv k).2.1 i hi]
  have hcw_nn : 0 ≤ compWeight G (graphNormIter G k x) i := by
    rw [compWeight_apply]; exact Finset.sum_nonneg fun j _ ↦ (hinv k).1 j
  rw [graphNormIter_succ, graphNorm_apply, ← compWeight_apply,
    le_div_iff₀ (by linarith)]
  nlinarith

/-- Taco basin specialization on `P_3` (`IterativeGraphNormalization.tex` §5.3.3, L1133--1136):
for any `x = graphNorm (pathGraph 3) y` with `x 0 > 1/2`, `x 1 < 1/2`, `x 2 > 1/2`, the
conditions `x 0 + x 1 ≤ 1` and `x 2 + x 1 ≤ 1` hold automatically, so `graphNormIter`
converges monotonically componentwise to `![1, 0, 1]`. -/
theorem P3_taco_basin_monotone {y : Fin 3 → ℝ} (hy : IsNormalizable (SimpleGraph.pathGraph 3) y)
    (hx0 : 1 / 2 < graphNorm (SimpleGraph.pathGraph 3) y 0)
    (hx1 : graphNorm (SimpleGraph.pathGraph 3) y 1 < 1 / 2)
    (hx2 : 1 / 2 < graphNorm (SimpleGraph.pathGraph 3) y 2) :
    let x := graphNorm (SimpleGraph.pathGraph 3) y
    x 0 + x 1 ≤ 1 ∧ x 2 + x 1 ≤ 1 ∧
      Monotone (fun k ↦ graphNormIter (SimpleGraph.pathGraph 3) k x 0) ∧
      Antitone (fun k ↦ graphNormIter (SimpleGraph.pathGraph 3) k x 1) ∧
      Monotone (fun k ↦ graphNormIter (SimpleGraph.pathGraph 3) k x 2) ∧
      Filter.Tendsto (fun k ↦ graphNormIter (SimpleGraph.pathGraph 3) k x)
        Filter.atTop (nhds ![1, 0, 1]) := by
  classical
  intro x
  let S : Set (Fin 3) := {0, 2}
  have hn0 : (SimpleGraph.pathGraph 3).neighborFinset 0 = {1} := by
    ext j; fin_cases j <;> simp [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
  have hn1 : (SimpleGraph.pathGraph 3).neighborFinset 1 = {0, 2} := by
    ext j; fin_cases j <;> simp [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
  have hn2 : (SimpleGraph.pathGraph 3).neighborFinset 2 = {1} := by
    ext j; fin_cases j <;> simp [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
  have hy_nn : ∀ i, 0 ≤ y i := ((isNormalizable_def (SimpleGraph.pathGraph 3) y).mp hy).1
  have hy_den := ((isNormalizable_iff (SimpleGraph.pathGraph 3) y).mp hy).2
  have hden0 : 0 < y 0 + y 1 := by simpa [hn0] using hy_den 0
  have hden1 : 0 < y 1 + (y 0 + y 2) := by
    simpa [hn1, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)] using hy_den 1
  have hden2 : 0 < y 2 + y 1 := by simpa [hn2] using hy_den 2
  have hx0_eq : x 0 = y 0 / (y 0 + y 1) := by
    dsimp only [x]; rw [graphNorm_apply, hn0, Finset.sum_singleton]
  have hx1_eq : x 1 = y 1 / (y 1 + (y 0 + y 2)) := by
    dsimp only [x]; rw [graphNorm_apply, hn1, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
  have hx2_eq : x 2 = y 2 / (y 2 + y 1) := by
    dsimp only [x]; rw [graphNorm_apply, hn2, Finset.sum_singleton]
  have hx01 : x 0 + x 1 ≤ 1 := by
    rw [hx0_eq, hx1_eq]
    have hle : y 1 / (y 1 + (y 0 + y 2)) ≤ y 1 / (y 0 + y 1) :=
      div_le_div_of_nonneg_left (hy_nn 1) hden0 (by linarith [hy_nn 2])
    have hsum : y 0 / (y 0 + y 1) + y 1 / (y 0 + y 1) = 1 := by
      rw [← add_div, div_self hden0.ne']
    linarith
  have hx21 : x 2 + x 1 ≤ 1 := by
    rw [hx2_eq, hx1_eq]
    have hle : y 1 / (y 1 + (y 0 + y 2)) ≤ y 1 / (y 2 + y 1) :=
      div_le_div_of_nonneg_left (hy_nn 1) hden2 (by linarith [hy_nn 0])
    have hsum : y 2 / (y 2 + y 1) + y 1 / (y 2 + y 1) = 1 := by
      rw [← add_div, div_self hden2.ne']
    linarith
  have hSmax : Maximal (SimpleGraph.pathGraph 3).IsIndepSet S := by
    refine ⟨?_, fun T hT hST i hiT ↦ ?_⟩
    · intro i hi j hj hij_ne hij
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        simp_all [SimpleGraph.pathGraph_adj]
    · fin_cases i
      · simp [S]
      · exfalso
        exact hT hiT (hST (by simp [S] : (0 : Fin 3) ∈ S)) (by decide)
          (by simp [SimpleGraph.pathGraph_adj])
      · simp [S]
  have hSc : (Sᶜ).Nonempty := ⟨1, by simp [S]⟩
  have hdens : 2 ≤ subsetDensity (SimpleGraph.pathGraph 3) S := by
    obtain ⟨i, hi, heq⟩ := exists_eq_subsetDensity (SimpleGraph.pathGraph 3) hSc
    rw [← heq]
    have hi1 : i = 1 := by fin_cases i <;> simp_all [S]
    subst hi1
    have hpair : (SimpleGraph.pathGraph 3).neighborSet 1 ∩ S = {0, 2} := by
      ext j; fin_cases j <;> simp [S, SimpleGraph.pathGraph_adj]
    rw [hpair, Set.ncard_pair (by decide)]
  have hdeg : ∀ i ∈ S, ((SimpleGraph.pathGraph 3).degree i : ℝ) ≤ 1 := by
    intro i hi
    have hcard : (SimpleGraph.pathGraph 3).degree i = 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      rcases hi with rfl | rfl
      · rw [hn0, Finset.card_singleton]
      · rw [hn2, Finset.card_singleton]
    rw [hcard]; norm_num
  have hbasin := basin_convergence_repaired hSmax hSc hdens (dS := 1) one_pos hdeg
    (fun i ↦ hy.graphNorm_nonneg i)
    (fun i hi ↦ by rcases hi with rfl | rfl <;> assumption)
    (fun i hi ↦ by
      have hi1 : i = 1 := by fin_cases i <;> simp_all [S]
      subst hi1; simpa using hx1)
  have hcwS : ∀ i ∈ S, x i + compWeight (SimpleGraph.pathGraph 3) x i ≤ 1 := by
    intro i hi
    rcases hi with rfl | rfl
    · simpa [compWeight_apply, hn0] using hx01
    · simpa [compWeight_apply, hn2] using hx21
  have hmonoS := hbasin.2.2.2.2 hcwS
  have hind_eq : indVec S = ![1, 0, 1] := by
    ext i; fin_cases i <;> simp [S]
  refine ⟨hx01, hx21, hmonoS 0 (by simp [S]), (hbasin.2.1 1 (by simp [S])).1,
    hmonoS 2 (by simp [S]), ?_⟩
  simpa [hind_eq] using hbasin.2.2.2.1

/-- Explicit `21`-vertex counterexample showing that componentwise monotonicity on `S` can fail
under `x_i > 1/2` (`i ∈ S`) and `x_j < 1/(2 d_S)` (`j ∉ S`) even when `x = graphNorm G y`: `0` is
joined to `1..10`, each `j ∈ {1..10}` is joined to `j + 10`, `S = {0} ∪ {11..20}` is an MIS of
density `2` with `d_S = 10`, and `graphNorm G x 0 = 103/114 < 10/11 = x 0`. -/
theorem basin_monotone_counterexample :
    let adj : Fin 21 → Fin 21 → Prop := fun u v ↦
      (u = 0 ∧ 1 ≤ v.val ∧ v.val ≤ 10) ∨
      (v = 0 ∧ 1 ≤ u.val ∧ u.val ≤ 10) ∨
      (1 ≤ u.val ∧ u.val ≤ 10 ∧ v.val = u.val + 10) ∨
      (1 ≤ v.val ∧ v.val ≤ 10 ∧ u.val = v.val + 10)
    let G : SimpleGraph (Fin 21) :=
      { Adj := adj
        symm := ⟨by
          intro u v h
          rcases h with h | h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inr (Or.inr (Or.inl h))⟩
        loopless := ⟨fun u h ↦ by
          rcases h with ⟨rfl, h1, _⟩ | ⟨rfl, h1, _⟩ | ⟨_, _, h3⟩ | ⟨_, _, h4⟩ <;> omega⟩ }
    let S : Set (Fin 21) := {i : Fin 21 | i = 0 ∨ 11 ≤ i.val}
    let y : Fin 21 → ℝ := fun i ↦
      if i = 0 then 1 else if i.val ≤ 10 then 1 / 100 else 1 / 50
    let x : Fin 21 → ℝ := graphNorm G y
    Maximal G.IsIndepSet S ∧ (Sᶜ).Nonempty ∧ 2 ≤ subsetDensity G S ∧
      (∀ i ∈ S, G.degree i ≤ 10) ∧ (∃ i ∈ S, G.degree i = 10) ∧
      IsNormalizable G y ∧ (∀ i, 0 ≤ x i) ∧
      (∀ i ∈ S, 1 / 2 < x i) ∧ (∀ i ∉ S, x i < 1 / (2 * (10 : ℝ))) ∧
      x 0 = 10 / 11 ∧ graphNorm G x 0 = 103 / 114 ∧ graphNorm G x 0 < x 0 := by
  classical
  intro adj G S y x
  have hadj_iff : ∀ u v : Fin 21, G.Adj u v ↔ adj u v := fun _ _ ↦ Iff.rfl
  have hS_ind : G.IsIndepSet S := by
    intro u hu v hv _ hadj
    rcases hu with rfl | hu11 <;> rcases hv with rfl | hv11 <;>
      rcases hadj with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      omega
  have hS_max : Maximal G.IsIndepSet S := by
    refine ⟨hS_ind, fun T hT hST i hiT ↦ ?_⟩
    by_contra hiS
    have hi_lo : 1 ≤ i.val := by by_contra h; exact hiS (Or.inl (Fin.ext (by omega)))
    have hi_hi : i.val ≤ 10 := by by_contra h; exact hiS (Or.inr (by omega))
    exact hT (hST (Or.inl rfl)) hiT (by intro h; subst h; omega) (Or.inl ⟨rfl, hi_lo, hi_hi⟩)
  have hSc : (Sᶜ).Nonempty := ⟨1, by simp [S]⟩
  have hn0 : G.neighborFinset 0 =
      Finset.univ.filter (fun j : Fin 21 ↦ 1 ≤ j.val ∧ j.val ≤ 10) := by
    ext j; rw [SimpleGraph.mem_neighborFinset, hadj_iff, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    refine ⟨?_, fun ⟨h1, h2⟩ ↦ Or.inl ⟨rfl, h1, h2⟩⟩
    rintro (⟨_, h⟩ | h | h | h)
    · exact h
    · exact False.elim (by omega)
    · exact False.elim (by omega)
    · exact False.elim (by omega)
  have hnj : ∀ (j : Fin 21) (hj1 : 1 ≤ j.val) (hj10 : j.val ≤ 10),
      G.neighborFinset j = {0, ⟨j.val + 10, by omega⟩} := by
    intro j hj1 hj10; ext u
    rw [SimpleGraph.mem_neighborFinset, hadj_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, h3⟩ | ⟨_, _, h4⟩)
      · exact False.elim (by omega)
      · exact Or.inl rfl
      · exact Or.inr (Fin.ext h3)
      · exact False.elim (by omega)
    · rintro (rfl | rfl)
      · exact Or.inr (Or.inl ⟨rfl, hj1, hj10⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hj1, hj10, rfl⟩))
  have hnk : ∀ (k : Fin 21) (hk11 : 11 ≤ k.val),
      G.neighborFinset k = {⟨k.val - 10, by have := k.isLt; omega⟩} := by
    intro k hk11; have hklt := k.isLt; ext u
    rw [SimpleGraph.mem_neighborFinset, hadj_iff, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩)
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · rw [Fin.ext_iff]; dsimp; omega
    · rintro rfl; refine Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega, ?_⟩))
      dsimp; omega
  have hdens : 2 ≤ subsetDensity G S := by
    obtain ⟨j, hjS, heq⟩ := exists_eq_subsetDensity G hSc; rw [← heq]
    have hj1 : 1 ≤ j.val := by by_contra h; exact hjS (Or.inl (Fin.ext (by omega)))
    have hj10 : j.val ≤ 10 := by by_contra h; exact hjS (Or.inr (by omega))
    have hcard_eq : (G.neighborSet j ∩ S).ncard =
        (G.neighborFinset j ∩ Finset.univ.filter (· ∈ S)).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext u; simp
    rw [hcard_eq, hnj j hj1 hj10]
    have hpair : ({0, ⟨j.val + 10, by omega⟩} ∩ Finset.univ.filter (· ∈ S) : Finset (Fin 21)) =
        {0, ⟨j.val + 10, by omega⟩} := by
      refine Finset.inter_eq_left.mpr fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact Or.inl rfl
      · rw [Finset.mem_singleton.mp hu']; exact Or.inr (by simp; omega)
    rw [hpair, Finset.card_pair (by intro h; rw [Fin.ext_iff] at h; dsimp at h; omega)]
  have hdeg0 : G.degree 0 = 10 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hn0]; decide
  have hdeg_le : ∀ i ∈ S, G.degree i ≤ 10 := by
    intro i hi; rcases hi with rfl | hi11
    · omega
    · rw [← SimpleGraph.card_neighborFinset_eq_degree, hnk i hi11, Finset.card_singleton]; omega
  have hy_pos : ∀ i, 0 < y i := fun i ↦ by dsimp [y]; split_ifs <;> norm_num
  have hynorm : IsNormalizable G y := IsNormalizable.of_pos hy_pos
  have hx_nn : ∀ i, 0 ≤ x i := fun i ↦ hynorm.graphNorm_nonneg i
  have hsum_n0_y : ∑ j ∈ G.neighborFinset 0, y j = 1 / 10 := by
    rw [hn0]
    have hconst : ∀ j ∈ Finset.univ.filter (fun j : Fin 21 ↦ 1 ≤ j.val ∧ j.val ≤ 10),
        y j = 1 / 100 := fun j hj ↦ by
      have hj' := (Finset.mem_filter.mp hj).2
      have hne0 : j ≠ 0 := by intro h; subst h; omega
      simp [y, hne0, hj'.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const,
      show (Finset.univ.filter (fun j : Fin 21 ↦ 1 ≤ j.val ∧ j.val ≤ 10)).card = 10 by decide]
    norm_num
  have hx0_val : x 0 = 10 / 11 := by
    rw [show x 0 = graphNorm G y 0 from rfl, graphNorm_apply, hsum_n0_y,
      show y 0 = 1 from by simp [y]]; norm_num
  have hxj_val : ∀ (j : Fin 21) (hj1 : 1 ≤ j.val) (hj10 : j.val ≤ 10), x j = 1 / 103 := by
    intro j hj1 hj10
    have hj0 : j ≠ 0 := by intro h; subst h; omega
    have hjp0 : (⟨j.val + 10, by omega⟩ : Fin 21) ≠ 0 := by
      intro h; rw [Fin.ext_iff] at h; dsimp at h; omega
    have hjpg : ¬ (⟨j.val + 10, by omega⟩ : Fin 21).val ≤ 10 := by simp; omega
    rw [show x j = graphNorm G y j from rfl, graphNorm_apply, hnj j hj1 hj10,
      Finset.sum_pair hjp0.symm, show y j = 1 / 100 from by simp [y, hj0, hj10],
      show y 0 = 1 from by simp [y], show y ⟨j.val + 10, by omega⟩ = 1 / 50 from
        by simp [y, hjp0, hjpg]]
    norm_num
  have hxk_val : ∀ (k : Fin 21) (hk11 : 11 ≤ k.val), x k = 2 / 3 := by
    intro k hk11; have hklt := k.isLt
    have hk0 : k ≠ 0 := by intro h; subst h; omega
    have hm0 : (⟨k.val - 10, by omega⟩ : Fin 21) ≠ 0 := by
      intro h; rw [Fin.ext_iff] at h; dsimp at h; omega
    rw [show x k = graphNorm G y k from rfl, graphNorm_apply, hnk k hk11, Finset.sum_singleton,
      show y k = 1 / 50 from by simp [y, hk0, show ¬ k.val ≤ 10 by omega],
      show y ⟨k.val - 10, by omega⟩ = 1 / 100 from by
        simp [y, hm0, show k.val - 10 ≤ 10 by omega]]
    norm_num
  have hxS : ∀ i ∈ S, 1 / 2 < x i := fun i hi ↦ by
    rcases hi with rfl | hi11 <;> [rw [hx0_val]; rw [hxk_val i hi11]] <;> norm_num
  have hxSc : ∀ i ∉ S, x i < 1 / (2 * (10 : ℝ)) := fun i hi ↦ by
    have hi1 : 1 ≤ i.val := by by_contra h; exact hi (Or.inl (Fin.ext (by omega)))
    have hi10 : i.val ≤ 10 := by by_contra h; exact hi (Or.inr (by omega))
    rw [hxj_val i hi1 hi10]; norm_num
  have hsum_n0_x : ∑ j ∈ G.neighborFinset 0, x j = 10 / 103 := by
    rw [hn0]
    have hconst : ∀ j ∈ Finset.univ.filter (fun j : Fin 21 ↦ 1 ≤ j.val ∧ j.val ≤ 10),
        x j = 1 / 103 := fun j hj ↦
      hxj_val j (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const,
      show (Finset.univ.filter (fun j : Fin 21 ↦ 1 ≤ j.val ∧ j.val ≤ 10)).card = 10 by decide]
    norm_num
  have hgnx0 : graphNorm G x 0 = 103 / 114 := by
    rw [graphNorm_apply, hx0_val, hsum_n0_x]; norm_num
  refine ⟨hS_max, hSc, hdens, hdeg_le, ⟨0, Or.inl rfl, hdeg0⟩, hynorm, hx_nn,
    hxS, hxSc, hx0_val, hgnx0, ?_⟩
  rw [hgnx0, hx0_val]; norm_num

end BasinsOfAttraction

end

end Papers.arxiv_2012_07764
