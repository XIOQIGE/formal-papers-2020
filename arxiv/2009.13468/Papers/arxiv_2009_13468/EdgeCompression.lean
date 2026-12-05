module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaotong Guo, Samitha Samaranayake,
   "Shareability Network Based Decomposition Approach for Solving Large-scale Single School
   Routing Problems", arXiv:2009.13468v2, https://arxiv.org/abs/2009.13468, DOI:
   https://doi.org/10.1016/j.trc.2022.103691. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_13468.TripGeneration
public import Papers.arxiv_2009_13468.SetCoverReduction
public import Papers.arxiv_2009_13468.NodeCompression

import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 4.3.2 & Section 5.3: Edge Compression, γ-Quasi-Cliques, and Sensitivity Monotonicity

Formalization of the edge-compression technique, Algorithm 2 (`γ`-quasi-clique process), and
sensitivity monotonicity with respect to `(β, γ)` for the Single School Routing Problem (SSRP):

1. **Detour factor and adjusted travel time**: `detourFactor`, `adjustedTravelTime`, guarded
   lower bounds `one_le_detourFactor` and `le_adjustedTravelTime`, plus concrete evaluations on
   `sampleRoadNetwork`.
2. **Adjusted-time sorting and ordered `β`-nearby pruning**: `takeWhileWeightLeFrom`,
   `takeWhileWeightLe`, canonical sorted neighbor list `adjustedTimeSortedNeighbors` (separating
   road-network vertices `V` and school destination `dest : V` from shareability nodes `Node` via
   `loc : Node → V`), weight-sum and unit-weight cardinality bounds `adjustedNearbyNodes_sum_le`,
   `adjustedNearbyNodes_card_le`, `adjustedNearbyNodesOfTime`, closest-neighbor optimality
   `adjustedNearbyNodesOfTime_le_of_notMem`, stop-compressed `stopAdjustedNearbyNodes` with
   `stopAdjustedNearbyNodes_sum_le`, and symmetric-intersection `edgeCompressedGraph`.
3. **`γ`-Quasi-clique process (Algorithm 2) and Note 4**: `nonAdjCount`, `adjCount`,
   `quasiCliqueProcess` vs. `isQuasiCliqueStepProse`, exact complementarity
   `quasiCliqueProcess_eq_isQuasiCliqueStepProse_one_sub`, monotonicity in `γ` and `G`, exact
   clique recovery at `γ = 0`, and the `Fin 3` separating witness
   `exists_quasiCliqueProcess_ne_isQuasiCliqueStepProse`.
4. **End-to-end `SbrpInstance` pipeline integration and `(β, γ)` sensitivity monotonicity**:
   `sbrpEdgeCompressedGraph` (wiring `shareabilityGraph` with `adjustedNearbyNodesOfTime` on
   `inst.road.roadTime hconn`, `inst.studentLoc`, and `inst.school`), `quasiCliqueBusTrips`,
   recovery of `busTripGenerationRepaired` at `γ = 0`, monotonicity of generated trip sets and
   cardinalities in `G`, `γ`, and `β`, soundness into `feasibleBusTrips`, antitonicity of the
   restricted WSCP optimal cost `optRestrictedCoverCost` in `γ` and `β`, and the concrete
   `SbrpInstance` strict-pruning witness `exists_sbrpEdgeCompressedGraph_strict_pruning`.

## Main declarations

- `detourFactor`, `adjustedTravelTime`, `one_le_detourFactor`, `le_adjustedTravelTime`,
  `sampleRoadNetwork_detourFactor_and_adjustedTravelTime`.
- `takeWhileWeightLeFrom`, `takeWhileWeightLe`, `adjustedTimeSortedNeighbors`,
  `adjustedNearbyNodes`, `adjustedNearbyNodes_sum_le`, `adjustedNearbyNodes_card_le`,
  `adjustedNearbyNodesOfTime`, `adjustedNearbyNodesOfTime_le_of_notMem`,
  `stopAdjustedNearbyNodes`, `stopAdjustedNearbyNodes_sum_le`, `edgeCompressedGraph`,
  `edgeCompressedGraph_mono_beta`.
- `nonAdjCount`, `adjCount`, `quasiCliqueProcess`, `isQuasiCliqueStepProse`,
  `quasiCliqueProcess_eq_isQuasiCliqueStepProse_one_sub`, `quasiCliqueProcess_mono`,
  `quasiCliqueProcess_mono_graph`, `quasiCliqueProcess_zero_iff`,
  `exists_quasiCliqueProcess_ne_isQuasiCliqueStepProse`.
- `sbrpEdgeCompressedGraph`, `sbrpEdgeCompressedGraph_le_shareabilityGraph`,
  `sbrpEdgeCompressedGraph_mono_beta`, `quasiCliqueBusTrips`, `quasiCliqueBusTrips_zero`,
  `quasiCliqueBusTrips_mono_graph`, `quasiCliqueBusTrips_mono_gamma`,
  `quasiCliqueBusTrips_edgeCompressed_mono_beta`,
  `quasiCliqueBusTrips_sbrpEdgeCompressed_mono_beta`,
  `card_quasiCliqueBusTrips_sbrpEdgeCompressed_mono_beta`,
  `quasiCliqueBusTrips_subset_feasibleBusTrips`,
  `optMultiModalCoverCost_le_optRestrictedCoverCost_quasiClique`,
  `optRestrictedCoverCost_quasiClique_anti_gamma`,
  `optRestrictedCoverCost_edgeCompressed_anti_beta`,
  `optRestrictedCoverCost_sbrpEdgeCompressed_anti_beta`,
  `edgePruneSbrpInstance`, `exists_sbrpEdgeCompressedGraph_strict_pruning`.

## Source correspondence

- `main.tex` (`arXiv:2009.13468v2`, Section 4.3.2, Algorithm 2
  `\label{alg2}`, lines 758–828; Section 5.3, sensitivity analyses for `β` and `γ`,
  lines 1059–1062).

## Formalization notes

- **Note 4 (`main.tex:794` vs. Algorithm 2 `main.tex:804–815`)**:
  The prose defines a `γ`-quasi-clique extension by requiring node `s` to connect with at least a
  `γ` proportion of nodes in `τ` (`isQuasiCliqueStepProse`), whereas Algorithm 2 counts missing
  edges `x` and accepts iff `x ≤ γ · |τ|`, which is equivalent to connecting with at least a
  `1 - γ` proportion (`quasiCliqueProcess_eq_isQuasiCliqueStepProse_one_sub`). Separated on the
  `Fin 3` path `1—0—2` at `γ = 0` and `γ = 1 / 4`
  (`exists_quasiCliqueProcess_ne_isQuasiCliqueStepProse`).
-/

public section

namespace Papers.arxiv_2009_13468

/-! ### Section 4.3.2: Detour factor and adjusted travel time -/

section DetourFactor

/-- Detour factor `δ_{ij} = (t_{ij} + t_{j v_d}) / t_{i v_d}` relative to destination `dest`. -/
noncomputable def detourFactor {V : Type*} (t : V → V → ℝ) (dest i j : V) : ℝ :=
  (t i j + t j dest) / t i dest

lemma detourFactor_def {V : Type*} (t : V → V → ℝ) (dest i j : V) :
    detourFactor t dest i j = (t i j + t j dest) / t i dest := by rfl

/-- Adjusted travel time `\bar{t}_{ij} = δ_{ij} · t_{ij}` for edge compression. -/
noncomputable def adjustedTravelTime {V : Type*} (t : V → V → ℝ) (dest i j : V) : ℝ :=
  detourFactor t dest i j * t i j

lemma adjustedTravelTime_def {V : Type*} (t : V → V → ℝ) (dest i j : V) :
    adjustedTravelTime t dest i j = detourFactor t dest i j * t i j := by rfl

/-- Guarded lower bound `1 ≤ δ_{ij}` when `0 < t i dest` and `t i dest ≤ t i j + t j dest`. -/
theorem one_le_detourFactor {V : Type*} {t : V → V → ℝ} {dest i j : V}
    (ht_pos : 0 < t i dest) (ht_tri : t i dest ≤ t i j + t j dest) :
    1 ≤ detourFactor t dest i j := by
  rw [detourFactor_def, one_le_div ht_pos]; exact ht_tri

/-- Guarded lower bound `t_{ij} ≤ \bar{t}_{ij}` under positivity, triangle inequality, and
nonnegativity of `t i j`. -/
theorem le_adjustedTravelTime {V : Type*} {t : V → V → ℝ} {dest i j : V}
    (ht_pos : 0 < t i dest) (ht_tri : t i dest ≤ t i j + t j dest) (hij_nonneg : 0 ≤ t i j) :
    t i j ≤ adjustedTravelTime t dest i j := by
  rw [adjustedTravelTime_def]
  exact le_mul_of_one_le_left hij_nonneg (one_le_detourFactor ht_pos ht_tri)

section SampleDetourWitness

attribute [local instance] sampleRoadQuiver

/-- Concrete evaluations on `sampleRoadNetwork`: `δ_{1,3} = 1`, `t̄_{1,3} = 2`,
`δ_{2,1} = 11 / 2`, and `t̄_{2,1} = 77`. -/
theorem sampleRoadNetwork_detourFactor_and_adjustedTravelTime :
    let w := sampleRoadNetwork.roadTime isStronglyConnected_sampleRoadQuiver
    detourFactor w 4 1 3 = 1 ∧ adjustedTravelTime w 4 1 3 = 2 ∧
      detourFactor w 4 2 1 = 11 / 2 ∧ adjustedTravelTime w 4 2 1 = 77 := by
  simp only [detourFactor_def, adjustedTravelTime_def, sampleRoadNetwork_roadTime]; norm_num

end SampleDetourWitness

end DetourFactor

/-! ### Adjusted-time sorting and ordered `β`-nearby pruning -/

section BetaNearbyPruning

/-- Accumulating greedy prefix helper taking elements of `l` from initial weight `acc` while
`acc + w x ≤ bound`. -/
noncomputable def takeWhileWeightLeFrom {Node : Type*} (w : Node → ℕ) (bound : ℝ)
    (acc : ℕ) : List Node → List Node
  | [] => []
  | x :: xs => by
    classical
    exact if ((acc : ℝ) + (w x : ℝ)) ≤ bound then
      x :: takeWhileWeightLeFrom w bound (acc + w x) xs else []

private lemma takeWhileWeightLeFrom_cons_pos {Node : Type*} (w : Node → ℕ) (bound : ℝ)
    (acc : ℕ) {x : Node} (xs : List Node) (h : (acc : ℝ) + (w x : ℝ) ≤ bound) :
    takeWhileWeightLeFrom w bound acc (x :: xs) =
      x :: takeWhileWeightLeFrom w bound (acc + w x) xs := by
  classical
  change (if (acc : ℝ) + (w x : ℝ) ≤ bound then
    x :: takeWhileWeightLeFrom w bound (acc + w x) xs else []) = _
  split_ifs; rfl

private lemma takeWhileWeightLeFrom_cons_neg {Node : Type*} (w : Node → ℕ) (bound : ℝ)
    (acc : ℕ) {x : Node} (xs : List Node) (h : ¬ (acc : ℝ) + (w x : ℝ) ≤ bound) :
    takeWhileWeightLeFrom w bound acc (x :: xs) = [] := by
  classical
  change (if (acc : ℝ) + (w x : ℝ) ≤ bound then
    x :: takeWhileWeightLeFrom w bound (acc + w x) xs else []) = []
  split_ifs; rfl

/-- Ordered greedy prefix of `l` accumulating weight `acc + w x ≤ bound`. -/
noncomputable def takeWhileWeightLe {Node : Type*} (w : Node → ℕ) (bound : ℝ) (l : List Node) :
    List Node :=
  takeWhileWeightLeFrom w bound 0 l

lemma takeWhileWeightLe_def {Node : Type*} (w : Node → ℕ) (bound : ℝ) (l : List Node) :
    takeWhileWeightLe w bound l = takeWhileWeightLeFrom w bound 0 l := by rfl

@[simp] lemma takeWhileWeightLe_nil {Node : Type*} (w : Node → ℕ) (bound : ℝ) :
    takeWhileWeightLe w bound [] = [] := by rfl

private lemma takeWhileWeightLeFrom_isPrefix {Node : Type*} (w : Node → ℕ) (bound : ℝ)
    (acc : ℕ) (l : List Node) : List.IsPrefix (takeWhileWeightLeFrom w bound acc l) l := by
  induction l generalizing acc with
  | nil => exact List.prefix_rfl
  | cons x xs ih =>
    by_cases h : (acc : ℝ) + (w x : ℝ) ≤ bound
    · rw [takeWhileWeightLeFrom_cons_pos w bound acc xs h]
      exact List.cons_prefix_cons.mpr ⟨rfl, ih (acc + w x)⟩
    · rw [takeWhileWeightLeFrom_cons_neg w bound acc xs h]; exact List.nil_prefix

/-- `takeWhileWeightLe w bound l` is always a prefix of `l`. -/
theorem takeWhileWeightLe_isPrefix {Node : Type*} (w : Node → ℕ) (bound : ℝ) (l : List Node) :
    List.IsPrefix (takeWhileWeightLe w bound l) l :=
  takeWhileWeightLeFrom_isPrefix w bound 0 l

private lemma takeWhileWeightLeFrom_sum_le {Node : Type*} (w : Node → ℕ) (bound : ℝ) :
    ∀ (l : List Node) (acc : ℕ), (acc : ℝ) ≤ bound →
      (acc : ℝ) + (((takeWhileWeightLeFrom w bound acc l).map w).sum : ℝ) ≤ bound
  | [], acc, hacc => by simpa [takeWhileWeightLeFrom] using hacc
  | x :: xs, acc, hacc => by
    by_cases h : (acc : ℝ) + (w x : ℝ) ≤ bound
    · rw [takeWhileWeightLeFrom_cons_pos w bound acc xs h, List.map_cons, List.sum_cons,
        Nat.cast_add, ← add_assoc]
      have hcast : ((acc + w x : ℕ) : ℝ) ≤ bound := by simpa [Nat.cast_add] using h
      simpa [Nat.cast_add] using takeWhileWeightLeFrom_sum_le w bound xs (acc + w x) hcast
    · rw [takeWhileWeightLeFrom_cons_neg w bound acc xs h]; simpa using hacc

/-- Whenever `0 ≤ bound`, the total weight of `takeWhileWeightLe w bound l` is at most `bound`. -/
theorem takeWhileWeightLe_sum_le {Node : Type*} (w : Node → ℕ) {bound : ℝ}
    (hb : 0 ≤ bound) (l : List Node) :
    (((takeWhileWeightLe w bound l).map w).sum : ℝ) ≤ bound := by
  simpa [takeWhileWeightLe_def] using takeWhileWeightLeFrom_sum_le w bound l 0 (by simpa using hb)

private lemma takeWhileWeightLeFrom_sublist_of_le {Node : Type*} (w : Node → ℕ)
    {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) :
    ∀ (l : List Node) (acc : ℕ),
      List.Sublist (takeWhileWeightLeFrom w b₁ acc l) (takeWhileWeightLeFrom w b₂ acc l)
  | [], _ => List.Sublist.slnil
  | x :: xs, acc => by
    by_cases h1 : (acc : ℝ) + (w x : ℝ) ≤ b₁
    · rw [takeWhileWeightLeFrom_cons_pos w b₁ acc xs h1,
        takeWhileWeightLeFrom_cons_pos w b₂ acc xs (h1.trans hb)]
      exact (takeWhileWeightLeFrom_sublist_of_le w hb xs (acc + w x)).cons_cons x
    · rw [takeWhileWeightLeFrom_cons_neg w b₁ acc xs h1]; exact List.nil_sublist _

/-- Increasing the weight bound produces a `List.Sublist` super-prefix under `takeWhileWeightLe`. -/
theorem takeWhileWeightLe_subset_of_le {Node : Type*} (w : Node → ℕ) {b₁ b₂ : ℝ}
    (hb : b₁ ≤ b₂) (l : List Node) :
    List.Sublist (takeWhileWeightLe w b₁ l) (takeWhileWeightLe w b₂ l) :=
  takeWhileWeightLeFrom_sublist_of_le w hb l 0

private lemma sum_toFinset_eq_list_map_sum {Node : Type*} [DecidableEq Node]
    (f : Node → ℝ) : ∀ {l : List Node}, l.Nodup → ∑ j ∈ l.toFinset, f j = (l.map f).sum
  | [], _ => by simp
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Finset.sum_insert (by simpa [List.mem_toFinset] using hnd.1),
      List.map_cons, List.sum_cons, sum_toFinset_eq_list_map_sum f hnd.2]

/-- Canonical list of all shareability nodes `Node \ {i}` sorted in ascending order of
`adjustedTravelTime t dest (loc i) (loc j)`, separating road-network vertices `V` (and school
destination `dest : V`) from shareability-network nodes `Node` via `loc : Node → V`. -/
noncomputable def adjustedTimeSortedNeighbors {V Node : Type*} [Fintype Node] [DecidableEq Node]
    (t : V → V → ℝ) (loc : Node → V) (dest : V) (i : Node) : List Node := by
  classical
  exact (Finset.univ.erase i).toList.mergeSort
    (fun u v ↦ decide
      (adjustedTravelTime t dest (loc i) (loc u) ≤ adjustedTravelTime t dest (loc i) (loc v)))

lemma adjustedTimeSortedNeighbors_def {V Node : Type*} [Fintype Node] [DecidableEq Node]
    (t : V → V → ℝ) (loc : Node → V) (dest : V) (i : Node) :
    adjustedTimeSortedNeighbors t loc dest i = (by
      classical
      exact (Finset.univ.erase i).toList.mergeSort
        (fun u v ↦ decide (adjustedTravelTime t dest (loc i) (loc u) ≤
          adjustedTravelTime t dest (loc i) (loc v)))) := by
  rfl

/-- `adjustedTimeSortedNeighbors t loc dest i` contains exactly all shareability nodes `j ≠ i`. -/
@[simp, grind =]
theorem mem_adjustedTimeSortedNeighbors {V Node : Type*} [Fintype Node] [DecidableEq Node]
    (t : V → V → ℝ) (loc : Node → V) (dest : V) (i j : Node) :
    j ∈ adjustedTimeSortedNeighbors t loc dest i ↔ j ≠ i := by
  classical
  rw [adjustedTimeSortedNeighbors_def, List.mem_mergeSort, Finset.mem_toList,
    Finset.mem_erase, and_iff_left (Finset.mem_univ j)]

/-- `adjustedTimeSortedNeighbors t loc dest i` has length `Fintype.card Node - 1`. -/
theorem length_adjustedTimeSortedNeighbors {V Node : Type*} [Fintype Node] [DecidableEq Node]
    (t : V → V → ℝ) (loc : Node → V) (dest : V) (i : Node) :
    (adjustedTimeSortedNeighbors t loc dest i).length = Fintype.card Node - 1 := by
  classical
  rw [adjustedTimeSortedNeighbors_def, List.length_mergeSort, Finset.length_toList,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

/-- `adjustedTimeSortedNeighbors t loc dest i` has no duplicate nodes. -/
theorem nodup_adjustedTimeSortedNeighbors {V Node : Type*} [Fintype Node] [DecidableEq Node]
    (t : V → V → ℝ) (loc : Node → V) (dest : V) (i : Node) :
    (adjustedTimeSortedNeighbors t loc dest i).Nodup := by
  classical
  rw [adjustedTimeSortedNeighbors_def, List.nodup_mergeSort]
  exact Finset.nodup_toList _

/-- `adjustedTimeSortedNeighbors t loc dest i` is sorted in nondecreasing order of
`adjustedTravelTime t dest (loc i) (loc ·)`. -/
theorem pairwise_adjustedTimeSortedNeighbors {V Node : Type*} [Fintype Node] [DecidableEq Node]
    (t : V → V → ℝ) (loc : Node → V) (dest : V) (i : Node) :
    (adjustedTimeSortedNeighbors t loc dest i).Pairwise
      (fun u v ↦
        adjustedTravelTime t dest (loc i) (loc u) ≤ adjustedTravelTime t dest (loc i) (loc v)) := by
  classical
  rw [adjustedTimeSortedNeighbors_def]
  have hpw := List.pairwise_mergeSort
    (le := fun u v ↦ decide
      (adjustedTravelTime t dest (loc i) (loc u) ≤ adjustedTravelTime t dest (loc i) (loc v)))
    (fun a b c hab hbc ↦ decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
    (fun a b ↦ by
      rw [Bool.or_eq_true]
      rcases le_total (adjustedTravelTime t dest (loc i) (loc a))
          (adjustedTravelTime t dest (loc i) (loc b)) with h | h
      · exact Or.inl (decide_eq_true h)
      · exact Or.inr (decide_eq_true h))
    (Finset.univ.erase i).toList
  exact hpw.imp fun h ↦ of_decide_eq_true h

/-- Adjusted nearby nodes for `i` within capacity budget `β * cap`. -/
noncomputable def adjustedNearbyNodes {Node : Type*} (ord : Node → List Node)
    (w : Node → ℕ) (cap : ℕ) (β : ℝ) (i : Node) : Finset Node := by
  classical exact (takeWhileWeightLe w (β * (cap : ℝ)) (ord i)).toFinset

lemma adjustedNearbyNodes_def {Node : Type*} (ord : Node → List Node) (w : Node → ℕ)
    (cap : ℕ) (β : ℝ) (i : Node) :
    adjustedNearbyNodes ord w cap β i =
      (by classical exact (takeWhileWeightLe w (β * (cap : ℝ)) (ord i)).toFinset) := by rfl

@[simp, grind =]
theorem mem_adjustedNearbyNodes {Node : Type*} (ord : Node → List Node) (w : Node → ℕ)
    (cap : ℕ) (β : ℝ) (i j : Node) :
    j ∈ adjustedNearbyNodes ord w cap β i ↔
      j ∈ takeWhileWeightLe w (β * (cap : ℝ)) (ord i) := by
  classical rw [adjustedNearbyNodes_def, List.mem_toFinset]

/-- Increasing `β` monotonically enlarges `adjustedNearbyNodes`. -/
theorem adjustedNearbyNodes_mono_beta {Node : Type*} (ord : Node → List Node) (w : Node → ℕ)
    (cap : ℕ) {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) (i : Node) :
    adjustedNearbyNodes ord w cap β₁ i ⊆ adjustedNearbyNodes ord w cap β₂ i := by
  intro j hj; rw [mem_adjustedNearbyNodes] at hj ⊢
  exact (takeWhileWeightLe_subset_of_le w
    (mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg cap)) (ord i)).subset hj

/-- Weight-sum bound matching `∑_{j=1}^k n(m_j) ≤ β · C` whenever `ord i` has no duplicates and
`0 ≤ β`. -/
theorem adjustedNearbyNodes_sum_le {Node : Type*} (ord : Node → List Node) (w : Node → ℕ)
    (cap : ℕ) {β : ℝ} (hβ : 0 ≤ β) (i : Node) (hnd : (ord i).Nodup) :
    ∑ j ∈ adjustedNearbyNodes ord w cap β i, (w j : ℝ) ≤ β * (cap : ℝ) := by
  classical
  have hnd' : (takeWhileWeightLe w (β * (cap : ℝ)) (ord i)).Nodup :=
    hnd.sublist (takeWhileWeightLe_isPrefix w (β * (cap : ℝ)) (ord i)).sublist
  rw [adjustedNearbyNodes_def, sum_toFinset_eq_list_map_sum (fun j ↦ (w j : ℝ)) hnd']
  have hmap : ((takeWhileWeightLe w (β * (cap : ℝ)) (ord i)).map (fun j ↦ (w j : ℝ))).sum =
      (((takeWhileWeightLe w (β * (cap : ℝ)) (ord i)).map w).sum : ℝ) := by
    rw [Nat.cast_list_sum, List.map_map]; rfl
  rw [hmap]
  exact takeWhileWeightLe_sum_le w (mul_nonneg hβ (Nat.cast_nonneg cap)) (ord i)

/-- Cardinality bound matching `k ≤ β · C` for unit node weights `w = fun _ ↦ 1`. -/
theorem adjustedNearbyNodes_card_le {Node : Type*} (ord : Node → List Node)
    (cap : ℕ) {β : ℝ} (hβ : 0 ≤ β) (i : Node) (hnd : (ord i).Nodup) :
    ((adjustedNearbyNodes ord (fun _ ↦ 1) cap β i).card : ℝ) ≤ β * (cap : ℝ) := by
  have h := adjustedNearbyNodes_sum_le ord (fun _ ↦ 1) cap hβ i hnd
  simpa using h

/-- Adjusted nearby nodes computed directly from the canonical adjusted-travel-time ordering
`adjustedTimeSortedNeighbors t loc dest`. -/
noncomputable def adjustedNearbyNodesOfTime {V Node : Type*} [Fintype Node] [DecidableEq Node]
    (t : V → V → ℝ) (loc : Node → V) (dest : V) (w : Node → ℕ) (cap : ℕ) (β : ℝ) (i : Node) :
    Finset Node :=
  adjustedNearbyNodes (adjustedTimeSortedNeighbors t loc dest) w cap β i

lemma adjustedNearbyNodesOfTime_def {V Node : Type*} [Fintype Node] [DecidableEq Node]
    (t : V → V → ℝ) (loc : Node → V) (dest : V) (w : Node → ℕ) (cap : ℕ) (β : ℝ) (i : Node) :
    adjustedNearbyNodesOfTime t loc dest w cap β i =
      adjustedNearbyNodes (adjustedTimeSortedNeighbors t loc dest) w cap β i := by rfl

/-- Increasing `β` monotonically enlarges `adjustedNearbyNodesOfTime`. -/
theorem adjustedNearbyNodesOfTime_mono_beta {V Node : Type*} [Fintype Node] [DecidableEq Node]
    (t : V → V → ℝ) (loc : Node → V) (dest : V) (w : Node → ℕ) (cap : ℕ) {β₁ β₂ : ℝ}
    (hβ : β₁ ≤ β₂) (i : Node) :
    adjustedNearbyNodesOfTime t loc dest w cap β₁ i ⊆
      adjustedNearbyNodesOfTime t loc dest w cap β₂ i :=
  adjustedNearbyNodes_mono_beta (adjustedTimeSortedNeighbors t loc dest) w cap hβ i

/-- Weight-sum bound for `adjustedNearbyNodesOfTime` whenever `0 ≤ β`. -/
theorem adjustedNearbyNodesOfTime_sum_le {V Node : Type*} [Fintype Node] [DecidableEq Node]
    (t : V → V → ℝ) (loc : Node → V) (dest : V) (w : Node → ℕ) (cap : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (i : Node) :
    ∑ j ∈ adjustedNearbyNodesOfTime t loc dest w cap β i, (w j : ℝ) ≤ β * (cap : ℝ) :=
  adjustedNearbyNodes_sum_le (adjustedTimeSortedNeighbors t loc dest) w cap hβ i
    (nodup_adjustedTimeSortedNeighbors t loc dest i)

/-- Unit-weight cardinality bound for `adjustedNearbyNodesOfTime` whenever `0 ≤ β`. -/
theorem adjustedNearbyNodesOfTime_card_le {V Node : Type*} [Fintype Node] [DecidableEq Node]
    (t : V → V → ℝ) (loc : Node → V) (dest : V) (cap : ℕ) {β : ℝ} (hβ : 0 ≤ β) (i : Node) :
    ((adjustedNearbyNodesOfTime t loc dest (fun _ ↦ 1) cap β i).card : ℝ) ≤ β * (cap : ℝ) :=
  adjustedNearbyNodes_card_le (adjustedTimeSortedNeighbors t loc dest) cap hβ i
    (nodup_adjustedTimeSortedNeighbors t loc dest i)

/-- **Closest-neighbor optimality (`main.tex:767`)**: every node `j` selected in
`adjustedNearbyNodesOfTime` has adjusted travel time at most that of any excluded neighbor
`k ≠ i`. -/
theorem adjustedNearbyNodesOfTime_le_of_notMem {V Node : Type*} [Fintype Node] [DecidableEq Node]
    (t : V → V → ℝ) (loc : Node → V) (dest : V) (w : Node → ℕ) (cap : ℕ) (β : ℝ) {i j k : Node}
    (hj : j ∈ adjustedNearbyNodesOfTime t loc dest w cap β i)
    (hk : k ∉ adjustedNearbyNodesOfTime t loc dest w cap β i) (hki : k ≠ i) :
    adjustedTravelTime t dest (loc i) (loc j) ≤ adjustedTravelTime t dest (loc i) (loc k) := by
  let l := adjustedTimeSortedNeighbors t loc dest i
  let p := takeWhileWeightLe w (β * (cap : ℝ)) l
  obtain ⟨suf, hsuf⟩ := takeWhileWeightLe_isPrefix w (β * (cap : ℝ)) l
  have hjp : j ∈ p := by simpa [p, adjustedNearbyNodesOfTime_def] using hj
  have hkp : k ∉ p := by simpa [p, adjustedNearbyNodesOfTime_def] using hk
  have hkl : k ∈ l := (mem_adjustedTimeSortedNeighbors t loc dest i k).mpr hki
  have hksuf : k ∈ suf := by
    rw [← hsuf, List.mem_append] at hkl
    exact hkl.resolve_left hkp
  have hpw := pairwise_adjustedTimeSortedNeighbors t loc dest i
  change l.Pairwise _ at hpw
  rw [← hsuf, List.pairwise_append] at hpw
  exact hpw.2.2 j hjp k hksuf

/-- Adjusted nearby bus stops (`main.tex:768`) on a node-compressed stop set `selectedStops`
weighted by stop occupancies `assignedStudentCount assign`. -/
noncomputable def stopAdjustedNearbyNodes {V Student Bus AltMode : Type*} [Quiver V] [Finite V]
    [∀ u v : V, Finite (u ⟶ v)] [Fintype Student] [DecidableEq V]
    (inst : SbrpInstance V Student Bus AltMode) (hconn : Quiver.IsStronglyConnected V)
    (selectedStops : Finset V) (assign : Student → V) (β : ℝ)
    (i : selectedStops) : Finset selectedStops :=
  adjustedNearbyNodesOfTime (inst.road.roadTime hconn) Subtype.val inst.school
    (fun m ↦ assignedStudentCount assign m.1) inst.capacity β i

/-- Increasing `β` monotonically enlarges `stopAdjustedNearbyNodes`. -/
theorem stopAdjustedNearbyNodes_mono_beta {V Student Bus AltMode : Type*} [Quiver V] [Finite V]
    [∀ u v : V, Finite (u ⟶ v)] [Fintype Student] [DecidableEq V]
    (inst : SbrpInstance V Student Bus AltMode) (hconn : Quiver.IsStronglyConnected V)
    (selectedStops : Finset V) (assign : Student → V) {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂)
    (i : selectedStops) :
    stopAdjustedNearbyNodes inst hconn selectedStops assign β₁ i ⊆
      stopAdjustedNearbyNodes inst hconn selectedStops assign β₂ i :=
  adjustedNearbyNodesOfTime_mono_beta (inst.road.roadTime hconn) Subtype.val inst.school
    (fun m ↦ assignedStudentCount assign m.1) inst.capacity hβ i

/-- **Stop-weighted `β`-nearby bound (`main.tex:768`)**: the total assigned student occupancy
across `stopAdjustedNearbyNodes` satisfies `∑_{j=1}^k n(m_j) ≤ β · C`. -/
theorem stopAdjustedNearbyNodes_sum_le {V Student Bus AltMode : Type*} [Quiver V] [Finite V]
    [∀ u v : V, Finite (u ⟶ v)] [Fintype Student] [DecidableEq V]
    (inst : SbrpInstance V Student Bus AltMode) (hconn : Quiver.IsStronglyConnected V)
    (selectedStops : Finset V) (assign : Student → V) {β : ℝ} (hβ : 0 ≤ β)
    (i : selectedStops) :
    ∑ m ∈ stopAdjustedNearbyNodes inst hconn selectedStops assign β i,
      (assignedStudentCount assign m.1 : ℝ) ≤ β * (inst.capacity : ℝ) :=
  adjustedNearbyNodesOfTime_sum_le (inst.road.roadTime hconn) Subtype.val inst.school
    (fun m ↦ assignedStudentCount assign m.1) inst.capacity hβ i

/-- Edge-compressed undirected shareability graph using the symmetric-intersection convention:
retains undirected edge `(i, j)` of `G` when both `i ∈ nearby j` and `j ∈ nearby i`. -/
def edgeCompressedGraph {Node : Type*} (G : SimpleGraph Node)
    (nearby : Node → Finset Node) : SimpleGraph Node where
  Adj i j := G.Adj i j ∧ i ∈ nearby j ∧ j ∈ nearby i
  symm := ⟨fun _ _ h ↦ ⟨(G.adj_comm _ _).mp h.1, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

lemma edgeCompressedGraph_adj_def {Node : Type*} (G : SimpleGraph Node)
    (nearby : Node → Finset Node) (i j : Node) :
    (edgeCompressedGraph G nearby).Adj i j = (G.Adj i j ∧ i ∈ nearby j ∧ j ∈ nearby i) := by rfl

@[simp, grind =]
lemma edgeCompressedGraph_adj {Node : Type*} (G : SimpleGraph Node)
    (nearby : Node → Finset Node) (i j : Node) :
    (edgeCompressedGraph G nearby).Adj i j ↔ G.Adj i j ∧ i ∈ nearby j ∧ j ∈ nearby i := by rfl

/-- Edge compression produces a subgraph of the original shareability graph `G`. -/
theorem edgeCompressedGraph_le {Node : Type*} (G : SimpleGraph Node)
    (nearby : Node → Finset Node) : edgeCompressedGraph G nearby ≤ G :=
  fun _ _ h ↦ h.1

/-- Enlarging `nearby` monotonically enlarges `edgeCompressedGraph`. -/
theorem edgeCompressedGraph_mono {Node : Type*} (G : SimpleGraph Node)
    {nearby₁ nearby₂ : Node → Finset Node} (hsub : ∀ i, nearby₁ i ⊆ nearby₂ i) :
    edgeCompressedGraph G nearby₁ ≤ edgeCompressedGraph G nearby₂ :=
  fun _ _ h ↦ ⟨h.1, hsub _ h.2.1, hsub _ h.2.2⟩

/-- Decreasing `β` shrinks `edgeCompressedGraph` monotonically. -/
theorem edgeCompressedGraph_mono_beta {Node : Type*} (G : SimpleGraph Node)
    (ord : Node → List Node) (w : Node → ℕ) (cap : ℕ) {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    edgeCompressedGraph G (adjustedNearbyNodes ord w cap β₁) ≤
      edgeCompressedGraph G (adjustedNearbyNodes ord w cap β₂) :=
  edgeCompressedGraph_mono G fun i ↦ adjustedNearbyNodes_mono_beta ord w cap hβ i

end BetaNearbyPruning

/-! ### `γ`-Quasi-clique process (Algorithm 2) and Note 4 -/

section QuasiClique

variable {Student : Type*}

/-- Number of nodes `s' ∈ τ` that are **not** adjacent to `s` in `G`. -/
noncomputable def nonAdjCount (G : SimpleGraph Student) (τ : Finset Student) (s : Student) : ℕ := by
  classical exact (τ.filter fun s' ↦ ¬ G.Adj s s').card

lemma nonAdjCount_def (G : SimpleGraph Student) (τ : Finset Student) (s : Student) :
    nonAdjCount G τ s = (by classical exact (τ.filter fun s' ↦ ¬ G.Adj s s').card) := by rfl

/-- Number of nodes `s' ∈ τ` that are adjacent to `s` in `G`. -/
noncomputable def adjCount (G : SimpleGraph Student) (τ : Finset Student) (s : Student) : ℕ := by
  classical exact (τ.filter fun s' ↦ G.Adj s s').card

lemma adjCount_def (G : SimpleGraph Student) (τ : Finset Student) (s : Student) :
    adjCount G τ s = (by classical exact (τ.filter fun s' ↦ G.Adj s s').card) := by rfl

/-- Adjacent and non-adjacent vertices in `τ` partition `τ`. -/
theorem adjCount_add_nonAdjCount_eq_card (G : SimpleGraph Student) (τ : Finset Student)
    (s : Student) : adjCount G τ s + nonAdjCount G τ s = τ.card := by
  classical
  rw [adjCount_def, nonAdjCount_def, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib, Finset.sum_congr rfl fun x _ ↦
      show (if G.Adj s x then 1 else 0) + (if ¬ G.Adj s x then 1 else 0) = 1 from by
        by_cases h : G.Adj s x <;> simp [h]]
  simp

/-- Zero non-adjacent vertices in `τ` holds iff `s` is adjacent to every vertex of `τ`. -/
theorem nonAdjCount_eq_zero_iff (G : SimpleGraph Student) (τ : Finset Student) (s : Student) :
    nonAdjCount G τ s = 0 ↔ ∀ s' ∈ τ, G.Adj s s' := by
  classical rw [nonAdjCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp

/-- Enlarging the graph `G₁ ≤ G₂` monotonically increases `adjCount`. -/
theorem adjCount_mono_graph {G₁ G₂ : SimpleGraph Student} (hG : G₁ ≤ G₂)
    (τ : Finset Student) (s : Student) : adjCount G₁ τ s ≤ adjCount G₂ τ s := by
  classical
  rw [adjCount_def, adjCount_def]
  exact Finset.card_le_card fun s' hs' ↦ by
    rw [Finset.mem_filter] at hs' ⊢; exact ⟨hs'.1, hG hs'.2⟩

/-- Missing-edge `γ`-quasi-clique check accepting when `nonAdjCount G τ s ≤ γ * |τ|`. -/
noncomputable def quasiCliqueProcess (G : SimpleGraph Student) (τ : Finset Student)
    (s : Student) (γ : ℝ) : Bool := by
  classical exact decide ((nonAdjCount G τ s : ℝ) ≤ γ * (τ.card : ℝ))

lemma quasiCliqueProcess_def (G : SimpleGraph Student) (τ : Finset Student) (s : Student)
    (γ : ℝ) : quasiCliqueProcess G τ s γ =
      (by classical exact decide ((nonAdjCount G τ s : ℝ) ≤ γ * (τ.card : ℝ))) := by rfl

/-- Adjacent-proportion `γ`-quasi-clique check accepting when `γ * |τ| ≤ adjCount G τ s`. -/
noncomputable def isQuasiCliqueStepProse (G : SimpleGraph Student) (τ : Finset Student)
    (s : Student) (γ : ℝ) : Bool := by
  classical exact decide (γ * (τ.card : ℝ) ≤ (adjCount G τ s : ℝ))

lemma isQuasiCliqueStepProse_def (G : SimpleGraph Student) (τ : Finset Student) (s : Student)
    (γ : ℝ) : isQuasiCliqueStepProse G τ s γ =
      (by classical exact decide (γ * (τ.card : ℝ) ≤ (adjCount G τ s : ℝ))) := by rfl

@[simp, grind =]
theorem isQuasiCliqueStepProse_eq_true_iff (G : SimpleGraph Student) (τ : Finset Student)
    (s : Student) (γ : ℝ) :
    isQuasiCliqueStepProse G τ s γ = true ↔ γ * (τ.card : ℝ) ≤ (adjCount G τ s : ℝ) := by
  classical rw [isQuasiCliqueStepProse_def, decide_eq_true_iff]

/-- `quasiCliqueProcess` returns `true` iff `(1 - γ) * |τ| ≤ adjCount G τ s`. -/
@[simp, grind =]
theorem quasiCliqueProcess_eq_true_iff (G : SimpleGraph Student) (τ : Finset Student)
    (s : Student) (γ : ℝ) :
    quasiCliqueProcess G τ s γ = true ↔ (1 - γ) * (τ.card : ℝ) ≤ (adjCount G τ s : ℝ) := by
  classical
  rw [quasiCliqueProcess_def, decide_eq_true_iff]
  have hsum : (adjCount G τ s : ℝ) + (nonAdjCount G τ s : ℝ) = (τ.card : ℝ) := by
    exact_mod_cast adjCount_add_nonAdjCount_eq_card G τ s
  constructor <;> intro h <;> linarith

/-- `quasiCliqueProcess` at parameter `γ` coincides with `isQuasiCliqueStepProse` at `1 - γ`. -/
theorem quasiCliqueProcess_eq_isQuasiCliqueStepProse_one_sub (G : SimpleGraph Student)
    (τ : Finset Student) (s : Student) (γ : ℝ) :
    quasiCliqueProcess G τ s γ = isQuasiCliqueStepProse G τ s (1 - γ) := by
  rw [Bool.eq_iff_iff, quasiCliqueProcess_eq_true_iff, isQuasiCliqueStepProse_eq_true_iff]

/-- Increasing `γ` relaxes `quasiCliqueProcess` monotonically. -/
theorem quasiCliqueProcess_mono (G : SimpleGraph Student) (τ : Finset Student) (s : Student)
    {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) (h : quasiCliqueProcess G τ s γ₁ = true) :
    quasiCliqueProcess G τ s γ₂ = true := by
  rw [quasiCliqueProcess_eq_true_iff] at h ⊢
  exact (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg τ.card)).trans h

/-- Enlarging the graph `G₁ ≤ G₂` preserves `quasiCliqueProcess`. -/
theorem quasiCliqueProcess_mono_graph {G₁ G₂ : SimpleGraph Student} (hG : G₁ ≤ G₂)
    (τ : Finset Student) (s : Student) (γ : ℝ) (h : quasiCliqueProcess G₁ τ s γ = true) :
    quasiCliqueProcess G₂ τ s γ = true := by
  rw [quasiCliqueProcess_eq_true_iff] at h ⊢
  exact h.trans (Nat.cast_le.mpr (adjCount_mono_graph hG τ s))

/-- At `γ = 0`, `quasiCliqueProcess` reduces to exact `cliqueCheck G τ s`. -/
theorem quasiCliqueProcess_zero_iff (G : SimpleGraph Student) (τ : Finset Student) (s : Student) :
    quasiCliqueProcess G τ s 0 = true ↔ cliqueCheck G τ s := by
  classical
  rw [quasiCliqueProcess_def, decide_eq_true_iff, zero_mul, cliqueCheck_iff,
    ← nonAdjCount_eq_zero_iff]
  exact ⟨fun h ↦ Nat.eq_zero_of_le_zero (by exact_mod_cast h), fun h0 ↦ by simp [h0]⟩

/-- Separating witness on the `Fin 3` path `1—0—2`: `quasiCliqueProcess` and
`isQuasiCliqueStepProse` disagree at both `γ = 0` and `γ = 1 / 4`. -/
theorem exists_quasiCliqueProcess_ne_isQuasiCliqueStepProse :
    ∃ (G : SimpleGraph (Fin 3)) (τ : Finset (Fin 3)) (s : Fin 3),
      s ∉ τ ∧ (∀ a ∈ τ, ∀ b ∈ τ, a ≠ b → G.Adj a b) ∧
      quasiCliqueProcess G τ s 0 = false ∧ isQuasiCliqueStepProse G τ s 0 = true ∧
      quasiCliqueProcess G τ s (1 / 4) = false ∧ isQuasiCliqueStepProse G τ s (1 / 4) = true ∧
      quasiCliqueProcess G τ s 0 ≠ isQuasiCliqueStepProse G τ s 0 ∧
      quasiCliqueProcess G τ s (1 / 4) ≠ isQuasiCliqueStepProse G τ s (1 / 4) := by
  let G : SimpleGraph (Fin 3) :=
    { Adj := fun a b ↦ (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ ((a = 1 ∨ a = 2) ∧ b = 0)
      symm := ⟨fun _ _ h ↦ by tauto⟩, loopless := ⟨fun a h ↦ by fin_cases a <;> simp at h⟩ }
  let τ : Finset (Fin 3) := {0, 1}
  have hcard : τ.card = 2 := by decide
  have hadj : adjCount G τ 2 = 1 := by
    classical rw [adjCount_def, ← Finset.card_singleton (0 : Fin 3)]
    congr 1; ext x; fin_cases x <;> simp [τ, G]
  have hq0 : quasiCliqueProcess G τ 2 0 = false := by
    rw [Bool.eq_false_iff, ne_eq, quasiCliqueProcess_eq_true_iff, hcard, hadj]; norm_num
  have hp0 : isQuasiCliqueStepProse G τ 2 0 = true := by
    rw [isQuasiCliqueStepProse_eq_true_iff, hcard, hadj]; norm_num
  have hq14 : quasiCliqueProcess G τ 2 (1 / 4) = false := by
    rw [Bool.eq_false_iff, ne_eq, quasiCliqueProcess_eq_true_iff, hcard, hadj]; norm_num
  have hp14 : isQuasiCliqueStepProse G τ 2 (1 / 4) = true := by
    rw [isQuasiCliqueStepProse_eq_true_iff, hcard, hadj]; norm_num
  refine ⟨G, τ, 2, by decide, fun a ha b hb hne ↦ ?_, hq0, hp0, hq14, hp14,
    by rw [hq0, hp0]; decide, by rw [hq14, hp14]; decide⟩
  fin_cases a <;> fin_cases b <;> simp [τ, G] at ha hb hne ⊢

end QuasiClique

/-! ### End-to-end pipeline integration and `(β, γ)` sensitivity monotonicity -/

section PipelineIntegration

variable {Student : Type*} [Fintype Student] [DecidableEq Student]

/-- Candidate bus trips generated by level-wise expansion using `quasiCliqueProcess` as the
candidate-step filter. -/
noncomputable def quasiCliqueBusTrips (G : SimpleGraph Student) (tMax : ℝ) (cap : ℕ)
    (timeSolver : Finset Student → ℝ) (γ : ℝ) : Finset (Finset Student) :=
  busTripGenerationWith (fun τ s ↦ quasiCliqueProcess G τ s γ = true) tMax cap timeSolver

lemma quasiCliqueBusTrips_def (G : SimpleGraph Student) (tMax : ℝ) (cap : ℕ)
    (timeSolver : Finset Student → ℝ) (γ : ℝ) :
    quasiCliqueBusTrips G tMax cap timeSolver γ =
      busTripGenerationWith (fun τ s ↦ quasiCliqueProcess G τ s γ = true) tMax cap timeSolver := by
  rfl

/-- At `γ = 0`, `quasiCliqueBusTrips` coincides exactly with `busTripGenerationRepaired`. -/
@[simp]
theorem quasiCliqueBusTrips_zero (G : SimpleGraph Student) (tMax : ℝ) (cap : ℕ)
    (timeSolver : Finset Student → ℝ) :
    quasiCliqueBusTrips G tMax cap timeSolver 0 =
      busTripGenerationRepaired G tMax cap timeSolver := by
  rw [quasiCliqueBusTrips_def, busTripGenerationRepaired_def]
  have hfn : (fun τ s ↦ quasiCliqueProcess G τ s 0 = true) = cliqueCheck G := by
    funext τ s; exact propext (quasiCliqueProcess_zero_iff G τ s)
  rw [hfn]

/-- Enlarging the shareability graph `G₁ ≤ G₂` monotonically enlarges `quasiCliqueBusTrips`. -/
theorem quasiCliqueBusTrips_mono_graph {G₁ G₂ : SimpleGraph Student} (hG : G₁ ≤ G₂)
    (tMax : ℝ) (cap : ℕ) (timeSolver : Finset Student → ℝ) (γ : ℝ) :
    quasiCliqueBusTrips G₁ tMax cap timeSolver γ ⊆
      quasiCliqueBusTrips G₂ tMax cap timeSolver γ :=
  busTripGenerationWith_subset_of_imp
    (fun τ s h ↦ quasiCliqueProcess_mono_graph hG τ s γ h) tMax cap timeSolver

/-- Cardinality monotonicity of `quasiCliqueBusTrips` in the shareability graph `G`. -/
theorem card_quasiCliqueBusTrips_mono_graph {G₁ G₂ : SimpleGraph Student} (hG : G₁ ≤ G₂)
    (tMax : ℝ) (cap : ℕ) (timeSolver : Finset Student → ℝ) (γ : ℝ) :
    (quasiCliqueBusTrips G₁ tMax cap timeSolver γ).card ≤
      (quasiCliqueBusTrips G₂ tMax cap timeSolver γ).card :=
  Finset.card_le_card (quasiCliqueBusTrips_mono_graph hG tMax cap timeSolver γ)

/-- Increasing `γ` monotonically enlarges `quasiCliqueBusTrips`. -/
theorem quasiCliqueBusTrips_mono_gamma (G : SimpleGraph Student) (tMax : ℝ) (cap : ℕ)
    (timeSolver : Finset Student → ℝ) {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) :
    quasiCliqueBusTrips G tMax cap timeSolver γ₁ ⊆
      quasiCliqueBusTrips G tMax cap timeSolver γ₂ :=
  busTripGenerationWith_subset_of_imp
    (fun τ s h ↦ quasiCliqueProcess_mono G τ s hγ h) tMax cap timeSolver

/-- Cardinality monotonicity of `quasiCliqueBusTrips` in the relaxation parameter `γ`. -/
theorem card_quasiCliqueBusTrips_mono_gamma (G : SimpleGraph Student) (tMax : ℝ) (cap : ℕ)
    (timeSolver : Finset Student → ℝ) {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) :
    (quasiCliqueBusTrips G tMax cap timeSolver γ₁).card ≤
      (quasiCliqueBusTrips G tMax cap timeSolver γ₂).card :=
  Finset.card_le_card (quasiCliqueBusTrips_mono_gamma G tMax cap timeSolver hγ)

/-- Increasing `β` monotonically enlarges `quasiCliqueBusTrips` on the edge-compressed graph. -/
theorem quasiCliqueBusTrips_edgeCompressed_mono_beta (G : SimpleGraph Student)
    (ord : Student → List Student) (w : Student → ℕ) (wCap : ℕ) {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂)
    (tMax : ℝ) (cap : ℕ) (timeSolver : Finset Student → ℝ) (γ : ℝ) :
    quasiCliqueBusTrips (edgeCompressedGraph G (adjustedNearbyNodes ord w wCap β₁))
        tMax cap timeSolver γ ⊆
      quasiCliqueBusTrips (edgeCompressedGraph G (adjustedNearbyNodes ord w wCap β₂))
        tMax cap timeSolver γ :=
  quasiCliqueBusTrips_mono_graph (edgeCompressedGraph_mono_beta G ord w wCap hβ)
    tMax cap timeSolver γ

/-- Cardinality monotonicity of `quasiCliqueBusTrips` on `edgeCompressedGraph` in `β`. -/
theorem card_quasiCliqueBusTrips_edgeCompressed_mono_beta (G : SimpleGraph Student)
    (ord : Student → List Student) (w : Student → ℕ) (wCap : ℕ) {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂)
    (tMax : ℝ) (cap : ℕ) (timeSolver : Finset Student → ℝ) (γ : ℝ) :
    (quasiCliqueBusTrips (edgeCompressedGraph G (adjustedNearbyNodes ord w wCap β₁))
        tMax cap timeSolver γ).card ≤
      (quasiCliqueBusTrips (edgeCompressedGraph G (adjustedNearbyNodes ord w wCap β₂))
        tMax cap timeSolver γ).card :=
  Finset.card_le_card
    (quasiCliqueBusTrips_edgeCompressed_mono_beta G ord w wCap hβ tMax cap timeSolver γ)

section RestrictedCoverCost

variable {V Bus AltMode : Type*} [Quiver V] [Finite V] [∀ u v : V, Finite (u ⟶ v)]
variable (inst : SbrpInstance V Student Bus AltMode) (hconn : Quiver.IsStronglyConnected V)

/-- Soundness of `quasiCliqueBusTrips`: with the exact open-route solver `busTripTime inst hconn`,
every generated trip lies in `feasibleBusTrips inst hconn` for arbitrary `G` and `γ`. -/
theorem quasiCliqueBusTrips_subset_feasibleBusTrips (G : SimpleGraph Student) (γ : ℝ) :
    quasiCliqueBusTrips G inst.maxTravelTime inst.capacity (busTripTime inst hconn) γ ⊆
      feasibleBusTrips inst hconn := by
  intro P hP
  rw [mem_feasibleBusTrips, isBusTripFeasible_iff]
  exact busTripGenerationWith_sound hP

/-- Edge-compressed shareability graph on an `SbrpInstance`, pruning `shareabilityGraph inst hconn`
by `adjustedNearbyNodesOfTime` using `inst.road.roadTime hconn`, `inst.studentLoc`, `inst.school`,
unit student weights `fun _ ↦ 1`, bus capacity `inst.capacity`, and pruning parameter `β`. -/
noncomputable def sbrpEdgeCompressedGraph (β : ℝ) : SimpleGraph Student :=
  edgeCompressedGraph (shareabilityGraph inst hconn)
    (adjustedNearbyNodesOfTime (inst.road.roadTime hconn) inst.studentLoc inst.school
      (fun _ ↦ 1) inst.capacity β)

lemma sbrpEdgeCompressedGraph_def (β : ℝ) :
    sbrpEdgeCompressedGraph inst hconn β =
      edgeCompressedGraph (shareabilityGraph inst hconn)
        (adjustedNearbyNodesOfTime (inst.road.roadTime hconn) inst.studentLoc inst.school
          (fun _ ↦ 1) inst.capacity β) := by rfl

/-- Edge compression on an `SbrpInstance` produces a subgraph of `shareabilityGraph inst hconn`. -/
theorem sbrpEdgeCompressedGraph_le_shareabilityGraph (β : ℝ) :
    sbrpEdgeCompressedGraph inst hconn β ≤ shareabilityGraph inst hconn :=
  edgeCompressedGraph_le _ _

/-- Increasing `β` monotonically enlarges `sbrpEdgeCompressedGraph`. -/
theorem sbrpEdgeCompressedGraph_mono_beta {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    sbrpEdgeCompressedGraph inst hconn β₁ ≤ sbrpEdgeCompressedGraph inst hconn β₂ :=
  edgeCompressedGraph_mono_beta _ _ _ _ hβ

/-- Increasing `β` monotonically enlarges `quasiCliqueBusTrips` on `sbrpEdgeCompressedGraph`. -/
theorem quasiCliqueBusTrips_sbrpEdgeCompressed_mono_beta {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) (γ : ℝ) :
    quasiCliqueBusTrips (sbrpEdgeCompressedGraph inst hconn β₁)
        inst.maxTravelTime inst.capacity (busTripTime inst hconn) γ ⊆
      quasiCliqueBusTrips (sbrpEdgeCompressedGraph inst hconn β₂)
        inst.maxTravelTime inst.capacity (busTripTime inst hconn) γ :=
  quasiCliqueBusTrips_edgeCompressed_mono_beta _ _ _ _ hβ _ _ _ γ

/-- Cardinality monotonicity of `quasiCliqueBusTrips` on `sbrpEdgeCompressedGraph` in `β`. -/
theorem card_quasiCliqueBusTrips_sbrpEdgeCompressed_mono_beta {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) (γ : ℝ) :
    (quasiCliqueBusTrips (sbrpEdgeCompressedGraph inst hconn β₁)
        inst.maxTravelTime inst.capacity (busTripTime inst hconn) γ).card ≤
      (quasiCliqueBusTrips (sbrpEdgeCompressedGraph inst hconn β₂)
        inst.maxTravelTime inst.capacity (busTripTime inst hconn) γ).card :=
  Finset.card_le_card (quasiCliqueBusTrips_sbrpEdgeCompressed_mono_beta inst hconn hβ γ)

variable [Fintype AltMode]

/-- Compressing the candidate bus-trip set via `quasiCliqueBusTrips` can never improve upon the
uncompressed optimal multi-modal cover cost `optMultiModalCoverCost`. -/
theorem optMultiModalCoverCost_le_optRestrictedCoverCost_quasiClique
    (G : SimpleGraph Student) (γ : ℝ) :
    optMultiModalCoverCost inst hconn ≤
      optRestrictedCoverCost inst hconn
        (quasiCliqueBusTrips G inst.maxTravelTime inst.capacity (busTripTime inst hconn) γ) :=
  optRestrictedCoverCost_anti inst hconn
    (quasiCliqueBusTrips_subset_feasibleBusTrips inst hconn G γ)

/-- Increasing `γ` weakly decreases the restricted WSCP optimal cost. -/
theorem optRestrictedCoverCost_quasiClique_anti_gamma (G : SimpleGraph Student)
    {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) :
    optRestrictedCoverCost inst hconn
        (quasiCliqueBusTrips G inst.maxTravelTime inst.capacity (busTripTime inst hconn) γ₂) ≤
      optRestrictedCoverCost inst hconn
        (quasiCliqueBusTrips G inst.maxTravelTime inst.capacity (busTripTime inst hconn) γ₁) :=
  optRestrictedCoverCost_anti inst hconn
    (quasiCliqueBusTrips_mono_gamma G inst.maxTravelTime inst.capacity (busTripTime inst hconn) hγ)

/-- Increasing `β` weakly decreases the restricted WSCP optimal cost on the edge-compressed
shareability graph. -/
theorem optRestrictedCoverCost_edgeCompressed_anti_beta (G : SimpleGraph Student)
    (ord : Student → List Student) (w : Student → ℕ) (wCap : ℕ) {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂)
    (γ : ℝ) :
    optRestrictedCoverCost inst hconn
        (quasiCliqueBusTrips (edgeCompressedGraph G (adjustedNearbyNodes ord w wCap β₂))
          inst.maxTravelTime inst.capacity (busTripTime inst hconn) γ) ≤
      optRestrictedCoverCost inst hconn
        (quasiCliqueBusTrips (edgeCompressedGraph G (adjustedNearbyNodes ord w wCap β₁))
          inst.maxTravelTime inst.capacity (busTripTime inst hconn) γ) :=
  optRestrictedCoverCost_anti inst hconn
    (quasiCliqueBusTrips_edgeCompressed_mono_beta G ord w wCap hβ
      inst.maxTravelTime inst.capacity (busTripTime inst hconn) γ)

/-- Increasing `β` weakly decreases the restricted WSCP optimal cost on
`sbrpEdgeCompressedGraph`. -/
theorem optRestrictedCoverCost_sbrpEdgeCompressed_anti_beta {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) (γ : ℝ) :
    optRestrictedCoverCost inst hconn
        (quasiCliqueBusTrips (sbrpEdgeCompressedGraph inst hconn β₂)
          inst.maxTravelTime inst.capacity (busTripTime inst hconn) γ) ≤
      optRestrictedCoverCost inst hconn
        (quasiCliqueBusTrips (sbrpEdgeCompressedGraph inst hconn β₁)
          inst.maxTravelTime inst.capacity (busTripTime inst hconn) γ) :=
  optRestrictedCoverCost_edgeCompressed_anti_beta inst hconn _ _ _ _ hβ γ

end RestrictedCoverCost

end PipelineIntegration

section SampleEdgePruningWitness

attribute [local instance] sampleRoadQuiver

private lemma takeWhileWeightLeFrom_eq_self {Node : Type*} (w : Node → ℕ) (bound : ℝ) :
    ∀ (l : List Node) (acc : ℕ), (acc : ℝ) + ((l.map w).sum : ℝ) ≤ bound →
      takeWhileWeightLeFrom w bound acc l = l
  | [], _, _ => rfl
  | x :: xs, acc, h => by
    have h1 : (acc : ℝ) + (w x : ℝ) ≤ bound := by
      have hnonneg : (0 : ℝ) ≤ ((xs.map w).sum : ℝ) := Nat.cast_nonneg _
      simp only [List.map_cons, List.sum_cons, Nat.cast_add] at h
      linarith
    rw [takeWhileWeightLeFrom_cons_pos w bound acc xs h1]
    congr 1
    apply takeWhileWeightLeFrom_eq_self w bound xs (acc + w x)
    simp only [List.map_cons, List.sum_cons, Nat.cast_add] at h ⊢
    linarith

/-- Four-student `SbrpInstance` on the strongly connected five-vertex `sampleRoadNetwork`
(`0` = depot, `4` = school, students at vertices `1, 3, 2, 2`, `capacity = 2`,
`maxTravelTime = 8`), witnessing strict edge pruning under `sbrpEdgeCompressedGraph`. -/
def edgePruneSbrpInstance : SbrpInstance (Fin 5) (Fin 4) (Fin 2) (Fin 1) where
  road := sampleRoadNetwork
  studentLoc
    | 0 => 1
    | 1 => 3
    | 2 => 2
    | 3 => 2
  stops := {3}
  depot := 0
  school := 4
  capacity := 2
  maxTravelTime := 8
  stopDelay _ := 0
  stopDelay_nonneg _ := le_rfl
  maxWalkDist _ := 1
  busFixedCost := 10
  busPerMileCost := 1
  altPerMileCost _ := 100

/-- Concrete strict-pruning witness on `edgePruneSbrpInstance`: with `1 < 5 / 4 < 2`, the feasible
shareability edge `{0, 2}` is retained at `β₂ = 2` and pruned at `β₁ = 5 / 4`, yielding a strict
subgraph inclusion `sbrpEdgeCompressedGraph ... (5 / 4) < sbrpEdgeCompressedGraph ... 2`. -/
theorem exists_sbrpEdgeCompressedGraph_strict_pruning :
    ∃ (β₁ β₂ : ℝ) (i j : Fin 4),
      1 < β₁ ∧ β₁ < β₂ ∧
      (shareabilityGraph edgePruneSbrpInstance isStronglyConnected_sampleRoadQuiver).Adj i j ∧
      (sbrpEdgeCompressedGraph edgePruneSbrpInstance
        isStronglyConnected_sampleRoadQuiver β₂).Adj i j ∧
      ¬ (sbrpEdgeCompressedGraph edgePruneSbrpInstance
        isStronglyConnected_sampleRoadQuiver β₁).Adj i j ∧
      sbrpEdgeCompressedGraph edgePruneSbrpInstance isStronglyConnected_sampleRoadQuiver β₁ <
        sbrpEdgeCompressedGraph edgePruneSbrpInstance isStronglyConnected_sampleRoadQuiver β₂ := by
  let inst := edgePruneSbrpInstance
  let hconn := isStronglyConnected_sampleRoadQuiver
  let t := inst.road.roadTime hconn
  have hshare : (shareabilityGraph inst hconn).Adj (0 : Fin 4) 2 := by
    rw [shareabilityGraph_adj]
    refine ⟨by decide, Finset.insert_nonempty _ _, ?_, by decide⟩
    rw [busTripTime_def, busTripDelay_eq_zero inst fun _ _ ↦ rfl, add_zero]
    have hperm : ([0, 2] : List (Fin 4)).Perm ({0, 2} : Finset (Fin 4)).toList := by
      have hnd : ([0, 2] : List (Fin 4)).Nodup := by decide
      refine (List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)).mpr fun x ↦ ?_
      fin_cases x <;> simp
    have hle := minOpenRouteCost_le_openRouteCost t inst.studentLoc inst.school hperm
    have hval : openRouteCost t inst.school (([0, 2] : List (Fin 4)).map inst.studentLoc) = 8 := by
      simp [t, inst, edgePruneSbrpInstance, sampleRoadNetwork_roadTime]
      norm_num
    exact hle.trans_eq hval
  have hfull : ∀ i j : Fin 4, j ≠ i →
      j ∈ adjustedNearbyNodesOfTime t inst.studentLoc inst.school
        (fun _ ↦ 1) inst.capacity 2 i := by
    intro i j hji
    rw [adjustedNearbyNodesOfTime_def, mem_adjustedNearbyNodes, takeWhileWeightLe_def]
    have hsum : ((0 : ℕ) : ℝ) +
        (((adjustedTimeSortedNeighbors t inst.studentLoc inst.school i).map
          (fun _ ↦ (1 : ℕ))).sum : ℝ) ≤ (2 : ℝ) * (inst.capacity : ℝ) := by
      have hmap : ((adjustedTimeSortedNeighbors t inst.studentLoc inst.school i).map
          (fun _ ↦ (1 : ℕ))).sum =
          (adjustedTimeSortedNeighbors t inst.studentLoc inst.school i).length := by
        simp
      rw [hmap, length_adjustedTimeSortedNeighbors]
      simp [inst, edgePruneSbrpInstance]
      norm_num
    rw [takeWhileWeightLeFrom_eq_self (fun _ ↦ 1) _ _ 0 hsum]
    exact (mem_adjustedTimeSortedNeighbors t inst.studentLoc inst.school i j).mpr hji
  have hadj2 : (sbrpEdgeCompressedGraph inst hconn 2).Adj 0 2 := by
    rw [sbrpEdgeCompressedGraph_def, edgeCompressedGraph_adj]
    exact ⟨hshare, hfull 2 0 (by decide), hfull 0 2 (by decide)⟩
  have hsorted2 :
      adjustedTimeSortedNeighbors t inst.studentLoc inst.school (2 : Fin 4) = [3, 1, 0] := by
    set l := adjustedTimeSortedNeighbors t inst.studentLoc inst.school (2 : Fin 4)
    have hlen : l.length = 3 := by
      simpa [l] using length_adjustedTimeSortedNeighbors t inst.studentLoc inst.school (2 : Fin 4)
    have hnd : l.Nodup := nodup_adjustedTimeSortedNeighbors t inst.studentLoc inst.school 2
    have hmem : ∀ x : Fin 4, x ∈ l ↔ x ≠ 2 :=
      mem_adjustedTimeSortedNeighbors t inst.studentLoc inst.school 2
    have hpw : l.Pairwise (fun u v ↦
        adjustedTravelTime t inst.school (inst.studentLoc 2) (inst.studentLoc u) ≤
          adjustedTravelTime t inst.school (inst.studentLoc 2) (inst.studentLoc v)) :=
      pairwise_adjustedTimeSortedNeighbors t inst.studentLoc inst.school 2
    have hf3 : adjustedTravelTime t inst.school (inst.studentLoc 2) (inst.studentLoc 3) = 0 := by
      simp [t, inst, edgePruneSbrpInstance, adjustedTravelTime_def, detourFactor_def,
        sampleRoadNetwork_roadTime]
    have hf1 :
        adjustedTravelTime t inst.school (inst.studentLoc 2) (inst.studentLoc 1) = 247 / 4 := by
      simp [t, inst, edgePruneSbrpInstance, adjustedTravelTime_def, detourFactor_def,
        sampleRoadNetwork_roadTime]
      norm_num
    have hf0 : adjustedTravelTime t inst.school (inst.studentLoc 2) (inst.studentLoc 0) = 77 := by
      simp [t, inst, edgePruneSbrpInstance, adjustedTravelTime_def, detourFactor_def,
        sampleRoadNetwork_roadTime]
      norm_num
    match l with
    | [a, b, c] =>
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hpw
      have ha2 : a ≠ 2 := (hmem a).mp (by simp)
      have hb2 : b ≠ 2 := (hmem b).mp (by simp)
      have hc2 : c ≠ 2 := (hmem c).mp (by simp)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true] at hnd
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        simp_all <;> linarith
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
      simp at hlen
  have hnot_adj1 : ¬ (sbrpEdgeCompressedGraph inst hconn (5 / 4)).Adj 0 2 := by
    rw [sbrpEdgeCompressedGraph_def, edgeCompressedGraph_adj]
    intro h
    have h0mem : (0 : Fin 4) ∈ adjustedNearbyNodesOfTime t inst.studentLoc inst.school
        (fun _ ↦ 1) inst.capacity (5 / 4) 2 := h.2.1
    rw [adjustedNearbyNodesOfTime_def, mem_adjustedNearbyNodes, takeWhileWeightLe_def,
      hsorted2] at h0mem
    have hcap : ((5 / 4 : ℝ) * (inst.capacity : ℝ)) = 5 / 2 := by
      simp [inst, edgePruneSbrpInstance]; norm_num
    rw [hcap, takeWhileWeightLeFrom_cons_pos (fun _ ↦ 1) (5 / 2) 0 [1, 0] (by norm_num),
      takeWhileWeightLeFrom_cons_pos (fun _ ↦ 1) (5 / 2) (0 + 1) [0] (by norm_num),
      takeWhileWeightLeFrom_cons_neg (fun _ ↦ 1) (5 / 2) (0 + 1 + 1) [] (by norm_num)] at h0mem
    simp at h0mem
  refine ⟨5 / 4, 2, 0, 2, by norm_num, by norm_num, hshare, hadj2, hnot_adj1, ?_⟩
  refine lt_of_le_of_ne (sbrpEdgeCompressedGraph_mono_beta inst hconn (by norm_num)) ?_
  intro heq
  exact hnot_adj1 (heq ▸ hadj2)

end SampleEdgePruningWitness

end Papers.arxiv_2009_13468
