module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor V. Fomin, Pierre Fraigniaud, Petr A.
   Golovach, "Present-Biased Optimization", arXiv:2012.14736v1 (December 2020),
   https://arxiv.org/abs/2012.14736v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2012_14736.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted DAG Navigation and Minimization under Overestimation

This module formalizes the weighted DAG navigation model and Theorems 4–5 on DAGs and
minimization problems from Section 3 (`\label{sec:min2}`) of Fomin, Fraigniaud, and Golovach
(`arXiv:2012.14736`); see `MaximizationBounds.lean` for Theorem 5 on downward-closed
maximization problems and Corollary 1, and `OverestimationLowerBound.lean` for Theorem 6 and the
`G_k` counterexample:

- **Weighted DAG Navigation (`WeightedDAG`)**: shortest and longest sink-path distances
  `dagMinCost` and `dagMaxCost`, present-biased navigation policies `DAGBiasedMinPolicy` and
  `DAGBiasedMaxPolicy`, Claim 3.1 (`dagBiasedMinCost_le_mul`), and Claim 3.2
  (`dagBiasedMaxCost_ge_mul`, `dagMaxCost_le_mul_pow`).
- **Theorem 4 (`\label{thm:min-betamoreone}`)**: `dag_min_overestimation_ratio_le`,
  `minPlan_overestimation_cost_le`, and `minPlan_overestimation_ratio_le`, showing cost ratio at
  most `β` for minimization problems with `β ≥ 1`.
- **Theorem 5 on DAGs (`\label{thm:min-max-beta}`)**: `dag_max_underestimation_ratio_le` and
  `dag_max_overestimation_ratio_le`, proving ratio at most `1 / β` for `0 < β ≤ 1` and
  `opt ≤ c * β ^ c` for `β ≥ 1`.

## Main declarations

- `WeightedDAG`, `dagMinCost`, `dagMaxCost`, `DAGBiasedMinPolicy`, `DAGBiasedMaxPolicy`,
  `dagBiasedPathCost`, `dagBiasedNatPathCost`, `exists_dagBiasedMinPolicy`,
  `exists_dagBiasedMaxPolicy`
- `dagBiasedMinCost_le_mul`, `dag_min_overestimation_ratio_le`, `minPlan_overestimation_cost_le`,
  `minPlan_overestimation_ratio_le`
- `dagBiasedMaxCost_ge_mul`, `dagMaxCost_le_mul_pow`, `dag_max_underestimation_ratio_le`,
  `dag_max_overestimation_ratio_le`
- `dag_min_overestimation_witness`, `dag_max_underestimation_witness`,
  `minPlan_overestimation_trace_witness`

## Source correspondence

From `Procrastination-arxiv.tex`:

- Section 3 (`\label{sec:min2}`):
  - Claim 3.1 (`\label{lem:ratio-maxmin}`, lines 472–498): `dagBiasedMinCost_le_mul`.
  - Theorem 4 (`\label{thm:min-betamoreone}`, lines 449–499): `dag_min_overestimation_ratio_le`,
    `minPlan_overestimation_cost_le`, `minPlan_overestimation_ratio_le`.
  - Claim 3.2 (`\label{lem:ratio-maxmin2a}`, lines 529–574): `dagBiasedMaxCost_ge_mul`,
    `dagMaxCost_le_mul_pow`.
  - Theorem 5 (`\label{thm:min-max-beta}`, lines 504–574): `dag_max_underestimation_ratio_le`,
    `dag_max_overestimation_ratio_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2012_14736

section WeightedDAGModel

/-- A directed acyclic graph with non-negative edge weights and a designated sink `sink`
(`\label{sec:min2}`). -/
structure WeightedDAG (V : Type*) where
  /-- Underlying directed graph. -/
  digraph : Digraph V
  /-- Acyclicity of `digraph`. -/
  acyclic : digraph.IsAcyclic
  /-- Non-negative edge weight function. -/
  weight : V → V → ℝ
  /-- Edge weights are non-negative along directed edges. -/
  weight_nonneg : ∀ u v, digraph.Adj u v → 0 ≤ weight u v
  /-- Target sink vertex. -/
  sink : V
  /-- `sink` has no outgoing edges. -/
  isSink_sink : digraph.IsSink sink

/-- Reachability from `v` to `G.sink` in `G.digraph`. -/
def WeightedDAG.ReachesSink {V : Type*} (G : WeightedDAG V) (v : V) : Prop :=
  Relation.ReflTransGen G.digraph.Adj v G.sink

theorem WeightedDAG.reachesSink_sink {V : Type*} (G : WeightedDAG V) :
    G.ReachesSink G.sink :=
  Relation.ReflTransGen.refl

theorem WeightedDAG.reachesSink_of_adj {V : Type*} (G : WeightedDAG V) {u v : V}
    (huv : G.digraph.Adj u v) (hv : G.ReachesSink v) : G.ReachesSink u :=
  Relation.ReflTransGen.head huv hv

private noncomputable def dagRank {V : Type*} [Fintype V] (G : WeightedDAG V) (v : V) : ℕ :=
  let σ := Classical.choose (Digraph.isAcyclic_iff_exists_equiv_fin.mp G.acyclic)
  Fintype.card V - (σ v).val

private theorem dagRank_lt_of_adj {V : Type*} [Fintype V] (G : WeightedDAG V) {u v : V}
    (huv : G.digraph.Adj u v) : dagRank G v < dagRank G u := by
  have hσ := Classical.choose_spec (Digraph.isAcyclic_iff_exists_equiv_fin.mp G.acyclic)
  have hlt :
      (Classical.choose (Digraph.isAcyclic_iff_exists_equiv_fin.mp G.acyclic) u).val <
        (Classical.choose (Digraph.isAcyclic_iff_exists_equiv_fin.mp G.acyclic) v).val :=
    hσ huv
  have hbound :=
    (Classical.choose (Digraph.isAcyclic_iff_exists_equiv_fin.mp G.acyclic) v).isLt
  dsimp [dagRank]
  omega

private noncomputable def dagOutNext {V : Type*} [Fintype V] (G : WeightedDAG V) (v : V) :
    Finset V :=
  let := Classical.propDecidable
  Finset.univ.filter (fun x ↦ G.digraph.Adj v x ∧ G.ReachesSink x)

private theorem mem_dagOutNext {V : Type*} [Fintype V] {G : WeightedDAG V} {v x : V} :
    x ∈ dagOutNext G v ↔ G.digraph.Adj v x ∧ G.ReachesSink x := by
  classical
  simp [dagOutNext]

private theorem dagOutNext_nonempty {V : Type*} [Fintype V] {G : WeightedDAG V} {v : V}
    (hv : G.ReachesSink v) (hne : v ≠ G.sink) : (dagOutNext G v).Nonempty := by
  rcases Relation.ReflTransGen.cases_head hv with rfl | ⟨x, hvx, hx⟩
  · exact (hne rfl).elim
  · exact ⟨x, mem_dagOutNext.mpr ⟨hvx, hx⟩⟩

private theorem dagOutNext_sink {V : Type*} [Fintype V] (G : WeightedDAG V) :
    dagOutNext G G.sink = ∅ := by
  ext x
  simp only [mem_dagOutNext, Finset.notMem_empty, iff_false, not_and]
  intro hadj
  exact (G.isSink_sink.not_adj x hadj).elim

/-- Shortest path distance `c^{min}(v)` from `v` to `G.sink` in a finite weighted DAG. -/
noncomputable def dagMinCost {V : Type*} [Fintype V] (G : WeightedDAG V) (v : V) : ℝ :=
  if hN : (dagOutNext G v).Nonempty then
    ((dagOutNext G v).attach.image
      (fun x ↦ G.weight v x.1 + dagMinCost G x.1)).min' (hN.attach.image _)
  else 0
termination_by dagRank G v
decreasing_by
  exact dagRank_lt_of_adj G (mem_dagOutNext.mp x.2).1

/-- Longest path distance `c^{max}(v)` from `v` to `G.sink` in a finite weighted DAG. -/
noncomputable def dagMaxCost {V : Type*} [Fintype V] (G : WeightedDAG V) (v : V) : ℝ :=
  if hN : (dagOutNext G v).Nonempty then
    ((dagOutNext G v).attach.image
      (fun x ↦ G.weight v x.1 + dagMaxCost G x.1)).max' (hN.attach.image _)
  else 0
termination_by dagRank G v
decreasing_by
  exact dagRank_lt_of_adj G (mem_dagOutNext.mp x.2).1

private theorem dagMinCost_eq_min' {V : Type*} [Fintype V]
    (G : WeightedDAG V) (v : V) (hN : (dagOutNext G v).Nonempty) :
    dagMinCost G v =
      ((dagOutNext G v).image (fun x ↦ G.weight v x + dagMinCost G x)).min' (hN.image _) := by
  classical
  rw [dagMinCost]
  simp only [hN, ↓reduceDIte]
  congr 1
  ext y
  simp

private theorem dagMaxCost_eq_max' {V : Type*} [Fintype V]
    (G : WeightedDAG V) (v : V) (hN : (dagOutNext G v).Nonempty) :
    dagMaxCost G v =
      ((dagOutNext G v).image (fun x ↦ G.weight v x + dagMaxCost G x)).max' (hN.image _) := by
  classical
  rw [dagMaxCost]
  simp only [hN, ↓reduceDIte]
  congr 1
  ext y
  simp

@[simp]
theorem dagMinCost_sink {V : Type*} [Fintype V] (G : WeightedDAG V) :
    dagMinCost G G.sink = 0 := by
  rw [dagMinCost]
  simp [dagOutNext_sink]

@[simp]
theorem dagMaxCost_sink {V : Type*} [Fintype V] (G : WeightedDAG V) :
    dagMaxCost G G.sink = 0 := by
  rw [dagMaxCost]
  simp [dagOutNext_sink]

theorem dagMinCost_nonneg {V : Type*} [Fintype V] (G : WeightedDAG V) (v : V) :
    0 ≤ dagMinCost G v := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, dagRank G v = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    subst hn
    by_cases hN : (dagOutNext G v).Nonempty
    · rw [dagMinCost_eq_min' G v hN, Finset.le_min'_iff]
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
      have hadj : G.digraph.Adj v x := (mem_dagOutNext.mp hx).1
      have hnonneg : 0 ≤ dagMinCost G x := ih _ (dagRank_lt_of_adj G hadj) x rfl
      linarith [G.weight_nonneg v x hadj]
    · rw [dagMinCost]
      simp [hN]

theorem dagMaxCost_nonneg {V : Type*} [Fintype V] (G : WeightedDAG V) (v : V) :
    0 ≤ dagMaxCost G v := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, dagRank G v = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    subst hn
    by_cases hN : (dagOutNext G v).Nonempty
    · obtain ⟨x, hx⟩ := hN
      have hadj : G.digraph.Adj v x := (mem_dagOutNext.mp hx).1
      have hnonneg : 0 ≤ dagMaxCost G x := ih _ (dagRank_lt_of_adj G hadj) x rfl
      rw [dagMaxCost_eq_max' G v ⟨x, hx⟩]
      have hle := Finset.le_max'
        ((dagOutNext G v).image (fun y ↦ G.weight v y + dagMaxCost G y))
        (G.weight v x + dagMaxCost G x) (Finset.mem_image_of_mem _ hx)
      linarith [G.weight_nonneg v x hadj]
    · rw [dagMaxCost]
      simp [hN]

private theorem exists_step_dagMinCost {V : Type*} [Fintype V] (G : WeightedDAG V) {v : V}
    (hv : G.ReachesSink v) (hne : v ≠ G.sink) :
    ∃ y, G.digraph.Adj v y ∧ G.ReachesSink y ∧ dagMinCost G v = G.weight v y + dagMinCost G y := by
  classical
  have hN := dagOutNext_nonempty hv hne
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image (dagOutNext G v)
    (fun x ↦ G.weight v x + dagMinCost G x) hN
  rcases mem_dagOutNext.mp hy with ⟨hvy, hyr⟩
  refine ⟨y, hvy, hyr, ?_⟩
  rw [dagMinCost_eq_min' G v hN]
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hy)
  · rw [Finset.le_min'_iff]
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨z, hz, rfl⟩
    exact hmin z hz

theorem exists_step_dagMaxCost {V : Type*} [Fintype V] (G : WeightedDAG V) {v : V}
    (hv : G.ReachesSink v) (hne : v ≠ G.sink) :
    ∃ y, G.digraph.Adj v y ∧ G.ReachesSink y ∧ dagMaxCost G v = G.weight v y + dagMaxCost G y := by
  classical
  have hN := dagOutNext_nonempty hv hne
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image (dagOutNext G v)
    (fun x ↦ G.weight v x + dagMaxCost G x) hN
  rcases mem_dagOutNext.mp hy with ⟨hvy, hyr⟩
  refine ⟨y, hvy, hyr, ?_⟩
  rw [dagMaxCost_eq_max' G v hN]
  apply le_antisymm
  · rw [Finset.max'_le_iff]
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨z, hz, rfl⟩
    exact hmax z hz
  · exact Finset.le_max'
      ((dagOutNext G v).image (fun x ↦ G.weight v x + dagMaxCost G x))
      (G.weight v y + dagMaxCost G y) (Finset.mem_image_of_mem _ hy)

theorem step_le_dagMaxCost {V : Type*} [Fintype V] (G : WeightedDAG V) {v y : V}
    (hvy : G.digraph.Adj v y) (hyr : G.ReachesSink y) :
    G.weight v y + dagMaxCost G y ≤ dagMaxCost G v := by
  classical
  have hy : y ∈ dagOutNext G v := mem_dagOutNext.mpr ⟨hvy, hyr⟩
  rw [dagMaxCost_eq_max' G v ⟨y, hy⟩]
  exact Finset.le_max'
    ((dagOutNext G v).image (fun x ↦ G.weight v x + dagMaxCost G x))
    (G.weight v y + dagMaxCost G y) (Finset.mem_image_of_mem _ hy)

/-- A present-biased minimization navigation policy on `G` with bias `β`. -/
structure DAGBiasedMinPolicy {V : Type*} [Fintype V] (G : WeightedDAG V) (β : ℝ) where
  /-- Next vertex chosen at each non-sink vertex reaching `G.sink`. -/
  next : V → V
  /-- `next v` is an out-neighbor of `v`. -/
  adj_next : ∀ v, G.ReachesSink v → v ≠ G.sink → G.digraph.Adj v (next v)
  /-- `next v` can still reach `G.sink`. -/
  reaches_next : ∀ v, G.ReachesSink v → v ≠ G.sink → G.ReachesSink (next v)
  /-- `next v` minimizes `w(v, x) + β * c^{min}(x)` over sink-reaching out-neighbors. -/
  isMin_next :
    ∀ v, G.ReachesSink v → v ≠ G.sink →
      ∀ x, G.digraph.Adj v x → G.ReachesSink x →
        G.weight v (next v) + β * dagMinCost G (next v) ≤ G.weight v x + β * dagMinCost G x

/-- A present-biased maximization navigation policy on `G` with bias `β`. -/
structure DAGBiasedMaxPolicy {V : Type*} [Fintype V] (G : WeightedDAG V) (β : ℝ) where
  /-- Next vertex chosen at each non-sink vertex reaching `G.sink`. -/
  next : V → V
  /-- `next v` is an out-neighbor of `v`. -/
  adj_next : ∀ v, G.ReachesSink v → v ≠ G.sink → G.digraph.Adj v (next v)
  /-- `next v` can still reach `G.sink`. -/
  reaches_next : ∀ v, G.ReachesSink v → v ≠ G.sink → G.ReachesSink (next v)
  /-- `next v` maximizes `w(v, x) + β * c^{max}(x)` over sink-reaching out-neighbors. -/
  isMax_next :
    ∀ v, G.ReachesSink v → v ≠ G.sink →
      ∀ x, G.digraph.Adj v x → G.ReachesSink x →
        G.weight v x + β * dagMaxCost G x ≤ G.weight v (next v) + β * dagMaxCost G (next v)

/-- Total path cost incurred from `v` to `G.sink` when following `next`. -/
noncomputable def dagBiasedPathCost {V : Type*} [Fintype V] (G : WeightedDAG V)
    (next : V → V) (v : V) : ℝ :=
  let := Classical.propDecidable
  if h : G.ReachesSink v ∧ v ≠ G.sink ∧ G.digraph.Adj v (next v) then
    have := h.2.2
    G.weight v (next v) + dagBiasedPathCost G next (next v)
  else 0
termination_by dagRank G v
decreasing_by
  exact dagRank_lt_of_adj G h.2.2

theorem dagBiasedPathCost_step {V : Type*} [Fintype V] (G : WeightedDAG V)
    (next : V → V) {v : V} (hv : G.ReachesSink v) (hne : v ≠ G.sink)
    (hadj : G.digraph.Adj v (next v)) :
    dagBiasedPathCost G next v = G.weight v (next v) + dagBiasedPathCost G next (next v) := by
  classical
  rw [dagBiasedPathCost]
  simp [hv, hne, hadj]

@[simp]
theorem dagBiasedPathCost_sink {V : Type*} [Fintype V] (G : WeightedDAG V) (next : V → V) :
    dagBiasedPathCost G next G.sink = 0 := by
  classical
  rw [dagBiasedPathCost]
  simp

/-- Integer-valued total path cost from `v` to `G.sink` under natural-number edge weights. -/
noncomputable def dagBiasedNatPathCost {V : Type*} [Fintype V] (G : WeightedDAG V)
    (w_nat : V → V → ℕ) (next : V → V) (v : V) : ℕ :=
  let := Classical.propDecidable
  if h : G.ReachesSink v ∧ v ≠ G.sink ∧ G.digraph.Adj v (next v) then
    have := h.2.2
    w_nat v (next v) + dagBiasedNatPathCost G w_nat next (next v)
  else 0
termination_by dagRank G v
decreasing_by
  exact dagRank_lt_of_adj G h.2.2

/-- When `s ≠ G.sink` reaches `G.sink` and edges have weight at least `1`, the natural-number
biased path cost from `s` is at least `1`. -/
theorem one_le_dagBiasedNatPathCost {V : Type*} [Fintype V] (G : WeightedDAG V)
    (w_nat : V → V → ℕ) (hw : ∀ u v, G.digraph.Adj u v → 1 ≤ w_nat u v) {β : ℝ}
    (pol : DAGBiasedMaxPolicy G β) {s : V} (hs : G.ReachesSink s) (hsink : s ≠ G.sink) :
    1 ≤ dagBiasedNatPathCost G w_nat pol.next s := by
  classical
  have hadj : G.digraph.Adj s (pol.next s) := pol.adj_next s hs hsink
  rw [dagBiasedNatPathCost]
  split_ifs with h_cond
  · have h1 := hw s (pol.next s) hadj
    exact Nat.le_add_right_of_le h1
  · exact (h_cond ⟨hs, hsink, hadj⟩).elim

/-- When edge weights agree with a natural-number weight function `w_nat`, `dagBiasedPathCost`
coincides with the real cast of `dagBiasedNatPathCost`. -/
theorem dagBiasedPathCost_of_natWeights {V : Type*} [Fintype V] (G : WeightedDAG V)
    (w_nat : V → V → ℕ) (hw : ∀ u v, G.digraph.Adj u v → G.weight u v = (w_nat u v : ℝ))
    (next : V → V) (v : V) :
    dagBiasedPathCost G next v = (dagBiasedNatPathCost G w_nat next v : ℝ) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, dagRank G v = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    subst hn
    rw [dagBiasedPathCost, dagBiasedNatPathCost]
    split_ifs with h
    · push_cast
      rw [hw v (next v) h.2.2, ih _ (dagRank_lt_of_adj G h.2.2) (next v) rfl]
    · simp

/-- **Claim 3.1** (`\label{lem:ratio-maxmin}`): in any weighted DAG with `β ≥ 1`, the path cost
incurred by a present-biased minimization policy from any vertex `v` reaching `G.sink` is at most
`β * dagMinCost G v`. -/
theorem dagBiasedMinCost_le_mul {V : Type*} [Fintype V] (G : WeightedDAG V) {β : ℝ}
    (hβ : 1 ≤ β) (pol : DAGBiasedMinPolicy G β) {v : V} (hv : G.ReachesSink v) :
    dagBiasedPathCost G pol.next v ≤ β * dagMinCost G v := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, dagRank G v = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    subst hn
    by_cases hsink : v = G.sink
    · subst hsink
      rw [dagBiasedPathCost]
      simp
    · have hadj : G.digraph.Adj v (pol.next v) := pol.adj_next v hv hsink
      have hreach : G.ReachesSink (pol.next v) := pol.reaches_next v hv hsink
      have hih : dagBiasedPathCost G pol.next (pol.next v) ≤ β * dagMinCost G (pol.next v) :=
        ih _ (dagRank_lt_of_adj G hadj) hreach rfl
      obtain ⟨y, hvy, hyr, hmin_eq⟩ := exists_step_dagMinCost G hv hsink
      have hpol := pol.isMin_next v hv hsink y hvy hyr
      have hwy : 0 ≤ G.weight v y := G.weight_nonneg v y hvy
      rw [dagBiasedPathCost, hmin_eq]
      split_ifs with h_cond
      · nlinarith
      · exact (h_cond ⟨hv, hsink, hadj⟩).elim

/-- **Theorem 4 on DAGs** (`\label{thm:min-betamoreone}`): for `β ≥ 1` and `0 < dagMinCost G s`,
the ratio of present-biased path cost to shortest path cost is at most `β`. -/
theorem dag_min_overestimation_ratio_le {V : Type*} [Fintype V] (G : WeightedDAG V) {β : ℝ}
    (hβ : 1 ≤ β) (pol : DAGBiasedMinPolicy G β) {s : V} (hs : G.ReachesSink s)
    (hpos : 0 < dagMinCost G s) :
    dagBiasedPathCost G pol.next s / dagMinCost G s ≤ β := by
  rw [div_le_iff₀ hpos]
  exact dagBiasedMinCost_le_mul G hβ pol hs

/-- **Claim 3.2(i)** (`\label{lem:ratio-maxmin2a}`): in any weighted DAG with `β ≤ 1`, the path
cost incurred by a present-biased maximization policy from any vertex `v` reaching `G.sink` is at
least `β * dagMaxCost G v`. -/
theorem dagBiasedMaxCost_ge_mul {V : Type*} [Fintype V] (G : WeightedDAG V) {β : ℝ}
    (hβ1 : β ≤ 1) (pol : DAGBiasedMaxPolicy G β) {v : V} (hv : G.ReachesSink v) :
    β * dagMaxCost G v ≤ dagBiasedPathCost G pol.next v := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, dagRank G v = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    subst hn
    by_cases hsink : v = G.sink
    · subst hsink
      rw [dagBiasedPathCost]
      simp
    · have hadj : G.digraph.Adj v (pol.next v) := pol.adj_next v hv hsink
      have hreach : G.ReachesSink (pol.next v) := pol.reaches_next v hv hsink
      have hih : β * dagMaxCost G (pol.next v) ≤ dagBiasedPathCost G pol.next (pol.next v) :=
        ih _ (dagRank_lt_of_adj G hadj) hreach rfl
      obtain ⟨y, hvy, hyr, hmax_eq⟩ := exists_step_dagMaxCost G hv hsink
      have hpol := pol.isMax_next v hv hsink y hvy hyr
      have hwy : 0 ≤ G.weight v y := G.weight_nonneg v y hvy
      rw [dagBiasedPathCost, hmax_eq]
      split_ifs with h_cond
      · nlinarith
      · exact (h_cond ⟨hv, hsink, hadj⟩).elim

/-- **Claim 3.2(ii)** (`\label{lem:ratio-maxmin2a}`): in any weighted DAG with positive integer
edge weights and `β ≥ 1`, `dagMaxCost G v ≤ c * β ^ c` where `c` is the path cost incurred by a
present-biased maximization policy from `v`. -/
theorem dagMaxCost_le_mul_pow {V : Type*} [Fintype V] (G : WeightedDAG V)
    (w_nat : V → V → ℕ)
    (hw : ∀ u v, G.digraph.Adj u v → 1 ≤ w_nat u v ∧ G.weight u v = (w_nat u v : ℝ))
    {β : ℝ} (hβ : 1 ≤ β) (pol : DAGBiasedMaxPolicy G β) {v : V} (hv : G.ReachesSink v) :
    dagMaxCost G v ≤
      dagBiasedPathCost G pol.next v * β ^ (dagBiasedNatPathCost G w_nat pol.next v) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, dagRank G v = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    subst hn
    by_cases hsink : v = G.sink
    · subst hsink
      rw [dagMaxCost_sink, dagBiasedPathCost]
      simp
    · have hadj : G.digraph.Adj v (pol.next v) := pol.adj_next v hv hsink
      have hreach : G.ReachesSink (pol.next v) := pol.reaches_next v hv hsink
      have hih := ih _ (dagRank_lt_of_adj G hadj) hreach rfl
      obtain ⟨y, hvy, hyr, hmax_eq⟩ := exists_step_dagMaxCost G hv hsink
      have hpol := pol.isMax_next v hv hsink y hvy hyr
      have hy_nonneg : 0 ≤ dagMaxCost G y := dagMaxCost_nonneg G y
      have hβ0 : 0 ≤ β := by linarith
      obtain ⟨hw_pos, hw_eq⟩ := hw v (pol.next v) hadj
      set cx : ℕ := dagBiasedNatPathCost G w_nat pol.next (pol.next v)
      have hcx_eq : dagBiasedPathCost G pol.next (pol.next v) = (cx : ℝ) :=
        dagBiasedPathCost_of_natWeights G w_nat (fun u z h ↦ (hw u z h).2) pol.next (pol.next v)
      have hpow1 : 1 ≤ β ^ (cx + 1) := one_le_pow₀ hβ
      have hpow_mono : β ^ (cx + 1) ≤ β ^ (w_nat v (pol.next v) + cx) :=
        pow_le_pow_right₀ hβ (by omega)
      have hw_nonneg : 0 ≤ (w_nat v (pol.next v) : ℝ) := Nat.cast_nonneg _
      have hcx_nonneg : 0 ≤ (cx : ℝ) := Nat.cast_nonneg _
      rw [dagBiasedPathCost, dagBiasedNatPathCost]
      split_ifs with h_cond
      · rw [hcx_eq] at hih ⊢
        rw [hw_eq] at hpol ⊢
        have hpow_succ : β * ((cx : ℝ) * β ^ cx) = (cx : ℝ) * β ^ (cx + 1) := by
          rw [pow_succ']
          ring
        have hstep1 : dagMaxCost G v ≤ (w_nat v (pol.next v) : ℝ) + (cx : ℝ) * β ^ (cx + 1) := by
          rw [← hpow_succ]
          nlinarith
        have hstep2 :
            (w_nat v (pol.next v) : ℝ) + (cx : ℝ) * β ^ (cx + 1) ≤
              ((w_nat v (pol.next v) : ℝ) + (cx : ℝ)) * β ^ (cx + 1) := by
          nlinarith
        have hstep3 :
            ((w_nat v (pol.next v) : ℝ) + (cx : ℝ)) * β ^ (cx + 1) ≤
              ((w_nat v (pol.next v) : ℝ) + (cx : ℝ)) * β ^ (w_nat v (pol.next v) + cx) :=
          mul_le_mul_of_nonneg_left hpow_mono (by linarith)
        linarith
      · exact (h_cond ⟨hv, hsink, hadj⟩).elim

/-- **Theorem 5(i) on DAGs** (`\label{thm:min-max-beta}`): for `0 < β ≤ 1`, the ratio of longest
path cost to present-biased path cost is at most `1 / β`. -/
theorem dag_max_underestimation_ratio_le {V : Type*} [Fintype V] (G : WeightedDAG V) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (pol : DAGBiasedMaxPolicy G β) {s : V} (hs : G.ReachesSink s)
    (hc : 0 < dagBiasedPathCost G pol.next s) :
    dagMaxCost G s / dagBiasedPathCost G pol.next s ≤ 1 / β := by
  rw [div_le_div_iff₀ hc hβ0, one_mul]
  linarith [dagBiasedMaxCost_ge_mul G hβ1 pol hs]

/-- **Theorem 5(ii) on DAGs** (`\label{thm:min-max-beta}`): for `β ≥ 1` and positive integer edge
weights, the ratio of longest path cost to present-biased path cost `c > 0` is at most `β ^ c`. -/
theorem dag_max_overestimation_ratio_le {V : Type*} [Fintype V] (G : WeightedDAG V)
    (w_nat : V → V → ℕ)
    (hw : ∀ u v, G.digraph.Adj u v → 1 ≤ w_nat u v ∧ G.weight u v = (w_nat u v : ℝ))
    {β : ℝ} (hβ : 1 ≤ β) (pol : DAGBiasedMaxPolicy G β) {s : V} (hs : G.ReachesSink s)
    (hc : 0 < dagBiasedPathCost G pol.next s) :
    dagMaxCost G s / dagBiasedPathCost G pol.next s ≤
      β ^ (dagBiasedNatPathCost G w_nat pol.next s) := by
  rw [div_le_iff₀ hc, mul_comm]
  exact dagMaxCost_le_mul_pow G w_nat hw hβ pol hs

end WeightedDAGModel

section MinimizationOverestimation

variable {α : Type*} [DecidableEq α]

private theorem deleteSet_singleton_union (I : OptInstance α) (x₀ : α) (D : Finset α) :
    (I.deleteSet {x₀}).deleteSet D = I.deleteSet (insert x₀ D) := by
  ext z
  · simp only [deleteSet_ground, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]
    tauto
  · simp only [mem_deleteSet_feasible_iff]
    constructor
    · rintro ⟨T, ⟨S, hS, rfl⟩, rfl⟩
      refine ⟨S, hS, ?_⟩
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]
      tauto
    · rintro ⟨S, hS, rfl⟩
      refine ⟨S \ {x₀}, ⟨S, hS, rfl⟩, ?_⟩
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]
      tauto
  · rfl

private def minPlanTraceTail (I : MinimizationProblem α) {β approx : ℝ} {av : Bool}
    {m : ℕ} (tr : MinPlanTrace I.toOptInstance β approx av false) (hsteps : tr.steps = m + 1) :
    MinPlanTrace ((I.deleteSet {tr.elem ⟨0, hsteps ▸ Nat.succ_pos m⟩}).toOptInstance)
      β approx av false :=
  let j₀ : Fin tr.steps := ⟨0, hsteps ▸ Nat.succ_pos m⟩
  let x₀ : α := tr.elem j₀
  let elem' : Fin m → α := fun i ↦ tr.elem ⟨(i : ℕ) + 1, hsteps ▸ Nat.succ_lt_succ i.isLt⟩
  have hpartial : ∀ k : ℕ,
      tr.partialSet (k + 1) =
        insert x₀ ((Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < k).image elem') := by
    intro k
    ext z
    simp only [MinPlanTrace.mem_partialSet_iff, Finset.mem_insert, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases hi0 : (i : ℕ) = 0
      · left
        exact congr_arg tr.elem (Fin.ext hi0)
      · right
        refine ⟨⟨(i : ℕ) - 1, by omega⟩, by simp; omega, ?_⟩
        exact congr_arg tr.elem (Fin.ext (by simp; omega))
    · rintro (rfl | ⟨r, hr, rfl⟩)
      · exact ⟨j₀, Nat.succ_pos k, rfl⟩
      · exact ⟨⟨(r : ℕ) + 1, hsteps ▸ Nat.succ_lt_succ r.isLt⟩, Nat.succ_lt_succ hr, rfl⟩
  { steps := m
    elem := elem'
    cand := fun i ↦ tr.cand ⟨(i : ℕ) + 1, hsteps ▸ Nat.succ_lt_succ i.isLt⟩
    cand_mem_feasible := by
      intro i
      let idx : Fin tr.steps := ⟨(i : ℕ) + 1, hsteps ▸ Nat.succ_lt_succ i.isLt⟩
      have h1 := tr.cand_mem_feasible idx
      change tr.cand idx ∈ (I.toOptInstance.deleteSet (tr.partialSet ((i : ℕ) + 1))).feasible at h1
      rw [hpartial i, ← deleteSet_singleton_union] at h1
      exact h1
    cand_nonempty := fun i ↦ tr.cand_nonempty ⟨(i : ℕ) + 1, hsteps ▸ Nat.succ_lt_succ i.isLt⟩
    cand_approx := by
      intro i
      dsimp only
      let idx : Fin tr.steps := ⟨(i : ℕ) + 1, hsteps ▸ Nat.succ_lt_succ i.isLt⟩
      have h1 := tr.cand_approx idx
      dsimp only at h1
      change ∀ S ∈ (I.toOptInstance.deleteSet (tr.partialSet ((i : ℕ) + 1))).feasible,
        (av = true →
          IsMinimalFeasible (I.toOptInstance.deleteSet (tr.partialSet ((i : ℕ) + 1))) S) →
        (false = true → ∀ k : Fin tr.steps, k < idx → S ⊆ tr.cand k) →
        biasedCost (I.toOptInstance.deleteSet (tr.partialSet ((i : ℕ) + 1))) β (tr.cand idx) ≤
          approx * biasedCost (I.toOptInstance.deleteSet (tr.partialSet ((i : ℕ) + 1))) β S at h1
      rw [hpartial i, ← deleteSet_singleton_union] at h1
      intro S hS hmin _
      exact h1 S hS hmin (fun h ↦ Bool.noConfusion h)
    elem_mem_cand := fun i ↦ tr.elem_mem_cand ⟨(i : ℕ) + 1, hsteps ▸ Nat.succ_lt_succ i.isLt⟩
    elem_isMin := fun i ↦ tr.elem_isMin ⟨(i : ℕ) + 1, hsteps ▸ Nat.succ_lt_succ i.isLt⟩
    not_feasible_before := by
      intro k hk hfeas
      have hx₀_mem : x₀ ∈ I.ground :=
        I.subset_ground tr.solution tr.feasible_final
          (tr.mem_solution_iff x₀ |>.mpr ⟨j₀, rfl⟩)
      have h1 := I.union_inter_feasible_of_mem_deleteSet hfeas
      have h2 : ((Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < k).image elem') ∪
          (I.ground ∩ {x₀}) = tr.partialSet (k + 1) := by
        rw [hpartial k]
        ext z
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro (hz | ⟨_, rfl⟩)
          · exact Or.inr hz
          · exact Or.inl rfl
        · rintro (rfl | hz)
          · exact Or.inr ⟨hx₀_mem, rfl⟩
          · exact Or.inl hz
      rw [h2] at h1
      exact tr.not_feasible_before (k + 1) (hsteps ▸ Nat.succ_lt_succ hk) h1
    feasible_final := by
      have hsol : (Finset.univ.image elem') = tr.solution \ {x₀} := by
        ext z
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff,
          MinPlanTrace.mem_solution_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨r, rfl⟩
          refine ⟨⟨⟨(r : ℕ) + 1, hsteps ▸ Nat.succ_lt_succ r.isLt⟩, rfl⟩, fun heq ↦ ?_⟩
          have hfin := tr.elem_injective heq
          have hval : (r : ℕ) + 1 = 0 := congr_arg Fin.val hfin
          omega
        · rintro ⟨⟨i, rfl⟩, hne⟩
          have hi0 : (i : ℕ) ≠ 0 := fun h0 ↦ hne (congr_arg tr.elem (Fin.ext h0))
          refine ⟨⟨(i : ℕ) - 1, by omega⟩, ?_⟩
          exact congr_arg tr.elem (Fin.ext (by simp; omega))
      rw [hsol]
      exact Finset.mem_image.mpr ⟨tr.solution, tr.feasible_final, rfl⟩
    minimal_if := by
      intro hav i
      let idx : Fin tr.steps := ⟨(i : ℕ) + 1, hsteps ▸ Nat.succ_lt_succ i.isLt⟩
      have h1 := tr.minimal_if hav idx
      dsimp only at h1
      change IsMinimalFeasible (I.toOptInstance.deleteSet (tr.partialSet ((i : ℕ) + 1)))
        (tr.cand idx) at h1
      rw [hpartial i, ← deleteSet_singleton_union] at h1
      exact h1
    consistent_if := fun h ↦ Bool.noConfusion h }

private theorem minPlan_overestimation_cost_le_inconsistent :
    ∀ {n : ℕ} (I : MinimizationProblem α) {β : ℝ}, 1 ≤ β → ∀ {av : Bool}
      (tr : MinPlanTrace I.toOptInstance β 1 av false),
      tr.steps = n →
      cost I.toOptInstance tr.solution ≤ β * optMin I.toOptInstance
  | 0, I, β, hβ, av, tr, hsteps => by
    have hsol : tr.solution = ∅ := by
      ext z
      simp [hsteps]
    rw [hsol, cost_empty]
    exact mul_nonneg (by linarith) (optMin_nonneg I.toOptInstance)
  | m + 1, I, β, hβ, av, tr, hsteps => by
    let j₀ : Fin tr.steps := ⟨0, hsteps ▸ Nat.succ_pos m⟩
    let x₀ : α := tr.elem j₀
    let S₀ : Finset α := tr.cand j₀
    let trTail := minPlanTraceTail I tr hsteps
    have hD0 : tr.partialSet j₀ = ∅ := by
      ext z
      simp [j₀]
    have hS₀_mem : S₀ ∈ I.feasible := by
      have h := tr.cand_mem_feasible j₀
      change S₀ ∈ (I.toOptInstance.deleteSet (tr.partialSet j₀)).feasible at h
      rwa [hD0, deleteSet_empty] at h
    have hS₀_opt : ∀ S, IsMinimalFeasible I.toOptInstance S →
        biasedCost I.toOptInstance β S₀ ≤ biasedCost I.toOptInstance β S := by
      intro S hSmin
      have hS : S ∈ I.feasible := ((isMinimalFeasible_iff I.toOptInstance S).mp hSmin).1
      have h := tr.cand_approx j₀
      dsimp only at h
      change ∀ T ∈ (I.toOptInstance.deleteSet (tr.partialSet j₀)).feasible,
        (av = true → IsMinimalFeasible (I.toOptInstance.deleteSet (tr.partialSet j₀)) T) →
        (false = true → ∀ i : Fin tr.steps, i < j₀ → T ⊆ tr.cand i) →
        biasedCost (I.toOptInstance.deleteSet (tr.partialSet j₀)) β S₀ ≤
          1 * biasedCost (I.toOptInstance.deleteSet (tr.partialSet j₀)) β T at h
      simp only [hD0, deleteSet_empty, one_mul] at h
      exact h S hS (fun _ ↦ hSmin) (fun hc ↦ Bool.noConfusion hc)
    have herase_mem : S₀.erase x₀ ∈ (I.toOptInstance.deleteSet {x₀}).feasible := by
      rw [← Finset.sdiff_singleton_eq_erase]
      exact Finset.mem_image.mpr ⟨S₀, hS₀_mem, rfl⟩
    have hopt_tail : optMin (I.toOptInstance.deleteSet {x₀}) ≤ cost I.toOptInstance (S₀.erase x₀) :=
      optMin_le_cost _ herase_mem
    have hih : cost ((I.deleteSet {x₀}).toOptInstance) trTail.solution ≤
        β * optMin ((I.deleteSet {x₀}).toOptInstance) :=
      minPlan_overestimation_cost_le_inconsistent (I.deleteSet {x₀}) hβ trTail rfl
    have hcost_eq : cost ((I.deleteSet {x₀}).toOptInstance) trTail.solution =
        cost I.toOptInstance trTail.solution := by
      simp only [cost_def, MinimizationProblem.deleteSet_weight]
    have hopt_eq_del : optMin ((I.deleteSet {x₀}).toOptInstance) =
        optMin (I.toOptInstance.deleteSet {x₀}) := rfl
    have hcost_split : cost I.toOptInstance tr.solution =
        I.weight x₀ + cost I.toOptInstance trTail.solution := by
      rw [← hcost_eq, tr.cost_solution, trTail.cost_solution]
      have hsum : ∑ j : Fin tr.steps, I.weight (tr.elem j) =
          ∑ i : Fin (m + 1), I.weight (tr.elem (finCongr hsteps.symm i)) :=
        (Equiv.sum_comp (finCongr hsteps.symm) (fun j ↦ I.weight (tr.elem j))).symm
      rw [hsum, Fin.sum_univ_succ]
      simp only [MinimizationProblem.deleteSet_weight]
      rfl
    obtain ⟨S_opt, hS_opt_min, hopt_eq⟩ :=
      exists_optMin_isMinimalFeasible I.toOptInstance ⟨I.ground, I.ground_feasible⟩
    have hS_opt : S_opt ∈ I.feasible :=
      ((isMinimalFeasible_iff I.toOptInstance S_opt).mp hS_opt_min).1
    have hbias_S₀ : biasedCost I.toOptInstance β S₀ =
        I.weight x₀ + β * cost I.toOptInstance (S₀.erase x₀) :=
      biasedCost_of_isMin I.toOptInstance β (tr.elem_mem_cand j₀) (tr.elem_isMin j₀)
    have hbias_opt : biasedCost I.toOptInstance β S_opt ≤ β * cost I.toOptInstance S_opt :=
      biasedCost_le_mul_cost_of_one_le I.toOptInstance hβ (I.subset_ground S_opt hS_opt)
    have hβ0 : 0 ≤ β := by linarith
    rw [hcost_eq, hopt_eq_del] at hih
    calc
      cost I.toOptInstance tr.solution
          = I.weight x₀ + cost I.toOptInstance trTail.solution := hcost_split
      _ ≤ I.weight x₀ + β * optMin (I.toOptInstance.deleteSet {x₀}) := by linarith
      _ ≤ I.weight x₀ + β * cost I.toOptInstance (S₀.erase x₀) := by nlinarith
      _ = biasedCost I.toOptInstance β S₀ := hbias_S₀.symm
      _ ≤ biasedCost I.toOptInstance β S_opt := hS₀_opt S_opt hS_opt_min
      _ ≤ β * cost I.toOptInstance S_opt := hbias_opt
      _ = β * optMin I.toOptInstance := by rw [hopt_eq]

/-- **Theorem 4** (`\label{thm:min-betamoreone}`, cost form): on any upward-closed minimization
problem `I`, a present-biased agent with `β ≥ 1` (`approx = 1`) constructs a feasible solution
`S` of cost at most `β * opt(I)`. -/
theorem minPlan_overestimation_cost_le {n : ℕ} (I : MinimizationProblem α) {β : ℝ}
    (hβ : 1 ≤ β) {av co : Bool} (tr : MinPlanTrace I.toOptInstance β 1 av co)
    (hsteps : tr.steps = n) :
    cost I.toOptInstance tr.solution ≤ β * optMin I.toOptInstance := by
  cases co with
  | false => exact minPlan_overestimation_cost_le_inconsistent I hβ tr hsteps
  | true =>
    rcases Nat.eq_zero_or_pos tr.steps with h0 | hpos
    · have hsol : tr.solution = ∅ := by
        ext z
        simp [h0]
      rw [hsol, cost_empty]
      exact mul_nonneg (by linarith) (optMin_nonneg I.toOptInstance)
    · let j₀ : Fin tr.steps := ⟨0, hpos⟩
      let S₀ : Finset α := tr.cand j₀
      have hD0 : tr.partialSet j₀ = ∅ := by
        ext z
        simp [j₀]
      have hS₀_mem : S₀ ∈ I.feasible := by
        have h := tr.cand_mem_feasible j₀
        change S₀ ∈ (I.toOptInstance.deleteSet (tr.partialSet j₀)).feasible at h
        rwa [hD0, deleteSet_empty] at h
      have hsub : tr.solution ⊆ S₀ := by
        intro x hx
        rcases (tr.mem_solution_iff x).mp hx with ⟨j, rfl⟩
        exact tr.consistent_if rfl j₀ j (Nat.zero_le _)
      obtain ⟨S_opt, hS_opt_min, hopt_eq⟩ :=
        exists_optMin_isMinimalFeasible I.toOptInstance ⟨I.ground, I.ground_feasible⟩
      have hS_opt : S_opt ∈ I.feasible :=
        ((isMinimalFeasible_iff I.toOptInstance S_opt).mp hS_opt_min).1
      have hS₀_le_opt :
          biasedCost I.toOptInstance β S₀ ≤ biasedCost I.toOptInstance β S_opt := by
        have h := tr.cand_approx j₀
        dsimp only at h
        change ∀ T ∈ (I.toOptInstance.deleteSet (tr.partialSet j₀)).feasible,
          (av = true → IsMinimalFeasible (I.toOptInstance.deleteSet (tr.partialSet j₀)) T) →
          (true = true → ∀ i : Fin tr.steps, i < j₀ → T ⊆ tr.cand i) →
          biasedCost (I.toOptInstance.deleteSet (tr.partialSet j₀)) β S₀ ≤
            1 * biasedCost (I.toOptInstance.deleteSet (tr.partialSet j₀)) β T at h
        simp only [hD0, deleteSet_empty, one_mul] at h
        exact h S_opt hS_opt (fun _ ↦ hS_opt_min) (fun _ i hi ↦ (Nat.not_lt_zero _ hi).elim)
      calc
        cost I.toOptInstance tr.solution
            ≤ cost I.toOptInstance S₀ :=
              cost_le_cost_of_subset I.toOptInstance (I.subset_ground S₀ hS₀_mem) hsub
        _ ≤ biasedCost I.toOptInstance β S₀ :=
              cost_le_biasedCost_of_one_le I.toOptInstance hβ (I.subset_ground S₀ hS₀_mem)
        _ ≤ biasedCost I.toOptInstance β S_opt := hS₀_le_opt
        _ ≤ β * cost I.toOptInstance S_opt :=
              biasedCost_le_mul_cost_of_one_le I.toOptInstance hβ (I.subset_ground S_opt hS_opt)
        _ = β * optMin I.toOptInstance := by rw [hopt_eq]

/-- **Theorem 4** (`\label{thm:min-betamoreone}`, ratio form): on any upward-closed minimization
problem `I` with `0 < opt(I)`, a present-biased agent with `β ≥ 1` (`approx = 1`) incurs cost
ratio `cost(S) / opt(I) ≤ β`. -/
theorem minPlan_overestimation_ratio_le (I : MinimizationProblem α) {β : ℝ}
    (hβ : 1 ≤ β) {av co : Bool} (tr : MinPlanTrace I.toOptInstance β 1 av co)
    (hopt : 0 < optMin I.toOptInstance) :
    cost I.toOptInstance tr.solution / optMin I.toOptInstance ≤ β := by
  rw [div_le_iff₀ hopt]
  exact minPlan_overestimation_cost_le I hβ tr rfl

end MinimizationOverestimation

section NonVacuityWitnesses

/-- Every finite weighted DAG admits a present-biased minimization navigation policy for any bias
parameter `β`. -/
theorem exists_dagBiasedMinPolicy {V : Type*} [Fintype V] (G : WeightedDAG V) (β : ℝ) :
    Nonempty (DAGBiasedMinPolicy G β) := by
  classical
  have hchoice : ∀ v : V, ∃ w : V,
      G.ReachesSink v → v ≠ G.sink →
        G.digraph.Adj v w ∧ G.ReachesSink w ∧
          ∀ x, G.digraph.Adj v x → G.ReachesSink x →
            G.weight v w + β * dagMinCost G w ≤ G.weight v x + β * dagMinCost G x := by
    intro v
    by_cases h : G.ReachesSink v ∧ v ≠ G.sink
    · obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image (dagOutNext G v)
        (fun x ↦ G.weight v x + β * dagMinCost G x) (dagOutNext_nonempty h.1 h.2)
      rcases mem_dagOutNext.mp hw with ⟨hvw, hwr⟩
      exact ⟨w, fun _ _ ↦ ⟨hvw, hwr, fun x hvx hxr ↦
        hmin x (mem_dagOutNext.mpr ⟨hvx, hxr⟩)⟩⟩
    · exact ⟨G.sink, fun hv hne ↦ (h ⟨hv, hne⟩).elim⟩
  choose next hnext using hchoice
  exact ⟨{
    next := next
    adj_next := fun v hv hne ↦ (hnext v hv hne).1
    reaches_next := fun v hv hne ↦ (hnext v hv hne).2.1
    isMin_next := fun v hv hne ↦ (hnext v hv hne).2.2 }⟩

/-- Every finite weighted DAG admits a present-biased maximization navigation policy for any bias
parameter `β`. -/
theorem exists_dagBiasedMaxPolicy {V : Type*} [Fintype V] (G : WeightedDAG V) (β : ℝ) :
    Nonempty (DAGBiasedMaxPolicy G β) := by
  classical
  have hchoice : ∀ v : V, ∃ w : V,
      G.ReachesSink v → v ≠ G.sink →
        G.digraph.Adj v w ∧ G.ReachesSink w ∧
          ∀ x, G.digraph.Adj v x → G.ReachesSink x →
            G.weight v x + β * dagMaxCost G x ≤ G.weight v w + β * dagMaxCost G w := by
    intro v
    by_cases h : G.ReachesSink v ∧ v ≠ G.sink
    · obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image (dagOutNext G v)
        (fun x ↦ G.weight v x + β * dagMaxCost G x) (dagOutNext_nonempty h.1 h.2)
      rcases mem_dagOutNext.mp hw with ⟨hvw, hwr⟩
      exact ⟨w, fun _ _ ↦ ⟨hvw, hwr, fun x hvx hxr ↦
        hmax x (mem_dagOutNext.mpr ⟨hvx, hxr⟩)⟩⟩
    · exact ⟨G.sink, fun hv hne ↦ (h ⟨hv, hne⟩).elim⟩
  choose next hnext using hchoice
  exact ⟨{
    next := next
    adj_next := fun v hv hne ↦ (hnext v hv hne).1
    reaches_next := fun v hv hne ↦ (hnext v hv hne).2.1
    isMax_next := fun v hv hne ↦ (hnext v hv hne).2.2 }⟩

private theorem dagBiasedPathCost_nonneg {V : Type*} [Fintype V] (G : WeightedDAG V)
    (next : V → V) (v : V) : 0 ≤ dagBiasedPathCost G next v := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, dagRank G v = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    subst hn
    rw [dagBiasedPathCost]
    split_ifs with h
    · have hih := ih _ (dagRank_lt_of_adj G h.2.2) (next v) rfl
      linarith [G.weight_nonneg v (next v) h.2.2]
    · exact le_rfl

private def witnessDAG : WeightedDAG (Fin 3) where
  digraph := ⟨fun u v ↦ u < v⟩
  acyclic := by
    intro v hv
    have hlt : ∀ {x y : Fin 3}, Relation.TransGen (fun a b : Fin 3 ↦ a < b) x y → x < y := by
      intro x y hxy
      induction hxy with
      | single h => exact h
      | tail _ h ih => exact lt_trans ih h
    exact lt_irrefl v (hlt hv)
  weight := fun u v ↦ if u = 0 ∧ v = 2 then 4 else if u = 1 ∧ v = 2 then 2 else 1
  weight_nonneg := by
    intro u v _
    split_ifs <;> norm_num
  sink := 2
  isSink_sink := by
    intro v hv
    exact Nat.not_lt.mpr (Nat.lt_succ_iff.mp v.isLt) hv

private theorem witnessDAG_one_le_weight (u v : Fin 3) : 1 ≤ witnessDAG.weight u v := by
  dsimp [witnessDAG]
  split_ifs <;> norm_num

private theorem witnessDAG_reachesSink_zero : witnessDAG.ReachesSink 0 :=
  witnessDAG.reachesSink_of_adj (show (0 : Fin 3) < 2 by decide) witnessDAG.reachesSink_sink

/-- Unconditional non-degenerate witness for present-biased minimization on weighted DAGs in the
overestimation regime `β = 2 > 1`. -/
theorem dag_min_overestimation_witness :
    ∃ (G : WeightedDAG (Fin 3)) (P : DAGBiasedMinPolicy G 2),
      G.ReachesSink 0 ∧
      0 < dagMinCost G 0 ∧
      0 < dagBiasedPathCost G P.next 0 ∧
      dagBiasedPathCost G P.next 0 / dagMinCost G 0 ≤ 2 := by
  obtain ⟨P⟩ := exists_dagBiasedMinPolicy witnessDAG 2
  have h0 : witnessDAG.ReachesSink 0 := witnessDAG_reachesSink_zero
  have hne : (0 : Fin 3) ≠ witnessDAG.sink := by decide
  have hmin_pos : 0 < dagMinCost witnessDAG 0 := by
    obtain ⟨y, _, _, heq⟩ := exists_step_dagMinCost witnessDAG h0 hne
    have hwy : 1 ≤ witnessDAG.weight 0 y := witnessDAG_one_le_weight 0 y
    have hy : 0 ≤ dagMinCost witnessDAG y := dagMinCost_nonneg witnessDAG y
    linarith
  have hpath_pos : 0 < dagBiasedPathCost witnessDAG P.next 0 := by
    have hadj : witnessDAG.digraph.Adj 0 (P.next 0) := P.adj_next 0 h0 hne
    rw [dagBiasedPathCost_step witnessDAG P.next h0 hne hadj]
    have hwy : 1 ≤ witnessDAG.weight 0 (P.next 0) := witnessDAG_one_le_weight 0 (P.next 0)
    have htail : 0 ≤ dagBiasedPathCost witnessDAG P.next (P.next 0) :=
      dagBiasedPathCost_nonneg witnessDAG P.next (P.next 0)
    linarith
  exact ⟨witnessDAG, P, h0, hmin_pos, hpath_pos,
    dag_min_overestimation_ratio_le witnessDAG (by norm_num) P h0 hmin_pos⟩

/-- Unconditional non-degenerate witness for present-biased maximization on weighted DAGs in the
underestimation regime `β = 1 / 2 ∈ (0, 1)`. -/
theorem dag_max_underestimation_witness :
    ∃ (G : WeightedDAG (Fin 3)) (P : DAGBiasedMaxPolicy G (1 / 2)),
      G.ReachesSink 0 ∧
      0 < dagMaxCost G 0 ∧
      0 < dagBiasedPathCost G P.next 0 ∧
      dagMaxCost G 0 / dagBiasedPathCost G P.next 0 ≤ 1 / (1 / 2 : ℝ) := by
  obtain ⟨P⟩ := exists_dagBiasedMaxPolicy witnessDAG (1 / 2)
  have h0 : witnessDAG.ReachesSink 0 := witnessDAG_reachesSink_zero
  have hne : (0 : Fin 3) ≠ witnessDAG.sink := by decide
  have hmax_pos : 0 < dagMaxCost witnessDAG 0 := by
    obtain ⟨y, _, _, heq⟩ := exists_step_dagMaxCost witnessDAG h0 hne
    have hwy : 1 ≤ witnessDAG.weight 0 y := witnessDAG_one_le_weight 0 y
    have hy : 0 ≤ dagMaxCost witnessDAG y := dagMaxCost_nonneg witnessDAG y
    linarith
  have hpath_pos : 0 < dagBiasedPathCost witnessDAG P.next 0 := by
    have hadj : witnessDAG.digraph.Adj 0 (P.next 0) := P.adj_next 0 h0 hne
    rw [dagBiasedPathCost_step witnessDAG P.next h0 hne hadj]
    have hwy : 1 ≤ witnessDAG.weight 0 (P.next 0) := witnessDAG_one_le_weight 0 (P.next 0)
    have htail : 0 ≤ dagBiasedPathCost witnessDAG P.next (P.next 0) :=
      dagBiasedPathCost_nonneg witnessDAG P.next (P.next 0)
    linarith
  exact ⟨witnessDAG, P, h0, hmax_pos, hpath_pos,
    dag_max_underestimation_ratio_le witnessDAG (by norm_num) (by norm_num) P h0 hpath_pos⟩

private def witnessMinProblem : MinimizationProblem (Fin 2) where
  ground := Finset.univ
  feasible := {{(1 : Fin 2)}, Finset.univ}
  subset_ground := fun S _ ↦ Finset.subset_univ S
  weight := fun i ↦ if i = 0 then 1 else 2
  weight_nonneg := by
    intro x _
    split_ifs <;> norm_num
  ground_feasible := by simp
  upward_closed := by
    intro S hS S' _ hSS'
    have h1S : (1 : Fin 2) ∈ S := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl <;> simp
    have h1S' : (1 : Fin 2) ∈ S' := hSS' h1S
    by_cases h0S' : (0 : Fin 2) ∈ S'
    · have hEq : S' = Finset.univ := by
        ext x
        simp only [Finset.mem_univ, iff_true]
        match x with
        | ⟨0, _⟩ => exact h0S'
        | ⟨1, _⟩ => exact h1S'
      simp [hEq]
    · have hEq : S' = {(1 : Fin 2)} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          match x with
          | ⟨0, _⟩ => exact (h0S' hx).elim
          | ⟨1, _⟩ => rfl
        · rintro rfl
          exact h1S'
      simp [hEq]

private theorem witnessMinProblem_cost_univ :
    cost witnessMinProblem.toOptInstance Finset.univ = 3 := by
  rw [cost_def, Fin.sum_univ_two]
  dsimp [witnessMinProblem]
  norm_num

private theorem witnessMinProblem_cost_singleton_one :
    cost witnessMinProblem.toOptInstance {(1 : Fin 2)} = 2 := by
  rw [cost_singleton]
  rfl

private def witnessMinPlanTrace : MinPlanTrace witnessMinProblem.toOptInstance 2 1 false false where
  steps := 1
  elem := fun _ ↦ (1 : Fin 2)
  cand := fun _ ↦ {(1 : Fin 2)}
  cand_mem_feasible := by
    intro j
    have hD : (Finset.univ.filter fun i : Fin 1 ↦ i < j).image (fun _ ↦ (1 : Fin 2)) = ∅ := by
      ext z
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_exists, not_and]
      intro i hi
      omega
    rw [hD, deleteSet_empty]
    simp [witnessMinProblem]
  cand_nonempty := fun _ ↦ Finset.singleton_nonempty (1 : Fin 2)
  cand_approx := by
    intro j
    dsimp only
    have hD : (Finset.univ.filter fun i : Fin 1 ↦ i < j).image (fun _ ↦ (1 : Fin 2)) = ∅ := by
      ext z
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_exists, not_and]
      intro i hi
      omega
    rw [hD, deleteSet_empty]
    intro S hS _ _
    rw [one_mul, biasedCost_singleton]
    have hw1 : witnessMinProblem.toOptInstance.weight (1 : Fin 2) = 2 := rfl
    rw [hw1]
    simp only [witnessMinProblem, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl
    · rw [biasedCost_singleton, hw1]
    · have hle := cost_le_biasedCost_of_one_le witnessMinProblem.toOptInstance
        (by norm_num : (1 : ℝ) ≤ 2) (Finset.subset_univ (Finset.univ : Finset (Fin 2)))
      linarith [witnessMinProblem_cost_univ]
  elem_mem_cand := fun _ ↦ Finset.mem_singleton_self (1 : Fin 2)
  elem_isMin := fun _ y hy ↦ by
    rw [Finset.mem_singleton.mp hy]
  not_feasible_before := by
    intro k hk hfeas
    have hk0 : k = 0 := by omega
    subst hk0
    have hE :
        (Finset.univ.filter fun i : Fin 1 ↦ (i : ℕ) < 0).image (fun _ ↦ (1 : Fin 2)) = ∅ := by
      ext z
      simp
    rw [hE] at hfeas
    simp only [witnessMinProblem, Finset.mem_insert, Finset.mem_singleton] at hfeas
    rcases hfeas with h | h
    · exact Finset.notMem_empty (1 : Fin 2) (h ▸ Finset.mem_singleton_self (1 : Fin 2))
    · exact Finset.notMem_empty (1 : Fin 2) (h ▸ Finset.mem_univ (1 : Fin 2))
  feasible_final := by
    have hsol : (Finset.univ.image fun _ : Fin 1 ↦ (1 : Fin 2)) = {(1 : Fin 2)} := by
      ext z
      simp
    rw [hsol]
    simp [witnessMinProblem]
  minimal_if := fun h ↦ Bool.noConfusion h
  consistent_if := fun h ↦ Bool.noConfusion h

/-- Unconditional non-degenerate witness for present-biased minimization planning traces in the
overestimation regime `β = 2 > 1`. -/
theorem minPlan_overestimation_trace_witness :
    ∃ (I : MinimizationProblem (Fin 2))
      (tr : MinPlanTrace I.toOptInstance 2 1 false false),
      0 < optMin I.toOptInstance ∧
      1 ≤ tr.steps ∧
      cost I.toOptInstance tr.solution / optMin I.toOptInstance ≤ 2 := by
  have hopt : 0 < optMin witnessMinProblem.toOptInstance := by
    obtain ⟨S, hS, hEq⟩ := exists_optMin witnessMinProblem.toOptInstance
      ⟨witnessMinProblem.ground, witnessMinProblem.ground_feasible⟩
    rw [← hEq]
    simp only [witnessMinProblem, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl
    · linarith [witnessMinProblem_cost_singleton_one]
    · linarith [witnessMinProblem_cost_univ]
  exact ⟨witnessMinProblem, witnessMinPlanTrace, hopt, le_rfl,
    minPlan_overestimation_ratio_le witnessMinProblem (by norm_num) witnessMinPlanTrace hopt⟩

end NonVacuityWitnesses

end Papers.arxiv_2012_14736
