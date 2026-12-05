module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robi Bhattacharjee, Michal Moshkovitz,
   "No-substitution k-means Clustering with Adversarial Order", arXiv:2012.14512,
   https://arxiv.org/abs/2012.14512. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_14512.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 1 and Approximation Factor Analysis

This module formalizes Algorithm 1 (`alg:1`, `main.tex:342-366`) and its approximation-factor
analysis (Section 4.1, `main.tex:368-518`) from Robi Bhattacharjee and Michal Moshkovitz,
*No-substitution k-means Clustering with Adversarial Order* (`arXiv:2012.14512`):

- Offline $\alpha$-approximation algorithm interface (`OfflineApproxAlg`), prefix normalization
  (`algClustering`), merging index $v_t$ (`mergeIdx`), merged cluster size $s_t$ (`algSize`),
  merged center map $c_t(x)$ (`algMergedCenter`), and product Bernoulli coin-flip measure
  (`algMeasure`).
- **Lemma `lem:approx_upper_bound`** (`alg_merged_cost_le`, `main.tex:373-389`).
- **Lemma `lem:easy_clusters`** (`easy_cluster_prob_ge`, `main.tex:429-434`).
- **Lemma `lem:hard_clusters`** (`exists_larger_close_cluster`, `main.tex:449-505`).
- **Theorem `thm:approx`** (`alg_approx_guarantee`, `main.tex:416-418, 509-518`).
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2012_14512

/-! ### Offline Approximation Algorithm and Stream Prefixes -/

/-- An offline $\alpha$-approximation $k$-means clustering algorithm (`main.tex:346`). -/
structure OfflineApproxAlg (E : Type*) [PseudoMetricSpace E] (k : ℕ) (α : ℝ) where
  /-- Given any finite dataset `S`, returns a `k`-clustering of `S`. -/
  cluster : (S : Finset E) → KClustering k S
  /-- The returned clustering has cost at most `α * optKMeansCost k S`. -/
  cost_le : ∀ S : Finset E, clusteringCost (cluster S) ≤ α * optKMeansCost k S

/-- The prefix set `{x i | i ≤ t}` of points observed up to time `t` (`main.tex:351`). -/
noncomputable def streamPrefix {E : Type*} {n : ℕ} (x : Fin n → E) (t : Fin n) : Finset E := by
  classical
  exact (Finset.univ.filter fun i : Fin n ↦ i.val ≤ t.val).image x

/-- The full dataset `{x i | i : Fin n}` presented by a stream `x` (`main.tex:346`). -/
noncomputable def streamDataset {E : Type*} {n : ℕ} (x : Fin n → E) : Finset E := by
  classical
  exact Finset.univ.image x

/-- Membership in `streamPrefix`. -/
theorem mem_streamPrefix_iff {E : Type*} {n : ℕ} (x : Fin n → E) (t : Fin n) (y : E) :
    y ∈ streamPrefix x t ↔ ∃ i : Fin n, i.val ≤ t.val ∧ x i = y := by
  classical
  simp [streamPrefix]

/-- Membership in `streamDataset`. -/
theorem mem_streamDataset_iff {E : Type*} {n : ℕ} (x : Fin n → E) (y : E) :
    y ∈ streamDataset x ↔ ∃ i : Fin n, x i = y := by
  classical
  simp [streamDataset]

/-- Every prefix is a subset of `streamDataset x`. -/
theorem streamPrefix_subset_dataset {E : Type*} {n : ℕ} (x : Fin n → E) (t : Fin n) :
    streamPrefix x t ⊆ streamDataset x := by
  intro y hy
  rw [mem_streamPrefix_iff] at hy
  rw [mem_streamDataset_iff]
  rcases hy with ⟨i, _, rfl⟩
  exact ⟨i, rfl⟩

/-- `x t` belongs to `streamPrefix x t`, which is therefore nonempty. -/
theorem self_mem_streamPrefix {E : Type*} {n : ℕ} (x : Fin n → E) (t : Fin n) :
    x t ∈ streamPrefix x t :=
  (mem_streamPrefix_iff x t (x t)).2 ⟨t, le_rfl, rfl⟩

/-- `streamPrefix x t` is always nonempty. -/
theorem streamPrefix_nonempty {E : Type*} {n : ℕ} (x : Fin n → E) (t : Fin n) :
    (streamPrefix x t).Nonempty :=
  ⟨x t, self_mem_streamPrefix x t⟩

/-! ### Algorithm 1 Normalization, Merging, and Coin-Flip Measure -/

section Algorithm1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Re-center an offline clustering (replacing each nonempty cluster's center by its empirical mean
and each empty cluster's center by `x t`) and sort clusters lexicographically by
`(dist center (x t), nonempty)` (`main.tex:355-357`). -/
noncomputable def algClustering {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (t : Fin n) : KClustering k (streamPrefix x t) := by
  classical
  let raw := A.cluster (streamPrefix x t)
  let rawCenter (i : Fin k) : E :=
    if (raw.clusters i).Nonempty then clusterMean (raw.clusters i) else x t
  let key (i : Fin k) : ℝ ×ₗ Bool :=
    toLex (dist (rawCenter i) (x t), decide (raw.clusters i).Nonempty)
  let σ : Equiv.Perm (Fin k) := Tuple.sort key
  exact
    { clusters := fun i ↦ raw.clusters (σ i)
      centers := fun i ↦ rawCenter (σ i)
      pairwise_disjoint := fun i j hij ↦
        raw.pairwise_disjoint (fun h ↦ hij (σ.injective h))
      mem_iff := fun y ↦ by
        rw [raw.mem_iff]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simpa using hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩⟩ }

/-- The normalized clustering at time `t` has cost at most `α * optKMeansCost k (streamPrefix x t)`.
-/
theorem algClustering_cost_le {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (t : Fin n) :
    clusteringCost (algClustering A x t) ≤ α * optKMeansCost k (streamPrefix x t) := by
  classical
  let raw := A.cluster (streamPrefix x t)
  let rawCenter (i : Fin k) : E :=
    if (raw.clusters i).Nonempty then clusterMean (raw.clusters i) else x t
  let key (i : Fin k) : ℝ ×ₗ Bool :=
    toLex (dist (rawCenter i) (x t), decide (raw.clusters i).Nonempty)
  let σ : Equiv.Perm (Fin k) := Tuple.sort key
  have hsum_eq : clusteringCost (algClustering A x t) =
      ∑ i : Fin k, pointCost (raw.clusters i) (rawCenter i) := by
    rw [clusteringCost_eq_sum]
    change ∑ i : Fin k, pointCost (raw.clusters (σ i)) (rawCenter (σ i)) = _
    exact Equiv.sum_comp σ fun i ↦ pointCost (raw.clusters i) (rawCenter i)
  rw [hsum_eq]
  calc ∑ i : Fin k, pointCost (raw.clusters i) (rawCenter i)
      ≤ ∑ i : Fin k, pointCost (raw.clusters i) (raw.centers i) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hne : (raw.clusters i).Nonempty
        · simp only [rawCenter, hne, ↓reduceIte]
          rw [← oneMeansCost_eq_pointCost]
          exact oneMeansCost_le_pointCost (raw.clusters i) (raw.centers i)
        · have hemp : raw.clusters i = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
          simp [hemp]
    _ = clusteringCost raw := (clusteringCost_eq_sum raw).symm
    _ ≤ α * optKMeansCost k (streamPrefix x t) := A.cost_le (streamPrefix x t)

/-- Centers of `algClustering A x t` are ordered by nondecreasing distance to `x t`
(`main.tex:355`). -/
theorem algClustering_dist_mono {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (t : Fin n) {i j : Fin k} (hij : i ≤ j) :
    dist ((algClustering A x t).centers i) (x t) ≤
      dist ((algClustering A x t).centers j) (x t) := by
  classical
  let raw := A.cluster (streamPrefix x t)
  let rawCenter (r : Fin k) : E :=
    if (raw.clusters r).Nonempty then clusterMean (raw.clusters r) else x t
  let key (r : Fin k) : ℝ ×ₗ Bool :=
    toLex (dist (rawCenter r) (x t), decide (raw.clusters r).Nonempty)
  have hmono := Tuple.monotone_sort key hij
  change (ofLex (key (Tuple.sort key i))).1 ≤ (ofLex (key (Tuple.sort key j))).1
  rw [Prod.Lex.le_iff] at hmono
  rcases hmono with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- Every nonempty cluster of `algClustering A x t` has its empirical mean as center
(`main.tex:357`). -/
theorem algClustering_center_eq_mean {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (t : Fin n) {i : Fin k} (hne : ((algClustering A x t).clusters i).Nonempty) :
    (algClustering A x t).centers i = clusterMean ((algClustering A x t).clusters i) := by
  classical
  simp only [algClustering] at hne ⊢
  simp [hne]

/-- In `algClustering A x t`, empty clusters precede nonempty clusters: if cluster `i` is nonempty
and `i ≤ j`, then cluster `j` is also nonempty. -/
theorem algClustering_nonempty_mono {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (t : Fin n) {i j : Fin k} (hij : i ≤ j)
    (hi : ((algClustering A x t).clusters i).Nonempty) :
    ((algClustering A x t).clusters j).Nonempty := by
  classical
  by_contra hj
  let raw := A.cluster (streamPrefix x t)
  let rawCenter (r : Fin k) : E :=
    if (raw.clusters r).Nonempty then clusterMean (raw.clusters r) else x t
  let key (r : Fin k) : ℝ ×ₗ Bool :=
    toLex (dist (rawCenter r) (x t), decide (raw.clusters r).Nonempty)
  let σ : Equiv.Perm (Fin k) := Tuple.sort key
  have hi' : (raw.clusters (σ i)).Nonempty := hi
  have hj' : ¬ (raw.clusters (σ j)).Nonempty := hj
  have hdist_j : dist (rawCenter (σ j)) (x t) = 0 := by
    simp [rawCenter, hj']
  have hmono := Tuple.monotone_sort key hij
  change key (σ i) ≤ key (σ j) at hmono
  rw [Prod.Lex.le_iff] at hmono
  simp only [key, ofLex_toLex, hdist_j, hi', hj', decide_true, decide_false] at hmono
  rcases hmono with hlt | ⟨_, hbf⟩
  · linarith [dist_nonneg (x := rawCenter (σ i)) (y := x t)]
  · exact Bool.noConfusion (hbf rfl)

/-- The merging-threshold condition for index `i` at time `t` (`main.tex:359`):
`∑_{j ≤ i} |C_t^j| * dist(c_t^j, c_t^i)^2 ≤ 100 * clusteringCost (algClustering A x t)`. -/
def mergeCond {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α) (x : Fin n → E) (t : Fin n)
    (i : Fin k) : Prop :=
  ∑ j ∈ Finset.univ.filter (· ≤ i),
    (((algClustering A x t).clusters j).card : ℝ) *
      dist ((algClustering A x t).centers j) ((algClustering A x t).centers i) ^ 2 ≤
    100 * clusteringCost (algClustering A x t)

/-- Characterization of `mergeCond`. -/
theorem mergeCond_iff {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α) (x : Fin n → E) (t : Fin n)
    (i : Fin k) :
    mergeCond A x t i ↔
      ∑ j ∈ Finset.univ.filter (· ≤ i),
        (((algClustering A x t).clusters j).card : ℝ) *
          dist ((algClustering A x t).centers j) ((algClustering A x t).centers i) ^ 2 ≤
        100 * clusteringCost (algClustering A x t) := by
  rfl

/-- At least one nonempty cluster index satisfies `mergeCond` (namely, the first nonempty cluster).
-/
theorem exists_nonempty_mergeCond {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (t : Fin n) :
    ∃ i : Fin k, ((algClustering A x t).clusters i).Nonempty ∧ mergeCond A x t i := by
  classical
  have hne_all :
      (Finset.univ.filter fun i : Fin k ↦
        ((algClustering A x t).clusters i).Nonempty).Nonempty := by
    obtain ⟨i, hi⟩ := ((algClustering A x t).mem_iff (x t)).1 (self_mem_streamPrefix x t)
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨x t, hi⟩⟩⟩
  let i₀ :=
    (Finset.univ.filter fun i : Fin k ↦ ((algClustering A x t).clusters i).Nonempty).min' hne_all
  have hi₀_mem :
      i₀ ∈ Finset.univ.filter fun i : Fin k ↦ ((algClustering A x t).clusters i).Nonempty :=
    Finset.min'_mem _ hne_all
  have hi₀_ne : ((algClustering A x t).clusters i₀).Nonempty := (Finset.mem_filter.1 hi₀_mem).2
  refine ⟨i₀, hi₀_ne, ?_⟩
  rw [mergeCond_iff]
  have hzero : ∑ j ∈ Finset.univ.filter (· ≤ i₀),
      (((algClustering A x t).clusters j).card : ℝ) *
        dist ((algClustering A x t).centers j) ((algClustering A x t).centers i₀) ^ 2 = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hle : j ≤ i₀ := (Finset.mem_filter.1 hj).2
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · have hj_emp : ¬ ((algClustering A x t).clusters j).Nonempty := by
        intro hjne
        have hj_mem : j ∈ Finset.univ.filter
            (fun r : Fin k ↦ ((algClustering A x t).clusters r).Nonempty) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ j, hjne⟩
        exact not_le_of_gt hlt (Finset.min'_le _ j hj_mem)
      have hcard0 : ((algClustering A x t).clusters j).card = 0 :=
        Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 hj_emp)
      simp [hcard0]
  rw [hzero]
  linarith [clusteringCost_nonneg (algClustering A x t)]

/-- The merging index $v_t$ chosen by Algorithm 1 (`main.tex:359`). -/
noncomputable def mergeIdx {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (t : Fin n) : Fin k := by
  classical
  have hne : (Finset.univ.filter fun i : Fin k ↦ mergeCond A x t i).Nonempty := by
    obtain ⟨i, _, hi⟩ := exists_nonempty_mergeCond A x t
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  exact (Finset.univ.filter fun i : Fin k ↦ mergeCond A x t i).max' hne

/-- `mergeIdx A x t` satisfies `mergeCond`. -/
theorem mergeCond_mergeIdx {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (t : Fin n) : mergeCond A x t (mergeIdx A x t) := by
  classical
  exact (Finset.mem_filter.1 (Finset.max'_mem _ _)).2

/-- `mergeIdx A x t` is maximal among indices satisfying `mergeCond`. -/
theorem le_mergeIdx_of_mergeCond {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (t : Fin n) {i : Fin k} (hi : mergeCond A x t i) :
    i ≤ mergeIdx A x t := by
  classical
  exact Finset.le_max' _ i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)

/-- The cluster at `mergeIdx A x t` (and every cluster at index `≥ mergeIdx A x t`) is nonempty. -/
theorem algClustering_nonempty_of_ge_mergeIdx {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (t : Fin n) {j : Fin k} (hj : mergeIdx A x t ≤ j) :
    ((algClustering A x t).clusters j).Nonempty := by
  obtain ⟨i₀, hi₀_ne, hi₀_cond⟩ := exists_nonempty_mergeCond A x t
  exact algClustering_nonempty_mono A x t
    ((le_mergeIdx_of_mergeCond A x t hi₀_cond).trans hj) hi₀_ne

/-- The merged cluster $P_t = \bigcup_{j \le v_t} C_t^j$ at time `t` (`main.tex:427, 534`). -/
noncomputable def mergeCluster {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (t : Fin n) : Finset E := by
  classical
  exact (Finset.univ.filter (· ≤ mergeIdx A x t)).biUnion (algClustering A x t).clusters

/-- Membership in `mergeCluster`. -/
theorem mem_mergeCluster_iff {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (t : Fin n) (y : E) :
    y ∈ mergeCluster A x t ↔
      ∃ j : Fin k, j ≤ mergeIdx A x t ∧ y ∈ (algClustering A x t).clusters j := by
  classical
  simp [mergeCluster]

/-- `mergeCluster A x t` is a subset of `streamPrefix x t`. -/
theorem mergeCluster_subset_prefix {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (t : Fin n) : mergeCluster A x t ⊆ streamPrefix x t := by
  intro y hy
  rcases (mem_mergeCluster_iff A x t y).1 hy with ⟨j, _, hj⟩
  exact (algClustering A x t).cluster_subset j hj

/-- The merged cluster size $s_t = \sum_{j \le v_t} |C_t^j| = |P_t|$ (`main.tex:361, 427`). -/
noncomputable def algSize {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (t : Fin n) : ℕ :=
  (mergeCluster A x t).card

/-- `algSize A x t` equals `∑ j ≤ mergeIdx, |C_t^j|`. -/
theorem algSize_eq_sum {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (t : Fin n) :
    algSize A x t =
      ∑ j ∈ Finset.univ.filter (· ≤ mergeIdx A x t), ((algClustering A x t).clusters j).card := by
  classical
  unfold algSize mergeCluster
  apply Finset.card_biUnion
  intro a _ b _ hab
  exact (algClustering A x t).pairwise_disjoint hab

/-- `algSize A x t` is always strictly positive (`1 ≤ s_t`). -/
theorem algSize_pos {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (t : Fin n) : 0 < algSize A x t := by
  have hne : ((algClustering A x t).clusters (mergeIdx A x t)).Nonempty :=
    algClustering_nonempty_of_ge_mergeIdx A x t le_rfl
  obtain ⟨y, hy⟩ := hne
  exact Finset.card_pos.2 ⟨y, (mem_mergeCluster_iff A x t y).2 ⟨mergeIdx A x t, le_rfl, hy⟩⟩

/-- The merged cluster center $c_t(y)$ assigned by Algorithm 1 at time `t` (`main.tex:368`):
`c_t^{v_t}` if `y ∈ C_t^j` with `j ≤ v_t`, and `c_t^j` if `y ∈ C_t^j` with `j > v_t`. -/
noncomputable def algMergedCenter {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (t : Fin n) (y : E) : E := by
  classical
  exact
    if h : y ∈ streamPrefix x t then
      let j := ((algClustering A x t).mem_iff y).1 h |>.choose
      if j ≤ mergeIdx A x t then (algClustering A x t).centers (mergeIdx A x t)
      else (algClustering A x t).centers j
    else (algClustering A x t).centers (mergeIdx A x t)

/-- If `y ∈ C_t^j` with `j ≤ v_t`, then `algMergedCenter A x t y = c_t^{v_t}`. -/
theorem algMergedCenter_of_le {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (t : Fin n) {j : Fin k} (hj : j ≤ mergeIdx A x t)
    {y : E} (hy : y ∈ (algClustering A x t).clusters j) :
    algMergedCenter A x t y = (algClustering A x t).centers (mergeIdx A x t) := by
  classical
  have hyP : y ∈ streamPrefix x t := (algClustering A x t).cluster_subset j hy
  simp only [algMergedCenter, hyP, ↓reduceDIte]
  have hch : (((algClustering A x t).mem_iff y).1 hyP).choose = j := by
    by_contra hne
    exact Finset.disjoint_left.1 ((algClustering A x t).pairwise_disjoint hne)
      (((algClustering A x t).mem_iff y).1 hyP).choose_spec hy
  simp [hch, hj]

/-- If `y ∈ C_t^j` with `v_t < j`, then `algMergedCenter A x t y = c_t^j`. -/
theorem algMergedCenter_of_gt {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (t : Fin n) {j : Fin k} (hj : mergeIdx A x t < j)
    {y : E} (hy : y ∈ (algClustering A x t).clusters j) :
    algMergedCenter A x t y = (algClustering A x t).centers j := by
  classical
  have hyP : y ∈ streamPrefix x t := (algClustering A x t).cluster_subset j hy
  simp only [algMergedCenter, hyP, ↓reduceDIte]
  have hch : (((algClustering A x t).mem_iff y).1 hyP).choose = j := by
    by_contra hne
    exact Finset.disjoint_left.1 ((algClustering A x t).pairwise_disjoint hne)
      (((algClustering A x t).mem_iff y).1 hyP).choose_spec hy
  simp [hch, not_le.2 hj]

/-- For every `y`, `algMergedCenter A x t y` is one of the surviving centers
`{c_t^j | mergeIdx A x t ≤ j}`. -/
theorem algMergedCenter_mem_surviving {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (t : Fin n) (y : E) :
    ∃ j : Fin k, mergeIdx A x t ≤ j ∧
      algMergedCenter A x t y = (algClustering A x t).centers j := by
  classical
  by_cases hyP : y ∈ streamPrefix x t
  · obtain ⟨j, hj⟩ := ((algClustering A x t).mem_iff y).1 hyP
    by_cases hle : j ≤ mergeIdx A x t
    · exact ⟨mergeIdx A x t, le_rfl, algMergedCenter_of_le A x t hle hj⟩
    · exact ⟨j, le_of_lt (not_le.1 hle), algMergedCenter_of_gt A x t (not_le.1 hle) hj⟩
  · refine ⟨mergeIdx A x t, le_rfl, ?_⟩
    simp [algMergedCenter, hyP]

/-- **Lemma `lem:approx_upper_bound`** (`main.tex:373-389`):
for every time step `t`, the merged clustering satisfies
`∑ y ∈ streamPrefix x t, dist y (algMergedCenter A x t y) ^ 2 ≤
101 * α * optKMeansCost k (streamPrefix x t)`. -/
theorem alg_merged_cost_le {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (t : Fin n) :
    ∑ y ∈ streamPrefix x t, dist y (algMergedCenter A x t y) ^ 2 ≤
      101 * α * optKMeansCost k (streamPrefix x t) := by
  classical
  set Ct := algClustering A x t
  set vt := mergeIdx A x t
  rw [← Ct.toKPartition.sum_clusters (fun y ↦ dist y (algMergedCenter A x t y) ^ 2)]
  have hsplit :
      ∑ j : Fin k, ∑ y ∈ Ct.clusters j, dist y (algMergedCenter A x t y) ^ 2 =
        clusteringCost Ct +
          ∑ j ∈ Finset.univ.filter (· ≤ vt),
            ((Ct.clusters j).card : ℝ) * dist (Ct.centers j) (Ct.centers vt) ^ 2 := by
    rw [clusteringCost_eq_sum]
    have hsplit_univ : ∀ f : Fin k → ℝ,
        ∑ j : Fin k, f j =
          (∑ j ∈ Finset.univ.filter (· ≤ vt), f j) +
            ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ j ≤ vt), f j := fun f ↦
      (Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ vt) f).symm
    rw [hsplit_univ, hsplit_univ (fun j ↦ pointCost (Ct.clusters j) (Ct.centers j))]
    have hle_eq :
        ∑ j ∈ Finset.univ.filter (· ≤ vt),
            ∑ y ∈ Ct.clusters j, dist y (algMergedCenter A x t y) ^ 2 =
          (∑ j ∈ Finset.univ.filter (· ≤ vt), pointCost (Ct.clusters j) (Ct.centers j)) +
            ∑ j ∈ Finset.univ.filter (· ≤ vt),
              ((Ct.clusters j).card : ℝ) * dist (Ct.centers j) (Ct.centers vt) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hjle : j ≤ vt := (Finset.mem_filter.1 hj).2
      have hcongr : ∑ y ∈ Ct.clusters j, dist y (algMergedCenter A x t y) ^ 2 =
          pointCost (Ct.clusters j) (Ct.centers vt) := by
        rw [pointCost_eq_sum]
        exact Finset.sum_congr rfl fun y hy ↦ by rw [algMergedCenter_of_le A x t hjle hy]
      rw [hcongr]
      rcases (Ct.clusters j).eq_empty_or_nonempty with hemp | hne
      · simp [hemp]
      · have hmean : Ct.centers j = clusterMean (Ct.clusters j) :=
          algClustering_center_eq_mean A x t hne
        rw [pointCost_eq_oneMeansCost_add, ← hmean, oneMeansCost_eq_pointCost, ← hmean, dist_comm]
    have hgt_eq :
        ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ j ≤ vt),
            ∑ y ∈ Ct.clusters j, dist y (algMergedCenter A x t y) ^ 2 =
          ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ j ≤ vt),
            pointCost (Ct.clusters j) (Ct.centers j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjgt : vt < j := not_le.1 (Finset.mem_filter.1 hj).2
      rw [pointCost_eq_sum]
      exact Finset.sum_congr rfl fun y hy ↦ by rw [algMergedCenter_of_gt A x t hjgt hy]
    rw [hle_eq, hgt_eq]
    ring
  rw [hsplit]
  have hcond : ∑ j ∈ Finset.univ.filter (· ≤ vt),
      ((Ct.clusters j).card : ℝ) * dist (Ct.centers j) (Ct.centers vt) ^ 2 ≤
        100 * clusteringCost Ct := mergeCond_iff A x t vt |>.1 (mergeCond_mergeIdx A x t)
  have hcost : clusteringCost Ct ≤ α * optKMeansCost k (streamPrefix x t) :=
    algClustering_cost_le A x t
  linarith

/-- Selection probability $p_t = \min(1, \frac{20 k \ln k}{s_t})$ used by Algorithm 1 at step `t`
(`main.tex:363`, clamped to `[0, 1]`). -/
noncomputable def algProb {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (t : Fin n) : ℝ :=
  min 1 (20 * (k : ℝ) * Real.log (k : ℝ) / (algSize A x t : ℝ))

/-- `0 ≤ algProb A x t` whenever `1 ≤ k`. -/
theorem algProb_nonneg {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (hk : 1 ≤ k) (t : Fin n) : 0 ≤ algProb A x t := by
  unfold algProb
  apply le_min zero_le_one
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk1
  have hs : (0 : ℝ) ≤ (algSize A x t : ℝ) := Nat.cast_nonneg _
  positivity

/-- `algProb A x t ≤ 1`. -/
theorem algProb_le_one {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (t : Fin n) : algProb A x t ≤ 1 :=
  min_le_left _ _

/-- `algProb A x t ≤ 20 * k * log k / s_t`. -/
theorem algProb_le_ratio {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (t : Fin n) :
    algProb A x t ≤ 20 * (k : ℝ) * Real.log (k : ℝ) / (algSize A x t : ℝ) :=
  min_le_right _ _

/-- The product Bernoulli probability measure on `Fin n → Bool` governing Algorithm 1's independent
random choices (`main.tex:363`). -/
noncomputable def algMeasure {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (hk : 1 ≤ k) : Measure (Fin n → Bool) :=
  Measure.pi fun t : Fin n ↦
    ProbabilityTheory.bernoulliMeasure true false
      ⟨algProb A x t, algProb_nonneg A x hk t, algProb_le_one A x t⟩

/-- `algMeasure` is a probability measure. -/
instance isProbabilityMeasure_algMeasure {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (hk : 1 ≤ k) : IsProbabilityMeasure (algMeasure A x hk) := by
  unfold algMeasure
  infer_instance

/-- The set of centers output by Algorithm 1 for coin-flip outcome `b : Fin n → Bool`
(`main.tex:363-365`). -/
noncomputable def algOutput {n : ℕ} (x : Fin n → E) (b : Fin n → Bool) : Finset E := by
  classical
  exact (Finset.univ.filter fun t : Fin n ↦ b t = true).image x

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Membership in `algOutput`. -/
theorem mem_algOutput_iff {n : ℕ} (x : Fin n → E) (b : Fin n → Bool) (y : E) :
    y ∈ algOutput x b ↔ ∃ t : Fin n, b t = true ∧ x t = y := by
  classical
  simp [algOutput]

/-- Probability under `algMeasure` that none of the indices in `H : Finset (Fin n)` are selected.
-/
theorem algMeasure_forall_false {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (hk : 1 ≤ k) (H : Finset (Fin n)) :
    algMeasure A x hk {b : Fin n → Bool | ∀ t ∈ H, b t = false} =
      ∏ t ∈ H, ENNReal.ofReal (1 - algProb A x t) := by
  classical
  let s : Fin n → Set Bool := fun t ↦ if t ∈ H then {false} else Set.univ
  have hset : {b : Fin n → Bool | ∀ t ∈ H, b t = false} = Set.univ.pi s := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, s]
    constructor
    · intro h t
      by_cases ht : t ∈ H <;> simp [ht, h]
    · intro h t ht
      have := h t
      simpa [ht] using this
  rw [hset, algMeasure, Measure.pi_pi]
  have hterm : ∀ t : Fin n,
      ProbabilityTheory.bernoulliMeasure true false
        ⟨algProb A x t, algProb_nonneg A x hk t, algProb_le_one A x t⟩ (s t) =
      if t ∈ H then ENNReal.ofReal (1 - algProb A x t) else 1 := by
    intro t
    by_cases ht : t ∈ H
    · simp only [s, ht, ↓reduceIte]
      rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _
        (MeasurableSet.singleton false) (by simp) (by simp)]
      rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.2 (algProb_le_one A x t))]
      congr 1
    · simp only [s, ht, ↓reduceIte, measure_univ]
  simp_rw [hterm]
  rw [Finset.prod_ite_mem, Finset.univ_inter]

/-- Probability under `algMeasure` that a single coordinate `t` is selected (`b t = true`). -/
theorem algMeasure_coord_true {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (hk : 1 ≤ k) (t : Fin n) :
    algMeasure A x hk {b : Fin n → Bool | b t = true} = ENNReal.ofReal (algProb A x t) := by
  classical
  let s : Fin n → Set Bool := fun i ↦ if i = t then {true} else Set.univ
  have hset : {b : Fin n → Bool | b t = true} = Set.univ.pi s := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, s]
    constructor
    · intro h i
      by_cases hi : i = t
      · subst hi; simp [h]
      · simp [hi]
    · intro h
      have := h t
      simpa using this
  rw [hset, algMeasure, Measure.pi_pi]
  have hterm : ∀ i : Fin n,
      ProbabilityTheory.bernoulliMeasure true false
        ⟨algProb A x i, algProb_nonneg A x hk i, algProb_le_one A x i⟩ (s i) =
      if i = t then ENNReal.ofReal (algProb A x t) else 1 := by
    intro i
    by_cases hi : i = t
    · subst hi
      simp only [s, ↓reduceIte]
      rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _
        (MeasurableSet.singleton true) (by simp) (by simp)]
      rw [ENNReal.ofReal_eq_coe_nnreal (algProb_nonneg A x hk i)]
      congr 1
    · simp only [s, hi, ↓reduceIte, measure_univ]
  simp_rw [hterm]
  simp [Finset.prod_ite_eq']

/-- Count of arrival times `t` whose point `x t` is a good point of `S` with merged cluster size
`algSize A x t ≤ k * S.card`. -/
noncomputable def smallGoodCount {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    (x : Fin n → E) (S : Finset E) : ℕ := by
  classical
  exact (Finset.univ.filter fun t : Fin n ↦ x t ∈ goodPoints S ∧ algSize A x t ≤ k * S.card).card

/-! ### Approximation Factor Analysis (`lem:easy_clusters`, `lem:hard_clusters`, `thm:approx`) -/

/-- **Lemma `lem:easy_clusters`** (`main.tex:429-434`):
given an injective stream `x : Fin n → E`, an optimal `k`-clustering `Cstar` of `streamDataset x`,
and a nonempty cluster `Cstar.clusters i` such that at least half the good points
`g ∈ goodPoints (Cstar.clusters i)` have `algSize ≤ k * |C_*^i|`, Algorithm 1 selects some
good point `g ∈ goodPoints (Cstar.clusters i)` with probability at least `1 - 1 / k ^ 5`. -/
theorem easy_cluster_prob_ge {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    {x : Fin n → E} (hx : Function.Injective x) (hk : 1 ≤ k)
    (Cstar : KClustering k (streamDataset x)) (i : Fin k)
    (hne : (Cstar.clusters i).Nonempty)
    (heasy : (((goodPoints (Cstar.clusters i)).card : ℝ) / 2) ≤
      (smallGoodCount A x (Cstar.clusters i) : ℝ)) :
    ENNReal.ofReal (1 - 1 / (k : ℝ) ^ 5) ≤
      algMeasure A x hk {b | ∃ g ∈ goodPoints (Cstar.clusters i), g ∈ algOutput x b} := by
  classical
  have _ := hx
  set Ci := Cstar.clusters i
  set Gi := goodPoints Ci
  set H : Finset (Fin n) := Finset.univ.filter fun t : Fin n ↦
    x t ∈ Gi ∧ algSize A x t ≤ k * Ci.card
  have hH_card : H.card = smallGoodCount A x Ci := by
    unfold smallGoodCount
    rfl
  have heasy' : (Gi.card : ℝ) / 2 ≤ (H.card : ℝ) := by
    rw [hH_card]
    exact heasy
  set goodEv : Set (Fin n → Bool) := {b | ∃ g ∈ Gi, g ∈ algOutput x b}
  set badEv : Set (Fin n → Bool) := {b | ∀ t ∈ H, b t = false}
  have hGi_ne : Gi.Nonempty := goodPoints_nonempty hne
  have hGi_pos : (0 : ℝ) < Gi.card := Nat.cast_pos.2 hGi_ne.card_pos
  have hCi_pos : (0 : ℝ) < Ci.card := Nat.cast_pos.2 hne.card_pos
  have hsub : goodEvᶜ ⊆ badEv := by
    intro b hb t ht
    by_contra htrue
    have hbt : b t = true := by cases h : b t <;> simp_all
    have hxt_Gi : x t ∈ Gi := (Finset.mem_filter.1 ht).2.1
    exact hb ⟨x t, hxt_Gi, (mem_algOutput_iff x b (x t)).2 ⟨t, hbt, rfl⟩⟩
  have hbad_le : algMeasure A x hk badEv ≤ ENNReal.ofReal (1 / (k : ℝ) ^ 5) := by
    rw [algMeasure_forall_false A x hk H]
    by_cases hbig : 1 ≤ 10 * Real.log (k : ℝ) / (Gi.card : ℝ)
    · -- Every `t ∈ H` has `algProb A x t = 1`, and `H` is nonempty since `|H| ≥ |Gi|/2 > 0`.
      have hH_ne : H.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        rw [hemp, Finset.card_empty, Nat.cast_zero] at heasy'
        linarith
      obtain ⟨t₀, ht₀⟩ := hH_ne
      have hp1 : algProb A x t₀ = 1 := by
        unfold algProb
        apply min_eq_left
        have hs_le : (algSize A x t₀ : ℝ) ≤ (k : ℝ) * (Ci.card : ℝ) := by
          exact_mod_cast (Finset.mem_filter.1 ht₀).2.2
        have hs_pos : (0 : ℝ) < (algSize A x t₀ : ℝ) := Nat.cast_pos.2 (algSize_pos A x t₀)
        have hhalf : (Ci.card : ℝ) / 2 ≤ (Gi.card : ℝ) := card_goodPoints_ge_half Ci
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
        have hlog_nonneg : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
        have hstep1 : 10 * Real.log (k : ℝ) / (Gi.card : ℝ) ≤
            20 * (k : ℝ) * Real.log (k : ℝ) / ((k : ℝ) * (Ci.card : ℝ)) := by
          rw [div_le_div_iff₀ hGi_pos (mul_pos hk_pos hCi_pos)]
          have h1 : (Ci.card : ℝ) ≤ 2 * (Gi.card : ℝ) := by linarith
          have h2 : (Ci.card : ℝ) * (10 * (k : ℝ) * Real.log (k : ℝ)) ≤
              (2 * (Gi.card : ℝ)) * (10 * (k : ℝ) * Real.log (k : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
          linarith
        have hstep2 : 20 * (k : ℝ) * Real.log (k : ℝ) / ((k : ℝ) * (Ci.card : ℝ)) ≤
            20 * (k : ℝ) * Real.log (k : ℝ) / (algSize A x t₀ : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hs_pos hs_le
        linarith
      have hprod0 : ∏ t ∈ H, ENNReal.ofReal (1 - algProb A x t) = 0 := by
        apply Finset.prod_eq_zero ht₀
        simp [hp1]
      rw [hprod0]
      exact bot_le
    · push Not at hbig
      have hterm_le : ∀ t ∈ H,
          ENNReal.ofReal (1 - algProb A x t) ≤
            ENNReal.ofReal (Real.exp (-(10 * Real.log (k : ℝ) / (Gi.card : ℝ)))) := by
        intro t ht
        apply ENNReal.ofReal_le_ofReal
        have hs_le : (algSize A x t : ℝ) ≤ (k : ℝ) * (Ci.card : ℝ) := by
          exact_mod_cast (Finset.mem_filter.1 ht).2.2
        have hs_pos : (0 : ℝ) < (algSize A x t : ℝ) := Nat.cast_pos.2 (algSize_pos A x t)
        have hhalf : (Ci.card : ℝ) / 2 ≤ (Gi.card : ℝ) := card_goodPoints_ge_half Ci
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
        have hlog_nonneg : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
        have hratio_ge : 10 * Real.log (k : ℝ) / (Gi.card : ℝ) ≤
            20 * (k : ℝ) * Real.log (k : ℝ) / (algSize A x t : ℝ) := by
          have h1 : 10 * Real.log (k : ℝ) / (Gi.card : ℝ) ≤
              20 * (k : ℝ) * Real.log (k : ℝ) / ((k : ℝ) * (Ci.card : ℝ)) := by
            rw [div_le_div_iff₀ hGi_pos (mul_pos hk_pos hCi_pos)]
            have ha : (Ci.card : ℝ) ≤ 2 * (Gi.card : ℝ) := by linarith
            have hb : (Ci.card : ℝ) * (10 * (k : ℝ) * Real.log (k : ℝ)) ≤
                (2 * (Gi.card : ℝ)) * (10 * (k : ℝ) * Real.log (k : ℝ)) :=
              mul_le_mul_of_nonneg_right ha (by positivity)
            linarith
          have h2 : 20 * (k : ℝ) * Real.log (k : ℝ) / ((k : ℝ) * (Ci.card : ℝ)) ≤
              20 * (k : ℝ) * Real.log (k : ℝ) / (algSize A x t : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hs_pos hs_le
          exact h1.trans h2
        have hp_ge : 10 * Real.log (k : ℝ) / (Gi.card : ℝ) ≤ algProb A x t :=
          le_min (le_of_lt hbig) hratio_ge
        calc 1 - algProb A x t
            ≤ 1 - 10 * Real.log (k : ℝ) / (Gi.card : ℝ) := by linarith
          _ ≤ Real.exp (-(10 * Real.log (k : ℝ) / (Gi.card : ℝ))) := by
              linarith [Real.add_one_le_exp (-(10 * Real.log (k : ℝ) / (Gi.card : ℝ)))]
      calc ∏ t ∈ H, ENNReal.ofReal (1 - algProb A x t)
          ≤ ∏ _t ∈ H, ENNReal.ofReal (Real.exp (-(10 * Real.log (k : ℝ) / (Gi.card : ℝ)))) :=
            Finset.prod_le_prod fun t ht ↦ hterm_le t ht
        _ = ENNReal.ofReal (Real.exp (-(10 * Real.log (k : ℝ) / (Gi.card : ℝ)))) ^ H.card := by
            rw [Finset.prod_const]
        _ = ENNReal.ofReal (Real.exp (-(10 * Real.log (k : ℝ) / (Gi.card : ℝ))) ^ H.card) :=
            (ENNReal.ofReal_pow (Real.exp_pos _).le H.card).symm
        _ ≤ ENNReal.ofReal (1 / (k : ℝ) ^ 5) := by
            apply ENNReal.ofReal_le_ofReal
            rw [← Real.exp_nat_mul]
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
            have hlog_nonneg : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
            have hexp_le :
                (H.card : ℝ) * -(10 * Real.log (k : ℝ) / (Gi.card : ℝ)) ≤
                  -(5 * Real.log (k : ℝ)) := by
              have h1 : (Gi.card : ℝ) / 2 * (10 * Real.log (k : ℝ) / (Gi.card : ℝ)) ≤
                  (H.card : ℝ) * (10 * Real.log (k : ℝ) / (Gi.card : ℝ)) :=
                mul_le_mul_of_nonneg_right heasy' (by positivity)
              have hsimp : (Gi.card : ℝ) / 2 * (10 * Real.log (k : ℝ) / (Gi.card : ℝ)) =
                  5 * Real.log (k : ℝ) := by
                field_simp [hGi_pos.ne']
                ring
              linarith
            calc Real.exp ((H.card : ℝ) * -(10 * Real.log (k : ℝ) / (Gi.card : ℝ)))
                ≤ Real.exp (-(5 * Real.log (k : ℝ))) := Real.exp_le_exp.2 hexp_le
              _ = 1 / (k : ℝ) ^ 5 := by
                  rw [Real.exp_neg, ← Real.rpow_natCast (k : ℝ) 5, Real.rpow_def_of_pos hk_pos,
                    mul_comm, one_div]
                  norm_num
  have hmeas : MeasurableSet goodEv := .of_discrete
  have hcompl_le : algMeasure A x hk goodEvᶜ ≤ ENNReal.ofReal (1 / (k : ℝ) ^ 5) :=
    (measure_mono hsub).trans hbad_le
  have hcompl_eq : algMeasure A x hk goodEvᶜ = 1 - algMeasure A x hk goodEv :=
    prob_compl_eq_one_sub hmeas
  have h1 : 1 - ENNReal.ofReal (1 / (k : ℝ) ^ 5) ≤ algMeasure A x hk goodEv := by
    rw [hcompl_eq] at hcompl_le
    exact tsub_le_iff_left.2 ((tsub_le_iff_left.1 hcompl_le).trans_eq (add_comm _ _))
  have hof : ENNReal.ofReal (1 - 1 / (k : ℝ) ^ 5) ≤ 1 - ENNReal.ofReal (1 / (k : ℝ) ^ 5) := by
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
  exact hof.trans h1

/-- **Lemma `lem:hard_clusters`** (`main.tex:449-505`):
fix an injective stream `x : Fin n → E`, an offline `α`-approximation algorithm `A` (`1 ≤ α`),
and an optimal `k`-clustering `Cstar` of `streamDataset x` whose centers are cluster means.
If strictly less than half the good points `g ∈ goodPoints (Cstar.clusters i)` have
`algSize ≤ k * |C_*^i|`, then there exists `j : Fin k` with `|C_*^i| < |C_*^j|` and
`|C_*^i| * dist (Cstar.centers i) (Cstar.centers j) ^ 2 ≤ 1254 * α * optKMeansCost k X`. -/
theorem exists_larger_close_cluster {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    {x : Fin n → E} (hx : Function.Injective x) (hk : 1 ≤ k) (hα : 1 ≤ α)
    (Cstar : KClustering k (streamDataset x))
    (hopt : clusteringCost Cstar = optKMeansCost k (streamDataset x))
    (hmeans : ∀ r : Fin k, Cstar.centers r = clusterMean (Cstar.clusters r))
    (i : Fin k)
    (hhard : (smallGoodCount A x (Cstar.clusters i) : ℝ) <
      ((goodPoints (Cstar.clusters i)).card : ℝ) / 2) :
    ∃ j : Fin k, (Cstar.clusters i).card < (Cstar.clusters j).card ∧
      ((Cstar.clusters i).card : ℝ) * dist (Cstar.centers i) (Cstar.centers j) ^ 2 ≤
        1254 * α * optKMeansCost k (streamDataset x) := by
  classical
  let X := streamDataset x
  let Ci := Cstar.clusters i
  let Gi := goodPoints Ci
  let Lopt := optKMeansCost k X
  have hLopt_nonneg : 0 ≤ Lopt := optKMeansCost_nonneg k X
  -- Identify the indices of all points in `Gi`, split by `s(g) ≤ k |Ci|` vs `s(g) > k |Ci|`.
  set allIdx : Finset (Fin n) := Finset.univ.filter fun t : Fin n ↦ x t ∈ Gi
  set smallIdx : Finset (Fin n) :=
    Finset.univ.filter fun t : Fin n ↦ x t ∈ Gi ∧ algSize A x t ≤ k * Ci.card
  set bigIdx : Finset (Fin n) :=
    Finset.univ.filter fun t : Fin n ↦ x t ∈ Gi ∧ k * Ci.card < algSize A x t
  have hsmall_eq : smallIdx.card = smallGoodCount A x Ci := by
    unfold smallGoodCount
    rfl
  have hhard' : (smallIdx.card : ℝ) < (Gi.card : ℝ) / 2 := by
    rw [hsmall_eq]
    exact hhard
  have hall_img : allIdx.image x = Gi := by
    ext y
    simp only [allIdx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ht
    · intro hy
      have hyX : y ∈ X := Cstar.cluster_subset i (goodPoints_subset Ci hy)
      obtain ⟨t, rfl⟩ := (mem_streamDataset_iff x y).1 hyX
      exact ⟨t, hy, rfl⟩
  have hall_card : allIdx.card = Gi.card := by
    rw [← hall_img, Finset.card_image_of_injective _ hx]
  have hpart_card : smallIdx.card + bigIdx.card = allIdx.card := by
    have hunion : smallIdx ∪ bigIdx = allIdx := by
      ext t
      simp only [smallIdx, bigIdx, allIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hle : algSize A x t ≤ k * Ci.card
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, not_le.1 hle⟩
    have hdisj : Disjoint smallIdx bigIdx := by
      rw [Finset.disjoint_left]
      intro t h1 h2
      have a := (Finset.mem_filter.1 h1).2.2
      have b := (Finset.mem_filter.1 h2).2.2
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hbig_gt : (Gi.card : ℝ) / 2 < (bigIdx.card : ℝ) := by
    have hcast : (smallIdx.card : ℝ) + (bigIdx.card : ℝ) = (Gi.card : ℝ) := by
      rw [← hall_card]
      exact_mod_cast hpart_card
    linarith
  have hbig_ne : bigIdx.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hbig_gt
    linarith [Nat.cast_nonneg (α := ℝ) Gi.card]
  have hCi_pos : 0 < Ci.card := by
    have hGi_pos : 0 < Gi.card := by
      have : (0 : ℝ) < (Gi.card : ℝ) := by
        have h1 : (0 : ℝ) < (bigIdx.card : ℝ) := Nat.cast_pos.2 hbig_ne.card_pos
        have h2 : (bigIdx.card : ℝ) ≤ (Gi.card : ℝ) := by
          rw [← hall_card]
          exact_mod_cast (show bigIdx.card ≤ allIdx.card by omega)
        linarith
      exact_mod_cast this
    have hle : Gi.card ≤ Ci.card := Finset.card_le_card (goodPoints_subset Ci)
    omega
  have hCi_posR : (0 : ℝ) < (Ci.card : ℝ) := Nat.cast_pos.2 hCi_pos
  have hrat_nonneg : 0 ≤ α * Lopt / (Ci.card : ℝ) :=
    div_nonneg (mul_nonneg (by linarith) hLopt_nonneg) hCi_posR.le
  -- Step 1: Let `t` be the last time with `x t ∈ Gi` and `algSize A x t > k * Ci.card`.
  set t : Fin n := bigIdx.max' hbig_ne
  have ht_mem : t ∈ bigIdx := Finset.max'_mem bigIdx hbig_ne
  have hxt_Gi : x t ∈ Gi := (Finset.mem_filter.1 ht_mem).2.1
  have hst_gt : k * Ci.card < algSize A x t := (Finset.mem_filter.1 ht_mem).2.2
  -- Set `G = streamPrefix x t ∩ Gi`, and verify `|G| ≥ |Ci| / 4`.
  set G : Finset E := streamPrefix x t ∩ Gi
  have hG_ge_big : bigIdx.card ≤ G.card := by
    have hsub : bigIdx.image x ⊆ G := by
      intro y hy
      rcases Finset.mem_image.1 hy with ⟨s, hs, rfl⟩
      refine Finset.mem_inter.2 ⟨?_, (Finset.mem_filter.1 hs).2.1⟩
      exact (mem_streamPrefix_iff x t (x s)).2 ⟨s, Finset.le_max' bigIdx s hs, rfl⟩
    calc bigIdx.card = (bigIdx.image x).card := (Finset.card_image_of_injective _ hx).symm
      _ ≤ G.card := Finset.card_le_card hsub
  have hG_ge : (Ci.card : ℝ) / 4 ≤ (G.card : ℝ) := by
    have h1 : (bigIdx.card : ℝ) ≤ (G.card : ℝ) := by exact_mod_cast hG_ge_big
    have h2 : (Ci.card : ℝ) / 2 ≤ (Gi.card : ℝ) := card_goodPoints_ge_half Ci
    linarith
  have hG_pos : (0 : ℝ) < (G.card : ℝ) := by linarith
  -- Step 2: Let `Z = mergeCluster A x t`, `z = c_t^{v_t}`, find `j` with `|C_*^j ∩ Z| > |Ci|`.
  set Z : Finset E := mergeCluster A x t
  set z : E := (algClustering A x t).centers (mergeIdx A x t)
  have hZ_gt : k * Ci.card < Z.card := hst_gt
  have hZ_sub_X : Z ⊆ X :=
    (mergeCluster_subset_prefix A x t).trans (streamPrefix_subset_dataset x t)
  have hsum_inter : ∑ j : Fin k, (Cstar.clusters j ∩ Z).card = Z.card := by
    have h1 := Cstar.toKPartition.sum_clusters (fun y : E ↦ if y ∈ Z then (1 : ℕ) else 0)
    have hleft : ∀ j : Fin k,
        ∑ y ∈ Cstar.clusters j, (if y ∈ Z then (1 : ℕ) else 0) = (Cstar.clusters j ∩ Z).card := by
      intro j
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
    have hright : ∑ y ∈ X, (if y ∈ Z then (1 : ℕ) else 0) = Z.card := by
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext y
      simp only [Finset.mem_filter]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hZ_sub_X h, h⟩⟩
    calc ∑ j : Fin k, (Cstar.clusters j ∩ Z).card
        = ∑ j : Fin k, ∑ y ∈ Cstar.clusters j, (if y ∈ Z then (1 : ℕ) else 0) :=
          Finset.sum_congr rfl fun j _ ↦ (hleft j).symm
      _ = ∑ y ∈ X, (if y ∈ Z then (1 : ℕ) else 0) := h1
      _ = Z.card := hright
  have hex_j : ∃ j : Fin k, Ci.card < (Cstar.clusters j ∩ Z).card := by
    by_contra hall
    push Not at hall
    have hle : ∑ j : Fin k, (Cstar.clusters j ∩ Z).card ≤ ∑ _j : Fin k, Ci.card :=
      Finset.sum_le_sum fun j _ ↦ hall j
    rw [hsum_inter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  obtain ⟨j, hj_gt⟩ := hex_j
  set Y : Finset E := Cstar.clusters j ∩ Z
  set y : E := clusterMean Y
  have hCj_gt : Ci.card < (Cstar.clusters j).card :=
    lt_of_lt_of_le hj_gt (Finset.card_le_card Finset.inter_subset_left)
  have hY_gtR : (Ci.card : ℝ) < (Y.card : ℝ) := by exact_mod_cast hj_gt
  -- Helper: `oneMeansCost (Cstar.clusters r) ≤ Lopt` for any `r : Fin k`.
  have hcluster_le_Lopt : ∀ r : Fin k, oneMeansCost (Cstar.clusters r) ≤ Lopt := by
    intro r
    change oneMeansCost (Cstar.clusters r) ≤ optKMeansCost k (streamDataset x)
    rw [← hopt, clusteringCost_eq_sum]
    have hr_eq : oneMeansCost (Cstar.clusters r) =
        pointCost (Cstar.clusters r) (Cstar.centers r) := by
      rw [oneMeansCost_eq_pointCost, ← hmeans r]
    rw [hr_eq]
    exact Finset.single_le_sum (fun m _ ↦ pointCost_nonneg (Cstar.clusters m) (Cstar.centers m))
      (Finset.mem_univ r)
  -- Helper: `optKMeansCost k (streamPrefix x t) ≤ Lopt`.
  have hpref_opt_le : optKMeansCost k (streamPrefix x t) ≤ Lopt :=
    optKMeansCost_mono (streamPrefix_subset_dataset x t) hk
  have hmerged_le :
      ∑ u ∈ streamPrefix x t, dist u (algMergedCenter A x t u) ^ 2 ≤ 101 * α * Lopt :=
    (alg_merged_cost_le A x t).trans
      (mul_le_mul_of_nonneg_left hpref_opt_le (by positivity))
  -- Claim 1 (`main.tex:462`): for any `g ∈ Gi`, `|Ci| * dist (Cstar.centers i) g ^ 2 ≤ 2 * Lopt`.
  have hclaim1_any : ∀ g ∈ Gi, (Ci.card : ℝ) * dist (Cstar.centers i) g ^ 2 ≤ 2 * Lopt := by
    intro g hg
    have h1 := card_mul_dist_sq_le_of_mem_goodPoints hg
    have h2 : oneMeansCost Ci ≤ Lopt := hcluster_le_Lopt i
    have h3 : dist (Cstar.centers i) g = dist g (clusterMean Ci) := by
      rw [hmeans i, dist_comm]
    rw [h3]
    linarith
  have hclaim1 : (Ci.card : ℝ) * dist (Cstar.centers i) (x t) ^ 2 ≤ 2 * Lopt :=
    hclaim1_any (x t) hxt_Gi
  -- Claim 2 (`main.tex:467`): `|Ci| * dist (x t) z ^ 2 ≤ 526 * α * Lopt`.
  have hclaim2 : (Ci.card : ℝ) * dist (x t) z ^ 2 ≤ 526 * α * Lopt := by
    -- For every `u ∈ G`, `dist (x t) u ≤ Real.sqrt (8 * Lopt / Ci.card)`.
    have hxu : ∀ u ∈ G, dist (x t) u ≤ Real.sqrt (8 * Lopt / (Ci.card : ℝ)) := by
      intro u hu
      have huGi : u ∈ Gi := (Finset.mem_inter.1 hu).2
      have hd1 : dist (Cstar.centers i) (x t) ≤ Real.sqrt (2 * Lopt / (Ci.card : ℝ)) := by
        rw [Real.le_sqrt (dist_nonneg) (by positivity), le_div_iff₀ hCi_posR]
        linarith
      have hd2 : dist (Cstar.centers i) u ≤ Real.sqrt (2 * Lopt / (Ci.card : ℝ)) := by
        rw [Real.le_sqrt (dist_nonneg) (by positivity), le_div_iff₀ hCi_posR]
        linarith [hclaim1_any u huGi]
      calc dist (x t) u ≤ dist (x t) (Cstar.centers i) + dist (Cstar.centers i) u :=
            dist_triangle _ _ _
        _ = dist (Cstar.centers i) (x t) + dist (Cstar.centers i) u := by rw [dist_comm (x t)]
        _ ≤ Real.sqrt (2 * Lopt / (Ci.card : ℝ)) + Real.sqrt (2 * Lopt / (Ci.card : ℝ)) := by
            linarith
        _ = Real.sqrt (8 * Lopt / (Ci.card : ℝ)) := by
            have : (8 : ℝ) * Lopt / (Ci.card : ℝ) = (2 : ℝ) ^ 2 * (2 * Lopt / (Ci.card : ℝ)) := by
              ring
            rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
            ring
    by_cases hsmall : dist (x t) z ≤ Real.sqrt (8 * Lopt / (Ci.card : ℝ))
    · have hsq : dist (x t) z ^ 2 ≤ 8 * Lopt / (Ci.card : ℝ) := by
        have := (Real.le_sqrt (dist_nonneg) (by positivity)).1 hsmall
        exact this
      have hmul := (le_div_iff₀ hCi_posR).1 hsq
      nlinarith
    · push Not at hsmall
      -- For every `u ∈ G`, `dist (x t) z - √(8 Lopt / |Ci|) ≤ dist u (algMergedCenter A x t u)`.
      have hdiff_le : ∀ u ∈ G,
          dist (x t) z - Real.sqrt (8 * Lopt / (Ci.card : ℝ)) ≤
            dist u (algMergedCenter A x t u) := by
        intro u hu
        obtain ⟨m, hm_ge, hm_eq⟩ := algMergedCenter_mem_surviving A x t u
        have hz_le : dist (x t) z ≤ dist (x t) (algMergedCenter A x t u) := by
          rw [hm_eq, dist_comm (x t), dist_comm (x t)]
          exact algClustering_dist_mono A x t hm_ge
        have htri : dist (x t) (algMergedCenter A x t u) ≤
            dist (x t) u + dist u (algMergedCenter A x t u) := dist_triangle _ _ _
        linarith [hxu u hu]
      have hsum_sq :
          (G.card : ℝ) * (dist (x t) z - Real.sqrt (8 * Lopt / (Ci.card : ℝ))) ^ 2 ≤
            101 * α * Lopt := by
        calc (G.card : ℝ) * (dist (x t) z - Real.sqrt (8 * Lopt / (Ci.card : ℝ))) ^ 2
            = ∑ _u ∈ G, (dist (x t) z - Real.sqrt (8 * Lopt / (Ci.card : ℝ))) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ u ∈ G, dist u (algMergedCenter A x t u) ^ 2 := by
              apply Finset.sum_le_sum
              intro u hu
              have h1 := hdiff_le u hu
              have h0 : 0 ≤ dist (x t) z - Real.sqrt (8 * Lopt / (Ci.card : ℝ)) := by linarith
              nlinarith
          _ ≤ ∑ u ∈ streamPrefix x t, dist u (algMergedCenter A x t u) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun _ _ _ ↦ sq_nonneg _
          _ ≤ 101 * α * Lopt := hmerged_le
      have hsq_le :
          (dist (x t) z - Real.sqrt (8 * Lopt / (Ci.card : ℝ))) ^ 2 ≤
            404 * α * Lopt / (Ci.card : ℝ) := by
        have h1 : (dist (x t) z - Real.sqrt (8 * Lopt / (Ci.card : ℝ))) ^ 2 ≤
            101 * α * Lopt / (G.card : ℝ) := (le_div_iff₀' hG_pos).2 hsum_sq
        have h2 : 101 * α * Lopt / (G.card : ℝ) ≤ 101 * α * Lopt / ((Ci.card : ℝ) / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hG_ge
        have h3 : 101 * α * Lopt / ((Ci.card : ℝ) / 4) = 404 * α * Lopt / (Ci.card : ℝ) := by
          field_simp [hCi_posR.ne']
          ring
        linarith
      have hdist_le :
          dist (x t) z ≤
            Real.sqrt (404 * α * Lopt / (Ci.card : ℝ)) + Real.sqrt (8 * Lopt / (Ci.card : ℝ)) := by
        have hsub_le : dist (x t) z - Real.sqrt (8 * Lopt / (Ci.card : ℝ)) ≤
            Real.sqrt (404 * α * Lopt / (Ci.card : ℝ)) :=
          (Real.le_sqrt (by linarith) (by positivity)).2 hsq_le
        linarith
      -- Square and bound `(√404 + √8)^2 ≤ 526`.
      have hconst : (Real.sqrt 404 + Real.sqrt 8) ^ 2 ≤ 526 := by
        have hmul_sq : Real.sqrt 404 * Real.sqrt 8 ≤ 57 := by
          rw [← Real.sqrt_mul (by norm_num)]
          exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 404),
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
      have hsqrt_le :
          Real.sqrt (404 * α * Lopt / (Ci.card : ℝ)) + Real.sqrt (8 * Lopt / (Ci.card : ℝ)) ≤
            (Real.sqrt 404 + Real.sqrt 8) * Real.sqrt (α * Lopt / (Ci.card : ℝ)) := by
        have ha1 : 404 * α * Lopt / (Ci.card : ℝ) = 404 * (α * Lopt / (Ci.card : ℝ)) := by ring
        have ha2 : 8 * Lopt / (Ci.card : ℝ) ≤ 8 * (α * Lopt / (Ci.card : ℝ)) := by
          have h0 : 0 ≤ 8 * Lopt / (Ci.card : ℝ) :=
            div_nonneg (mul_nonneg (by norm_num) hLopt_nonneg) hCi_posR.le
          have heq : 8 * (α * Lopt / (Ci.card : ℝ)) = α * (8 * Lopt / (Ci.card : ℝ)) := by ring
          rw [heq]
          exact le_mul_of_one_le_left h0 hα
        rw [ha1, Real.sqrt_mul (by norm_num)]
        have h8 := Real.sqrt_le_sqrt ha2
        rw [Real.sqrt_mul (by norm_num)] at h8
        linarith
      have hdz : dist (x t) z ≤
          (Real.sqrt 404 + Real.sqrt 8) * Real.sqrt (α * Lopt / (Ci.card : ℝ)) :=
        hdist_le.trans hsqrt_le
      have hsq2 : dist (x t) z ^ 2 ≤
          (Real.sqrt 404 + Real.sqrt 8) ^ 2 * (α * Lopt / (Ci.card : ℝ)) := by
        have h1 : dist (x t) z ^ 2 ≤
            ((Real.sqrt 404 + Real.sqrt 8) * Real.sqrt (α * Lopt / (Ci.card : ℝ))) ^ 2 :=
          pow_le_pow_left₀ dist_nonneg hdz 2
        rw [mul_pow, Real.sq_sqrt hrat_nonneg] at h1
        exact h1
      have hsq3 : dist (x t) z ^ 2 ≤ 526 * (α * Lopt / (Ci.card : ℝ)) :=
        hsq2.trans (mul_le_mul_of_nonneg_right hconst hrat_nonneg)
      have hmul : (Ci.card : ℝ) * dist (x t) z ^ 2 ≤
          (Ci.card : ℝ) * (526 * (α * Lopt / (Ci.card : ℝ))) :=
        mul_le_mul_of_nonneg_left hsq3 hCi_posR.le
      have hsimp : (Ci.card : ℝ) * (526 * (α * Lopt / (Ci.card : ℝ))) = 526 * α * Lopt := by
        rw [← mul_assoc, mul_comm (Ci.card : ℝ) 526, mul_assoc,
          mul_div_cancel₀ _ hCi_posR.ne', mul_assoc]
      linarith
  -- Claim 3 (`main.tex:488`): `|Ci| * dist z y ^ 2 ≤ 101 * α * Lopt`.
  have hclaim3 : (Ci.card : ℝ) * dist z y ^ 2 ≤ 101 * α * Lopt := by
    have hY_sub_pref : Y ⊆ streamPrefix x t :=
      Finset.inter_subset_right.trans (mergeCluster_subset_prefix A x t)
    have hY_center : ∀ u ∈ Y, algMergedCenter A x t u = z := by
      intro u hu
      have huZ : u ∈ Z := (Finset.mem_inter.1 hu).2
      rcases (mem_mergeCluster_iff A x t u).1 huZ with ⟨m, hm, hum⟩
      exact algMergedCenter_of_le A x t hm hum
    have hcostY : pointCost Y z ≤ 101 * α * Lopt := by
      calc pointCost Y z
          = ∑ u ∈ Y, dist u (algMergedCenter A x t u) ^ 2 := by
            rw [pointCost_eq_sum]
            exact Finset.sum_congr rfl fun u hu ↦ by rw [hY_center u hu]
        _ ≤ ∑ u ∈ streamPrefix x t, dist u (algMergedCenter A x t u) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hY_sub_pref fun _ _ _ ↦ sq_nonneg _
        _ ≤ 101 * α * Lopt := hmerged_le
    rw [pointCost_eq_oneMeansCost_add] at hcostY
    have h1 : (Y.card : ℝ) * dist z y ^ 2 ≤ 101 * α * Lopt := by
      linarith [oneMeansCost_nonneg Y]
    exact (mul_le_mul_of_nonneg_right hY_gtR.le (sq_nonneg _)).trans h1
  -- Claim 4 (`main.tex:492`): `|Ci| * dist y (Cstar.centers j) ^ 2 ≤ Lopt`.
  have hclaim4 : (Ci.card : ℝ) * dist y (Cstar.centers j) ^ 2 ≤ Lopt := by
    have hcostY : pointCost Y (Cstar.centers j) ≤ Lopt := by
      calc pointCost Y (Cstar.centers j)
          ≤ pointCost (Cstar.clusters j) (Cstar.centers j) :=
            pointCost_mono Finset.inter_subset_left _
        _ = oneMeansCost (Cstar.clusters j) := by rw [oneMeansCost_eq_pointCost, hmeans j]
        _ ≤ Lopt := hcluster_le_Lopt j
    rw [pointCost_eq_oneMeansCost_add, dist_comm] at hcostY
    have h1 : (Y.card : ℝ) * dist y (Cstar.centers j) ^ 2 ≤ Lopt := by
      linarith [oneMeansCost_nonneg Y]
    exact (mul_le_mul_of_nonneg_right hY_gtR.le (sq_nonneg _)).trans h1
  -- Putting it all together (`main.tex:496-504`).
  refine ⟨j, hCj_gt, ?_⟩
  have htri : dist (Cstar.centers i) (Cstar.centers j) ≤
      dist (Cstar.centers i) (x t) + dist (x t) z + dist z y + dist y (Cstar.centers j) := by
    calc dist (Cstar.centers i) (Cstar.centers j)
        ≤ dist (Cstar.centers i) y + dist y (Cstar.centers j) := dist_triangle _ _ _
      _ ≤ dist (Cstar.centers i) z + dist z y + dist y (Cstar.centers j) := by
          linarith [dist_triangle (Cstar.centers i) z y]
      _ ≤ dist (Cstar.centers i) (x t) + dist (x t) z + dist z y + dist y (Cstar.centers j) := by
          linarith [dist_triangle (Cstar.centers i) (x t) z]
  set s := Real.sqrt (α * Lopt / (Ci.card : ℝ))
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hLopt_le_α : Lopt ≤ α * Lopt := le_mul_of_one_le_left hLopt_nonneg hα
  have hd1 : dist (Cstar.centers i) (x t) ≤ Real.sqrt 2 * s := by
    rw [← Real.sqrt_mul (by norm_num)]
    apply (Real.le_sqrt dist_nonneg (mul_nonneg (by norm_num) hrat_nonneg)).2
    have : 2 * (α * Lopt / (Ci.card : ℝ)) = 2 * α * Lopt / (Ci.card : ℝ) := by ring
    rw [this, le_div_iff₀ hCi_posR]
    linarith
  have hd2 : dist (x t) z ≤ Real.sqrt 526 * s := by
    rw [← Real.sqrt_mul (by norm_num)]
    apply (Real.le_sqrt dist_nonneg (mul_nonneg (by norm_num) hrat_nonneg)).2
    have : 526 * (α * Lopt / (Ci.card : ℝ)) = 526 * α * Lopt / (Ci.card : ℝ) := by ring
    rw [this, le_div_iff₀ hCi_posR]
    linarith
  have hd3 : dist z y ≤ Real.sqrt 101 * s := by
    rw [← Real.sqrt_mul (by norm_num)]
    apply (Real.le_sqrt dist_nonneg (mul_nonneg (by norm_num) hrat_nonneg)).2
    have : 101 * (α * Lopt / (Ci.card : ℝ)) = 101 * α * Lopt / (Ci.card : ℝ) := by ring
    rw [this, le_div_iff₀ hCi_posR]
    linarith
  have hd4 : dist y (Cstar.centers j) ≤ 1 * s := by
    rw [one_mul]
    apply (Real.le_sqrt dist_nonneg hrat_nonneg).2
    rw [le_div_iff₀ hCi_posR]
    linarith
  have hsum_le : dist (Cstar.centers i) (Cstar.centers j) ≤
      (Real.sqrt 2 + Real.sqrt 526 + Real.sqrt 101 + 1) * s := by
    linarith
  have hcoeff : Real.sqrt 2 + Real.sqrt 526 + Real.sqrt 101 + 1 ≤ 35.4 := by
    have h1 : Real.sqrt 2 ≤ 1.415 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have h2 : Real.sqrt 526 ≤ 22.935 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have h3 : Real.sqrt 101 ≤ 10.05 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith
  have hdist_le : dist (Cstar.centers i) (Cstar.centers j) ≤ 35.4 * s :=
    hsum_le.trans (mul_le_mul_of_nonneg_right hcoeff hs_nonneg)
  have hsq : dist (Cstar.centers i) (Cstar.centers j) ^ 2 ≤
      (35.4 : ℝ) ^ 2 * (α * Lopt / (Ci.card : ℝ)) := by
    have h1 : dist (Cstar.centers i) (Cstar.centers j) ^ 2 ≤ (35.4 * s) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg hdist_le 2
    rw [mul_pow, Real.sq_sqrt hrat_nonneg] at h1
    exact h1
  have h1254 : (35.4 : ℝ) ^ 2 ≤ 1254 := by norm_num
  have hsq' : dist (Cstar.centers i) (Cstar.centers j) ^ 2 ≤ 1254 * (α * Lopt / (Ci.card : ℝ)) :=
    hsq.trans (mul_le_mul_of_nonneg_right h1254 hrat_nonneg)
  have hmul : (Ci.card : ℝ) * dist (Cstar.centers i) (Cstar.centers j) ^ 2 ≤
      (Ci.card : ℝ) * (1254 * (α * Lopt / (Ci.card : ℝ))) :=
    mul_le_mul_of_nonneg_left hsq' hCi_posR.le
  have hsimp : (Ci.card : ℝ) * (1254 * (α * Lopt / (Ci.card : ℝ))) = 1254 * α * Lopt := by
    rw [← mul_assoc, mul_comm (Ci.card : ℝ) 1254, mul_assoc,
      mul_div_cancel₀ _ hCi_posR.ne', mul_assoc]
  linarith

/-- Helper chain induction for Theorem `thm:approx` (`main.tex:514-516`):
from any nonempty cluster `i`, following `exists_larger_close_cluster` terminates in at most
`k - 1` steps at some cluster `j` belonging to the easy set `T`, with `|C_*^i| ≤ |C_*^j|` and
`|C_*^i| * dist (c_*^i) (c_*^j) ^ 2 ≤ 1254 * α * k ^ 2 * optKMeansCost k X`. -/
private theorem exists_easy_chain {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    {x : Fin n → E} (hx : Function.Injective x) (hk : 1 ≤ k) (hα : 1 ≤ α)
    (Cstar : KClustering k (streamDataset x))
    (hopt : clusteringCost Cstar = optKMeansCost k (streamDataset x))
    (hmeans : ∀ r : Fin k, Cstar.centers r = clusterMean (Cstar.clusters r))
    (T : Finset (Fin k))
    (hT : ∀ r : Fin k, r ∈ T ↔
      (Cstar.clusters r).Nonempty ∧
      (((goodPoints (Cstar.clusters r)).card : ℝ) / 2) ≤
        (smallGoodCount A x (Cstar.clusters r) : ℝ)) :
    ∀ i : Fin k, (Cstar.clusters i).Nonempty →
      ∃ (m : ℕ) (j : Fin k), j ∈ T ∧ (Cstar.clusters i).card ≤ (Cstar.clusters j).card ∧
        m ≤ (Finset.univ.filter fun r : Fin k ↦
          (Cstar.clusters i).card < (Cstar.clusters r).card).card ∧
        dist (Cstar.centers i) (Cstar.centers j) ≤
          (m : ℝ) * Real.sqrt (1254 * α * optKMeansCost k (streamDataset x) /
            ((Cstar.clusters i).card : ℝ)) := by
  classical
  set Lopt := optKMeansCost k (streamDataset x)
  have hLopt_nonneg : 0 ≤ Lopt := optKMeansCost_nonneg k (streamDataset x)
  intro i
  induction hcnt :
      (Finset.univ.filter fun r : Fin k ↦ (Cstar.clusters i).card < (Cstar.clusters r).card).card
      using Nat.strong_induction_on generalizing i with
  | ind c ih =>
    intro hine
    by_cases hiT : i ∈ T
    · refine ⟨0, i, hiT, le_rfl, Nat.zero_le _, ?_⟩
      simp
    · have hhard : (smallGoodCount A x (Cstar.clusters i) : ℝ) <
          ((goodPoints (Cstar.clusters i)).card : ℝ) / 2 := by
        by_contra hge
        exact hiT ((hT i).2 ⟨hine, not_lt.1 hge⟩)
      obtain ⟨j₁, hj₁_gt, hj₁_dist⟩ :=
        exists_larger_close_cluster A hx hk hα Cstar hopt hmeans i hhard
      have hj₁_ne : (Cstar.clusters j₁).Nonempty :=
        Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hj₁_gt)
      have hsub_ssub :
          (Finset.univ.filter fun r : Fin k ↦
              (Cstar.clusters j₁).card < (Cstar.clusters r).card) ⊂
            (Finset.univ.filter fun r : Fin k ↦
              (Cstar.clusters i).card < (Cstar.clusters r).card) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          exact lt_trans hj₁_gt hr
        · intro heq
          have hmem : j₁ ∈ Finset.univ.filter fun r : Fin k ↦
              (Cstar.clusters i).card < (Cstar.clusters r).card :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hj₁_gt⟩
          rw [← heq] at hmem
          exact lt_irrefl _ (Finset.mem_filter.1 hmem).2
      have hcard_lt : (Finset.univ.filter fun r : Fin k ↦
          (Cstar.clusters j₁).card < (Cstar.clusters r).card).card < c :=
        hcnt ▸ Finset.card_lt_card hsub_ssub
      obtain ⟨m, j, hjT, hj_card, hm_le, hdist_j₁⟩ := ih _ hcard_lt j₁ rfl hj₁_ne
      refine ⟨m + 1, j, hjT, (le_of_lt hj₁_gt).trans hj_card, by omega, ?_⟩
      have hi_pos : (0 : ℝ) < ((Cstar.clusters i).card : ℝ) := Nat.cast_pos.2 hine.card_pos
      have hj₁_pos : (0 : ℝ) < ((Cstar.clusters j₁).card : ℝ) := Nat.cast_pos.2 hj₁_ne.card_pos
      have hstep : dist (Cstar.centers i) (Cstar.centers j₁) ≤
          Real.sqrt (1254 * α * Lopt / ((Cstar.clusters i).card : ℝ)) := by
        apply (Real.le_sqrt dist_nonneg (by positivity)).2
        rw [le_div_iff₀ hi_pos]
        linarith
      have hdiv_le : 1254 * α * Lopt / ((Cstar.clusters j₁).card : ℝ) ≤
          1254 * α * Lopt / ((Cstar.clusters i).card : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hi_pos (by exact_mod_cast le_of_lt hj₁_gt)
      have hsqrt_mono := Real.sqrt_le_sqrt hdiv_le
      calc dist (Cstar.centers i) (Cstar.centers j)
          ≤ dist (Cstar.centers i) (Cstar.centers j₁) +
              dist (Cstar.centers j₁) (Cstar.centers j) :=
            dist_triangle _ _ _
        _ ≤ Real.sqrt (1254 * α * Lopt / ((Cstar.clusters i).card : ℝ)) +
            (m : ℝ) * Real.sqrt (1254 * α * Lopt / ((Cstar.clusters i).card : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hsqrt_mono (Nat.cast_nonneg m)
            linarith
        _ = ((m + 1 : ℕ) : ℝ) * Real.sqrt (1254 * α * Lopt / ((Cstar.clusters i).card : ℝ)) := by
            push_cast
            ring

/-- **Theorem `thm:approx`** (`main.tex:416-418, 509-518`):
for any `k ≥ 2`, `α ≥ 1`, nonempty injective stream `x : Fin n → E` (`1 ≤ n`), and offline
`α`-approximation algorithm `A`, with probability at least `0.9` Algorithm 1 returns a nonempty
set of centers `C = algOutput x b` with
`centersCost (streamDataset x) C ≤ 1358 * α * k ^ 3 * optKMeansCost k (streamDataset x)`. -/
theorem alg_approx_guarantee {k n : ℕ} {α : ℝ} (A : OfflineApproxAlg E k α)
    {x : Fin n → E} (hx : Function.Injective x) (hk : 2 ≤ k) (hn : 1 ≤ n) (hα : 1 ≤ α) :
    (9 / 10 : ℝ≥0∞) ≤
      algMeasure A x (by omega)
        {b | (algOutput x b).Nonempty ∧
          centersCost (streamDataset x) (algOutput x b) ≤
            1358 * α * (k : ℝ) ^ 3 * optKMeansCost k (streamDataset x)} := by
  classical
  set X := streamDataset x
  set Lopt := optKMeansCost k X
  have hk1 : 1 ≤ k := by omega
  have hLopt_nonneg : 0 ≤ Lopt := optKMeansCost_nonneg k X
  obtain ⟨Cstar, hopt, hmeans⟩ := exists_opt_kClustering hk1 X
  set T : Finset (Fin k) := Finset.univ.filter fun r : Fin k ↦
    (Cstar.clusters r).Nonempty ∧
    (((goodPoints (Cstar.clusters r)).card : ℝ) / 2) ≤
      (smallGoodCount A x (Cstar.clusters r) : ℝ)
  have hT_iff : ∀ r : Fin k, r ∈ T ↔
      (Cstar.clusters r).Nonempty ∧
      (((goodPoints (Cstar.clusters r)).card : ℝ) / 2) ≤
        (smallGoodCount A x (Cstar.clusters r) : ℝ) := by
    intro r
    simp [T]
  -- Event `goodAll`: for every `r ∈ T`, Algorithm 1 selects some good point
  -- `g ∈ goodPoints (Cstar.clusters r)`.
  set goodAll : Set (Fin n → Bool) :=
    {b | ∀ r ∈ T, ∃ g ∈ goodPoints (Cstar.clusters r), g ∈ algOutput x b}
  -- Union bound: `algMeasure goodAllᶜ ≤ |T| / k^5 ≤ 1 / k^4 ≤ 1 / 16 < 1 / 10`.
  have hbad_bound : algMeasure A x hk1 goodAllᶜ ≤ (1 / 10 : ℝ≥0∞) := by
    have hcov : goodAllᶜ ⊆
        ⋃ r ∈ T, {b | ¬ ∃ g ∈ goodPoints (Cstar.clusters r), g ∈ algOutput x b} := by
      intro b hb
      simp only [goodAll, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hb
      rcases hb with ⟨r, hr, hnot⟩
      exact Set.mem_biUnion hr hnot
    have hsingle : ∀ r ∈ T,
        algMeasure A x hk1 {b | ¬ ∃ g ∈ goodPoints (Cstar.clusters r), g ∈ algOutput x b} ≤
          ENNReal.ofReal (1 / (k : ℝ) ^ 5) := by
      intro r hr
      have ⟨hrne, hreasy⟩ := (hT_iff r).1 hr
      have hprob := easy_cluster_prob_ge A hx hk1 Cstar r hrne hreasy
      have hmeas : MeasurableSet {b : Fin n → Bool |
          ∃ g ∈ goodPoints (Cstar.clusters r), g ∈ algOutput x b} := .of_discrete
      have hcompl : algMeasure A x hk1
          {b | ¬ ∃ g ∈ goodPoints (Cstar.clusters r), g ∈ algOutput x b} =
          1 - algMeasure A x hk1
            {b | ∃ g ∈ goodPoints (Cstar.clusters r), g ∈ algOutput x b} :=
        prob_compl_eq_one_sub hmeas
      rw [hcompl]
      have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hle1 : 1 / (k : ℝ) ^ 5 ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (1 : ℝ) ≤ (k : ℝ) := by linarith
        exact one_le_pow₀ this
      have hsum1 :
          ENNReal.ofReal (1 - 1 / (k : ℝ) ^ 5) + ENNReal.ofReal (1 / (k : ℝ) ^ 5) = 1 := by
        rw [← ENNReal.ofReal_add (by linarith) (by positivity)]
        simp
      have hle_add : (1 : ℝ≥0∞) ≤
          algMeasure A x hk1 {b | ∃ g ∈ goodPoints (Cstar.clusters r), g ∈ algOutput x b} +
            ENNReal.ofReal (1 / (k : ℝ) ^ 5) :=
        hsum1.symm.le.trans (add_le_add_left hprob _)
      exact tsub_le_iff_left.2 hle_add
    calc algMeasure A x hk1 goodAllᶜ
        ≤ algMeasure A x hk1
            (⋃ r ∈ T, {b | ¬ ∃ g ∈ goodPoints (Cstar.clusters r), g ∈ algOutput x b}) :=
          measure_mono hcov
      _ ≤ ∑ r ∈ T, algMeasure A x hk1
            {b | ¬ ∃ g ∈ goodPoints (Cstar.clusters r), g ∈ algOutput x b} :=
          measure_biUnion_finset_le T _
      _ ≤ ∑ _r ∈ T, ENNReal.ofReal (1 / (k : ℝ) ^ 5) := Finset.sum_le_sum hsingle
      _ = (T.card : ℝ≥0∞) * ENNReal.ofReal (1 / (k : ℝ) ^ 5) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ≥0∞) * ENNReal.ofReal (1 / (k : ℝ) ^ 5) := by
          gcongr
          exact_mod_cast (Finset.card_le_univ T).trans_eq (Fintype.card_fin k)
      _ = ENNReal.ofReal ((k : ℝ) * (1 / (k : ℝ) ^ 5)) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (1 / 10 : ℝ) := by
          apply ENNReal.ofReal_le_ofReal
          have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hk4 : (16 : ℝ) ≤ (k : ℝ) ^ 4 := by
            calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
              _ ≤ (k : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hkR 4
          have hpow : (k : ℝ) * (1 / (k : ℝ) ^ 5) = 1 / (k : ℝ) ^ 4 := by
            field_simp [(by linarith : (k : ℝ) ≠ 0)]
          rw [hpow]
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
      _ = (1 / 10 : ℝ≥0∞) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  -- Show `goodAll` implies both `(algOutput x b).Nonempty` and the `1358 α k^3 Lopt` cost bound.
  have hgood_sub : goodAll ⊆
      {b | (algOutput x b).Nonempty ∧
        centersCost X (algOutput x b) ≤ 1358 * α * (k : ℝ) ^ 3 * Lopt} := by
    intro b hb
    -- First, `X` is nonempty (since `1 ≤ n`), so some optimal cluster `i₀` is nonempty; chaining
    -- from `i₀` lands in `T`, showing `T` is nonempty and hence `algOutput x b` is nonempty.
    have hX_ne : X.Nonempty := ⟨x ⟨0, hn⟩, (mem_streamDataset_iff x _).2 ⟨⟨0, hn⟩, rfl⟩⟩
    obtain ⟨x₀, hx₀⟩ := hX_ne
    obtain ⟨i₀, hi₀⟩ := (Cstar.mem_iff x₀).1 hx₀
    obtain ⟨_, j₀, hj₀T, _, _, _⟩ :=
      exists_easy_chain A hx hk1 hα Cstar hopt hmeans T hT_iff i₀ ⟨x₀, hi₀⟩
    obtain ⟨g₀, _, hg₀_out⟩ := hb j₀ hj₀T
    refine ⟨⟨g₀, hg₀_out⟩, ?_⟩
    rw [centersCost_eq_sum_clusters Cstar.toKPartition (algOutput x b)]
    have hper_cluster : ∀ i : Fin k,
        centersCost (Cstar.clusters i) (algOutput x b) ≤ 1358 * α * (k : ℝ) ^ 2 * Lopt := by
      intro i
      rcases (Cstar.clusters i).eq_empty_or_nonempty with hemp | hine
      · simp only [hemp, centersCost_eq_sum, Finset.sum_empty]
        positivity
      · obtain ⟨m, j, hjT, hj_card, hm_le, hdist_ij⟩ :=
          exists_easy_chain A hx hk1 hα Cstar hopt hmeans T hT_iff i hine
        obtain ⟨g, hg_good, hg_out⟩ := hb j hjT
        have hm_lt_k : m ≤ k :=
          hm_le.trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k))
        have hi_pos : (0 : ℝ) < ((Cstar.clusters i).card : ℝ) := Nat.cast_pos.2 hine.card_pos
        have hj_cardR : ((Cstar.clusters i).card : ℝ) ≤ ((Cstar.clusters j).card : ℝ) := by
          exact_mod_cast hj_card
        -- `|C_*^i| * dist (Cstar.centers j) g ^ 2 ≤ 2 * Lopt`.
        have hgj_sq : ((Cstar.clusters i).card : ℝ) * dist (Cstar.centers j) g ^ 2 ≤ 2 * Lopt := by
          have h1 := card_mul_dist_sq_le_of_mem_goodPoints hg_good
          rw [hmeans j, dist_comm]
          have h2 : oneMeansCost (Cstar.clusters j) ≤ Lopt := by
            change oneMeansCost (Cstar.clusters j) ≤ optKMeansCost k (streamDataset x)
            rw [← hopt, clusteringCost_eq_sum]
            have hjeq : oneMeansCost (Cstar.clusters j) =
                pointCost (Cstar.clusters j) (Cstar.centers j) := by
              rw [oneMeansCost_eq_pointCost, ← hmeans j]
            rw [hjeq]
            exact Finset.single_le_sum
              (fun r _ ↦ pointCost_nonneg (Cstar.clusters r) (Cstar.centers r))
              (Finset.mem_univ j)
          nlinarith [sq_nonneg (dist g (clusterMean (Cstar.clusters j)))]
        -- Triangle inequality: `dist c_*^i g ≤ (√1254 + √2) * k * √(α Lopt / |C_*^i|)`.
        have hdist_ig : dist (Cstar.centers i) g ≤
            (Real.sqrt 1254 + Real.sqrt 2) * (k : ℝ) *
              Real.sqrt (α * Lopt / ((Cstar.clusters i).card : ℝ)) := by
          have htri : dist (Cstar.centers i) g ≤
              dist (Cstar.centers i) (Cstar.centers j) + dist (Cstar.centers j) g :=
            dist_triangle _ _ _
          have hmR : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm_lt_k
          have hterm1 : dist (Cstar.centers i) (Cstar.centers j) ≤
              Real.sqrt 1254 * (k : ℝ) * Real.sqrt (α * Lopt / ((Cstar.clusters i).card : ℝ)) := by
            have h1 : 1254 * α * Lopt / ((Cstar.clusters i).card : ℝ) =
                1254 * (α * Lopt / ((Cstar.clusters i).card : ℝ)) := by ring
            rw [h1, Real.sqrt_mul (by norm_num)] at hdist_ij
            calc dist (Cstar.centers i) (Cstar.centers j)
                ≤ (m : ℝ) * (Real.sqrt 1254 *
                    Real.sqrt (α * Lopt / ((Cstar.clusters i).card : ℝ))) :=
                  hdist_ij
              _ ≤ (k : ℝ) * (Real.sqrt 1254 *
                    Real.sqrt (α * Lopt / ((Cstar.clusters i).card : ℝ))) :=
                  mul_le_mul_of_nonneg_right hmR (by positivity)
              _ = Real.sqrt 1254 * (k : ℝ) *
                    Real.sqrt (α * Lopt / ((Cstar.clusters i).card : ℝ)) := by
                  ring
          have hterm2 : dist (Cstar.centers j) g ≤
              Real.sqrt 2 * (k : ℝ) * Real.sqrt (α * Lopt / ((Cstar.clusters i).card : ℝ)) := by
            have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            have hsq : dist (Cstar.centers j) g ^ 2 ≤
                2 * (α * Lopt / ((Cstar.clusters i).card : ℝ)) := by
              have : 2 * (α * Lopt / ((Cstar.clusters i).card : ℝ)) =
                  2 * α * Lopt / ((Cstar.clusters i).card : ℝ) := by ring
              rw [this, le_div_iff₀ hi_pos]
              nlinarith
            have h2 := (Real.le_sqrt dist_nonneg (by positivity)).2 hsq
            rw [Real.sqrt_mul (by norm_num)] at h2
            calc dist (Cstar.centers j) g
                ≤ Real.sqrt 2 * Real.sqrt (α * Lopt / ((Cstar.clusters i).card : ℝ)) := h2
              _ ≤ Real.sqrt 2 *
                    ((k : ℝ) * Real.sqrt (α * Lopt / ((Cstar.clusters i).card : ℝ))) := by
                  gcongr
                  exact le_mul_of_one_le_left (Real.sqrt_nonneg _) hk1R
              _ = Real.sqrt 2 * (k : ℝ) *
                    Real.sqrt (α * Lopt / ((Cstar.clusters i).card : ℝ)) := by
                  ring
          linarith
        have hconst1357 : (Real.sqrt 1254 + Real.sqrt 2) ^ 2 ≤ 1357 := by
          have h1 : Real.sqrt 1254 ≤ 35.42 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
          have h2 : Real.sqrt 2 ≤ 1.415 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
          nlinarith [Real.sqrt_nonneg 1254, Real.sqrt_nonneg 2]
        have hsq_ig : ((Cstar.clusters i).card : ℝ) * dist (Cstar.centers i) g ^ 2 ≤
            1357 * α * (k : ℝ) ^ 2 * Lopt := by
          have hposR : 0 ≤ (Real.sqrt 1254 + Real.sqrt 2) * (k : ℝ) *
              Real.sqrt (α * Lopt / ((Cstar.clusters i).card : ℝ)) := by positivity
          have h1 : dist (Cstar.centers i) g ^ 2 ≤
              ((Real.sqrt 1254 + Real.sqrt 2) * (k : ℝ) *
                Real.sqrt (α * Lopt / ((Cstar.clusters i).card : ℝ))) ^ 2 := by
            nlinarith [dist_nonneg (x := Cstar.centers i) (y := g)]
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h1
          have h2 : dist (Cstar.centers i) g ^ 2 ≤
              1357 * (k : ℝ) ^ 2 * (α * Lopt / ((Cstar.clusters i).card : ℝ)) :=
            h1.trans (by
              have hfac : 0 ≤ (k : ℝ) ^ 2 * (α * Lopt / ((Cstar.clusters i).card : ℝ)) := by
                positivity
              nlinarith)
          have hmul := mul_le_mul_of_nonneg_left h2 hi_pos.le
          have hsimp : ((Cstar.clusters i).card : ℝ) *
              (1357 * (k : ℝ) ^ 2 * (α * Lopt / ((Cstar.clusters i).card : ℝ))) =
              1357 * α * (k : ℝ) ^ 2 * Lopt := by
            rw [← mul_assoc, mul_comm ((Cstar.clusters i).card : ℝ) (1357 * (k : ℝ) ^ 2),
              mul_assoc, mul_div_cancel₀ _ hi_pos.ne']
            ring
          linarith
        have hCi_le_Lopt : oneMeansCost (Cstar.clusters i) ≤ Lopt := by
          change oneMeansCost (Cstar.clusters i) ≤ optKMeansCost k (streamDataset x)
          rw [← hopt, clusteringCost_eq_sum]
          have hieq : oneMeansCost (Cstar.clusters i) =
              pointCost (Cstar.clusters i) (Cstar.centers i) := by
            rw [oneMeansCost_eq_pointCost, ← hmeans i]
          rw [hieq]
          exact Finset.single_le_sum
            (fun r _ ↦ pointCost_nonneg (Cstar.clusters r) (Cstar.centers r))
            (Finset.mem_univ i)
        calc centersCost (Cstar.clusters i) (algOutput x b)
            ≤ pointCost (Cstar.clusters i) g := centersCost_le_pointCost hg_out
          _ = oneMeansCost (Cstar.clusters i) +
              ((Cstar.clusters i).card : ℝ) * dist g (clusterMean (Cstar.clusters i)) ^ 2 :=
              pointCost_eq_oneMeansCost_add _ _
          _ = oneMeansCost (Cstar.clusters i) +
              ((Cstar.clusters i).card : ℝ) * dist (Cstar.centers i) g ^ 2 := by
              rw [hmeans i, dist_comm]
          _ ≤ Lopt + 1357 * α * (k : ℝ) ^ 2 * Lopt := by linarith
          _ ≤ 1358 * α * (k : ℝ) ^ 2 * Lopt := by
              have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
                have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
                exact one_le_pow₀ this
              have hαk2 : (1 : ℝ) ≤ α * (k : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hα hk2
              have hL1 : Lopt ≤ α * (k : ℝ) ^ 2 * Lopt := le_mul_of_one_le_left hLopt_nonneg hαk2
              linarith
    calc ∑ i : Fin k, centersCost (Cstar.clusters i) (algOutput x b)
        ≤ ∑ _i : Fin k, 1358 * α * (k : ℝ) ^ 2 * Lopt :=
          Finset.sum_le_sum fun i _ ↦ hper_cluster i
      _ = (k : ℝ) * (1358 * α * (k : ℝ) ^ 2 * Lopt) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 1358 * α * (k : ℝ) ^ 3 * Lopt := by ring
  have hmeas_good : MeasurableSet goodAll := .of_discrete
  have hgood_ge : (9 / 10 : ℝ≥0∞) ≤ algMeasure A x hk1 goodAll := by
    have hcompl_eq : algMeasure A x hk1 goodAllᶜ = 1 - algMeasure A x hk1 goodAll :=
      prob_compl_eq_one_sub hmeas_good
    rw [hcompl_eq] at hbad_bound
    have h910 : (9 / 10 : ℝ≥0∞) + 1 / 10 = 1 := by
      have h1 : (9 / 10 : ℝ≥0∞) = ENNReal.ofReal (9 / 10 : ℝ) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
      have h2 : (1 / 10 : ℝ≥0∞) = ENNReal.ofReal (1 / 10 : ℝ) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      rw [h1, h2, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    have h := tsub_le_iff_right.1 hbad_bound
    have h' : (9 / 10 : ℝ≥0∞) + 1 / 10 ≤ algMeasure A x hk1 goodAll + 1 / 10 := by
      rw [h910, add_comm]
      exact h
    exact (ENNReal.add_le_add_iff_right (by norm_num)).1 h'
  exact hgood_ge.trans (measure_mono hgood_sub)

end Algorithm1

end Papers.arxiv_2012_14512
