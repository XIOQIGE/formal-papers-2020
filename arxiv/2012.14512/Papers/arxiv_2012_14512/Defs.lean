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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for No-Substitution k-Means Clustering with Adversarial Order

This module defines the fundamental objects from Robi Bhattacharjee and Michal Moshkovitz,
*No-substitution k-means Clustering with Adversarial Order* (`arXiv:2012.14512`):

- $k$-clusterings (`KClustering`), partitions (`KPartition`), $k$-means costs (`clusteringCost`,
  `centersCost`, `optKMeansCost`, `pointCost`, `oneMeansCost`), and cluster means (`clusterMean`).
- The center-shifting lemma (`lem:center_change`, `main.tex:292-294`) and Euclidean variance vs.
  diameter bounds (`two_mul_card_mul_oneMeansCost`, `oneMeansCost_le_card_div_two_mul_diam_sq`).
- $\ell$-diameter (`ellDiam`), $(\alpha, k)$-sequences (`IsAlphaKSeq`, `dfn:alpha-seq`,
  `main.tex:311-313`), and the Online Center measure $\mathrm{OC}_k(X)$ (`onlineCenterMeasure`,
  `main.tex:171-174`).
- Good points (`goodPoints`, `def:good`, `main.tex:401-403`) and `card_goodPoints_ge_half`
  (`lem:good`, `main.tex:405-407`).
- Aspect ratio (`aspectRatio`, `main.tex:655-657`).
- Randomized online no-substitution streaming algorithms (`OnlineClusteringAlg`,
  `IsAlphaApproxAlg`, `alg:intro_online_setting`, `main.tex:116-128`).
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2012_14512

/-! ### Partitions, k-Clusterings, and k-Means Costs -/

/-- A partition of a finite point set `X` into `k` pairwise disjoint clusters. -/
@[ext]
structure KPartition {E : Type*} (k : ℕ) (X : Finset E) where
  /-- The `k` clusters forming the partition. -/
  clusters : Fin k → Finset E
  /-- Distinct clusters are pairwise disjoint. -/
  pairwise_disjoint : Pairwise fun i j ↦ Disjoint (clusters i) (clusters j)
  /-- The union of the clusters equals `X`. -/
  mem_iff : ∀ x, x ∈ X ↔ ∃ i, x ∈ clusters i

/-- A `k`-clustering of a finite point set `X` consists of a `k`-partition of `X` together with
a chosen center for each cluster (`main.tex:148`). -/
@[ext]
structure KClustering {E : Type*} (k : ℕ) (X : Finset E) extends KPartition k X where
  /-- The cluster center assigned to each cluster. -/
  centers : Fin k → E

section PartitionAPI

variable {E : Type*}

/-- Every cluster of a `KPartition` is a subset of `X`. -/
theorem KPartition.cluster_subset {k : ℕ} {X : Finset E} (P : KPartition k X) (i : Fin k) :
    P.clusters i ⊆ X := fun _ hx ↦ (P.mem_iff _).2 ⟨i, hx⟩

/-- Summing a function over `X` equals summing over all clusters of a `KPartition`. -/
theorem KPartition.sum_clusters {M : Type*} [AddCommMonoid M] {k : ℕ} {X : Finset E}
    (P : KPartition k X) (f : E → M) :
    ∑ i : Fin k, ∑ x ∈ P.clusters i, f x = ∑ x ∈ X, f x := by
  classical
  have hbi : Finset.univ.biUnion P.clusters = X := by
    ext x
    simp [P.mem_iff]
  calc ∑ i : Fin k, ∑ x ∈ P.clusters i, f x
      = ∑ x ∈ Finset.univ.biUnion P.clusters, f x := by
        symm
        apply Finset.sum_biUnion
        intro i _ j _ hij
        exact P.pairwise_disjoint hij
    _ = ∑ x ∈ X, f x := by rw [hbi]

/-- The sum of cluster cardinalities equals `X.card`. -/
theorem KPartition.sum_card {k : ℕ} {X : Finset E} (P : KPartition k X) :
    ∑ i : Fin k, (P.clusters i).card = X.card := by
  simpa using P.sum_clusters (fun _ ↦ (1 : ℕ))

/-- Given any `k` with `1 ≤ k` and any `X : Finset E`, there exists a trivial `KPartition k X`. -/
def KPartition.trivial {k : ℕ} (hk : 0 < k) (X : Finset E) : KPartition k X where
  clusters i := if i.val = 0 then X else ∅
  pairwise_disjoint i j hij := by
    dsimp only
    by_cases hi : i.val = 0
    · have hj : j.val ≠ 0 := fun h ↦ hij (Fin.ext (hi.trans h.symm))
      simp [hi, hj]
    · simp [hi]
  mem_iff x := by
    constructor
    · intro hx
      exact ⟨⟨0, hk⟩, by simp [hx]⟩
    · rintro ⟨i, hi⟩
      by_cases h0 : i.val = 0
      · simpa [h0] using hi
      · simp [h0] at hi

/-- Restricting a `KPartition k X` to a subset `Y ⊆ X` yields a `KPartition k Y`. -/
noncomputable def KPartition.restrict {k : ℕ} {X Y : Finset E} (P : KPartition k X)
    (hYX : Y ⊆ X) : KPartition k Y := by
  classical
  exact
    { clusters := fun i ↦ P.clusters i ∩ Y
      pairwise_disjoint := fun i j hij ↦
        (P.pairwise_disjoint hij).mono Finset.inter_subset_left Finset.inter_subset_left
      mem_iff := fun x ↦ by
        constructor
        · intro hx
          obtain ⟨i, hi⟩ := (P.mem_iff x).1 (hYX hx)
          exact ⟨i, Finset.mem_inter.2 ⟨hi, hx⟩⟩
        · rintro ⟨i, hi⟩
          exact (Finset.mem_inter.1 hi).2 }

/-- Restricting a `KClustering k X` to a subset `Y ⊆ X` preserves centers and does not increase
the clustering cost. -/
noncomputable def KClustering.restrict {k : ℕ} {X Y : Finset E} (C : KClustering k X)
    (hYX : Y ⊆ X) : KClustering k Y where
  toKPartition := C.toKPartition.restrict hYX
  centers := C.centers

/-- Build a `KPartition k X` from any assignment `f : X → Fin k`. -/
noncomputable def KPartition.ofAssignment {k : ℕ} {X : Finset E} (f : X → Fin k) :
    KPartition k X := by
  classical
  exact
    { clusters := fun i ↦
        (Finset.univ.filter fun x : X ↦ f x = i).map ⟨Subtype.val, Subtype.val_injective⟩
      pairwise_disjoint := fun i j hij ↦ by
        dsimp only
        rw [Finset.disjoint_left]
        intro x hxi hxj
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk] at hxi hxj
        rcases hxi with ⟨⟨a, ha⟩, hfa, rfl⟩
        rcases hxj with ⟨⟨b, hb⟩, hfb, hab⟩
        have heq : (⟨a, ha⟩ : X) = ⟨b, hb⟩ := Subtype.ext hab.symm
        rw [← heq] at hfb
        exact hij (hfa.symm.trans hfb)
      mem_iff := fun x ↦ by
        constructor
        · intro hx
          refine ⟨f ⟨x, hx⟩, ?_⟩
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk]
          exact ⟨⟨x, hx⟩, rfl, rfl⟩
        · rintro ⟨i, hi⟩
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk] at hi
          rcases hi with ⟨⟨a, ha⟩, _, rfl⟩
          exact ha }

/-- Membership in a cluster of `KPartition.ofAssignment`. -/
theorem KPartition.mem_ofAssignment_iff {k : ℕ} {X : Finset E} (f : X → Fin k) (i : Fin k)
    (y : E) : y ∈ (KPartition.ofAssignment f).clusters i ↔ ∃ hy : y ∈ X, f ⟨y, hy⟩ = i := by
  classical
  simp only [KPartition.ofAssignment, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨a, ha⟩, hfa, rfl⟩
    exact ⟨ha, hfa⟩
  · rintro ⟨hy, hfy⟩
    exact ⟨⟨y, hy⟩, hfy, rfl⟩

/-- Prefix set `{x i | i < j}` of a finite sequence `x : Fin m → E`. -/
noncomputable def seqPrefix {m : ℕ} (x : Fin m → E) (j : Fin m) : Finset E := by
  classical
  exact (Finset.univ.filter fun i : Fin m ↦ i.val < j.val).image x

/-- Membership in `seqPrefix`. -/
theorem mem_seqPrefix_iff {m : ℕ} (x : Fin m → E) (j : Fin m) (y : E) :
    y ∈ seqPrefix x j ↔ ∃ i : Fin m, i.val < j.val ∧ x i = y := by
  classical
  simp [seqPrefix]

/-- Cardinality of `seqPrefix x j` is at most `j.val`. -/
theorem card_seqPrefix_le {m : ℕ} (x : Fin m → E) (j : Fin m) :
    (seqPrefix x j).card ≤ j.val := by
  classical
  calc (seqPrefix x j).card
      ≤ (Finset.univ.filter fun a : Fin m ↦ a.val < j.val).card := Finset.card_image_le
    _ ≤ ((Finset.range j.val).attach.image
          fun a ↦ (⟨a.val, lt_trans (Finset.mem_range.1 a.2) j.isLt⟩ : Fin m)).card := by
        apply Finset.card_le_card
        intro a ha
        have ha' : a.val < j.val := (Finset.mem_filter.1 ha).2
        rw [Finset.mem_image]
        exact ⟨⟨a.val, Finset.mem_range.2 ha'⟩, Finset.mem_attach _ _, Fin.ext rfl⟩
    _ ≤ (Finset.range j.val).attach.card := Finset.card_image_le
    _ = j.val := by simp

/-- The finite set of points appearing in a list `l`. -/
noncomputable def listToFinset (l : List E) : Finset E := by
  classical
  exact l.toFinset

/-- Membership in `listToFinset`. -/
theorem mem_listToFinset_iff (l : List E) (x : E) :
    x ∈ listToFinset l ↔ x ∈ l := by
  classical
  simp [listToFinset]

end PartitionAPI

section MetricDefs

variable {E : Type*} [PseudoMetricSpace E]

/-- The $1$-means cost $\mathcal{L}(S, c) = \sum_{x \in S} d(x, c)^2$ of assigning every point
of `S` to a single center `c` (`main.tex:286`). -/
def pointCost (S : Finset E) (c : E) : ℝ :=
  ∑ x ∈ S, dist x c ^ 2

/-- The $k$-means cost $\mathcal{L}(\mathcal{C}) = \sum_{i=1}^k \sum_{x \in C^i} d(x, c^i)^2$
of a `k`-clustering `C` (`main.tex:149`). -/
def clusteringCost {k : ℕ} {X : Finset E} (C : KClustering k X) : ℝ :=
  ∑ i : Fin k, pointCost (C.clusters i) (C.centers i)

/-- The cost $\mathcal{L}(X, C) = \sum_{x \in X} \min_{c \in C} d(x, c)^2$ of a set of centers
`C` on a dataset `X` (`main.tex:286`). -/
noncomputable def centersCost (X C : Finset E) : ℝ :=
  ∑ x ∈ X, sInf ((fun c ↦ dist x c ^ 2) '' (C : Set E))

/-- The optimal $k$-means cost $\mathcal{L}_k(X) = \min_{|\mathcal{C}|=k} \mathcal{L}(\mathcal{C})$
of a finite set `X` (`main.tex:150, 286`). -/
noncomputable def optKMeansCost (k : ℕ) (X : Finset E) : ℝ :=
  sInf {v : ℝ | ∃ C : KClustering k X, clusteringCost C = v}

/-- `pointCost` expanded as a sum of squared distances. -/
theorem pointCost_eq_sum (S : Finset E) (c : E) :
    pointCost S c = ∑ x ∈ S, dist x c ^ 2 := by rfl

/-- `clusteringCost` expanded as a sum of cluster `pointCost`s. -/
theorem clusteringCost_eq_sum {k : ℕ} {X : Finset E} (C : KClustering k X) :
    clusteringCost C = ∑ i : Fin k, pointCost (C.clusters i) (C.centers i) := by rfl

/-- `centersCost` expanded as a sum of per-point minimum squared distances. -/
theorem centersCost_eq_sum (X C : Finset E) :
    centersCost X C = ∑ x ∈ X, sInf ((fun c ↦ dist x c ^ 2) '' (C : Set E)) := by rfl

/-- `pointCost` is nonnegative. -/
theorem pointCost_nonneg (S : Finset E) (c : E) : 0 ≤ pointCost S c :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `pointCost` is monotone in the point set. -/
theorem pointCost_mono {S T : Finset E} (hST : S ⊆ T) (c : E) :
    pointCost S c ≤ pointCost T c :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun _ _ _ ↦ sq_nonneg _

/-- `pointCost` of the empty set is `0`. -/
@[simp]
theorem pointCost_empty (c : E) : pointCost (∅ : Finset E) c = 0 := by
  simp [pointCost]

/-- `pointCost` of a singleton `{x}` at `x` is `0`. -/
@[simp]
theorem pointCost_singleton_self (x : E) : pointCost {x} x = 0 := by
  simp [pointCost]

/-- `clusteringCost` is nonnegative. -/
theorem clusteringCost_nonneg {k : ℕ} {X : Finset E} (C : KClustering k X) :
    0 ≤ clusteringCost C :=
  Finset.sum_nonneg fun _ _ ↦ pointCost_nonneg _ _

/-- `centersCost` for a single center `{c}` equals `pointCost`. -/
theorem centersCost_singleton (X : Finset E) (c : E) :
    centersCost X {c} = pointCost X c := by
  simp [centersCost, pointCost]

/-- `centersCost` is nonnegative. -/
theorem centersCost_nonneg (X C : Finset E) : 0 ≤ centersCost X C := by
  apply Finset.sum_nonneg
  intro x _
  rcases C.eq_empty_or_nonempty with rfl | _
  · simp
  · exact Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ sq_nonneg _

/-- `centersCost` at any nonempty `C` is bounded above by `pointCost X c` for any `c ∈ C`. -/
theorem centersCost_le_pointCost {X C : Finset E} {c : E} (hc : c ∈ C) :
    centersCost X C ≤ pointCost X c := by
  apply Finset.sum_le_sum
  intro x _
  apply csInf_le
  · exact ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ sq_nonneg _⟩
  · exact ⟨c, hc, rfl⟩

/-- `centersCost` is antitone in the center set when the smaller set is nonempty. -/
theorem centersCost_anti {X C₁ C₂ : Finset E} (hC₁ : C₁.Nonempty) (hsub : C₁ ⊆ C₂) :
    centersCost X C₂ ≤ centersCost X C₁ := by
  apply Finset.sum_le_sum
  intro x _
  apply csInf_le_csInf
  · exact ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ sq_nonneg _⟩
  · exact ⟨_, ⟨hC₁.choose, hC₁.choose_spec, rfl⟩⟩
  · exact Set.image_mono (Finset.coe_subset.2 hsub)

/-- For a nonempty finite center set `C`, the per-point minimum in `centersCost` is achieved by
some `c ∈ C`. -/
theorem exists_mem_eq_sInf_dist_sq {C : Finset E} (hC : C.Nonempty) (x : E) :
    ∃ c ∈ C, dist x c ^ 2 = sInf ((fun y ↦ dist x y ^ 2) '' (C : Set E)) := by
  obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image C (fun y ↦ dist x y ^ 2) hC
  refine ⟨c, hc, le_antisymm ?_ ?_⟩
  · refine le_csInf ⟨dist x c ^ 2, c, hc, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hmin y hy
  · exact csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ sq_nonneg _⟩ ⟨c, hc, rfl⟩

/-- `centersCost` splits additively over the clusters of any partition `P`. -/
theorem centersCost_eq_sum_clusters {k : ℕ} {X : Finset E} (P : KPartition k X) (C : Finset E) :
    centersCost X C = ∑ i : Fin k, centersCost (P.clusters i) C :=
  (P.sum_clusters (fun x ↦ sInf ((fun c ↦ dist x c ^ 2) '' (C : Set E)))).symm

/-- `centersCost X C` is bounded above by `clusteringCost` when every cluster center lies in `C`. -/
theorem centersCost_le_clusteringCost {k : ℕ} {X : Finset E} (Cl : KClustering k X) {C : Finset E}
    (hC : ∀ i, (Cl.clusters i).Nonempty → Cl.centers i ∈ C) :
    centersCost X C ≤ clusteringCost Cl := by
  rw [centersCost_eq_sum_clusters Cl.toKPartition C]
  apply Finset.sum_le_sum
  intro i _
  rcases (Cl.clusters i).eq_empty_or_nonempty with hemp | hne
  · simp [hemp, centersCost, pointCost]
  · exact centersCost_le_pointCost (hC i hne)

/-- Restricting a `KClustering` to a subset does not increase its cost. -/
theorem clusteringCost_restrict_le {k : ℕ} {X Y : Finset E} (C : KClustering k X) (hYX : Y ⊆ X) :
    clusteringCost (C.restrict hYX) ≤ clusteringCost C := by
  classical
  apply Finset.sum_le_sum
  intro i _
  exact pointCost_mono Finset.inter_subset_left _

/-- The set of clustering costs for `k` clusters is bounded below by `0`. -/
theorem bddBelow_clusteringCost (k : ℕ) (X : Finset E) :
    BddBelow {v : ℝ | ∃ C : KClustering k X, clusteringCost C = v} :=
  ⟨0, fun _ ⟨C, hC⟩ ↦ hC ▸ clusteringCost_nonneg C⟩

/-- `optKMeansCost` is nonnegative. -/
theorem optKMeansCost_nonneg (k : ℕ) (X : Finset E) : 0 ≤ optKMeansCost k X :=
  Real.sInf_nonneg fun _ ⟨C, hC⟩ ↦ hC ▸ clusteringCost_nonneg C

/-- `optKMeansCost k X` is at most the cost of any `k`-clustering of `X`. -/
theorem optKMeansCost_le {k : ℕ} {X : Finset E} (C : KClustering k X) :
    optKMeansCost k X ≤ clusteringCost C :=
  csInf_le (bddBelow_clusteringCost k X) ⟨C, rfl⟩

/-- `optKMeansCost k` is monotone under subset inclusion (`Y ⊆ X`). -/
theorem optKMeansCost_mono {k : ℕ} {Y X : Finset E} (hYX : Y ⊆ X) (hk : 0 < k) [Nonempty E] :
    optKMeansCost k Y ≤ optKMeansCost k X := by
  apply le_csInf
  · exact ⟨_, ⟨⟨KPartition.trivial hk X, fun _ ↦ Classical.arbitrary E⟩, rfl⟩⟩
  · rintro _ ⟨C, rfl⟩
    exact (optKMeansCost_le (C.restrict hYX)).trans (clusteringCost_restrict_le C hYX)

/-- For `k ≥ 1`, any set `X` with `X.card ≤ k` has `optKMeansCost k X = 0`. -/
theorem optKMeansCost_eq_zero_of_card_le {k : ℕ} {X : Finset E} (hcard : X.card ≤ k) [Nonempty E] :
    optKMeansCost k X = 0 := by
  classical
  apply le_antisymm _ (optKMeansCost_nonneg k X)
  let e : Fin X.card ≃ X := (Fintype.equivFinOfCardEq (Fintype.card_coe X)).symm
  let Cl : KClustering k X :=
    { clusters := fun i ↦ if h : i.val < X.card then {(e ⟨i.val, h⟩).val} else ∅
      centers := fun i ↦
        if h : i.val < X.card then (e ⟨i.val, h⟩).val else Classical.arbitrary E
      pairwise_disjoint := fun i j hij ↦ by
        dsimp only
        by_cases hi : i.val < X.card <;> by_cases hj : j.val < X.card
        · simp only [hi, hj, ↓reduceDIte, Finset.disjoint_singleton]
          intro heq
          have hsub : e ⟨i.val, hi⟩ = e ⟨j.val, hj⟩ := Subtype.ext heq
          have hfin : (⟨i.val, hi⟩ : Fin X.card) = ⟨j.val, hj⟩ := e.injective hsub
          have hval : i.val = j.val := congrArg (Fin.val : Fin X.card → ℕ) hfin
          exact hij (Fin.ext hval)
        · simp [hi, hj]
        · simp [hi, hj]
        · simp [hi, hj]
      mem_iff := fun x ↦ by
        constructor
        · intro hx
          let idx := e.symm ⟨x, hx⟩
          refine ⟨⟨idx.val, lt_of_lt_of_le idx.isLt hcard⟩, ?_⟩
          simp only [idx.isLt, ↓reduceDIte, Finset.mem_singleton]
          have := e.apply_symm_apply ⟨x, hx⟩
          exact (congrArg Subtype.val this).symm
        · rintro ⟨i, hi⟩
          by_cases h : i.val < X.card
          · simp only [h, ↓reduceDIte, Finset.mem_singleton] at hi
            rw [hi]
            exact (e ⟨i.val, h⟩).property
          · simp [h] at hi }
  have hcost : clusteringCost Cl = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : i.val < X.card <;> simp [Cl, h, pointCost]
  exact hcost ▸ optKMeansCost_le Cl

end MetricDefs

/-! ### 1-Means Clustering and the Center-Shifting Lemma -/

section InnerProductDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The empirical mean $\mu(S) = \frac{1}{|S|} \sum_{x \in S} x$ of a finite set `S` in a real
inner product space (`main.tex:293`). -/
noncomputable def clusterMean (S : Finset E) : E :=
  (S.card : ℝ)⁻¹ • ∑ x ∈ S, x

/-- The optimal $1$-means cost $\mathcal{L}(S) = \mathcal{L}(S, \mu(S))$ of a finite set `S`
(`main.tex:288`). -/
noncomputable def oneMeansCost (S : Finset E) : ℝ :=
  pointCost S (clusterMean S)

/-- `oneMeansCost` equals `pointCost` at `clusterMean`. -/
theorem oneMeansCost_eq_pointCost (S : Finset E) :
    oneMeansCost S = pointCost S (clusterMean S) := by rfl

/-- `oneMeansCost` is nonnegative. -/
theorem oneMeansCost_nonneg (S : Finset E) : 0 ≤ oneMeansCost S :=
  pointCost_nonneg S (clusterMean S)

/-- `oneMeansCost` of the empty set is `0`. -/
@[simp]
theorem oneMeansCost_empty : oneMeansCost (∅ : Finset E) = 0 := by
  simp [oneMeansCost]

/-- `oneMeansCost` of a singleton `{x}` is `0`. -/
@[simp]
theorem oneMeansCost_singleton (x : E) : oneMeansCost ({x} : Finset E) = 0 := by
  simp [oneMeansCost, clusterMean, pointCost]

/-- **Lemma `lem:center_change`** (center-shifting lemma, `main.tex:292-294`):
for any finite set `S` in a real inner product space with mean `μ = clusterMean S` and any
`c : E`, `pointCost S c = oneMeansCost S + S.card * dist c μ ^ 2`. -/
theorem pointCost_eq_oneMeansCost_add (S : Finset E) (c : E) :
    pointCost S c = oneMeansCost S + (S.card : ℝ) * dist c (clusterMean S) ^ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [pointCost, oneMeansCost]
  · set μ := clusterMean S
    have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hS.card_pos.ne'
    have hsum_zero : ∑ x ∈ S, (x - μ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
      simp only [μ, clusterMean]
      rw [smul_smul, mul_inv_cancel₀ hcard, one_smul, sub_self]
    have hterm : ∀ x ∈ S,
        dist x c ^ 2 = dist x μ ^ 2 + 2 * inner ℝ (x - μ) (μ - c) + dist c μ ^ 2 := by
      intro x _
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
      have hsub : x - c = (x - μ) + (μ - c) := by abel
      rw [hsub, norm_add_sq_real, norm_sub_rev c μ]
    calc pointCost S c
        = ∑ x ∈ S, (dist x μ ^ 2 + 2 * inner ℝ (x - μ) (μ - c) + dist c μ ^ 2) :=
          Finset.sum_congr rfl hterm
      _ = (∑ x ∈ S, dist x μ ^ 2) + (∑ x ∈ S, 2 * inner ℝ (x - μ) (μ - c)) +
            ∑ _x ∈ S, dist c μ ^ 2 := by
          simp only [Finset.sum_add_distrib]
      _ = oneMeansCost S + 2 * inner ℝ (∑ x ∈ S, (x - μ)) (μ - c) +
            (S.card : ℝ) * dist c μ ^ 2 := by
          rw [← Finset.mul_sum, ← sum_inner, Finset.sum_const, nsmul_eq_mul]
          rfl
      _ = oneMeansCost S + (S.card : ℝ) * dist c μ ^ 2 := by
          rw [hsum_zero, inner_zero_left, mul_zero, add_zero]

/-- The mean minimizes $1$-means cost: `oneMeansCost S ≤ pointCost S c` for all `c`. -/
theorem oneMeansCost_le_pointCost (S : Finset E) (c : E) :
    oneMeansCost S ≤ pointCost S c := by
  rw [pointCost_eq_oneMeansCost_add S c]
  linarith [mul_nonneg (Nat.cast_nonneg S.card) (sq_nonneg (dist c (clusterMean S)))]

/-- `oneMeansCost` is monotone under subset inclusion (`S ⊆ T`). -/
theorem oneMeansCost_mono {S T : Finset E} (hST : S ⊆ T) :
    oneMeansCost S ≤ oneMeansCost T :=
  (oneMeansCost_le_pointCost S (clusterMean T)).trans (pointCost_mono hST (clusterMean T))

/-- `oneMeansCost S` equals `optKMeansCost 1 S`. -/
theorem optKMeansCost_one (S : Finset E) : optKMeansCost 1 S = oneMeansCost S := by
  apply le_antisymm
  · let Cl : KClustering 1 S :=
      { clusters := fun _ ↦ S
        centers := fun _ ↦ clusterMean S
        pairwise_disjoint := fun i j hij ↦ absurd (Subsingleton.elim i j) hij
        mem_iff := fun x ↦ ⟨fun hx ↦ ⟨0, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩ }
    have hcost : clusteringCost Cl = oneMeansCost S := by
      simp [clusteringCost, Cl, oneMeansCost]
    exact hcost ▸ optKMeansCost_le Cl
  · apply le_csInf
    · exact ⟨_, ⟨⟨KPartition.trivial Nat.one_pos S, fun _ ↦ clusterMean S⟩, rfl⟩⟩
    · rintro _ ⟨Cl, rfl⟩
      have h0 : Cl.clusters 0 = S := by
        ext x
        rw [Cl.mem_iff]
        exact ⟨fun hx ↦ ⟨0, hx⟩, fun ⟨i, hi⟩ ↦ Subsingleton.elim i 0 ▸ hi⟩
      simpa [clusteringCost, h0] using oneMeansCost_le_pointCost S (Cl.centers 0)

/-- The optimal $k$-means cost `optKMeansCost k X` is achieved by some `k`-clustering whose
centers are the empirical means of its clusters (`main.tex:150-151`). -/
theorem exists_opt_kClustering {k : ℕ} (hk : 0 < k) (X : Finset E) :
    ∃ C : KClustering k X,
      clusteringCost C = optKMeansCost k X ∧ ∀ i, C.centers i = clusterMean (C.clusters i) := by
  classical
  let assignCost (f : X → Fin k) : ℝ :=
    ∑ i : Fin k, oneMeansCost ((KPartition.ofAssignment f).clusters i)
  have hne : (Finset.univ : Finset (X → Fin k)).Nonempty :=
    ⟨fun _ ↦ ⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨f₀, _, hf₀_min⟩ := Finset.exists_min_image Finset.univ assignCost hne
  let C₀ : KClustering k X :=
    { toKPartition := KPartition.ofAssignment f₀
      centers := fun i ↦ clusterMean ((KPartition.ofAssignment f₀).clusters i) }
  refine ⟨C₀, le_antisymm ?_ (optKMeansCost_le C₀), fun _ ↦ rfl⟩
  apply le_csInf
  · exact ⟨_, ⟨C₀, rfl⟩⟩
  · rintro _ ⟨Cl, rfl⟩
    let f : X → Fin k := fun x ↦ ((Cl.mem_iff x.val).1 x.property).choose
    have hf_mem : ∀ x : X, x.val ∈ Cl.clusters (f x) :=
      fun x ↦ ((Cl.mem_iff x.val).1 x.property).choose_spec
    have hcl_eq : ∀ i : Fin k, (KPartition.ofAssignment f).clusters i = Cl.clusters i := by
      intro i
      ext y
      rw [KPartition.mem_ofAssignment_iff]
      constructor
      · rintro ⟨hy, hfy⟩
        exact hfy ▸ hf_mem ⟨y, hy⟩
      · intro hy
        have hyX : y ∈ X := Cl.cluster_subset i hy
        refine ⟨hyX, ?_⟩
        by_contra hne'
        exact Finset.disjoint_left.1 (Cl.pairwise_disjoint hne') (hf_mem ⟨y, hyX⟩) hy
    have hC₀_eq : clusteringCost C₀ = assignCost f₀ := rfl
    rw [hC₀_eq]
    calc assignCost f₀ ≤ assignCost f := hf₀_min f (Finset.mem_univ f)
      _ = ∑ i : Fin k, oneMeansCost (Cl.clusters i) := by
          simp only [assignCost, hcl_eq]
      _ ≤ ∑ i : Fin k, pointCost (Cl.clusters i) (Cl.centers i) :=
          Finset.sum_le_sum fun i _ ↦ oneMeansCost_le_pointCost _ _
      _ = clusteringCost Cl := rfl

/-- Euclidean variance identity: `2 * |S| * oneMeansCost S = ∑ x ∈ S, ∑ y ∈ S, dist x y ^ 2`. -/
theorem two_mul_card_mul_oneMeansCost (S : Finset E) :
    2 * (S.card : ℝ) * oneMeansCost S = ∑ x ∈ S, ∑ y ∈ S, dist x y ^ 2 := by
  have hsum : ∑ x ∈ S, pointCost S x =
      ∑ x ∈ S, (oneMeansCost S + (S.card : ℝ) * dist x (clusterMean S) ^ 2) :=
    Finset.sum_congr rfl fun x _ ↦ pointCost_eq_oneMeansCost_add S x
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have h1 : ∑ x ∈ S, dist x (clusterMean S) ^ 2 = oneMeansCost S := rfl
  rw [h1] at hsum
  have h2 : ∑ x ∈ S, pointCost S x = ∑ x ∈ S, ∑ y ∈ S, dist x y ^ 2 := by
    simp only [pointCost]
    rw [Finset.sum_comm]
  linarith

/-- In any real inner product space, the $1$-means cost of a nonempty finite set `S` is at most
`((|S| - 1) / 2) * diam(S)^2`. -/
theorem oneMeansCost_le_card_sub_one_div_two_mul_diam_sq {S : Finset E} (hS : S.Nonempty) :
    oneMeansCost S ≤ ((S.card : ℝ) - 1) / 2 * Metric.diam (S : Set E) ^ 2 := by
  classical
  have hcard : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.card_pos
  have hpair : ∑ x ∈ S, ∑ y ∈ S, dist x y ^ 2 ≤
      (S.card : ℝ) * ((S.card : ℝ) - 1) * Metric.diam (S : Set E) ^ 2 := by
    have hinner : ∀ x ∈ S,
        ∑ y ∈ S, dist x y ^ 2 ≤ ((S.card : ℝ) - 1) * Metric.diam (S : Set E) ^ 2 := by
      intro x hx
      rw [← Finset.add_sum_erase S (fun y ↦ dist x y ^ 2) hx, dist_self, zero_pow two_ne_zero,
        zero_add]
      calc ∑ y ∈ S.erase x, dist x y ^ 2
          ≤ ∑ _y ∈ S.erase x, Metric.diam (S : Set E) ^ 2 := by
            apply Finset.sum_le_sum
            intro y hy
            have hyS : y ∈ S := Finset.mem_of_mem_erase hy
            have hd : dist x y ≤ Metric.diam (S : Set E) :=
              Metric.dist_le_diam_of_mem S.finite_toSet.isBounded hx hyS
            nlinarith [dist_nonneg (x := x) (y := y)]
        _ = ((S.erase x).card : ℝ) * Metric.diam (S : Set E) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((S.card : ℝ) - 1) * Metric.diam (S : Set E) ^ 2 := by
            rw [Finset.card_erase_of_mem hx, Nat.cast_sub (Nat.succ_le_of_lt hS.card_pos),
              Nat.cast_one]
    calc ∑ x ∈ S, ∑ y ∈ S, dist x y ^ 2
        ≤ ∑ _x ∈ S, ((S.card : ℝ) - 1) * Metric.diam (S : Set E) ^ 2 :=
          Finset.sum_le_sum hinner
      _ = (S.card : ℝ) * ((S.card : ℝ) - 1) * Metric.diam (S : Set E) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hvar := two_mul_card_mul_oneMeansCost S
  nlinarith

/-- In any real inner product space, `oneMeansCost S ≤ (|S| / 2) * diam(S)^2`. -/
theorem oneMeansCost_le_card_div_two_mul_diam_sq (S : Finset E) :
    oneMeansCost S ≤ (S.card : ℝ) / 2 * Metric.diam (S : Set E) ^ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · have h := oneMeansCost_le_card_sub_one_div_two_mul_diam_sq hS
    nlinarith [sq_nonneg (Metric.diam (S : Set E))]

/-- In `EuclideanSpace ℝ (Fin 1)`, every finite set `S` has
`oneMeansCost S ≤ (|S| / 4) * diam(S)^2` (since the midpoint of `[min, max]` has radius
`diam(S) / 2`). -/
theorem oneMeansCost_le_card_div_four_mul_diam_sq_dim_one (S : Finset (EuclideanSpace ℝ (Fin 1))) :
    oneMeansCost S ≤
      (S.card : ℝ) / 4 * Metric.diam (S : Set (EuclideanSpace ℝ (Fin 1))) ^ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · obtain ⟨xmin, hxmin, hmin⟩ := Finset.exists_min_image S (fun x ↦ x 0) hS
    obtain ⟨xmax, hxmax, hmax⟩ := Finset.exists_max_image S (fun x ↦ x 0) hS
    let mid : EuclideanSpace ℝ (Fin 1) :=
      WithLp.toLp 2 (fun _ : Fin 1 ↦ (xmin 0 + xmax 0) / 2)
    have hdist_eq : ∀ x y : EuclideanSpace ℝ (Fin 1), dist x y = |x 0 - y 0| := by
      intro x y
      rw [EuclideanSpace.dist_eq]
      simp [Real.dist_eq, Real.sqrt_sq_eq_abs]
    have hspan : xmax 0 - xmin 0 ≤ Metric.diam (S : Set (EuclideanSpace ℝ (Fin 1))) := by
      have hle := Metric.dist_le_diam_of_mem S.finite_toSet.isBounded hxmax hxmin
      rw [hdist_eq] at hle
      exact (le_abs_self _).trans hle
    have hpt : ∀ x ∈ S,
        dist x mid ^ 2 ≤ Metric.diam (S : Set (EuclideanSpace ℝ (Fin 1))) ^ 2 / 4 := by
      intro x hx
      rw [hdist_eq]
      have h1 : xmin 0 ≤ x 0 := hmin x hx
      have h2 : x 0 ≤ xmax 0 := hmax x hx
      have hmid0 : mid 0 = (xmin 0 + xmax 0) / 2 := rfl
      rw [hmid0]
      have habs : |x 0 - (xmin 0 + xmax 0) / 2| ≤ (xmax 0 - xmin 0) / 2 := by
        rw [abs_le]
        constructor <;> linarith
      have habs' : |x 0 - (xmin 0 + xmax 0) / 2| ≤
          Metric.diam (S : Set (EuclideanSpace ℝ (Fin 1))) / 2 :=
        habs.trans (by linarith)
      have hsq : |x 0 - (xmin 0 + xmax 0) / 2| ^ 2 ≤
          (Metric.diam (S : Set (EuclideanSpace ℝ (Fin 1))) / 2) ^ 2 := by
        nlinarith [abs_nonneg (x 0 - (xmin 0 + xmax 0) / 2)]
      linarith
    calc oneMeansCost S ≤ pointCost S mid := oneMeansCost_le_pointCost S mid
      _ ≤ ∑ _x ∈ S, Metric.diam (S : Set (EuclideanSpace ℝ (Fin 1))) ^ 2 / 4 :=
          Finset.sum_le_sum hpt
      _ = (S.card : ℝ) / 4 * Metric.diam (S : Set (EuclideanSpace ℝ (Fin 1))) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring

/-! ### Good Points (`def:good`, `lem:good`) -/

/-- **Definition `def:good`** (`main.tex:401-403`): the set of *good* points of a finite set `S`,
defined as $G = \{x \in S : \mathcal{L}(S, x) \le 3 \mathcal{L}(S)\}$. -/
noncomputable def goodPoints (S : Finset E) : Finset E := by
  classical
  exact S.filter fun x ↦ pointCost S x ≤ 3 * oneMeansCost S

/-- Membership characterization for `goodPoints`. -/
theorem mem_goodPoints_iff {S : Finset E} {x : E} :
    x ∈ goodPoints S ↔ x ∈ S ∧ pointCost S x ≤ 3 * oneMeansCost S := by
  classical
  simp [goodPoints]

/-- Every good point belongs to `S`. -/
theorem goodPoints_subset (S : Finset E) : goodPoints S ⊆ S :=
  fun _ hx ↦ (mem_goodPoints_iff.1 hx).1

/-- A good point `x ∈ goodPoints S` satisfies
`|S| * dist x (clusterMean S) ^ 2 ≤ 2 * oneMeansCost S`. -/
theorem card_mul_dist_sq_le_of_mem_goodPoints {S : Finset E} {x : E} (hx : x ∈ goodPoints S) :
    (S.card : ℝ) * dist x (clusterMean S) ^ 2 ≤ 2 * oneMeansCost S := by
  have h := (mem_goodPoints_iff.1 hx).2
  rw [pointCost_eq_oneMeansCost_add S x] at h
  linarith

/-- **Lemma `lem:good`** (`main.tex:405-407`): at least half the points of any finite set `S` are
good, i.e. `(S.card : ℝ) / 2 ≤ (goodPoints S).card`. -/
theorem card_goodPoints_ge_half (S : Finset E) :
    (S.card : ℝ) / 2 ≤ ((goodPoints S).card : ℝ) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [goodPoints]
  · set B := S \ goodPoints S
    have hcard_eq : B.card + (goodPoints S).card = S.card :=
      Finset.card_sdiff_add_card_eq_card (goodPoints_subset S)
    rcases B.eq_empty_or_nonempty with hB | hBne
    · have hge : (goodPoints S).card = S.card := by
        rw [hB, Finset.card_empty, zero_add] at hcard_eq
        exact hcard_eq
      rw [hge]
      linarith [Nat.cast_nonneg (α := ℝ) S.card]
    · have hbad : ∀ x ∈ B, 2 * oneMeansCost S < (S.card : ℝ) * dist x (clusterMean S) ^ 2 := by
        intro x hx
        have hxS : x ∈ S := (Finset.mem_sdiff.1 hx).1
        have hxng : x ∉ goodPoints S := (Finset.mem_sdiff.1 hx).2
        have hgt : 3 * oneMeansCost S < pointCost S x := by
          by_contra hle
          exact hxng (mem_goodPoints_iff.2 ⟨hxS, not_lt.1 hle⟩)
        rw [pointCost_eq_oneMeansCost_add S x] at hgt
        linarith
      have hB_pos : (0 : ℝ) < B.card := Nat.cast_pos.2 hBne.card_pos
      have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.card_pos
      have hsum_gt : (B.card : ℝ) * (2 * oneMeansCost S) <
          (S.card : ℝ) * ∑ x ∈ B, dist x (clusterMean S) ^ 2 := by
        rw [Finset.mul_sum]
        calc (B.card : ℝ) * (2 * oneMeansCost S)
            = ∑ _x ∈ B, (2 * oneMeansCost S) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ x ∈ B, (S.card : ℝ) * dist x (clusterMean S) ^ 2 :=
              Finset.sum_lt_sum_of_nonempty hBne hbad
      have hsum_le : ∑ x ∈ B, dist x (clusterMean S) ^ 2 ≤ oneMeansCost S :=
        pointCost_mono Finset.sdiff_subset (clusterMean S)
      have hmul : (B.card : ℝ) * (2 * oneMeansCost S) < (S.card : ℝ) * oneMeansCost S :=
        lt_of_lt_of_le hsum_gt (mul_le_mul_of_nonneg_left hsum_le hS_pos.le)
      have hcost_pos : 0 < oneMeansCost S := by
        by_contra hle
        have hzero : oneMeansCost S = 0 := le_antisymm (not_lt.1 hle) (oneMeansCost_nonneg S)
        rw [hzero, mul_zero, mul_zero, mul_zero] at hmul
        exact lt_irrefl (0 : ℝ) hmul
      have hB_lt : 2 * (B.card : ℝ) < (S.card : ℝ) := by nlinarith
      have hcast : (B.card : ℝ) + ((goodPoints S).card : ℝ) = (S.card : ℝ) := by
        exact_mod_cast hcard_eq
      linarith

/-- A nonempty finite set has at least one good point. -/
theorem goodPoints_nonempty {S : Finset E} (hS : S.Nonempty) : (goodPoints S).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have h := card_goodPoints_ge_half S
  rw [hemp, Finset.card_empty, Nat.cast_zero] at h
  have : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.card_pos
  linarith

end InnerProductDefs

/-! ### $\ell$-Diameter, $(\alpha, k)$-Sequences, Online Center Measure, and Aspect Ratio -/

section ComplexityDefs

variable {E : Type*} [PseudoMetricSpace E]

/-- The diameter of a `KPartition` is the maximum diameter among its clusters (`main.tex:166`). -/
noncomputable def partitionDiam {l : ℕ} {X : Finset E} (P : KPartition l X) : ℝ :=
  if h : 0 < l then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ Metric.diam (P.clusters i : Set E))
  else 0

/-- `partitionDiam` is nonnegative. -/
theorem partitionDiam_nonneg {l : ℕ} {X : Finset E} (P : KPartition l X) :
    0 ≤ partitionDiam P := by
  unfold partitionDiam
  split_ifs with h
  · exact le_trans Metric.diam_nonneg
      (Finset.le_sup' (fun i ↦ Metric.diam (P.clusters i : Set E)) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

/-- Every cluster of `P` has diameter at most `partitionDiam P`. -/
theorem diam_cluster_le_partitionDiam {l : ℕ} {X : Finset E} (P : KPartition l X) (i : Fin l) :
    Metric.diam (P.clusters i : Set E) ≤ partitionDiam P := by
  have hl : 0 < l := Nat.pos_of_ne_zero (Fin.pos_iff_nonempty.2 ⟨i⟩).ne'
  simp only [partitionDiam, hl, ↓reduceDIte]
  exact Finset.le_sup' (fun j ↦ Metric.diam (P.clusters j : Set E)) (Finset.mem_univ i)

/-- `partitionDiam P ≤ D` whenever `0 ≤ D` and every cluster of `P` has diameter at most `D`. -/
theorem partitionDiam_le_of_forall {l : ℕ} {X : Finset E} (P : KPartition l X) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ i : Fin l, Metric.diam (P.clusters i : Set E) ≤ D) :
    partitionDiam P ≤ D := by
  unfold partitionDiam
  split_ifs with hl
  · exact Finset.sup'_le _ _ fun i _ ↦ h i
  · exact hD

/-- The $\ell$-diameter $\mathrm{diam}_\ell(X)$ of a finite set `X` (`main.tex:166`):
the minimum diameter of an $\ell$-partition of `X`. -/
noncomputable def ellDiam (l : ℕ) (X : Finset E) : ℝ :=
  sInf {D : ℝ | ∃ P : KPartition l X, partitionDiam P = D}

/-- The set of partition diameters is bounded below by `0`. -/
theorem bddBelow_partitionDiam (l : ℕ) (X : Finset E) :
    BddBelow {D : ℝ | ∃ P : KPartition l X, partitionDiam P = D} :=
  ⟨0, fun _ ⟨P, hP⟩ ↦ hP ▸ partitionDiam_nonneg P⟩

/-- `ellDiam` is nonnegative. -/
theorem ellDiam_nonneg (l : ℕ) (X : Finset E) : 0 ≤ ellDiam l X :=
  Real.sInf_nonneg fun _ ⟨P, hP⟩ ↦ hP ▸ partitionDiam_nonneg P

/-- `ellDiam l X` is at most `partitionDiam P` for any `l`-partition `P` of `X`. -/
theorem ellDiam_le {l : ℕ} {X : Finset E} (P : KPartition l X) :
    ellDiam l X ≤ partitionDiam P :=
  csInf_le (bddBelow_partitionDiam l X) ⟨P, rfl⟩

/-- If `l ≥ 1`, there exists an `l`-partition of `X` achieving `ellDiam l X`. -/
theorem exists_opt_kPartition {l : ℕ} (hl : 0 < l) (X : Finset E) :
    ∃ P : KPartition l X, partitionDiam P = ellDiam l X := by
  classical
  have hne : (Finset.univ : Finset (X → Fin l)).Nonempty :=
    ⟨fun _ ↦ ⟨0, hl⟩, Finset.mem_univ _⟩
  obtain ⟨f₀, _, hf₀_min⟩ :=
    Finset.exists_min_image Finset.univ (fun f ↦ partitionDiam (KPartition.ofAssignment f)) hne
  refine ⟨KPartition.ofAssignment f₀, le_antisymm ?_ (ellDiam_le (KPartition.ofAssignment f₀))⟩
  apply le_csInf
  · exact ⟨_, ⟨KPartition.ofAssignment f₀, rfl⟩⟩
  · rintro _ ⟨P, rfl⟩
    let f : X → Fin l := fun x ↦ ((P.mem_iff x.val).1 x.property).choose
    have hf_mem : ∀ x : X, x.val ∈ P.clusters (f x) :=
      fun x ↦ ((P.mem_iff x.val).1 x.property).choose_spec
    have hcl_eq : KPartition.ofAssignment f = P := by
      ext i y
      rw [KPartition.mem_ofAssignment_iff]
      constructor
      · rintro ⟨hy, hfy⟩
        exact hfy ▸ hf_mem ⟨y, hy⟩
      · intro hy
        have hyX : y ∈ X := P.cluster_subset i hy
        refine ⟨hyX, ?_⟩
        by_contra hne'
        exact Finset.disjoint_left.1 (P.pairwise_disjoint hne') (hf_mem ⟨y, hyX⟩) hy
    simpa [hcl_eq] using hf₀_min f (Finset.mem_univ f)

/-- `ellDiam l` is monotone under subset inclusion (`Y ⊆ X`) for `l ≥ 1`. -/
theorem ellDiam_mono {l : ℕ} (hl : 0 < l) {Y X : Finset E} (hYX : Y ⊆ X) :
    ellDiam l Y ≤ ellDiam l X := by
  obtain ⟨P, hP⟩ := exists_opt_kPartition hl X
  rw [← hP]
  refine (ellDiam_le (P.restrict hYX)).trans ?_
  apply partitionDiam_le_of_forall _ (partitionDiam_nonneg P)
  intro i
  classical
  have hsub : ((P.restrict hYX).clusters i : Set E) ⊆ (P.clusters i : Set E) := by
    intro x hx
    simp only [KPartition.restrict, Finset.coe_inter, Set.mem_inter_iff] at hx
    exact hx.1
  exact (Metric.diam_mono hsub (P.clusters i).finite_toSet.isBounded).trans
    (diam_cluster_le_partitionDiam P i)

/-- If `X.card ≤ l`, then `ellDiam l X = 0`. -/
theorem ellDiam_eq_zero_of_card_le {l : ℕ} {X : Finset E} (hcard : X.card ≤ l) :
    ellDiam l X = 0 := by
  classical
  apply le_antisymm _ (ellDiam_nonneg l X)
  let e : Fin X.card ≃ X := (Fintype.equivFinOfCardEq (Fintype.card_coe X)).symm
  let P : KPartition l X :=
    { clusters := fun i ↦ if h : i.val < X.card then {(e ⟨i.val, h⟩).val} else ∅
      pairwise_disjoint := fun i j hij ↦ by
        dsimp only
        by_cases hi : i.val < X.card <;> by_cases hj : j.val < X.card
        · simp only [hi, hj, ↓reduceDIte, Finset.disjoint_singleton]
          intro heq
          have hsub : e ⟨i.val, hi⟩ = e ⟨j.val, hj⟩ := Subtype.ext heq
          have hfin : (⟨i.val, hi⟩ : Fin X.card) = ⟨j.val, hj⟩ := e.injective hsub
          have hval : i.val = j.val := congrArg (Fin.val : Fin X.card → ℕ) hfin
          exact hij (Fin.ext hval)
        · simp [hi, hj]
        · simp [hi, hj]
        · simp [hi, hj]
      mem_iff := fun x ↦ by
        constructor
        · intro hx
          let idx := e.symm ⟨x, hx⟩
          refine ⟨⟨idx.val, lt_of_lt_of_le idx.isLt hcard⟩, ?_⟩
          simp only [idx.isLt, ↓reduceDIte, Finset.mem_singleton]
          exact (congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)).symm
        · rintro ⟨i, hi⟩
          by_cases h : i.val < X.card
          · simp only [h, ↓reduceDIte, Finset.mem_singleton] at hi
            exact hi ▸ (e ⟨i.val, h⟩).property
          · simp [h] at hi }
  refine (ellDiam_le P).trans (partitionDiam_le_of_forall P le_rfl fun i ↦ ?_)
  by_cases h : i.val < X.card
  · simp [P, h]
  · simp [P, h]

/-- If `X` is covered by `l` sets each of diameter at most `D` (with `0 ≤ D`), then
`ellDiam l X ≤ D`. -/
theorem ellDiam_le_of_cover {l : ℕ} {X : Finset E} {D : ℝ} (hD : 0 ≤ D)
    (C : Fin l → Finset E) (hcov : ∀ x ∈ X, ∃ i, x ∈ C i)
    (hdiam : ∀ i, Metric.diam (C i : Set E) ≤ D) :
    ellDiam l X ≤ D := by
  let f (x : X) : Fin l := (hcov x.val x.property).choose
  have hf : ∀ x : X, x.val ∈ C (f x) := fun x ↦ (hcov x.val x.property).choose_spec
  let P := KPartition.ofAssignment f
  refine (ellDiam_le P).trans (partitionDiam_le_of_forall P hD fun i ↦ ?_)
  have hsub : (P.clusters i : Set E) ⊆ (C i : Set E) := by
    intro x hx
    rw [Finset.mem_coe, KPartition.mem_ofAssignment_iff] at hx
    rcases hx with ⟨hxX, hfx⟩
    exact hfx ▸ hf ⟨x, hxX⟩
  exact (Metric.diam_mono hsub (C i).finite_toSet.isBounded).trans (hdiam i)

/-- **Definition `dfn:alpha-seq`** (`main.tex:311-313`): an ordered sequence `x : Fin m → E` is an
`(\alpha, k)`-sequence if for every `j` with `0 < j.val` and every `i` with `i.val < j.val`,
`dist (x i) (x j) > α * ellDiam (k - 1) (seqPrefix x j)`. -/
def IsAlphaKSeq (α : ℝ) (k : ℕ) {m : ℕ} (x : Fin m → E) : Prop :=
  ∀ j : Fin m, 0 < j.val →
    ∀ i : Fin m, i.val < j.val → α * ellDiam (k - 1) (seqPrefix x j) < dist (x i) (x j)

/-- Characterization of `IsAlphaKSeq`. -/
theorem isAlphaKSeq_iff {α : ℝ} {k m : ℕ} {x : Fin m → E} :
    IsAlphaKSeq α k x ↔
      ∀ j : Fin m, 0 < j.val →
        ∀ i : Fin m, i.val < j.val → α * ellDiam (k - 1) (seqPrefix x j) < dist (x i) (x j) := by
  rfl

/-- An empty sequence is vacuously an `(α, k)`-sequence. -/
theorem isAlphaKSeq_empty (α : ℝ) (k : ℕ) : IsAlphaKSeq α k (Fin.elim0 : Fin 0 → E) := by
  exact fun j ↦ Fin.elim0 j

/-- **Online Center measure $\mathrm{OC}_k(X)$** (`main.tex:171-174`): the maximum length `m` of a
`(2, k)`-sequence whose elements all belong to `X`. -/
noncomputable def onlineCenterMeasure (k : ℕ) (X : Finset E) : ℕ :=
  sSup {m : ℕ | ∃ x : Fin m → E, (∀ i, x i ∈ X) ∧ IsAlphaKSeq 2 k x}

/-- Every `(α, k)`-sequence with `0 ≤ α` is injective (all its points are pairwise distinct). -/
theorem IsAlphaKSeq.injective {α : ℝ} {k m : ℕ} {x : Fin m → E}
    (hα : 0 ≤ α) (hx : IsAlphaKSeq α k x) : Function.Injective x := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hpos : 0 < dist (x i) (x j) :=
      lt_of_le_of_lt (mul_nonneg hα (ellDiam_nonneg _ _)) (hx j (Nat.zero_lt_of_lt hlt) i hlt)
    rw [hij, dist_self] at hpos
    exact lt_irrefl 0 hpos
  · have hpos : 0 < dist (x j) (x i) :=
      lt_of_le_of_lt (mul_nonneg hα (ellDiam_nonneg _ _)) (hx i (Nat.zero_lt_of_lt hgt) j hgt)
    rw [hij, dist_self] at hpos
    exact lt_irrefl 0 hpos

/-- The length of any `(α, k)`-sequence in `X` (with `0 ≤ α`) is at most `X.card`. -/
theorem IsAlphaKSeq.length_le_card {α : ℝ} {k m : ℕ} {X : Finset E} {x : Fin m → E}
    (hα : 0 ≤ α) (hmem : ∀ i, x i ∈ X) (hx : IsAlphaKSeq α k x) : m ≤ X.card := by
  have hinj := hx.injective hα
  let f : Fin m ↪ X := ⟨fun i ↦ ⟨x i, hmem i⟩, fun _ _ h ↦ hinj (congrArg Subtype.val h)⟩
  simpa using Fintype.card_le_of_embedding f

/-- The set of `(2, k)`-sequence lengths in `X` is bounded above by `X.card`. -/
theorem bddAbove_oc_set (k : ℕ) (X : Finset E) :
    BddAbove {m : ℕ | ∃ x : Fin m → E, (∀ i, x i ∈ X) ∧ IsAlphaKSeq 2 k x} :=
  ⟨X.card, fun _ ⟨_, hmem, hx⟩ ↦ hx.length_le_card (by norm_num) hmem⟩

/-- `onlineCenterMeasure k X ≤ X.card`. -/
theorem onlineCenterMeasure_le_card (k : ℕ) (X : Finset E) :
    onlineCenterMeasure k X ≤ X.card := by
  apply csSup_le
  · exact ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
  · rintro _ ⟨_, hmem, hx⟩
    exact hx.length_le_card (by norm_num) hmem

/-- Every `(2, k)`-sequence of points in `X` has length at most `onlineCenterMeasure k X`. -/
theorem length_le_onlineCenterMeasure {k m : ℕ} {X : Finset E} {x : Fin m → E}
    (hmem : ∀ i, x i ∈ X) (hx : IsAlphaKSeq 2 k x) : m ≤ onlineCenterMeasure k X :=
  le_csSup (bddAbove_oc_set k X) ⟨x, hmem, hx⟩

/-- There exists a `(2, k)`-sequence in `X` of length exactly `onlineCenterMeasure k X`. -/
theorem exists_max_two_k_seq (k : ℕ) (X : Finset E) :
    ∃ x : Fin (onlineCenterMeasure k X) → E, (∀ i, x i ∈ X) ∧ IsAlphaKSeq 2 k x := by
  have hne : {m : ℕ | ∃ x : Fin m → E, (∀ i, x i ∈ X) ∧ IsAlphaKSeq 2 k x}.Nonempty :=
    ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
  exact Nat.sSup_mem hne (bddAbove_oc_set k X)

/-- Minimum pairwise distance between distinct points of `S`. -/
noncomputable def minPairDist (S : Finset E) : ℝ :=
  sInf {r : ℝ | ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ dist x y = r}

/-- **Aspect ratio** (`main.tex:655-657`): for a finite point set `S`,
`aspectRatio S = diam(S) / min_{x ≠ y ∈ S} d(x, y)`. -/
noncomputable def aspectRatio (S : Finset E) : ℝ :=
  Metric.diam (S : Set E) / minPairDist S

/-- `aspectRatio` equals `diam(S) / minPairDist S`. -/
theorem aspectRatio_eq_div (S : Finset E) :
    aspectRatio S = Metric.diam (S : Set E) / minPairDist S := by rfl

/-- If `S` has at least two distinct points (in a `MetricSpace`), then `0 < minPairDist S`
and the minimum is attained by some distinct pair `x ≠ y ∈ S`. -/
theorem exists_minPairDist {F : Type*} [MetricSpace F] {S : Finset F} (hS : 2 ≤ S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ dist x y = minPairDist S ∧ 0 < minPairDist S := by
  classical
  let pairs := (S ×ˢ S).filter fun p : F × F ↦ p.1 ≠ p.2
  have hpne : pairs.Nonempty := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (lt_of_lt_of_le Nat.one_lt_two hS)
    exact ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, hxy⟩⟩
  obtain ⟨⟨x, y⟩, hxy_mem, hmin⟩ := Finset.exists_min_image pairs (fun p ↦ dist p.1 p.2) hpne
  have hx : x ∈ S := (Finset.mem_product.1 (Finset.mem_filter.1 hxy_mem).1).1
  have hy : y ∈ S := (Finset.mem_product.1 (Finset.mem_filter.1 hxy_mem).1).2
  have hne : x ≠ y := (Finset.mem_filter.1 hxy_mem).2
  have heq : dist x y = minPairDist S := by
    apply le_antisymm
    · refine le_csInf ⟨dist x y, x, hx, y, hy, hne, rfl⟩ ?_
      rintro _ ⟨a, ha, b, hb, hab, rfl⟩
      exact hmin (a, b) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, hab⟩)
    · exact csInf_le ⟨0, fun _ ⟨_, _, _, _, _, h⟩ ↦ h ▸ dist_nonneg⟩ ⟨x, hx, y, hy, hne, rfl⟩
  exact ⟨x, hx, y, hy, hne, heq, heq ▸ dist_pos.2 hne⟩

/-- `minPairDist S ≤ dist x y` for any distinct `x, y ∈ S`. -/
theorem minPairDist_le_dist {S : Finset E} {x y : E} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    minPairDist S ≤ dist x y := by
  apply csInf_le
  · exact ⟨0, fun _ ⟨_, _, _, _, _, h⟩ ↦ h ▸ dist_nonneg⟩
  · exact ⟨x, hx, y, hy, hxy, rfl⟩

/-- If `a, b ∈ S` have `dist a b ≥ M` and `c ≠ d ∈ S` have `dist c d ≤ m` (with `0 ≤ M` and
`2 ≤ S.card` in a metric space), then `M / m ≤ aspectRatio S`. -/
theorem div_le_aspectRatio {F : Type*} [MetricSpace F] {S : Finset F} (hS : 2 ≤ S.card)
    {a b c d : F} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (hcd : c ≠ d)
    {M m : ℝ} (hM : 0 ≤ M) (hMle : M ≤ dist a b) (hm : dist c d ≤ m) :
    M / m ≤ aspectRatio S := by
  obtain ⟨_, _, _, _, _, _, hmin_pos⟩ := exists_minPairDist hS
  have hmin_le : minPairDist S ≤ m := (minPairDist_le_dist hc hd hcd).trans hm
  have hdiam_ge : M ≤ Metric.diam (S : Set F) :=
    hMle.trans (Metric.dist_le_diam_of_mem S.finite_toSet.isBounded ha hb)
  unfold aspectRatio
  exact div_le_div₀ (le_trans hM hdiam_ge) hdiam_ge hmin_pos hmin_le

end ComplexityDefs

/-! ### Online No-Substitution Streaming Algorithms (`alg:intro_online_setting`) -/

/-- A randomized online no-substitution clustering algorithm (`alg:intro_online_setting`,
`main.tex:116-128`). Upon arrival of the `t`-th point in a prefix `l`, the algorithm irrevocably
decides (as a measurable function of its random tape `ω : Ω` and the prefix `l` seen so far)
whether to add the current point to the set of centers. -/
structure OnlineClusteringAlg (E : Type*) where
  /-- Probability space of internal random coins. -/
  Ω : Type
  /-- Measurable space structure on `Ω`. -/
  instMeas : MeasurableSpace Ω
  /-- Probability measure over `Ω`. -/
  μ : @MeasureTheory.Measure Ω instMeas
  /-- `μ` is a probability measure. -/
  instProb : @MeasureTheory.IsProbabilityMeasure Ω instMeas μ
  /-- Online decision rule: `select ω l` is `true` iff the final point of nonempty prefix `l`
  is irrevocably added to the center set. -/
  select : Ω → List E → Bool
  /-- For every prefix `l`, the decision event `{ω | select ω l = true}` is measurable. -/
  measurable_select : ∀ l : List E,
    @Measurable Ω Bool instMeas ⊤ (fun ω ↦ select ω l)

attribute [instance] OnlineClusteringAlg.instMeas OnlineClusteringAlg.instProb

section OnlineBasic

variable {E : Type*}

/-- The list of centers selected by `alg` on stream `l` under randomness `ω`
(`alg:intro_online_setting`). For each `t < l.length`, `l[t]` is included iff
`alg.select ω (l.take (t + 1)) = true`. -/
def OnlineClusteringAlg.selectedList (alg : OnlineClusteringAlg E) (ω : alg.Ω) (l : List E) :
    List E :=
  (List.finRange l.length).filterMap fun t ↦
    if alg.select ω (l.take (t.val + 1)) then some l[t] else none

/-- The finite set of centers selected by `alg` on stream `l` under randomness `ω`. -/
noncomputable def OnlineClusteringAlg.selectedCenters (alg : OnlineClusteringAlg E)
    (ω : alg.Ω) (l : List E) : Finset E := by
  classical
  exact (alg.selectedList ω l).toFinset

/-- Membership in `selectedCenters`. -/
theorem OnlineClusteringAlg.mem_selectedCenters_iff (alg : OnlineClusteringAlg E)
    (ω : alg.Ω) (l : List E) (x : E) :
    x ∈ alg.selectedCenters ω l ↔
      ∃ t : Fin l.length, alg.select ω (l.take (t.val + 1)) = true ∧ l[t] = x := by
  classical
  simp only [selectedCenters, selectedList, List.mem_toFinset, List.mem_filterMap,
    List.mem_finRange, true_and]
  constructor
  · rintro ⟨t, ht⟩
    by_cases h : alg.select ω (l.take (t.val + 1)) = true
    · simp only [h, ↓reduceIte, Option.some.injEq] at ht
      exact ⟨t, h, ht⟩
    · simp [h] at ht
  · rintro ⟨t, h, rfl⟩
    exact ⟨t, by simp [h]⟩

/-- Every selected center belongs to the stream `l`. -/
theorem OnlineClusteringAlg.selectedCenters_subset (alg : OnlineClusteringAlg E)
    (ω : alg.Ω) (l : List E) :
    ∀ x ∈ alg.selectedCenters ω l, x ∈ l := by
  intro x hx
  rcases (alg.mem_selectedCenters_iff ω l x).1 hx with ⟨t, _, rfl⟩
  exact List.getElem_mem t.isLt

/-- On a `Nodup` stream `l`, the number of selected centers equals the number of steps `t` at which
`alg.select ω (l.take (t + 1)) = true`. -/
theorem OnlineClusteringAlg.card_selectedCenters_eq_of_nodup (alg : OnlineClusteringAlg E)
    (ω : alg.Ω) {l : List E} (hnodup : l.Nodup) :
    (alg.selectedCenters ω l).card =
      (Finset.univ.filter fun t : Fin l.length ↦
        alg.select ω (l.take (t.val + 1)) = true).card := by
  classical
  let s := Finset.univ.filter fun t : Fin l.length ↦ alg.select ω (l.take (t.val + 1)) = true
  have himg : alg.selectedCenters ω l = s.image (fun t : Fin l.length ↦ l[t]) := by
    ext x
    rw [alg.mem_selectedCenters_iff, Finset.mem_image]
    simp [s]
  rw [himg, Finset.card_image_of_injective]
  intro i j hij
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).1 hij)

end OnlineBasic

section OnlineApprox

variable {E : Type*} [PseudoMetricSpace E]

/-- An online no-substitution clustering algorithm is an `α`-approximation relative to `opt_k`
(`main.tex:159`) if on every nonempty stream `l` of distinct points, with probability at least
`9 / 10`, it selects a nonempty center set whose $k$-means cost is at most `α * optKMeansCost k`. -/
def IsAlphaApproxAlg (alg : OnlineClusteringAlg E) (k : ℕ) (α : ℝ) : Prop :=
  ∀ l : List E, l ≠ [] → l.Nodup →
    (9 / 10 : ℝ≥0∞) ≤ alg.μ
      {ω | (alg.selectedCenters ω l).Nonempty ∧
        centersCost (listToFinset l) (alg.selectedCenters ω l) ≤
          α * optKMeansCost k (listToFinset l)}

/-- Characterization of `IsAlphaApproxAlg`. -/
theorem isAlphaApproxAlg_iff {alg : OnlineClusteringAlg E} {k : ℕ} {α : ℝ} :
    IsAlphaApproxAlg alg k α ↔
      ∀ l : List E, l ≠ [] → l.Nodup →
        (9 / 10 : ℝ≥0∞) ≤ alg.μ
          {ω | (alg.selectedCenters ω l).Nonempty ∧
            centersCost (listToFinset l) (alg.selectedCenters ω l) ≤
              α * optKMeansCost k (listToFinset l)} := by
  rfl

end OnlineApprox

end Papers.arxiv_2012_14512
