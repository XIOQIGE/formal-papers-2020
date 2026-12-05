module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesús García Díaz, "A 3-2/b(G)-approximation
   algorithm for the graph burning problem", arXiv:2011.15019v1,
   https://arxiv.org/abs/2011.15019v1. Original paper copyright (c) 2020 the author, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Query.Arith.FloydWarshall
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2011_15019.Algorithms
import Mathlib.Tactic.Linarith

/-!
# Running-Time Analysis of Algorithm 1, BGP, and BGP+ (Section 3.1)

This module formalizes the complexity analysis of Section 3.1 (`Running time`, `main.tex`
L343–350) for `arXiv:2011.15019v1` (*A $3-2/b(G)$-approximation algorithm for the graph burning
problem*):

- **All-pairs shortest paths via Floyd–Warshall (`Cslib.Query.floydWarshall`)**: on any
  `G : SimpleGraph (Fin n)`, running `Cslib.Query.floydWarshall n (adjWeightMatrix G)` over an
  honest `MinTropical ℕ∞` oracle computes `G.edist` exactly with `2 * n ^ 3` arithmetic queries
  (`n ^ 3` additions and `n ^ 3` comparisons).
- **Incremental `O(n)` farthest-vertex maintenance (`incCenterDist`,
  `incCenterDist_eq_distToSet`)**: maintaining the running minimum distance vector `curDist` across
  iterations computes exact distances `distToSet G L.toFinset` in `O(n)` operations per step,
  giving `O(b(G) * n)` work per execution of Algorithm 1 or BGP.
- **Disjoint-frontier burned-set exploration (`bgpFrontier`, `bgpFrontier_pairwiseDisjoint`,
  `sum_card_bgpFrontier_le_card`, `sum_degree_bgpFrontier_le_card_sq`)**: across the entire `while`
  loop of Algorithm 2 (BGP), the explored frontier sets `B_c \ B_p` are pairwise disjoint, so each
  vertex's neighborhood is explored at most once, yielding `O(n^2)` total work for the burning
  check.
- **Overall `O(n^3)` bounds (`alg1OpCount_le_cubic`, `bgpOpCount_le_cubic`,
  `bgpPlusOpCount_le_cubic`, and `Asymptotics.IsBigO` corollaries)**: combining the three terms
  yields `O(n^3) + O(b(G) * n) = O(n^3)` for Algorithm 1,
  `O(n^3) + O(b(G) * n) + O(n^2) = O(n^3)` for BGP, and
  `O(n^3) + O(b(G) * n^2) + O(n^3) = O(n^3)` for BGP+.
-/

public section

open Cslib.Algorithms.Lean.KCenter
open Cslib.Algorithms.ShortestPaths
open Cslib.Query

namespace Papers.arxiv_2011_15019

/-! ### Floyd–Warshall Query Program Correctness and Exact `O(n^3)` Cost -/

section FloydWarshallQuery

/-- Running `Cslib.Query.floydWarshall` on `adjWeightMatrix G` under an honest `MinTropical ℕ∞`
oracle computes `G.edist` exactly on every vertex pair of `G : SimpleGraph (Fin n)`. -/
theorem eval_floydWarshall_adjWeightMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (oracle : {ι : Type} → ArithQuery (MinTropical ℕ∞) ι → ι)
    (hadd : ∀ a b, oracle (.add a b) = a + b)
    (hmul : ∀ a b, oracle (.mul a b) = a * b) (u v : Fin n) :
    MinTropical.untrop ((floydWarshall n (adjWeightMatrix G)).eval oracle u v) = G.edist u v := by
  have hfw := isShortestDistances_floydWarshall oracle hadd hmul (noNegCycle_adjWeightMatrix G)
  have heq := hfw.unique (isShortestDistances_edist G)
  have hentry := congrFun (congrFun heq u) v
  simp only [hentry, MinTropical.untrop_trop]

/-- Exact arithmetic query cost of Floyd–Warshall initialization (Line 1 of Algorithms 1 and 2):
`n ^ 3` comparisons plus `n ^ 3` additions (`2 * n ^ 3` operations total). -/
theorem cost_floydWarshall_adjWeightMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (oracle : {ι : Type} → ArithQuery (MinTropical ℕ∞) ι → ι) :
    (floydWarshall n (adjWeightMatrix G)).cost oracle (ArithQuery.weight 1 1) = 2 * n ^ 3 := by
  rw [cost_floydWarshall]
  ring

end FloydWarshallQuery

/-! ### Incremental `O(n)` Distance-Vector Maintenance -/

section IncrementalFarthest

variable {V : Type*}

/-- One `O(n)` update of the running distance-to-`S` vector upon inserting a new center `c`:
each vertex `u` updates its cached distance `cur u` to `min (cur u) (d u c)`. -/
noncomputable def updateCenterDist (d : V → V → ℕ∞) (cur : V → WithTop ℕ∞) (c : V) :
    V → WithTop ℕ∞ :=
  fun u ↦ min (cur u) (d u c : WithTop ℕ∞)

/-- Running distance-to-`S` vector obtained by starting from `fun _ ↦ ⊤` and applying
`updateCenterDist` for each center in `L` (`n` comparisons per center). -/
noncomputable def incCenterDist (d : V → V → ℕ∞) (L : List V) : V → WithTop ℕ∞ :=
  L.foldl (updateCenterDist d) (fun _ ↦ ⊤)

/-- Correctness of incremental distance maintenance (Section 3.1, L345): `incCenterDist G.edist L`
computes the exact distance `distToSet G L.toFinset` for every vertex `u ∈ V`. -/
theorem incCenterDist_eq_distToSet [DecidableEq V] (G : SimpleGraph V) (L : List V) (u : V) :
    incCenterDist G.edist L u = distToSet G L.toFinset u := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    rw [incCenterDist, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change min (incCenterDist G.edist xs u) (G.edist u x : WithTop ℕ∞) = _
    rw [ih]
    have hset : (xs ++ [x]).toFinset = insert x xs.toFinset := by
      ext z
      simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert,
        or_comm]
    rw [hset, distToSet_insert]
    exact min_comm _ _

end IncrementalFarthest

/-! ### Disjoint-Frontier Analysis of Algorithm 2's Burned-Set Check (`O(n^2)`) -/

section DisjointFrontiers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The newly burned frontier `B_c \ B_p` explored at iteration `t` of Algorithm 2 (BGP, line 12)
along the sequence `v₁ :: rest`. -/
def bgpFrontier (G : SimpleGraph V) [DecidableRel G.Adj] (v₁ : V) (rest : List V) (t : ℕ) :
    Finset V :=
  let st := bgpBurnTrace G v₁ (rest.take t)
  st.currBurned \ st.prevBurned

private lemma bgpBurnTrace_currBurned_mono (G : SimpleGraph V) [DecidableRel G.Adj] (v₁ : V)
    (rest : List V) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    (bgpBurnTrace G v₁ (rest.take t₁)).currBurned ⊆
      (bgpBurnTrace G v₁ (rest.take t₂)).currBurned := by
  induction ht with
  | refl => exact Finset.Subset.rfl
  | @step m _ ih =>
    by_cases hm : m < rest.length
    · have htake : rest.take (m + 1) = rest.take m ++ [rest[m]] :=
        List.take_succ_eq_append_getElem hm
      rw [htake, bgpBurnTrace_append_singleton]
      exact ih.trans (subset_bgpBurnStep_currBurned G _ _)
    · have hge : rest.length ≤ m := Nat.le_of_not_lt hm
      rw [List.take_of_length_le hge] at ih
      rw [List.take_of_length_le (Nat.le_succ_of_le hge)]
      exact ih

/-- For any `t₁ < t₂ ≤ rest.length`, every vertex burned by step `t₁` already belongs to
`prevBurned` (`B_p`) at step `t₂`. -/
theorem bgpBurnTrace_currBurned_subset_prevBurned (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₁ : V) (rest : List V) {t₁ t₂ : ℕ} (hlt : t₁ < t₂) (hbound : t₂ ≤ rest.length) :
    (bgpBurnTrace G v₁ (rest.take t₁)).currBurned ⊆
      (bgpBurnTrace G v₁ (rest.take t₂)).prevBurned := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t₂ ≠ 0)
  have hm : m < rest.length := by omega
  have htake : rest.take (m + 1) = rest.take m ++ [rest[m]] := List.take_succ_eq_append_getElem hm
  rw [htake, bgpBurnTrace_append_singleton, bgpBurnStep_prevBurned]
  exact bgpBurnTrace_currBurned_mono G v₁ rest (Nat.le_of_lt_succ hlt)

/-- **Pairwise disjointness of explored frontiers (Section 3.1, L347)**: across the entire `while`
loop of Algorithm 2 (BGP), the sets `B_c \ B_p` whose neighborhoods are expanded in line 12 are
pairwise disjoint, so each vertex's neighborhood is explored at most once. -/
theorem bgpFrontier_pairwiseDisjoint (G : SimpleGraph V) [DecidableRel G.Adj] (v₁ : V)
    (rest : List V) :
    Set.PairwiseDisjoint (Finset.range (rest.length + 1) : Set ℕ) (bgpFrontier G v₁ rest) := by
  intro t₁ ht₁ t₂ ht₂ hne
  rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
  rw [Function.onFun, Finset.disjoint_left]
  intro u hu₁ hu₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem_prev : u ∈ (bgpBurnTrace G v₁ (rest.take t₂)).prevBurned :=
      bgpBurnTrace_currBurned_subset_prevBurned G v₁ rest hlt (Nat.le_of_lt_succ ht₂)
        (Finset.mem_sdiff.mp hu₁).1
    exact (Finset.mem_sdiff.mp hu₂).2 hmem_prev
  · have hmem_prev : u ∈ (bgpBurnTrace G v₁ (rest.take t₁)).prevBurned :=
      bgpBurnTrace_currBurned_subset_prevBurned G v₁ rest hgt (Nat.le_of_lt_succ ht₁)
        (Finset.mem_sdiff.mp hu₂).1
    exact (Finset.mem_sdiff.mp hu₁).2 hmem_prev

/-- Total number of frontier vertices processed across all `while`-loop iterations of BGP is at
most `n = |V|`. -/
theorem sum_card_bgpFrontier_le_card (G : SimpleGraph V) [DecidableRel G.Adj] (v₁ : V)
    (rest : List V) :
    ∑ t ∈ Finset.range rest.length, (bgpFrontier G v₁ rest t).card ≤ Fintype.card V := by
  have hsub_range : (Finset.range rest.length : Set ℕ) ⊆ Finset.range (rest.length + 1) := by
    intro t ht
    rw [Finset.mem_coe, Finset.mem_range] at ht ⊢
    omega
  have hdisj := (bgpFrontier_pairwiseDisjoint G v₁ rest).subset hsub_range
  rw [← Finset.card_biUnion hdisj]
  exact Finset.card_le_univ _

/-- Total adjacency-list neighborhood checks `∑_t ∑_{u ∈ B_c \ B_p} deg(u)` across the entire
`while` loop of BGP is at most `∑_{v ∈ V} deg(v) ≤ n^2` (Section 3.1, L347). -/
theorem sum_degree_bgpFrontier_le_card_sq (G : SimpleGraph V) [DecidableRel G.Adj] (v₁ : V)
    (rest : List V) :
    ∑ t ∈ Finset.range rest.length, ∑ u ∈ bgpFrontier G v₁ rest t, G.degree u ≤
      (Fintype.card V) ^ 2 := by
  have hsub_range : (Finset.range rest.length : Set ℕ) ⊆ Finset.range (rest.length + 1) := by
    intro t ht
    rw [Finset.mem_coe, Finset.mem_range] at ht ⊢
    omega
  have hdisj := (bgpFrontier_pairwiseDisjoint G v₁ rest).subset hsub_range
  calc
    ∑ t ∈ Finset.range rest.length, ∑ u ∈ bgpFrontier G v₁ rest t, G.degree u
      = ∑ u ∈ (Finset.range rest.length).biUnion (bgpFrontier G v₁ rest), G.degree u :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ u : V, G.degree u :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ ≤ ∑ _u : V, Fintype.card V :=
        Finset.sum_le_sum fun u _ ↦ (G.degree_lt_card_verts u).le
    _ = (Fintype.card V) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, sq]

/-- Total adjacency-matrix neighborhood scans `∑_t |B_c \ B_p| * n` across the entire `while` loop
of BGP is at most `n^2` (Section 3.1, L347). -/
theorem sum_scan_bgpFrontier_le_card_sq (G : SimpleGraph V) [DecidableRel G.Adj] (v₁ : V)
    (rest : List V) :
    ∑ t ∈ Finset.range rest.length, (bgpFrontier G v₁ rest t).card * Fintype.card V ≤
      (Fintype.card V) ^ 2 := by
  rw [← Finset.sum_mul, sq]
  exact Nat.mul_le_mul_right (Fintype.card V) (sum_card_bgpFrontier_le_card G v₁ rest)

end DisjointFrontiers

/-! ### Total Operation Counts and `O(n^3)` Complexity Bounds (Section 3.1) -/

section CubicComplexity

section Alg1Complexity

variable {V : Type*} [Fintype V]

/-- Exact operation count of Algorithm 1 (`alg:1`, Section 3.1 L345):
`2 * n ^ 3` Floyd–Warshall operations + `2 * (b(G) - 1) * n` incremental farthest-vertex operations
+ `2 * b(G) - 2` padding writes. -/
noncomputable def alg1OpCount (G : SimpleGraph V) : ℕ :=
  2 * (Fintype.card V) ^ 3 + 2 * (G.burningNumber - 1) * Fintype.card V + (2 * G.burningNumber - 2)

/-- Section 3.1 (L345): Algorithm 1 runs in `O(n^3) + O(b(G) * n) = O(n^3)` operations
(explicitly at most `6 * n ^ 3` on every finite nonempty simple graph `G`). -/
theorem alg1OpCount_le_cubic [Nonempty V] (G : SimpleGraph V) :
    alg1OpCount G ≤ 6 * (Fintype.card V) ^ 3 := by
  unfold alg1OpCount
  set n := Fintype.card V
  have hn : 1 ≤ n := Fintype.card_pos
  have hb_le : G.burningNumber ≤ n := G.burningNumber_le_card
  have h1 : 2 * (G.burningNumber - 1) * n ≤ 2 * n * n :=
    Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 ((Nat.sub_le _ _).trans hb_le))
  have h2 : 2 * n * n ≤ 2 * n ^ 3 := by
    calc
      2 * n * n = 2 * n ^ 2 := by ring
      _ ≤ 2 * n ^ 2 * n := Nat.le_mul_of_pos_right _ hn
      _ = 2 * n ^ 3 := by ring
  have h3 : 2 * G.burningNumber - 2 ≤ 2 * n ^ 3 := by
    calc
      2 * G.burningNumber - 2 ≤ 2 * G.burningNumber := Nat.sub_le _ _
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 hb_le
      _ ≤ 2 * n * n ^ 2 := Nat.le_mul_of_pos_right _ (Nat.pow_pos hn)
      _ = 2 * n ^ 3 := by ring
  omega

end Alg1Complexity

section BgpComplexity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact operation count of one execution of Algorithm 2 (BGP, Section 3.1 L347) producing
`v₁ :: rest`: `2 * n ^ 3` Floyd–Warshall operations + `2 * rest.length * n` incremental
farthest-vertex operations + `∑_t |B_c \ B_p| * n` neighborhood checks across the `while` loop. -/
def bgpOpCount (G : SimpleGraph V) [DecidableRel G.Adj] (v₁ : V) (rest : List V) : ℕ :=
  2 * (Fintype.card V) ^ 3 +
    2 * rest.length * Fintype.card V +
    ∑ t ∈ Finset.range rest.length, (bgpFrontier G v₁ rest t).card * Fintype.card V

/-- Exact operation count of **BGP+** (Section 3.1 L349): one shared `2 * n ^ 3` Floyd–Warshall
initialization plus `n` executions of BGP (one per initial vertex `v₁ : V`, where `restOf v₁` is
the tail of BGP's output from `v₁`). -/
def bgpPlusOpCount (G : SimpleGraph V) [DecidableRel G.Adj] (restOf : V → List V) : ℕ :=
  2 * (Fintype.card V) ^ 3 +
    ∑ v₁ : V,
      (2 * (restOf v₁).length * Fintype.card V +
        ∑ t ∈ Finset.range (restOf v₁).length,
          (bgpFrontier G v₁ (restOf v₁) t).card * Fintype.card V)

/-- Section 3.1 (L347): Algorithm 2 (BGP) runs in `O(n^3) + O(b(G) * n) + O(n^2) = O(n^3)`
operations (explicitly at most `9 * n ^ 3` on every valid BGP execution `v₁ :: rest`). -/
theorem bgpOpCount_le_cubic [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v₁ : V} {rest : List V} (hbgp : IsBgpOutput G (v₁ :: rest)) :
    bgpOpCount G v₁ rest ≤ 9 * (Fintype.card V) ^ 3 := by
  unfold bgpOpCount
  set n := Fintype.card V
  have hn : 1 ≤ n := Fintype.card_pos
  have hb_le : G.burningNumber ≤ n := G.burningNumber_le_card
  have hlen : (v₁ :: rest).length ≤ 3 * G.burningNumber - 2 := (theorem_2 hbgp).2.2.2.1
  have hrest_le : rest.length ≤ 3 * n := by
    simp only [List.length_cons] at hlen
    omega
  have hff : 2 * rest.length * n ≤ 6 * n ^ 3 := by
    calc
      2 * rest.length * n ≤ 2 * (3 * n) * n :=
        Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 hrest_le)
      _ = 6 * n ^ 2 := by ring
      _ ≤ 6 * n ^ 2 * n := Nat.le_mul_of_pos_right _ hn
      _ = 6 * n ^ 3 := by ring
  have hscan : ∑ t ∈ Finset.range rest.length, (bgpFrontier G v₁ rest t).card * n ≤ n ^ 3 := by
    calc
      ∑ t ∈ Finset.range rest.length, (bgpFrontier G v₁ rest t).card * n ≤ n ^ 2 :=
        sum_scan_bgpFrontier_le_card_sq G v₁ rest
      _ ≤ n ^ 2 * n := Nat.le_mul_of_pos_right _ hn
      _ = n ^ 3 := by ring
  omega

/-- Section 3.1 (L349): **BGP+** runs in `O(n^3) + O(b(G) * n^2) + O(n^3) = O(n^3)` operations
(explicitly at most `9 * n ^ 3` when each start `v₁` executes a valid BGP run `v₁ :: restOf v₁`). -/
theorem bgpPlusOpCount_le_cubic [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {restOf : V → List V} (hbgp : ∀ v₁ : V, IsBgpOutput G (v₁ :: restOf v₁)) :
    bgpPlusOpCount G restOf ≤ 9 * (Fintype.card V) ^ 3 := by
  unfold bgpPlusOpCount
  set n := Fintype.card V
  have hb_le : G.burningNumber ≤ n := G.burningNumber_le_card
  have hper : ∀ v₁ : V,
      2 * (restOf v₁).length * n +
        ∑ t ∈ Finset.range (restOf v₁).length, (bgpFrontier G v₁ (restOf v₁) t).card * n ≤
      7 * n ^ 2 := by
    intro v₁
    have hlen : (v₁ :: restOf v₁).length ≤ 3 * G.burningNumber - 2 := (theorem_2 (hbgp v₁)).2.2.2.1
    have hrest_le : (restOf v₁).length ≤ 3 * n := by
      simp only [List.length_cons] at hlen
      omega
    have hff : 2 * (restOf v₁).length * n ≤ 6 * n ^ 2 := by
      calc
        2 * (restOf v₁).length * n ≤ 2 * (3 * n) * n :=
          Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 hrest_le)
        _ = 6 * n ^ 2 := by ring
    have hscan : ∑ t ∈ Finset.range (restOf v₁).length,
        (bgpFrontier G v₁ (restOf v₁) t).card * n ≤ n ^ 2 :=
      sum_scan_bgpFrontier_le_card_sq G v₁ (restOf v₁)
    omega
  have hsum :
      ∑ v₁ : V,
        (2 * (restOf v₁).length * n +
          ∑ t ∈ Finset.range (restOf v₁).length, (bgpFrontier G v₁ (restOf v₁) t).card * n) ≤
      7 * n ^ 3 := by
    calc
      ∑ v₁ : V,
          (2 * (restOf v₁).length * n +
            ∑ t ∈ Finset.range (restOf v₁).length, (bgpFrontier G v₁ (restOf v₁) t).card * n)
        ≤ ∑ _v₁ : V, 7 * n ^ 2 := Finset.sum_le_sum fun v₁ _ ↦ hper v₁
      _ = n * (7 * n ^ 2) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = 7 * n ^ 3 := by ring
  omega

end BgpComplexity

/-- Asymptotic `O(n^3)` summary (Section 3.1, L345–349): any family of worst-case operation counts
bounded by `9 * n ^ 3` (covering Algorithm 1, BGP, and BGP+ uniformly across all `n`-vertex graphs)
satisfies `f(n) = O(n^3)` as `n → ∞`. -/
theorem isBigO_cubic_of_le_nine_mul_cube {f : ℕ → ℕ} (hf : ∀ n : ℕ, 1 ≤ n → f n ≤ 9 * n ^ 3) :
    (fun n : ℕ ↦ (f n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨9, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) 3)]
  exact_mod_cast hf n hn

end CubicComplexity

end Papers.arxiv_2011_15019
