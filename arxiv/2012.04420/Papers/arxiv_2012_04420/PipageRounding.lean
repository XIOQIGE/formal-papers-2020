module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Schäfer, Bernard G. Zweers, "Maximum
   Coverage with Cluster Constraints: An LP-Based Approximation Technique", arXiv:2012.04420
   (v1), https://arxiv.org/abs/2012.04420v1. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Topology.Order.Compact
public import Papers.arxiv_2012_04420.Defs
/-!
# Pipage Rounding and Approximation Algorithm for Maximum Coverage with Knapsack Constraints
This module formalizes Section 3 (`ss:MCKP`) of Guido Schäfer and Bernard G. Zweers,
*Maximum Coverage with Cluster Constraints: An LP-Based Approximation Technique*
(`arXiv:2012.04420v1`), covering the pipage rounding objective bound, cycle and
$\mathcal{S}$-$\mathcal{S}$-path elimination in $H_x$, the bounded split property, and the
$\frac{1}{2}\left(1 - \frac{1}{e}\right)$-approximation algorithm for MCPK.
## Main declarations
* `Papers.arxiv_2012_04420.prod_le_mean_pow`, `one_sub_pow_mul_le_one_sub_pow`,
  `one_sub_inv_pow_le_exp_neg_one`, `MCPKInstance.one_sub_exp_neg_one_mul_lpObj_le_cpObj`:
  Pipage rounding inequalities proving $F(x) \ge \left(1 - \frac{1}{e}\right) L(x)$.
* `Papers.arxiv_2012_04420.supportDegreeS`, `supportDegreeK`, `supportDegree`, `IsSupportPath`,
  `IsSSPath`, `IsSKPath`, `IsKKPath`, `IsSupportCycle`, `IsSupportAcyclic`, `perturbLP`,
  `MCPKInstance.exists_acyclic_of_isFeasibleLP`, `MCPKInstance.exists_acyclic_optimal_isFeasibleLP`,
  `MCPKInstance.exists_acyclic_no_ssPath_of_isFeasibleLP`,
  `hasBoundedSplitProperty_of_acyclic_no_ssPath`,
  `MCPKInstance.exists_hasBoundedSplitProperty_of_isFeasibleLP`: Degrees, paths, cycles,
  alternating-matching perturbation $x(\varepsilon)$, and the bounded split property.
* `Papers.arxiv_2012_04420.alg1IntPart`, `alg1MatchPart`, `alg1Output`,
  `MCPKInstance.alg1_approx_chain`, `MCPKInstance.alg1_approx_optMCPK`,
  `MCPKInstance.exists_alg1_approx_optMCPK`: Algorithm 1 decomposition and its
  $\frac{1}{2}\left(1 - \frac{1}{e}\right)$ approximation guarantee.
## Source correspondence
* Section 3 (`ss:MCKP`), Lemma 1 (`lem:boundFonL`): `prod_le_mean_pow`,
  `one_sub_pow_mul_le_one_sub_pow`, `one_sub_inv_pow_le_exp_neg_one`,
  `MCPKInstance.one_sub_exp_neg_one_mul_optimalY_le`,
  `MCPKInstance.one_sub_exp_neg_one_mul_lpObj_le_cpObj`.
* Section 3 (`ss:MCKP`), Theorem 1 (`th:boundedsplit`) and Lemmas 2--4 (`lem:noCycles`,
  `lem:propUUpaths`, `lem:xSatisfiesBoundedSplit`, Equation `eq:xepsilon`): `IsSupportPath`,
  `IsSSPath`, `IsSKPath`, `IsKKPath`, `IsSupportCycle`, `IsSupportAcyclic`, `perturbLP`, `eps1`,
  `eps2`, `MCPKInstance.exists_acyclic_of_isFeasibleLP`,
  `MCPKInstance.exists_acyclic_optimal_isFeasibleLP`,
  `MCPKInstance.exists_acyclic_no_ssPath_of_isFeasibleLP`,
  `hasBoundedSplitProperty_of_acyclic_no_ssPath`,
  `MCPKInstance.exists_hasBoundedSplitProperty_of_isFeasibleLP`.
* Section 3 (`ss:MCKP`), Algorithm 1 (`alg:apxAlg`) and Theorem 2 (`th:apxalg`): `alg1IntPart`,
  `alg1MatchPart`, `alg1Output`, `MCPKInstance.alg1_approx_chain`,
  `MCPKInstance.alg1_approx_optMCPK`, `MCPKInstance.exists_alg1_approx_optMCPK`.
## Formalization notes
None.
-/
@[expose] public section
namespace Papers.arxiv_2012_04420
open Finset
/-! ### Section 3.1: Pipage Objective Lower Bound (Lemma 1) -/
/-- The arithmetic-geometric mean inequality for non-negative real numbers over a non-empty finite
set $s$: $\prod_{j \in s} a_j \le \left(\frac{1}{|s|} \sum_{j \in s} a_j\right)^{|s|}$. -/
theorem prod_le_mean_pow {α : Type*} {s : Finset α} (hs : s.Nonempty) {a : α → ℝ}
    (ha : ∀ j ∈ s, 0 ≤ a j) : ∏ j ∈ s, a j ≤ ((∑ j ∈ s, a j) / (s.card : ℝ)) ^ s.card := by
  have hcard_pos : 0 < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hcard_ne : (s.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hw_nonneg : ∀ j ∈ s, 0 ≤ (1 / (s.card : ℝ)) := fun _ _ ↦ div_nonneg zero_le_one hcard_pos.le
  have hw_sum : ∑ _j ∈ s, (1 / (s.card : ℝ)) = 1 := by
    rw [sum_const, nsmul_eq_mul, mul_one_div_cancel hcard_ne]
  have hamgm := Real.geom_mean_le_arith_mean_weighted s (fun _ ↦ 1 / (s.card : ℝ)) a
    hw_nonneg hw_sum ha
  rw [← mul_sum, one_div_mul_eq_div] at hamgm
  have hpow := pow_le_pow_left₀
    (prod_nonneg (fun j hj ↦ Real.rpow_nonneg (ha j hj) _)) hamgm s.card
  rw [← prod_pow] at hpow
  refine le_trans (le_of_eq (prod_congr rfl (fun j hj ↦ ?_))) hpow
  rw [← Real.rpow_natCast, ← Real.rpow_mul (ha j hj), one_div_mul_cancel hcard_ne, Real.rpow_one]
private lemma one_sub_pow_mul_le_aux (a z : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) (n : ℕ) : (1 - (1 - a) ^ n) * z ≤ 1 - (1 - a * z) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have haz_nonneg : 0 ≤ 1 - a * z := by nlinarith
    have h1a_le : (1 - a) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hstep : (1 - a * z) ^ (n + 1) ≤ (1 - (1 - (1 - a) ^ n) * z) * (1 - a * z) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right (by linarith) haz_nonneg
    have hdiff : 0 ≤ (1 - (1 - (1 - a) ^ (n + 1)) * z) -
        (1 - (1 - (1 - a) ^ n) * z) * (1 - a * z) := by
      have hfactor : (1 - (1 - (1 - a) ^ (n + 1)) * z) -
          (1 - (1 - (1 - a) ^ n) * z) * (1 - a * z) =
          a * z * (1 - z) * (1 - (1 - a) ^ n) := by rw [pow_succ]; ring
      rw [hfactor]
      exact mul_nonneg (mul_nonneg (mul_nonneg ha0 hz0) (sub_nonneg.mpr hz1))
        (sub_nonneg.mpr h1a_le)
    linarith
/-- For every integer $s \ge 1$ and $z \in [0, 1]$,
$\left(1 - \left(1 - \frac{1}{s}\right)^s\right) z \le 1 - \left(1 - \frac{z}{s}\right)^s$. -/
theorem one_sub_pow_mul_le_one_sub_pow {s : ℕ} (hs : 1 ≤ s) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (1 - (1 - 1 / (s : ℝ)) ^ s) * z ≤ 1 - (1 - z / (s : ℝ)) ^ s := by
  have hs_pos : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
  have h := one_sub_pow_mul_le_aux (1 / (s : ℝ)) z (by positivity)
    (div_le_one_of_le₀ hs_pos (by positivity)) hz0 hz1 s
  simpa [div_eq_mul_inv, mul_comm] using h
/-- For every integer $s \ge 1$, $\left(1 - \frac{1}{s}\right)^s \le \frac{1}{e}$. -/
theorem one_sub_inv_pow_le_exp_neg_one {s : ℕ} (hs : 1 ≤ s) :
    (1 - 1 / (s : ℝ)) ^ s ≤ (Real.exp 1)⁻¹ := by
  have hs_pos : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
  have hs_ne : (s : ℝ) ≠ 0 := by linarith
  have hnonneg : 0 ≤ 1 - 1 / (s : ℝ) := by
    linarith [div_le_one_of_le₀ hs_pos (by positivity : (0 : ℝ) ≤ s)]
  have hexp : 1 - 1 / (s : ℝ) ≤ Real.exp (-(1 / (s : ℝ))) := by
    linarith [Real.add_one_le_exp (-(1 / (s : ℝ)))]
  calc
    (1 - 1 / (s : ℝ)) ^ s ≤ (Real.exp (-(1 / (s : ℝ)))) ^ s := pow_le_pow_left₀ hnonneg hexp s
    _ = Real.exp ((s : ℝ) * (-(1 / (s : ℝ)))) := (Real.exp_nat_mul _ _).symm
    _ = Real.exp (-1) := by congr 1; field_simp [hs_ne]
    _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
namespace MCPKInstance
variable {I S K : Type*} (inst : MCPKInstance I S K)
/-- For every feasible solution $x$ of $(\mathrm{LP})$ and item $i \in \mathcal{I}$,
$\left(1 - \frac{1}{e}\right) y_i \le
1 - \prod_{j \in \mathcal{S}(i)} \left(1 - \sum_{k \in \mathcal{K}} x_{jk}\right)$. -/
theorem one_sub_exp_neg_one_mul_optimalY_le [Fintype S] [Fintype K]
    {x : S → K → ℝ} (hx : inst.IsFeasibleLP x) (i : I) : (1 - (Real.exp 1)⁻¹) * inst.optimalY x i ≤
      1 - ∏ j ∈ inst.coveringSubsets i, (1 - ∑ k, x j k) := by
  by_cases hne : (inst.coveringSubsets i).Nonempty
  · set s := (inst.coveringSubsets i).card
    have hs1 : 1 ≤ s := Nat.succ_le_of_lt hne.card_pos
    have hs_pos : 0 < (s : ℝ) := Nat.cast_pos.mpr hne.card_pos
    have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
    have hamgm := prod_le_mean_pow hne (fun j _ ↦ hx.one_sub_sum_nonneg j)
    have hmean_eq : (∑ j ∈ inst.coveringSubsets i, (1 - ∑ k, x j k)) / (s : ℝ) =
        1 - (∑ j ∈ inst.coveringSubsets i, ∑ k, x j k) / (s : ℝ) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
      change ((s : ℝ) - ∑ j ∈ inst.coveringSubsets i, ∑ k, x j k) / (s : ℝ) = _
      rw [sub_div, div_self hs_ne]
    rw [hmean_eq] at hamgm
    set z := inst.optimalY x i
    have hz0 : 0 ≤ z := hx.optimalY_nonneg i
    have hz1 : z ≤ 1 := inst.optimalY_le_one x i
    have hz_le_sum : z ≤ ∑ j ∈ inst.coveringSubsets i, ∑ k, x j k := inst.optimalY_le_sum x i
    have hbase_le : 1 - (∑ j ∈ inst.coveringSubsets i, ∑ k, x j k) / (s : ℝ) ≤ 1 - z / (s : ℝ) := by
      gcongr
    have hbase_nonneg : 0 ≤ 1 - (∑ j ∈ inst.coveringSubsets i, ∑ k, x j k) / (s : ℝ) := by
      rw [← hmean_eq]; exact div_nonneg (sum_nonneg (fun j _ ↦ hx.one_sub_sum_nonneg j)) hs_pos.le
    have hpow_le := pow_le_pow_left₀ hbase_nonneg hbase_le s
    have hsec := one_sub_pow_mul_le_one_sub_pow hs1 hz0 hz1
    have hexp := one_sub_inv_pow_le_exp_neg_one hs1
    have hexp_mul : (1 - (Real.exp 1)⁻¹) * z ≤ (1 - (1 - 1 / (s : ℝ)) ^ s) * z :=
      mul_le_mul_of_nonneg_right (by linarith) hz0
    linarith
  · rw [not_nonempty_iff_eq_empty] at hne
    have hy0 : inst.optimalY x i = 0 := by
      change min 1 (∑ j ∈ inst.coveringSubsets i, ∑ k, x j k) = 0
      rw [hne, sum_empty, min_eq_right zero_le_one]
    rw [hy0, hne, prod_empty, mul_zero, sub_self]
/-- For every feasible solution $x$ of $(\mathrm{LP})$,
$F(x) \ge \left(1 - \frac{1}{e}\right) L(x)$. -/
theorem one_sub_exp_neg_one_mul_lpObj_le_cpObj [Fintype I] [Fintype S] [Fintype K]
    {x : S → K → ℝ} (hx : inst.IsFeasibleLP x) :
    (1 - (Real.exp 1)⁻¹) * inst.lpObj x ≤ inst.cpObj x := by
  change (1 - (Real.exp 1)⁻¹) * ∑ i, inst.profit i * inst.optimalY x i ≤
    ∑ i, inst.profit i * (1 - ∏ j ∈ inst.coveringSubsets i, (1 - ∑ k, x j k))
  rw [mul_sum]; refine sum_le_sum (fun i _ ↦ ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (inst.one_sub_exp_neg_one_mul_optimalY_le hx i)
    (inst.profit_nonneg i)
end MCPKInstance
/-! ### Section 3.2: Degrees, Paths, Cycles, and Alternating Matchings in $H_x$ -/
section SupportPathsAndCycles
variable {S K : Type*}
/-- The degree of a subset node $j \in \mathcal{S}$ in the bipartite support graph $H_x$. -/
noncomputable def supportDegreeS [Fintype S] [Fintype K] (x : S → K → ℝ) (j : S) : ℕ :=
  (@Finset.filter K (fun k : K ↦ (j, k) ∈ supportEdges x) (Classical.decPred _) univ).card
/-- The degree of a knapsack node $k \in \mathcal{K}$ in the bipartite support graph $H_x$. -/
noncomputable def supportDegreeK [Fintype S] [Fintype K] (x : S → K → ℝ) (k : K) : ℕ :=
  (@Finset.filter S (fun j : S ↦ (j, k) ∈ supportEdges x) (Classical.decPred _) univ).card
/-- The degree of a vertex $u \in \mathcal{S} \cup \mathcal{K}$ in the support graph $H_x$. -/
noncomputable def supportDegree [Fintype S] [Fintype K] (x : S → K → ℝ) : S ⊕ K → ℕ
  | Sum.inl j => supportDegreeS x j
  | Sum.inr k => supportDegreeK x k
lemma supportDegreeS_eq_zero_iff [Fintype S] [Fintype K] {x : S → K → ℝ} {j : S} :
    supportDegreeS x j = 0 ↔ ∀ k : K, (j, k) ∉ supportEdges x := by
  classical simp [supportDegreeS, filter_eq_empty_iff]
lemma supportDegreeS_pos_iff [Fintype S] [Fintype K] {x : S → K → ℝ} {j : S} :
    0 < supportDegreeS x j ↔ ∃ k : K, (j, k) ∈ supportEdges x := by
  classical simp [supportDegreeS, card_pos, Finset.Nonempty]
lemma supportDegreeS_eq_one_iff [Fintype S] [Fintype K] {x : S → K → ℝ} {j : S} :
    supportDegreeS x j = 1 ↔
      ∃ k : K, (j, k) ∈ supportEdges x ∧ ∀ k' : K, (j, k') ∈ supportEdges x → k' = k := by
  classical simp [supportDegreeS, card_eq_one, eq_singleton_iff_unique_mem]
lemma supportDegreeK_eq_one_iff [Fintype S] [Fintype K] {x : S → K → ℝ} {k : K} :
    supportDegreeK x k = 1 ↔
      ∃ j : S, (j, k) ∈ supportEdges x ∧ ∀ j' : S, (j', k) ∈ supportEdges x → j' = j := by
  classical simp [supportDegreeK, card_eq_one, eq_singleton_iff_unique_mem]
/-- A list of vertices $P = (u_1, \dots, u_t)$ is a simple path in the support graph $H_x$ if it
has length at least $2$, contains no duplicate vertices, and every consecutive pair of vertices is
adjacent in $H_x$. -/
def IsSupportPath (x : S → K → ℝ) (P : List (S ⊕ K)) : Prop :=
  2 ≤ P.length ∧ P.Nodup ∧ P.IsChain (supportGraph x).Adj
/-- A simple path $P = (u_1, \dots, u_t)$ in $H_x$ is a maximal degree-one path if its start and
end vertices both have degree one in $H_x$. -/
def IsMaximalDegOnePath [Fintype S] [Fintype K] (x : S → K → ℝ) (P : List (S ⊕ K)) : Prop :=
  IsSupportPath x P ∧ ∃ u₁ u_t : S ⊕ K,
    P.head? = some u₁ ∧ P.getLast? = some u_t ∧ supportDegree x u₁ = 1 ∧ supportDegree x u_t = 1
/-- A simple path $P = (u_1, \dots, u_t)$ in $H_x$ is an $\mathcal{S}$-$\mathcal{S}$-path if it
starts and ends at degree-one vertices $u_1, u_t \in \mathcal{S}$. -/
def IsSSPath [Fintype S] [Fintype K] (x : S → K → ℝ) (P : List (S ⊕ K)) : Prop :=
  IsSupportPath x P ∧ ∃ j₁ j₂ : S, P.head? = some (Sum.inl j₁) ∧
    P.getLast? = some (Sum.inl j₂) ∧ supportDegreeS x j₁ = 1 ∧ supportDegreeS x j₂ = 1
/-- A simple path $P = (u_1, \dots, u_t)$ in $H_x$ is an $\mathcal{S}$-$\mathcal{K}$-path if it
starts at a degree-one vertex $u_1 \in \mathcal{S}$ and ends at a degree-one vertex
$u_t \in \mathcal{K}$. -/
def IsSKPath [Fintype S] [Fintype K] (x : S → K → ℝ) (P : List (S ⊕ K)) : Prop :=
  IsSupportPath x P ∧ ∃ (j : S) (k : K), P.head? = some (Sum.inl j) ∧
    P.getLast? = some (Sum.inr k) ∧ supportDegreeS x j = 1 ∧ supportDegreeK x k = 1
/-- A simple path $P = (u_1, \dots, u_t)$ in $H_x$ is a $\mathcal{K}$-$\mathcal{K}$-path if it
starts and ends at degree-one vertices $u_1, u_t \in \mathcal{K}$. -/
def IsKKPath [Fintype S] [Fintype K] (x : S → K → ℝ) (P : List (S ⊕ K)) : Prop :=
  IsSupportPath x P ∧ ∃ k₁ k₂ : K, P.head? = some (Sum.inr k₁) ∧
    P.getLast? = some (Sum.inr k₂) ∧ supportDegreeK x k₁ = 1 ∧ supportDegreeK x k₂ = 1
/-- A list of vertices $C = (u_1, \dots, u_t)$ forms a simple cycle $(u_1, \dots, u_t, u_1)$ in the
bipartite support graph $H_x$ if $t \ge 3$, the vertices of $C$ are pairwise distinct, consecutive
vertices in $C$ are adjacent in $H_x$, and $u_t$ is adjacent to $u_1$ in $H_x$. -/
def IsSupportCycle (x : S → K → ℝ) (C : List (S ⊕ K)) : Prop :=
  3 ≤ C.length ∧ C.Nodup ∧ C.IsChain (supportGraph x).Adj ∧
    ∃ u₁ u_t : S ⊕ K, C.head? = some u₁ ∧ C.getLast? = some u_t ∧ (supportGraph x).Adj u_t u₁
/-- The bipartite support graph $H_x$ is acyclic if it contains no simple cycles. -/
def IsSupportAcyclic (x : S → K → ℝ) : Prop := ∀ C : List (S ⊕ K), ¬IsSupportCycle x C
lemma isSupportAcyclic_mono [Fintype S] [Fintype K] {x₁ x₂ : S → K → ℝ}
    (hsub : supportEdges x₁ ⊆ supportEdges x₂) (hac : IsSupportAcyclic x₂) :
    IsSupportAcyclic x₁ := by
  have hadj : ∀ u v, (supportGraph x₁).Adj u v → (supportGraph x₂).Adj u v := by
    intro u v huv; cases u <;> cases v <;> try exact False.elim huv
    · exact mem_supportEdges.mp (hsub ((mem_supportEdges (e := (_, _))).mpr huv))
    · exact mem_supportEdges.mp (hsub ((mem_supportEdges (e := (_, _))).mpr huv))
  intro C ⟨hlen, hnodup, hchain, u₁, u_t, hhead, hlast, hclose⟩
  exact hac C ⟨hlen, hnodup, hchain.imp hadj, u₁, u_t, hhead, hlast, hadj u_t u₁ hclose⟩
/-- A pair of disjoint support matchings $(M_1, M_2)$ in $H_x$ forms a cycle-type alternating
matching pair if $M_1$ is non-empty and $M_1, M_2$ cover the exact same subset endpoints in
$\mathcal{S}$ and the exact same knapsack endpoints in $\mathcal{K}$. -/
structure IsCycleMatchingPair [Fintype S] [Fintype K] (x : S → K → ℝ)
    (M₁ M₂ : Finset (S × K)) : Prop where
  matching₁ : IsSupportMatching x M₁
  matching₂ : IsSupportMatching x M₂
  disjoint : Disjoint M₁ M₂
  nonempty₁ : M₁.Nonempty
  same_S : ∀ j : S, (∃ k : K, (j, k) ∈ M₁) ↔ (∃ k : K, (j, k) ∈ M₂)
  same_K : ∀ k : K, (∃ j : S, (j, k) ∈ M₁) ↔ (∃ j : S, (j, k) ∈ M₂)
/-- A pair of disjoint support matchings $(M_1, M_2)$ in $H_x$ forms an
$\mathcal{S}$-$\mathcal{S}$-path alternating matching pair with endpoints $j_1 \ne j_2 \in
\mathcal{S}$ if $j_1$ and $j_2$ have degree one in $H_x$, $j_1$ is covered by $M_1$ and not $M_2$,
$j_2$ is covered by $M_2$ and not $M_1$, every other $j \in \mathcal{S}$ is covered by $M_1$ if and
only if it is covered by $M_2$, and every $k \in \mathcal{K}$ is covered by $M_1$ if and only if it
is covered by $M_2$. -/
structure IsSSPathMatchingPair [Fintype S] [Fintype K] (x : S → K → ℝ)
    (M₁ M₂ : Finset (S × K)) (j₁ j₂ : S) : Prop where
  matching₁ : IsSupportMatching x M₁
  matching₂ : IsSupportMatching x M₂
  disjoint : Disjoint M₁ M₂
  ne_endpoints : j₁ ≠ j₂
  deg_j₁ : supportDegreeS x j₁ = 1
  deg_j₂ : supportDegreeS x j₂ = 1
  j₁_mem₁ : ∃ k : K, (j₁, k) ∈ M₁
  j₁_not_mem₂ : ¬∃ k : K, (j₁, k) ∈ M₂
  j₂_mem₂ : ∃ k : K, (j₂, k) ∈ M₂
  j₂_not_mem₁ : ¬∃ k : K, (j₂, k) ∈ M₁
  same_S_other : ∀ j : S, j ≠ j₁ → j ≠ j₂ →
    ((∃ k : K, (j, k) ∈ M₁) ↔ (∃ k : K, (j, k) ∈ M₂))
  same_K : ∀ k : K, (∃ j : S, (j, k) ∈ M₁) ↔ (∃ j : S, (j, k) ∈ M₂)
/-- The set of $(\mathcal{S} \to \mathcal{K})$ edges traversed along a vertex sequence
`L : List (S ⊕ K)`. -/
def walkEdgesSK [DecidableEq S] [DecidableEq K] : List (S ⊕ K) → Finset (S × K)
  | [] | [_] => ∅
  | Sum.inl j :: Sum.inr k :: rest => insert (j, k) (walkEdgesSK (Sum.inr k :: rest))
  | _ :: v :: rest => walkEdgesSK (v :: rest)
/-- The set of $(\mathcal{K} \to \mathcal{S})$ edges traversed along a vertex sequence
`L : List (S ⊕ K)`. -/
def walkEdgesKS [DecidableEq S] [DecidableEq K] : List (S ⊕ K) → Finset (S × K)
  | [] | [_] => ∅
  | Sum.inr k :: Sum.inl j :: rest => insert (j, k) (walkEdgesKS (Sum.inl j :: rest))
  | _ :: v :: rest => walkEdgesKS (v :: rest)
private lemma isSupportMatching_insert [Fintype S] [Fintype K] [DecidableEq S] [DecidableEq K]
    {x : S → K → ℝ} {M : Finset (S × K)} (hM : IsSupportMatching x M) {j₀ : S} {k₀ : K}
    (hjk₀ : (j₀, k₀) ∈ supportEdges x) (hj₀ : ∀ k, (j₀, k) ∉ M) (hk₀ : ∀ j, (j, k₀) ∉ M) :
    IsSupportMatching x (insert (j₀, k₀) M) := by
  refine ⟨insert_subset hjk₀ hM.1, ?_, ?_⟩
  · rintro ⟨j₁, k₁⟩ he₁ ⟨j₂, k₂⟩ he₂ (hfst : j₁ = j₂)
    rcases mem_insert.mp he₁ with h₁ | he₁' <;> rcases mem_insert.mp he₂ with h₂ | he₂'
    · exact h₁.trans h₂.symm
    · exact False.elim (hj₀ k₂ ((Prod.mk.inj h₁).1 ▸ hfst ▸ he₂'))
    · exact False.elim (hj₀ k₁ ((Prod.mk.inj h₂).1 ▸ hfst.symm ▸ he₁'))
    · exact hM.2.1 _ he₁' _ he₂' hfst
  · rintro ⟨j₁, k₁⟩ he₁ ⟨j₂, k₂⟩ he₂ (hsnd : k₁ = k₂)
    rcases mem_insert.mp he₁ with h₁ | he₁' <;> rcases mem_insert.mp he₂ with h₂ | he₂'
    · exact h₁.trans h₂.symm
    · exact False.elim (hk₀ j₂ ((Prod.mk.inj h₁).2 ▸ hsnd ▸ he₂'))
    · exact False.elim (hk₀ j₁ ((Prod.mk.inj h₂).2 ▸ hsnd.symm ▸ he₁'))
    · exact hM.2.2 _ he₁' _ he₂' hsnd
private lemma mem_insert_prod_fst {α β : Type*} [DecidableEq α] [DecidableEq β]
    (a a₀ : α) (b₀ : β) (s : Finset (α × β)) :
    (∃ b, (a, b) ∈ insert (a₀, b₀) s) ↔ a = a₀ ∨ ∃ b, (a, b) ∈ s :=
  ⟨fun ⟨b, hb⟩ ↦ (mem_insert.mp hb).elim (fun h ↦ Or.inl (Prod.mk.inj h).1)
      (fun h ↦ Or.inr ⟨b, h⟩),
    fun h ↦ h.elim (fun h ↦ ⟨b₀, h ▸ mem_insert_self _ _⟩)
      (fun ⟨b, hb⟩ ↦ ⟨b, mem_insert_of_mem hb⟩)⟩
private lemma mem_insert_prod_snd {α β : Type*} [DecidableEq α] [DecidableEq β]
    (a₀ : α) (b b₀ : β) (s : Finset (α × β)) :
    (∃ a, (a, b) ∈ insert (a₀, b₀) s) ↔ b = b₀ ∨ ∃ a, (a, b) ∈ s :=
  ⟨fun ⟨a, ha⟩ ↦ (mem_insert.mp ha).elim (fun h ↦ Or.inl (Prod.mk.inj h).2)
      (fun h ↦ Or.inr ⟨a, h⟩),
    fun h ↦ h.elim (fun h ↦ ⟨a₀, h ▸ mem_insert_self _ _⟩)
      (fun ⟨a, ha⟩ ↦ ⟨a, mem_insert_of_mem ha⟩)⟩
private lemma exists_mem_walkEdgesSK_fst [DecidableEq S] [DecidableEq K] {x : S → K → ℝ} :
    ∀ {L : List (S ⊕ K)}, L.IsChain (supportGraph x).Adj → ∀ j : S,
      (∃ k : K, (j, k) ∈ walkEdgesSK L) ↔ Sum.inl j ∈ L.dropLast
  | [], _, _ | [_], _, _ => by simp [walkEdgesSK]
  | u :: v :: rest, hchain, j => by
    rcases List.isChain_cons_cons.mp hchain with ⟨huv, hrest⟩
    have ih := exists_mem_walkEdgesSK_fst hrest j
    cases u <;> cases v <;> try exact False.elim huv
    · rename_i j₀ k₀
      change (∃ k, (j, k) ∈ insert (j₀, k₀) (walkEdgesSK (Sum.inr k₀ :: rest))) ↔
        Sum.inl j ∈ Sum.inl j₀ :: (Sum.inr k₀ :: rest).dropLast
      rw [mem_insert_prod_fst, List.mem_cons, Sum.inl.injEq, ih]
    · rename_i k₀ j₀
      change (∃ k, (j, k) ∈ walkEdgesSK (Sum.inl j₀ :: rest)) ↔
        Sum.inl j ∈ Sum.inr k₀ :: (Sum.inl j₀ :: rest).dropLast
      simp only [List.mem_cons, reduceCtorEq, false_or, ih]
private lemma exists_mem_walkEdgesSK_snd [DecidableEq S] [DecidableEq K] {x : S → K → ℝ} :
    ∀ {L : List (S ⊕ K)}, L.IsChain (supportGraph x).Adj → ∀ k : K,
      (∃ j : S, (j, k) ∈ walkEdgesSK L) ↔ Sum.inr k ∈ L.tail
  | [], _, _ | [_], _, _ => by simp [walkEdgesSK]
  | u :: v :: rest, hchain, k => by
    rcases List.isChain_cons_cons.mp hchain with ⟨huv, hrest⟩
    have ih := exists_mem_walkEdgesSK_snd hrest k
    cases u <;> cases v <;> try exact False.elim huv
    · rename_i j₀ k₀
      change (∃ j, (j, k) ∈ insert (j₀, k₀) (walkEdgesSK (Sum.inr k₀ :: rest))) ↔
        Sum.inr k ∈ Sum.inr k₀ :: rest
      change _ ↔ Sum.inr k ∈ rest at ih
      rw [mem_insert_prod_snd, List.mem_cons, Sum.inr.injEq, ih]
    · rename_i k₀ j₀
      change (∃ j, (j, k) ∈ walkEdgesSK (Sum.inl j₀ :: rest)) ↔ Sum.inr k ∈ Sum.inl j₀ :: rest
      change _ ↔ Sum.inr k ∈ rest at ih; simp only [List.mem_cons, reduceCtorEq, false_or, ih]
private lemma exists_mem_walkEdgesKS_fst [DecidableEq S] [DecidableEq K] {x : S → K → ℝ} :
    ∀ {L : List (S ⊕ K)}, L.IsChain (supportGraph x).Adj → ∀ j : S,
      (∃ k : K, (j, k) ∈ walkEdgesKS L) ↔ Sum.inl j ∈ L.tail
  | [], _, _ | [_], _, _ => by simp [walkEdgesKS]
  | u :: v :: rest, hchain, j => by
    rcases List.isChain_cons_cons.mp hchain with ⟨huv, hrest⟩
    have ih := exists_mem_walkEdgesKS_fst hrest j
    cases u <;> cases v <;> try exact False.elim huv
    · rename_i j₀ k₀
      change (∃ k, (j, k) ∈ walkEdgesKS (Sum.inr k₀ :: rest)) ↔ Sum.inl j ∈ Sum.inr k₀ :: rest
      change _ ↔ Sum.inl j ∈ rest at ih; simp only [List.mem_cons, reduceCtorEq, false_or, ih]
    · rename_i k₀ j₀
      change (∃ k, (j, k) ∈ insert (j₀, k₀) (walkEdgesKS (Sum.inl j₀ :: rest))) ↔
        Sum.inl j ∈ Sum.inl j₀ :: rest
      change _ ↔ Sum.inl j ∈ rest at ih
      rw [mem_insert_prod_fst, List.mem_cons, Sum.inl.injEq, ih]
private lemma exists_mem_walkEdgesKS_snd [DecidableEq S] [DecidableEq K] {x : S → K → ℝ} :
    ∀ {L : List (S ⊕ K)}, L.IsChain (supportGraph x).Adj → ∀ k : K,
      (∃ j : S, (j, k) ∈ walkEdgesKS L) ↔ Sum.inr k ∈ L.dropLast
  | [], _, _ | [_], _, _ => by simp [walkEdgesKS]
  | u :: v :: rest, hchain, k => by
    rcases List.isChain_cons_cons.mp hchain with ⟨huv, hrest⟩
    have ih := exists_mem_walkEdgesKS_snd hrest k
    cases u <;> cases v <;> try exact False.elim huv
    · rename_i j₀ k₀
      change (∃ j, (j, k) ∈ walkEdgesKS (Sum.inr k₀ :: rest)) ↔
        Sum.inr k ∈ Sum.inl j₀ :: (Sum.inr k₀ :: rest).dropLast
      simp only [List.mem_cons, reduceCtorEq, false_or, ih]
    · rename_i k₀ j₀
      change (∃ j, (j, k) ∈ insert (j₀, k₀) (walkEdgesKS (Sum.inl j₀ :: rest))) ↔
        Sum.inr k ∈ Sum.inr k₀ :: (Sum.inl j₀ :: rest).dropLast
      rw [mem_insert_prod_snd, List.mem_cons, Sum.inr.injEq, ih]
private lemma isSupportMatching_walkEdgesSK [Fintype S] [Fintype K] [DecidableEq S] [DecidableEq K]
    {x : S → K → ℝ} : ∀ {L : List (S ⊕ K)}, L.IsChain (supportGraph x).Adj →
      L.dropLast.Nodup → L.tail.Nodup → IsSupportMatching x (walkEdgesSK L)
  | [], _, _, _ | [_], _, _, _ => isSupportMatching_empty x
  | u :: v :: rest, hchain, hd, ht => by
    rcases List.isChain_cons_cons.mp hchain with ⟨huv, hrest⟩
    change (u :: (v :: rest).dropLast).Nodup at hd; rw [List.nodup_cons] at hd
    change (v :: rest).Nodup at ht
    have ih := isSupportMatching_walkEdgesSK hrest hd.2 ht.tail
    cases u <;> cases v <;> try exact False.elim huv
    · rename_i j₀ k₀; rw [List.nodup_cons] at ht
      exact isSupportMatching_insert ih (mem_supportEdges.mpr huv)
        (fun k hmem ↦ hd.1 ((exists_mem_walkEdgesSK_fst hrest j₀).mp ⟨k, hmem⟩))
        (fun j hmem ↦ ht.1 ((exists_mem_walkEdgesSK_snd hrest k₀).mp ⟨j, hmem⟩))
    · exact ih
private lemma isSupportMatching_walkEdgesKS [Fintype S] [Fintype K] [DecidableEq S] [DecidableEq K]
    {x : S → K → ℝ} : ∀ {L : List (S ⊕ K)}, L.IsChain (supportGraph x).Adj →
      L.dropLast.Nodup → L.tail.Nodup → IsSupportMatching x (walkEdgesKS L)
  | [], _, _, _ | [_], _, _, _ => isSupportMatching_empty x
  | u :: v :: rest, hchain, hd, ht => by
    rcases List.isChain_cons_cons.mp hchain with ⟨huv, hrest⟩
    change (u :: (v :: rest).dropLast).Nodup at hd; rw [List.nodup_cons] at hd
    change (v :: rest).Nodup at ht
    have ih := isSupportMatching_walkEdgesKS hrest hd.2 ht.tail
    cases u <;> cases v <;> try exact False.elim huv
    · exact ih
    · rename_i k₀ j₀; rw [List.nodup_cons] at ht
      exact isSupportMatching_insert ih (mem_supportEdges.mpr huv)
        (fun k hmem ↦ ht.1 ((exists_mem_walkEdgesKS_fst hrest j₀).mp ⟨k, hmem⟩))
        (fun j hmem ↦ hd.1 ((exists_mem_walkEdgesKS_snd hrest k₀).mp ⟨j, hmem⟩))
private lemma disjoint_walkEdgesSK_walkEdgesKS_of_nodup [DecidableEq S] [DecidableEq K]
    {x : S → K → ℝ} : ∀ {L : List (S ⊕ K)}, L.IsChain (supportGraph x).Adj → L.Nodup →
      Disjoint (walkEdgesSK L) (walkEdgesKS L)
  | [], _, _ | [_], _, _ => disjoint_empty_left _
  | u :: v :: rest, hchain, hnodup => by
    rcases List.isChain_cons_cons.mp hchain with ⟨huv, hrest⟩; rw [List.nodup_cons] at hnodup
    have ih := disjoint_walkEdgesSK_walkEdgesKS_of_nodup hrest hnodup.2
    cases u <;> cases v <;> try exact False.elim huv
    · rename_i j₀ k₀
      change Disjoint (insert (j₀, k₀) (walkEdgesSK (Sum.inr k₀ :: rest)))
        (walkEdgesKS (Sum.inr k₀ :: rest))
      exact disjoint_insert_left.mpr ⟨fun hmem ↦ hnodup.1 (List.mem_cons_of_mem _
        ((exists_mem_walkEdgesKS_fst hrest j₀).mp ⟨k₀, hmem⟩)), ih⟩
    · rename_i k₀ j₀
      change Disjoint (walkEdgesSK (Sum.inl j₀ :: rest))
        (insert (j₀, k₀) (walkEdgesKS (Sum.inl j₀ :: rest)))
      exact disjoint_insert_right.mpr ⟨fun hmem ↦ hnodup.1 (List.mem_cons_of_mem _
        ((exists_mem_walkEdgesSK_snd hrest k₀).mp ⟨j₀, hmem⟩)), ih⟩
/-- Every simple cycle $C$ in $H_x$ can be decomposed into a cycle-type alternating pair of
matchings $(M_1, M_2)$. -/
theorem exists_isCycleMatchingPair_of_isSupportCycle [Fintype S] [Fintype K]
    {x : S → K → ℝ} {C : List (S ⊕ K)} (hC : IsSupportCycle x C) :
    ∃ M₁ M₂ : Finset (S × K), IsCycleMatchingPair x M₁ M₂ := by
  classical
  rcases hC with ⟨hlen, hnodup, hchain, u₀, u_t, hhead, hlast, hclose⟩
  rcases C with _ | ⟨u₁, _ | ⟨v, _ | ⟨w, rest₀⟩⟩⟩ <;> try (simp at hlen; done)
  have hu : u₀ = u₁ := by simpa using hhead.symm
  subst u₀; set C₀ : List (S ⊕ K) := u₁ :: v :: w :: rest₀; set L : List (S ⊕ K) := C₀ ++ [u₁]
  have hL_chain : L.IsChain (supportGraph x).Adj :=
    hchain.append (List.isChain_singleton u₁) (fun a ha b hb ↦ by
      rw [hlast] at ha
      exact (Option.some.inj ha.symm) ▸ (by simpa [eq_comm] using hb : b = u₁) ▸ hclose)
  have hd_eq : L.dropLast = C₀ := List.dropLast_concat
  have hd_nodup : L.dropLast.Nodup := hd_eq ▸ hnodup
  have ht_eq : L.tail = (v :: w :: rest₀) ++ [u₁] := rfl
  have ht_nodup : L.tail.Nodup := by
    rw [ht_eq]; rcases List.nodup_cons.mp hnodup with ⟨hu₁_not_mem, hrest_nodup⟩
    refine List.nodup_append.mpr ⟨hrest_nodup, List.nodup_singleton u₁, fun a ha b hb hab ↦ ?_⟩
    rw [hab, List.mem_singleton.mp hb] at ha; exact hu₁_not_mem ha
  have hmem_dropLast_iff_tail : ∀ z : S ⊕ K, z ∈ L.dropLast ↔ z ∈ L.tail := fun z ↦ by
    rw [hd_eq, ht_eq, List.mem_cons, List.mem_append, List.mem_singleton, or_comm]
  refine ⟨walkEdgesSK L, walkEdgesKS L,
    isSupportMatching_walkEdgesSK hL_chain hd_nodup ht_nodup,
    isSupportMatching_walkEdgesKS hL_chain hd_nodup ht_nodup, ?_, ?_,
    fun j ↦ by rw [exists_mem_walkEdgesSK_fst hL_chain, exists_mem_walkEdgesKS_fst hL_chain,
      hmem_dropLast_iff_tail],
    fun k ↦ by rw [exists_mem_walkEdgesSK_snd hL_chain, exists_mem_walkEdgesKS_snd hL_chain,
      ← hmem_dropLast_iff_tail]⟩
  · rcases List.isChain_cons_cons.mp hL_chain with ⟨huv, htail_chain⟩
    have hdisj_tail := disjoint_walkEdgesSK_walkEdgesKS_of_nodup htail_chain ht_nodup
    rcases List.nodup_cons.mp hnodup with ⟨hu₁_not_mem, hvw_nodup⟩
    rcases List.nodup_cons.mp hvw_nodup with ⟨hv_not_mem, _⟩
    rcases List.isChain_cons_cons.mp htail_chain with ⟨hvw, hw_chain⟩
    cases u₁ with
    | inl j₀ =>
      cases v with
      | inl _ => exact False.elim huv
      | inr k₀ =>
        change Disjoint (insert (j₀, k₀) (walkEdgesSK L.tail)) (walkEdgesKS L.tail)
        refine disjoint_insert_left.mpr ⟨fun hmem ↦ ?_, hdisj_tail⟩
        cases w with
        | inl j₁ =>
          rcases mem_insert.mp hmem with h | h
          · exact hu₁_not_mem ((Prod.mk.inj h).1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          · have hin := (exists_mem_walkEdgesKS_snd hw_chain k₀).mp ⟨j₀, h⟩
            change Sum.inr k₀ ∈ ((Sum.inl j₁ :: rest₀) ++ [Sum.inl j₀]).dropLast at hin
            rw [List.dropLast_concat] at hin; exact hv_not_mem hin
        | inr _ => exact False.elim hvw
    | inr k₀ =>
      cases v with
      | inl j₀ =>
        change Disjoint (walkEdgesSK L.tail) (insert (j₀, k₀) (walkEdgesKS L.tail))
        refine disjoint_insert_right.mpr ⟨fun hmem ↦ ?_, hdisj_tail⟩
        cases w with
        | inl _ => exact False.elim hvw
        | inr k₁ =>
          rcases mem_insert.mp hmem with h | h
          · exact hu₁_not_mem ((Prod.mk.inj h).2 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          · have hin := (exists_mem_walkEdgesSK_fst hw_chain j₀).mp ⟨k₀, h⟩
            change Sum.inl j₀ ∈ ((Sum.inr k₁ :: rest₀) ++ [Sum.inr k₀]).dropLast at hin
            rw [List.dropLast_concat] at hin; exact hv_not_mem hin
      | inr _ => exact False.elim huv
  · have hex_j : ∃ j₀ : S, Sum.inl j₀ ∈ L.dropLast := by
      rcases List.isChain_cons_cons.mp hL_chain with ⟨huv, _⟩
      cases u₁ with
      | inl j₀ => exact ⟨j₀, hd_eq ▸ List.mem_cons_self⟩
      | inr _ =>
        cases v with
        | inl j₀ => exact ⟨j₀, hd_eq ▸ List.mem_cons_of_mem _ List.mem_cons_self⟩
        | inr _ => exact False.elim huv
    rcases hex_j with ⟨j₀, hj₀⟩
    rcases (exists_mem_walkEdgesSK_fst hL_chain j₀).mpr hj₀ with ⟨k, hk⟩
    exact ⟨(j₀, k), hk⟩
/-- Every $\mathcal{S}$-$\mathcal{S}$-path $P$ in $H_x$ can be decomposed into an
$\mathcal{S}$-$\mathcal{S}$-path alternating pair of matchings $(M_1, M_2)$ with endpoints
$j_1 \ne j_2 \in \mathcal{S}$ contained in $P$. -/
theorem exists_isSSPathMatchingPair_of_isSSPath [Fintype S] [Fintype K] [DecidableEq S]
    [DecidableEq K] {x : S → K → ℝ} {P : List (S ⊕ K)} (hP : IsSSPath x P) :
    ∃ (M₁ M₂ : Finset (S × K)) (j₁ j₂ : S),
      M₁ = walkEdgesSK P ∧ M₂ = walkEdgesKS P ∧ IsSSPathMatchingPair x M₁ M₂ j₁ j₂ := by
  rcases hP with ⟨⟨hlen, hnodup, hchain⟩, j₁, j₂, hhead, hlast, hdeg₁, hdeg₂⟩
  rcases P with _ | ⟨u, rest⟩
  · simp at hlen
  have hu : u = Sum.inl j₁ := by simpa using hhead
  subst u
  have hrest_ne : rest ≠ [] := fun hnil ↦ by simp [hnil] at hlen
  have hP_ne : Sum.inl j₁ :: rest ≠ [] := List.cons_ne_nil _ _
  have hlast_eq : (Sum.inl j₁ :: rest).getLast hP_ne = Sum.inl j₂ :=
    Option.some.inj ((List.getLast?_eq_some_getLast hP_ne).symm.trans hlast)
  have hd_nodup : (Sum.inl j₁ :: rest).dropLast.Nodup := hnodup.sublist (List.dropLast_sublist _)
  have hconcat : (Sum.inl j₁ :: rest).dropLast ++ [Sum.inl j₂] = Sum.inl j₁ :: rest :=
    hlast_eq ▸ List.dropLast_append_getLast hP_ne
  have hj₁_not_mem_tail : Sum.inl j₁ ∉ (Sum.inl j₁ :: rest).tail := (List.nodup_cons.mp hnodup).1
  have hj₂_not_mem_dropLast : Sum.inl j₂ ∉ (Sum.inl j₁ :: rest).dropLast := by
    have hnodup' := hnodup; rw [← hconcat, List.nodup_append] at hnodup'
    exact fun hmem ↦ hnodup'.2.2 _ hmem _ (List.mem_singleton.mpr rfl) rfl
  have hj₁_mem_dropLast : Sum.inl j₁ ∈ (Sum.inl j₁ :: rest).dropLast := by
    rw [List.dropLast_cons_of_ne_nil hrest_ne]; exact List.mem_cons_self
  have hj₁_ne_j₂ : j₁ ≠ j₂ := fun h ↦ hj₂_not_mem_dropLast (h ▸ hj₁_mem_dropLast)
  have hj₂_mem_tail : Sum.inl j₂ ∈ (Sum.inl j₁ :: rest).tail :=
    (List.mem_cons.mp (hlast_eq ▸ List.getLast_mem hP_ne)).resolve_left
      (fun h ↦ hj₁_ne_j₂ (Sum.inl.inj h).symm)
  have hmem_dropLast_iff : ∀ z : S ⊕ K, z ≠ Sum.inl j₂ →
      (z ∈ (Sum.inl j₁ :: rest).dropLast ↔ z ∈ Sum.inl j₁ :: rest) := fun z hz ↦ by
    nth_rw 2 [← hconcat]; simp [hz]
  have hmem_tail_iff : ∀ z : S ⊕ K, z ≠ Sum.inl j₁ →
      (z ∈ (Sum.inl j₁ :: rest).tail ↔ z ∈ Sum.inl j₁ :: rest) := fun z hz ↦ by
    change z ∈ rest ↔ z ∈ Sum.inl j₁ :: rest; simp [hz]
  refine ⟨walkEdgesSK (Sum.inl j₁ :: rest), walkEdgesKS (Sum.inl j₁ :: rest), j₁, j₂, rfl, rfl,
    isSupportMatching_walkEdgesSK hchain hd_nodup hnodup.tail,
    isSupportMatching_walkEdgesKS hchain hd_nodup hnodup.tail,
    disjoint_walkEdgesSK_walkEdgesKS_of_nodup hchain hnodup, hj₁_ne_j₂, hdeg₁, hdeg₂,
    (exists_mem_walkEdgesSK_fst hchain j₁).mpr hj₁_mem_dropLast,
    fun h ↦ hj₁_not_mem_tail ((exists_mem_walkEdgesKS_fst hchain j₁).mp h),
    (exists_mem_walkEdgesKS_fst hchain j₂).mpr hj₂_mem_tail,
    fun h ↦ hj₂_not_mem_dropLast ((exists_mem_walkEdgesSK_fst hchain j₂).mp h), fun j hj₁ hj₂ ↦ by
      rw [exists_mem_walkEdgesSK_fst hchain, exists_mem_walkEdgesKS_fst hchain,
        hmem_dropLast_iff _ (by simp [hj₂]), hmem_tail_iff _ (by simp [hj₁])],
    fun k ↦ by
      rw [exists_mem_walkEdgesSK_snd hchain, exists_mem_walkEdgesKS_snd hchain,
        hmem_tail_iff _ (by simp), hmem_dropLast_iff _ (by simp)]⟩
/-! ### Section 3.3: Proof of Lemma 4 (Bounded Split Property) -/
private lemma exists_other_adj_of_ne_one [Fintype S] [Fintype K] {x : S → K → ℝ}
    (hS : ∀ j : S, supportDegreeS x j ≠ 1) (hK : ∀ k : K, supportDegreeK x k ≠ 1)
    {u₁ u₂ : S ⊕ K} (hadj : (supportGraph x).Adj u₁ u₂) :
    ∃ v : S ⊕ K, v ≠ u₂ ∧ (supportGraph x).Adj u₁ v := by
  classical
  cases u₁ <;> cases u₂ <;> try exact False.elim hadj
  · rename_i j k; by_contra! hall
    exact hS j (supportDegreeS_eq_one_iff.mpr ⟨k, mem_supportEdges.mpr hadj, fun k' hk' ↦
      by_contradiction (fun hne ↦ hall (Sum.inr k') (by simp [hne]) (mem_supportEdges.mp hk'))⟩)
  · rename_i k j; by_contra! hall
    exact hK k (supportDegreeK_eq_one_iff.mpr ⟨j, mem_supportEdges.mpr hadj, fun j' hj' ↦
      by_contradiction (fun hne ↦ hall (Sum.inl j') (by simp [hne]) (mem_supportEdges.mp hj'))⟩)
private lemma exists_cycle_of_no_deg_one_aux [Fintype S] [Fintype K] {x : S → K → ℝ}
    (hS : ∀ j : S, supportDegreeS x j ≠ 1) (hK : ∀ k : K, supportDegreeK x k ≠ 1) :
    ∀ m : ℕ, ∀ P : List (S ⊕ K), IsSupportPath x P →
      Fintype.card (S ⊕ K) - P.length = m → ∃ C : List (S ⊕ K), IsSupportCycle x C
  | m, P, ⟨hlen, hnodup, hchain⟩, hm => by
    rcases P with _ | ⟨u₁, _ | ⟨u₂, rest⟩⟩ <;> try (simp at hlen; done)
    rcases List.isChain_cons_cons.mp hchain with ⟨hu₁u₂, _⟩
    rcases exists_other_adj_of_ne_one hS hK hu₁u₂ with ⟨v, hv_ne_u₂, hu₁v⟩
    by_cases hv_mem : v ∈ u₁ :: u₂ :: rest
    · have hv_ne_u₁ : v ≠ u₁ := fun h ↦ by subst v; exact (supportGraph x).loopless.irrefl u₁ hu₁v
      have hv_in_rest : v ∈ rest := (List.mem_cons.mp hv_mem).elim
        (fun h₁ ↦ False.elim (hv_ne_u₁ h₁)) (fun h₁ ↦ (List.mem_cons.mp h₁).resolve_left hv_ne_u₂)
      rcases List.mem_iff_append.mp hv_in_rest with ⟨pre, suf, rfl⟩
      set C : List (S ⊕ K) := u₁ :: u₂ :: (pre ++ [v])
      have hP_eq : u₁ :: u₂ :: (pre ++ v :: suf) = C ++ suf := by simp [C, List.append_assoc]
      refine ⟨C, by simp [C], (List.nodup_append.mp (hP_eq ▸ hnodup)).1,
        (hP_eq ▸ hchain).left_of_append, u₁, v, rfl, ?_, hu₁v.symm⟩
      have hC_eq : C = (u₁ :: u₂ :: pre) ++ [v] := by simp [C]
      rw [hC_eq, List.getLast?_concat]
    · set P' : List (S ⊕ K) := v :: u₁ :: u₂ :: rest
      have hP'_nodup : P'.Nodup := List.nodup_cons.mpr ⟨hv_mem, hnodup⟩
      have hP'_path : IsSupportPath x P' :=
        ⟨by simp [P'], hP'_nodup, List.isChain_cons_cons.mpr ⟨hu₁v.symm, hchain⟩⟩
      have hP'_le : P'.length ≤ Fintype.card (S ⊕ K) := hP'_nodup.length_le_card
      have hP'_len : P'.length = (u₁ :: u₂ :: rest).length + 1 := rfl
      have hlt : Fintype.card (S ⊕ K) - P'.length < m := by omega
      exact exists_cycle_of_no_deg_one_aux hS hK (Fintype.card (S ⊕ K) - P'.length) P' hP'_path rfl
termination_by m => m
decreasing_by exact hlt
/-- Every non-empty acyclic bipartite support graph $H_x$ contains at least one vertex of degree
one (either in $\mathcal{S}$ or in $\mathcal{K}$). -/
lemma exists_degree_one_of_acyclic_nonempty [Fintype S] [Fintype K] {x : S → K → ℝ}
    (hac : IsSupportAcyclic x) (hne : (supportEdges x).Nonempty) :
    (∃ j : S, supportDegreeS x j = 1) ∨ (∃ k : K, supportDegreeK x k = 1) := by
  by_contra! h; rcases hne with ⟨⟨j₀, k₀⟩, hjk₀⟩
  have hpath : IsSupportPath x [Sum.inl j₀, Sum.inr k₀] :=
    ⟨by simp, by simp, List.isChain_cons_cons.mpr
      ⟨mem_supportEdges.mp hjk₀, List.isChain_singleton _⟩⟩
  rcases exists_cycle_of_no_deg_one_aux h.1 h.2
    (Fintype.card (S ⊕ K) - [Sum.inl j₀, Sum.inr k₀].length)
    [Sum.inl j₀, Sum.inr k₀] hpath rfl with ⟨C, hC⟩
  exact hac C hC
private lemma not_mem_of_not_adj_chain {x : S → K → ℝ} {w : S ⊕ K}
    (hnot : ∀ u, ¬(supportGraph x).Adj w u) {P : List (S ⊕ K)} (hlen : 2 ≤ P.length)
    (hchain : P.IsChain (supportGraph x).Adj) : w ∉ P := by
  intro hmem; rcases P with _ | ⟨u, _ | ⟨v, rest⟩⟩ <;> try (simp at hlen; done)
  rcases List.isChain_cons_cons.mp hchain with ⟨huv, _⟩
  rcases List.mem_cons.mp hmem with rfl | htail
  · exact hnot v huv
  · rcases List.mem_iff_append.mp htail with ⟨pre, suf, hEq⟩
    have hP_eq : u :: v :: rest = (u :: pre) ++ (w :: suf) := by simp [hEq]
    rw [hP_eq] at hchain
    exact hnot _ ((List.isChain_append.mp hchain).2.2 _
      (List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)) _ rfl).symm
private lemma hasBoundedSplitProperty_of_acyclic_no_ssPath_aux [Fintype S] [Fintype K] :
    ∀ n : ℕ, ∀ x : S → K → ℝ, (supportEdges x).card = n →
      IsSupportAcyclic x → (∀ P, ¬IsSSPath x P) → HasBoundedSplitProperty x
  | n, x, hcard, hac, hnoSS => by
    classical
    by_cases hne : (supportEdges x).Nonempty
    · by_cases hexS : ∃ j₀ : S, supportDegreeS x j₀ = 1
      · rcases hexS with ⟨j₀, hj₀⟩
        rcases supportDegreeS_eq_one_iff.mp hj₀ with ⟨k₀, hjk₀, huniq_k₀⟩
        set x' : S → K → ℝ := fun j k ↦ if k = k₀ then 0 else x j k
        have hsupp_eq : supportEdges x' = (supportEdges x).filter (fun e ↦ e.2 ≠ k₀) := by
          ext ⟨j, k⟩; simp only [mem_supportEdges, mem_filter, x']
          by_cases hk : k = k₀ <;> simp [hk]
        have hsub : supportEdges x' ⊆ supportEdges x := hsupp_eq ▸ filter_subset _ _
        have hnot_mem : (j₀, k₀) ∉ supportEdges x' := by simp [hsupp_eq]
        have hcard_lt : (supportEdges x').card < n := hcard ▸ card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hnot_mem (h ▸ hjk₀)⟩)
        have hadj_x' : ∀ u v, (supportGraph x').Adj u v → (supportGraph x).Adj u v := by
          intro u v huv; cases u <;> cases v <;> try exact False.elim huv
          · exact mem_supportEdges.mp (hsub ((mem_supportEdges (e := (_, _))).mpr huv))
          · exact mem_supportEdges.mp (hsub ((mem_supportEdges (e := (_, _))).mpr huv))
        have hnot_adj_k₀ : ∀ u, ¬(supportGraph x').Adj (Sum.inr k₀) u := by
          intro u hu; cases u with
          | inl j => have hmem := (mem_supportEdges (e := (j, k₀))).mpr hu; simp [hsupp_eq] at hmem
          | inr _ => exact hu
        have hnot_adj_j₀ : ∀ u, ¬(supportGraph x').Adj (Sum.inl j₀) u := by
          intro u hu; cases u with
          | inl _ => exact hu
          | inr k =>
            have hmem := (mem_supportEdges (e := (j₀, k))).mpr hu
            simp [hsupp_eq, huniq_k₀ k (hsub hmem)] at hmem
        have hdeg_eq_of_not_mem : ∀ j : S, (j, k₀) ∉ supportEdges x →
            supportDegreeS x' j = supportDegreeS x j := fun j hnot ↦ by
          unfold supportDegreeS; congr 1; ext k
          simp only [mem_filter, mem_univ, true_and, hsupp_eq]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hk ↦ hnot (hk ▸ h)⟩⟩
        have hnoSS' : ∀ P, ¬IsSSPath x' P := fun P ⟨⟨hlen, hnodup, hchain'⟩,
            w₁, w₂, hhead, hlast, hdeg₁', hdeg₂'⟩ ↦ by
          have hchain : P.IsChain (supportGraph x).Adj := hchain'.imp hadj_x'
          have hk₀_not_in_P := not_mem_of_not_adj_chain hnot_adj_k₀ hlen hchain'
          have hj₀_not_in_P := not_mem_of_not_adj_chain hnot_adj_j₀ hlen hchain'
          have hP_ne : P ≠ [] := fun hnil ↦ by simp [hnil] at hlen
          rcases P with _ | ⟨u, rest⟩
          · exact False.elim (hP_ne rfl)
          have hu : u = Sum.inl w₁ := by simpa using hhead
          subst u
          by_cases hw₁ : (w₁, k₀) ∈ supportEdges x <;> by_cases hw₂ : (w₂, k₀) ∈ supportEdges x
          · exact hac (Sum.inr k₀ :: Sum.inl w₁ :: rest)
              ⟨by simp at hlen ⊢; omega, List.nodup_cons.mpr ⟨hk₀_not_in_P, hnodup⟩,
                List.isChain_cons_cons.mpr ⟨mem_supportEdges.mp hw₁, hchain⟩,
                Sum.inr k₀, Sum.inl w₂, rfl,
                (List.getLast?_cons_of_ne_nil hP_ne).trans hlast, mem_supportEdges.mp hw₂⟩
          · exact hnoSS (Sum.inl j₀ :: Sum.inr k₀ :: Sum.inl w₁ :: rest)
              ⟨⟨by simp, List.nodup_cons.mpr ⟨by simp [hj₀_not_in_P],
                List.nodup_cons.mpr ⟨hk₀_not_in_P, hnodup⟩⟩,
                List.isChain_cons_cons.mpr ⟨mem_supportEdges.mp hjk₀,
                  List.isChain_cons_cons.mpr ⟨mem_supportEdges.mp hw₁, hchain⟩⟩⟩, j₀, w₂, rfl, by
                  change (Sum.inl j₀ :: (Sum.inr k₀ :: Sum.inl w₁ :: rest)).getLast? = _
                  rw [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _),
                    List.getLast?_cons_of_ne_nil hP_ne, hlast],
                hj₀, hdeg_eq_of_not_mem w₂ hw₂ ▸ hdeg₂'⟩
          · set P₂ : List (S ⊕ K) := (Sum.inl w₁ :: rest) ++ [Sum.inr k₀, Sum.inl j₀]
            refine hnoSS P₂ ⟨⟨by simp [P₂], List.nodup_append.mpr ⟨hnodup, by simp,
              fun a ha b hb hab ↦ (List.mem_cons.mp hb).elim (fun h ↦ hk₀_not_in_P (h ▸ hab ▸ ha))
                (fun h ↦ hj₀_not_in_P (List.mem_singleton.mp h ▸ hab ▸ ha))⟩,
              hchain.append (List.isChain_cons_cons.mpr
                ⟨mem_supportEdges.mp hjk₀, List.isChain_singleton _⟩) (fun a ha b hb ↦
                Option.some.inj (ha.symm.trans hlast) ▸
                  (by simpa [eq_comm] using hb : b = Sum.inr k₀) ▸ mem_supportEdges.mp hw₂)⟩,
              w₁, j₀, rfl, ?_, hdeg_eq_of_not_mem w₁ hw₁ ▸ hdeg₁', hj₀⟩
            have hP₂_eq : P₂ = ((Sum.inl w₁ :: rest) ++ [Sum.inr k₀]) ++ [Sum.inl j₀] := by
              simp [P₂, List.append_assoc]
            rw [hP₂_eq, List.getLast?_concat]
          · exact hnoSS (Sum.inl w₁ :: rest) ⟨⟨hlen, hnodup, hchain⟩, w₁, w₂, hhead, hlast,
              hdeg_eq_of_not_mem w₁ hw₁ ▸ hdeg₁', hdeg_eq_of_not_mem w₂ hw₂ ▸ hdeg₂'⟩
        rcases hasBoundedSplitProperty_of_acyclic_no_ssPath_aux (supportEdges x').card x' rfl
          (isSupportAcyclic_mono hsub hac) hnoSS' with ⟨M', hM'_match, hM'_sat⟩
        have hM'_in_x : IsSupportMatching x M' :=
          ⟨hM'_match.1.trans hsub, hM'_match.2.1, hM'_match.2.2⟩
        refine ⟨insert (j₀, k₀) M', isSupportMatching_insert hM'_in_x hjk₀
          (fun k hmem ↦ hnot_adj_j₀ (Sum.inr k) (mem_supportEdges.mp (hM'_match.1 hmem)))
          (fun j hmem ↦ hnot_adj_k₀ (Sum.inl j) (mem_supportEdges.mp (hM'_match.1 hmem))),
          fun j ⟨k, hjk⟩ ↦ ?_⟩
        by_cases hj : j = j₀
        · exact ⟨k₀, hj ▸ mem_insert_self _ _⟩
        · by_cases hk : k = k₀
          · subst hk
            have hex' : ∃ k' : K, (j, k') ∈ supportEdges x' := by
              by_contra! hnone
              exact hnoSS [Sum.inl j₀, Sum.inr k, Sum.inl j]
                ⟨⟨by simp, by simp [Ne.symm hj], List.isChain_cons_cons.mpr
                  ⟨mem_supportEdges.mp hjk₀, List.isChain_cons_cons.mpr
                    ⟨mem_supportEdges.mp hjk, List.isChain_singleton _⟩⟩⟩, j₀, j, rfl, rfl, hj₀,
                  supportDegreeS_eq_one_iff.mpr ⟨k, hjk, fun k' hk' ↦ by_contradiction (fun hne_k' ↦
                    hnone k' (hsupp_eq ▸ mem_filter.mpr ⟨hk', hne_k'⟩))⟩⟩
            rcases hM'_sat j hex' with ⟨k', hk'⟩; exact ⟨k', mem_insert_of_mem hk'⟩
          · rcases hM'_sat j ⟨k, hsupp_eq ▸ mem_filter.mpr ⟨hjk, hk⟩⟩ with ⟨k', hk'⟩
            exact ⟨k', mem_insert_of_mem hk'⟩
      · rcases exists_degree_one_of_acyclic_nonempty hac hne with hS | ⟨k₀, hk₀⟩
        · exact False.elim (hexS hS)
        rcases supportDegreeK_eq_one_iff.mp hk₀ with ⟨j₀, hjk₀, _⟩
        set x' : S → K → ℝ := fun j k ↦ if (j, k) = (j₀, k₀) then 0 else x j k
        have hsupp_eq : supportEdges x' = (supportEdges x).erase (j₀, k₀) := by
          ext ⟨j, k⟩; simp only [mem_supportEdges, mem_erase, Prod.mk.injEq, x']
          by_cases h : j = j₀ ∧ k = k₀ <;> simp [h]
        have hsub : supportEdges x' ⊆ supportEdges x := hsupp_eq ▸ erase_subset _ _
        have hcard_lt : (supportEdges x').card < n := by
          rw [← hcard, hsupp_eq]; exact card_erase_lt_of_mem hjk₀
        have hdeg_eq_of_ne : ∀ j : S, j ≠ j₀ → supportDegreeS x' j = supportDegreeS x j :=
          fun j hj ↦ by unfold supportDegreeS; congr 1; ext k; simp [hsupp_eq, hj]
        have hnoSS' : ∀ P, ¬IsSSPath x' P := fun P hP ↦ by
          rcases exists_isSSPathMatchingPair_of_isSSPath hP with ⟨_, _, w₁, w₂, _, _, hpair⟩
          exact hpair.ne_endpoints ((by_contradiction fun hne₁ ↦
            hexS ⟨w₁, hdeg_eq_of_ne w₁ hne₁ ▸ hpair.deg_j₁⟩ : w₁ = j₀).trans
            (by_contradiction fun hne₂ ↦
              hexS ⟨w₂, hdeg_eq_of_ne w₂ hne₂ ▸ hpair.deg_j₂⟩ : w₂ = j₀).symm)
        rcases hasBoundedSplitProperty_of_acyclic_no_ssPath_aux (supportEdges x').card x' rfl
          (isSupportAcyclic_mono hsub hac) hnoSS' with ⟨M', hM'_match, hM'_sat⟩
        refine ⟨M', ⟨hM'_match.1.trans hsub, hM'_match.2.1, hM'_match.2.2⟩, fun j ⟨k, hjk⟩ ↦ ?_⟩
        by_cases h : j = j₀ ∧ k = k₀
        · rcases h with ⟨rfl, rfl⟩
          have hex_other : ∃ k' : K, (j, k') ∈ supportEdges x' := by
            by_contra! hnone
            exact hexS ⟨j, supportDegreeS_eq_one_iff.mpr ⟨k, hjk, fun k' hk' ↦
              by_contradiction (fun hne_k' ↦
                hnone k' (hsupp_eq ▸ mem_erase.mpr ⟨by simp [hne_k'], hk'⟩))⟩⟩
          exact hM'_sat j hex_other
        · exact hM'_sat j ⟨k, hsupp_eq ▸ mem_erase.mpr ⟨by simpa [Prod.mk.injEq] using h, hjk⟩⟩
    · rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨∅, isSupportMatching_empty x, fun j ⟨k, hk⟩ ↦ False.elim (notMem_empty _ (hne ▸ hk))⟩
termination_by n => n
/-- Any fractional solution $x$ whose bipartite support graph $H_x$ is acyclic and contains no
$\mathcal{S}$-$\mathcal{S}$-paths satisfies the bounded split property. -/
theorem hasBoundedSplitProperty_of_acyclic_no_ssPath [Fintype S] [Fintype K]
    {x : S → K → ℝ} (hac : IsSupportAcyclic x) (hnoSS : ∀ P, ¬IsSSPath x P) :
    HasBoundedSplitProperty x :=
  hasBoundedSplitProperty_of_acyclic_no_ssPath_aux (supportEdges x).card x rfl hac hnoSS
end SupportPathsAndCycles
/-! ### Section 3.4: Perturbation $x(\varepsilon)$ Along Alternating Matchings -/
section Perturbation
variable {I S K : Type*}
/-- The perturbation $x(\varepsilon)$ of a fractional solution $x$ along two edge sets
$M_1, M_2 \subseteq \mathcal{S} \times \mathcal{K}$, defined by
$x_{jk}(\varepsilon) = x_{jk} + \varepsilon / c_j$ if $(j, k) \in M_1$,
$x_{jk} - \varepsilon / c_j$ if $(j, k) \in M_2$, and $x_{jk}$ otherwise. -/
noncomputable def perturbLP [DecidableEq S] [DecidableEq K] (inst : MCPKInstance I S K)
    (x : S → K → ℝ) (M₁ M₂ : Finset (S × K)) (ε : ℝ) (j : S) (k : K) : ℝ :=
  if (j, k) ∈ M₁ then x j k + ε / inst.cost j
  else if (j, k) ∈ M₂ then x j k - ε / inst.cost j else x j k
@[simp]
lemma perturbLP_zero [DecidableEq S] [DecidableEq K] (inst : MCPKInstance I S K)
    (x : S → K → ℝ) (M₁ M₂ : Finset (S × K)) : perturbLP inst x M₁ M₂ 0 = x := by
  ext j k; unfold perturbLP; split_ifs <;> simp
lemma perturbLP_neg [DecidableEq S] [DecidableEq K] (inst : MCPKInstance I S K)
    (x : S → K → ℝ) {M₁ M₂ : Finset (S × K)} (hdisj : Disjoint M₁ M₂) (ε : ℝ) :
    perturbLP inst x M₁ M₂ (-ε) = perturbLP inst x M₂ M₁ ε := by
  ext j k; unfold perturbLP
  by_cases h1 : (j, k) ∈ M₁
  · simp [h1, disjoint_left.mp hdisj h1, neg_div, sub_eq_add_neg]
  · simp [h1, neg_div, sub_eq_add_neg]
/-- The candidate step-size set
$\{c_j x_{jk} \mid (j, k) \in M_1\} \cup \{c_j (1 - x_{jk}) \mid (j, k) \in M_2\}$. -/
noncomputable def epsCandidates (inst : MCPKInstance I S K)
    (x : S → K → ℝ) (M₁ M₂ : Finset (S × K)) : Finset ℝ :=
  let _ : DecidableEq ℝ := Classical.typeDecidableEq ℝ
  M₁.image (fun e ↦ inst.cost e.1 * x e.1 e.2) ∪ M₂.image (fun e ↦ inst.cost e.1 * (1 - x e.1 e.2))
/-- The critical step size $\varepsilon_1 = \min\left\{\min_{(j, k) \in M_1} c_j x_{jk},
\min_{(j, k) \in M_2} c_j (1 - x_{jk})\right\}$. -/
noncomputable def eps1 (inst : MCPKInstance I S K)
    (x : S → K → ℝ) (M₁ M₂ : Finset (S × K)) : ℝ :=
  let _ := Classical.propDecidable (epsCandidates inst x M₁ M₂).Nonempty
  if h : (epsCandidates inst x M₁ M₂).Nonempty then (epsCandidates inst x M₁ M₂).min' h else 0
/-- The critical step size $\varepsilon_2 = \min\left\{\min_{(j, k) \in M_1} c_j (1 - x_{jk}),
\min_{(j, k) \in M_2} c_j x_{jk}\right\}$. -/
noncomputable def eps2 (inst : MCPKInstance I S K)
    (x : S → K → ℝ) (M₁ M₂ : Finset (S × K)) : ℝ := eps1 inst x M₂ M₁
private lemma epsCandidates_nonempty [DecidableEq S] [DecidableEq K] (inst : MCPKInstance I S K)
    (x : S → K → ℝ) {M₁ M₂ : Finset (S × K)} (hne : (M₁ ∪ M₂).Nonempty) :
    (epsCandidates inst x M₁ M₂).Nonempty := by
  classical rcases hne with ⟨e, he⟩
  exact (mem_union.mp he).elim (fun h ↦ ⟨_, mem_union_left _ (mem_image_of_mem _ h)⟩)
    (fun h ↦ ⟨_, mem_union_right _ (mem_image_of_mem _ h)⟩)
lemma eps1_le_of_mem_left (inst : MCPKInstance I S K)
    (x : S → K → ℝ) {M₁ M₂ : Finset (S × K)} {j : S} {k : K} (hjk : (j, k) ∈ M₁) :
    eps1 inst x M₁ M₂ ≤ inst.cost j * x j k := by
  classical
  have hne := epsCandidates_nonempty inst x (M₁ := M₁) (M₂ := M₂) ⟨(j, k), mem_union_left _ hjk⟩
  unfold eps1; split_ifs; exact min'_le _ _ (mem_union_left _
    (mem_image_of_mem (fun e : S × K ↦ inst.cost e.1 * x e.1 e.2) hjk))
lemma eps1_le_of_mem_right (inst : MCPKInstance I S K)
    (x : S → K → ℝ) {M₁ M₂ : Finset (S × K)} {j : S} {k : K} (hjk : (j, k) ∈ M₂) :
    eps1 inst x M₁ M₂ ≤ inst.cost j * (1 - x j k) := by
  classical
  have hne := epsCandidates_nonempty inst x (M₁ := M₁) (M₂ := M₂) ⟨(j, k), mem_union_right _ hjk⟩
  unfold eps1; split_ifs; exact min'_le _ _ (mem_union_right _
    (mem_image_of_mem (fun e : S × K ↦ inst.cost e.1 * (1 - x e.1 e.2)) hjk))
lemma eps1_pos [Fintype S] [Fintype K] [DecidableEq S] [DecidableEq K]
    (inst : MCPKInstance I S K) {x : S → K → ℝ} {M₁ M₂ : Finset (S × K)}
    (hM₁ : M₁ ⊆ supportEdges x) (hM₂ : M₂ ⊆ supportEdges x) (hne : (M₁ ∪ M₂).Nonempty) :
    0 < eps1 inst x M₁ M₂ := by
  classical have hne' := epsCandidates_nonempty inst x hne; unfold eps1; split_ifs
  rcases mem_union.mp (min'_mem (epsCandidates inst x M₁ M₂) hne') with h1 | h2
  · rcases mem_image.mp h1 with ⟨⟨j, k⟩, hjk, hval⟩
    rw [← hval]; exact mul_pos (inst.cost_pos j) (mem_supportEdges.mp (hM₁ hjk)).1
  · rcases mem_image.mp h2 with ⟨⟨j, k⟩, hjk, hval⟩
    rw [← hval]; exact mul_pos (inst.cost_pos j) (sub_pos.mpr (mem_supportEdges.mp (hM₂ hjk)).2)
lemma eps1_nonneg [Fintype S] [Fintype K]
    (inst : MCPKInstance I S K) {x : S → K → ℝ} {M₁ M₂ : Finset (S × K)}
    (hM₁ : M₁ ⊆ supportEdges x) (hM₂ : M₂ ⊆ supportEdges x) : 0 ≤ eps1 inst x M₁ M₂ := by
  classical
  by_cases hne : (M₁ ∪ M₂).Nonempty
  · exact (eps1_pos inst hM₁ hM₂ hne).le
  · unfold eps1; split_ifs with hne'
    · rcases hne' with ⟨v, hv⟩; rcases mem_union.mp hv with h1 | h2
      · rcases mem_image.mp h1 with ⟨e, he, _⟩; exact False.elim (hne ⟨e, mem_union_left _ he⟩)
      · rcases mem_image.mp h2 with ⟨e, he, _⟩; exact False.elim (hne ⟨e, mem_union_right _ he⟩)
    · exact le_rfl
lemma perturbLP_bounds_of_mem_Icc [Fintype S] [Fintype K] [DecidableEq S] [DecidableEq K]
    (inst : MCPKInstance I S K) {x : S → K → ℝ} (hx : inst.IsFeasibleLP x)
    {M₁ M₂ : Finset (S × K)} {ε : ℝ} (hε₁ : -eps1 inst x M₁ M₂ ≤ ε)
    (hε₂ : ε ≤ eps2 inst x M₁ M₂) (j : S) (k : K) :
    0 ≤ perturbLP inst x M₁ M₂ ε j k ∧ perturbLP inst x M₁ M₂ ε j k ≤ 1 := by
  have hc_pos := inst.cost_pos j
  unfold perturbLP; split_ifs with h1 h2
  · have hle1 := eps1_le_of_mem_left inst x (M₂ := M₂) h1
    have hle2 : eps2 inst x M₁ M₂ ≤ inst.cost j * (1 - x j k) :=
      eps1_le_of_mem_right inst x (M₁ := M₂) h1
    exact ⟨by rw [← neg_le_iff_add_nonneg', le_div_iff₀ hc_pos]; linarith,
      by rw [← le_sub_iff_add_le', div_le_iff₀ hc_pos]; linarith⟩
  · have hle1 := eps1_le_of_mem_right inst x (M₁ := M₁) h2
    have hle2 : eps2 inst x M₁ M₂ ≤ inst.cost j * x j k := eps1_le_of_mem_left inst x (M₂ := M₁) h2
    exact ⟨by rw [sub_nonneg, div_le_iff₀ hc_pos]; linarith,
      by rw [sub_le_iff_le_add', ← sub_le_iff_le_add, le_div_iff₀ hc_pos]; linarith⟩
  · exact ⟨hx.nonneg j k, hx.le_one j k⟩
lemma supportEdges_perturbLP_subset [Fintype S] [Fintype K] [DecidableEq S] [DecidableEq K]
    (inst : MCPKInstance I S K) {x : S → K → ℝ} {M₁ M₂ : Finset (S × K)}
    (hM₁ : M₁ ⊆ supportEdges x) (hM₂ : M₂ ⊆ supportEdges x) (ε : ℝ) :
    supportEdges (perturbLP inst x M₁ M₂ ε) ⊆ supportEdges x := by
  intro ⟨j, k⟩ hmem
  by_cases h1 : (j, k) ∈ M₁; · exact hM₁ h1
  by_cases h2 : (j, k) ∈ M₂; · exact hM₂ h2
  rw [mem_supportEdges] at hmem ⊢; simpa [perturbLP, h1, h2] using hmem
lemma supportEdges_perturbLP_neg_eps1_ssubset [Fintype S] [Fintype K] [DecidableEq S]
    [DecidableEq K] (inst : MCPKInstance I S K) {x : S → K → ℝ} {M₁ M₂ : Finset (S × K)}
    (hM₁ : M₁ ⊆ supportEdges x) (hM₂ : M₂ ⊆ supportEdges x) (hdisj : Disjoint M₁ M₂)
    (hne : (M₁ ∪ M₂).Nonempty) :
    supportEdges (perturbLP inst x M₁ M₂ (-eps1 inst x M₁ M₂)) ⊂ supportEdges x := by
  classical
  refine Finset.ssubset_iff_subset_ne.mpr
    ⟨supportEdges_perturbLP_subset inst hM₁ hM₂ _, fun heq ↦ ?_⟩
  have hne' := epsCandidates_nonempty inst x hne
  have hmem : eps1 inst x M₁ M₂ ∈ epsCandidates inst x M₁ M₂ := by
    unfold eps1; split_ifs; exact min'_mem _ hne'
  rcases mem_union.mp hmem with h1 | h2
  · rcases mem_image.mp h1 with ⟨⟨j, k⟩, hjk, hval⟩
    have hc_ne : inst.cost j ≠ 0 := ne_of_gt (inst.cost_pos j)
    have hzero : perturbLP inst x M₁ M₂ (-eps1 inst x M₁ M₂) j k = 0 := by
      simp only [perturbLP, hjk, ↓reduceIte, ← hval]; field_simp [hc_ne]; ring
    exact absurd (heq ▸ hM₁ hjk) (by simp [mem_supportEdges, hzero])
  · rcases mem_image.mp h2 with ⟨⟨j, k⟩, hjk, hval⟩
    have hc_ne : inst.cost j ≠ 0 := ne_of_gt (inst.cost_pos j)
    have hnot₁ : (j, k) ∉ M₁ := disjoint_right.mp hdisj hjk
    have hone : perturbLP inst x M₁ M₂ (-eps1 inst x M₁ M₂) j k = 1 := by
      simp only [perturbLP, hnot₁, hjk, ↓reduceIte, ← hval]; field_simp [hc_ne]; ring
    exact absurd (heq ▸ hM₂ hjk) (by simp [mem_supportEdges, hone])
lemma supportEdges_perturbLP_eps2_ssubset [Fintype S] [Fintype K] [DecidableEq S]
    [DecidableEq K] (inst : MCPKInstance I S K) {x : S → K → ℝ} {M₁ M₂ : Finset (S × K)}
    (hM₁ : M₁ ⊆ supportEdges x) (hM₂ : M₂ ⊆ supportEdges x) (hdisj : Disjoint M₁ M₂)
    (hne : (M₁ ∪ M₂).Nonempty) :
    supportEdges (perturbLP inst x M₁ M₂ (eps2 inst x M₁ M₂)) ⊂ supportEdges x := by
  have heq : perturbLP inst x M₁ M₂ (eps2 inst x M₁ M₂) =
      perturbLP inst x M₂ M₁ (-eps1 inst x M₂ M₁) := by rw [perturbLP_neg inst x hdisj.symm, eps2]
  rw [heq]
  exact supportEdges_perturbLP_neg_eps1_ssubset inst hM₂ hM₁ hdisj.symm (union_comm M₁ M₂ ▸ hne)
private lemma sum_ite_mem_matching_fst [Fintype S] [Fintype K] [DecidableEq S] [DecidableEq K]
    {x : S → K → ℝ} {M : Finset (S × K)} (hM : IsSupportMatching x M) (j : S) (c : ℝ) :
    ∑ k : K, (if (j, k) ∈ M then c else 0) = if ∃ k : K, (j, k) ∈ M then c else 0 := by
  split_ifs with hex
  · rcases hex with ⟨k₀, hk₀⟩
    refine (sum_eq_single k₀ (fun k _ hk_ne ↦ ?_) (fun h ↦ False.elim (h (mem_univ k₀)))).trans
      (by simp [hk₀])
    exact ite_eq_right_iff.mpr fun hjk ↦ (hk_ne (Prod.mk.inj (hM.2.1 _ hjk _ hk₀ rfl)).2).elim
  · push Not at hex; exact sum_eq_zero (fun k _ ↦ by simp [hex k])
private lemma sum_ite_mem_matching_snd [Fintype S] [Fintype K] [DecidableEq S] [DecidableEq K]
    {x : S → K → ℝ} {M : Finset (S × K)} (hM : IsSupportMatching x M) (k : K) (c : ℝ) :
    ∑ j : S, (if (j, k) ∈ M then c else 0) = if ∃ j : S, (j, k) ∈ M then c else 0 := by
  split_ifs with hex
  · rcases hex with ⟨j₀, hj₀⟩
    refine (sum_eq_single j₀ (fun j _ hj_ne ↦ ?_) (fun h ↦ False.elim (h (mem_univ j₀)))).trans
      (by simp [hj₀])
    exact ite_eq_right_iff.mpr fun hjk ↦ (hj_ne (Prod.mk.inj (hM.2.2 _ hjk _ hj₀ rfl)).1).elim
  · push Not at hex; exact sum_eq_zero (fun j _ ↦ by simp [hex j])
private lemma perturbLP_decomp [DecidableEq S] [DecidableEq K] (inst : MCPKInstance I S K)
    (x : S → K → ℝ) {M₁ M₂ : Finset (S × K)} (hdisj : Disjoint M₁ M₂) (ε : ℝ) (j : S) (k : K) :
    perturbLP inst x M₁ M₂ ε j k = x j k + (if (j, k) ∈ M₁ then ε / inst.cost j else 0) -
      (if (j, k) ∈ M₂ then ε / inst.cost j else 0) := by
  unfold perturbLP
  by_cases h1 : (j, k) ∈ M₁
  · simp [h1, disjoint_left.mp hdisj h1]
  · by_cases h2 : (j, k) ∈ M₂ <;> simp [h1, h2, sub_eq_add_neg]
lemma sum_cost_mul_perturbLP_eq [Fintype S] [Fintype K] [DecidableEq S] [DecidableEq K]
    (inst : MCPKInstance I S K) {x : S → K → ℝ} {M₁ M₂ : Finset (S × K)}
    (hM₁ : IsSupportMatching x M₁) (hM₂ : IsSupportMatching x M₂) (hdisj : Disjoint M₁ M₂)
    (hK : ∀ k : K, (∃ j : S, (j, k) ∈ M₁) ↔ (∃ j : S, (j, k) ∈ M₂)) (ε : ℝ) (k : K) :
    ∑ j, inst.cost j * perturbLP inst x M₁ M₂ ε j k = ∑ j, inst.cost j * x j k := by
  have hterm : ∀ j : S, inst.cost j * perturbLP inst x M₁ M₂ ε j k =
      inst.cost j * x j k + (if (j, k) ∈ M₁ then ε else 0) -
        (if (j, k) ∈ M₂ then ε else 0) := fun j ↦ by
    have hc_ne : inst.cost j ≠ 0 := ne_of_gt (inst.cost_pos j)
    rw [perturbLP_decomp inst x hdisj]; split_ifs <;> field_simp [hc_ne] <;> ring
  simp_rw [hterm, sum_sub_distrib, sum_add_distrib, sum_ite_mem_matching_snd hM₁,
    sum_ite_mem_matching_snd hM₂, hK k]
  ring
lemma sum_perturbLP_eq_of_iff [Fintype S] [Fintype K] [DecidableEq S] [DecidableEq K]
    (inst : MCPKInstance I S K) {x : S → K → ℝ} {M₁ M₂ : Finset (S × K)}
    (hM₁ : IsSupportMatching x M₁) (hM₂ : IsSupportMatching x M₂) (hdisj : Disjoint M₁ M₂)
    {j : S} (hj : (∃ k : K, (j, k) ∈ M₁) ↔ (∃ k : K, (j, k) ∈ M₂)) (ε : ℝ) :
    ∑ k, perturbLP inst x M₁ M₂ ε j k = ∑ k, x j k := by
  simp_rw [perturbLP_decomp inst x hdisj, sum_sub_distrib, sum_add_distrib,
    sum_ite_mem_matching_fst hM₁, sum_ite_mem_matching_fst hM₂, hj]
  ring
private lemma sum_perturbLP_le_one_of_deg_one [Fintype S] [Fintype K] [DecidableEq S]
    [DecidableEq K] (inst : MCPKInstance I S K) {x : S → K → ℝ} (hx : inst.IsFeasibleLP x)
    {M₁ M₂ : Finset (S × K)} (hM₁ : IsSupportMatching x M₁) (hM₂ : IsSupportMatching x M₂)
    {ε : ℝ} (hε₁ : -eps1 inst x M₁ M₂ ≤ ε) (hε₂ : ε ≤ eps2 inst x M₁ M₂)
    {j : S} (hdeg : supportDegreeS x j = 1) {k₀ : K} (hjk₀ : (j, k₀) ∈ supportEdges x) :
    ∑ k, perturbLP inst x M₁ M₂ ε j k ≤ 1 := by
  classical
  rcases supportDegreeS_eq_one_iff.mp hdeg with ⟨k₁, _, huniq⟩
  rw [sum_eq_single k₀ (fun k _ hne ↦ ?_) (fun h ↦ False.elim (h (mem_univ k₀)))]
  · exact (perturbLP_bounds_of_mem_Icc inst hx hε₁ hε₂ j k₀).2
  · have hnot : (j, k) ∉ supportEdges x := fun h ↦ hne ((huniq k h).trans (huniq k₀ hjk₀).symm)
    have hx0 : x j k = 0 := by
      rw [mem_supportEdges, not_and_or] at hnot
      refine hnot.elim (fun h ↦ by linarith [hx.nonneg j k]) (fun h ↦ ?_)
      have hpair : x j k₀ + x j k ≤ ∑ k', x j k' := by
        rw [← sum_pair hne.symm]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k' _ _ ↦ hx.nonneg j k')
      linarith [(mem_supportEdges.mp hjk₀).1, hx.sum_le_one j]
    simp [perturbLP, mt (@hM₁.1 (j, k)) hnot, mt (@hM₂.1 (j, k)) hnot, hx0]
/-! ### Section 3.5: Cycle Elimination (Lemma 2), Path Elimination (Lemma 3), and Theorem 1 -/
namespace MCPKInstance
variable (inst : MCPKInstance I S K)
private lemma isFeasibleLP_perturbLP [Fintype S] [Fintype K] [DecidableEq S] [DecidableEq K]
    {x : S → K → ℝ} (hx : inst.IsFeasibleLP x) {M₁ M₂ : Finset (S × K)}
    (hM₁ : IsSupportMatching x M₁) (hM₂ : IsSupportMatching x M₂) (hdisj : Disjoint M₁ M₂)
    (hK : ∀ k : K, (∃ j : S, (j, k) ∈ M₁) ↔ (∃ j : S, (j, k) ∈ M₂))
    {ε : ℝ} (hε₁ : -eps1 inst x M₁ M₂ ≤ ε) (hε₂ : ε ≤ eps2 inst x M₁ M₂)
    (hsum : ∀ j : S, ∑ k, perturbLP inst x M₁ M₂ ε j k ≤ 1) :
    inst.IsFeasibleLP (perturbLP inst x M₁ M₂ ε) where
  nonneg j k := (perturbLP_bounds_of_mem_Icc inst hx hε₁ hε₂ j k).1
  le_one j k := (perturbLP_bounds_of_mem_Icc inst hx hε₁ hε₂ j k).2
  budget_le k := by
    rw [sum_cost_mul_perturbLP_eq inst hM₁ hM₂ hdisj hK]; exact hx.budget_le k
  sum_le_one := hsum
  zero_of_budget_lt_cost j k hlt := by
    have h0 : x j k = 0 := hx.zero_of_budget_lt_cost j k hlt
    have hnot : (j, k) ∉ supportEdges x := by simp [mem_supportEdges, h0]
    simp [perturbLP, mt (@hM₁.1 (j, k)) hnot, mt (@hM₂.1 (j, k)) hnot, h0]
lemma isFeasibleLP_perturbLP_of_isCycleMatchingPair [Fintype S] [Fintype K] [DecidableEq S]
    [DecidableEq K] {x : S → K → ℝ} (hx : inst.IsFeasibleLP x) {M₁ M₂ : Finset (S × K)}
    (hpair : IsCycleMatchingPair x M₁ M₂) {ε : ℝ} (hε₁ : -eps1 inst x M₁ M₂ ≤ ε)
    (hε₂ : ε ≤ eps2 inst x M₁ M₂) : inst.IsFeasibleLP (perturbLP inst x M₁ M₂ ε) :=
  inst.isFeasibleLP_perturbLP hx hpair.matching₁ hpair.matching₂ hpair.disjoint hpair.same_K
    hε₁ hε₂ fun j ↦ by
      rw [sum_perturbLP_eq_of_iff inst hpair.matching₁ hpair.matching₂ hpair.disjoint
        (hpair.same_S j)]
      exact hx.sum_le_one j
private lemma exists_acyclic_of_isFeasibleLP_aux [Fintype I] [Fintype S] [Fintype K]
    (inst : MCPKInstance I S K) :
    ∀ n : ℕ, ∀ x : S → K → ℝ, (supportEdges x).card = n → inst.IsFeasibleLP x →
      ∃ x_star : S → K → ℝ,
        inst.IsFeasibleLP x_star ∧ IsSupportAcyclic x_star ∧ supportEdges x_star ⊆ supportEdges x ∧
        (∀ k : K, ∑ j, inst.cost j * x_star j k = ∑ j, inst.cost j * x j k) ∧
        (∀ j : S, ∑ k, x_star j k = ∑ k, x j k) ∧
        inst.lpObj x_star = inst.lpObj x ∧ inst.cpObj x_star = inst.cpObj x
  | n, x, hcard, hx => by
    classical
    by_cases hac : IsSupportAcyclic x
    · exact ⟨x, hx, hac, Subset.rfl, fun _ ↦ rfl, fun _ ↦ rfl, rfl, rfl⟩
    · unfold IsSupportAcyclic at hac; push Not at hac; rcases hac with ⟨C, hC⟩
      rcases exists_isCycleMatchingPair_of_isSupportCycle hC with ⟨M₁, M₂, hpair⟩
      set ε := -eps1 inst x M₁ M₂; set x' := perturbLP inst x M₁ M₂ ε
      have hne_union : (M₁ ∪ M₂).Nonempty := hpair.nonempty₁.mono subset_union_left
      have hε₁_nonneg := eps1_nonneg inst hpair.matching₁.1 hpair.matching₂.1
      have hε₂_nonneg : 0 ≤ eps2 inst x M₁ M₂ :=
        eps1_nonneg inst hpair.matching₂.1 hpair.matching₁.1
      have hx'_feas :=
        inst.isFeasibleLP_perturbLP_of_isCycleMatchingPair hx hpair le_rfl (by linarith)
      have hssub := supportEdges_perturbLP_neg_eps1_ssubset inst hpair.matching₁.1
        hpair.matching₂.1 hpair.disjoint hne_union
      have hcard_lt : (supportEdges x').card < n := hcard ▸ card_lt_card hssub
      have hload := sum_cost_mul_perturbLP_eq inst hpair.matching₁ hpair.matching₂ hpair.disjoint
        hpair.same_K ε
      have hrow : ∀ j : S, ∑ k, x' j k = ∑ k, x j k :=
        fun j ↦ sum_perturbLP_eq_of_iff inst hpair.matching₁ hpair.matching₂ hpair.disjoint
          (hpair.same_S j) ε
      rcases exists_acyclic_of_isFeasibleLP_aux inst (supportEdges x').card x' rfl hx'_feas with
        ⟨x_star, hx_star, hac_star, hsub_star, hload_star, hrow_star, _, _⟩
      have hrow_all : ∀ j : S, ∑ k, x_star j k = ∑ k, x j k := fun j ↦ (hrow_star j).trans (hrow j)
      refine ⟨x_star, hx_star, hac_star, hsub_star.trans hssub.subset,
        fun k ↦ (hload_star k).trans (hload k), hrow_all, inst.lpObj_congr_sum hrow_all,
        le_antisymm (inst.cpObj_mono_of_sum_le hx.sum_le_one (fun j ↦ (hrow_all j).le))
          (inst.cpObj_mono_of_sum_le hx_star.sum_le_one (fun j ↦ (hrow_all j).ge))⟩
termination_by n => n
/-- Any feasible solution $x$ of $(\mathrm{LP})$ can be transformed into a feasible solution $x^*$
with an acyclic support graph $H_{x^*}$ while preserving $E_{x^*} \subseteq E_x$, all knapsack
loads $\sum_{j \in \mathcal{S}} c_j x^*_{jk}$, all subset assignment totals
$\sum_{k \in \mathcal{K}} x^*_{jk}$, $L(x^*) = L(x)$, and $F(x^*) = F(x)$. -/
theorem exists_acyclic_of_isFeasibleLP [Fintype I] [Fintype S] [Fintype K]
    {x : S → K → ℝ} (hx : inst.IsFeasibleLP x) : ∃ x_star : S → K → ℝ,
      inst.IsFeasibleLP x_star ∧ IsSupportAcyclic x_star ∧ supportEdges x_star ⊆ supportEdges x ∧
      (∀ k : K, ∑ j, inst.cost j * x_star j k = ∑ j, inst.cost j * x j k) ∧
      (∀ j : S, ∑ k, x_star j k = ∑ k, x j k) ∧
      inst.lpObj x_star = inst.lpObj x ∧ inst.cpObj x_star = inst.cpObj x :=
  exists_acyclic_of_isFeasibleLP_aux inst (supportEdges x).card x rfl hx
/-- The linear programming relaxation $(\mathrm{LP})$ of MCPK admits an optimal feasible solution
$x^*$. -/
theorem exists_optimal_isFeasibleLP [Fintype I] [Fintype S] [Fintype K] :
    ∃ x_star : S → K → ℝ,
      inst.IsFeasibleLP x_star ∧
      ∀ x : S → K → ℝ, inst.IsFeasibleLP x → inst.lpObj x ≤ inst.lpObj x_star := by
  set F : Set (S → K → ℝ) := {x | inst.IsFeasibleLP x}
  have hsub : F ⊆ Set.Icc (0 : S → K → ℝ) 1 :=
    fun x hx ↦ ⟨fun j k ↦ hx.nonneg j k, fun j k ↦ hx.le_one j k⟩
  have hclosed : IsClosed F := by
    have hEq : F =
        (⋂ j : S, ⋂ k : K, {x : S → K → ℝ | 0 ≤ x j k}) ∩
        (⋂ j : S, ⋂ k : K, {x : S → K → ℝ | x j k ≤ 1}) ∩
        (⋂ k : K, {x : S → K → ℝ | ∑ j, inst.cost j * x j k ≤ inst.budget k}) ∩
        (⋂ j : S, {x : S → K → ℝ | ∑ k, x j k ≤ 1}) ∩
        (⋂ j : S, ⋂ k : K, {x : S → K → ℝ | inst.budget k < inst.cost j → x j k = 0}) := by
      ext x; simp only [F, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h ↦ ⟨⟨⟨⟨h.1, h.2⟩, h.3⟩, h.4⟩, h.5⟩,
        fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩
    rw [hEq]
    refine (((isClosed_iInter fun j ↦ isClosed_iInter fun k ↦
        isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_iInter fun j ↦ isClosed_iInter fun k ↦
        isClosed_le (by fun_prop) continuous_const)).inter
      (isClosed_iInter fun k ↦ isClosed_le (by fun_prop) continuous_const)).inter
      (isClosed_iInter fun j ↦ isClosed_le (by fun_prop) continuous_const) |>.inter
      (isClosed_iInter fun j ↦ isClosed_iInter fun k ↦ ?_)
    by_cases hlt : inst.budget k < inst.cost j
    · simp only [hlt, forall_true_left]; exact isClosed_eq (by fun_prop) continuous_const
    · simp only [hlt, IsEmpty.forall_iff, Set.ofPred_true, isClosed_univ]
  have hcompact : IsCompact F := isCompact_Icc.of_isClosed_subset hclosed hsub
  have hcont : Continuous inst.lpObj := by
    change Continuous fun x : S → K → ℝ ↦
      ∑ i, inst.profit i * min 1 (∑ j ∈ inst.coveringSubsets i, ∑ k, x j k)
    fun_prop
  rcases hcompact.exists_isMaxOn ⟨0, inst.isFeasibleLP_zero⟩ hcont.continuousOn with
    ⟨x_star, hx_star, hmax⟩
  exact ⟨x_star, hx_star, fun x hx ↦ hmax hx⟩
/-- There exists an optimal solution $x^*$ of $(\mathrm{LP})$ whose support graph $H_{x^*}$ is
acyclic. -/
theorem exists_acyclic_optimal_isFeasibleLP [Fintype I] [Fintype S] [Fintype K] :
    ∃ x_star : S → K → ℝ,
      inst.IsFeasibleLP x_star ∧ IsSupportAcyclic x_star ∧
      ∀ x : S → K → ℝ, inst.IsFeasibleLP x → inst.lpObj x ≤ inst.lpObj x_star := by
  rcases inst.exists_optimal_isFeasibleLP with ⟨x₀, hx₀, hopt₀⟩
  rcases inst.exists_acyclic_of_isFeasibleLP hx₀ with ⟨x_star, hx_star, hac, _, _, _, hlp, _⟩
  exact ⟨x_star, hx_star, hac, fun x hx ↦ (hopt₀ x hx).trans hlp.symm.le⟩
lemma isFeasibleLP_perturbLP_of_isSSPathMatchingPair [Fintype S] [Fintype K] [DecidableEq S]
    [DecidableEq K] {x : S → K → ℝ} (hx : inst.IsFeasibleLP x) {M₁ M₂ : Finset (S × K)}
    {j₁ j₂ : S} (hpair : IsSSPathMatchingPair x M₁ M₂ j₁ j₂) {ε : ℝ}
    (hε₁ : -eps1 inst x M₁ M₂ ≤ ε) (hε₂ : ε ≤ eps2 inst x M₁ M₂) :
    inst.IsFeasibleLP (perturbLP inst x M₁ M₂ ε) :=
  inst.isFeasibleLP_perturbLP hx hpair.matching₁ hpair.matching₂ hpair.disjoint hpair.same_K
    hε₁ hε₂ fun j ↦ by
      by_cases hj₁ : j = j₁
      · subst hj₁; rcases hpair.j₁_mem₁ with ⟨k₁, hk₁⟩
        exact sum_perturbLP_le_one_of_deg_one inst hx hpair.matching₁ hpair.matching₂ hε₁ hε₂
          hpair.deg_j₁ (hpair.matching₁.1 hk₁)
      · by_cases hj₂ : j = j₂
        · subst hj₂; rcases hpair.j₂_mem₂ with ⟨k₂, hk₂⟩
          exact sum_perturbLP_le_one_of_deg_one inst hx hpair.matching₁ hpair.matching₂ hε₁ hε₂
            hpair.deg_j₂ (hpair.matching₂.1 hk₂)
        · rw [sum_perturbLP_eq_of_iff inst hpair.matching₁ hpair.matching₂ hpair.disjoint
            (hpair.same_S_other j hj₁ hj₂)]
          exact hx.sum_le_one j
private lemma item_cpObj_quadratic_of_isSSPathMatchingPair [Fintype S] [Fintype K]
    [DecidableEq S] [DecidableEq K] {x : S → K → ℝ} (hx : inst.IsFeasibleLP x)
    {M₁ M₂ : Finset (S × K)} {j₁ j₂ : S} (hpair : IsSSPathMatchingPair x M₁ M₂ j₁ j₂) (i : I) :
    ∃ a b d : ℝ, 0 ≤ a ∧ ∀ ε : ℝ,
      1 - ∏ j ∈ inst.coveringSubsets i, (1 - ∑ k, perturbLP inst x M₁ M₂ ε j k) =
        a * ε ^ 2 + b * ε + d := by
  have hsum_j₁ : ∀ ε : ℝ,
      1 - ∑ k, perturbLP inst x M₁ M₂ ε j₁ k = (1 - ∑ k, x j₁ k) - ε / inst.cost j₁ := fun ε ↦ by
    simp_rw [perturbLP_decomp inst x hpair.disjoint, sum_sub_distrib, sum_add_distrib,
      sum_ite_mem_matching_fst hpair.matching₁, sum_ite_mem_matching_fst hpair.matching₂]
    simp [hpair.j₁_mem₁, hpair.j₁_not_mem₂]; ring
  have hsum_j₂ : ∀ ε : ℝ,
      1 - ∑ k, perturbLP inst x M₁ M₂ ε j₂ k = (1 - ∑ k, x j₂ k) + ε / inst.cost j₂ := fun ε ↦ by
    simp_rw [perturbLP_decomp inst x hpair.disjoint, sum_sub_distrib, sum_add_distrib,
      sum_ite_mem_matching_fst hpair.matching₁, sum_ite_mem_matching_fst hpair.matching₂]
    simp [hpair.j₂_mem₂, hpair.j₂_not_mem₁]; ring
  have hsum_other : ∀ j : S, j ≠ j₁ → j ≠ j₂ → ∀ ε : ℝ,
      1 - ∑ k, perturbLP inst x M₁ M₂ ε j k = 1 - ∑ k, x j k := fun j hj₁ hj₂ ε ↦ by
    rw [sum_perturbLP_eq_of_iff inst hpair.matching₁ hpair.matching₂ hpair.disjoint
      (hpair.same_S_other j hj₁ hj₂)]
  set S₀ := ((inst.coveringSubsets i).erase j₁).erase j₂
  set R := ∏ j ∈ S₀, (1 - ∑ k, x j k)
  have hR_nonneg : 0 ≤ R := prod_nonneg (fun j _ ↦ hx.one_sub_sum_nonneg j)
  have hprod_S₀ : ∀ ε : ℝ, ∏ j ∈ S₀, (1 - ∑ k, perturbLP inst x M₁ M₂ ε j k) = R := fun ε ↦
    prod_congr rfl (fun j hj ↦ hsum_other j (ne_of_mem_erase (mem_of_mem_erase hj))
      (ne_of_mem_erase hj) ε)
  set A₁ := 1 - ∑ k, x j₁ k; set A₂ := 1 - ∑ k, x j₂ k
  by_cases h1 : j₁ ∈ inst.coveringSubsets i <;> by_cases h2 : j₂ ∈ inst.coveringSubsets i
  · have h2_in_erase : j₂ ∈ (inst.coveringSubsets i).erase j₁ :=
      mem_erase.mpr ⟨hpair.ne_endpoints.symm, h2⟩
    refine ⟨R / (inst.cost j₁ * inst.cost j₂),
      R * (A₂ / inst.cost j₁ - A₁ / inst.cost j₂), 1 - R * A₁ * A₂,
      div_nonneg hR_nonneg (mul_nonneg (inst.cost_nonneg j₁) (inst.cost_nonneg j₂)), fun ε ↦ ?_⟩
    rw [← mul_prod_erase (inst.coveringSubsets i) _ h1,
      ← mul_prod_erase ((inst.coveringSubsets i).erase j₁) _ h2_in_erase]
    change 1 - (1 - ∑ k, perturbLP inst x M₁ M₂ ε j₁ k) *
      ((1 - ∑ k, perturbLP inst x M₁ M₂ ε j₂ k) *
        ∏ j ∈ S₀, (1 - ∑ k, perturbLP inst x M₁ M₂ ε j k)) = _
    rw [hsum_j₁ ε, hsum_j₂ ε, hprod_S₀ ε]; ring
  · have hS₀_eq : S₀ = (inst.coveringSubsets i).erase j₁ :=
      erase_eq_of_notMem (fun h ↦ h2 (mem_of_mem_erase h))
    refine ⟨0, R / inst.cost j₁, 1 - R * A₁, le_rfl, fun ε ↦ ?_⟩
    rw [← mul_prod_erase (inst.coveringSubsets i) _ h1, ← hS₀_eq, hsum_j₁ ε, hprod_S₀ ε]; ring
  · have herase₁ : (inst.coveringSubsets i).erase j₁ = inst.coveringSubsets i :=
      erase_eq_of_notMem h1
    refine ⟨0, -(R / inst.cost j₂), 1 - R * A₂, le_rfl, fun ε ↦ ?_⟩
    have hprod_eq := hprod_S₀ ε; unfold S₀ at hprod_eq; rw [herase₁] at hprod_eq
    rw [← mul_prod_erase (inst.coveringSubsets i) _ h2, hsum_j₂ ε, hprod_eq]
    unfold R S₀; rw [herase₁]; ring
  · have hS₀_eq : S₀ = inst.coveringSubsets i := by
      unfold S₀; rw [erase_eq_of_notMem h1, erase_eq_of_notMem h2]
    refine ⟨0, 0, 1 - R, le_rfl, fun ε ↦ ?_⟩
    have hprod_eq := hprod_S₀ ε; rw [hS₀_eq] at hprod_eq; rw [hprod_eq]; ring
/-- Along an $\mathcal{S}$-$\mathcal{S}$-path matching pair $(M_1, M_2)$, the pipage objective
$\varepsilon \mapsto F(x(\varepsilon))$ achieves at least $F(x)$ at one of the two interval
endpoints $-\varepsilon_1$ or $\varepsilon_2$. -/
theorem cpObj_le_max_perturbLP_of_isSSPathMatchingPair [Fintype I] [Fintype S] [Fintype K]
    [DecidableEq S] [DecidableEq K] {x : S → K → ℝ} (hx : inst.IsFeasibleLP x)
    {M₁ M₂ : Finset (S × K)} {j₁ j₂ : S} (hpair : IsSSPathMatchingPair x M₁ M₂ j₁ j₂) :
    inst.cpObj x ≤
      max (inst.cpObj (perturbLP inst x M₁ M₂ (-eps1 inst x M₁ M₂)))
        (inst.cpObj (perturbLP inst x M₁ M₂ (eps2 inst x M₁ M₂))) := by
  set ε₁ := eps1 inst x M₁ M₂; set ε₂ := eps2 inst x M₁ M₂
  have hne : (M₁ ∪ M₂).Nonempty := by
    rcases hpair.j₁_mem₁ with ⟨k₁, hk₁⟩; exact ⟨(j₁, k₁), mem_union_left _ hk₁⟩
  have hε₁_pos : 0 < ε₁ := eps1_pos inst hpair.matching₁.1 hpair.matching₂.1 hne
  have hε₂_pos : 0 < ε₂ :=
    eps1_pos inst hpair.matching₂.1 hpair.matching₁.1 (union_comm M₁ M₂ ▸ hne)
  have hcomb : 0 ≤ ε₂ * (inst.cpObj (perturbLP inst x M₁ M₂ (-ε₁)) - inst.cpObj x) +
      ε₁ * (inst.cpObj (perturbLP inst x M₁ M₂ ε₂) - inst.cpObj x) := by
    change 0 ≤ ε₂ * ((∑ i, inst.profit i * _) - ∑ i, inst.profit i * _) +
      ε₁ * ((∑ i, inst.profit i * _) - ∑ i, inst.profit i * _)
    rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_nonneg (fun i _ ↦ ?_)
    rcases inst.item_cpObj_quadratic_of_isSSPathMatchingPair hx hpair i with ⟨a, b, d, ha, hquad⟩
    have h0 : 1 - ∏ j ∈ inst.coveringSubsets i, (1 - ∑ k, x j k) = d := by simpa using hquad 0
    have hid : ε₂ * (inst.profit i * (a * (-ε₁) ^ 2 + b * (-ε₁) + d) - inst.profit i * d) +
        ε₁ * (inst.profit i * (a * ε₂ ^ 2 + b * ε₂ + d) - inst.profit i * d) =
        inst.profit i * a * ε₁ * ε₂ * (ε₁ + ε₂) := by ring
    rw [hquad (-ε₁), hquad ε₂, h0, hid]
    have hp := inst.profit_nonneg i; positivity
  by_contra! hlt; rcases max_lt_iff.mp hlt with ⟨hlt₁, hlt₂⟩
  have hneg₁ := mul_neg_of_pos_of_neg hε₂_pos (sub_neg.mpr hlt₁)
  have hneg₂ := mul_neg_of_pos_of_neg hε₁_pos (sub_neg.mpr hlt₂)
  linarith
private lemma exists_acyclic_no_ssPath_aux [Fintype I] [Fintype S] [Fintype K]
    (inst : MCPKInstance I S K) : ∀ n : ℕ, ∀ x : S → K → ℝ, (supportEdges x).card = n →
      inst.IsFeasibleLP x → IsSupportAcyclic x → ∃ x' : S → K → ℝ,
        inst.IsFeasibleLP x' ∧ IsSupportAcyclic x' ∧ (∀ P, ¬IsSSPath x' P) ∧
        supportEdges x' ⊆ supportEdges x ∧
        (∀ k : K, ∑ j, inst.cost j * x' j k = ∑ j, inst.cost j * x j k) ∧
        inst.cpObj x ≤ inst.cpObj x'
  | n, x, hcard, hx, hac => by
    classical
    by_cases hnoSS : ∀ P, ¬IsSSPath x P
    · exact ⟨x, hx, hac, hnoSS, Subset.rfl, fun _ ↦ rfl, le_rfl⟩
    · push Not at hnoSS; rcases hnoSS with ⟨P, hP⟩
      rcases exists_isSSPathMatchingPair_of_isSSPath hP with ⟨M₁, M₂, j₁, j₂, _, _, hpair⟩
      have hne : (M₁ ∪ M₂).Nonempty := by
        rcases hpair.j₁_mem₁ with ⟨k₁, hk₁⟩; exact ⟨(j₁, k₁), mem_union_left _ hk₁⟩
      have hε₁_nonneg := eps1_nonneg inst hpair.matching₁.1 hpair.matching₂.1
      have hε₂_nonneg : 0 ≤ eps2 inst x M₁ M₂ :=
        eps1_nonneg inst hpair.matching₂.1 hpair.matching₁.1
      set x₁ := perturbLP inst x M₁ M₂ (-eps1 inst x M₁ M₂)
      set x₂ := perturbLP inst x M₁ M₂ (eps2 inst x M₁ M₂)
      set x_next := if inst.cpObj x₁ ≤ inst.cpObj x₂ then x₂ else x₁
      have hx₁_feas :=
        inst.isFeasibleLP_perturbLP_of_isSSPathMatchingPair hx hpair le_rfl (by linarith)
      have hx₂_feas :=
        inst.isFeasibleLP_perturbLP_of_isSSPathMatchingPair hx hpair (by linarith) le_rfl
      have hssub₁ := supportEdges_perturbLP_neg_eps1_ssubset inst hpair.matching₁.1
        hpair.matching₂.1 hpair.disjoint hne
      have hssub₂ := supportEdges_perturbLP_eps2_ssubset inst hpair.matching₁.1 hpair.matching₂.1
        hpair.disjoint hne
      have hx_next_feas : inst.IsFeasibleLP x_next := by unfold x_next; split_ifs <;> assumption
      have hssub_next : supportEdges x_next ⊂ supportEdges x := by
        unfold x_next; split_ifs <;> assumption
      have hcard_lt : (supportEdges x_next).card < n := hcard ▸ card_lt_card hssub_next
      have hac_next : IsSupportAcyclic x_next := isSupportAcyclic_mono hssub_next.subset hac
      have hload_next : ∀ k : K, ∑ j, inst.cost j * x_next j k = ∑ j, inst.cost j * x j k := by
        intro k; unfold x_next
        split_ifs <;> exact sum_cost_mul_perturbLP_eq inst hpair.matching₁ hpair.matching₂
          hpair.disjoint hpair.same_K _ k
      have hcp_le : inst.cpObj x ≤ inst.cpObj x_next := by
        have hmax := inst.cpObj_le_max_perturbLP_of_isSSPathMatchingPair hx hpair
        have hmax_eq : max (inst.cpObj x₁) (inst.cpObj x₂) = inst.cpObj x_next := by
          unfold x_next; split_ifs with hle
          · exact max_eq_right hle
          · exact max_eq_left (le_of_not_ge hle)
        exact hmax_eq ▸ hmax
      rcases exists_acyclic_no_ssPath_aux inst (supportEdges x_next).card x_next rfl
        hx_next_feas hac_next with ⟨x', hx', hac', hnoSS', hsub', hload', hcp'⟩
      exact ⟨x', hx', hac', hnoSS', hsub'.trans hssub_next.subset,
        fun k ↦ (hload' k).trans (hload_next k), hcp_le.trans hcp'⟩
termination_by n => n
/-- From any feasible solution $x^*$ of $(\mathrm{LP})$, there exists a feasible solution $x'$ of
$(\mathrm{LP})$ whose support graph $H_{x'}$ is acyclic and contains no
$\mathcal{S}$-$\mathcal{S}$-paths, preserving $E_{x'} \subseteq E_{x^*}$ and all knapsack loads
$\sum_{j \in \mathcal{S}} c_j x'_{jk} = \sum_{j \in \mathcal{S}} c_j x^*_{jk}$, and satisfying
$F(x') \ge F(x^*)$. -/
theorem exists_acyclic_no_ssPath_of_isFeasibleLP [Fintype I] [Fintype S] [Fintype K]
    {x_star : S → K → ℝ} (hx_star : inst.IsFeasibleLP x_star) : ∃ x' : S → K → ℝ,
      inst.IsFeasibleLP x' ∧ IsSupportAcyclic x' ∧ (∀ P, ¬IsSSPath x' P) ∧
      supportEdges x' ⊆ supportEdges x_star ∧
      (∀ k : K, ∑ j, inst.cost j * x' j k = ∑ j, inst.cost j * x_star j k) ∧
      inst.cpObj x_star ≤ inst.cpObj x' := by
  rcases inst.exists_acyclic_of_isFeasibleLP hx_star with
    ⟨x₁, hx₁, hac₁, hsub₁, hload₁, _, _, hcp₁⟩
  rcases exists_acyclic_no_ssPath_aux inst (supportEdges x₁).card x₁ rfl hx₁ hac₁ with
    ⟨x', hx', hac', hnoSS', hsub', hload', hcp'⟩
  exact ⟨x', hx', hac', hnoSS', hsub'.trans hsub₁,
    fun k ↦ (hload' k).trans (hload₁ k), hcp₁.symm.le.trans hcp'⟩
/-- Any feasible solution $x^*$ of $(\mathrm{LP})$ can be transformed into a feasible solution $x$
of $(\mathrm{LP})$ that satisfies the bounded split property, preserves $E_x \subseteq E_{x^*}$ and
all knapsack loads $\sum_{j \in \mathcal{S}} c_j x_{jk} = \sum_{j \in \mathcal{S}} c_j x^*_{jk}$,
and satisfies $F(x) \ge F(x^*)$. -/
theorem exists_hasBoundedSplitProperty_of_isFeasibleLP [Fintype I] [Fintype S] [Fintype K]
    {x_star : S → K → ℝ} (hx_star : inst.IsFeasibleLP x_star) : ∃ x : S → K → ℝ,
      inst.IsFeasibleLP x ∧ HasBoundedSplitProperty x ∧ supportEdges x ⊆ supportEdges x_star ∧
      (∀ k : K, ∑ j, inst.cost j * x j k = ∑ j, inst.cost j * x_star j k) ∧
      inst.cpObj x_star ≤ inst.cpObj x := by
  rcases inst.exists_acyclic_no_ssPath_of_isFeasibleLP hx_star with
    ⟨x, hx, hac, hnoSS, hsub, hload, hcp⟩
  exact ⟨x, hx, hasBoundedSplitProperty_of_acyclic_no_ssPath hac hnoSS, hsub, hload, hcp⟩
/-- There exists an optimal solution $x^*$ of $(\mathrm{LP})$ and a feasible solution $x$ of
$(\mathrm{LP})$ satisfying the bounded split property such that $F(x) \ge F(x^*)$. -/
theorem exists_hasBoundedSplitProperty_ge_optimal [Fintype I] [Fintype S] [Fintype K] :
    ∃ x_star x : S → K → ℝ,
      inst.IsFeasibleLP x_star ∧ (∀ x', inst.IsFeasibleLP x' → inst.lpObj x' ≤ inst.lpObj x_star) ∧
      inst.IsFeasibleLP x ∧ HasBoundedSplitProperty x ∧ inst.cpObj x_star ≤ inst.cpObj x := by
  rcases inst.exists_optimal_isFeasibleLP with ⟨x_star, hx_star, hopt⟩
  rcases inst.exists_hasBoundedSplitProperty_of_isFeasibleLP hx_star with
    ⟨x, hx, hsplit, _, _, hcp⟩
  exact ⟨x_star, x, hx_star, hopt, hx, hsplit, hcp⟩
end MCPKInstance
end Perturbation
/-! ### Section 3.6: Algorithm 1 and $\frac{1}{2}\left(1 - \frac{1}{e}\right)$-Approximation -/
section Algorithm1
variable {I S K : Type*}
/-- The integral part $x^1$ of a fractional solution $x$ in Algorithm 1, defined by
$x^1_{jk} = 1$ if $x_{jk} = 1$ and $0$ otherwise. -/
noncomputable def alg1IntPart (x : S → K → ℝ) (j : S) (k : K) : ℝ :=
  let _ := Classical.propDecidable (x j k = 1)
  if x j k = 1 then 1 else 0
/-- The rounded matching part $x^2$ of a fractional solution $x$ with matching $M \subseteq E_x$ in
Algorithm 1, defined by $x^2_{jk} = 1$ if $(j, k) \in M$ and $0$ otherwise. -/
def alg1MatchPart [DecidableEq S] [DecidableEq K] (_x : S → K → ℝ)
    (M : Finset (S × K)) (j : S) (k : K) : ℝ := if (j, k) ∈ M then 1 else 0
/-- The output $x_{\mathrm{ALG}} \in \arg\max\{L(x^1), L(x^2)\}$ of Algorithm 1. -/
noncomputable def alg1Output [Fintype I] [Fintype S] [Fintype K] [DecidableEq S] [DecidableEq K]
    (inst : MCPKInstance I S K) (x : S → K → ℝ) (M : Finset (S × K)) : S → K → ℝ :=
  if inst.lpObj (alg1IntPart x) ≤ inst.lpObj (alg1MatchPart x M) then
    alg1MatchPart x M else alg1IntPart x
lemma isIntegral_alg1IntPart (x : S → K → ℝ) : IsIntegral (alg1IntPart x) := by
  intro j k; unfold alg1IntPart; split_ifs <;> simp
lemma isIntegral_alg1MatchPart [DecidableEq S] [DecidableEq K] (x : S → K → ℝ)
    (M : Finset (S × K)) : IsIntegral (alg1MatchPart x M) := by
  intro j k; unfold alg1MatchPart; split_ifs <;> simp
lemma isIntegral_alg1Output [Fintype I] [Fintype S] [Fintype K] [DecidableEq S] [DecidableEq K]
    (inst : MCPKInstance I S K) (x : S → K → ℝ) (M : Finset (S × K)) :
    IsIntegral (alg1Output inst x M) := by
  unfold alg1Output; split_ifs; exacts [isIntegral_alg1MatchPart x M, isIntegral_alg1IntPart x]
lemma alg1IntPart_le {x : S → K → ℝ} (hnonneg : ∀ j k, 0 ≤ x j k) (j : S) (k : K) :
    alg1IntPart x j k ≤ x j k := by
  unfold alg1IntPart; split_ifs with h1; exacts [by linarith, hnonneg j k]
lemma sum_le_alg1IntPart_add_alg1MatchPart [Fintype S] [Fintype K] [DecidableEq S] [DecidableEq K]
    {x : S → K → ℝ} (hnonneg : ∀ j k, 0 ≤ x j k) (hle_one : ∀ j k, x j k ≤ 1)
    (hsum : ∀ j, ∑ k, x j k ≤ 1) {M : Finset (S × K)} (hM : IsSSaturatingMatching x M) (j : S) :
    ∑ k, x j k ≤ ∑ k, (alg1IntPart x j k + alg1MatchPart x M j k) := by
  rw [sum_add_distrib]
  by_cases hex : ∃ k : K, (j, k) ∈ supportEdges x
  · rcases hM.2 j hex with ⟨k₀, hk₀⟩
    have h1 : 1 ≤ ∑ k, alg1MatchPart x M j k := by
      rw [← (by simp [alg1MatchPart, hk₀] : alg1MatchPart x M j k₀ = 1)]
      exact single_le_sum (fun k _ ↦ (isIntegral_alg1MatchPart x M).nonneg j k) (mem_univ k₀)
    linarith [hsum j, sum_nonneg (s := univ) fun k _ ↦ (isIntegral_alg1IntPart x).nonneg j k]
  · push Not at hex
    have hall : ∀ k : K, x j k = alg1IntPart x j k := fun k ↦ by
      have hnot := hex k; rw [mem_supportEdges, not_and_or] at hnot; unfold alg1IntPart
      rcases hnot with hle0 | hge1
      · simp [le_antisymm (not_lt.mp hle0) (hnonneg j k)]
      · simp [le_antisymm (hle_one j k) (not_lt.mp hge1)]
    have hsum_eq : ∑ k, x j k = ∑ k, alg1IntPart x j k := sum_congr rfl (fun k _ ↦ hall k)
    linarith [sum_nonneg (s := univ) fun k _ ↦ (isIntegral_alg1MatchPart x M).nonneg j k]
namespace MCPKInstance
variable (inst : MCPKInstance I S K)
lemma isFeasibleLP_alg1IntPart [Fintype S] [Fintype K] {x : S → K → ℝ}
    (hx : inst.IsFeasibleLP x) : inst.IsFeasibleLP (alg1IntPart x) where
  nonneg j k := (isIntegral_alg1IntPart x).nonneg j k
  le_one j k := by unfold alg1IntPart; split_ifs <;> norm_num
  budget_le k := (sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (alg1IntPart_le hx.nonneg j k)
      (inst.cost_nonneg j)).trans (hx.budget_le k)
  sum_le_one j := (sum_le_sum fun k _ ↦ alg1IntPart_le hx.nonneg j k).trans (hx.sum_le_one j)
  zero_of_budget_lt_cost j k hlt := by simp [alg1IntPart, hx.zero_of_budget_lt_cost j k hlt]
lemma isFeasibleLP_alg1MatchPart [Fintype S] [Fintype K] [DecidableEq S] [DecidableEq K]
    {x : S → K → ℝ} (hx : inst.IsFeasibleLP x) {M : Finset (S × K)}
    (hM : IsSupportMatching x M) : inst.IsFeasibleLP (alg1MatchPart x M) where
  nonneg j k := (isIntegral_alg1MatchPart x M).nonneg j k
  le_one j k := by unfold alg1MatchPart; split_ifs <;> norm_num
  budget_le k := by
    by_cases hex : ∃ j : S, (j, k) ∈ M
    · rcases hex with ⟨j₀, hj₀⟩
      rw [sum_eq_single j₀]
      · simp only [alg1MatchPart, hj₀, ↓reduceIte, mul_one]
        exact hx.cost_le_budget_of_pos (mem_supportEdges.mp (hM.1 hj₀)).1
      · intro j _ hj_ne
        have hnot : (j, k) ∉ M := fun h ↦ hj_ne (Prod.mk.inj (hM.2.2 _ h _ hj₀ rfl)).1
        simp [alg1MatchPart, hnot]
      · exact fun habs ↦ (habs (mem_univ j₀)).elim
    · push Not at hex
      rw [sum_eq_zero fun j _ ↦ by simp [alg1MatchPart, hex j]]; exact inst.budget_nonneg k
  sum_le_one j := by
    unfold alg1MatchPart; rw [sum_ite_mem_matching_fst hM j 1]; split_ifs <;> norm_num
  zero_of_budget_lt_cost j k hlt := by
    have h0 := hx.zero_of_budget_lt_cost j k hlt
    unfold alg1MatchPart
    exact ite_eq_right_iff.mpr fun h ↦ by linarith [(mem_supportEdges.mp (hM.1 h)).1]
lemma isFeasibleLP_alg1Output [Fintype I] [Fintype S] [Fintype K] [DecidableEq S] [DecidableEq K]
    {x : S → K → ℝ} (hx : inst.IsFeasibleLP x) {M : Finset (S × K)}
    (hM : IsSupportMatching x M) : inst.IsFeasibleLP (alg1Output inst x M) := by
  unfold alg1Output; split_ifs
  exacts [inst.isFeasibleLP_alg1MatchPart hx hM, inst.isFeasibleLP_alg1IntPart hx]
lemma lpObj_alg1Output_eq_max [Fintype I] [Fintype S] [Fintype K] [DecidableEq S] [DecidableEq K]
    (x : S → K → ℝ) (M : Finset (S × K)) : inst.lpObj (alg1Output inst x M) =
      max (inst.lpObj (alg1IntPart x)) (inst.lpObj (alg1MatchPart x M)) := by
  unfold alg1Output; split_ifs with hle
  exacts [(max_eq_right hle).symm, (max_eq_left (le_of_not_ge hle)).symm]
/-- For any feasible solution $x$ of $(\mathrm{LP})$ and $\mathcal{S}$-saturating matching $M$ of
$H_x$, the pipage objective satisfies $F(x) \le F(x^1) + F(x^2) = L(x^1) + L(x^2)$. -/
theorem cpObj_le_cpObj_alg1IntPart_add_alg1MatchPart [Fintype I] [Fintype S] [Fintype K]
    [DecidableEq S] [DecidableEq K] {x : S → K → ℝ} (hx : inst.IsFeasibleLP x)
    {M : Finset (S × K)} (hM : IsSSaturatingMatching x M) :
    inst.cpObj x ≤ inst.cpObj (alg1IntPart x) + inst.cpObj (alg1MatchPart x M) := by
  have hx₁ := inst.isFeasibleLP_alg1IntPart hx
  have hx₂ := inst.isFeasibleLP_alg1MatchPart hx hM.1
  rw [inst.cpObj_eq_lpObj_of_isIntegral hx₁ (isIntegral_alg1IntPart x),
    inst.cpObj_eq_lpObj_of_isIntegral hx₂ (isIntegral_alg1MatchPart x M)]
  change ∑ i, inst.profit i * (1 - ∏ j ∈ inst.coveringSubsets i, (1 - ∑ k, x j k)) ≤
    (∑ i, inst.profit i * min 1 (∑ j ∈ inst.coveringSubsets i, ∑ k, alg1IntPart x j k)) +
      ∑ i, inst.profit i * min 1 (∑ j ∈ inst.coveringSubsets i, ∑ k, alg1MatchPart x M j k)
  rw [← sum_add_distrib]
  refine sum_le_sum (fun i _ ↦ ?_)
  rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (inst.profit_nonneg i)
  have hsum₁_nonneg : 0 ≤ ∑ j ∈ inst.coveringSubsets i, ∑ k, alg1IntPart x j k :=
    sum_nonneg fun j _ ↦ hx₁.sum_nonneg j
  have hsum₂_nonneg : 0 ≤ ∑ j ∈ inst.coveringSubsets i, ∑ k, alg1MatchPart x M j k :=
    sum_nonneg fun j _ ↦ hx₂.sum_nonneg j
  have hprod_nonneg : 0 ≤ ∏ j ∈ inst.coveringSubsets i, (1 - ∑ k, x j k) :=
    prod_nonneg fun j _ ↦ hx.one_sub_sum_nonneg j
  by_cases hcov₁ : 1 ≤ ∑ j ∈ inst.coveringSubsets i, ∑ k, alg1IntPart x j k
  · rw [min_eq_left hcov₁]; linarith [le_min zero_le_one hsum₂_nonneg]
  · by_cases hcov₂ : 1 ≤ ∑ j ∈ inst.coveringSubsets i, ∑ k, alg1MatchPart x M j k
    · rw [min_eq_left hcov₂]; linarith [le_min zero_le_one hsum₁_nonneg]
    · push Not at hcov₁ hcov₂
      have hall0 : ∀ j ∈ inst.coveringSubsets i, ∑ k, x j k = 0 := fun j hj ↦ by
        have h1_0 : ∑ k, alg1IntPart x j k = 0 := (sum_eq_zero_or_one_of_isIntegral
            (isIntegral_alg1IntPart x) hx₁.sum_le_one j).resolve_right
            fun h1 ↦ by linarith [single_le_sum (fun j' _ ↦ hx₁.sum_nonneg j') hj]
        have h2_0 : ∑ k, alg1MatchPart x M j k = 0 := (sum_eq_zero_or_one_of_isIntegral
            (isIntegral_alg1MatchPart x M) hx₂.sum_le_one j).resolve_right
            fun h1 ↦ by linarith [single_le_sum (fun j' _ ↦ hx₂.sum_nonneg j') hj]
        have hle := sum_le_alg1IntPart_add_alg1MatchPart hx.nonneg hx.le_one hx.sum_le_one hM j
        rw [sum_add_distrib, h1_0, h2_0, add_zero] at hle
        exact le_antisymm hle (hx.sum_nonneg j)
      have hprod1 : ∏ j ∈ inst.coveringSubsets i, (1 - ∑ k, x j k) = 1 :=
        prod_eq_one fun j hj ↦ by rw [hall0 j hj, sub_zero]
      rw [hprod1, sub_self]
      linarith [le_min zero_le_one hsum₁_nonneg, le_min zero_le_one hsum₂_nonneg]
/-- The chain of approximation inequalities for Algorithm 1:
$\frac{1}{2}\left(1 - \frac{1}{e}\right) \mathrm{OPT}
\le \frac{1}{2}\left(1 - \frac{1}{e}\right) L(x^*) \le \frac{1}{2} F(x^*) \le \frac{1}{2} F(x)
\le \frac{1}{2}(F(x^1) + F(x^2)) = \frac{1}{2}(L(x^1) + L(x^2)) \le L(x_{\mathrm{ALG}})$. -/
theorem alg1_approx_chain [Fintype I] [Fintype S] [Fintype K] [DecidableEq I] [DecidableEq S]
    [DecidableEq K] {x_star x : S → K → ℝ} {M : Finset (S × K)} (hx_star : inst.IsFeasibleLP x_star)
    (hopt : ∀ x', inst.IsFeasibleLP x' → inst.lpObj x' ≤ inst.lpObj x_star)
    (hx : inst.IsFeasibleLP x) (hcp : inst.cpObj x_star ≤ inst.cpObj x)
    (hM : IsSSaturatingMatching x M) : (1 / 2 : ℝ) * (1 - (Real.exp 1)⁻¹) * inst.optMCPK ≤
      (1 / 2 : ℝ) * (1 - (Real.exp 1)⁻¹) * inst.lpObj x_star ∧
    (1 / 2 : ℝ) * (1 - (Real.exp 1)⁻¹) * inst.lpObj x_star ≤
      (1 / 2 : ℝ) * inst.cpObj x_star ∧
    (1 / 2 : ℝ) * inst.cpObj x_star ≤ (1 / 2 : ℝ) * inst.cpObj x ∧ (1 / 2 : ℝ) * inst.cpObj x ≤
      (1 / 2 : ℝ) * (inst.cpObj (alg1IntPart x) + inst.cpObj (alg1MatchPart x M)) ∧
    (1 / 2 : ℝ) * (inst.cpObj (alg1IntPart x) + inst.cpObj (alg1MatchPart x M)) =
      (1 / 2 : ℝ) * (inst.lpObj (alg1IntPart x) + inst.lpObj (alg1MatchPart x M)) ∧
    (1 / 2 : ℝ) * (inst.lpObj (alg1IntPart x) + inst.lpObj (alg1MatchPart x M)) ≤
      inst.lpObj (alg1Output inst x M) := by
  have he1 : 0 ≤ 1 - (Real.exp 1)⁻¹ :=
    sub_nonneg.mpr (by rw [← Real.exp_neg]; exact Real.exp_le_one_iff.mpr (by norm_num))
  have h1 : inst.optMCPK ≤ inst.lpObj x_star := inst.optMCPK_le_lpObj_of_isOptimal hopt
  have h2 : (1 - (Real.exp 1)⁻¹) * inst.lpObj x_star ≤ inst.cpObj x_star :=
    inst.one_sub_exp_neg_one_mul_lpObj_le_cpObj hx_star
  have h4 := inst.cpObj_le_cpObj_alg1IntPart_add_alg1MatchPart hx hM
  have h5_1 := inst.cpObj_eq_lpObj_of_isIntegral (inst.isFeasibleLP_alg1IntPart hx)
    (isIntegral_alg1IntPart x)
  have h5_2 := inst.cpObj_eq_lpObj_of_isIntegral (inst.isFeasibleLP_alg1MatchPart hx hM.1)
    (isIntegral_alg1MatchPart x M)
  have h6 := inst.lpObj_alg1Output_eq_max x M
  refine ⟨mul_le_mul_of_nonneg_left h1 (by positivity), by linarith, by linarith, by linarith,
    by rw [h5_1, h5_2], ?_⟩
  rw [h6]
  linarith [le_max_left (inst.lpObj (alg1IntPart x)) (inst.lpObj (alg1MatchPart x M)),
    le_max_right (inst.lpObj (alg1IntPart x)) (inst.lpObj (alg1MatchPart x M))]
/-- Algorithm 1 produces a feasible integral assignment for MCPK achieving at least
$\frac{1}{2}\left(1 - \frac{1}{e}\right) \mathrm{OPT}$. -/
theorem alg1_approx_optMCPK [Fintype I] [Fintype S] [Fintype K] [DecidableEq I] [DecidableEq S]
    [DecidableEq K] {x_star x : S → K → ℝ} {M : Finset (S × K)} (hx_star : inst.IsFeasibleLP x_star)
    (hopt : ∀ x', inst.IsFeasibleLP x' → inst.lpObj x' ≤ inst.lpObj x_star)
    (hx : inst.IsFeasibleLP x) (hcp : inst.cpObj x_star ≤ inst.cpObj x)
    (hM : IsSSaturatingMatching x M) :
    inst.IsFeasibleMCPKAssignment (lpToAssignment (alg1Output inst x M)) ∧
      (1 / 2 : ℝ) * (1 - (Real.exp 1)⁻¹) * inst.optMCPK ≤
        inst.assignmentProfit (lpToAssignment (alg1Output inst x M)) := by
  have hfeas := inst.isFeasibleLP_alg1Output hx hM.1
  have hint := isIntegral_alg1Output inst x M
  refine ⟨inst.isFeasibleMCPKAssignment_lpToAssignment hfeas hint, ?_⟩
  rw [inst.assignmentProfit_lpToAssignment hint hfeas.sum_le_one]
  rcases inst.alg1_approx_chain hx_star hopt hx hcp hM with ⟨h1, h2, h3, h4, h5, h6⟩
  linarith
/-- Every finite MCPK instance admits a feasible integral assignment achieving at least
$\frac{1}{2}\left(1 - \frac{1}{e}\right) \mathrm{OPT}_{\mathrm{MCPK}}$. -/
theorem exists_alg1_approx_optMCPK [Finite I] [Fintype S] [Fintype K] [DecidableEq I]
    [DecidableEq K] :
    ∃ σ : S → Option K, inst.IsFeasibleMCPKAssignment σ ∧
      (1 / 2 : ℝ) * (1 - Real.exp (-1)) * inst.optMCPK ≤ inst.assignmentProfit σ := by
  classical
  have := Fintype.ofFinite I
  rcases inst.exists_optimal_isFeasibleLP with ⟨x_star, hx_star, hopt⟩
  rcases inst.exists_hasBoundedSplitProperty_of_isFeasibleLP hx_star with
    ⟨x, hx, ⟨M, hM⟩, _, _, hcp⟩
  rcases inst.alg1_approx_optMCPK hx_star hopt hx hcp hM with ⟨hfeas, happrox⟩
  exact ⟨lpToAssignment (alg1Output inst x M), hfeas, by rwa [Real.exp_neg 1]⟩
end MCPKInstance
end Algorithm1
end Papers.arxiv_2012_04420
