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

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2012_14736.MaximizationBounds

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential Lower Bound for Maximization under Overestimation (`Theorem 6`)

This module formalizes Theorem 6 (`\label{theo:lwbound}`, lines 594–628) from Section 3
(`\label{sec:min2}`) of Fomin, Fraigniaud, and Golovach (`arXiv:2012.14736`), together with formal
counterexamples to the intermediate biased-cost inequalities on `G_k` and the Section 3 knapsack
instance:

- **Counterexample to `G_k` (`paperGkGraph`, `paperGk_counterexample`)**: in the paper's graph
  `G_k` with clique weights `w(x_i) = β^i` and `w(y_i) = 1`, for `k ≥ 2` and `β ≥ 2`, the
  maximum-weight element of `S_{k-1} = {x_{k-1}, y_k}` is `x_{k-1}` rather than `y_k`, so
  `maxBiasedCost` of `S_{k-1}` is `β^{k-1} + β ≤ β^k = maxBiasedCost({x_k})` (strictly less for
  `k ≥ 3` or `β > 2`), refuting the paper's claim `c_β(S_{k-1}) = 1 + β^k > β^k`.
- **Counterexample to the Knapsack remark (`paperKnapsackInstance`, `knapsackRemark_counterexample`,
  `paperKnapsack_cost_gt_of_four_le`)**: the Section 3 knapsack construction (lines 630–638)
  exhibits the same `argmax` inversion on `{2, 2k+1}` for `k ≥ 2` and `β ≥ 2`, and for `k ≥ 4`
  no `MaxCompletionPlanTrace` can return total value `k + 1`.
- **Theorem 6 (`LowerBoundDAGVertex`, `lowerBoundDAG`, `lowerBoundPolicy`,
  `exists_dag_overestimation_lower_bound`, `exists_maxProblem_overestimation_lower_bound_two`)**:
  for every integer bias `b ≥ 2` and target solution cost `c ≥ 2`, there exists a weighted DAG
  instance (the Kleinberg–Oren graph-theoretic model of Section 3) and a present-biased
  maximization policy returning an `s`-`t` path of cost `c` while `opt = b ^ (c - 1)`, achieving
  cost ratio `(1 / c) * b ^ (c - 1)`. For `c = 2`, `paperGkInstance 1 b` also realizes the bound
  on a downward-closed maximization problem (`MaxCompletionPlanTrace`).

## Main declarations

- `GkVertex`, `paperGkGraph`, `paperGkInstance`, `paperGkSk`, `paperGkSkPred`,
  `paperGk_counterexample`
- `knapsackSize`, `knapsackValue`, `paperKnapsackInstance`, `paperKnapsackSk`,
  `paperKnapsackSkPred`, `knapsackRemark_counterexample`, `paperKnapsack_cost_gt_of_four_le`,
  `paperKnapsack_trace_nonempty_of_four_le`, `paperKnapsack_trace_nonempty_four_two`
- `LowerBoundDAGVertex`, `lowerBoundSource`, `lowerBoundSink`, `lowerBoundDAG`,
  `lowerBoundPolicy`, `exists_dag_overestimation_lower_bound`,
  `exists_maxProblem_overestimation_lower_bound_two`

## Source correspondence

From `Procrastination-arxiv.tex`, Section 3 (`\label{sec:min2}`,
lines 594–638):

- Construction `G_k` (lines 599–626): `GkVertex`, `paperGkGraph`, `paperGkInstance`, `paperGkSk`,
  `paperGkSkPred`, `paperGk_counterexample`.
- Knapsack remark (lines 630–638): `knapsackSize`, `knapsackValue`, `paperKnapsackInstance`,
  `paperKnapsackSk`, `paperKnapsackSkPred`, `knapsackRemark_counterexample`,
  `paperKnapsack_cost_gt_of_four_le`.
- Theorem 6 (`\label{theo:lwbound}`, lines 594–628): `LowerBoundDAGVertex`, `lowerBoundDAG`,
  `lowerBoundPolicy`, `exists_dag_overestimation_lower_bound`,
  `exists_maxProblem_overestimation_lower_bound_two`.

## Formalization notes

In Theorem 6 (`\label{theo:lwbound}`, lines 622–625) and the subsequent knapsack remark (lines
630–638), the proof evaluates the maximization biased cost of `S_{k-1}` as `1 + β^k > β^k`. Since
`w(x_{k-1}) = β^{k-1} > 1` for `k ≥ 2` and `β ≥ 2`, the heavier item attains the maximum weight
in `S_{k-1}`, giving `maxBiasedCost` equal to `β^{k-1} + β ≤ β^k` (`paperGk_counterexample`,
`knapsackRemark_counterexample`); indeed, by `maxPlan_overestimation_opt_le_mul_bias`, every
`MaxCompletionPlanTrace` satisfies `opt ≤ β * cost`, ruling out `k + 1` cost for `k ≥ 4`
(`paperKnapsack_cost_gt_of_four_le`). Using `lowerBoundDAG` in the Kleinberg–Oren DAG model of
Section 3 (and `paperGkInstance 1 b` for `c = 2`) restores the claimed trajectory and proves
Theorem 6 (`exists_dag_overestimation_lower_bound`).
-/

public section

namespace Papers.arxiv_2012_14736

section PaperGkCounterexample

/-- Vertex set of the paper's graph `G_k`: `Sum.inl i` represents `x_i` (`0 ≤ i ≤ k`) and
`Sum.inr i` represents `y_{i+1}` (`0 ≤ i < k`). -/
abbrev GkVertex (k : ℕ) : Type :=
  Fin (k + 1) ⊕ Fin k

/-- The paper's graph `G_k` (Section 3, lines 599–604): `{x_0, ..., x_k}` is a clique,
`{y_1, ..., y_k}` is independent, and `y_{i+1}` is adjacent to `x_j` iff `i + 1 ≤ j`. -/
def paperGkGraph (k : ℕ) : SimpleGraph (GkVertex k) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inr i, Sum.inl j => (i : ℕ) + 1 ≤ (j : ℕ)
    | Sum.inl j, Sum.inr i => (i : ℕ) + 1 ≤ (j : ℕ)
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v ↦ by cases u <;> cases v <;> simp [ne_comm]⟩
  loopless := ⟨fun u ↦ by cases u <;> simp⟩

private instance instDecidableRelPaperGkAdj (k : ℕ) :
    DecidableRel (paperGkGraph k).Adj := fun u v ↦ by
  cases u <;> cases v <;> dsimp [paperGkGraph] <;> infer_instance

/-- Maximum independent set maximization instance on `paperGkGraph k` with weights `w(x_i) = β^i`
and `w(y_i) = 1` (lines 605–606). -/
def paperGkInstance (k : ℕ) (β : ℝ) (hβ : 0 ≤ β) :
    MaximizationProblem (GkVertex k) where
  ground := Finset.univ
  feasible := Finset.univ.powerset.filter fun S ↦
    (paperGkGraph k).IsIndepSet (S : Set (GkVertex k))
  subset_ground := fun _ _ ↦ Finset.subset_univ _
  weight := fun u ↦ match u with
    | Sum.inl i => β ^ (i : ℕ)
    | Sum.inr _ => 1
  weight_nonneg := by
    intro u _
    cases u with
    | inl i => exact pow_nonneg hβ _
    | inr _ => exact zero_le_one
  empty_feasible := by
    rw [Finset.mem_filter]
    exact ⟨Finset.empty_mem_powerset _, by simp⟩
  downward_closed := by
    intro S hS S' hS'S
    rw [Finset.mem_filter] at hS ⊢
    exact ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      hS.2.mono (Finset.coe_subset.mpr hS'S)⟩

private lemma mem_paperGkInstance_feasible {k : ℕ} {β : ℝ} {hβ : 0 ≤ β}
    {S : Finset (GkVertex k)} :
    S ∈ (paperGkInstance k β hβ).feasible ↔
      (paperGkGraph k).IsIndepSet (S : Set (GkVertex k)) := by
  change S ∈ Finset.univ.powerset.filter _ ↔ _
  simp

private lemma paperGkInstance_weight_inl (k : ℕ) (β : ℝ) (hβ : 0 ≤ β) (i : Fin (k + 1)) :
    (paperGkInstance k β hβ).weight (Sum.inl i) = β ^ (i : ℕ) := rfl

private lemma paperGkInstance_weight_inr (k : ℕ) (β : ℝ) (hβ : 0 ≤ β) (i : Fin k) :
    (paperGkInstance k β hβ).weight (Sum.inr i) = 1 := rfl

/-- Candidate set `S_k = {x_k}` in `G_k` (line 620). -/
def paperGkSk (k : ℕ) : Finset (GkVertex k) :=
  {Sum.inl (Fin.last k)}

/-- Candidate set `S_{k-1} = {x_{k-1}, y_k}` in `G_k` for `k ≥ 2` (lines 618, 622). -/
def paperGkSkPred (k : ℕ) (hk : 2 ≤ k) : Finset (GkVertex k) :=
  {Sum.inl ⟨k - 1, by omega⟩, Sum.inr ⟨k - 1, by omega⟩}

/-- **Counterexample to the `G_k` biased-cost inequality** (`\label{theo:lwbound}`, lines 622–625):
for every `k ≥ 2` and `β ≥ 2`, both `S_k = {x_k}` and `S_{k-1} = {x_{k-1}, y_k}` are independent
sets in `G_k`, `maxBiasedCost` of `S_{k-1}` equals `β ^ (k - 1) + β`, and
`maxBiasedCost(S_{k-1}) ≤ maxBiasedCost(S_k)` (with strict inequality whenever `3 ≤ k` or `2 < β`),
refuting the paper's claim `c_β(S_{k-1}) = 1 + β^k > β^k`. -/
theorem paperGk_counterexample {k : ℕ} (hk : 2 ≤ k) {β : ℝ} (hβ : 2 ≤ β) :
    let I := paperGkInstance k β (by linarith)
    paperGkSk k ∈ I.feasible ∧
    paperGkSkPred k hk ∈ I.feasible ∧
    maxBiasedCost I.toOptInstance β (paperGkSk k) = β ^ k ∧
    maxBiasedCost I.toOptInstance β (paperGkSkPred k hk) = β ^ (k - 1) + β ∧
    maxBiasedCost I.toOptInstance β (paperGkSkPred k hk) ≤
      maxBiasedCost I.toOptInstance β (paperGkSk k) ∧
    (3 ≤ k ∨ 2 < β →
      maxBiasedCost I.toOptInstance β (paperGkSkPred k hk) <
        maxBiasedCost I.toOptInstance β (paperGkSk k)) := by
  intro I
  have hSk_feas : paperGkSk k ∈ I.feasible := by
    rw [paperGkSk, mem_paperGkInstance_feasible]
    simp
  have hSkPred_feas : paperGkSkPred k hk ∈ I.feasible := by
    rw [paperGkSkPred, mem_paperGkInstance_feasible]
    intro u hu v hv huv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (huv rfl).elim
    · simp [paperGkGraph]
    · simp [paperGkGraph]
    · exact (huv rfl).elim
  have hSk_bias : maxBiasedCost I.toOptInstance β (paperGkSk k) = β ^ k := by
    rw [paperGkSk, maxBiasedCost_singleton]
    rw [paperGkInstance_weight_inl, Fin.val_last]
  have hβ1 : 1 ≤ β := by linarith
  have hpow_ge_beta : β ≤ β ^ (k - 1) := by
    calc
      β = β ^ 1 := (pow_one β).symm
      _ ≤ β ^ (k - 1) := pow_le_pow_right₀ hβ1 (by omega)
  have hne_pair :
      (Sum.inl ⟨k - 1, by omega⟩ : GkVertex k) ≠ Sum.inr ⟨k - 1, by omega⟩ := by
    simp
  have hSkPred_bias :
      maxBiasedCost I.toOptInstance β (paperGkSkPred k hk) = β ^ (k - 1) + β := by
    rw [paperGkSkPred, maxBiasedCost_of_isMax I.toOptInstance β (Finset.mem_insert_self _ _) (by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact le_rfl
      · change I.weight (Sum.inr ⟨k - 1, by omega⟩) ≤ I.weight (Sum.inl ⟨k - 1, by omega⟩)
        rw [paperGkInstance_weight_inr, paperGkInstance_weight_inl]
        linarith)]
    rw [Finset.erase_insert (Finset.notMem_singleton.mpr hne_pair), cost_singleton]
    change I.weight (Sum.inl ⟨k - 1, by omega⟩) + β * I.weight (Sum.inr ⟨k - 1, by omega⟩) = _
    rw [paperGkInstance_weight_inl, paperGkInstance_weight_inr]
    ring
  have hpow_split : β ^ k = β * β ^ (k - 1) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq, pow_succ']
  have hle : β ^ (k - 1) + β ≤ β ^ k := by
    rw [hpow_split]
    have h1 : 1 ≤ β ^ (k - 1) := one_le_pow₀ hβ1
    nlinarith
  refine ⟨hSk_feas, hSkPred_feas, hSk_bias, hSkPred_bias, by linarith, fun hstrict ↦ ?_⟩
  rw [hSkPred_bias, hSk_bias, hpow_split]
  rcases hstrict with hk3 | hβ2
  · have hpow_gt : β < β ^ (k - 1) := by
      calc
        β = β ^ 1 := (pow_one β).symm
        _ < β ^ (k - 1) := pow_lt_pow_right₀ (by linarith) (by omega)
    nlinarith
  · have h1 : 1 ≤ β ^ (k - 1) := one_le_pow₀ hβ1
    nlinarith

end PaperGkCounterexample

section LowerBoundConstruction

/-- Vertex set of the `c`-step Kleinberg–Oren DAG construction (`\label{theo:lwbound}`) for
`c ≥ 2`: `some j` (`0 ≤ j < c`) represents state `v_j` (corresponding to residual graph `G_{c-1-j}`)
and `none` is the target sink `t`. -/
abbrev LowerBoundDAGVertex (c : ℕ) : Type :=
  Option (Fin c)

/-- Initial source vertex `v_0` in `LowerBoundDAGVertex c` (`c ≥ 2`). -/
def lowerBoundSource (c : ℕ) (hc : 2 ≤ c) : LowerBoundDAGVertex c :=
  some ⟨0, by omega⟩

/-- Target sink vertex `t` in `LowerBoundDAGVertex c`. -/
def lowerBoundSink (c : ℕ) : LowerBoundDAGVertex c :=
  none

private def lowerBoundDigraph (c : ℕ) : Digraph (LowerBoundDAGVertex c) where
  Adj u v := match u, v with
    | some i, some j => (j : ℕ) = (i : ℕ) + 1
    | some _, none => True
    | none, _ => False

private def lowerBoundRank {c : ℕ} : LowerBoundDAGVertex c → ℕ
  | some i => (i : ℕ)
  | none => c

private lemma lowerBoundRank_lt_of_adj {c : ℕ} {u v : LowerBoundDAGVertex c}
    (h : (lowerBoundDigraph c).Adj u v) : lowerBoundRank v > lowerBoundRank u := by
  cases u with
  | none => cases h
  | some i =>
    cases v with
    | none => exact i.isLt
    | some j =>
      change (j : ℕ) = (i : ℕ) + 1 at h
      dsimp only [lowerBoundRank]
      omega

private lemma lowerBoundDigraph_isAcyclic (c : ℕ) : (lowerBoundDigraph c).IsAcyclic := by
  intro v htrans
  have hlt : ∀ {u w : LowerBoundDAGVertex c},
      Relation.TransGen (lowerBoundDigraph c).Adj u w → lowerBoundRank u < lowerBoundRank w := by
    intro u w h
    induction h with
    | single hadj => exact lowerBoundRank_lt_of_adj hadj
    | tail _ hadj ih => exact lt_trans ih (lowerBoundRank_lt_of_adj hadj)
  exact Nat.lt_irrefl _ (hlt htrans)

/-- Weighted DAG instance `D(c, b)` (`b ≥ 2`, `c ≥ 2`) realizing Theorem 6 (`\label{theo:lwbound}`)
in the Kleinberg–Oren graph-theoretic model of Section 3: from each `v_j` (`0 ≤ j < c`), a
direct edge `v_j → t` has weight `b ^ (c - 1 - j)` while a step edge `v_j → v_{j+1}` (for
`j + 1 < c`) has weight `1`. -/
noncomputable def lowerBoundDAG (b c : ℕ) :
    WeightedDAG (LowerBoundDAGVertex c) where
  digraph := lowerBoundDigraph c
  acyclic := lowerBoundDigraph_isAcyclic c
  weight u v := match u, v with
    | some _, some _ => 1
    | some i, none => ((b ^ (c - 1 - (i : ℕ)) : ℕ) : ℝ)
    | none, _ => 0
  weight_nonneg := by
    intro u v hadj
    cases u with
    | none => cases hadj
    | some i =>
      cases v with
      | none => exact Nat.cast_nonneg _
      | some _ => exact zero_le_one
  sink := lowerBoundSink c
  isSink_sink := fun _ h ↦ h

private lemma lowerBoundDAG_some_ne_sink (b c : ℕ) (j : Fin c) :
    (some j : LowerBoundDAGVertex c) ≠ (lowerBoundDAG b c).sink := by
  simp [lowerBoundDAG, lowerBoundSink]

private lemma lowerBoundDAG_reachesSink (b c : ℕ) (j : Fin c) :
    (lowerBoundDAG b c).ReachesSink (some j) :=
  (lowerBoundDAG b c).reachesSink_of_adj (v := (lowerBoundDAG b c).sink) trivial
    (lowerBoundDAG b c).reachesSink_sink

private lemma lowerBoundDAG_dagMaxCost_some {c b : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c) :
    ∀ (d : ℕ) (j : Fin c), c - 1 - (j : ℕ) = d →
      dagMaxCost (lowerBoundDAG b c) (some j) = ((b ^ d : ℕ) : ℝ) := by
  intro d
  induction d with
  | zero =>
    intro j hd
    have hj_eq : (j : ℕ) = c - 1 := by have := j.isLt; omega
    obtain ⟨y, hadj, hyr, hstep⟩ :=
      exists_step_dagMaxCost (lowerBoundDAG b c) (lowerBoundDAG_reachesSink b c j)
        (lowerBoundDAG_some_ne_sink b c j)
    cases y with
    | none =>
      rw [hstep]
      change (lowerBoundDAG b c).weight (some j) none +
        dagMaxCost (lowerBoundDAG b c) (lowerBoundDAG b c).sink = ((b ^ 0 : ℕ) : ℝ)
      rw [dagMaxCost_sink, add_zero]
      change ((b ^ (c - 1 - (j : ℕ)) : ℕ) : ℝ) = ((b ^ 0 : ℕ) : ℝ)
      rw [hd]
    | some j' =>
      change (j' : ℕ) = (j : ℕ) + 1 at hadj
      have := j'.isLt
      omega
  | succ d ih =>
    intro j hd
    have hj_lt : (j : ℕ) < c - 1 := by have := j.isLt; omega
    let jNext : Fin c := ⟨(j : ℕ) + 1, by omega⟩
    have hd_next : c - 1 - (jNext : ℕ) = d := by
      dsimp only [jNext, Fin.val_mk]
      omega
    have hih_next := ih jNext hd_next
    apply le_antisymm
    · obtain ⟨y, hadj, _, hstep⟩ :=
        exists_step_dagMaxCost (lowerBoundDAG b c) (lowerBoundDAG_reachesSink b c j)
          (lowerBoundDAG_some_ne_sink b c j)
      rw [hstep]
      cases y with
      | none =>
        change (lowerBoundDAG b c).weight (some j) none +
          dagMaxCost (lowerBoundDAG b c) (lowerBoundDAG b c).sink ≤ ((b ^ (d + 1) : ℕ) : ℝ)
        rw [dagMaxCost_sink, add_zero]
        change ((b ^ (c - 1 - (j : ℕ)) : ℕ) : ℝ) ≤ ((b ^ (d + 1) : ℕ) : ℝ)
        rw [hd]
      | some j' =>
        change (j' : ℕ) = (j : ℕ) + 1 at hadj
        have hj'_eq : j' = jNext := Fin.ext hadj
        rw [hj'_eq, hih_next]
        change (1 : ℝ) + ((b ^ d : ℕ) : ℝ) ≤ ((b ^ (d + 1) : ℕ) : ℝ)
        have h1 : 1 ≤ b ^ d := Nat.one_le_pow d b (by omega)
        have h2 : 2 * b ^ d ≤ b * b ^ d := Nat.mul_le_mul_right _ hb
        have hnat : 1 + b ^ d ≤ b ^ (d + 1) := by
          rw [pow_succ']
          omega
        exact_mod_cast hnat
    · have hadj_none : (lowerBoundDAG b c).digraph.Adj (some j) none := trivial
      have hreach_none : (lowerBoundDAG b c).ReachesSink none :=
        (lowerBoundDAG b c).reachesSink_sink
      have hle := step_le_dagMaxCost (lowerBoundDAG b c) hadj_none hreach_none
      change (lowerBoundDAG b c).weight (some j) none +
        dagMaxCost (lowerBoundDAG b c) (lowerBoundDAG b c).sink ≤ _ at hle
      rw [dagMaxCost_sink, add_zero] at hle
      change ((b ^ (c - 1 - (j : ℕ)) : ℕ) : ℝ) ≤ _ at hle
      rwa [hd] at hle

/-- Present-biased maximization policy on `lowerBoundDAG b c` with bias `b`: at each `v_j`
with `j + 1 < c`, the agent prefers stepping to `v_{j+1}` (`1 + b ^ (c - j) > b ^ (c - 1 - j)`),
and at `v_{c-1}` steps to `t`. -/
noncomputable def lowerBoundPolicy {c b : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c) :
    DAGBiasedMaxPolicy (lowerBoundDAG b c) (b : ℝ) where
  next u := match u with
    | some j => if h : (j : ℕ) + 1 < c then some ⟨(j : ℕ) + 1, h⟩ else none
    | none => none
  adj_next := by
    intro v _ hne
    cases v with
    | none => exact (hne rfl).elim
    | some j =>
      dsimp only
      split_ifs with h
      · rfl
      · trivial
  reaches_next := by
    intro v _ hne
    cases v with
    | none => exact (hne rfl).elim
    | some j =>
      dsimp only
      split_ifs with h
      · exact lowerBoundDAG_reachesSink b c _
      · exact (lowerBoundDAG b c).reachesSink_sink
  isMax_next := by
    intro v _ hne x hadj _
    cases v with
    | none => exact (hne rfl).elim
    | some j =>
      dsimp only
      split_ifs with h
      · let jNext : Fin c := ⟨(j : ℕ) + 1, h⟩
        have hd_next : c - 1 - (jNext : ℕ) = c - 2 - (j : ℕ) := by
          dsimp only [jNext, Fin.val_mk]
          omega
        have hmax_next := lowerBoundDAG_dagMaxCost_some hb hc (c - 2 - (j : ℕ)) jNext hd_next
        have hval_next :
            (lowerBoundDAG b c).weight (some j) (some jNext) +
              (b : ℝ) * dagMaxCost (lowerBoundDAG b c) (some jNext) =
              1 + ((b ^ (c - 1 - (j : ℕ)) : ℕ) : ℝ) := by
          rw [hmax_next]
          change (1 : ℝ) + (b : ℝ) * ((b ^ (c - 2 - (j : ℕ)) : ℕ) : ℝ) = _
          have hexp : c - 1 - (j : ℕ) = (c - 2 - (j : ℕ)) + 1 := by omega
          conv_rhs => rw [hexp, pow_succ']
          push_cast
          ring
        change _ ≤ (lowerBoundDAG b c).weight (some j) (some jNext) +
          (b : ℝ) * dagMaxCost (lowerBoundDAG b c) (some jNext)
        rw [hval_next]
        cases x with
        | none =>
          change (lowerBoundDAG b c).weight (some j) none +
            (b : ℝ) * dagMaxCost (lowerBoundDAG b c) (lowerBoundDAG b c).sink ≤ _
          rw [dagMaxCost_sink, mul_zero, add_zero]
          change ((b ^ (c - 1 - (j : ℕ)) : ℕ) : ℝ) ≤ 1 + ((b ^ (c - 1 - (j : ℕ)) : ℕ) : ℝ)
          linarith
        | some j' =>
          change (j' : ℕ) = (j : ℕ) + 1 at hadj
          have hj'_eq : j' = jNext := Fin.ext hadj
          rw [hj'_eq, hval_next]
      · cases x with
        | none => exact le_rfl
        | some j' =>
          change (j' : ℕ) = (j : ℕ) + 1 at hadj
          omega

private lemma lowerBoundDAG_biasedPathCost_some {c b : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c) :
    ∀ (d : ℕ) (j : Fin c), c - 1 - (j : ℕ) = d →
      dagBiasedPathCost (lowerBoundDAG b c) (lowerBoundPolicy hb hc).next (some j) =
        ((d + 1 : ℕ) : ℝ) := by
  intro d
  induction d with
  | zero =>
    intro j hd
    have hj_eq : (j : ℕ) = c - 1 := by have := j.isLt; omega
    have hnot_lt : ¬ ((j : ℕ) + 1 < c) := by omega
    have hnext : (lowerBoundPolicy hb hc).next (some j) = none := by
      simp [lowerBoundPolicy, hnot_lt]
    rw [dagBiasedPathCost_step (lowerBoundDAG b c) _ (lowerBoundDAG_reachesSink b c j)
      (lowerBoundDAG_some_ne_sink b c j) ((lowerBoundPolicy hb hc).adj_next (some j)
        (lowerBoundDAG_reachesSink b c j) (lowerBoundDAG_some_ne_sink b c j)), hnext]
    have hw : (lowerBoundDAG b c).weight (some j) none = 1 := by
      change ((b ^ (c - 1 - (j : ℕ)) : ℕ) : ℝ) = 1
      rw [hd, pow_zero, Nat.cast_one]
    have hsink_cost :
        dagBiasedPathCost (lowerBoundDAG b c) (lowerBoundPolicy hb hc).next none = 0 :=
      dagBiasedPathCost_sink (lowerBoundDAG b c) _
    rw [hw, hsink_cost, add_zero, Nat.cast_one]
  | succ d ih =>
    intro j hd
    have hj_lt : (j : ℕ) + 1 < c := by have := j.isLt; omega
    let jNext : Fin c := ⟨(j : ℕ) + 1, hj_lt⟩
    have hnext : (lowerBoundPolicy hb hc).next (some j) = some jNext := by
      simp [lowerBoundPolicy, hj_lt, jNext]
    have hd_next : c - 1 - (jNext : ℕ) = d := by
      dsimp only [jNext, Fin.val_mk]
      omega
    rw [dagBiasedPathCost_step (lowerBoundDAG b c) _ (lowerBoundDAG_reachesSink b c j)
      (lowerBoundDAG_some_ne_sink b c j) ((lowerBoundPolicy hb hc).adj_next (some j)
        (lowerBoundDAG_reachesSink b c j) (lowerBoundDAG_some_ne_sink b c j)), hnext,
      ih jNext hd_next]
    change (1 : ℝ) + ((d + 1 : ℕ) : ℝ) = ((d + 1 + 1 : ℕ) : ℝ)
    push_cast
    ring

/-- **Theorem 6** (`\label{theo:lwbound}`, lines 594–628): for every integer bias `b ≥ 2` and
target solution cost `c ≥ 2`, there exists a weighted DAG instance (the Kleinberg–Oren
graph-theoretic model of Section 3) and a present-biased maximization policy returning an `s`-`t`
path of cost `c` while `opt = b ^ (c - 1)`, achieving cost ratio `(1 / c) * b ^ (c - 1)`. -/
theorem exists_dag_overestimation_lower_bound {b c : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c) :
    ∃ (V : Type) (_ : Fintype V) (G : WeightedDAG V) (pol : DAGBiasedMaxPolicy G (b : ℝ))
      (s : V),
      G.ReachesSink s ∧
      dagBiasedPathCost G pol.next s = (c : ℝ) ∧
      dagMaxCost G s = ((b : ℝ) ^ (c - 1)) ∧
      dagMaxCost G s / dagBiasedPathCost G pol.next s =
        (1 / (c : ℝ)) * ((b : ℝ) ^ (c - 1)) := by
  let G := lowerBoundDAG b c
  let pol := lowerBoundPolicy hb hc
  let s := lowerBoundSource c hc
  have hreach : G.ReachesSink s := lowerBoundDAG_reachesSink b c ⟨0, by omega⟩
  have hbiased : dagBiasedPathCost G pol.next s = (c : ℝ) := by
    have h := lowerBoundDAG_biasedPathCost_some hb hc (c - 1) ⟨0, by omega⟩ (by simp)
    have hc_eq : c - 1 + 1 = c := by omega
    rw [hc_eq] at h
    exact h
  have hopt : dagMaxCost G s = ((b : ℝ) ^ (c - 1)) := by
    have h := lowerBoundDAG_dagMaxCost_some hb hc (c - 1) ⟨0, by omega⟩ (by simp)
    dsimp only [G, s, lowerBoundSource]
    simpa using h
  have hratio : dagMaxCost G s / dagBiasedPathCost G pol.next s =
      (1 / (c : ℝ)) * ((b : ℝ) ^ (c - 1)) := by
    rw [hopt, hbiased, one_div, div_eq_inv_mul]
  exact ⟨LowerBoundDAGVertex c, inferInstance, G, pol, s, hreach, hbiased, hopt, hratio⟩

/-- Downward-closed maximization witness for Theorem 6 (`\label{theo:lwbound}`) at `c = 2` via
`paperGkInstance 1 b`. -/
theorem exists_maxProblem_overestimation_lower_bound_two {b : ℕ} (hb : 2 ≤ b) :
    ∃ (V : Type) (_ : DecidableEq V) (I : MaximizationProblem V)
      (tr : MaxCompletionPlanTrace I (b : ℝ)),
      cost I.toOptInstance tr.solution = (2 : ℝ) ∧
      optMax I.toOptInstance = ((b : ℝ) ^ (2 - 1)) ∧
      optMax I.toOptInstance / cost I.toOptInstance tr.solution =
        (1 / (2 : ℝ)) * ((b : ℝ) ^ (2 - 1)) := by
  let I := paperGkInstance 1 (b : ℝ) (by positivity)
  have hb_real : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  let x₀ : GkVertex 1 := Sum.inl 0
  let x₁ : GkVertex 1 := Sum.inl 1
  let y₁ : GkVertex 1 := Sum.inr 0
  have hx₀_ne_y₁ : x₀ ≠ y₁ := by decide
  have hy₁_ne_x₀ : y₁ ≠ x₀ := by decide
  have hopt_eq : optMax I.toOptInstance = (b : ℝ) := by
    apply le_antisymm
    · obtain ⟨S, hS, hSeq⟩ := exists_optMax I.toOptInstance ⟨∅, I.empty_feasible⟩
      rw [← hSeq]
      rw [mem_paperGkInstance_feasible] at hS
      by_cases hx₁ : x₁ ∈ S
      · have hS_eq : S = {x₁} := by
          ext u
          refine ⟨fun hu ↦ ?_, fun hu ↦ Finset.mem_singleton.mp hu ▸ hx₁⟩
          rcases u with i | j
          · fin_cases i
            · exfalso
              exact hS hx₁ hu (by decide) (by simp [paperGkGraph, x₁])
            · exact Finset.mem_singleton.mpr rfl
          · fin_cases j
            exfalso
            exact hS hx₁ hu (by decide) (by simp [paperGkGraph, x₁])
        rw [hS_eq, cost_singleton]
        change I.weight x₁ ≤ (b : ℝ)
        simp [I, paperGkInstance, x₁]
      · have hsub : S ⊆ {x₀, y₁} := by
          intro u hu
          rcases u with i | j
          · fin_cases i
            · exact Finset.mem_insert_self _ _
            · exact (hx₁ hu).elim
          · fin_cases j
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        calc
          cost I.toOptInstance S ≤ cost I.toOptInstance {x₀, y₁} :=
            cost_le_cost_of_subset I.toOptInstance (Finset.subset_univ _) hsub
          _ = I.weight x₀ + I.weight y₁ := by
            simp only [cost_def]
            rw [Finset.sum_pair hx₀_ne_y₁]
          _ = 1 + 1 := by simp [I, paperGkInstance, x₀, y₁]
          _ ≤ (b : ℝ) := by linarith
    · have hx₁_feas : ({x₁} : Finset (GkVertex 1)) ∈ I.feasible := by
        rw [mem_paperGkInstance_feasible]; simp
      calc
        (b : ℝ) = cost I.toOptInstance {x₁} := by
          rw [cost_singleton]; simp [I, paperGkInstance, x₁]
        _ ≤ optMax I.toOptInstance := cost_le_optMax I.toOptInstance hx₁_feas
  let elemFn : Fin 2 → GkVertex 1 := fun j ↦ if (j : ℕ) = 0 then y₁ else x₀
  let candFn : Fin 2 → Finset (GkVertex 1) := fun j ↦ if (j : ℕ) = 0 then {y₁, x₀} else {x₀}
  have hcand0_feas : ({y₁, x₀} : Finset (GkVertex 1)) ∈ I.feasible := by
    rw [mem_paperGkInstance_feasible]
    intro u hu v hv huv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [paperGkGraph, x₀, y₁] at huv ⊢
  have hcand0_bias :
      maxBiasedCost (I.toOptInstance.deleteSet ∅) (b : ℝ) {y₁, x₀} = 1 + (b : ℝ) := by
    rw [maxBiasedCost_of_isMax _ (b : ℝ) (Finset.mem_insert_self _ _) (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [I, paperGkInstance, x₀, y₁])]
    rw [Finset.erase_insert (Finset.notMem_singleton.mpr hy₁_ne_x₀), cost_singleton]
    simp [I, paperGkInstance, x₀, y₁]
  let tr : MaxCompletionPlanTrace I (b : ℝ) :=
    { steps := 2
      elem := elemFn
      cand := candFn
      cand_sub_sdiff := by
        intro j
        fin_cases j
        · simp [candFn, I, paperGkInstance]
        · intro z hz
          simp only [candFn, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hz
          subst hz
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
          rcases Finset.mem_image.mp hmem with ⟨i, hi, hEq⟩
          fin_cases i
          · simp [elemFn, x₀, y₁] at hEq
          · simp at hi
      cand_union_feasible := by
        intro j
        fin_cases j
        · convert hcand0_feas using 1; ext z; simp [candFn]
        · convert hcand0_feas using 1
          ext z
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_insert, Finset.mem_singleton, candFn, one_ne_zero, ↓reduceIte]
          constructor
          · rintro (⟨i, hi, rfl⟩ | rfl)
            · fin_cases i
              · exact Or.inl rfl
              · simp at hi
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact Or.inl ⟨0, by decide, rfl⟩
            · exact Or.inr rfl
      cand_nonempty := by
        intro j
        fin_cases j <;> simp [candFn]
      cand_opt := by
        intro j D T hTsub hTfeas
        fin_cases j
        · have hD : D = ∅ := by ext z; simp [D]
          rw [hD]
          change maxBiasedCost (I.toOptInstance.deleteSet ∅) (b : ℝ) T ≤
            maxBiasedCost (I.toOptInstance.deleteSet ∅) (b : ℝ) {y₁, x₀}
          rw [hcand0_bias]
          rw [hD, mem_paperGkInstance_feasible] at hTfeas
          by_cases hx₁ : x₁ ∈ T
          · have hT_eq : T = {x₁} := by
              ext u
              refine ⟨fun hu ↦ ?_, fun hu ↦ Finset.mem_singleton.mp hu ▸ hx₁⟩
              rcases u with i | j
              · fin_cases i
                · exfalso
                  exact hTfeas (Finset.mem_union_right _ hx₁) (Finset.mem_union_right _ hu)
                    (by decide) (by simp [paperGkGraph, x₁])
                · exact Finset.mem_singleton.mpr rfl
              · fin_cases j
                exfalso
                exact hTfeas (Finset.mem_union_right _ hx₁) (Finset.mem_union_right _ hu)
                  (by decide) (by simp [paperGkGraph, x₁])
            rw [hT_eq, maxBiasedCost_singleton]
            change I.weight x₁ ≤ 1 + (b : ℝ)
            simp only [I, paperGkInstance, x₁, Fin.val_one, pow_one]
            linarith
          · by_cases hT_ne : T.Nonempty
            · have hT_sub : T ⊆ {y₁, x₀} := by
                intro u hu
                rcases u with i | j
                · fin_cases i
                  · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                  · exact (hx₁ hu).elim
                · fin_cases j
                  exact Finset.mem_insert_self _ _
              by_cases hy₁ : y₁ ∈ T
              · rw [maxBiasedCost_of_isMax _ (b : ℝ) hy₁ (by
                  intro z hz
                  have hz' := hT_sub hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
                  rcases hz' with rfl | rfl <;> simp [I, paperGkInstance, x₀, y₁])]
                have her_sub : T.erase y₁ ⊆ {x₀} := by
                  intro z hz
                  have hz' := hT_sub (Finset.mem_of_mem_erase hz)
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
                  rcases hz' with rfl | rfl
                  · exact ((Finset.ne_of_mem_erase hz) rfl).elim
                  · exact Finset.mem_singleton_self _
                have hcost_er : cost (I.toOptInstance.deleteSet ∅) (T.erase y₁) ≤ 1 := by
                  calc
                    cost (I.toOptInstance.deleteSet ∅) (T.erase y₁) ≤
                        cost (I.toOptInstance.deleteSet ∅) {x₀} :=
                      cost_le_cost_of_subset _ (Finset.subset_univ _) her_sub
                    _ = 1 := by rw [cost_singleton]; simp [I, paperGkInstance, x₀]
                have hw_y₁ : (I.toOptInstance.deleteSet ∅).weight y₁ = 1 := by
                  simp [I, paperGkInstance, y₁]
                rw [hw_y₁]
                nlinarith
              · have hT_eq : T = {x₀} := by
                  ext u
                  refine ⟨fun hu ↦ ?_, fun hu ↦ Finset.mem_singleton.mp hu ▸ (by
                    rcases hT_ne with ⟨v, hv⟩
                    have hv' := hT_sub hv
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
                    rcases hv' with rfl | rfl
                    · exact (hy₁ hv).elim
                    · exact hv)⟩
                  have hu' := hT_sub hu
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
                  rcases hu' with rfl | rfl
                  · exact (hy₁ hu).elim
                  · exact Finset.mem_singleton_self _
                rw [hT_eq, maxBiasedCost_singleton]
                have hw_x₀ : (I.toOptInstance.deleteSet ∅).weight x₀ = 1 := by
                  simp [I, paperGkInstance, x₀]
                rw [hw_x₀]
                linarith
            · rw [Finset.not_nonempty_iff_eq_empty] at hT_ne
              rw [hT_ne, maxBiasedCost_empty]
              linarith
        · have hD : D = {y₁} := by
            ext z
            simp only [D, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton]
            constructor
            · rintro ⟨i, hi, rfl⟩
              fin_cases i
              · rfl
              · simp at hi
            · rintro rfl
              exact ⟨0, by decide, rfl⟩
          rw [hD]
          change maxBiasedCost (I.toOptInstance.deleteSet {y₁}) (b : ℝ) T ≤
            maxBiasedCost (I.toOptInstance.deleteSet {y₁}) (b : ℝ) {x₀}
          rw [maxBiasedCost_singleton]
          have hw_x₀ : (I.toOptInstance.deleteSet {y₁}).weight x₀ = 1 := by
            simp [I, paperGkInstance, x₀]
          rw [hw_x₀]
          rw [hD] at hTsub hTfeas
          rw [mem_paperGkInstance_feasible] at hTfeas
          have hT_sub : T ⊆ {x₀} := by
            intro u hu
            have hu_not : u ∉ ({y₁} : Finset (GkVertex 1)) := (Finset.mem_sdiff.mp (hTsub hu)).2
            rcases u with i | j
            · fin_cases i
              · exact Finset.mem_singleton_self _
              · exfalso
                exact hTfeas (Finset.mem_union_left _ (Finset.mem_singleton_self _))
                  (Finset.mem_union_right _ hu) (by decide) (by simp [paperGkGraph, y₁])
            · fin_cases j
              exact (hu_not (Finset.mem_singleton_self _)).elim
          by_cases hT_ne : T.Nonempty
          · have hT_eq : T = {x₀} :=
              Finset.Subset.antisymm hT_sub (Finset.singleton_subset_iff.mpr (by
                rcases hT_ne with ⟨u, hu⟩
                rwa [← Finset.mem_singleton.mp (hT_sub hu)]))
            rw [hT_eq, maxBiasedCost_singleton, hw_x₀]
          · rw [Finset.not_nonempty_iff_eq_empty] at hT_ne
            rw [hT_ne, maxBiasedCost_empty]
            exact zero_le_one
      elem_mem_cand := by
        intro j
        fin_cases j <;> simp [elemFn, candFn]
      elem_isMax := by
        intro j y hy
        fin_cases j
        · simp only [candFn, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> simp [elemFn, I, paperGkInstance, x₀, y₁]
        · simp only [candFn, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hy
          simp [elemFn, hy]
      not_maximal_before := by
        intro m hm hmax
        rw [isMaximalFeasible_iff] at hmax
        interval_cases m
        · have hstep_mem : y₁ ∈ I.ground \
              ((Finset.univ.filter fun i : Fin 2 ↦ (i : ℕ) < 0).image elemFn) := by
            simp [I, paperGkInstance]
          have hins_feas : insert y₁
              ((Finset.univ.filter fun i : Fin 2 ↦ (i : ℕ) < 0).image elemFn) ∈ I.feasible := by
            have heq : insert y₁
                ((Finset.univ.filter fun i : Fin 2 ↦ (i : ℕ) < 0).image elemFn) = {y₁} := by
              ext z; simp
            rw [heq, mem_paperGkInstance_feasible]; simp
          exact hmax.2 y₁ hstep_mem hins_feas
        · have hstep_mem : x₀ ∈ I.ground \
              ((Finset.univ.filter fun i : Fin 2 ↦ (i : ℕ) < 1).image elemFn) := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
            rcases Finset.mem_image.mp hmem with ⟨i, hi, hEq⟩
            fin_cases i
            · simp [elemFn, x₀, y₁] at hEq
            · simp at hi
          have hins_feas : insert x₀
              ((Finset.univ.filter fun i : Fin 2 ↦ (i : ℕ) < 1).image elemFn) ∈ I.feasible := by
            have heq : insert x₀
                ((Finset.univ.filter fun i : Fin 2 ↦ (i : ℕ) < 1).image elemFn) = {y₁, x₀} := by
              ext z
              simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                true_and, Finset.mem_singleton]
              constructor
              · rintro (rfl | ⟨i, hi, rfl⟩)
                · exact Or.inr rfl
                · fin_cases i
                  · exact Or.inl rfl
                  · simp at hi
              · rintro (rfl | rfl)
                · exact Or.inr ⟨0, by decide, rfl⟩
                · exact Or.inl rfl
            rw [heq]; exact hcand0_feas
          exact hmax.2 x₀ hstep_mem hins_feas
      maximal_final := by
        rw [isMaximalFeasible_iff]
        have hsol_eq : Finset.univ.image elemFn = {y₁, x₀} := by
          ext z
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨i, rfl⟩
            fin_cases i
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
        refine ⟨hsol_eq ▸ hcand0_feas, fun z hz hins ↦ ?_⟩
        rw [hsol_eq, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        rw [mem_paperGkInstance_feasible] at hins
        rcases z with i | j
        · fin_cases i
          · exact (hz.2.2 rfl).elim
          · exact hins (Finset.mem_insert_self _ _)
              (Finset.mem_insert_of_mem (hsol_eq ▸ Finset.mem_insert_self y₁ {x₀}))
              (by decide) (by simp [paperGkGraph, y₁])
        · fin_cases j
          exact (hz.2.1 rfl).elim }
  have hcost_tr : cost I.toOptInstance tr.solution = (2 : ℝ) := by
    rw [tr.cost_solution, Fin.sum_univ_two]
    change I.weight (elemFn 0) + I.weight (elemFn 1) = (2 : ℝ)
    simp [elemFn, I, paperGkInstance, x₀, y₁]
    norm_num
  have hopt_pow : optMax I.toOptInstance = ((b : ℝ) ^ (2 - 1)) := by
    rw [hopt_eq]; simp
  have hratio : optMax I.toOptInstance / cost I.toOptInstance tr.solution =
      (1 / (2 : ℝ)) * ((b : ℝ) ^ (2 - 1)) := by
    rw [hopt_pow, hcost_tr, one_div, div_eq_inv_mul]
  exact ⟨GkVertex 1, inferInstance, I, tr, hcost_tr, hopt_pow, hratio⟩

end LowerBoundConstruction

section KnapsackRemarkCounterexample

/-- Item size `s(i)` in the Section 3 knapsack remark (lines 630–638): items `0, ..., k` have
size `2k + 1 - i`, and items `k + 1, ..., 2k` have size `1`. -/
def knapsackSize (k : ℕ) (i : Fin (2 * k + 1)) : ℕ :=
  if (i : ℕ) < k + 1 then 2 * k + 1 - (i : ℕ) else 1

/-- Item value `v(i)` in the Section 3 knapsack remark (lines 630–638): items `0, ..., k` have
value `β ^ (k - i)`, and items `k + 1, ..., 2k` have value `1`. -/
def knapsackValue (k : ℕ) (β : ℝ) (i : Fin (2 * k + 1)) : ℝ :=
  if (i : ℕ) < k + 1 then β ^ (k - (i : ℕ)) else 1

/-- Knapsack maximization instance from the Section 3 remark (lines 630–638) with knapsack
capacity `2k + 1`. -/
def paperKnapsackInstance (k : ℕ) (β : ℝ) (hβ : 0 ≤ β) :
    MaximizationProblem (Fin (2 * k + 1)) where
  ground := Finset.univ
  feasible := Finset.univ.powerset.filter fun S ↦ ∑ i ∈ S, knapsackSize k i ≤ 2 * k + 1
  subset_ground := fun _ _ ↦ Finset.subset_univ _
  weight := knapsackValue k β
  weight_nonneg := by
    intro i _
    dsimp only [knapsackValue]
    split_ifs
    · exact pow_nonneg hβ _
    · exact zero_le_one
  empty_feasible := by
    rw [Finset.mem_filter]
    exact ⟨Finset.empty_mem_powerset _, by simp⟩
  downward_closed := by
    intro S hS S' hS'S
    rw [Finset.mem_filter] at hS ⊢
    exact ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      (Finset.sum_le_sum_of_subset hS'S).trans hS.2⟩

private lemma mem_paperKnapsackInstance_feasible {k : ℕ} {β : ℝ} {hβ : 0 ≤ β}
    {S : Finset (Fin (2 * k + 1))} :
    S ∈ (paperKnapsackInstance k β hβ).feasible ↔
      ∑ i ∈ S, knapsackSize k i ≤ 2 * k + 1 := by
  change S ∈ Finset.univ.powerset.filter _ ↔ _
  simp

/-- Top-value singleton candidate `S_k = {0}` of size `2k + 1` and value `β ^ k`. -/
def paperKnapsackSk (k : ℕ) : Finset (Fin (2 * k + 1)) :=
  {⟨0, Nat.succ_pos _⟩}

/-- Sub-optimal pair `S_{k-1} = {1, 2k}` of total size `2k + 1` and values `β ^ (k - 1)` and `1`
for `k ≥ 2`. -/
def paperKnapsackSkPred (k : ℕ) (hk : 2 ≤ k) : Finset (Fin (2 * k + 1)) :=
  {⟨1, by omega⟩, ⟨2 * k, by omega⟩}

/-- **Counterexample to the Section 3 Knapsack remark** (lines 630–638): for `k ≥ 2` and `β ≥ 2`,
both `S_k = {0}` and `S_{k-1} = {1, 2k}` are feasible in `paperKnapsackInstance k β`,
`maxBiasedCost(S_{k-1}) = β ^ (k - 1) + β`, and `maxBiasedCost(S_{k-1}) ≤ maxBiasedCost(S_k)`
(strictly when `3 ≤ k` or `2 < β`). -/
theorem knapsackRemark_counterexample {k : ℕ} (hk : 2 ≤ k) {β : ℝ} (hβ : 2 ≤ β) :
    let I := paperKnapsackInstance k β (by linarith)
    paperKnapsackSk k ∈ I.feasible ∧
    paperKnapsackSkPred k hk ∈ I.feasible ∧
    maxBiasedCost I.toOptInstance β (paperKnapsackSk k) = β ^ k ∧
    maxBiasedCost I.toOptInstance β (paperKnapsackSkPred k hk) = β ^ (k - 1) + β ∧
    maxBiasedCost I.toOptInstance β (paperKnapsackSkPred k hk) ≤
      maxBiasedCost I.toOptInstance β (paperKnapsackSk k) ∧
    (3 ≤ k ∨ 2 < β →
      maxBiasedCost I.toOptInstance β (paperKnapsackSkPred k hk) <
        maxBiasedCost I.toOptInstance β (paperKnapsackSk k)) := by
  intro I
  let i₀ : Fin (2 * k + 1) := ⟨0, Nat.succ_pos _⟩
  let i₁ : Fin (2 * k + 1) := ⟨1, by omega⟩
  let iLast : Fin (2 * k + 1) := ⟨2 * k, by omega⟩
  have hne_pair : i₁ ≠ iLast := by
    intro h
    have hv := congr_arg Fin.val h
    change 1 = 2 * k at hv
    omega
  have hSk_feas : paperKnapsackSk k ∈ I.feasible := by
    rw [paperKnapsackSk, mem_paperKnapsackInstance_feasible, Finset.sum_singleton]
    simp [knapsackSize]
  have hSkPred_feas : paperKnapsackSkPred k hk ∈ I.feasible := by
    rw [paperKnapsackSkPred, mem_paperKnapsackInstance_feasible]
    change ∑ i ∈ ({i₁, iLast} : Finset (Fin (2 * k + 1))), knapsackSize k i ≤ 2 * k + 1
    rw [Finset.sum_pair hne_pair]
    have hs1 : knapsackSize k i₁ = 2 * k := by
      simp [knapsackSize, i₁, show 1 < k + 1 by omega]
    have hsLast : knapsackSize k iLast = 1 := by
      simp [knapsackSize, iLast, show ¬ (2 * k < k + 1) by omega]
    omega
  have hval0 : I.weight i₀ = β ^ k := by
    change knapsackValue k β i₀ = β ^ k
    simp [knapsackValue, i₀]
  have hval1 : I.weight i₁ = β ^ (k - 1) := by
    change knapsackValue k β i₁ = β ^ (k - 1)
    simp [knapsackValue, i₁, show 1 < k + 1 by omega]
  have hvalLast : I.weight iLast = 1 := by
    change knapsackValue k β iLast = 1
    simp [knapsackValue, iLast, show ¬ (2 * k < k + 1) by omega]
  have hSk_bias : maxBiasedCost I.toOptInstance β (paperKnapsackSk k) = β ^ k := by
    change maxBiasedCost I.toOptInstance β {i₀} = β ^ k
    rw [maxBiasedCost_singleton, hval0]
  have hβ1 : 1 ≤ β := by linarith
  have hpow_ge_beta : β ≤ β ^ (k - 1) := by
    calc
      β = β ^ 1 := (pow_one β).symm
      _ ≤ β ^ (k - 1) := pow_le_pow_right₀ hβ1 (by omega)
  have hSkPred_bias :
      maxBiasedCost I.toOptInstance β (paperKnapsackSkPred k hk) = β ^ (k - 1) + β := by
    change maxBiasedCost I.toOptInstance β {i₁, iLast} = β ^ (k - 1) + β
    rw [maxBiasedCost_of_isMax I.toOptInstance β (Finset.mem_insert_self _ _) (by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact le_rfl
      · rw [hvalLast, hval1]
        linarith)]
    rw [Finset.erase_insert (Finset.notMem_singleton.mpr hne_pair), cost_singleton, hval1, hvalLast]
    ring
  have hpow_split : β ^ k = β * β ^ (k - 1) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq, pow_succ']
  have hle : β ^ (k - 1) + β ≤ β ^ k := by
    rw [hpow_split]
    have h1 : 1 ≤ β ^ (k - 1) := one_le_pow₀ hβ1
    nlinarith
  refine ⟨hSk_feas, hSkPred_feas, hSk_bias, hSkPred_bias, by linarith, fun hstrict ↦ ?_⟩
  rw [hSkPred_bias, hSk_bias, hpow_split]
  rcases hstrict with hk3 | hβ2
  · have hpow_gt : β < β ^ (k - 1) := by
      calc
        β = β ^ 1 := (pow_one β).symm
        _ < β ^ (k - 1) := pow_lt_pow_right₀ (by linarith) (by omega)
    nlinarith
  · have h1 : 1 ≤ β ^ (k - 1) := one_le_pow₀ hβ1
    nlinarith

private lemma four_le_add_one_lt_two_pow : ∀ k : ℕ, 4 ≤ k → k + 1 < 2 ^ (k - 1)
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, hk => by omega
  | 3, hk => by omega
  | 4, _ => by norm_num
  | k + 5, _ => by
    have h1 : k + 4 + 1 < 2 ^ (k + 4 - 1) := four_le_add_one_lt_two_pow (k + 4) (by omega)
    have hpow : 2 ^ (k + 5 - 1) = 2 * 2 ^ (k + 4 - 1) := by
      have hexp : k + 5 - 1 = (k + 4 - 1) + 1 := by omega
      rw [hexp, pow_succ']
    omega

/-- **Impossibility of value `k + 1` in the Section 3 Knapsack remark** (lines 630–638): for any
`k ≥ 4` and `β ≥ 2`, every `MaxCompletionPlanTrace` on `paperKnapsackInstance k β` satisfies
`(k + 1 : ℝ) < cost(tr.solution)` (so no trace can return total value `k + 1`). -/
theorem paperKnapsack_cost_gt_of_four_le {k : ℕ} (hk : 4 ≤ k) {β : ℝ} (hβ : 2 ≤ β)
    (tr : MaxCompletionPlanTrace (paperKnapsackInstance k β (by linarith)) β) :
    ((k + 1 : ℕ) : ℝ) <
      cost (paperKnapsackInstance k β (by linarith)).toOptInstance tr.solution := by
  let I := paperKnapsackInstance k β (by linarith)
  have hSk_feas : paperKnapsackSk k ∈ I.feasible := by
    rw [paperKnapsackSk, mem_paperKnapsackInstance_feasible, Finset.sum_singleton]
    simp [knapsackSize]
  have hcost_Sk : cost I.toOptInstance (paperKnapsackSk k) = β ^ k := by
    rw [paperKnapsackSk, cost_singleton]
    change knapsackValue k β ⟨0, Nat.succ_pos _⟩ = β ^ k
    simp [knapsackValue]
  have hopt_ge : β ^ k ≤ optMax I.toOptInstance := by
    rw [← hcost_Sk]
    exact cost_le_optMax I.toOptInstance hSk_feas
  have hlin := maxPlan_overestimation_opt_le_mul_bias I (by linarith) tr
  have hpow_split : β ^ k = β * β ^ (k - 1) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq, pow_succ']
  have hβ_pos : 0 < β := by linarith
  have hpow_le_cost : β ^ (k - 1) ≤ cost I.toOptInstance tr.solution := by
    have hmul : β * β ^ (k - 1) ≤ β * cost I.toOptInstance tr.solution := by
      rw [← hpow_split]
      exact hopt_ge.trans hlin
    exact le_of_mul_le_mul_left hmul hβ_pos
  have htwo_pow_le : ((2 ^ (k - 1) : ℕ) : ℝ) ≤ β ^ (k - 1) := by
    have hcast : ((2 ^ (k - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (k - 1) := by push_cast; rfl
    rw [hcast]
    exact pow_le_pow_left₀ (by norm_num) hβ (k - 1)
  have hlt_real : ((k + 1 : ℕ) : ℝ) < ((2 ^ (k - 1) : ℕ) : ℝ) :=
    Nat.cast_lt.mpr (four_le_add_one_lt_two_pow k hk)
  linarith

/-- Non-vacuity witness for `paperKnapsack_cost_gt_of_four_le`: for every `k ≥ 4` and `β ≥ 2`,
`paperKnapsackInstance k β hβ` admits a `MaxCompletionPlanTrace` whose cost strictly exceeds
`(k : ℝ) + 1` (and in particular at `k = 4, β = 2`, a trace exists with cost strictly exceeding
`5`). -/
theorem paperKnapsack_trace_nonempty_of_four_le {k : ℕ} {β : ℝ}
    (hk : 4 ≤ k) (hβ : 2 ≤ β) :
    ∃ tr : MaxCompletionPlanTrace (paperKnapsackInstance k β (by linarith)) β,
      (k : ℝ) + 1 < cost (paperKnapsackInstance k β (by linarith)).toOptInstance tr.solution := by
  obtain ⟨tr⟩ := exists_maxCompletionPlanTrace (paperKnapsackInstance k β (by linarith)) β
  refine ⟨tr, ?_⟩
  have hgt := paperKnapsack_cost_gt_of_four_le hk hβ tr
  simpa [Nat.cast_add, Nat.cast_one] using hgt

/-- Concrete non-vacuity instance of `paperKnapsack_trace_nonempty_of_four_le` at `k = 4` and
`β = 2`, exhibiting a trace on `paperKnapsackInstance 4 2` with cost strictly exceeding `5`. -/
theorem paperKnapsack_trace_nonempty_four_two :
    ∃ tr : MaxCompletionPlanTrace (paperKnapsackInstance 4 2 (by norm_num)) 2,
      (5 : ℝ) < cost (paperKnapsackInstance 4 2 (by norm_num)).toOptInstance tr.solution := by
  simpa [show (4 : ℝ) + 1 = 5 by norm_num] using
    paperKnapsack_trace_nonempty_of_four_le (k := 4) (β := 2) (by decide) (by norm_num)

end KnapsackRemarkCounterexample

end Papers.arxiv_2012_14736
