module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar El Housni, Vineet Goyal, David Shmoys,
   "On the Power of Static Assignment Policies for Robust Facility Location Problems",
   arXiv:2011.04925v1, https://arxiv.org/abs/2011.04925v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_04925.FormulationProps

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Optimality of Static Policies for Uncapacitated Robust Facility Location

This module formalizes Section 2 of El Housni, Goyal, and Shmoys (`arXiv:2011.04925v1`):
1. Construction of the scenario-independent greedy closest-facility assignment
   `greedyStaticAssignment` and proof by Abel summation
   (`clientStaticCost_greedyStaticAssignment_le`) that it matches or improves any
   `(LP-URFL)`-feasible fractional assignment (`staticUrflObj_greedyStaticAssignment_le_lpUrflObj`,
   `exists_optimal_static_policy_for_LPURFL`, `optStaticURFL_eq_optLPURFL`, Theorem 1).
2. Integrality of second-stage assignments in `(URFL)`: any `(URFL)`-feasible solution `(x, y)`
   admits an integral `{0, 1}` static second-stage assignment of no greater cost
   (`exists_integral_urfl_of_feasible`, `samplepaper.tex:286`).

## Main declarations

- `finPrefixSum`: prefix sum of a `Fin n`-indexed real sequence.
- `greedyStaticAssignment`: scenario-independent greedy assignment to closest facilities.
- `staticUrflObj_greedyStaticAssignment_le_lpUrflObj`,
  `exists_optimal_static_policy_for_LPURFL`, `optStaticURFL_eq_optLPURFL`: optimality of static
  assignment policies for `(LP-URFL)` (Theorem 1).
- `exists_integral_urfl_of_feasible`: integrality of second-stage assignments in `(URFL)`.

## Source correspondence

- `samplepaper.tex` (`arXiv:2011.04925v1`):
  - Section 1.1 (lines 183–186) and Section 2.2 (lines 300–342, 383): Theorem 1.
  - Section 2.1 (line 286): second-stage integrality in `(URFL)`.
-/

public section

namespace Papers.arxiv_2011_04925

open scoped BigOperators

section PrefixSumsAndAbel

/-- Prefix sum $\sum_{p < m} f(p)$ of a `Fin n`-indexed real sequence. -/
def finPrefixSum {n : ℕ} (f : Fin n → ℝ) (m : ℕ) : ℝ := ∑ p : Fin n with p.1 < m, f p

private lemma finPrefixSum_zero {n : ℕ} (f : Fin n → ℝ) : finPrefixSum f 0 = 0 := by
  simp [finPrefixSum]

private lemma finPrefixSum_eq_sum {n : ℕ} (f : Fin n → ℝ) :
    finPrefixSum f n = ∑ p : Fin n, f p := by
  unfold finPrefixSum; congr 1; ext p; simp

private lemma finPrefixSum_succ_of_lt {n : ℕ} (f : Fin n → ℝ) {m : ℕ} (hm : m < n) :
    finPrefixSum f (m + 1) = finPrefixSum f m + f ⟨m, hm⟩ := by
  unfold finPrefixSum
  have hfilter : (Finset.univ.filter (fun p : Fin n => p.1 < m + 1)) =
      insert ⟨m, hm⟩ (Finset.univ.filter (fun p : Fin n => p.1 < m)) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilter, Finset.sum_insert (by simp), add_comm]

private lemma finPrefixSum_mono {n : ℕ} {f : Fin n → ℝ} (hf : ∀ p, 0 ≤ f p) {a b : ℕ}
    (hab : a ≤ b) : finPrefixSum f a ≤ finPrefixSum f b :=
  Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; omega) (fun p _ _ => hf p)

private lemma finPrefixSum_le_finPrefixSum {n : ℕ} {f g : Fin n → ℝ} (hfg : ∀ p, f p ≤ g p)
    (m : ℕ) : finPrefixSum f m ≤ finPrefixSum g m :=
  Finset.sum_le_sum fun p _ => hfg p

private lemma abel_sum_range (N : ℕ) (a Y : ℕ → ℝ) (hY0 : Y 0 = 0) :
    ∑ m ∈ Finset.range (N + 1), a m * (Y (m + 1) - Y m) =
      a N * Y (N + 1) - ∑ m ∈ Finset.range N, (a (m + 1) - a m) * Y (m + 1) := by
  induction N with
  | zero => simp [hY0]
  | succ N ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

private lemma min_one_sub_min_one_le {a b : ℝ} (hab : a ≤ b) : min (1 : ℝ) b - min 1 a ≤ b - a := by
  rcases le_total b 1 with hb1 | h1b
  · rw [min_eq_right hb1, min_eq_right (le_trans hab hb1)]
  · rw [min_eq_left h1b]
    rcases le_total a 1 with ha1 | h1a
    · rw [min_eq_right ha1]; linarith
    · rw [min_eq_left h1a]; linarith

end PrefixSumsAndAbel

section StaticOptimality

/-- Scenario-independent greedy fractional assignment of each client `j` to its closest
fractionally opened facilities under `x : F → ℝ`. -/
noncomputable def greedyStaticAssignment {F C X : Type*} [Fintype F] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) (x : F → ℝ) : F → C → ℝ :=
  fun i j =>
    let e := sortedOrder (fun i' => distFC locF locC i' j)
    let p := e.symm i
    min (1 : ℝ) (finPrefixSum (fun q => x (e q)) (p.1 + 1)) -
      min (1 : ℝ) (finPrefixSum (fun q => x (e q)) p.1)

lemma greedyStaticAssignment_def {F C X : Type*} [Fintype F] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) (x : F → ℝ) (i : F) (j : C) :
    greedyStaticAssignment locF locC x i j =
      let e := sortedOrder (fun i' => distFC locF locC i' j)
      let p := e.symm i
      min (1 : ℝ) (finPrefixSum (fun q => x (e q)) (p.1 + 1)) -
        min (1 : ℝ) (finPrefixSum (fun q => x (e q)) p.1) := by
  unfold greedyStaticAssignment; rfl

lemma greedyStaticAssignment_nonneg {F C X : Type*} [Fintype F] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) {x : F → ℝ} (hx : ∀ i, 0 ≤ x i) (i : F) (j : C) :
    0 ≤ greedyStaticAssignment locF locC x i j := by
  rw [greedyStaticAssignment_def]; dsimp only
  let e := sortedOrder (fun i' => distFC locF locC i' j)
  exact sub_nonneg.2 (min_le_min_left 1
    (finPrefixSum_mono (f := fun q => x (e q)) (fun q => hx _) (Nat.le_succ (e.symm i).1)))

lemma greedyStaticAssignment_le {F C X : Type*} [Fintype F] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) {x : F → ℝ} (hx : ∀ i, 0 ≤ x i) (i : F) (j : C) :
    greedyStaticAssignment locF locC x i j ≤ x i := by
  rw [greedyStaticAssignment_def]; dsimp only
  let e := sortedOrder (fun i' => distFC locF locC i' j)
  let p := e.symm i
  have hle := finPrefixSum_mono (f := fun q => x (e q)) (fun q => hx _) (Nat.le_succ p.1)
  calc min (1 : ℝ) (finPrefixSum (fun q => x (e q)) (p.1 + 1)) -
        min (1 : ℝ) (finPrefixSum (fun q => x (e q)) p.1)
      ≤ finPrefixSum (fun q => x (e q)) (p.1 + 1) - finPrefixSum (fun q => x (e q)) p.1 :=
        min_one_sub_min_one_le hle
    _ = x (e p) := by rw [finPrefixSum_succ_of_lt _ p.isLt]; ring
    _ = x i := by simp [p]

lemma sum_greedyStaticAssignment_eq_one {F C X : Type*} [Fintype F] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) {x : F → ℝ} (hx_sum : 1 ≤ ∑ i : F, x i) (j : C) :
    ∑ i : F, greedyStaticAssignment locF locC x i j = 1 := by
  let e := sortedOrder (fun i' => distFC locF locC i' j)
  let n := Fintype.card F
  let Y : ℕ → ℝ := fun m => min (1 : ℝ) (finPrefixSum (fun q => x (e q)) m)
  rw [← Equiv.sum_comp e]
  have hterm : ∀ p : Fin n, greedyStaticAssignment locF locC x (e p) j = Y (p.1 + 1) - Y p.1 :=
    fun p => by rw [greedyStaticAssignment_def]; simp [Y, e]
  simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun m => Y (m + 1) - Y m)]
  rw [Finset.sum_range_sub Y n]
  have hsum_eq : finPrefixSum (fun q => x (e q)) n = ∑ i : F, x i := by
    rw [finPrefixSum_eq_sum, Equiv.sum_comp e]
  have hYn : Y n = 1 := by simp only [Y, hsum_eq]; exact min_eq_left hx_sum
  simp [Y, finPrefixSum_zero, hYn]

/-- Feasibility of `greedyStaticAssignment` in `Static-URFL` whenever `x ≥ 0` and
`∑ i, x i ≥ 1`. -/
theorem greedyStaticAssignment_isStaticURFLFeasible {F C X : Type*} [Fintype F]
    [PseudoMetricSpace X] (locF : F → X) (locC : C → X) {x : F → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hx_sum : 1 ≤ ∑ i : F, x i) :
    IsStaticURFLFeasible x (greedyStaticAssignment locF locC x) :=
  (isStaticURFLFeasible_iff x (greedyStaticAssignment locF locC x)).2
    ⟨hx, fun j => le_of_eq (sum_greedyStaticAssignment_eq_one locF locC hx_sum j).symm,
      fun i j => ⟨greedyStaticAssignment_nonneg locF locC hx i j,
        greedyStaticAssignment_le locF locC hx i j⟩⟩

/-- Pointwise optimality of `greedyStaticAssignment` for each client `j` against any fractional
assignment `z : F → ℝ` satisfying `0 ≤ z i ≤ x i` and `∑ i, z i ≥ 1`. -/
theorem clientStaticCost_greedyStaticAssignment_le {F C X : Type*} [Fintype F]
    [PseudoMetricSpace X] (locF : F → X) (locC : C → X) {x z : F → ℝ}
    (hz0 : ∀ i, 0 ≤ z i) (hzx : ∀ i, z i ≤ x i) (hz1 : 1 ≤ ∑ i : F, z i) (j : C) :
    clientStaticCost locF locC (greedyStaticAssignment locF locC x) j ≤
      ∑ i : F, distFC locF locC i j * z i := by
  let e := sortedOrder (fun i' => distFC locF locC i' j)
  let n := Fintype.card F
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by
    have : IsEmpty F := Fintype.card_eq_zero_iff.1 h0; simp at hz1; linarith
  let N := n - 1
  have hN : N + 1 = n := Nat.sub_add_cancel hn
  let a : ℕ → ℝ := fun m => if h : m < n then distFC locF locC (e ⟨m, h⟩) j else 0
  let Y : ℕ → ℝ := fun m => min (1 : ℝ) (finPrefixSum (fun q => x (e q)) m)
  let W : ℕ → ℝ := fun m => min (1 : ℝ) (finPrefixSum (fun q => z (e q)) m)
  have hx1 : 1 ≤ ∑ i : F, x i := le_trans hz1 (Finset.sum_le_sum fun i _ => hzx i)
  have hYn : Y n = 1 := by
    have h := finPrefixSum_eq_sum (fun q => x (e q)); rw [Equiv.sum_comp e] at h
    dsimp only [Y]; rw [h]; exact min_eq_left hx1
  have hWn : W n = 1 := by
    have h := finPrefixSum_eq_sum (fun q => z (e q)); rw [Equiv.sum_comp e] at h
    dsimp only [W]; rw [h]; exact min_eq_left hz1
  have hlhs : clientStaticCost locF locC (greedyStaticAssignment locF locC x) j =
      ∑ m ∈ Finset.range (N + 1), a m * (Y (m + 1) - Y m) := by
    rw [clientStaticCost_def, ← Equiv.sum_comp e]
    simp_rw [show ∀ p : Fin n, distFC locF locC (e p) j *
        greedyStaticAssignment locF locC x (e p) j = a p.1 * (Y (p.1 + 1) - Y p.1) from
      fun p => by rw [greedyStaticAssignment_def]; simp [a, p.isLt, Y, e],
      Fin.sum_univ_eq_sum_range (fun m => a m * (Y (m + 1) - Y m))]
    exact congrArg (fun k => ∑ m ∈ Finset.range k, a m * (Y (m + 1) - Y m)) hN.symm
  have hrhs_ge : ∑ m ∈ Finset.range (N + 1), a m * (W (m + 1) - W m) ≤
      ∑ i : F, distFC locF locC i j * z i := by
    rw [← Equiv.sum_comp e]
    have htermz : ∀ p : Fin n, distFC locF locC (e p) j * z (e p) =
        if h : p.1 < n then distFC locF locC (e ⟨p.1, h⟩) j * z (e ⟨p.1, h⟩) else 0 :=
      fun p => (dite_eq_left_iff.2 fun h => absurd p.isLt h).symm
    rw [Finset.sum_congr rfl fun p _ => htermz p, Fin.sum_univ_eq_sum_range (fun m =>
        if h : m < n then distFC locF locC (e ⟨m, h⟩) j * z (e ⟨m, h⟩) else 0),
      congrArg (fun k => ∑ m ∈ Finset.range k,
        if h : m < n then distFC locF locC (e ⟨m, h⟩) j * z (e ⟨m, h⟩) else 0) hN.symm]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm_lt : m < n := hN ▸ Finset.mem_range.1 hm
    simp only [a, hm_lt, ↓reduceDIte]
    refine mul_le_mul_of_nonneg_left ?_ (distFC_nonneg _ _ _ _)
    calc W (m + 1) - W m
        ≤ finPrefixSum (fun q => z (e q)) (m + 1) - finPrefixSum (fun q => z (e q)) m :=
          min_one_sub_min_one_le
            (finPrefixSum_mono (f := fun q => z (e q)) (fun q => hz0 _) (Nat.le_succ m))
      _ = z (e ⟨m, hm_lt⟩) := by rw [finPrefixSum_succ_of_lt _ hm_lt]; ring
  rw [hlhs, abel_sum_range N a Y (by simp [Y, finPrefixSum_zero])]
  have habelW := abel_sum_range N a W (by simp [W, finPrefixSum_zero])
  have hYN : Y (N + 1) = W (N + 1) := by rw [hN, hYn, hWn]
  have hdiff : ∑ m ∈ Finset.range N, (a (m + 1) - a m) * W (m + 1) ≤
      ∑ m ∈ Finset.range N, (a (m + 1) - a m) * Y (m + 1) := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hm_lt_N : m < N := Finset.mem_range.1 hm
    have ha_nonneg : 0 ≤ a (m + 1) - a m := by
      simp only [a, show m + 1 < n by omega, show m < n by omega, ↓reduceDIte, sub_nonneg]
      exact sortedOrder_mono (fun i' => distFC locF locC i' j) (Fin.le_def.2 (Nat.le_succ m))
    exact mul_le_mul_of_nonneg_left
      (min_le_min_left 1 (finPrefixSum_le_finPrefixSum (fun q => hzx _) (m + 1))) ha_nonneg
  rw [hYN]; linarith

/-- Any `(LP-URFL)`-feasible solution `(x, y)` (for `1 ≤ k`) yields a `Static-URFL`-feasible
solution `(x, greedyStaticAssignment locF locC x)` with no larger objective value. -/
theorem staticUrflObj_greedyStaticAssignment_le_lpUrflObj {F C X : Type*} [Fintype F]
    [Fintype C] [PseudoMetricSpace X] (cost : F → ℝ) (locF : F → X)
    (locC : C → X) {k : ℕ} (hk : 1 ≤ k) {x : F → ℝ} {y : Finset C → F → C → ℝ}
    (hfeas : IsLPURFLFeasible k x y) :
    IsStaticURFLFeasible x (greedyStaticAssignment locF locC x) ∧
      staticUrflObj cost locF locC k x (greedyStaticAssignment locF locC x) ≤
        lpUrflObj cost locF locC k x y := by
  rw [isLPURFLFeasible_iff] at hfeas
  have hstatic : IsStaticURFLFeasible x (greedyStaticAssignment locF locC x) := by
    rcases isEmpty_or_nonempty C with hC | hne
    · exact (isStaticURFLFeasible_iff x _).2 ⟨hfeas.1, fun j => hC.elim j, fun _ j => hC.elim j⟩
    · obtain ⟨j₀⟩ := hne
      have hcard : ({j₀} : Finset C).card ≤ k := by simpa using hk
      have hx_sum : 1 ≤ ∑ i : F, x i :=
        le_trans (hfeas.2.1 {j₀} hcard j₀ (Finset.mem_singleton_self j₀))
          (Finset.sum_le_sum fun i _ =>
            hfeas.2.2.1 {j₀} hcard i j₀ (Finset.mem_singleton_self j₀))
      exact greedyStaticAssignment_isStaticURFLFeasible locF locC hfeas.1 hx_sum
  rw [staticUrflObj_def, lpUrflObj_def]
  refine ⟨hstatic, add_le_add le_rfl ?_⟩
  rw [worstCaseStaticAssignCost_def, worstCaseAssignCost_def, worstCaseScenarioValue_le_iff]
  intro S hS
  refine le_trans ?_ (le_worstCaseScenarioValue (scenarioAssignCost locF locC y) hS)
  rw [scenarioAssignCost_def, Finset.sum_comm]
  exact Finset.sum_le_sum fun j hj => clientStaticCost_greedyStaticAssignment_le locF locC
    (fun i => hfeas.2.2.2 S hS i j hj) (fun i => hfeas.2.2.1 S hS i j hj)
    (hfeas.2.1 S hS j hj) j

/-- Constructive static-policy reduction: for any `(LP-URFL)`-feasible solution `(x, y)` with
`1 ≤ k`, lifting `greedyStaticAssignment` yields an `(LP-URFL)`-feasible static assignment policy
with no larger objective value. -/
theorem exists_optimal_static_policy_for_LPURFL {F C X : Type*} [Fintype F] [Fintype C]
    [PseudoMetricSpace X] (cost : F → ℝ) (locF : F → X) (locC : C → X)
    {k : ℕ} (hk : 1 ≤ k) {x : F → ℝ} {y : Finset C → F → C → ℝ}
    (hfeas : IsLPURFLFeasible k x y) :
    ∃ yStatic : Finset C → F → C → ℝ,
      IsStaticPolicy yStatic k ∧ IsLPURFLFeasible k x yStatic ∧
      lpUrflObj cost locF locC k x yStatic ≤ lpUrflObj cost locF locC k x y := by
  obtain ⟨hstatic, hle⟩ :=
    staticUrflObj_greedyStaticAssignment_le_lpUrflObj cost locF locC hk hfeas
  have hstatic' := (isStaticURFLFeasible_iff x _).1 hstatic
  refine ⟨liftStaticPolicy (greedyStaticAssignment locF locC x),
    isStaticPolicy_liftStaticPolicy (fun i j => (hstatic'.2.2 i j).1) k,
    hstatic.toLPURFL k, ?_⟩
  rwa [← staticUrflObj_eq_lpUrflObj]

/-- Optimality of static assignment policies for the linear relaxation `(LP-URFL)` of
uncapacitated robust facility location when `1 ≤ k`. -/
theorem optStaticURFL_eq_optLPURFL {F C X : Type*} [Fintype F] [Nonempty F] [Fintype C]
    [PseudoMetricSpace X] {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i)
    (locF : F → X) (locC : C → X) {k : ℕ} (hk : 1 ≤ k) :
    optStaticURFL cost locF locC k = optLPURFL cost locF locC k := by
  refine le_antisymm ?_ (optLPURFL_le_optStaticURFL hcost locF locC k)
  rw [optStaticURFL_def, optLPURFL_def]
  obtain ⟨x₀, y₀, h₀⟩ := exists_isStaticURFLFeasible (F := F) (C := C)
  have hlp_ne :
      { v : ℝ | ∃ x y, IsLPURFLFeasible k x y ∧ v = lpUrflObj cost locF locC k x y }.Nonempty :=
    ⟨lpUrflObj cost locF locC k x₀ (liftStaticPolicy y₀), x₀, liftStaticPolicy y₀,
      h₀.toLPURFL k, rfl⟩
  have hstatic_bdd : BddBelow
      { v : ℝ | ∃ x y, IsStaticURFLFeasible x y ∧ v = staticUrflObj cost locF locC k x y } :=
    ⟨0, by rintro v ⟨x, y, hxy, rfl⟩; exact staticUrflObj_nonneg hcost locF locC k hxy⟩
  refine le_csInf hlp_ne ?_
  rintro v ⟨x, y, hfeas, rfl⟩
  obtain ⟨hstatic, hle⟩ :=
    staticUrflObj_greedyStaticAssignment_le_lpUrflObj cost locF locC hk hfeas
  exact le_trans (csInf_le hstatic_bdd ⟨x, greedyStaticAssignment locF locC x, hstatic, rfl⟩) hle

/-- Integrality of second-stage assignments in `URFL`: any `URFL`-feasible solution `(x, y)`
admits an integral `{0, 1}` second-stage assignment `yInt` (and even a static one) of no greater
objective cost. -/
theorem exists_integral_urfl_of_feasible {F C X : Type*} [Fintype F] [Fintype C]
    [PseudoMetricSpace X] (cost : F → ℝ) (locF : F → X) (locC : C → X) {k : ℕ}
    {x : F → ℕ} {y : Finset C → F → C → ℝ} (hfeas : IsURFLFeasible k x y) :
    ∃ yInt : Finset C → F → C → ℝ,
      IsURFLFeasible k x yInt ∧
      (∀ S i j, yInt S i j = 0 ∨ yInt S i j = 1) ∧
      urflObj cost locF locC k x yInt ≤ urflObj cost locF locC k x y := by
  classical
  have hfeas' := (isURFLFeasible_iff k x y).1 hfeas
  let openFacs : Finset F := Finset.univ.filter fun i : F => x i = 1
  let yInt : Finset C → F → C → ℝ := fun _ i j =>
    if h : openFacs.Nonempty then
      if i = (Finset.exists_min_image openFacs (fun i' => distFC locF locC i' j) h).choose
      then 1 else 0
    else 0
  have hopen_of_mem : ∀ {S : Finset C}, S.card ≤ k → ∀ {j : C}, j ∈ S → openFacs.Nonempty := by
    intro S hS j hj
    have hcov := hfeas'.2.1 S hS j hj
    by_contra hnone
    have hzero : ∀ i : F, x i = 0 := fun i => by
      have hi_not : i ∉ openFacs := fun hm => hnone ⟨i, hm⟩
      simp only [openFacs, Finset.mem_filter, Finset.mem_univ, true_and] at hi_not
      have hle := hfeas'.1 i
      omega
    have hy0 : ∀ i : F, y S i j = 0 := fun i =>
      le_antisymm (by simpa [hzero i] using hfeas'.2.2.1 S hS i j hj) (hfeas'.2.2.2 S hS i j hj)
    have hsum0 : ∑ i : F, y S i j = 0 := Finset.sum_eq_zero fun i _ => hy0 i
    linarith
  refine ⟨yInt, (isURFLFeasible_iff k x yInt).2 ⟨hfeas'.1, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro S hS j hj
    have hne := hopen_of_mem hS hj
    dsimp only [yInt]
    simp only [hne, ↓reduceDIte, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, le_rfl]
  · intro S hS i j hj
    dsimp only [yInt]
    split_ifs with hne heq
    · have hmem := (Finset.exists_min_image openFacs (fun i' => distFC locF locC i' j)
        hne).choose_spec.1
      rw [← heq] at hmem
      simp only [openFacs, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      simp [hmem]
    · exact Nat.cast_nonneg _
    · exact Nat.cast_nonneg _
  · intro S _ i j _
    dsimp only [yInt]
    split_ifs <;> norm_num
  · intro S i j
    dsimp only [yInt]
    split_ifs <;> simp
  · rw [urflObj_def, urflObj_def]
    refine add_le_add le_rfl ?_
    rw [worstCaseAssignCost_def, worstCaseAssignCost_def]
    refine worstCaseScenarioValue_mono fun S hS => ?_
    rw [scenarioAssignCost_def, scenarioAssignCost_def, Finset.sum_comm,
      Finset.sum_comm (f := fun i j => distFC locF locC i j * y S i j)]
    refine Finset.sum_le_sum fun j hj => ?_
    have hne := hopen_of_mem hS hj
    let iStar := (Finset.exists_min_image openFacs (fun i' => distFC locF locC i' j) hne).choose
    have hiStar_min : ∀ i ∈ openFacs, distFC locF locC iStar j ≤ distFC locF locC i j :=
      (Finset.exists_min_image openFacs (fun i' => distFC locF locC i' j) hne).choose_spec.2
    have hlhs : ∑ i : F, distFC locF locC i j * yInt S i j = distFC locF locC iStar j := by
      dsimp only [yInt]
      simp only [hne, ↓reduceDIte]
      rw [Finset.sum_eq_single iStar]
      · simp [iStar]
      · intro i _ hi
        have hne' : i ≠ (Finset.exists_min_image openFacs
            (fun i' => distFC locF locC i' j) hne).choose := hi
        simp [hne']
      · intro hnot; exact absurd (Finset.mem_univ iStar) hnot
    rw [hlhs]
    calc distFC locF locC iStar j
        ≤ distFC locF locC iStar j * ∑ i : F, y S i j :=
          le_mul_of_one_le_right (distFC_nonneg _ _ _ _) (hfeas'.2.1 S hS j hj)
      _ = ∑ i : F, distFC locF locC iStar j * y S i j := Finset.mul_sum _ _ _
      _ ≤ ∑ i : F, distFC locF locC i j * y S i j := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hi1 : x i = 1
          · have hi_mem : i ∈ openFacs := Finset.mem_filter.2 ⟨Finset.mem_univ i, hi1⟩
            exact mul_le_mul_of_nonneg_right (hiStar_min i hi_mem) (hfeas'.2.2.2 S hS i j hj)
          · have hi0 : x i = 0 := by have := hfeas'.1 i; omega
            have hy0 : y S i j = 0 := le_antisymm
              (by simpa [hi0] using hfeas'.2.2.1 S hS i j hj) (hfeas'.2.2.2 S hS i j hj)
            simp [hy0]

end StaticOptimality

end Papers.arxiv_2011_04925
end
