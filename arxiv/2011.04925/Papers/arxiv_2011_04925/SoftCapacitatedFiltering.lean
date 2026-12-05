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
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix B $\alpha$-Filtering for Soft-Capacitated Robust Facility Location

This module formalizes the Appendix B $\alpha$-filtering construction and Markov distance bounds
for `(Static-SCRFL)` in El Housni, Goyal, and Shmoys (`arXiv:2011.04925v1`): scaling first-stage
capacities by $1 / \alpha$, truncating client assignments to facilities within the
$\alpha$-quantile radius $g_j = d_j(\alpha)$, and bounding the resulting feasibility,
$g$-closeness, Markov radius, first-stage cost, and worst-case static assignment cost.

## Main declarations

- `filterIdx`, `filterRadius`, `filteredSupply`, `filteredAssign`: Appendix B $\alpha$-filtering
  cutoff index, radius $g_j = d_j(\alpha)$, and filtered static solution $(\bar{x}, \bar{y})$.
- `filtered_isStaticSCRFLFeasible`: feasibility of $(\bar{x}, \bar{y})$ for `(Static-SCRFL)`.
- `distFC_le_filterRadius_of_filteredAssign_pos`: $g$-closeness of every positive filtered
  assignment edge.
- `one_sub_mul_filterRadius_le_clientStaticCost`,
  `filterRadius_le_inv_one_sub_mul_clientStaticCost`: Markov bound
  $(1 - \alpha) g_j \le \sum_i d(i, j) y_{ij}$.
- `firstStageCost_filteredSupply`, `worstCaseStaticAssignCost_filteredAssign_le`: objective
  scaling bounds by $1 / \alpha$.

## Source correspondence

- `samplepaper.tex` (`arXiv:2011.04925v1`):
  - Appendix B (unnumbered Claim, lines 1016–1035): $\alpha$-filtering definition of
    $g_j = d_j(\alpha)$ and $(\bar{x}, \bar{y})$, feasibility, $g$-closeness, Markov radius bound,
    and $(1 / \alpha)$-cost bounds.
-/

public section

namespace Papers.arxiv_2011_04925

open scoped BigOperators

section Filtering

/-- Smallest sorted facility index `p*` at which cumulative assignment `∑_{q ≤ p} y_{π(q), j}`
reaches at least `α`. -/
noncomputable def filterIdx {F C X : Type*} [Fintype F] [Nonempty F] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) (y : F → C → ℝ) (α : ℝ) (j : C) :
    Fin (Fintype.card F) := by
  classical
  let e := sortedOrder (fun i => distFC locF locC i j)
  let P : ℕ → Prop := fun p =>
    ∃ hp : p < Fintype.card F,
      α ≤ ∑ q : Fin (Fintype.card F) with q.1 ≤ p, y (e q) j
  exact if h : ∃ p, P p then ⟨Nat.find h, (Nat.find_spec h).1⟩ else ⟨0, Fintype.card_pos⟩

/-- Filtering radius `g_j = d_j(α)` equal to the distance from client `j` to the cutoff
facility at `filterIdx`. -/
noncomputable def filterRadius {F C X : Type*} [Fintype F] [Nonempty F] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) (y : F → C → ℝ) (α : ℝ) (j : C) : ℝ :=
  distFC locF locC
    (sortedOrder (fun i => distFC locF locC i j) (filterIdx locF locC y α j)) j

/-- Filtered first-stage supply vector `x̄_i = x_i / α`. -/
noncomputable def filteredSupply {F : Type*} (x : F → ℝ) (α : ℝ) : F → ℝ :=
  fun i => x i / α

/-- Filtered static assignment matrix `ȳ_{ij}` keeping only assignments up to `filterIdx`
scaled by `1 / α`. -/
noncomputable def filteredAssign {F C X : Type*} [Fintype F] [Nonempty F] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) (y : F → C → ℝ) (α : ℝ) : F → C → ℝ :=
  fun i j =>
    let e := sortedOrder (fun i' => distFC locF locC i' j)
    if e.symm i ≤ filterIdx locF locC y α j then y i j / α else 0

/-- Definitional formula for `filterRadius`. -/
lemma filterRadius_def {F C X : Type*} [Fintype F] [Nonempty F] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) (y : F → C → ℝ) (α : ℝ) (j : C) :
    filterRadius locF locC y α j =
      distFC locF locC
        (sortedOrder (fun i => distFC locF locC i j) (filterIdx locF locC y α j)) j := by
  unfold filterRadius; rfl

/-- Definitional equality for `filteredSupply`. -/
lemma filteredSupply_def {F : Type*} (x : F → ℝ) (α : ℝ) :
    filteredSupply x α = fun i => x i / α := by
  unfold filteredSupply; rfl

/-- Pointwise evaluation of `filteredSupply`. -/
@[simp]
lemma filteredSupply_apply {F : Type*} (x : F → ℝ) (α : ℝ) (i : F) :
    filteredSupply x α i = x i / α := by
  unfold filteredSupply; rfl

/-- Definitional equality for `filteredAssign`. -/
lemma filteredAssign_def {F C X : Type*} [Fintype F] [Nonempty F] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) (y : F → C → ℝ) (α : ℝ) :
    filteredAssign locF locC y α = fun i j =>
      let e := sortedOrder (fun i' => distFC locF locC i' j)
      if e.symm i ≤ filterIdx locF locC y α j then y i j / α else 0 := by
  unfold filteredAssign; rfl

/-- Pointwise evaluation of `filteredAssign`. -/
lemma filteredAssign_apply {F C X : Type*} [Fintype F] [Nonempty F] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) (y : F → C → ℝ) (α : ℝ) (i : F) (j : C) :
    filteredAssign locF locC y α i j =
      let e := sortedOrder (fun i' => distFC locF locC i' j)
      if e.symm i ≤ filterIdx locF locC y α j then y i j / α else 0 := by
  unfold filteredAssign; rfl

/-- Nonnegativity of `filterRadius`. -/
@[simp]
lemma filterRadius_nonneg {F C X : Type*} [Fintype F] [Nonempty F] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) (y : F → C → ℝ) (α : ℝ) (j : C) :
    0 ≤ filterRadius locF locC y α j := by
  rw [filterRadius_def]
  exact distFC_nonneg _ _ _ _

private lemma exists_filterIdx_prop {F C X : Type*} [Fintype F] [Nonempty F] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) {y : F → C → ℝ} {α : ℝ} (hα1 : α < 1) {j : C}
    (hy_cov : 1 ≤ ∑ i : F, y i j) :
    ∃ p : ℕ, ∃ _ : p < Fintype.card F,
      α ≤ ∑ q : Fin (Fintype.card F) with
        q.1 ≤ p, y (sortedOrder (fun i => distFC locF locC i j) q) j := by
  classical
  let e := sortedOrder (fun i => distFC locF locC i j)
  let n := Fintype.card F
  have hn : 0 < n := Fintype.card_pos
  refine ⟨n - 1, Nat.sub_lt hn zero_lt_one, ?_⟩
  have hfilter :
      (Finset.univ.filter (fun q : Fin n => q.1 ≤ n - 1)) = Finset.univ := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  rw [hfilter]
  change α ≤ ∑ q, y (e q) j
  rw [Equiv.sum_comp e (fun i => y i j)]
  linarith

private lemma alpha_le_sum_le_filterIdx {F C X : Type*} [Fintype F] [Nonempty F]
    [PseudoMetricSpace X] (locF : F → X) (locC : C → X) {y : F → C → ℝ} {α : ℝ}
    (hα1 : α < 1) {j : C} (hy_cov : 1 ≤ ∑ i : F, y i j) :
    α ≤ ∑ q : Fin (Fintype.card F) with q ≤ filterIdx locF locC y α j,
      y (sortedOrder (fun i => distFC locF locC i j) q) j := by
  classical
  have hex : ∃ p : ℕ, ∃ _ : p < Fintype.card F,
      α ≤ ∑ q : Fin (Fintype.card F) with
        q.1 ≤ p, y (sortedOrder (fun i => distFC locF locC i j) q) j :=
    exists_filterIdx_prop locF locC hα1 hy_cov
  have hspec := Nat.find_spec hex
  have hidx : filterIdx locF locC y α j = ⟨Nat.find hex, hspec.1⟩ := by
    unfold filterIdx
    dsimp only
    split_ifs
    exact Fin.ext rfl
  have hfilter :
      (Finset.univ.filter (fun q : Fin (Fintype.card F) => q ≤ filterIdx locF locC y α j)) =
        Finset.univ.filter (fun q : Fin (Fintype.card F) => q.1 ≤ Nat.find hex) := by
    ext q
    simp [hidx, Fin.le_def]
  rw [hfilter]
  exact hspec.2

private lemma sum_lt_filterIdx_lt_alpha {F C X : Type*} [Fintype F] [Nonempty F]
    [PseudoMetricSpace X] (locF : F → X) (locC : C → X) {y : F → C → ℝ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {j : C} (hy_cov : 1 ≤ ∑ i : F, y i j) :
    ∑ q : Fin (Fintype.card F) with q < filterIdx locF locC y α j,
      y (sortedOrder (fun i => distFC locF locC i j) q) j < α := by
  classical
  let P : ℕ → Prop := fun p =>
    ∃ hp : p < Fintype.card F,
      α ≤ ∑ q : Fin (Fintype.card F) with
        q.1 ≤ p, y (sortedOrder (fun i => distFC locF locC i j) q) j
  have hex : ∃ p, P p := exists_filterIdx_prop locF locC hα1 hy_cov
  have hspec := Nat.find_spec hex
  have hidx : filterIdx locF locC y α j = ⟨Nat.find hex, hspec.1⟩ := by
    unfold filterIdx
    dsimp only
    split_ifs with h
    · exact Fin.ext rfl
    · exact absurd hex h
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · have hemp :
        (Finset.univ.filter (fun q : Fin (Fintype.card F) =>
          q < filterIdx locF locC y α j)) = ∅ := by
      ext q
      simp [hidx, h0]
    rw [hemp, Finset.sum_empty]
    exact hα0
  · have hnot : ¬ P (Nat.find hex - 1) :=
      Nat.find_min hex (Nat.sub_lt hpos zero_lt_one)
    have hlt_lt : Nat.find hex - 1 < Fintype.card F :=
      lt_trans (Nat.sub_lt hpos zero_lt_one) hspec.1
    have hsum_lt :
        ∑ q : Fin (Fintype.card F) with q.1 ≤ Nat.find hex - 1,
          y (sortedOrder (fun i => distFC locF locC i j) q) j < α := by
      by_contra hge
      exact hnot ⟨hlt_lt, not_lt.1 hge⟩
    have hfilter :
        (Finset.univ.filter (fun q : Fin (Fintype.card F) =>
          q < filterIdx locF locC y α j)) =
          Finset.univ.filter (fun q : Fin (Fintype.card F) => q.1 ≤ Nat.find hex - 1) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hidx, Fin.lt_def]
      omega
    rw [hfilter]
    exact hsum_lt

private lemma filteredAssign_le_div {F C X : Type*} [Fintype F] [Nonempty F] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) {y : F → C → ℝ} (hy_nn : ∀ i j, 0 ≤ y i j)
    {α : ℝ} (hα0 : 0 < α) (i : F) (j : C) :
    filteredAssign locF locC y α i j ≤ y i j / α := by
  rw [filteredAssign_apply]
  dsimp only
  split_ifs
  · exact le_rfl
  · exact div_nonneg (hy_nn i j) (le_of_lt hα0)

/-- The filtered solution `(filteredSupply x α, filteredAssign locF locC y α)` is feasible for
`Static-SCRFL`. -/
theorem filtered_isStaticSCRFLFeasible {F C X : Type*} [Fintype F] [Nonempty F] [Fintype C]
    [PseudoMetricSpace X] (locF : F → X) (locC : C → X) {k : ℕ} {x : F → ℝ} {y : F → C → ℝ}
    (hfeas : IsStaticSCRFLFeasible k x y) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsStaticSCRFLFeasible k (filteredSupply x α) (filteredAssign locF locC y α) := by
  rw [isStaticSCRFLFeasible_iff] at hfeas ⊢
  obtain ⟨hy_cov, hcap, hx_nn, hy_nn⟩ := hfeas
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    let e := sortedOrder (fun i' => distFC locF locC i' j)
    rw [← Equiv.sum_comp e]
    calc (1 : ℝ) = α / α := (div_self (ne_of_gt hα0)).symm
      _ ≤ (∑ q : Fin (Fintype.card F) with q ≤ filterIdx locF locC y α j, y (e q) j) / α :=
          div_le_div_of_nonneg_right (alpha_le_sum_le_filterIdx locF locC hα1 (hy_cov j))
            (le_of_lt hα0)
      _ = ∑ q : Fin (Fintype.card F),
            if q ≤ filterIdx locF locC y α j then y (e q) j / α else 0 := by
          simp only [div_eq_mul_inv, Finset.sum_mul, Finset.sum_filter, ite_mul, zero_mul]
      _ = ∑ q : Fin (Fintype.card F), filteredAssign locF locC y α (e q) j := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [filteredAssign_apply]
          dsimp only
          simp [e]
  · intro i
    rw [worstCaseScenarioValue_le_iff]
    intro S hS
    rw [filteredSupply_apply]
    calc ∑ j ∈ S, filteredAssign locF locC y α i j
        ≤ ∑ j ∈ S, y i j / α :=
          Finset.sum_le_sum fun j _ => filteredAssign_le_div locF locC hy_nn hα0 i j
      _ = (∑ j ∈ S, y i j) / α := by simp only [div_eq_mul_inv, ← Finset.sum_mul]
      _ ≤ x i / α := div_le_div_of_nonneg_right
          (le_trans (le_worstCaseScenarioValue (fun S' => ∑ j ∈ S', y i j) hS) (hcap i))
          (le_of_lt hα0)
  · intro i
    rw [filteredSupply_apply]
    exact div_nonneg (hx_nn i) (le_of_lt hα0)
  · intro i j
    rw [filteredAssign_apply]
    dsimp only
    split_ifs
    · exact div_nonneg (hy_nn i j) (le_of_lt hα0)
    · exact le_rfl

/-- Any facility-client edge carrying positive flow in `filteredAssign` has distance at most
`filterRadius`. -/
theorem distFC_le_filterRadius_of_filteredAssign_pos {F C X : Type*} [Fintype F] [Nonempty F]
    [PseudoMetricSpace X] (locF : F → X) (locC : C → X) {y : F → C → ℝ} {α : ℝ}
    {i : F} {j : C} (hpos : 0 < filteredAssign locF locC y α i j) :
    distFC locF locC i j ≤ filterRadius locF locC y α j := by
  rw [filteredAssign_apply] at hpos
  dsimp only at hpos
  split_ifs at hpos with hle
  · rw [filterRadius_def]
    let e := sortedOrder (fun i' => distFC locF locC i' j)
    have hmono := sortedOrder_mono (fun i' => distFC locF locC i' j) hle
    simpa [e] using hmono
  · linarith

/-- Markov bound on the filtering radius relative to the original static assignment cost:
`(1 - α) * g_j ≤ clientStaticCost locF locC y j`. -/
theorem one_sub_mul_filterRadius_le_clientStaticCost {F C X : Type*} [Fintype F] [Nonempty F]
    [PseudoMetricSpace X] (locF : F → X) (locC : C → X) {y : F → C → ℝ}
    (hy_nn : ∀ i j, 0 ≤ y i j) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {j : C}
    (hy_cov : 1 ≤ ∑ i : F, y i j) :
    (1 - α) * filterRadius locF locC y α j ≤ clientStaticCost locF locC y j := by
  classical
  let e := sortedOrder (fun i => distFC locF locC i j)
  let pStar := filterIdx locF locC y α j
  have hlt_alpha := sum_lt_filterIdx_lt_alpha locF locC hα0 hα1 hy_cov
  have hsplit :
      (∑ q : Fin (Fintype.card F) with q < pStar, y (e q) j) +
        (∑ q : Fin (Fintype.card F) with pStar ≤ q, y (e q) j) = ∑ i : F, y i j := by
    rw [← Equiv.sum_comp e]
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : q < pStar
    · simp [hq, not_le.2 hq]
    · simp [hq, not_lt.1 hq]
  have htail_ge : 1 - α ≤ ∑ q : Fin (Fintype.card F) with pStar ≤ q, y (e q) j := by
    linarith [hy_cov]
  rw [clientStaticCost_def, ← Equiv.sum_comp e]
  calc (1 - α) * filterRadius locF locC y α j
      ≤ (∑ q : Fin (Fintype.card F) with pStar ≤ q, y (e q) j) *
          filterRadius locF locC y α j :=
        mul_le_mul_of_nonneg_right htail_ge (filterRadius_nonneg locF locC y α j)
    _ = ∑ q : Fin (Fintype.card F) with pStar ≤ q, filterRadius locF locC y α j * y (e q) j := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ => mul_comm _ _
    _ ≤ ∑ q : Fin (Fintype.card F) with pStar ≤ q, distFC locF locC (e q) j * y (e q) j := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hqp : pStar ≤ q := (Finset.mem_filter.1 hq).2
        have hd : filterRadius locF locC y α j ≤ distFC locF locC (e q) j := by
          rw [filterRadius_def]
          exact sortedOrder_mono (fun i => distFC locF locC i j) hqp
        exact mul_le_mul_of_nonneg_right hd (hy_nn _ _)
    _ ≤ ∑ q : Fin (Fintype.card F), distFC locF locC (e q) j * y (e q) j := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ => ?_
        exact mul_nonneg (distFC_nonneg _ _ _ _) (hy_nn _ _)

/-- Markov upper bound `filterRadius locF locC y α j ≤ (1 / (1 - α)) * clientStaticCost`. -/
theorem filterRadius_le_inv_one_sub_mul_clientStaticCost {F C X : Type*} [Fintype F] [Nonempty F]
    [PseudoMetricSpace X] (locF : F → X) (locC : C → X) {y : F → C → ℝ}
    (hy_nn : ∀ i j, 0 ≤ y i j) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {j : C}
    (hy_cov : 1 ≤ ∑ i : F, y i j) :
    filterRadius locF locC y α j ≤ (1 / (1 - α)) * clientStaticCost locF locC y j := by
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  have h := one_sub_mul_filterRadius_le_clientStaticCost locF locC hy_nn hα0 hα1 hy_cov
  rw [one_div, inv_mul_eq_div, le_div_iff₀' h1α]
  exact h

/-- Scaling identity for the filtered first-stage cost. -/
theorem firstStageCost_filteredSupply {F : Type*} [Fintype F] (cost : F → ℝ) (x : F → ℝ)
    (α : ℝ) :
    firstStageCost cost (filteredSupply x α) = (1 / α) * firstStageCost cost x := by
  rw [firstStageCost_def, firstStageCost_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [filteredSupply_apply]
  ring

/-- Upper bound on the worst-case static assignment cost of `filteredAssign`. -/
theorem worstCaseStaticAssignCost_filteredAssign_le {F C X : Type*} [Fintype F] [Nonempty F]
    [Fintype C] [PseudoMetricSpace X] (locF : F → X) (locC : C → X) {y : F → C → ℝ}
    (hy_nn : ∀ i j, 0 ≤ y i j) {α : ℝ} (hα0 : 0 < α) (k : ℕ) :
    worstCaseStaticAssignCost locF locC (filteredAssign locF locC y α) k ≤
      (1 / α) * worstCaseStaticAssignCost locF locC y k := by
  rw [worstCaseStaticAssignCost_def, worstCaseStaticAssignCost_def, worstCaseScenarioValue_le_iff]
  intro S hS
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_worstCaseScenarioValue (fun S' => ∑ j ∈ S', clientStaticCost locF locC y j) hS)
    (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [clientStaticCost_def, clientStaticCost_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc distFC locF locC i j * filteredAssign locF locC y α i j
      ≤ distFC locF locC i j * (y i j / α) :=
        mul_le_mul_of_nonneg_left (filteredAssign_le_div locF locC hy_nn hα0 i j)
          (distFC_nonneg _ _ _ _)
    _ = (1 / α) * (distFC locF locC i j * y i j) := by ring

end Filtering

end Papers.arxiv_2011_04925
end
