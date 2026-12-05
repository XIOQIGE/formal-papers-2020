module

public import Papers.arxiv_2010_16381.BoundarySingularities

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boundary Singularity Angle Ranges, Regime Monotonicity, Witnesses, and Source Discrepancies

This module derives the explicit corner-angle intervals, non-overlapping partitions of
$(0, 2\pi]$, regime nesting and monotonicity inequalities, concrete polygonal optimality witnesses,
and formal counterexamples to compiled-source discrepancies for the piecewise-smooth boundary
singular energy model of Macq, Reberol, Henrotte, Beaufort, Chemin, Remacle, and Van Schaftingen,
*Ginzburg-Landau energy and placement of singularities in generated cross fields*
(`arXiv:2010.16381`, Section 3.2 and Appendix Section 5.1).

## Main declarations

- `balanced_bounds_iff`, `scarce_bounds_iff`, `excess_bounds_iff`: general angle-interval
  equivalences for the balanced, scarce, and excess optimality inequalities.
- `balanced_zero_iff`, `balanced_quarter_iff`, `balanced_overlap_mem_three_pi_div_four`,
  `scarce_zero_iff`, `scarce_quarter_iff`, `scarce_quarter_mem_three_pi_div_four`,
  `excess_zero_iff`, `excess_quarter_iff`: explicit $k = 0$ and $k = 1/4$ angle intervals and
  membership of the heuristic angle $3\pi/4$.
- `scarce_partition_cover`, `scarce_partition_disjoint`, `excess_partition_cover`,
  `excess_partition_disjoint`: complete non-overlapping quarter-integer partitions of $(0, 2\pi]$
  in the scarce and excess regimes.
- `scarce_bounds_imp_balanced_bounds`, `excess_bounds_imp_balanced_bounds`,
  `excess_le_scarce_of_quarterInt`, `sum_excess_le_sum_scarce`, `regime_switch_moves_toward_chi`:
  regime nesting, pointwise/summed excess-vs-scarce monotonicity, and movement toward $\chi$.
- `square_optimal_balanced_witness`, `triangle_optimal_scarce_witness`,
  `pentagon_optimal_excess_witness`, `hexagon_optimal_excess_witness`: global optimality witnesses
  on regular convex polygons across all three regimes.
- `erratum_section32_interior_factor_two`, `erratum_excess_three_pi_div_four_not_mem`,
  `erratum_demo_rare_reversed_inequality`: formal counterexamples for three compiled-source
  discrepancies in `arXiv:2010.16381`.

## Source correspondence

- `plos_latex_template.tex` (`arXiv:2010.16381`):
  - Section 3.2: explicit $k = 0$ and $k = 1/4$ angle intervals, partitions of
    $(0, 2\pi]$, regime nesting/monotonicity, and polygonal optimality witnesses.
  - Appendix Section 5.1.2: reversed-inequality discrepancy.

## Formalization Notes

1. Section 3.2 (, `arXiv:2010.16381`) prints interior energy
   $(1/(2\pi))\sum_j (2\pi|l_j|)^2$, missing the factor $1/2$ relative to Appendix Section 5.1;
   under that printed formula, $\alpha = 9\pi/10$, $\chi = 1$, $k = 1/4$, $l = [1/4, 1/4, 1/4]$
   is globally optimal with $\sum k_i < \chi$ yet violates Theorem 3.2.2
   (`erratum_section32_interior_factor_two`).
2. Section 3.2 (, after Theorem 3.2.3, `arXiv:2010.16381`) states that
   $3\pi/4$ belongs to $[2\pi/9, 2\pi/3]$, whereas $3\pi/4 \in (2\pi/3, 10\pi/9)$
   (`erratum_excess_three_pi_div_four_not_mem`).
3. Appendix Section 5.1.2 (, `arXiv:2010.16381`) reverses $\ge$ to $\le$,
   yielding the unsatisfiable pair $1/8 \le \pm(1/2 + (\alpha_f/(2\pi))(1/8 - 1) - k_f)$, both
   branches failing on $\alpha = \pi/3$, $k = 1/4$ (`erratum_demo_rare_reversed_inequality`).
-/

public section

noncomputable section

open Real Finset

namespace Papers.arxiv_2010_16381

/-! ### Section 1: Explicit angle-interval equivalences and non-overlapping partitions -/

/-- Rescaling affine lower and upper bounds on `α / (2π)` into a closed interval for `α`. -/
private theorem angle_bounds_iff {α k c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ((1 - 1 / 4) / 2 - c₁ * (α / (2 * Real.pi)) ≤ k ∧
      k ≤ (1 + 1 / 4) / 2 - c₂ * (α / (2 * Real.pi))) ↔
      (2 * ((1 - 1 / 4) / 2 - k) / c₁) * Real.pi ≤ α ∧
        α ≤ (2 * ((1 + 1 / 4) / 2 - k) / c₂) * Real.pi := by
  have h1 : (1 - 1 / 4) / 2 - c₁ * (α / (2 * Real.pi)) ≤ k ↔
      (2 * ((1 - 1 / 4) / 2 - k) / c₁) * Real.pi ≤ α := by
    have hpos : 0 < 2 * Real.pi / c₁ := div_pos (by positivity) hc₁
    rw [show (1 - 1 / 4) / 2 - c₁ * (α / (2 * Real.pi)) ≤ k ↔
        (1 - 1 / 4) / 2 - k ≤ c₁ * (α / (2 * Real.pi)) by constructor <;> intro h <;> linarith,
      ← mul_le_mul_iff_right₀ hpos,
      show 2 * Real.pi / c₁ * ((1 - 1 / 4) / 2 - k) =
        2 * ((1 - 1 / 4) / 2 - k) / c₁ * Real.pi by ring,
      show 2 * Real.pi / c₁ * (c₁ * (α / (2 * Real.pi))) = α by
        field_simp [ne_of_gt hc₁, Real.pi_ne_zero]]
  have h2 : k ≤ (1 + 1 / 4) / 2 - c₂ * (α / (2 * Real.pi)) ↔
      α ≤ (2 * ((1 + 1 / 4) / 2 - k) / c₂) * Real.pi := by
    have hpos : 0 < 2 * Real.pi / c₂ := div_pos (by positivity) hc₂
    rw [show k ≤ (1 + 1 / 4) / 2 - c₂ * (α / (2 * Real.pi)) ↔
        c₂ * (α / (2 * Real.pi)) ≤ (1 + 1 / 4) / 2 - k by constructor <;> intro h <;> linarith,
      ← mul_le_mul_iff_right₀ hpos,
      show 2 * Real.pi / c₂ * (c₂ * (α / (2 * Real.pi))) = α by
        field_simp [ne_of_gt hc₂, Real.pi_ne_zero],
      show 2 * Real.pi / c₂ * ((1 + 1 / 4) / 2 - k) =
        2 * ((1 + 1 / 4) / 2 - k) / c₂ * Real.pi by ring]
  exact and_congr h1 h2

/-- Equivalence rewriting the balanced boundary optimality inequalities for index `k` as an
explicit closed interval for the corner angle `α`. -/
theorem balanced_bounds_iff (α k : ℝ) :
    ((1 - 1 / 4) / 2 - (1 + 1 / 8) * (α / (2 * Real.pi)) ≤ k ∧
      k ≤ (1 + 1 / 4) / 2 - (1 - 1 / 8) * (α / (2 * Real.pi))) ↔
      (6 - 16 * k) * Real.pi / 9 ≤ α ∧ α ≤ (10 - 16 * k) * Real.pi / 7 := by
  rw [angle_bounds_iff (by norm_num : (0 : ℝ) < 1 + 1 / 8) (by norm_num : (0 : ℝ) < 1 - 1 / 8),
    show 2 * ((1 - 1 / 4) / 2 - k) / (1 + 1 / 8) * Real.pi = (6 - 16 * k) * Real.pi / 9 by ring,
    show 2 * ((1 + 1 / 4) / 2 - k) / (1 - 1 / 8) * Real.pi = (10 - 16 * k) * Real.pi / 7 by ring]

/-- Equivalence rewriting the scarce boundary optimality inequalities for index `k` as an
explicit closed interval for the corner angle `α`. -/
theorem scarce_bounds_iff (α k : ℝ) :
    ((1 - 1 / 4) / 2 - (1 - 1 / 8) * (α / (2 * Real.pi)) ≤ k ∧
      k ≤ (1 + 1 / 4) / 2 - (1 - 1 / 8) * (α / (2 * Real.pi))) ↔
      (6 - 16 * k) * Real.pi / 7 ≤ α ∧ α ≤ (10 - 16 * k) * Real.pi / 7 := by
  rw [angle_bounds_iff (by norm_num : (0 : ℝ) < 1 - 1 / 8) (by norm_num : (0 : ℝ) < 1 - 1 / 8),
    show 2 * ((1 - 1 / 4) / 2 - k) / (1 - 1 / 8) * Real.pi = (6 - 16 * k) * Real.pi / 7 by ring,
    show 2 * ((1 + 1 / 4) / 2 - k) / (1 - 1 / 8) * Real.pi = (10 - 16 * k) * Real.pi / 7 by ring]

/-- Equivalence rewriting the excess boundary optimality inequalities for index `k` as an
explicit closed interval for the corner angle `α`. -/
theorem excess_bounds_iff (α k : ℝ) :
    ((1 - 1 / 4) / 2 - (1 + 1 / 8) * (α / (2 * Real.pi)) ≤ k ∧
      k ≤ (1 + 1 / 4) / 2 - (1 + 1 / 8) * (α / (2 * Real.pi))) ↔
      (6 - 16 * k) * Real.pi / 9 ≤ α ∧ α ≤ (10 - 16 * k) * Real.pi / 9 := by
  rw [angle_bounds_iff (by norm_num : (0 : ℝ) < 1 + 1 / 8) (by norm_num : (0 : ℝ) < 1 + 1 / 8),
    show 2 * ((1 - 1 / 4) / 2 - k) / (1 + 1 / 8) * Real.pi = (6 - 16 * k) * Real.pi / 9 by ring,
    show 2 * ((1 + 1 / 4) / 2 - k) / (1 + 1 / 8) * Real.pi = (10 - 16 * k) * Real.pi / 9 by ring]

/-- In the balanced regime, index `k = 0` satisfies the optimality bounds if and only if
`2π / 3 ≤ α ≤ 10π / 7`. -/
theorem balanced_zero_iff (α : ℝ) :
    ((1 - 1 / 4) / 2 - (1 + 1 / 8) * (α / (2 * Real.pi)) ≤ 0 ∧
      0 ≤ (1 + 1 / 4) / 2 - (1 - 1 / 8) * (α / (2 * Real.pi))) ↔
      2 * Real.pi / 3 ≤ α ∧ α ≤ 10 * Real.pi / 7 := by
  rw [balanced_bounds_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- In the balanced regime, index `k = 1 / 4` satisfies the optimality bounds if and only if
`2π / 9 ≤ α ≤ 6π / 7`. -/
theorem balanced_quarter_iff (α : ℝ) :
    ((1 - 1 / 4) / 2 - (1 + 1 / 8) * (α / (2 * Real.pi)) ≤ 1 / 4 ∧
      1 / 4 ≤ (1 + 1 / 4) / 2 - (1 - 1 / 8) * (α / (2 * Real.pi))) ↔
      2 * Real.pi / 9 ≤ α ∧ α ≤ 6 * Real.pi / 7 := by
  rw [balanced_bounds_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- The heuristic limit angle `3π / 4` lies in the balanced overlap interval `[2π / 3, 6π / 7]`,
which is contained in the intersection of the `k = 0` and `k = 1 / 4` balanced intervals. -/
theorem balanced_overlap_mem_three_pi_div_four :
    3 * Real.pi / 4 ∈ Set.Icc (2 * Real.pi / 3) (6 * Real.pi / 7) ∧
      Set.Icc (2 * Real.pi / 3) (6 * Real.pi / 7) ⊆
        Set.Icc (2 * Real.pi / 3) (10 * Real.pi / 7) ∩
          Set.Icc (2 * Real.pi / 9) (6 * Real.pi / 7) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨⟨by linarith, by linarith⟩, fun x hx ↦ ⟨⟨hx.1, by linarith [hx.2]⟩,
    ⟨by linarith [hx.1], hx.2⟩⟩⟩

/-- In the scarce regime, index `k = 0` satisfies the optimality bounds if and only if
`6π / 7 ≤ α ≤ 10π / 7`. -/
theorem scarce_zero_iff (α : ℝ) :
    ((1 - 1 / 4) / 2 - (1 - 1 / 8) * (α / (2 * Real.pi)) ≤ 0 ∧
      0 ≤ (1 + 1 / 4) / 2 - (1 - 1 / 8) * (α / (2 * Real.pi))) ↔
      6 * Real.pi / 7 ≤ α ∧ α ≤ 10 * Real.pi / 7 := by
  rw [scarce_bounds_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- In the scarce regime, index `k = 1 / 4` satisfies the optimality bounds if and only if
`2π / 7 ≤ α ≤ 6π / 7`. -/
theorem scarce_quarter_iff (α : ℝ) :
    ((1 - 1 / 4) / 2 - (1 - 1 / 8) * (α / (2 * Real.pi)) ≤ 1 / 4 ∧
      1 / 4 ≤ (1 + 1 / 4) / 2 - (1 - 1 / 8) * (α / (2 * Real.pi))) ↔
      2 * Real.pi / 7 ≤ α ∧ α ≤ 6 * Real.pi / 7 := by
  rw [scarce_bounds_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- The heuristic limit angle `3π / 4` belongs to the scarce `k = 1 / 4` interval
`[2π / 7, 6π / 7]`. -/
theorem scarce_quarter_mem_three_pi_div_four :
    3 * Real.pi / 4 ∈ Set.Icc (2 * Real.pi / 7) (6 * Real.pi / 7) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  exact ⟨by linarith, by linarith⟩

/-- In the excess regime, index `k = 0` satisfies the optimality bounds if and only if
`2π / 3 ≤ α ≤ 10π / 9`. -/
theorem excess_zero_iff (α : ℝ) :
    ((1 - 1 / 4) / 2 - (1 + 1 / 8) * (α / (2 * Real.pi)) ≤ 0 ∧
      0 ≤ (1 + 1 / 4) / 2 - (1 + 1 / 8) * (α / (2 * Real.pi))) ↔
      2 * Real.pi / 3 ≤ α ∧ α ≤ 10 * Real.pi / 9 := by
  rw [excess_bounds_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- In the excess regime, index `k = 1 / 4` satisfies the optimality bounds if and only if
`2π / 9 ≤ α ≤ 2π / 3`. -/
theorem excess_quarter_iff (α : ℝ) :
    ((1 - 1 / 4) / 2 - (1 + 1 / 8) * (α / (2 * Real.pi)) ≤ 1 / 4 ∧
      1 / 4 ≤ (1 + 1 / 4) / 2 - (1 + 1 / 8) * (α / (2 * Real.pi))) ↔
      2 * Real.pi / 9 ≤ α ∧ α ≤ 2 * Real.pi / 3 := by
  rw [excess_bounds_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Two quarter-integers in the open and closed versions of a quarter-width interval coincide. -/
private theorem quarterInt_eq_of_width_quarter {a k₁ k₂ : ℝ}
    (hk₁ : IsQuarterInt k₁) (hk₂ : IsQuarterInt k₂)
    (h₁ : a < k₁ ∧ k₁ < a + 1 / 4) (h₂ : a ≤ k₂ ∧ k₂ ≤ a + 1 / 4) :
    k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hk₁.quarter_le_sub_of_lt hk₂ hlt]
  · linarith [hk₂.quarter_le_sub_of_lt hk₁ hgt]

/-- Complete cover of `(0, 2π]` by the four scarce optimality intervals at breakpoints
`2π / 7`, `6π / 7`, and `10π / 7`, with indices `k ∈ {1 / 2, 1 / 4, 0, -1 / 4}`. -/
theorem scarce_partition_cover {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2 * Real.pi) :
    (α ∈ Set.Ioc 0 (2 * Real.pi / 7) ∧
      ((1 - 1 / 4) / 2 - (1 - 1 / 8) * (α / (2 * Real.pi)) ≤ 1 / 2 ∧
        1 / 2 ≤ (1 + 1 / 4) / 2 - (1 - 1 / 8) * (α / (2 * Real.pi)))) ∨
    (α ∈ Set.Icc (2 * Real.pi / 7) (6 * Real.pi / 7) ∧
      ((1 - 1 / 4) / 2 - (1 - 1 / 8) * (α / (2 * Real.pi)) ≤ 1 / 4 ∧
        1 / 4 ≤ (1 + 1 / 4) / 2 - (1 - 1 / 8) * (α / (2 * Real.pi)))) ∨
    (α ∈ Set.Icc (6 * Real.pi / 7) (10 * Real.pi / 7) ∧
      ((1 - 1 / 4) / 2 - (1 - 1 / 8) * (α / (2 * Real.pi)) ≤ 0 ∧
        0 ≤ (1 + 1 / 4) / 2 - (1 - 1 / 8) * (α / (2 * Real.pi)))) ∨
    (α ∈ Set.Icc (10 * Real.pi / 7) (2 * Real.pi) ∧
      ((1 - 1 / 4) / 2 - (1 - 1 / 8) * (α / (2 * Real.pi)) ≤ -(1 / 4) ∧
        -(1 / 4) ≤ (1 + 1 / 4) / 2 - (1 - 1 / 8) * (α / (2 * Real.pi)))) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  by_cases h1 : α ≤ 2 * Real.pi / 7
  · left
    exact ⟨⟨hα0, h1⟩, (scarce_bounds_iff α (1 / 2)).2 ⟨by linarith, by linarith⟩⟩
  · by_cases h2 : α ≤ 6 * Real.pi / 7
    · right; left
      exact ⟨⟨by linarith, h2⟩, (scarce_quarter_iff α).2 ⟨by linarith, h2⟩⟩
    · by_cases h3 : α ≤ 10 * Real.pi / 7
      · right; right; left
        exact ⟨⟨by linarith, h3⟩, (scarce_zero_iff α).2 ⟨by linarith, h3⟩⟩
      · right; right; right
        exact ⟨⟨by linarith, hα2⟩,
          (scarce_bounds_iff α (-(1 / 4))).2 ⟨by linarith, by linarith⟩⟩

/-- Disjointness of scarce optimality intervals on strict interiors: if a quarter-integer `k₁`
lies strictly inside the scarce bounds at `α` and a quarter-integer `k₂` satisfies the closed
scarce bounds at `α`, then `k₁ = k₂`. -/
theorem scarce_partition_disjoint {α k₁ k₂ : ℝ}
    (hk₁ : IsQuarterInt k₁) (hk₂ : IsQuarterInt k₂)
    (h₁ : (1 - 1 / 4) / 2 - (1 - 1 / 8) * (α / (2 * Real.pi)) < k₁ ∧
      k₁ < (1 + 1 / 4) / 2 - (1 - 1 / 8) * (α / (2 * Real.pi)))
    (h₂ : (1 - 1 / 4) / 2 - (1 - 1 / 8) * (α / (2 * Real.pi)) ≤ k₂ ∧
      k₂ ≤ (1 + 1 / 4) / 2 - (1 - 1 / 8) * (α / (2 * Real.pi))) :
    k₁ = k₂ :=
  quarterInt_eq_of_width_quarter hk₁ hk₂ ⟨h₁.1, by linarith [h₁.2]⟩ ⟨h₂.1, by linarith [h₂.2]⟩

/-- Complete cover of `(0, 2π]` by the five excess optimality intervals at breakpoints
`2π / 9`, `2π / 3`, `10π / 9`, and `14π / 9`, with indices
`k ∈ {1 / 2, 1 / 4, 0, -1 / 4, -1 / 2}`. -/
theorem excess_partition_cover {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2 * Real.pi) :
    (α ∈ Set.Ioc 0 (2 * Real.pi / 9) ∧
      ((1 - 1 / 4) / 2 - (1 + 1 / 8) * (α / (2 * Real.pi)) ≤ 1 / 2 ∧
        1 / 2 ≤ (1 + 1 / 4) / 2 - (1 + 1 / 8) * (α / (2 * Real.pi)))) ∨
    (α ∈ Set.Icc (2 * Real.pi / 9) (2 * Real.pi / 3) ∧
      ((1 - 1 / 4) / 2 - (1 + 1 / 8) * (α / (2 * Real.pi)) ≤ 1 / 4 ∧
        1 / 4 ≤ (1 + 1 / 4) / 2 - (1 + 1 / 8) * (α / (2 * Real.pi)))) ∨
    (α ∈ Set.Icc (2 * Real.pi / 3) (10 * Real.pi / 9) ∧
      ((1 - 1 / 4) / 2 - (1 + 1 / 8) * (α / (2 * Real.pi)) ≤ 0 ∧
        0 ≤ (1 + 1 / 4) / 2 - (1 + 1 / 8) * (α / (2 * Real.pi)))) ∨
    (α ∈ Set.Icc (10 * Real.pi / 9) (14 * Real.pi / 9) ∧
      ((1 - 1 / 4) / 2 - (1 + 1 / 8) * (α / (2 * Real.pi)) ≤ -(1 / 4) ∧
        -(1 / 4) ≤ (1 + 1 / 4) / 2 - (1 + 1 / 8) * (α / (2 * Real.pi)))) ∨
    (α ∈ Set.Icc (14 * Real.pi / 9) (2 * Real.pi) ∧
      ((1 - 1 / 4) / 2 - (1 + 1 / 8) * (α / (2 * Real.pi)) ≤ -(1 / 2) ∧
        -(1 / 2) ≤ (1 + 1 / 4) / 2 - (1 + 1 / 8) * (α / (2 * Real.pi)))) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  by_cases h1 : α ≤ 2 * Real.pi / 9
  · left
    exact ⟨⟨hα0, h1⟩, (excess_bounds_iff α (1 / 2)).2 ⟨by linarith, by linarith⟩⟩
  · by_cases h2 : α ≤ 2 * Real.pi / 3
    · right; left
      exact ⟨⟨by linarith, h2⟩, (excess_quarter_iff α).2 ⟨by linarith, h2⟩⟩
    · by_cases h3 : α ≤ 10 * Real.pi / 9
      · right; right; left
        exact ⟨⟨by linarith, h3⟩, (excess_zero_iff α).2 ⟨by linarith, h3⟩⟩
      · by_cases h4 : α ≤ 14 * Real.pi / 9
        · right; right; right; left
          exact ⟨⟨by linarith, h4⟩,
            (excess_bounds_iff α (-(1 / 4))).2 ⟨by linarith, by linarith⟩⟩
        · right; right; right; right
          exact ⟨⟨by linarith, hα2⟩,
            (excess_bounds_iff α (-(1 / 2))).2 ⟨by linarith, by linarith⟩⟩

/-- Disjointness of excess optimality intervals on strict interiors: if a quarter-integer `k₁`
lies strictly inside the excess bounds at `α` and a quarter-integer `k₂` satisfies the closed
excess bounds at `α`, then `k₁ = k₂`. -/
theorem excess_partition_disjoint {α k₁ k₂ : ℝ}
    (hk₁ : IsQuarterInt k₁) (hk₂ : IsQuarterInt k₂)
    (h₁ : (1 - 1 / 4) / 2 - (1 + 1 / 8) * (α / (2 * Real.pi)) < k₁ ∧
      k₁ < (1 + 1 / 4) / 2 - (1 + 1 / 8) * (α / (2 * Real.pi)))
    (h₂ : (1 - 1 / 4) / 2 - (1 + 1 / 8) * (α / (2 * Real.pi)) ≤ k₂ ∧
      k₂ ≤ (1 + 1 / 4) / 2 - (1 + 1 / 8) * (α / (2 * Real.pi))) :
    k₁ = k₂ :=
  quarterInt_eq_of_width_quarter hk₁ hk₂ ⟨h₁.1, by linarith [h₁.2]⟩ ⟨h₂.1, by linarith [h₂.2]⟩

/-! ### Section 2: Regime nesting and monotonicity -/

/-- For any positive corner angle `α`, every index `k` satisfying the scarce optimality bounds
also satisfies the balanced optimality bounds. -/
theorem scarce_bounds_imp_balanced_bounds {α k : ℝ} (hα : 0 < α)
    (h : (1 - 1 / 4) / 2 - (1 - 1 / 8) * (α / (2 * Real.pi)) ≤ k ∧
      k ≤ (1 + 1 / 4) / 2 - (1 - 1 / 8) * (α / (2 * Real.pi))) :
    (1 - 1 / 4) / 2 - (1 + 1 / 8) * (α / (2 * Real.pi)) ≤ k ∧
      k ≤ (1 + 1 / 4) / 2 - (1 - 1 / 8) * (α / (2 * Real.pi)) := by
  have hu : 0 < α / (2 * Real.pi) := div_pos hα (by positivity)
  exact ⟨by linarith [h.1], h.2⟩

/-- For any positive corner angle `α`, every index `k` satisfying the excess optimality bounds
also satisfies the balanced optimality bounds. -/
theorem excess_bounds_imp_balanced_bounds {α k : ℝ} (hα : 0 < α)
    (h : (1 - 1 / 4) / 2 - (1 + 1 / 8) * (α / (2 * Real.pi)) ≤ k ∧
      k ≤ (1 + 1 / 4) / 2 - (1 + 1 / 8) * (α / (2 * Real.pi))) :
    (1 - 1 / 4) / 2 - (1 + 1 / 8) * (α / (2 * Real.pi)) ≤ k ∧
      k ≤ (1 + 1 / 4) / 2 - (1 - 1 / 8) * (α / (2 * Real.pi)) := by
  have hu : 0 < α / (2 * Real.pi) := div_pos hα (by positivity)
  exact ⟨h.1, by linarith [h.2]⟩

/-- Pointwise regime monotonicity: at any positive corner angle `α`, any quarter-integer `k_e`
satisfying the excess bounds is at most any quarter-integer `k_s` satisfying the scarce bounds. -/
theorem excess_le_scarce_of_quarterInt {α k_e k_s : ℝ} (hα : 0 < α)
    (hke : IsQuarterInt k_e) (hks : IsQuarterInt k_s)
    (he : (1 - 1 / 4) / 2 - (1 + 1 / 8) * (α / (2 * Real.pi)) ≤ k_e ∧
      k_e ≤ (1 + 1 / 4) / 2 - (1 + 1 / 8) * (α / (2 * Real.pi)))
    (hs : (1 - 1 / 4) / 2 - (1 - 1 / 8) * (α / (2 * Real.pi)) ≤ k_s ∧
      k_s ≤ (1 + 1 / 4) / 2 - (1 - 1 / 8) * (α / (2 * Real.pi))) :
    k_e ≤ k_s := by
  have hu : 0 < α / (2 * Real.pi) := div_pos hα (by positivity)
  by_contra hnot
  push Not at hnot
  have hgap := hks.quarter_le_sub_of_lt hke hnot
  linarith [he.2, hs.1]

/-- Summed regime monotonicity across all `m` boundary corners: the total boundary index of any
quarter-integer excess-bound assignment is at most that of any quarter-integer scarce-bound
assignment. -/
theorem sum_excess_le_sum_scarce {m : ℕ} {α k_e k_s : Fin m → ℝ}
    (hα : ∀ i, 0 < α i)
    (hke : ∀ i, IsQuarterInt (k_e i)) (hks : ∀ i, IsQuarterInt (k_s i))
    (he : ∀ i, (1 - 1 / 4) / 2 - (1 + 1 / 8) * (α i / (2 * Real.pi)) ≤ k_e i ∧
      k_e i ≤ (1 + 1 / 4) / 2 - (1 + 1 / 8) * (α i / (2 * Real.pi)))
    (hs : ∀ i, (1 - 1 / 4) / 2 - (1 - 1 / 8) * (α i / (2 * Real.pi)) ≤ k_s i ∧
      k_s i ≤ (1 + 1 / 4) / 2 - (1 - 1 / 8) * (α i / (2 * Real.pi))) :
    ∑ i, k_e i ≤ ∑ i, k_s i :=
  Finset.sum_le_sum fun i _ ↦
    excess_le_scarce_of_quarterInt (hα i) (hke i) (hks i) (he i) (hs i)

/-- Monotonicity of the Poincaré–Hopf discrepancy under regime switching: whenever a
quarter-integer excess assignment `k_e` and scarce assignment `k_s` lie on the same side of `χ`,
selecting the matching regime reduces `|χ - ∑ i, k_i|`. -/
theorem regime_switch_moves_toward_chi {m : ℕ} {χ : ℝ} {α k_e k_s : Fin m → ℝ}
    (hα : ∀ i, 0 < α i)
    (hke : ∀ i, IsQuarterInt (k_e i)) (hks : ∀ i, IsQuarterInt (k_s i))
    (he : ∀ i, (1 - 1 / 4) / 2 - (1 + 1 / 8) * (α i / (2 * Real.pi)) ≤ k_e i ∧
      k_e i ≤ (1 + 1 / 4) / 2 - (1 + 1 / 8) * (α i / (2 * Real.pi)))
    (hs : ∀ i, (1 - 1 / 4) / 2 - (1 - 1 / 8) * (α i / (2 * Real.pi)) ≤ k_s i ∧
      k_s i ≤ (1 + 1 / 4) / 2 - (1 - 1 / 8) * (α i / (2 * Real.pi))) :
    (χ ≤ ∑ i, k_e i → |χ - ∑ i, k_e i| ≤ |χ - ∑ i, k_s i|) ∧
      (∑ i, k_s i ≤ χ → |χ - ∑ i, k_s i| ≤ |χ - ∑ i, k_e i|) := by
  have hle := sum_excess_le_sum_scarce hα hke hks he hs
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

/-! ### Section 3: Non-degenerate polygonal domain witnesses across all three regimes -/

/-- Balanced-regime global optimality witness on a square (`4` corners of angle `π / 2`, `χ = 1`,
`k = (1/4, 1/4, 1/4, 1/4)`, `l = []`), achieving zero total singular energy and `∑ k_i = 1`. -/
theorem square_optimal_balanced_witness :
    (∀ i : Fin 4, 0 < (fun _ : Fin 4 ↦ Real.pi / 2) i) ∧
    totalSingularEnergy (fun _ : Fin 4 ↦ Real.pi / 2) (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) [] = 0 ∧
    IsOptimalSingularConfig 1 (fun _ : Fin 4 ↦ Real.pi / 2) (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) [] ∧
    ∑ _ : Fin 4, (1 / 4 : ℝ) = 1 := by
  have hα : ∀ i : Fin 4, 0 < (fun _ : Fin 4 ↦ Real.pi / 2) i := fun _ ↦ by positivity
  have hsumk : ∑ _ : Fin 4, (1 / 4 : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hzero :
      totalSingularEnergy (fun _ : Fin 4 ↦ Real.pi / 2) (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) [] = 0 := by
    rw [totalSingularEnergy_def, boundarySingularEnergy_def, interiorSingularEnergy_nil]
    simp only [cornerSingularEnergy_half_pi_quarter, Finset.sum_const_zero, add_zero]
  refine ⟨hα, hzero, ?_, hsumk⟩
  rw [isOptimalSingularConfig_def]
  refine ⟨fun _ ↦ isQuarterInt_quarter, fun _ hx ↦ by simp at hx,
    by rw [List.sum_nil, add_zero]; exact hsumk, fun k' l' _ _ _ ↦ ?_⟩
  rw [hzero, totalSingularEnergy_def]
  linarith [boundarySingularEnergy_nonneg hα k', interiorSingularEnergy_nonneg l']

/-- Scarce-regime global optimality witness on an equilateral triangle (`3` corners of angle
`π / 3`, `χ = 1`, `k = (1/4, 1/4, 1/4)`, `l = [1/4]`), with `∑ k_i = 3 / 4 < 1`. -/
theorem triangle_optimal_scarce_witness :
    (∀ i : Fin 3, 0 < (fun _ : Fin 3 ↦ Real.pi / 3) i) ∧
    IsOptimalSingularConfig 1 (fun _ : Fin 3 ↦ Real.pi / 3)
      (fun _ : Fin 3 ↦ (1 / 4 : ℝ)) [1 / 4] ∧
    ∑ _ : Fin 3, (1 / 4 : ℝ) < 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hα : ∀ i : Fin 3, 0 < (fun _ : Fin 3 ↦ Real.pi / 3) i := fun _ ↦ by positivity
  have hsumk : ∑ _ : Fin 3, (1 / 4 : ℝ) = 3 / 4 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  refine ⟨hα, ?_, by linarith⟩
  refine isOptimalSingularConfig_of_scarce_bounds hα (fun _ ↦ isQuarterInt_quarter)
    (fun x hx ↦ by
      simp only [List.mem_singleton] at hx; rw [hx]; exact isQuarterInt_quarter)
    (by rw [List.sum_singleton, hsumk]; norm_num) ?_ (by linarith) (fun _ ↦ ?_)
  · rw [interiorSingularEnergy_singleton_quarter, List.sum_singleton,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    ring
  · exact (scarce_quarter_iff (Real.pi / 3)).2 ⟨by linarith, by linarith⟩

/-- Excess-regime global optimality witness on a regular pentagon (`5` corners of angle `3π / 5`,
`χ = 1`, `k = (1/4, 1/4, 1/4, 1/4, 1/4)`, `l = [-1/4]`), with `1 < ∑ k_i = 5 / 4`. -/
theorem pentagon_optimal_excess_witness :
    (∀ i : Fin 5, 0 < (fun _ : Fin 5 ↦ 3 * Real.pi / 5) i) ∧
    IsOptimalSingularConfig 1 (fun _ : Fin 5 ↦ 3 * Real.pi / 5)
      (fun _ : Fin 5 ↦ (1 / 4 : ℝ)) [-(1 / 4)] ∧
    1 < ∑ _ : Fin 5, (1 / 4 : ℝ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hα : ∀ i : Fin 5, 0 < (fun _ : Fin 5 ↦ 3 * Real.pi / 5) i := fun _ ↦ by positivity
  have hsumk : ∑ _ : Fin 5, (1 / 4 : ℝ) = 5 / 4 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  refine ⟨hα, ?_, by linarith⟩
  refine isOptimalSingularConfig_of_excess_bounds hα (fun _ ↦ isQuarterInt_quarter)
    (fun x hx ↦ by
      simp only [List.mem_singleton] at hx; rw [hx]; exact isQuarterInt_neg_quarter)
    (by rw [List.sum_singleton, hsumk]; norm_num) ?_ (by linarith) (fun _ ↦ ?_)
  · rw [interiorSingularEnergy_singleton_neg_quarter, List.sum_singleton, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    ring
  · exact (excess_quarter_iff (3 * Real.pi / 5)).2 ⟨by linarith, by linarith⟩

/-- Excess-regime endpoint global optimality witness on a regular hexagon (`6` corners of angle
`2π / 3`, `χ = 1`, `k = (1/4, ..., 1/4)`, `l = [-1/4, -1/4]`), attaining the exact upper endpoint
`2π / 3` of the excess `k = 1 / 4` interval with `∑ k_i = 3 / 2 > 1`. -/
theorem hexagon_optimal_excess_witness :
    (∀ i : Fin 6, 0 < (fun _ : Fin 6 ↦ 2 * Real.pi / 3) i) ∧
    IsOptimalSingularConfig 1 (fun _ : Fin 6 ↦ 2 * Real.pi / 3)
      (fun _ : Fin 6 ↦ (1 / 4 : ℝ)) [-(1 / 4), -(1 / 4)] ∧
    ∑ _ : Fin 6, (1 / 4 : ℝ) = 3 / 2 ∧
    1 < ∑ _ : Fin 6, (1 / 4 : ℝ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hα : ∀ i : Fin 6, 0 < (fun _ : Fin 6 ↦ 2 * Real.pi / 3) i := fun _ ↦ by positivity
  have hsumk : ∑ _ : Fin 6, (1 / 4 : ℝ) = 3 / 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  refine ⟨hα, ?_, hsumk, by linarith⟩
  refine isOptimalSingularConfig_of_excess_bounds hα (fun _ ↦ isQuarterInt_quarter)
    (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> exact isQuarterInt_neg_quarter)
    (by rw [List.sum_cons, List.sum_singleton, hsumk]; norm_num) ?_ (by linarith) (fun _ ↦ ?_)
  · rw [interiorSingularEnergy_cons, interiorSingularEnergy_singleton_neg_quarter,
      List.sum_cons, List.sum_singleton]
    have habs : |-(1 / 4 : ℝ) + -(1 / 4)| = 1 / 2 := by norm_num
    rw [habs]
    ring
  · exact (excess_quarter_iff (2 * Real.pi / 3)).2 ⟨by linarith, le_rfl⟩

/-! ### Section 4: Counterexamples for compiled-source discrepancies -/

/-- Counterexample showing that replacing the consistent interior energy by the unhalved
`printedInteriorSingularEnergy` breaks the scarce upper bound: on the single-corner domain
`α = 9π / 10` with `χ = 1`, the scarce configuration `k = 1 / 4`, `l = [1/4, 1/4, 1/4]`
(`∑ k_i = 1 / 4 < 1`) is globally optimal for `boundarySingularEnergy +
printedInteriorSingularEnergy` yet strictly exceeds `(1 + 1 / 4) / 2 - (1 - 1 / 8) * (α / (2π))`. -/
theorem erratum_section32_interior_factor_two :
    (∀ i : Fin 1, 0 < (fun _ : Fin 1 ↦ 9 * Real.pi / 10) i) ∧
    (∀ i : Fin 1, IsQuarterInt ((fun _ : Fin 1 ↦ (1 / 4 : ℝ)) i)) ∧
    (∀ x ∈ ([1 / 4, 1 / 4, 1 / 4] : List ℝ), IsQuarterInt x) ∧
    (∑ i : Fin 1, (fun _ : Fin 1 ↦ (1 / 4 : ℝ)) i + ([1 / 4, 1 / 4, 1 / 4] : List ℝ).sum = 1) ∧
    (∑ i : Fin 1, (fun _ : Fin 1 ↦ (1 / 4 : ℝ)) i < 1) ∧
    (∀ (k' : Fin 1 → ℝ) (l' : List ℝ),
      (∀ i, IsQuarterInt (k' i)) →
      (∀ x ∈ l', IsQuarterInt x) →
      (∑ i, k' i + l'.sum = 1) →
      boundarySingularEnergy (fun _ : Fin 1 ↦ 9 * Real.pi / 10) (fun _ : Fin 1 ↦ (1 / 4 : ℝ)) +
          printedInteriorSingularEnergy [1 / 4, 1 / 4, 1 / 4] ≤
        boundarySingularEnergy (fun _ : Fin 1 ↦ 9 * Real.pi / 10) k' +
          printedInteriorSingularEnergy l') ∧
    ((1 + 1 / 4) / 2 - (1 - 1 / 8) * ((9 * Real.pi / 10) / (2 * Real.pi)) < 1 / 4) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hbase_bdry :
      boundarySingularEnergy (fun _ : Fin 1 ↦ 9 * Real.pi / 10) (fun _ : Fin 1 ↦ (1 / 4 : ℝ)) =
        8 * Real.pi / 90 := by
    rw [boundarySingularEnergy_def, Fin.sum_univ_one, cornerSingularEnergy_def]
    field_simp [hpi_ne]; ring
  have hbase_int : printedInteriorSingularEnergy [1 / 4, 1 / 4, 1 / 4] = 3 * Real.pi / 8 := by
    rw [printedInteriorSingularEnergy_eq_two_mul, interiorSingularEnergy_cons,
      interiorSingularEnergy_cons, interiorSingularEnergy_singleton_quarter]
    ring
  refine ⟨fun _ ↦ by positivity, fun _ ↦ isQuarterInt_quarter, fun x hx ↦ ?_,
    by rw [Fin.sum_univ_one, List.sum_cons, List.sum_cons, List.sum_singleton]; norm_num,
    by rw [Fin.sum_univ_one]; norm_num, fun k' l' hk' hl' hsum' ↦ ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact isQuarterInt_quarter
  · obtain ⟨q, hq⟩ := (isQuarterInt_iff (k' 0)).1 (hk' 0)
    have hbdry' :
        boundarySingularEnergy (fun _ : Fin 1 ↦ 9 * Real.pi / 10) k' =
          Real.pi * (1 - 5 * (q : ℝ)) ^ 2 / 180 := by
      rw [boundarySingularEnergy_def, Fin.sum_univ_one, cornerSingularEnergy_def, hq]
      field_simp [hpi_ne]; ring
    have hl'_sum : l'.sum = 1 - (q : ℝ) / 4 := by
      rw [Fin.sum_univ_one, hq] at hsum'; linarith
    have hint' : (Real.pi / 2) * (1 - (q : ℝ) / 4) ≤ printedInteriorSingularEnergy l' := by
      have hlb := quarter_pi_mul_abs_sum_le_interiorSingularEnergy hl'
      rw [printedInteriorSingularEnergy_eq_two_mul]
      have habs : 1 - (q : ℝ) / 4 ≤ |l'.sum| := by rw [hl'_sum]; exact le_abs_self _
      nlinarith
    have hquad_int : (0 : ℤ) ≤ (q - 1) * (10 * q - 3) := by
      rcases le_or_gt q 1 with hq1 | hq1
      · rcases lt_or_eq_of_le hq1 with hq0 | rfl
        · have : q ≤ 0 := by omega
          nlinarith
        · norm_num
      · nlinarith
    have hquad : (0 : ℝ) ≤ ((q : ℝ) - 1) * (10 * (q : ℝ) - 3) := by exact_mod_cast hquad_int
    have hdiff :
        (Real.pi * (1 - 5 * (q : ℝ)) ^ 2 / 180 + (Real.pi / 2) * (1 - (q : ℝ) / 4)) -
          (8 * Real.pi / 90 + 3 * Real.pi / 8) =
        Real.pi * (10 * (((q : ℝ) - 1) * (10 * (q : ℝ) - 3))) / 720 := by
      ring
    rw [hbase_bdry, hbase_int, hbdry']
    nlinarith
  · have hdiv : (9 * Real.pi / 10) / (2 * Real.pi) = 9 / 20 := by field_simp [hpi_ne]; ring
    rw [hdiv]; norm_num

/-- Counterexample showing that the heuristic angle `3π / 4` does not belong to the excess
`k = 1 / 4` interval `[2π / 9, 2π / 3]`, and instead lies strictly inside the excess `k = 0`
interval `(2π / 3, 10π / 9)`. -/
theorem erratum_excess_three_pi_div_four_not_mem :
    3 * Real.pi / 4 ∉ Set.Icc (2 * Real.pi / 9) (2 * Real.pi / 3) ∧
      3 * Real.pi / 4 ∈ Set.Ioo (2 * Real.pi / 3) (10 * Real.pi / 9) ∧
      ¬ ((1 - 1 / 4) / 2 - (1 + 1 / 8) * ((3 * Real.pi / 4) / (2 * Real.pi)) ≤ 1 / 4 ∧
        1 / 4 ≤ (1 + 1 / 4) / 2 - (1 + 1 / 8) * ((3 * Real.pi / 4) / (2 * Real.pi))) ∧
      ((1 - 1 / 4) / 2 - (1 + 1 / 8) * ((3 * Real.pi / 4) / (2 * Real.pi)) ≤ 0 ∧
        0 ≤ (1 + 1 / 4) / 2 - (1 + 1 / 8) * ((3 * Real.pi / 4) / (2 * Real.pi))) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnotmem : 3 * Real.pi / 4 ∉ Set.Icc (2 * Real.pi / 9) (2 * Real.pi / 3) := by
    intro hmem; linarith [hmem.2]
  have hmem : 3 * Real.pi / 4 ∈ Set.Ioo (2 * Real.pi / 3) (10 * Real.pi / 9) :=
    ⟨by linarith, by linarith⟩
  refine ⟨hnotmem, hmem, ?_, ?_⟩
  · rw [excess_quarter_iff]; intro h; linarith [h.2]
  · exact (excess_zero_iff (3 * Real.pi / 4)).2 ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- Counterexample for the reversed inequality in the scarce optimality derivation: the reversed
inequality pair is algebraically equivalent (for `α > 0`) to the unsatisfiable pair
`1 / 8 ≤ ±(1 / 2 + (α / (2π)) * (1 / 8 - 1) - k)`, and both signs fail individually on the
globally optimal equilateral-triangle configuration `α = π / 3`, `k = 1 / 4`. -/
theorem erratum_demo_rare_reversed_inequality :
    (∀ α k : ℝ,
      ¬ ((1 / 8 : ℝ) ≤ 1 / 2 + (α / (2 * Real.pi)) * (1 / 8 - 1) - k ∧
        (1 / 8 : ℝ) ≤ -(1 / 2 + (α / (2 * Real.pi)) * (1 / 8 - 1) - k))) ∧
    (∀ α k : ℝ, 0 < α →
      ((((1 / 2 - α / (2 * Real.pi) - (k + 1 / 4)) ^ 2 / (α / (2 * Real.pi)) ≤
          (1 / 2 - α / (2 * Real.pi) - k) ^ 2 / (α / (2 * Real.pi)) + (1 / 4) ^ 2) ∧
        ((1 / 2 - α / (2 * Real.pi) - (k - 1 / 4)) ^ 2 / (α / (2 * Real.pi)) ≤
          (1 / 2 - α / (2 * Real.pi) - k) ^ 2 / (α / (2 * Real.pi)) - (1 / 4) ^ 2)) ↔
        ((1 / 8 : ℝ) ≤ 1 / 2 + (α / (2 * Real.pi)) * (1 / 8 - 1) - k ∧
          (1 / 8 : ℝ) ≤ -(1 / 2 + (α / (2 * Real.pi)) * (1 / 8 - 1) - k)))) ∧
    (¬ ((1 / 2 - (Real.pi / 3) / (2 * Real.pi) - (1 / 4 + 1 / 4)) ^ 2 /
          ((Real.pi / 3) / (2 * Real.pi)) ≤
        (1 / 2 - (Real.pi / 3) / (2 * Real.pi) - 1 / 4) ^ 2 /
          ((Real.pi / 3) / (2 * Real.pi)) + (1 / 4) ^ 2) ∧
      ¬ ((1 / 2 - (Real.pi / 3) / (2 * Real.pi) - (1 / 4 - 1 / 4)) ^ 2 /
          ((Real.pi / 3) / (2 * Real.pi)) ≤
        (1 / 2 - (Real.pi / 3) / (2 * Real.pi) - 1 / 4) ^ 2 /
          ((Real.pi / 3) / (2 * Real.pi)) - (1 / 4) ^ 2)) := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨fun α k ⟨h1, h2⟩ ↦ by linarith, fun α k hα ↦ ?_, ?_, ?_⟩
  · set u : ℝ := α / (2 * Real.pi)
    have hu : 0 < u := div_pos hα (by positivity)
    have hpos :
        (1 / 2 - u - (k + 1 / 4)) ^ 2 / u ≤ (1 / 2 - u - k) ^ 2 / u + (1 / 4) ^ 2 ↔
          (1 / 8 : ℝ) ≤ 1 / 2 + u * (1 / 8 - 1) - k := by
      have hrew :
          ((1 / 2 - u - k) ^ 2 / u + (1 / 4) ^ 2) - (1 / 2 - u - (k + 1 / 4)) ^ 2 / u =
            (1 / (2 * u)) * ((1 / 2 + u * (1 / 8 - 1) - k) - 1 / 8) := by
        field_simp [ne_of_gt hu]; ring
      rw [← sub_nonneg, hrew, mul_nonneg_iff_of_pos_left (by positivity : 0 < 1 / (2 * u)),
        sub_nonneg]
    have hneg :
        (1 / 2 - u - (k - 1 / 4)) ^ 2 / u ≤ (1 / 2 - u - k) ^ 2 / u - (1 / 4) ^ 2 ↔
          (1 / 8 : ℝ) ≤ -(1 / 2 + u * (1 / 8 - 1) - k) := by
      have hrew :
          ((1 / 2 - u - k) ^ 2 / u - (1 / 4) ^ 2) - (1 / 2 - u - (k - 1 / 4)) ^ 2 / u =
            (1 / (2 * u)) * (-(1 / 2 + u * (1 / 8 - 1) - k) - 1 / 8) := by
        field_simp [ne_of_gt hu]; ring
      rw [← sub_nonneg, hrew, mul_nonneg_iff_of_pos_left (by positivity : 0 < 1 / (2 * u)),
        sub_nonneg]
    exact and_congr hpos hneg
  · have hu : (Real.pi / 3) / (2 * Real.pi) = 1 / 6 := by field_simp [hpi_ne]; ring
    rw [hu]; norm_num
  · have hu : (Real.pi / 3) / (2 * Real.pi) = 1 / 6 := by field_simp [hpi_ne]; ring
    rw [hu]; norm_num

end Papers.arxiv_2010_16381

end
