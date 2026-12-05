module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guidan Yao, Ahmed M. Bedewy, Ness B.
   Shroff, "Battle between Rate and Error in Minimizing Age of Information", arXiv:2012.09351
   (v1), https://arxiv.org/abs/2012.09351. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Nonconvex.OneDimUnimodal.Basic
public import PaperLib.Optimization.Nonconvex.OneDimUnimodal.Search
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Quasiconvex
public import Papers.arxiv_2012_09351.CostEquivalence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasiconvexity, Unimodality, and Inner Golden-Section Search for $J_1(y, k_1, \beta)$

This module formalizes the calculus, unimodality, quasiconvexity, and discrete threshold
minimization of the low-after-threshold average cost function $y \mapsto J_1(y, k_1, \beta)$ in
Guidan Yao, Ahmed M. Bedewy, and Ness B. Shroff, *"Battle between Rate and Error in Minimizing Age
of Information"* (`arXiv:2012.09351v1`), verified under standard Lean axioms.

## Main declarations

- `avgCostLowAfterDerivNum`, `avgCostLowAfterDeriv`, `hasDerivAt_avgCostLowAfter`,
  `hasDerivAt_avgCostLowAfter_Ioc`, `continuousOn_avgCostLowAfter`: exact quotient-rule derivative
  and continuity of $y \mapsto J_1(y, k_1, \beta)$ on $[0, 1]$.
- `hasDerivAt_avgCostLowAfterDerivNum`, `avgCostLowAfterDerivNum_tendsto_neg_atTop`,
  `avgCostLowAfterDerivNum_one_pos`: derivative of $h(y; k_1, \beta)$, divergence to $-\infty$ as
  $y \to 0^+$, and endpoint positivity $h(1; k_1, \beta) > 0$ in the interior-turning-point
  regime.
- `avgCostLowAfter_dichotomy`, `quasiconvexOn_Icc_avgCostLowAfter`, `quasiconvexOn_avgCostLowAfter`,
  `existsUnique_isStrictUnimodalMinOn_avgCostLowAfter`,
  `existsUnique_pos_isStrictUnimodalMinOn_avgCostLowAfter`: strict unimodality dichotomy,
  quasiconvexity of $J_1(\cdot, k_1, \beta)$ on $(0, 1]$ and $[0, 1]$, and unique minimizer in
  $(0, 1]$.
- `exists_mem_pair_floor_ceil_isMin_pow`, `exists_nat_isMin_avgCostLowAfter_pow`,
  `avgCostLowAfterDeriv_one_lt_zero_iff`, `isMin_zero_pow_of_derivNum_one_neg`,
  `exists_mem_Icc_log_isMin_pow`, `card_Icc_log_le_three`,
  `exists_goldenSectionIter_bracket_isMin_pow`, `alg1InnerOptCost`, `alg1InnerOptCost_eq_iInf`,
  `alg1InnerOptCost_eq_biInf_of_nonpos`, `exists_mem_Iic_isMin_alg1InnerOptCost`: discrete
  exponent attainment, golden-section bracket termination, and exact inner minimization.

## Source correspondence

- `structure_algo.tex` (Section 4.2 `\label{alg}`, Theorem
  `CONVEXITY` (i), and Algorithm 1 `\label{alg1}` lines 204–224).
- `appendix6.tex` (Appendix G `\label{convex_prop}`, Proof of
  Theorem `CONVEXITY` (i)).

## Formalization Notes

- In `appendix6.tex`, the display of $h(y; k_1, \beta)$ prints $D_2$ instead of $D_1$ in the first
  term and $(1 - p_2)$ instead of $(1 - p_1)$ in the second term, and the display of
  $\delta(p_1, p_2, k_1)$ prints $(1 - 0.5 p_2)$ instead of $(1 - 0.5 p_1)$;
  `avgCostLowAfterDerivNum` and the endpoint positivity proof use the exact quotient-rule
  numerator matching the subsequent derivative and boundary formulas in `appendix6.tex`.
- In `structure_algo.tex` Algorithm 1, the candidate endpoints
  $t_1 = \lfloor \log_{p_2} y_0 \rfloor$ and $t_2 = \lceil \log_{p_2} y_1 \rceil$ have reversed
  floor/ceil ordering because $0 < p_2 < 1$ reverses order, and the two-point set $\{t_1, t_2\}$
  can omit the interior integer minimizer when $\log_{p_2} y_0 - \log_{p_2} y_1 < 1$ straddles an
  integer; `exists_mem_Icc_log_isMin_pow` and `card_Icc_log_le_three` use the repaired interval
  $[\lfloor \log_{p_2} y_1 \rfloor, \lceil \log_{p_2} y_0 \rceil]$ of cardinality at most $3$.
-/

@[expose] public section

namespace Papers.arxiv_2012_09351

open Filter Topology PaperLib

section DerivativeAndContinuity

private lemma coeffA₁_eq (d₁ d₂ p₁ p₂ : ℝ) (k₁ : ℕ) : coeffA₁ d₁ d₂ p₁ p₂ k₁ =
    p₂ ^ k₁ * (d₂ * (1 - p₁) - d₁ * (1 - p₂)) * (d₂ * ((k₁ : ℝ) + 1) - d₁) := rfl

private lemma coeffB₁_eq (d₁ d₂ p₁ p₂ β : ℝ) (k₁ : ℕ) : coeffB₁ d₁ d₂ p₁ p₂ β k₁ =
    -coeffA₁ d₁ d₂ p₁ p₂ k₁ + p₂ ^ k₁ * (1 - p₂) * (1 / 2 * d₁ ^ 2 - β * d₁ + d₁ ^ 2 / (1 - p₁)) +
      (1 - p₁) * (β * d₂ - 1 / 2 * d₂ ^ 2 - d₂ ^ 2 / (1 - p₂)) := rfl

private lemma coeffC₁_eq (d₂ p₁ p₂ β : ℝ) :
    coeffC₁ d₂ p₁ p₂ β = (1 - p₁) * (1 / 2 * d₂ ^ 2 - β * d₂ + d₂ ^ 2 / (1 - p₂)) := rfl

private lemma coeffD₁_eq (d₁ d₂ p₁ p₂ : ℝ) (k₁ : ℕ) :
    coeffD₁ d₁ d₂ p₁ p₂ k₁ = (d₁ * (1 - p₂) - d₂ * (1 - p₁)) * d₂ * p₂ ^ k₁ := rfl

/-- True quotient-rule derivative numerator $h(y; k_1, \beta)$ of $J_1(y, k_1, \beta)$ with
respect to $y$. -/
noncomputable def avgCostLowAfterDerivNum (d₁ d₂ p₁ p₂ y : ℝ) (k₁ : ℕ) (β : ℝ) : ℝ :=
  let r := -1 + p₁ + p₂ ^ k₁ * (1 - p₂)
  (coeffA₁ d₁ d₂ p₁ p₂ k₁ * y ^ 2 + coeffD₁ d₁ d₂ p₁ p₂ k₁ * y / Real.log p₂ -
      coeffC₁ d₂ p₁ p₂ β) * r +
    (coeffB₁ d₁ d₂ p₁ p₂ β k₁ + 2 * coeffA₁ d₁ d₂ p₁ p₂ k₁ * y +
      coeffD₁ d₁ d₂ p₁ p₂ k₁ * (1 + Real.log y) / Real.log p₂) * (1 - p₁)

/-- Definitional unfolding of `avgCostLowAfterDerivNum`. -/
lemma avgCostLowAfterDerivNum_def (d₁ d₂ p₁ p₂ y : ℝ) (k₁ : ℕ) (β : ℝ) :
    avgCostLowAfterDerivNum d₁ d₂ p₁ p₂ y k₁ β =
      let r := -1 + p₁ + p₂ ^ k₁ * (1 - p₂)
      (coeffA₁ d₁ d₂ p₁ p₂ k₁ * y ^ 2 + coeffD₁ d₁ d₂ p₁ p₂ k₁ * y / Real.log p₂ -
          coeffC₁ d₂ p₁ p₂ β) * r +
        (coeffB₁ d₁ d₂ p₁ p₂ β k₁ + 2 * coeffA₁ d₁ d₂ p₁ p₂ k₁ * y +
          coeffD₁ d₁ d₂ p₁ p₂ k₁ * (1 + Real.log y) / Real.log p₂) * (1 - p₁) :=
  rfl

/-- Quotient-rule derivative $\frac{\partial J_1(y, k_1, \beta)}{\partial y}$ on $(0, 1]$. -/
noncomputable def avgCostLowAfterDeriv (d₁ d₂ p₁ p₂ y : ℝ) (k₁ : ℕ) (β : ℝ) : ℝ :=
  avgCostLowAfterDerivNum d₁ d₂ p₁ p₂ y k₁ β /
    (1 - p₁ + (-1 + p₁ + p₂ ^ k₁ * (1 - p₂)) * y) ^ 2

/-- Definitional unfolding of `avgCostLowAfterDeriv`. -/
lemma avgCostLowAfterDeriv_def (d₁ d₂ p₁ p₂ y : ℝ) (k₁ : ℕ) (β : ℝ) :
    avgCostLowAfterDeriv d₁ d₂ p₁ p₂ y k₁ β =
      avgCostLowAfterDerivNum d₁ d₂ p₁ p₂ y k₁ β /
        (1 - p₁ + (-1 + p₁ + p₂ ^ k₁ * (1 - p₂)) * y) ^ 2 :=
  rfl

private lemma denom_lowAfter_pos {p₁ p₂ y : ℝ} (hp₁_lt : p₁ < 1) (hp₂_pos : 0 < p₂)
    (hp₂_lt : p₂ < 1) (k₁ : ℕ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 - p₁ + (-1 + p₁ + p₂ ^ k₁ * (1 - p₂)) * y := by
  have heq : 1 - p₁ + (-1 + p₁ + p₂ ^ k₁ * (1 - p₂)) * y =
      (1 - y) * (1 - p₁) + y * (p₂ ^ k₁ * (1 - p₂)) := by ring
  rw [heq]
  have h1p₁ : 0 < 1 - p₁ := sub_pos.mpr hp₁_lt
  have h1p₂ : 0 < 1 - p₂ := sub_pos.mpr hp₂_lt
  have hp₂k : 0 < p₂ ^ k₁ := pow_pos hp₂_pos k₁
  rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
  · linarith
  · have h1y : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
    nlinarith [mul_nonneg h1y h1p₁.le, mul_pos hy_pos (mul_pos hp₂k h1p₂)]

/-- Derivative identity for $y \mapsto J_1(y, k_1, \beta)$ at any $y > 0$ where the denominator
is positive. -/
theorem hasDerivAt_avgCostLowAfter {d₁ d₂ p₁ p₂ : ℝ} (k₁ : ℕ) (β : ℝ) {y : ℝ} (hy_pos : 0 < y)
    (hden : 0 < 1 - p₁ + (-1 + p₁ + p₂ ^ k₁ * (1 - p₂)) * y) :
    HasDerivAt (fun x ↦ avgCostLowAfter d₁ d₂ p₁ p₂ x k₁ β)
      (avgCostLowAfterDeriv d₁ d₂ p₁ p₂ y k₁ β) y := by
  set A := coeffA₁ d₁ d₂ p₁ p₂ k₁
  set B := coeffB₁ d₁ d₂ p₁ p₂ β k₁
  set C := coeffC₁ d₂ p₁ p₂ β
  set D := coeffD₁ d₁ d₂ p₁ p₂ k₁
  set L := Real.log p₂
  set r := -1 + p₁ + p₂ ^ k₁ * (1 - p₂)
  have h1 : HasDerivAt (fun x : ℝ ↦ A * x ^ 2) (A * (2 * y ^ (2 - 1))) y :=
    (hasDerivAt_pow 2 y).const_mul A
  have h2 : HasDerivAt (fun x : ℝ ↦ B * x) (B * 1) y :=
    (hasDerivAt_id y).const_mul B
  have h3 : HasDerivAt (fun _ : ℝ ↦ C) 0 y := hasDerivAt_const y C
  have h4 : HasDerivAt (fun x : ℝ ↦ (D / L) * (x * Real.log x))
      ((D / L) * (Real.log y + 1)) y :=
    (Real.hasDerivAt_mul_log hy_pos.ne').const_mul (D / L)
  have hN : HasDerivAt
      (fun x : ℝ ↦ A * x ^ 2 + B * x + C + D * x * (Real.log x / L))
      (2 * A * y + B + D * (1 + Real.log y) / L) y := by
    have hfun : (fun x : ℝ ↦ A * x ^ 2 + B * x + C + D * x * (Real.log x / L)) =
        fun x ↦ ((A * x ^ 2 + B * x) + C) + (D / L) * (x * Real.log x) := by
      ext x; ring
    have hval : ((A * (2 * y ^ (2 - 1)) + B * 1) + 0) + (D / L) * (Real.log y + 1) =
        2 * A * y + B + D * (1 + Real.log y) / L := by
      ring
    rw [hfun, ← hval]
    exact ((h1.add h2).add h3).add h4
  have hM : HasDerivAt (fun x : ℝ ↦ 1 - p₁ + r * x) r y := by
    have hM0 : HasDerivAt (fun x : ℝ ↦ 1 - p₁ + r * x) (0 + r * 1) y :=
      (hasDerivAt_const y (1 - p₁)).add ((hasDerivAt_id y).const_mul r)
    rwa [zero_add, mul_one] at hM0
  have hdiv := hN.div hM hden.ne'
  have hnum : (2 * A * y + B + D * (1 + Real.log y) / L) * (1 - p₁ + r * y) -
      (A * y ^ 2 + B * y + C + D * y * (Real.log y / L)) * r =
      avgCostLowAfterDerivNum d₁ d₂ p₁ p₂ y k₁ β := by
    rw [avgCostLowAfterDerivNum_def]; dsimp only [A, B, C, D, L, r]; ring
  rw [avgCostLowAfterDeriv_def, ← hnum]
  exact hdiv

/-- Derivative identity for $y \mapsto J_1(y, k_1, \beta)$ at every $y \in (0, 1]$ under standard
channel parameter assumptions. -/
theorem hasDerivAt_avgCostLowAfter_Ioc {d₁ d₂ p₁ p₂ : ℝ} (hp₁_lt : p₁ < 1) (hp₂_pos : 0 < p₂)
    (hp₂_lt : p₂ < 1) (k₁ : ℕ) (β : ℝ) {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    HasDerivAt (fun x ↦ avgCostLowAfter d₁ d₂ p₁ p₂ x k₁ β)
      (avgCostLowAfterDeriv d₁ d₂ p₁ p₂ y k₁ β) y :=
  hasDerivAt_avgCostLowAfter k₁ β hy.1
    (denom_lowAfter_pos hp₁_lt hp₂_pos hp₂_lt k₁ ⟨hy.1.le, hy.2⟩)

/-- Continuity of $y \mapsto J_1(y, k_1, \beta)$ on the closed interval $[0, 1]$ (with value
$C_1(\beta) / (1 - p_1)$ at $y = 0$). -/
theorem continuousOn_avgCostLowAfter {d₁ d₂ p₁ p₂ : ℝ} (hp₁_lt : p₁ < 1) (hp₂_pos : 0 < p₂)
    (hp₂_lt : p₂ < 1) (k₁ : ℕ) (β : ℝ) :
    ContinuousOn (fun y ↦ avgCostLowAfter d₁ d₂ p₁ p₂ y k₁ β) (Set.Icc 0 1) := by
  have hnum : Continuous (fun y : ℝ ↦
      coeffA₁ d₁ d₂ p₁ p₂ k₁ * y ^ 2 + coeffB₁ d₁ d₂ p₁ p₂ β k₁ * y + coeffC₁ d₂ p₁ p₂ β +
        coeffD₁ d₁ d₂ p₁ p₂ k₁ * y * (Real.log y / Real.log p₂)) := by
    have heq : (fun y : ℝ ↦
        coeffA₁ d₁ d₂ p₁ p₂ k₁ * y ^ 2 + coeffB₁ d₁ d₂ p₁ p₂ β k₁ * y + coeffC₁ d₂ p₁ p₂ β +
          coeffD₁ d₁ d₂ p₁ p₂ k₁ * y * (Real.log y / Real.log p₂)) =
        fun y : ℝ ↦ ((coeffA₁ d₁ d₂ p₁ p₂ k₁ * y ^ 2 + coeffB₁ d₁ d₂ p₁ p₂ β k₁ * y) +
          coeffC₁ d₂ p₁ p₂ β) + (coeffD₁ d₁ d₂ p₁ p₂ k₁ / Real.log p₂) * (y * Real.log y) := by
      ext y; ring
    rw [heq]
    exact (((continuous_const.mul (continuous_pow 2)).add (continuous_const.mul continuous_id)).add
      continuous_const).add (continuous_const.mul Real.continuous_mul_log)
  have hden : Continuous (fun y : ℝ ↦ 1 - p₁ + (-1 + p₁ + p₂ ^ k₁ * (1 - p₂)) * y) :=
    continuous_const.add (continuous_const.mul continuous_id)
  exact hnum.continuousOn.div hden.continuousOn
    fun y hy ↦ (denom_lowAfter_pos hp₁_lt hp₂_pos hp₂_lt k₁ hy).ne'

end DerivativeAndContinuity

section UnimodalityAndQuasiconvexity

/-- Derivative of the numerator function $y \mapsto h(y; k_1, \beta)$ for $y > 0$. -/
theorem hasDerivAt_avgCostLowAfterDerivNum (d₁ d₂ p₁ p₂ : ℝ) (k₁ : ℕ) (β : ℝ) {y : ℝ}
    (hy_pos : 0 < y) :
    HasDerivAt (fun x ↦ avgCostLowAfterDerivNum d₁ d₂ p₁ p₂ x k₁ β)
      ((2 * (d₂ * ((k₁ : ℝ) + 1) - d₁) * y - d₂ / Real.log p₂) *
        ((-1 + p₁ + p₂ ^ k₁ * (1 - p₂)) * y + 1 - p₁) *
        (p₂ ^ k₁ * (d₂ * (1 - p₁) - d₁ * (1 - p₂)) / y)) y := by
  set A := coeffA₁ d₁ d₂ p₁ p₂ k₁
  set B := coeffB₁ d₁ d₂ p₁ p₂ β k₁
  set C := coeffC₁ d₂ p₁ p₂ β
  set D := coeffD₁ d₁ d₂ p₁ p₂ k₁
  set L := Real.log p₂
  set r := -1 + p₁ + p₂ ^ k₁ * (1 - p₂)
  have h1 : HasDerivAt (fun x : ℝ ↦ (A * x ^ 2 + D * x / L - C) * r)
      ((2 * A * y + D / L) * r) y := by
    have hpoly : HasDerivAt (fun x : ℝ ↦ A * x ^ 2 + D * x / L - C) (2 * A * y + D / L) y := by
      have ha : HasDerivAt (fun x : ℝ ↦ A * x ^ 2) (A * (2 * y ^ (2 - 1))) y :=
        (hasDerivAt_pow 2 y).const_mul A
      have hd : HasDerivAt (fun x : ℝ ↦ (D / L) * x) ((D / L) * 1) y :=
        (hasDerivAt_id y).const_mul (D / L)
      have hc : HasDerivAt (fun _ : ℝ ↦ C) 0 y := hasDerivAt_const y C
      have hfun : (fun x : ℝ ↦ A * x ^ 2 + D * x / L - C) =
          fun x ↦ (A * x ^ 2 + (D / L) * x) - C := by
        ext x; ring
      have hval : A * (2 * y ^ (2 - 1)) + (D / L) * 1 - 0 = 2 * A * y + D / L := by ring
      rw [hfun, ← hval]
      exact (ha.add hd).sub hc
    exact hpoly.mul_const r
  have h2 : HasDerivAt (fun x : ℝ ↦ (B + 2 * A * x + D * (1 + Real.log x) / L) * (1 - p₁))
      ((2 * A + D / L * y⁻¹) * (1 - p₁)) y := by
    have hlog : HasDerivAt (fun x : ℝ ↦ (D / L) * (1 + Real.log x))
        ((D / L) * (0 + y⁻¹)) y :=
      ((hasDerivAt_const y (1 : ℝ)).add (Real.hasDerivAt_log hy_pos.ne')).const_mul (D / L)
    have hlin : HasDerivAt (fun x : ℝ ↦ B + 2 * A * x) (0 + (2 * A) * 1) y :=
      (hasDerivAt_const y B).add ((hasDerivAt_id y).const_mul (2 * A))
    have hfun2 : (fun x : ℝ ↦ (B + 2 * A * x + D * (1 + Real.log x) / L) * (1 - p₁)) =
        fun x ↦ ((B + 2 * A * x) + D / L * (1 + Real.log x)) * (1 - p₁) := by
      ext x; ring
    have hval2 : ((0 + (2 * A) * 1) + (D / L) * (0 + y⁻¹)) * (1 - p₁) =
        (2 * A + D / L * y⁻¹) * (1 - p₁) := by
      ring
    rw [hfun2, ← hval2]
    exact (hlin.add hlog).mul_const (1 - p₁)
  have hsum : (fun x ↦ avgCostLowAfterDerivNum d₁ d₂ p₁ p₂ x k₁ β) =
      fun x ↦ (A * x ^ 2 + D * x / L - C) * r +
        (B + 2 * A * x + D * (1 + Real.log x) / L) * (1 - p₁) := rfl
  have hid : (2 * A * y + D / L) * r + (2 * A + D / L * y⁻¹) * (1 - p₁) =
      (2 * (d₂ * ((k₁ : ℝ) + 1) - d₁) * y - d₂ / L) * (r * y + 1 - p₁) *
        (p₂ ^ k₁ * (d₂ * (1 - p₁) - d₁ * (1 - p₂)) / y) := by
    dsimp only [A, D, r]
    rw [coeffA₁_eq, coeffD₁_eq]
    by_cases hL : L = 0
    · simp only [hL, div_zero, add_zero, sub_zero, zero_mul]
      field_simp [hy_pos.ne']
      ring
    · field_simp [hy_pos.ne', hL]
      ring
  rw [hsum]
  change HasDerivAt _ _ y
  rw [← hid]
  exact h1.add h2

/-- As $y \to 0^+$, the derivative numerator $h(y; k_1, \beta)$ diverges to $-\infty$ for any
$\beta \in \mathbb{R}$ and $k_1 \in \mathbb{N}$. -/
theorem avgCostLowAfterDerivNum_tendsto_neg_atTop {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂)
    (hp₁₀ : 0 ≤ p₁) (hp₁₂ : p₁ < p₂) (hp₂_lt : p₂ < 1)
    (hreg : d₁ * (1 - p₂) < d₂ * (1 - p₁)) (k₁ : ℕ) (β M : ℝ) :
    ∀ᶠ y in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      avgCostLowAfterDerivNum d₁ d₂ p₁ p₂ y k₁ β < M := by
  have hp₂_pos : 0 < p₂ := hp₁₀.trans_lt hp₁₂
  have hp₁_lt : p₁ < 1 := hp₁₂.trans hp₂_lt
  have h1p₁ : 0 < 1 - p₁ := sub_pos.mpr hp₁_lt
  have hlog_neg : Real.log p₂ < 0 := Real.log_neg hp₂_pos hp₂_lt
  have hD_neg : coeffD₁ d₁ d₂ p₁ p₂ k₁ < 0 := by
    rw [coeffD₁_eq]
    have h1 : d₁ * (1 - p₂) - d₂ * (1 - p₁) < 0 := sub_neg.mpr hreg
    have hp₂k : 0 < p₂ ^ k₁ := pow_pos hp₂_pos k₁
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h1 hd₂) hp₂k
  set c := coeffD₁ d₁ d₂ p₁ p₂ k₁ / Real.log p₂ * (1 - p₁)
  have hc_pos : 0 < c := mul_pos (div_pos_of_neg_of_neg hD_neg hlog_neg) h1p₁
  set r := -1 + p₁ + p₂ ^ k₁ * (1 - p₂)
  let rest : ℝ → ℝ := fun y ↦
    (coeffA₁ d₁ d₂ p₁ p₂ k₁ * y ^ 2 + coeffD₁ d₁ d₂ p₁ p₂ k₁ * y / Real.log p₂ -
        coeffC₁ d₂ p₁ p₂ β) * r +
      (coeffB₁ d₁ d₂ p₁ p₂ β k₁ + 2 * coeffA₁ d₁ d₂ p₁ p₂ k₁ * y +
        coeffD₁ d₁ d₂ p₁ p₂ k₁ / Real.log p₂) * (1 - p₁)
  have hrest_cont : Continuous rest := by
    dsimp only [rest]
    fun_prop
  have hlog_bot : Tendsto Real.log (nhdsWithin (0 : ℝ) (Set.Ioi 0)) atBot :=
    Real.tendsto_log_nhdsNE_zero.mono_left (nhdsWithin_mono 0 fun _ hx ↦ hx.ne')
  have hmul_bot : Tendsto (fun y ↦ c * Real.log y) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) atBot :=
    hlog_bot.const_mul_atBot hc_pos
  have hsum_bot : Tendsto (fun y ↦ rest y + c * Real.log y)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) atBot :=
    hrest_cont.continuousWithinAt.tendsto.add_atBot hmul_bot
  have heq : ∀ y : ℝ, avgCostLowAfterDerivNum d₁ d₂ p₁ p₂ y k₁ β = rest y + c * Real.log y := by
    intro y
    rw [avgCostLowAfterDerivNum_def]
    dsimp only [rest, c, r]
    ring
  simp_rw [heq]
  filter_upwards [Filter.tendsto_atBot.mp hsum_bot (M - 1)] with y hy
  linarith

private lemma two_mul_neg_mul_log_le_one_sub_sq {t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ 1) :
    -2 * t * Real.log t ≤ 1 - t ^ 2 := by
  let g : ℝ → ℝ := fun u ↦ 1 - u ^ 2 + 2 * u * Real.log u
  have hg_eq : g = fun u : ℝ ↦ (1 - u ^ 2) + 2 * (u * Real.log u) := by
    ext u; dsimp [g]; ring
  have hg_cont : ContinuousOn g (Set.Icc t 1) := by
    rw [hg_eq]
    fun_prop
  have hg_deriv : ∀ u ∈ Set.Ioo t 1, HasDerivAt g (-2 * u + 2 * (Real.log u + 1)) u := by
    intro u hu
    have hu_pos : 0 < u := ht_pos.trans hu.1
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (0 - 2 * u ^ (2 - 1)) u :=
      (hasDerivAt_const u 1).sub (hasDerivAt_pow 2 u)
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * (x * Real.log x)) (2 * (Real.log u + 1)) u :=
      (Real.hasDerivAt_mul_log hu_pos.ne').const_mul 2
    have hval : (0 - 2 * u ^ (2 - 1)) + 2 * (Real.log u + 1) = -2 * u + 2 * (Real.log u + 1) := by
      ring
    rw [hg_eq, ← hval]
    exact h1.add h2
  have hanti : AntitoneOn g (Set.Icc t 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun u ↦ -2 * u + 2 * (Real.log u + 1))
      (convex_Icc t 1) hg_cont ?_ ?_
    · rw [interior_Icc]
      exact fun u hu ↦ (hg_deriv u hu).hasDerivWithinAt
    · rw [interior_Icc]
      intro u hu
      have hu_pos : 0 < u := ht_pos.trans hu.1
      linarith [Real.log_le_sub_one_of_pos hu_pos]
  have h1le : g 1 ≤ g t := hanti ⟨le_rfl, ht_le⟩ ⟨ht_le, le_rfl⟩ ht_le
  have hg1 : g 1 = 0 := by simp [g]
  dsimp only [g] at h1le
  linarith

private noncomputable def deltaTrue (p₁ p₂ : ℝ) (k₁ : ℕ) : ℝ :=
  (p₁ - p₂) * (1 - p₂) * p₂ ^ k₁ + 2 * (p₁ - p₂) * Real.log p₂ +
    2 * (k₁ : ℝ) * (1 - 1 / 2 * p₁) * (1 - p₂) * Real.log p₂ +
    (1 - p₂) * (1 / 2 * p₁ - 1)

private lemma deltaTrue_zero_le {p₂ : ℝ} (hp₂_pos : 0 < p₂) (hp₂_lt : p₂ < 1) (k₁ : ℕ) :
    deltaTrue 0 p₂ k₁ ≤ 0 := by
  set x := 1 - p₂
  have hx_pos : 0 < x := sub_pos.mpr hp₂_lt
  have hx_lt : x < 1 := sub_lt_self 1 hp₂_pos
  have hp₂_eq : p₂ = 1 - x := by dsimp only [x]; ring
  have hlog1 : Real.log p₂ ≤ -x := by
    linarith [Real.log_le_sub_one_of_pos hp₂_pos]
  have hlog2 : -2 * p₂ * Real.log p₂ ≤ 2 * x - x ^ 2 := by
    have hsq := two_mul_neg_mul_log_le_one_sub_sq hp₂_pos hp₂_lt.le
    have h1 : 1 - p₂ ^ 2 = 2 * x - x ^ 2 := by rw [hp₂_eq]; ring
    linarith
  have hbern : 1 - ((k₁ : ℝ) + 1) * x ≤ (1 - x) ^ (k₁ + 1) := by
    have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -x) (k₁ + 1)
    have hl : (1 + -x) ^ (k₁ + 1) = (1 - x) ^ (k₁ + 1) := by ring
    have hr : (1 : ℝ) + ((k₁ + 1 : ℕ) : ℝ) * -x = 1 - ((k₁ : ℝ) + 1) * x := by
      push_cast; ring
    linarith
  have heq : deltaTrue 0 p₂ k₁ =
      -x * (1 - x) ^ (k₁ + 1) + (-2 * p₂ * Real.log p₂) +
        2 * (k₁ : ℝ) * x * Real.log p₂ - x := by
    rw [deltaTrue, pow_succ, ← hp₂_eq]
    dsimp only [x]
    ring
  have ht1 : -x * (1 - x) ^ (k₁ + 1) ≤ -x * (1 - ((k₁ : ℝ) + 1) * x) := by
    nlinarith
  have ht3 : 2 * (k₁ : ℝ) * x * Real.log p₂ ≤ 2 * (k₁ : ℝ) * x * (-x) := by
    have hk_nn : 0 ≤ 2 * (k₁ : ℝ) * x := by positivity
    exact mul_le_mul_of_nonneg_left hlog1 hk_nn
  have hk_sq_nn : 0 ≤ (k₁ : ℝ) * x ^ 2 := by positivity
  rw [heq]
  linarith

private lemma deltaTrue_self_le {p₂ : ℝ} (hp₂_pos : 0 < p₂) (hp₂_lt : p₂ < 1) (k₁ : ℕ) :
    deltaTrue p₂ p₂ k₁ ≤ 0 := by
  have heq : deltaTrue p₂ p₂ k₁ =
      (1 - p₂) * (1 - 1 / 2 * p₂) * (2 * (k₁ : ℝ) * Real.log p₂ - 1) := by
    rw [deltaTrue]; ring
  have h1 : 0 < 1 - p₂ := sub_pos.mpr hp₂_lt
  have h2 : 0 < 1 - 1 / 2 * p₂ := by linarith
  have h3 : 2 * (k₁ : ℝ) * Real.log p₂ ≤ 0 := by
    have hlog : Real.log p₂ ≤ 0 := (Real.log_neg hp₂_pos hp₂_lt).le
    have hk : 0 ≤ 2 * (k₁ : ℝ) := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos hk hlog
  rw [heq]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_pos h1 h2).le (by linarith)

private lemma deltaTrue_nonpos {p₁ p₂ : ℝ} (hp₁₀ : 0 ≤ p₁) (hp₁₂ : p₁ < p₂) (hp₂_lt : p₂ < 1)
    (k₁ : ℕ) : deltaTrue p₁ p₂ k₁ ≤ 0 := by
  have hp₂_pos : 0 < p₂ := hp₁₀.trans_lt hp₁₂
  set t := p₁ / p₂
  have ht_nn : 0 ≤ t := div_nonneg hp₁₀ hp₂_pos.le
  have ht_le : t ≤ 1 := (div_le_one hp₂_pos).mpr hp₁₂.le
  have h1t_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht_le
  have hlin : deltaTrue p₁ p₂ k₁ =
      (1 - t) * deltaTrue 0 p₂ k₁ + t * deltaTrue p₂ p₂ k₁ := by
    dsimp only [deltaTrue, t]
    field_simp [hp₂_pos.ne']
    ring
  have h0 := deltaTrue_zero_le hp₂_pos hp₂_lt k₁
  have hs := deltaTrue_self_le hp₂_pos hp₂_lt k₁
  rw [hlin]
  nlinarith

private lemma quad_gt_of_deriv_pos {a b z₀ z : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hz : z₀ < z) :
    0 < b * (z - z₀) + a * (z - z₀) ^ 2 :=
  add_pos_of_pos_of_nonneg (mul_pos hb (sub_pos.mpr hz)) (mul_nonneg ha (sq_nonneg _))

/-- In the interior-minimum regime where the turning point of $h(\cdot; k_1, \beta)$ lies strictly
below $1$, the endpoint value $h(1; k_1, \beta)$ is strictly positive for all
$\beta \le \beta_{\max}$. -/
theorem avgCostLowAfterDerivNum_one_pos {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₂ : p₁ < p₂) (hp₂_lt : p₂ < 1)
    {β : ℝ} (hβ : β ≤ betaMax d₁ d₂ p₁ p₂) {k₁ : ℕ}
    (hk₁ : d₂ * ((k₁ : ℝ) + 1) - d₁ < 0)
    (hy₁ : d₂ / (2 * (d₂ * ((k₁ : ℝ) + 1) - d₁) * Real.log p₂) < 1) :
    0 < avgCostLowAfterDerivNum d₁ d₂ p₁ p₂ 1 k₁ β := by
  have hp₂_pos : 0 < p₂ := hp₁₀.trans_lt hp₁₂
  have hp₁_lt : p₁ < 1 := hp₁₂.trans hp₂_lt
  have h1p₁ : 0 < 1 - p₁ := sub_pos.mpr hp₁_lt
  have h1p₂ : 0 < 1 - p₂ := sub_pos.mpr hp₂_lt
  have hlog : Real.log p₂ < 0 := Real.log_neg hp₂_pos hp₂_lt
  set β₁ := (1 / (1 - p₁) + 1 / 2) * d₁
  have hβ₁ : β ≤ β₁ := hβ.trans (min_le_left _ _)
  have hmono_β : avgCostLowAfterDerivNum d₁ d₂ p₁ p₂ 1 k₁ β₁ ≤
      avgCostLowAfterDerivNum d₁ d₂ p₁ p₂ 1 k₁ β := by
    have hdiff : avgCostLowAfterDerivNum d₁ d₂ p₁ p₂ 1 k₁ β -
        avgCostLowAfterDerivNum d₁ d₂ p₁ p₂ 1 k₁ β₁ =
        p₂ ^ k₁ * (1 - p₁) * (1 - p₂) * (d₁ - d₂) * (β₁ - β) := by
      simp only [avgCostLowAfterDerivNum_def, one_pow, mul_one, Real.log_one, add_zero]
      simp_rw [coeffB₁_eq, coeffA₁_eq, coeffC₁_eq, coeffD₁_eq]
      field_simp [h1p₁.ne', h1p₂.ne', hlog.ne]
      ring
    have hp₂k : 0 ≤ p₂ ^ k₁ := pow_nonneg hp₂_pos.le k₁
    have hd_diff : 0 ≤ d₁ - d₂ := sub_nonneg.mpr hd₁₂
    have hβ_diff : 0 ≤ β₁ - β := sub_nonneg.mpr hβ₁
    have hnn : 0 ≤ p₂ ^ k₁ * (1 - p₁) * (1 - p₂) * (d₁ - d₂) * (β₁ - β) := by positivity
    linarith
  set z := d₁ / d₂
  set z₀ := (k₁ : ℝ) + 1 - 1 / (2 * Real.log p₂)
  let w : ℝ → ℝ := fun u ↦
    p₂ ^ (2 * k₁) * (1 - p₂) * (1 - p₁ - u * (1 - p₂)) *
        ((k₁ : ℝ) + 1 - u - 1 / Real.log p₂) +
      p₂ ^ k₁ * (1 - p₂) * (1 - p₁) *
        (u * (1 / (1 - p₁) + 1 / 2) - (1 / (1 - p₂) + 1 / 2))
  have hw_eq : avgCostLowAfterDerivNum d₁ d₂ p₁ p₂ 1 k₁ β₁ = d₂ ^ 2 * w z := by
    simp only [avgCostLowAfterDerivNum_def, one_pow, mul_one, Real.log_one, add_zero]
    rw [coeffB₁_eq, coeffA₁_eq, coeffC₁_eq, coeffD₁_eq]
    dsimp only [w, β₁, z]
    rw [two_mul k₁, pow_add]
    field_simp [hd₂.ne', h1p₁.ne', h1p₂.ne', hlog.ne]
    ring
  have hz_gt : z₀ < z := by
    have hden_pos : 0 < 2 * (d₂ * ((k₁ : ℝ) + 1) - d₁) * Real.log p₂ :=
      mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg two_pos hk₁) hlog
    have hmul : d₂ < 2 * (d₂ * ((k₁ : ℝ) + 1) - d₁) * Real.log p₂ :=
      (div_lt_one hden_pos).mp hy₁
    have hdiv_neg : 2 * d₂ * Real.log p₂ < 0 :=
      mul_neg_of_pos_of_neg (mul_pos two_pos hd₂) hlog
    have h1 : 2 * (d₂ * ((k₁ : ℝ) + 1) - d₁) * Real.log p₂ / (2 * d₂ * Real.log p₂) <
        d₂ / (2 * d₂ * Real.log p₂) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_lt_mul_of_neg_right hmul (inv_lt_zero.mpr hdiv_neg)
    have hl : 2 * (d₂ * ((k₁ : ℝ) + 1) - d₁) * Real.log p₂ / (2 * d₂ * Real.log p₂) =
        (k₁ : ℝ) + 1 - z := by
      dsimp only [z]
      field_simp [hd₂.ne', hlog.ne]
    have hr : d₂ / (2 * d₂ * Real.log p₂) = 1 / (2 * Real.log p₂) := by
      field_simp [hd₂.ne', hlog.ne]
    dsimp only [z₀]
    linarith
  have hw_quad : w z₀ < w z := by
    set wp := p₂ ^ k₁ * (1 - p₂) *
      (p₂ ^ k₁ * (1 - p₂) * ((k₁ : ℝ) + 1) + (1 - p₁) / 2 + (1 - p₂ ^ k₁ * (1 - p₁)))
    have hexp : w z - w z₀ =
        wp * (z - z₀) + p₂ ^ (2 * k₁) * (1 - p₂) ^ 2 * (z - z₀) ^ 2 := by
      dsimp only [w, wp, z₀]
      rw [two_mul k₁, pow_add]
      field_simp [h1p₁.ne', h1p₂.ne', hlog.ne]
      ring
    have hp₂k_le : p₂ ^ k₁ ≤ 1 := pow_le_one₀ hp₂_pos.le hp₂_lt.le
    have hprod_le : p₂ ^ k₁ * (1 - p₁) ≤ 1 := by
      calc p₂ ^ k₁ * (1 - p₁) ≤ 1 * 1 :=
          mul_le_mul hp₂k_le (by linarith) h1p₁.le zero_le_one
        _ = 1 := one_mul 1
    have hwp_pos : 0 < wp := by
      have hp₂k_pos : 0 < p₂ ^ k₁ := pow_pos hp₂_pos k₁
      have h1 : 0 < p₂ ^ k₁ * (1 - p₂) * ((k₁ : ℝ) + 1) := by positivity
      have h2 : 0 < (1 - p₁) / 2 := by positivity
      have h3 : 0 ≤ 1 - p₂ ^ k₁ * (1 - p₁) := sub_nonneg.mpr hprod_le
      have hsum : 0 < p₂ ^ k₁ * (1 - p₂) * ((k₁ : ℝ) + 1) +
          (1 - p₁) / 2 + (1 - p₂ ^ k₁ * (1 - p₁)) := by linarith
      exact mul_pos (mul_pos hp₂k_pos h1p₂) hsum
    have hquad_nn : 0 ≤ p₂ ^ (2 * k₁) * (1 - p₂) ^ 2 := by positivity
    rw [← sub_pos, hexp]
    exact quad_gt_of_deriv_pos hquad_nn hwp_pos hz_gt
  have hwz0_pos : 0 < w z₀ := by
    have hdecomp : w z₀ =
        p₂ ^ k₁ * (1 - p₂) * (p₂ ^ k₁ * (1 - p₂) + Real.log p₂) *
          ((k₁ : ℝ) / (2 * Real.log p₂) - 1 / (4 * Real.log p₂ ^ 2)) +
        p₂ ^ k₁ / (2 * Real.log p₂) * deltaTrue p₁ p₂ k₁ := by
      dsimp only [w, z₀, deltaTrue]
      rw [two_mul k₁, pow_add]
      field_simp [h1p₁.ne', h1p₂.ne', hlog.ne]
      ring
    have hp₂k_pos : 0 < p₂ ^ k₁ := pow_pos hp₂_pos k₁
    have hp₂k_le : p₂ ^ k₁ ≤ 1 := pow_le_one₀ hp₂_pos.le hp₂_lt.le
    have hs1_neg : p₂ ^ k₁ * (1 - p₂) + Real.log p₂ < 0 := by
      have hlog_strict : Real.log p₂ < p₂ - 1 :=
        Real.log_lt_sub_one_of_pos hp₂_pos hp₂_lt.ne
      have hle : p₂ ^ k₁ * (1 - p₂) ≤ 1 - p₂ := by
        simpa using mul_le_mul_of_nonneg_right hp₂k_le h1p₂.le
      linarith
    have hquad_neg : (k₁ : ℝ) / (2 * Real.log p₂) - 1 / (4 * Real.log p₂ ^ 2) < 0 := by
      have h1 : (k₁ : ℝ) / (2 * Real.log p₂) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k₁) (by linarith)
      have h2 : 0 < 1 / (4 * Real.log p₂ ^ 2) :=
        one_div_pos.mpr (mul_pos (by norm_num) (sq_pos_of_neg hlog))
      linarith
    have hterm1_pos : 0 < p₂ ^ k₁ * (1 - p₂) * (p₂ ^ k₁ * (1 - p₂) + Real.log p₂) *
        ((k₁ : ℝ) / (2 * Real.log p₂) - 1 / (4 * Real.log p₂ ^ 2)) := by
      have ha : 0 < p₂ ^ k₁ * (1 - p₂) := mul_pos hp₂k_pos h1p₂
      have hb : p₂ ^ k₁ * (1 - p₂) * (p₂ ^ k₁ * (1 - p₂) + Real.log p₂) < 0 :=
        mul_neg_of_pos_of_neg ha hs1_neg
      exact mul_pos_of_neg_of_neg hb hquad_neg
    have hterm2_nn : 0 ≤ p₂ ^ k₁ / (2 * Real.log p₂) * deltaTrue p₁ p₂ k₁ := by
      have hcoef : p₂ ^ k₁ / (2 * Real.log p₂) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos hp₂k_pos.le (by linarith)
      exact mul_nonneg_of_nonpos_of_nonpos hcoef (deltaTrue_nonpos hp₁₀ hp₁₂ hp₂_lt k₁)
    rw [hdecomp]
    exact add_pos_of_pos_of_nonneg hterm1_pos hterm2_nn
  have hpos1 : 0 < avgCostLowAfterDerivNum d₁ d₂ p₁ p₂ 1 k₁ β₁ := by
    rw [hw_eq]
    exact mul_pos (sq_pos_of_pos hd₂) (hwz0_pos.trans hw_quad)
  exact hpos1.trans_le hmono_β

private lemma strictAntiOn_Icc_of_Ioc {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hcont : ContinuousOn f (Set.Icc 0 c)) (hanti : StrictAntiOn f (Set.Ioc 0 c)) :
    StrictAntiOn f (Set.Icc 0 c) := by
  have hle_zero : ∀ z ∈ Set.Ioc (0 : ℝ) c, f z ≤ f 0 := by
    intro z hz
    have hne : (nhdsWithin (0 : ℝ) (Set.Ioc 0 z)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hz.1.ne]
      exact ⟨le_rfl, hz.1.le⟩
    have htend : Tendsto f (nhdsWithin (0 : ℝ) (Set.Ioc 0 z)) (𝓝 (f 0)) :=
      (hcont.continuousWithinAt ⟨le_rfl, hc.le⟩).mono_left
        (nhdsWithin_mono 0 (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hz.2)))
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hanti.antitoneOn ⟨ht.1, ht.2.trans hz.2⟩ hz ht.2
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · set z := y / 2
    have hz_pos : 0 < z := half_pos hxy
    have hz_lt : z < y := half_lt_self hxy
    have hz_le : z ≤ c := hz_lt.le.trans hy.2
    exact (hanti ⟨hz_pos, hz_le⟩ ⟨hxy, hy.2⟩ hz_lt).trans_le (hle_zero z ⟨hz_pos, hz_le⟩)
  · exact hanti ⟨hx_pos, hx.2⟩ ⟨hx_pos.trans hxy, hy.2⟩ hxy

private lemma continuousOn_avgCostLowAfterDerivNum (d₁ d₂ p₁ p₂ : ℝ) (k₁ : ℕ) (β : ℝ) :
    ContinuousOn (fun y ↦ avgCostLowAfterDerivNum d₁ d₂ p₁ p₂ y k₁ β) (Set.Ioi 0) := by
  intro y hy
  have hy_ne : y ≠ 0 := (Set.mem_Ioi.mp hy).ne'
  refine ContinuousAt.continuousWithinAt ?_
  simp only [avgCostLowAfterDerivNum_def]
  fun_prop (disch := assumption)

/-- Dichotomy for $y \mapsto J_1(y, k_1, \beta)$ on $[0, 1]$ in the low-after-threshold regime:
either $h(1; k_1, \beta) \le 0$ and $J_1(\cdot, k_1, \beta)$ is strictly antitone on $[0, 1]$
with unique strict unimodal minimizer $y^* = 1$, or $0 < h(1; k_1, \beta)$ and there is a unique
interior minimizer $y^* \in (0, 1)$ where $J_1(\cdot, k_1, \beta)$ is strictly antitone on
$[0, y^*]$ and strictly monotone on $[y^*, 1]$. -/
theorem avgCostLowAfter_dichotomy {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₂ : p₁ < p₂) (hp₂_lt : p₂ < 1)
    (hreg : d₁ * (1 - p₂) < d₂ * (1 - p₁))
    {β : ℝ} (hβ : β ≤ betaMax d₁ d₂ p₁ p₂) (k₁ : ℕ) :
    (avgCostLowAfterDerivNum d₁ d₂ p₁ p₂ 1 k₁ β ≤ 0 ∧
      StrictAntiOn (fun y ↦ avgCostLowAfter d₁ d₂ p₁ p₂ y k₁ β) (Set.Icc 0 1) ∧
      Optimization.IsStrictUnimodalMinOn
        (fun y ↦ avgCostLowAfter d₁ d₂ p₁ p₂ y k₁ β) 0 1 1) ∨
    (0 < avgCostLowAfterDerivNum d₁ d₂ p₁ p₂ 1 k₁ β ∧
      ∃ yStar ∈ Set.Ioo (0 : ℝ) 1,
        StrictAntiOn (fun y ↦ avgCostLowAfter d₁ d₂ p₁ p₂ y k₁ β) (Set.Icc 0 yStar) ∧
        StrictMonoOn (fun y ↦ avgCostLowAfter d₁ d₂ p₁ p₂ y k₁ β) (Set.Icc yStar 1) ∧
        Optimization.IsStrictUnimodalMinOn
          (fun y ↦ avgCostLowAfter d₁ d₂ p₁ p₂ y k₁ β) 0 1 yStar) := by
  have hp₂_pos : 0 < p₂ := hp₁₀.trans_lt hp₁₂
  have hp₁_lt : p₁ < 1 := hp₁₂.trans hp₂_lt
  have hlog : Real.log p₂ < 0 := Real.log_neg hp₂_pos hp₂_lt
  set J := fun y ↦ avgCostLowAfter d₁ d₂ p₁ p₂ y k₁ β
  set h := fun y ↦ avgCostLowAfterDerivNum d₁ d₂ p₁ p₂ y k₁ β
  set G : ℝ → ℝ := fun y ↦ 2 * (d₂ * ((k₁ : ℝ) + 1) - d₁) * y - d₂ / Real.log p₂
  set H : ℝ → ℝ := fun y ↦ (-1 + p₁ + p₂ ^ k₁ * (1 - p₂)) * y + 1 - p₁
  set W := d₂ * (1 - p₁) - d₁ * (1 - p₂)
  have hW_pos : 0 < W := sub_pos.mpr hreg
  have hH_pos : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < H y := by
    intro y hy
    exact (denom_lowAfter_pos hp₁_lt hp₂_pos hp₂_lt k₁ hy).trans_eq (by dsimp only [H]; ring)
  have hh_deriv_sign : ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      (0 < G y → 0 < G y * H y * (p₂ ^ k₁ * W / y)) ∧
      (G y < 0 → G y * H y * (p₂ ^ k₁ * W / y) < 0) := by
    intro y hy
    have hHy : 0 < H y := hH_pos y ⟨hy.1.le, hy.2⟩
    have htail : 0 < p₂ ^ k₁ * W / y := div_pos (mul_pos (pow_pos hp₂_pos k₁) hW_pos) hy.1
    exact ⟨fun hG ↦ mul_pos (mul_pos hG hHy) htail,
      fun hG ↦ mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hG hHy) htail⟩
  have hJ_cont : ContinuousOn J (Set.Icc 0 1) :=
    continuousOn_avgCostLowAfter hp₁_lt hp₂_pos hp₂_lt k₁ β
  have hh_cont : ContinuousOn h (Set.Ioi 0) :=
    continuousOn_avgCostLowAfterDerivNum d₁ d₂ p₁ p₂ k₁ β
  have hh_neg_near_zero : ∀ b ∈ Set.Ioc (0 : ℝ) 1, ∃ y₀ ∈ Set.Ioo (0 : ℝ) b, h y₀ < 0 := by
    intro b hb
    have hmem1 : Set.Iio b ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      nhdsWithin_le_nhds (Iio_mem_nhds hb.1)
    have hmem2 : ∀ᶠ y in nhdsWithin (0 : ℝ) (Set.Ioi 0), h y < 0 :=
      avgCostLowAfterDerivNum_tendsto_neg_atTop hd₂ hp₁₀ hp₁₂ hp₂_lt hreg k₁ β 0
    obtain ⟨y₀, hy₀_neg, hy₀_lt, hy₀_pos⟩ :=
      (hmem2.and (Filter.inter_mem hmem1 self_mem_nhdsWithin)).exists
    exact ⟨y₀, ⟨hy₀_pos, hy₀_lt⟩, hy₀_neg⟩
  have hanti_of_h_neg : ∀ c ∈ Set.Ioc (0 : ℝ) 1, (∀ y ∈ Set.Ioo (0 : ℝ) c, h y < 0) →
      StrictAntiOn J (Set.Icc 0 c) := by
    intro c hc hh_neg
    refine strictAntiOn_Icc_of_Ioc hc.1 (hJ_cont.mono (Set.Icc_subset_Icc_right hc.2)) ?_
    refine strictAntiOn_of_hasDerivWithinAt_neg
      (f' := fun y ↦ avgCostLowAfterDeriv d₁ d₂ p₁ p₂ y k₁ β) (convex_Ioc 0 c)
      (hJ_cont.mono (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hc.2))) ?_ ?_
    · rw [interior_Ioc]
      intro y hy
      exact (hasDerivAt_avgCostLowAfter_Ioc hp₁_lt hp₂_pos hp₂_lt k₁ β
        ⟨hy.1, hy.2.le.trans hc.2⟩).hasDerivWithinAt
    · rw [interior_Ioc]
      intro y hy
      rw [avgCostLowAfterDeriv_def]
      exact div_neg_of_neg_of_pos (hh_neg y hy)
        (sq_pos_of_pos (denom_lowAfter_pos hp₁_lt hp₂_pos hp₂_lt k₁ ⟨hy.1.le, hy.2.le.trans hc.2⟩))
  have hmono_of_h_pos : ∀ c ∈ Set.Ioo (0 : ℝ) 1, (∀ y ∈ Set.Ioo c 1, 0 < h y) →
      StrictMonoOn J (Set.Icc c 1) := by
    intro c hc hh_pos
    refine strictMonoOn_of_hasDerivWithinAt_pos
      (f' := fun y ↦ avgCostLowAfterDeriv d₁ d₂ p₁ p₂ y k₁ β) (convex_Icc c 1)
      (hJ_cont.mono (Set.Icc_subset_Icc_left hc.1.le)) ?_ ?_
    · rw [interior_Icc]
      intro y hy
      exact (hasDerivAt_avgCostLowAfter_Ioc hp₁_lt hp₂_pos hp₂_lt k₁ β
        ⟨hc.1.trans hy.1, hy.2.le⟩).hasDerivWithinAt
    · rw [interior_Icc]
      intro y hy
      rw [avgCostLowAfterDeriv_def]
      exact div_pos (hh_pos y hy)
        (sq_pos_of_pos (denom_lowAfter_pos hp₁_lt hp₂_pos hp₂_lt k₁
          ⟨(hc.1.trans hy.1).le, hy.2.le⟩))
  have hG0 : 0 < -d₂ / Real.log p₂ := div_pos_of_neg_of_neg (neg_neg_of_pos hd₂) hlog
  let h' : ℝ → ℝ := fun y ↦
    (2 * (d₂ * ((k₁ : ℝ) + 1) - d₁) * y - d₂ / Real.log p₂) *
      ((-1 + p₁ + p₂ ^ k₁ * (1 - p₂)) * y + 1 - p₁) *
      (p₂ ^ k₁ * (d₂ * (1 - p₁) - d₁ * (1 - p₂)) / y)
  by_cases hG1 : 0 ≤ G 1
  · have hG_pos : ∀ y ∈ Set.Ioo (0 : ℝ) 1, 0 < G y := by
      intro y hy
      have hlin : G y = (1 - y) * (-d₂ / Real.log p₂) + y * G 1 := by
        dsimp only [G]; ring
      rw [hlin]
      have h1y : 0 < 1 - y := sub_pos.mpr hy.2
      exact add_pos_of_pos_of_nonneg (mul_pos h1y hG0) (mul_nonneg hy.1.le hG1)
    have hh_mono : StrictMonoOn h (Set.Ioc 0 1) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (f' := h') (convex_Ioc 0 1)
        (hh_cont.mono Set.Ioc_subset_Ioi_self) ?_ ?_
      · rw [interior_Ioc]
        intro y hy
        exact (hasDerivAt_avgCostLowAfterDerivNum d₁ d₂ p₁ p₂ k₁ β hy.1).hasDerivWithinAt
      · rw [interior_Ioc]
        intro y hy
        exact (hh_deriv_sign y ⟨hy.1, hy.2.le⟩).1 (hG_pos y hy)
    rcases le_or_gt (h 1) 0 with hh1_le | hh1_pos
    · left
      have hanti : StrictAntiOn J (Set.Icc 0 1) := by
        refine hanti_of_h_neg 1 ⟨zero_lt_one, le_rfl⟩ fun y hy ↦ ?_
        exact (hh_mono ⟨hy.1, hy.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hy.2).trans_le hh1_le
      refine ⟨hh1_le, hanti, Optimization.isStrictUnimodalMinOn_iff.mpr
        ⟨⟨zero_le_one, le_rfl⟩, hanti, ?_⟩⟩
      exact (Set.subsingleton_Icc_of_ge le_rfl).strictMonoOn _
    · right
      obtain ⟨y₀, hy₀, hy₀_neg⟩ := hh_neg_near_zero 1 ⟨zero_lt_one, le_rfl⟩
      have hivt : (0 : ℝ) ∈ Set.Ioo (h y₀) (h 1) := ⟨hy₀_neg, hh1_pos⟩
      obtain ⟨yStar, hyStar_mem, hyStar_eq⟩ := intermediate_value_Ioo hy₀.2.le
        (hh_cont.mono fun x hx ↦ hy₀.1.trans_le hx.1) hivt
      have hyStar_Ioo : yStar ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy₀.1.trans hyStar_mem.1, hyStar_mem.2⟩
      have hanti : StrictAntiOn J (Set.Icc 0 yStar) := by
        refine hanti_of_h_neg yStar ⟨hyStar_Ioo.1, hyStar_Ioo.2.le⟩ fun y hy ↦ ?_
        rw [← hyStar_eq]
        exact hh_mono ⟨hy.1, hy.2.le.trans hyStar_Ioo.2.le⟩
          ⟨hyStar_Ioo.1, hyStar_Ioo.2.le⟩ hy.2
      have hmono : StrictMonoOn J (Set.Icc yStar 1) := by
        refine hmono_of_h_pos yStar hyStar_Ioo fun y hy ↦ ?_
        rw [← hyStar_eq]
        exact hh_mono ⟨hyStar_Ioo.1, hyStar_Ioo.2.le⟩
          ⟨hyStar_Ioo.1.trans hy.1, hy.2.le⟩ hy.1
      exact ⟨hh1_pos, yStar, hyStar_Ioo, hanti, hmono,
        Optimization.isStrictUnimodalMinOn_iff.mpr
          ⟨⟨hyStar_Ioo.1.le, hyStar_Ioo.2.le⟩, hanti, hmono⟩⟩
  · push Not at hG1
    have hdiv_neg : d₂ / Real.log p₂ < 0 := div_neg_of_pos_of_neg hd₂ hlog
    have hk₁_neg : d₂ * ((k₁ : ℝ) + 1) - d₁ < 0 := by
      dsimp only [G] at hG1
      rw [mul_one] at hG1
      linarith
    set y₁ := d₂ / (2 * (d₂ * ((k₁ : ℝ) + 1) - d₁) * Real.log p₂)
    have hy₁_pos : 0 < y₁ := by
      dsimp only [y₁]
      have hden : 0 < 2 * (d₂ * ((k₁ : ℝ) + 1) - d₁) * Real.log p₂ :=
        mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg two_pos hk₁_neg) hlog
      exact div_pos hd₂ hden
    have hy₁_lt : y₁ < 1 := by
      dsimp only [y₁, G] at hG1 ⊢
      have hden : 0 < 2 * (d₂ * ((k₁ : ℝ) + 1) - d₁) * Real.log p₂ :=
        mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg two_pos hk₁_neg) hlog
      rw [div_lt_one hden]
      have hmul := mul_lt_mul_of_neg_right hG1 hlog
      have hsimp1 : (2 * (d₂ * ((k₁ : ℝ) + 1) - d₁) * 1 - d₂ / Real.log p₂) * Real.log p₂ =
          2 * (d₂ * ((k₁ : ℝ) + 1) - d₁) * Real.log p₂ - d₂ := by
        field_simp [hlog.ne]
      linarith
    have hh1_pos : 0 < h 1 :=
      avgCostLowAfterDerivNum_one_pos hd₂ hd₁₂ hp₁₀ hp₁₂ hp₂_lt hβ hk₁_neg hy₁_lt
    have hGy₁ : G y₁ = 0 := by
      dsimp only [G, y₁]
      field_simp [hk₁_neg.ne, hlog.ne]
      ring
    have hG_pos : ∀ y ∈ Set.Ioo (0 : ℝ) y₁, 0 < G y := by
      intro y hy
      have hlin : G y = (1 - y / y₁) * (-d₂ / Real.log p₂) + (y / y₁) * G y₁ := by
        dsimp only [G]
        field_simp [hy₁_pos.ne']
        ring
      rw [hlin, hGy₁, mul_zero, add_zero]
      have h1 : 0 < 1 - y / y₁ := sub_pos.mpr ((div_lt_one hy₁_pos).mpr hy.2)
      exact mul_pos h1 hG0
    have hG_neg : ∀ y ∈ Set.Ioo y₁ 1, G y < 0 := by
      intro y hy
      have hlin : G y = (1 - (y - y₁) / (1 - y₁)) * G y₁ + ((y - y₁) / (1 - y₁)) * G 1 := by
        dsimp only [G]
        field_simp [sub_ne_zero.mpr hy₁_lt.ne']
        ring
      rw [hlin, hGy₁, mul_zero, zero_add]
      have hpos : 0 < (y - y₁) / (1 - y₁) := div_pos (sub_pos.mpr hy.1) (sub_pos.mpr hy₁_lt)
      exact mul_neg_of_pos_of_neg hpos hG1
    have hh_mono_left : StrictMonoOn h (Set.Ioc 0 y₁) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (f' := h') (convex_Ioc 0 y₁)
        (hh_cont.mono Set.Ioc_subset_Ioi_self) ?_ ?_
      · rw [interior_Ioc]
        intro y hy
        exact (hasDerivAt_avgCostLowAfterDerivNum d₁ d₂ p₁ p₂ k₁ β hy.1).hasDerivWithinAt
      · rw [interior_Ioc]
        intro y hy
        exact (hh_deriv_sign y ⟨hy.1, hy.2.le.trans hy₁_lt.le⟩).1 (hG_pos y hy)
    have hh_anti_right : StrictAntiOn h (Set.Icc y₁ 1) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (f' := h') (convex_Icc y₁ 1)
        (hh_cont.mono fun x hx ↦ hy₁_pos.trans_le hx.1) ?_ ?_
      · rw [interior_Icc]
        intro y hy
        exact (hasDerivAt_avgCostLowAfterDerivNum d₁ d₂ p₁ p₂ k₁ β
          (hy₁_pos.trans hy.1)).hasDerivWithinAt
      · rw [interior_Icc]
        intro y hy
        exact (hh_deriv_sign y ⟨hy₁_pos.trans hy.1, hy.2.le⟩).2 (hG_neg y hy)
    have hhy₁_pos : 0 < h y₁ :=
      hh1_pos.trans (hh_anti_right ⟨le_rfl, hy₁_lt.le⟩ ⟨hy₁_lt.le, le_rfl⟩ hy₁_lt)
    obtain ⟨y₀, hy₀, hy₀_neg⟩ := hh_neg_near_zero y₁ ⟨hy₁_pos, hy₁_lt.le⟩
    have hivt : (0 : ℝ) ∈ Set.Ioo (h y₀) (h y₁) := ⟨hy₀_neg, hhy₁_pos⟩
    obtain ⟨yStar, hyStar_mem, hyStar_eq⟩ := intermediate_value_Ioo hy₀.2.le
      (hh_cont.mono fun x hx ↦ hy₀.1.trans_le hx.1) hivt
    have hyStar_Ioo : yStar ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hy₀.1.trans hyStar_mem.1, hyStar_mem.2.trans hy₁_lt⟩
    have hanti : StrictAntiOn J (Set.Icc 0 yStar) := by
      refine hanti_of_h_neg yStar ⟨hyStar_Ioo.1, hyStar_Ioo.2.le⟩ fun y hy ↦ ?_
      rw [← hyStar_eq]
      exact hh_mono_left ⟨hy.1, hy.2.le.trans hyStar_mem.2.le⟩
        ⟨hyStar_Ioo.1, hyStar_mem.2.le⟩ hy.2
    have hmono : StrictMonoOn J (Set.Icc yStar 1) := by
      refine hmono_of_h_pos yStar hyStar_Ioo fun y hy ↦ ?_
      rcases le_total y y₁ with hy_le | hy_ge
      · rw [← hyStar_eq]
        exact hh_mono_left ⟨hyStar_Ioo.1, hyStar_mem.2.le⟩
          ⟨hyStar_Ioo.1.trans hy.1, hy_le⟩ hy.1
      · exact hh1_pos.trans_le (hh_anti_right.antitoneOn ⟨hy_ge, hy.2.le⟩
          ⟨hy₁_lt.le, le_rfl⟩ hy.2.le)
    exact Or.inr ⟨hh1_pos, yStar, hyStar_Ioo, hanti, hmono,
      Optimization.isStrictUnimodalMinOn_iff.mpr
        ⟨⟨hyStar_Ioo.1.le, hyStar_Ioo.2.le⟩, hanti, hmono⟩⟩

private lemma unimodal_combo_le_of_le {f : ℝ → ℝ} {a b x₀ x y u v : ℝ}
    (h : Optimization.IsUnimodalMinOn f a b x₀) (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) (hxy : x ≤ y) :
    f (u * x + v * y) ≤ max (f x) (f y) := by
  have hx_eq : x = (u + v) * x := by rw [huv, one_mul]
  have hy_eq : y = (u + v) * y := by rw [huv, one_mul]
  have hxw : x ≤ u * x + v * y := by
    have h1 : u * x + v * y - x = v * (y - x) := by
      calc u * x + v * y - x = u * x + v * y - (u + v) * x := by nth_rw 2 [hx_eq]
        _ = v * (y - x) := by ring
    linarith [mul_nonneg hv (sub_nonneg.mpr hxy)]
  have hwy : u * x + v * y ≤ y := by
    have h1 : y - (u * x + v * y) = u * (y - x) := by
      calc y - (u * x + v * y) = (u + v) * y - (u * x + v * y) := by nth_rw 1 [hy_eq]
        _ = u * (y - x) := by ring
    linarith [mul_nonneg hu (sub_nonneg.mpr hxy)]
  rcases le_total (u * x + v * y) x₀ with hw | hw
  · exact (h.antitoneOn ⟨hx.1, hxw.trans hw⟩ ⟨hx.1.trans hxw, hw⟩ hxw).trans (le_max_left _ _)
  · exact (h.monotoneOn ⟨hw, hwy.trans hy.2⟩ ⟨hw.trans hwy, hy.2⟩ hwy).trans (le_max_right _ _)

private lemma isUnimodalMinOn_quasiconvexOn {f : ℝ → ℝ} {a b x₀ : ℝ}
    (h : Optimization.IsUnimodalMinOn f a b x₀) : QuasiconvexOn ℝ (Set.Icc a b) f := by
  rw [quasiconvexOn_iff_le_max]
  refine ⟨convex_Icc a b, fun x hx y hy u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases le_total x y with hxy | hyx
  · exact unimodal_combo_le_of_le h hx hy hu hv huv hxy
  · rw [add_comm, max_comm]
    exact unimodal_combo_le_of_le h hy hx hv hu (add_comm u v ▸ huv) hyx

/-- Quasiconvexity of $y \mapsto J_1(y, k_1, \beta)$ on $[0, 1]$ in the low-after-threshold
regime. -/
theorem quasiconvexOn_Icc_avgCostLowAfter {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₂ : p₁ < p₂) (hp₂_lt : p₂ < 1)
    (hreg : d₁ * (1 - p₂) < d₂ * (1 - p₁))
    {β : ℝ} (hβ : β ≤ betaMax d₁ d₂ p₁ p₂) (k₁ : ℕ) :
    QuasiconvexOn ℝ (Set.Icc 0 1) (fun y ↦ avgCostLowAfter d₁ d₂ p₁ p₂ y k₁ β) := by
  rcases avgCostLowAfter_dichotomy hd₂ hd₁₂ hp₁₀ hp₁₂ hp₂_lt hreg hβ k₁ with
    ⟨_, _, hunim⟩ | ⟨_, _, _, _, _, hunim⟩
  · exact isUnimodalMinOn_quasiconvexOn hunim.toIsUnimodalMinOn
  · exact isUnimodalMinOn_quasiconvexOn hunim.toIsUnimodalMinOn

/-- Quasiconvexity of $y \mapsto J_1(y, k_1, \beta)$ on $(0, 1]$ in the low-after-threshold
regime. -/
theorem quasiconvexOn_avgCostLowAfter {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₂ : p₁ < p₂) (hp₂_lt : p₂ < 1)
    (hreg : d₁ * (1 - p₂) < d₂ * (1 - p₁))
    {β : ℝ} (hβ : β ≤ betaMax d₁ d₂ p₁ p₂) (k₁ : ℕ) :
    QuasiconvexOn ℝ (Set.Ioc 0 1) (fun y ↦ avgCostLowAfter d₁ d₂ p₁ p₂ y k₁ β) :=
  Convex.quasiconvexOn_restrict
    (quasiconvexOn_Icc_avgCostLowAfter hd₂ hd₁₂ hp₁₀ hp₁₂ hp₂_lt hreg hβ k₁)
    Set.Ioc_subset_Icc_self (convex_Ioc 0 1)

/-- Existence and uniqueness of the strict unimodal minimizer $y^* \in [0, 1]$ of
$y \mapsto J_1(y, k_1, \beta)$ in the low-after-threshold regime. -/
theorem existsUnique_isStrictUnimodalMinOn_avgCostLowAfter {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₂ : p₁ < p₂) (hp₂_lt : p₂ < 1)
    (hreg : d₁ * (1 - p₂) < d₂ * (1 - p₁))
    {β : ℝ} (hβ : β ≤ betaMax d₁ d₂ p₁ p₂) (k₁ : ℕ) :
    ∃! yStar ∈ Set.Icc (0 : ℝ) 1,
      Optimization.IsStrictUnimodalMinOn
        (fun y ↦ avgCostLowAfter d₁ d₂ p₁ p₂ y k₁ β) 0 1 yStar := by
  rcases avgCostLowAfter_dichotomy hd₂ hd₁₂ hp₁₀ hp₁₂ hp₂_lt hreg hβ k₁ with
    ⟨_, _, hunim⟩ | ⟨_, yStar, _, _, _, hunim⟩
  · exact ⟨1, ⟨hunim.mem_Icc, hunim⟩, fun _ ⟨_, h₁⟩ ↦ hunim.eq_of_isStrictUnimodalMinOn h₁⟩
  · exact ⟨yStar, ⟨hunim.mem_Icc, hunim⟩, fun _ ⟨_, h₁⟩ ↦ hunim.eq_of_isStrictUnimodalMinOn h₁⟩

/-- Existence and uniqueness of the strict unimodal minimizer $y^* \in (0, 1]$ of
$y \mapsto J_1(y, k_1, \beta)$ in the low-after-threshold regime (the minimizer is always
strictly positive). -/
theorem existsUnique_pos_isStrictUnimodalMinOn_avgCostLowAfter {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₂ : p₁ < p₂) (hp₂_lt : p₂ < 1)
    (hreg : d₁ * (1 - p₂) < d₂ * (1 - p₁))
    {β : ℝ} (hβ : β ≤ betaMax d₁ d₂ p₁ p₂) (k₁ : ℕ) :
    ∃! yStar ∈ Set.Ioc (0 : ℝ) 1,
      Optimization.IsStrictUnimodalMinOn
        (fun y ↦ avgCostLowAfter d₁ d₂ p₁ p₂ y k₁ β) 0 1 yStar := by
  rcases avgCostLowAfter_dichotomy hd₂ hd₁₂ hp₁₀ hp₁₂ hp₂_lt hreg hβ k₁ with
    ⟨_, _, hunim⟩ | ⟨_, yStar, hyStar, _, _, hunim⟩
  · exact ⟨1, ⟨⟨zero_lt_one, le_rfl⟩, hunim⟩,
      fun _ ⟨_, h₁⟩ ↦ hunim.eq_of_isStrictUnimodalMinOn h₁⟩
  · exact ⟨yStar, ⟨⟨hyStar.1, hyStar.2.le⟩, hunim⟩,
      fun _ ⟨_, h₁⟩ ↦ hunim.eq_of_isStrictUnimodalMinOn h₁⟩

end UnimodalityAndQuasiconvexity

section DiscreteMinimizationAndInnerSearch

private lemma log_div_log_nonneg {p₂ y : ℝ} (hp₂_pos : 0 < p₂) (hp₂_lt : p₂ < 1)
    (hy_pos : 0 < y) (hy_le : y ≤ 1) :
    0 ≤ Real.log y / Real.log p₂ :=
  div_nonneg_of_nonpos (Real.log_nonpos hy_pos.le hy_le) (Real.log_neg hp₂_pos hp₂_lt).le

private lemma log_div_log_antitone {p₂ a b : ℝ} (hp₂_pos : 0 < p₂) (hp₂_lt : p₂ < 1)
    (ha_pos : 0 < a) (hab : a ≤ b) :
    Real.log b / Real.log p₂ ≤ Real.log a / Real.log p₂ := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonpos_right (Real.log_le_log ha_pos hab)
    (inv_nonpos.mpr (Real.log_neg hp₂_pos hp₂_lt).le)

private lemma rpow_log_div_log {p₂ y : ℝ} (hp₂_pos : 0 < p₂) (hp₂_lt : p₂ < 1) (hy_pos : 0 < y) :
    p₂ ^ (Real.log y / Real.log p₂) = y := by
  have hlog_ne : Real.log p₂ ≠ 0 := (Real.log_neg hp₂_pos hp₂_lt).ne
  rw [Real.rpow_def_of_pos hp₂_pos, mul_div_cancel₀ _ hlog_ne, Real.exp_log hy_pos]

/-- Given any unimodal minimizer $y^* \in (0, 1]$ of $y \mapsto J_1(y, k_1, \beta)$ on $[0, 1]$,
the discrete minimum over $p_2^m$ ($m \in \mathbb{N}$) is attained at either
$\lfloor \log_{p_2}(y^*) \rfloor$ or $\lceil \log_{p_2}(y^*) \rceil$. -/
theorem exists_mem_pair_floor_ceil_isMin_pow {d₁ d₂ p₁ p₂ yStar : ℝ} {k₁ : ℕ} {β : ℝ}
    (hp₂_pos : 0 < p₂) (hp₂_lt : p₂ < 1) (hyStar : yStar ∈ Set.Ioc (0 : ℝ) 1)
    (hunim : Optimization.IsUnimodalMinOn
      (fun y ↦ avgCostLowAfter d₁ d₂ p₁ p₂ y k₁ β) 0 1 yStar) :
    let xStar := Real.log yStar / Real.log p₂
    let m₀ := Nat.floor xStar
    let m₁ := Nat.ceil xStar
    ∀ m : ℕ,
      min (avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m₀) k₁ β)
          (avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m₁) k₁ β) ≤
        avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m) k₁ β := by
  intro xStar m₀ m₁ m
  have hxStar_nn : 0 ≤ xStar := log_div_log_nonneg hp₂_pos hp₂_lt hyStar.1 hyStar.2
  have hm₀_le : (m₀ : ℝ) ≤ xStar := Nat.floor_le hxStar_nn
  have hle_m₁ : xStar ≤ (m₁ : ℝ) := Nat.le_ceil xStar
  have hyStar_eq : p₂ ^ xStar = yStar := rpow_log_div_log hp₂_pos hp₂_lt hyStar.1
  have hyStar_le_m₀ : yStar ≤ p₂ ^ m₀ := by
    rw [← hyStar_eq, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hp₂_pos hp₂_lt.le hm₀_le
  have hm₁_le_yStar : p₂ ^ m₁ ≤ yStar := by
    rw [← hyStar_eq, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hp₂_pos hp₂_lt.le hle_m₁
  have hm₀_le_one : p₂ ^ m₀ ≤ 1 := pow_le_one₀ hp₂_pos.le hp₂_lt.le
  have hm₁_nn : 0 ≤ p₂ ^ m₁ := pow_nonneg hp₂_pos.le m₁
  rcases le_total (m : ℝ) xStar with hm_le | hx_le
  · have hmm₀ : m ≤ m₀ := Nat.le_floor hm_le
    have hp_le : p₂ ^ m₀ ≤ p₂ ^ m :=
      pow_le_pow_of_le_one hp₂_pos.le hp₂_lt.le hmm₀
    have hm_le_one : p₂ ^ m ≤ 1 := pow_le_one₀ hp₂_pos.le hp₂_lt.le
    have hcost : avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m₀) k₁ β ≤
        avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m) k₁ β :=
      hunim.monotoneOn ⟨hyStar_le_m₀, hm₀_le_one⟩ ⟨hyStar_le_m₀.trans hp_le, hm_le_one⟩ hp_le
    exact (min_le_left _ _).trans hcost
  · have hm₁m : m₁ ≤ m := Nat.ceil_le.mpr hx_le
    have hp_le : p₂ ^ m ≤ p₂ ^ m₁ :=
      pow_le_pow_of_le_one hp₂_pos.le hp₂_lt.le hm₁m
    have hm_nn : 0 ≤ p₂ ^ m := pow_nonneg hp₂_pos.le m
    have hcost : avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m₁) k₁ β ≤
        avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m) k₁ β :=
      hunim.antitoneOn ⟨hm_nn, hp_le.trans hm₁_le_yStar⟩ ⟨hm₁_nn, hm₁_le_yStar⟩ hp_le
    exact (min_le_right _ _).trans hcost

/-- For any $\beta \in \mathbb{R}$ and $k_1 \in \mathbb{N}$ in the low-after-threshold regime,
$m \mapsto J_1(p_2^m, k_1, \beta)$ attains its global minimum over $m \in \mathbb{N}$. -/
theorem exists_nat_isMin_avgCostLowAfter_pow {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂)
    (hp₁₀ : 0 ≤ p₁) (hp₁₂ : p₁ < p₂) (hp₂_lt : p₂ < 1)
    (hreg : d₁ * (1 - p₂) < d₂ * (1 - p₁)) (k₁ : ℕ) (β : ℝ) :
    ∃ mOpt : ℕ, ∀ m : ℕ,
      avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ mOpt) k₁ β ≤
        avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m) k₁ β := by
  have hp₂_pos : 0 < p₂ := hp₁₀.trans_lt hp₁₂
  have hp₁_lt : p₁ < 1 := hp₁₂.trans hp₂_lt
  set J := fun y ↦ avgCostLowAfter d₁ d₂ p₁ p₂ y k₁ β
  have hev := avgCostLowAfterDerivNum_tendsto_neg_atTop hd₂ hp₁₀ hp₁₂ hp₂_lt hreg k₁ β 0
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hev
  set δ := min (δ₀ / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) zero_lt_one
  have hδ_le : δ ≤ 1 := min_le_right _ _
  have hδ_lt : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
  have hJ_cont : ContinuousOn J (Set.Icc 0 δ) :=
    (continuousOn_avgCostLowAfter hp₁_lt hp₂_pos hp₂_lt k₁ β).mono (Set.Icc_subset_Icc_right hδ_le)
  have hanti_Ioc : StrictAntiOn J (Set.Ioc 0 δ) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg
      (f' := fun y ↦ avgCostLowAfterDeriv d₁ d₂ p₁ p₂ y k₁ β) (convex_Ioc 0 δ)
      (hJ_cont.mono Set.Ioc_subset_Icc_self) ?_ ?_
    · rw [interior_Ioc]
      intro y hy
      exact (hasDerivAt_avgCostLowAfter_Ioc hp₁_lt hp₂_pos hp₂_lt k₁ β
        ⟨hy.1, hy.2.le.trans hδ_le⟩).hasDerivWithinAt
    · rw [interior_Ioc]
      intro y hy
      have hy_dist : dist y 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]
        exact hy.2.trans hδ_lt
      have hnum_neg : avgCostLowAfterDerivNum d₁ d₂ p₁ p₂ y k₁ β < 0 := hδ₀ hy_dist hy.1
      rw [avgCostLowAfterDeriv_def]
      exact div_neg_of_neg_of_pos hnum_neg
        (sq_pos_of_pos (denom_lowAfter_pos hp₁_lt hp₂_pos hp₂_lt k₁
          ⟨hy.1.le, hy.2.le.trans hδ_le⟩))
  have hpow_tend : Tendsto (fun m : ℕ ↦ p₂ ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hp₂_pos.le hp₂_lt
  obtain ⟨M, hM⟩ := (hpow_tend.eventually (Iio_mem_nhds hδ_pos)).exists_forall_of_atTop
  have hne : (Finset.range (M + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
  obtain ⟨mOpt, _, hmOpt⟩ := Finset.exists_min_image (Finset.range (M + 1))
    (fun m ↦ J (p₂ ^ m)) hne
  refine ⟨mOpt, fun m ↦ ?_⟩
  rcases le_or_gt m M with hm_le | hm_gt
  · exact hmOpt m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le))
  · have hmOpt_le : J (p₂ ^ mOpt) ≤ J (p₂ ^ M) :=
      hmOpt M (Finset.mem_range.mpr (Nat.lt_succ_self M))
    have hpow_le : p₂ ^ m ≤ p₂ ^ M :=
      pow_le_pow_of_le_one hp₂_pos.le hp₂_lt.le hm_gt.le
    have hM_mem : p₂ ^ M ∈ Set.Ioc (0 : ℝ) δ := ⟨pow_pos hp₂_pos M, (hM M le_rfl).le⟩
    have hm_mem : p₂ ^ m ∈ Set.Ioc (0 : ℝ) δ := ⟨pow_pos hp₂_pos m, hpow_le.trans hM_mem.2⟩
    exact hmOpt_le.trans (hanti_Ioc.antitoneOn hm_mem hM_mem hpow_le)

/-- At $y = 1$, the derivative $\frac{\partial J_1}{\partial y}(1, k_1, \beta)$ is negative if and
only if its numerator $h(1; k_1, \beta)$ is negative. -/
theorem avgCostLowAfterDeriv_one_lt_zero_iff {d₁ d₂ p₁ p₂ : ℝ} (hp₂_pos : 0 < p₂)
    (hp₂_lt : p₂ < 1) (k₁ : ℕ) (β : ℝ) :
    avgCostLowAfterDeriv d₁ d₂ p₁ p₂ 1 k₁ β < 0 ↔
      avgCostLowAfterDerivNum d₁ d₂ p₁ p₂ 1 k₁ β < 0 := by
  have heq : (1 - p₁ + (-1 + p₁ + p₂ ^ k₁ * (1 - p₂)) * 1) ^ 2 =
      (p₂ ^ k₁ * (1 - p₂)) ^ 2 := by ring
  have hden_pos : 0 < (p₂ ^ k₁ * (1 - p₂)) ^ 2 :=
    sq_pos_of_pos (mul_pos (pow_pos hp₂_pos k₁) (sub_pos.mpr hp₂_lt))
  rw [avgCostLowAfterDeriv_def, heq, div_neg_iff]
  constructor
  · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
    · exact False.elim (lt_asymm hden_pos hneg)
    · exact hneg
  · intro hneg
    exact Or.inr ⟨hneg, hden_pos⟩

/-- When $h(1; k_1, \beta) < 0$, $m = 0$ ($y = 1$) minimizes $J_1(p_2^m, k_1, \beta)$ over all
$m \in \mathbb{N}$. -/
theorem isMin_zero_pow_of_derivNum_one_neg {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₂ : p₁ < p₂) (hp₂_lt : p₂ < 1)
    (hreg : d₁ * (1 - p₂) < d₂ * (1 - p₁))
    {β : ℝ} (hβ : β ≤ betaMax d₁ d₂ p₁ p₂) {k₁ : ℕ}
    (hderiv : avgCostLowAfterDerivNum d₁ d₂ p₁ p₂ 1 k₁ β < 0) :
    ∀ m : ℕ,
      avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ 0) k₁ β ≤
        avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m) k₁ β := by
  have hp₂_pos : 0 < p₂ := hp₁₀.trans_lt hp₁₂
  rcases avgCostLowAfter_dichotomy hd₂ hd₁₂ hp₁₀ hp₁₂ hp₂_lt hreg hβ k₁ with
    ⟨_, hanti, _⟩ | ⟨hpos, _⟩
  · intro m
    have hm_nn : 0 ≤ p₂ ^ m := pow_nonneg hp₂_pos.le m
    have hm_le : p₂ ^ m ≤ 1 := pow_le_one₀ hp₂_pos.le hp₂_lt.le
    rw [pow_zero]
    exact hanti.antitoneOn ⟨hm_nn, hm_le⟩ ⟨zero_le_one, le_rfl⟩ hm_le
  · exact False.elim (lt_asymm hderiv hpos)

/-- For any positive bracket $[y_0, y_1] \subseteq (0, 1]$ containing a unimodal minimizer $y^*$ of
$y \mapsto J_1(y, k_1, \beta)$ on $[0, 1]$, the repaired integer candidate interval
$[\lfloor \log_{p_2}(y_1) \rfloor, \lceil \log_{p_2}(y_0) \rceil]$ contains a global minimizer
of $m \mapsto J_1(p_2^m, k_1, \beta)$ over all $m \in \mathbb{N}$. -/
theorem exists_mem_Icc_log_isMin_pow {d₁ d₂ p₁ p₂ yStar y₀ y₁ : ℝ} {k₁ : ℕ} {β : ℝ}
    (hp₂_pos : 0 < p₂) (hp₂_lt : p₂ < 1)
    (hunim : Optimization.IsUnimodalMinOn
      (fun y ↦ avgCostLowAfter d₁ d₂ p₁ p₂ y k₁ β) 0 1 yStar)
    (hy₀_pos : 0 < y₀) (hy₀_le : y₀ ≤ yStar) (hle_y₁ : yStar ≤ y₁) (hy₁_le : y₁ ≤ 1) :
    ∃ mOpt ∈ Finset.Icc ⌊Real.log y₁ / Real.log p₂⌋₊ ⌈Real.log y₀ / Real.log p₂⌉₊,
      ∀ m : ℕ, avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ mOpt) k₁ β ≤
        avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m) k₁ β := by
  have hyStar_pos : 0 < yStar := hy₀_pos.trans_le hy₀_le
  have hyStar_le : yStar ≤ 1 := hle_y₁.trans hy₁_le
  let xStar := Real.log yStar / Real.log p₂
  let m₀ := Nat.floor xStar
  let m₁ := Nat.ceil xStar
  have hx_lo : Real.log y₁ / Real.log p₂ ≤ xStar :=
    log_div_log_antitone hp₂_pos hp₂_lt hyStar_pos hle_y₁
  have hx_hi : xStar ≤ Real.log y₀ / Real.log p₂ :=
    log_div_log_antitone hp₂_pos hp₂_lt hy₀_pos hy₀_le
  have hm₀₁ : m₀ ≤ m₁ := Nat.floor_le_ceil xStar
  have hm₀_mem : m₀ ∈ Finset.Icc ⌊Real.log y₁ / Real.log p₂⌋₊ ⌈Real.log y₀ / Real.log p₂⌉₊ :=
    Finset.mem_Icc.mpr ⟨Nat.floor_mono hx_lo, hm₀₁.trans (Nat.ceil_mono hx_hi)⟩
  have hm₁_mem : m₁ ∈ Finset.Icc ⌊Real.log y₁ / Real.log p₂⌋₊ ⌈Real.log y₀ / Real.log p₂⌉₊ :=
    Finset.mem_Icc.mpr ⟨(Nat.floor_mono hx_lo).trans hm₀₁, Nat.ceil_mono hx_hi⟩
  have hpair := exists_mem_pair_floor_ceil_isMin_pow (d₁ := d₁) (d₂ := d₂) (p₁ := p₁)
    (k₁ := k₁) (β := β) hp₂_pos hp₂_lt ⟨hyStar_pos, hyStar_le⟩ hunim
  rcases le_total (avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m₀) k₁ β)
      (avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m₁) k₁ β) with hle | hle
  · refine ⟨m₀, hm₀_mem, fun m ↦ ?_⟩
    have hpair_m : min (avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m₀) k₁ β)
        (avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m₁) k₁ β) ≤
        avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m) k₁ β := hpair m
    rwa [min_eq_left hle] at hpair_m
  · refine ⟨m₁, hm₁_mem, fun m ↦ ?_⟩
    have hpair_m : min (avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m₀) k₁ β)
        (avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m₁) k₁ β) ≤
        avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m) k₁ β := hpair m
    rwa [min_eq_right hle] at hpair_m

/-- Once the golden-section stopping condition $p_2 y_1 < y_0$ holds for $0 < y_0 \le y_1 \le 1$,
the repaired integer candidate interval
$[\lfloor \log_{p_2}(y_1) \rfloor, \lceil \log_{p_2}(y_0) \rceil]$ contains at most $3$
candidates. -/
theorem card_Icc_log_le_three {p₂ y₀ y₁ : ℝ} (hp₂_pos : 0 < p₂) (hp₂_lt : p₂ < 1)
    (hy₀_pos : 0 < y₀) (hy₀₁ : y₀ ≤ y₁) (hy₁_le : y₁ ≤ 1) (hstop : p₂ * y₁ < y₀) :
    (Finset.Icc ⌊Real.log y₁ / Real.log p₂⌋₊ ⌈Real.log y₀ / Real.log p₂⌉₊).card ≤ 3 := by
  have hy₁_pos : 0 < y₁ := hy₀_pos.trans_le hy₀₁
  have hlog_neg : Real.log p₂ < 0 := Real.log_neg hp₂_pos hp₂_lt
  set a := Real.log y₁ / Real.log p₂
  set b := Real.log y₀ / Real.log p₂
  have hb_nn : 0 ≤ b := log_div_log_nonneg hp₂_pos hp₂_lt hy₀_pos (hy₀₁.trans hy₁_le)
  have hlog_stop : Real.log p₂ + Real.log y₁ < Real.log y₀ := by
    rw [← Real.log_mul hp₂_pos.ne' hy₁_pos.ne']
    exact Real.log_lt_log (mul_pos hp₂_pos hy₁_pos) hstop
  have hba_lt : b - a < 1 := by
    have hdiv : Real.log y₀ / Real.log p₂ < (Real.log p₂ + Real.log y₁) / Real.log p₂ := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_lt_mul_of_neg_right hlog_stop (inv_lt_zero.mpr hlog_neg)
    have hsplit : (Real.log p₂ + Real.log y₁) / Real.log p₂ = 1 + a := by
      dsimp only [a]
      field_simp [hlog_neg.ne]
    dsimp only [b]
    linarith
  have hceil_lt : (⌈b⌉₊ : ℝ) < b + 1 := Nat.ceil_lt_add_one hb_nn
  have ha_lt : a < (⌊a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one a
  have hdiff_real : (⌈b⌉₊ : ℝ) - (⌊a⌋₊ : ℝ) < 3 := by linarith
  have hdiff_nat : ⌈b⌉₊ - ⌊a⌋₊ ≤ 2 := by
    by_contra hgt
    have hle : ⌊a⌋₊ + 3 ≤ ⌈b⌉₊ := by omega
    have hle_real : ((⌊a⌋₊ + 3 : ℕ) : ℝ) ≤ (⌈b⌉₊ : ℝ) := Nat.cast_le.mpr hle
    push_cast at hle_real
    linarith
  rw [Nat.card_Icc]
  omega

/-- Finite termination and exactness of golden-section search on $[0, 1]$ for
$y \mapsto J_1(y, k_1, \beta)$: there exists an iteration count $K \in \mathbb{N}$ whose bracket
$(a_K, b_K)$ satisfies $0 < a_K \le b_K \le 1$ and the stopping condition $p_2 b_K < a_K$,
yielding at most $3$ integer candidates among which the exact minimizer over $m \in \mathbb{N}$
lies. -/
theorem exists_goldenSectionIter_bracket_isMin_pow {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂)
    (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₂ : p₁ < p₂) (hp₂_lt : p₂ < 1)
    (hreg : d₁ * (1 - p₂) < d₂ * (1 - p₁))
    {β : ℝ} (hβ : β ≤ betaMax d₁ d₂ p₁ p₂) (k₁ : ℕ) :
    let J := fun y ↦ avgCostLowAfter d₁ d₂ p₁ p₂ y k₁ β
    ∃ K : ℕ,
      let ab := Optimization.goldenSectionIter J K 0 1
      0 < ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ 1 ∧ p₂ * ab.2 < ab.1 ∧
      (Finset.Icc ⌊Real.log ab.2 / Real.log p₂⌋₊ ⌈Real.log ab.1 / Real.log p₂⌉₊).card ≤ 3 ∧
      ∃ mOpt ∈ Finset.Icc ⌊Real.log ab.2 / Real.log p₂⌋₊ ⌈Real.log ab.1 / Real.log p₂⌉₊,
        ∀ m : ℕ, J (p₂ ^ mOpt) ≤ J (p₂ ^ m) := by
  intro J
  have hp₂_pos : 0 < p₂ := hp₁₀.trans_lt hp₁₂
  obtain ⟨yStar, ⟨hyStar_mem, hunim⟩, -⟩ :=
    existsUnique_pos_isStrictUnimodalMinOn_avgCostLowAfter hd₂ hd₁₂ hp₁₀ hp₁₂ hp₂_lt hreg hβ k₁
  have h1 : Tendsto (fun k ↦ (Optimization.goldenSectionIter J k 0 1).1) atTop (𝓝 yStar) :=
    Optimization.tendsto_goldenSectionIter_fst hunim
  have h2 : Tendsto (fun k ↦ (Optimization.goldenSectionIter J k 0 1).2) atTop (𝓝 yStar) :=
    Optimization.tendsto_goldenSectionIter_snd hunim
  have hdiff_tend : Tendsto
      (fun k ↦ (Optimization.goldenSectionIter J k 0 1).1 -
        p₂ * (Optimization.goldenSectionIter J k 0 1).2)
      atTop (𝓝 (yStar - p₂ * yStar)) :=
    h1.sub (tendsto_const_nhds.mul h2)
  have hlim_pos : 0 < yStar - p₂ * yStar := by
    have h1p₂ : 0 < 1 - p₂ := sub_pos.mpr hp₂_lt
    nlinarith [hyStar_mem.1]
  have hev1 := h1.eventually (Ioi_mem_nhds hyStar_mem.1)
  have hev2 := hdiff_tend.eventually (Ioi_mem_nhds hlim_pos)
  obtain ⟨K, hK1, hK2⟩ := (hev1.and hev2).exists
  have hbr := Optimization.goldenSectionIter_mem_bracket hunim K
  have hyStar_mem_K : yStar ∈ Set.Icc (Optimization.goldenSectionIter J K 0 1).1
      (Optimization.goldenSectionIter J K 0 1).2 := hbr.1
  have hab_sub : Set.Icc (Optimization.goldenSectionIter J K 0 1).1
      (Optimization.goldenSectionIter J K 0 1).2 ⊆ Set.Icc 0 1 := hbr.2
  have ha_pos : 0 < (Optimization.goldenSectionIter J K 0 1).1 := hK1
  have hab_le : (Optimization.goldenSectionIter J K 0 1).1 ≤
      (Optimization.goldenSectionIter J K 0 1).2 := hyStar_mem_K.1.trans hyStar_mem_K.2
  have hb_le : (Optimization.goldenSectionIter J K 0 1).2 ≤ 1 :=
    (hab_sub (Set.right_mem_Icc.mpr hab_le)).2
  have hstop : p₂ * (Optimization.goldenSectionIter J K 0 1).2 <
      (Optimization.goldenSectionIter J K 0 1).1 := sub_pos.mp hK2
  have hcard : (Finset.Icc
      ⌊Real.log (Optimization.goldenSectionIter J K 0 1).2 / Real.log p₂⌋₊
      ⌈Real.log (Optimization.goldenSectionIter J K 0 1).1 / Real.log p₂⌉₊).card ≤ 3 :=
    card_Icc_log_le_three hp₂_pos hp₂_lt ha_pos hab_le hb_le hstop
  obtain ⟨mOpt, hmOpt_mem, hmOpt_min⟩ :=
    exists_mem_Icc_log_isMin_pow hp₂_pos hp₂_lt hunim.toIsUnimodalMinOn
      ha_pos hyStar_mem_K.1 hyStar_mem_K.2 hb_le
  exact ⟨K, ha_pos, hab_le, hb_le, hstop, hcard, mOpt, hmOpt_mem, hmOpt_min⟩

/-- Exact inner optimal cost returned by the repaired golden-section threshold search over
$k_1 \in \{0, \dots, \lfloor d_1 / d_2 \rfloor\}$ and $m \in \mathbb{N}$ for fixed $\beta$. -/
noncomputable def alg1InnerOptCost (d₁ d₂ p₁ p₂ β : ℝ) : ℝ := by
  classical
  exact
    (Finset.range (⌊d₁ / d₂⌋₊ + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      fun k₁ ↦
        let J := fun y ↦ avgCostLowAfter d₁ d₂ p₁ p₂ y k₁ β
        if hcond : 0 < d₂ ∧ d₂ ≤ d₁ ∧ 0 ≤ p₁ ∧ p₁ < p₂ ∧ p₂ < 1 ∧
            d₁ * (1 - p₂) < d₂ * (1 - p₁) ∧ β ≤ betaMax d₁ d₂ p₁ p₂ then
          if avgCostLowAfterDerivNum d₁ d₂ p₁ p₂ 1 k₁ β < 0 then
            J (p₂ ^ 0)
          else
            let hK := exists_goldenSectionIter_bracket_isMin_pow
              hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1 hcond.2.2.2.2.1
              hcond.2.2.2.2.2.1 hcond.2.2.2.2.2.2 k₁
            let K := Nat.find hK
            let ab := Optimization.goldenSectionIter J K 0 1
            let cand :=
              Finset.Icc ⌊Real.log ab.2 / Real.log p₂⌋₊ ⌈Real.log ab.1 / Real.log p₂⌉₊
            have hcand : cand.Nonempty := by
              obtain ⟨mOpt, hmOpt, -⟩ := (Nat.find_spec hK).2.2.2.2.2
              exact ⟨mOpt, hmOpt⟩
            cand.inf' hcand (fun m ↦ J (p₂ ^ m))
        else
          0

private lemma exists_isMin_alg1InnerBranch {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂)
    (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₂ : p₁ < p₂) (hp₂_lt : p₂ < 1)
    (hreg : d₁ * (1 - p₂) < d₂ * (1 - p₁))
    {β : ℝ} (hβ : β ≤ betaMax d₁ d₂ p₁ p₂) (k₁ : ℕ) :
    let branch : ℕ → ℝ := fun k ↦ by
      classical
      exact
        let J := fun y ↦ avgCostLowAfter d₁ d₂ p₁ p₂ y k β
        if hcond : 0 < d₂ ∧ d₂ ≤ d₁ ∧ 0 ≤ p₁ ∧ p₁ < p₂ ∧ p₂ < 1 ∧
            d₁ * (1 - p₂) < d₂ * (1 - p₁) ∧ β ≤ betaMax d₁ d₂ p₁ p₂ then
          if avgCostLowAfterDerivNum d₁ d₂ p₁ p₂ 1 k β < 0 then
            J (p₂ ^ 0)
          else
            let hK := exists_goldenSectionIter_bracket_isMin_pow
              hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1 hcond.2.2.2.2.1
              hcond.2.2.2.2.2.1 hcond.2.2.2.2.2.2 k
            let K := Nat.find hK
            let ab := Optimization.goldenSectionIter J K 0 1
            let cand :=
              Finset.Icc ⌊Real.log ab.2 / Real.log p₂⌋₊ ⌈Real.log ab.1 / Real.log p₂⌉₊
            have hcand : cand.Nonempty := by
              obtain ⟨mOpt, hmOpt, -⟩ := (Nat.find_spec hK).2.2.2.2.2
              exact ⟨mOpt, hmOpt⟩
            cand.inf' hcand (fun m ↦ J (p₂ ^ m))
        else
          0
    ∃ mOpt : ℕ,
      branch k₁ = avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ mOpt) k₁ β ∧
      ∀ m : ℕ, avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ mOpt) k₁ β ≤
        avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m) k₁ β := by
  classical
  intro branch
  dsimp only [branch]
  split_ifs with hcond hderiv
  · exact ⟨0, rfl, isMin_zero_pow_of_derivNum_one_neg hd₂ hd₁₂ hp₁₀ hp₁₂ hp₂_lt hreg hβ hderiv⟩
  · set hK := exists_goldenSectionIter_bracket_isMin_pow
      hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1 hcond.2.2.2.2.1
      hcond.2.2.2.2.2.1 hcond.2.2.2.2.2.2 k₁
    set K := Nat.find hK
    set ab := Optimization.goldenSectionIter
      (fun y ↦ avgCostLowAfter d₁ d₂ p₁ p₂ y k₁ β) K 0 1
    set cand := Finset.Icc ⌊Real.log ab.2 / Real.log p₂⌋₊ ⌈Real.log ab.1 / Real.log p₂⌉₊
    obtain ⟨mOpt, hmOpt_mem, hmOpt_min⟩ := (Nat.find_spec hK).2.2.2.2.2
    have hcand : cand.Nonempty := ⟨mOpt, hmOpt_mem⟩
    have hinf_le : cand.inf' hcand (fun m ↦ avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m) k₁ β) ≤
        avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ mOpt) k₁ β :=
      Finset.inf'_le _ hmOpt_mem
    have hle_inf : avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ mOpt) k₁ β ≤
        cand.inf' hcand (fun m ↦ avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m) k₁ β) :=
      Finset.le_inf' hcand _ fun m _ ↦ hmOpt_min m
    exact ⟨mOpt, le_antisymm hinf_le hle_inf, hmOpt_min⟩
  · exact False.elim (hcond ⟨hd₂, hd₁₂, hp₁₀, hp₁₂, hp₂_lt, hreg, hβ⟩)

/-- Attainment of `alg1InnerOptCost` at an explicit integer pair
$(k_{\mathrm{opt}}, m_{\mathrm{opt}})$ with $k_{\mathrm{opt}} \le \lfloor d_1 / d_2 \rfloor$. -/
theorem exists_mem_Iic_isMin_alg1InnerOptCost {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂)
    (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₂ : p₁ < p₂) (hp₂_lt : p₂ < 1)
    (hreg : d₁ * (1 - p₂) < d₂ * (1 - p₁))
    {β : ℝ} (hβ : β ≤ betaMax d₁ d₂ p₁ p₂) :
    ∃ kOpt ∈ Finset.Iic ⌊d₁ / d₂⌋₊, ∃ mOpt : ℕ,
      alg1InnerOptCost d₁ d₂ p₁ p₂ β = avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ mOpt) kOpt β ∧
      ∀ k₁ ∈ Finset.Iic ⌊d₁ / d₂⌋₊, ∀ m : ℕ,
        avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ mOpt) kOpt β ≤
          avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m) k₁ β := by
  classical
  let branch : ℕ → ℝ := fun k ↦
    let J := fun y ↦ avgCostLowAfter d₁ d₂ p₁ p₂ y k β
    if hcond : 0 < d₂ ∧ d₂ ≤ d₁ ∧ 0 ≤ p₁ ∧ p₁ < p₂ ∧ p₂ < 1 ∧
        d₁ * (1 - p₂) < d₂ * (1 - p₁) ∧ β ≤ betaMax d₁ d₂ p₁ p₂ then
      if avgCostLowAfterDerivNum d₁ d₂ p₁ p₂ 1 k β < 0 then
        J (p₂ ^ 0)
      else
        let hK := exists_goldenSectionIter_bracket_isMin_pow
          hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1 hcond.2.2.2.2.1
          hcond.2.2.2.2.2.1 hcond.2.2.2.2.2.2 k
        let K := Nat.find hK
        let ab := Optimization.goldenSectionIter J K 0 1
        let cand :=
          Finset.Icc ⌊Real.log ab.2 / Real.log p₂⌋₊ ⌈Real.log ab.1 / Real.log p₂⌉₊
        have hcand : cand.Nonempty := by
          obtain ⟨mOpt, hmOpt, -⟩ := (Nat.find_spec hK).2.2.2.2.2
          exact ⟨mOpt, hmOpt⟩
        cand.inf' hcand (fun m ↦ J (p₂ ^ m))
    else
      0
  have halg_def : alg1InnerOptCost d₁ d₂ p₁ p₂ β =
      (Finset.range (⌊d₁ / d₂⌋₊ + 1)).inf'
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ branch :=
    rfl
  have hne : (Finset.range (⌊d₁ / d₂⌋₊ + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨kOpt, hkOpt_mem, hkOpt_min⟩ := Finset.exists_min_image
    (Finset.range (⌊d₁ / d₂⌋₊ + 1)) branch hne
  have hkOpt_Iic : kOpt ∈ Finset.Iic ⌊d₁ / d₂⌋₊ := by
    rw [Finset.mem_Iic]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hkOpt_mem)
  obtain ⟨mOpt, hmOpt_eq, _⟩ :=
    exists_isMin_alg1InnerBranch hd₂ hd₁₂ hp₁₀ hp₁₂ hp₂_lt hreg hβ kOpt
  have hmOpt_eq' : branch kOpt = avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ mOpt) kOpt β :=
    hmOpt_eq
  have halg_eq : alg1InnerOptCost d₁ d₂ p₁ p₂ β =
      avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ mOpt) kOpt β := by
    rw [halg_def]
    have hle1 : (Finset.range (⌊d₁ / d₂⌋₊ + 1)).inf' hne branch ≤ branch kOpt :=
      Finset.inf'_le _ hkOpt_mem
    have hle2 : branch kOpt ≤ (Finset.range (⌊d₁ / d₂⌋₊ + 1)).inf' hne branch :=
      Finset.le_inf' hne _ hkOpt_min
    exact (le_antisymm hle1 hle2).trans hmOpt_eq'
  refine ⟨kOpt, hkOpt_Iic, mOpt, halg_eq, fun k₁ hk₁ m ↦ ?_⟩
  have hk₁_range : k₁ ∈ Finset.range (⌊d₁ / d₂⌋₊ + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Iic.mp hk₁))
  obtain ⟨m₁, hm₁_eq, hm₁_min⟩ :=
    exists_isMin_alg1InnerBranch hd₂ hd₁₂ hp₁₀ hp₁₂ hp₂_lt hreg hβ k₁
  have hm₁_eq' : branch k₁ = avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m₁) k₁ β := hm₁_eq
  calc avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ mOpt) kOpt β
      = branch kOpt := hmOpt_eq'.symm
    _ ≤ branch k₁ := hkOpt_min k₁ hk₁_range
    _ = avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m₁) k₁ β := hm₁_eq'
    _ ≤ avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m) k₁ β := hm₁_min m

/-- Equivalence between `alg1InnerOptCost` and the indexed infimum over
$k_1 \in \{0, \dots, \lfloor d_1 / d_2 \rfloor\}$ and $m \in \mathbb{N}$ for all
$\beta \le \beta_{\max}$. -/
theorem alg1InnerOptCost_eq_iInf {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂)
    (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₂ : p₁ < p₂) (hp₂_lt : p₂ < 1)
    (hreg : d₁ * (1 - p₂) < d₂ * (1 - p₁))
    {β : ℝ} (hβ : β ≤ betaMax d₁ d₂ p₁ p₂) :
    alg1InnerOptCost d₁ d₂ p₁ p₂ β =
      ⨅ (k₁ : Finset.Iic ⌊d₁ / d₂⌋₊) (m : ℕ),
        avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m) k₁ β := by
  let _ : Nonempty (Finset.Iic ⌊d₁ / d₂⌋₊) := ⟨⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩⟩
  obtain ⟨kOpt, hkOpt, mOpt, halg_eq, hmin⟩ :=
    exists_mem_Iic_isMin_alg1InnerOptCost hd₂ hd₁₂ hp₁₀ hp₁₂ hp₂_lt hreg hβ
  have hbdd_k : ∀ k₁ : ℕ, BddBelow (Set.range fun m : ℕ ↦
      avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m) k₁ β) := by
    intro k₁
    obtain ⟨m₁, _, hm₁⟩ :=
      exists_isMin_alg1InnerBranch hd₂ hd₁₂ hp₁₀ hp₁₂ hp₂_lt hreg hβ k₁
    exact ⟨avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m₁) k₁ β, Set.forall_mem_range.mpr hm₁⟩
  have hbdd_outer : BddBelow (Set.range fun k₁ : Finset.Iic ⌊d₁ / d₂⌋₊ ↦
      ⨅ m : ℕ, avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m) k₁ β) := by
    refine ⟨avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ mOpt) kOpt β,
      Set.forall_mem_range.mpr fun k₁ ↦ le_ciInf fun m ↦ hmin k₁ k₁.2 m⟩
  rw [halg_eq]
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun k₁ ↦ le_ciInf fun m ↦ hmin k₁ k₁.2 m
  · exact (ciInf_le hbdd_outer ⟨kOpt, hkOpt⟩).trans (ciInf_le (hbdd_k kOpt) mOpt)

/-- Equivalence between `alg1InnerOptCost` and the bounded infimum
`⨅ (k₁ ∈ Finset.Iic ⌊d₁ / d₂⌋₊) (m : ℕ), avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m) k₁ β` whenever the
optimal inner cost is nonpositive (in particular, at and above the optimal average age
$\bar{\Delta}^*$ where $p(\beta) \le 0$). -/
theorem alg1InnerOptCost_eq_biInf_of_nonpos {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂)
    (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₂ : p₁ < p₂) (hp₂_lt : p₂ < 1)
    (hreg : d₁ * (1 - p₂) < d₂ * (1 - p₁))
    {β : ℝ} (hβ : β ≤ betaMax d₁ d₂ p₁ p₂)
    (hnonpos : alg1InnerOptCost d₁ d₂ p₁ p₂ β ≤ 0) :
    alg1InnerOptCost d₁ d₂ p₁ p₂ β =
      ⨅ (k₁ ∈ Finset.Iic ⌊d₁ / d₂⌋₊) (m : ℕ),
        avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m) k₁ β := by
  obtain ⟨kOpt, hkOpt, mOpt, halg_eq, hmin⟩ :=
    exists_mem_Iic_isMin_alg1InnerOptCost hd₂ hd₁₂ hp₁₀ hp₁₂ hp₂_lt hreg hβ
  have hbdd_k : ∀ k₁ : ℕ, BddBelow (Set.range fun m : ℕ ↦
      avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m) k₁ β) := by
    intro k₁
    obtain ⟨m₁, _, hm₁⟩ :=
      exists_isMin_alg1InnerBranch hd₂ hd₁₂ hp₁₀ hp₁₂ hp₂_lt hreg hβ k₁
    exact ⟨avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m₁) k₁ β, Set.forall_mem_range.mpr hm₁⟩
  have hbdd_outer : BddBelow (Set.range fun k₁ : ℕ ↦
      ⨅ (_ : k₁ ∈ Finset.Iic ⌊d₁ / d₂⌋₊) (m : ℕ),
        avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m) k₁ β) := by
    refine ⟨alg1InnerOptCost d₁ d₂ p₁ p₂ β, Set.forall_mem_range.mpr fun k₁ ↦ ?_⟩
    by_cases hk₁ : k₁ ∈ Finset.Iic ⌊d₁ / d₂⌋₊
    · rw [ciInf_pos hk₁]
      exact le_ciInf fun m ↦ halg_eq ▸ hmin k₁ hk₁ m
    · rw [ciInf_neg hk₁, Real.sInf_empty]
      exact hnonpos
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun k₁ ↦ ?_
    by_cases hk₁ : k₁ ∈ Finset.Iic ⌊d₁ / d₂⌋₊
    · rw [ciInf_pos hk₁]
      exact le_ciInf fun m ↦ halg_eq ▸ hmin k₁ hk₁ m
    · rw [ciInf_neg hk₁, Real.sInf_empty]
      exact hnonpos
  · have hle1 := ciInf_le hbdd_outer kOpt
    rw [ciInf_pos hkOpt] at hle1
    rw [halg_eq]
    exact hle1.trans (ciInf_le (hbdd_k kOpt) mOpt)

end DiscreteMinimizationAndInnerSearch

end Papers.arxiv_2012_09351
