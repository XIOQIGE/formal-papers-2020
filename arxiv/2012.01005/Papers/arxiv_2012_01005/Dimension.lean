/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Rodríguez-Cuadrado, Jesús San
   Martín, "The Takagi Curve and the $\beta$-Cantor Function from Mechanical Laws",
   arXiv:2012.01005, https://arxiv.org/abs/2012.01005. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BetaCantor.Dimension
public import PaperLib.Analysis.SpecialFunctions.ExponentialTakagi.Dimension
public import Papers.arxiv_2012_01005.Model

import Mathlib.Analysis.SpecialFunctions.Log.Basic


/-!
# Fractal Dimensions of the Vertical Takagi Curve and Horizontal $\beta$-Cantor Set

This module formalizes Section 6 (`dimension.tex`, Eqs. (62)–(65)
[TeX `\label{eq:68}`–`\label{eq:70}`, unlabelled Eq. (65)]) of Rodríguez-Cuadrado and San Martín
(`arXiv:2012.01005v1`) and connects its analytic fractal dimension formulas to the genuine
Hausdorff and box-counting dimensions of the unit-interval exponential Takagi graph
`Real.expTakagiGraph (a / 16)` and the middle-$\beta$ Cantor set `Real.betaCantorSet (1 - a / 8)`:

- **Analytic fractal dimension formulas and duality**: `takagiAnalyticDim`,
  `betaCantorAnalyticDim`, `dyadicInverseAnalyticDim`, `horizontalAnalyticDim`, `trussBeta`,
  `takagiAnalyticDim_eq_two_add`, `horizontalAnalyticDim_eq_betaCantorAnalyticDim`,
  `takagi_add_inv_horizontalAnalyticDim_eq_two` ($D_\Psi(a) + 1 / D_C(a/16) = 2$ for every
  $a > 0$ with $a \ne 16$), and the truss-level identity `truss_analytic_dim_relation`.
- **Vertical Takagi graph box-counting dimension**: `boxDim_trussTakagiGraph_of_lt_eight`
  ($\underline{\dim}_{\mathrm{B}} = \overline{\dim}_{\mathrm{B}} = 1$ in the Lipschitz regime
  $1 < a < 8$), `boxDim_trussTakagiGraph_of_eight_le`
  ($\underline{\dim}_{\mathrm{B}} = \overline{\dim}_{\mathrm{B}} = D_\Psi(a)$ in the fractal regime
  $8 \le a < 16$), and `takagiAnalyticDim_eq_boxDim_iff`.
- **Horizontal $\beta$-Cantor set Hausdorff and box-counting dimensions**:
  `dim_trussBetaCantorSet`
  ($\dim_{\mathrm{H}}(\Omega_\beta) = \underline{\dim}_{\mathrm{B}}(\Omega_\beta) =
  \overline{\dim}_{\mathrm{B}}(\Omega_\beta) = D_C(a/16)$ for $1 < a < 8$, where
  $\beta = 1 - a/8 \in (0, 1)$), `betaCantorSet_zero` ($\Omega_0 = [0, 1]$ at $a = 8$), and
  `truss_cantor_dim_lt_one_and_gt_one`.
- **Joint geometric-analytic duality and benchmark evaluations**:
  `geometric_dim_duality_summary`, `truss_geometric_dim_duality`, and concrete evaluations on
  `benchmarkTruss P` ($a = 9$) and `subcriticalTruss P` ($a = 2$).

## Main declarations

- `takagiAnalyticDim`, `betaCantorAnalyticDim`, `dyadicInverseAnalyticDim`,
  `horizontalAnalyticDim`, `trussBeta`
- `takagiAnalyticDim_eq_two_add`, `horizontalAnalyticDim_eq_betaCantorAnalyticDim`,
  `takagi_add_inv_horizontalAnalyticDim_eq_two`, `truss_analytic_dim_relation`
- `boxDim_trussTakagiGraph_of_lt_eight`, `boxDim_trussTakagiGraph_of_eight_le`,
  `takagiAnalyticDim_eq_boxDim_iff`
- `dim_trussBetaCantorSet`, `betaCantorSet_zero`, `dim_betaCantorSet_zero`,
  `truss_cantor_dim_lt_one_and_gt_one`
- `geometric_dim_duality_summary`, `truss_geometric_dim_duality`,
  `benchmarkTruss_dimension_summary`, `subcriticalTruss`, `isPhysicalTruss_subcriticalTruss`,
  `subcriticalTruss_dimension_summary`

## Source correspondence

- `dimension.tex` (Section 6, Eqs. (62)–(65)
  [TeX `\label{eq:68}`–`\label{eq:70}`, unlabelled Eq. (65)]): analytic dimension formulas
  $D_\Psi$, $D_f$, $D_C$ and the duality relation $D_\Psi + 1 / D_C = 2$.
- `vertical.tex` (Eq. (29) [TeX `\label{eq:33}`]) and
  `horizontal.tex` (Eqs. (57a)–(58a), (60)–(61)
  [TeX `\label{eq:63a}`–`\label{eq:64a}`, `\label{eq:66}`–`\label{eq:67}`]): occurrence of
  $\Psi_{a/16}$ and $C_{a/16}$ across $1 < a < 16$ and the benchmark truss ($a = 9$).

## Formalization Notes

Section 6 of `arXiv:2012.01005v1` (`dimension.tex`, Eqs. (62)–(65)
[TeX `\label{eq:68}`–`\label{eq:70}`, unlabelled Eq. (65)]) states the analytic formulas
$D_\Psi(a) = \log(a/4)/\log 2$ and
$D_C(a/16) = -\log 2 / \log(a/16)$ together with $D_\Psi + 1/D_C = 2$ across the bending-moment
convergence range $1 < a < 16$. While the algebraic identity
$D_\Psi(a) + 1/D_C(a/16) = 2$ holds identically for every $a > 0$ with $a \ne 16$, the geometric
identifications of $D_\Psi(a)$ and $D_C(a/16)$ hold on complementary subintervals meeting only at
$a = 8$:

1. For $1 < a < 8$ ($0 < a/16 < 1/2$), $\Psi_{a/16}$ is globally Lipschitz, so its unit-interval
   graph has $\underline{\dim}_{\mathrm{B}}(\Gamma_{a/16}) =
   \overline{\dim}_{\mathrm{B}}(\Gamma_{a/16}) = 1$, whereas $D_\Psi(a) < 1$ (and $D_\Psi(a) < 0$
   for $1 < a < 4$, e.g. $D_\Psi(2) = -1$). The equality
   $\dim_{\mathrm{B}}(\Gamma_{a/16}) = D_\Psi(a)$ holds in the fractal regime $8 \le a < 16$.
2. Conversely, $t = a/16 = (1 - \beta)/2$ corresponds to $\beta = 1 - a/8$, which lies in
   $(0, 1)$ (so $\Omega_\beta$ is a middle-$\beta$ Cantor set with
   $\dim_{\mathrm{H}}(\Omega_\beta) = \dim_{\mathrm{B}}(\Omega_\beta) = D_C(a/16) \in (0, 1)$)
   only for $1 < a < 8$. For $8 < a < 16$ (including the paper's benchmark truss $a = 9$),
   $\beta = 1 - a/8 < 0$ and $D_C(a/16) > 1$, exceeding the ambient dimension $1$ of $\mathbb{R}$.
3. At $a = 8$ ($\beta = 0$, $r = t = 1/2$), $\Omega_0 = [0, 1]$, both geometric dimensions equal
   $1$, and $D_\Psi(8) + 1/D_C(1/2) = 1 + 1/1 = 2$.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace Papers.arxiv_2012_01005

/-! ### Section 1: Analytic Fractal Dimension Formulas and Algebraic Duality -/

section AnalyticFormulas

/-- Analytic fractal dimension formula $D_\Psi(a) = \frac{\log(a / 4)}{\log 2}$ for the
vertical-displacement exponential Takagi curve $\Psi_{a/16}$. -/
noncomputable def takagiAnalyticDim (a : ℝ) : ℝ := Real.log (a / 4) / Real.log 2

/-- Definitional unfolding of `takagiAnalyticDim`. -/
theorem takagiAnalyticDim_def (a : ℝ) :
    takagiAnalyticDim a = Real.log (a / 4) / Real.log 2 := rfl

/-- Analytic fractal dimension formula
$D_f(\beta) = \frac{-\log 2}{\log((1 - \beta) / 2)}$ for the middle-$\beta$ Cantor set
and staircase. -/
noncomputable def betaCantorAnalyticDim (β : ℝ) : ℝ :=
  -Real.log 2 / Real.log ((1 - β) / 2)

/-- Definitional unfolding of `betaCantorAnalyticDim`. -/
theorem betaCantorAnalyticDim_def (β : ℝ) :
    betaCantorAnalyticDim β = -Real.log 2 / Real.log ((1 - β) / 2) := rfl

/-- Analytic fractal dimension formula $D_C(t) = \frac{-\log 2}{\log t}$ for the dyadic
power series $C_t$ (inverse $\beta$-Cantor staircase with $t = (1 - \beta) / 2$). -/
noncomputable def dyadicInverseAnalyticDim (t : ℝ) : ℝ := -Real.log 2 / Real.log t

/-- Definitional unfolding of `dyadicInverseAnalyticDim`. -/
theorem dyadicInverseAnalyticDim_def (t : ℝ) :
    dyadicInverseAnalyticDim t = -Real.log 2 / Real.log t := rfl

/-- Analytic fractal dimension formula $D_C(a / 16) = \frac{-\log 2}{\log(a / 16)}$ for
the horizontal-displacement dyadic series $C_{a/16}$. -/
noncomputable def horizontalAnalyticDim (a : ℝ) : ℝ := -Real.log 2 / Real.log (a / 16)

/-- Definitional unfolding of `horizontalAnalyticDim`. -/
theorem horizontalAnalyticDim_def (a : ℝ) :
    horizontalAnalyticDim a = -Real.log 2 / Real.log (a / 16) := rfl

/-- Identification of `horizontalAnalyticDim a` with `dyadicInverseAnalyticDim (a / 16)`. -/
theorem horizontalAnalyticDim_eq_dyadicInverseAnalyticDim (a : ℝ) :
    horizontalAnalyticDim a = dyadicInverseAnalyticDim (a / 16) := rfl

/-- Effective $\beta$-Cantor parameter $\beta(a) = 1 - a / 8$ corresponding to
$t = a / 16 = (1 - \beta) / 2$. -/
noncomputable def trussBeta (a : ℝ) : ℝ := 1 - a / 8

/-- Definitional unfolding of `trussBeta`. -/
theorem trussBeta_def (a : ℝ) : trussBeta a = 1 - a / 8 := rfl

/-- Equivalence of $D_\Psi(a) = \frac{\log(a / 4)}{\log 2}$ with the exponential Takagi
box-counting dimension formula $2 + \frac{\log(a / 16)}{\log 2}$ for every $a > 0$. -/
theorem takagiAnalyticDim_eq_two_add {a : ℝ} (ha : 0 < a) :
    takagiAnalyticDim a = 2 + Real.log (a / 16) / Real.log 2 := by
  rw [takagiAnalyticDim_def]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hdiv : a / 4 = (2 : ℝ) ^ 2 * (a / 16) := by ring
  rw [hdiv, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  field_simp [hlog2]

/-- Identification of $D_C(a / 16)$ with $D_f(\beta)$ for $\beta = 1 - a / 8$ across all
$a \in \mathbb{R}$. -/
theorem horizontalAnalyticDim_eq_betaCantorAnalyticDim (a : ℝ) :
    horizontalAnalyticDim a = betaCantorAnalyticDim (1 - a / 8) := by
  rw [horizontalAnalyticDim_def, betaCantorAnalyticDim_def]
  have harg : (1 - (1 - a / 8)) / 2 = a / 16 := by ring
  rw [harg]

private lemma betaCantorAnalyticDim_eq_log_div {β : ℝ} (hβ : β < 1) :
    betaCantorAnalyticDim β = Real.log 2 / Real.log (2 / (1 - β)) := by
  rw [betaCantorAnalyticDim_def]
  have hsub : 0 < 1 - β := sub_pos.mpr hβ
  have hinv : (1 - β) / 2 = (2 / (1 - β))⁻¹ := by field_simp [hsub.ne']
  rw [hinv, Real.log_inv, div_neg, neg_div, neg_neg]

/-- Exact analytic duality relation $D_\Psi(a) + \frac{1}{D_C(a / 16)} = 2$ for every
$a > 0$ with $a \ne 16$. -/
theorem takagi_add_inv_horizontalAnalyticDim_eq_two {a : ℝ} (ha : 0 < a) (ha16 : a ≠ 16) :
    takagiAnalyticDim a + 1 / horizontalAnalyticDim a = 2 := by
  rw [takagiAnalyticDim_eq_two_add ha, horizontalAnalyticDim_def]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have ha16_ne : a / 16 ≠ 1 := fun h ↦ ha16 (by linarith)
  have hloga : Real.log (a / 16) ≠ 0 := by
    rcases lt_or_gt_of_ne ha16_ne with hlt | hgt
    · exact (Real.log_neg (by positivity) hlt).ne
    · exact (Real.log_pos hgt).ne'
  field_simp [hlog2, hloga]
  ring

/-- Truss-level analytic fractal dimension relation
$D_\Psi(a) + \frac{1}{D_C(a / 16)} = 2$ for any physical binary tree truss with
$a = T.\mathrm{inertiaRatio} \ne 16$. -/
theorem truss_analytic_dim_relation (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    (hT16 : T.inertiaRatio ≠ 16) :
    takagiAnalyticDim T.inertiaRatio + 1 / horizontalAnalyticDim T.inertiaRatio = 2 :=
  takagi_add_inv_horizontalAnalyticDim_eq_two (IsPhysicalTruss.inertiaRatio_pos T) hT16

end AnalyticFormulas

/-! ### Section 2: Geometric Box-Counting Dimension of the Vertical Takagi Graph -/

section TakagiGeometricDimension

/-- For $0 < a < 8$, the analytic formula $D_\Psi(a)$ is strictly less than $1$. -/
theorem takagiAnalyticDim_lt_one {a : ℝ} (ha0 : 0 < a) (ha8 : a < 8) :
    takagiAnalyticDim a < 1 := by
  rw [takagiAnalyticDim_def, div_lt_one (Real.log_pos one_lt_two)]
  exact Real.log_lt_log (by positivity) (by linarith)

/-- For $0 < a < 4$, the analytic formula $D_\Psi(a)$ is strictly negative. -/
theorem takagiAnalyticDim_lt_zero {a : ℝ} (ha0 : 0 < a) (ha4 : a < 4) :
    takagiAnalyticDim a < 0 := by
  rw [takagiAnalyticDim_def]
  exact div_neg_of_neg_of_pos (Real.log_neg (by positivity) (by linarith))
    (Real.log_pos one_lt_two)

/-- At $a = 8$, the analytic formula $D_\Psi(8)$ equals $1$. -/
theorem takagiAnalyticDim_eight : takagiAnalyticDim 8 = 1 := by
  rw [takagiAnalyticDim_def, show (8 : ℝ) / 4 = 2 by norm_num,
    div_self (Real.log_pos one_lt_two).ne']

/-- For $8 < a < 16$, the analytic formula $D_\Psi(a)$ lies strictly in $(1, 2)$. -/
theorem takagiAnalyticDim_mem_Ioo_of_eight_lt {a : ℝ} (ha8 : 8 < a) (ha16 : a < 16) :
    1 < takagiAnalyticDim a ∧ takagiAnalyticDim a < 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [takagiAnalyticDim_def, one_lt_div hlog2, div_lt_iff₀ hlog2]
  refine ⟨Real.log_lt_log two_pos (by linarith), ?_⟩
  have h4 : Real.log (a / 4) < Real.log ((2 : ℝ) ^ 2) :=
    Real.log_lt_log (by positivity) (by linarith)
  rw [Real.log_pow] at h4
  push_cast at h4
  linarith

/-- In the Lipschitz regime $1 < a < 8$ ($0 < a / 16 < 1 / 2$), both the lower and upper
box-counting dimensions of the unit-interval Takagi graph `Real.expTakagiGraph (a / 16)`
equal $1$. -/
theorem boxDim_trussTakagiGraph_of_lt_eight (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    (hT8 : T.inertiaRatio < 8) :
    Metric.lowerBoxDim (Real.expTakagiGraph (T.inertiaRatio / 16)) = 1 ∧
      Metric.upperBoxDim (Real.expTakagiGraph (T.inertiaRatio / 16)) = 1 := by
  have hr0 : 0 ≤ T.inertiaRatio / 16 :=
    div_nonneg (IsPhysicalTruss.inertiaRatio_pos T).le (by norm_num)
  have hr12 : T.inertiaRatio / 16 < 1 / 2 := by linarith
  exact ⟨Real.lowerBoxDim_expTakagiGraph_of_lt_half hr0 hr12,
    Real.upperBoxDim_expTakagiGraph_of_lt_half hr0 hr12⟩

/-- In the critical and fractal regime $8 \le a < 16$ ($1 / 2 \le a / 16 < 1$), both the lower
and upper box-counting dimensions of `Real.expTakagiGraph (a / 16)` coincide with
`ENNReal.ofReal (takagiAnalyticDim a)`. -/
theorem boxDim_trussTakagiGraph_of_eight_le (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    (hT8 : 8 ≤ T.inertiaRatio) (hT16 : T.inertiaRatio < 16) :
    Metric.lowerBoxDim (Real.expTakagiGraph (T.inertiaRatio / 16)) =
        ENNReal.ofReal (takagiAnalyticDim T.inertiaRatio) ∧
      Metric.upperBoxDim (Real.expTakagiGraph (T.inertiaRatio / 16)) =
        ENNReal.ofReal (takagiAnalyticDim T.inertiaRatio) := by
  have hr12 : 1 / 2 ≤ T.inertiaRatio / 16 := by linarith
  have hr1 : T.inertiaRatio / 16 < 1 := by linarith
  rw [takagiAnalyticDim_eq_two_add (IsPhysicalTruss.inertiaRatio_pos T)]
  exact ⟨Real.lowerBoxDim_expTakagiGraph_of_half_le hr12 hr1,
    Real.upperBoxDim_expTakagiGraph_of_half_le hr12 hr1⟩

/-- Exact characterization of when the analytic formula `takagiAnalyticDim a` matches the
upper box-counting dimension of `Real.expTakagiGraph (a / 16)` across $1 < a < 16$:
equality holds if and only if $8 \le a$. -/
theorem takagiAnalyticDim_eq_boxDim_iff {a : ℝ} (ha1 : 1 < a) (ha16 : a < 16) :
    ENNReal.ofReal (takagiAnalyticDim a) = Metric.upperBoxDim (Real.expTakagiGraph (a / 16)) ↔
      8 ≤ a := by
  have ha0 : 0 < a := zero_lt_one.trans ha1
  constructor
  · intro heq
    by_contra hlt
    have ha8 : a < 8 := not_le.mp hlt
    have hbox : Metric.upperBoxDim (Real.expTakagiGraph (a / 16)) = 1 :=
      Real.upperBoxDim_expTakagiGraph_of_lt_half (by positivity) (by linarith)
    rw [hbox, ← ENNReal.ofReal_one] at heq
    have hlt_enn : ENNReal.ofReal (takagiAnalyticDim a) < ENNReal.ofReal 1 :=
      (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (takagiAnalyticDim_lt_one ha0 ha8)
    exact hlt_enn.ne heq
  · intro ha8
    rw [takagiAnalyticDim_eq_two_add ha0,
      Real.upperBoxDim_expTakagiGraph_of_half_le (by linarith) (by linarith)]

end TakagiGeometricDimension

/-! ### Section 3: Geometric Dimensions of the Horizontal $\beta$-Cantor Set -/

section BetaCantorGeometricDimension

private lemma preBetaCantorSet_zero_eq (n : ℕ) :
    Real.preBetaCantorSet 0 n = Set.Icc (0 : ℝ) 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Real.preBetaCantorSet_succ, ih]
    ext y
    simp only [mem_union, mem_image, mem_Icc, sub_zero, add_zero]
    constructor
    · rintro (⟨x, ⟨hx0, hx1⟩, rfl⟩ | ⟨x, ⟨hx0, hx1⟩, rfl⟩) <;>
        constructor <;> linarith
    · rintro ⟨hy0, hy1⟩
      rcases le_or_gt y (1 / 2) with hy_le | hy_gt
      · exact Or.inl ⟨2 * y, ⟨by linarith, by linarith⟩, by ring⟩
      · exact Or.inr ⟨2 * y - 1, ⟨by linarith, by linarith⟩, by ring⟩

/-- At the critical parameter $\beta = 0$ ($a = 8$), the middle-$\beta$ Cantor set
`Real.betaCantorSet 0` coincides with the full unit interval $[0, 1]$. -/
theorem betaCantorSet_zero : Real.betaCantorSet 0 = Set.Icc (0 : ℝ) 1 := by
  rw [Real.betaCantorSet_def]
  simp_rw [preBetaCantorSet_zero_eq]
  exact Set.iInter_const (Set.Icc (0 : ℝ) 1)

/-- At $\beta = 0$ ($a = 8$), the Hausdorff, lower box-counting, and upper box-counting
dimensions of `Real.betaCantorSet 0` all equal $1$. -/
theorem dim_betaCantorSet_zero :
    dimH (Real.betaCantorSet 0) = 1 ∧
      Metric.lowerBoxDim (Real.betaCantorSet 0) = 1 ∧
      Metric.upperBoxDim (Real.betaCantorSet 0) = 1 := by
  rw [betaCantorSet_zero]
  refine ⟨?_, Metric.lowerBoxDim_Icc_zero_one, Metric.upperBoxDim_Icc_zero_one⟩
  rw [← segment_eq_Icc zero_le_one]
  exact Real.dimH_segment zero_ne_one

/-- For $1 < a < 8$ (so $\beta = 1 - a / 8 \in (0, 1)$), the Hausdorff, lower box-counting, and
upper box-counting dimensions of `Real.betaCantorSet (trussBeta a)` all coincide with
`ENNReal.ofReal (horizontalAnalyticDim a)`. -/
theorem dim_trussBetaCantorSet {a : ℝ} (ha1 : 1 < a) (ha8 : a < 8) :
    dimH (Real.betaCantorSet (trussBeta a)) = ENNReal.ofReal (horizontalAnalyticDim a) ∧
      Metric.lowerBoxDim (Real.betaCantorSet (trussBeta a)) =
        ENNReal.ofReal (horizontalAnalyticDim a) ∧
      Metric.upperBoxDim (Real.betaCantorSet (trussBeta a)) =
        ENNReal.ofReal (horizontalAnalyticDim a) := by
  have hβ : trussBeta a ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [trussBeta]; linarith, by dsimp [trussBeta]; linarith⟩
  have hdim_eq : Real.log 2 / Real.log (2 / (1 - trussBeta a)) = horizontalAnalyticDim a := by
    rw [horizontalAnalyticDim_eq_betaCantorAnalyticDim, ← trussBeta_def,
      betaCantorAnalyticDim_eq_log_div hβ.2]
  rw [← hdim_eq]
  exact ⟨Real.dimH_betaCantorSet hβ, Real.lowerBoxDim_betaCantorSet hβ,
    Real.upperBoxDim_betaCantorSet hβ⟩

/-- For $0 < a < 8$, `horizontalAnalyticDim a` lies strictly in $(0, 1)$. -/
theorem horizontalAnalyticDim_mem_Ioo_of_lt_eight {a : ℝ} (ha0 : 0 < a) (ha8 : a < 8) :
    0 < horizontalAnalyticDim a ∧ horizontalAnalyticDim a < 1 := by
  have hdiv : -Real.log 2 / Real.log (a / 16) = Real.log 2 / -Real.log (a / 16) := by ring
  rw [horizontalAnalyticDim_def, hdiv]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_neg : Real.log (a / 16) < 0 := Real.log_neg (by positivity) (by linarith)
  have hden_pos : 0 < -Real.log (a / 16) := neg_pos.mpr hlog_neg
  refine ⟨div_pos hlog2 hden_pos, (div_lt_one hden_pos).mpr ?_⟩
  have hlog_half : Real.log (a / 16) < Real.log (1 / 2 : ℝ) :=
    Real.log_lt_log (by positivity) (by linarith)
  rw [one_div, Real.log_inv] at hlog_half
  linarith

/-- At $a = 8$, `horizontalAnalyticDim 8` equals $1$. -/
theorem horizontalAnalyticDim_eight : horizontalAnalyticDim 8 = 1 := by
  rw [horizontalAnalyticDim_def, show (8 : ℝ) / 16 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  exact div_self (neg_ne_zero.mpr (Real.log_pos one_lt_two).ne')

/-- For $8 < a < 16$, `horizontalAnalyticDim a > 1` (exceeding the ambient dimension $1$ of
$\mathbb{R}$) while `trussBeta a < 0$. -/
theorem one_lt_horizontalAnalyticDim_of_eight_lt {a : ℝ} (ha8 : 8 < a) (ha16 : a < 16) :
    1 < horizontalAnalyticDim a ∧ trussBeta a < 0 := by
  refine ⟨?_, by dsimp [trussBeta]; linarith⟩
  have hdiv : -Real.log 2 / Real.log (a / 16) = Real.log 2 / -Real.log (a / 16) := by ring
  rw [horizontalAnalyticDim_def, hdiv]
  have hlog_neg : Real.log (a / 16) < 0 := Real.log_neg (by linarith) (by linarith)
  have hden_pos : 0 < -Real.log (a / 16) := neg_pos.mpr hlog_neg
  rw [one_lt_div hden_pos]
  have hlog_half : Real.log (1 / 2 : ℝ) < Real.log (a / 16) :=
    Real.log_lt_log (by norm_num) (by linarith)
  rw [one_div, Real.log_inv] at hlog_half
  linarith

/-- Regime trichotomy for `horizontalAnalyticDim a`: strictly in $(0, 1)$ for $1 < a < 8$,
equal to $1$ at $a = 8$, and strictly greater than $1$ (with $\beta(a) < 0$) for $8 < a < 16$. -/
theorem truss_cantor_dim_lt_one_and_gt_one :
    (∀ a : ℝ, 1 < a → a < 8 →
      0 < horizontalAnalyticDim a ∧ horizontalAnalyticDim a < 1) ∧
    horizontalAnalyticDim 8 = 1 ∧
    (∀ a : ℝ, 8 < a → a < 16 →
      1 < horizontalAnalyticDim a ∧ trussBeta a < 0) :=
  ⟨fun _ ha1 ha8 ↦ horizontalAnalyticDim_mem_Ioo_of_lt_eight (zero_lt_one.trans ha1) ha8,
   horizontalAnalyticDim_eight,
   fun _ ha8 ha16 ↦ one_lt_horizontalAnalyticDim_of_eight_lt ha8 ha16⟩

end BetaCantorGeometricDimension

/-! ### Section 4: Joint Geometric-Analytic Duality and Benchmark Truss Evaluations -/

section GeometricDuality

/-- Joint geometric-analytic duality theorem across $a \in (1, 16)$:
1. For $a \in (1, 8)$, $\dim_{\mathrm{H}}(\Omega_{1-a/8}) = \dim_{\mathrm{B}}(\Omega_{1-a/8}) =
   D_C(a/16) \in (0, 1)$, while $\dim_{\mathrm{B}}(\mathrm{graph}_{[0,1]}(\Psi_{a/16})) = 1 >
   D_\Psi(a)$.
2. At $a = 8$, both geometric dimensions equal $1$ and coincide with $D_\Psi(8) = 1$ and
   $D_C(1/2) = 1$, satisfying $1 + 1 / 1 = 2$.
3. For $a \in (8, 16)$, $\dim_{\mathrm{B}}(\mathrm{graph}_{[0,1]}(\Psi_{a/16})) =
   D_\Psi(a) \in (1, 2)$, while $D_C(a/16) > 1$ and $\beta = 1 - a/8 < 0$. -/
theorem geometric_dim_duality_summary {a : ℝ} (ha1 : 1 < a) (ha16 : a < 16) :
    (a < 8 →
      dimH (Real.betaCantorSet (trussBeta a)) = ENNReal.ofReal (horizontalAnalyticDim a) ∧
      Metric.lowerBoxDim (Real.betaCantorSet (trussBeta a)) =
        ENNReal.ofReal (horizontalAnalyticDim a) ∧
      Metric.upperBoxDim (Real.betaCantorSet (trussBeta a)) =
        ENNReal.ofReal (horizontalAnalyticDim a) ∧
      0 < horizontalAnalyticDim a ∧ horizontalAnalyticDim a < 1 ∧
      Metric.lowerBoxDim (Real.expTakagiGraph (a / 16)) = 1 ∧
      Metric.upperBoxDim (Real.expTakagiGraph (a / 16)) = 1 ∧
      takagiAnalyticDim a < 1) ∧
    (a = 8 →
      Metric.lowerBoxDim (Real.expTakagiGraph (1 / 2)) = 1 ∧
      Metric.upperBoxDim (Real.expTakagiGraph (1 / 2)) = 1 ∧
      takagiAnalyticDim 8 = 1 ∧
      dimH (Real.betaCantorSet 0) = 1 ∧
      Metric.lowerBoxDim (Real.betaCantorSet 0) = 1 ∧
      Metric.upperBoxDim (Real.betaCantorSet 0) = 1 ∧
      horizontalAnalyticDim 8 = 1 ∧
      takagiAnalyticDim 8 + 1 / horizontalAnalyticDim 8 = 2) ∧
    (8 < a →
      Metric.lowerBoxDim (Real.expTakagiGraph (a / 16)) =
        ENNReal.ofReal (takagiAnalyticDim a) ∧
      Metric.upperBoxDim (Real.expTakagiGraph (a / 16)) =
        ENNReal.ofReal (takagiAnalyticDim a) ∧
      1 < takagiAnalyticDim a ∧ takagiAnalyticDim a < 2 ∧
      1 < horizontalAnalyticDim a ∧
      trussBeta a < 0 ∧
      takagiAnalyticDim a + 1 / horizontalAnalyticDim a = 2) := by
  have ha0 : 0 < a := zero_lt_one.trans ha1
  refine ⟨fun ha8 ↦ ?_, fun _ ↦ ?_, fun ha8 ↦ ?_⟩
  · obtain ⟨hH, hL, hU⟩ := dim_trussBetaCantorSet ha1 ha8
    obtain ⟨hC0, hC1⟩ := horizontalAnalyticDim_mem_Ioo_of_lt_eight ha0 ha8
    exact ⟨hH, hL, hU, hC0, hC1,
      Real.lowerBoxDim_expTakagiGraph_of_lt_half (by positivity) (by linarith),
      Real.upperBoxDim_expTakagiGraph_of_lt_half (by positivity) (by linarith),
      takagiAnalyticDim_lt_one ha0 ha8⟩
  · obtain ⟨hH0, hL0, hU0⟩ := dim_betaCantorSet_zero
    exact ⟨Real.lowerBoxDim_expTakagiGraph_half, Real.upperBoxDim_expTakagiGraph_half,
      takagiAnalyticDim_eight, hH0, hL0, hU0, horizontalAnalyticDim_eight,
      takagi_add_inv_horizontalAnalyticDim_eq_two (by norm_num) (by norm_num)⟩
  · have hr12 : 1 / 2 ≤ a / 16 := by linarith
    have hr1 : a / 16 < 1 := by linarith
    obtain ⟨hT1, hT2⟩ := takagiAnalyticDim_mem_Ioo_of_eight_lt ha8 ha16
    obtain ⟨hC1, hbeta⟩ := one_lt_horizontalAnalyticDim_of_eight_lt ha8 ha16
    refine ⟨?_, ?_, hT1, hT2, hC1, hbeta,
      takagi_add_inv_horizontalAnalyticDim_eq_two ha0 ha16.ne⟩
    · rw [takagiAnalyticDim_eq_two_add ha0]
      exact Real.lowerBoxDim_expTakagiGraph_of_half_le hr12 hr1
    · rw [takagiAnalyticDim_eq_two_add ha0]
      exact Real.upperBoxDim_expTakagiGraph_of_half_le hr12 hr1

/-- Truss-level geometric-analytic duality theorem for any physical truss `T` with
`T.inertiaRatio < 16`. -/
theorem truss_geometric_dim_duality (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    (hT16 : T.inertiaRatio < 16) :
    (T.inertiaRatio < 8 →
      dimH (Real.betaCantorSet (trussBeta T.inertiaRatio)) =
        ENNReal.ofReal (horizontalAnalyticDim T.inertiaRatio) ∧
      Metric.lowerBoxDim (Real.betaCantorSet (trussBeta T.inertiaRatio)) =
        ENNReal.ofReal (horizontalAnalyticDim T.inertiaRatio) ∧
      Metric.upperBoxDim (Real.betaCantorSet (trussBeta T.inertiaRatio)) =
        ENNReal.ofReal (horizontalAnalyticDim T.inertiaRatio) ∧
      0 < horizontalAnalyticDim T.inertiaRatio ∧ horizontalAnalyticDim T.inertiaRatio < 1 ∧
      Metric.lowerBoxDim (Real.expTakagiGraph (T.inertiaRatio / 16)) = 1 ∧
      Metric.upperBoxDim (Real.expTakagiGraph (T.inertiaRatio / 16)) = 1 ∧
      takagiAnalyticDim T.inertiaRatio < 1) ∧
    (T.inertiaRatio = 8 →
      Metric.lowerBoxDim (Real.expTakagiGraph (1 / 2)) = 1 ∧
      Metric.upperBoxDim (Real.expTakagiGraph (1 / 2)) = 1 ∧
      takagiAnalyticDim 8 = 1 ∧
      dimH (Real.betaCantorSet 0) = 1 ∧
      Metric.lowerBoxDim (Real.betaCantorSet 0) = 1 ∧
      Metric.upperBoxDim (Real.betaCantorSet 0) = 1 ∧
      horizontalAnalyticDim 8 = 1 ∧
      takagiAnalyticDim 8 + 1 / horizontalAnalyticDim 8 = 2) ∧
    (8 < T.inertiaRatio →
      Metric.lowerBoxDim (Real.expTakagiGraph (T.inertiaRatio / 16)) =
        ENNReal.ofReal (takagiAnalyticDim T.inertiaRatio) ∧
      Metric.upperBoxDim (Real.expTakagiGraph (T.inertiaRatio / 16)) =
        ENNReal.ofReal (takagiAnalyticDim T.inertiaRatio) ∧
      1 < takagiAnalyticDim T.inertiaRatio ∧ takagiAnalyticDim T.inertiaRatio < 2 ∧
      1 < horizontalAnalyticDim T.inertiaRatio ∧
      trussBeta T.inertiaRatio < 0 ∧
      takagiAnalyticDim T.inertiaRatio + 1 / horizontalAnalyticDim T.inertiaRatio = 2) :=
  geometric_dim_duality_summary hT.one_lt_inertiaRatio hT16

/-- Concrete evaluation on the benchmark truss `benchmarkTruss P` ($a = 9$): the Takagi graph
box-counting dimension equals $D_\Psi(9) = \log(9/4)/\log 2 \in (1, 2)$ and
$D_\Psi(9) + 1/D_C(9/16) = 2$, while $\beta(9) = -1/8 < 0$ and $D_C(9/16) > 1$. -/
theorem benchmarkTruss_dimension_summary {P : ℕ} (hP : 0 < P) :
    Metric.lowerBoxDim (Real.expTakagiGraph ((benchmarkTruss P).inertiaRatio / 16)) =
        ENNReal.ofReal (Real.log (9 / 4) / Real.log 2) ∧
      Metric.upperBoxDim (Real.expTakagiGraph ((benchmarkTruss P).inertiaRatio / 16)) =
        ENNReal.ofReal (Real.log (9 / 4) / Real.log 2) ∧
      1 < horizontalAnalyticDim (benchmarkTruss P).inertiaRatio ∧
      trussBeta (benchmarkTruss P).inertiaRatio = -1 / 8 ∧
      takagiAnalyticDim (benchmarkTruss P).inertiaRatio +
        1 / horizontalAnalyticDim (benchmarkTruss P).inertiaRatio = 2 := by
  have : IsPhysicalTruss (benchmarkTruss P) := isPhysicalTruss_benchmarkTruss hP
  have ha_eq : (benchmarkTruss P).inertiaRatio = 9 := rfl
  obtain ⟨hL, hU⟩ := boxDim_trussTakagiGraph_of_eight_le (benchmarkTruss P)
    (by norm_num [ha_eq]) (by norm_num [ha_eq])
  obtain ⟨hC, _⟩ := one_lt_horizontalAnalyticDim_of_eight_lt
    (by norm_num [ha_eq] : (8 : ℝ) < (benchmarkTruss P).inertiaRatio)
    (by norm_num [ha_eq] : (benchmarkTruss P).inertiaRatio < 16)
  have hrel := truss_analytic_dim_relation (benchmarkTruss P) (by norm_num [ha_eq])
  have htak :
      takagiAnalyticDim (benchmarkTruss P).inertiaRatio = Real.log (9 / 4) / Real.log 2 := by
    rw [takagiAnalyticDim_def, ha_eq]
  rw [htak] at hL hU
  refine ⟨hL, hU, hC, ?_, hrel⟩
  rw [trussBeta_def, ha_eq]
  norm_num

/-- Subcritical physical truss with $a = 2$ ($\beta = 3/4 \in (0, 1)$), witnessing that for
$1 < a < 4$ the $\beta$-Cantor set has exact dimension $D_C(2/16) = 1/3$ while the Takagi
graph has box-counting dimension $1 \ne D_\Psi(2) = -1$. -/
noncomputable def subcriticalTruss (P : ℕ) : BinaryTreeTruss :=
  { benchmarkTruss P with inertiaRatio := 2 }

/-- Definitional unfolding of `subcriticalTruss`. -/
theorem subcriticalTruss_def (P : ℕ) :
    subcriticalTruss P = { benchmarkTruss P with inertiaRatio := 2 } := rfl

/-- For every `P > 0`, `subcriticalTruss P` satisfies all physical truss assumptions. -/
theorem isPhysicalTruss_subcriticalTruss {P : ℕ} (hP : 0 < P) :
    IsPhysicalTruss (subcriticalTruss P) := by
  have hB := isPhysicalTruss_benchmarkTruss hP
  exact ⟨hB.levels_pos, hB.barLength_pos, hB.angle_pos, hB.angle_lt_half_pi,
    hB.youngModulus_pos, hB.shearModulus_pos, hB.inertia_pos, by norm_num [subcriticalTruss],
    hB.area_pos, hB.one_lt_areaRatio, hB.shearArea_pos, hB.one_lt_shearAreaRatio⟩

/-- Exact geometric-analytic evaluation on `subcriticalTruss P` ($a = 2$):
$\dim_{\mathrm{H}}(\Omega_{3/4}) = \dim_{\mathrm{B}}(\Omega_{3/4}) = D_C(1/8) = 1/3$ and
$\dim_{\mathrm{B}}(\Gamma_{1/8}) = 1$, whereas $D_\Psi(2) = -1 < 0$ and $-1 + 1/(1/3) = 2$. -/
theorem subcriticalTruss_dimension_summary {P : ℕ} (hP : 0 < P) :
    dimH (Real.betaCantorSet (trussBeta (subcriticalTruss P).inertiaRatio)) = 1 / 3 ∧
      Metric.lowerBoxDim (Real.betaCantorSet (trussBeta (subcriticalTruss P).inertiaRatio)) =
        1 / 3 ∧
      Metric.upperBoxDim (Real.betaCantorSet (trussBeta (subcriticalTruss P).inertiaRatio)) =
        1 / 3 ∧
      Metric.lowerBoxDim (Real.expTakagiGraph ((subcriticalTruss P).inertiaRatio / 16)) = 1 ∧
      Metric.upperBoxDim (Real.expTakagiGraph ((subcriticalTruss P).inertiaRatio / 16)) = 1 ∧
      takagiAnalyticDim (subcriticalTruss P).inertiaRatio = -1 ∧
      horizontalAnalyticDim (subcriticalTruss P).inertiaRatio = 1 / 3 := by
  have : IsPhysicalTruss (subcriticalTruss P) := isPhysicalTruss_subcriticalTruss hP
  have ha_eq : (subcriticalTruss P).inertiaRatio = 2 := rfl
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have htak : takagiAnalyticDim (subcriticalTruss P).inertiaRatio = -1 := by
    rw [takagiAnalyticDim_def, ha_eq, show (2 : ℝ) / 4 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv,
      neg_div, div_self hlog2]
  have hhor : horizontalAnalyticDim (subcriticalTruss P).inertiaRatio = 1 / 3 := by
    rw [horizontalAnalyticDim_def, ha_eq, show (2 : ℝ) / 16 = ((2 : ℝ) ^ 3)⁻¹ by norm_num,
      Real.log_inv, Real.log_pow]
    push_cast
    field_simp [hlog2]
  obtain ⟨hH, hL, hU⟩ := dim_trussBetaCantorSet
    (by norm_num [ha_eq] : (1 : ℝ) < (subcriticalTruss P).inertiaRatio)
    (by norm_num [ha_eq] : (subcriticalTruss P).inertiaRatio < 8)
  obtain ⟨hTL, hTU⟩ := boxDim_trussTakagiGraph_of_lt_eight (subcriticalTruss P)
    (by norm_num [ha_eq])
  have hthird : ENNReal.ofReal (1 / 3 : ℝ) = (1 / 3 : ℝ≥0∞) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, one_div]
  rw [hhor, hthird] at hH hL hU
  exact ⟨hH, hL, hU, hTL, hTU, htak, hhor⟩

end GeometricDuality

end Papers.arxiv_2012_01005
