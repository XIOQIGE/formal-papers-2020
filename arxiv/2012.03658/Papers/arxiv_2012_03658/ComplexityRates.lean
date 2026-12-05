module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Schaden, Elisabeth Ullmann,
   "Asymptotic Analysis of Multilevel Best Linear Unbiased Estimators", arXiv:2012.03658,
   https://arxiv.org/abs/2012.03658. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.Multilevel.Allocation
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Asymptotic Complexity Rates and Optimal Level Allocation

This module formalizes the asymptotic complexity rate function, geometric partial-sum bounds,
optimal truncation level selection, and Giles-type discrete optimal sample allocation MSE and
total-cost bounds for multilevel linear unbiased estimators under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_03658.multilevelComplexityRate`,
  `Papers.arxiv_2012_03658.multilevelComplexityRate_def`,
  `Papers.arxiv_2012_03658.multilevelComplexityRate_apply`,
  `Papers.arxiv_2012_03658.multilevelComplexityRate_of_lt`,
  `Papers.arxiv_2012_03658.multilevelComplexityRate_of_eq`,
  `Papers.arxiv_2012_03658.multilevelComplexityRate_of_gt`,
  `Papers.arxiv_2012_03658.multilevelComplexityRate_pos`,
  `Papers.arxiv_2012_03658.multilevelComplexityRate_le_of_one_le`,
  `Papers.arxiv_2012_03658.tendsto_multilevelComplexityRate_atTop`
- `Papers.arxiv_2012_03658.sum_two_rpow_le_of_pos`,
  `Papers.arxiv_2012_03658.sum_two_rpow_le_of_neg`
- `Papers.arxiv_2012_03658.optimalLevel`, `Papers.arxiv_2012_03658.optimalLevel_def`,
  `Papers.arxiv_2012_03658.optimalLevel_apply`, `Papers.arxiv_2012_03658.one_le_optimalLevel`,
  `Papers.arxiv_2012_03658.optimalLevel_le_optimalLevel_of_le`,
  `Papers.arxiv_2012_03658.bias_bound_optimalLevel`,
  `Papers.arxiv_2012_03658.sq_bias_bound_optimalLevel`,
  `Papers.arxiv_2012_03658.two_rpow_optimalLevel_le`,
  `Papers.arxiv_2012_03658.optimalLevel_le_mul_abs_log`
- `Papers.arxiv_2012_03658.gilesUpperVar`, `Papers.arxiv_2012_03658.gilesUpperVar_def`,
  `Papers.arxiv_2012_03658.gilesUpperVar_apply`, `Papers.arxiv_2012_03658.gilesUpperVar_pos`,
  `Papers.arxiv_2012_03658.gilesUpperCost`, `Papers.arxiv_2012_03658.gilesUpperCost_def`,
  `Papers.arxiv_2012_03658.gilesUpperCost_apply`, `Papers.arxiv_2012_03658.gilesUpperCost_pos`
- `Papers.arxiv_2012_03658.mlmcOptimalSampleCount_optimalLevel_mse_le`,
  `Papers.arxiv_2012_03658.mlmcOptimalSampleCount_optimalLevel_cost_le`

## Source correspondence

- `saob_asymptotic_siam_update.tex` (`arXiv:2012.03658`):
- `\label{equation_saob_complexity_expression}` & `\label{equation_generic_cost}`:
  `Papers.arxiv_2012_03658.multilevelComplexityRate` and its branch evaluation, positivity,
  large-$\varepsilon$ upper bound, and $\varepsilon \to +\infty$ limit lemmas.
- `\label{theorem_saob_complexity_rates}`: discrete optimal level and Giles allocation bounds
  `Papers.arxiv_2012_03658.mlmcOptimalSampleCount_optimalLevel_mse_le` and
  `Papers.arxiv_2012_03658.mlmcOptimalSampleCount_optimalLevel_cost_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_03658

open Finset Filter MeasureTheory ProbabilityTheory

section AsymptoticComplexityRate

/-- Asymptotic complexity rate bound
$\varepsilon^{-\gamma_{\mathrm{Cost}} / \gamma_{\mathrm{Bias}}} + \psi(\varepsilon)$ for
multilevel linear estimators with bias rate $\gamma_{\mathrm{Bias}}$, variance rate
$\gamma_{\mathrm{Var}}$, cost rate $\gamma_{\mathrm{Cost}}$, and tolerance $\varepsilon$. -/
noncomputable def multilevelComplexityRate (γBias γVar γCost ε : ℝ) : ℝ :=
  ε ^ (-γCost / γBias) +
    if γCost < γVar then ε ^ (-2 : ℝ)
    else if γCost = γVar then ε ^ (-2 : ℝ) * (Real.log ε) ^ 2
    else ε ^ (-2 - (γCost - γVar) / γBias)

/-- Definitional equality for `Papers.arxiv_2012_03658.multilevelComplexityRate`. -/
lemma multilevelComplexityRate_def :
    multilevelComplexityRate = fun γBias γVar γCost ε ↦
      ε ^ (-γCost / γBias) +
        if γCost < γVar then ε ^ (-2 : ℝ)
        else if γCost = γVar then ε ^ (-2 : ℝ) * (Real.log ε) ^ 2
        else ε ^ (-2 - (γCost - γVar) / γBias) := by rfl

/-- Evaluation formula for `Papers.arxiv_2012_03658.multilevelComplexityRate`. -/
@[simp, grind =]
lemma multilevelComplexityRate_apply (γBias γVar γCost ε : ℝ) :
    multilevelComplexityRate γBias γVar γCost ε =
      ε ^ (-γCost / γBias) +
        if γCost < γVar then ε ^ (-2 : ℝ)
        else if γCost = γVar then ε ^ (-2 : ℝ) * (Real.log ε) ^ 2
        else ε ^ (-2 - (γCost - γVar) / γBias) := by rfl

/-- Branch evaluation of `Papers.arxiv_2012_03658.multilevelComplexityRate` when
$\gamma_{\mathrm{Cost}} < \gamma_{\mathrm{Var}}$. -/
lemma multilevelComplexityRate_of_lt {γBias γVar γCost : ℝ} (h : γCost < γVar) (ε : ℝ) :
    multilevelComplexityRate γBias γVar γCost ε =
      ε ^ (-γCost / γBias) + ε ^ (-2 : ℝ) := by
  simp [h]

/-- Branch evaluation of `Papers.arxiv_2012_03658.multilevelComplexityRate` when
$\gamma_{\mathrm{Cost}} = \gamma_{\mathrm{Var}}$. -/
lemma multilevelComplexityRate_of_eq {γBias γVar γCost : ℝ} (h : γCost = γVar) (ε : ℝ) :
    multilevelComplexityRate γBias γVar γCost ε =
      ε ^ (-γCost / γBias) + ε ^ (-2 : ℝ) * (Real.log ε) ^ 2 := by
  simp [h]

/-- Branch evaluation of `Papers.arxiv_2012_03658.multilevelComplexityRate` when
$\gamma_{\mathrm{Var}} < \gamma_{\mathrm{Cost}}$. -/
lemma multilevelComplexityRate_of_gt {γBias γVar γCost : ℝ} (h : γVar < γCost) (ε : ℝ) :
    multilevelComplexityRate γBias γVar γCost ε =
      ε ^ (-γCost / γBias) + ε ^ (-2 - (γCost - γVar) / γBias) := by
  simp [h.not_gt, h.ne']

/-- Strict positivity of `Papers.arxiv_2012_03658.multilevelComplexityRate` for all
$\varepsilon > 0$ and arbitrary real rate exponents $\gamma_{\mathrm{Bias}}$,
$\gamma_{\mathrm{Var}}$, and $\gamma_{\mathrm{Cost}}$. -/
theorem multilevelComplexityRate_pos (γBias γVar γCost : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < multilevelComplexityRate γBias γVar γCost ε := by
  rw [multilevelComplexityRate_apply]
  have h1 : 0 < ε ^ (-γCost / γBias) := Real.rpow_pos_of_pos hε _
  refine add_pos_of_pos_of_nonneg h1 ?_
  split_ifs <;> positivity

private lemma log_sq_mul_rpow_neg_two_le {ε : ℝ} (hε : 1 ≤ ε) :
    ε ^ (-2 : ℝ) * (Real.log ε) ^ 2 ≤ 4 * ε ^ (-1 : ℝ) := by
  have hε_pos : 0 < ε := zero_lt_one.trans_le hε
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
  have hlog_nonneg : 0 ≤ Real.log ε := Real.log_nonneg hε
  have hlog_sqrt : Real.log (Real.sqrt ε) = Real.log ε / 2 := Real.log_sqrt hε_pos.le
  have hlog_le : Real.log (Real.sqrt ε) ≤ Real.sqrt ε :=
    (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
  have hlog_bound : Real.log ε ≤ 2 * Real.sqrt ε := by linarith
  have hsq : (Real.log ε) ^ 2 ≤ 4 * ε := by
    calc (Real.log ε) ^ 2
        ≤ (2 * Real.sqrt ε) ^ 2 := pow_le_pow_left₀ hlog_nonneg hlog_bound 2
      _ = 4 * (Real.sqrt ε) ^ 2 := by ring
      _ = 4 * ε := by rw [Real.sq_sqrt hε_pos.le]
  calc ε ^ (-2 : ℝ) * (Real.log ε) ^ 2
      ≤ ε ^ (-2 : ℝ) * (4 * ε) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 4 * (ε ^ (-2 : ℝ) * ε ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
    _ = 4 * ε ^ (-1 : ℝ) := by rw [← Real.rpow_add hε_pos]; norm_num

/-- Upper bound on `Papers.arxiv_2012_03658.multilevelComplexityRate` for large tolerances
$\varepsilon \ge 1$ when $\gamma_{\mathrm{Bias}} > 0$. -/
lemma multilevelComplexityRate_le_of_one_le {γBias γVar γCost ε : ℝ}
    (hγBias : 0 < γBias) (hε : 1 ≤ ε) :
    multilevelComplexityRate γBias γVar γCost ε ≤
      5 * ε ^ (-min (γCost / γBias) 1) := by
  set δ : ℝ := min (γCost / γBias) 1
  have hδ1 : -γCost / γBias ≤ -δ := by rw [neg_div]; exact neg_le_neg (min_le_left _ _)
  have hδ2 : (-1 : ℝ) ≤ -δ := neg_le_neg (min_le_right _ _)
  have hnonneg : 0 ≤ ε ^ (-δ) := Real.rpow_nonneg (zero_le_one.trans hε) _
  have hterm1 : ε ^ (-γCost / γBias) ≤ ε ^ (-δ) :=
    Real.rpow_le_rpow_of_exponent_le hε hδ1
  have hε_neg1 : ε ^ (-1 : ℝ) ≤ ε ^ (-δ) :=
    Real.rpow_le_rpow_of_exponent_le hε hδ2
  rcases lt_trichotomy γCost γVar with hlt | heq | hgt
  · rw [multilevelComplexityRate_of_lt hlt]
    have hterm2 : ε ^ (-2 : ℝ) ≤ ε ^ (-δ) :=
      (Real.rpow_le_rpow_of_exponent_le hε (by norm_num)).trans hε_neg1
    linarith
  · rw [multilevelComplexityRate_of_eq heq]
    have hterm2 : ε ^ (-2 : ℝ) * (Real.log ε) ^ 2 ≤ 4 * ε ^ (-δ) :=
      (log_sq_mul_rpow_neg_two_le hε).trans
        (mul_le_mul_of_nonneg_left hε_neg1 (by norm_num))
    linarith
  · rw [multilevelComplexityRate_of_gt hgt]
    have hpow_le : -2 - (γCost - γVar) / γBias ≤ -1 := by
      have hpos : 0 < (γCost - γVar) / γBias := div_pos (sub_pos.mpr hgt) hγBias
      linarith
    have hterm2 : ε ^ (-2 - (γCost - γVar) / γBias) ≤ ε ^ (-δ) :=
      (Real.rpow_le_rpow_of_exponent_le hε hpow_le).trans hε_neg1
    linarith

/-- As $\varepsilon \to +\infty$, `Papers.arxiv_2012_03658.multilevelComplexityRate` tends to
$0$ whenever $\gamma_{\mathrm{Bias}} > 0$ and $\gamma_{\mathrm{Cost}} > 0$. -/
theorem tendsto_multilevelComplexityRate_atTop {γBias γVar γCost : ℝ}
    (hγBias : 0 < γBias) (hγCost : 0 < γCost) :
    Tendsto (multilevelComplexityRate γBias γVar γCost) atTop (nhds 0) := by
  set δ : ℝ := min (γCost / γBias) 1
  have hδ_pos : 0 < δ := lt_min (div_pos hγCost hγBias) zero_lt_one
  have h_upper : Tendsto (fun ε : ℝ ↦ 5 * ε ^ (-δ)) atTop (nhds 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_rpow_neg_atTop hδ_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ε hε
    exact (multilevelComplexityRate_pos γBias γVar γCost hε).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with ε hε
    exact multilevelComplexityRate_le_of_one_le hγBias hε

end AsymptoticComplexityRate

section GeometricSumsAndOptimalLevel

private lemma two_rpow_succ_mul (r : ℝ) (k : ℕ) :
    (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * r) = (2 : ℝ) ^ r * ((2 : ℝ) ^ r) ^ k := by
  calc (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * r)
      = (2 : ℝ) ^ (r * ((k + 1 : ℕ) : ℝ)) := by ring_nf
    _ = ((2 : ℝ) ^ r) ^ ((k + 1 : ℕ) : ℝ) := Real.rpow_mul zero_le_two r _
    _ = ((2 : ℝ) ^ r) ^ (k + 1) := Real.rpow_natCast ((2 : ℝ) ^ r) (k + 1)
    _ = (2 : ℝ) ^ r * ((2 : ℝ) ^ r) ^ k := pow_succ' ((2 : ℝ) ^ r) k

/-- Geometric partial sum upper bound for positive exponent $r > 0$:
$\sum_{k=0}^{L-1} 2^{(k+1)r} \le \frac{2^r}{2^r - 1} 2^{Lr}$. -/
theorem sum_two_rpow_le_of_pos {r : ℝ} (hr : 0 < r) (L : ℕ) :
    ∑ k ∈ range L, (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * r) ≤
      ((2 : ℝ) ^ r / ((2 : ℝ) ^ r - 1)) * (2 : ℝ) ^ ((L : ℝ) * r) := by
  set x : ℝ := (2 : ℝ) ^ r
  have hx_gt : 1 < x := Real.one_lt_rpow one_lt_two hr
  have hx_pos : 0 < x := zero_lt_one.trans hx_gt
  have hx_sub : 0 < x - 1 := sub_pos.mpr hx_gt
  have h_term : ∀ k : ℕ, (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * r) = x * x ^ k := two_rpow_succ_mul r
  have h_geom : ∑ k ∈ range L, x ^ k = (x ^ L - 1) / (x - 1) :=
    eq_div_of_mul_eq hx_sub.ne' (geom_sum_mul x L)
  simp_rw [h_term, ← mul_sum, h_geom]
  have h_div : (x ^ L - 1) / (x - 1) ≤ x ^ L / (x - 1) :=
    div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hx_sub.le
  have h_L : x ^ L = (2 : ℝ) ^ ((L : ℝ) * r) := by
    rw [← Real.rpow_natCast x L, ← Real.rpow_mul zero_le_two, mul_comm]
  calc x * ((x ^ L - 1) / (x - 1))
      ≤ x * (x ^ L / (x - 1)) := mul_le_mul_of_nonneg_left h_div hx_pos.le
    _ = (x / (x - 1)) * (2 : ℝ) ^ ((L : ℝ) * r) := by rw [h_L]; ring

/-- Geometric partial sum upper bound for negative exponent $r < 0$:
$\sum_{k=0}^{L-1} 2^{(k+1)r} \le \frac{2^r}{1 - 2^r}$. -/
theorem sum_two_rpow_le_of_neg {r : ℝ} (hr : r < 0) (L : ℕ) :
    ∑ k ∈ range L, (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * r) ≤
      (2 : ℝ) ^ r / (1 - (2 : ℝ) ^ r) := by
  set x : ℝ := (2 : ℝ) ^ r
  have hx_lt : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hr
  have hx_pos : 0 < x := Real.rpow_pos_of_pos two_pos r
  have hx_sub : 0 < 1 - x := sub_pos.mpr hx_lt
  have h_term : ∀ k : ℕ, (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * r) = x * x ^ k := two_rpow_succ_mul r
  have h_geom : ∑ k ∈ range L, x ^ k = (1 - x ^ L) / (1 - x) :=
    eq_div_of_mul_eq hx_sub.ne' (geom_sum_mul_neg x L)
  simp_rw [h_term, ← mul_sum, h_geom]
  have h_div : (1 - x ^ L) / (1 - x) ≤ 1 / (1 - x) :=
    div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hx_pos.le L)) hx_sub.le
  calc x * ((1 - x ^ L) / (1 - x))
      ≤ x * (1 / (1 - x)) := mul_le_mul_of_nonneg_left h_div hx_pos.le
    _ = x / (1 - x) := by ring

/-- Optimal truncation level
$L(c_{\mathrm{Bias}}, \gamma_{\mathrm{Bias}}, \varepsilon) =
\max\bigl(1, \lceil \log_2(\sqrt{2}\, c_{\mathrm{Bias}} / \varepsilon) /
\gamma_{\mathrm{Bias}} \rceil_+\bigr)$. -/
noncomputable def optimalLevel (cBias γBias ε : ℝ) : ℕ :=
  max 1 ⌈Real.logb 2 (Real.sqrt 2 * cBias / ε) / γBias⌉₊

/-- Definitional equality for `Papers.arxiv_2012_03658.optimalLevel`. -/
lemma optimalLevel_def :
    optimalLevel = fun cBias γBias ε ↦
      max 1 ⌈Real.logb 2 (Real.sqrt 2 * cBias / ε) / γBias⌉₊ := by rfl

/-- Evaluation formula for `Papers.arxiv_2012_03658.optimalLevel`. -/
@[simp, grind =]
lemma optimalLevel_apply (cBias γBias ε : ℝ) :
    optimalLevel cBias γBias ε =
      max 1 ⌈Real.logb 2 (Real.sqrt 2 * cBias / ε) / γBias⌉₊ := by rfl

/-- `Papers.arxiv_2012_03658.optimalLevel` is always at least $1$. -/
theorem one_le_optimalLevel (cBias γBias ε : ℝ) :
    1 ≤ optimalLevel cBias γBias ε :=
  le_max_left 1 _

/-- Antitonicity of `Papers.arxiv_2012_03658.optimalLevel` in the target tolerance
$\varepsilon > 0$ for $c_{\mathrm{Bias}} > 0$ and $\gamma_{\mathrm{Bias}} > 0$. -/
theorem optimalLevel_le_optimalLevel_of_le {cBias γBias ε₁ ε₂ : ℝ}
    (hcBias : 0 < cBias) (hγBias : 0 < γBias) (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    optimalLevel cBias γBias ε₂ ≤ optimalLevel cBias γBias ε₁ := by
  have hε₂ : 0 < ε₂ := hε₁.trans_le hε
  rw [optimalLevel_apply, optimalLevel_apply]
  refine max_le_max le_rfl (Nat.ceil_mono ?_)
  refine div_le_div_of_nonneg_right ?_ hγBias.le
  refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
  exact div_le_div_of_nonneg_left (by positivity) hε₁ hε

/-- Bias bound at `Papers.arxiv_2012_03658.optimalLevel`: for $c_{\mathrm{Bias}} > 0$,
$\gamma_{\mathrm{Bias}} > 0$, and $\varepsilon > 0$,
$c_{\mathrm{Bias}} 2^{-L \gamma_{\mathrm{Bias}}} \le \varepsilon / \sqrt{2}$. -/
theorem bias_bound_optimalLevel {cBias γBias ε : ℝ}
    (hcBias : 0 < cBias) (hγBias : 0 < γBias) (hε : 0 < ε) :
    cBias * (2 : ℝ) ^ (-(optimalLevel cBias γBias ε : ℝ) * γBias) ≤ ε / Real.sqrt 2 := by
  set L : ℕ := optimalLevel cBias γBias ε
  have h_ceil : Real.logb 2 (Real.sqrt 2 * cBias / ε) / γBias ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have h_exp : Real.logb 2 (Real.sqrt 2 * cBias / ε) ≤ (L : ℝ) * γBias :=
    (div_le_iff₀ hγBias).mp h_ceil
  have h_pow : Real.sqrt 2 * cBias / ε ≤ (2 : ℝ) ^ ((L : ℝ) * γBias) := by
    calc Real.sqrt 2 * cBias / ε
        = (2 : ℝ) ^ Real.logb 2 (Real.sqrt 2 * cBias / ε) :=
          (Real.rpow_logb two_pos (by norm_num) (by positivity)).symm
      _ ≤ (2 : ℝ) ^ ((L : ℝ) * γBias) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two h_exp
  have h_mul : Real.sqrt 2 * cBias ≤ ε * (2 : ℝ) ^ ((L : ℝ) * γBias) := by
    have := (div_le_iff₀ hε).mp h_pow
    linarith
  rw [neg_mul, Real.rpow_neg zero_le_two, ← div_eq_mul_inv]
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos two_pos _) (Real.sqrt_pos.mpr zero_lt_two)]
  linarith

/-- Squared bias bound at `Papers.arxiv_2012_03658.optimalLevel`: for $c_{\mathrm{Bias}} > 0$,
$\gamma_{\mathrm{Bias}} > 0$, and $\varepsilon > 0$,
$(c_{\mathrm{Bias}} 2^{-L \gamma_{\mathrm{Bias}}})^2 \le \varepsilon^2 / 2$. -/
theorem sq_bias_bound_optimalLevel {cBias γBias ε : ℝ}
    (hcBias : 0 < cBias) (hγBias : 0 < γBias) (hε : 0 < ε) :
    (cBias * (2 : ℝ) ^ (-(optimalLevel cBias γBias ε : ℝ) * γBias)) ^ 2 ≤ ε ^ 2 / 2 := by
  have h1 := bias_bound_optimalLevel hcBias hγBias hε
  have h2 : (cBias * (2 : ℝ) ^ (-(optimalLevel cBias γBias ε : ℝ) * γBias)) ^ 2 ≤
      (ε / Real.sqrt 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  rwa [div_pow, Real.sq_sqrt zero_le_two] at h2

/-- Upper power bound at `Papers.arxiv_2012_03658.optimalLevel`: for $c_{\mathrm{Bias}} > 0$,
$\gamma_{\mathrm{Bias}} > 0$, and $0 < \varepsilon \le \varepsilon_0$,
$2^{L \gamma_{\mathrm{Bias}}} \le
\bigl(2^{\gamma_{\mathrm{Bias}}} \max(\varepsilon_0, \sqrt{2}\, c_{\mathrm{Bias}})\bigr)
\varepsilon^{-1}$. -/
theorem two_rpow_optimalLevel_le {cBias γBias ε₀ ε : ℝ}
    (hcBias : 0 < cBias) (hγBias : 0 < γBias) (hε : 0 < ε) (hε_le : ε ≤ ε₀) :
    (2 : ℝ) ^ ((optimalLevel cBias γBias ε : ℝ) * γBias) ≤
      ((2 : ℝ) ^ γBias * max ε₀ (Real.sqrt 2 * cBias)) * ε ^ (-1 : ℝ) := by
  set x : ℝ := Real.logb 2 (Real.sqrt 2 * cBias / ε) / γBias
  rw [optimalLevel_apply]
  rcases le_or_gt ⌈x⌉₊ 1 with h_le | h_gt
  · rw [max_eq_left h_le, Nat.cast_one, one_mul, Real.rpow_neg_one]
    have h_one_le : 1 ≤ ε₀ * ε⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div hε]
      exact hε_le
    calc (2 : ℝ) ^ γBias
        = (2 : ℝ) ^ γBias * 1 := (mul_one _).symm
      _ ≤ (2 : ℝ) ^ γBias * (ε₀ * ε⁻¹) :=
          mul_le_mul_of_nonneg_left h_one_le (by positivity)
      _ ≤ (2 : ℝ) ^ γBias * (max ε₀ (Real.sqrt 2 * cBias) * ε⁻¹) := by
          gcongr
          exact le_max_left _ _
      _ = ((2 : ℝ) ^ γBias * max ε₀ (Real.sqrt 2 * cBias)) * ε⁻¹ := by ring
  · rw [max_eq_right h_gt.le]
    have hx_pos : 0 < x := by
      by_contra hx_nonpos
      push Not at hx_nonpos
      have h0 : ⌈x⌉₊ = 0 := Nat.ceil_eq_zero.mpr hx_nonpos
      omega
    have h_ceil_lt : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_pos.le
    have h_exp : (⌈x⌉₊ : ℝ) * γBias ≤ Real.logb 2 (Real.sqrt 2 * cBias / ε) + γBias := by
      have h1 : (⌈x⌉₊ : ℝ) * γBias ≤ (x + 1) * γBias :=
        mul_le_mul_of_nonneg_right h_ceil_lt.le hγBias.le
      have h2 : (x + 1) * γBias = Real.logb 2 (Real.sqrt 2 * cBias / ε) + γBias := by
        dsimp [x]
        field_simp [hγBias.ne']
      exact h1.trans_eq h2
    calc (2 : ℝ) ^ ((⌈x⌉₊ : ℝ) * γBias)
        ≤ (2 : ℝ) ^ (Real.logb 2 (Real.sqrt 2 * cBias / ε) + γBias) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two h_exp
      _ = (2 : ℝ) ^ Real.logb 2 (Real.sqrt 2 * cBias / ε) * (2 : ℝ) ^ γBias :=
          Real.rpow_add two_pos _ _
      _ = (Real.sqrt 2 * cBias / ε) * (2 : ℝ) ^ γBias := by
          rw [Real.rpow_logb two_pos (by norm_num) (by positivity)]
      _ = ((2 : ℝ) ^ γBias * (Real.sqrt 2 * cBias)) * ε ^ (-1 : ℝ) := by
          rw [Real.rpow_neg_one, div_eq_mul_inv]; ring
      _ ≤ ((2 : ℝ) ^ γBias * max ε₀ (Real.sqrt 2 * cBias)) * ε ^ (-1 : ℝ) := by
          gcongr
          exact le_max_right _ _

/-- Logarithmic upper bound on `Papers.arxiv_2012_03658.optimalLevel`: for
$c_{\mathrm{Bias}} > 0$, $\gamma_{\mathrm{Bias}} > 0$, and $0 < \varepsilon \le 1 / 2$,
$L(c_{\mathrm{Bias}}, \gamma_{\mathrm{Bias}}, \varepsilon) \le C_{\log} |\log \varepsilon|$
with an explicit positive constant $C_{\log}$ depending only on $c_{\mathrm{Bias}}$ and
$\gamma_{\mathrm{Bias}}$. -/
theorem optimalLevel_le_mul_abs_log {cBias γBias ε : ℝ}
    (hcBias : 0 < cBias) (hγBias : 0 < γBias) (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    (optimalLevel cBias γBias ε : ℝ) ≤
      (|Real.log (Real.sqrt 2 * cBias)| / (γBias * Real.log 2 ^ 2) +
        1 / (γBias * Real.log 2) + 1 / Real.log 2) * |Real.log ε| := by
  set Clog : ℝ :=
    |Real.log (Real.sqrt 2 * cBias)| / (γBias * Real.log 2 ^ 2) +
      1 / (γBias * Real.log 2) + 1 / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_neg : Real.log ε ≤ -Real.log 2 := by
    have h1 := Real.log_le_log hε hε_half
    rwa [one_div, Real.log_inv] at h1
  have habs_log : |Real.log ε| = -Real.log ε :=
    abs_of_neg (hlog_neg.trans_lt (neg_lt_zero.mpr hlog2))
  have hone_le_div : 1 ≤ |Real.log ε| / Real.log 2 := (one_le_div hlog2).mpr (by linarith)
  have hone_le_prod : 1 ≤ (1 / Real.log 2) * |Real.log ε| := by
    simpa [div_eq_mul_inv, mul_comm] using hone_le_div
  have hone_le_Clog : 1 ≤ Clog * |Real.log ε| := by
    refine hone_le_prod.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    have h0 : 0 ≤ |Real.log (Real.sqrt 2 * cBias)| / (γBias * Real.log 2 ^ 2) +
        1 / (γBias * Real.log 2) := by positivity
    linarith
  set x : ℝ := Real.logb 2 (Real.sqrt 2 * cBias / ε) / γBias
  rw [optimalLevel_apply, Nat.cast_max, Nat.cast_one]
  refine max_le hone_le_Clog ?_
  rcases le_or_gt x 0 with hx_nonpos | hx_pos
  · rw [Nat.ceil_eq_zero.mpr hx_nonpos, Nat.cast_zero]
    positivity
  · have hceil : (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx_pos.le).le
    have hx_eq :
        x = (Real.log (Real.sqrt 2 * cBias) + |Real.log ε|) / (γBias * Real.log 2) := by
      dsimp [x]
      rw [Real.logb, Real.log_div (by positivity) hε.ne', habs_log]
      ring
    have hx_le : x ≤
        (|Real.log (Real.sqrt 2 * cBias)| * (|Real.log ε| / Real.log 2) + |Real.log ε|) /
          (γBias * Real.log 2) := by
      rw [hx_eq]
      refine div_le_div_of_nonneg_right ?_ (mul_nonneg hγBias.le hlog2.le)
      have h_ab : Real.log (Real.sqrt 2 * cBias) ≤
          |Real.log (Real.sqrt 2 * cBias)| * (|Real.log ε| / Real.log 2) :=
        (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hone_le_div)
      linarith
    have h_id : (|Real.log (Real.sqrt 2 * cBias)| * (|Real.log ε| / Real.log 2) +
        |Real.log ε|) / (γBias * Real.log 2) + (1 / Real.log 2) * |Real.log ε| =
        Clog * |Real.log ε| := by
      dsimp [Clog]
      field_simp [hγBias.ne', hlog2.ne']
    linarith

end GeometricSumsAndOptimalLevel

section MultilevelComplexityEngine

/-- Geometric upper variance envelope $c_{\mathrm{Var}} 2^{-(k + 1)\gamma_{\mathrm{Var}}}$ at
level index $k$. -/
noncomputable def gilesUpperVar (cVar γVar : ℝ) (k : ℕ) : ℝ :=
  cVar * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * γVar)

/-- Definitional equality for `Papers.arxiv_2012_03658.gilesUpperVar`. -/
lemma gilesUpperVar_def :
    gilesUpperVar = fun cVar γVar k ↦ cVar * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * γVar) := by rfl

/-- Evaluation formula for `Papers.arxiv_2012_03658.gilesUpperVar`. -/
@[simp, grind =]
lemma gilesUpperVar_apply (cVar γVar : ℝ) (k : ℕ) :
    gilesUpperVar cVar γVar k = cVar * (2 : ℝ) ^ (-(((k : ℝ) + 1) * γVar)) := by
  dsimp [gilesUpperVar]
  push_cast
  ring_nf

/-- Strict positivity of `Papers.arxiv_2012_03658.gilesUpperVar` for
$c_{\mathrm{Var}} > 0$. -/
lemma gilesUpperVar_pos {cVar : ℝ} (hcVar : 0 < cVar) (γVar : ℝ) (k : ℕ) :
    0 < gilesUpperVar cVar γVar k :=
  mul_pos hcVar (Real.rpow_pos_of_pos two_pos _)

/-- Geometric upper cost envelope $c_{\mathrm{Cost}} 2^{(k + 1)\gamma_{\mathrm{Cost}}}$ at
level index $k$. -/
noncomputable def gilesUpperCost (cCost γCost : ℝ) (k : ℕ) : ℝ :=
  cCost * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * γCost)

/-- Definitional equality for `Papers.arxiv_2012_03658.gilesUpperCost`. -/
lemma gilesUpperCost_def :
    gilesUpperCost = fun cCost γCost k ↦ cCost * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * γCost) := by rfl

/-- Evaluation formula for `Papers.arxiv_2012_03658.gilesUpperCost`. -/
@[simp, grind =]
lemma gilesUpperCost_apply (cCost γCost : ℝ) (k : ℕ) :
    gilesUpperCost cCost γCost k = cCost * (2 : ℝ) ^ (((k : ℝ) + 1) * γCost) := by
  dsimp [gilesUpperCost]
  push_cast
  rfl

/-- Strict positivity of `Papers.arxiv_2012_03658.gilesUpperCost` for
$c_{\mathrm{Cost}} > 0$. -/
lemma gilesUpperCost_pos {cCost : ℝ} (hcCost : 0 < cCost) (γCost : ℝ) (k : ℕ) :
    0 < gilesUpperCost cCost γCost k :=
  mul_pos hcCost (Real.rpow_pos_of_pos two_pos _)

private lemma ceiling_cost_bound {γBias γCost cBias cCost ε₀ ε : ℝ}
    (hγBias : 0 < γBias) (hγCost : 0 < γCost) (hcBias : 0 < cBias)
    (hcCost : 0 < cCost) (hε : 0 < ε) (hε_le : ε ≤ ε₀) :
    ∑ k ∈ range (optimalLevel cBias γBias ε), gilesUpperCost cCost γCost k ≤
      (cCost * ((2 : ℝ) ^ γCost / ((2 : ℝ) ^ γCost - 1)) *
        ((2 : ℝ) ^ γBias * max ε₀ (Real.sqrt 2 * cBias)) ^ (γCost / γBias)) *
          ε ^ (-γCost / γBias) := by
  set L : ℕ := optimalLevel cBias γBias ε
  set K₀ : ℝ := (2 : ℝ) ^ γBias * max ε₀ (Real.sqrt 2 * cBias)
  have hsum : ∑ k ∈ range L, gilesUpperCost cCost γCost k =
      cCost * ∑ k ∈ range L, (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * γCost) := by
    simp only [gilesUpperCost_def, ← mul_sum]
  have h_rpow_eq : (2 : ℝ) ^ ((L : ℝ) * γCost) =
      ((2 : ℝ) ^ ((L : ℝ) * γBias)) ^ (γCost / γBias) := by
    rw [← Real.rpow_mul zero_le_two]
    congr 1; field_simp [hγBias.ne']
  have h_pow_le : ((2 : ℝ) ^ ((L : ℝ) * γBias)) ^ (γCost / γBias) ≤
      K₀ ^ (γCost / γBias) * ε ^ (-γCost / γBias) := by
    refine (Real.rpow_le_rpow (Real.rpow_nonneg zero_le_two _)
      (two_rpow_optimalLevel_le hcBias hγBias hε hε_le) (div_pos hγCost hγBias).le).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hε.le _), ← Real.rpow_mul hε.le]
    congr 2; ring
  have hgt : 1 < (2 : ℝ) ^ γCost := Real.one_lt_rpow one_lt_two hγCost
  have h_pref_nonneg : 0 ≤ cCost * ((2 : ℝ) ^ γCost / ((2 : ℝ) ^ γCost - 1)) :=
    mul_nonneg hcCost.le (div_nonneg (by positivity) (sub_pos.mpr hgt).le)
  calc ∑ k ∈ range L, gilesUpperCost cCost γCost k
      = cCost * ∑ k ∈ range L, (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * γCost) := hsum
    _ ≤ cCost * (((2 : ℝ) ^ γCost / ((2 : ℝ) ^ γCost - 1)) * (2 : ℝ) ^ ((L : ℝ) * γCost)) :=
        mul_le_mul_of_nonneg_left (sum_two_rpow_le_of_pos hγCost L) hcCost.le
    _ = (cCost * ((2 : ℝ) ^ γCost / ((2 : ℝ) ^ γCost - 1))) *
          ((2 : ℝ) ^ ((L : ℝ) * γBias)) ^ (γCost / γBias) := by rw [h_rpow_eq]; ring
    _ ≤ (cCost * ((2 : ℝ) ^ γCost / ((2 : ℝ) ^ γCost - 1))) *
          (K₀ ^ (γCost / γBias) * ε ^ (-γCost / γBias)) :=
        mul_le_mul_of_nonneg_left h_pow_le h_pref_nonneg
    _ = (cCost * ((2 : ℝ) ^ γCost / ((2 : ℝ) ^ γCost - 1)) * K₀ ^ (γCost / γBias)) *
          ε ^ (-γCost / γBias) := by ring

private lemma sqrt_gilesUpper_mul_eq (cVar cCost γVar γCost : ℝ)
    (hcVar : 0 ≤ cVar) (hcCost : 0 ≤ cCost) (k : ℕ) :
    Real.sqrt (gilesUpperVar cVar γVar k * gilesUpperCost cCost γCost k) =
      Real.sqrt (cVar * cCost) *
        (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * ((γCost - γVar) / 2)) := by
  rw [gilesUpperVar_def, gilesUpperCost_def]
  have h_prod : cVar * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * γVar) *
      (cCost * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * γCost)) =
      (cVar * cCost) * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (γCost - γVar)) := by
    calc cVar * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * γVar) *
          (cCost * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * γCost))
        = (cVar * cCost) * ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * γVar) *
            (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * γCost)) := by ring
      _ = (cVar * cCost) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * γVar +
            ((k + 1 : ℕ) : ℝ) * γCost) := by rw [← Real.rpow_add two_pos]
      _ = (cVar * cCost) * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (γCost - γVar)) := by
          congr 2; ring
  rw [h_prod, Real.sqrt_mul (mul_nonneg hcVar hcCost)]
  nth_rw 2 [Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul zero_le_two]
  congr 2; ring

private lemma variance_cost_term_eq {cVar cCost γVar γCost ε : ℝ}
    (hcVar : 0 ≤ cVar) (hcCost : 0 ≤ cCost) (hε : 0 < ε) (L : ℕ) :
    (2 / ε ^ 2) *
        (∑ k ∈ range L,
          Real.sqrt (gilesUpperVar cVar γVar k * gilesUpperCost cCost γCost k)) ^ 2 =
      2 * cVar * cCost * ε ^ (-2 : ℝ) *
        (∑ k ∈ range L, (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * ((γCost - γVar) / 2))) ^ 2 := by
  have h_term : ∀ k ∈ range L,
      Real.sqrt (gilesUpperVar cVar γVar k * gilesUpperCost cCost γCost k) =
        Real.sqrt (cVar * cCost) *
          (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * ((γCost - γVar) / 2)) :=
    fun k _ ↦ sqrt_gilesUpper_mul_eq cVar cCost γVar γCost hcVar hcCost k
  rw [sum_congr rfl h_term, ← mul_sum, mul_pow, Real.sq_sqrt (mul_nonneg hcVar hcCost)]
  have hε2 : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by rw [Real.rpow_neg hε.le, Real.rpow_two]
  rw [hε2, div_eq_mul_inv]
  ring

private lemma variance_cost_term_lt {γVar γCost cVar cCost ε : ℝ}
    (hlt : γCost < γVar) (hcVar : 0 ≤ cVar) (hcCost : 0 ≤ cCost) (hε : 0 < ε) (L : ℕ) :
    (2 / ε ^ 2) *
        (∑ k ∈ range L,
          Real.sqrt (gilesUpperVar cVar γVar k * gilesUpperCost cCost γCost k)) ^ 2 ≤
      (2 * cVar * cCost *
        ((2 : ℝ) ^ ((γCost - γVar) / 2) / (1 - (2 : ℝ) ^ ((γCost - γVar) / 2))) ^ 2) *
          ε ^ (-2 : ℝ) := by
  set r : ℝ := (γCost - γVar) / 2
  have hr : r < 0 := by dsimp [r]; linarith
  have hsum_nonneg : 0 ≤ ∑ k ∈ range L, (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * r) :=
    sum_nonneg fun _ _ ↦ Real.rpow_nonneg zero_le_two _
  have hsq : (∑ k ∈ range L, (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * r)) ^ 2 ≤
      ((2 : ℝ) ^ r / (1 - (2 : ℝ) ^ r)) ^ 2 :=
    pow_le_pow_left₀ hsum_nonneg (sum_two_rpow_le_of_neg hr L) 2
  rw [variance_cost_term_eq hcVar hcCost hε L]
  calc 2 * cVar * cCost * ε ^ (-2 : ℝ) *
        (∑ k ∈ range L, (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * r)) ^ 2
      ≤ 2 * cVar * cCost * ε ^ (-2 : ℝ) * ((2 : ℝ) ^ r / (1 - (2 : ℝ) ^ r)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (2 * cVar * cCost * ((2 : ℝ) ^ r / (1 - (2 : ℝ) ^ r)) ^ 2) * ε ^ (-2 : ℝ) := by ring

private lemma variance_cost_term_eq_case {γBias γVar γCost cBias cVar cCost ε₀ ε : ℝ}
    (heq : γCost = γVar) (hγBias : 0 < γBias) (hγCost : 0 < γCost)
    (hcBias : 0 < cBias) (hcVar : 0 ≤ cVar) (hcCost : 0 ≤ cCost)
    (hε₀ : 0 < ε₀) (hε : 0 < ε) (hε_le : ε ≤ ε₀) :
    (2 / ε ^ 2) *
        (∑ k ∈ range (optimalLevel cBias γBias ε),
          Real.sqrt (gilesUpperVar cVar γVar k * gilesUpperCost cCost γCost k)) ^ 2 ≤
      (2 * cVar * cCost *
        (|Real.log (Real.sqrt 2 * cBias)| / (γBias * Real.log 2 ^ 2) +
          1 / (γBias * Real.log 2) + 1 / Real.log 2) ^ 2) *
          (ε ^ (-2 : ℝ) * (Real.log ε) ^ 2) +
        (8 * cVar * cCost * (optimalLevel cBias γBias (1 / 2) : ℝ) ^ 2 *
          ε₀ ^ (γCost / γBias)) * ε ^ (-γCost / γBias) := by
  set L : ℕ := optimalLevel cBias γBias ε
  set Clog : ℝ :=
    |Real.log (Real.sqrt 2 * cBias)| / (γBias * Real.log 2 ^ 2) +
      1 / (γBias * Real.log 2) + 1 / Real.log 2
  have hr : (γCost - γVar) / 2 = 0 := by rw [heq]; ring
  have hsum_eq : ∑ k ∈ range L, (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * ((γCost - γVar) / 2)) =
      (L : ℝ) := by simp [hr]
  rw [variance_cost_term_eq hcVar hcCost hε L, hsum_eq]
  rcases le_or_gt ε (1 / 2) with h_half | h_gt_half
  · have hL_sq : (L : ℝ) ^ 2 ≤ Clog ^ 2 * (Real.log ε) ^ 2 := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _)
        (optimalLevel_le_mul_abs_log hcBias hγBias hε h_half) 2
      rwa [mul_pow, sq_abs] at h1
    have h_first : 2 * cVar * cCost * ε ^ (-2 : ℝ) * (L : ℝ) ^ 2 ≤
        (2 * cVar * cCost * Clog ^ 2) * (ε ^ (-2 : ℝ) * (Real.log ε) ^ 2) := by
      calc 2 * cVar * cCost * ε ^ (-2 : ℝ) * (L : ℝ) ^ 2
          ≤ 2 * cVar * cCost * ε ^ (-2 : ℝ) * (Clog ^ 2 * (Real.log ε) ^ 2) :=
            mul_le_mul_of_nonneg_left hL_sq (by positivity)
        _ = (2 * cVar * cCost * Clog ^ 2) * (ε ^ (-2 : ℝ) * (Real.log ε) ^ 2) := by ring
    have h_second_nonneg : 0 ≤
        (8 * cVar * cCost * (optimalLevel cBias γBias (1 / 2) : ℝ) ^ 2 *
          ε₀ ^ (γCost / γBias)) * ε ^ (-γCost / γBias) := by positivity
    linarith
  · have hL_le := optimalLevel_le_optimalLevel_of_le hcBias hγBias (by norm_num) h_gt_half.le
    have hL_sq : (L : ℝ) ^ 2 ≤ (optimalLevel cBias γBias (1 / 2) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hL_le) 2
    have h_eps2 : ε ^ (-2 : ℝ) ≤ 4 :=
      (Real.rpow_le_rpow_of_nonpos (by norm_num) h_gt_half.le (by norm_num)).trans_eq
        (by norm_num)
    have h_one_le : 1 ≤ ε₀ ^ (γCost / γBias) * ε ^ (-γCost / γBias) := by
      have h_exp : (-γCost / γBias : ℝ) ≤ 0 := by
        rw [neg_div]; exact neg_nonpos.mpr (div_pos hγCost hγBias).le
      have h_rpow_le := Real.rpow_le_rpow_of_nonpos hε hε_le h_exp
      calc (1 : ℝ)
          = ε₀ ^ (γCost / γBias) * ε₀ ^ (-γCost / γBias) := by
            rw [← Real.rpow_add hε₀]
            have hzero : γCost / γBias + -γCost / γBias = 0 := by ring
            rw [hzero, Real.rpow_zero]
        _ ≤ ε₀ ^ (γCost / γBias) * ε ^ (-γCost / γBias) :=
            mul_le_mul_of_nonneg_left h_rpow_le (Real.rpow_pos_of_pos hε₀ _).le
    have h_mid : 2 * cVar * cCost * ε ^ (-2 : ℝ) * (L : ℝ) ^ 2 ≤
        (8 * cVar * cCost * (optimalLevel cBias γBias (1 / 2) : ℝ) ^ 2 *
          ε₀ ^ (γCost / γBias)) * ε ^ (-γCost / γBias) := by
      calc 2 * cVar * cCost * ε ^ (-2 : ℝ) * (L : ℝ) ^ 2
          ≤ 2 * cVar * cCost * 4 * (optimalLevel cBias γBias (1 / 2) : ℝ) ^ 2 := by gcongr
        _ = (8 * cVar * cCost * (optimalLevel cBias γBias (1 / 2) : ℝ) ^ 2) * 1 := by ring
        _ ≤ (8 * cVar * cCost * (optimalLevel cBias γBias (1 / 2) : ℝ) ^ 2) *
              (ε₀ ^ (γCost / γBias) * ε ^ (-γCost / γBias)) :=
            mul_le_mul_of_nonneg_left h_one_le (by positivity)
        _ = (8 * cVar * cCost * (optimalLevel cBias γBias (1 / 2) : ℝ) ^ 2 *
              ε₀ ^ (γCost / γBias)) * ε ^ (-γCost / γBias) := by ring
    have h_first_nonneg : 0 ≤ (2 * cVar * cCost * Clog ^ 2) *
        (ε ^ (-2 : ℝ) * (Real.log ε) ^ 2) := by positivity
    linarith

private lemma variance_cost_term_gt {γBias γVar γCost cBias cVar cCost ε₀ ε : ℝ}
    (hgt : γVar < γCost) (hγBias : 0 < γBias) (hcBias : 0 < cBias)
    (hcVar : 0 ≤ cVar) (hcCost : 0 ≤ cCost) (hε : 0 < ε) (hε_le : ε ≤ ε₀) :
    (2 / ε ^ 2) *
        (∑ k ∈ range (optimalLevel cBias γBias ε),
          Real.sqrt (gilesUpperVar cVar γVar k * gilesUpperCost cCost γCost k)) ^ 2 ≤
      (2 * cVar * cCost *
        ((2 : ℝ) ^ ((γCost - γVar) / 2) / ((2 : ℝ) ^ ((γCost - γVar) / 2) - 1)) ^ 2 *
        ((2 : ℝ) ^ γBias * max ε₀ (Real.sqrt 2 * cBias)) ^ ((γCost - γVar) / γBias)) *
          ε ^ (-2 - (γCost - γVar) / γBias) := by
  set L : ℕ := optimalLevel cBias γBias ε
  set r : ℝ := (γCost - γVar) / 2
  set K₀ : ℝ := (2 : ℝ) ^ γBias * max ε₀ (Real.sqrt 2 * cBias)
  have hr : 0 < r := by dsimp [r]; linarith
  have hsum_nonneg : 0 ≤ ∑ k ∈ range L, (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * r) :=
    sum_nonneg fun _ _ ↦ Real.rpow_nonneg zero_le_two _
  have hsq : (∑ k ∈ range L, (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * r)) ^ 2 ≤
      ((2 : ℝ) ^ r / ((2 : ℝ) ^ r - 1)) ^ 2 * ((2 : ℝ) ^ ((L : ℝ) * r)) ^ 2 := by
    have h1 := pow_le_pow_left₀ hsum_nonneg (sum_two_rpow_le_of_pos hr L) 2
    rwa [mul_pow] at h1
  have h_pow_L : ((2 : ℝ) ^ ((L : ℝ) * r)) ^ 2 =
      ((2 : ℝ) ^ ((L : ℝ) * γBias)) ^ ((γCost - γVar) / γBias) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((L : ℝ) * r)) 2, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_mul zero_le_two]
    congr 1; dsimp [r]; field_simp [hγBias.ne']
  have h_pow_le : ((2 : ℝ) ^ ((L : ℝ) * γBias)) ^ ((γCost - γVar) / γBias) ≤
      K₀ ^ ((γCost - γVar) / γBias) * ε ^ (-((γCost - γVar) / γBias)) := by
    refine (Real.rpow_le_rpow (Real.rpow_nonneg zero_le_two _)
      (two_rpow_optimalLevel_le hcBias hγBias hε hε_le)
      (div_pos (sub_pos.mpr hgt) hγBias).le).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hε.le _), ← Real.rpow_mul hε.le]
    congr 2; ring
  have h_eps_prod : ε ^ (-2 : ℝ) * ε ^ (-((γCost - γVar) / γBias)) =
      ε ^ (-2 - (γCost - γVar) / γBias) := by rw [← Real.rpow_add hε]; ring_nf
  rw [variance_cost_term_eq hcVar hcCost hε L]
  have h_pref_nonneg : 0 ≤ 2 * cVar * cCost * ε ^ (-2 : ℝ) *
      ((2 : ℝ) ^ r / ((2 : ℝ) ^ r - 1)) ^ 2 := by positivity
  calc 2 * cVar * cCost * ε ^ (-2 : ℝ) *
        (∑ k ∈ range L, (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * r)) ^ 2
      ≤ 2 * cVar * cCost * ε ^ (-2 : ℝ) *
          (((2 : ℝ) ^ r / ((2 : ℝ) ^ r - 1)) ^ 2 * ((2 : ℝ) ^ ((L : ℝ) * r)) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (2 * cVar * cCost * ε ^ (-2 : ℝ) * ((2 : ℝ) ^ r / ((2 : ℝ) ^ r - 1)) ^ 2) *
          ((2 : ℝ) ^ ((L : ℝ) * γBias)) ^ ((γCost - γVar) / γBias) := by rw [h_pow_L]; ring
    _ ≤ (2 * cVar * cCost * ε ^ (-2 : ℝ) * ((2 : ℝ) ^ r / ((2 : ℝ) ^ r - 1)) ^ 2) *
          (K₀ ^ ((γCost - γVar) / γBias) * ε ^ (-((γCost - γVar) / γBias))) :=
        mul_le_mul_of_nonneg_left h_pow_le h_pref_nonneg
    _ = (2 * cVar * cCost * ((2 : ℝ) ^ r / ((2 : ℝ) ^ r - 1)) ^ 2 *
          K₀ ^ ((γCost - γVar) / γBias)) *
            (ε ^ (-2 : ℝ) * ε ^ (-((γCost - γVar) / γBias))) := by ring
    _ = (2 * cVar * cCost * ((2 : ℝ) ^ r / ((2 : ℝ) ^ r - 1)) ^ 2 *
          K₀ ^ ((γCost - γVar) / γBias)) * ε ^ (-2 - (γCost - γVar) / γBias) := by
        rw [h_eps_prod]

/-- MSE upper bound achieved by the discrete Giles optimal sample allocation
`ProbabilityTheory.mlmcOptimalSampleCount` at level `Papers.arxiv_2012_03658.optimalLevel`. -/
theorem mlmcOptimalSampleCount_optimalLevel_mse_le
    {γBias γVar γCost cBias cVar cCost ε : ℝ}
    (hcBias : 0 < cBias) (hγBias : 0 < γBias) (hcVar : 0 < cVar) (hcCost : 0 < cCost)
    (hε : 0 < ε) {B : ℝ} {V : ℕ → ℝ}
    (hB : |B| ≤ cBias * (2 : ℝ) ^ (-(optimalLevel cBias γBias ε : ℝ) * γBias))
    (hV : ∀ k < optimalLevel cBias γBias ε,
      V k ≤ cVar * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * γVar)) :
    B ^ 2 + mlmcTotalVariance (optimalLevel cBias γBias ε)
      (fun k ↦ (mlmcOptimalSampleCount (optimalLevel cBias γBias ε) (ε ^ 2)
        (fun j ↦ cVar * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) * γVar))
        (fun j ↦ cCost * (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * γCost)) k : ℝ)) V ≤ ε ^ 2 := by
  set L : ℕ := optimalLevel cBias γBias ε
  set U : ℕ → ℝ := gilesUpperVar cVar γVar
  set Wtilde : ℕ → ℝ := gilesUpperCost cCost γCost
  set m : ℕ → ℕ := mlmcOptimalSampleCount L (ε ^ 2) U Wtilde
  have hL : 1 ≤ L := one_le_optimalLevel cBias γBias ε
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hU_pos : ∀ k < L, 0 < U k := fun k _ ↦ gilesUpperVar_pos hcVar γVar k
  have hW_pos : ∀ k < L, 0 < Wtilde k := fun k _ ↦ gilesUpperCost_pos hcCost γCost k
  have h_bias_sq : B ^ 2 ≤ ε ^ 2 / 2 := by
    have h2 : |B| ^ 2 ≤ (cBias * (2 : ℝ) ^ (-(L : ℝ) * γBias)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg B) hB 2
    exact (sq_abs B).symm.trans_le (h2.trans (sq_bias_bound_optimalLevel hcBias hγBias hε))
  have h_var_le : mlmcTotalVariance L (fun k ↦ (m k : ℝ)) V ≤
      mlmcTotalVariance L (fun k ↦ (m k : ℝ)) U := by
    rw [mlmcTotalVariance_apply, mlmcTotalVariance_apply]
    exact sum_le_sum fun k hk ↦ div_le_div_of_nonneg_right (hV k (mem_range.mp hk))
      (Nat.cast_nonneg _)
  have h_var_bound := mlmcTotalVariance_mlmcOptimalSampleCount_le hL hε2 hU_pos hW_pos
  have h_mse : B ^ 2 + mlmcTotalVariance L (fun k ↦ (m k : ℝ)) V ≤ ε ^ 2 := by linarith
  exact h_mse

private lemma mlmcTotalCost_gilesUpper_le
    {γBias γVar γCost cBias cVar cCost ε : ℝ}
    (hcVar : 0 < cVar) (hcCost : 0 < cCost) (W : ℕ → ℝ)
    (hW : ∀ k < optimalLevel cBias γBias ε,
      W k ≤ cCost * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * γCost)) :
    mlmcTotalCost (optimalLevel cBias γBias ε)
      (fun k ↦ (mlmcOptimalSampleCount (optimalLevel cBias γBias ε) (ε ^ 2)
        (gilesUpperVar cVar γVar) (gilesUpperCost cCost γCost) k : ℝ)) W ≤
      (2 / ε ^ 2) *
          (∑ k ∈ range (optimalLevel cBias γBias ε),
            Real.sqrt (gilesUpperVar cVar γVar k * gilesUpperCost cCost γCost k)) ^ 2 +
        ∑ k ∈ range (optimalLevel cBias γBias ε), gilesUpperCost cCost γCost k := by
  set L : ℕ := optimalLevel cBias γBias ε
  set U : ℕ → ℝ := gilesUpperVar cVar γVar
  set Wtilde : ℕ → ℝ := gilesUpperCost cCost γCost
  set m : ℕ → ℕ := mlmcOptimalSampleCount L (ε ^ 2) U Wtilde
  have h_cost_le : mlmcTotalCost L (fun k ↦ (m k : ℝ)) W ≤
      mlmcTotalCost L (fun k ↦ (m k : ℝ)) Wtilde := by
    rw [mlmcTotalCost_apply, mlmcTotalCost_apply]
    refine sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    simpa only [Wtilde, gilesUpperCost_def] using hW k (mem_range.mp hk)
  have h_giles := mlmcTotalCost_mlmcOptimalSampleCount_le (L := L) (ε := ε ^ 2) (sq_nonneg ε)
    (fun k _ ↦ (gilesUpperVar_pos hcVar γVar k).le)
    (fun k _ ↦ (gilesUpperCost_pos hcCost γCost k).le)
  exact h_cost_le.trans h_giles

/-- Total cost upper bound achieved by the discrete Giles optimal sample allocation
`ProbabilityTheory.mlmcOptimalSampleCount` at level `Papers.arxiv_2012_03658.optimalLevel`,
with a constant $C > 0$ independent of $\varepsilon \in (0, \varepsilon_0]$. -/
theorem mlmcOptimalSampleCount_optimalLevel_cost_le
    {γBias γVar γCost cBias cVar cCost ε₀ : ℝ}
    (hγBias : 0 < γBias) (hγCost : 0 < γCost)
    (hcBias : 0 < cBias) (hcVar : 0 < cVar) (hcCost : 0 < cCost) (hε₀ : 0 < ε₀) :
    ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ W : ℕ → ℝ,
        (∀ k < optimalLevel cBias γBias ε,
          W k ≤ cCost * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * γCost)) →
        mlmcTotalCost (optimalLevel cBias γBias ε)
          (fun k ↦ (mlmcOptimalSampleCount (optimalLevel cBias γBias ε) (ε ^ 2)
            (fun j ↦ cVar * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) * γVar))
            (fun j ↦ cCost * (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * γCost)) k : ℝ)) W ≤
          C * multilevelComplexityRate γBias γVar γCost ε := by
  set K₀ : ℝ := (2 : ℝ) ^ γBias * max ε₀ (Real.sqrt 2 * cBias)
  set Cceil : ℝ :=
    cCost * ((2 : ℝ) ^ γCost / ((2 : ℝ) ^ γCost - 1)) * K₀ ^ (γCost / γBias)
  have h2γCost : 1 < (2 : ℝ) ^ γCost := Real.one_lt_rpow one_lt_two hγCost
  have hCceil_pos : 0 < Cceil := by dsimp [Cceil, K₀]; positivity
  have h_u : (fun j ↦ cVar * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) * γVar)) =
      gilesUpperVar cVar γVar := by rw [gilesUpperVar_def]
  have h_w : (fun j ↦ cCost * (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * γCost)) =
      gilesUpperCost cCost γCost := by rw [gilesUpperCost_def]
  simp only [h_u, h_w]
  rcases lt_trichotomy γCost γVar with hlt | heq | hgt
  · set r : ℝ := (γCost - γVar) / 2
    set Cvar : ℝ := 2 * cVar * cCost * ((2 : ℝ) ^ r / (1 - (2 : ℝ) ^ r)) ^ 2
    refine ⟨max Cceil Cvar, lt_max_of_lt_left hCceil_pos, fun ε hε hε_le W hW ↦ ?_⟩
    have h_giles := mlmcTotalCost_gilesUpper_le (γVar := γVar) hcVar hcCost W hW
    have h_vc := variance_cost_term_lt hlt hcVar.le hcCost.le hε (optimalLevel cBias γBias ε)
    have h_cl := ceiling_cost_bound hγBias hγCost hcBias hcCost hε hε_le
    rw [multilevelComplexityRate_of_lt hlt]
    have h_r1 := mul_le_mul_of_nonneg_right (le_max_left Cceil Cvar)
      (Real.rpow_nonneg hε.le (-γCost / γBias))
    have h_r2 := mul_le_mul_of_nonneg_right (le_max_right Cceil Cvar)
      (Real.rpow_nonneg hε.le (-2 : ℝ))
    linarith
  · set Clog : ℝ :=
      |Real.log (Real.sqrt 2 * cBias)| / (γBias * Real.log 2 ^ 2) +
        1 / (γBias * Real.log 2) + 1 / Real.log 2
    set Cvar : ℝ := 2 * cVar * cCost * Clog ^ 2
    set Cmid : ℝ :=
      8 * cVar * cCost * (optimalLevel cBias γBias (1 / 2) : ℝ) ^ 2 * ε₀ ^ (γCost / γBias)
    refine ⟨max (Cceil + Cmid) Cvar, lt_max_of_lt_left (by positivity), fun ε hε hε_le W hW ↦ ?_⟩
    have h_giles := mlmcTotalCost_gilesUpper_le (γVar := γVar) hcVar hcCost W hW
    have h_vc := variance_cost_term_eq_case heq hγBias hγCost hcBias hcVar.le hcCost.le
      hε₀ hε hε_le
    have h_cl := ceiling_cost_bound hγBias hγCost hcBias hcCost hε hε_le
    rw [multilevelComplexityRate_of_eq heq]
    have h_r1 := mul_le_mul_of_nonneg_right (le_max_left (Cceil + Cmid) Cvar)
      (Real.rpow_nonneg hε.le (-γCost / γBias))
    have h_r2 := mul_le_mul_of_nonneg_right (le_max_right (Cceil + Cmid) Cvar)
      (mul_nonneg (Real.rpow_nonneg hε.le (-2 : ℝ)) (sq_nonneg (Real.log ε)))
    linarith
  · set r : ℝ := (γCost - γVar) / 2
    set Cvar : ℝ :=
      2 * cVar * cCost * ((2 : ℝ) ^ r / ((2 : ℝ) ^ r - 1)) ^ 2 * K₀ ^ ((γCost - γVar) / γBias)
    refine ⟨max Cceil Cvar, lt_max_of_lt_left hCceil_pos, fun ε hε hε_le W hW ↦ ?_⟩
    have h_giles := mlmcTotalCost_gilesUpper_le (γVar := γVar) hcVar hcCost W hW
    have h_vc := variance_cost_term_gt hgt hγBias hcBias hcVar.le hcCost.le hε hε_le
    have h_cl := ceiling_cost_bound hγBias hγCost hcBias hcCost hε hε_le
    rw [multilevelComplexityRate_of_gt hgt]
    have h_r1 := mul_le_mul_of_nonneg_right (le_max_left Cceil Cvar)
      (Real.rpow_nonneg hε.le (-γCost / γBias))
    have h_r2 := mul_le_mul_of_nonneg_right (le_max_right Cceil Cvar)
      (Real.rpow_nonneg hε.le (-2 - (γCost - γVar) / γBias))
    linarith

end MultilevelComplexityEngine

end Papers.arxiv_2012_03658
