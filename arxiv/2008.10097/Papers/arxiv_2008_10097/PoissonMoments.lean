module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihong Wu, Jiaming Xu, Sophie H. Yu,
   "Testing correlation of unlabeled random graphs", arXiv:2008.10097,
   https://arxiv.org/abs/2008.10097v4, DOI: https://doi.org/10.1214/22-aap1786. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Poisson Quadratic and Power-Exponential Moment Bounds

Formalization of the Poisson quadratic exponential moment bounds (`lmm:exp_poisson`) and
elementary Poisson power-exponential moment bounds (`lmm:fact`) from Yihong Wu, Jiaming Xu, and
Sophie H. Yu, *Testing correlation of unlabeled random graphs*
(`main.tex`).

## Main declarations

- **Quadratic exponential Poisson moments (`lmm:exp_poisson`)**:
  - `integrable_exp_quad_indicator_poissonMeasure`
  - `integral_exp_quad_indicator_poissonMeasure_le`
  - `integral_exp_quad_indicator_poissonMeasure_le_geom`
  - `tendsto_integral_exp_quad_indicator_poissonMeasure_zero`
  - `tendsto_integral_exp_quad_indicator_poissonMeasure_one`
- **Elementary Poisson power-exponential moments (`lmm:fact`)**:
  - `integrable_add_mul_rpow_mul_exp_poissonMeasure`
  - `integrable_add_mul_pow_mul_exp_poissonMeasure`
  - `integral_add_mul_rpow_mul_exp_poissonMeasure_le`
  - `integral_add_mul_pow_add_mul_exp_poissonMeasure_le`
  - `integral_add_mul_pow_mul_exp_poissonMeasure_le_of_lt_one`
  - `isBigO_integral_add_mul_pow_mul_exp_poissonMeasure`
  - `tendsto_integral_one_add_mul_pow_mul_exp_poissonMeasure`

## Source correspondence

- `lmm:exp_poisson` (`eq:z_ell_omega_1`, `eq:z_ell_0`, `main.tex` lines 8600–8660):
  `integral_exp_quad_indicator_poissonMeasure_le`,
  `integral_exp_quad_indicator_poissonMeasure_le_geom`,
  `tendsto_integral_exp_quad_indicator_poissonMeasure_zero`,
  `tendsto_integral_exp_quad_indicator_poissonMeasure_one`.
- `lmm:fact` (`eq:lmm_fact_1`, `eq:lmm_fact_2`, `eq:lmm_fact_3`, `main.tex` lines 10254–10273,
  10671–10742):
  `integral_add_mul_rpow_mul_exp_poissonMeasure_le`,
  `integral_add_mul_pow_add_mul_exp_poissonMeasure_le`,
  `integral_add_mul_pow_mul_exp_poissonMeasure_le_of_lt_one`,
  `isBigO_integral_add_mul_pow_mul_exp_poissonMeasure`,
  `tendsto_integral_one_add_mul_pow_mul_exp_poissonMeasure`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Topology
open scoped Asymptotics ENNReal Nat NNReal

namespace Papers.arxiv_2008_10097

/-! ### Elementary analytic helpers -/

private lemma pow_div_exp_le_factorial (k : ℕ) :
    ((k : ℝ) / Real.exp 1) ^ k ≤ (k ! : ℝ) := by
  have h1 : (k : ℝ) ^ k / (k ! : ℝ) ≤ Real.exp (k : ℝ) :=
    (Finset.single_le_sum (fun i _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
      (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1))
  rw [div_pow, ← Real.exp_nat_mul, mul_one, div_le_iff₀ (Real.exp_pos _)]
  rw [div_le_iff₀ (by positivity)] at h1
  linarith

private lemma exp_quarter_lt : Real.exp (1 / 4 : ℝ) < 9 / 7 := by
  have h := Real.exp_bound' (x := 1 / 4) (by norm_num) (by norm_num) (n := 3) (by decide)
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma poisson_pow_term_le {lam : ℝ≥0} {a b α : ℝ} {k : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 1 ≤ k) :
    Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / (k ! : ℝ) *
      ((a + b * (k : ℝ)) ^ k * Real.exp (α * (k : ℝ))) ≤
    Real.exp (-(lam : ℝ)) *
      (a * (lam : ℝ) * Real.exp (α + 1) / (k : ℝ) + b * Real.exp (α + 1) * (lam : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hfac := pow_div_exp_le_factorial k
  have h1 : Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / (k ! : ℝ) *
      ((a + b * (k : ℝ)) ^ k * Real.exp (α * (k : ℝ))) ≤
      Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / ((k : ℝ) / Real.exp 1) ^ k *
        ((a + b * (k : ℝ)) ^ k * Real.exp (α * (k : ℝ))) := by
    gcongr
  refine h1.trans_eq ?_
  have hexp_k : Real.exp (α * (k : ℝ)) = (Real.exp α) ^ k := by
    rw [← Real.exp_nat_mul, mul_comm]
  rw [hexp_k, div_pow, mul_div_assoc, mul_assoc]
  congr 1
  have hcomb : (lam : ℝ) ^ k / ((k : ℝ) ^ k / Real.exp 1 ^ k) *
      ((a + b * (k : ℝ)) ^ k * Real.exp α ^ k) =
      ((lam : ℝ) / ((k : ℝ) / Real.exp 1) * ((a + b * (k : ℝ)) * Real.exp α)) ^ k := by
    rw [← div_pow, ← div_pow, ← mul_pow, ← mul_pow]
  rw [hcomb]
  congr 1
  rw [Real.exp_add]
  field_simp

private lemma add_mul_rpow_mul_exp_neg_le {a b c d x : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 ≤ d) (hx : 0 ≤ x) :
    (a + b * x) ^ d * Real.exp (-(c * x)) ≤ max ((b * d / c) ^ d) (a ^ d) := by
  rcases hd.eq_or_lt with rfl | hd_pos
  · simp only [Real.rpow_zero, one_mul, max_self]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  rcases hb.eq_or_lt with rfl | hb_pos
  · simp only [zero_mul, add_zero, zero_div]
    exact (mul_le_of_le_one_right (Real.rpow_nonneg ha.le d)
      (Real.exp_le_one_iff.mpr (by nlinarith))).trans (le_max_right _ _)
  have habx : 0 < a + b * x := by positivity
  have hbdc : 0 < b * d / c := by positivity
  by_cases hle : a ≤ b * d / c
  · suffices h : (a + b * x) ^ d * Real.exp (-(c * x)) ≤ (b * d / c) ^ d from
      h.trans (le_max_left _ _)
    have hlog := Real.log_le_sub_one_of_pos (div_pos habx hbdc)
    rw [Real.log_div habx.ne' hbdc.ne'] at hlog
    have hratio : (a + b * x) / (b * d / c) - 1 ≤ c * x / d := by
      have : (a + b * x) / (b * d / c) - 1 = (a - b * d / c) / (b * d / c) + c * x / d := by
        field_simp; ring
      linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hbdc.le]
    have hmul : d * Real.log (a + b * x) - c * x ≤ d * Real.log (b * d / c) := by
      have h' := mul_le_mul_of_nonneg_left (hlog.trans hratio) hd_pos.le
      rw [mul_div_cancel₀ _ hd_pos.ne'] at h'
      linarith
    calc (a + b * x) ^ d * Real.exp (-(c * x))
        = Real.exp (d * Real.log (a + b * x) - c * x) := by
          rw [Real.rpow_def_of_pos habx, ← Real.exp_add, mul_comm (Real.log _), sub_eq_add_neg]
      _ ≤ Real.exp (d * Real.log (b * d / c)) := Real.exp_le_exp.mpr hmul
      _ = (b * d / c) ^ d := by rw [Real.rpow_def_of_pos hbdc, mul_comm]
  · push Not at hle
    suffices h : (a + b * x) ^ d * Real.exp (-(c * x)) ≤ a ^ d from h.trans (le_max_right _ _)
    have hlog := Real.log_le_sub_one_of_pos (div_pos habx ha)
    rw [Real.log_div habx.ne' ha.ne'] at hlog
    have hratio : (a + b * x) / a - 1 ≤ c * x / d := by
      have h1 : (a + b * x) / a - 1 = b * x / a := by field_simp; ring
      have h2 : b * x / a ≤ b * x / (b * d / c) := by gcongr
      have h3 : b * x / (b * d / c) = c * x / d := by field_simp
      linarith
    have hmul : d * Real.log (a + b * x) - c * x ≤ d * Real.log a := by
      have h' := mul_le_mul_of_nonneg_left (hlog.trans hratio) hd_pos.le
      rw [mul_div_cancel₀ _ hd_pos.ne'] at h'
      linarith
    calc (a + b * x) ^ d * Real.exp (-(c * x))
        = Real.exp (d * Real.log (a + b * x) - c * x) := by
          rw [Real.rpow_def_of_pos habx, ← Real.exp_add, mul_comm (Real.log _), sub_eq_add_neg]
      _ ≤ Real.exp (d * Real.log a) := Real.exp_le_exp.mpr hmul
      _ = a ^ d := by rw [Real.rpow_def_of_pos ha, mul_comm]

/-! ### Quadratic exponential moments of Poisson variables (`lmm:exp_poisson`) -/

/-- Any truncated quadratic exponential `exp (α z² + β z) · 1_{ℓ ≤ z ≤ m}` has finite support and is
therefore integrable with respect to every Poisson measure. -/
theorem integrable_exp_quad_indicator_poissonMeasure (lam : ℝ≥0) (α β : ℝ) (ℓ m : ℕ) :
    Integrable
      (fun z : ℕ ↦ if ℓ ≤ z ∧ z ≤ m then Real.exp (α * (z : ℝ) ^ 2 + β * z) else 0)
      (poissonMeasure lam) := by
  rw [integrable_poissonMeasure_iff]
  refine summable_of_ne_finset_zero (s := Finset.Icc ℓ m) fun z hz ↦ ?_
  have hnot : ¬ (ℓ ≤ z ∧ z ≤ m) := by simpa [Finset.mem_Icc] using hz
  simp [hnot]

/-- Explicit finite-sum upper bound for the truncated quadratic exponential moment of a Poisson
random variable (quantitative core of `eq:z_ell_omega_1`). -/
theorem integral_exp_quad_indicator_poissonMeasure_le {lam : ℝ≥0} {α β : ℝ} {ℓ m : ℕ}
    (hβ : 0 ≤ β) (hm : 1 ≤ m)
    (hm_cond : α * (m : ℝ) + β + 2 - Real.log (m : ℝ) ≤ 0)
    (hℓ_cond : β ≤ Real.log (ℓ : ℝ) - 3) :
    ∫ z : ℕ, (if ℓ ≤ z ∧ z ≤ m then Real.exp (α * (z : ℝ) ^ 2 + β * z) else 0)
        ∂(poissonMeasure lam) ≤
      Real.exp (-(lam : ℝ)) * ∑ z ∈ Finset.Icc ℓ m, ((lam : ℝ) * Real.exp (-1)) ^ z := by
  rw [integral_poissonMeasure]
  simp only [smul_eq_mul]
  rw [tsum_eq_sum (s := Finset.Icc ℓ m) fun z hz ↦ by
    have hnot : ¬ (ℓ ≤ z ∧ z ≤ m) := by simpa [Finset.mem_Icc] using hz
    simp [hnot]]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz ↦ ?_
  have hz' : ℓ ≤ z ∧ z ≤ m := Finset.mem_Icc.mp hz
  simp only [hz', and_self, ↓reduceIte]
  have hlogℓ : 3 ≤ Real.log (ℓ : ℝ) := by linarith
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by
    by_contra hle
    have h0 : (ℓ : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg ℓ)
    rw [h0, Real.log_zero] at hlogℓ
    linarith
  have hz_pos : (0 : ℝ) < (z : ℝ) := lt_of_lt_of_le hℓ_pos (by exact_mod_cast hz'.1)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hzm : (z : ℝ) ≤ (m : ℝ) := by exact_mod_cast hz'.2
  have hlogz : β + 3 ≤ Real.log (z : ℝ) :=
    by linarith [Real.log_le_log hℓ_pos (show (ℓ : ℝ) ≤ z by exact_mod_cast hz'.1)]
  have hquad : α * (z : ℝ) + β + 2 - Real.log (z : ℝ) ≤ 0 := by
    have hlog_ratio := Real.log_le_sub_one_of_pos (div_pos hm_pos hz_pos)
    rw [Real.log_div hm_pos.ne' hz_pos.ne'] at hlog_ratio
    have h1 : (z : ℝ) * (Real.log (m : ℝ) - Real.log (z : ℝ)) ≤ (m : ℝ) - (z : ℝ) := by
      have h' := mul_le_mul_of_nonneg_left hlog_ratio hz_pos.le
      rw [mul_sub ((z : ℝ)) ((m : ℝ) / (z : ℝ)), mul_div_cancel₀ _ hz_pos.ne', mul_one] at h'
      exact h'
    nlinarith
  have hfac := pow_div_exp_le_factorial z
  have hexp_z : ((z : ℝ) / Real.exp 1) ^ z = Real.exp ((z : ℝ) * Real.log (z : ℝ) - (z : ℝ)) := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one, ← Real.rpow_natCast (z : ℝ),
      Real.rpow_def_of_pos hz_pos, ← Real.exp_sub, mul_comm (Real.log _)]
  calc Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ z / (z ! : ℝ) *
          Real.exp (α * (z : ℝ) ^ 2 + β * z)
      ≤ Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ z / ((z : ℝ) / Real.exp 1) ^ z *
          Real.exp (α * (z : ℝ) ^ 2 + β * z) := by gcongr
    _ = Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ z *
          Real.exp (α * (z : ℝ) ^ 2 + β * z - (z : ℝ) * Real.log (z : ℝ) + (z : ℝ)) := by
        rw [hexp_z, div_eq_mul_inv, mul_assoc (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ z),
          ← Real.exp_neg, ← Real.exp_add]
        congr 2
        ring
    _ ≤ Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ z * Real.exp (-(z : ℝ)) := by gcongr; nlinarith
    _ = Real.exp (-(lam : ℝ)) * ((lam : ℝ) * Real.exp (-1)) ^ z := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_neg, mul_one, mul_assoc]

/-- Geometric-tail upper bound for the truncated quadratic exponential moment of a Poisson random
variable with rate `lam ≤ 1` (non-asymptotic form of `eq:z_ell_omega_1`). -/
theorem integral_exp_quad_indicator_poissonMeasure_le_geom {lam : ℝ≥0} {α β : ℝ} {ℓ m : ℕ}
    (hlam : lam ≤ 1) (hβ : 0 ≤ β) (hm : 1 ≤ m)
    (hm_cond : α * (m : ℝ) + β + 2 - Real.log (m : ℝ) ≤ 0)
    (hℓ_cond : β ≤ Real.log (ℓ : ℝ) - 3) :
    ∫ z : ℕ, (if ℓ ≤ z ∧ z ≤ m then Real.exp (α * (z : ℝ) ^ 2 + β * z) else 0)
        ∂(poissonMeasure lam) ≤
      (Real.exp (-1 : ℝ)) ^ ℓ / (1 - Real.exp (-1 : ℝ)) := by
  refine (integral_exp_quad_indicator_poissonMeasure_le hβ hm hm_cond hℓ_cond).trans ?_
  have hlam' : (lam : ℝ) ≤ 1 := by exact_mod_cast hlam
  have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hsum_le : ∑ z ∈ Finset.Icc ℓ m, ((lam : ℝ) * Real.exp (-1)) ^ z ≤
      ∑ z ∈ Finset.Icc ℓ m, (Real.exp (-1 : ℝ)) ^ z :=
    Finset.sum_le_sum fun z _ ↦ by gcongr; nlinarith [Real.exp_pos (-1 : ℝ)]
  have hgeom : ∑ z ∈ Finset.Icc ℓ m, (Real.exp (-1 : ℝ)) ^ z ≤
      (Real.exp (-1 : ℝ)) ^ ℓ / (1 - Real.exp (-1 : ℝ)) := by
    have hhas : HasSum (fun k : ℕ ↦ (Real.exp (-1 : ℝ)) ^ (ℓ + k))
        ((Real.exp (-1 : ℝ)) ^ ℓ / (1 - Real.exp (-1 : ℝ))) := by
      have h0 := hasSum_geometric_of_lt_one (Real.exp_pos (-1 : ℝ)).le hexp_lt
      simpa [pow_add, div_eq_mul_inv] using h0.mul_left ((Real.exp (-1 : ℝ)) ^ ℓ)
    have hIcc : Finset.Icc ℓ m = Finset.Ico ℓ (m + 1) := by ext x; simp
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
    exact sum_le_hasSum _ (fun k _ ↦ by positivity) hhas
  calc Real.exp (-(lam : ℝ)) * ∑ z ∈ Finset.Icc ℓ m, ((lam : ℝ) * Real.exp (-1)) ^ z
      ≤ 1 * ∑ z ∈ Finset.Icc ℓ m, (Real.exp (-1 : ℝ)) ^ z := by
        gcongr
        exact Real.exp_le_one_iff.mpr (by linarith [lam.coe_nonneg])
    _ = ∑ z ∈ Finset.Icc ℓ m, (Real.exp (-1 : ℝ)) ^ z := one_mul _
    _ ≤ (Real.exp (-1 : ℝ)) ^ ℓ / (1 - Real.exp (-1 : ℝ)) := hgeom

/-- Asymptotic tail vanishing for the truncated quadratic exponential moment of Poisson variables
with rates `lam n ≤ 1` (`eq:z_ell_omega_1` of `lmm:exp_poisson`). -/
theorem tendsto_integral_exp_quad_indicator_poissonMeasure_zero
    {α β : ℕ → ℝ} {lam : ℕ → ℝ≥0} {ℓ m : ℕ → ℕ}
    (hlam : ∀ᶠ n in atTop, lam n ≤ 1)
    (hβ : ∀ᶠ n in atTop, 0 ≤ β n)
    (hℓ : Tendsto ℓ atTop atTop)
    (hm : Tendsto m atTop atTop)
    (hm_cond : ∀ᶠ n in atTop, α n * (m n : ℝ) + β n + 2 - Real.log (m n : ℝ) ≤ 0)
    (hℓ_cond : ∀ᶠ n in atTop, β n ≤ Real.log (ℓ n : ℝ) - 3) :
    Tendsto
      (fun n ↦ ∫ z : ℕ,
        (if ℓ n ≤ z ∧ z ≤ m n then Real.exp (α n * (z : ℝ) ^ 2 + β n * z) else 0)
        ∂(poissonMeasure (lam n)))
      atTop (𝓝 0) := by
  have hupper : Tendsto (fun n ↦ (Real.exp (-1 : ℝ)) ^ (ℓ n) / (1 - Real.exp (-1 : ℝ)))
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ (Real.exp (-1 : ℝ)) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by norm_num))
    simpa [zero_div] using (hpow.comp hℓ).div_const (1 - Real.exp (-1 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · refine Eventually.of_forall fun n ↦ integral_nonneg fun z ↦ ?_
    split_ifs <;> positivity
  · filter_upwards [hlam, hβ, hm.eventually_ge_atTop 1, hm_cond, hℓ_cond] with
      n hlamn hβn hmn hmcn hℓcn
    exact integral_exp_quad_indicator_poissonMeasure_le_geom hlamn hβn hmn hmcn hℓcn

/-- Asymptotic convergence to `1` for the lower-truncated quadratic exponential moment of Poisson
variables with rates `lam n ≤ 1` (`eq:z_ell_0` of `lmm:exp_poisson`). -/
theorem tendsto_integral_exp_quad_indicator_poissonMeasure_one
    {α β : ℕ → ℝ} {lam : ℕ → ℝ≥0} {m : ℕ → ℕ}
    (hlam : ∀ᶠ n in atTop, lam n ≤ 1) (hα : ∀ᶠ n in atTop, 0 ≤ α n)
    (hβ : ∀ᶠ n in atTop, 0 ≤ β n) (hm : Tendsto m atTop atTop)
    (hm_cond : ∀ᶠ n in atTop, α n * (m n : ℝ) + β n + 2 - Real.log (m n : ℝ) ≤ 0)
    (hβ_zero : Tendsto β atTop (𝓝 0)) :
    Tendsto
      (fun n ↦ ∫ z : ℕ, (if z ≤ m n then Real.exp (α n * (z : ℝ) ^ 2 + β n * z) else 0)
        ∂(poissonMeasure (lam n)))
      atTop (𝓝 1) := by
  have hα_zero : Tendsto α atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun n ↦ Real.log (m n : ℝ) / (m n : ℝ)) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop.comp hm)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog_div hα ?_
    filter_upwards [hβ, hm.eventually_ge_atTop 1, hm_cond] with n hβn hmn hmcn
    rw [le_div_iff₀ (by exact_mod_cast hmn : (0 : ℝ) < m n)]; linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsum_inv_fac : Summable (fun k : ℕ ↦ (1 : ℝ) / (k ! : ℝ)) := by
    simpa using Real.summable_pow_div_factorial 1
  have htail_zero : Tendsto (fun t : ℕ ↦ ∑' k : ℕ, (1 : ℝ) / ((k + (t + 1)) ! : ℝ))
      atTop (𝓝 0) :=
    ((tendsto_sum_nat_add (fun k : ℕ ↦ (1 : ℝ) / (k ! : ℝ))).comp (tendsto_add_atTop_nat 1)).congr
      fun _ ↦ tsum_congr fun _ ↦ by simp
  have hgeom_zero : Tendsto (fun t : ℕ ↦ (Real.exp (-1 : ℝ)) ^ (t + 1) / (1 - Real.exp (-1 : ℝ)))
      atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-1 : ℝ)).le
      (Real.exp_lt_one_iff.mpr (by norm_num))
    simpa [zero_div] using (hpow.comp (tendsto_add_atTop_nat 1)).div_const (1 - Real.exp (-1 : ℝ))
  have hlog_top : Tendsto (fun t : ℕ ↦ Real.log ((t + 1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  obtain ⟨t, ht_tail, ht_geom, ht_log⟩ :
      ∃ t : ℕ, ∑' k : ℕ, (1 : ℝ) / ((k + (t + 1)) ! : ℝ) < ε ∧
        (Real.exp (-1 : ℝ)) ^ (t + 1) / (1 - Real.exp (-1 : ℝ)) < ε / 2 ∧
        (4 : ℝ) ≤ Real.log ((t + 1 : ℕ) : ℝ) :=
    ((htail_zero.eventually (gt_mem_nhds hε)).and
      ((hgeom_zero.eventually (gt_mem_nhds (half_pos hε))).and
        (hlog_top.eventually_ge_atTop 4))).exists
  have hexp_small : ∀ᶠ n in atTop, Real.exp (α n * (t : ℝ) ^ 2 + β n * (t : ℝ)) < 1 + ε / 2 := by
    have h0 : Tendsto (fun n ↦ α n * (t : ℝ) ^ 2 + β n * (t : ℝ)) atTop (𝓝 0) := by
      simpa using (hα_zero.mul_const ((t : ℝ) ^ 2)).add (hβ_zero.mul_const (t : ℝ))
    have hlim : Tendsto (fun n ↦ Real.exp (α n * (t : ℝ) ^ 2 + β n * (t : ℝ))) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h0
    exact hlim.eventually (gt_mem_nhds (by linarith))
  refine eventually_atTop.mp ?_
  filter_upwards [hlam, hα, hβ, hm.eventually_ge_atTop (t + 1), hm_cond,
    hβ_zero.eventually (ge_mem_nhds zero_lt_one), hexp_small] with
    n hlamn hαn hβn hmn hmcn hβ1 hexpn
  rw [Real.dist_eq, abs_lt]
  set p : ℕ → ℝ := fun z ↦ Real.exp (-(lam n : ℝ)) * (lam n : ℝ) ^ z / (z ! : ℝ)
  set g : ℕ → ℝ := fun z ↦ Real.exp (α n * (z : ℝ) ^ 2 + β n * z)
  have hp_nonneg : ∀ z, 0 ≤ p z := fun z ↦ by positivity
  have hp_le : ∀ z, p z ≤ 1 / (z ! : ℝ) := fun z ↦ by
    have hpow : (lam n : ℝ) ^ z ≤ 1 := pow_le_one₀ (lam n).coe_nonneg (by exact_mod_cast hlamn)
    have hexp : Real.exp (-(lam n : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [(lam n).coe_nonneg])
    exact div_le_div_of_nonneg_right
      ((mul_le_mul hexp hpow (by positivity) zero_le_one).trans_eq (mul_one 1)) (by positivity)
  have hsum_p : HasSum p 1 := hasSum_one_poissonMeasure (lam n)
  have hint_eq : ∫ z : ℕ, (if z ≤ m n then g z else 0) ∂(poissonMeasure (lam n)) =
      ∑ z ∈ Finset.range (m n + 1), p z * g z := by
    rw [integral_poissonMeasure]; simp only [smul_eq_mul]
    rw [tsum_eq_sum (s := Finset.range (m n + 1)) fun z hz ↦ by
      simp [show ¬ z ≤ m n by simpa [Finset.mem_range, Nat.lt_succ_iff] using hz]]
    exact Finset.sum_congr rfl fun z hz ↦ by
      simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hz), p, g]
  have hsplit : ∑ z ∈ Finset.range (m n + 1), p z * g z =
      ∑ z ∈ Finset.range (t + 1), p z * g z + ∑ z ∈ Finset.Icc (t + 1) (m n), p z * g z := by
    have hIcc : Finset.Icc (t + 1) (m n) = Finset.Ico (t + 1) (m n + 1) := by ext x; simp
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico, hIcc]
    exact (Finset.sum_Ico_consecutive _ (Nat.zero_le (t + 1)) (by omega)).symm
  have htail_p : 1 - ∑ z ∈ Finset.range (t + 1), p z ≤
      ∑' k : ℕ, (1 : ℝ) / ((k + (t + 1)) ! : ℝ) := by
    have hsub := hsum_p.tsum_eq
    rw [← hsum_p.summable.sum_add_tsum_nat_add (t + 1)] at hsub
    rw [show 1 - ∑ z ∈ Finset.range (t + 1), p z = ∑' k : ℕ, p (k + (t + 1)) by linarith]
    exact Summable.tsum_le_tsum (fun k ↦ hp_le (k + (t + 1)))
      ((summable_nat_add_iff (t + 1)).mpr hsum_p.summable)
      ((summable_nat_add_iff (t + 1)).mpr hsum_inv_fac)
  constructor
  · have h1 : ∑ z ∈ Finset.range (t + 1), p z ≤ ∑ z ∈ Finset.range (t + 1), p z * g z :=
      Finset.sum_le_sum fun z _ ↦ by
        have hg1 : 1 ≤ g z := Real.one_le_exp (by positivity)
        nlinarith [hp_nonneg z]
    have h2 : 0 ≤ ∑ z ∈ Finset.Icc (t + 1) (m n), p z * g z :=
      Finset.sum_nonneg fun z _ ↦ mul_nonneg (hp_nonneg z) (Real.exp_pos _).le
    rw [hint_eq, hsplit]; linarith
  · have hhead : ∑ z ∈ Finset.range (t + 1), p z * g z ≤
        Real.exp (α n * (t : ℝ) ^ 2 + β n * (t : ℝ)) := by
      have h1 : ∑ z ∈ Finset.range (t + 1), p z * g z ≤
          (∑ z ∈ Finset.range (t + 1), p z) * Real.exp (α n * (t : ℝ) ^ 2 + β n * (t : ℝ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr ?_) (hp_nonneg z)
        have hzt : (z : ℝ) ≤ (t : ℝ) := by
          exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)
        gcongr
      have hsum_le1 := sum_le_hasSum (Finset.range (t + 1)) (fun z _ ↦ hp_nonneg z) hsum_p
      nlinarith [Real.exp_pos (α n * (t : ℝ) ^ 2 + β n * (t : ℝ))]
    have htail_bound : ∑ z ∈ Finset.Icc (t + 1) (m n), p z * g z ≤
        (Real.exp (-1 : ℝ)) ^ (t + 1) / (1 - Real.exp (-1 : ℝ)) := by
      have htail_eq : ∑ z ∈ Finset.Icc (t + 1) (m n), p z * g z =
          ∫ z : ℕ, (if t + 1 ≤ z ∧ z ≤ m n then g z else 0) ∂(poissonMeasure (lam n)) := by
        rw [integral_poissonMeasure]; simp only [smul_eq_mul]
        rw [tsum_eq_sum (s := Finset.Icc (t + 1) (m n)) fun z hz ↦ by
          simp only [show ¬ (t + 1 ≤ z ∧ z ≤ m n) by simpa [Finset.mem_Icc] using hz,
            ↓reduceIte, mul_zero]]
        exact Finset.sum_congr rfl fun z hz ↦ by
          simp only [Finset.mem_Icc.mp hz, and_self, ↓reduceIte, p]
      rw [htail_eq]
      exact integral_exp_quad_indicator_poissonMeasure_le_geom hlamn hβn (by omega) hmcn
        (by linarith)
    rw [hint_eq, hsplit]; linarith

/-! ### Elementary Poisson power-exponential moments (`lmm:fact`) -/

private lemma poisson_rpow_term_le_mul_pow {lam : ℝ≥0} {a b c d α q : ℝ} {k : ℕ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 ≤ d) (hk : 1 ≤ k)
    (hbase : a * (lam : ℝ) * Real.exp (α + 1) / (k : ℝ) + b * Real.exp (α + 1) * (lam : ℝ) ≤ q) :
    Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / (k ! : ℝ) *
      ((a + b * (k : ℝ)) ^ ((k : ℝ) + d) * Real.exp (α * (k : ℝ))) ≤
    Real.exp (-(lam : ℝ)) * max ((b * d / c) ^ d) (a ^ d) * (q * Real.exp c) ^ k := by
  have habk : 0 < a + b * (k : ℝ) := by positivity
  have hpow := poisson_pow_term_le (lam := lam) (a := a) (b := b) (α := α) (k := k) ha.le hb hk
  have h1 : Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / (k ! : ℝ) *
      ((a + b * (k : ℝ)) ^ ((k : ℝ) + d) * Real.exp (α * (k : ℝ))) ≤
      Real.exp (-(lam : ℝ)) * q ^ k * (a + b * (k : ℝ)) ^ d := by
    rw [Real.rpow_add habk, Real.rpow_natCast]
    calc Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / (k ! : ℝ) *
            ((a + b * (k : ℝ)) ^ k * (a + b * (k : ℝ)) ^ d * Real.exp (α * (k : ℝ)))
        = Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / (k ! : ℝ) *
            ((a + b * (k : ℝ)) ^ k * Real.exp (α * (k : ℝ))) * (a + b * (k : ℝ)) ^ d := by ring
      _ ≤ Real.exp (-(lam : ℝ)) *
            (a * (lam : ℝ) * Real.exp (α + 1) / (k : ℝ) +
              b * Real.exp (α + 1) * (lam : ℝ)) ^ k * (a + b * (k : ℝ)) ^ d :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ ≤ Real.exp (-(lam : ℝ)) * q ^ k * (a + b * (k : ℝ)) ^ d := by gcongr
  have hmax := add_mul_rpow_mul_exp_neg_le ha hb hc hd (Nat.cast_nonneg k)
  have hsplit : q ^ k * (a + b * (k : ℝ)) ^ d =
      (q * Real.exp c) ^ k * ((a + b * (k : ℝ)) ^ d * Real.exp (-(c * (k : ℝ)))) := by
    rw [mul_pow, ← Real.exp_nat_mul, mul_comm (k : ℝ) c]
    calc q ^ k * (a + b * (k : ℝ)) ^ d
        = q ^ k * (a + b * (k : ℝ)) ^ d *
            (Real.exp (c * (k : ℝ)) * Real.exp (-(c * (k : ℝ)))) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ = q ^ k * Real.exp (c * (k : ℝ)) * ((a + b * (k : ℝ)) ^ d * Real.exp (-(c * (k : ℝ)))) := by
          ring
  refine h1.trans ?_
  calc Real.exp (-(lam : ℝ)) * q ^ k * (a + b * (k : ℝ)) ^ d
      = Real.exp (-(lam : ℝ)) *
          ((q * Real.exp c) ^ k * ((a + b * (k : ℝ)) ^ d * Real.exp (-(c * (k : ℝ))))) := by
        rw [mul_assoc, hsplit]
    _ ≤ Real.exp (-(lam : ℝ)) * ((q * Real.exp c) ^ k * max ((b * d / c) ^ d) (a ^ d)) := by
        gcongr
        exact pow_nonneg (mul_nonneg (le_trans (by positivity) hbase) (Real.exp_pos _).le) k
    _ = Real.exp (-(lam : ℝ)) * max ((b * d / c) ^ d) (a ^ d) * (q * Real.exp c) ^ k := by ring

/-- Integrability of `(a + b X)^{X + d} exp(α X)` under `Pois(λ)` whenever
`b exp(α + 1) λ < 1`. -/
theorem integrable_add_mul_rpow_mul_exp_poissonMeasure {lam : ℝ≥0} {a b d α : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hcond : b * Real.exp (α + 1) * (lam : ℝ) < 1) :
    Integrable (fun k : ℕ ↦ (a + b * (k : ℝ)) ^ ((k : ℝ) + d) * Real.exp (α * (k : ℝ)))
      (poissonMeasure lam) := by
  rw [integrable_poissonMeasure_iff]
  let ρ : ℝ := b * Real.exp (α + 1) * (lam : ℝ)
  have hρ_nn : 0 ≤ ρ := by positivity
  let q : ℝ := (1 + ρ) / 2
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hq_lt : q < 1 := by dsimp [q, ρ]; linarith
  let r : ℝ := (1 + q) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  let c : ℝ := Real.log (r / q)
  have hc_pos : 0 < c := Real.log_pos ((one_lt_div hq_pos).mpr (by dsimp [r]; linarith))
  have hq_exp : q * Real.exp c = r := by rw [Real.exp_log (div_pos hr_pos hq_pos)]; field_simp
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * a * (lam : ℝ) * Real.exp (α + 1) / (1 - ρ))
  rw [← summable_nat_add_iff (K + 1)]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left
      (Real.exp (-(lam : ℝ)) * max ((b * d / c) ^ d) (a ^ d) * r ^ (K + 1)))
  let k : ℕ := n + (K + 1)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  have hbase : a * (lam : ℝ) * Real.exp (α + 1) / (k : ℝ) + ρ ≤ q := by
    have h2 := (div_lt_iff₀ (show 0 < 1 - ρ by dsimp [ρ]; linarith)).mp
      (hK.trans (by exact_mod_cast (show K < k by omega) : (K : ℝ) < k))
    have h1 : a * (lam : ℝ) * Real.exp (α + 1) / (k : ℝ) ≤ (1 - ρ) / 2 :=
      (div_le_iff₀ hk_pos).mpr (by linarith)
    dsimp [q]; linarith
  refine (poisson_rpow_term_le_mul_pow ha hb hc_pos hd (by dsimp [k]; omega) hbase).trans_eq ?_
  rw [hq_exp]; dsimp [k]; rw [pow_add]; ring

/-- Integrability of `(a + b X)^X exp(α X)` under `Pois(λ)` whenever `b exp(α + 1) λ < 1`. -/
theorem integrable_add_mul_pow_mul_exp_poissonMeasure {lam : ℝ≥0} {a b α : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hcond : b * Real.exp (α + 1) * (lam : ℝ) < 1) :
    Integrable (fun k : ℕ ↦ (a + b * (k : ℝ)) ^ k * Real.exp (α * (k : ℝ)))
      (poissonMeasure lam) := by
  have hdom := integrable_add_mul_rpow_mul_exp_poissonMeasure (lam := lam) (a := a + 1) (b := b)
    (d := 0) (α := α) (by linarith) hb le_rfl hcond
  refine hdom.mono' AEStronglyMeasurable.of_discrete (Eventually.of_forall fun k ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [add_zero, Real.rpow_natCast]
  gcongr; linarith

/-- Elementary Poisson power-exponential bound (`eq:lmm_fact_1` of `lmm:fact`, generalized to
`0 ≤ d` and `0 ≤ b`). -/
theorem integral_add_mul_rpow_mul_exp_poissonMeasure_le {lam : ℝ≥0} {a b d α : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hcond : b * Real.exp (α + 1) * (lam : ℝ) < 1 / 4) :
    ∫ k : ℕ, (a + b * (k : ℝ)) ^ ((k : ℝ) + d) * Real.exp (α * (k : ℝ)) ∂(poissonMeasure lam) ≤
      a ^ d * (1 + 2 * b * Real.exp (α + 1) * (lam : ℝ)) ^ d *
        Real.exp ((lam : ℝ) *
          (a * Real.exp α * (1 + 2 * b * Real.exp (α + 1) * (lam : ℝ)) - 1)) +
      27 * Real.exp (-(lam : ℝ)) * max ((4 * b * d) ^ d) (a ^ d) := by
  by_cases hlam0 : (lam : ℝ) = 0
  · have hlam_eq : lam = 0 := NNReal.coe_eq_zero.mp hlam0
    subst hlam_eq
    rw [TauCeti.Probability.poissonMeasure_zero, integral_dirac]
    simp only [Nat.cast_zero, mul_zero, add_zero, zero_add, zero_mul, NNReal.coe_zero, neg_zero,
      Real.exp_zero, Real.one_rpow, mul_one]
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 27)
      (le_trans (Real.rpow_nonneg ha.le d) (le_max_right ((4 * b * d) ^ d) (a ^ d)))]
  have hlam_pos : 0 < (lam : ℝ) := lt_of_le_of_ne lam.coe_nonneg (Ne.symm hlam0)
  have hint := integrable_add_mul_rpow_mul_exp_poissonMeasure ha hb hd (hcond.trans (by norm_num))
  rw [integral_poissonMeasure]; simp only [smul_eq_mul]
  let γ : ℝ := 2 * Real.exp (α + 1) * a
  have hγ_pos : 0 < γ := by positivity
  let f : ℕ → ℝ := fun k ↦
    Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / (k ! : ℝ) *
      ((a + b * (k : ℝ)) ^ ((k : ℝ) + d) * Real.exp (α * (k : ℝ)))
  have hf_sum : Summable f := (integrable_poissonMeasure_iff.mp hint).congr fun k ↦ by
    dsimp [f]; rw [abs_of_nonneg (by positivity)]
  let N : ℕ := ⌈γ * (lam : ℝ)⌉₊
  have hN_pos : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hγ_pos hlam_pos)).ne'
  rw [← hf_sum.sum_add_tsum_nat_add N]
  gcongr
  · let c1 : ℝ := a + b * γ * (lam : ℝ)
    have hc1_eq : c1 = a * (1 + 2 * b * Real.exp (α + 1) * (lam : ℝ)) := by dsimp [c1, γ]; ring
    have hc1_pos : 0 < c1 := by positivity
    have hterm : ∀ k ∈ Finset.range N,
        f k ≤ c1 ^ d * (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / (k ! : ℝ) *
          (c1 * Real.exp α) ^ k) := by
      intro k hk
      have hk_lt : (k : ℝ) < γ * (lam : ℝ) := Nat.lt_ceil.mp (Finset.mem_range.mp hk)
      have habk_le : a + b * (k : ℝ) ≤ c1 := by dsimp [c1]; nlinarith
      have hrpow_le : (a + b * (k : ℝ)) ^ ((k : ℝ) + d) ≤ c1 ^ d * c1 ^ k :=
        (Real.rpow_le_rpow (by positivity) habk_le (by positivity)).trans_eq
          (by rw [Real.rpow_add hc1_pos, Real.rpow_natCast, mul_comm])
      dsimp [f]
      rw [show Real.exp (α * (k : ℝ)) = (Real.exp α) ^ k by rw [← Real.exp_nat_mul, mul_comm],
        mul_pow]
      calc Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / (k ! : ℝ) *
              ((a + b * (k : ℝ)) ^ ((k : ℝ) + d) * (Real.exp α) ^ k)
          ≤ Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / (k ! : ℝ) *
              (c1 ^ d * c1 ^ k * (Real.exp α) ^ k) := by gcongr
        _ = c1 ^ d * (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / (k ! : ℝ) *
              (c1 ^ k * (Real.exp α) ^ k)) := by ring
    have hhas := (TauCeti.Probability.hasSum_pow_poissonMeasure lam (c1 * Real.exp α)).mul_left
      (c1 ^ d)
    refine ((Finset.sum_le_sum hterm).trans
      (sum_le_hasSum _ (fun _ _ ↦ by positivity) hhas)).trans_eq ?_
    rw [hc1_eq, Real.mul_rpow ha.le (by positivity)]; congr 2; ring
  · let r : ℝ := (3 / 4 : ℝ) * Real.exp (1 / 4 : ℝ)
    have hr_pos : 0 < r := by positivity
    have hr_lt : r < 27 / 28 := by dsimp [r]; linarith [exp_quarter_lt]
    have hr_lt1 : r < 1 := hr_lt.trans (by norm_num)
    let M : ℝ := max ((4 * b * d) ^ d) (a ^ d)
    have hM_nn : 0 ≤ M := le_trans (Real.rpow_nonneg ha.le d) (le_max_right _ _)
    have hbound : ∀ n : ℕ, f (n + N) ≤ Real.exp (-(lam : ℝ)) * M * r ^ (n + 1) := by
      intro n
      let k : ℕ := n + N
      have hk_ge : γ * (lam : ℝ) ≤ (k : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (show N ≤ k by omega))
      have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (mul_pos hγ_pos hlam_pos) hk_ge
      have hbase : a * (lam : ℝ) * Real.exp (α + 1) / (k : ℝ) +
          b * Real.exp (α + 1) * (lam : ℝ) ≤ 3 / 4 := by
        have h1 : a * (lam : ℝ) * Real.exp (α + 1) / (k : ℝ) ≤ 1 / 2 :=
          (div_le_iff₀ hk_pos).mpr (by dsimp [γ] at hk_ge; linarith)
        linarith
      have hstep := poisson_rpow_term_le_mul_pow ha hb (c := 1 / 4) (by norm_num) hd
        (by dsimp [k]; omega) hbase
      have hM_eq : max ((b * d / (1 / 4 : ℝ)) ^ d) (a ^ d) = M := by
        dsimp [M]; congr 2; ring
      rw [hM_eq] at hstep
      have hr_pow : r ^ k ≤ r ^ (n + 1) := pow_le_pow_of_le_one hr_pos.le hr_lt1.le (by omega)
      exact hstep.trans (by gcongr)
    have hgeom : HasSum (fun n : ℕ ↦ Real.exp (-(lam : ℝ)) * M * r ^ (n + 1))
        (Real.exp (-(lam : ℝ)) * M * (r / (1 - r))) := by
      have h0 : HasSum (fun n : ℕ ↦ r ^ (n + 1)) (r / (1 - r)) := by
        simpa [pow_succ', div_eq_mul_inv] using
          (hasSum_geometric_of_lt_one hr_pos.le hr_lt1).mul_left r
      exact h0.mul_left (Real.exp (-(lam : ℝ)) * M)
    have h27 : r / (1 - r) ≤ 27 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    calc ∑' n : ℕ, f (n + N)
        ≤ Real.exp (-(lam : ℝ)) * M * (r / (1 - r)) := by
          rw [← hgeom.tsum_eq]
          exact Summable.tsum_le_tsum hbound ((summable_nat_add_iff N).mpr hf_sum) hgeom.summable
      _ ≤ Real.exp (-(lam : ℝ)) * M * 27 := by gcongr
      _ = 27 * Real.exp (-(lam : ℝ)) * M := by ring

/-- Natural-number exponent specialization of `integral_add_mul_rpow_mul_exp_poissonMeasure_le`
(`eq:lmm_fact_1` with `d : ℕ`). -/
theorem integral_add_mul_pow_add_mul_exp_poissonMeasure_le {lam : ℝ≥0} {a b α : ℝ} {d : ℕ}
    (ha : 0 < a) (hb : 0 ≤ b) (hcond : b * Real.exp (α + 1) * (lam : ℝ) < 1 / 4) :
    ∫ k : ℕ, (a + b * (k : ℝ)) ^ (k + d) * Real.exp (α * (k : ℝ)) ∂(poissonMeasure lam) ≤
      a ^ d * (1 + 2 * b * Real.exp (α + 1) * (lam : ℝ)) ^ d *
        Real.exp ((lam : ℝ) *
          (a * Real.exp α * (1 + 2 * b * Real.exp (α + 1) * (lam : ℝ)) - 1)) +
      27 * Real.exp (-(lam : ℝ)) * max ((4 * b * (d : ℝ)) ^ d) (a ^ d) := by
  simpa only [← Nat.cast_add, Real.rpow_natCast] using
    integral_add_mul_rpow_mul_exp_poissonMeasure_le (lam := lam) (d := (d : ℝ)) ha hb
      (Nat.cast_nonneg d) hcond

/-- Quantitative upper bound for `E[(a + b X)^X exp(α X)]` under `Pois(λ)` whenever
`b exp(α + 1) λ < 1` (explicit form of `eq:lmm_fact_2`). -/
theorem integral_add_mul_pow_mul_exp_poissonMeasure_le_of_lt_one {lam : ℝ≥0} {a b α : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hcond : b * Real.exp (α + 1) * (lam : ℝ) < 1) :
    let ρ := b * Real.exp (α + 1) * (lam : ℝ)
    let q := (1 + ρ) / 2
    let K := ⌈2 * a * (lam : ℝ) * Real.exp (α + 1) / (1 - ρ)⌉₊
    ∫ k : ℕ, (a + b * (k : ℝ)) ^ k * Real.exp (α * (k : ℝ)) ∂(poissonMeasure lam) ≤
      (∑ k ∈ Finset.range (K + 1),
        Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / (k ! : ℝ) *
          ((a + b * (k : ℝ)) ^ k * Real.exp (α * (k : ℝ)))) +
      Real.exp (-(lam : ℝ)) * q ^ (K + 1) / (1 - q) := by
  intro ρ q K
  have hρ_nn : 0 ≤ ρ := by positivity
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hq_lt : q < 1 := by dsimp [q, ρ]; linarith
  have hint := integrable_add_mul_pow_mul_exp_poissonMeasure ha hb hcond
  rw [integral_poissonMeasure]; simp only [smul_eq_mul]
  let f : ℕ → ℝ := fun k ↦
    Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / (k ! : ℝ) *
      ((a + b * (k : ℝ)) ^ k * Real.exp (α * (k : ℝ)))
  have hf_sum : Summable f := (integrable_poissonMeasure_iff.mp hint).congr fun k ↦ by
    dsimp [f]; rw [abs_of_nonneg (by positivity)]
  rw [← hf_sum.sum_add_tsum_nat_add (K + 1)]
  gcongr
  have hbound : ∀ n : ℕ, f (n + (K + 1)) ≤ Real.exp (-(lam : ℝ)) * q ^ (n + (K + 1)) := by
    intro n
    let k : ℕ := n + (K + 1)
    have hK_le : 2 * a * (lam : ℝ) * Real.exp (α + 1) / (1 - ρ) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show K ≤ k by omega))
    have h2 := (div_le_iff₀ (show 0 < 1 - ρ by dsimp [ρ]; linarith)).mp hK_le
    have hbase : a * (lam : ℝ) * Real.exp (α + 1) / (k : ℝ) + ρ ≤ q := by
      have h1 : a * (lam : ℝ) * Real.exp (α + 1) / (k : ℝ) ≤ (1 - ρ) / 2 :=
        (div_le_iff₀ (by positivity : (0 : ℝ) < k)).mpr (by linarith)
      dsimp [q]; linarith
    exact (poisson_pow_term_le ha hb (by omega)).trans (by gcongr)
  have hgeom : HasSum (fun n : ℕ ↦ Real.exp (-(lam : ℝ)) * q ^ (n + (K + 1)))
      (Real.exp (-(lam : ℝ)) * q ^ (K + 1) / (1 - q)) := by
    convert (hasSum_geometric_of_lt_one hq_pos.le hq_lt).mul_left
      (Real.exp (-(lam : ℝ)) * q ^ (K + 1)) using 1
    · ext n; rw [pow_add]; ring
    · ring
  rw [← hgeom.tsum_eq]
  exact Summable.tsum_le_tsum hbound ((summable_nat_add_iff (K + 1)).mpr hf_sum) hgeom.summable

/-- Uniform `O(1)` bound for `E[(a_n + b_n X)^X exp(α_n X)]` under a fixed Poisson law `Pois(λ)`
when `a_n ≤ A`, `b_n ≤ B`, `α_n ≤ α₀` with `B exp(α₀ + 1) λ < 1` (`eq:lmm_fact_2` of
`lmm:fact`). -/
theorem isBigO_integral_add_mul_pow_mul_exp_poissonMeasure {lam : ℝ≥0} {A B α₀ : ℝ}
    {a b α : ℕ → ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcond : B * Real.exp (α₀ + 1) * (lam : ℝ) < 1)
    (ha : ∀ᶠ n in atTop, 0 ≤ a n ∧ a n ≤ A) (hb : ∀ᶠ n in atTop, 0 ≤ b n ∧ b n ≤ B)
    (hα : ∀ᶠ n in atTop, α n ≤ α₀) :
    (fun n ↦ ∫ k : ℕ, (a n + b n * (k : ℝ)) ^ k * Real.exp (α n * (k : ℝ))
      ∂(poissonMeasure lam)) =O[atTop] (1 : ℕ → ℝ) := by
  have hint_top := integrable_add_mul_pow_mul_exp_poissonMeasure hA hB hcond
  rw [Asymptotics.isBigO_iff]
  refine ⟨∫ k : ℕ, (A + B * (k : ℝ)) ^ k * Real.exp (α₀ * (k : ℝ)) ∂(poissonMeasure lam), ?_⟩
  filter_upwards [ha, hb, hα] with n ⟨han0, hanA⟩ ⟨hbn0, hbnB⟩ hαn
  have hint_n := integrable_add_mul_pow_mul_exp_poissonMeasure han0 hbn0
    ((by gcongr : b n * Real.exp (α n + 1) * (lam : ℝ) ≤ B * Real.exp (α₀ + 1) * (lam : ℝ)).trans_lt
      hcond)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ by positivity), Pi.one_apply, norm_one, mul_one]
  exact integral_mono hint_n hint_top fun _ ↦ by gcongr

/-- Asymptotic convergence `E[(1 + b_n X)^X exp(α_n X)] → 1` under a fixed Poisson law `Pois(λ)`
when `b_n → 0` and `α_n → 0` (`eq:lmm_fact_3` of `lmm:fact`). -/
theorem tendsto_integral_one_add_mul_pow_mul_exp_poissonMeasure {lam : ℝ≥0} {b α : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0)) (hα : Tendsto α atTop (𝓝 0)) :
    Tendsto
      (fun n ↦ ∫ k : ℕ, (1 + b n * (k : ℝ)) ^ k * Real.exp (α n * (k : ℝ)) ∂(poissonMeasure lam))
      atTop (𝓝 1) := by
  let b₀ : ℝ := (2 * Real.exp 2 * ((lam : ℝ) + 1))⁻¹
  have hb₀_pos : 0 < b₀ := by positivity
  have hcond₀ : b₀ * Real.exp ((1 : ℝ) + 1) * (lam : ℝ) < 1 := by
    rw [show (1 : ℝ) + 1 = 2 by norm_num]
    dsimp [b₀]
    rw [inv_mul_eq_div, div_mul_eq_mul_div, div_lt_one (by positivity)]
    nlinarith [Real.exp_pos (2 : ℝ), lam.coe_nonneg]
  have hint_bound := integrable_add_mul_pow_mul_exp_poissonMeasure (lam := lam) (a := 1)
    (b := b₀) (α := 1) zero_le_one hb₀_pos.le hcond₀
  have hlim_one : ∫ _k : ℕ, (1 : ℝ) ∂(poissonMeasure lam) = 1 := by simp
  have htend : Tendsto
      (fun n ↦ ∫ k : ℕ, (1 + b n * (k : ℝ)) ^ k * Real.exp (α n * (k : ℝ)) ∂(poissonMeasure lam))
      atTop (𝓝 (∫ _k : ℕ, (1 : ℝ) ∂(poissonMeasure lam))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun k : ℕ ↦ (1 + b₀ * (k : ℝ)) ^ k * Real.exp ((1 : ℝ) * (k : ℝ)))
      (Eventually.of_forall fun _ ↦ AEStronglyMeasurable.of_discrete) ?_ hint_bound ?_
    · filter_upwards [(show Tendsto (fun n ↦ |b n|) atTop (𝓝 0) by simpa using hb.abs).eventually
        (ge_mem_nhds hb₀_pos), hα.eventually (ge_mem_nhds zero_lt_one)] with n hbn hαn
      refine Eventually.of_forall fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
      have htri : |1 + b n * (k : ℝ)| ≤ 1 + b₀ * (k : ℝ) :=
        (abs_add_le _ _).trans (by rw [abs_one, abs_mul, Nat.abs_cast]; gcongr)
      gcongr
    · refine Eventually.of_forall fun k ↦ ?_
      have h1 : Tendsto (fun n ↦ (1 + b n * (k : ℝ)) ^ k) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add (hb.mul_const (k : ℝ))).pow k
      have hαk : Tendsto (fun n ↦ α n * (k : ℝ)) atTop (𝓝 0) := by
        simpa using hα.mul_const (k : ℝ)
      have h2 : Tendsto (fun n ↦ Real.exp (α n * (k : ℝ))) atTop (𝓝 1) := by
        simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hαk
      simpa using h1.mul h2
  rwa [hlim_one] at htend


end Papers.arxiv_2008_10097
