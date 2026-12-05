module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zuzana Došlá, Serena Matucci, and Pavel Řehák, "Decaying positive global solutions of second order
difference equations with mean curvature operator", arXiv:2011.12048 (v1),
https://arxiv.org/abs/2011.12048, DOI 10.14232/ejqtde.2020.1.72. Original paper copyright (c) 2020
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2011_12048.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Discrete versus Continuous Decay and Infinite Products

This module formalizes Section 2 of Došlá–Matucci–Řehák (`arXiv:2011.12048v1`, lines 179–309),
establishing the basic decay properties of forward difference ratios, continuous vs discrete
comparison phenomena, infinite product convergence/divergence criteria for negative small steps,
and divergence to zero of weighted forward-difference products.

## Main declarations

* `Papers.arxiv_2011_12048.neg_one_lt_fwdDiff_div_of_pos`: ratio identity
  `Δ x_k / x_k = x_{k+1} / x_k - 1 > -1` for positive sequences.
* `Papers.arxiv_2011_12048.deriv_div_exp_neg_two_mul`,
  `Papers.arxiv_2011_12048.deriv_div_exp_neg_exp`,
  `Papers.arxiv_2011_12048.tendsto_deriv_div_exp_neg_exp_atBot`,
  `Papers.arxiv_2011_12048.le_mul_rpow_of_deriv_div_le`: continuous decay examples
  (`e^{-2t}` and `e^{-e^t}`) and the continuous power bound `x(t) ≤ K y(t)^M`.
* `Papers.arxiv_2011_12048.decayCounterexampleX`, `Papers.arxiv_2011_12048.decayCounterexampleY`,
  `Papers.arxiv_2011_12048.decayCounterexampleX_pos`,
  `Papers.arxiv_2011_12048.decayCounterexampleY_pos`,
  `Papers.arxiv_2011_12048.fwdDiff_div_decayCounterexample_le`,
  `Papers.arxiv_2011_12048.decayCounterexample_div_sqrt`,
  `Papers.arxiv_2011_12048.not_exists_const_mul_rpow_half_decayCounterexample`: Example 1 showing
  that the discrete analogue of the continuous power bound fails for `x_k = 2^{-2^k}` and
  `y_k = 2^{-2^{k+2}}`.
* `Papers.arxiv_2011_12048.one_add_mul_fwdDiff_div_pos`,
  `Papers.arxiv_2011_12048.le_mul_prod_one_add_mul_fwdDiff_div`: Lemma 1, discrete
  multiplicative bound `x_k ≤ x_m ∏_{j=m}^{k-1} (1 + M Δ y_j / y_j)`.
* `Papers.arxiv_2011_12048.ConvergesInfProd`,
  `Papers.arxiv_2011_12048.convergesInfProd_iff_of_le`,
  `Papers.arxiv_2011_12048.not_convergesInfProd_iff_tendsto_prod_zero`,
  `Papers.arxiv_2011_12048.convergesInfProd_iff_summable_log`,
  `Papers.arxiv_2011_12048.convergesInfProd_iff_summable`,
  `Papers.arxiv_2011_12048.tendsto_prod_one_add_zero_iff_tendsto_sum_atBot`,
  `Papers.arxiv_2011_12048.tendsto_prod_Ico_one_add_zero_iff_tendsto_sum_Ico_atBot`: convergence and
  zero-divergence equivalences for infinite products `∏ (1 + q_k)` with `-1 < q_k ≤ 0` (Eq. (5)).
* `Papers.arxiv_2011_12048.tendsto_sum_fwdDiff_div_atBot`,
  `Papers.arxiv_2011_12048.tendsto_sum_Ico_fwdDiff_div_atBot`: divergence (Eq. (6)) of
  `∑ Δ y_j / y_j` to `-∞` for positive nonincreasing sequences tending to `0`.
* `Papers.arxiv_2011_12048.tendsto_prod_Icc_one_add_mul_fwdDiff_div_zero`,
  `Papers.arxiv_2011_12048.tendsto_prod_Ico_one_add_mul_fwdDiff_div_zero`: Lemma 2,
  convergence of `∏ (1 + M Δ y_j / y_j)` to `0` for `M ∈ (0, 1)`.

## Source correspondence

* `main.tex`, Section 2 (lines 179–309):
  * Ratio bound (lines 181–184): `Papers.arxiv_2011_12048.neg_one_lt_fwdDiff_div_of_pos`.
  * Continuous remarks (lines 185–191): `Papers.arxiv_2011_12048.deriv_div_exp_neg_two_mul`,
    `Papers.arxiv_2011_12048.deriv_div_exp_neg_exp`,
    `Papers.arxiv_2011_12048.tendsto_deriv_div_exp_neg_exp_atBot`,
    `Papers.arxiv_2011_12048.le_mul_rpow_of_deriv_div_le`.
  * Example 1 (lines 195–213): `Papers.arxiv_2011_12048.decayCounterexampleX`,
    `Papers.arxiv_2011_12048.decayCounterexampleY`,
    `Papers.arxiv_2011_12048.decayCounterexampleX_pos`,
    `Papers.arxiv_2011_12048.decayCounterexampleY_pos`,
    `Papers.arxiv_2011_12048.fwdDiff_div_decayCounterexample_le`,
    `Papers.arxiv_2011_12048.decayCounterexample_div_sqrt`,
    `Papers.arxiv_2011_12048.not_exists_const_mul_rpow_half_decayCounterexample`.
  * Lemma 1 (Eq. (4), lines 216–241):
    `Papers.arxiv_2011_12048.one_add_mul_fwdDiff_div_pos`,
    `Papers.arxiv_2011_12048.le_mul_prod_one_add_mul_fwdDiff_div`.
  * Infinite product theory (Eq. (5), lines 243–269):
    `Papers.arxiv_2011_12048.ConvergesInfProd`,
    `Papers.arxiv_2011_12048.convergesInfProd_iff_of_le`,
    `Papers.arxiv_2011_12048.not_convergesInfProd_iff_tendsto_prod_zero`,
    `Papers.arxiv_2011_12048.convergesInfProd_iff_summable_log`,
    `Papers.arxiv_2011_12048.convergesInfProd_iff_summable`,
    `Papers.arxiv_2011_12048.tendsto_prod_one_add_zero_iff_tendsto_sum_atBot`,
    `Papers.arxiv_2011_12048.tendsto_prod_Ico_one_add_zero_iff_tendsto_sum_Ico_atBot`.
  * Lemma 2 (Eq. (6), lines 272–309):
    `Papers.arxiv_2011_12048.tendsto_sum_fwdDiff_div_atBot`,
    `Papers.arxiv_2011_12048.tendsto_sum_Ico_fwdDiff_div_atBot`,
    `Papers.arxiv_2011_12048.tendsto_prod_Icc_one_add_mul_fwdDiff_div_zero`,
    `Papers.arxiv_2011_12048.tendsto_prod_Ico_one_add_mul_fwdDiff_div_zero`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2011_12048

/-! ### Discrete vs continuous decay observations -/

/-- For a sequence positive at `k` and `k + 1`, the relative forward difference satisfies
`-1 < Δ x_k / x_k` and `Δ x_k / x_k = x_{k+1} / x_k - 1`. -/
theorem neg_one_lt_fwdDiff_div_of_pos {x : ℕ → ℝ} {k : ℕ}
    (hx0 : 0 < x k) (hx1 : 0 < x (k + 1)) :
    -1 < fwdDiff x k / x k ∧ fwdDiff x k / x k = x (k + 1) / x k - 1 := by
  have heq : fwdDiff x k / x k = x (k + 1) / x k - 1 := by
    rw [fwdDiff_apply, sub_div, div_self hx0.ne']
  have hpos : 0 < x (k + 1) / x k := div_pos hx1 hx0
  exact ⟨by linarith, heq⟩

/-- For `x(t) = exp(-2t)`, the logarithmic derivative satisfies `x'(t) / x(t) = -2`. -/
theorem deriv_div_exp_neg_two_mul (t : ℝ) :
    deriv (fun s : ℝ ↦ Real.exp (-2 * s)) t / Real.exp (-2 * t) = -2 := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
    simpa only [smul_eq_mul, mul_one] using (hasDerivAt_id' t).const_mul (-2 : ℝ)
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2)) t :=
    hlin.exp
  rw [hd.deriv, mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]

/-- For `x(t) = exp(-exp t)`, the logarithmic derivative satisfies `x'(t) / x(t) = -exp t`. -/
theorem deriv_div_exp_neg_exp (t : ℝ) :
    deriv (fun s : ℝ ↦ Real.exp (-Real.exp s)) t / Real.exp (-Real.exp t) = -Real.exp t := by
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-Real.exp s))
      (Real.exp (-Real.exp t) * (-Real.exp t)) t :=
    (Real.hasDerivAt_exp t).neg.exp
  rw [hd.deriv, mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]

/-- For `x(t) = exp(-exp t)`, the logarithmic derivative `x'(t) / x(t)` tends to `-∞` as
`t → ∞`. -/
theorem tendsto_deriv_div_exp_neg_exp_atBot :
    Tendsto (fun t : ℝ ↦ deriv (fun s : ℝ ↦ Real.exp (-Real.exp s)) t / Real.exp (-Real.exp t))
      atTop atBot :=
  (tendsto_neg_atTop_atBot.comp Real.tendsto_exp_atTop).congr
    fun t ↦ (deriv_div_exp_neg_exp t).symm

/-- Continuous ratio comparison: if `x, y : ℝ → ℝ` are differentiable and positive on `[t₀, ∞)`
with `x'(t) / x(t) ≤ M * (y'(t) / y(t))` for `t ≥ t₀`, then there exists `K > 0` such that
`x(t) ≤ K * y(t)^M` for all `t ≥ t₀`. -/
theorem le_mul_rpow_of_deriv_div_le {t₀ M : ℝ} {x y : ℝ → ℝ}
    (hx_diff : DifferentiableOn ℝ x (Set.Ici t₀))
    (hy_diff : DifferentiableOn ℝ y (Set.Ici t₀))
    (hx_pos : ∀ t ≥ t₀, 0 < x t) (hy_pos : ∀ t ≥ t₀, 0 < y t)
    (hxy : ∀ t ≥ t₀, deriv x t / x t ≤ M * (deriv y t / y t)) :
    ∃ K > 0, ∀ t ≥ t₀, x t ≤ K * (y t) ^ M := by
  let h : ℝ → ℝ := fun t ↦ Real.log (x t) - M * Real.log (y t)
  have hcont_log_x : ContinuousOn (fun t ↦ Real.log (x t)) (Set.Ici t₀) :=
    hx_diff.continuousOn.log fun t ht ↦ (hx_pos t ht).ne'
  have hcont_log_y : ContinuousOn (fun t ↦ Real.log (y t)) (Set.Ici t₀) :=
    hy_diff.continuousOn.log fun t ht ↦ (hy_pos t ht).ne'
  have hcont : ContinuousOn h (Set.Ici t₀) :=
    hcont_log_x.sub (continuousOn_const.mul hcont_log_y)
  have hderiv_at : ∀ t ∈ interior (Set.Ici t₀),
      HasDerivAt h (deriv x t / x t - M * (deriv y t / y t)) t := by
    intro t ht
    rw [interior_Ici] at ht
    have hnhds : Set.Ici t₀ ∈ 𝓝 t := Ici_mem_nhds ht
    have hx_at : DifferentiableAt ℝ x t := (hx_diff t (le_of_lt ht)).differentiableAt hnhds
    have hy_at : DifferentiableAt ℝ y t := (hy_diff t (le_of_lt ht)).differentiableAt hnhds
    have hdx : HasDerivAt (fun s ↦ Real.log (x s)) (deriv x t / x t) t :=
      hx_at.hasDerivAt.log (hx_pos t (le_of_lt ht)).ne'
    have hdy : HasDerivAt (fun s ↦ M * Real.log (y s)) (M * (deriv y t / y t)) t :=
      (hy_at.hasDerivAt.log (hy_pos t (le_of_lt ht)).ne').const_mul M
    exact hdx.sub hdy
  have hdiff_int : DifferentiableOn ℝ h (interior (Set.Ici t₀)) :=
    fun t ht ↦ (hderiv_at t ht).differentiableAt.differentiableWithinAt
  have hnonpos : ∀ t ∈ interior (Set.Ici t₀), deriv h t ≤ 0 := by
    intro t ht
    rw [(hderiv_at t ht).deriv]
    rw [interior_Ici] at ht
    exact sub_nonpos.mpr (hxy t (le_of_lt ht))
  have hanti : AntitoneOn h (Set.Ici t₀) :=
    antitoneOn_of_deriv_nonpos (convex_Ici t₀) hcont hdiff_int hnonpos
  refine ⟨x t₀ / (y t₀) ^ M,
    div_pos (hx_pos t₀ le_rfl) (Real.rpow_pos_of_pos (hy_pos t₀ le_rfl) M), ?_⟩
  intro t ht
  have hle : h t ≤ h t₀ := hanti (le_rfl : t₀ ∈ Set.Ici t₀) ht ht
  have hlog_le : Real.log (x t) ≤ Real.log (x t₀) - M * Real.log (y t₀) + M * Real.log (y t) := by
    dsimp only [h] at hle
    linarith
  have hexp_le := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log (hx_pos t ht)] at hexp_le
  have hrhs : Real.exp (Real.log (x t₀) - M * Real.log (y t₀) + M * Real.log (y t)) =
      (x t₀ / (y t₀) ^ M) * (y t) ^ M := by
    rw [Real.exp_add, Real.exp_sub, Real.exp_log (hx_pos t₀ le_rfl),
      Real.rpow_def_of_pos (hy_pos t₀ le_rfl) M, Real.rpow_def_of_pos (hy_pos t ht) M,
      mul_comm M (Real.log (y t₀)), mul_comm M (Real.log (y t)), div_eq_mul_inv]
  linarith [hexp_le, hrhs]

/-! ### Example 1: Failure of the discrete power bound -/

/-- First counterexample sequence `x_k = 1 / 2^{2^k}` from Example 1. -/
noncomputable def decayCounterexampleX (k : ℕ) : ℝ :=
  1 / (2 : ℝ) ^ (2 ^ k)

/-- Definitional unfolding of `decayCounterexampleX`. -/
theorem decayCounterexampleX_def (k : ℕ) :
    decayCounterexampleX k = 1 / (2 : ℝ) ^ (2 ^ k) := by
  rfl

/-- Evaluation formula for `decayCounterexampleX`. -/
@[simp, grind =]
theorem decayCounterexampleX_apply (k : ℕ) :
    decayCounterexampleX k = ((2 : ℝ) ^ (2 ^ k))⁻¹ :=
  one_div _

/-- Second counterexample sequence `y_k = 1 / 2^{2^{k+2}}` from Example 1. -/
noncomputable def decayCounterexampleY (k : ℕ) : ℝ :=
  1 / (2 : ℝ) ^ (2 ^ (k + 2))

/-- Definitional unfolding of `decayCounterexampleY`. -/
theorem decayCounterexampleY_def (k : ℕ) :
    decayCounterexampleY k = 1 / (2 : ℝ) ^ (2 ^ (k + 2)) := by
  rfl

/-- Evaluation formula for `decayCounterexampleY`. -/
@[simp, grind =]
theorem decayCounterexampleY_apply (k : ℕ) :
    decayCounterexampleY k = ((2 : ℝ) ^ (2 ^ (k + 2)))⁻¹ :=
  one_div _

/-- Positivity of `decayCounterexampleX`. -/
theorem decayCounterexampleX_pos (k : ℕ) : 0 < decayCounterexampleX k := by
  rw [decayCounterexampleX_apply]
  positivity

/-- Positivity of `decayCounterexampleY`. -/
theorem decayCounterexampleY_pos (k : ℕ) : 0 < decayCounterexampleY k := by
  rw [decayCounterexampleY_apply]
  positivity

/-- In Example 1, `Δ x_k / x_k ≤ (1 / 2) * (Δ y_k / y_k)` holds for all `k`. -/
theorem fwdDiff_div_decayCounterexample_le :
    ∀ k : ℕ, fwdDiff decayCounterexampleX k / decayCounterexampleX k ≤
      (1 / 2 : ℝ) * (fwdDiff decayCounterexampleY k / decayCounterexampleY k) := by
  intro k
  have hx_ratio : decayCounterexampleX (k + 1) / decayCounterexampleX k =
      ((2 : ℝ) ^ (2 ^ k))⁻¹ := by
    rw [decayCounterexampleX_apply, decayCounterexampleX_apply]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [pow_succ, mul_two]
    rw [hpow, pow_add]
    field_simp
  have hy_ratio : decayCounterexampleY (k + 1) / decayCounterexampleY k =
      ((2 : ℝ) ^ (2 ^ (k + 2)))⁻¹ := by
    rw [decayCounterexampleY_apply, decayCounterexampleY_apply]
    have hpow : 2 ^ (k + 1 + 2) = 2 ^ (k + 2) + 2 ^ (k + 2) := by
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ, mul_two]
    rw [hpow, pow_add]
    field_simp
  have hx_diff : fwdDiff decayCounterexampleX k / decayCounterexampleX k =
      ((2 : ℝ) ^ (2 ^ k))⁻¹ - 1 := by
    rw [(neg_one_lt_fwdDiff_div_of_pos (decayCounterexampleX_pos k)
      (decayCounterexampleX_pos (k + 1))).2, hx_ratio]
  have hy_diff : fwdDiff decayCounterexampleY k / decayCounterexampleY k =
      ((2 : ℝ) ^ (2 ^ (k + 2)))⁻¹ - 1 := by
    rw [(neg_one_lt_fwdDiff_div_of_pos (decayCounterexampleY_pos k)
      (decayCounterexampleY_pos (k + 1))).2, hy_ratio]
  have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 ^ k) := by
    have hge : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge
  have hinv_le : ((2 : ℝ) ^ (2 ^ k))⁻¹ ≤ 1 / 2 := by
    simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) h1
  have hy_pos : (0 : ℝ) < ((2 : ℝ) ^ (2 ^ (k + 2)))⁻¹ := by positivity
  rw [hx_diff, hy_diff]
  linarith

/-- In Example 1, `x_k / √y_k = 2^{2^k}` for all `k`. -/
theorem decayCounterexample_div_sqrt :
    ∀ k : ℕ, decayCounterexampleX k / Real.sqrt (decayCounterexampleY k) = (2 : ℝ) ^ (2 ^ k) := by
  intro k
  have hpow2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by
    rw [show k + 2 = (k + 1) + 1 by omega, pow_succ, mul_two]
  have hsq : decayCounterexampleY k = (((2 : ℝ) ^ (2 ^ (k + 1)))⁻¹) ^ 2 := by
    rw [decayCounterexampleY_apply, hpow2, pow_add, ← sq, inv_pow]
  have hsqrt : Real.sqrt (decayCounterexampleY k) = ((2 : ℝ) ^ (2 ^ (k + 1)))⁻¹ := by
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hpow1 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
    rw [pow_succ, mul_two]
  rw [hsqrt, decayCounterexampleX_apply, hpow1, pow_add]
  field_simp

/-- No constant `K > 0` satisfies `x_k ≤ K * y_k^{1/2}` for all `k` in Example 1. -/
theorem not_exists_const_mul_rpow_half_decayCounterexample :
    ¬ ∃ K > 0, ∀ k : ℕ,
      decayCounterexampleX k ≤ K * (decayCounterexampleY k) ^ (1 / 2 : ℝ) := by
  rintro ⟨K, _, hK⟩
  obtain ⟨n, hn⟩ := exists_nat_gt K
  have hle := hK n
  rw [← Real.sqrt_eq_rpow] at hle
  have hsqrt_pos : 0 < Real.sqrt (decayCounterexampleY n) :=
    Real.sqrt_pos.mpr (decayCounterexampleY_pos n)
  have hdiv : decayCounterexampleX n / Real.sqrt (decayCounterexampleY n) ≤ K :=
    (div_le_iff₀ hsqrt_pos).mpr hle
  rw [decayCounterexample_div_sqrt n] at hdiv
  have hnat_lt1 : n < 2 ^ n := Nat.lt_two_pow_self
  have hnat_lt2 : 2 ^ n < 2 ^ (2 ^ n) := Nat.lt_two_pow_self
  have hreal_lt : (n : ℝ) < (2 : ℝ) ^ (2 ^ n) := by
    exact_mod_cast hnat_lt1.trans hnat_lt2
  linarith

/-! ### Lemma 1: Discrete multiplicative comparison bound -/

/-- Positivity of the multiplicative factors `1 + M * (Δ y_k / y_k)` for `M ∈ (0, 1)` and
`y_k > 0`. -/
theorem one_add_mul_fwdDiff_div_pos {m : ℕ} {y : ℕ → ℝ} {M : ℝ}
    (hy : ∀ k ≥ m, 0 < y k) (hM : M ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ k ≥ m, 0 < 1 + M * (fwdDiff y k / y k) := by
  intro k hk
  have hlt : -1 < fwdDiff y k / y k :=
    (neg_one_lt_fwdDiff_div_of_pos (hy k hk) (hy (k + 1) (by omega))).1
  have hmul : -M < M * (fwdDiff y k / y k) := by
    nlinarith [hM.1]
  linarith [hM.2]

/-- Lemma 1: if `x, y` are positive on `[m, ∞)`, `M ∈ (0, 1)`, and
`Δ x_k / x_k ≤ M * (Δ y_k / y_k)` for `k ≥ m`, then `1 + M * (Δ y_k / y_k) > 0` for `k ≥ m`
and `x_k ≤ x_m * ∏_{j=m}^{k-1} (1 + M * (Δ y_j / y_j))` for all `k ≥ m`. -/
theorem le_mul_prod_one_add_mul_fwdDiff_div {m : ℕ} {x y : ℕ → ℝ} {M : ℝ}
    (hx : ∀ k ≥ m, 0 < x k) (hy : ∀ k ≥ m, 0 < y k) (hM : M ∈ Set.Ioo (0 : ℝ) 1)
    (hxy : ∀ k ≥ m, fwdDiff x k / x k ≤ M * (fwdDiff y k / y k)) :
    (∀ k ≥ m, 0 < 1 + M * (fwdDiff y k / y k)) ∧
      ∀ k ≥ m, x k ≤ x m * ∏ j ∈ Finset.Ico m k, (1 + M * (fwdDiff y j / y j)) := by
  refine ⟨one_add_mul_fwdDiff_div_pos hy hM, ?_⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    have hfac_pos : 0 < 1 + M * (fwdDiff y k / y k) :=
      one_add_mul_fwdDiff_div_pos hy hM k hmk
    have hratio_le : x (k + 1) / x k ≤ 1 + M * (fwdDiff y k / y k) := by
      have hdiv := (neg_one_lt_fwdDiff_div_of_pos (hx k hmk) (hx (k + 1) (by omega))).2
      linarith [hxy k hmk]
    have hstep : x (k + 1) ≤ x k * (1 + M * (fwdDiff y k / y k)) := by
      rw [mul_comm]
      exact (div_le_iff₀ (hx k hmk)).mp hratio_le
    calc
      x (k + 1) ≤ x k * (1 + M * (fwdDiff y k / y k)) := hstep
      _ ≤ (x m * ∏ j ∈ Finset.Ico m k, (1 + M * (fwdDiff y j / y j))) *
          (1 + M * (fwdDiff y k / y k)) := mul_le_mul_of_nonneg_right ih hfac_pos.le
      _ = x m * ∏ j ∈ Finset.Ico m (k + 1), (1 + M * (fwdDiff y j / y j)) := by
        rw [Finset.prod_Ico_succ_top hmk, mul_assoc]

/-! ### Infinite products `∏ (1 + q_k)` for `-1 < q_k ≤ 0` -/

/-- Convergence of the infinite product `∏_{k=m}^∞ (1 + q_k)` in the classical sense: there exists
`N ≥ m` such that `1 + q_k ≠ 0` for all `k ≥ N` and `∏_{k=N}^n (1 + q_k)` tends to a nonzero real
limit as `n → ∞`. -/
def ConvergesInfProd (m : ℕ) (q : ℕ → ℝ) : Prop :=
  ∃ N ≥ m, (∀ k ≥ N, 1 + q k ≠ 0) ∧ ∃ P : ℝ, P ≠ 0 ∧
    Filter.Tendsto (fun n ↦ ∏ k ∈ Finset.Icc N n, (1 + q k)) Filter.atTop (nhds P)

/-- Definitional unfolding of `ConvergesInfProd`. -/
theorem convergesInfProd_def (m : ℕ) (q : ℕ → ℝ) :
    ConvergesInfProd m q ↔
      ∃ N ≥ m, (∀ k ≥ N, 1 + q k ≠ 0) ∧ ∃ P : ℝ, P ≠ 0 ∧
        Filter.Tendsto (fun n ↦ ∏ k ∈ Finset.Icc N n, (1 + q k)) Filter.atTop (nhds P) :=
  Iff.rfl

/-- Characterization of `ConvergesInfProd`. -/
@[simp, grind =]
theorem convergesInfProd_iff (m : ℕ) (q : ℕ → ℝ) :
    ConvergesInfProd m q ↔
      ∃ N ≥ m, (∀ k ≥ N, 1 + q k ≠ 0) ∧ ∃ P : ℝ, P ≠ 0 ∧
        Filter.Tendsto (fun n ↦ ∏ k ∈ Finset.Icc N n, (1 + q k)) Filter.atTop (nhds P) :=
  Iff.rfl

private lemma Ico_add_one_eq_Icc (a b : ℕ) : Finset.Ico a (b + 1) = Finset.Icc a b := by
  ext k
  simp only [Finset.mem_Ico, Finset.mem_Icc]
  omega

private lemma prod_Icc_split {N₁ N₂ n : ℕ} (h12 : N₁ ≤ N₂) (h2n : N₂ ≤ n) (f : ℕ → ℝ) :
    ∏ k ∈ Finset.Icc N₁ n, f k =
      (∏ k ∈ Finset.Ico N₁ N₂, f k) * ∏ k ∈ Finset.Icc N₂ n, f k := by
  have hunion : Finset.Ico N₁ N₂ ∪ Finset.Icc N₂ n = Finset.Icc N₁ n := by
    ext k
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Ico N₁ N₂) (Finset.Icc N₂ n) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Ico] at hk1
    simp only [Finset.mem_Icc] at hk2
    omega
  rw [← hunion, Finset.prod_union hdisj]

/-- Infinite product convergence depends only on the tail of the sequence. -/
theorem convergesInfProd_iff_of_le {m N : ℕ} {q : ℕ → ℝ} (hmN : m ≤ N) :
    ConvergesInfProd m q ↔ ConvergesInfProd N q := by
  constructor
  · intro hconv
    rw [convergesInfProd_iff] at hconv ⊢
    rcases hconv with ⟨N', _, hne', P, hPne, hP⟩
    let N₀ := max N N'
    have hN₀ : N ≤ N₀ := le_max_left N N'
    have hN'₀ : N' ≤ N₀ := le_max_right N N'
    have hne₀ : ∀ k ≥ N₀, 1 + q k ≠ 0 := fun k hk ↦ hne' k (hN'₀.trans hk)
    let C : ℝ := ∏ k ∈ Finset.Ico N' N₀, (1 + q k)
    have hC : C ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_
      exact hne' k (Finset.mem_Ico.mp hk).1
    have ht : Tendsto (fun n ↦ ∏ k ∈ Finset.Icc N₀ n, (1 + q k)) atTop (𝓝 (C⁻¹ * P)) := by
      have heq : (fun n ↦ C⁻¹ * ∏ k ∈ Finset.Icc N' n, (1 + q k)) =ᶠ[atTop]
          fun n ↦ ∏ k ∈ Finset.Icc N₀ n, (1 + q k) := by
        filter_upwards [eventually_ge_atTop N₀] with n hn
        rw [prod_Icc_split hN'₀ hn (fun k ↦ 1 + q k)]
        change C⁻¹ * (C * ∏ k ∈ Finset.Icc N₀ n, (1 + q k)) = _
        rw [← mul_assoc, inv_mul_cancel₀ hC, one_mul]
      exact (tendsto_const_nhds.mul hP).congr' heq
    exact ⟨N₀, hN₀, hne₀, C⁻¹ * P, mul_ne_zero (inv_ne_zero hC) hPne, ht⟩
  · intro hconv
    rw [convergesInfProd_iff] at hconv ⊢
    rcases hconv with ⟨N', hNN', hne', P, hPne, hP⟩
    exact ⟨N', hmN.trans hNN', hne', P, hPne, hP⟩

private lemma prod_Icc_one_add_pos {N : ℕ} {q : ℕ → ℝ} (hq : ∀ k ≥ N, -1 < q k ∧ q k ≤ 0)
    (n : ℕ) : 0 < ∏ k ∈ Finset.Icc N n, (1 + q k) :=
  Finset.prod_pos fun k hk ↦ by linarith [(hq k (Finset.mem_Icc.mp hk).1).1]

private lemma prod_Icc_one_add_antitone {N : ℕ} {q : ℕ → ℝ} (hq : ∀ k ≥ N, -1 < q k ∧ q k ≤ 0) :
    Antitone (fun n ↦ ∏ k ∈ Finset.Icc N n, (1 + q k)) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  by_cases hn : N ≤ n + 1
  · rw [Finset.prod_Icc_succ_top hn]
    have hpos : 0 ≤ ∏ k ∈ Finset.Icc N n, (1 + q k) :=
      (prod_Icc_one_add_pos hq n).le
    have hle1 : 1 + q (n + 1) ≤ 1 := by linarith [(hq (n + 1) hn).2]
    exact mul_le_of_le_one_right hpos hle1
  · have h1 : Finset.Icc N (n + 1) = ∅ := Finset.Icc_eq_empty (by omega)
    have h2 : Finset.Icc N n = ∅ := Finset.Icc_eq_empty (by omega)
    rw [h1, h2]

private lemma prod_Icc_one_add_tendsto_iInf {N : ℕ} {q : ℕ → ℝ}
    (hq : ∀ k ≥ N, -1 < q k ∧ q k ≤ 0) :
    Tendsto (fun n ↦ ∏ k ∈ Finset.Icc N n, (1 + q k)) atTop
      (𝓝 (⨅ n, ∏ k ∈ Finset.Icc N n, (1 + q k))) := by
  refine tendsto_atTop_ciInf (prod_Icc_one_add_antitone hq) ?_
  exact ⟨0, Set.forall_mem_range.mpr fun n ↦ (prod_Icc_one_add_pos hq n).le⟩

/-- When `-1 < q_k ≤ 0` for `k ≥ m`, divergence of the infinite product `∏ (1 + q_k)` is
equivalent to `∏_{k=N}^n (1 + q_k) → 0` as `n → ∞` for every `N ≥ m` (Eq. (5)). -/
theorem not_convergesInfProd_iff_tendsto_prod_zero {m : ℕ} {q : ℕ → ℝ}
    (hq : ∀ k ≥ m, -1 < q k ∧ q k ≤ 0) :
    ¬ ConvergesInfProd m q ↔
      ∀ N ≥ m, Filter.Tendsto (fun n ↦ ∏ k ∈ Finset.Icc N n, (1 + q k)) Filter.atTop (nhds 0) := by
  constructor
  · intro hnot N hNm
    have hqN : ∀ k ≥ N, -1 < q k ∧ q k ≤ 0 := fun k hk ↦ hq k (hNm.trans hk)
    have ht := prod_Icc_one_add_tendsto_iInf hqN
    by_cases hzero : (⨅ n, ∏ k ∈ Finset.Icc N n, (1 + q k)) = 0
    · rwa [hzero] at ht
    · exfalso
      apply hnot
      rw [convergesInfProd_iff]
      have hne : ∀ k ≥ N, 1 + q k ≠ 0 := fun k hk ↦ by linarith [(hqN k hk).1]
      exact ⟨N, hNm, hne, _, hzero, ht⟩
  · intro hzero hconv
    rw [convergesInfProd_iff] at hconv
    rcases hconv with ⟨N, hNm, _, P, hPne, hP⟩
    exact hPne (tendsto_nhds_unique hP (hzero N hNm))

/-- When `-1 < q_k ≤ 0` for `k ≥ m`, convergence of `∏ (1 + q_k)` is equivalent to summability of
`Real.log (1 + q_k)`. -/
theorem convergesInfProd_iff_summable_log {m : ℕ} {q : ℕ → ℝ}
    (hq : ∀ k ≥ m, -1 < q k ∧ q k ≤ 0) :
    ConvergesInfProd m q ↔ Summable (fun k ↦ Real.log (1 + q k)) := by
  constructor
  · intro hconv
    rw [convergesInfProd_iff] at hconv
    rcases hconv with ⟨N, hNm, _, P, hPne, hP⟩
    have hqN : ∀ k ≥ N, -1 < q k ∧ q k ≤ 0 := fun k hk ↦ hq k (hNm.trans hk)
    let L : ℝ := ⨅ n, ∏ k ∈ Finset.Icc N n, (1 + q k)
    have htL := prod_Icc_one_add_tendsto_iInf hqN
    have hPL : P = L := tendsto_nhds_unique hP htL
    have hL_nonneg : 0 ≤ L := le_ciInf fun n ↦ (prod_Icc_one_add_pos hqN n).le
    have hL_ne : L ≠ 0 := hPL ▸ hPne
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL_ne)
    have hL_le1 : L ≤ 1 := by
      have h0 : L ≤ ∏ k ∈ Finset.Icc N N, (1 + q k) :=
        ciInf_le ⟨0, Set.forall_mem_range.mpr fun n ↦ (prod_Icc_one_add_pos hqN n).le⟩ N
      have h1 : ∏ k ∈ Finset.Icc N N, (1 + q k) ≤ 1 := by
        rw [Finset.Icc_self, Finset.prod_singleton]
        linarith [(hqN N le_rfl).2]
      exact h0.trans h1
    have hbound : ∀ n : ℕ, ∑ k ∈ Finset.range n, (-Real.log (1 + q (k + N))) ≤ -Real.log L := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn0
      · simp only [Finset.range_zero, Finset.sum_empty, neg_nonneg]
        exact Real.log_nonpos hL_pos.le hL_le1
      · have hprod_ge : L ≤ ∏ k ∈ Finset.range n, (1 + q (k + N)) := by
          have heq : ∏ k ∈ Finset.range n, (1 + q (k + N)) =
              ∏ k ∈ Finset.Icc N (N + n - 1), (1 + q k) := by
            rw [← Ico_add_one_eq_Icc, Finset.prod_Ico_eq_prod_range]
            have hsub : N + n - 1 + 1 - N = n := by omega
            rw [hsub]
            refine Finset.prod_congr rfl fun k _ ↦ ?_
            rw [Nat.add_comm N k]
          rw [heq]
          exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun r ↦ (prod_Icc_one_add_pos hqN r).le⟩
            (N + n - 1)
        have hlog_ge : Real.log L ≤ Real.log (∏ k ∈ Finset.range n, (1 + q (k + N))) :=
          Real.log_le_log hL_pos hprod_ge
        have hlog_eq : Real.log (∏ k ∈ Finset.range n, (1 + q (k + N))) =
            ∑ k ∈ Finset.range n, Real.log (1 + q (k + N)) := by
          refine Real.log_prod fun k _ ↦ ?_
          linarith [(hqN (k + N) (by omega)).1]
        rw [hlog_eq] at hlog_ge
        rw [Finset.sum_neg_distrib]
        linarith
    have hnonneg : ∀ k : ℕ, 0 ≤ -Real.log (1 + q (k + N)) := fun k ↦ by
      have hk := hqN (k + N) (by omega)
      have hlog : Real.log (1 + q (k + N)) ≤ 0 :=
        Real.log_nonpos (by linarith [hk.1]) (by linarith [hk.2])
      linarith
    have hsum_neg : Summable (fun k ↦ -Real.log (1 + q (k + N))) :=
      summable_of_sum_range_le hnonneg hbound
    have hsum_shift : Summable (fun k ↦ Real.log (1 + q (k + N))) := by
      simpa only [neg_neg] using hsum_neg.neg
    exact (summable_nat_add_iff N).mp hsum_shift
  · intro hsum
    have hsum_shift : Summable (fun k ↦ Real.log (1 + q (k + m))) :=
      (summable_nat_add_iff m).mpr hsum
    have ht_range := hsum_shift.hasSum.tendsto_sum_nat
    have ht_idx : Tendsto (fun n : ℕ ↦ n + 1 - m) atTop atTop :=
      (tendsto_sub_atTop_nat m).comp (tendsto_add_atTop_nat 1)
    have ht_sum : Tendsto (fun n ↦ ∑ k ∈ Finset.Icc m n, Real.log (1 + q k)) atTop
        (𝓝 (∑' k, Real.log (1 + q (k + m)))) := by
      refine (ht_range.comp ht_idx).congr' ?_
      filter_upwards [eventually_ge_atTop m] with n hn
      rw [← Ico_add_one_eq_Icc, Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.add_comm m k]
    have ht_exp := (Real.continuous_exp.tendsto _).comp ht_sum
    have hprod_eq : ∀ n : ℕ,
        Real.exp (∑ k ∈ Finset.Icc m n, Real.log (1 + q k)) =
          ∏ k ∈ Finset.Icc m n, (1 + q k) := by
      intro n
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      exact Real.exp_log (by linarith [(hq k (Finset.mem_Icc.mp hk).1).1])
    have ht_prod : Tendsto (fun n ↦ ∏ k ∈ Finset.Icc m n, (1 + q k)) atTop
        (𝓝 (Real.exp (∑' k, Real.log (1 + q (k + m))))) :=
      ht_exp.congr fun n ↦ hprod_eq n
    rw [convergesInfProd_iff]
    refine ⟨m, le_rfl, fun k hk ↦ by linarith [(hq k hk).1], _, Real.exp_ne_zero _, ht_prod⟩

/-- When `-1 < q_k ≤ 0` for `k ≥ m`, convergence of `∏ (1 + q_k)` is equivalent to summability of
`q_k`. -/
theorem convergesInfProd_iff_summable {m : ℕ} {q : ℕ → ℝ}
    (hq : ∀ k ≥ m, -1 < q k ∧ q k ≤ 0) :
    ConvergesInfProd m q ↔ Summable q := by
  rw [convergesInfProd_iff_summable_log hq]
  constructor
  · intro hsum
    have hsum_neg : Summable (fun k ↦ -Real.log (1 + q (k + m))) :=
      ((summable_nat_add_iff m).mpr hsum).neg
    have hle : ∀ k : ℕ, 0 ≤ -q (k + m) ∧ -q (k + m) ≤ -Real.log (1 + q (k + m)) := by
      intro k
      have hk := hq (k + m) (by omega)
      have hlog : Real.log (1 + q (k + m)) ≤ q (k + m) := by
        simpa only [add_sub_cancel_left] using
          Real.log_le_sub_one_of_pos (by linarith [hk.1] : 0 < 1 + q (k + m))
      exact ⟨by linarith [hk.2], by linarith⟩
    have hsum_q : Summable (fun k ↦ -q (k + m)) :=
      Summable.of_nonneg_of_le (fun k ↦ (hle k).1) (fun k ↦ (hle k).2) hsum_neg
    have hsum_q' : Summable (fun k ↦ q (k + m)) := by
      simpa only [neg_neg] using hsum_q.neg
    exact (summable_nat_add_iff m).mp hsum_q'
  · intro hsum
    have hsum_shift : Summable (fun k ↦ q (k + m)) := (summable_nat_add_iff m).mpr hsum
    have hlim : Tendsto (fun k ↦ q (k + m)) atTop (𝓝 0) := hsum_shift.tendsto_atTop_zero
    have hev : ∀ᶠ k in atTop, -1 / 2 < q (k + m) :=
      hlim.eventually (Ioi_mem_nhds (by norm_num))
    obtain ⟨K, hK⟩ := eventually_atTop.mp hev
    have hbound : ∀ k : ℕ,
        0 ≤ -Real.log (1 + q (k + (K + m))) ∧
          -Real.log (1 + q (k + (K + m))) ≤ 2 * (-q (k + (K + m))) := by
      intro k
      have hidx : k + (K + m) = (k + K) + m := by omega
      have hk_ge : -1 / 2 ≤ q (k + (K + m)) := by
        rw [hidx]
        exact (hK (k + K) (Nat.le_add_left K k)).le
      have hk_le : q (k + (K + m)) ≤ 0 := (hq _ (by omega)).2
      have hpos : 0 < 1 + q (k + (K + m)) := by linarith
      have h12 : (1 / 2 : ℝ) ≤ 1 + q (k + (K + m)) := by linarith
      have hlog_le0 : Real.log (1 + q (k + (K + m))) ≤ 0 :=
        Real.log_nonpos hpos.le (by linarith)
      have hlog_ge : 1 - (1 + q (k + (K + m)))⁻¹ ≤ Real.log (1 + q (k + (K + m))) :=
        Real.one_sub_inv_le_log_of_pos hpos
      have hinv_le : (1 + q (k + (K + m)))⁻¹ - 1 ≤ 2 * (-q (k + (K + m))) := by
        have hrew : (1 + q (k + (K + m)))⁻¹ - 1 = (-q (k + (K + m))) / (1 + q (k + (K + m))) := by
          field_simp [hpos.ne']
          ring
        rw [hrew, div_le_iff₀ hpos]
        nlinarith
      exact ⟨by linarith, by linarith⟩
    have hsum_maj : Summable (fun k ↦ 2 * (-q (k + (K + m)))) :=
      (((summable_nat_add_iff (K + m)).mpr hsum).neg).mul_left 2
    have hsum_neg : Summable (fun k ↦ -Real.log (1 + q (k + (K + m)))) :=
      Summable.of_nonneg_of_le (fun k ↦ (hbound k).1) (fun k ↦ (hbound k).2) hsum_maj
    have hsum_tail : Summable (fun k ↦ Real.log (1 + q (k + (K + m)))) := by
      simpa only [neg_neg] using hsum_neg.neg
    exact (summable_nat_add_iff (K + m)).mp hsum_tail

private lemma not_summable_iff_tendsto_sum_Icc_atBot {N : ℕ} {q : ℕ → ℝ}
    (hq : ∀ k ≥ N, -1 < q k ∧ q k ≤ 0) :
    ¬ Summable q ↔
      Filter.Tendsto (fun n ↦ ∑ k ∈ Finset.Icc N n, q k) Filter.atTop Filter.atBot := by
  let g : ℕ → ℝ := fun k ↦ -q (k + N)
  have hg_nonneg : ∀ k : ℕ, 0 ≤ g k := fun k ↦ by
    change 0 ≤ -q (k + N)
    linarith [(hq (k + N) (by omega)).2]
  let S : ℕ → ℝ := fun r ↦ ∑ k ∈ Finset.range r, g k
  have hS_mono : Monotone S := monotone_nat_of_le_succ fun r ↦ by
    change ∑ k ∈ Finset.range r, g k ≤ ∑ k ∈ Finset.range (r + 1), g k
    rw [Finset.sum_range_succ]
    linarith [hg_nonneg r]
  have hsum_iff : ¬ Summable q ↔ ¬ BddAbove (Set.range S) := by
    have hs1 : Summable q ↔ Summable g := by
      rw [← summable_nat_add_iff N]
      exact summable_neg_iff.symm
    have hs2 : Summable g ↔ BddAbove (Set.range S) := by
      constructor
      · intro hg
        refine ⟨∑' k, g k, Set.forall_mem_range.mpr fun r ↦ ?_⟩
        exact hg.sum_le_tsum (Finset.range r) (fun k _ ↦ hg_nonneg k)
      · rintro ⟨B, hB⟩
        exact summable_of_sum_range_le hg_nonneg fun r ↦ hB (Set.mem_range_self r)
    exact (hs1.trans hs2).not
  have hnb_iff : ¬ BddAbove (Set.range S) ↔ Tendsto S atTop atTop := by
    constructor
    · intro hnb
      rw [tendsto_atTop_atTop]
      intro B
      rcases not_bddAbove_iff.mp hnb B with ⟨_, ⟨r, rfl⟩, hBr⟩
      exact ⟨r, fun n hn ↦ hBr.le.trans (hS_mono hn)⟩
    · intro ht ⟨B, hB⟩
      obtain ⟨r, hr⟩ := tendsto_atTop_atTop.mp ht (B + 1)
      linarith [hr r le_rfl, hB (Set.mem_range_self r)]
  have hS_iff : Tendsto S atTop atTop ↔
      Tendsto (fun n ↦ ∑ k ∈ Finset.Icc N n, q k) atTop atBot := by
    have heq : ∀ n ≥ N, S (n + 1 - N) = -(∑ k ∈ Finset.Icc N n, q k) := by
      intro n hn
      dsimp only [S, g]
      rw [← Ico_add_one_eq_Icc, Finset.sum_Ico_eq_sum_range, Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.add_comm N k]
    have hshift : Tendsto S atTop atTop ↔
        Tendsto (fun n ↦ S (n + 1 - N)) atTop atTop := by
      constructor
      · intro ht
        exact ht.comp ((tendsto_sub_atTop_nat N).comp (tendsto_add_atTop_nat 1))
      · intro ht
        have ht1 : Tendsto (fun r ↦ S (r + 1)) atTop atTop := by
          refine (ht.comp (tendsto_add_atTop_nat N)).congr fun r ↦ ?_
          dsimp only [Function.comp_apply]
          rw [show r + N + 1 - N = r + 1 by omega]
        exact (tendsto_add_atTop_iff_nat 1).mp ht1
    rw [hshift, ← tendsto_neg_atTop_iff]
    refine tendsto_congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [heq n hn]
  exact hsum_iff.trans (hnb_iff.trans hS_iff)

/-- When `-1 < q_k ≤ 0` for `k ≥ N`, `∏_{k=N}^n (1 + q_k) → 0` iff `∑_{k=N}^n q_k → -∞` as
`n → ∞`. -/
theorem tendsto_prod_one_add_zero_iff_tendsto_sum_atBot {N : ℕ} {q : ℕ → ℝ}
    (hq : ∀ k ≥ N, -1 < q k ∧ q k ≤ 0) :
    Filter.Tendsto (fun n ↦ ∏ k ∈ Finset.Icc N n, (1 + q k)) Filter.atTop (nhds 0) ↔
      Filter.Tendsto (fun n ↦ ∑ k ∈ Finset.Icc N n, q k) Filter.atTop Filter.atBot := by
  have hprod_iff :
      Tendsto (fun n ↦ ∏ k ∈ Finset.Icc N n, (1 + q k)) atTop (𝓝 0) ↔
        ¬ ConvergesInfProd N q := by
    constructor
    · intro hzero hconv
      rw [convergesInfProd_iff] at hconv
      rcases hconv with ⟨N', hNN', _, P, hPne, hP⟩
      have heq : (fun n ↦ ∏ k ∈ Finset.Icc N n, (1 + q k)) =ᶠ[atTop]
          fun n ↦ (∏ k ∈ Finset.Ico N N', (1 + q k)) *
            ∏ k ∈ Finset.Icc N' n, (1 + q k) := by
        filter_upwards [eventually_ge_atTop N'] with n hn
        exact prod_Icc_split hNN' hn (fun k ↦ 1 + q k)
      have hC_pos : 0 < ∏ k ∈ Finset.Ico N N', (1 + q k) :=
        Finset.prod_pos fun k hk ↦ by linarith [(hq k (Finset.mem_Ico.mp hk).1).1]
      have hlim : Tendsto (fun n ↦ ∏ k ∈ Finset.Icc N n, (1 + q k)) atTop
          (𝓝 ((∏ k ∈ Finset.Ico N N', (1 + q k)) * P)) :=
        (tendsto_const_nhds.mul hP).congr' heq.symm
      have hprod0 : (∏ k ∈ Finset.Ico N N', (1 + q k)) * P = 0 :=
        tendsto_nhds_unique hlim hzero
      exact hPne ((mul_eq_zero.mp hprod0).resolve_left hC_pos.ne')
    · intro hnot
      exact (not_convergesInfProd_iff_tendsto_prod_zero hq).mp hnot N le_rfl
  rw [hprod_iff, convergesInfProd_iff_summable hq, not_summable_iff_tendsto_sum_Icc_atBot hq]

/-- `Finset.Ico` variant of `tendsto_prod_one_add_zero_iff_tendsto_sum_atBot`: when `-1 < q_k ≤ 0`
for `k ≥ m`, `∏_{k=m}^{n-1} (1 + q_k) → 0` iff `∑_{k=m}^{n-1} q_k → -∞` as `n → ∞`. -/
theorem tendsto_prod_Ico_one_add_zero_iff_tendsto_sum_Ico_atBot {m : ℕ} {q : ℕ → ℝ}
    (hq : ∀ k ≥ m, -1 < q k ∧ q k ≤ 0) :
    Filter.Tendsto (fun n ↦ ∏ k ∈ Finset.Ico m n, (1 + q k)) Filter.atTop (nhds 0) ↔
      Filter.Tendsto (fun n ↦ ∑ k ∈ Finset.Ico m n, q k) Filter.atTop Filter.atBot := by
  rw [← tendsto_add_atTop_iff_nat (f := fun n ↦ ∏ k ∈ Finset.Ico m n, (1 + q k)) 1,
    ← tendsto_add_atTop_iff_nat (f := fun n ↦ ∑ k ∈ Finset.Ico m n, q k) 1]
  simp only [Ico_add_one_eq_Icc]
  exact tendsto_prod_one_add_zero_iff_tendsto_sum_atBot hq

/-! ### Lemma 2: Divergence of weighted forward-difference products to zero -/

/-- Intermediate divergence (Eq. (6)): if `y` is positive and nonincreasing on `[m, ∞)` with
`y_k → 0` as `k → ∞`, then `∑_{j=m}^k (Δ y_j / y_j) → -∞` as `k → ∞`. -/
theorem tendsto_sum_fwdDiff_div_atBot {m : ℕ} {y : ℕ → ℝ}
    (hy_pos : ∀ k ≥ m, 0 < y k) (hy_anti : ∀ k ≥ m, fwdDiff y k ≤ 0)
    (hy_zero : Filter.Tendsto y Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ ∑ j ∈ Finset.Icc m k, (fwdDiff y j / y j))
      Filter.atTop Filter.atBot := by
  by_cases hbound : ∃ c : ℝ, 0 < c ∧ ∀ k ≥ m, c ≤ y (k + 1) / y k
  · rcases hbound with ⟨c, hc_pos, hratio⟩
    have hstep : ∀ j ≥ m,
        -fwdDiff (fun i ↦ Real.log (y i)) j ≤ -(1 / c) * (fwdDiff y j / y j) := by
      intro j hj
      have hj0 : 0 < y j := hy_pos j hj
      have hj1 : 0 < y (j + 1) := hy_pos (j + 1) (by omega)
      have hlog : Real.log (y j / y (j + 1)) ≤ y j / y (j + 1) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hj0 hj1)
      have hlog_eq : Real.log (y j / y (j + 1)) = -fwdDiff (fun i ↦ Real.log (y i)) j := by
        rw [Real.log_div hj0.ne' hj1.ne', fwdDiff_apply]
        ring
      have hrhs_eq : y j / y (j + 1) - 1 = (-(fwdDiff y j / y j)) * (y j / y (j + 1)) := by
        rw [fwdDiff_apply]
        field_simp [hj0.ne', hj1.ne']
        ring
      have hinv : y j / y (j + 1) ≤ 1 / c := by
        have h1 := one_div_le_one_div_of_le hc_pos (hratio j hj)
        have h2 : 1 / (y (j + 1) / y j) = y j / y (j + 1) := by
          field_simp [hj0.ne', hj1.ne']
        rwa [h2] at h1
      have hnonneg : 0 ≤ -(fwdDiff y j / y j) := by
        have hd : fwdDiff y j / y j ≤ 0 := div_nonpos_of_nonpos_of_nonneg (hy_anti j hj) hj0.le
        linarith
      have hmul : (-(fwdDiff y j / y j)) * (y j / y (j + 1)) ≤
          (-(fwdDiff y j / y j)) * (1 / c) :=
        mul_le_mul_of_nonneg_left hinv hnonneg
      rw [hlog_eq, hrhs_eq] at hlog
      linarith
    have hsum_le : ∀ k ≥ m,
        ∑ j ∈ Finset.Icc m k, (fwdDiff y j / y j) ≤
          c * (Real.log (y (k + 1)) - Real.log (y m)) := by
      intro k hk
      have hsum1 : ∑ j ∈ Finset.Icc m k, (-fwdDiff (fun i ↦ Real.log (y i)) j) ≤
          ∑ j ∈ Finset.Icc m k, (-(1 / c) * (fwdDiff y j / y j)) :=
        Finset.sum_le_sum fun j hj ↦ hstep j (Finset.mem_Icc.mp hj).1
      have htele : ∑ j ∈ Finset.Icc m k, (-fwdDiff (fun i ↦ Real.log (y i)) j) =
          Real.log (y m) - Real.log (y (k + 1)) := by
        rw [Finset.sum_neg_distrib, ← Ico_add_one_eq_Icc,
          sum_fwdDiff_Ico (fun i ↦ Real.log (y i)) (by omega)]
        ring
      rw [htele, ← Finset.mul_sum] at hsum1
      have hmul := mul_le_mul_of_nonneg_left hsum1 hc_pos.le
      have hcancel : c * (-(1 / c) * ∑ j ∈ Finset.Icc m k, (fwdDiff y j / y j)) =
          -(∑ j ∈ Finset.Icc m k, (fwdDiff y j / y j)) := by
        field_simp [hc_pos.ne']
      rw [hcancel] at hmul
      linarith
    have hy_gt : Tendsto (fun k ↦ y (k + 1)) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hy_zero.comp (tendsto_add_atTop_nat 1), ?_⟩
      filter_upwards [eventually_ge_atTop m] with k hk
      exact hy_pos (k + 1) (by omega)
    have hlog_bot : Tendsto (fun k ↦ Real.log (y (k + 1))) atTop atBot :=
      Real.tendsto_log_nhdsGT_zero.comp hy_gt
    have hsub_bot : Tendsto (fun k ↦ Real.log (y (k + 1)) - Real.log (y m)) atTop atBot :=
      (tendsto_atBot_add_const_right _ (-Real.log (y m)) hlog_bot).congr
        fun k ↦ (sub_eq_add_neg _ _).symm
    have hrhs_bot : Tendsto (fun k ↦ c * (Real.log (y (k + 1)) - Real.log (y m))) atTop atBot :=
      hsub_bot.const_mul_atBot hc_pos
    exact tendsto_atBot_mono' atTop (eventually_ge_atTop m |>.mono fun k hk ↦ hsum_le k hk) hrhs_bot
  · push Not at hbound
    have hnonpos : ∀ j ≥ m, fwdDiff y j / y j ≤ 0 := fun j hj ↦
      div_nonpos_of_nonpos_of_nonneg (hy_anti j hj) (hy_pos j hj).le
    have hstep_neg : ∀ r : ℕ,
        ∃ K ≥ m, ∑ j ∈ Finset.Icc m K, (fwdDiff y j / y j) ≤ -(r : ℝ) / 2 := by
      intro r
      induction r with
      | zero =>
        refine ⟨m, le_rfl, ?_⟩
        rw [Finset.Icc_self, Finset.sum_singleton]
        simpa only [Nat.cast_zero, neg_zero, zero_div] using hnonpos m le_rfl
      | succ r ih =>
        rcases ih with ⟨K, hmK, hK⟩
        let s : Finset ℝ := (Finset.Icc m K).image (fun j ↦ y (j + 1) / y j)
        have hs_ne : s.Nonempty := ⟨y (m + 1) / y m,
          Finset.mem_image.mpr ⟨m, Finset.left_mem_Icc.mpr hmK, rfl⟩⟩
        let μ : ℝ := s.min' hs_ne
        have hμ_pos : 0 < μ := by
          rw [Finset.lt_min'_iff]
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
          have hmj : m ≤ j := (Finset.mem_Icc.mp hj).1
          exact div_pos (hy_pos (j + 1) (by omega)) (hy_pos j hmj)
        let c : ℝ := min (1 / 2) μ
        have hc_pos : 0 < c := lt_min (by norm_num) hμ_pos
        obtain ⟨k, hmk, hk_lt⟩ := hbound c hc_pos
        have hk_gt : K < k := by
          by_contra hle
          have hkK : k ≤ K := Nat.not_lt.mp hle
          have hmem : y (k + 1) / y k ∈ s :=
            Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hmk, hkK⟩, rfl⟩
          have hle_min : c ≤ y (k + 1) / y k :=
            (min_le_right _ _).trans (Finset.min'_le s _ hmem)
          linarith
        have hk_diff_lt : fwdDiff y k / y k < -1 / 2 := by
          rw [(neg_one_lt_fwdDiff_div_of_pos (hy_pos k hmk) (hy_pos (k + 1) (by omega))).2]
          have hc_le : c ≤ 1 / 2 := min_le_left _ _
          linarith
        have hk_notin : k ∉ Finset.Icc m K := by
          rw [Finset.mem_Icc]
          omega
        have hsub : insert k (Finset.Icc m K) ⊆ Finset.Icc m k := by
          intro j hj
          rw [Finset.mem_insert, Finset.mem_Icc] at hj
          rw [Finset.mem_Icc]
          rcases hj with rfl | ⟨hmj, hjK⟩ <;> omega
        have hsum_cmp : ∑ j ∈ Finset.Icc m k, (fwdDiff y j / y j) ≤
            ∑ j ∈ insert k (Finset.Icc m K), (fwdDiff y j / y j) := by
          refine Finset.sum_le_sum_of_subset_of_nonpos hsub ?_
          intro j hj _
          exact hnonpos j (Finset.mem_Icc.mp hj).1
        rw [Finset.sum_insert hk_notin] at hsum_cmp
        refine ⟨k, hmk, ?_⟩
        have hcast : -((r + 1 : ℕ) : ℝ) / 2 = -(r : ℝ) / 2 + (-1 / 2) := by
          push_cast
          ring
        linarith
    rw [tendsto_atTop_atBot]
    intro B
    obtain ⟨r, hr⟩ := exists_nat_gt (-2 * B)
    obtain ⟨K, _, hK⟩ := hstep_neg r
    refine ⟨K, fun k hk ↦ ?_⟩
    have hsub : Finset.Icc m K ⊆ Finset.Icc m k := Finset.Icc_subset_Icc_right hk
    have hmono : ∑ j ∈ Finset.Icc m k, (fwdDiff y j / y j) ≤
        ∑ j ∈ Finset.Icc m K, (fwdDiff y j / y j) := by
      refine Finset.sum_le_sum_of_subset_of_nonpos hsub ?_
      intro j hj _
      exact hnonpos j (Finset.mem_Icc.mp hj).1
    linarith

/-- `Finset.Ico` variant of `tendsto_sum_fwdDiff_div_atBot`: if `y` is positive and nonincreasing
on `[m, ∞)` with `y_k → 0` as `k → ∞`, then `∑_{j=m}^{k-1} (Δ y_j / y_j) → -∞` as `k → ∞`. -/
theorem tendsto_sum_Ico_fwdDiff_div_atBot {m : ℕ} {y : ℕ → ℝ}
    (hy_pos : ∀ k ≥ m, 0 < y k) (hy_anti : ∀ k ≥ m, fwdDiff y k ≤ 0)
    (hy_zero : Filter.Tendsto y Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ ∑ j ∈ Finset.Ico m k, (fwdDiff y j / y j))
      Filter.atTop Filter.atBot := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [Ico_add_one_eq_Icc]
  exact tendsto_sum_fwdDiff_div_atBot hy_pos hy_anti hy_zero

/-- Lemma 2: if `y` is positive and nonincreasing on `[m, ∞)` with `y_k → 0`,
and `M ∈ (0, 1)`, then `∏_{j=m}^k (1 + M * (Δ y_j / y_j)) → 0` as `k → ∞`. -/
theorem tendsto_prod_Icc_one_add_mul_fwdDiff_div_zero {m : ℕ} {y : ℕ → ℝ} {M : ℝ}
    (hy_pos : ∀ k ≥ m, 0 < y k) (hy_anti : ∀ k ≥ m, fwdDiff y k ≤ 0)
    (hy_zero : Filter.Tendsto y Filter.atTop (nhds 0)) (hM : M ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun k ↦ ∏ j ∈ Finset.Icc m k, (1 + M * (fwdDiff y j / y j)))
      Filter.atTop (nhds 0) := by
  let q : ℕ → ℝ := fun j ↦ M * (fwdDiff y j / y j)
  have hq : ∀ j ≥ m, -1 < q j ∧ q j ≤ 0 := by
    intro j hj
    have hlt : -1 < fwdDiff y j / y j :=
      (neg_one_lt_fwdDiff_div_of_pos (hy_pos j hj) (hy_pos (j + 1) (by omega))).1
    have hle : fwdDiff y j / y j ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (hy_anti j hj) (hy_pos j hj).le
    refine ⟨?_, ?_⟩
    · have : -M < M * (fwdDiff y j / y j) := by nlinarith [hM.1]
      linarith [hM.2]
    · exact mul_nonpos_of_nonneg_of_nonpos hM.1.le hle
  rw [tendsto_prod_one_add_zero_iff_tendsto_sum_atBot hq]
  have hmul : (fun k ↦ ∑ j ∈ Finset.Icc m k, q j) =
      fun k ↦ M * ∑ j ∈ Finset.Icc m k, (fwdDiff y j / y j) := by
    ext k
    exact (Finset.mul_sum _ _ _).symm
  rw [hmul]
  exact (tendsto_sum_fwdDiff_div_atBot hy_pos hy_anti hy_zero).const_mul_atBot hM.1

/-- Lemma 2, `Finset.Ico` form: if `y` is positive and nonincreasing on `[m, ∞)`
with `y_k → 0`, and `M ∈ (0, 1)`, then `∏_{j=m}^{k-1} (1 + M * (Δ y_j / y_j)) → 0` as
`k → ∞`. -/
theorem tendsto_prod_Ico_one_add_mul_fwdDiff_div_zero {m : ℕ} {y : ℕ → ℝ} {M : ℝ}
    (hy_pos : ∀ k ≥ m, 0 < y k) (hy_anti : ∀ k ≥ m, fwdDiff y k ≤ 0)
    (hy_zero : Filter.Tendsto y Filter.atTop (nhds 0)) (hM : M ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun k ↦ ∏ j ∈ Finset.Ico m k, (1 + M * (fwdDiff y j / y j)))
      Filter.atTop (nhds 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [Ico_add_one_eq_Icc]
  exact tendsto_prod_Icc_one_add_mul_fwdDiff_div_zero hy_pos hy_anti hy_zero hM

end Papers.arxiv_2011_12048

end
