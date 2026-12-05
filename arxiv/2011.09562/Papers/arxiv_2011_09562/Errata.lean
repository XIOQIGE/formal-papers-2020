module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Dahan Kassim, Nasser Eddine Tatar,
   "Convergence of solutions of fractional differential equations to power-type functions",
   arXiv:2011.09562, https://arxiv.org/abs/2011.09562. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HilferFractional.WeightedSpace
public import PaperLib.Analysis.ODE.BihariOsgood
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Source Statement Discrepancies and Sharp Repairs (`arXiv:2011.09562`)

Provides compiling Lean counterexamples on canonical carriers (satisfying every standing and local
assumption of `kassim.tex`) and sharp repaired theorems for all four
compiled-source statement discrepancies in `arXiv:2011.09562`:

1. **Power-rule exponent and boundary discrepancies (`\label{pro:2.2.1}`, lines 265–277)**:
   - `riemannLiouvilleIntegral_power_counterexample`,
     `not_riemannLiouvilleIntegral_power_exponent_add_one`,
     `riemannLiouvilleIntegral_sub_rpow_eq`: the Riemann–Liouville fractional integral of
     `(t - a)^(β - 1)` has power `(τ - a)^(α + β - 1)` rather than `(τ - a)^(α + β + 1)` (disproved
     at `(α, β, a, τ) = (1, 1, 0, 2)` where `2 ≠ 8`).
   - `caputoDeriv_power_counterexample`, `not_caputoDeriv_power_unrestricted`,
     `caputoDeriv_sub_rpow_repaired`, `caputoDeriv_sub_rpow_one_eq_zero`:
     the Caputo derivative power rule `({}^C D_{a^+}^α (t ↦ (t - a)^(β - 1)))(τ) =
     (Γ(β) / Γ(β - α)) (τ - a)^(β - α - 1)` requires `β > 1` when `0 ≤ α < 1`, failing at
     `(α, β, a, τ) = (1 / 2, 1, 0, 1)` where `({}^C D_{0^+}^{1/2} 1)(1) = 0 ≠ Γ(1) / Γ(1 / 2)`.
2. **Fractional L'Hôpital rule (`\label{lem:4.1.1}`, lines 342–395)**:
   - `caputoLHopitalCounterexample`, `contDiffOn_caputoLHopitalCounterexample`,
     `absolutelyContinuousOnInterval_caputoLHopitalCounterexample`,
     `caputoDeriv_caputoLHopitalCounterexample`, `memWeightedContDiffOn_caputoDeriv_counterexample`,
     `tendsto_caputoLHopitalCounterexample_div_rpow`,
     `not_exists_tendsto_caputoDeriv_counterexample`,
     `not_integrableOn_riemannLiouvilleDeriv_deriv_counterexample`:
     `x(τ) = (I_{0^+}^{1/2} sin)(τ)` satisfies `x ∈ C^1([0, b]) ⊆ AC([0, b])` and
     `{}^C D_{0^+}^{1/2} x = sin ∈ C_0^1([0, b])` for all `b > 0`, with `x(τ) / τ^(1/2) → 0`,
     while `({}^C D_{0^+}^{1/2} x)(τ) = sin τ` has no limit as `τ → ∞` and
     `D_{0^+}^{1/2} x' = cos ∉ L^1(0, ∞)`.
   - `caputo_lhopital_repaired`: sharp repaired Caputo L'Hôpital theorem under the explicit
     existence of `lim_{τ → ∞} ({}^C D_{0^+}^α x)(τ) = L`.
3. **Hölder–Beta integral inequality (`\label{lem:rec2}`, lines 481–495)**:
   - `holderBeta_counterexample`, `not_holderBeta_unpowered_constant`: at
     `(υ, λ, r, p, g, τ) = (2, 0, 2, 2, 1, 1)`, the integral equals `1 / 2` whereas using
     `K_{p(υ - 1) + 1, pλ} = K_{3, 0} = 1 / 3` without the `1 / p` exponent yields `1 / 3`.
   - `holderBeta_repaired`: sharp repaired Hölder–Beta inequality with constant
     `K_{p(υ - 1) + 1, pλ}^(1 / p)`.
4. **Nonlinear Bihari-type power inequality (`\label{lem:res1}`, lines 497–518)**:
   - `bihariRpow_K1_counterexample`, `bihariRpow_K2_counterexample`: concrete disproofs on
     `ODE.bihariPrimitive` and `Function.invFunOn ... (Ioi 0)` showing that both `K₁` and `K₂`
     must be raised to the `q`-th power inside `E(2^(q - 1) K₁^q) + 2^(q - 1) K₂^q ∫ 0..τ h^q`.
   - `bihari_rpow_le_of_mem_image`, `bihari_rpow_le`: sharp repaired Bihari-type power
     inequalities with `2^(q - 1) K₁^q` and `2^(q - 1) K₂^q`.

## Source correspondence

* `kassim.tex`:
  - `\label{pro:2.2.1}` (lines 265–277): `riemannLiouvilleIntegral_power_counterexample`,
    `riemannLiouvilleIntegral_sub_rpow_eq`, `caputoDeriv_power_counterexample`,
    `caputoDeriv_sub_rpow_repaired`, `caputoDeriv_sub_rpow_one_eq_zero`.
  - `\label{lem:4.1.1}` (lines 342–395): `caputoLHopitalCounterexample` and its regularity,
    asymptotic, and non-integrability theorems, together with `caputo_lhopital_repaired`.
  - `\label{lem:rec2}` (lines 481–495): `holderBeta_counterexample` and `holderBeta_repaired`.
  - `\label{lem:res1}` (lines 497–518): `bihariRpow_K1_counterexample`,
    `bihariRpow_K2_counterexample`, `bihari_rpow_le_of_mem_image`, and `bihari_rpow_le`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal Interval NNReal Topology

namespace Papers.arxiv_2011_09562

/-! ### 1. Fractional Power Rules (`\label{pro:2.2.1}`) -/

section PowerRules

/-- Concrete counterexample to the fractional power integral formula with exponent `α + β + 1`:
at `(α, β, a, τ) = (1, 1, 0, 2)`, `(I_{0^+}^1 (t ↦ (t - 0)^(1 - 1)))(2) = 2`, whereas
`(Γ(1) / Γ(1 + 1)) * (2 - 0)^(1 + 1 + 1) = 8`. -/
theorem riemannLiouvilleIntegral_power_counterexample :
    riemannLiouvilleIntegral 1 0 (fun τ : ℝ ↦ (τ - 0) ^ ((1 : ℝ) - 1)) 2 = 2 ∧
      Real.Gamma 1 / Real.Gamma (1 + 1) * (2 - 0) ^ ((1 : ℝ) + 1 + 1) = 8 ∧
      riemannLiouvilleIntegral 1 0 (fun τ : ℝ ↦ (τ - 0) ^ ((1 : ℝ) - 1)) 2 ≠
        Real.Gamma 1 / Real.Gamma (1 + 1) * (2 - 0) ^ ((1 : ℝ) + 1 + 1) := by
  have hlhs : riemannLiouvilleIntegral 1 0 (fun τ : ℝ ↦ (τ - 0) ^ ((1 : ℝ) - 1)) 2 = 2 := by
    rw [riemannLiouvilleIntegral_sub_rpow one_pos (by norm_num) (by norm_num : (0 : ℝ) < 2)]
    norm_num
  exact ⟨hlhs, by norm_num, by rw [hlhs]; norm_num⟩

/-- Negation of the universal fractional power integral identity with exponent `α + β + 1`. -/
theorem not_riemannLiouvilleIntegral_power_exponent_add_one :
    ¬ ∀ α β a τ : ℝ, 0 < α → 0 < β → a < τ →
      riemannLiouvilleIntegral α a (fun t ↦ (t - a) ^ (β - 1)) τ =
        Real.Gamma β / Real.Gamma (β + α) * (τ - a) ^ (α + β + 1) :=
  fun h ↦ riemannLiouvilleIntegral_power_counterexample.2.2
    (h 1 1 0 2 one_pos one_pos (by norm_num))

/-- Sharp repaired Riemann–Liouville fractional power integral identity: for `α > 0`, `β > 0`,
and `a < τ`, `(I_{a^+}^α (t ↦ (t - a)^(β - 1)))(τ) = (Γ(β) / Γ(β + α)) * (τ - a)^(α + β - 1)`. -/
theorem riemannLiouvilleIntegral_sub_rpow_eq {α β a τ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (haτ : a < τ) :
    riemannLiouvilleIntegral α a (fun t ↦ (t - a) ^ (β - 1)) τ =
      Real.Gamma β / Real.Gamma (β + α) * (τ - a) ^ (α + β - 1) := by
  rw [riemannLiouvilleIntegral_sub_rpow hα (by linarith) haτ,
    show β - 1 + 1 = β by ring, show α + (β - 1) + 1 = β + α by ring,
    show α + (β - 1) = α + β - 1 by ring]

/-- Concrete counterexample to the unrestricted Caputo power differentiation formula at
`(α, β, a, τ) = (1 / 2, 1, 0, 1)`: `({}^C D_{0^+}^{1/2} (t ↦ (t - 0)^(1 - 1)))(1) = 0`, whereas
`(Γ(1) / Γ(1 - 1 / 2)) * (1 - 0)^(1 - 1 / 2 - 1) ≠ 0`. -/
theorem caputoDeriv_power_counterexample :
    caputoDeriv (1 / 2) 0 (fun τ : ℝ ↦ (τ - 0) ^ ((1 : ℝ) - 1)) 1 = 0 ∧
      caputoDeriv (1 / 2) 0 (fun τ : ℝ ↦ (τ - 0) ^ ((1 : ℝ) - 1)) 1 ≠
        (Real.Gamma 1 / Real.Gamma (1 - 1 / 2)) * (1 - 0) ^ ((1 : ℝ) - 1 / 2 - 1) := by
  have hlhs : caputoDeriv (1 / 2) 0 (fun τ : ℝ ↦ (τ - 0) ^ ((1 : ℝ) - 1)) 1 = 0 := by
    rw [show (fun τ : ℝ ↦ (τ - 0) ^ ((1 : ℝ) - 1)) = fun _ : ℝ ↦ (1 : ℝ) by ext τ; simp,
      caputoDeriv_const]
  have hG : 0 < Real.Gamma (1 - 1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  exact ⟨hlhs, by rw [hlhs]; positivity⟩

/-- Negation of the unrestricted Caputo power differentiation identity across all `β > 0`. -/
theorem not_caputoDeriv_power_unrestricted :
    ¬ ∀ α β a τ : ℝ, 0 ≤ α → 0 < β → a < τ →
      caputoDeriv α a (fun t ↦ (t - a) ^ (β - 1)) τ =
        Real.Gamma β / Real.Gamma (β - α) * (τ - a) ^ (β - α - 1) :=
  fun h ↦ caputoDeriv_power_counterexample.2 (h (1 / 2) 1 0 1 (by norm_num) one_pos zero_lt_one)

/-- Sharp repaired Caputo fractional power differentiation identity for `α < 1`, `β > 1`, and
`a < τ`: `({}^C D_{a^+}^α (t ↦ (t - a)^(β - 1)))(τ) = (Γ(β) / Γ(β - α)) * (τ - a)^(β - α - 1)`. -/
theorem caputoDeriv_sub_rpow_repaired {α β a τ : ℝ}
    (hα1 : α < 1) (hβ : 1 < β) (haτ : a < τ) :
    caputoDeriv α a (fun t ↦ (t - a) ^ (β - 1)) τ =
      Real.Gamma β / Real.Gamma (β - α) * (τ - a) ^ (β - α - 1) := by
  rw [caputoDeriv_sub_rpow hα1 (sub_pos.mpr hβ) haτ,
    show β - 1 + 1 = β by ring, show β - 1 - α = β - α - 1 by ring]

/-- At `β = 1`, the Caputo fractional derivative of `t ↦ (t - a)^(1 - 1)` vanishes identically. -/
theorem caputoDeriv_sub_rpow_one_eq_zero (α a τ : ℝ) :
    caputoDeriv α a (fun t : ℝ ↦ (t - a) ^ ((1 : ℝ) - 1)) τ = 0 := by
  have hfun : (fun t : ℝ ↦ (t - a) ^ ((1 : ℝ) - 1)) = fun _ : ℝ ↦ (1 : ℝ) := by ext t; simp
  rw [hfun, caputoDeriv_const]

end PowerRules

/-! ### 2. Fractional L'Hôpital Rule (`\label{lem:4.1.1}`) -/

section CaputoLHopital

/-- Counterexample to the unguarded Caputo L'Hôpital rule:
`x(τ) = (I_{0^+}^{1/2} sin)(τ)`. -/
noncomputable def caputoLHopitalCounterexample (τ : ℝ) : ℝ :=
  riemannLiouvilleIntegral (1 / 2) 0 Real.sin τ

/-- Definitional unfolding of `caputoLHopitalCounterexample`. -/
lemma caputoLHopitalCounterexample_def (τ : ℝ) :
    caputoLHopitalCounterexample τ = riemannLiouvilleIntegral (1 / 2) 0 Real.sin τ := rfl

private lemma intervalIntegrable_sub_rpow_left {p a b : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun s : ℝ ↦ (b - s) ^ p) volume a b := by
  have h0 : IntervalIntegrable (fun w : ℝ ↦ w ^ p) volume 0 (b - a) :=
    intervalIntegral.intervalIntegrable_rpow' hp
  simpa [sub_self] using (h0.comp_sub_left b).symm

private lemma integrableOn_sub_rpow_left_Ioo {p a b : ℝ} (hp : -1 < p) (hab : a ≤ b) :
    IntegrableOn (fun s : ℝ ↦ (b - s) ^ p) (Ioo a b) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp
    (intervalIntegrable_sub_rpow_left hp)

private lemma ibp_sub_rpow_mul {p τ : ℝ} {g g' : ℝ → ℝ} (hp : 0 < p) (hτ : 0 < τ)
    (hg : ContinuousOn g [[(0 : ℝ), τ]]) (hgg' : ∀ s ∈ Ioo 0 τ, HasDerivAt g (g' s) s)
    (hg' : IntervalIntegrable g' volume 0 τ) :
    (∫ s in (0 : ℝ)..τ, (τ - s) ^ (p - 1) * g s) =
      (τ ^ p / p) * g 0 + p⁻¹ * ∫ s in (0 : ℝ)..τ, (τ - s) ^ p * g' s := by
  have hv_cont : ContinuousOn (fun s : ℝ ↦ -(p⁻¹) * (τ - s) ^ p) [[(0 : ℝ), τ]] := by
    rw [uIcc_of_le hτ.le]
    exact continuousOn_const.mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hp.le)
  have hv_deriv : ∀ s ∈ Ioo (min (0 : ℝ) τ) (max (0 : ℝ) τ),
      HasDerivAt (fun s : ℝ ↦ -(p⁻¹) * (τ - s) ^ p) ((τ - s) ^ (p - 1)) s := by
    intro s hs
    rw [min_eq_left hτ.le, max_eq_right hτ.le] at hs
    have hd := ((hasDerivAt_const s τ).sub (hasDerivAt_id' s)).rpow_const
      (p := p) (Or.inl (sub_pos.mpr hs.2).ne')
    refine (hd.const_mul (-(p⁻¹))).congr_deriv ?_
    simp only [Pi.sub_apply]
    rw [show p - 1 = -1 + p by ring, show (0 - 1 : ℝ) = -1 by ring]
    field_simp [hp.ne']
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hg hv_cont (fun s hs ↦ hgg' s (by simpa [hτ.le] using hs)) hv_deriv hg'
    (intervalIntegrable_sub_rpow_left (by linarith))
  have hcomm1 : (∫ s in (0 : ℝ)..τ, (τ - s) ^ (p - 1) * g s) =
      ∫ s in (0 : ℝ)..τ, g s * (τ - s) ^ (p - 1) :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have hcomm2 : (∫ s in (0 : ℝ)..τ, g' s * (-(p⁻¹) * (τ - s) ^ p)) =
      -(p⁻¹) * ∫ s in (0 : ℝ)..τ, (τ - s) ^ p * g' s := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hcomm1, hibp, hcomm2]
  simp only [sub_self, Real.zero_rpow hp.ne', mul_zero, sub_zero]
  ring

private lemma hasDerivAt_max_zero_rpow_three_halves (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max t 0) ^ (3 / 2 : ℝ))
      ((3 / 2 : ℝ) * (max τ 0) ^ (1 / 2 : ℝ)) τ := by
  rcases lt_trichotomy τ 0 with hτ | rfl | hτ
  · have hev : (fun t : ℝ ↦ (max t 0) ^ (3 / 2 : ℝ)) =ᶠ[𝓝 τ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hτ] with t ht
      simp [max_eq_right (mem_Iio.mp ht).le]
    rw [show (3 / 2 : ℝ) * (max τ 0) ^ (1 / 2 : ℝ) = 0 by simp [max_eq_right hτ.le] ]
    exact (hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [show (3 / 2 : ℝ) * (max (0 : ℝ) 0) ^ (1 / 2 : ℝ) = 0 by simp,
      hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (1 / 2 : ℝ)) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((continuous_abs.rpow_const (p := (1 / 2 : ℝ))
        fun _ ↦ Or.inr (by norm_num)).tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm (fun t ↦ ?_) hlim
    simp only [zero_add, max_self, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), sub_zero,
      smul_eq_mul, norm_mul, norm_inv, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (le_max_right t 0) _)]
    rcases le_or_gt t 0 with ht | ht
    · simp [max_eq_right ht, Real.rpow_nonneg (abs_nonneg t)]
    · rw [max_eq_left ht.le, abs_of_pos ht, inv_mul_eq_div, div_le_iff₀ ht]
      nth_rw 3 [← Real.rpow_one t]
      rw [← Real.rpow_add ht, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
  · have hev : (fun t : ℝ ↦ (max t 0) ^ (3 / 2 : ℝ)) =ᶠ[𝓝 τ] fun t ↦ t ^ (3 / 2 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hτ] with t ht
      rw [max_eq_left (mem_Ioi.mp ht).le]
    refine (((hasDerivAt_id' τ).rpow_const (p := (3 / 2 : ℝ))
      (Or.inl hτ.ne')).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [max_eq_left hτ.le]
    norm_num

private lemma hasDerivAt_max_sub_zero_rpow_three_halves (c τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max (t - c) 0) ^ (3 / 2 : ℝ))
      ((3 / 2 : ℝ) * (max (τ - c) 0) ^ (1 / 2 : ℝ)) τ := by
  simpa [Function.comp_def] using
    (hasDerivAt_max_zero_rpow_three_halves (τ - c)).scomp τ ((hasDerivAt_id' τ).sub_const c)

private lemma intervalIntegral_max_sub_zero_rpow_eq {p b τ : ℝ} (hp : 0 < p)
    (hτ : τ ∈ Icc (0 : ℝ) b) :
    (∫ s in (0 : ℝ)..b, (max (τ - s) 0) ^ p * Real.sin s) =
      ∫ s in (0 : ℝ)..τ, (τ - s) ^ p * Real.sin s := by
  have hcont : Continuous (fun s : ℝ ↦ (max (τ - s) 0) ^ p * Real.sin s) :=
    ((continuous_const.sub continuous_id).max continuous_const).rpow_const
      (fun _ ↦ Or.inr hp.le) |>.mul Real.continuous_sin
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 τ) (hcont.intervalIntegrable τ b)]
  have h1 : (∫ s in (0 : ℝ)..τ, (max (τ - s) 0) ^ p * Real.sin s) =
      ∫ s in (0 : ℝ)..τ, (τ - s) ^ p * Real.sin s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hτ.1] at hs
    rw [max_eq_left (sub_nonneg.mpr hs.2)]
  have h2 : (∫ s in τ..b, (max (τ - s) 0) ^ p * Real.sin s) = 0 := by
    have hcongr : (∫ s in τ..b, (max (τ - s) 0) ^ p * Real.sin s) = ∫ _ in τ..b, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hτ.2] at hs
      rw [max_eq_right (sub_nonpos.mpr hs.1), Real.zero_rpow hp.ne', zero_mul]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [h1, h2, add_zero]

private noncomputable def counterexampleRep (b τ : ℝ) : ℝ :=
  (Real.Gamma (1 / 2))⁻¹ * ((4 / 3 : ℝ) * (max τ 0) ^ (3 / 2 : ℝ) -
    (4 / 3 : ℝ) * ∫ s in (0 : ℝ)..b, (max (τ - s) 0) ^ (3 / 2 : ℝ) * Real.sin s)

private lemma eqOn_counterexampleRep {b : ℝ} (hb : 0 < b) :
    EqOn caputoLHopitalCounterexample (counterexampleRep b) (Icc 0 b) := by
  intro τ hτ
  rcases hτ.1.eq_or_lt with rfl | hτ_pos
  · simp only [caputoLHopitalCounterexample_def, riemannLiouvilleIntegral_same,
      counterexampleRep, max_self, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), mul_zero,
      zero_sub]
    have hint0 : (∫ s in (0 : ℝ)..b, (max (0 - s) 0) ^ (3 / 2 : ℝ) * Real.sin s) = 0 := by
      have hcongr : (∫ s in (0 : ℝ)..b, (max (0 - s) 0) ^ (3 / 2 : ℝ) * Real.sin s) =
          ∫ _ in (0 : ℝ)..b, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hb.le] at hs
        rw [max_eq_right (by linarith [hs.1]), Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0),
          zero_mul]
      rw [hcongr, intervalIntegral.integral_zero]
    simp only [zero_sub] at hint0
    rw [hint0]
    ring
  · rw [caputoLHopitalCounterexample_def,
      riemannLiouvilleIntegral_eq_inv_gamma_smul_intervalIntegral Real.sin hτ_pos.le]
    simp only [smul_eq_mul, counterexampleRep]
    congr 1
    have h1 := ibp_sub_rpow_mul (p := (1 / 2 : ℝ)) (g := Real.sin) (g' := Real.cos)
      (by norm_num) hτ_pos Real.continuous_sin.continuousOn (fun s _ ↦ Real.hasDerivAt_sin s)
      (Real.continuous_cos.intervalIntegrable 0 τ)
    have h2 := ibp_sub_rpow_mul (p := (3 / 2 : ℝ)) (g := Real.cos) (g' := fun s ↦ -Real.sin s)
      (by norm_num) hτ_pos Real.continuous_cos.continuousOn (fun s _ ↦ Real.hasDerivAt_cos s)
      (Real.continuous_sin.neg.intervalIntegrable 0 τ)
    simp only [Real.sin_zero, mul_zero, zero_add, Real.cos_zero, mul_one,
      show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at h1 h2
    have hcomm : (∫ s in (0 : ℝ)..τ, (τ - s) ^ (3 / 2 : ℝ) * -Real.sin s) =
        -∫ s in (0 : ℝ)..τ, (τ - s) ^ (3 / 2 : ℝ) * Real.sin s := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [h1, h2, hcomm, max_eq_left hτ_pos.le,
      intervalIntegral_max_sub_zero_rpow_eq (by norm_num : (0 : ℝ) < 3 / 2) hτ]
    norm_num
    ring

/-- On every compact interval `[0, b]` (`b > 0`), `caputoLHopitalCounterexample` is `C^1`. -/
theorem contDiffOn_caputoLHopitalCounterexample {b : ℝ} (hb : 0 < b) :
    ContDiffOn ℝ 1 caputoLHopitalCounterexample (Icc 0 b) := by
  let g : ℝ → ℝ := fun u ↦ (max u 0) ^ (3 / 2 : ℝ)
  let g' : ℝ → ℝ := fun u ↦ (3 / 2 : ℝ) * (max u 0) ^ (1 / 2 : ℝ)
  have hg' : Continuous g' := continuous_const.mul
    ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by norm_num))
  have h1 : ContDiff ℝ 1 g := contDiff_one_iff_deriv.mpr
    ⟨fun u ↦ (hasDerivAt_max_zero_rpow_three_halves u).differentiableAt,
      hg'.congr fun u ↦ (hasDerivAt_max_zero_rpow_three_halves u).deriv.symm⟩
  have h2 : ContDiff ℝ 1
      (fun τ : ℝ ↦ ∫ s in (0 : ℝ)..b, (max (τ - s) 0) ^ (3 / 2 : ℝ) * Real.sin s) :=
    ((h1.comp (contDiff_fst.sub contDiff_snd)).mul
      (Real.contDiff_sin.comp contDiff_snd)).parametric_intervalIntegral (a := 0) (b := b)
  have hrep : ContDiff ℝ 1 (counterexampleRep b) :=
    contDiff_const.mul ((contDiff_const.mul h1).sub (contDiff_const.mul h2))
  exact hrep.contDiffOn.congr (eqOn_counterexampleRep hb)

/-- On every compact interval `[0, b]` (`b > 0`), `caputoLHopitalCounterexample` is absolutely
continuous. -/
theorem absolutelyContinuousOnInterval_caputoLHopitalCounterexample {b : ℝ} (hb : 0 < b) :
    AbsolutelyContinuousOnInterval caputoLHopitalCounterexample 0 b := by
  have hcd := contDiffOn_caputoLHopitalCounterexample hb
  have hcont_deriv : ContinuousOn (derivWithin caputoLHopitalCounterexample (Icc 0 b)) (Icc 0 b) :=
    hcd.continuousOn_derivWithin (uniqueDiffOn_Icc hb) le_rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_deriv
  let C : ℝ≥0 := ⟨max M 0, le_max_right M 0⟩
  have hlip : LipschitzOnWith C caputoLHopitalCounterexample (Icc 0 b) := by
    refine (convex_Icc (0 : ℝ) b).lipschitzOnWith_of_nnNorm_derivWithin_le
      (hcd.differentiableOn one_ne_zero) fun x hx ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hM x hx).trans (le_max_left M 0)
  rw [← uIcc_of_le hb.le] at hlip
  exact hlip.absolutelyContinuousOnInterval

private lemma deriv_caputoLHopitalCounterexample_eq {τ : ℝ} (hτ : 0 < τ) :
    deriv caputoLHopitalCounterexample τ = riemannLiouvilleIntegral (1 / 2) 0 Real.cos τ := by
  let b : ℝ := τ + 1
  have hb : 0 < b := by linarith
  have hτ_mem : τ ∈ Icc (0 : ℝ) b := ⟨hτ.le, by linarith⟩
  have hev : caputoLHopitalCounterexample =ᶠ[𝓝 τ] counterexampleRep b := by
    filter_upwards [Ioo_mem_nhds hτ (by linarith : τ < b)] with t ht
    exact eqOn_counterexampleRep hb (Ioo_subset_Icc_self ht)
  let F : ℝ → ℝ → ℝ := fun t s ↦ (max (t - s) 0) ^ (3 / 2 : ℝ) * Real.sin s
  let F' : ℝ → ℝ → ℝ := fun t s ↦ (3 / 2 : ℝ) * (max (t - s) 0) ^ (1 / 2 : ℝ) * Real.sin s
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) (volume.restrict (Ι 0 b)) := fun t ↦
    (((continuous_const.sub continuous_id).max continuous_const).rpow_const
      (fun _ ↦ Or.inr (by norm_num)) |>.mul Real.continuous_sin).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F τ) volume 0 b :=
    (((continuous_const.sub continuous_id).max continuous_const).rpow_const
      (fun _ ↦ Or.inr (by norm_num)) |>.mul Real.continuous_sin).intervalIntegrable 0 b
  have hF'_meas : AEStronglyMeasurable (F' τ) (volume.restrict (Ι 0 b)) :=
    ((continuous_const.mul (((continuous_const.sub continuous_id).max continuous_const).rpow_const
      (fun _ ↦ Or.inr (by norm_num)))).mul Real.continuous_sin).aestronglyMeasurable
  let B : ℝ := (3 / 2 : ℝ) * (|τ| + 1 + |b|) ^ (1 / 2 : ℝ)
  have h_bound : ∀ᵐ s ∂volume, s ∈ Ι 0 b → ∀ t ∈ Metric.ball τ 1, ‖F' t s‖ ≤ B := by
    refine Eventually.of_forall fun s hs t ht ↦ ?_
    rw [uIoc_of_le hb.le] at hs
    have hts : max (t - s) 0 ≤ |τ| + 1 + |b| := by
      have ht1 : |t - τ| < 1 := Metric.mem_ball.mp ht
      have hsb : |s| ≤ |b| := by rw [abs_of_pos hs.1, abs_of_pos hb]; exact hs.2
      exact max_le (by linarith [le_abs_self (t - τ), le_abs_self τ, neg_le_abs s])
        (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
      abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
    calc (3 / 2 : ℝ) * (max (t - s) 0) ^ (1 / 2 : ℝ) * |Real.sin s|
        ≤ (3 / 2 : ℝ) * (|τ| + 1 + |b|) ^ (1 / 2 : ℝ) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (le_max_right _ _) hts (by norm_num)) (by norm_num))
            (Real.abs_sin_le_one s) (abs_nonneg _) (by positivity)
      _ = B := by ring
  have hd_int := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds τ zero_lt_one) (Eventually.of_forall hF_meas) hF_int hF'_meas
    h_bound intervalIntegrable_const
    (Eventually.of_forall fun s _ t _ ↦
      (hasDerivAt_max_sub_zero_rpow_three_halves s t).mul_const (Real.sin s))).2
  have hd_rep := (((hasDerivAt_max_zero_rpow_three_halves τ).const_mul (4 / 3 : ℝ)).sub
    (hd_int.const_mul (4 / 3 : ℝ))).const_mul (Real.Gamma (1 / 2))⁻¹
  have hderiv_rep : deriv (counterexampleRep b) τ = (Real.Gamma (1 / 2))⁻¹ *
      ((4 / 3 : ℝ) * ((3 / 2 : ℝ) * (max τ 0) ^ (1 / 2 : ℝ)) -
        (4 / 3 : ℝ) *
          ∫ s in (0 : ℝ)..b, (3 / 2 : ℝ) * (max (τ - s) 0) ^ (1 / 2 : ℝ) * Real.sin s) :=
    hd_rep.deriv
  have hcomm : (∫ s in (0 : ℝ)..b, (3 / 2 : ℝ) * (max (τ - s) 0) ^ (1 / 2 : ℝ) * Real.sin s) =
      (3 / 2 : ℝ) * ∫ s in (0 : ℝ)..b, (max (τ - s) 0) ^ (1 / 2 : ℝ) * Real.sin s := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hev.deriv_eq, hderiv_rep, hcomm, max_eq_left hτ.le,
    intervalIntegral_max_sub_zero_rpow_eq (by norm_num : (0 : ℝ) < 1 / 2) hτ_mem,
    riemannLiouvilleIntegral_eq_inv_gamma_smul_intervalIntegral Real.cos hτ.le]
  simp only [smul_eq_mul]
  congr 1
  have hibp := ibp_sub_rpow_mul (p := (1 / 2 : ℝ)) (g := Real.cos) (g' := fun s ↦ -Real.sin s)
    (by norm_num) hτ Real.continuous_cos.continuousOn (fun s _ ↦ Real.hasDerivAt_cos s)
    (Real.continuous_sin.neg.intervalIntegrable 0 τ)
  have hcomm2 : (∫ s in (0 : ℝ)..τ, (τ - s) ^ (1 / 2 : ℝ) * -Real.sin s) =
      -∫ s in (0 : ℝ)..τ, (τ - s) ^ (1 / 2 : ℝ) * Real.sin s := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hibp, hcomm2, Real.cos_zero, mul_one]; norm_num; ring

/-- For all `τ ≥ 0`, `({}^C D_{0^+}^{1/2} caputoLHopitalCounterexample)(τ) = sin τ`. -/
theorem caputoDeriv_caputoLHopitalCounterexample {τ : ℝ} (hτ : 0 ≤ τ) :
    caputoDeriv (1 / 2) 0 caputoLHopitalCounterexample τ = Real.sin τ := by
  rcases hτ.eq_or_lt with rfl | hτ_pos
  · simp [caputoDeriv_def]
  · rw [caputoDeriv_def]
    have hcongr : riemannLiouvilleIntegral (1 - 1 / 2) 0
        (deriv caputoLHopitalCounterexample) τ =
        riemannLiouvilleIntegral (1 / 2) 0 (riemannLiouvilleIntegral (1 / 2) 0 Real.cos) τ := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      exact riemannLiouvilleIntegral_congr fun s hs ↦ deriv_caputoLHopitalCounterexample_eq hs.1
    rw [hcongr,
      riemannLiouvilleIntegral_riemannLiouvilleIntegral (by norm_num) (by norm_num)
        Real.continuous_cos.continuousOn ⟨hτ_pos.le, le_rfl⟩,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, riemannLiouvilleIntegral_one,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ_pos.le,
      integral_cos, Real.sin_zero, sub_zero]

/-- For every `b : ℝ`, `{}^C D_{0^+}^{1/2} caputoLHopitalCounterexample` belongs to
`C_0^1([0, b]; ℝ)`. -/
theorem memWeightedContDiffOn_caputoDeriv_counterexample (b : ℝ) :
    MemWeightedContDiffOn 1 0 0 b (caputoDeriv (1 / 2) 0 caputoLHopitalCounterexample) := by
  rw [memWeightedContDiffOn_one_iff]
  have heq : EqOn (caputoDeriv (1 / 2) 0 caputoLHopitalCounterexample) Real.sin (Icc 0 b) :=
    fun τ hτ ↦ caputoDeriv_caputoLHopitalCounterexample hτ.1
  refine ⟨Real.continuous_sin.continuousOn.congr heq, fun τ hτ ↦ ?_, ?_⟩
  · have hev : caputoDeriv (1 / 2) 0 caputoLHopitalCounterexample =ᶠ[𝓝 τ] Real.sin := by
      filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with s hs
      exact caputoDeriv_caputoLHopitalCounterexample hs.1.le
    exact Real.differentiableAt_sin.congr_of_eventuallyEq hev
  · refine (MemWeightedContinuousOn.of_continuousOn le_rfl
      Real.continuous_cos.continuousOn).congr fun τ hτ ↦ ?_
    have hev : caputoDeriv (1 / 2) 0 caputoLHopitalCounterexample =ᶠ[𝓝 τ] Real.sin := by
      filter_upwards [Ioi_mem_nhds hτ.1] with s hs
      exact caputoDeriv_caputoLHopitalCounterexample (mem_Ioi.mp hs).le
    exact (Real.hasDerivAt_sin τ).deriv.symm.trans hev.deriv_eq.symm

private lemma abs_caputoLHopitalCounterexample_le {τ : ℝ} (hτ : 1 ≤ τ) :
    |caputoLHopitalCounterexample τ| ≤ 4 / Real.Gamma (1 / 2) := by
  have hτ0 : 0 ≤ τ := by linarith
  have hG : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  rw [caputoLHopitalCounterexample_def,
    riemannLiouvilleIntegral_eq_inv_gamma_smul_intervalIntegral Real.sin hτ0,
    smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hG), inv_mul_eq_div]
  simp_rw [smul_eq_mul]
  gcongr
  have hint_all : IntervalIntegrable (fun s : ℝ ↦ (τ - s) ^ ((1 / 2 : ℝ) - 1) * Real.sin s)
      volume 0 τ :=
    (intervalIntegrable_sub_rpow_left (by norm_num)).mul_continuousOn
      Real.continuous_sin.continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := τ - 1)
    (hint_all.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le hτ0]; exact Icc_subset_Icc_right (by linarith)))
    (hint_all.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le hτ0]; exact Icc_subset_Icc_left (by linarith)))]
  have hpiece1 : |∫ s in (0 : ℝ)..(τ - 1), (τ - s) ^ ((1 / 2 : ℝ) - 1) * Real.sin s| ≤ 2 := by
    have hu_cont : ContinuousOn (fun s : ℝ ↦ (τ - s) ^ (-(1 / 2 : ℝ))) [[(0 : ℝ), τ - 1]] := by
      rw [uIcc_of_le (by linarith)]
      exact (continuousOn_const.sub continuousOn_id).rpow_const
        fun s hs ↦ Or.inl (sub_ne_zero.mpr (by linarith [hs.2] : τ ≠ s))
    have hu_deriv : ∀ s ∈ Ioo (min (0 : ℝ) (τ - 1)) (max (0 : ℝ) (τ - 1)),
        HasDerivAt (fun s : ℝ ↦ (τ - s) ^ (-(1 / 2 : ℝ)))
          ((1 / 2 : ℝ) * (τ - s) ^ (-(3 / 2 : ℝ))) s := by
      intro s hs
      rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hs
      refine (((hasDerivAt_const s τ).sub (hasDerivAt_id' s)).rpow_const
        (p := -(1 / 2 : ℝ)) (Or.inl (sub_ne_zero.mpr (by linarith [hs.2] : τ ≠ s)))).congr_deriv ?_
      norm_num
    have hu_int : IntervalIntegrable (fun s : ℝ ↦ (1 / 2 : ℝ) * (τ - s) ^ (-(3 / 2 : ℝ)))
        volume 0 (τ - 1) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by linarith)]
      exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
        fun s hs ↦ Or.inl (sub_ne_zero.mpr (by linarith [hs.2] : τ ≠ s)))
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hu_cont Real.continuous_cos.neg.continuousOn hu_deriv
      (fun s _ ↦ (Real.hasDerivAt_cos s).neg.congr_deriv (by ring))
      hu_int (Real.continuous_sin.intervalIntegrable 0 (τ - 1))
    rw [intervalIntegral.integral_congr (g := fun s ↦ (τ - s) ^ (-(1 / 2 : ℝ)) * Real.sin s)
      (fun _ _ ↦ by norm_num), hibp]
    have hint_rem : |∫ s in (0 : ℝ)..(τ - 1),
        (1 / 2 : ℝ) * (τ - s) ^ (-(3 / 2 : ℝ)) * (-Real.cos) s| ≤ 1 - τ ^ (-(1 / 2 : ℝ)) := by
      have hmono := intervalIntegral.norm_integral_le_of_norm_le (a := 0) (b := τ - 1)
        (f := fun s : ℝ ↦ (1 / 2 : ℝ) * (τ - s) ^ (-(3 / 2 : ℝ)) * (-Real.cos) s)
        (g := fun s : ℝ ↦ (1 / 2 : ℝ) * (τ - s) ^ (-(3 / 2 : ℝ))) (by linarith)
        (Eventually.of_forall fun s hs ↦ by
          have hts : 0 < τ - s := by linarith [hs.2]
          rw [Real.norm_eq_abs, Pi.neg_apply, abs_mul, abs_mul, abs_neg,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_of_pos (Real.rpow_pos_of_pos hts _)]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one s)) hu_int
      rw [Real.norm_eq_abs] at hmono
      refine hmono.trans_eq ?_
      rw [intervalIntegral.integral_const_mul]
      have hc := intervalIntegral.integral_comp_sub_left (fun w : ℝ ↦ w ^ (-(3 / 2 : ℝ))) τ
        (a := (0 : ℝ)) (b := τ - 1)
      simp only [sub_zero, show τ - (τ - 1) = (1 : ℝ) by ring] at hc
      rw [hc, integral_rpow (Or.inr ⟨by norm_num,
        fun h ↦ by rw [uIcc_of_le hτ] at h; linarith [h.1]⟩)]
      norm_num; ring
    have hterm_eq : (τ - (τ - 1)) ^ (-(1 / 2 : ℝ)) * (-Real.cos) (τ - 1) -
        (τ - 0) ^ (-(1 / 2 : ℝ)) * (-Real.cos) 0 = -Real.cos (τ - 1) + τ ^ (-(1 / 2 : ℝ)) := by
      simp [show τ - (τ - 1) = (1 : ℝ) by ring]
    rw [hterm_eq]
    have htri := abs_sub (-Real.cos (τ - 1) + τ ^ (-(1 / 2 : ℝ)))
      (∫ s in (0 : ℝ)..(τ - 1), (1 / 2 : ℝ) * (τ - s) ^ (-(3 / 2 : ℝ)) * (-Real.cos) s)
    have htri2 := abs_add_le (-Real.cos (τ - 1)) (τ ^ (-(1 / 2 : ℝ)))
    rw [abs_neg, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)] at htri2
    linarith [Real.abs_cos_le_one (τ - 1)]
  have hpiece2 : |∫ s in (τ - 1)..τ, (τ - s) ^ ((1 / 2 : ℝ) - 1) * Real.sin s| ≤ 2 := by
    have hint_dom := intervalIntegrable_sub_rpow_left (a := τ - 1) (b := τ)
      (p := -(1 / 2 : ℝ)) (by norm_num)
    have hmono := intervalIntegral.norm_integral_le_of_norm_le (a := τ - 1) (b := τ)
      (f := fun s : ℝ ↦ (τ - s) ^ ((1 / 2 : ℝ) - 1) * Real.sin s)
      (g := fun s : ℝ ↦ (τ - s) ^ (-(1 / 2 : ℝ))) (by linarith) (Eventually.of_forall fun s hs ↦ by
        have hts : 0 ≤ τ - s := sub_nonneg.mpr hs.2
        rw [Real.norm_eq_abs, abs_mul, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
          abs_of_nonneg (Real.rpow_nonneg hts _)]
        exact mul_le_of_le_one_right (Real.rpow_nonneg hts _) (Real.abs_sin_le_one s)) hint_dom
    rw [Real.norm_eq_abs] at hmono
    refine hmono.trans_eq ?_
    have hc := intervalIntegral.integral_comp_sub_left (fun w : ℝ ↦ w ^ (-(1 / 2 : ℝ))) τ
      (a := τ - 1) (b := τ)
    simp only [sub_self, show τ - (τ - 1) = (1 : ℝ) by ring] at hc
    rw [hc, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2)))]
    norm_num
  linarith [abs_add_le
    (∫ s in (0 : ℝ)..(τ - 1), (τ - s) ^ ((1 / 2 : ℝ) - 1) * Real.sin s)
    (∫ s in (τ - 1)..τ, (τ - s) ^ ((1 / 2 : ℝ) - 1) * Real.sin s)]

/-- For the counterexample `x = caputoLHopitalCounterexample`, `lim_{τ → ∞} x(τ) / τ^(1/2) = 0`. -/
theorem tendsto_caputoLHopitalCounterexample_div_rpow :
    Tendsto (fun τ : ℝ ↦ caputoLHopitalCounterexample τ / τ ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
  have hG : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  let C : ℝ := 4 / Real.Gamma (1 / 2)
  have hbound_ev : ∀ᶠ τ : ℝ in atTop,
      ‖caputoLHopitalCounterexample τ / τ ^ (1 / 2 : ℝ)‖ ≤ C * τ ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with τ hτ
    have hτ_pos : 0 < τ := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hτ_pos _),
      div_eq_mul_inv, ← Real.rpow_neg hτ_pos.le]
    exact mul_le_mul_of_nonneg_right (abs_caputoLHopitalCounterexample_le hτ)
      (Real.rpow_nonneg hτ_pos.le _)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound_ev
    (by simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C))

/-- For the counterexample `x = caputoLHopitalCounterexample`,
`lim_{τ → ∞} ({}^C D_{0^+}^{1/2} x)(τ) / Γ(1 + 1 / 2)` does not exist. -/
theorem not_exists_tendsto_caputoDeriv_counterexample :
    ¬ ∃ L : ℝ, Tendsto
      (fun τ : ℝ ↦ caputoDeriv (1 / 2) 0 caputoLHopitalCounterexample τ / Real.Gamma (1 + 1 / 2))
      atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hG : 0 < Real.Gamma (1 + 1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have ha_top : Tendsto (fun n : ℕ ↦ 2 * Real.pi * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  have hb_top : Tendsto (fun n : ℕ ↦ 2 * Real.pi * (n : ℝ) + Real.pi / 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop (Real.pi / 2) ha_top
  have hLa : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 L) := (hL.comp ha_top).congr fun n ↦ by
    dsimp only [Function.comp_def]
    rw [caputoDeriv_caputoLHopitalCounterexample (by positivity),
      show Real.sin (2 * Real.pi * (n : ℝ)) = 0 by
        simpa [zero_add, mul_comm] using Real.sin_add_nat_mul_two_pi 0 n, zero_div]
  have hLb : Tendsto (fun _ : ℕ ↦ (Real.Gamma (1 + 1 / 2))⁻¹) atTop (𝓝 L) :=
    (hL.comp hb_top).congr fun n ↦ by
      dsimp only [Function.comp_def]
      rw [caputoDeriv_caputoLHopitalCounterexample (by positivity),
        show 2 * Real.pi * (n : ℝ) + Real.pi / 2 = Real.pi / 2 + (n : ℝ) * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two, one_div]
  have hL0 : L = 0 := tendsto_nhds_unique hLa tendsto_const_nhds
  have hLG : L = (Real.Gamma (1 + 1 / 2))⁻¹ := tendsto_nhds_unique hLb tendsto_const_nhds
  exact (inv_pos.mpr hG).ne (hL0 ▸ hLG)

/-- For the counterexample `x = caputoLHopitalCounterexample`,
`D_{0^+}^{1/2} x' ∉ L^1(0, ∞)`. -/
theorem not_integrableOn_riemannLiouvilleDeriv_deriv_counterexample :
    ¬ IntegrableOn
      (riemannLiouvilleDeriv (1 / 2) 0 (deriv caputoLHopitalCounterexample)) (Ioi 0) := by
  intro hint
  have heq : EqOn (riemannLiouvilleDeriv (1 / 2) 0 (deriv caputoLHopitalCounterexample))
      Real.cos (Ioi 0) := by
    intro τ hτ
    rw [riemannLiouvilleDeriv_def]
    have hev : riemannLiouvilleIntegral (1 - 1 / 2) 0 (deriv caputoLHopitalCounterexample) =ᶠ[𝓝 τ]
        Real.sin := by
      filter_upwards [Ioi_mem_nhds hτ] with s hs
      have hcap := caputoDeriv_caputoLHopitalCounterexample (mem_Ioi.mp hs).le
      rwa [caputoDeriv_def] at hcap
    exact hev.deriv_eq.trans (Real.hasDerivAt_sin τ).deriv
  have hcos_int : IntegrableOn Real.cos (Ioi 0) := hint.congr_fun heq measurableSet_Ioi
  have hfin : (∫⁻ t in Ioi (0 : ℝ), ‖Real.cos t‖ₑ) < ⊤ := hcos_int.2
  let I : ℕ → Set ℝ := fun n ↦ Ioo (2 * Real.pi * (n : ℝ)) (2 * Real.pi * (n : ℝ) + Real.pi / 3)
  have hI_meas : ∀ n : ℕ, MeasurableSet (I n) := fun _ ↦ measurableSet_Ioo
  have hI_sub : ∀ n : ℕ, I n ⊆ Ioi 0 := fun n t ht ↦ lt_of_le_of_lt (by positivity) ht.1
  have hI_lt : ∀ {a b : ℕ}, a < b → Disjoint (I a) (I b) := fun {a b} hab ↦ by
    rw [Set.disjoint_left]
    intro t hta htb
    have ha1 : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    have hpi_le : 2 * Real.pi * ((a : ℝ) + 1) ≤ 2 * Real.pi * b :=
      mul_le_mul_of_nonneg_left ha1 (by positivity)
    linarith [hta.2, htb.1, Real.pi_pos]
  have hI_disj : Pairwise (Disjoint on I) := fun m n hmn ↦ by
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact hI_lt hlt
    · exact (hmn rfl).elim
    · exact (hI_lt hgt).symm
  have hpiece : ∀ n : ℕ, ENNReal.ofReal (Real.pi / 6) ≤ ∫⁻ t in I n, ‖Real.cos t‖ₑ := by
    intro n
    have hle_cos : ∀ t ∈ I n, ENNReal.ofReal (1 / 2 : ℝ) ≤ ‖Real.cos t‖ₑ := by
      intro t ht
      have ht_sub : t - 2 * Real.pi * (n : ℝ) ∈ Ioo 0 (Real.pi / 3) :=
        ⟨sub_pos.mpr ht.1, sub_lt_iff_lt_add'.mpr ht.2⟩
      have hcos_eq : Real.cos t = Real.cos (t - 2 * Real.pi * (n : ℝ)) := by
        have h := Real.cos_sub_nat_mul_two_pi t n
        rw [mul_comm (n : ℝ) (2 * Real.pi)] at h
        exact h.symm
      have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos t := by
        rw [hcos_eq, ← Real.cos_pi_div_three]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨ht_sub.1.le, ht_sub.2.le.trans (by linarith [Real.pi_pos])⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ ht_sub.2.le
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by linarith)]
      exact ENNReal.ofReal_le_ofReal hcos_ge
    calc ENNReal.ofReal (Real.pi / 6)
        = ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (Real.pi / 3) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; ring_nf
      _ = ∫⁻ _ in I n, ENNReal.ofReal (1 / 2 : ℝ) := by
          rw [setLIntegral_const, Real.volume_Ioo,
            show 2 * Real.pi * (n : ℝ) + Real.pi / 3 - 2 * Real.pi * (n : ℝ) = Real.pi / 3 by ring]
      _ ≤ ∫⁻ t in I n, ‖Real.cos t‖ₑ :=
          setLIntegral_mono_ae' (hI_meas n) (Eventually.of_forall hle_cos)
  have hsum_le : ∀ N : ℕ,
      (N : ℝ≥0∞) * ENNReal.ofReal (Real.pi / 6) ≤ ∫⁻ t in Ioi (0 : ℝ), ‖Real.cos t‖ₑ := fun N ↦
    calc (N : ℝ≥0∞) * ENNReal.ofReal (Real.pi / 6)
        = ∑ _n ∈ Finset.range N, ENNReal.ofReal (Real.pi / 6) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Finset.range N, ∫⁻ t in I n, ‖Real.cos t‖ₑ :=
          Finset.sum_le_sum fun n _ ↦ hpiece n
      _ = ∫⁻ t in ⋃ n ∈ Finset.range N, I n, ‖Real.cos t‖ₑ :=
          (lintegral_biUnion_finset (fun m _ n _ hmn ↦ hI_disj hmn)
            (fun n _ ↦ hI_meas n) _).symm
      _ ≤ ∫⁻ t in Ioi (0 : ℝ), ‖Real.cos t‖ₑ :=
          lintegral_mono_set (iUnion₂_subset fun n _ ↦ hI_sub n)
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫⁻ t in Ioi (0 : ℝ), ‖Real.cos t‖ₑ).toReal / (Real.pi / 6))
  have hle_real : (N : ℝ) * (Real.pi / 6) ≤ (∫⁻ t in Ioi (0 : ℝ), ‖Real.cos t‖ₑ).toReal := by
    rw [← ENNReal.ofReal_le_ofReal_iff (ENNReal.toReal_nonneg), ENNReal.ofReal_toReal hfin.ne,
      ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
    exact hsum_le N
  have hpi6 : 0 < Real.pi / 6 := by positivity
  rw [div_lt_iff₀ hpi6] at hN
  linarith

private lemma integrableOn_and_riemannLiouvilleIntegral_caputoDeriv {x : ℝ → ℝ} {α τ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hx : AbsolutelyContinuousOnInterval x 0 τ) (hτ : 0 < τ) :
    IntegrableOn (caputoDeriv α 0 x) (Ioo 0 τ) ∧
      IntegrableOn (fun s ↦ ((τ - s) ^ (α - 1) / Real.Gamma α) * caputoDeriv α 0 x s)
        (Ioo 0 τ) ∧
      riemannLiouvilleIntegral α 0 (caputoDeriv α 0 x) τ = x τ - x 0 := by
  have hx_int : IntegrableOn (deriv x) (Ioo 0 τ) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.le).mp hx.intervalIntegrable_deriv
  let μ : Measure ℝ := volume.restrict (Ioo 0 τ)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1 ∧ p.1 < τ}
  have hS : MeasurableSet S :=
    ((isOpen_lt continuous_snd continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)).measurableSet
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  let K : ℝ × ℝ → ℝ := S.indicator fun p ↦
    ((τ - p.1) ^ (α - 1) / Real.Gamma α) * (((p.1 - p.2) ^ (-α) / Real.Gamma (1 - α)) * deriv x p.2)
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
    refine AEStronglyMeasurable.indicator ?_ hS
    have hm : Measurable fun p : ℝ × ℝ ↦
        ((τ - p.1) ^ (α - 1) / Real.Gamma α) * ((p.1 - p.2) ^ (-α) / Real.Gamma (1 - α)) :=
      ((measurable_const.sub measurable_fst).pow_const _ |>.div_const _).mul
        ((measurable_fst.sub measurable_snd).pow_const _ |>.div_const _)
    exact ((hm.aestronglyMeasurable (μ := μ.prod μ)).mul
      (hx_int.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)).congr (Eventually.of_forall fun p ↦ mul_assoc _ _ _)
  have hK_slice_u : ∀ u ∈ Ioo 0 τ,
      Integrable (fun s ↦ K (s, u)) μ ∧
        (∫ s, K (s, u) ∂μ) = deriv x u ∧
        (∫ s, ‖K (s, u)‖ ∂μ) = ‖deriv x u‖ := by
    intro u hu
    have hsub : Ioo u τ ⊆ Ioo 0 τ := Ioo_subset_Ioo_left hu.1.le
    have hslice_eq : (fun s ↦ K (s, u)) = (Ioo u τ).indicator (fun s ↦
        ((τ - s) ^ (α - 1) / Real.Gamma α) *
          (((s - u) ^ (-α) / Real.Gamma (1 - α)) * deriv x u)) := by
      ext s
      dsimp only [K]
      simp only [Set.indicator_apply]
      split_ifs with h1 h2 h2
      · rfl
      · exact (h2 h1).elim
      · exact (h1 h2).elim
      · rfl
    have hint_beta : IntegrableOn
        (fun s ↦ ((τ - s) ^ (α - 1) / Real.Gamma α) * ((s - u) ^ (-α) / Real.Gamma (1 - α)))
        (Ioo u τ) :=
      IntegrableOn.congr_fun (((intervalIntegrable_iff_integrableOn_Ioo_of_le hu.2.le).mp
        (intervalIntegrable_sub_rpow_mul_sub_rpow (sub_pos.mpr hα1) hα0 hu.2.le)).const_mul
          ((Real.Gamma α)⁻¹ * (Real.Gamma (1 - α))⁻¹))
        (fun _ _ ↦ by rw [show (1 - α : ℝ) - 1 = -α by ring]; ring) measurableSet_Ioo
    have hint_slice : Integrable (fun s ↦ K (s, u)) μ := by
      rw [hslice_eq, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
        Measure.restrict_restrict_of_subset hsub]
      exact IntegrableOn.congr_fun (hint_beta.mul_const (deriv x u))
        (fun _ _ ↦ by ring) measurableSet_Ioo
    have hval_beta : (∫ s in Ioo u τ,
        ((τ - s) ^ (α - 1) / Real.Gamma α) * ((s - u) ^ (-α) / Real.Gamma (1 - α))) = 1 := by
      have hpull : (∫ s in Ioo u τ,
          ((τ - s) ^ (α - 1) / Real.Gamma α) * ((s - u) ^ (-α) / Real.Gamma (1 - α))) =
          (Real.Gamma (1 - α))⁻¹ * riemannLiouvilleIntegral α u (fun s ↦ (s - u) ^ (-α)) τ := by
        rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [smul_eq_mul]; ring
      rw [hpull, riemannLiouvilleIntegral_sub_rpow hα0 (by linarith) hu.2,
        show -α + 1 = 1 - α by ring, show α + -α + 1 = 1 by ring, show α + -α = 0 by ring,
        Real.Gamma_one, div_one, Real.rpow_zero, mul_one, inv_mul_cancel₀ hG1α.ne']
    have hint_val : (∫ s, K (s, u) ∂μ) = deriv x u := by
      rw [hslice_eq, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
        setIntegral_congr_fun measurableSet_Ioo (g := fun s ↦
          (((τ - s) ^ (α - 1) / Real.Gamma α) * ((s - u) ^ (-α) / Real.Gamma (1 - α))) *
            deriv x u) (fun _ _ ↦ by ring), integral_mul_const, hval_beta, one_mul]
    have hnorm_val : (∫ s, ‖K (s, u)‖ ∂μ) = ‖deriv x u‖ := by
      have h1 : (∫ s, ‖K (s, u)‖ ∂μ) = ∫ s, (Ioo u τ).indicator (fun s ↦
          (((τ - s) ^ (α - 1) / Real.Gamma α) * ((s - u) ^ (-α) / Real.Gamma (1 - α))) *
            ‖deriv x u‖) s ∂μ := by
        refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun s _ ↦ ?_)
        dsimp only
        rw [congrFun hslice_eq s, norm_indicator_eq_indicator_norm]
        by_cases hus : s ∈ Ioo u τ
        · simp only [indicator_of_mem hus, Real.norm_eq_abs, abs_mul, abs_div,
            abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hus.2) _),
            abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hus.1) _),
            abs_of_pos hGα, abs_of_pos hG1α]; ring
        · simp [indicator_of_notMem hus]
      rw [h1, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
        integral_mul_const, hval_beta, one_mul]
    exact ⟨hint_slice, hint_val, hnorm_val⟩
  have hK_int : Integrable K (μ.prod μ) := (integrable_prod_iff' hK_meas).mpr
    ⟨ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ (hK_slice_u u hu).1,
      hx_int.norm.congr (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦
        (hK_slice_u u hu).2.2.symm)⟩
  have hslice_s : ∀ s ∈ Ioo 0 τ,
      (∫ u, K (s, u) ∂μ) = ((τ - s) ^ (α - 1) / Real.Gamma α) * caputoDeriv α 0 x s := by
    intro s hs
    have hslice : ∫ u, K (s, u) ∂μ = ∫ u, (Ioo 0 s).indicator (fun u ↦
        ((τ - s) ^ (α - 1) / Real.Gamma α) *
          (((s - u) ^ (-α) / Real.Gamma (1 - α)) * deriv x u)) u ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      dsimp only [K]
      simp only [Set.indicator_apply]
      split_ifs with h1 h2 h2
      · rfl
      · exact (h2 ⟨hu.1, h1.1⟩).elim
      · exact (h1 ⟨h2.2, hs.2⟩).elim
      · rfl
    rw [hslice, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hs.2.le),
      integral_const_mul, caputoDeriv_def, riemannLiouvilleIntegral_def]
    simp_rw [smul_eq_mul, show (1 : ℝ) - α - 1 = -α by ring]
  have hprod_int : IntegrableOn
      (fun s ↦ ((τ - s) ^ (α - 1) / Real.Gamma α) * caputoDeriv α 0 x s) (Ioo 0 τ) := by
    have h0 : IntegrableOn (fun s ↦ ∫ u, K (s, u) ∂μ) (Ioo 0 τ) := hK_int.integral_prod_left
    exact h0.congr_fun hslice_s measurableSet_Ioo
  have hcap_int : IntegrableOn (caputoDeriv α 0 x) (Ioo 0 τ) := by
    have hmul : IntegrableOn (fun s ↦ (Real.Gamma α * (τ - s) ^ (1 - α)) *
        (((τ - s) ^ (α - 1) / Real.Gamma α) * caputoDeriv α 0 x s)) (Ioo 0 τ) := by
      refine hprod_int.bdd_mul (c := Real.Gamma α * τ ^ (1 - α))
        (((ContinuousOn.rpow_const (s := Ioo 0 τ) (continuousOn_const.sub continuousOn_id)
          fun s hs ↦ Or.inl (sub_pos.mpr hs.2).ne').const_mul (Real.Gamma α)).aestronglyMeasurable
          measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hts : 0 < τ - s := sub_pos.mpr hs.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hGα, abs_of_pos (Real.rpow_pos_of_pos hts _)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hts.le (by linarith [hs.1]) (sub_pos.mpr hα1).le) hGα.le
    refine hmul.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
    have hts : 0 < τ - s := sub_pos.mpr hs.2
    dsimp only
    rw [show Real.Gamma α * (τ - s) ^ (1 - α) *
        (((τ - s) ^ (α - 1) / Real.Gamma α) * caputoDeriv α 0 x s) =
        (Real.Gamma α / Real.Gamma α) * ((τ - s) ^ (1 - α) * (τ - s) ^ (α - 1)) *
          caputoDeriv α 0 x s by ring,
      div_self hGα.ne', one_mul, ← Real.rpow_add hts,
      show (1 - α) + (α - 1) = 0 by ring, Real.rpow_zero, one_mul]
  refine ⟨hcap_int, hprod_int, ?_⟩
  rw [riemannLiouvilleIntegral_def,
    setIntegral_congr_fun measurableSet_Ioo (g := fun s ↦ ∫ u, K (s, u) ∂μ)
      (fun s hs ↦ by rw [smul_eq_mul, ← hslice_s s hs]),
    ← integral_prod K hK_int, integral_prod_symm K hK_int,
    setIntegral_congr_fun measurableSet_Ioo (g := deriv x) (fun u hu ↦ (hK_slice_u u hu).2.1),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ.le,
    hx.integral_deriv_eq_sub]

/-- Sharp repaired fractional L'Hôpital rule for the Caputo derivative of order `0 < α < 1`:
if `x : ℝ → ℝ` is absolutely continuous on `[0, b]` for every `b > 0` and
`lim_{τ → ∞} ({}^C D_{0^+}^α x)(τ) = L`, then
`lim_{τ → ∞} x(τ) / τ^α = L / Γ(1 + α)`. -/
theorem caputo_lhopital_repaired {x : ℝ → ℝ} {α L : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hx : ∀ b > 0, AbsolutelyContinuousOnInterval x 0 b)
    (hlim : Tendsto (caputoDeriv α 0 x) atTop (𝓝 L)) :
    Tendsto (fun τ : ℝ ↦ x τ / τ ^ α) atTop (𝓝 (L / Real.Gamma (1 + α))) := by
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hG1α : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
  have hG_eq : Real.Gamma (1 + α) = α * Real.Gamma α := by
    rw [add_comm, Real.Gamma_add_one hα0.ne']
  have h_decomp : ∀ᶠ τ : ℝ in atTop,
      x τ / τ ^ α - L / Real.Gamma (1 + α) =
        x 0 / τ ^ α +
          (Real.Gamma α)⁻¹ * τ ^ (-α) *
            ∫ s in Ioo 0 τ, (τ - s) ^ (α - 1) * (caputoDeriv α 0 x s - L) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    obtain ⟨_, hint1, hriem⟩ :=
      integrableOn_and_riemannLiouvilleIntegral_caputoDeriv hα0 hα1 (hx τ hτ) hτ
    have hxτ : x τ = x 0 + riemannLiouvilleIntegral α 0 (caputoDeriv α 0 x) τ := by linarith
    have hconst : riemannLiouvilleIntegral α 0 (fun _ : ℝ ↦ L) τ =
        (τ ^ α / Real.Gamma (1 + α)) * L := by
      rw [riemannLiouvilleIntegral_const hα0 hτ.le L, sub_zero, smul_eq_mul, add_comm 1 α]
    have hint2 : IntegrableOn (fun s ↦ ((τ - s) ^ (α - 1) / Real.Gamma α) * L) (Ioo 0 τ) := by
      simpa [smul_eq_mul] using
        (ContinuousOn.riemannLiouvilleIntegrable (E := ℝ) hα0 (continuousOn_const (c := L)))
    have hsub_int : riemannLiouvilleIntegral α 0 (caputoDeriv α 0 x) τ -
        riemannLiouvilleIntegral α 0 (fun _ : ℝ ↦ L) τ =
        (Real.Gamma α)⁻¹ * ∫ s in Ioo 0 τ, (τ - s) ^ (α - 1) * (caputoDeriv α 0 x s - L) := by
      rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
      simp_rw [smul_eq_mul]
      rw [← integral_sub hint1 hint2, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
    have hτ_ne : τ ^ α ≠ 0 := (Real.rpow_pos_of_pos hτ _).ne'
    calc x τ / τ ^ α - L / Real.Gamma (1 + α)
        = x 0 / τ ^ α +
            (riemannLiouvilleIntegral α 0 (caputoDeriv α 0 x) τ -
              riemannLiouvilleIntegral α 0 (fun _ : ℝ ↦ L) τ) / τ ^ α := by
          rw [hxτ, hconst]
          field_simp [hτ_ne, hG1α.ne']
          ring
      _ = x 0 / τ ^ α +
            (Real.Gamma α)⁻¹ * τ ^ (-α) *
              ∫ s in Ioo 0 τ, (τ - s) ^ (α - 1) * (caputoDeriv α 0 x s - L) := by
          rw [hsub_int, Real.rpow_neg hτ.le]
          ring
  have hterm1 : Tendsto (fun τ : ℝ ↦ x 0 / τ ^ α) atTop (𝓝 0) := by
    have h0 : Tendsto (fun τ : ℝ ↦ x 0 * τ ^ (-α)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hα0).const_mul (x 0)
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    rw [Real.rpow_neg hτ, div_eq_mul_inv]
  have hterm2 : Tendsto (fun τ : ℝ ↦ (Real.Gamma α)⁻¹ * τ ^ (-α) *
      ∫ s in Ioo 0 τ, (τ - s) ^ (α - 1) * (caputoDeriv α 0 x s - L)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε' : 0 < ε * Real.Gamma (1 + α) / 2 := by positivity
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim (ε * Real.Gamma (1 + α) / 2) hε'
    let M₀ : ℝ := max M 1
    have hM₀_pos : 0 < M₀ := by positivity
    have hM₀_ge : M ≤ M₀ := le_max_left M 1
    obtain ⟨hcap_M₀, _, _⟩ :=
      integrableOn_and_riemannLiouvilleIntegral_caputoDeriv hα0 hα1 (hx M₀ hM₀_pos) hM₀_pos
    let I₁ : ℝ := ∫ s in Ioo 0 M₀, |caputoDeriv α 0 x s - L|
    have htail_lim : Tendsto
        (fun τ : ℝ ↦ (Real.Gamma α)⁻¹ * τ ^ (-α) * (τ - M₀) ^ (α - 1) * I₁) atTop (𝓝 0) := by
      have h1 : Tendsto (fun τ : ℝ ↦ τ ^ (-α)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hα0
      have h2 : Tendsto (fun τ : ℝ ↦ (τ - M₀) ^ (α - 1)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (sub_pos.mpr hα1)).comp
          (tendsto_atTop_add_const_right atTop (-M₀) tendsto_id) |>.congr fun τ ↦ by
            dsimp only [Function.comp_def, id]
            rw [← sub_eq_add_neg, neg_sub]
      simpa [mul_assoc] using ((h1.mul h2).const_mul (Real.Gamma α)⁻¹).mul_const I₁
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp htail_lim (ε / 2) (half_pos hε)
    refine ⟨max T (M₀ + 1), fun τ hτ ↦ ?_⟩
    have hτT : T ≤ τ := (le_max_left T (M₀ + 1)).trans hτ
    have hτM : M₀ + 1 ≤ τ := (le_max_right T (M₀ + 1)).trans hτ
    have hτ_pos : 0 < τ := by linarith
    obtain ⟨hcap_τ, _, _⟩ :=
      integrableOn_and_riemannLiouvilleIntegral_caputoDeriv hα0 hα1 (hx τ hτ_pos) hτ_pos
    have hsplit_union : Ioo 0 M₀ ∪ Ico M₀ τ = Ioo 0 τ :=
      Ioo_union_Ico_eq_Ioo hM₀_pos (by linarith)
    have hsplit_disj : Disjoint (Ioo 0 M₀) (Ico M₀ τ) :=
      Set.disjoint_left.mpr fun s hs1 hs2 ↦ not_le_of_gt hs1.2 hs2.1
    have hpow_oo : IntegrableOn (fun s : ℝ ↦ (τ - s) ^ (α - 1)) (Ioo 0 τ) :=
      integrableOn_sub_rpow_left_Ioo (by linarith) hτ_pos.le
    have hdiff_M₀ : IntegrableOn (fun s ↦ |caputoDeriv α 0 x s - L|) (Ioo 0 M₀) :=
      (hcap_M₀.sub (integrableOn_const (C := L) measure_Ioo_lt_top.ne)).norm
    have hdiff_τ : IntegrableOn (fun s ↦ |caputoDeriv α 0 x s - L|) (Ioo 0 τ) :=
      (hcap_τ.sub (integrableOn_const (C := L) measure_Ioo_lt_top.ne)).norm
    have hint1_piece : IntegrableOn
        (fun s ↦ (τ - s) ^ (α - 1) * |caputoDeriv α 0 x s - L|) (Ioo 0 M₀) := by
      refine (hdiff_M₀.const_mul ((τ - M₀) ^ (α - 1))).mono'
        ((hpow_oo.mono_set (Ioo_subset_Ioo_right (by linarith))).aestronglyMeasurable.mul
          hdiff_M₀.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith [hs.2]) _),
        abs_abs]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hs.2]) (by linarith))
        (abs_nonneg _)
    have hint2_piece : IntegrableOn
        (fun s ↦ (τ - s) ^ (α - 1) * |caputoDeriv α 0 x s - L|) (Ico M₀ τ) := by
      refine ((hpow_oo.mono_set (Ico_subset_Ioo_left hM₀_pos)).const_mul
        (ε * Real.Gamma (1 + α) / 2)).mono'
        ((hpow_oo.mono_set (Ico_subset_Ioo_left hM₀_pos)).aestronglyMeasurable.mul
          (hdiff_τ.mono_set (Ico_subset_Ioo_left hM₀_pos)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
      have h1 : 0 < τ - s := sub_pos.mpr hs.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos h1 _), abs_abs]
      calc (τ - s) ^ (α - 1) * |caputoDeriv α 0 x s - L|
          ≤ (τ - s) ^ (α - 1) * (ε * Real.Gamma (1 + α) / 2) :=
            mul_le_mul_of_nonneg_left
              ((Real.dist_eq (caputoDeriv α 0 x s) L ▸ hM s (hM₀_ge.trans hs.1)).le)
              (Real.rpow_nonneg h1.le _)
        _ = (ε * Real.Gamma (1 + α) / 2) * (τ - s) ^ (α - 1) := mul_comm _ _
    have hpart1 : (∫ s in Ioo 0 M₀, (τ - s) ^ (α - 1) * |caputoDeriv α 0 x s - L|) ≤
        (τ - M₀) ^ (α - 1) * I₁ := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hint1_piece (hdiff_M₀.const_mul _) measurableSet_Ioo fun s hs ↦
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hs.2]) (by linarith))
          (abs_nonneg _)
    have hpart2 : (∫ s in Ico M₀ τ, (τ - s) ^ (α - 1) * |caputoDeriv α 0 x s - L|) ≤
        (ε * Real.Gamma (1 + α) / 2) * (τ ^ α / α) := by
      have hmono1 := setIntegral_mono_on hint2_piece
        ((hpow_oo.mono_set (Ico_subset_Ioo_left hM₀_pos)).const_mul _)
        measurableSet_Ico fun s hs ↦
          (mul_le_mul_of_nonneg_left
            ((Real.dist_eq (caputoDeriv α 0 x s) L ▸ hM s (hM₀_ge.trans hs.1)).le)
            (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)).trans_eq (mul_comm _ _)
      have hmono2 : (∫ s in Ico M₀ τ, (ε * Real.Gamma (1 + α) / 2) * (τ - s) ^ (α - 1)) ≤
          ∫ s in Ioo 0 τ, (ε * Real.Gamma (1 + α) / 2) * (τ - s) ^ (α - 1) := by
        have hnonneg : ∀ᵐ s ∂volume.restrict (Ioo 0 τ),
            0 ≤ (ε * Real.Gamma (1 + α) / 2) * (τ - s) ^ (α - 1) :=
          ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
            mul_nonneg hε'.le (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
        exact setIntegral_mono_set (s := Ico M₀ τ) (t := Ioo 0 τ)
          (hpow_oo.const_mul _) hnonneg (Ico_subset_Ioo_left hM₀_pos).eventuallySubset
      have hval_pow : (∫ s in Ioo 0 τ, (τ - s) ^ (α - 1)) = τ ^ α / α := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ_pos.le]
        have hc := intervalIntegral.integral_comp_sub_left (fun w : ℝ ↦ w ^ (α - 1)) τ
          (a := (0 : ℝ)) (b := τ)
        simp only [sub_self, sub_zero] at hc
        rw [hc, integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα0.ne',
          sub_zero]
      rw [integral_const_mul] at hmono1
      rw [integral_const_mul, integral_const_mul, hval_pow] at hmono2
      exact hmono1.trans hmono2
    have hsplit_int : (∫ s in Ioo 0 τ, (τ - s) ^ (α - 1) * |caputoDeriv α 0 x s - L|) =
        (∫ s in Ioo 0 M₀, (τ - s) ^ (α - 1) * |caputoDeriv α 0 x s - L|) +
          ∫ s in Ico M₀ τ, (τ - s) ^ (α - 1) * |caputoDeriv α 0 x s - L| := by
      rw [← hsplit_union, setIntegral_union hsplit_disj measurableSet_Ico hint1_piece hint2_piece]
    have hbound1 : (Real.Gamma α)⁻¹ * τ ^ (-α) * (τ - M₀) ^ (α - 1) * I₁ < ε / 2 := by
      have hTτ := hT τ hτT
      have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ abs_nonneg _
      have hnn_term : 0 ≤ (Real.Gamma α)⁻¹ * τ ^ (-α) * (τ - M₀) ^ (α - 1) * I₁ :=
        mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hGα.le)
          (Real.rpow_nonneg hτ_pos.le _)) (Real.rpow_nonneg (by linarith) _)) hI₁_nn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn_term] at hTτ
    have hbound2 : (Real.Gamma α)⁻¹ * τ ^ (-α) * ((ε * Real.Gamma (1 + α) / 2) * (τ ^ α / α)) =
        ε / 2 := by
      rw [hG_eq, Real.rpow_neg hτ_pos.le]
      field_simp [hGα.ne', hα0.ne', (Real.rpow_pos_of_pos hτ_pos α).ne']
    have hnorm_le : ‖(Real.Gamma α)⁻¹ * τ ^ (-α) *
        ∫ s in Ioo 0 τ, (τ - s) ^ (α - 1) * (caputoDeriv α 0 x s - L)‖ ≤
        (Real.Gamma α)⁻¹ * τ ^ (-α) *
          ∫ s in Ioo 0 τ, (τ - s) ^ (α - 1) * |caputoDeriv α 0 x s - L| := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hle := norm_integral_le_integral_norm
        (fun s ↦ (τ - s) ^ (α - 1) * (caputoDeriv α 0 x s - L)) (μ := volume.restrict (Ioo 0 τ))
      rw [Real.norm_eq_abs] at hle
      refine hle.trans_eq (setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _)]
    have hfull : ‖(Real.Gamma α)⁻¹ * τ ^ (-α) *
        ∫ s in Ioo 0 τ, (τ - s) ^ (α - 1) * (caputoDeriv α 0 x s - L)‖ < ε := by
      have h1 : ‖(Real.Gamma α)⁻¹ * τ ^ (-α) *
          ∫ s in Ioo 0 τ, (τ - s) ^ (α - 1) * (caputoDeriv α 0 x s - L)‖ ≤
          (Real.Gamma α)⁻¹ * τ ^ (-α) * (τ - M₀) ^ (α - 1) * I₁ + ε / 2 := by
        calc ‖(Real.Gamma α)⁻¹ * τ ^ (-α) *
                ∫ s in Ioo 0 τ, (τ - s) ^ (α - 1) * (caputoDeriv α 0 x s - L)‖
            ≤ (Real.Gamma α)⁻¹ * τ ^ (-α) *
                ((τ - M₀) ^ (α - 1) * I₁ + (ε * Real.Gamma (1 + α) / 2) * (τ ^ α / α)) :=
              hnorm_le.trans (mul_le_mul_of_nonneg_left (hsplit_int ▸ add_le_add hpart1 hpart2)
                (by positivity))
          _ = (Real.Gamma α)⁻¹ * τ ^ (-α) * (τ - M₀) ^ (α - 1) * I₁ + ε / 2 := by
              rw [← hbound2]; ring
      linarith [hbound1]
    rwa [Real.dist_eq, sub_zero]
  have hsum_lim : Tendsto (fun τ : ℝ ↦ x 0 / τ ^ α + (Real.Gamma α)⁻¹ * τ ^ (-α) *
      ∫ s in Ioo 0 τ, (τ - s) ^ (α - 1) * (caputoDeriv α 0 x s - L)) atTop (𝓝 0) := by
    simpa using hterm1.add hterm2
  have hdiff_lim : Tendsto (fun τ : ℝ ↦ x τ / τ ^ α - L / Real.Gamma (1 + α)) atTop (𝓝 0) :=
    hsum_lim.congr' (by filter_upwards [h_decomp] with τ hτ; rw [← hτ])
  simpa [sub_add_cancel] using hdiff_lim.add_const (L / Real.Gamma (1 + α))

end CaputoLHopital

/-! ### 3. Hölder–Beta Integral Inequality (`\label{lem:rec2}`) -/

section HolderBeta

/-- Concrete counterexample to the Hölder–Beta integral inequality with unpowered constant
`K_{p(υ - 1) + 1, pλ}`: at `(υ, λ, r, p, g, τ) = (2, 0, 2, 2, 1, 1)`, all hypotheses hold
(`1 / 2 + 1 / 2 = 1`, `υ = 2 > 1 / 2`, `λ + 1 = 1 > 1 / 2`), the integral equals `1 / 2`, and
the unpowered RHS equals `1 / 3`. -/
theorem holderBeta_counterexample :
    (∫ s in (0 : ℝ)..1, (1 - s) ^ ((2 : ℝ) - 1) * s ^ (0 : ℝ) * (1 : ℝ)) = 1 / 2 ∧
      (Real.Gamma (2 * (0 : ℝ) + 1) * Real.Gamma (2 * ((2 : ℝ) - 1) + 1) /
        Real.Gamma (2 * (0 : ℝ) + 2 * ((2 : ℝ) - 1) + 2)) *
        (1 : ℝ) ^ ((2 : ℝ) + 0 - 1 / 2) *
        (∫ _ in (0 : ℝ)..1, (1 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = 1 / 3 ∧
      ¬ ((∫ s in (0 : ℝ)..1, (1 - s) ^ ((2 : ℝ) - 1) * s ^ (0 : ℝ) * (1 : ℝ)) ≤
        (Real.Gamma (2 * (0 : ℝ) + 1) * Real.Gamma (2 * ((2 : ℝ) - 1) + 1) /
          Real.Gamma (2 * (0 : ℝ) + 2 * ((2 : ℝ) - 1) + 2)) *
          (1 : ℝ) ^ ((2 : ℝ) + 0 - 1 / 2) *
          (∫ _ in (0 : ℝ)..1, (1 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) := by
  have hlhs : (∫ s in (0 : ℝ)..1, (1 - s) ^ ((2 : ℝ) - 1) * s ^ (0 : ℝ) * (1 : ℝ)) = 1 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun s : ℝ ↦ (1 : ℝ) - s) (fun _ _ ↦ by norm_num),
      intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id]
    norm_num
  have hrhs : (Real.Gamma (2 * (0 : ℝ) + 1) * Real.Gamma (2 * ((2 : ℝ) - 1) + 1) /
      Real.Gamma (2 * (0 : ℝ) + 2 * ((2 : ℝ) - 1) + 2)) *
      (1 : ℝ) ^ ((2 : ℝ) + 0 - 1 / 2) *
      (∫ _ in (0 : ℝ)..1, (1 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = 1 / 3 := by
    have hG4 : Real.Gamma 4 = 6 := by
      rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    have hG3 : Real.Gamma 3 = 2 := by
      rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    norm_num [hG3, hG4]
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

/-- Negation of the universal Hölder–Beta integral inequality with unpowered constant
`K_{p(υ - 1) + 1, pλ}`. -/
theorem not_holderBeta_unpowered_constant :
    ¬ ∀ υ lam r p τ : ℝ, ∀ g : ℝ → ℝ,
      1 < r → 1 / p + 1 / r = 1 → 1 / r < υ → 1 / r < lam + 1 →
      ContinuousOn g (Ici 0) → (∀ s ≥ 0, 0 ≤ g s) → 0 < τ →
      (∫ s in (0 : ℝ)..τ, (τ - s) ^ (υ - 1) * s ^ lam * g s) ≤
        (Real.Gamma (p * lam + 1) * Real.Gamma (p * (υ - 1) + 1) /
          Real.Gamma (p * lam + p * (υ - 1) + 2)) *
          τ ^ (υ + lam - 1 / r) * (∫ s in (0 : ℝ)..τ, g s ^ r) ^ (1 / r) :=
  fun h ↦ holderBeta_counterexample.2.2 (h 2 0 2 2 1 (fun _ ↦ 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) continuousOn_const (fun _ _ ↦ zero_le_one) zero_lt_one)

private lemma lintegral_ofReal_rpow_eq {f : ℝ → ℝ} {p : ℝ} {μ : Measure ℝ}
    (hf_nn : ∀ᵐ s ∂μ, 0 ≤ f s) (hf_int : Integrable (fun s ↦ f s ^ p) μ) (hp : 0 ≤ p) :
    (∫⁻ s, ENNReal.ofReal (f s) ^ p ∂μ) = ENNReal.ofReal (∫ s, f s ^ p ∂μ) := by
  have heq : (fun s ↦ ENNReal.ofReal (f s) ^ p) =ᵐ[μ] fun s ↦ ENNReal.ofReal (f s ^ p) := by
    filter_upwards [hf_nn] with s hs
    exact ENNReal.ofReal_rpow_of_nonneg hs hp
  rw [lintegral_congr_ae heq, ← ofReal_integral_eq_lintegral_ofReal hf_int
    (hf_nn.mono fun _ hs ↦ Real.rpow_nonneg hs _)]

/-- Sharp repaired Hölder–Beta integral inequality: for conjugate exponents `1 / p + 1 / r = 1`
with `r > 1`, parameters `υ > 1 / r` and `λ + 1 > 1 / r`, nonnegative continuous `g` on `[0, τ]`,
and `τ > 0`,
`∫ 0..τ (τ - s)^(υ - 1) s^λ g(s) ds ≤ K_{p(υ - 1) + 1, pλ}^(1 / p) τ^(υ + λ - 1 / r)
  (∫ 0..τ g(s)^r ds)^(1 / r)`. -/
theorem holderBeta_repaired {υ lam r p τ : ℝ} {g : ℝ → ℝ}
    (hr : 1 < r) (hpr : 1 / p + 1 / r = 1) (hυ : 1 / r < υ) (hlam : 1 / r < lam + 1)
    (hg_cont : ContinuousOn g (Icc 0 τ)) (hg_nonneg : ∀ s ∈ Icc 0 τ, 0 ≤ g s) (hτ : 0 < τ) :
    (∫ s in (0 : ℝ)..τ, (τ - s) ^ (υ - 1) * s ^ lam * g s) ≤
      (Real.Gamma (p * lam + 1) * Real.Gamma (p * (υ - 1) + 1) /
        Real.Gamma (p * lam + p * (υ - 1) + 2)) ^ (1 / p) *
        τ ^ (υ + lam - 1 / r) * (∫ s in (0 : ℝ)..τ, g s ^ r) ^ (1 / r) := by
  have hp_gt : 1 < p := by
    have hr_pos : 0 < r := by linarith
    have hp_inv : 1 / p = 1 - 1 / r := by linarith
    have hp_inv_pos : 0 < 1 / p := by rw [hp_inv, sub_pos, div_lt_one hr_pos]; exact hr
    have hp_inv_lt : 1 / p < 1 := by rw [hp_inv, sub_lt_self_iff]; positivity
    simpa [one_div] using (one_lt_inv₀ hp_inv_pos).mpr hp_inv_lt
  have hp_pos : 0 < p := by linarith
  have hr_pos : 0 < r := by linarith
  have hp_conj : p.HolderConjugate r :=
    Real.holderConjugate_iff.mpr ⟨hp_gt, by simpa [one_div] using hpr⟩
  have hpr_mul : p * (1 / r) = p - 1 := by
    have h1r : 1 / r = 1 - 1 / p := by linarith
    rw [h1r, mul_sub, mul_one, mul_one_div_cancel hp_pos.ne']
  have hυ_p : 0 < p * (υ - 1) + 1 := by nlinarith
  have hlam_p : 0 < p * lam + 1 := by nlinarith
  let μ : Measure ℝ := volume.restrict (Ioo 0 τ)
  let f₁ : ℝ → ℝ := fun s ↦ (τ - s) ^ (υ - 1) * s ^ lam
  have hf₁_nn : ∀ s ∈ Ioo 0 τ, 0 ≤ f₁ s := fun s hs ↦
    mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (Real.rpow_nonneg hs.1.le _)
  have hg_nn : ∀ s ∈ Ioo 0 τ, 0 ≤ g s := fun s hs ↦ hg_nonneg s (Ioo_subset_Icc_self hs)
  have hf₁_ae : ∀ᵐ s ∂μ, 0 ≤ f₁ s := ae_restrict_of_forall_mem measurableSet_Ioo hf₁_nn
  have hg_ae : ∀ᵐ s ∂μ, 0 ≤ g s := ae_restrict_of_forall_mem measurableSet_Ioo hg_nn
  have hf₁p_int : IntegrableOn (fun s ↦ f₁ s ^ p) (Ioo 0 τ) := by
    have h0 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.le).mp
      (intervalIntegrable_sub_rpow_mul_sub_rpow hlam_p hυ_p hτ.le)
    refine h0.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
    have hts : 0 < τ - s := sub_pos.mpr hs.2
    dsimp only [f₁]
    rw [Real.mul_rpow (Real.rpow_nonneg hts.le _) (Real.rpow_nonneg hs.1.le _),
      ← Real.rpow_mul hts.le, ← Real.rpow_mul hs.1.le, sub_zero, add_sub_cancel_right,
      add_sub_cancel_right, mul_comm (υ - 1) p, mul_comm lam p, mul_comm]
  have hgr_int : IntegrableOn (fun s ↦ g s ^ r) (Ioo 0 τ) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.le]
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hτ.le]
    exact hg_cont.rpow_const fun _ _ ↦ Or.inr hr_pos.le
  have hf₁_cont_oo : ContinuousOn f₁ (Ioo 0 τ) :=
    (ContinuousOn.rpow_const (s := Ioo 0 τ) (continuousOn_const.sub continuousOn_id)
      fun s hs ↦ Or.inl (sub_pos.mpr hs.2).ne').mul
      (ContinuousOn.rpow_const (s := Ioo 0 τ) continuousOn_id fun s hs ↦ Or.inl hs.1.ne')
  have h_holder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hp_conj
    (ENNReal.measurable_ofReal.comp_aemeasurable (hf₁_cont_oo.aemeasurable measurableSet_Ioo))
    (ENNReal.measurable_ofReal.comp_aemeasurable
      ((hg_cont.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo))
  simp_rw [Pi.mul_apply, Function.comp_apply] at h_holder
  have h_lhs_eq : (∫⁻ s, ENNReal.ofReal (f₁ s) * ENNReal.ofReal (g s) ∂μ) =
      ENNReal.ofReal (∫ s in Ioo 0 τ, f₁ s * g s) := by
    rw [lintegral_congr_ae (hf₁_ae.mono fun _ hs ↦ (ENNReal.ofReal_mul hs).symm),
      ← ofReal_integral_eq_lintegral_ofReal _
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
          mul_nonneg (hf₁_nn s hs) (hg_nn s hs))]
    refine ⟨(hf₁_cont_oo.aestronglyMeasurable measurableSet_Ioo).mul
      ((hg_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo), ?_⟩
    rw [HasFiniteIntegral, lintegral_congr_ae
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (hf₁_nn s hs) (hg_nn s hs)),
          ENNReal.ofReal_mul (hf₁_nn s hs)])]
    exact h_holder.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (by rw [lintegral_ofReal_rpow_eq hf₁_ae hf₁p_int hp_pos.le]; exact ENNReal.ofReal_ne_top))
      (ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (by rw [lintegral_ofReal_rpow_eq hg_ae hgr_int hr_pos.le]; exact ENNReal.ofReal_ne_top)))
  have hnn1 : 0 ≤ ∫ s in Ioo 0 τ, f₁ s ^ p :=
    setIntegral_nonneg measurableSet_Ioo fun s hs ↦ Real.rpow_nonneg (hf₁_nn s hs) _
  have hnn2 : 0 ≤ ∫ s in Ioo 0 τ, g s ^ r :=
    setIntegral_nonneg measurableSet_Ioo fun s hs ↦ Real.rpow_nonneg (hg_nn s hs) _
  have h_real_holder : (∫ s in Ioo 0 τ, f₁ s * g s) ≤
      (∫ s in Ioo 0 τ, f₁ s ^ p) ^ (1 / p) * (∫ s in Ioo 0 τ, g s ^ r) ^ (1 / r) := by
    rw [h_lhs_eq, lintegral_ofReal_rpow_eq hf₁_ae hf₁p_int hp_pos.le,
      lintegral_ofReal_rpow_eq hg_ae hgr_int hr_pos.le,
      ENNReal.ofReal_rpow_of_nonneg hnn1 (by positivity),
      ENNReal.ofReal_rpow_of_nonneg hnn2 (by positivity),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hnn1 _)] at h_holder
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (Real.rpow_nonneg hnn1 _) (Real.rpow_nonneg hnn2 _))).mp h_holder
  have h_beta_val : (∫ s in Ioo 0 τ, f₁ s ^ p) ^ (1 / p) =
      (Real.Gamma (p * lam + 1) * Real.Gamma (p * (υ - 1) + 1) /
        Real.Gamma (p * lam + p * (υ - 1) + 2)) ^ (1 / p) *
        τ ^ (υ + lam - 1 / r) := by
    have hGυ : 0 < Real.Gamma (p * (υ - 1) + 1) := Real.Gamma_pos_of_pos hυ_p
    have hGlam : 0 < Real.Gamma (p * lam + 1) := Real.Gamma_pos_of_pos hlam_p
    have hGsum : 0 < Real.Gamma (p * lam + p * (υ - 1) + 2) :=
      Real.Gamma_pos_of_pos (by linarith)
    have hrl : (∫ s in Ioo 0 τ, f₁ s ^ p) = Real.Gamma (p * (υ - 1) + 1) *
        riemannLiouvilleIntegral (p * (υ - 1) + 1) 0 (fun s ↦ (s - 0) ^ (p * lam)) τ := by
      rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hts : 0 < τ - s := sub_pos.mpr hs.2
      dsimp only [f₁]
      rw [smul_eq_mul, Real.mul_rpow (Real.rpow_nonneg hts.le _) (Real.rpow_nonneg hs.1.le _),
        ← Real.rpow_mul hts.le, ← Real.rpow_mul hs.1.le, add_sub_cancel_right, sub_zero,
        mul_comm (υ - 1) p, mul_comm lam p,
        show Real.Gamma (p * (υ - 1) + 1) *
            ((τ - s) ^ (p * (υ - 1)) / Real.Gamma (p * (υ - 1) + 1) * s ^ (p * lam)) =
            (Real.Gamma (p * (υ - 1) + 1) / Real.Gamma (p * (υ - 1) + 1)) *
              ((τ - s) ^ (p * (υ - 1)) * s ^ (p * lam)) by ring,
        div_self hGυ.ne', one_mul]
    have hexp : (p * (υ - 1) + 1) + (p * lam) = p * (υ + lam - 1 / r) := by
      have hp1 : p * (1 / p) = 1 := mul_one_div_cancel hp_pos.ne'
      rw [show 1 / r = 1 - 1 / p by linarith]; linear_combination -hp1
    rw [hrl, riemannLiouvilleIntegral_sub_rpow hυ_p (by linarith) hτ, sub_zero, hexp,
      show p * (υ + lam - 1 / r) + 1 = p * lam + p * (υ - 1) + 2 by linarith,
      show Real.Gamma (p * (υ - 1) + 1) * (Real.Gamma (p * lam + 1) /
          Real.Gamma (p * lam + p * (υ - 1) + 2) * τ ^ (p * (υ + lam - 1 / r))) =
        (Real.Gamma (p * lam + 1) * Real.Gamma (p * (υ - 1) + 1) /
          Real.Gamma (p * lam + p * (υ - 1) + 2)) * τ ^ (p * (υ + lam - 1 / r)) by ring,
      Real.mul_rpow (div_nonneg (mul_nonneg hGlam.le hGυ.le) hGsum.le) (Real.rpow_nonneg hτ.le _),
      ← Real.rpow_mul hτ.le, mul_comm (p * _), ← mul_assoc, one_div_mul_cancel hp_pos.ne', one_mul]
  rw [intervalIntegral.integral_of_le hτ.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hτ.le, integral_Ioc_eq_integral_Ioo]
  exact h_real_holder.trans_eq (by rw [h_beta_val])

end HolderBeta

/-! ### 4. Nonlinear Bihari-Type Power Inequality (`\label{lem:res1}`) -/

section BihariRpow

/-- Concrete counterexample to the `K₁`-exponent in the nonlinear Bihari-type power inequality:
at `(q, K₁, K₂, h, φ₁, φ₂, z, ξ₀, τ) = (2, 3, 0, 0, 1, 1, 3, 1, 1)`, all hypotheses hold,
`z(1) = 3`, whereas `[E⁻¹(E(2^(2 - 1) * 3) + 2^(2 - 1) * 0 * ∫ 0..1 0^2 ds)]^(1/2) = √6`. -/
theorem bihariRpow_K1_counterexample :
    let ψ : ℝ → ℝ := fun _ ↦ (1 : ℝ) ^ (2 : ℝ) * (1 : ℝ) ^ (2 : ℝ)
    let E : ℝ → ℝ := ODE.bihariPrimitive ψ 1
    let z : ℝ → ℝ := fun _ ↦ 3
    (∀ t > 0, z t ≤ 3 + 0 * (∫ s in (0 : ℝ)..t, (0 : ℝ) ^ (2 : ℝ) * ψ (z s ^ (2 : ℝ))) ^
        (1 / 2 : ℝ)) ∧
      z 1 = 3 ∧
      (Function.invFunOn E (Ioi 0)
        (E (2 ^ ((2 : ℝ) - 1) * 3) + 2 ^ ((2 : ℝ) - 1) * 0 *
          ∫ _ in (0 : ℝ)..1, (0 : ℝ) ^ (2 : ℝ))) ^ (1 / 2 : ℝ) = Real.sqrt 6 ∧
      ¬ (z 1 ≤ (Function.invFunOn E (Ioi 0)
        (E (2 ^ ((2 : ℝ) - 1) * 3) + 2 ^ ((2 : ℝ) - 1) * 0 *
          ∫ _ in (0 : ℝ)..1, (0 : ℝ) ^ (2 : ℝ))) ^ (1 / 2 : ℝ)) := by
  intro ψ E z
  have hE_eq : ∀ x : ℝ, E x = x - 1 := fun x ↦ by simp [E, ψ, ODE.bihariPrimitive_def]
  have hE_inj : InjOn E (Ioi 0) := fun a _ b _ hab ↦ by rw [hE_eq a, hE_eq b] at hab; linarith
  have hrhs : (Function.invFunOn E (Ioi 0)
      (E (2 ^ ((2 : ℝ) - 1) * 3) + 2 ^ ((2 : ℝ) - 1) * 0 *
        ∫ _ in (0 : ℝ)..1, (0 : ℝ) ^ (2 : ℝ))) ^ (1 / 2 : ℝ) = Real.sqrt 6 := by
    rw [show E (2 ^ ((2 : ℝ) - 1) * 3) + 2 ^ ((2 : ℝ) - 1) * 0 *
        ∫ _ in (0 : ℝ)..1, (0 : ℝ) ^ (2 : ℝ) = E 6 by rw [hE_eq, hE_eq]; norm_num,
      hE_inj.leftInvOn_invFunOn (by norm_num : (6 : ℝ) ∈ Ioi 0), ← Real.sqrt_eq_rpow]
  refine ⟨fun _ _ ↦ by norm_num, rfl, hrhs, fun hle ↦ ?_⟩
  have hsq : (3 : ℝ) ^ 2 ≤ Real.sqrt 6 ^ 2 := pow_le_pow_left₀ (by norm_num) (hrhs ▸ hle) 2
  rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

/-- Concrete counterexample to the `K₂`-exponent in the nonlinear Bihari-type power inequality:
at `(q, K₁, K₂, h, φ₁, φ₂, z, ξ₀, τ) = (2, 1, 4, 1, 1, 1, τ ↦ 1 + 4 √τ, 1, 1)`, all hypotheses
hold (`K₁ = 1 > 0`, `K₂ = 4 > 0`, `h = 1 > 0`), `z(1) = 5`, whereas
`[E⁻¹(E(2^(2 - 1) * 1) + 2^(2 - 1) * 4 * ∫ 0..1 1^2 ds)]^(1/2) = √10`. -/
theorem bihariRpow_K2_counterexample :
    let ψ : ℝ → ℝ := fun _ ↦ (1 : ℝ) ^ (2 : ℝ) * (1 : ℝ) ^ (2 : ℝ)
    let E : ℝ → ℝ := ODE.bihariPrimitive ψ 1
    let z : ℝ → ℝ := fun τ ↦ 1 + 4 * Real.sqrt τ
    (∀ t > 0, z t ≤ 1 + 4 * (∫ s in (0 : ℝ)..t, (1 : ℝ) ^ (2 : ℝ) * ψ (z s ^ (2 : ℝ))) ^
        (1 / 2 : ℝ)) ∧
      z 1 = 5 ∧
      (Function.invFunOn E (Ioi 0)
        (E (2 ^ ((2 : ℝ) - 1) * 1) + 2 ^ ((2 : ℝ) - 1) * 4 *
          ∫ _ in (0 : ℝ)..1, (1 : ℝ) ^ (2 : ℝ))) ^ (1 / 2 : ℝ) = Real.sqrt 10 ∧
      ¬ (z 1 ≤ (Function.invFunOn E (Ioi 0)
        (E (2 ^ ((2 : ℝ) - 1) * 1) + 2 ^ ((2 : ℝ) - 1) * 4 *
          ∫ _ in (0 : ℝ)..1, (1 : ℝ) ^ (2 : ℝ))) ^ (1 / 2 : ℝ)) := by
  intro ψ E z
  have hineq : ∀ t > 0,
      z t ≤ 1 + 4 * (∫ s in (0 : ℝ)..t, (1 : ℝ) ^ (2 : ℝ) * ψ (z s ^ (2 : ℝ))) ^ (1 / 2 : ℝ) :=
    fun t _ ↦ by rw [show (∫ s in (0 : ℝ)..t, (1 : ℝ) ^ (2 : ℝ) * ψ (z s ^ (2 : ℝ))) = t by
      simp [ψ], ← Real.sqrt_eq_rpow]
  have hz1 : z 1 = 5 := by simp [z]; norm_num
  have hE_eq : ∀ x : ℝ, E x = x - 1 := fun x ↦ by simp [E, ψ, ODE.bihariPrimitive_def]
  have hE_inj : InjOn E (Ioi 0) := fun a _ b _ hab ↦ by rw [hE_eq a, hE_eq b] at hab; linarith
  have hrhs : (Function.invFunOn E (Ioi 0)
      (E (2 ^ ((2 : ℝ) - 1) * 1) + 2 ^ ((2 : ℝ) - 1) * 4 *
        ∫ _ in (0 : ℝ)..1, (1 : ℝ) ^ (2 : ℝ))) ^ (1 / 2 : ℝ) = Real.sqrt 10 := by
    rw [show E (2 ^ ((2 : ℝ) - 1) * 1) + 2 ^ ((2 : ℝ) - 1) * 4 *
        ∫ _ in (0 : ℝ)..1, (1 : ℝ) ^ (2 : ℝ) = E 10 by
      simp only [Real.one_rpow, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
      rw [hE_eq, hE_eq]; norm_num,
      hE_inj.leftInvOn_invFunOn (by norm_num : (10 : ℝ) ∈ Ioi 0), ← Real.sqrt_eq_rpow]
  refine ⟨hineq, hz1, hrhs, fun hle ↦ ?_⟩
  have hsq : (5 : ℝ) ^ 2 ≤ Real.sqrt 10 ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (hz1 ▸ hrhs ▸ hle) 2
  rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

private lemma add_rpow_le_two_rpow_sub_one_mul {a b q : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 1 ≤ q) :
    (a + b) ^ q ≤ 2 ^ (q - 1) * (a ^ q + b ^ q) := by
  have hconv := (convexOn_rpow hq).2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only at hconv
  rw [show (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = (a + b) / 2 by rw [smul_eq_mul, smul_eq_mul]; ring,
    smul_eq_mul, smul_eq_mul, Real.div_rpow (add_nonneg ha hb) (by norm_num)] at hconv
  have h2q : 0 < (2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
  have hmul := mul_le_mul_of_nonneg_left hconv h2q.le
  rw [mul_div_cancel₀ _ h2q.ne'] at hmul
  exact hmul.trans_eq (by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← mul_add, ← mul_assoc,
      ← Real.rpow_add (by norm_num), sub_eq_add_neg])

private lemma nonneg_of_continuousOn_pos_Ioi {φ : ℝ → ℝ}
    (hc : ContinuousOn φ (Ici 0)) (hp : ∀ r > 0, 0 < φ r) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ φ r := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · exact ge_of_tendsto ((hc 0 self_mem_Ici).mono Ioi_subset_Ici_self)
      (eventually_nhdsWithin_of_forall fun y hy ↦ (hp y hy).le)
  · exact (hp r hr_pos).le

private lemma psi_props {φ₁ φ₂ : ℝ → ℝ} {q : ℝ} (hq : 1 < q)
    (hφ₁_cont : ContinuousOn φ₁ (Ici 0)) (hφ₁_mono : MonotoneOn φ₁ (Ici 0))
    (hφ₁_pos : ∀ r > 0, 0 < φ₁ r)
    (hφ₂_cont : ContinuousOn φ₂ (Ici 0)) (hφ₂_mono : MonotoneOn φ₂ (Ici 0))
    (hφ₂_pos : ∀ r > 0, 0 < φ₂ r) :
    let ψ : ℝ → ℝ := fun s ↦ φ₁ (s ^ (1 / q)) ^ q * φ₂ (s ^ (1 / q)) ^ q
    ContinuousOn ψ (Ici 0) ∧ MonotoneOn ψ (Ici 0) ∧ (∀ r > 0, 0 < ψ r) := by
  intro ψ
  have hq_pos : 0 < q := by linarith
  have hpow_cont : ContinuousOn (fun s : ℝ ↦ s ^ (1 / q)) (Ici 0) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity)
  refine ⟨((hφ₁_cont.comp hpow_cont fun _ hs ↦ Real.rpow_nonneg hs _).rpow_const
      fun _ _ ↦ Or.inr hq_pos.le).mul
    ((hφ₂_cont.comp hpow_cont fun _ hs ↦ Real.rpow_nonneg hs _).rpow_const
      fun _ _ ↦ Or.inr hq_pos.le), fun r₁ hr₁ r₂ hr₂ hr12 ↦ ?_, fun r hr ↦ ?_⟩
  · have hp12 : r₁ ^ (1 / q) ≤ r₂ ^ (1 / q) := Real.rpow_le_rpow hr₁ hr12 (by positivity)
    have hnn1 := nonneg_of_continuousOn_pos_Ioi hφ₁_cont hφ₁_pos (Real.rpow_nonneg hr₁ (1 / q))
    have hnn2 := nonneg_of_continuousOn_pos_Ioi hφ₂_cont hφ₂_pos (Real.rpow_nonneg hr₁ (1 / q))
    exact mul_le_mul (Real.rpow_le_rpow hnn1 (hφ₁_mono (Real.rpow_nonneg hr₁ (1 / q))
        (Real.rpow_nonneg hr₂ (1 / q)) hp12) hq_pos.le)
      (Real.rpow_le_rpow hnn2 (hφ₂_mono (Real.rpow_nonneg hr₁ (1 / q))
        (Real.rpow_nonneg hr₂ (1 / q)) hp12) hq_pos.le)
      (Real.rpow_nonneg hnn2 _) (Real.rpow_nonneg
        (nonneg_of_continuousOn_pos_Ioi hφ₁_cont hφ₁_pos (Real.rpow_nonneg hr₂ (1 / q))) _)
  · exact mul_pos (Real.rpow_pos_of_pos (hφ₁_pos _ (Real.rpow_pos_of_pos hr _)) _)
      (Real.rpow_pos_of_pos (hφ₂_pos _ (Real.rpow_pos_of_pos hr _)) _)

/-- Sharp repaired nonlinear Bihari-type power inequality (local image form): if
`z(t) ≤ K₁ + K₂ (∫ 0..t h(s)^q φ₁(z(s))^q φ₂(z(s))^q ds)^(1/q)` for `t ∈ (0, τ]` with `q > 1`
and `K₁ > 0`, and `E(2^(q - 1) K₁^q) + 2^(q - 1) K₂^q ∫ 0..τ h(s)^q ds` lies in `E '' (0, ∞)`,
then `z(τ) ≤ [E⁻¹(E(2^(q - 1) K₁^q) + 2^(q - 1) K₂^q ∫ 0..τ h(s)^q ds)]^(1/q)`. -/
theorem bihari_rpow_le_of_mem_image {h z φ₁ φ₂ : ℝ → ℝ} {q K₁ K₂ ξ₀ τ : ℝ}
    (hq : 1 < q) (hK₁ : 0 < K₁) (hK₂ : 0 ≤ K₂) (hξ₀ : 0 < ξ₀) (hτ : 0 < τ)
    (hh_cont : ContinuousOn h (Icc 0 τ)) (hh_nonneg : ∀ s ∈ Icc 0 τ, 0 ≤ h s)
    (hz_cont : ContinuousOn z (Icc 0 τ)) (hz_nonneg : ∀ s ∈ Icc 0 τ, 0 ≤ z s)
    (hφ₁_cont : ContinuousOn φ₁ (Ici 0)) (hφ₁_mono : MonotoneOn φ₁ (Ici 0))
    (hφ₁_pos : ∀ r > 0, 0 < φ₁ r)
    (hφ₂_cont : ContinuousOn φ₂ (Ici 0)) (hφ₂_mono : MonotoneOn φ₂ (Ici 0))
    (hφ₂_pos : ∀ r > 0, 0 < φ₂ r)
    (hle : ∀ t ∈ Ioc 0 τ, z t ≤ K₁ + K₂ *
      (∫ s in (0 : ℝ)..t, h s ^ q * φ₁ (z s) ^ q * φ₂ (z s) ^ q) ^ (1 / q))
    (hrange : ODE.bihariPrimitive
        (fun s ↦ φ₁ (s ^ (1 / q)) ^ q * φ₂ (s ^ (1 / q)) ^ q) ξ₀ (2 ^ (q - 1) * K₁ ^ q) +
        2 ^ (q - 1) * K₂ ^ q * ∫ s in (0 : ℝ)..τ, h s ^ q ∈
      (ODE.bihariPrimitive
        (fun s ↦ φ₁ (s ^ (1 / q)) ^ q * φ₂ (s ^ (1 / q)) ^ q) ξ₀) '' Ioi 0) :
    z τ ≤ (Function.invFunOn
      (ODE.bihariPrimitive (fun s ↦ φ₁ (s ^ (1 / q)) ^ q * φ₂ (s ^ (1 / q)) ^ q) ξ₀)
      (Ioi 0)
      (ODE.bihariPrimitive
        (fun s ↦ φ₁ (s ^ (1 / q)) ^ q * φ₂ (s ^ (1 / q)) ^ q) ξ₀ (2 ^ (q - 1) * K₁ ^ q) +
        2 ^ (q - 1) * K₂ ^ q * ∫ s in (0 : ℝ)..τ, h s ^ q)) ^ (1 / q) := by
  have hq_pos : 0 < q := by linarith
  let ψ : ℝ → ℝ := fun s ↦ φ₁ (s ^ (1 / q)) ^ q * φ₂ (s ^ (1 / q)) ^ q
  obtain ⟨hψ_cont, hψ_mono, hψ_pos⟩ :=
    psi_props hq hφ₁_cont hφ₁_mono hφ₁_pos hφ₂_cont hφ₂_mono hφ₂_pos
  let u : ℝ → ℝ := fun t ↦ z t ^ q
  let β : ℝ → ℝ := fun s ↦ 2 ^ (q - 1) * K₂ ^ q * h s ^ q
  let c : ℝ := 2 ^ (q - 1) * K₁ ^ q
  have hc : 0 < c := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hK₁ _)
  have hu_cont : ContinuousOn u (Icc 0 τ) := hz_cont.rpow_const fun _ _ ↦ Or.inr hq_pos.le
  have hu_nn : ∀ t ∈ Icc 0 τ, 0 ≤ u t := fun t ht ↦ Real.rpow_nonneg (hz_nonneg t ht) _
  have hβ_cont : ContinuousOn β (Icc 0 τ) :=
    continuousOn_const.mul (hh_cont.rpow_const fun _ _ ↦ Or.inr hq_pos.le)
  have hβ_nn : ∀ s ∈ Icc 0 τ, 0 ≤ β s := fun s hs ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hK₂ _))
      (Real.rpow_nonneg (hh_nonneg s hs) _)
  let g : ℝ → ℝ := fun s ↦ h s ^ q * φ₁ (z s) ^ q * φ₂ (z s) ^ q
  have hg_cont : ContinuousOn g (Icc 0 τ) :=
    ((hh_cont.rpow_const fun _ _ ↦ Or.inr hq_pos.le).mul
      ((hφ₁_cont.comp hz_cont hz_nonneg).rpow_const fun _ _ ↦ Or.inr hq_pos.le)).mul
      ((hφ₂_cont.comp hz_cont hz_nonneg).rpow_const fun _ _ ↦ Or.inr hq_pos.le)
  have hg_nn : ∀ s ∈ Icc 0 τ, 0 ≤ g s := fun s hs ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (hh_nonneg s hs) _)
      (Real.rpow_nonneg (nonneg_of_continuousOn_pos_Ioi hφ₁_cont hφ₁_pos (hz_nonneg s hs)) _))
      (Real.rpow_nonneg (nonneg_of_continuousOn_pos_Ioi hφ₂_cont hφ₂_pos (hz_nonneg s hs)) _)
  have hz0_le : z 0 ≤ K₁ := by
    have hG_cont : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, g s) (Icc 0 τ) :=
      uIcc_of_le hτ.le ▸ intervalIntegral.continuousOn_primitive_interval
        (uIcc_of_le hτ.le ▸ hg_cont.integrableOn_Icc)
    have hnhd : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 τ] 0 :=
      nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hτ) Ioc_subset_Icc_self)
    have hG0 : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, g s) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hG_cont 0 ⟨le_rfl, hτ.le⟩).mono_left hnhd
    have hpow_cont0 : Continuous (fun w : ℝ ↦ w ^ (1 / q)) :=
      continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)
    have hpow0 : Tendsto (fun t ↦ (∫ s in (0 : ℝ)..t, g s) ^ (1 / q)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow (by positivity : q⁻¹ ≠ 0)] using
        (hpow_cont0.tendsto 0).comp hG0
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 τ := Ioc_mem_nhdsGT hτ
    exact le_of_tendsto_of_tendsto ((hz_cont 0 ⟨le_rfl, hτ.le⟩).mono_left hnhd)
      (by simpa using tendsto_const_nhds.add (hpow0.const_mul K₂)) (hev.mono fun t ht ↦ hle t ht)
  have hu_le : ∀ t ∈ Icc 0 τ, u t ≤ c + ∫ s in (0 : ℝ)..t, β s * ψ (u s) := by
    intro t ht
    have hcongr_int : (∫ s in (0 : ℝ)..t, β s * ψ (u s)) =
        2 ^ (q - 1) * K₂ ^ q * ∫ s in (0 : ℝ)..t, g s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      have huz : u s ^ (1 / q) = z s := by
        dsimp only [u]
        rw [← Real.rpow_mul (hz_nonneg s ⟨hs.1, hs.2.trans ht.2⟩),
          mul_one_div_cancel hq_pos.ne', Real.rpow_one]
      dsimp only [β, ψ, g]; rw [huz]; ring
    rw [hcongr_int]
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp only [intervalIntegral.integral_same, mul_zero, add_zero]
      calc z 0 ^ q ≤ K₁ ^ q := Real.rpow_le_rpow (hz_nonneg 0 ⟨le_rfl, hτ.le⟩) hz0_le hq_pos.le
        _ = 1 * K₁ ^ q := (one_mul _).symm
        _ ≤ 2 ^ (q - 1) * K₁ ^ q := mul_le_mul_of_nonneg_right
            (Real.one_le_rpow (by norm_num) (by linarith)) (Real.rpow_nonneg hK₁.le _)
    · have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, g s :=
        intervalIntegral.integral_nonneg ht.1 fun s hs ↦ hg_nn s ⟨hs.1, hs.2.trans ht.2⟩
      have hpow_term : (K₂ * (∫ s in (0 : ℝ)..t, g s) ^ (1 / q)) ^ q =
          K₂ ^ q * ∫ s in (0 : ℝ)..t, g s := by
        rw [Real.mul_rpow hK₂ (Real.rpow_nonneg hint_nn _), ← Real.rpow_mul hint_nn,
          one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      refine (Real.rpow_le_rpow (hz_nonneg t ht) (hle t ⟨ht_pos, ht.2⟩) hq_pos.le).trans
        ((add_rpow_le_two_rpow_sub_one_mul hK₁.le
          (mul_nonneg hK₂ (Real.rpow_nonneg hint_nn _)) hq.le).trans_eq ?_)
      rw [hpow_term]; dsimp only [c]; ring
  obtain ⟨hcV, hV_bound⟩ := ODE.bihari_lasalle_add_integral hu_cont hu_nn hβ_cont hβ_nn
    hc hξ₀ hψ_cont hψ_mono hψ_pos hu_le τ ⟨hτ.le, le_rfl⟩
  have hβ_int : (∫ s in (0 : ℝ)..τ, β s) = 2 ^ (q - 1) * K₂ ^ q * ∫ s in (0 : ℝ)..τ, h s ^ q := by
    dsimp only [β]
    rw [← intervalIntegral.integral_const_mul]
  rw [hβ_int] at hV_bound
  obtain ⟨M, hM_pos, hM_eq⟩ := hrange
  have hE_mono : StrictMonoOn (ODE.bihariPrimitive ψ ξ₀) (Ioi 0) :=
    ODE.strictMonoOn_bihariPrimitive hξ₀ (hψ_cont.mono Ioi_subset_Ici_self) hψ_pos
  have hV_le_M : c + ∫ s in (0 : ℝ)..τ, β s * ψ (u s) ≤ M :=
    (hE_mono.le_iff_le (hc.trans_le hcV) hM_pos).mp (hV_bound.trans_eq hM_eq.symm)
  have hinv_eq : Function.invFunOn (ODE.bihariPrimitive ψ ξ₀) (Ioi 0)
      (ODE.bihariPrimitive ψ ξ₀ c + 2 ^ (q - 1) * K₂ ^ q * ∫ s in (0 : ℝ)..τ, h s ^ q) = M :=
    hM_eq ▸ hE_mono.injOn.leftInvOn_invFunOn hM_pos
  have hzτ_le : z τ ≤ M ^ (1 / q) := by
    have h1 := Real.rpow_le_rpow (hu_nn τ ⟨hτ.le, le_rfl⟩)
      ((hu_le τ ⟨hτ.le, le_rfl⟩).trans hV_le_M) (by positivity : 0 ≤ 1 / q)
    dsimp only [u] at h1
    rwa [← Real.rpow_mul (hz_nonneg τ ⟨hτ.le, le_rfl⟩), mul_one_div_cancel hq_pos.ne',
      Real.rpow_one] at h1
  exact hzτ_le.trans_eq (congrArg (· ^ (1 / q)) hinv_eq.symm)

/-- Sharp repaired nonlinear Bihari-type power inequality (global non-explosion form): if
`z(t) ≤ K₁ + K₂ (∫ 0..t h(s)^q φ₁(z(s))^q φ₂(z(s))^q ds)^(1/q)` for `t ∈ (0, τ]` with `q > 1`
and `K₁ > 0`, and `E(ξ) → +∞` as `ξ → +∞`, then
`z(τ) ≤ [E⁻¹(E(2^(q - 1) K₁^q) + 2^(q - 1) K₂^q ∫ 0..τ h(s)^q ds)]^(1/q)`. -/
theorem bihari_rpow_le {h z φ₁ φ₂ : ℝ → ℝ} {q K₁ K₂ ξ₀ τ : ℝ}
    (hq : 1 < q) (hK₁ : 0 < K₁) (hK₂ : 0 ≤ K₂) (hξ₀ : 0 < ξ₀) (hτ : 0 < τ)
    (hh_cont : ContinuousOn h (Icc 0 τ)) (hh_nonneg : ∀ s ∈ Icc 0 τ, 0 ≤ h s)
    (hz_cont : ContinuousOn z (Icc 0 τ)) (hz_nonneg : ∀ s ∈ Icc 0 τ, 0 ≤ z s)
    (hφ₁_cont : ContinuousOn φ₁ (Ici 0)) (hφ₁_mono : MonotoneOn φ₁ (Ici 0))
    (hφ₁_pos : ∀ r > 0, 0 < φ₁ r)
    (hφ₂_cont : ContinuousOn φ₂ (Ici 0)) (hφ₂_mono : MonotoneOn φ₂ (Ici 0))
    (hφ₂_pos : ∀ r > 0, 0 < φ₂ r)
    (hle : ∀ t ∈ Ioc 0 τ, z t ≤ K₁ + K₂ *
      (∫ s in (0 : ℝ)..t, h s ^ q * φ₁ (z s) ^ q * φ₂ (z s) ^ q) ^ (1 / q))
    (hdiv : Tendsto (ODE.bihariPrimitive
        (fun s ↦ φ₁ (s ^ (1 / q)) ^ q * φ₂ (s ^ (1 / q)) ^ q) ξ₀) atTop atTop) :
    z τ ≤ (Function.invFunOn
      (ODE.bihariPrimitive (fun s ↦ φ₁ (s ^ (1 / q)) ^ q * φ₂ (s ^ (1 / q)) ^ q) ξ₀)
      (Ioi 0)
      (ODE.bihariPrimitive
        (fun s ↦ φ₁ (s ^ (1 / q)) ^ q * φ₂ (s ^ (1 / q)) ^ q) ξ₀ (2 ^ (q - 1) * K₁ ^ q) +
        2 ^ (q - 1) * K₂ ^ q * ∫ s in (0 : ℝ)..τ, h s ^ q)) ^ (1 / q) := by
  obtain ⟨hψ_cont, _, hψ_pos⟩ :=
    psi_props hq hφ₁_cont hφ₁_mono hφ₁_pos hφ₂_cont hφ₂_mono hφ₂_pos
  let c : ℝ := 2 ^ (q - 1) * K₁ ^ q
  have hc : 0 < c := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hK₁ _)
  let y : ℝ := ODE.bihariPrimitive (fun s ↦ φ₁ (s ^ (1 / q)) ^ q * φ₂ (s ^ (1 / q)) ^ q) ξ₀ c +
    2 ^ (q - 1) * K₂ ^ q * ∫ s in (0 : ℝ)..τ, h s ^ q
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..τ, h s ^ q :=
    intervalIntegral.integral_nonneg hτ.le fun s hs ↦ Real.rpow_nonneg (hh_nonneg s hs) _
  have hcy : ODE.bihariPrimitive (fun s ↦ φ₁ (s ^ (1 / q)) ^ q * φ₂ (s ^ (1 / q)) ^ q) ξ₀ c ≤ y :=
    le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hK₂ _)) hint_nn)
  obtain ⟨b, hb_ge, hy_le⟩ := ((eventually_ge_atTop c).and (hdiv.eventually_ge_atTop y)).exists
  obtain ⟨M, hM_mem, hM_eq⟩ := intermediate_value_Icc hb_ge (fun r hr ↦
    (ODE.hasDerivAt_bihariPrimitive hξ₀ (hc.trans_le hr.1)
      (hψ_cont.mono Ioi_subset_Ici_self) hψ_pos).continuousAt.continuousWithinAt) ⟨hcy, hy_le⟩
  exact bihari_rpow_le_of_mem_image hq hK₁ hK₂ hξ₀ hτ hh_cont hh_nonneg hz_cont hz_nonneg
    hφ₁_cont hφ₁_mono hφ₁_pos hφ₂_cont hφ₂_mono hφ₂_pos hle ⟨M, hc.trans_le hM_mem.1, hM_eq⟩

end BihariRpow
end Papers.arxiv_2011_09562
