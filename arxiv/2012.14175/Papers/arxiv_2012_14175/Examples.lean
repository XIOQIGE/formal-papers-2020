module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Li, David Sauzin, Shanzhong Sun,
   "Hadamard Product and Resurgence Theory", arXiv:2012.14175v1, https://arxiv.org/abs/2012.14175v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.GeneratingSeries
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2012_14175.Continuability
public import Papers.arxiv_2012_14175.HadamardProduct

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2012_14175.MainTheorem
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Complex.Conformal.Continuation.Trans
import TauCeti.Analysis.Complex.Conformal.GlobalBranch

/-!
# Section 1 Examples: `-log(1 - ξ)`, `Li₂(ξ)`, and Multi-Point Non-Vacuity

This module formalizes the concrete Section 1 examples from *Hadamard Product and Resurgence
Theory* (`arXiv:2012.14175v1`):

1. `negLogOneSubSeries` (`f₀(ξ) = -log(1 - ξ)`), `negLogDivSeries` (`f₁(ξ) = -log(1 - ξ) / ξ`),
   and `dilogSeries` (`Li₂(ξ) = f₀ ⊙ f₀ = ∑_{n ≥ 1} ξⁿ / n²`).
2. `isOmContinuable_negLogOneSubSeries`: `{1}`-continuability of `f₀`.
3. `isOmContinuable_dilogSeries` and `isOmContinuable_negLogDivSeries`: `{0, 1}`-continuability
   of `Li₂ = f₀ ⊙ f₀` (via Theorem A, `isOmContinuable_hadamardMul`) and `f₁`.
4. `not_isOmContinuable_singleton_one_dilogSeries`: `Li₂` is not `{1}`-continuable, demonstrating
   the necessity of `{0}` in `Ω = {0} ∪ A * B`.
5. `isOmContinuable_sum_geomSeries` and `nonvacuity_multipoint_hadamard`: multi-point
   non-vacuity witnesses for Theorem A on `A = {1, 2}` and `B = {1, 3}`.

## Source correspondence

* Section 1 (`arXiv:2012.14175v1`, lines 949–974).
-/

public section

open Complex Filter Metric PowerSeries Set Topology unitInterval
open scoped ENNReal NNReal Pointwise Real

namespace Papers.arxiv_2012_14175

section SeriesDefinitions

/-- Formal power series `f₀(ξ) = -log(1 - ξ) = ∑_{n ≥ 1} ξⁿ / n`. -/
noncomputable def negLogOneSubSeries : PowerSeries ℂ :=
  PowerSeries.mk fun n : ℕ ↦ if n = 0 then 0 else (1 : ℂ) / n

/-- Defining equation for `negLogOneSubSeries`. -/
theorem negLogOneSubSeries_def :
    negLogOneSubSeries = PowerSeries.mk fun n : ℕ ↦ if n = 0 then 0 else (1 : ℂ) / n := by
  unfold negLogOneSubSeries; rfl

/-- Coefficient formula for `negLogOneSubSeries`. -/
@[simp, grind =]
theorem coeff_negLogOneSubSeries (n : ℕ) :
    coeff n negLogOneSubSeries = if n = 0 then 0 else (1 : ℂ) / n := by
  rw [negLogOneSubSeries_def, coeff_mk]

/-- Formal power series `f₁(ξ) = -log(1 - ξ) / ξ = ∑_{n ≥ 0} ξⁿ / (n + 1)`. -/
noncomputable def negLogDivSeries : PowerSeries ℂ :=
  PowerSeries.mk fun n : ℕ ↦ (1 : ℂ) / (n + 1)

/-- Defining equation for `negLogDivSeries`. -/
theorem negLogDivSeries_def :
    negLogDivSeries = PowerSeries.mk fun n : ℕ ↦ (1 : ℂ) / (n + 1) := by
  unfold negLogDivSeries; rfl

/-- Coefficient formula for `negLogDivSeries`. -/
@[simp, grind =]
theorem coeff_negLogDivSeries (n : ℕ) :
    coeff n negLogDivSeries = (1 : ℂ) / (n + 1) := by
  rw [negLogDivSeries_def, coeff_mk]

/-- Dilogarithm formal power series `Li₂(ξ) = f₀ ⊙ f₀ = ∑_{n ≥ 1} ξⁿ / n²`. -/
noncomputable def dilogSeries : PowerSeries ℂ :=
  hadamardMul negLogOneSubSeries negLogOneSubSeries

/-- Defining equation for `dilogSeries`. -/
theorem dilogSeries_def :
    dilogSeries = hadamardMul negLogOneSubSeries negLogOneSubSeries := by
  unfold dilogSeries; rfl

/-- Coefficient formula for `dilogSeries`. -/
@[simp, grind =]
theorem coeff_dilogSeries (n : ℕ) :
    coeff n dilogSeries = if n = 0 then 0 else (1 : ℂ) / (n : ℂ) ^ 2 := by
  rw [dilogSeries_def, coeff_hadamardMul, coeff_negLogOneSubSeries]
  split_ifs with hn
  · simp
  · ring

end SeriesDefinitions

section RadiusAndLocalIdentities

/-- The convergence radius of `negLogOneSubSeries` equals `1`. -/
theorem radius_negLogOneSubSeries : negLogOneSubSeries.radius = 1 := by
  refine le_antisymm (le_of_not_gt fun hgt ↦ ?_) (le_radius_of_bound 1 (r := 1) fun n ↦ ?_)
  · have hmem : (1 : ℂ) ∈ openDiscOfConvergence negLogOneSubSeries := by
      rw [mem_openDiscOfConvergence]; simpa using hgt
    refine Real.not_summable_one_div_natCast
      ((summable_norm_coeff_mul_pow_of_mem_openDisc hmem).congr fun n ↦ ?_)
    rcases n with _ | n
    · simp
    · simp only [coeff_negLogOneSubSeries, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, norm_one, one_pow, mul_one, norm_div, Complex.norm_natCast]
  · rw [coeff_negLogOneSubSeries]
    split_ifs with hn
    · simp
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
      simpa [Complex.norm_natCast] using inv_le_one_of_one_le₀ hn1

/-- The open disc of convergence of `negLogOneSubSeries` is the open unit ball `ball 0 1`. -/
theorem openDiscOfConvergence_negLogOneSubSeries :
    openDiscOfConvergence negLogOneSubSeries = ball (0 : ℂ) 1 := by
  ext ξ
  rw [mem_openDiscOfConvergence, radius_negLogOneSubSeries, mem_ball_zero_iff, ← coe_nnNorm,
    NNReal.coe_lt_one, ← ENNReal.coe_one, ENNReal.coe_lt_coe]

/-- On `ball (0 : ℂ) 1`, `negLogOneSubSeries.evalAt ξ = -Complex.log (1 - ξ)`. -/
theorem evalAt_negLogOneSubSeries_eq_neg_log {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) :
    negLogOneSubSeries.evalAt ξ = -Complex.log (1 - ξ) := by
  have hsum1 := hasSum_evalAt_of_mem_openDisc
    (openDiscOfConvergence_negLogOneSubSeries.symm ▸ hξ)
  have hsum2 := Complex.hasSum_taylorSeries_neg_log (mem_ball_zero_iff.mp hξ)
  have hterm : (fun n : ℕ ↦ coeff n negLogOneSubSeries * ξ ^ n) = fun n : ℕ ↦ ξ ^ n / n := by
    ext n; rcases n with _ | n <;> simp [div_eq_mul_inv, mul_comm]
  rw [hterm] at hsum1
  exact hsum1.unique hsum2

/-- On `ball (0 : ℂ) 1`, `negLogOneSubSeries.evalAt` has derivative `(1 - ξ)⁻¹`. -/
theorem hasDerivAt_evalAt_negLogOneSubSeries {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) :
    HasDerivAt negLogOneSubSeries.evalAt (1 - ξ)⁻¹ ξ := by
  have hslit : 1 - ξ ∈ slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left
    have hre : ξ.re < 1 := (re_le_norm ξ).trans_lt (mem_ball_zero_iff.mp hξ)
    simp [sub_pos.mpr hre]
  have hsub : HasDerivAt (fun z : ℂ ↦ 1 - z) (-1) ξ := by
    simpa using (hasDerivAt_id ξ).const_sub (1 : ℂ)
  have hlog : HasDerivAt (fun z : ℂ ↦ -Complex.log (1 - z)) (1 - ξ)⁻¹ ξ :=
    (((Complex.hasDerivAt_log hslit).comp ξ hsub).neg).congr_deriv (by ring)
  exact hlog.congr_of_eventuallyEq (eventuallyEq_of_mem (isOpen_ball.mem_nhds hξ) fun _ hz ↦
    evalAt_negLogOneSubSeries_eq_neg_log hz)

/-- On `ball (0 : ℂ) 1`, `deriv negLogOneSubSeries.evalAt ξ = (1 - ξ)⁻¹`. -/
theorem deriv_evalAt_negLogOneSubSeries {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) :
    deriv negLogOneSubSeries.evalAt ξ = (1 - ξ)⁻¹ :=
  (hasDerivAt_evalAt_negLogOneSubSeries hξ).deriv

/-- The convergence radius of `negLogDivSeries` equals `1`. -/
theorem radius_negLogDivSeries : negLogDivSeries.radius = 1 := by
  refine le_antisymm (le_of_not_gt fun hgt ↦ ?_) (le_radius_of_bound 1 (r := 1) fun n ↦ ?_)
  · have hmem : (1 : ℂ) ∈ openDiscOfConvergence negLogDivSeries := by
      rw [mem_openDiscOfConvergence]; simpa using hgt
    have hinv : Summable fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) :=
      (summable_norm_coeff_mul_pow_of_mem_openDisc hmem).congr fun n ↦ by
        rw [coeff_negLogDivSeries, norm_one, one_pow, mul_one, norm_div, norm_one,
          ← Nat.cast_succ, Complex.norm_natCast]
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hinv)
  · rw [coeff_negLogDivSeries, norm_div, norm_one, ← Nat.cast_succ, Complex.norm_natCast,
      NNReal.coe_one, one_pow, mul_one, one_div]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)

/-- The open disc of convergence of `negLogDivSeries` is `ball (0 : ℂ) 1`. -/
theorem openDiscOfConvergence_negLogDivSeries :
    openDiscOfConvergence negLogDivSeries = ball (0 : ℂ) 1 := by
  ext ξ
  rw [mem_openDiscOfConvergence, radius_negLogDivSeries, mem_ball_zero_iff, ← coe_nnNorm,
    NNReal.coe_lt_one, ← ENNReal.coe_one, ENNReal.coe_lt_coe]

/-- On `ball (0 : ℂ) 1`, `ξ * negLogDivSeries.evalAt ξ = negLogOneSubSeries.evalAt ξ`. -/
theorem mul_evalAt_negLogDivSeries {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) :
    ξ * negLogDivSeries.evalAt ξ = negLogOneSubSeries.evalAt ξ := by
  have h1 := (hasSum_evalAt_of_mem_openDisc
    (openDiscOfConvergence_negLogDivSeries.symm ▸ hξ)).mul_left ξ
  have h2 : HasSum (fun n : ℕ ↦ coeff (n + 1) negLogOneSubSeries * ξ ^ (n + 1))
      (negLogOneSubSeries.evalAt ξ) := by
    rw [hasSum_nat_add_iff 1 (f := fun n ↦ coeff n negLogOneSubSeries * ξ ^ n)]
    have hz : ∑ i ∈ Finset.range 1, coeff i negLogOneSubSeries * ξ ^ i = 0 := by simp
    rw [hz, add_zero]
    exact hasSum_evalAt_of_mem_openDisc (openDiscOfConvergence_negLogOneSubSeries.symm ▸ hξ)
  have hcongr : (fun n : ℕ ↦ ξ * (coeff n negLogDivSeries * ξ ^ n)) =
      fun n : ℕ ↦ coeff (n + 1) negLogOneSubSeries * ξ ^ (n + 1) := by
    ext n; simp [pow_succ]; ring
  rw [hcongr] at h1
  exact h1.unique h2

/-- The convergence radius of `dilogSeries` is at least `1`. -/
theorem one_le_radius_dilogSeries : (1 : ℝ≥0∞) ≤ dilogSeries.radius := by
  calc (1 : ℝ≥0∞) = negLogOneSubSeries.radius * negLogOneSubSeries.radius := by
        rw [radius_negLogOneSubSeries, mul_one]
    _ ≤ dilogSeries.radius := mul_radius_le_radius_hadamardMul _ _

/-- On `ball (0 : ℂ) 1`, `ξ * deriv dilogSeries.evalAt ξ = negLogOneSubSeries.evalAt ξ`. -/
theorem mul_deriv_evalAt_dilogSeries {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) :
    ξ * deriv dilogSeries.evalAt ξ = negLogOneSubSeries.evalAt ξ := by
  let p := FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n dilogSeries
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    rw [← radius_eq_radius_ofScalars ℂ dilogSeries]; exact one_le_radius_dilogSeries
  have hp_fps : HasFPowerSeriesOnBall dilogSeries.evalAt p 0 p.radius := by
    have hfun : dilogSeries.evalAt = p.sum := funext fun z ↦ by
      rw [evalAt_def, FormalMultilinearSeries.sum]
      exact tsum_congr fun n ↦ by simp [p, smul_eq_mul, mul_comm]
    rw [hfun]; exact p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)
  have hξ_rad : ‖ξ‖ₑ < p.radius :=
    (by simpa [eNorm_eq_nnNorm, ← coe_nnNorm] using mem_ball_zero_iff.mp hξ : ‖ξ‖ₑ < 1).trans_le
      hrad
  have hderiv := hp_fps.iteratedDeriv_eq_tsum_descFactorial_mul_pow hξ_rad 1
  simp only [iteratedDeriv_one, Nat.descFactorial_one] at hderiv
  have hsumm_shift : Summable fun m : ℕ ↦ ((1 : ℂ) / (m + 1 : ℕ)) * ξ ^ m := by
    refine (summable_geometric_of_lt_one (norm_nonneg ξ)
      (mem_ball_zero_iff.mp hξ)).of_norm_bounded fun m ↦ ?_
    rw [norm_mul, norm_pow, one_div, norm_inv, Complex.norm_natCast]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg ξ) m)
      (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos m))
  have hsumm : Summable fun k : ℕ ↦ (k : ℂ) * coeff k dilogSeries * ξ ^ (k - 1) := by
    rw [← summable_nat_add_iff 1]
    refine hsumm_shift.congr fun m ↦ ?_
    simp only [coeff_dilogSeries, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    have hm0 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    push_cast; field_simp [hm0]
  rw [hderiv, ← hsumm.tsum_mul_left ξ, ← (hasSum_evalAt_of_mem_openDisc
    (openDiscOfConvergence_negLogOneSubSeries.symm ▸ hξ)).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rcases k with _ | k
  · simp
  · simp only [coeff_dilogSeries, coeff_negLogOneSubSeries, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hk0 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [pow_succ]; push_cast; field_simp [hk0]; ring

/-- On `ball (0 : ℂ) 1`, `deriv dilogSeries.evalAt ξ = negLogDivSeries.evalAt ξ`. -/
theorem deriv_evalAt_dilogSeries {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) :
    deriv dilogSeries.evalAt ξ = negLogDivSeries.evalAt ξ := by
  by_cases hξ0 : ξ = 0
  · subst hξ0
    have hball : ball (0 : ℂ) 1 ⊆ openDiscOfConvergence dilogSeries := fun z hz ↦ by
      rw [mem_openDiscOfConvergence]
      have h1 : (‖z‖₊ : ℝ≥0∞) < 1 := by
        simpa [← ENNReal.coe_one, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm] using
          mem_ball_zero_iff.mp hz
      exact h1.trans_le one_le_radius_dilogSeries
    have hd_cont : ContinuousOn (deriv dilogSeries.evalAt) (ball (0 : ℂ) 1) :=
      ((analyticOnNhd_evalAt_openDiscOfConvergence dilogSeries).mono hball).deriv.continuousOn
    have hg_cont : ContinuousOn negLogDivSeries.evalAt (ball (0 : ℂ) 1) :=
      (analyticOnNhd_evalAt_openDiscOfConvergence negLogDivSeries).mono
        (openDiscOfConvergence_negLogDivSeries ▸ Subset.rfl) |>.continuousOn
    have hreal : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hseq : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
    have hmem : ∀ n : ℕ, ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := fun n ↦ by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
    have heq_n : ∀ n : ℕ,
        deriv dilogSeries.evalAt ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) =
          negLogDivSeries.evalAt ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) := fun n ↦ by
      have hne : ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))
      exact mul_left_cancel₀ hne
        ((mul_deriv_evalAt_dilogSeries (hmem n)).trans
          (mul_evalAt_negLogDivSeries (hmem n)).symm)
    have h1 := (hd_cont.continuousWithinAt (mem_ball_self zero_lt_one)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
        (Eventually.of_forall hmem))
    have h2 := (hg_cont.continuousWithinAt (mem_ball_self zero_lt_one)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
        (Eventually.of_forall hmem))
    exact tendsto_nhds_unique (h1.congr fun n ↦ heq_n n) h2
  · exact mul_left_cancel₀ hξ0
      ((mul_deriv_evalAt_dilogSeries hξ).trans (mul_evalAt_negLogDivSeries hξ).symm)

/-- Integral representation of the dilogarithm on the open unit disc: for `ξ ∈ ball (0 : ℂ) 1`,
`Li₂(ξ) = ∫₀^ξ f₁(ξ₁) dξ₁ = ∫ t in 0..1, f₁(t * ξ) * ξ`. -/
theorem evalAt_dilogSeries_eq_integral {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) :
    dilogSeries.evalAt ξ =
      ∫ t in (0 : ℝ)..1, negLogDivSeries.evalAt ((t : ℂ) * ξ) * ξ := by
  have hball : ball (0 : ℂ) 1 ⊆ openDiscOfConvergence dilogSeries := fun z hz ↦ by
    rw [mem_openDiscOfConvergence]
    have h1 : (‖z‖₊ : ℝ≥0∞) < 1 := by
      simpa [← ENNReal.coe_one, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm] using
        mem_ball_zero_iff.mp hz
    exact h1.trans_le one_le_radius_dilogSeries
  have hmem : ∀ t ∈ uIcc (0 : ℝ) 1, (t : ℂ) * ξ ∈ ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg ξ) ht.2).trans_lt (mem_ball_zero_iff.mp hξ)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ dilogSeries.evalAt ((r : ℂ) * ξ))
        (negLogDivSeries.evalAt ((t : ℂ) * ξ) * ξ) t := fun t ht ↦ by
    have htz := hmem t ht
    have hda : HasDerivAt dilogSeries.evalAt (negLogDivSeries.evalAt ((t : ℂ) * ξ))
        ((t : ℂ) * ξ) := by
      rw [← deriv_evalAt_dilogSeries htz]
      exact ((analyticOnNhd_evalAt_openDiscOfConvergence dilogSeries _
        (hball htz)).differentiableAt).hasDerivAt
    have hlin : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * ξ) ξ t := by
      simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const ξ
    exact (hda.comp t hlin).congr_deriv (by simp)
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ negLogDivSeries.evalAt ((t : ℂ) * ξ) * ξ) MeasureTheory.volume 0 1 := by
    have hcont : ContinuousOn (fun t : ℝ ↦ negLogDivSeries.evalAt ((t : ℂ) * ξ) * ξ)
        (Icc 0 1) := by
      refine (((analyticOnNhd_evalAt_openDiscOfConvergence negLogDivSeries).mono
        (openDiscOfConvergence_negLogDivSeries ▸ Subset.rfl)).continuousOn.comp
        (Complex.continuous_ofReal.mul continuous_const).continuousOn
        fun t ht ↦ hmem t (by rwa [uIcc_of_le zero_le_one])).mul continuousOn_const
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have h0 : dilogSeries.evalAt (0 : ℂ) = 0 := by
    have hsum0 := hasSum_evalAt_of_mem_openDisc (hball (mem_ball_self zero_lt_one))
    have hz : (fun n : ℕ ↦ coeff n dilogSeries * (0 : ℂ) ^ n) = fun _ ↦ 0 := by
      ext n; rcases n with _ | n <;> simp
    rw [hz] at hsum0
    exact hsum0.unique hasSum_zero
  rw [ofReal_one, one_mul, ofReal_zero, zero_mul, h0, sub_zero] at hftc
  exact hftc.symm

end RadiusAndLocalIdentities

section ContinuabilityExamples

/-- `-log(1 - ξ)` (`negLogOneSubSeries`) is `{1}`-continuable. -/
theorem isOmContinuable_negLogOneSubSeries : IsOmContinuable {(1 : ℂ)} negLogOneSubSeries := by
  refine ⟨by rw [radius_negLogOneSubSeries]; exact zero_lt_one, fun γ hγc hγ_avoid hγ0 ↦ ?_⟩
  rw [openDiscOfConvergence_negLogOneSubSeries, mem_ball_zero_iff] at hγ0
  obtain ⟨t_min, -, ht_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (hγc.dist continuous_const).continuousOn
  have hd_pos : 0 < dist (γ t_min) (1 : ℂ) :=
    dist_pos.mpr fun heq ↦ hγ_avoid t_min (by simp [heq])
  let r : ℝ := min ((1 - ‖γ 0‖) / 2) (dist (γ t_min) (1 : ℂ) / 2)
  have hr_pos : 0 < r := lt_min (by linarith) (by positivity)
  have hball0 : ball (γ 0) r ⊆ ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    have h1 : dist z (γ 0) < (1 - ‖γ 0‖) / 2 := (mem_ball.mp hz).trans_le (min_le_left _ _)
    calc ‖z‖ ≤ dist z (γ 0) + ‖γ 0‖ := by simpa [dist_zero_right] using dist_triangle z (γ 0) 0
      _ < 1 := by linarith
  have hball_avoid : ∀ t : I, ∀ z ∈ ball (γ t) r, z ≠ 1 := fun t z hz h1 ↦ by
    have hle : dist (γ t_min) (1 : ℂ) ≤ dist (γ t) 1 := ht_min (mem_univ t)
    have hlt : dist z (γ t) < dist (γ t_min) (1 : ℂ) / 2 :=
      (mem_ball.mp hz).trans_le (min_le_right _ _)
    rw [h1, dist_comm] at hlt; linarith
  obtain ⟨δ, hδ_pos, hδ_unif⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hγc) (r / 2) (by positivity)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, Nat.cast_zero] at hN_gt
    exact absurd (div_pos one_pos hδ_pos) hN_gt.not_gt
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hN_inv : 1 / (N : ℝ) < δ := by rwa [div_lt_comm₀ hN_real hδ_pos]
  let tgrid : ℕ → I := fun k ↦ projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ) / N)
  let c : ℕ → ℂ := fun k ↦ γ (tgrid k)
  have hc0 : c 0 = γ 0 := by
    have ht0 : tgrid 0 = 0 := by ext; simp [tgrid]
    simp [c, ht0]
  have hstep_dist : ∀ k < N, ∀ t : I, (k : ℝ) / N ≤ t → (t : ℝ) ≤ (k + 1 : ℝ) / N →
      dist (γ t) (c k) < r / 2 := fun k hk t hlo hhi ↦ by
    have hk_mem : (k : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk.le) hN_real.le⟩
    have ht_eq : ((tgrid k : I) : ℝ) = (k : ℝ) / N := by
      simp [tgrid, projIcc_of_mem zero_le_one hk_mem]
    have hdist_t : dist t (tgrid k) < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, ht_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
      have hdiff : (t : ℝ) - (k : ℝ) / N ≤ 1 / (N : ℝ) := by
        linarith [show ((k + 1 : ℝ) / N - (k : ℝ) / N = 1 / (N : ℝ)) by ring]
      exact hdiff.trans_lt hN_inv
    exact hδ_unif hdist_t
  have hexact : ∀ k : ℕ, ∃ Q : ℂ → ℂ, ∀ z ∈ ball (c k) r, HasDerivAt Q (1 - z)⁻¹ z := fun k ↦ by
    refine DifferentiableOn.isExactOn_ball fun z hz ↦ ?_
    have hne : 1 - z ≠ 0 := sub_ne_zero.mpr (hball_avoid (tgrid k) z hz).symm
    exact (by fun_prop (disch := exact hne) :
      DifferentiableAt ℂ (fun w : ℂ ↦ (1 - w)⁻¹) z).differentiableWithinAt
  choose Q hQ using hexact
  let P : ℕ → ℂ → ℂ := Nat.rec negLogOneSubSeries.evalAt
    fun k Pk z ↦ Q (k + 1) z + (Pk (c (k + 1)) - Q (k + 1) (c (k + 1)))
  have hP_deriv : ∀ k : ℕ, ∀ z ∈ ball (c k) r, HasDerivAt (P k) (1 - z)⁻¹ z := by
    intro k
    cases k with
    | zero => intro z hz; exact hasDerivAt_evalAt_negLogOneSubSeries (hball0 (hc0 ▸ hz))
    | succ k =>
      intro z hz
      simpa [P] using (hQ (k + 1) z hz).add_const (P k (c (k + 1)) - Q (k + 1) (c (k + 1)))
  have hP_overlap : ∀ k < N, EqOn (P (k + 1)) (P k) (ball (c (k + 1)) (r / 2)) := fun k hk ↦ by
    have hk1_mem : ((k + 1 : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk) hN_real.le⟩
    have hval : ((tgrid (k + 1) : I) : ℝ) = ((k + 1 : ℕ) : ℝ) / N := by
      simp [tgrid, projIcc_of_mem zero_le_one hk1_mem]
    have hc_dist : dist (c (k + 1)) (c k) < r / 2 :=
      hstep_dist k hk (tgrid (k + 1)) (by rw [hval]; gcongr; exact Nat.le_succ k)
        (by rw [hval]; push_cast; rfl)
    have hsub1 : ball (c (k + 1)) (r / 2) ⊆ ball (c (k + 1)) r := ball_subset_ball (by linarith)
    have hsub2 : ball (c (k + 1)) (r / 2) ⊆ ball (c k) r := fun z hz ↦ by
      rw [mem_ball] at hz ⊢; exact (dist_triangle z (c (k + 1)) (c k)).trans_lt (by linarith)
    have hdiff_sub : DifferentiableOn ℂ (fun z ↦ P (k + 1) z - P k z)
        (ball (c (k + 1)) (r / 2)) := fun z hz ↦
      ((hP_deriv (k + 1) z (hsub1 hz)).sub
        (hP_deriv k z (hsub2 hz))).differentiableAt.differentiableWithinAt
    have hderiv_zero : (ball (c (k + 1)) (r / 2)).EqOn
        (deriv (fun z ↦ P (k + 1) z - P k z)) 0 := fun z hz ↦ by
      have h := (hP_deriv (k + 1) z (hsub1 hz)).sub (hP_deriv k z (hsub2 hz))
      simpa [Pi.sub_def] using h.deriv
    intro z hz
    have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      hdiff_sub hderiv_zero hz (mem_ball_self (by positivity))
    exact sub_eq_zero.mp (hconst.trans (by dsimp [P]; ring))
  let idx : I → ℕ := fun t ↦ min (N - 1) ⌊(t : ℝ) * N⌋₊
  let f : I → ℂ → ℂ := fun t ↦ P (idx t)
  let J : ℕ → Set I := fun k ↦ {t : I | (k : ℝ) / N ≤ t ∧ (t : ℝ) ≤ (k + 1 : ℝ) / N}
  have hJ_closed : ∀ k : ℕ, IsClosed (J k) := fun k ↦
    (isClosed_le continuous_const continuous_subtype_val).inter
      (isClosed_le continuous_subtype_val continuous_const)
  have hJ_cont : ∀ k < N, TauCeti.IsAnalyticContinuationAlong f γ (J k) := fun k hk ↦ by
    have hPk_diff : DifferentiableOn ℂ (P k) (ball (c k) r) := fun z hz ↦
      (hP_deriv k z hz).differentiableAt.differentiableWithinAt
    have hconst := TauCeti.IsAnalyticContinuationAlong.of_differentiableOn isOpen_ball hPk_diff
      (hγc.continuousOn (s := J k)) fun t ht ↦ by
        rcases ht with ⟨ht1, ht2⟩
        exact (hstep_dist k hk t ht1 ht2).trans (half_lt_self hr_pos)
    refine hconst.congr fun t ht ↦ ?_
    rcases ht with ⟨ht1, ht2⟩
    rcases lt_or_eq_of_le ht2 with hlt | heq
    · have hfl : ⌊(t : ℝ) * N⌋₊ = k := (Nat.floor_eq_iff (mul_nonneg t.2.1 hN_real.le)).mpr
        ⟨(div_le_iff₀ hN_real).mp ht1, (lt_div_iff₀ hN_real).mp hlt⟩
      have hidx : idx t = k := by dsimp [idx]; rw [hfl]; omega
      simp [f, hidx]
    · by_cases hk1 : k + 1 < N
      · have hfl : ⌊(t : ℝ) * N⌋₊ = k + 1 := by
          rw [heq, show ((k + 1 : ℝ) / N) * N = ((k + 1 : ℕ) : ℝ) by
            push_cast; field_simp [hN_real.ne'], Nat.floor_natCast]
        have hidx : idx t = k + 1 := by dsimp [idx]; rw [hfl]; omega
        have ht_mem : ((k + 1 : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
          ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk1.le) hN_real.le⟩
        have ht_eq : t = tgrid (k + 1) := by
          ext; rw [heq]; simp [tgrid, projIcc_of_mem zero_le_one ht_mem]
        rw [ht_eq]
        change P (idx (tgrid (k + 1))) =ᶠ[𝓝 (c (k + 1))] P k
        rw [← ht_eq, hidx]
        exact eventuallyEq_of_mem (ball_mem_nhds (c (k + 1)) (by positivity)) (hP_overlap k hk)
      · have hk_eq : k + 1 = N := by omega
        have ht1' : (t : ℝ) = 1 := by
          rw [heq, ← hk_eq]; push_cast; exact div_self (by positivity)
        have hfl : ⌊(t : ℝ) * N⌋₊ = N := by rw [ht1', one_mul, Nat.floor_natCast]
        have hidx : idx t = k := by dsimp [idx]; rw [hfl]; omega
        simp [f, hidx]
  have hunion : ∀ m ≤ N,
      TauCeti.IsAnalyticContinuationAlong f γ (⋃ k ∈ Finset.range m, J k) := fun m hm ↦ by
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
      exact ⟨continuousOn_empty _, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
    | succ m ih =>
      have hset : (⋃ k ∈ Finset.range (m + 1), J k) = (⋃ k ∈ Finset.range m, J k) ∪ J m := by
        ext t
        simp only [mem_iUnion, Finset.mem_range, mem_union, exists_prop]
        exact ⟨fun ⟨k, hk, htk⟩ ↦
            (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (fun h ↦ Or.inl ⟨k, h, htk⟩)
              (fun h ↦ Or.inr (h ▸ htk)),
          fun h ↦ h.elim (fun ⟨k, hk, htk⟩ ↦ ⟨k, Nat.lt_succ_of_lt hk, htk⟩)
            (fun h ↦ ⟨m, Nat.lt_succ_self m, h⟩)⟩
      rw [hset]
      exact (ih (Nat.le_of_lt hm)).union (hJ_cont m hm)
        (Finset.finite_toSet _ |>.isClosed_biUnion fun k _ ↦ hJ_closed k) (hJ_closed m)
  have huniv : (⋃ k ∈ Finset.range N, J k) = Set.univ := by
    ext t
    simp only [mem_iUnion, Finset.mem_range, mem_univ, iff_true]
    by_cases ht1 : (t : ℝ) = 1
    · refine ⟨N - 1, Nat.sub_lt hN_pos zero_lt_one, ?_, ?_⟩
      · rw [ht1]; exact div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le N 1) hN_real.le
      · have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = N := by exact_mod_cast Nat.sub_add_cancel hN_pos
        rw [ht1, hN1, div_self hN_real.ne']
    · have hfl_lt : ⌊(t : ℝ) * N⌋₊ < N :=
        (Nat.floor_lt (mul_nonneg t.2.1 hN_real.le)).mpr
          (by simpa [one_mul] using mul_lt_mul_of_pos_right (lt_of_le_of_ne t.2.2 ht1) hN_real)
      exact ⟨⌊(t : ℝ) * N⌋₊, hfl_lt,
        (div_le_iff₀ hN_real).mpr (Nat.floor_le (mul_nonneg t.2.1 hN_real.le)),
        (le_div_iff₀ hN_real).mpr (Nat.lt_floor_add_one ((t : ℝ) * N)).le⟩
  have hcont_univ : TauCeti.IsAnalyticContinuationAlong f γ Set.univ := huniv ▸ hunion N le_rfl
  have hf0 : f 0 = negLogOneSubSeries.evalAt := by
    have hidx0 : idx 0 = 0 := by simp [idx]
    simp [f, hidx0, P]
  exact TauCeti.continuesAlong_iff_exists.mpr ⟨f, hcont_univ, hf0 ▸ .rfl⟩

/-- `Li₂ = f₀ ⊙ f₀` (`dilogSeries`) is `{0, 1}`-continuable by Theorem A
(`isOmContinuable_hadamardMul`). -/
theorem isOmContinuable_dilogSeries : IsOmContinuable {(0 : ℂ), 1} dilogSeries := by
  have hthm := isOmContinuable_hadamardMul isClosed_singleton inferInstance
    isClosed_singleton inferInstance isOmContinuable_negLogOneSubSeries
    isOmContinuable_negLogOneSubSeries
  have hΩ : ({(0 : ℂ)} ∪ ({(1 : ℂ)} : Set ℂ) * {(1 : ℂ)}) = {(0 : ℂ), 1} := by
    ext z
    simp only [mem_union, mem_singleton_iff, Set.mem_mul, mem_insert_iff]
    constructor
    · rintro (rfl | ⟨a, rfl, b, rfl, rfl⟩) <;> simp
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨1, rfl, 1, rfl, mul_one 1⟩
  rw [dilogSeries_def, ← hΩ]
  exact hthm.2.2.2

/-- `f₁(ξ) = -log(1 - ξ) / ξ` (`negLogDivSeries`) is `{0, 1}`-continuable. -/
theorem isOmContinuable_negLogDivSeries : IsOmContinuable {(0 : ℂ), 1} negLogDivSeries := by
  refine ⟨by rw [radius_negLogDivSeries]; exact zero_lt_one, fun γ hγc hγ_avoid hγ0 ↦ ?_⟩
  rw [openDiscOfConvergence_negLogDivSeries] at hγ0
  have hγ_ne0 : ∀ t, γ t ≠ 0 := fun t ht ↦ hγ_avoid t (by simp [ht])
  have hγ_ne1 : ∀ t, γ t ∉ ({(1 : ℂ)} : Set ℂ) := fun t ht ↦
    hγ_avoid t (by simp [mem_singleton_iff.mp ht])
  have hcont0 := isOmContinuable_negLogOneSubSeries.continuesAlong hγc hγ_ne1
    (openDiscOfConvergence_negLogOneSubSeries.symm ▸ hγ0)
  have hcont_inv := TauCeti.ContinuesAlong.of_differentiableOn isClosed_singleton.isOpen_compl
    (fun ξ hξ ↦ (differentiableAt_inv hξ).differentiableWithinAt) hγc hγ_ne0
  refine (hcont0.mul hcont_inv).congr (eventuallyEq_of_mem
    ((isOpen_ball.inter isClosed_singleton.isOpen_compl).mem_nhds ⟨hγ0, hγ_ne0 0⟩) ?_)
  rintro ξ ⟨hξ_ball, hξ0⟩
  have hξ_ne : ξ ≠ 0 := hξ0
  simp only [Pi.mul_apply]
  rw [← mul_evalAt_negLogDivSeries hξ_ball, mul_comm ξ _, mul_assoc, mul_inv_cancel₀ hξ_ne,
    mul_one]

end ContinuabilityExamples

section NecessityOfZero

/-- **Necessity of `{0}` in Theorem A**: although `f₀(ξ) = -log(1 - ξ)` is `{1}`-continuable, its
Hadamard square `Li₂ = f₀ ⊙ f₀` (`dilogSeries`) is not `{1}`-continuable. -/
theorem not_isOmContinuable_singleton_one_dilogSeries :
    ¬ IsOmContinuable {(1 : ℂ)} dilogSeries := by
  intro hcont
  let γ₁_real : ℝ → ℂ := fun t ↦ 1 - (1 / 2 : ℂ) * Complex.exp (2 * π * Complex.I * t)
  let γ₁ : I → ℂ := fun t ↦ γ₁_real (t : ℝ)
  have hγ₁_cont : Continuous γ₁ := by unfold γ₁ γ₁_real; fun_prop
  have hγ₁_avoid : ∀ t : I, γ₁ t ∉ ({(1 : ℂ)} : Set ℂ) := fun t ht ↦ by
    have hne : (1 / 2 : ℂ) * Complex.exp (2 * π * Complex.I * (t : ℝ)) ≠ 0 :=
      mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
    have heq : (1 / 2 : ℂ) * Complex.exp (2 * π * Complex.I * (t : ℝ)) = 0 := by
      have ht' : 1 - (1 / 2 : ℂ) * Complex.exp (2 * π * Complex.I * (t : ℝ)) = 1 :=
        mem_singleton_iff.mp ht
      linear_combination -ht'
    exact hne heq
  have hγ₁0 : γ₁ 0 = 1 / 2 := by simp [γ₁, γ₁_real]; norm_num
  have hγ₁1 : γ₁ 1 = 1 / 2 := by
    have h1 : ((1 : I) : ℝ) = 1 := rfl
    simp only [γ₁, γ₁_real, h1, ofReal_one, mul_one, Complex.exp_two_pi_mul_I]
    norm_num
  have hhalf_ball : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hhalf_disc : (1 / 2 : ℂ) ∈ openDiscOfConvergence dilogSeries := by
    rw [mem_openDiscOfConvergence]
    have hnn : (‖(1 / 2 : ℂ)‖₊ : ℝ≥0∞) < 1 := by
      rw [← ENNReal.coe_one, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_one]
      norm_num
    exact hnn.trans_le one_le_radius_dilogSeries
  obtain ⟨h₁, hh₁, hh₁0⟩ := TauCeti.continuesAlong_iff_exists.mp
    (hcont.continuesAlong hγ₁_cont hγ₁_avoid (hγ₁0.symm ▸ hhalf_disc))
  rw [hγ₁0] at hh₁0
  let H₁ : I → ℂ → ℂ := fun t ξ ↦ ξ * deriv (h₁ t) ξ
  have hh₁_H : TauCeti.IsAnalyticContinuationAlong H₁ γ₁ Set.univ :=
    (TauCeti.IsAnalyticContinuationAlong.const hγ₁_cont.continuousOn
      fun _ _ ↦ analyticAt_id).mul hh₁.deriv
  have hH₁0_eq : H₁ 0 =ᶠ[𝓝 (1 / 2 : ℂ)] negLogOneSubSeries.evalAt := by
    have h1 : H₁ 0 =ᶠ[𝓝 (1 / 2 : ℂ)] fun ξ ↦ ξ * deriv dilogSeries.evalAt ξ :=
      hh₁0.deriv.mono fun ξ hξ ↦ by dsimp [H₁]; rw [hξ]
    exact h1.trans (eventuallyEq_of_mem (isOpen_ball.mem_nhds hhalf_ball) fun _ hz ↦
      mul_deriv_evalAt_dilogSeries hz)
  have hdiff_inv : DifferentiableOn ℂ (fun ξ : ℂ ↦ (1 - ξ)⁻¹) ({(1 : ℂ)}ᶜ) := fun ξ hξ ↦ by
    have hne : 1 - ξ ≠ 0 := sub_ne_zero.mpr (Ne.symm hξ)
    exact (by fun_prop (disch := exact hne) :
      DifferentiableAt ℂ (fun w : ℂ ↦ (1 - w)⁻¹) ξ).differentiableWithinAt
  have hderiv_H₁0 : (fun t ↦ deriv (H₁ t)) 0 =ᶠ[𝓝 (γ₁ 0)] (fun ξ : ℂ ↦ (1 - ξ)⁻¹) := by
    rw [hγ₁0]
    exact hH₁0_eq.deriv.trans (eventuallyEq_of_mem (isOpen_ball.mem_nhds hhalf_ball)
      fun _ hz ↦ deriv_evalAt_negLogOneSubSeries hz)
  have hderiv_H₁ : ∀ t : I, deriv (H₁ t) =ᶠ[𝓝 (γ₁ t)] (fun ξ : ℂ ↦ (1 - ξ)⁻¹) := fun t ↦
    hh₁_H.deriv.eventuallyEq_of_mapsTo isPreconnected_univ isClosed_singleton.isOpen_compl
      hdiff_inv (fun s _ ↦ hγ₁_avoid s) (mem_univ 0) (mem_univ t) hderiv_H₁0
  have hγ₁_deriv : ∀ t : ℝ, HasDerivAt γ₁_real
      (-((1 / 2 : ℂ) * (2 * π * Complex.I) * Complex.exp (2 * π * Complex.I * t))) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * π * Complex.I * (s : ℂ)) (2 * π * Complex.I) t := by
      simpa [Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.hasDerivAt.const_mul (2 * π * Complex.I)
    exact ((((Complex.hasDerivAt_exp _).comp t hlin).const_mul (1 / 2 : ℂ)).const_sub 1).congr_deriv
      (by ring)
  let g : ℝ → ℂ := fun t ↦ H₁ (projIcc (0 : ℝ) 1 zero_le_one t) (γ₁_real t)
  have hg_ev (s₀ : I) : g =ᶠ[𝓝[Icc 0 1] (s₀ : ℝ)] fun t ↦ H₁ s₀ (γ₁_real t) := by
    have hloc := hh₁_H.locallyEq s₀ (mem_univ s₀)
    rw [nhdsWithin_univ] at hloc
    have hloc_pt : ∀ᶠ u in 𝓝 s₀, H₁ u (γ₁ u) = H₁ s₀ (γ₁ u) := hloc.mono fun u hu ↦ hu.eq_of_nhds
    have hproj_val : projIcc (0 : ℝ) 1 zero_le_one (s₀ : ℝ) = s₀ :=
      projIcc_of_mem zero_le_one s₀.2
    rw [← hproj_val] at hloc_pt
    have hpull := continuous_projIcc.continuousAt.tendsto.eventually hloc_pt
    filter_upwards [nhdsWithin_le_nhds hpull, self_mem_nhdsWithin] with t ht htIcc
    have hproj_t : ((projIcc (0 : ℝ) 1 zero_le_one t : I) : ℝ) = t := by
      simp [projIcc_of_mem zero_le_one htIcc]
    simpa [g, γ₁, hproj_t, hproj_val] using ht
  have hg_cont : ContinuousOn g (Icc 0 1) := fun t₀ ht₀ ↦ by
    let s₀ : I := ⟨t₀, ht₀⟩
    have hcont_s₀ : ContinuousAt (fun t ↦ H₁ s₀ (γ₁_real t)) t₀ :=
      (show ContinuousAt (H₁ s₀) (γ₁_real t₀) from
        (hh₁_H.analyticAt s₀ (mem_univ s₀)).continuousAt).comp (hγ₁_deriv t₀).continuousAt
    exact hcont_s₀.continuousWithinAt.congr_of_eventuallyEq (hg_ev s₀)
      (by simp [g, projIcc_of_mem zero_le_one ht₀, s₀])
  have hg_deriv : ∀ t₀ ∈ Ioo (0 : ℝ) 1, HasDerivAt g (-(2 * π * Complex.I)) t₀ := fun t₀ ht₀ ↦ by
    let s₀ : I := ⟨t₀, Ioo_subset_Icc_self ht₀⟩
    have hev : g =ᶠ[𝓝 t₀] fun t ↦ H₁ s₀ (γ₁_real t) := by
      filter_upwards [eventually_nhdsWithin_iff.mp (hg_ev s₀), isOpen_Ioo.mem_nhds ht₀]
        with t ht htIoo
      exact ht (Ioo_subset_Icc_self htIoo)
    have hH_deriv : HasDerivAt (H₁ s₀) (1 - γ₁_real t₀)⁻¹ (γ₁_real t₀) := by
      have hana := (hh₁_H.analyticAt s₀ (mem_univ s₀)).differentiableAt.hasDerivAt
      rwa [(hderiv_H₁ s₀).eq_of_nhds] at hana
    have hval : (-((1 / 2 : ℂ) * (2 * π * Complex.I) * Complex.exp (2 * π * Complex.I * t₀))) •
        (1 - γ₁_real t₀)⁻¹ = -(2 * π * Complex.I) := by
      have h1sub : 1 - γ₁_real t₀ = (1 / 2 : ℂ) * Complex.exp (2 * π * Complex.I * t₀) := by
        simp [γ₁_real]
      have hexp_ne : Complex.exp (2 * π * Complex.I * t₀) ≠ 0 := Complex.exp_ne_zero _
      rw [smul_eq_mul, h1sub]; field_simp [hexp_ne]
    exact ((hH_deriv.scomp t₀ (hγ₁_deriv t₀)).congr_deriv hval).congr_of_eventuallyEq hev
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hg_cont hg_deriv
    intervalIntegrable_const
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hftc
  have hg0 : g 0 = H₁ 0 (1 / 2 : ℂ) := by
    have hp0 : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := by ext; simp
    simpa [g, hp0] using congrArg (H₁ 0) (by simpa [γ₁] using hγ₁0)
  have hg1 : g 1 = H₁ 1 (1 / 2 : ℂ) := by
    have hp1 : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := by ext; simp
    simpa [g, hp1] using congrArg (H₁ 1) (by simpa [γ₁] using hγ₁1)
  have hH_diff_val : H₁ 1 (1 / 2 : ℂ) - H₁ 0 (1 / 2 : ℂ) = -(2 * π * Complex.I) := by
    rw [← hg1, ← hg0, ← hftc]
  have hH₁1_eq : H₁ 1 =ᶠ[𝓝 (1 / 2 : ℂ)]
      fun ξ ↦ negLogOneSubSeries.evalAt ξ - 2 * π * Complex.I := by
    have hana1 : AnalyticAt ℂ (H₁ 1) (1 / 2 : ℂ) := by
      simpa [hγ₁1] using hh₁_H.analyticAt 1 (mem_univ 1)
    have hana0 : AnalyticAt ℂ negLogOneSubSeries.evalAt (1 / 2 : ℂ) :=
      analyticOnNhd_evalAt_openDiscOfConvergence negLogOneSubSeries (1 / 2 : ℂ)
        (openDiscOfConvergence_negLogOneSubSeries.symm ▸ hhalf_ball)
    have hderiv1 : deriv (H₁ 1) =ᶠ[𝓝 (1 / 2 : ℂ)] deriv negLogOneSubSeries.evalAt := by
      have h1 : deriv (H₁ 1) =ᶠ[𝓝 (1 / 2 : ℂ)] fun ξ ↦ (1 - ξ)⁻¹ := by
        simpa [hγ₁1] using hderiv_H₁ 1
      exact h1.trans (eventuallyEq_of_mem (isOpen_ball.mem_nhds hhalf_ball) fun _ hz ↦
        (deriv_evalAt_negLogOneSubSeries hz).symm)
    obtain ⟨ρ₁, hρ₁, hdiff₁⟩ := hana1.exists_ball_analyticOnNhd
    obtain ⟨ρ₂, hρ₂, hdiff₂⟩ := hana0.exists_ball_analyticOnNhd
    obtain ⟨ρ₃, hρ₃, heq₃⟩ := Metric.eventually_nhds_iff_ball.mp hderiv1
    let ρ : ℝ := min ρ₁ (min ρ₂ ρ₃)
    have hρ : 0 < ρ := lt_min hρ₁ (lt_min hρ₂ hρ₃)
    have hsub1 : ball (1 / 2 : ℂ) ρ ⊆ ball (1 / 2 : ℂ) ρ₁ := ball_subset_ball (min_le_left _ _)
    have hsub2 : ball (1 / 2 : ℂ) ρ ⊆ ball (1 / 2 : ℂ) ρ₂ :=
      ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
    have hsub3 : ball (1 / 2 : ℂ) ρ ⊆ ball (1 / 2 : ℂ) ρ₃ :=
      ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
    have hdiff_sub : DifferentiableOn ℂ
        (fun ξ ↦ H₁ 1 ξ - negLogOneSubSeries.evalAt ξ) (ball (1 / 2 : ℂ) ρ) :=
      (hdiff₁.differentiableOn.mono hsub1).sub (hdiff₂.differentiableOn.mono hsub2)
    have hderiv_zero : (ball (1 / 2 : ℂ) ρ).EqOn
        (deriv (fun ξ ↦ H₁ 1 ξ - negLogOneSubSeries.evalAt ξ)) 0 := fun ξ hξ ↦ by
      have hd1 := (hdiff₁.differentiableOn.mono hsub1).differentiableAt (isOpen_ball.mem_nhds hξ)
      have hd2 := (hdiff₂.differentiableOn.mono hsub2).differentiableAt (isOpen_ball.mem_nhds hξ)
      change deriv (H₁ 1 - negLogOneSubSeries.evalAt) ξ = 0
      rw [deriv_sub hd1 hd2, heq₃ ξ (hsub3 hξ), sub_self]
    refine eventuallyEq_of_mem (ball_mem_nhds (1 / 2 : ℂ) hρ) fun ξ hξ ↦ ?_
    have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      hdiff_sub hderiv_zero hξ (mem_ball_self hρ)
    have hval0 : H₁ 1 (1 / 2 : ℂ) - negLogOneSubSeries.evalAt (1 / 2 : ℂ) =
        -(2 * π * Complex.I) := by rw [← hH₁0_eq.eq_of_nhds]; exact hH_diff_val
    linear_combination hconst + hval0
  have hcontInside : TauCeti.ContinuesInside (h₁ 1) (ball (0 : ℂ) (3 / 4)) (1 / 2) := by
    refine TauCeti.ContinuesInside.of_forall fun c hc hcU hc0 ↦ ?_
    let p : Path (1 / 2 : ℂ) (1 / 2 : ℂ) := ⟨⟨γ₁, hγ₁_cont⟩, hγ₁0, hγ₁1⟩
    let q : Path (1 / 2 : ℂ) (c 1) := ⟨⟨c, hc⟩, hc0, rfl⟩
    have hpq_avoid : ∀ t, (p.trans q) t ∉ ({(1 : ℂ)} : Set ℂ) := fun t ht ↦ by
      have hmem : (p.trans q) t ∈ range (p.trans q) := mem_range_self t
      rw [Path.trans_range] at hmem
      rcases hmem with ⟨s, hs⟩ | ⟨s, hs⟩
      · exact hγ₁_avoid s (by simpa [p, ← hs] using ht)
      · have h1 : (1 : ℂ) ∈ ball (0 : ℂ) (3 / 4) := by
          rw [← mem_singleton_iff.mp ht, ← hs]; exact hcU s
        rw [mem_ball_zero_iff, norm_one] at h1
        norm_num at h1
    have hpq0 : (p.trans q) 0 ∈ openDiscOfConvergence dilogSeries := by
      rw [(p.trans q).source]; exact hhalf_disc
    obtain ⟨K, hK, hK0⟩ := TauCeti.continuesAlong_iff_exists.mp
      (hcont.continuesAlong (p.trans q).continuous hpq_avoid hpq0)
    rw [(p.trans q).source] at hK0
    have hzero : projIcc (0 : ℝ) 1 zero_le_one (((0 : I) : ℝ) / 2) = 0 := by
      ext; norm_num [coe_projIcc]
    have hstart : (fun t : I ↦ K (projIcc (0 : ℝ) 1 zero_le_one ((t : ℝ) / 2))) 0 =ᶠ[𝓝 (p 0)]
        h₁ 0 := by
      simp only [hzero]; rw [p.source]; exact hK0.trans hh₁0.symm
    have hmid := hK.left_of_trans.eventuallyEq hh₁ isPreconnected_univ (mem_univ 0) (mem_univ 1)
      hstart
    rw [p.target] at hmid
    have hjunc : projIcc (0 : ℝ) 1 zero_le_one ((((0 : I) : ℝ) + 1) / 2) =
        projIcc (0 : ℝ) 1 zero_le_one (((1 : I) : ℝ) / 2) := by
      ext; norm_num [coe_projIcc]
    refine TauCeti.continuesAlong_iff_exists.mpr
      ⟨fun t : I ↦ K (projIcc (0 : ℝ) 1 zero_le_one (((t : ℝ) + 1) / 2)), hK.right_of_trans, ?_⟩
    rw [hc0]
    simpa only [hjunc] using hmid
  have hsc : IsSimplyConnected (ball (0 : ℂ) (3 / 4)) :=
    have : ContractibleSpace (ball (0 : ℂ) (3 / 4)) :=
      (convex_ball (0 : ℂ) (3 / 4)).contractibleSpace ⟨0, mem_ball_self (by norm_num)⟩
    SimplyConnectedSpace.ofContractible _
  obtain ⟨F, hF_ana, hF_eq⟩ := hcontInside.exists_analyticOnNhd isOpen_ball hsc
    (mem_ball_zero_iff.mpr (by norm_num))
  let G : ℂ → ℂ := fun ξ ↦ ξ * deriv F ξ
  let K : ℂ → ℂ := fun ξ ↦ negLogOneSubSeries.evalAt ξ - 2 * π * Complex.I
  have hG_ana : AnalyticOnNhd ℂ G (ball (0 : ℂ) (3 / 4)) := analyticOnNhd_id.mul hF_ana.deriv
  have hK_ana : AnalyticOnNhd ℂ K (ball (0 : ℂ) (3 / 4)) := by
    have hsub : ball (0 : ℂ) (3 / 4) ⊆ openDiscOfConvergence negLogOneSubSeries := by
      rw [openDiscOfConvergence_negLogOneSubSeries]; exact ball_subset_ball (by norm_num)
    exact ((analyticOnNhd_evalAt_openDiscOfConvergence negLogOneSubSeries).mono hsub).sub
      analyticOnNhd_const
  have hGK_nhds : G =ᶠ[𝓝 (1 / 2 : ℂ)] K := by
    have h1 : G =ᶠ[𝓝 (1 / 2 : ℂ)] H₁ 1 := hF_eq.deriv.mono fun ξ hξ ↦ by dsimp [G, H₁]; rw [hξ]
    exact h1.trans hH₁1_eq
  have hGK_ball : EqOn G K (ball (0 : ℂ) (3 / 4)) :=
    hG_ana.eqOn_of_preconnected_of_eventuallyEq hK_ana (convex_ball _ _).isPreconnected
      (mem_ball_zero_iff.mpr (by norm_num)) hGK_nhds
  have hzero_eq := hGK_ball (mem_ball_self (by norm_num : (0 : ℝ) < 3 / 4))
  have hneg0 : negLogOneSubSeries.evalAt (0 : ℂ) = 0 := by
    rw [evalAt_negLogOneSubSeries_eq_neg_log (mem_ball_self zero_lt_one)]; simp
  simp only [G, K, zero_mul, hneg0, zero_sub] at hzero_eq
  exact (by simp [Real.pi_ne_zero, Complex.I_ne_zero] : (2 * π * Complex.I : ℂ) ≠ 0)
    (neg_eq_zero.mp hzero_eq.symm)

end NecessityOfZero

section MultiPointNonVacuity

/-- The two-term rational series `∑ (α₁⁻¹ⁿ + α₂⁻¹ⁿ) ξⁿ` (`α₁, α₂ ≠ 0`) is `{α₁, α₂}`-continuable,
providing genuine multi-point singular sets for Theorem A. -/
theorem isOmContinuable_sum_geomSeries {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) :
    IsOmContinuable {α₁, α₂} (PowerSeries.mk fun n : ℕ ↦ α₁⁻¹ ^ n + α₂⁻¹ ^ n) := by
  let f : PowerSeries ℂ := PowerSeries.mk fun n : ℕ ↦ α₁⁻¹ ^ n + α₂⁻¹ ^ n
  have hsum_eq : f = (PowerSeries.mk fun n : ℕ ↦ α₁⁻¹ ^ n) +
      (PowerSeries.mk fun n : ℕ ↦ α₂⁻¹ ^ n) := by ext n; simp [f]
  have hmin_le : min (‖α₁‖₊ : ℝ≥0∞) (‖α₂‖₊ : ℝ≥0∞) ≤ f.radius := by
    rw [hsum_eq]
    have h1 : (PowerSeries.mk fun n : ℕ ↦ α₁⁻¹ ^ n).radius = (‖α₁‖₊ : ℝ≥0∞) := by
      rw [radius_mk_pow, nnNorm_inv, ENNReal.coe_inv (nnNorm_ne_zero_iff.mpr hα₁), inv_inv]
    have h2 : (PowerSeries.mk fun n : ℕ ↦ α₂⁻¹ ^ n).radius = (‖α₂‖₊ : ℝ≥0∞) := by
      rw [radius_mk_pow, nnNorm_inv, ENNReal.coe_inv (nnNorm_ne_zero_iff.mpr hα₂), inv_inv]
    rw [← h1, ← h2]; exact min_radius_le_radius_add _ _
  have hle_norm : ∀ β₁ β₂ : ℂ, β₁ ≠ 0 → β₂ ≠ 0 →
      (PowerSeries.mk fun n : ℕ ↦ β₁⁻¹ ^ n + β₂⁻¹ ^ n).radius ≤ (‖β₁‖₊ : ℝ≥0∞) := by
    intro β₁ β₂ hβ₁ hβ₂
    refine le_of_not_gt fun hlt ↦ ?_
    have hres := (isRestricted_iff' _ _).mp (isRestricted_of_lt_radius (r := ‖β₁‖)
      (by simpa [eNorm_eq_nnNorm] using hlt))
    have hres' : Tendsto (fun n : ℕ ↦ ‖1 + (β₁ / β₂) ^ n‖) atTop (𝓝 0) :=
      hres.congr fun n ↦ by
        rw [coeff_mk, ← norm_pow β₁ n, ← norm_mul, add_mul, inv_mul_cancel₀ (pow_ne_zero n hβ₁),
          inv_mul_eq_div, div_pow]
    have hlim : Tendsto (fun n : ℕ ↦ (β₁ / β₂) ^ n) atTop (𝓝 (-1 : ℂ)) := by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr hres').const_sub (1 : ℂ) |>.neg
    have hlim1 : Tendsto (fun n : ℕ ↦ (β₁ / β₂) ^ (n + 1)) atTop (𝓝 (-1 : ℂ)) :=
      (tendsto_add_atTop_iff_nat 1).mpr hlim
    have hlim2 : Tendsto (fun n : ℕ ↦ (β₁ / β₂) ^ (n + 1)) atTop (𝓝 ((β₁ / β₂) * (-1 : ℂ))) := by
      simpa [pow_succ'] using hlim.const_mul (β₁ / β₂)
    have hrat : β₁ / β₂ = 1 := by
      have heq := tendsto_nhds_unique hlim1 hlim2
      linear_combination heq
    have hcontra : (1 : ℂ) = -1 := by simpa [hrat] using hlim
    norm_num at hcontra
  have hrad_le₁ : f.radius ≤ (‖α₁‖₊ : ℝ≥0∞) := hle_norm α₁ α₂ hα₁ hα₂
  have hrad_le₂ : f.radius ≤ (‖α₂‖₊ : ℝ≥0∞) := by
    have hswap : f = PowerSeries.mk fun n : ℕ ↦ α₂⁻¹ ^ n + α₁⁻¹ ^ n := by
      ext n; simp [f, add_comm]
    rw [hswap]; exact hle_norm α₂ α₁ hα₂ hα₁
  have hpos : 0 < f.radius := (lt_min (ENNReal.coe_pos.mpr (nnNorm_pos.mpr hα₁))
    (ENNReal.coe_pos.mpr (nnNorm_pos.mpr hα₂))).trans_le hmin_le
  refine ⟨hpos, fun γ hγc hγ_avoid hγ0 ↦ ?_⟩
  let g : ℂ → ℂ := fun ξ ↦ (1 - ξ / α₁)⁻¹ + (1 - ξ / α₂)⁻¹
  have hdiff : DifferentiableOn ℂ g ({α₁, α₂}ᶜ) := fun ξ hξ ↦ by
    have hne₁ : 1 - ξ / α₁ ≠ 0 := fun h ↦ hξ (Or.inl ((div_eq_one_iff_eq hα₁).mp
      (sub_eq_zero.mp h).symm))
    have hne₂ : 1 - ξ / α₂ ≠ 0 := fun h ↦ hξ (Or.inr ((div_eq_one_iff_eq hα₂).mp
      (sub_eq_zero.mp h).symm))
    exact (by dsimp [g]; fun_prop (disch := first | exact hne₁ | exact hne₂) :
      DifferentiableAt ℂ g ξ).differentiableWithinAt
  have hcont_g : TauCeti.ContinuesAlong g γ :=
    TauCeti.ContinuesAlong.of_differentiableOn
      (Set.toFinite ({α₁, α₂} : Set ℂ)).isClosed.isOpen_compl hdiff hγc hγ_avoid
  refine hcont_g.congr (eventuallyEq_of_mem ((isOpen_openDiscOfConvergence f).mem_nhds hγ0)
    fun ξ hξ ↦ ?_)
  have hξ_lt : (‖ξ‖₊ : ℝ≥0∞) < min (‖α₁‖₊ : ℝ≥0∞) (‖α₂‖₊ : ℝ≥0∞) :=
    (mem_openDiscOfConvergence.mp hξ).trans_le (le_min hrad_le₁ hrad_le₂)
  have hnorm₁ : ‖ξ / α₁‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hα₁)]
    exact_mod_cast (ENNReal.coe_lt_coe.mp (lt_of_lt_of_le hξ_lt (min_le_left _ _)))
  have hnorm₂ : ‖ξ / α₂‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hα₂)]
    exact_mod_cast (ENNReal.coe_lt_coe.mp (lt_of_lt_of_le hξ_lt (min_le_right _ _)))
  have hsf : HasSum (fun n : ℕ ↦ (ξ / α₁) ^ n + (ξ / α₂) ^ n) (f.evalAt ξ) := by
    simpa [f, add_mul, div_eq_inv_mul, mul_pow] using hasSum_evalAt_of_mem_openDisc hξ
  exact ((hasSum_geometric_of_norm_lt_one hnorm₁).add
    (hasSum_geometric_of_norm_lt_one hnorm₂)).unique hsf

/-- Positive multi-point non-vacuity witness for Theorem A (`isOmContinuable_hadamardMul`) on the
non-singleton closed discrete sets `A = {1, 2}` and `B = {1, 3}`. -/
theorem nonvacuity_multipoint_hadamard :
    ({(0 : ℂ)} ∪ ({(1 : ℂ), 2} : Set ℂ) * {(1 : ℂ), 3}).Nonempty ∧
      IsClosed ({(0 : ℂ)} ∪ ({(1 : ℂ), 2} : Set ℂ) * {(1 : ℂ), 3}) ∧
      DiscreteTopology ↥({(0 : ℂ)} ∪ ({(1 : ℂ), 2} : Set ℂ) * {(1 : ℂ), 3}) ∧
      IsOmContinuable ({(0 : ℂ)} ∪ ({(1 : ℂ), 2} : Set ℂ) * {(1 : ℂ), 3})
        (hadamardMul
          (PowerSeries.mk fun n : ℕ ↦ (1 : ℂ)⁻¹ ^ n + (2 : ℂ)⁻¹ ^ n)
          (PowerSeries.mk fun n : ℕ ↦ (1 : ℂ)⁻¹ ^ n + (3 : ℂ)⁻¹ ^ n)) := by
  exact isOmContinuable_hadamardMul
    (Set.toFinite ({(1 : ℂ), 2} : Set ℂ)).isClosed inferInstance
    (Set.toFinite ({(1 : ℂ), 3} : Set ℂ)).isClosed inferInstance
    (isOmContinuable_sum_geomSeries one_ne_zero two_ne_zero)
    (isOmContinuable_sum_geomSeries one_ne_zero (by norm_num))

end MultiPointNonVacuity

end Papers.arxiv_2012_14175
