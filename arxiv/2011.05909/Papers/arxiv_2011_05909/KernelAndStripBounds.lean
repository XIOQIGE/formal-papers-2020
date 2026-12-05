module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhangchi Chen, "Directed harmonic currents
   near non-hyperbolic linearized singularities", arXiv:2011.05909v1,
   https://arxiv.org/abs/2011.05909, DOI: https://doi.org/10.1017/etds.2022.46. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Poisson–Exponential Kernel Estimates, Real-Line Partitions, and Strip Integral Bounds

This module proves the real-analytic kernel estimates, real-line partition bounds, and negative-λ
strip integral evaluations and monotonicity estimates under standard Lean axioms, supporting the
Lelong-number analysis of directed harmonic currents near non-hyperbolic linearized
singularities.

## Main declarations

* `Papers.arxiv_2011_05909.poissonExpKernel`,
  `Papers.arxiv_2011_05909.poissonExpIntegrand`,
  `Papers.arxiv_2011_05909.poissonExpKernel_ratio_mem_Ioo`,
  `Papers.arxiv_2011_05909.integral_Ioi_poissonExpIntegrand_bounds`: derivative-to-integrand
  ratio bounds in `(1/2, 2)` and tail integral comparisons for Poisson–exponential kernels.
* `Papers.arxiv_2011_05909.poissonPartitionInterval`,
  `Papers.arxiv_2011_05909.pairwise_disjoint_poissonPartitionInterval`,
  `Papers.arxiv_2011_05909.iUnion_poissonPartitionInterval`,
  `Papers.arxiv_2011_05909.unrepaired_lemma55_false`,
  `Papers.arxiv_2011_05909.repaired_poissonPartition_lower_bound`,
  `Papers.arxiv_2011_05909.summable_repaired_poissonPartition_weight`: real-line partition `I_N`,
  counterexample to the unrepaired `(N + 1)²` lower bound at `N = -1`, sharp repaired
  `(|N| + 1)²` lower bound, and summability over `ℤ`.
* `Papers.arxiv_2011_05909.negStripIntegralA`,
  `Papers.arxiv_2011_05909.negStripIntegralB`,
  `Papers.arxiv_2011_05909.negStripIntegralA_closedForm`,
  `Papers.arxiv_2011_05909.negStripIntegralB_closedForm`,
  `Papers.arxiv_2011_05909.negStripIntegralA_pos_and_lt_one_of_Ico`,
  `Papers.arxiv_2011_05909.unrepaired_lemma62_false`,
  `Papers.arxiv_2011_05909.negStripIntegralA_pos_and_le_exp_mul_one`,
  `Papers.arxiv_2011_05909.negStripIntegralB_pos_and_lt_and_le_exp_mul_one`: exact closed-form
  evaluations and uniform small-radius upper bounds for the strip integrals `I_a(r)` and `I_b(r)`.

## Source correspondence

* `lelong.tex`, Section 5.2 (`Lemma 5.3
  \label{approx-poission-lambda>0}`, lines 788–809; `I_N` and `Lemma 5.5`, lines 875–917):
  `poissonExpKernel_ratio_mem_Ioo`, `integral_Ioi_poissonExpIntegrand_bounds`,
  `poissonPartitionInterval`, `repaired_poissonPartition_lower_bound`.
* `lelong.tex`, Section 6 (`I_a(r)`, `I_b(r)`, `Lemma 6.2`, and
  `Lemma 6.3`, lines 987–1097): `negStripIntegralA_closedForm`, `negStripIntegralB_closedForm`,
  `negStripIntegralA_pos_and_lt_one_of_Ico`, `negStripIntegralA_pos_and_le_exp_mul_one`,
  `negStripIntegralB_pos_and_lt_and_le_exp_mul_one`.

## Formalization notes

* In Section 5.2 (`Lemma 5.5`, line 889 of `arXiv:2011.05909v1`), the denominator `1 + (N + 1)²`
  collapses to `1` at `N = -1`, making the stated inequality strictly false for every `k ≥ 2`,
  `u ∈ (0, 2π)`, and `y ∈ I_{-1}` (`unrepaired_lemma55_false`). Replacing `(N + 1)²` by
  `(|N| + 1)²` restores the estimate for all `N ∈ ℤ` (`repaired_poissonPartition_lower_bound`) and
  preserves summability over `ℤ` (`summable_repaired_poissonPartition_weight`).
* In Section 6 (`Lemma 6.2`, lines 1028–1060 of `arXiv:2011.05909v1`), under the paper's standing
  assumption `0 < |λ| ≤ 1` (`lelong.tex:231`, explicitly cited at `lelong.tex:1060` as
  `λ ∈ [-1, 0)`), the monotonic bound `0 < I_a(r) < I_a(1)` holds verbatim
  (`negStripIntegralA_pos_and_lt_one_of_Ico`). To drop `|λ| ≤ 1` and treat all `λ < 0` uniformly,
  we also record sharpness of `λ ∈ [-1, 0)` via a counterexample at `λ = -4`
  (`unrepaired_lemma62_false`) and prove the generalized small-radius bound
  `0 < I_a(r) ≤ exp(λ² / (1 - λ)) I_a(1)` valid for all `λ < 0` on
  `r ∈ (0, exp(-λ² / (2(1 - λ))))` (`negStripIntegralA_pos_and_le_exp_mul_one`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology Interval

namespace Papers.arxiv_2011_05909

/-! ### Poisson–exponential kernel estimates (`λ > 0`) -/

/-- The antiderivative kernel `-(1 / (2 γ)) * (v / (v² + (u - y)²)) * exp (-2 γ v)` appearing in
the vertical integration-by-parts estimate for `λ > 0`. -/
def poissonExpKernel (gam u y v : ℝ) : ℝ :=
  -(1 / (2 * gam)) * (v / (v ^ 2 + (u - y) ^ 2)) * Real.exp (-2 * gam * v)

/-- Unfolding identity for `poissonExpKernel`. -/
theorem poissonExpKernel_def (gam u y v : ℝ) :
    poissonExpKernel gam u y v =
      -(1 / (2 * gam)) * (v / (v ^ 2 + (u - y) ^ 2)) * Real.exp (-2 * gam * v) := by
  rfl

/-- Evaluation formula for `poissonExpKernel`. -/
@[simp, grind =]
theorem poissonExpKernel_apply (gam u y v : ℝ) :
    poissonExpKernel gam u y v =
      -(1 / (2 * gam)) * (v / (v ^ 2 + (u - y) ^ 2)) * Real.exp (-2 * gam * v) := by
  rfl

/-- The Poisson–exponential tail integrand `(v / (v² + (u - y)²)) * exp (-2 γ v)` on `(v₀, ∞)`. -/
def poissonExpIntegrand (gam u y v : ℝ) : ℝ :=
  (v / (v ^ 2 + (u - y) ^ 2)) * Real.exp (-2 * gam * v)

/-- Unfolding identity for `poissonExpIntegrand`. -/
theorem poissonExpIntegrand_def (gam u y v : ℝ) :
    poissonExpIntegrand gam u y v =
      (v / (v ^ 2 + (u - y) ^ 2)) * Real.exp (-2 * gam * v) := by
  rfl

/-- Evaluation formula for `poissonExpIntegrand`. -/
@[simp, grind =]
theorem poissonExpIntegrand_apply (gam u y v : ℝ) :
    poissonExpIntegrand gam u y v =
      (v / (v ^ 2 + (u - y) ^ 2)) * Real.exp (-2 * gam * v) := by
  rfl

private theorem hasDerivAt_poissonExpKernel {gam : ℝ} (hgam : 0 < gam) (u y : ℝ)
    {v : ℝ} (hv : 0 < v) :
    HasDerivAt (poissonExpKernel gam u y)
      ((1 - 1 / (2 * gam * v) + v / (gam * (v ^ 2 + (u - y) ^ 2))) *
        poissonExpIntegrand gam u y v) v := by
  have hden : v ^ 2 + (u - y) ^ 2 ≠ 0 := by positivity
  have hd_q : HasDerivAt (fun x : ℝ ↦ x / (x ^ 2 + (u - y) ^ 2))
      ((v ^ 2 + (u - y) ^ 2 - v * (2 * v)) / (v ^ 2 + (u - y) ^ 2) ^ 2) v := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + (u - y) ^ 2) (2 * v) v := by
      simpa using (hasDerivAt_pow 2 v).add_const ((u - y) ^ 2)
    refine ((hasDerivAt_id v).div h1 hden).congr_deriv ?_
    simp only [id_eq]; ring
  have hd_e : HasDerivAt (fun x : ℝ ↦ Real.exp (-2 * gam * x))
      (-2 * gam * Real.exp (-2 * gam * v)) v := by
    simpa [mul_comm] using ((hasDerivAt_id v).const_mul (-2 * gam)).exp
  have hd_prod : HasDerivAt (poissonExpKernel gam u y)
      (-(1 / (2 * gam)) * ((v ^ 2 + (u - y) ^ 2 - v * (2 * v)) / (v ^ 2 + (u - y) ^ 2) ^ 2) *
          Real.exp (-2 * gam * v) +
        -(1 / (2 * gam)) * (v / (v ^ 2 + (u - y) ^ 2)) *
          (-2 * gam * Real.exp (-2 * gam * v))) v := by
    change HasDerivAt (fun x : ℝ ↦ (-(1 / (2 * gam)) * (x / (x ^ 2 + (u - y) ^ 2))) *
      Real.exp (-2 * gam * x)) _ v
    exact (hd_q.const_mul (-(1 / (2 * gam)))).mul hd_e
  refine hd_prod.congr_deriv ?_
  rw [poissonExpIntegrand]
  field_simp [hgam.ne', hv.ne', hden]
  ring

/-- Exact derivative-to-integrand ratio bound on the half-line `1 ≤ γ v` (`γ > 0`, `v > 0`):
both the `γ = 1` (`v > 1`) and `γ = λ` (`v ≥ 1 / λ > 1`) cases satisfy
`deriv (poissonExpKernel γ u y) v / poissonExpIntegrand γ u y v ∈ (1 / 2, 2)` for all
`u, y ∈ ℝ`. -/
theorem poissonExpKernel_ratio_mem_Ioo {gam : ℝ} (hgam : 0 < gam) (u y : ℝ)
    {v : ℝ} (hv_gam : 1 ≤ gam * v) :
    deriv (poissonExpKernel gam u y) v / poissonExpIntegrand gam u y v ∈ Ioo (1 / 2 : ℝ) 2 := by
  have hv : 0 < v := pos_of_mul_pos_right (zero_lt_one.trans_le hv_gam) hgam.le
  have hden : 0 < v ^ 2 + (u - y) ^ 2 := by positivity
  have hI_pos : 0 < poissonExpIntegrand gam u y v := by
    rw [poissonExpIntegrand]; positivity
  rw [(hasDerivAt_poissonExpKernel hgam u y hv).deriv,
    mul_div_cancel_right₀ _ hI_pos.ne']
  refine ⟨?_, ?_⟩
  · have h1 : 1 / (2 * gam * v) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
    have h2 : 0 < v / (gam * (v ^ 2 + (u - y) ^ 2)) := by positivity
    linarith
  · have hle : v / (gam * (v ^ 2 + (u - y) ^ 2)) ≤ 1 / (gam * v) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (u - y), hgam]
    have hdiff : 1 / (gam * v) - 1 / (2 * gam * v) = 1 / (2 * gam * v) := by
      field_simp [hgam.ne', hv.ne']; ring
    have hhalf : 1 / (2 * gam * v) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
    linarith

/-- Two-sided tail integral comparison on `(v₀, ∞)` (`1 ≤ γ v₀`, `γ > 0`):
integrating `poissonExpIntegrand γ u y` over `(v₀, ∞)` lies between `(1 / 2)` and `2` times the
boundary evaluation `-poissonExpKernel γ u y v₀`. -/
theorem integral_Ioi_poissonExpIntegrand_bounds {gam : ℝ} (hgam : 0 < gam) (u y : ℝ)
    {v₀ : ℝ} (hv₀ : 1 ≤ gam * v₀) :
    IntegrableOn (poissonExpIntegrand gam u y) (Ioi v₀) volume ∧
      (1 / 2 : ℝ) * (-poissonExpKernel gam u y v₀) ≤
        ∫ v in Ioi v₀, poissonExpIntegrand gam u y v ∧
      ∫ v in Ioi v₀, poissonExpIntegrand gam u y v ≤
        2 * (-poissonExpKernel gam u y v₀) := by
  have hv₀_pos : 0 < v₀ := pos_of_mul_pos_right (zero_lt_one.trans_le hv₀) hgam.le
  have hint_exp : IntegrableOn (fun v : ℝ ↦ Real.exp (-2 * gam * v)) (Ioi v₀) volume := by
    simpa [mul_assoc] using integrableOn_exp_mul_Ioi (by linarith : -2 * gam < 0) v₀
  have hcont_I : ContinuousOn (poissonExpIntegrand gam u y) (Ioi v₀) := by
    intro v (hv : v₀ < v)
    have hv_pos : 0 < v := hv₀_pos.trans hv
    have hden : v ^ 2 + (u - y) ^ 2 ≠ 0 := by positivity
    change ContinuousWithinAt
      (fun x : ℝ ↦ (x / (x ^ 2 + (u - y) ^ 2)) * Real.exp (-2 * gam * x)) (Ioi v₀) v
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
  have hint_I : IntegrableOn (poissonExpIntegrand gam u y) (Ioi v₀) volume := by
    refine (hint_exp.const_mul (1 / v₀)).mono'
      (hcont_I.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : v₀ < v)
    have hv_pos : 0 < v := hv₀_pos.trans hv
    rw [poissonExpIntegrand, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h1 : v / (v ^ 2 + (u - y) ^ 2) ≤ 1 / v₀ := by
      rw [div_le_div_iff₀ (by positivity) hv₀_pos]
      nlinarith [sq_nonneg (u - y), sq_nonneg (v - v₀)]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  let f' : ℝ → ℝ := fun v ↦
    (1 - 1 / (2 * gam * v) + v / (gam * (v ^ 2 + (u - y) ^ 2))) *
      poissonExpIntegrand gam u y v
  have hd_at : ∀ v ∈ Ici v₀, HasDerivAt (poissonExpKernel gam u y) (f' v) v :=
    fun v (hv : v₀ ≤ v) ↦ hasDerivAt_poissonExpKernel hgam u y (hv₀_pos.trans_le hv)
  have h_ratio : ∀ v : ℝ, v₀ < v →
      (1 / 2 : ℝ) * poissonExpIntegrand gam u y v ≤ f' v ∧
        f' v ≤ 2 * poissonExpIntegrand gam u y v := by
    intro v hv
    have hv_pos : 0 < v := hv₀_pos.trans hv
    have hv_gam : 1 ≤ gam * v := hv₀.trans (mul_le_mul_of_nonneg_left hv.le hgam.le)
    have hr := poissonExpKernel_ratio_mem_Ioo hgam u y hv_gam
    rw [(hasDerivAt_poissonExpKernel hgam u y hv_pos).deriv] at hr
    have hI_pos : 0 < poissonExpIntegrand gam u y v := by
      rw [poissonExpIntegrand]; positivity
    exact ⟨(lt_div_iff₀ hI_pos).mp hr.1 |>.le, (div_lt_iff₀ hI_pos).mp hr.2 |>.le⟩
  have hf'_int : IntegrableOn f' (Ioi v₀) volume := by
    refine (hint_I.const_mul 2).mono' ?_ ?_
    · have hcont_fac : ContinuousOn
          (fun v : ℝ ↦ 1 - 1 / (2 * gam * v) + v / (gam * (v ^ 2 + (u - y) ^ 2))) (Ioi v₀) := by
        intro v (hv : v₀ < v)
        have hv_pos : 0 < v := hv₀_pos.trans hv
        exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
      exact (hcont_fac.mul hcont_I).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : v₀ < v)
      have hv_pos : 0 < v := hv₀_pos.trans hv
      have hI_nn : 0 ≤ poissonExpIntegrand gam u y v := by
        rw [poissonExpIntegrand]; positivity
      have hb := h_ratio v hv
      rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (by positivity) hb.1)]
      exact hb.2
  have hlim_zero : Tendsto (poissonExpKernel gam u y) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hexp0 : Tendsto (fun v : ℝ ↦ Real.exp (-2 * gam * v)) atTop (𝓝 0) := by
      have hbot : Tendsto (fun v : ℝ ↦ (-2 * gam) * v) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      exact Real.tendsto_exp_atBot.comp hbot
    have hbd : Tendsto (fun v : ℝ ↦ (1 / (2 * gam * v₀)) * Real.exp (-2 * gam * v))
        atTop (𝓝 0) := by
      simpa using hexp0.const_mul (1 / (2 * gam * v₀))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop v₀).mono fun v hv ↦ ?_) hbd
    have hv_pos : 0 < v := hv₀_pos.trans_le hv
    rw [poissonExpKernel, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_neg, abs_of_pos (by positivity : 0 < 1 / (2 * gam)),
      abs_of_pos (by positivity : 0 < v / (v ^ 2 + (u - y) ^ 2)),
      abs_of_pos (Real.exp_pos _)]
    have h1 : (1 / (2 * gam)) * (v / (v ^ 2 + (u - y) ^ 2)) ≤ 1 / (2 * gam * v₀) := by
      rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (u - y), sq_nonneg (v - v₀), hgam]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hftc : ∫ v in Ioi v₀, f' v = -poissonExpKernel gam u y v₀ := by
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hd_at hf'_int hlim_zero
  refine ⟨hint_I, ?_, ?_⟩
  · have hle : ∫ v in Ioi v₀, f' v ≤ ∫ v in Ioi v₀, 2 * poissonExpIntegrand gam u y v :=
      setIntegral_mono_on hf'_int (hint_I.const_mul 2) measurableSet_Ioi fun v hv ↦
        (h_ratio v hv).2
    rw [hftc, integral_const_mul] at hle
    linarith
  · have hge : ∫ v in Ioi v₀, (1 / 2 : ℝ) * poissonExpIntegrand gam u y v ≤
        ∫ v in Ioi v₀, f' v :=
      setIntegral_mono_on (hint_I.const_mul (1 / 2 : ℝ)) hf'_int measurableSet_Ioi fun v hv ↦
        (h_ratio v hv).1
    rw [hftc, integral_const_mul] at hge
    linarith

/-! ### Partition of `ℝ` and repaired Poisson lower bound (`I_N`) -/

/-- The half-open interval partition `I_N` (`N : ℤ`, `k ≥ 2`):
`I_0 = [-2kπ + 2π, 2kπ)`, `I_N = [2kπ N, 2kπ (N + 1))` for `N > 0`, and
`I_N = [2kπ (N - 1) + 2π, 2kπ N + 2π)` for `N < 0`. -/
def poissonPartitionInterval (k : ℕ) (N : ℤ) : Set ℝ :=
  if N = 0 then
    Ico (-2 * (k : ℝ) * Real.pi + 2 * Real.pi) (2 * (k : ℝ) * Real.pi)
  else if 0 < N then
    Ico (2 * (k : ℝ) * Real.pi * (N : ℝ)) (2 * (k : ℝ) * Real.pi * ((N : ℝ) + 1))
  else
    Ico (2 * (k : ℝ) * Real.pi * ((N : ℝ) - 1) + 2 * Real.pi)
      (2 * (k : ℝ) * Real.pi * (N : ℝ) + 2 * Real.pi)

/-- Unfolding identity for `poissonPartitionInterval`. -/
theorem poissonPartitionInterval_def (k : ℕ) (N : ℤ) :
    poissonPartitionInterval k N =
      if N = 0 then
        Ico (-2 * (k : ℝ) * Real.pi + 2 * Real.pi) (2 * (k : ℝ) * Real.pi)
      else if 0 < N then
        Ico (2 * (k : ℝ) * Real.pi * (N : ℝ)) (2 * (k : ℝ) * Real.pi * ((N : ℝ) + 1))
      else
        Ico (2 * (k : ℝ) * Real.pi * ((N : ℝ) - 1) + 2 * Real.pi)
          (2 * (k : ℝ) * Real.pi * (N : ℝ) + 2 * Real.pi) := by
  rfl

private def partitionLeftEndpoint (k : ℕ) (N : ℤ) : ℝ :=
  if N = 0 then -2 * (k : ℝ) * Real.pi + 2 * Real.pi
  else if 0 < N then 2 * (k : ℝ) * Real.pi * (N : ℝ)
  else 2 * (k : ℝ) * Real.pi * ((N : ℝ) - 1) + 2 * Real.pi

private def partitionRightEndpoint (k : ℕ) (N : ℤ) : ℝ :=
  if N = 0 then 2 * (k : ℝ) * Real.pi
  else if 0 < N then 2 * (k : ℝ) * Real.pi * ((N : ℝ) + 1)
  else 2 * (k : ℝ) * Real.pi * (N : ℝ) + 2 * Real.pi

private theorem poissonPartitionInterval_eq_Ico (k : ℕ) (N : ℤ) :
    poissonPartitionInterval k N =
      Ico (partitionLeftEndpoint k N) (partitionRightEndpoint k N) := by
  dsimp only [poissonPartitionInterval, partitionLeftEndpoint, partitionRightEndpoint]
  split_ifs <;> rfl

private theorem partitionRightEndpoint_eq_succ_left (k : ℕ) (N : ℤ) :
    partitionRightEndpoint k N = partitionLeftEndpoint k (N + 1) := by
  dsimp only [partitionRightEndpoint, partitionLeftEndpoint]
  rcases lt_trichotomy N (-1) with hlt | rfl | hgt
  · have hN0 : N ≠ 0 := by omega
    have hNpos : ¬ 0 < N := by omega
    have hN1_0 : N + 1 ≠ 0 := by omega
    have hN1_pos : ¬ 0 < N + 1 := by omega
    simp [hN0, hNpos, hN1_0, hN1_pos]
  · simp
  · rcases eq_or_lt_of_le (show (0 : ℤ) ≤ N by omega) with rfl | hpos
    · simp
    · have hN0 : N ≠ 0 := by omega
      have hN1_0 : N + 1 ≠ 0 := by omega
      have hN1_pos : 0 < N + 1 := by omega
      simp [hN0, hpos, hN1_0, hN1_pos]

private theorem partitionEndpoint_strict_step {k : ℕ} (hk : 2 ≤ k) (N : ℤ) :
    partitionLeftEndpoint k N + 2 * Real.pi ≤ partitionRightEndpoint k N := by
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hpi : 0 < Real.pi := Real.pi_pos
  dsimp only [partitionLeftEndpoint, partitionRightEndpoint]
  split_ifs with h0 hpos
  · nlinarith
  · nlinarith
  · nlinarith

private theorem partitionLeftEndpoint_mono {k : ℕ} (hk : 2 ≤ k) :
    Monotone (partitionLeftEndpoint k) := by
  refine monotone_int_of_le_succ fun N ↦ ?_
  rw [← partitionRightEndpoint_eq_succ_left]
  linarith [partitionEndpoint_strict_step hk N, Real.pi_pos]

/-- Measurability of each partition interval `poissonPartitionInterval k N`. -/
theorem measurableSet_poissonPartitionInterval (k : ℕ) (N : ℤ) :
    MeasurableSet (poissonPartitionInterval k N) := by
  rw [poissonPartitionInterval_eq_Ico]
  exact measurableSet_Ico

/-- Pairwise disjointness of `{poissonPartitionInterval k N}_{N : ℤ}` for `k ≥ 2`. -/
theorem pairwise_disjoint_poissonPartitionInterval {k : ℕ} (hk : 2 ≤ k) :
    Pairwise (Function.onFun Disjoint (poissonPartitionInterval k)) := by
  intro m n hmn
  wlog hlt : m < n generalizing m n
  · exact (this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
  change Disjoint (poissonPartitionInterval k m) (poissonPartitionInterval k n)
  rw [poissonPartitionInterval_eq_Ico, poissonPartitionInterval_eq_Ico, Set.disjoint_iff]
  rintro x ⟨hxm, hxn⟩
  have hm1 : m + 1 ≤ n := hlt
  have hle : partitionRightEndpoint k m ≤ partitionLeftEndpoint k n := by
    rw [partitionRightEndpoint_eq_succ_left]
    exact partitionLeftEndpoint_mono hk hm1
  linarith [hxm.2, hxn.1]

/-- The intervals `poissonPartitionInterval k N` (`N : ℤ`) cover the entire real line
for `k ≥ 2`. -/
theorem iUnion_poissonPartitionInterval {k : ℕ} (hk : 2 ≤ k) :
    (⋃ N : ℤ, poissonPartitionInterval k N) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  have hk_pos : (0 : ℝ) < k := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hstep : 0 < 2 * (k : ℝ) * Real.pi := by positivity
  rcases le_or_gt (2 * (k : ℝ) * Real.pi) x with hx_hi | hx_lo
  · let N : ℤ := ⌊x / (2 * (k : ℝ) * Real.pi)⌋
    have hN_ge1 : 1 ≤ N := Int.le_floor.mpr (by simpa using (one_le_div hstep).mpr hx_hi)
    have hN_pos : 0 < N := by omega
    have hN_ne0 : N ≠ 0 := by omega
    refine ⟨N, ?_⟩
    simp only [poissonPartitionInterval, hN_ne0, hN_pos, ↓reduceIte, mem_Ico]
    refine ⟨?_, ?_⟩
    · have h1 := (le_div_iff₀ hstep).mp (Int.floor_le (x / (2 * (k : ℝ) * Real.pi)))
      dsimp [N]; linarith
    · have h2 := (div_lt_iff₀ hstep).mp (Int.lt_floor_add_one (x / (2 * (k : ℝ) * Real.pi)))
      dsimp [N]; linarith
  · rcases le_or_gt (-2 * (k : ℝ) * Real.pi + 2 * Real.pi) x with hx_mid | hx_neg
    · refine ⟨0, ?_⟩
      simp only [poissonPartitionInterval, ↓reduceIte, mem_Ico]
      exact ⟨hx_mid, hx_lo⟩
    · let M : ℤ := ⌊(x - 2 * Real.pi) / (2 * (k : ℝ) * Real.pi)⌋
      have hM_lt_neg1 : M < -1 := by
        have hlt : (x - 2 * Real.pi) / (2 * (k : ℝ) * Real.pi) < ((-1 : ℤ) : ℝ) := by
          rw [Int.cast_neg, Int.cast_one, div_lt_iff₀ hstep]; linarith
        have hle : (M : ℝ) ≤ (x - 2 * Real.pi) / (2 * (k : ℝ) * Real.pi) :=
          Int.floor_le ((x - 2 * Real.pi) / (2 * (k : ℝ) * Real.pi))
        exact Int.cast_lt.mp (lt_of_le_of_lt hle hlt)
      let N : ℤ := M + 1
      have hN_neg : N < 0 := by omega
      have hN_ne0 : N ≠ 0 := by omega
      have hN_not_pos : ¬ 0 < N := by omega
      refine ⟨N, ?_⟩
      simp only [poissonPartitionInterval, hN_ne0, hN_not_pos, ↓reduceIte, mem_Ico]
      have hNM : (N : ℝ) - 1 = (M : ℝ) := by push_cast [N]; ring
      have hNM' : (N : ℝ) = (M : ℝ) + 1 := by push_cast [N]; ring
      rw [hNM, hNM']
      refine ⟨?_, ?_⟩
      · have := (le_div_iff₀ hstep).mp
          (Int.floor_le ((x - 2 * Real.pi) / (2 * (k : ℝ) * Real.pi)))
        linarith
      · have := (div_lt_iff₀ hstep).mp
          (Int.lt_floor_add_one ((x - 2 * Real.pi) / (2 * (k : ℝ) * Real.pi)))
        linarith

/-- Counterexample to the unrepaired `N = -1` case of the partition lower bound:
for every integer `k ≥ 2`, every `u ∈ (0, 2π)`, and every `y ∈ poissonPartitionInterval k (-1)`,
`(2kπ) / ((2kπ)² + (u - y)²) < (1 / (1 + ((-1 : ℝ) + 1)²)) * (1 / (2kπ))`. -/
theorem unrepaired_lemma55_false {k : ℕ} (hk : 2 ≤ k) {u : ℝ} (hu : u ∈ Ioo 0 (2 * Real.pi))
    {y : ℝ} (hy : y ∈ poissonPartitionInterval k (-1)) :
    2 * (k : ℝ) * Real.pi / ((2 * (k : ℝ) * Real.pi) ^ 2 + (u - y) ^ 2) <
      1 / (1 + ((-1 : ℝ) + 1) ^ 2) * (1 / (2 * (k : ℝ) * Real.pi)) := by
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2kpi : 0 < 2 * (k : ℝ) * Real.pi := by positivity
  simp only [poissonPartitionInterval, show (-1 : ℤ) ≠ 0 by decide,
    show ¬ (0 : ℤ) < -1 by decide, ↓reduceIte, Int.cast_neg, Int.cast_one, mem_Ico] at hy
  have hy_lt : y < u := by nlinarith [hy.2, hu.1]
  have huy_pos : 0 < (u - y) ^ 2 := sq_pos_of_pos (sub_pos.mpr hy_lt)
  have hrhs : 1 / (1 + ((-1 : ℝ) + 1) ^ 2) * (1 / (2 * (k : ℝ) * Real.pi)) =
      1 / (2 * (k : ℝ) * Real.pi) := by ring
  rw [hrhs, div_lt_div_iff₀ (by positivity) h2kpi]
  nlinarith

/-- Sharp repaired Poisson kernel lower bound on every partition interval `I_N` (`N ∈ ℤ`, `k ≥ 2`):
replacing `(N + 1)²` by `(|N| + 1)²` makes the estimate valid for all `N ∈ ℤ`, `u ∈ (0, 2π)`, and
`y ∈ poissonPartitionInterval k N`. -/
theorem repaired_poissonPartition_lower_bound {k : ℕ} (hk : 2 ≤ k)
    {u : ℝ} (hu : u ∈ Ioo 0 (2 * Real.pi)) (N : ℤ)
    {y : ℝ} (hy : y ∈ poissonPartitionInterval k N) :
    1 / (1 + (|(N : ℝ)| + 1) ^ 2) * (1 / (2 * (k : ℝ) * Real.pi)) ≤
      2 * (k : ℝ) * Real.pi / ((2 * (k : ℝ) * Real.pi) ^ 2 + (u - y) ^ 2) := by
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hpi : 0 < Real.pi := Real.pi_pos
  set L : ℝ := 2 * (k : ℝ) * Real.pi
  have hL : 0 < L := by positivity
  have h2pi_le_L : 2 * Real.pi ≤ L := by dsimp [L]; nlinarith
  have huy_abs : |u - y| ≤ (|(N : ℝ)| + 1) * L := by
    rcases lt_trichotomy N 0 with hneg | rfl | hpos
    · have hN0 : N ≠ 0 := hneg.ne
      have hNpos : ¬ 0 < N := not_lt.mpr hneg.le
      simp only [poissonPartitionInterval, hN0, hNpos, ↓reduceIte, mem_Ico] at hy
      have hN_abs : |(N : ℝ)| = -(N : ℝ) := abs_of_neg (by exact_mod_cast hneg)
      have huy_lo : 0 ≤ u - y := by
        have hNL : (N : ℝ) * L ≤ -L := by
          have hN_le1 : (N : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
          nlinarith
        dsimp [L] at hNL ⊢; nlinarith [hy.2, hu.1]
      have huy_hi : u - y ≤ (-(N : ℝ) + 1) * L := by dsimp [L]; nlinarith [hy.1, hu.2]
      rw [hN_abs, abs_of_nonneg huy_lo]; exact huy_hi
    · simp only [poissonPartitionInterval, ↓reduceIte, mem_Ico] at hy
      rw [Int.cast_zero, abs_zero, zero_add, one_mul, abs_le]
      exact ⟨by dsimp [L]; linarith [hu.1, hy.2], by dsimp [L]; linarith [hu.2, hy.1]⟩
    · have hN0 : N ≠ 0 := hpos.ne'
      simp only [poissonPartitionInterval, hN0, hpos, ↓reduceIte, mem_Ico] at hy
      have hN_abs : |(N : ℝ)| = (N : ℝ) := abs_of_pos (by exact_mod_cast hpos)
      have hNL : L ≤ (N : ℝ) * L := by
        have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hpos
        nlinarith
      have hyu_lo : u - y ≤ 0 := by dsimp [L] at hNL ⊢; linarith [hy.1, hu.2]
      have hyu_hi : -(u - y) ≤ ((N : ℝ) + 1) * L := by dsimp [L]; linarith [hy.2, hu.1]
      rw [hN_abs, abs_of_nonpos hyu_lo]; exact hyu_hi
  have huy_sq : (u - y) ^ 2 ≤ (|(N : ℝ)| + 1) ^ 2 * L ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg (u - y)) huy_abs 2
    simpa [mul_pow, sq_abs] using this
  rw [one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg L]

/-- Summability over `N : ℤ` of the repaired Poisson partition weight `1 / (1 + (|N| + 1)²)`. -/
theorem summable_repaired_poissonPartition_weight :
    Summable (fun N : ℤ ↦ (1 : ℝ) / (1 + (|(N : ℝ)| + 1) ^ 2)) := by
  have h_nat : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have hs : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    exact ((summable_nat_add_iff 1).mpr hs).congr fun n ↦ by push_cast; rfl
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · refine h_nat.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · refine h_nat.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-! ### Strip integrals `I_a(r)` and `I_b(r)` for `λ < 0` -/

/-- The lower-boundary zero-mode strip integral `I_a(r)` over `[-log r, (log a - log r) / λ]`
for `λ < 0`, `a = |α| ∈ (0, 1)`, and `r > 0`. -/
def negStripIntegralA (lam a r : ℝ) : ℝ :=
  r⁻¹ ^ 2 * ∫ v in (-Real.log r)..((Real.log a - Real.log r) / lam),
    2 * (1 - lam / Real.log a * v) *
      (Real.exp (-2 * v) + lam ^ 2 * a ^ 2 * Real.exp (-2 * lam * v))

/-- Unfolding identity for `negStripIntegralA`. -/
theorem negStripIntegralA_def (lam a r : ℝ) :
    negStripIntegralA lam a r =
      r⁻¹ ^ 2 * ∫ v in (-Real.log r)..((Real.log a - Real.log r) / lam),
        2 * (1 - lam / Real.log a * v) *
          (Real.exp (-2 * v) + lam ^ 2 * a ^ 2 * Real.exp (-2 * lam * v)) := by
  rfl

/-- The upper-boundary zero-mode strip integral
`I_b(r) = r⁻² ∫_{-log r}^{(log a - log r) / λ} 2 v (exp(-2v) + λ² a² exp(-2λv)) dv`
for `λ < 0`, `a = |α| ∈ (0, 1)`, and `r > 0`. -/
def negStripIntegralB (lam a r : ℝ) : ℝ :=
  r⁻¹ ^ 2 * ∫ v in (-Real.log r)..((Real.log a - Real.log r) / lam),
    2 * v * (Real.exp (-2 * v) + lam ^ 2 * a ^ 2 * Real.exp (-2 * lam * v))

/-- Unfolding identity for `negStripIntegralB`. -/
theorem negStripIntegralB_def (lam a r : ℝ) :
    negStripIntegralB lam a r =
      r⁻¹ ^ 2 * ∫ v in (-Real.log r)..((Real.log a - Real.log r) / lam),
        2 * v * (Real.exp (-2 * v) + lam ^ 2 * a ^ 2 * Real.exp (-2 * lam * v)) := by
  rfl

private theorem intervalIntegral_exp_linear {c : ℝ} (hc : c ≠ 0) (A B : ℝ) :
    ∫ v in A..B, Real.exp (c * v) = (Real.exp (c * B) - Real.exp (c * A)) / c := by
  have hd : ∀ v ∈ [[A, B]],
      HasDerivAt (fun x : ℝ ↦ Real.exp (c * x) / c) (Real.exp (c * v)) v := by
    intro v _
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (c * x)) (c * Real.exp (c * v)) v := by
      simpa [mul_comm] using ((hasDerivAt_id v).const_mul c).exp
    exact (h1.div_const c).congr_deriv (by field_simp [hc])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable
    (by fun_prop) A B)]
  ring

private theorem intervalIntegral_mul_exp_linear {c : ℝ} (hc : c ≠ 0) (A B : ℝ) :
    ∫ v in A..B, v * Real.exp (c * v) =
      ((c * B - 1) * Real.exp (c * B) - (c * A - 1) * Real.exp (c * A)) / c ^ 2 := by
  have hd : ∀ v ∈ [[A, B]],
      HasDerivAt (fun x : ℝ ↦ (c * x - 1) * Real.exp (c * x) / c ^ 2)
        (v * Real.exp (c * v)) v := by
    intro v _
    have h1 : HasDerivAt (fun x : ℝ ↦ c * x - 1) c v := by
      simpa using ((hasDerivAt_id v).const_mul c).sub_const 1
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (c * x)) (c * Real.exp (c * v)) v := by
      simpa [mul_comm] using ((hasDerivAt_id v).const_mul c).exp
    exact ((h1.mul h2).div_const (c ^ 2)).congr_deriv (by field_simp [hc]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable
    (by fun_prop) A B)]
  ring

/-- Closed-form evaluation of `negStripIntegralB` (`I_b(r)`) for `λ < 0`, `a ∈ (0, 1)`,
and `r > 0`. -/
theorem negStripIntegralB_closedForm {lam a r : ℝ} (hlam : lam < 0)
    (ha : a ∈ Ioo 0 1) (hr : 0 < r) :
    negStripIntegralB lam a r =
      (1 / 2 : ℝ) * (-(a ^ (-2 / lam) * r ^ (2 / lam - 2) *
          (lam + 2 * Real.log a - 2 * Real.log r) / lam) +
        a ^ 2 * r ^ (2 * lam - 2) * (1 - 2 * lam * Real.log r) -
        2 * Real.log a) := by
  set A : ℝ := -Real.log r
  set B : ℝ := (Real.log a - Real.log r) / lam
  have hlam_ne : lam ≠ 0 := hlam.ne
  have hc1 : (-2 : ℝ) ≠ 0 := by norm_num
  have hc2 : -2 * lam ≠ 0 := mul_ne_zero hc1 hlam_ne
  have hexp_2A : Real.exp (-2 * A) = r ^ 2 := by
    dsimp [A]
    have hlin : -2 * (-Real.log r) = Real.log (r ^ 2) := by
      rw [Real.log_pow]; push_cast; ring
    rw [hlin, Real.exp_log (sq_pos_of_pos hr)]
  have hexp_2B : Real.exp (-2 * B) = a ^ (-2 / lam) * r ^ (2 / lam) := by
    dsimp [B]
    have hlin : -2 * ((Real.log a - Real.log r) / lam) =
        (-2 / lam) * Real.log a + (2 / lam) * Real.log r := by field_simp [hlam_ne]; ring
    rw [hlin, Real.exp_add, mul_comm (-2 / lam), ← Real.rpow_def_of_pos ha.1,
      mul_comm (2 / lam), ← Real.rpow_def_of_pos hr]
  have hexp_lamA : Real.exp (-2 * lam * A) = r ^ (2 * lam) := by
    dsimp [A]
    have hlin : -2 * lam * (-Real.log r) = Real.log r * (2 * lam) := by ring
    rw [hlin, ← Real.rpow_def_of_pos hr]
  have ha_pos : 0 < a := ha.1
  have hexp_lamB : Real.exp (-2 * lam * B) = a⁻¹ ^ 2 * r ^ 2 := by
    dsimp [B]
    have hlin : -2 * lam * ((Real.log a - Real.log r) / lam) =
        Real.log (a⁻¹ ^ 2) + Real.log (r ^ 2) := by
      rw [Real.log_pow, Real.log_inv, Real.log_pow]
      push_cast; field_simp [hlam_ne]; ring
    rw [hlin, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (sq_pos_of_pos hr)]
  have hr_2lam : r⁻¹ ^ 2 * r ^ (2 * lam) = r ^ (2 * lam - 2) := by
    rw [inv_pow, ← Real.rpow_natCast r 2, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
    congr 1; push_cast; ring
  have hr_2div : r⁻¹ ^ 2 * r ^ (2 / lam) = r ^ (2 / lam - 2) := by
    rw [inv_pow, ← Real.rpow_natCast r 2, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
    congr 1; push_cast; ring
  have hint_split : ∫ v in A..B,
      2 * v * (Real.exp (-2 * v) + lam ^ 2 * a ^ 2 * Real.exp (-2 * lam * v)) =
      2 * (∫ v in A..B, v * Real.exp (-2 * v)) +
        2 * lam ^ 2 * a ^ 2 * (∫ v in A..B, v * Real.exp (-2 * lam * v)) := by
    have hfn : (fun v : ℝ ↦
        2 * v * (Real.exp (-2 * v) + lam ^ 2 * a ^ 2 * Real.exp (-2 * lam * v))) =
        fun v : ℝ ↦ 2 * (v * Real.exp (-2 * v)) +
          (2 * lam ^ 2 * a ^ 2) * (v * Real.exp (-2 * lam * v)) := by ext v; ring
    rw [hfn, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) A B)
      (Continuous.intervalIntegrable (by fun_prop) A B),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [negStripIntegralB, hint_split, intervalIntegral_mul_exp_linear hc1 A B,
    intervalIntegral_mul_exp_linear hc2 A B, hexp_2A, hexp_2B, hexp_lamA, hexp_lamB]
  have hr_ne : r ≠ 0 := hr.ne'
  have ha_ne : a ≠ 0 := ha.1.ne'
  dsimp [A, B]
  have hr_split1 : r ^ (2 / lam) = r ^ 2 * r ^ (2 / lam - 2) := by
    rw [← hr_2div]; field_simp [hr_ne]
  have hr_split2 : r ^ (2 * lam) = r ^ 2 * r ^ (2 * lam - 2) := by
    rw [← hr_2lam]; field_simp [hr_ne]
  rw [hr_split1, hr_split2]
  field_simp [hlam_ne, hr_ne, ha_ne]
  ring

/-- Closed-form evaluation of `negStripIntegralA` (`I_a(r)`) for `λ < 0`, `a ∈ (0, 1)`,
and `r > 0`. -/
theorem negStripIntegralA_closedForm {lam a r : ℝ} (hlam : lam < 0)
    (ha : a ∈ Ioo 0 1) (hr : 0 < r) :
    negStripIntegralA lam a r =
      1 + lam * a ^ 2 * r ^ (2 * lam - 2) +
        (1 / (2 * Real.log a)) *
          (-2 * a ^ (-2 / lam) * r ^ (2 / lam - 2) * Real.log r +
            lam * a ^ (-2 / lam) * r ^ (2 / lam - 2) +
            2 * lam ^ 2 * a ^ 2 * r ^ (2 * lam - 2) * Real.log r -
            lam * a ^ 2 * r ^ (2 * lam - 2)) := by
  set A : ℝ := -Real.log r
  set B : ℝ := (Real.log a - Real.log r) / lam
  have ha_pos : 0 < a := ha.1
  have hlam_ne : lam ≠ 0 := hlam.ne
  have hloga_neg : Real.log a < 0 := Real.log_neg ha.1 ha.2
  have hloga_ne : Real.log a ≠ 0 := hloga_neg.ne
  have hc1 : (-2 : ℝ) ≠ 0 := by norm_num
  have hc2 : -2 * lam ≠ 0 := mul_ne_zero hc1 hlam_ne
  have hdecomp : negStripIntegralA lam a r =
      r⁻¹ ^ 2 * (2 * (∫ v in A..B, Real.exp (-2 * v)) +
        2 * lam ^ 2 * a ^ 2 * (∫ v in A..B, Real.exp (-2 * lam * v))) -
      (lam / Real.log a) * negStripIntegralB lam a r := by
    rw [negStripIntegralA, negStripIntegralB]
    have hfn : (fun v : ℝ ↦ 2 * (1 - lam / Real.log a * v) *
        (Real.exp (-2 * v) + lam ^ 2 * a ^ 2 * Real.exp (-2 * lam * v))) =
      fun v : ℝ ↦ (2 * Real.exp (-2 * v) + 2 * lam ^ 2 * a ^ 2 * Real.exp (-2 * lam * v)) -
        (lam / Real.log a) * (2 * v * (Real.exp (-2 * v) +
          lam ^ 2 * a ^ 2 * Real.exp (-2 * lam * v))) := by ext v; ring
    rw [hfn, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) A B)
      (Continuous.intervalIntegrable (by fun_prop) A B),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) A B)
        (Continuous.intervalIntegrable (by fun_prop) A B),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    ring
  have hexp_2A : Real.exp (-2 * A) = r ^ 2 := by
    dsimp [A]
    have hlin : -2 * (-Real.log r) = Real.log (r ^ 2) := by
      rw [Real.log_pow]; push_cast; ring
    rw [hlin, Real.exp_log (sq_pos_of_pos hr)]
  have hexp_2B : Real.exp (-2 * B) = a ^ (-2 / lam) * r ^ 2 * r ^ (2 / lam - 2) := by
    dsimp [B]
    have hlin : -2 * ((Real.log a - Real.log r) / lam) =
        Real.log a * (-2 / lam) + Real.log r * (2 : ℝ) + Real.log r * (2 / lam - 2) := by
      field_simp [hlam_ne]; ring
    rw [hlin, Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos ha.1,
      ← Real.rpow_def_of_pos hr, ← Real.rpow_def_of_pos hr, Real.rpow_two]
  have hexp_lamA : Real.exp (-2 * lam * A) = r ^ 2 * r ^ (2 * lam - 2) := by
    dsimp [A]
    have hlin : -2 * lam * (-Real.log r) =
        Real.log r * (2 : ℝ) + Real.log r * (2 * lam - 2) := by ring
    rw [hlin, Real.exp_add, ← Real.rpow_def_of_pos hr, ← Real.rpow_def_of_pos hr, Real.rpow_two]
  have hexp_lamB : a ^ 2 * Real.exp (-2 * lam * B) = r ^ 2 := by
    dsimp [B]
    have hlin : -2 * lam * ((Real.log a - Real.log r) / lam) =
        Real.log (a⁻¹ ^ 2) + Real.log (r ^ 2) := by
      rw [Real.log_pow, Real.log_inv, Real.log_pow]
      push_cast; field_simp [hlam_ne]; ring
    rw [hlin, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (sq_pos_of_pos hr)]
    field_simp [ha_pos.ne']
  have h2lamB : 2 * lam ^ 2 * a ^ 2 * ((Real.exp (-2 * lam * B) - Real.exp (-2 * lam * A)) /
      (-2 * lam)) =
      -lam * (r ^ 2 - a ^ 2 * (r ^ 2 * r ^ (2 * lam - 2))) := by
    have h1 : a ^ 2 * (Real.exp (-2 * lam * B) - Real.exp (-2 * lam * A)) =
        r ^ 2 - a ^ 2 * (r ^ 2 * r ^ (2 * lam - 2)) := by
      rw [mul_sub, hexp_lamB, hexp_lamA]
    calc 2 * lam ^ 2 * a ^ 2 * ((Real.exp (-2 * lam * B) - Real.exp (-2 * lam * A)) / (-2 * lam))
        = (2 * lam ^ 2 / (-2 * lam)) * (a ^ 2 *
            (Real.exp (-2 * lam * B) - Real.exp (-2 * lam * A))) := by ring
      _ = -lam * (r ^ 2 - a ^ 2 * (r ^ 2 * r ^ (2 * lam - 2))) := by
          rw [h1]; field_simp [hlam_ne]
  rw [hdecomp, intervalIntegral_exp_linear hc1 A B, intervalIntegral_exp_linear hc2 A B,
    hexp_2A, hexp_2B, h2lamB, negStripIntegralB_closedForm hlam ha hr]
  have hr_ne : r ≠ 0 := hr.ne'
  field_simp [hlam_ne, hloga_ne, hr_ne]
  ring

/-- Positivity and `r⁻²` monotonicity bound `0 < I_a(r) ≤ r⁻² I_a(1)` and
`0 < I_b(r) ≤ r⁻² I_b(1)` for all `λ < 0`, `r ∈ (0, 1]`, and `0 < a < r^{1 - λ}`. -/
theorem negStripIntegral_le_inv_sq_mul_one {lam a r : ℝ} (hlam : lam < 0)
    (hr : r ∈ Ioc 0 1) (ha_pos : 0 < a) (ha_lt : a < r ^ (1 - lam)) :
    0 < negStripIntegralA lam a r ∧
      negStripIntegralA lam a r ≤ r⁻¹ ^ 2 * negStripIntegralA lam a 1 ∧
      0 < negStripIntegralB lam a r ∧
      negStripIntegralB lam a r ≤ r⁻¹ ^ 2 * negStripIntegralB lam a 1 := by
  have hr_pos : 0 < r := hr.1
  have hr_le1 : r ≤ 1 := hr.2
  have h1mlam : 0 < 1 - lam := by linarith
  have hr_pow_le1 : r ^ (1 - lam) ≤ 1 := Real.rpow_le_one hr_pos.le hr_le1 h1mlam.le
  have ha_lt1 : a < 1 := ha_lt.trans_le hr_pow_le1
  have hloga_neg : Real.log a < 0 := Real.log_neg ha_pos ha_lt1
  have hlogr_nonpos : Real.log r ≤ 0 := Real.log_nonpos hr_pos.le hr_le1
  have hlog_lt : Real.log a < (1 - lam) * Real.log r := by
    have := Real.log_lt_log ha_pos ha_lt
    rwa [Real.log_rpow hr_pos] at this
  set A : ℝ := -Real.log r
  set B : ℝ := (Real.log a - Real.log r) / lam
  have hA_nonneg : 0 ≤ A := by dsimp [A]; linarith
  have hAB : A < B := by
    dsimp [A, B]
    rw [lt_div_iff_of_neg hlam]
    linarith
  let K : ℝ → ℝ := fun v ↦ Real.exp (-2 * v) + lam ^ 2 * a ^ 2 * Real.exp (-2 * lam * v)
  have hK_pos : ∀ v : ℝ, 0 < K v := fun v ↦ by dsimp [K]; positivity
  have hB_le : B ≤ Real.log a / lam := by
    dsimp [B]
    have hsub : Real.log a - Real.log r - Real.log a = -Real.log r := by ring
    have hnonneg : 0 ≤ -Real.log r / (-lam) := div_nonneg (by linarith) (by linarith)
    have hdiff : Real.log a / lam - (Real.log a - Real.log r) / lam = -Real.log r / (-lam) := by
      field_simp [hlam.ne]; ring
    linarith
  have h1_sub_pos : ∀ v ∈ Ioo A B, 0 < 1 - lam / Real.log a * v := by
    intro v hv
    have hv_lt : v < Real.log a / lam := hv.2.trans_le hB_le
    have h_ratio_pos : 0 < lam / Real.log a := div_pos_of_neg_of_neg hlam hloga_neg
    have hmul := mul_lt_mul_of_pos_left hv_lt h_ratio_pos
    have h1 : lam / Real.log a * (Real.log a / lam) = 1 := by
      field_simp [hlam.ne, hloga_neg.ne]
    linarith
  have hIA_pos : 0 < negStripIntegralA lam a r := by
    rw [negStripIntegralA]
    refine mul_pos (by positivity) ?_
    refine intervalIntegral.integral_pos hAB (Continuous.continuousOn (by fun_prop))
      (fun v hv ↦ ?_) ⟨(A + B) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    · have hv_le : v ≤ Real.log a / lam := hv.2.trans hB_le
      have h_ratio_pos : 0 < lam / Real.log a := div_pos_of_neg_of_neg hlam hloga_neg
      have hmul := mul_le_mul_of_nonneg_left hv_le h_ratio_pos.le
      have h1 : lam / Real.log a * (Real.log a / lam) = 1 := by
        field_simp [hlam.ne, hloga_neg.ne]
      have hnonneg : 0 ≤ 1 - lam / Real.log a * v := by linarith
      exact mul_nonneg (by linarith) (hK_pos v).le
    · exact mul_pos (mul_pos two_pos (h1_sub_pos _ ⟨by linarith, by linarith⟩)) (hK_pos _)
  have hIB_pos : 0 < negStripIntegralB lam a r := by
    rw [negStripIntegralB]
    refine mul_pos (by positivity) ?_
    refine intervalIntegral.integral_pos hAB (Continuous.continuousOn (by fun_prop))
      (fun v hv ↦ mul_nonneg (by linarith [hA_nonneg, hv.1]) (hK_pos v).le)
      ⟨(A + B) / 2, ⟨by linarith, by linarith⟩,
        mul_pos (by linarith [hA_nonneg]) (hK_pos _)⟩
  have h_sub_Ioc : Ioc A B ⊆ Ioc 0 (Real.log a / lam) :=
    fun v ⟨hv1, hv2⟩ ↦ ⟨lt_of_le_of_lt hA_nonneg hv1, hv2.trans hB_le⟩
  have h0_lt_top : 0 < Real.log a / lam := div_pos_of_neg_of_neg hloga_neg hlam
  refine ⟨hIA_pos, ?_, hIB_pos, ?_⟩
  · rw [negStripIntegralA, negStripIntegralA]
    simp only [Real.log_one, neg_zero, sub_zero, inv_one, one_pow, one_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [intervalIntegral.integral_of_le hAB.le, intervalIntegral.integral_of_le h0_lt_top.le]
    refine setIntegral_mono_set (Continuous.integrableOn_Ioc (by fun_prop))
      ((ae_restrict_mem measurableSet_Ioc).mono fun v hv ↦ ?_) h_sub_Ioc.eventuallySubset
    have h_ratio_pos : 0 < lam / Real.log a := div_pos_of_neg_of_neg hlam hloga_neg
    have hmul := mul_le_mul_of_nonneg_left hv.2 h_ratio_pos.le
    have h1 : lam / Real.log a * (Real.log a / lam) = 1 := by
      field_simp [hlam.ne, hloga_neg.ne]
    exact mul_nonneg (by linarith) (hK_pos v).le
  · rw [negStripIntegralB, negStripIntegralB]
    simp only [Real.log_one, neg_zero, sub_zero, inv_one, one_pow, one_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [intervalIntegral.integral_of_le hAB.le, intervalIntegral.integral_of_le h0_lt_top.le]
    refine setIntegral_mono_set (Continuous.integrableOn_Ioc (by fun_prop))
      ((ae_restrict_mem measurableSet_Ioc).mono fun v hv ↦ ?_) h_sub_Ioc.eventuallySubset
    exact mul_nonneg (by linarith [hv.1]) (hK_pos v).le

private theorem hasDerivAt_negStripIntegralA {lam a r : ℝ} (hlam : lam < 0)
    (ha : a ∈ Ioo 0 1) (hr : 0 < r) :
    HasDerivAt (negStripIntegralA lam a)
      ((a ^ (-2 / lam) * r ^ (2 / lam) / (lam * r ^ 3 * Real.log a)) *
        (lam ^ 2 * ((a / r ^ (1 - lam)) ^ (2 + 2 / lam) - 1) -
          2 * (1 - lam) * (lam ^ 2 * (a / r ^ (1 - lam)) ^ (2 + 2 / lam) + 1) * Real.log r -
          2 * (1 - lam) * lam ^ 2 * (a / r ^ (1 - lam)) ^ (2 + 2 / lam) *
            Real.log (a / r ^ (1 - lam)))) r := by
  have hlam_ne : lam ≠ 0 := hlam.ne
  have hloga_neg : Real.log a < 0 := Real.log_neg ha.1 ha.2
  have hloga_ne : Real.log a ≠ 0 := hloga_neg.ne
  let p1 : ℝ := 2 * lam - 2
  let p2 : ℝ := 2 / lam - 2
  have hd_rpow1 : HasDerivAt (fun x : ℝ ↦ x ^ p1) (p1 * r ^ (p1 - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have hd_rpow2 : HasDerivAt (fun x : ℝ ↦ x ^ p2) (p2 * r ^ (p2 - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have hd_log : HasDerivAt Real.log r⁻¹ r := Real.hasDerivAt_log hr.ne'
  have hd_r1_log : HasDerivAt (fun x : ℝ ↦ x ^ p1 * Real.log x)
      (p1 * r ^ (p1 - 1) * Real.log r + r ^ p1 * r⁻¹) r := hd_rpow1.mul hd_log
  have hd_r2_log : HasDerivAt (fun x : ℝ ↦ x ^ p2 * Real.log x)
      (p2 * r ^ (p2 - 1) * Real.log r + r ^ p2 * r⁻¹) r := hd_rpow2.mul hd_log
  let cf : ℝ → ℝ := fun x ↦
    1 + lam * a ^ 2 * x ^ p1 +
      (1 / (2 * Real.log a)) *
        (-2 * a ^ (-2 / lam) * (x ^ p2 * Real.log x) +
          lam * a ^ (-2 / lam) * x ^ p2 +
          2 * lam ^ 2 * a ^ 2 * (x ^ p1 * Real.log x) -
          lam * a ^ 2 * x ^ p1)
  have hd_cf : HasDerivAt cf
      (lam * a ^ 2 * (p1 * r ^ (p1 - 1)) +
        (1 / (2 * Real.log a)) *
          (-2 * a ^ (-2 / lam) * (p2 * r ^ (p2 - 1) * Real.log r + r ^ p2 * r⁻¹) +
            lam * a ^ (-2 / lam) * (p2 * r ^ (p2 - 1)) +
            2 * lam ^ 2 * a ^ 2 * (p1 * r ^ (p1 - 1) * Real.log r + r ^ p1 * r⁻¹) -
            lam * a ^ 2 * (p1 * r ^ (p1 - 1)))) r := by
    dsimp only [cf]
    have hA := (hd_rpow1.const_mul (lam * a ^ 2)).const_add 1
    have hB1 := hd_r2_log.const_mul (-2 * a ^ (-2 / lam))
    have hB2 := hd_rpow2.const_mul (lam * a ^ (-2 / lam))
    have hB3 := hd_r1_log.const_mul (2 * lam ^ 2 * a ^ 2)
    have hB4 := hd_rpow1.const_mul (lam * a ^ 2)
    exact hA.add ((((hB1.add hB2).add hB3).sub hB4).const_mul (1 / (2 * Real.log a)))
  have heq_nhds : cf =ᶠ[𝓝 r] negStripIntegralA lam a := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    rw [negStripIntegralA_closedForm hlam ha hx]
    dsimp [cf, p1, p2]; ring
  refine (hd_cf.congr_of_eventuallyEq heq_nhds.symm).congr_deriv ?_
  set t : ℝ := a / r ^ (1 - lam)
  have hr_pos : 0 < r := hr
  have hlog_t : Real.log t = Real.log a - (1 - lam) * Real.log r := by
    dsimp [t]
    rw [Real.log_div ha.1.ne' (Real.rpow_pos_of_pos hr_pos _).ne', Real.log_rpow hr_pos]
  have ht_pow : t ^ (2 + 2 / lam) = a ^ 2 / a ^ (-2 / lam) *
      (r ^ (2 * lam) / r ^ (2 / lam)) := by
    dsimp [t]
    rw [Real.div_rpow ha.1.le (Real.rpow_pos_of_pos hr_pos _).le,
      ← Real.rpow_mul hr_pos.le]
    have hexp_r : (1 - lam) * (2 + 2 / lam) = 2 / lam - 2 * lam := by
      field_simp [hlam_ne]; ring
    rw [hexp_r, Real.rpow_sub hr_pos, div_div_eq_mul_div, mul_div_assoc]
    have hexp_a : a ^ (2 + 2 / lam) = a ^ 2 / a ^ (-2 / lam) := by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_sub ha.1]
      congr 1; push_cast; ring
    rw [hexp_a]
  have hr_p1 : r ^ p1 = r ^ (2 * lam) / r ^ 2 := by
    dsimp [p1]; rw [Real.rpow_sub hr_pos, Real.rpow_two]
  have hr3 : r ^ (3 : ℝ) = r ^ 3 := by exact_mod_cast Real.rpow_natCast r 3
  have hr_p1_sub : r ^ (p1 - 1) = r ^ (2 * lam) / r ^ 3 := by
    have : p1 - 1 = 2 * lam - 3 := by dsimp [p1]; ring
    rw [this, Real.rpow_sub hr_pos, hr3]
  have hr_p2 : r ^ p2 = r ^ (2 / lam) / r ^ 2 := by
    dsimp [p2]; rw [Real.rpow_sub hr_pos, Real.rpow_two]
  have hr_p2_sub : r ^ (p2 - 1) = r ^ (2 / lam) / r ^ 3 := by
    have : p2 - 1 = 2 / lam - 3 := by dsimp [p2]; ring
    rw [this, Real.rpow_sub hr_pos, hr3]
  rw [hlog_t, ht_pow, hr_p1, hr_p1_sub, hr_p2, hr_p2_sub]
  dsimp [p1, p2]
  set A_pow : ℝ := a ^ (-2 / lam)
  set R_div : ℝ := r ^ (2 / lam)
  set R_mul : ℝ := r ^ (2 * lam)
  have hApow_ne : A_pow ≠ 0 := (Real.rpow_pos_of_pos ha.1 _).ne'
  have hRdiv_ne : R_div ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
  field_simp [hlam_ne, hloga_ne, hr_pos.ne', hApow_ne, hRdiv_ne]
  ring

/-- Monotonicity and upper bound `0 < I_a(r) < I_a(1)` on the regime `λ ∈ [-1, 0)` where
`2 + 2 / λ ≤ 0`: for every `r ∈ (0, 1)` and `0 < a < r^{1 - λ}`, `negStripIntegralA` is strictly
increasing on `[r, 1]`. -/
theorem negStripIntegralA_pos_and_lt_one_of_Ico {lam a r : ℝ} (hlam : lam ∈ Ico (-1) 0)
    (hr : r ∈ Ioo 0 1) (ha_pos : 0 < a) (ha_lt : a < r ^ (1 - lam)) :
    0 < negStripIntegralA lam a r ∧ negStripIntegralA lam a r < negStripIntegralA lam a 1 := by
  have h1mlam : 0 < 1 - lam := by linarith [hlam.2]
  have ha_lt1 : a < 1 := ha_lt.trans_le (Real.rpow_le_one hr.1.le hr.2.le h1mlam.le)
  have ha_mem : a ∈ Ioo 0 1 := ⟨ha_pos, ha_lt1⟩
  have hpos := (negStripIntegral_le_inv_sq_mul_one hlam.2 ⟨hr.1, hr.2.le⟩ ha_pos ha_lt).1
  refine ⟨hpos, ?_⟩
  have hmono : StrictMonoOn (negStripIntegralA lam a) (Icc r 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc r 1) ?_ fun x hx ↦ ?_
    · intro x hx
      have hx_pos : 0 < x := hr.1.trans_le hx.1
      exact (hasDerivAt_negStripIntegralA hlam.2 ha_mem hx_pos).continuousAt.continuousWithinAt
    · rw [interior_Icc] at hx
      have hx_pos : 0 < x := hr.1.trans hx.1
      have hx_lt1 : x < 1 := hx.2
      have ha_lt_x : a < x ^ (1 - lam) :=
        ha_lt.trans (Real.rpow_lt_rpow hr.1.le hx.1 h1mlam)
      rw [(hasDerivAt_negStripIntegralA hlam.2 ha_mem hx_pos).deriv]
      set t : ℝ := a / x ^ (1 - lam)
      have ht_pos : 0 < t := div_pos ha_pos (Real.rpow_pos_of_pos hx_pos _)
      have ht_lt1 : t < 1 := (div_lt_one (Real.rpow_pos_of_pos hx_pos _)).mpr ha_lt_x
      have hexp_nonpos : 2 + 2 / lam ≤ 0 := by
        have hdiv : 2 / lam ≤ -2 := by
          rw [div_le_iff_of_neg hlam.2]
          linarith [hlam.1]
        linarith
      have ht_ge1 : 1 ≤ t ^ (2 + 2 / lam) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
        ht_pos ht_lt1.le hexp_nonpos
      have hloga_neg : Real.log a < 0 := Real.log_neg ha_pos ha_lt1
      have hlogx_neg : Real.log x < 0 := Real.log_neg hx_pos hx_lt1
      have hlogt_neg : Real.log t < 0 := Real.log_neg ht_pos ht_lt1
      have hpref_pos : 0 < a ^ (-2 / lam) * x ^ (2 / lam) / (lam * x ^ 3 * Real.log a) := by
        have hden_pos : 0 < lam * x ^ 3 * Real.log a :=
          mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hlam.2 (pow_pos hx_pos 3)) hloga_neg
        exact div_pos (mul_pos (Real.rpow_pos_of_pos ha_pos _) (Real.rpow_pos_of_pos hx_pos _))
          hden_pos
      have hterm1 : 0 ≤ lam ^ 2 * (t ^ (2 + 2 / lam) - 1) :=
        mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ht_ge1)
      have hterm2 : 0 < 2 * (1 - lam) * (lam ^ 2 * t ^ (2 + 2 / lam) + 1) * (-Real.log x) :=
        mul_pos (mul_pos (by positivity) (by positivity)) (neg_pos.mpr hlogx_neg)
      have hterm3 : 0 < 2 * (1 - lam) * (lam ^ 2 * t ^ (2 + 2 / lam)) * (-Real.log t) := by
        have h1 : 0 < lam ^ 2 * t ^ (2 + 2 / lam) :=
          mul_pos (sq_pos_of_neg hlam.2) (by linarith)
        exact mul_pos (mul_pos (by positivity) h1) (neg_pos.mpr hlogt_neg)
      exact mul_pos hpref_pos (by linarith)
  exact hmono (left_mem_Icc.mpr hr.2.le) (right_mem_Icc.mpr hr.2.le) hr.2

/-- Counterexample showing that `I_a(r) < I_a(1)` fails on `(0, 1)` when `λ < -1` is permitted:
at `λ = -4`, `r = 1 / 4 ∈ (0, 1)`, and `a = (1 / 4) ^ 20` (satisfying `0 < a < r^{1 - λ} < 1`),
`negStripIntegralA lam a 1 < negStripIntegralA lam a r`. -/
theorem unrepaired_lemma62_false :
    let lam : ℝ := -4
    let r : ℝ := 1 / 4
    let a : ℝ := (1 / 4 : ℝ) ^ (20 : ℕ)
    lam < 0 ∧ r ∈ Ioo 0 1 ∧ 0 < a ∧ a < r ^ (1 - lam) ∧ r ^ (1 - lam) < 1 ∧
      negStripIntegralA lam a 1 < negStripIntegralA lam a r := by
  dsimp only
  have hlam : (-4 : ℝ) < 0 := by norm_num
  have hr : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ha_pos : (0 : ℝ) < (1 / 4 : ℝ) ^ (20 : ℕ) := by positivity
  have hr_1mlam : (1 / 4 : ℝ) ^ (1 - (-4 : ℝ)) = (1 / 4 : ℝ) ^ (5 : ℕ) := by
    rw [show (1 : ℝ) - (-4 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have ha_lt : (1 / 4 : ℝ) ^ (20 : ℕ) < (1 / 4 : ℝ) ^ (1 - (-4 : ℝ)) := by
    rw [hr_1mlam]; norm_num
  have hr5_lt1 : (1 / 4 : ℝ) ^ (1 - (-4 : ℝ)) < 1 := by
    rw [hr_1mlam]; norm_num
  refine ⟨hlam, hr, ha_pos, ha_lt, hr5_lt1, ?_⟩
  have ha_mem : (1 / 4 : ℝ) ^ (20 : ℕ) ∈ Ioo (0 : ℝ) 1 := ⟨ha_pos, ha_lt.trans hr5_lt1⟩
  rw [negStripIntegralA_closedForm hlam ha_mem one_pos,
    negStripIntegralA_closedForm hlam ha_mem hr.1]
  have hlog_a : Real.log ((1 / 4 : ℝ) ^ (20 : ℕ)) = -40 * Real.log 2 := by
    rw [Real.log_pow, show (1 / 4 : ℝ) = (2 : ℝ)⁻¹ ^ (2 : ℕ) by norm_num,
      Real.log_pow, Real.log_inv]
    push_cast; ring
  have hlog_r : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ)⁻¹ ^ (2 : ℕ) by norm_num, Real.log_pow, Real.log_inv]
    push_cast; ring
  have ha_half : ((1 / 4 : ℝ) ^ (20 : ℕ)) ^ (-2 / (-4 : ℝ)) = (1 / 4 : ℝ) ^ (10 : ℕ) := by
    rw [show -2 / (-4 : ℝ) = (1 / 2 : ℝ) by norm_num,
      ← Real.rpow_natCast (1 / 4 : ℝ) 20, ← Real.rpow_mul (by norm_num),
      show ((20 : ℕ) : ℝ) * (1 / 2 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hr_pow1 : (1 / 4 : ℝ) ^ (2 / (-4 : ℝ) - 2) = 32 := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by
      rw [Real.rpow_neg two_pos.le]; norm_num,
      ← Real.rpow_mul two_pos.le,
      show (-2 : ℝ) * (2 / (-4 : ℝ) - 2) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hr_pow2 : (1 / 4 : ℝ) ^ (2 * (-4 : ℝ) - 2) = (4 : ℝ) ^ (10 : ℕ) := by
    rw [show 2 * (-4 : ℝ) - 2 = -((10 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  rw [Real.log_one, Real.one_rpow, Real.one_rpow, hlog_a, hlog_r, ha_half, hr_pow1, hr_pow2]
  have hlog2_lo : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlog2_hi : Real.log 2 < 3 / 4 := by
    have := Real.log_two_lt_d9; linarith
  have hlog2_pos : 0 < Real.log 2 := by linarith
  rw [← sub_pos]
  field_simp [hlog2_pos.ne']
  nlinarith

/-- Uniform small-radius bound for `I_a(r)` valid for all `λ < 0` (`r ∈ (0, exp(-λ² / (2(1 - λ))))`,
`0 < a < r^{1 - λ}`): `0 < I_a(r) < I_a(exp(-λ² / (2(1 - λ)))) ≤ exp(λ² / (1 - λ)) * I_a(1)`. -/
theorem negStripIntegralA_pos_and_le_exp_mul_one {lam a r : ℝ} (hlam : lam < 0)
    (hr_pos : 0 < r) (hr_lt : r < Real.exp (-lam ^ 2 / (2 * (1 - lam))))
    (ha_pos : 0 < a) (ha_lt : a < r ^ (1 - lam)) :
    0 < negStripIntegralA lam a r ∧
      negStripIntegralA lam a r <
        negStripIntegralA lam a (Real.exp (-lam ^ 2 / (2 * (1 - lam)))) ∧
      negStripIntegralA lam a (Real.exp (-lam ^ 2 / (2 * (1 - lam)))) ≤
        Real.exp (lam ^ 2 / (1 - lam)) * negStripIntegralA lam a 1 := by
  set r₀ : ℝ := Real.exp (-lam ^ 2 / (2 * (1 - lam)))
  have h1mlam : 0 < 1 - lam := by linarith
  have hr₀_pos : 0 < r₀ := Real.exp_pos _
  have hr₀_lt1 : r₀ < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_neg hlam)) (by positivity))
  have hr_lt1 : r < 1 := hr_lt.trans hr₀_lt1
  have ha_lt_r₀ : a < r₀ ^ (1 - lam) :=
    ha_lt.trans (Real.rpow_lt_rpow hr_pos.le hr_lt h1mlam)
  have ha_lt1 : a < 1 := ha_lt_r₀.trans_le (Real.rpow_le_one hr₀_pos.le hr₀_lt1.le h1mlam.le)
  have ha_mem : a ∈ Ioo 0 1 := ⟨ha_pos, ha_lt1⟩
  have hpos := (negStripIntegral_le_inv_sq_mul_one hlam ⟨hr_pos, hr_lt1.le⟩ ha_pos ha_lt).1
  have hr₀_bound := (negStripIntegral_le_inv_sq_mul_one hlam ⟨hr₀_pos, hr₀_lt1.le⟩
    ha_pos ha_lt_r₀).2.1
  have hr₀_inv_sq : r₀⁻¹ ^ 2 = Real.exp (lam ^ 2 / (1 - lam)) := by
    dsimp [r₀]
    rw [← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1; push_cast; field_simp [h1mlam.ne']
  rw [hr₀_inv_sq] at hr₀_bound
  refine ⟨hpos, ?_, hr₀_bound⟩
  have hmono : StrictMonoOn (negStripIntegralA lam a) (Icc r r₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc r r₀) ?_ fun x hx ↦ ?_
    · intro x hx
      have hx_pos : 0 < x := hr_pos.trans_le hx.1
      exact (hasDerivAt_negStripIntegralA hlam ha_mem hx_pos).continuousAt.continuousWithinAt
    · rw [interior_Icc] at hx
      have hx_pos : 0 < x := hr_pos.trans hx.1
      have hx_lt_r₀ : x < r₀ := hx.2
      have ha_lt_x : a < x ^ (1 - lam) :=
        ha_lt.trans (Real.rpow_lt_rpow hr_pos.le hx.1 h1mlam)
      rw [(hasDerivAt_negStripIntegralA hlam ha_mem hx_pos).deriv]
      set t : ℝ := a / x ^ (1 - lam)
      have ht_pos : 0 < t := div_pos ha_pos (Real.rpow_pos_of_pos hx_pos _)
      have ht_lt1 : t < 1 := (div_lt_one (Real.rpow_pos_of_pos hx_pos _)).mpr ha_lt_x
      have htp_pos : 0 < t ^ (2 + 2 / lam) := Real.rpow_pos_of_pos ht_pos _
      have hloga_neg : Real.log a < 0 := Real.log_neg ha_pos ha_lt1
      have hlogt_neg : Real.log t < 0 := Real.log_neg ht_pos ht_lt1
      have hlogx_lt : Real.log x < -lam ^ 2 / (2 * (1 - lam)) := by
        have := Real.log_lt_log hx_pos hx_lt_r₀
        rwa [Real.log_exp] at this
      have h2logx_gt : lam ^ 2 < -2 * (1 - lam) * Real.log x := by
        have h1 := mul_lt_mul_of_pos_left hlogx_lt (by positivity : 0 < 2 * (1 - lam))
        have h2 : 2 * (1 - lam) * (-lam ^ 2 / (2 * (1 - lam))) = -lam ^ 2 := by
          field_simp [h1mlam.ne']
        linarith
      have hpref_pos : 0 < a ^ (-2 / lam) * x ^ (2 / lam) / (lam * x ^ 3 * Real.log a) := by
        have hden_pos : 0 < lam * x ^ 3 * Real.log a :=
          mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hlam (pow_pos hx_pos 3)) hloga_neg
        exact div_pos (mul_pos (Real.rpow_pos_of_pos ha_pos _) (Real.rpow_pos_of_pos hx_pos _))
          hden_pos
      have hterm2 : lam ^ 2 * (lam ^ 2 * t ^ (2 + 2 / lam) + 1) <
          -2 * (1 - lam) * (lam ^ 2 * t ^ (2 + 2 / lam) + 1) * Real.log x := by
        have hpos_factor : 0 < lam ^ 2 * t ^ (2 + 2 / lam) + 1 := by positivity
        nlinarith
      have hterm3 : 0 < 2 * (1 - lam) * (lam ^ 2 * t ^ (2 + 2 / lam)) * (-Real.log t) := by
        have h1 : 0 < lam ^ 2 * t ^ (2 + 2 / lam) := mul_pos (sq_pos_of_neg hlam) htp_pos
        exact mul_pos (mul_pos (by positivity) h1) (neg_pos.mpr hlogt_neg)
      have hterm1 : 0 < lam ^ 2 * t ^ (2 + 2 / lam) + lam ^ 2 * (lam ^ 2 * t ^ (2 + 2 / lam)) :=
        add_pos (mul_pos (sq_pos_of_neg hlam) htp_pos)
          (mul_pos (sq_pos_of_neg hlam) (mul_pos (sq_pos_of_neg hlam) htp_pos))
      have hbracket_pos : 0 < lam ^ 2 * (t ^ (2 + 2 / lam) - 1) -
          2 * (1 - lam) * (lam ^ 2 * t ^ (2 + 2 / lam) + 1) * Real.log x -
          2 * (1 - lam) * lam ^ 2 * t ^ (2 + 2 / lam) * Real.log t := by
        linarith
      exact mul_pos hpref_pos hbracket_pos
  exact hmono (left_mem_Icc.mpr hr_lt.le) (right_mem_Icc.mpr hr_lt.le) hr_lt

private theorem hasDerivAt_negStripIntegralB {lam a r : ℝ} (hlam : lam < 0)
    (ha : a ∈ Ioo 0 1) (hr : 0 < r) :
    HasDerivAt (negStripIntegralB lam a)
      ((a ^ (-2 / lam) * r ^ (2 / lam) / (lam ^ 2 * r ^ 3)) *
        (-lam ^ 2 * ((a / r ^ (1 - lam)) ^ (2 + 2 / lam) - 1) +
          2 * lam * (1 - lam) * (lam ^ 2 * (a / r ^ (1 - lam)) ^ (2 + 2 / lam) + 1) *
            Real.log r -
          2 * (1 - lam) * Real.log (a / r ^ (1 - lam)))) r := by
  have hlam_ne : lam ≠ 0 := hlam.ne
  let p1 : ℝ := 2 * lam - 2
  let p2 : ℝ := 2 / lam - 2
  have hd_rpow1 : HasDerivAt (fun x : ℝ ↦ x ^ p1) (p1 * r ^ (p1 - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have hd_rpow2 : HasDerivAt (fun x : ℝ ↦ x ^ p2) (p2 * r ^ (p2 - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have hd_log : HasDerivAt Real.log r⁻¹ r := Real.hasDerivAt_log hr.ne'
  have hd_sub1 : HasDerivAt (fun x : ℝ ↦ lam + 2 * Real.log a - 2 * Real.log x)
      (-2 * r⁻¹) r := by
    have h0 := (hd_log.const_mul 2).const_sub (lam + 2 * Real.log a)
    exact h0.congr_deriv (by ring)
  have hd_sub2 : HasDerivAt (fun x : ℝ ↦ 1 - 2 * lam * Real.log x) (-2 * lam * r⁻¹) r := by
    have h0 := (hd_log.const_mul (2 * lam)).const_sub (1 : ℝ)
    exact h0.congr_deriv (by ring)
  have hd_1 : HasDerivAt (fun x : ℝ ↦ x ^ p2 * (lam + 2 * Real.log a - 2 * Real.log x))
      (p2 * r ^ (p2 - 1) * (lam + 2 * Real.log a - 2 * Real.log r) +
        r ^ p2 * (-2 * r⁻¹)) r :=
    hd_rpow2.mul hd_sub1
  have hd_2 : HasDerivAt (fun x : ℝ ↦ x ^ p1 * (1 - 2 * lam * Real.log x))
      (p1 * r ^ (p1 - 1) * (1 - 2 * lam * Real.log r) + r ^ p1 * (-2 * lam * r⁻¹)) r :=
    hd_rpow1.mul hd_sub2
  let cf : ℝ → ℝ := fun x ↦
    (1 / 2 : ℝ) * (-(a ^ (-2 / lam) / lam) *
      (x ^ p2 * (lam + 2 * Real.log a - 2 * Real.log x)) +
      a ^ 2 * (x ^ p1 * (1 - 2 * lam * Real.log x)) - 2 * Real.log a)
  have hd_cf : HasDerivAt cf
      ((1 / 2 : ℝ) * (-(a ^ (-2 / lam) / lam) *
          (p2 * r ^ (p2 - 1) * (lam + 2 * Real.log a - 2 * Real.log r) + r ^ p2 * (-2 * r⁻¹)) +
        a ^ 2 * (p1 * r ^ (p1 - 1) * (1 - 2 * lam * Real.log r) +
          r ^ p1 * (-2 * lam * r⁻¹)))) r := by
    dsimp only [cf]
    exact (((hd_1.const_mul (-(a ^ (-2 / lam) / lam))).add
      (hd_2.const_mul (a ^ 2))).sub_const (2 * Real.log a)).const_mul (1 / 2 : ℝ)
  have heq_nhds : cf =ᶠ[𝓝 r] negStripIntegralB lam a := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    rw [negStripIntegralB_closedForm hlam ha hx]
    dsimp [cf, p1, p2]; field_simp [hlam_ne]
  refine (hd_cf.congr_of_eventuallyEq heq_nhds.symm).congr_deriv ?_
  set t : ℝ := a / r ^ (1 - lam)
  have hr_pos : 0 < r := hr
  have hlog_t : Real.log t = Real.log a - (1 - lam) * Real.log r := by
    dsimp [t]
    rw [Real.log_div ha.1.ne' (Real.rpow_pos_of_pos hr_pos _).ne', Real.log_rpow hr_pos]
  have ht_pow : t ^ (2 + 2 / lam) = a ^ 2 / a ^ (-2 / lam) *
      (r ^ (2 * lam) / r ^ (2 / lam)) := by
    dsimp [t]
    rw [Real.div_rpow ha.1.le (Real.rpow_pos_of_pos hr_pos _).le,
      ← Real.rpow_mul hr_pos.le]
    have hexp_r : (1 - lam) * (2 + 2 / lam) = 2 / lam - 2 * lam := by
      field_simp [hlam_ne]; ring
    rw [hexp_r, Real.rpow_sub hr_pos, div_div_eq_mul_div, mul_div_assoc]
    have hexp_a : a ^ (2 + 2 / lam) = a ^ 2 / a ^ (-2 / lam) := by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_sub ha.1]
      congr 1; push_cast; ring
    rw [hexp_a]
  have hr_p1 : r ^ p1 = r ^ (2 * lam) / r ^ 2 := by
    dsimp [p1]; rw [Real.rpow_sub hr_pos, Real.rpow_two]
  have hr3 : r ^ (3 : ℝ) = r ^ 3 := by exact_mod_cast Real.rpow_natCast r 3
  have hr_p1_sub : r ^ (p1 - 1) = r ^ (2 * lam) / r ^ 3 := by
    have : p1 - 1 = 2 * lam - 3 := by dsimp [p1]; ring
    rw [this, Real.rpow_sub hr_pos, hr3]
  have hr_p2 : r ^ p2 = r ^ (2 / lam) / r ^ 2 := by
    dsimp [p2]; rw [Real.rpow_sub hr_pos, Real.rpow_two]
  have hr_p2_sub : r ^ (p2 - 1) = r ^ (2 / lam) / r ^ 3 := by
    have : p2 - 1 = 2 / lam - 3 := by dsimp [p2]; ring
    rw [this, Real.rpow_sub hr_pos, hr3]
  rw [hlog_t, ht_pow, hr_p1, hr_p1_sub, hr_p2, hr_p2_sub]
  dsimp [p1, p2]
  set A_pow : ℝ := a ^ (-2 / lam)
  set R_div : ℝ := r ^ (2 / lam)
  set R_mul : ℝ := r ^ (2 * lam)
  have hApow_ne : A_pow ≠ 0 := (Real.rpow_pos_of_pos ha.1 _).ne'
  have hRdiv_ne : R_div ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
  field_simp [hlam_ne, hr_pos.ne', hApow_ne, hRdiv_ne]
  ring

/-- Uniform small-radius bound for `I_b(r)` (`λ < 0`, `r ∈ (0, exp(1 / (2 λ (1 - λ))))`,
`0 < a < r^{1 - λ}`):
`0 < I_b(r) < I_b(exp(1 / (2 λ (1 - λ)))) ≤ exp(1 / (-λ (1 - λ))) * I_b(1)`. -/
theorem negStripIntegralB_pos_and_lt_and_le_exp_mul_one {lam a r : ℝ} (hlam : lam < 0)
    (hr_pos : 0 < r) (hr_lt : r < Real.exp (1 / (2 * lam * (1 - lam))))
    (ha_pos : 0 < a) (ha_lt : a < r ^ (1 - lam)) :
    0 < negStripIntegralB lam a r ∧
      negStripIntegralB lam a r <
        negStripIntegralB lam a (Real.exp (1 / (2 * lam * (1 - lam)))) ∧
      negStripIntegralB lam a (Real.exp (1 / (2 * lam * (1 - lam)))) ≤
        Real.exp (1 / (-lam * (1 - lam))) * negStripIntegralB lam a 1 := by
  set r₁ : ℝ := Real.exp (1 / (2 * lam * (1 - lam)))
  have h1mlam : 0 < 1 - lam := by linarith
  have hr₁_pos : 0 < r₁ := Real.exp_pos _
  have hr₁_lt1 : r₁ < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_pos_of_neg one_pos (mul_neg_of_neg_of_pos (by linarith) h1mlam))
  have hr_lt1 : r < 1 := hr_lt.trans hr₁_lt1
  have ha_lt_r₁ : a < r₁ ^ (1 - lam) :=
    ha_lt.trans (Real.rpow_lt_rpow hr_pos.le hr_lt h1mlam)
  have ha_lt1 : a < 1 := ha_lt_r₁.trans_le (Real.rpow_le_one hr₁_pos.le hr₁_lt1.le h1mlam.le)
  have ha_mem : a ∈ Ioo 0 1 := ⟨ha_pos, ha_lt1⟩
  have hpos := (negStripIntegral_le_inv_sq_mul_one hlam ⟨hr_pos, hr_lt1.le⟩ ha_pos ha_lt).2.2.1
  have hr₁_bound := (negStripIntegral_le_inv_sq_mul_one hlam ⟨hr₁_pos, hr₁_lt1.le⟩
    ha_pos ha_lt_r₁).2.2.2
  have hr₁_inv_sq : r₁⁻¹ ^ 2 = Real.exp (1 / (-lam * (1 - lam))) := by
    dsimp [r₁]
    rw [← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1; push_cast; field_simp [hlam.ne, h1mlam.ne']
  rw [hr₁_inv_sq] at hr₁_bound
  refine ⟨hpos, ?_, hr₁_bound⟩
  have hmono : StrictMonoOn (negStripIntegralB lam a) (Icc r r₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc r r₁) ?_ fun x hx ↦ ?_
    · intro x hx
      have hx_pos : 0 < x := hr_pos.trans_le hx.1
      exact (hasDerivAt_negStripIntegralB hlam ha_mem hx_pos).continuousAt.continuousWithinAt
    · rw [interior_Icc] at hx
      have hx_pos : 0 < x := hr_pos.trans hx.1
      have hx_lt_r₁ : x < r₁ := hx.2
      have ha_lt_x : a < x ^ (1 - lam) :=
        ha_lt.trans (Real.rpow_lt_rpow hr_pos.le hx.1 h1mlam)
      rw [(hasDerivAt_negStripIntegralB hlam ha_mem hx_pos).deriv]
      set t : ℝ := a / x ^ (1 - lam)
      have ht_pos : 0 < t := div_pos ha_pos (Real.rpow_pos_of_pos hx_pos _)
      have ht_lt1 : t < 1 := (div_lt_one (Real.rpow_pos_of_pos hx_pos _)).mpr ha_lt_x
      have htp_pos : 0 < t ^ (2 + 2 / lam) := Real.rpow_pos_of_pos ht_pos _
      have hlogt_neg : Real.log t < 0 := Real.log_neg ht_pos ht_lt1
      have hlogx_lt : Real.log x < 1 / (2 * lam * (1 - lam)) := by
        have := Real.log_lt_log hx_pos hx_lt_r₁
        rwa [Real.log_exp] at this
      have h2lam_neg : 2 * lam * (1 - lam) < 0 := mul_neg_of_neg_of_pos (by linarith) h1mlam
      have h2logx_gt : 1 < 2 * lam * (1 - lam) * Real.log x := by
        have h1 := mul_lt_mul_of_neg_left hlogx_lt h2lam_neg
        have h2 : 2 * lam * (1 - lam) * (1 / (2 * lam * (1 - lam))) = 1 :=
          mul_one_div_cancel h2lam_neg.ne
        linarith
      have hpref_pos : 0 < a ^ (-2 / lam) * x ^ (2 / lam) / (lam ^ 2 * x ^ 3) :=
        div_pos (mul_pos (Real.rpow_pos_of_pos ha_pos _) (Real.rpow_pos_of_pos hx_pos _))
          (mul_pos (sq_pos_of_neg hlam) (pow_pos hx_pos 3))
      have hterm2 : lam ^ 2 * t ^ (2 + 2 / lam) + 1 <
          2 * lam * (1 - lam) * (lam ^ 2 * t ^ (2 + 2 / lam) + 1) * Real.log x := by
        have hpos_factor : 0 < lam ^ 2 * t ^ (2 + 2 / lam) + 1 := by positivity
        nlinarith
      have hterm3 : 0 < -2 * (1 - lam) * Real.log t := by nlinarith
      have hbracket_pos : 0 < -lam ^ 2 * (t ^ (2 + 2 / lam) - 1) +
          2 * lam * (1 - lam) * (lam ^ 2 * t ^ (2 + 2 / lam) + 1) * Real.log x -
          2 * (1 - lam) * Real.log t := by
        nlinarith [sq_pos_of_neg hlam]
      exact mul_pos hpref_pos hbracket_pos
  exact hmono (left_mem_Icc.mpr hr_lt.le) (right_mem_Icc.mpr hr_lt.le) hr_lt

end Papers.arxiv_2011_05909

end
