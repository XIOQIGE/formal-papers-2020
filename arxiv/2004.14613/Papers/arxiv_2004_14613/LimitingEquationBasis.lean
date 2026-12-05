/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Dung Trinh, Khanh Duy Trinh, "Beta
   Laguerre processes in a high temperature regime", arXiv:2004.14613,
   https://arxiv.org/abs/2004.14613, DOI: https://doi.org/10.1016/j.spa.2021.03.002. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Papers.arxiv_2004_14613.EmpiricalMomentSDE

import PaperLib.Probability.Moments.CarlemanMethod
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Exponential Test Basis and Limiting Equation Residual on Path Space

Develops the smooth exponential test basis `expBasis j` (`x ↦ e^{-(j+1)x}` on `[0, ∞)` smoothly cut
off to `0` on `(-∞, -2]`) and the path-space operator/residual for the high-temperature
β-Laguerre limiting integro-differential equation (`SatisfiesBetaLaguerreLimitingEq`):

1. **Separating family and compact Lévy–Prokhorov control**: `{expBasis j}` separates Borel
   probability measures supported on `[0, ∞)` and controls the Lévy–Prokhorov metric uniformly on
   any compact subset of `[0, ∞)`-supported probability measures.
2. **Limiting equation operator and residual**: `limitingEqOperator`, `limitingEqResidual`, and
   `lpPathToCurve`, together with continuity of `ν ↦ limitingEqOperator α c ν f`, time continuity,
   and path-space continuity of `μ ↦ limitingEqResidual α c (lpPathToCurve hT μ) f t`.

## Main declarations

* `Papers.arxiv_2004_14613.expBasis`,
  `Papers.arxiv_2004_14613.isBoundedC2LinearWeighted_expBasis`,
  `Papers.arxiv_2004_14613.eq_of_forall_integral_expBasis_eq`,
  `Papers.arxiv_2004_14613.exists_finset_expBasis_bound_levyProkhorov`.
* `Papers.arxiv_2004_14613.dividedDiff_eq_integral_deriv`,
  `Papers.arxiv_2004_14613.continuous_dividedDiff_of_contDiff`,
  `Papers.arxiv_2004_14613.limitingEqOperator`,
  `Papers.arxiv_2004_14613.limitingEqResidual`,
  `Papers.arxiv_2004_14613.lpPathToCurve`,
  `Papers.arxiv_2004_14613.satisfiesBetaLaguerreLimitingEq_iff_residual`,
  `Papers.arxiv_2004_14613.continuousOn_limitingEqResidual_time`,
  `Papers.arxiv_2004_14613.continuous_limitingEqResidual_path`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Polynomial Topology

namespace Papers.arxiv_2004_14613

/-! ### Section 1: Smooth Exponential Basis and Separating Family on `[0, ∞)` -/

section ExpBasis

/-- Smooth `C²(ℝ)` exponential basis function agreeing with `x ↦ exp (-(j + 1) * x)` on `(-1, ∞)`
and vanishing identically on `(-∞, -2]`. -/
def expBasis (j : ℕ) (x : ℝ) : ℝ :=
  Real.smoothTransition (x + 2) * Real.exp (-((j + 1 : ℕ) : ℝ) * x)

theorem expBasis_def (j : ℕ) (x : ℝ) :
    expBasis j x = Real.smoothTransition (x + 2) * Real.exp (-((j + 1 : ℕ) : ℝ) * x) := rfl

theorem expBasis_eq_exp {j : ℕ} {x : ℝ} (hx : -1 ≤ x) :
    expBasis j x = Real.exp (-((j + 1 : ℕ) : ℝ) * x) := by
  rw [expBasis_def, Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem expBasis_eq_zero_of_le {j : ℕ} {x : ℝ} (hx : x ≤ -2) : expBasis j x = 0 := by
  rw [expBasis_def, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

theorem expBasis_eventuallyEq_exp {j : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    expBasis j =ᶠ[𝓝 x] fun u ↦ Real.exp (-((j + 1 : ℕ) : ℝ) * u) := by
  filter_upwards [isOpen_Ioi.mem_nhds (show (-1 : ℝ) < x by linarith)] with u hu
  exact expBasis_eq_exp (le_of_lt hu)

theorem deriv_expBasis_of_nonneg {j : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    deriv (expBasis j) x = -((j + 1 : ℕ) : ℝ) * Real.exp (-((j + 1 : ℕ) : ℝ) * x) := by
  rw [(expBasis_eventuallyEq_exp hx).deriv_eq]
  have h : HasDerivAt (fun u : ℝ ↦ Real.exp (-((j + 1 : ℕ) : ℝ) * u))
      (Real.exp (-((j + 1 : ℕ) : ℝ) * x) * (-((j + 1 : ℕ) : ℝ) * 1)) x :=
    ((hasDerivAt_id x).const_mul (-((j + 1 : ℕ) : ℝ))).exp
  rw [h.deriv]; ring

theorem deriv_deriv_expBasis_of_nonneg {j : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    deriv (deriv (expBasis j)) x =
      ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-((j + 1 : ℕ) : ℝ) * x) := by
  have hev : deriv (expBasis j) =ᶠ[𝓝 x]
      fun u ↦ -((j + 1 : ℕ) : ℝ) * Real.exp (-((j + 1 : ℕ) : ℝ) * u) := by
    filter_upwards [isOpen_Ioi.mem_nhds (show (-1 : ℝ) < x by linarith)] with u hu
    have hevu : expBasis j =ᶠ[𝓝 u] fun v ↦ Real.exp (-((j + 1 : ℕ) : ℝ) * v) := by
      filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
      exact expBasis_eq_exp (le_of_lt hv)
    rw [hevu.deriv_eq]
    have h : HasDerivAt (fun v : ℝ ↦ Real.exp (-((j + 1 : ℕ) : ℝ) * v))
        (Real.exp (-((j + 1 : ℕ) : ℝ) * u) * (-((j + 1 : ℕ) : ℝ) * 1)) u :=
      ((hasDerivAt_id u).const_mul (-((j + 1 : ℕ) : ℝ))).exp
    rw [h.deriv]; ring
  rw [hev.deriv_eq]
  have h : HasDerivAt (fun u : ℝ ↦ -((j + 1 : ℕ) : ℝ) * Real.exp (-((j + 1 : ℕ) : ℝ) * u))
      (-((j + 1 : ℕ) : ℝ) *
        (Real.exp (-((j + 1 : ℕ) : ℝ) * x) * (-((j + 1 : ℕ) : ℝ) * 1))) x :=
    (((hasDerivAt_id x).const_mul (-((j + 1 : ℕ) : ℝ))).exp).const_mul (-((j + 1 : ℕ) : ℝ))
  rw [h.deriv]; ring

theorem mul_exp_neg_le_inv {r x : ℝ} (hr : 0 < r) :
    x * Real.exp (-r * x) ≤ r⁻¹ := by
  have hle : r * x ≤ Real.exp (r * x) := by linarith [Real.add_one_le_exp (r * x)]
  have h1 : r * (x * Real.exp (-r * x)) ≤ 1 := by
    calc r * (x * Real.exp (-r * x)) = (r * x) * Real.exp (-r * x) := by ring
      _ ≤ Real.exp (r * x) * Real.exp (-r * x) :=
            mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  rw [← mul_one r⁻¹]
  exact (le_inv_mul_iff₀ hr).mpr h1

private lemma exists_bound_of_continuous_zero_left_bdd_right {g : ℝ → ℝ} (hg : Continuous g)
    (hleft : ∀ x ≤ -2, g x = 0) {M : ℝ} (hM : 0 ≤ M) (hright : ∀ x ≥ 0, |g x| ≤ M) :
    ∃ C, ∀ x, |g x| ≤ C := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨max K M, fun x ↦ ?_⟩
  rcases le_or_gt x (-2) with hx1 | hx1
  · rw [hleft x hx1, abs_zero]; exact le_max_of_le_right hM
  · rcases le_or_gt x 0 with hx2 | hx2
    · exact (show |g x| ≤ K from by simpa [Real.norm_eq_abs] using hK x ⟨hx1.le, hx2⟩).trans
        (le_max_left _ _)
    · exact (hright x hx2.le).trans (le_max_right _ _)

/-- Every exponential basis function `expBasis j` belongs to `IsBoundedC2LinearWeighted`. -/
theorem isBoundedC2LinearWeighted_expBasis (j : ℕ) : IsBoundedC2LinearWeighted (expBasis j) := by
  let r : ℝ := ((j + 1 : ℕ) : ℝ)
  have hr : 0 < r := by positivity
  have hcd : ContDiff ℝ 2 (expBasis j) :=
    (Real.smoothTransition.contDiff (n := 2) |>.comp (contDiff_id.add contDiff_const)).mul
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hdf_cont : Continuous (deriv (expBasis j)) := hcd.continuous_deriv (by norm_num)
  have hddf_cont : Continuous (deriv (deriv (expBasis j))) :=
    ((hcd : ContDiff ℝ ((1 : ℕ) + 1) _).deriv').continuous_deriv le_rfl
  have hleft_ev {x : ℝ} (hx : x < -2) : expBasis j =ᶠ[𝓝 x] 0 := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with u hu
    exact expBasis_eq_zero_of_le (le_of_lt hu)
  have hd_left : ∀ x ≤ -2, deriv (expBasis j) x = 0 := fun x hx ↦ by
    have h0 : ∀ u < -2, deriv (expBasis j) u = 0 := fun u hu ↦ by
      rw [(hleft_ev hu).deriv_eq]; simp
    have ht1 : Tendsto (deriv (expBasis j)) (𝓝[<] x) (𝓝 (deriv (expBasis j) x)) :=
      hdf_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (deriv (expBasis j)) (𝓝[<] x) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun u hu ↦
        (h0 u (lt_of_lt_of_le hu hx)).symm)
    exact tendsto_nhds_unique ht1 ht2
  have hdd_left : ∀ x ≤ -2, deriv (deriv (expBasis j)) x = 0 := fun x hx ↦ by
    have h0 : ∀ u < -2, deriv (deriv (expBasis j)) u = 0 := fun u hu ↦ by
      have hev : deriv (expBasis j) =ᶠ[𝓝 u] 0 := by
        filter_upwards [isOpen_Iio.mem_nhds hu] with v hv
        exact hd_left v (le_of_lt hv)
      rw [hev.deriv_eq]; simp
    have ht1 : Tendsto (deriv (deriv (expBasis j))) (𝓝[<] x)
        (𝓝 (deriv (deriv (expBasis j)) x)) :=
      hddf_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (deriv (deriv (expBasis j))) (𝓝[<] x) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun u hu ↦
        (h0 u (lt_of_lt_of_le hu hx)).symm)
    exact tendsto_nhds_unique ht1 ht2
  refine ⟨hcd, ?_, ?_, ?_, ?_, ?_⟩
  · refine exists_bound_of_continuous_zero_left_bdd_right hcd.continuous
      (fun x hx ↦ expBasis_eq_zero_of_le hx) zero_le_one fun x hx ↦ ?_
    rw [expBasis_eq_exp (by linarith), abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  · refine exists_bound_of_continuous_zero_left_bdd_right hdf_cont hd_left hr.le fun x hx ↦ ?_
    rw [deriv_expBasis_of_nonneg hx, abs_mul, abs_neg, abs_of_pos hr, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith)) hr.le).trans_eq
      (mul_one r)
  · refine exists_bound_of_continuous_zero_left_bdd_right hddf_cont hdd_left (sq_nonneg r)
      fun x hx ↦ ?_
    rw [deriv_deriv_expBasis_of_nonneg hx, abs_mul, abs_of_nonneg (sq_nonneg r),
      abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith))
      (sq_nonneg r)).trans_eq (mul_one _)
  · refine exists_bound_of_continuous_zero_left_bdd_right (continuous_id.mul hdf_cont)
      (fun x hx ↦ by simp [hd_left x hx]) zero_le_one fun x hx ↦ ?_
    rw [deriv_expBasis_of_nonneg hx, abs_mul, abs_mul, abs_neg, abs_of_nonneg hx, abs_of_pos hr,
      abs_of_pos (Real.exp_pos _), show x * (r * Real.exp (-r * x)) = r * (x * Real.exp (-r * x))
        by ring]
    exact (mul_le_mul_of_nonneg_left (mul_exp_neg_le_inv hr) hr.le).trans_eq
      (mul_inv_cancel₀ hr.ne')
  · refine exists_bound_of_continuous_zero_left_bdd_right (continuous_id.mul hddf_cont)
      (fun x hx ↦ by simp [hdd_left x hx]) hr.le fun x hx ↦ ?_
    rw [deriv_deriv_expBasis_of_nonneg hx, abs_mul, abs_mul, abs_of_nonneg hx,
      abs_of_nonneg (sq_nonneg r), abs_of_pos (Real.exp_pos _),
      show x * (r ^ 2 * Real.exp (-r * x)) = r ^ 2 * (x * Real.exp (-r * x)) by ring]
    exact (mul_le_mul_of_nonneg_left (mul_exp_neg_le_inv hr) (sq_nonneg r)).trans_eq
      (by field_simp [hr.ne'])

/-- The countable family `{expBasis j}` separates Borel probability measures supported on
`[0, ∞)`. -/
theorem eq_of_forall_integral_expBasis_eq {μ ν : ProbabilityMeasure ℝ}
    (hμ : (μ : Measure ℝ) (Iio 0) = 0) (hν : (ν : Measure ℝ) (Iio 0) = 0)
    (h : ∀ j : ℕ, ∫ x, expBasis j x ∂(μ : Measure ℝ) = ∫ x, expBasis j x ∂(ν : Measure ℝ)) :
    μ = ν := by
  let ψ : ℝ → ℝ := fun x ↦ Real.exp (-x)
  have hψ_cont : Continuous ψ := Real.continuous_exp.comp continuous_neg
  have hμ_ae : ∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x := by
    rw [ae_iff]; simpa only [not_le] using show (μ : Measure ℝ) {x : ℝ | x < 0} = 0 from hμ
  have hν_ae : ∀ᵐ x ∂(ν : Measure ℝ), 0 ≤ x := by
    rw [ae_iff]; simpa only [not_le] using show (ν : Measure ℝ) {x : ℝ | x < 0} = 0 from hν
  let μ' : Measure ℝ := (μ : Measure ℝ).map ψ
  let ν' : Measure ℝ := (ν : Measure ℝ).map ψ
  have : IsProbabilityMeasure μ' :=
    ⟨by rw [Measure.map_apply hψ_cont.measurable .univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure ν' :=
    ⟨by rw [Measure.map_apply hψ_cont.measurable .univ, preimage_univ, measure_univ]⟩
  have hbound (ρ : ProbabilityMeasure ℝ) (hρ : ∀ᵐ x ∂(ρ : Measure ℝ), 0 ≤ x) (k : ℕ) :
      ∀ᵐ u ∂((ρ : Measure ℝ).map ψ), ‖u ^ k‖ ≤ 1 := by
    rw [ae_map_iff hψ_cont.aemeasurable
      (isClosed_le (continuous_pow k).norm continuous_const).measurableSet]
    filter_upwards [hρ] with x hx
    rw [Real.norm_eq_abs, abs_pow, abs_of_pos (Real.exp_pos _)]
    exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
  have hint_μ' (k : ℕ) : Integrable (fun u : ℝ ↦ u ^ k) μ' :=
    Integrable.of_bound (continuous_pow k).aestronglyMeasurable 1 (hbound μ hμ_ae k)
  have hint_ν' (k : ℕ) : Integrable (fun u : ℝ ↦ u ^ k) ν' :=
    Integrable.of_bound (continuous_pow k).aestronglyMeasurable 1 (hbound ν hν_ae k)
  have hdet : IsMomentDeterminate μ' := by
    refine isMomentDeterminate_of_carleman hint_μ' ?_
    refine Or.inr fun hs ↦ ?_
    have hge1 (n : ℕ) : (1 : ℝ) ≤ (Real.sqrt (∫ u : ℝ, u ^ (2 * (n + 1)) ∂μ')) ^
        (-1 / ((n : ℝ) + 1)) := by
      have hpos_int : 0 < ∫ u : ℝ, u ^ (2 * (n + 1)) ∂μ' := by
        have hpos_ae : ∀ᵐ u ∂μ', 0 < u ^ (2 * (n + 1)) := by
          rw [ae_map_iff hψ_cont.aemeasurable
            (isOpen_lt continuous_const (continuous_pow _)).measurableSet]
          exact .of_forall fun x ↦ pow_pos (Real.exp_pos _) _
        exact (integral_pos_iff_support_of_nonneg (fun u ↦ Even.pow_nonneg (even_two_mul _) u)
          (hint_μ' _)).mpr <| by
          have hsupp : μ' (Function.support fun u : ℝ ↦ u ^ (2 * (n + 1))) = 1 := by
            rw [← measure_univ (μ := μ')]
            refine measure_congr (hpos_ae.mono fun u hu ↦ ?_)
            simp only [Function.mem_support, mem_univ]
            exact iff_true_intro hu.ne'
          rw [hsupp]; exact zero_lt_one
      have hle1 : ∫ u : ℝ, u ^ (2 * (n + 1)) ∂μ' ≤ 1 := by
        calc ∫ u : ℝ, u ^ (2 * (n + 1)) ∂μ'
            ≤ ∫ _ : ℝ, (1 : ℝ) ∂μ' := integral_mono_ae (hint_μ' _) (integrable_const 1)
                ((hbound μ hμ_ae _).mono fun u hu ↦ (le_abs_self _).trans
                  (by simpa [Real.norm_eq_abs] using hu))
          _ = 1 := by simp [integral_const, probReal_univ]
      have hsq_pos : 0 < Real.sqrt (∫ u : ℝ, u ^ (2 * (n + 1)) ∂μ') := Real.sqrt_pos.mpr hpos_int
      have hsq_le1 : Real.sqrt (∫ u : ℝ, u ^ (2 * (n + 1)) ∂μ') ≤ 1 :=
        Real.sqrt_le_one.mpr hle1
      rw [show (-1 : ℝ) / ((n : ℝ) + 1) = -(((n : ℝ) + 1)⁻¹) by ring, Real.rpow_neg hsq_pos.le,
        one_le_inv₀ (Real.rpow_pos_of_pos hsq_pos _)]
      exact Real.rpow_le_one hsq_pos.le hsq_le1 (by positivity)
    have := ge_of_tendsto' hs.tendsto_atTop_zero hge1
    linarith
  have hmom (k : ℕ) : ∫ u : ℝ, u ^ k ∂ν' = ∫ u : ℝ, u ^ k ∂μ' := by
    rw [integral_map hψ_cont.aemeasurable (continuous_pow k).aestronglyMeasurable,
      integral_map hψ_cont.aemeasurable (continuous_pow k).aestronglyMeasurable]
    cases k with
    | zero => simp [probReal_univ]
    | succ j =>
      have hcongr (ρ : ProbabilityMeasure ℝ) (hρ : ∀ᵐ x ∂(ρ : Measure ℝ), 0 ≤ x) :
          ∫ x : ℝ, (ψ x) ^ (j + 1) ∂(ρ : Measure ℝ) =
            ∫ x : ℝ, expBasis j x ∂(ρ : Measure ℝ) := by
        refine integral_congr_ae (hρ.mono fun x hx ↦ ?_)
        dsimp only [ψ]
        rw [expBasis_eq_exp (by linarith), ← Real.exp_nat_mul]; congr 1; ring
      rw [hcongr ν hν_ae, hcongr μ hμ_ae, h j]
  have heq' : ν' = μ' := hdet.2.2.2 ν' inferInstance (by simp) hint_ν' hmom
  have hrec (ρ : Measure ℝ) : (ρ.map ψ).map (fun u ↦ -Real.log u) = ρ := by
    rw [Measure.map_map (by fun_prop) hψ_cont.measurable]
    convert Measure.map_id (μ := ρ) using 2
    ext x; simp [ψ]
  exact ProbabilityMeasure.toMeasure_injective <| by
    rw [← hrec (μ : Measure ℝ), ← hrec (ν : Measure ℝ)]
    exact congrArg (Measure.map fun u ↦ -Real.log u) heq'.symm

/-- On any compact set `S` of `[0, ∞)`-supported probability measures in the Lévy–Prokhorov metric,
controlling finitely many `expBasis` integrals uniformly controls `dist μ ν`. -/
theorem exists_finset_expBasis_bound_levyProkhorov
    {S : Set (LevyProkhorov (ProbabilityMeasure ℝ))} (hS : IsCompact S)
    (hS_supp : ∀ μ ∈ S, (μ.toMeasure : Measure ℝ) (Iio 0) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : ℕ) (η : ℝ), 0 < η ∧ ∀ μ ∈ S, ∀ ν ∈ S,
      (∀ j ≤ J, |∫ x, expBasis j x ∂(μ.toMeasure : Measure ℝ) -
          ∫ x, expBasis j x ∂(ν.toMeasure : Measure ℝ)| ≤ η) →
        dist μ ν ≤ ε := by
  by_contra hno
  push Not at hno
  have hstep (n : ℕ) : ∃ p ∈ S ×ˢ S,
      (∀ j ≤ n, |∫ x, expBasis j x ∂(p.1.toMeasure : Measure ℝ) -
          ∫ x, expBasis j x ∂(p.2.toMeasure : Measure ℝ)| ≤ ((n : ℝ) + 1)⁻¹) ∧
        ε < dist p.1 p.2 := by
    obtain ⟨μ, hμ, ν, hν, hdiff, hgt⟩ := hno n ((n : ℝ) + 1)⁻¹ (by positivity)
    exact ⟨(μ, ν), ⟨hμ, hν⟩, hdiff, hgt⟩
  choose p hpS hpdiff hpgt using hstep
  obtain ⟨⟨μ, ν⟩, ⟨hμS, hνS⟩, φ, hφ_mono, hφ_lim⟩ := (hS.prod hS).tendsto_subseq hpS
  have hμ_lim : Tendsto (fun k ↦ (p (φ k)).1.toMeasure) atTop (𝓝 μ.toMeasure) :=
    (LevyProkhorov.continuous_toMeasure_probabilityMeasure.tendsto μ).comp
      ((continuous_fst.tendsto (μ, ν)).comp hφ_lim)
  have hν_lim : Tendsto (fun k ↦ (p (φ k)).2.toMeasure) atTop (𝓝 ν.toMeasure) :=
    (LevyProkhorov.continuous_toMeasure_probabilityMeasure.tendsto ν).comp
      ((continuous_snd.tendsto (μ, ν)).comp hφ_lim)
  have hdist_lim : Tendsto (fun k ↦ dist (p (φ k)).1 (p (φ k)).2) atTop (𝓝 (dist μ ν)) :=
    (continuous_dist.tendsto (μ, ν)).comp hφ_lim
  have hdist_ge : ε ≤ dist μ ν := ge_of_tendsto' hdist_lim fun k ↦ (hpgt (φ k)).le
  have hint_eq (j : ℕ) :
      ∫ x, expBasis j x ∂(μ.toMeasure : Measure ℝ) =
        ∫ x, expBasis j x ∂(ν.toMeasure : Measure ℝ) := by
    obtain ⟨hcd, ⟨C, hC⟩, -⟩ := isBoundedC2LinearWeighted_expBasis j
    let fj : BoundedContinuousFunction ℝ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (expBasis j) hcd.continuous C
        fun x ↦ by simpa [Real.norm_eq_abs] using hC x
    have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ_lim fj
    have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν_lim fj
    have hdiff_lim : Tendsto (fun k ↦ |∫ x, expBasis j x ∂((p (φ k)).1.toMeasure : Measure ℝ) -
        ∫ x, expBasis j x ∂((p (φ k)).2.toMeasure : Measure ℝ)|) atTop
        (𝓝 |∫ x, expBasis j x ∂(μ.toMeasure : Measure ℝ) -
          ∫ x, expBasis j x ∂(ν.toMeasure : Measure ℝ)|) :=
      (h1.sub h2).abs
    have hinv0 : Tendsto (fun k ↦ ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop))
    have hle0 : |∫ x, expBasis j x ∂(μ.toMeasure : Measure ℝ) -
        ∫ x, expBasis j x ∂(ν.toMeasure : Measure ℝ)| ≤ 0 :=
      le_of_tendsto_of_tendsto hdiff_lim hinv0
        (eventually_atTop.mpr ⟨j, fun k hk ↦ hpdiff (φ k) j (hk.trans (hφ_mono.id_le k))⟩)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
  have hμν : μ = ν := LevyProkhorov.toMeasure_injective
    (eq_of_forall_integral_expBasis_eq (hS_supp μ hμS) (hS_supp ν hνS) hint_eq)
  rw [hμν, dist_self] at hdist_ge
  linarith

end ExpBasis

/-! ### Section 2: Limiting Equation Operator, Divided-Difference Regularity, and Basis Reduction -/

section LimitingEqBasis

/-- Integral representation of the divided difference of any `C¹` function `g`:
`dividedDiff g (deriv g) x y = ∫ θ in (0 : ℝ)..1, deriv g (y + θ * (x - y))`. -/
theorem dividedDiff_eq_integral_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (x y : ℝ) :
    dividedDiff g (deriv g) x y = ∫ θ in (0 : ℝ)..1, deriv g (y + θ * (x - y)) := by
  by_cases hxy : x = y
  · subst hxy
    simp [dividedDiff_self]
  · rw [dividedDiff_of_ne g (deriv g) hxy]
    have hcont : Continuous (fun θ : ℝ ↦ deriv g (y + θ * (x - y)) * (x - y)) :=
      ((hg.continuous_deriv le_rfl).comp
        (continuous_const.add (continuous_id.mul continuous_const))) |>.mul continuous_const
    have hder : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ g (y + s * (x - y)))
          (deriv g (y + θ * (x - y)) * (x - y)) θ := fun θ _ ↦ by
      have hg' : HasDerivAt g (deriv g (y + θ * (x - y))) (y + θ * (x - y)) :=
        (hg.differentiable (by norm_num) _).hasDerivAt
      have hlin : HasDerivAt (fun s : ℝ ↦ y + s * (x - y)) (x - y) θ := by
        simpa using ((hasDerivAt_id' θ).mul_const (x - y)).const_add y
      exact hg'.comp θ hlin
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable 0 1)
    simp only [one_mul, zero_mul, add_zero, add_sub_cancel] at hftc
    rw [intervalIntegral.integral_mul_const] at hftc
    exact (div_eq_iff (sub_ne_zero.mpr hxy)).mpr hftc.symm

/-- For `g ∈ C¹(ℝ)`, the divided difference `(x, y) ↦ dividedDiff g (deriv g) x y` is continuous
on `ℝ × ℝ`. -/
theorem continuous_dividedDiff_of_contDiff {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    Continuous (fun p : ℝ × ℝ ↦ dividedDiff g (deriv g) p.1 p.2) := by
  have hfun : (fun p : ℝ × ℝ ↦ dividedDiff g (deriv g) p.1 p.2) =
      fun p : ℝ × ℝ ↦ ∫ θ in (0 : ℝ)..1, deriv g (p.2 + θ * (p.1 - p.2)) :=
    funext fun p ↦ dividedDiff_eq_integral_deriv hg p.1 p.2
  rw [hfun]
  have hjoint : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ deriv g (q.1.2 + q.2 * (q.1.1 - q.1.2))) :=
    (hg.continuous_deriv le_rfl).comp
      ((continuous_snd.comp continuous_fst).add
        (continuous_snd.mul ((continuous_fst.comp continuous_fst).sub
          (continuous_snd.comp continuous_fst))))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 1

/-- Uniform bound on `dividedDiff g (deriv g)` from a uniform bound on `deriv g`. -/
theorem abs_dividedDiff_le {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {M : ℝ}
    (hbdd : ∀ u, |deriv g u| ≤ M) (x y : ℝ) :
    |dividedDiff g (deriv g) x y| ≤ M := by
  rw [dividedDiff_eq_integral_deriv hg x y]
  have hcont : Continuous (fun θ : ℝ ↦ deriv g (y + θ * (x - y))) :=
    (hg.continuous_deriv le_rfl).comp (continuous_const.add (continuous_id.mul continuous_const))
  calc |∫ θ in (0 : ℝ)..1, deriv g (y + θ * (x - y))|
      ≤ ∫ θ in (0 : ℝ)..1, |deriv g (y + θ * (x - y))| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _ in (0 : ℝ)..1, M :=
          intervalIntegral.integral_mono_on zero_le_one (hcont.abs.intervalIntegrable 0 1)
            intervalIntegrable_const fun θ _ ↦ hbdd _
    _ = M := by simp

/-- On `[0, ∞) × [0, ∞)`, `|dividedDiff g (deriv g) x y| ≤ M` requires only a bound on `[0, ∞)`. -/
theorem abs_dividedDiff_le_of_nonneg {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {M : ℝ}
    (hbdd : ∀ u, 0 ≤ u → |deriv g u| ≤ M) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |dividedDiff g (deriv g) x y| ≤ M := by
  rw [dividedDiff_eq_integral_deriv hg x y]
  have hcont : Continuous (fun θ : ℝ ↦ deriv g (y + θ * (x - y))) :=
    (hg.continuous_deriv le_rfl).comp (continuous_const.add (continuous_id.mul continuous_const))
  calc |∫ θ in (0 : ℝ)..1, deriv g (y + θ * (x - y))|
      ≤ ∫ θ in (0 : ℝ)..1, |deriv g (y + θ * (x - y))| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _ in (0 : ℝ)..1, M :=
          intervalIntegral.integral_mono_on zero_le_one (hcont.abs.intervalIntegrable 0 1)
            intervalIntegrable_const fun θ hθ ↦ hbdd _ (by nlinarith [hθ.1, hθ.2])
    _ = M := by simp

theorem contDiff_mul_deriv_of_isBoundedC2LinearWeighted {f : ℝ → ℝ}
    (hf : IsBoundedC2LinearWeighted f) : ContDiff ℝ 1 (fun u : ℝ ↦ u * deriv f u) :=
  contDiff_id.mul (hf.1 : ContDiff ℝ ((1 : ℕ) + 1) f).deriv'

theorem deriv_mul_deriv_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (u : ℝ) :
    deriv (fun v : ℝ ↦ v * deriv f v) u = u * deriv (deriv f) u + deriv f u := by
  have hd1 : HasDerivAt (deriv f) (deriv (deriv f) u) u :=
    (((hf : ContDiff ℝ ((1 : ℕ) + 1) f).deriv' (n := 1)).differentiable one_ne_zero u).hasDerivAt
  have h := ((hasDerivAt_id' u).fun_mul hd1).deriv
  simpa [add_comm] using h

/-- Instantaneous generator-interaction operator appearing in the high-temperature β-Laguerre
limiting integro-differential equation (Equation (5)). -/
def limitingEqOperator (α c : ℝ) (ν : ProbabilityMeasure ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ x, (α * deriv f x - x * deriv f x + x * deriv (deriv f) x) ∂(ν : Measure ℝ)) +
    c * ∫ x, ∫ y, dividedDiff (fun u ↦ u * deriv f u)
      (fun u ↦ u * deriv (deriv f) u + deriv f u) x y
      ∂(ν : Measure ℝ) ∂(ν : Measure ℝ)

theorem limitingEqOperator_def (α c : ℝ) (ν : ProbabilityMeasure ℝ) (f : ℝ → ℝ) :
    limitingEqOperator α c ν f =
      (∫ x, (α * deriv f x - x * deriv f x + x * deriv (deriv f) x) ∂(ν : Measure ℝ)) +
        c * ∫ x, ∫ y, dividedDiff (fun u ↦ u * deriv f u)
          (fun u ↦ u * deriv (deriv f) u + deriv f u) x y
          ∂(ν : Measure ℝ) ∂(ν : Measure ℝ) := rfl

/-- Time-integrated residual of the limiting integro-differential equation on `[0, t]`. -/
def limitingEqResidual (α c : ℝ) (μ : ℝ → ProbabilityMeasure ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x, f x ∂(μ t : Measure ℝ)) - (∫ x, f x ∂(μ 0 : Measure ℝ)) -
    ∫ s in (0 : ℝ)..t, limitingEqOperator α c (μ s) f

theorem limitingEqResidual_def (α c : ℝ) (μ : ℝ → ProbabilityMeasure ℝ) (f : ℝ → ℝ) (t : ℝ) :
    limitingEqResidual α c μ f t =
      (∫ x, f x ∂(μ t : Measure ℝ)) - (∫ x, f x ∂(μ 0 : Measure ℝ)) -
        ∫ s in (0 : ℝ)..t, limitingEqOperator α c (μ s) f := rfl

/-- Clamped curve `ℝ → ProbabilityMeasure ℝ` associated to a continuous path
`μ ∈ C(Set.Icc (0 : ℝ) T, LevyProkhorov (ProbabilityMeasure ℝ))`. -/
def lpPathToCurve {T : ℝ} (hT : 0 ≤ T)
    (μ : C(Set.Icc (0 : ℝ) T, LevyProkhorov (ProbabilityMeasure ℝ))) (t : ℝ) :
    ProbabilityMeasure ℝ :=
  (μ ⟨max 0 (min t T), ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩⟩).toMeasure

theorem lpPathToCurve_def {T : ℝ} (hT : 0 ≤ T)
    (μ : C(Set.Icc (0 : ℝ) T, LevyProkhorov (ProbabilityMeasure ℝ))) (t : ℝ) :
    lpPathToCurve hT μ t =
      (μ ⟨max 0 (min t T), ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩⟩).toMeasure := rfl

theorem lpPathToCurve_apply_of_mem {T : ℝ} (hT : 0 ≤ T)
    (μ : C(Set.Icc (0 : ℝ) T, LevyProkhorov (ProbabilityMeasure ℝ)))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    lpPathToCurve hT μ t = (μ ⟨t, ht⟩).toMeasure := by
  dsimp only [lpPathToCurve]
  have hmin : min t T = t := min_eq_left ht.2
  simp [hmin, ht.1]

theorem continuous_lpPathToCurve {T : ℝ} (hT : 0 ≤ T)
    (μ : C(Set.Icc (0 : ℝ) T, LevyProkhorov (ProbabilityMeasure ℝ))) :
    Continuous (lpPathToCurve hT μ) :=
  LevyProkhorov.continuous_toMeasure_probabilityMeasure.comp
    (μ.continuous.comp (Continuous.subtype_mk
      (continuous_const.max (continuous_id.min continuous_const)) _))

/-- Continuity and uniform boundedness of `ν ↦ limitingEqOperator α c ν f` on
`ProbabilityMeasure ℝ` for every `f ∈ IsBoundedC2LinearWeighted`. -/
theorem continuous_and_bdd_limitingEqOperator (α c : ℝ) {f : ℝ → ℝ}
    (hf : IsBoundedC2LinearWeighted f) :
    Continuous (fun ν : ProbabilityMeasure ℝ ↦ limitingEqOperator α c ν f) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ ν : ProbabilityMeasure ℝ, |limitingEqOperator α c ν f| ≤ M := by
  rcases hf with ⟨hcd, -, ⟨C1, hC1⟩, -, ⟨Cx1, hCx1⟩, ⟨Cx2, hCx2⟩⟩
  have hC1_nn : 0 ≤ C1 := (abs_nonneg _).trans (hC1 0)
  have hCx1_nn : 0 ≤ Cx1 := (abs_nonneg _).trans (hCx1 0)
  have hCx2_nn : 0 ≤ Cx2 := (abs_nonneg _).trans (hCx2 0)
  have hdf_cont : Continuous (deriv f) := hcd.continuous_deriv (by norm_num)
  have hddf_cont : Continuous (deriv (deriv f)) :=
    ((hcd : ContDiff ℝ ((1 : ℕ) + 1) f).deriv').continuous_deriv le_rfl
  let linFun : ℝ → ℝ := fun x ↦ α * deriv f x - x * deriv f x + x * deriv (deriv f) x
  have hlin_cont : Continuous linFun :=
    ((continuous_const.mul hdf_cont).sub (continuous_id.mul hdf_cont)).add
      (continuous_id.mul hddf_cont)
  let Mlin : ℝ := |α| * C1 + Cx1 + Cx2
  have hlin_bdd : ∀ x, |linFun x| ≤ Mlin := fun x ↦ by
    dsimp only [linFun, Mlin]
    calc |α * deriv f x - x * deriv f x + x * deriv (deriv f) x|
        ≤ |α * deriv f x - x * deriv f x| + |x * deriv (deriv f) x| := abs_add_le _ _
      _ ≤ (|α * deriv f x| + |x * deriv f x|) + |x * deriv (deriv f) x| := by
            gcongr; exact abs_sub _ _
      _ ≤ |α| * C1 + Cx1 + Cx2 := by
            rw [abs_mul]; gcongr <;> [exact hC1 x; exact hCx1 x; exact hCx2 x]
  let linBCF : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup linFun hlin_cont Mlin
      fun x ↦ by simpa [Real.norm_eq_abs] using hlin_bdd x
  have hlin_int_cont : Continuous (fun ν : ProbabilityMeasure ℝ ↦ ∫ x, linFun x ∂(ν : Measure ℝ)) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction linBCF
  have hg_cd : ContDiff ℝ 1 (fun u : ℝ ↦ u * deriv f u) :=
    contDiff_id.mul (hcd : ContDiff ℝ ((1 : ℕ) + 1) f).deriv'
  have hg_deriv : deriv (fun u : ℝ ↦ u * deriv f u) =
      fun u : ℝ ↦ u * deriv (deriv f) u + deriv f u :=
    funext (deriv_mul_deriv_of_contDiff hcd)
  let ker : ℝ × ℝ → ℝ := fun p ↦ dividedDiff (fun u ↦ u * deriv f u)
    (fun u ↦ u * deriv (deriv f) u + deriv f u) p.1 p.2
  have hker_cont : Continuous ker := by
    have : ker = fun p : ℝ × ℝ ↦ dividedDiff (fun u ↦ u * deriv f u)
        (deriv fun u ↦ u * deriv f u) p.1 p.2 := by rw [hg_deriv]
    rw [this]; exact continuous_dividedDiff_of_contDiff hg_cd
  let Mker : ℝ := Cx2 + C1
  have hker_bdd : ∀ p : ℝ × ℝ, |ker p| ≤ Mker := fun p ↦ by
    dsimp only [ker]
    rw [← hg_deriv]
    exact abs_dividedDiff_le hg_cd (fun u ↦ by
      rw [hg_deriv]; exact (abs_add_le _ _).trans (add_le_add (hCx2 u) (hC1 u))) p.1 p.2
  let kerBCF : BoundedContinuousFunction (ℝ × ℝ) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup ker hker_cont Mker
      fun p ↦ by simpa [Real.norm_eq_abs] using hker_bdd p
  have hker_prod_eq (ν : ProbabilityMeasure ℝ) :
      ∫ x, ∫ y, ker (x, y) ∂(ν : Measure ℝ) ∂(ν : Measure ℝ) =
        ∫ p, kerBCF p ∂((ν.prod ν : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) := by
    rw [ProbabilityMeasure.toMeasure_prod]
    exact (integral_prod kerBCF (kerBCF.integrable _)).symm
  have hker_int_cont : Continuous (fun ν : ProbabilityMeasure ℝ ↦
      ∫ x, ∫ y, ker (x, y) ∂(ν : Measure ℝ) ∂(ν : Measure ℝ)) := by
    simp_rw [hker_prod_eq]
    exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction kerBCF).comp
      (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id))
  refine ⟨hlin_int_cont.add (continuous_const.mul hker_int_cont),
    Mlin + |c| * Mker, by positivity, fun ν ↦ ?_⟩
  dsimp only [limitingEqOperator]
  have h1 : |∫ x, linFun x ∂(ν : Measure ℝ)| ≤ Mlin := by
    calc |∫ x, linFun x ∂(ν : Measure ℝ)|
        ≤ ∫ x, |linFun x| ∂(ν : Measure ℝ) := abs_integral_le_integral_abs
      _ ≤ ∫ _ : ℝ, Mlin ∂(ν : Measure ℝ) :=
            integral_mono (linBCF.integrable _).abs (integrable_const Mlin) hlin_bdd
      _ = Mlin := by simp [integral_const, probReal_univ]
  have h2 : |∫ x, ∫ y, ker (x, y) ∂(ν : Measure ℝ) ∂(ν : Measure ℝ)| ≤ Mker := by
    rw [hker_prod_eq]
    calc |∫ p, kerBCF p ∂((ν.prod ν : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ))|
        ≤ ∫ p, |kerBCF p| ∂((ν.prod ν : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _ : ℝ × ℝ, Mker ∂((ν.prod ν : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) :=
            integral_mono (kerBCF.integrable _).abs (integrable_const Mker) hker_bdd
      _ = Mker := by simp [integral_const, probReal_univ]
  calc |(∫ x, linFun x ∂(ν : Measure ℝ)) + c * ∫ x, ∫ y, ker (x, y) ∂(ν : Measure ℝ)
          ∂(ν : Measure ℝ)|
      ≤ |∫ x, linFun x ∂(ν : Measure ℝ)| + |c| * |∫ x, ∫ y, ker (x, y) ∂(ν : Measure ℝ)
          ∂(ν : Measure ℝ)| := by rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ Mlin + |c| * Mker := by gcongr

private lemma limitingEqOperator_split {α c T : ℝ} {μ : ℝ → ProbabilityMeasure ℝ}
    (hcont : ContinuousOn μ (Icc 0 T)) {f : ℝ → ℝ} (hf : IsBoundedC2LinearWeighted f)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ s in (0 : ℝ)..t, limitingEqOperator α c (μ s) f =
      (∫ s in (0 : ℝ)..t, ∫ x, (α * deriv f x - x * deriv f x + x * deriv (deriv f) x)
        ∂(μ s : Measure ℝ)) +
      c * ∫ s in (0 : ℝ)..t, ∫ x, ∫ y, dividedDiff (fun u ↦ u * deriv f u)
        (fun u ↦ u * deriv (deriv f) u + deriv f u) x y
        ∂(μ s : Measure ℝ) ∂(μ s : Measure ℝ) := by
  have hlin_c : ContinuousOn (fun s ↦ ∫ x, (α * deriv f x - x * deriv f x +
      x * deriv (deriv f) x) ∂(μ s : Measure ℝ)) (Icc 0 T) :=
    ((continuous_and_bdd_limitingEqOperator α 0 hf).1.comp_continuousOn hcont).congr fun _ _ ↦ by
      simp [limitingEqOperator_def]
  have hker_c : ContinuousOn (fun s ↦ ∫ x, ∫ y, dividedDiff (fun u ↦ u * deriv f u)
      (fun u ↦ u * deriv (deriv f) u + deriv f u) x y
      ∂(μ s : Measure ℝ) ∂(μ s : Measure ℝ)) (Icc 0 T) := by
    have h1 := (continuous_and_bdd_limitingEqOperator 0 1 hf).1.comp_continuousOn hcont
    have h0 := (continuous_and_bdd_limitingEqOperator 0 0 hf).1.comp_continuousOn hcont
    exact (h1.sub h0).congr fun s _ ↦ by simp [limitingEqOperator_def]
  have hsub : Set.uIcc 0 t ⊆ Icc 0 T := by
    rw [Set.uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  simp_rw [limitingEqOperator_def]
  rw [intervalIntegral.integral_add (hlin_c.mono hsub).intervalIntegrable
    ((hker_c.mono hsub).intervalIntegrable.const_mul c), intervalIntegral.integral_const_mul]

/-- Equivalence between `SatisfiesBetaLaguerreLimitingEq` and vanishing of `limitingEqResidual`. -/
theorem satisfiesBetaLaguerreLimitingEq_iff_residual {α c T : ℝ}
    {μ : ℝ → ProbabilityMeasure ℝ} :
    SatisfiesBetaLaguerreLimitingEq α c T μ ↔
      ContinuousOn μ (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, (μ t : Measure ℝ) (Iio 0) = 0) ∧
        ∀ f : ℝ → ℝ, IsBoundedC2LinearWeighted f → ∀ t ∈ Icc 0 T,
          limitingEqResidual α c μ f t = 0 := by
  constructor
  · rintro ⟨hcont, hsupp, heq⟩
    refine ⟨hcont, hsupp, fun f hf t ht ↦ ?_⟩
    rw [limitingEqResidual_def, limitingEqOperator_split hcont hf ht, heq f hf t ht]; ring
  · rintro ⟨hcont, hsupp, hres⟩
    refine ⟨hcont, hsupp, fun f hf t ht ↦ ?_⟩
    have h0 := hres f hf t ht
    rw [limitingEqResidual_def, limitingEqOperator_split hcont hf ht] at h0
    linarith

/-- Continuity in time `t ∈ [0, T]` of `limitingEqResidual α c μ f t`. -/
theorem continuousOn_limitingEqResidual_time {α c T : ℝ} {μ : ℝ → ProbabilityMeasure ℝ}
    (hcont : ContinuousOn μ (Icc 0 T)) {f : ℝ → ℝ} (hf : IsBoundedC2LinearWeighted f) :
    ContinuousOn (fun t ↦ limitingEqResidual α c μ f t) (Icc 0 T) := by
  have hf' := hf
  rcases hf with ⟨hcd, ⟨C0, hC0⟩, -⟩
  let fBCF : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup f hcd.continuous C0
      fun x ↦ by simpa [Real.norm_eq_abs] using hC0 x
  have hf_cont : ContinuousOn (fun t ↦ ∫ x, f x ∂(μ t : Measure ℝ)) (Icc 0 T) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction fBCF).comp_continuousOn hcont
  have hop_cont : ContinuousOn (fun s ↦ limitingEqOperator α c (μ s) f) (Icc 0 T) :=
    (continuous_and_bdd_limitingEqOperator α c hf').1.comp_continuousOn hcont
  have hint_cont : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, limitingEqOperator α c (μ s) f)
      (Icc 0 T) := by
    intro t ht
    have hti : IntervalIntegrable (fun s ↦ limitingEqOperator α c (μ s) f) volume 0 t :=
      (hop_cont.mono
        (by rw [Set.uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
    obtain ⟨M, _, hM⟩ := (continuous_and_bdd_limitingEqOperator α c hf').2
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / (M + 1), div_pos hε (by linarith), fun u hu hdist ↦ ?_⟩
    have htu : IntervalIntegrable (fun s ↦ limitingEqOperator α c (μ s) f) volume t u :=
      (hop_cont.mono (Set.uIcc_subset_Icc ht hu)).intervalIntegrable
    rw [Real.dist_eq, ← intervalIntegral.integral_add_adjacent_intervals hti htu,
      add_sub_cancel_left]
    have hle : |∫ s in t..u, limitingEqOperator α c (μ s) f| ≤ M * |u - t| := by
      simpa [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun s ↦ limitingEqOperator α c (μ s) f) (a := t) (b := u) (C := M)
          fun s _ ↦ by simpa [Real.norm_eq_abs] using hM (μ s)
    have hdist' : |u - t| < ε / (M + 1) := by simpa [Real.dist_eq] using hdist
    calc |∫ s in t..u, limitingEqOperator α c (μ s) f|
        ≤ M * |u - t| := hle
      _ ≤ (M + 1) * |u - t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hdist' (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  exact (hf_cont.sub continuousOn_const).sub hint_cont

/-- Continuity of `μ ↦ limitingEqResidual α c (lpPathToCurve hT μ) f t` on the path space
`C(Set.Icc (0 : ℝ) T, LevyProkhorov (ProbabilityMeasure ℝ))`. -/
theorem continuous_limitingEqResidual_path {α c T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : IsBoundedC2LinearWeighted f) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Continuous (fun μ : C(Set.Icc (0 : ℝ) T, LevyProkhorov (ProbabilityMeasure ℝ)) ↦
      limitingEqResidual α c (lpPathToCurve hT μ) f t) := by
  have hf' := hf
  rcases hf with ⟨hcd, ⟨C0, hC0⟩, -⟩
  let fBCF : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup f hcd.continuous C0
      fun x ↦ by simpa [Real.norm_eq_abs] using hC0 x
  have hev_cont (u : ℝ) (hu : u ∈ Icc 0 T) :
      Continuous (fun μ : C(Set.Icc (0 : ℝ) T, LevyProkhorov (ProbabilityMeasure ℝ)) ↦
        lpPathToCurve hT μ u) := by
    have : (fun μ : C(Set.Icc (0 : ℝ) T, LevyProkhorov (ProbabilityMeasure ℝ)) ↦
        lpPathToCurve hT μ u) = fun μ ↦ (μ ⟨u, hu⟩).toMeasure :=
      funext fun μ ↦ lpPathToCurve_apply_of_mem hT μ hu
    rw [this]
    exact LevyProkhorov.continuous_toMeasure_probabilityMeasure.comp (continuous_eval_const _)
  have hft : Continuous (fun μ : C(Set.Icc (0 : ℝ) T, LevyProkhorov (ProbabilityMeasure ℝ)) ↦
      ∫ x, f x ∂(lpPathToCurve hT μ t : Measure ℝ)) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction fBCF).comp (hev_cont t ht)
  have hf0 : Continuous (fun μ : C(Set.Icc (0 : ℝ) T, LevyProkhorov (ProbabilityMeasure ℝ)) ↦
      ∫ x, f x ∂(lpPathToCurve hT μ 0 : Measure ℝ)) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction fBCF).comp
      (hev_cont 0 ⟨le_rfl, hT⟩)
  obtain ⟨hop_cont, -⟩ := continuous_and_bdd_limitingEqOperator α c hf'
  have hint_cont : Continuous (fun μ : C(Set.Icc (0 : ℝ) T, LevyProkhorov (ProbabilityMeasure ℝ)) ↦
      ∫ s in (0 : ℝ)..t, limitingEqOperator α c (lpPathToCurve hT μ s) f) := by
    have hjoint : Continuous
        (fun p : C(Set.Icc (0 : ℝ) T, LevyProkhorov (ProbabilityMeasure ℝ)) × ℝ ↦
          limitingEqOperator α c (lpPathToCurve hT p.1 p.2) f) :=
      hop_cont.comp (LevyProkhorov.continuous_toMeasure_probabilityMeasure.comp
        (continuous_eval.comp (continuous_fst.prodMk
          (Continuous.subtype_mk (continuous_const.max (continuous_snd.min continuous_const)) _))))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 t
  exact (hft.sub hf0).sub hint_cont

end LimitingEqBasis

end Papers.arxiv_2004_14613
