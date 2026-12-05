module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahil Gehlawat, Kaushal Verma, "On
   Grauert’s examples of complete Kähler metrics", arXiv:2007.09491,
   https://arxiv.org/abs/2007.09491, DOI: https://doi.org/10.1090/proc/15795. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.LienardCenter.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Auxiliary One-Variable Functions for the Grauert Metric

This module defines and analyzes the one-variable real analytic functions `u`, `v`, `U`, and
`η` appearing in the construction and curvature analysis of the Grauert metric on `ℂⁿ \ {0}`,
following Gehlawat–Verma (arXiv:2007.09491v2).

Specifically, for `t > 0`:
- `grauertU t = (t - 1) / (t * log t)` (with removable singularity `grauertU 1 = 1`),
- `grauertV t = ∫ τ in 0..t, τ * (grauertU τ) ^ 2`,
- `grauertUInt t = ∫ τ in 1..t, grauertV τ / τ` (the repaired antiderivative, since
  `τ ↦ grauertV τ / τ` is non-integrable near `0`, proved in `not_integrableOn_grauertV_div_self`),
- `grauertEta t = t ^ 2 * (grauertU t) ^ 2 - grauertV t`.

All results are proved under standard Lean axioms.
-/

open MeasureTheory Filter Topology Set

namespace Papers.arxiv_2007_09491

@[expose] public section

/-! ### Core Definitions -/

/-- The auxiliary real analytic function `u(t) = (t - 1) / (t * log t)` on `(0, ∞)`, extended
continuously across `t = 1` by `u(1) = 1`. -/
noncomputable def grauertU (t : ℝ) : ℝ :=
  if t = 1 then 1 else (t - 1) / (t * Real.log t)

/-- Unfolding identity for `grauertU`. -/
theorem grauertU_def :
    grauertU = fun t : ℝ ↦ if t = 1 then 1 else (t - 1) / (t * Real.log t) := by rfl

/-- Value of `grauertU` at `t = 1`. -/
@[simp]
theorem grauertU_one : grauertU 1 = 1 := by
  simp [grauertU_def]

/-- Explicit formula for `grauertU` away from `t = 1`. -/
theorem grauertU_of_ne_one {t : ℝ} (h1 : t ≠ 1) :
    grauertU t = (t - 1) / (t * Real.log t) := by
  simp [grauertU_def, h1]

/-- Exponential-coordinate representation of `grauertU`. -/
theorem grauertU_exp (x : ℝ) :
    grauertU (Real.exp x) = if x = 0 then 1 else (1 - Real.exp (-x)) / x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have h1 : Real.exp x ≠ 1 := by simpa using hx
    rw [grauertU_of_ne_one h1, ite_eq_right_iff.mpr (fun h ↦ False.elim (hx h)), Real.log_exp]
    have hexp : Real.exp x ≠ 0 := Real.exp_ne_zero x
    have hmul : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    field_simp [hexp, hx]
    linarith [hmul]

/-- The integral function `v(t) = ∫ τ in 0..t, τ * u(τ)^2`. -/
noncomputable def grauertV (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, τ * (grauertU τ) ^ 2

/-- Unfolding identity for `grauertV`. -/
theorem grauertV_def :
    grauertV = fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, τ * (grauertU τ) ^ 2 := by rfl

/-- Set-integral representation of `grauertV` on `[0, ∞)`. -/
theorem grauertV_eq_setIntegral {t : ℝ} (ht : 0 ≤ t) :
    grauertV t = ∫ τ in Ioc 0 t, τ * (grauertU τ) ^ 2 := by
  rw [grauertV_def]
  exact intervalIntegral.integral_of_le ht

/-- Repaired antiderivative `U(t) = ∫ τ in 1..t, v(τ) / τ` of `v(t) / t` on `(0, ∞)`.
Using lower limit `1` avoids the divergence of `∫ τ in 0..t, v(τ) / τ` near `0`. -/
noncomputable def grauertUInt (t : ℝ) : ℝ :=
  ∫ τ in (1 : ℝ)..t, grauertV τ / τ

/-- Unfolding identity for `grauertUInt`. -/
theorem grauertUInt_def :
    grauertUInt = fun t : ℝ ↦ ∫ τ in (1 : ℝ)..t, grauertV τ / τ := by rfl

/-- Value of `grauertUInt` at `t = 1`. -/
@[simp]
theorem grauertUInt_one : grauertUInt 1 = 0 := by
  simp [grauertUInt_def]

/-- The auxiliary function `η(t) = t^2 * u(t)^2 - v(t)` governing the curvature sign near
infinity. -/
noncomputable def grauertEta (t : ℝ) : ℝ :=
  t ^ 2 * (grauertU t) ^ 2 - grauertV t

/-- Unfolding identity for `grauertEta`. -/
theorem grauertEta_def :
    grauertEta = fun t : ℝ ↦ t ^ 2 * (grauertU t) ^ 2 - grauertV t := by rfl

/-! ### Positivity, Real Analyticity, Integral Representation, and Derivatives of `grauertU` -/

/-- `grauertU` is strictly positive on `(0, ∞)`. -/
theorem grauertU_pos {t : ℝ} (ht : 0 < t) : 0 < grauertU t := by
  rcases lt_trichotomy t 1 with hlt | rfl | hgt
  · rw [grauertU_of_ne_one (ne_of_lt hlt)]
    have hlog : Real.log t < 0 := Real.log_neg ht hlt
    exact div_pos_of_neg_of_neg (by linarith) (mul_neg_of_pos_of_neg ht hlog)
  · simp
  · rw [grauertU_of_ne_one (ne_of_gt hgt)]
    have hlog : 0 < Real.log t := Real.log_pos hgt
    exact div_pos (by linarith) (mul_pos ht hlog)

private lemma grauertU_eq_dslope {t : ℝ} (ht : 0 < t) :
    grauertU t = dslope (fun x : ℝ ↦ 1 - Real.exp (-x)) 0 (Real.log t) := by
  have hderiv : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) 1 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-1) 0 := by
      simpa using (hasDerivAt_neg (0 : ℝ)).exp
    simpa using h1.const_sub 1
  by_cases h1 : t = 1
  · subst h1
    simp [dslope_same, hderiv.deriv]
  · have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ht h1
    rw [grauertU_of_ne_one h1, dslope_of_ne _ hlog, slope_def_field]
    simp only [neg_zero, Real.exp_zero, sub_self, sub_zero, Real.exp_neg, Real.exp_log ht]
    field_simp [ne_of_gt ht, hlog]

/-- `grauertU` is real analytic on `(0, ∞)`. -/
theorem analyticOnNhd_grauertU : AnalyticOnNhd ℝ grauertU (Ioi 0) := by
  have hf : AnalyticOnNhd ℝ (fun x : ℝ ↦ 1 - Real.exp (-x)) univ := fun _ _ ↦
    analyticAt_const.sub analyticAt_id.neg.rexp'
  have hd : AnalyticOnNhd ℝ (dslope (fun x : ℝ ↦ 1 - Real.exp (-x)) 0) univ := hf.dslope 0
  intro t ht
  have hcomp : AnalyticAt ℝ
      (fun s ↦ dslope (fun x : ℝ ↦ 1 - Real.exp (-x)) 0 (Real.log s)) t :=
    (hd (Real.log t) (mem_univ _)).comp (analyticAt_log ht)
  refine hcomp.congr ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
  exact (grauertU_eq_dslope hs).symm

/-- `grauertU` is smooth (indeed real analytic) on `(0, ∞)`. -/
theorem contDiffOn_grauertU : ContDiffOn ℝ ⊤ grauertU (Ioi 0) :=
  analyticOnNhd_grauertU.contDiffOn isOpen_Ioi.uniqueDiffOn

/-- `grauertU` is continuous on `(0, ∞)`. -/
theorem continuousOn_grauertU : ContinuousOn grauertU (Ioi 0) :=
  analyticOnNhd_grauertU.continuousOn

/-- Integral representation `u(t) = ∫ s in 0..1, t^(-s)` for `t > 0`. -/
theorem grauertU_eq_integral {t : ℝ} (ht : 0 < t) :
    grauertU t = ∫ s in (0 : ℝ)..1, t ^ (-s) := by
  by_cases h1 : t = 1
  · subst h1; simp
  · have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ht h1
    have hfun : ∀ s : ℝ, t ^ (-s) = Real.exp (-(Real.log t) * s) := fun s ↦ by
      rw [Real.rpow_def_of_pos ht]; ring_nf
    simp_rw [hfun]
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun r ↦ Real.exp (-(Real.log t) * r) / (-(Real.log t)))
          (Real.exp (-(Real.log t) * s)) s := fun s _ ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ -(Real.log t) * r) (-(Real.log t)) s := by
        simpa using (hasDerivAt_id s).const_mul (-(Real.log t))
      refine (hlin.exp.div_const (-(Real.log t))).congr_deriv ?_
      field_simp [hlog]
    have hint : IntervalIntegrable (fun s ↦ Real.exp (-(Real.log t) * s)) volume 0 1 :=
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, grauertU_of_ne_one h1]
    simp only [mul_one, mul_zero, Real.exp_zero, Real.exp_neg, Real.exp_log ht]
    field_simp [ne_of_gt ht, hlog]
    ring

private lemma hasDerivAt_integral_rpow_weight (k : ℕ) (w : ℝ → ℝ)
    (hw : ContinuousOn w (Icc 0 1)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..1, w s * x ^ (-s - (k : ℝ)))
      (∫ s in (0 : ℝ)..1, w s * ((-s - (k : ℝ)) * t ^ (-s - (k : ℝ) - 1))) t := by
  let a : ℝ := t / 2
  have ha0 : 0 < a := half_pos ht
  have hat : a < t := half_lt_self ht
  have hs_nhds : Ioo a (t + 1) ∈ 𝓝 t := Ioo_mem_nhds hat (by linarith)
  have hC : ∃ M : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, |w s| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hw.abs).isBounded.subset_closedBall 0
    refine ⟨M, fun s hs ↦ ?_⟩
    have hmem : |w s| ∈ Metric.closedBall (0 : ℝ) M := hM ⟨s, hs, rfl⟩
    simpa [Real.dist_eq, abs_of_nonneg (abs_nonneg _)] using hmem
  obtain ⟨M, hM⟩ := hC
  let B : ℝ := max M 0 * (1 + (k : ℝ)) * (a ^ (-(1 : ℝ) - (k : ℝ) - 1) +
    (t + 1) ^ (-(1 : ℝ) - (k : ℝ) - 1) + 1)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (F := fun x s ↦ w s * x ^ (-s - (k : ℝ)))
    (F' := fun x s ↦ w s * ((-s - (k : ℝ)) * x ^ (-s - (k : ℝ) - 1)))
    (bound := fun _ ↦ B) hs_nhds
  have hF_meas : ∀ᶠ x in 𝓝 t,
      AEStronglyMeasurable (fun s ↦ w s * x ^ (-s - (k : ℝ))) (volume.restrict (Ioc 0 1)) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
    refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc)
    refine (hw.mono Ioc_subset_Icc_self).mul ?_
    exact ContinuousOn.rpow continuousOn_const (by fun_prop) (fun _ _ ↦ Or.inl (ne_of_gt hx))
  have hF_int : Integrable (fun s ↦ w s * t ^ (-s - (k : ℝ))) (volume.restrict (Ioc 0 1)) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact hw.mul
      (ContinuousOn.rpow continuousOn_const (by fun_prop) (fun _ _ ↦ Or.inl (ne_of_gt ht)))
  have hF'_meas : AEStronglyMeasurable
      (fun s ↦ w s * ((-s - (k : ℝ)) * t ^ (-s - (k : ℝ) - 1))) (volume.restrict (Ioc 0 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine (hw.mono Ioc_subset_Icc_self).mul
      ((by fun_prop : ContinuousOn (fun s : ℝ ↦ -s - k) _).mul ?_)
    exact ContinuousOn.rpow continuousOn_const (by fun_prop) (fun _ _ ↦ Or.inl (ne_of_gt ht))
  have hbound : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) 1)), ∀ x ∈ Ioo a (t + 1),
      ‖w s * ((-s - (k : ℝ)) * x ^ (-s - (k : ℝ) - 1))‖ ≤ B := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs x hx ↦ ?_
    have hs0 : 0 ≤ s := le_of_lt hs.1
    have hs1 : s ≤ 1 := hs.2
    have hx0 : 0 < x := lt_trans ha0 hx.1
    have hws : |w s| ≤ max M 0 := le_trans (hM s ⟨hs0, hs1⟩) (le_max_left _ _)
    have hcoeff : |-s - (k : ℝ)| ≤ 1 + (k : ℝ) := by
      rw [show -s - (k : ℝ) = -(s + (k : ℝ)) by ring, abs_neg,
        abs_of_nonneg (by positivity)]
      linarith
    have hexp_le : x ^ (-s - (k : ℝ) - 1) ≤ a ^ (-(1 : ℝ) - (k : ℝ) - 1) +
        (t + 1) ^ (-(1 : ℝ) - (k : ℝ) - 1) + 1 := by
      have hexp_neg : -s - (k : ℝ) - 1 ≤ 0 := by linarith
      have h1 : x ^ (-s - (k : ℝ) - 1) ≤ a ^ (-s - (k : ℝ) - 1) :=
        Real.rpow_le_rpow_of_nonpos ha0 (le_of_lt hx.1) hexp_neg
      by_cases ha1 : a ≤ 1
      · have h2 : a ^ (-s - (k : ℝ) - 1) ≤ a ^ (-(1 : ℝ) - (k : ℝ) - 1) :=
          Real.rpow_le_rpow_of_exponent_ge ha0 ha1 (by linarith)
        have hpos : 0 ≤ (t + 1) ^ (-(1 : ℝ) - (k : ℝ) - 1) := by positivity
        linarith
      · push Not at ha1
        have h2 : a ^ (-s - (k : ℝ) - 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt ha1) hexp_neg
        have hpos1 : 0 ≤ a ^ (-(1 : ℝ) - (k : ℝ) - 1) := by positivity
        have hpos2 : 0 ≤ (t + 1) ^ (-(1 : ℝ) - (k : ℝ) - 1) := by positivity
        linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
    have hmul1 : |w s| * |-s - (k : ℝ)| ≤ max M 0 * (1 + (k : ℝ)) :=
      mul_le_mul hws hcoeff (abs_nonneg _) (le_max_right _ _)
    have hpos_rpow : 0 ≤ x ^ (-s - (k : ℝ) - 1) := by positivity
    calc |w s| * (|-s - (k : ℝ)| * x ^ (-s - (k : ℝ) - 1))
        = (|w s| * |-s - (k : ℝ)|) * x ^ (-s - (k : ℝ) - 1) := by ring
      _ ≤ (max M 0 * (1 + (k : ℝ))) *
          (a ^ (-(1 : ℝ) - (k : ℝ) - 1) + (t + 1) ^ (-(1 : ℝ) - (k : ℝ) - 1) + 1) :=
        mul_le_mul hmul1 hexp_le hpos_rpow (by positivity)
      _ = B := rfl
  have hB_int : Integrable (fun _ : ℝ ↦ B) (volume.restrict (Ioc 0 1)) := integrable_const B
  have hdiff : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) 1)), ∀ x ∈ Ioo a (t + 1),
      HasDerivAt (fun y ↦ w s * y ^ (-s - (k : ℝ)))
        (w s * ((-s - (k : ℝ)) * x ^ (-s - (k : ℝ) - 1))) x := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun s _ x hx ↦ ?_
    have hx0 : x ≠ 0 := ne_of_gt (lt_trans ha0 hx.1)
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (Real.hasDerivAt_rpow_const (p := -s - (k : ℝ)) (Or.inl hx0)).const_mul (w s)
  have hres := (hmain hF_meas hF_int hF'_meas hbound hB_int hdiff).2
  simpa [intervalIntegral.integral_of_le (zero_le_one' ℝ)] using hres

/-- First derivative of `grauertU` via its integral representation for all `t > 0`. -/
theorem hasDerivAt_grauertU_integral {t : ℝ} (ht : 0 < t) :
    HasDerivAt grauertU (-(∫ s in (0 : ℝ)..1, s * t ^ (-s - 1))) t := by
  have h0 := hasDerivAt_integral_rpow_weight 0 (fun _ ↦ (1 : ℝ)) continuousOn_const ht
  have heq : grauertU =ᶠ[𝓝 t] (fun x ↦ ∫ s in (0 : ℝ)..1, (1 : ℝ) * x ^ (-s - (0 : ℕ))) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
    simp [grauertU_eq_integral hx]
  have hval : (∫ s in (0 : ℝ)..1, (1 : ℝ) * ((-s - (0 : ℕ)) * t ^ (-s - (0 : ℕ) - 1))) =
      -(∫ s in (0 : ℝ)..1, s * t ^ (-s - 1)) := by
    rw [← intervalIntegral.integral_neg]
    congr 1; ext s; simp
  rw [hval] at h0
  exact h0.congr_of_eventuallyEq heq

/-- Second derivative of `grauertU` via its integral representation for all `t > 0`. -/
theorem hasDerivAt_deriv_grauertU_integral {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv grauertU) (∫ s in (0 : ℝ)..1, s * (s + 1) * t ^ (-s - 2)) t := by
  have h1 := hasDerivAt_integral_rpow_weight 1 (fun s ↦ -s) (by fun_prop) ht
  have heq : deriv grauertU =ᶠ[𝓝 t]
      (fun x ↦ ∫ s in (0 : ℝ)..1, (-s) * x ^ (-s - (1 : ℕ))) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
    rw [(hasDerivAt_grauertU_integral hx).deriv, ← intervalIntegral.integral_neg]
    congr 1; ext s; simp
  have hval : (∫ s in (0 : ℝ)..1, (-s) * ((-s - (1 : ℕ)) * t ^ (-s - (1 : ℕ) - 1))) =
      ∫ s in (0 : ℝ)..1, s * (s + 1) * t ^ (-s - 2) := by
    congr 1; ext s
    have hexp : -s - (1 : ℕ) - 1 = -s - 2 := by push_cast; ring
    rw [hexp]; push_cast; ring
  rw [hval] at h1
  exact h1.congr_of_eventuallyEq heq

/-- Explicit first derivative of `grauertU` away from `t = 1`. -/
theorem hasDerivAt_grauertU_of_ne_one {t : ℝ} (ht : 0 < t) (h1 : t ≠ 1) :
    HasDerivAt grauertU ((Real.log t - t + 1) / (t ^ 2 * (Real.log t) ^ 2)) t := by
  have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ht h1
  have hden : t * Real.log t ≠ 0 := mul_ne_zero (ne_of_gt ht) hlog
  have hnum : HasDerivAt (fun x : ℝ ↦ x - 1) 1 t := (hasDerivAt_id t).sub_const 1
  have hmul : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (1 * Real.log t + t * t⁻¹) t :=
    (hasDerivAt_id t).mul (Real.hasDerivAt_log (ne_of_gt ht))
  have hq : HasDerivAt (fun x : ℝ ↦ (x - 1) / (x * Real.log x))
      ((1 * (t * Real.log t) - (t - 1) * (1 * Real.log t + t * t⁻¹)) / (t * Real.log t) ^ 2) t :=
    hnum.div hmul hden
  have heq : grauertU =ᶠ[𝓝 t] fun x ↦ (x - 1) / (x * Real.log x) := by
    filter_upwards [(isOpen_ne (x := (1 : ℝ))).mem_nhds h1] with x hx
    exact grauertU_of_ne_one hx
  refine (hq.congr_of_eventuallyEq heq).congr_deriv ?_
  field_simp [ne_of_gt ht, hlog]
  ring

/-- Explicit formula for `deriv grauertU t` when `t > 0` and `t ≠ 1`. -/
theorem deriv_grauertU_of_ne_one {t : ℝ} (ht : 0 < t) (h1 : t ≠ 1) :
    deriv grauertU t = (Real.log t - t + 1) / (t ^ 2 * (Real.log t) ^ 2) :=
  (hasDerivAt_grauertU_of_ne_one ht h1).deriv

/-- First derivative of `grauertU` at `t = 1`: `u'(1) = -1/2`. -/
theorem deriv_grauertU_one : deriv grauertU 1 = -(1 / 2) := by
  rw [(hasDerivAt_grauertU_integral zero_lt_one).deriv]
  simp only [Real.one_rpow, mul_one]
  have hint : (∫ s in (0 : ℝ)..1, s) = 1 / 2 := by
    simp
  linarith

/-- `grauertU` is strictly decreasing on `(0, ∞)`: `u'(t) < 0` for all `t > 0`. -/
theorem deriv_grauertU_neg {t : ℝ} (ht : 0 < t) : deriv grauertU t < 0 := by
  rw [(hasDerivAt_grauertU_integral ht).deriv]
  refine neg_lt_zero.mpr (intervalIntegral.integral_pos zero_lt_one ?_ ?_ ?_)
  · exact (continuousOn_id.mul (ContinuousOn.rpow continuousOn_const (by fun_prop)
      (fun _ _ ↦ Or.inl (ne_of_gt ht))))
  · intro s hs
    exact mul_nonneg (le_of_lt hs.1) (le_of_lt (Real.rpow_pos_of_pos ht _))
  · exact ⟨1, right_mem_Icc.mpr zero_le_one,
      mul_pos zero_lt_one (Real.rpow_pos_of_pos ht _)⟩

/-- Explicit second derivative of `grauertU` away from `t = 1`. -/
theorem deriv_deriv_grauertU_of_ne_one {t : ℝ} (ht : 0 < t) (h1 : t ≠ 1) :
    deriv (deriv grauertU) t =
      (-(2 : ℝ) * (Real.log t) ^ 2 + (t - 3) * Real.log t + 2 * (t - 1)) /
        (t ^ 3 * (Real.log t) ^ 3) := by
  have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ht h1
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hden : t ^ 2 * (Real.log t) ^ 2 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun x : ℝ ↦ Real.log x - x + 1) (t⁻¹ - 1) t :=
    ((Real.hasDerivAt_log ht0).sub (hasDerivAt_id t)).add_const 1
  have hlog2 : HasDerivAt (fun x : ℝ ↦ (Real.log x) ^ 2) (2 * Real.log t * t⁻¹) t :=
    ((Real.hasDerivAt_log ht0).pow 2).congr_deriv (by ring)
  have ht2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t :=
    ((hasDerivAt_id' t).pow 2).congr_deriv (by ring)
  have hmul : HasDerivAt (fun x : ℝ ↦ x ^ 2 * (Real.log x) ^ 2)
      (2 * t * (Real.log t) ^ 2 + t ^ 2 * (2 * Real.log t * t⁻¹)) t := ht2.mul hlog2
  have hq := hnum.div hmul hden
  have heq : deriv grauertU =ᶠ[𝓝 t]
      fun x ↦ (Real.log x - x + 1) / (x ^ 2 * (Real.log x) ^ 2) := by
    filter_upwards [(isOpen_Ioi.inter (isOpen_ne (x := (1 : ℝ)))).mem_nhds ⟨ht, h1⟩] with x hx
    exact deriv_grauertU_of_ne_one hx.1 hx.2
  rw [(hq.congr_of_eventuallyEq heq).deriv]
  field_simp [ht0, hlog]
  ring

/-- Second derivative of `grauertU` at `t = 1`: `u''(1) = 5/6`. -/
theorem deriv_deriv_grauertU_one : deriv (deriv grauertU) 1 = 5 / 6 := by
  rw [(hasDerivAt_deriv_grauertU_integral zero_lt_one).deriv]
  simp only [Real.one_rpow, mul_one]
  have h1 : (∫ s in (0 : ℝ)..1, s * (s + 1)) =
      (∫ s in (0 : ℝ)..1, s ^ 2) + ∫ s in (0 : ℝ)..1, s := by
    rw [← intervalIntegral.integral_add
      ((continuous_pow 2).intervalIntegrable 0 1) (continuous_id'.intervalIntegrable 0 1)]
    congr 1; ext s; ring
  rw [h1, integral_pow, integral_id]
  norm_num

/-- `grauertU` is strictly convex on `(0, ∞)`: `u''(t) > 0` for all `t > 0`. -/
theorem deriv_deriv_grauertU_pos {t : ℝ} (ht : 0 < t) : 0 < deriv (deriv grauertU) t := by
  rw [(hasDerivAt_deriv_grauertU_integral ht).deriv]
  refine intervalIntegral.integral_pos zero_lt_one ?_ ?_ ?_
  · exact ((continuousOn_id.mul (continuousOn_id.add continuousOn_const)).mul
      (ContinuousOn.rpow continuousOn_const (by fun_prop) (fun _ _ ↦ Or.inl (ne_of_gt ht))))
  · intro s hs
    exact mul_nonneg (mul_nonneg (le_of_lt hs.1) (by linarith [hs.1]))
      (le_of_lt (Real.rpow_pos_of_pos ht _))
  · exact ⟨1, right_mem_Icc.mpr zero_le_one,
      mul_pos (by norm_num) (Real.rpow_pos_of_pos ht _)⟩

/-! ### Integrability, Bounds, Non-Integrability of `v(τ) / τ`, and Properties of `grauertV` -/

private lemma integrableOn_inv_mul_log_sq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    IntegrableOn (fun τ : ℝ ↦ 1 / (τ * (Real.log τ) ^ 2)) (Ioc 0 t) ∧
      ∫ τ in Ioc 0 t, 1 / (τ * (Real.log τ) ^ 2) = 1 / |Real.log t| := by
  have hlog_neg : Real.log t < 0 := Real.log_neg ht0 ht1
  let f : ℝ → ℝ := fun τ ↦ 1 / (τ * (Real.log τ) ^ 2)
  let a : ℕ → ℝ := fun n ↦ t / ((n : ℝ) + 2)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ div_pos ht0 (by positivity)
  have ha_lt : ∀ n : ℕ, a n < t := fun n ↦ by
    dsimp only [a]
    rw [div_lt_iff₀ (by positivity)]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have ha_tendsto : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hcov : AECover (volume.restrict (Ioc 0 t)) atTop (fun n ↦ Ioc (a n) t) :=
    aecover_Ioc_of_Ioc ha_tendsto tendsto_const_nhds
  have hsub : ∀ n : ℕ, Ioc (a n) t ⊆ Ioc 0 t :=
    fun n ↦ Ioc_subset_Ioc_left (le_of_lt (ha_pos n))
  have hcont_n : ∀ n : ℕ, ContinuousOn f (Icc (a n) t) := fun n ↦ by
    refine continuousOn_const.div (continuousOn_id.mul ((Real.continuousOn_log.mono ?_).pow 2)) ?_
    · intro τ hτ
      exact ne_of_gt (lt_of_lt_of_le (ha_pos n) hτ.1)
    · intro τ hτ
      have hτ0 : 0 < τ := lt_of_lt_of_le (ha_pos n) hτ.1
      have hτ1 : τ < 1 := lt_of_le_of_lt hτ.2 ht1
      exact mul_ne_zero (ne_of_gt hτ0) (pow_ne_zero 2 (ne_of_lt (Real.log_neg hτ0 hτ1)))
  have hfi : ∀ n : ℕ, IntegrableOn f (Ioc (a n) t) (volume.restrict (Ioc 0 t)) := fun n ↦ by
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr (hsub n)]
    exact (hcont_n n).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_val : ∀ n : ℕ,
      ∫ τ in Ioc (a n) t, f τ ∂(volume.restrict (Ioc 0 t)) =
        -(1 / Real.log t) + 1 / Real.log (a n) := fun n ↦ by
    rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr (hsub n),
      ← intervalIntegral.integral_of_le (le_of_lt (ha_lt n))]
    have hderiv : ∀ τ ∈ uIcc (a n) t,
        HasDerivAt (fun x : ℝ ↦ -(1 / Real.log x)) (f τ) τ := by
      intro τ hτ
      rw [uIcc_of_le (le_of_lt (ha_lt n))] at hτ
      have hτ0 : 0 < τ := lt_of_lt_of_le (ha_pos n) hτ.1
      have hτ1 : τ < 1 := lt_of_le_of_lt hτ.2 ht1
      have hlogτ : Real.log τ ≠ 0 := ne_of_lt (Real.log_neg hτ0 hτ1)
      have h1 := ((Real.hasDerivAt_log (ne_of_gt hτ0)).inv hlogτ).neg
      convert h1 using 1
      · ext x; simp [one_div]
      · dsimp only [f]; field_simp [ne_of_gt hτ0, hlogτ]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hcont_n n).intervalIntegrable_of_Icc (le_of_lt (ha_lt n)))
    linarith [hftc]
  have htend : Tendsto (fun n ↦ ∫ τ in Ioc (a n) t, f τ ∂(volume.restrict (Ioc 0 t)))
      atTop (𝓝 (1 / |Real.log t|)) := by
    simp_rw [hint_val]
    have ha_gt : Tendsto a atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a ha_tendsto
        (Eventually.of_forall ha_pos)
    have hinv : Tendsto (fun n ↦ 1 / Real.log (a n)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ (Real.log x)⁻¹) (𝓝[>] 0) (𝓝 0) :=
        tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero
      simpa [Function.comp_def, one_div] using h0.comp ha_gt
    have heq_lim : -(1 / Real.log t) + 0 = 1 / |Real.log t| := by
      rw [add_zero, abs_of_neg hlog_neg]; ring
    rw [← heq_lim]
    exact tendsto_const_nhds.add hinv
  have hnng : 0 ≤ᵐ[volume.restrict (Ioc 0 t)] f := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ ?_
    have hτ0 : 0 < τ := hτ.1
    dsimp only [f]
    positivity
  exact ⟨hcov.integrable_of_integral_tendsto_of_nonneg_ae (1 / |Real.log t|) hfi hnng htend,
    hcov.integral_eq_of_tendsto_of_nonneg_ae (1 / |Real.log t|) hnng hfi htend⟩

/-- `τ ↦ τ * (grauertU τ)^2` is integrable on `(0, t]` for every `t > 0`. -/
theorem integrableOn_mul_grauertU_sq {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun τ : ℝ ↦ τ * (grauertU τ) ^ 2) (Ioc 0 t) := by
  have hsmall : ∀ s : ℝ, 0 < s → s < 1 →
      IntegrableOn (fun τ : ℝ ↦ τ * (grauertU τ) ^ 2) (Ioc 0 s) := by
    intro s hs0 hs1
    have hdom := (integrableOn_inv_mul_log_sq hs0 hs1).1
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      exact (continuousOn_id.mul ((continuousOn_grauertU.mono
        (fun τ (hτ : τ ∈ Ioc 0 s) ↦ hτ.1)).pow 2))
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ ?_
      have hτ0 : 0 < τ := hτ.1
      have hne1 : τ ≠ 1 := ne_of_lt (lt_of_le_of_lt hτ.2 hs1)
      have heq : τ * (grauertU τ) ^ 2 = (1 - τ) ^ 2 / (τ * (Real.log τ) ^ 2) := by
        rw [grauertU_of_ne_one hne1]
        have hlog : Real.log τ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hτ0 hne1
        field_simp [ne_of_gt hτ0, hlog]; ring
      rw [heq, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
      nlinarith [hτ.1, hτ.2, hs1]
  by_cases ht1 : t < 1
  · exact hsmall t ht ht1
  · push Not at ht1
    have h1 : IntegrableOn (fun τ : ℝ ↦ τ * (grauertU τ) ^ 2) (Ioc 0 (1 / 2)) :=
      hsmall (1 / 2) (by norm_num) (by norm_num)
    have h2 : IntegrableOn (fun τ : ℝ ↦ τ * (grauertU τ) ^ 2) (Ioc (1 / 2) t) := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
      exact continuousOn_id.mul ((continuousOn_grauertU.mono
        (fun τ (hτ : τ ∈ Icc (1 / 2) t) ↦ lt_of_lt_of_le (by norm_num) hτ.1)).pow 2)
    have hunion : Ioc (0 : ℝ) t = Ioc 0 (1 / 2) ∪ Ioc (1 / 2) t :=
      (Ioc_union_Ioc_eq_Ioc (by norm_num) (by linarith)).symm
    rw [hunion]
    exact h1.union h2

/-- `τ ↦ τ * (grauertU τ)^2` is interval integrable on `[0, t]` for every `t > 0`. -/
theorem intervalIntegrable_mul_grauertU_sq {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (fun τ : ℝ ↦ τ * (grauertU τ) ^ 2) volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt ht)).mpr
    (integrableOn_mul_grauertU_sq ht)

/-- Upper bound `v(t) ≤ 1 / |log t|` for `0 < t < 1`. -/
theorem grauertV_le_inv_abs_log {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    grauertV t ≤ 1 / |Real.log t| := by
  obtain ⟨hdom, hdom_val⟩ := integrableOn_inv_mul_log_sq ht0 ht1
  rw [grauertV_eq_setIntegral (le_of_lt ht0), ← hdom_val]
  refine setIntegral_mono_on (integrableOn_mul_grauertU_sq ht0) hdom measurableSet_Ioc ?_
  intro τ hτ
  have hτ0 : 0 < τ := hτ.1
  have hne1 : τ ≠ 1 := ne_of_lt (lt_of_le_of_lt hτ.2 ht1)
  have heq : τ * (grauertU τ) ^ 2 = (1 - τ) ^ 2 / (τ * (Real.log τ) ^ 2) := by
    rw [grauertU_of_ne_one hne1]
    have hlog : Real.log τ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hτ0 hne1
    field_simp [ne_of_gt hτ0, hlog]; ring
  rw [heq]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith [hτ0, hτ.2, ht1]

/-- Sharp lower bound `(1 - t)^2 / |log t| ≤ v(t)` for `0 < t < 1`. -/
theorem grauertV_ge_sq_sub_div_abs_log {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (1 - t) ^ 2 / |Real.log t| ≤ grauertV t := by
  obtain ⟨hdom, hdom_val⟩ := integrableOn_inv_mul_log_sq ht0 ht1
  rw [grauertV_eq_setIntegral (le_of_lt ht0)]
  have hmul_val : (1 - t) ^ 2 / |Real.log t| =
      ∫ τ in Ioc 0 t, (1 - t) ^ 2 * (1 / (τ * (Real.log τ) ^ 2)) := by
    rw [integral_const_mul, hdom_val]; ring
  rw [hmul_val]
  refine setIntegral_mono_on (hdom.const_mul _) (integrableOn_mul_grauertU_sq ht0)
    measurableSet_Ioc ?_
  intro τ hτ
  have hτ0 : 0 < τ := hτ.1
  have hne1 : τ ≠ 1 := ne_of_lt (lt_of_le_of_lt hτ.2 ht1)
  have heq : τ * (grauertU τ) ^ 2 = (1 - τ) ^ 2 / (τ * (Real.log τ) ^ 2) := by
    rw [grauertU_of_ne_one hne1]
    have hlog : Real.log τ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hτ0 hne1
    field_simp [ne_of_gt hτ0, hlog]; ring
  rw [heq, mul_one_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith [hτ.1, hτ.2, ht1]

/-- Lower bound `1 / (4 * |log t|) ≤ v(t)` for `0 < t ≤ 1/2`. -/
theorem grauertV_ge_inv_four_abs_log {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    1 / (4 * |Real.log t|) ≤ grauertV t := by
  have hlt1 : t < 1 := by linarith
  have hlog : 0 < |Real.log t| := abs_pos.mpr (ne_of_lt (Real.log_neg ht0 hlt1))
  calc 1 / (4 * |Real.log t|)
      = (1 / 4 : ℝ) / |Real.log t| := by ring
    _ ≤ (1 - t) ^ 2 / |Real.log t| := by
        gcongr
        nlinarith
    _ ≤ grauertV t := grauertV_ge_sq_sub_div_abs_log ht0 hlt1

private lemma not_integrableOn_inv_mul_abs_log {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ¬ IntegrableOn (fun τ : ℝ ↦ 1 / (τ * |Real.log τ|)) (Ioc 0 δ) := by
  intro hint
  set C : ℝ := ∫ τ in Ioc 0 δ, 1 / (τ * |Real.log τ|)
  have hbound : ∀ ε : ℝ, 0 < ε → ε < δ →
      Real.log (-Real.log ε) - Real.log (-Real.log δ) ≤ C := by
    intro ε hε0 hεδ
    have hderiv : ∀ τ ∈ uIcc ε δ,
        HasDerivAt (fun x : ℝ ↦ -Real.log (-Real.log x)) (1 / (τ * |Real.log τ|)) τ := by
      intro τ hτ
      rw [uIcc_of_le (le_of_lt hεδ)] at hτ
      have hτ0 : 0 < τ := lt_of_lt_of_le hε0 hτ.1
      have hτ1 : τ < 1 := lt_of_le_of_lt hτ.2 hδ1
      have hlog_neg : Real.log τ < 0 := Real.log_neg hτ0 hτ1
      have h1 : HasDerivAt (fun x : ℝ ↦ -Real.log x) (-(τ⁻¹)) τ :=
        (Real.hasDerivAt_log (ne_of_gt hτ0)).neg
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (-Real.log x))
          ((-(τ⁻¹)) / (-Real.log τ)) τ :=
        h1.log (ne_of_gt (neg_pos.mpr hlog_neg))
      convert h2.neg using 1
      rw [abs_of_neg hlog_neg]
      field_simp [ne_of_gt hτ0, ne_of_lt hlog_neg]
    have hint_ε : IntervalIntegrable (fun τ : ℝ ↦ 1 / (τ * |Real.log τ|)) volume ε δ := by
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hεδ)).mpr ?_
      exact hint.mono_set (Ioc_subset_Ioc_left (le_of_lt hε0))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ε
    have hle : ∫ τ in ε..δ, 1 / (τ * |Real.log τ|) ≤ C := by
      rw [intervalIntegral.integral_of_le (le_of_lt hεδ)]
      exact setIntegral_mono_set hint
        ((ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ by have := hτ.1; positivity)
        (Eventually.of_forall (Ioc_subset_Ioc_left (le_of_lt hε0)))
    linarith [hftc]
  have htend : Tendsto (fun ε : ℝ ↦ Real.log (-Real.log ε) - Real.log (-Real.log δ))
      (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun ε : ℝ ↦ -Real.log ε) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    exact (Real.tendsto_log_atTop.comp h1).atTop_add tendsto_const_nhds
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), C + 1 ≤ Real.log (-Real.log ε) - Real.log (-Real.log δ) :=
    htend.eventually_ge_atTop (C + 1)
  have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 δ :=
    Ioo_mem_nhdsGT hδ0
  obtain ⟨ε, hε_ge, hε_mem⟩ := (hev.and hmem).exists
  linarith [hbound ε hε_mem.1 hε_mem.2]

/-- Non-integrability of `grauertU` on `(0, 1]` (`∫₀¹ u(t) dt = ∞`). -/
theorem not_integrableOn_grauertU : ¬ IntegrableOn grauertU (Ioc 0 1) := by
  intro hint
  apply not_integrableOn_inv_mul_abs_log (δ := 1 / 2) (by norm_num) (by norm_num)
  have hsub : IntegrableOn grauertU (Ioc 0 (1 / 2)) :=
    hint.mono_set (Ioc_subset_Ioc_right (by norm_num))
  refine (hsub.const_mul 2).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine continuousOn_const.div (continuousOn_id.mul (ContinuousOn.abs ?_)) ?_
    · exact Real.continuousOn_log.mono (fun τ hτ ↦ ne_of_gt hτ.1)
    · intro τ hτ
      exact mul_ne_zero (ne_of_gt hτ.1)
        (abs_ne_zero.mpr (ne_of_lt (Real.log_neg hτ.1 (lt_of_le_of_lt hτ.2 (by norm_num)))))
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ ?_
    have hτ0 : 0 < τ := hτ.1
    have hτ1 : τ < 1 := lt_of_le_of_lt hτ.2 (by norm_num)
    have hlog_neg : Real.log τ < 0 := Real.log_neg hτ0 hτ1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), grauertU_of_ne_one (ne_of_lt hτ1),
      abs_of_neg hlog_neg]
    have hden : 0 < τ * (-Real.log τ) := mul_pos hτ0 (neg_pos.mpr hlog_neg)
    rw [show (τ - 1) / (τ * Real.log τ) = (1 - τ) / (τ * (-Real.log τ)) by ring,
      mul_div_assoc', one_div]
    rw [inv_eq_one_div, div_le_div_iff_of_pos_right hden]
    linarith [hτ.2]

/-- Non-integrability note (`main.tex:102`):
`τ ↦ v(τ) / τ` is not integrable on `(0, t]` for any `t > 0`. -/
theorem not_integrableOn_grauertV_div_self {t : ℝ} (ht : 0 < t) :
    ¬ IntegrableOn (fun τ : ℝ ↦ grauertV τ / τ) (Ioc 0 t) := by
  intro hint
  set δ : ℝ := min t (1 / 2)
  have hδ0 : 0 < δ := lt_min ht (by norm_num)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  apply not_integrableOn_inv_mul_abs_log hδ0 hδ1
  have hsub : IntegrableOn (fun τ : ℝ ↦ grauertV τ / τ) (Ioc 0 δ) :=
    hint.mono_set (Ioc_subset_Ioc_right (min_le_left _ _))
  refine (hsub.const_mul 4).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine continuousOn_const.div (continuousOn_id.mul (ContinuousOn.abs ?_)) ?_
    · exact Real.continuousOn_log.mono (fun τ hτ ↦ ne_of_gt hτ.1)
    · intro τ hτ
      exact mul_ne_zero (ne_of_gt hτ.1)
        (abs_ne_zero.mpr (ne_of_lt (Real.log_neg hτ.1 (lt_of_le_of_lt hτ.2 hδ1))))
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ ?_
    have hτ0 : 0 < τ := hτ.1
    have hτhalf : τ ≤ 1 / 2 := le_trans hτ.2 (min_le_right _ _)
    have hge := grauertV_ge_inv_four_abs_log hτ0 hτhalf
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hdiv : 1 / (4 * τ * |Real.log τ|) ≤ grauertV τ / τ := by
      calc 1 / (4 * τ * |Real.log τ|)
          = (1 / (4 * |Real.log τ|)) / τ := by ring
        _ ≤ grauertV τ / τ := div_le_div_of_nonneg_right hge (le_of_lt hτ0)
    calc 1 / (τ * |Real.log τ|)
        = 4 * (1 / (4 * τ * |Real.log τ|)) := by ring
      _ ≤ 4 * (grauertV τ / τ) := mul_le_mul_of_nonneg_left hdiv (by norm_num)

/-- `grauertV` is strictly positive on `(0, ∞)`. -/
theorem grauertV_pos {t : ℝ} (ht : 0 < t) : 0 < grauertV t := by
  have hhalf : 0 < min t (1 / 2) := lt_min ht (by norm_num)
  have h1 : 0 < grauertV (min t (1 / 2)) := by
    have hlt1 : min t (1 / 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hlog : 0 < |Real.log (min t (1 / 2))| :=
      abs_pos.mpr (ne_of_lt (Real.log_neg hhalf hlt1))
    exact lt_of_lt_of_le (by positivity)
      (grauertV_ge_inv_four_abs_log hhalf (min_le_right _ _))
  have hle : min t (1 / 2) ≤ t := min_le_left _ _
  have hdiff : grauertV t =
      grauertV (min t (1 / 2)) + ∫ τ in min t (1 / 2)..t, τ * (grauertU τ) ^ 2 := by
    rw [grauertV_def]
    dsimp only
    symm
    refine intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mul_grauertU_sq hhalf) ?_
    exact (ContinuousOn.intervalIntegrable_of_Icc hle
      (continuousOn_id.mul ((continuousOn_grauertU.mono
        (fun τ (hτ : τ ∈ Icc (min t (1 / 2)) t) ↦ lt_of_lt_of_le hhalf hτ.1)).pow 2)))
  have hnonneg : 0 ≤ ∫ τ in min t (1 / 2)..t, τ * (grauertU τ) ^ 2 :=
    intervalIntegral.integral_nonneg hle fun τ hτ ↦
      mul_nonneg (le_of_lt (lt_of_lt_of_le hhalf hτ.1)) (sq_nonneg _)
  linarith

/-- `grauertV` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_grauertV : StrictMonoOn grauertV (Ioi 0) := by
  intro a ha b hb hab
  have hcont : ContinuousOn (fun τ : ℝ ↦ τ * (grauertU τ) ^ 2) (Icc a b) :=
    continuousOn_id.mul ((continuousOn_grauertU.mono
      (fun τ (hτ : τ ∈ Icc a b) ↦ lt_of_lt_of_le ha hτ.1)).pow 2)
  have hsplit : grauertV b = grauertV a + ∫ τ in a..b, τ * (grauertU τ) ^ 2 := by
    rw [grauertV_def]
    dsimp only
    exact (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mul_grauertU_sq ha) (hcont.intervalIntegrable_of_Icc (le_of_lt hab))).symm
  have hpos : 0 < ∫ τ in a..b, τ * (grauertU τ) ^ 2 :=
    intervalIntegral.integral_pos hab hcont
      (fun τ hτ ↦ mul_nonneg (le_of_lt (lt_trans ha hτ.1)) (sq_nonneg _))
      ⟨b, right_mem_Icc.mpr (le_of_lt hab),
        mul_pos hb (sq_pos_of_pos (grauertU_pos hb))⟩
  linarith

/-- Derivative of `grauertV` on `(0, ∞)`: `v'(t) = t * u(t)^2`. -/
theorem hasDerivAt_grauertV {t : ℝ} (ht : 0 < t) :
    HasDerivAt grauertV (t * (grauertU t) ^ 2) t := by
  have hcont : ContinuousAt (fun τ : ℝ ↦ τ * (grauertU τ) ^ 2) t :=
    continuousAt_id.mul ((continuousOn_grauertU.continuousAt (isOpen_Ioi.mem_nhds ht)).pow 2)
  have hmeas : StronglyMeasurableAtFilter (fun τ : ℝ ↦ τ * (grauertU τ) ^ 2) (𝓝 t) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
      (continuousOn_id.mul (continuousOn_grauertU.pow 2)) t ht
  exact intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_mul_grauertU_sq ht)
    hmeas hcont

/-- `grauertV` is real analytic on `(0, ∞)`. -/
theorem analyticOnNhd_grauertV : AnalyticOnNhd ℝ grauertV (Ioi 0) := by
  intro a ha
  have hφ : AnalyticAt ℝ (fun s : ℝ ↦ (a + s) * (grauertU (a + s)) ^ 2) 0 := by
    have hadd : AnalyticAt ℝ (fun s : ℝ ↦ a + s) 0 := analyticAt_const.add analyticAt_id
    have hu : AnalyticAt ℝ (fun s : ℝ ↦ grauertU (a + s)) 0 :=
      (add_zero a ▸ analyticOnNhd_grauertU a ha).comp hadd
    exact hadd.mul (hu.pow 2)
  have hint0 : AnalyticAt ℝ
      (fun y : ℝ ↦ ∫ s in (0 : ℝ)..y, (a + s) * (grauertU (a + s)) ^ 2) 0 :=
    ODE.analyticAt_intervalIntegral_zero hφ
  have hsub : AnalyticAt ℝ (fun t : ℝ ↦ t - a) a := analyticAt_id.sub analyticAt_const
  have hint0' : AnalyticAt ℝ
      (fun y : ℝ ↦ ∫ s in (0 : ℝ)..y, (a + s) * (grauertU (a + s)) ^ 2) (a - a) := by
    rwa [sub_self]
  have hcomp : AnalyticAt ℝ
      (fun t : ℝ ↦ grauertV a + ∫ s in (0 : ℝ)..(t - a), (a + s) * (grauertU (a + s)) ^ 2) a :=
    analyticAt_const.add (hint0'.comp (f := fun t : ℝ ↦ t - a) hsub)
  refine hcomp.congr ?_
  filter_upwards [isOpen_Ioi.mem_nhds ha] with t ht
  have hshift : ∫ s in (0 : ℝ)..(t - a), (a + s) * (grauertU (a + s)) ^ 2 =
      ∫ τ in a..t, τ * (grauertU τ) ^ 2 := by
    simpa [add_comm] using
      intervalIntegral.integral_comp_add_left (fun τ : ℝ ↦ τ * (grauertU τ) ^ 2) a
        (a := (0 : ℝ)) (b := t - a)
  rw [hshift, grauertV_def]
  dsimp only
  refine intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_mul_grauertU_sq ha) ?_
  refine ContinuousOn.intervalIntegrable ?_
  refine (continuousOn_id.mul (continuousOn_grauertU.pow 2)).mono ?_
  intro τ hτ
  exact lt_of_lt_of_le (lt_min ha ht) (by
    rcases le_total a t with hle | hle
    · rw [uIcc_of_le hle] at hτ; exact le_trans (min_le_left _ _) hτ.1
    · rw [uIcc_of_ge hle] at hτ; exact le_trans (min_le_right _ _) hτ.1)

/-- `grauertV` is smooth (real analytic) on `(0, ∞)`. -/
theorem contDiffOn_grauertV : ContDiffOn ℝ ⊤ grauertV (Ioi 0) :=
  analyticOnNhd_grauertV.contDiffOn isOpen_Ioi.uniqueDiffOn

/-- `v(t) → 0` as `t → 0+`. -/
theorem tendsto_grauertV_zero : Tendsto grauertV (𝓝[>] 0) (𝓝 0) := by
  have hinv : Tendsto (fun t : ℝ ↦ 1 / |Real.log t|) (𝓝[>] 0) (𝓝 0) := by
    have habs : Tendsto (fun t : ℝ ↦ |Real.log t|) (𝓝[>] 0) atTop :=
      tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp habs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact le_of_lt (grauertV_pos ht)
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact grauertV_le_inv_abs_log ht.1 ht.2

/-- Upper bound `v(1) < 2`, used in the sign analysis near `t = 1`. -/
theorem grauertV_one_lt_two : grauertV 1 < 2 := by
  set e1 : ℝ := Real.exp (-1)
  have he1_pos : 0 < e1 := Real.exp_pos (-1)
  have he1_lt1 : e1 < 1 := by simp [e1]
  have hv_e1 : grauertV e1 ≤ 1 := by
    have hle := grauertV_le_inv_abs_log he1_pos he1_lt1
    simpa [e1] using hle
  have hcont_u : ContinuousOn (fun τ : ℝ ↦ τ * (grauertU τ) ^ 2) (Icc e1 1) :=
    continuousOn_id.mul ((continuousOn_grauertU.mono
      (fun τ (hτ : τ ∈ Icc e1 1) ↦ lt_of_lt_of_le he1_pos hτ.1)).pow 2)
  have hcont_inv : ContinuousOn (fun τ : ℝ ↦ τ⁻¹) (Icc e1 1) :=
    continuousOn_inv₀.mono (fun τ hτ ↦ ne_of_gt (lt_of_lt_of_le he1_pos hτ.1))
  have htail_lt : ∫ τ in e1..1, τ * (grauertU τ) ^ 2 < ∫ τ in e1..1, τ⁻¹ := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      he1_lt1 hcont_u hcont_inv ?_ ?_
    · intro τ hτ
      have hτ0 : 0 < τ := lt_trans he1_pos hτ.1
      by_cases h1 : τ = 1
      · subst h1; simp
      · have hlog : Real.log τ < τ - 1 := Real.log_lt_sub_one_of_pos hτ0 h1
        have hτ_lt1 : τ < 1 := lt_of_le_of_ne hτ.2 h1
        have hlog_neg : Real.log τ < 0 := Real.log_neg hτ0 hτ_lt1
        have hratio : (1 - τ) / (-Real.log τ) ≤ 1 := by
          rw [div_le_one (neg_pos.mpr hlog_neg)]; linarith
        have hsq : ((1 - τ) / (-Real.log τ)) ^ 2 ≤ 1 := by
          nlinarith [div_nonneg (show 0 ≤ 1 - τ by linarith) (le_of_lt (neg_pos.mpr hlog_neg))]
        rw [grauertU_of_ne_one h1]
        have heq : τ * ((τ - 1) / (τ * Real.log τ)) ^ 2 =
            τ⁻¹ * ((1 - τ) / (-Real.log τ)) ^ 2 := by
          field_simp [ne_of_gt hτ0, ne_of_lt hlog_neg]; ring
        rw [heq]
        calc τ⁻¹ * ((1 - τ) / (-Real.log τ)) ^ 2 ≤ τ⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (le_of_lt hτ0))
          _ = τ⁻¹ := mul_one _
    · refine ⟨e1, left_mem_Icc.mpr (le_of_lt he1_lt1), ?_⟩
      rw [grauertU_of_ne_one (ne_of_lt he1_lt1)]
      have hlog : Real.log e1 = -1 := Real.log_exp (-1)
      have heq : e1 * ((e1 - 1) / (e1 * Real.log e1)) ^ 2 = e1⁻¹ * (1 - e1) ^ 2 := by
        rw [hlog]; field_simp [ne_of_gt he1_pos]; ring
      rw [heq]
      have hsq : (1 - e1) ^ 2 < 1 := by nlinarith
      calc e1⁻¹ * (1 - e1) ^ 2 < e1⁻¹ * 1 :=
            mul_lt_mul_of_pos_left hsq (inv_pos.mpr he1_pos)
        _ = e1⁻¹ := mul_one _
  have hinv_val : ∫ τ in e1..1, τ⁻¹ = 1 := by
    rw [integral_inv_of_pos he1_pos zero_lt_one, one_div, Real.log_inv, Real.log_exp]
    ring
  have hsplit : grauertV 1 = grauertV e1 + ∫ τ in e1..1, τ * (grauertU τ) ^ 2 := by
    rw [grauertV_def]
    dsimp only
    exact (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mul_grauertU_sq he1_pos)
      (hcont_u.intervalIntegrable_of_Icc (le_of_lt he1_lt1))).symm
  linarith

/-! ### Properties of the Repaired Antiderivative `grauertUInt` -/

/-- First derivative of `grauertUInt` on `(0, ∞)`: `U'(t) = v(t) / t`. -/
theorem hasDerivAt_grauertUInt {t : ℝ} (ht : 0 < t) :
    HasDerivAt grauertUInt (grauertV t / t) t := by
  have hcont_on : ContinuousOn (fun τ : ℝ ↦ grauertV τ / τ) (Ioi 0) :=
    analyticOnNhd_grauertV.continuousOn.div continuousOn_id (fun τ hτ ↦ ne_of_gt hτ)
  have hint : IntervalIntegrable (fun τ : ℝ ↦ grauertV τ / τ) volume 1 t := by
    refine (hcont_on.mono ?_).intervalIntegrable
    intro τ hτ
    exact lt_of_lt_of_le (lt_min zero_lt_one ht) (by
      rcases le_total (1 : ℝ) t with hle | hle
      · rw [uIcc_of_le hle] at hτ; exact le_trans (min_le_left _ _) hτ.1
      · rw [uIcc_of_ge hle] at hτ; exact le_trans (min_le_right _ _) hτ.1)
  have hmeas : StronglyMeasurableAtFilter (fun τ : ℝ ↦ grauertV τ / τ) (𝓝 t) volume :=
    hcont_on.stronglyMeasurableAtFilter isOpen_Ioi t ht
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas
    (hcont_on.continuousAt (isOpen_Ioi.mem_nhds ht))

/-- Second derivative formula for `grauertUInt`: `(v(t) / t)' = u(t)^2 - v(t) / t^2`. -/
theorem hasDerivAt_deriv_grauertUInt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ grauertV s / s) ((grauertU t) ^ 2 - grauertV t / t ^ 2) t := by
  have hq := (hasDerivAt_grauertV ht).div (hasDerivAt_id t) (ne_of_gt ht)
  refine hq.congr_deriv ?_
  dsimp only [id_eq]
  field_simp [ne_of_gt ht]

/-- `grauertUInt` is real analytic on `(0, ∞)`. -/
theorem analyticOnNhd_grauertUInt : AnalyticOnNhd ℝ grauertUInt (Ioi 0) := by
  intro a ha
  have hφ : AnalyticAt ℝ (fun s : ℝ ↦ grauertV (a + s) / (a + s)) 0 := by
    have hadd : AnalyticAt ℝ (fun s : ℝ ↦ a + s) 0 := analyticAt_const.add analyticAt_id
    have hv : AnalyticAt ℝ (fun s : ℝ ↦ grauertV (a + s)) 0 :=
      (add_zero a ▸ analyticOnNhd_grauertV a ha).comp hadd
    exact hv.div hadd (by simpa using ne_of_gt ha)
  have hint0 : AnalyticAt ℝ
      (fun y : ℝ ↦ ∫ s in (0 : ℝ)..y, grauertV (a + s) / (a + s)) 0 :=
    ODE.analyticAt_intervalIntegral_zero hφ
  have hsub : AnalyticAt ℝ (fun t : ℝ ↦ t - a) a := analyticAt_id.sub analyticAt_const
  have hint0' : AnalyticAt ℝ
      (fun y : ℝ ↦ ∫ s in (0 : ℝ)..y, grauertV (a + s) / (a + s)) (a - a) := by
    rwa [sub_self]
  have hcomp : AnalyticAt ℝ
      (fun t : ℝ ↦ grauertUInt a + ∫ s in (0 : ℝ)..(t - a), grauertV (a + s) / (a + s)) a :=
    analyticAt_const.add (hint0'.comp (f := fun t : ℝ ↦ t - a) hsub)
  refine hcomp.congr ?_
  filter_upwards [isOpen_Ioi.mem_nhds ha] with t ht
  have hcont_on : ContinuousOn (fun τ : ℝ ↦ grauertV τ / τ) (Ioi 0) :=
    analyticOnNhd_grauertV.continuousOn.div continuousOn_id (fun τ hτ ↦ ne_of_gt hτ)
  have hshift : ∫ s in (0 : ℝ)..(t - a), grauertV (a + s) / (a + s) =
      ∫ τ in a..t, grauertV τ / τ := by
    simpa [add_comm] using
      intervalIntegral.integral_comp_add_left (fun τ : ℝ ↦ grauertV τ / τ) a
        (a := (0 : ℝ)) (b := t - a)
  have hint1 : IntervalIntegrable (fun τ : ℝ ↦ grauertV τ / τ) volume 1 a := by
    refine (hcont_on.mono ?_).intervalIntegrable
    intro τ hτ
    exact lt_of_lt_of_le (lt_min zero_lt_one ha) (by
      rcases le_total (1 : ℝ) a with hle | hle
      · rw [uIcc_of_le hle] at hτ; exact le_trans (min_le_left _ _) hτ.1
      · rw [uIcc_of_ge hle] at hτ; exact le_trans (min_le_right _ _) hτ.1)
  have hint2 : IntervalIntegrable (fun τ : ℝ ↦ grauertV τ / τ) volume a t := by
    refine (hcont_on.mono ?_).intervalIntegrable
    intro τ hτ
    exact lt_of_lt_of_le (lt_min ha ht) (by
      rcases le_total a t with hle | hle
      · rw [uIcc_of_le hle] at hτ; exact le_trans (min_le_left _ _) hτ.1
      · rw [uIcc_of_ge hle] at hτ; exact le_trans (min_le_right _ _) hτ.1)
  rw [hshift, grauertUInt_def]
  dsimp only
  exact intervalIntegral.integral_add_adjacent_intervals hint1 hint2

/-- `grauertUInt` is smooth (real analytic) on `(0, ∞)`. -/
theorem contDiffOn_grauertUInt : ContDiffOn ℝ ⊤ grauertUInt (Ioi 0) :=
  analyticOnNhd_grauertUInt.contDiffOn isOpen_Ioi.uniqueDiffOn

/-! ### Asymptotics Near `0` and Near `+∞` -/

/-- `u(t) → +∞` as `t → 0+`. -/
theorem tendsto_grauertU_zero : Tendsto grauertU (𝓝[>] 0) atTop := by
  have hden : Tendsto (fun t : ℝ ↦ -(t * Real.log t)) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun t : ℝ ↦ Real.log t * t ^ (1 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
        tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
      have h1 : Tendsto (fun t : ℝ ↦ -(t * Real.log t)) (𝓝[>] 0) (𝓝 (-0)) := by
        refine (h0.neg).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp [Real.rpow_one, mul_comm]
      simpa using h1
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact neg_pos.mpr (mul_neg_of_pos_of_neg ht.1 (Real.log_neg ht.1 ht.2))
  have hnum : Tendsto (fun t : ℝ ↦ (1 : ℝ) - t) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub (continuousWithinAt_id : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)))
  have hquot : Tendsto (fun t : ℝ ↦ (1 - t) / (-(t * Real.log t))) (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun t : ℝ ↦ (-(t * Real.log t))⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.comp hden
    simpa [div_eq_mul_inv] using hnum.pos_mul_atTop zero_lt_one hinv
  refine hquot.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [grauertU_of_ne_one (ne_of_lt ht.2)]
  ring

/-- `t * u(t)^2 → +∞` as `t → 0+`. -/
theorem tendsto_mul_grauertU_sq_zero :
    Tendsto (fun t : ℝ ↦ t * (grauertU t) ^ 2) (𝓝[>] 0) atTop := by
  have hden : Tendsto (fun t : ℝ ↦ t * (Real.log t) ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun t : ℝ ↦ (Real.log t * t ^ (1 / 2 : ℝ)) ^ 2) (𝓝[>] 0) (𝓝 (0 ^ 2)) :=
        (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2)).pow 2
      rw [zero_pow (by norm_num)] at h0
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [mul_pow, ← Real.rpow_natCast (t ^ (1 / 2 : ℝ)), ← Real.rpow_mul (le_of_lt ht)]
      norm_num [mul_comm]
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact mul_pos ht.1 (sq_pos_of_neg (Real.log_neg ht.1 ht.2))
  have hnum : Tendsto (fun t : ℝ ↦ (1 - t) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ ↦ (1 : ℝ) - t) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub (continuousWithinAt_id : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)))
    simpa using h1.pow 2
  have hquot : Tendsto (fun t : ℝ ↦ (1 - t) ^ 2 / (t * (Real.log t) ^ 2)) (𝓝[>] 0) atTop := by
    have hinv := tendsto_inv_nhdsGT_zero.comp hden
    simpa [div_eq_mul_inv] using hnum.pos_mul_atTop zero_lt_one hinv
  refine hquot.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [grauertU_of_ne_one (ne_of_lt ht.2)]
  have hlog : Real.log t ≠ 0 := ne_of_lt (Real.log_neg ht.1 ht.2)
  field_simp [ne_of_gt ht.1, hlog]; ring

/-- `t^2 * u(t)^2 → 0` as `t → 0+`. -/
theorem tendsto_sq_mul_grauertU_sq_zero :
    Tendsto (fun t : ℝ ↦ t ^ 2 * (grauertU t) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hnum : Tendsto (fun t : ℝ ↦ (1 - t) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ ↦ (1 : ℝ) - t) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub (continuousWithinAt_id : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)))
    simpa using h1.pow 2
  have hinv : Tendsto (fun t : ℝ ↦ ((Real.log t) ^ 2)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    have hsq : Tendsto (fun t : ℝ ↦ (Real.log t) ^ 2) (𝓝[>] 0) atTop := by
      have habs : Tendsto (fun t : ℝ ↦ |Real.log t|) (𝓝[>] 0) atTop :=
        tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
      simpa [← sq, sq_abs] using habs.atTop_mul_atTop₀ habs
    exact tendsto_inv_atTop_zero.comp hsq
  have hprod : Tendsto (fun t : ℝ ↦ (1 - t) ^ 2 / (Real.log t) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa [div_eq_mul_inv] using hnum.mul hinv
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [grauertU_of_ne_one (ne_of_lt ht.2)]
  have hlog : Real.log t ≠ 0 := ne_of_lt (Real.log_neg ht.1 ht.2)
  field_simp [ne_of_gt ht.1, hlog]; ring

/-- Derivative of `grauertEta` on `(0, ∞)`: `η'(t) = t * u(t)^2 + 2 * t^2 * u(t) * u'(t)`. -/
theorem hasDerivAt_grauertEta {t : ℝ} (ht : 0 < t) :
    HasDerivAt grauertEta
      (t * (grauertU t) ^ 2 + 2 * t ^ 2 * grauertU t * deriv grauertU t) t := by
  have hu : HasDerivAt grauertU (deriv grauertU t) t :=
    (hasDerivAt_grauertU_integral ht).deriv ▸ hasDerivAt_grauertU_integral ht
  have ht2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t :=
    ((hasDerivAt_id' t).pow 2).congr_deriv (by ring)
  have hu2 : HasDerivAt (fun x : ℝ ↦ (grauertU x) ^ 2) (2 * grauertU t * deriv grauertU t) t :=
    (hu.pow 2).congr_deriv (by ring)
  have hprod := (ht2.mul hu2).sub (hasDerivAt_grauertV ht)
  refine hprod.congr_deriv ?_
  ring

/-- `η'(t) → +∞` as `t → +∞`. -/
theorem tendsto_deriv_grauertEta_atTop : Tendsto (deriv grauertEta) atTop atTop := by
  have hlog_o : (fun t : ℝ ↦ (Real.log t) ^ 2 / t ^ (1 / 2 : ℝ)) =o[atTop]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
    have h1 := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)
    have h2 := h1.mul h1
    rw [Asymptotics.isLittleO_one_iff]
    have htend : Tendsto
        (fun t : ℝ ↦ (Real.log t * Real.log t) / (t ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ)))
        atTop (𝓝 0) := h2.tendsto_div_nhds_zero
    refine htend.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← sq, ← Real.rpow_add ht]
    norm_num
  have hmain : Tendsto (fun t : ℝ ↦ t / (Real.log t) ^ 2) atTop atTop := by
    have hpos : Tendsto (fun t : ℝ ↦ (Real.log t) ^ 2 / t ^ (1 / 2 : ℝ)) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(Asymptotics.isLittleO_one_iff ℝ).mp hlog_o, ?_⟩
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      exact div_pos (sq_pos_of_pos (Real.log_pos ht)) (Real.rpow_pos_of_pos (by linarith) _)
    have hhalf : Tendsto (fun t : ℝ ↦ t ^ (1 / 2 : ℝ) / (Real.log t) ^ 2) atTop atTop := by
      simpa [Function.comp_def, inv_div] using tendsto_inv_nhdsGT_zero.comp hpos
    have hrpow : Tendsto (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    refine (hrpow.atTop_mul_atTop₀ hhalf).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [mul_div_assoc', ← Real.rpow_add ht]
    norm_num
  have hfac1 : Tendsto (fun t : ℝ ↦ ((t - 1) / t) ^ 2) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 - t⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
    have h2 : Tendsto (fun t : ℝ ↦ (t - 1) / t) atTop (𝓝 1) := by
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      field_simp [ne_of_gt ht]
    simpa using h2.pow 2
  have hfac2 : Tendsto (fun t : ℝ ↦ 1 + 2 * (1 / (t - 1) - 1 / Real.log t)) atTop (𝓝 1) := by
    have ha : Tendsto (fun t : ℝ ↦ 1 / (t - 1)) atTop (𝓝 0) := by
      simpa [Function.comp_def, one_div, sub_eq_add_neg] using tendsto_inv_atTop_zero.comp
        (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
    have hb : Tendsto (fun t : ℝ ↦ 1 / Real.log t) atTop (𝓝 0) := by
      simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (ha.sub hb))
  have hfac : Tendsto (fun t : ℝ ↦
      ((t - 1) / t) ^ 2 * (1 + 2 * (1 / (t - 1) - 1 / Real.log t))) atTop (𝓝 1) := by
    simpa using hfac1.mul hfac2
  have hprod : Tendsto (fun t : ℝ ↦
      (((t - 1) / t) ^ 2 * (1 + 2 * (1 / (t - 1) - 1 / Real.log t))) *
        (t / (Real.log t) ^ 2)) atTop atTop :=
    hfac.pos_mul_atTop zero_lt_one hmain
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hne1 : t ≠ 1 := ne_of_gt ht
  have hlog : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht)
  have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr hne1
  rw [(hasDerivAt_grauertEta ht0).deriv, grauertU_of_ne_one hne1,
    deriv_grauertU_of_ne_one ht0 hne1]
  field_simp [ne_of_gt ht0, hlog, ht1]
  ring

/-- `η(t) → +∞` as `t → +∞`. -/
theorem tendsto_grauertEta_atTop : Tendsto grauertEta atTop atTop := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (tendsto_deriv_grauertEta_atTop.eventually_ge_atTop 1)
  set M0 : ℝ := max M 1
  have hM0_pos : 0 < M0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlin : Tendsto (fun t : ℝ ↦ grauertEta M0 + (t - M0)) atTop atTop := by
    have h1 : Tendsto (fun t : ℝ ↦ t + (grauertEta M0 - M0)) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    exact h1.congr fun t ↦ by ring
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop M0] with t ht
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp
  · have hdiff : ∀ x ∈ Ico M0 t, HasDerivAt grauertEta (deriv grauertEta x) x := fun x hx ↦
      (hasDerivAt_grauertEta (lt_of_lt_of_le hM0_pos hx.1)).deriv ▸
        hasDerivAt_grauertEta (lt_of_lt_of_le hM0_pos hx.1)
    have hcont : ContinuousOn grauertEta (Icc M0 t) := fun x hx ↦
      (hasDerivAt_grauertEta (lt_of_lt_of_le hM0_pos hx.1)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope grauertEta (deriv grauertEta) hlt hcont
      (fun x hx ↦ hdiff x ⟨le_of_lt hx.1, hx.2⟩)
    have hcM : 1 ≤ deriv grauertEta c := hM c (le_trans (le_max_left _ _) (le_of_lt hc.1))
    have hpos : 0 < t - M0 := sub_pos.mpr hlt
    have hge : t - M0 ≤ grauertEta t - grauertEta M0 := by
      have hmul := (le_div_iff₀ hpos).mp (hmv ▸ hcM)
      linarith
    linarith

end

end Papers.arxiv_2007_09491
