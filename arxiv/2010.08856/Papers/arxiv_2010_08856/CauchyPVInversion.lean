/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swapnil Yadav, Kazi Alam, K. A. Muttalib,
   Dong Wang, "Nonmonotonic confining potential and eigenvalue density transition for
   generalized random matrix model", arXiv:2010.08856 (v1), https://arxiv.org/abs/2010.08856v1,
   DOI: https://doi.org/10.1103/PhysRevE.103.042137. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2010_08856.Defs
public import Papers.arxiv_2010_08856.JoukowskyContours
public import Papers.arxiv_2010_08856.ThetaOneRiemannHilbert
public import TauCeti.Probability.Distributions.MarchenkoPastur.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import TauCeti.Analysis.SpecialFunctions.Integrals.SqrtQuadratic

/-!
# Closed-Form Kernels, Symmetric Cauchy PV Density Inversion, and Case-1 Repairs

Formalizes closed-form $\theta = 1$ kernels (`hardEdgeKernelPhi`, `hardEdgeKernelChi`),
symmetric Cauchy principal value density inversion (`cauchyPVIntegral`, `densityInversionPVOp`,
`hardEdgeDensityPVOp`), the totalization guard showing raw Bochner integration returns `0`,
explicit verification of the repaired Eqs. (2.14), (2.17), (B13), (B16), link to
`TauCeti.Probability.marchenkoPastur 1`, and Case-1 disproofs of the printed equations for
`arXiv:2010.08856v1`.

## Formalization Notes

Case 1: at $\theta = 1$, printed Eqs. (2.14) and (B13) carry `1/\gamma` and `(1-\gamma)/\gamma`
instead of `2/(1+\gamma)` and `2(1-\gamma)/(1+\gamma)`, while printed Eqs. (2.17) and (B16)
carry a spurious `1/\gamma` factor, failing for `\gamma \ne 1`.
-/

public section

noncomputable section

open Bornology Complex Filter MeasureTheory Real Set
open scoped Interval Topology

namespace Papers.arxiv_2010_08856

private lemma conj_eq_inv_of_normSq {z : ℂ} (h : Complex.normSq z = 1) : starRingEnd ℂ z = z⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [Complex.mul_conj, h, Complex.ofReal_one])

private lemma ae_ne (c : ℝ) : ∀ᵐ x : ℝ, x ≠ c := by rw [ae_iff]; simp

private lemma tendsto_nhdsGT_const (y : ℝ) :
    Tendsto (fun ε : ℝ ↦ y + ε) (𝓝[>] 0) (𝓝 y) ∧
      Tendsto (fun ε : ℝ ↦ y - ε) (𝓝[>] 0) (𝓝 y) :=
  ⟨by simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ y) (𝓝[>] 0) (𝓝 y)).add
      (tendsto_id.mono_left nhdsWithin_le_nhds)),
   by simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ y) (𝓝[>] 0) (𝓝 y)).sub
      (tendsto_id.mono_left nhdsWithin_le_nhds))⟩

/-! ### 1. Closed-Form Kernels `\phi(x, y)` and `\chi(x, y)` at `\theta = 1` -/

private lemma unitUpper_im_pos {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Ioo a b) :
    0 < (joukowskyUnitUpper a b x).im := by
  rw [(joukowskyUnitUpper_re_im a b x).2]; exact div_pos (mul_pos zero_lt_two
    (Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)))) (sub_pos.mpr hab)

private lemma unitUpper_re_ne {a b x y : ℝ} (hab : a < b) (hxy : x ≠ y) :
    (joukowskyUnitUpper a b x).re ≠ (joukowskyUnitUpper a b y).re := fun h ↦ hxy <| by
  rw [(joukowskyUnitUpper_re_im a b x).1, (joukowskyUnitUpper_re_im a b y).1] at h
  field_simp [(sub_pos.mpr hab).ne'] at h; linarith

private lemma hasDerivAt_unitUpper {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (joukowskyUnitUpper a b) (-Complex.I * joukowskyUnitUpper a b x /
      (Real.sqrt ((x - a) * (b - x)) : ℂ)) x := by
  set S := Real.sqrt ((x - a) * (b - x)); have hba : (b - a : ℝ) ≠ 0 := (sub_pos.mpr hab).ne'
  have hp : 0 < (x - a) * (b - x) := mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
  have hS : S ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hu : HasDerivAt (fun t ↦ (2 * t - (a + b)) / (b - a)) (2 / (b - a)) x :=
    ((((hasDerivAt_id x).const_mul 2).sub_const (a + b)).div_const (b - a)).congr_deriv (by ring)
  have hv : HasDerivAt (fun t ↦ 2 * Real.sqrt ((t - a) * (b - t)) / (b - a))
      ((a + b - 2 * x) / ((b - a) * S)) x :=
    (((TauCeti.hasDerivAt_sqrt_mul_sub_mul_sub hx).const_mul 2).div_const (b - a)).congr_deriv
      (by dsimp [S]; field_simp [hba, hS])
  rw [show joukowskyUnitUpper a b = fun t ↦ (((2 * t - (a + b)) / (b - a) : ℝ) : ℂ) +
      ((2 * Real.sqrt ((t - a) * (b - t)) / (b - a) : ℝ) : ℂ) * Complex.I from
    funext (joukowskyUnitUpper_def a b)]
  refine (hu.ofReal_comp.add (hv.ofReal_comp.mul_const Complex.I)).congr_deriv ?_
  dsimp only; push_cast
  field_simp [sub_ne_zero.mpr (Complex.ofReal_inj.ne.mpr hab.ne'),
    Complex.ofReal_ne_zero.mpr hS]
  dsimp only [S]; ring_nf; rw [Complex.I_sq]; ring

/-- Derivative of `thetaOneInverseH c` on `(0, 4c)`. -/
theorem hasDerivAt_thetaOneInverseH {c x : ℝ} (hc : 0 < c) (hx : x ∈ Set.Ioo 0 (4 * c)) :
    HasDerivAt (thetaOneInverseH c) (-Complex.I * thetaOneInverseH c x /
      (Real.sqrt (x * (4 * c - x)) : ℂ)) x := by
  simpa [joukowskyUnitUpper_hardEdge hc.ne', sub_zero] using hasDerivAt_unitUpper (by linarith) hx

private lemma hardEdgeKernelPhi_smul {R x y : ℝ} {h : ℝ → ℂ} (hR : R ≠ 0)
    (hd : DifferentiableAt ℝ h x) :
    hardEdgeKernelPhi (fun t ↦ (R : ℂ) * h t) x y = hardEdgeKernelPhi h x y := by
  have hc : DifferentiableAt ℝ (fun u ↦ starRingEnd ℂ (h u)) x :=
    (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt).differentiableAt
  rw [hardEdgeKernelPhi_def, hardEdgeKernelPhi_def,
    show (fun u ↦ starRingEnd ℂ ((R : ℂ) * h u)) = fun u ↦ (R : ℂ) * starRingEnd ℂ (h u) by
      ext u; simp,
    deriv_const_mul _ hc]
  simp only [map_mul, Complex.conj_ofReal]
  rw [show (((R : ℂ) * h y - (R : ℂ) * starRingEnd ℂ (h x))⁻¹ +
      ((R : ℂ) * starRingEnd ℂ (h y) - (R : ℂ) * starRingEnd ℂ (h x))⁻¹) *
        ((R : ℂ) * deriv (fun u ↦ starRingEnd ℂ (h u)) x) = ((h y - starRingEnd ℂ (h x))⁻¹ +
      (starRingEnd ℂ (h y) - starRingEnd ℂ (h x))⁻¹) * deriv (fun u ↦ starRingEnd ℂ (h u)) x by
      field_simp [Complex.ofReal_ne_zero.mpr hR] ]

private lemma hardEdgeKernelChi_smul {R x y : ℝ} {h : ℝ → ℂ} (hR : R ≠ 0)
    (hd : DifferentiableAt ℝ h x) :
    hardEdgeKernelChi (fun t ↦ (R : ℂ) * h t) x y = hardEdgeKernelChi h x y := by
  rw [hardEdgeKernelChi_def, hardEdgeKernelChi_def, deriv_const_mul _ hd]
  simp only [map_mul, Complex.conj_ofReal]
  rw [show (((R : ℂ) * starRingEnd ℂ (h y) - (R : ℂ) * h x)⁻¹ -
      ((R : ℂ) * h y - (R : ℂ) * h x)⁻¹) * ((R : ℂ) * deriv h x) =
      ((starRingEnd ℂ (h y) - h x)⁻¹ - (h y - h x)⁻¹) * deriv h x by
      field_simp [Complex.ofReal_ne_zero.mpr hR] ]

private lemma hardEdgeKernelPhi_unitUpper {a b x y : ℝ} (hab : a < b) (hx : x ∈ Set.Ioo a b)
    (hy : y ∈ Set.Ioo a b) (hxy : x ≠ y) :
    hardEdgeKernelPhi (joukowskyUnitUpper a b) x y = -1 / Real.sqrt ((x - a) * (b - x)) := by
  set sx := joukowskyUnitUpper a b x; set sy := joukowskyUnitUpper a b y
  set S := Real.sqrt ((x - a) * (b - x))
  have hS : S ≠ 0 := (Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))).ne'
  have hdiv_re {w z : ℂ} (hw : Complex.normSq w = 1) (hz : Complex.normSq z = 1) (hwz : w ≠ z) :
      (z / (w - z)).re = -(1 / 2 : ℝ) := by
    have hre := congr_arg Complex.re (show z / (w - z) + starRingEnd ℂ (z / (w - z)) = -1 by
      rw [map_div₀, map_sub, conj_eq_inv_of_normSq hw, conj_eq_inv_of_normSq hz]
      field_simp [show w ≠ 0 from fun h ↦ by simp [h] at hw,
        show z ≠ 0 from fun h ↦ by simp [h] at hz, sub_ne_zero.mpr hwz]; ring)
    rw [Complex.add_re, Complex.conj_re, Complex.neg_re, Complex.one_re] at hre; linarith
  have h1 : sy ≠ starRingEnd ℂ sx := fun h ↦ by
    have him := congr_arg Complex.im h; rw [Complex.conj_im] at him
    linarith [unitUpper_im_pos hab hx, unitUpper_im_pos hab hy]
  have h2 : starRingEnd ℂ sy ≠ starRingEnd ℂ sx := fun h ↦ unitUpper_re_ne hab hxy.symm <| by
    simpa [Complex.conj_re] using congr_arg Complex.re h
  have hd : deriv (fun t ↦ starRingEnd ℂ (joukowskyUnitUpper a b t)) x =
      Complex.I * starRingEnd ℂ sx / S := by
    have hc := (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_unitUpper hab hx)).deriv
    change deriv (fun t ↦ starRingEnd ℂ (joukowskyUnitUpper a b t)) x =
      starRingEnd ℂ (-Complex.I * sx / (S : ℂ)) at hc
    rw [hc, map_div₀, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]; ring
  have hnsx := joukowskyUnitUpper_normSq hab ⟨hx.1.le, hx.2.le⟩
  have hnsy := joukowskyUnitUpper_normSq hab ⟨hy.1.le, hy.2.le⟩
  rw [hardEdgeKernelPhi_def, hd, show ((sy - starRingEnd ℂ sx)⁻¹ +
        (starRingEnd ℂ sy - starRingEnd ℂ sx)⁻¹) * (Complex.I * starRingEnd ℂ sx / (S : ℂ)) =
      ((S : ℂ)⁻¹) * (Complex.I * (starRingEnd ℂ sx / (sy - starRingEnd ℂ sx) +
        starRingEnd ℂ sx / (starRingEnd ℂ sy - starRingEnd ℂ sx))) by
      field_simp [Complex.ofReal_ne_zero.mpr hS],
    ← Complex.ofReal_inv, Complex.im_ofReal_mul, Complex.I_mul_im, Complex.add_re,
    hdiv_re hnsy (by simpa using hnsx) h1, hdiv_re (by simpa using hnsy) (by simpa using hnsx) h2]
  ring

private lemma hardEdgeKernelChi_unitUpper {a b x y : ℝ} (hab : a < b) (hx : x ∈ Set.Ioo a b)
    (hy : y ∈ Set.Ioo a b) (hxy : x ≠ y) :
    hardEdgeKernelChi (joukowskyUnitUpper a b) x y =
      Real.sqrt ((y - a) * (b - y)) / ((x - y) * Real.sqrt ((x - a) * (b - x))) := by
  set sx := joukowskyUnitUpper a b x; set sy := joukowskyUnitUpper a b y
  set S := Real.sqrt ((x - a) * (b - x))
  have hba : (b - a : ℝ) ≠ 0 := (sub_pos.mpr hab).ne'
  have hS : S ≠ 0 := (Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))).ne'
  have hsx_mul : sx * starRingEnd ℂ sx = 1 := by
    rw [Complex.mul_conj, joukowskyUnitUpper_normSq hab ⟨hx.1.le, hx.2.le⟩, Complex.ofReal_one]
  have hsy_mul : sy * starRingEnd ℂ sy = 1 := by
    rw [Complex.mul_conj, joukowskyUnitUpper_normSq hab ⟨hy.1.le, hy.2.le⟩, Complex.ofReal_one]
  have hre : sx.re ≠ sy.re := unitUpper_re_ne hab hxy
  have h1 : starRingEnd ℂ sy - sx ≠ 0 :=
    fun h ↦ hre (by have := congr_arg Complex.re h; simp at this; linarith)
  have h2 : sy - sx ≠ 0 :=
    fun h ↦ hre (by have := congr_arg Complex.re h; simp at this; linarith)
  have hden : (starRingEnd ℂ sy - sx) * (sy - sx) * starRingEnd ℂ sx =
      ((2 * (sx.re - sy.re) : ℝ) : ℂ) := by
    have hax : sx + starRingEnd ℂ sx = 2 * (sx.re : ℂ) := by
      rw [Complex.add_conj]; push_cast; rfl
    have hay : sy + starRingEnd ℂ sy = 2 * (sy.re : ℂ) := by
      rw [Complex.add_conj]; push_cast; rfl
    calc (starRingEnd ℂ sy - sx) * (sy - sx) * starRingEnd ℂ sx
        = (sy * starRingEnd ℂ sy) * starRingEnd ℂ sx - (sy + starRingEnd ℂ sy) *
            (sx * starRingEnd ℂ sx) + sx * (sx * starRingEnd ℂ sx) := by ring
      _ = ((2 * (sx.re - sy.re) : ℝ) : ℂ) := by
          rw [hsy_mul, hsx_mul]; push_cast; linear_combination hax - hay
  rw [hardEdgeKernelChi_def, (hasDerivAt_unitUpper hab hx).deriv,
    show ((starRingEnd ℂ sy - sx)⁻¹ - (sy - sx)⁻¹) * (-Complex.I * sx / (S : ℂ)) =
      (S : ℂ)⁻¹ * (((-Complex.I * (sy - starRingEnd ℂ sy)) * (sx * starRingEnd ℂ sx)) /
        ((starRingEnd ℂ sy - sx) * (sy - sx) * starRingEnd ℂ sx)) by
      have hsx0 : starRingEnd ℂ sx ≠ 0 := fun h ↦ by simp [h] at hsx_mul
      field_simp [Complex.ofReal_ne_zero.mpr hS, h1, h2, hsx0]; ring,
    Complex.sub_conj, hsx_mul, hden, mul_one,
    show -Complex.I * (((2 * sy.im : ℝ) : ℂ) * Complex.I) = ((2 * sy.im : ℝ) : ℂ) by
      ring_nf; rw [Complex.I_sq]; ring,
    show ((2 * sy.im : ℝ) : ℂ) / ((2 * (sx.re - sy.re) : ℝ) : ℂ) =
      ((sy.im / (sx.re - sy.re) : ℝ) : ℂ) by push_cast; field_simp [sub_ne_zero.mpr hre],
    ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  dsimp only [sx, sy, S]
  rw [(joukowskyUnitUpper_re_im a b y).2, (joukowskyUnitUpper_re_im a b x).1,
    (joukowskyUnitUpper_re_im a b y).1,
    show (2 * x - (a + b)) / (b - a) - (2 * y - (a + b)) / (b - a) = 2 * (x - y) / (b - a) by
      field_simp [hba]; ring]
  field_simp [hba, hS, sub_ne_zero.mpr hxy]

/-- Closed form of `hardEdgeKernelPhi (thetaOneInverseH c) x y` on `(0, 4c)`. -/
theorem hardEdgeKernelPhi_thetaOneInverseH {c x y : ℝ} (hc : 0 < c)
    (hx : x ∈ Set.Ioo 0 (4 * c)) (hy : y ∈ Set.Ioo 0 (4 * c)) (hxy : x ≠ y) :
    hardEdgeKernelPhi (thetaOneInverseH c) x y = -1 / Real.sqrt (x * (4 * c - x)) := by
  simpa [joukowskyUnitUpper_hardEdge hc.ne'] using
    hardEdgeKernelPhi_unitUpper (by linarith) hx hy hxy

/-- Closed form of `hardEdgeKernelChi (thetaOneInverseH c) x y` on `(0, 4c)`. -/
theorem hardEdgeKernelChi_thetaOneInverseH {c x y : ℝ} (hc : 0 < c)
    (hx : x ∈ Set.Ioo 0 (4 * c)) (hy : y ∈ Set.Ioo 0 (4 * c)) (hxy : x ≠ y) :
    hardEdgeKernelChi (thetaOneInverseH c) x y =
      Real.sqrt (y * (4 * c - y)) / ((x - y) * Real.sqrt (x * (4 * c - x))) := by
  simpa [joukowskyUnitUpper_hardEdge hc.ne'] using
    hardEdgeKernelChi_unitUpper (by linarith) hx hy hxy

/-- Closed form of `hardEdgeKernelPhi (thetaOneSoftInverseH a b) x y` on `(a, b)`. -/
theorem hardEdgeKernelPhi_thetaOneSoftInverseH {a b x y : ℝ} (ha : 0 < a) (hab : a < b)
    (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) (hxy : x ≠ y) :
    hardEdgeKernelPhi (thetaOneSoftInverseH a b) x y = -1 / Real.sqrt ((x - a) * (b - x)) := by
  rw [show thetaOneSoftInverseH a b = fun t ↦
      (((Real.sqrt b + Real.sqrt a) / (Real.sqrt b - Real.sqrt a) : ℝ) : ℂ) *
        joukowskyUnitUpper a b t from funext fun t ↦ by
          rw [thetaOneSoftInverseH_def, joukowskyUnitUpper_def],
    hardEdgeKernelPhi_smul
      (div_pos (by positivity) (sub_pos.mpr (Real.sqrt_lt_sqrt ha.le hab))).ne'
      (hasDerivAt_unitUpper hab hx).differentiableAt,
    hardEdgeKernelPhi_unitUpper hab hx hy hxy]

/-- Closed form of `hardEdgeKernelChi (thetaOneSoftInverseH a b) x y` on `(a, b)`. -/
theorem hardEdgeKernelChi_thetaOneSoftInverseH {a b x y : ℝ} (ha : 0 < a) (hab : a < b)
    (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) (hxy : x ≠ y) :
    hardEdgeKernelChi (thetaOneSoftInverseH a b) x y =
      Real.sqrt ((y - a) * (b - y)) / ((x - y) * Real.sqrt ((x - a) * (b - x))) := by
  rw [show thetaOneSoftInverseH a b = fun t ↦
      (((Real.sqrt b + Real.sqrt a) / (Real.sqrt b - Real.sqrt a) : ℝ) : ℂ) *
        joukowskyUnitUpper a b t from funext fun t ↦ by
          rw [thetaOneSoftInverseH_def, joukowskyUnitUpper_def],
    hardEdgeKernelChi_smul
      (div_pos (by positivity) (sub_pos.mpr (Real.sqrt_lt_sqrt ha.le hab))).ne'
      (hasDerivAt_unitUpper hab hx).differentiableAt,
    hardEdgeKernelChi_unitUpper hab hx hy hxy]

/-! ### 2. Core `sqrt`-Quadratic & Cauchy Principal Value Integrals -/

private lemma integral_sq_sub_mid_div_sqrt_quad {a b : ℝ} (hab : a < b) :
    ∫ x in a..b, x * (x - (a + b) / 2) / Real.sqrt ((x - a) * (b - x)) =
      Real.pi * (b - a) ^ 2 / 8 := by
  let m := (a + b) / 2; let d2 := (b - a) ^ 2 / 8
  let G : ℝ → ℝ := fun x ↦ -(x + m) / 2 * Real.sqrt ((x - a) * (b - x))
  have i0 := TauCeti.intervalIntegrable_one_div_sqrt_mul_sub_mul_sub (a := a) (b := b)
  have h1 : IntervalIntegrable (fun x ↦ x * (x - m) / Real.sqrt ((x - a) * (b - x))) volume a b :=
    by convert i0.continuousOn_mul (by fun_prop : ContinuousOn (fun x : ℝ ↦ x * (x - m)) [[a, b]])
        using 1; ext x; ring
  have h2 : IntervalIntegrable (fun x ↦ d2 / Real.sqrt ((x - a) * (b - x))) volume a b := by
    simpa [div_eq_mul_inv] using i0.const_mul d2
  have hcontG : Continuous G :=
    ((continuous_id.add continuous_const).neg.div_const 2).mul
      (Real.continuous_sqrt.comp ((continuous_id.sub continuous_const).mul
        (continuous_const.sub continuous_id)))
  have hz := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hcontG.continuousOn
    (fun x hx ↦ by
      have hp := mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
      have hlin : HasDerivAt (fun t : ℝ ↦ -(t + m) / 2) (-1 / 2) x :=
        (((hasDerivAt_id x).add_const m).neg.div_const 2).congr_deriv (by ring)
      exact (hlin.mul (TauCeti.hasDerivAt_sqrt_mul_sub_mul_sub hx)).congr_deriv (by
        dsimp [m, d2]; field_simp [(Real.sqrt_pos.mpr hp).ne']
        rw [Real.sq_sqrt hp.le]; ring)) (h1.sub h2)
  simp only [G, sub_self, mul_zero, Real.sqrt_zero, zero_mul] at hz
  rw [intervalIntegral.integral_sub h1 h2, sub_eq_zero] at hz
  rw [hz, show (fun x ↦ d2 / Real.sqrt ((x - a) * (b - x))) =
      fun x ↦ d2 * (1 / Real.sqrt ((x - a) * (b - x))) by ext x; ring,
    intervalIntegral.integral_const_mul, TauCeti.integral_one_div_sqrt_mul_sub_mul_sub hab]
  dsimp [d2]; ring

private lemma intervalIntegrable_inv_sub_sqrt {a b y u v : ℝ} (hab : a < b) (huv : u ≤ v)
    (hau : a ≤ u) (hvb : v ≤ b) (hy : y ∉ Set.Icc u v) :
    IntervalIntegrable (fun x ↦ ((x - y) * Real.sqrt ((x - a) * (b - x)))⁻¹) volume u v := by
  have hc : ContinuousOn (fun x : ℝ ↦ (x - y)⁻¹) [[u, v]] := ContinuousOn.inv₀ (by fun_prop)
    fun x hx _ ↦ hy (uIcc_of_le huv ▸ hx |>.imp (fun h ↦ by linarith) (fun h ↦ by linarith))
  convert ((TauCeti.intervalIntegrable_one_div_sqrt_mul_sub_mul_sub (a := a) (b := b)).mono_set
    (by rw [uIcc_of_le huv, uIcc_of_le hab.le]; exact Set.Icc_subset_Icc hau hvb)).continuousOn_mul
    hc using 1; ext x; rw [mul_inv]; ring

private lemma tendsto_pv_inv_sub_mul_sqrt_quad {a b y : ℝ} (hy : y ∈ Set.Ioo a b) :
    Tendsto (fun ε : ℝ ↦
      (∫ x in a..(y - ε), ((x - y) * Real.sqrt ((x - a) * (b - x)))⁻¹) +
      (∫ x in (y + ε)..b, ((x - y) * Real.sqrt ((x - a) * (b - x)))⁻¹)) (𝓝[>] 0) (𝓝 0) := by
  have hab : a < b := hy.1.trans hy.2; have hba : 0 < b - a := sub_pos.mpr hab
  let Sy := Real.sqrt ((y - a) * (b - y))
  have hSy_pos : 0 < Sy := Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hy.1) (sub_pos.mpr hy.2))
  let F : ℝ → ℝ := fun x ↦
    (x - a) * (b - y) + (y - a) * (b - x) + 2 * Sy * Real.sqrt ((x - a) * (b - x))
  have hF_pos : ∀ x ∈ Set.Icc a b, 0 < F x := fun x hx ↦ add_pos_of_pos_of_nonneg (by
    rcases le_total x y with h | h
    · linarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hy.2).le,
        mul_pos (sub_pos.mpr hy.1) (sub_pos.mpr (h.trans_lt hy.2))]
    · linarith [mul_pos (sub_pos.mpr (hy.1.trans_le h)) (sub_pos.mpr hy.2),
        mul_nonneg (sub_pos.mpr hy.1).le (sub_nonneg.mpr hx.2)]) (by positivity)
  have hF_cont : Continuous F := by unfold F; fun_prop
  have hF_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt F
      ((b - y) - (y - a) + Sy * (a + b - 2 * x) / Real.sqrt ((x - a) * (b - x))) x := fun x hx ↦
    (((((hasDerivAt_id x).sub_const a).mul_const (b - y)).add (((hasDerivAt_const x b).sub
      (hasDerivAt_id x)).const_mul (y - a))).add ((TauCeti.hasDerivAt_sqrt_mul_sub_mul_sub
        hx).const_mul (2 * Sy))).congr_deriv (by ring)
  let L : ℝ → ℝ := fun x ↦ Sy⁻¹ * (Real.log (x - y) - Real.log (F x))
  have hI {u v : ℝ} (huv : u ≤ v) (hau : a ≤ u) (hvb : v ≤ b) (hyuv : y ∉ Set.Icc u v) :
      ∫ x in u..v, ((x - y) * Real.sqrt ((x - a) * (b - x)))⁻¹ = L v - L u := by
    have hcont_sub : ContinuousOn (fun x : ℝ ↦ Real.log (x - y)) (Set.Icc u v) :=
      (continuous_id.sub continuous_const).continuousOn.log fun x hx h0 ↦ by
        simp only [Pi.sub_apply, id_eq] at h0; rw [sub_eq_zero.mp h0] at hx; exact hyuv hx
    have hcont_F : ContinuousOn (fun x : ℝ ↦ Real.log (F x)) (Set.Icc u v) :=
      hF_cont.continuousOn.log fun x hx ↦
        (hF_pos x ⟨hau.trans hx.1, hx.2.trans hvb⟩).ne'
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
      (by simpa only [L, Pi.sub_apply] using (hcont_sub.sub hcont_F).const_mul Sy⁻¹)
      (fun x hx ↦ ?_) (intervalIntegrable_inv_sub_sqrt hab huv hau hvb hyuv)
    have hx' : x ∈ Set.Ioo a b := ⟨hau.trans_lt hx.1, lt_of_lt_of_le hx.2 hvb⟩
    have hxy : x ≠ y := fun h ↦ hyuv ⟨h ▸ hx.1.le, h ▸ hx.2.le⟩
    have hp := mul_pos (sub_pos.mpr hx'.1) (sub_pos.mpr hx'.2)
    have hQ := (Real.sqrt_pos.mpr hp).ne'; have hFx := (hF_pos x ⟨hx'.1.le, hx'.2.le⟩).ne'
    refine (((((hasDerivAt_id x).sub_const y).log (sub_ne_zero.mpr hxy)).sub
      ((hF_deriv x hx').log hFx)).const_mul Sy⁻¹).congr_deriv ?_
    have h_alg :
        F x * Real.sqrt ((x - a) * (b - x)) -
          (x - y) * (((b - y) - (y - a)) * Real.sqrt ((x - a) * (b - x)) +
            Sy * (a + b - 2 * x)) = Sy * F x := by
      dsimp [F]; linear_combination 2 * Sy * Real.sq_sqrt hp.le -
        2 * Real.sqrt ((x - a) * (b - x)) *
          Real.sq_sqrt (mul_pos (sub_pos.mpr hy.1) (sub_pos.mpr hy.2)).le
    simp only [id_eq]; field_simp [hSy_pos.ne', sub_ne_zero.mpr hxy, hQ, hFx]; linarith [h_alg]
  have hLa_eq_Lb : L b = L a := by
    dsimp [L, F]; simp only [sub_self, zero_mul, zero_add, mul_zero, add_zero, Real.sqrt_zero]
    rw [show a - y = -(y - a) by ring, Real.log_neg_eq_log,
      Real.log_mul (sub_pos.mpr hy.1).ne' hba.ne',
      Real.log_mul hba.ne' (sub_pos.mpr hy.2).ne']; ring
  have hev_sum : (fun ε : ℝ ↦ (∫ x in a..(y - ε), ((x - y) * Real.sqrt ((x - a) * (b - x)))⁻¹) +
      (∫ x in (y + ε)..b, ((x - y) * Real.sqrt ((x - a) * (b - x)))⁻¹)) =ᶠ[𝓝[>] 0]
      fun ε ↦ Sy⁻¹ * (Real.log (F (y + ε)) - Real.log (F (y - ε))) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.mpr hy.1) (sub_pos.mpr hy.2))] with ε hε
    rw [hI (by linarith [hε.2, min_le_left (y - a) (b - y)]) le_rfl (by linarith [hε.1, hy.2])
        (fun h ↦ by linarith [h.2, hε.1]),
      hI (by linarith [hε.2, min_le_right (y - a) (b - y)]) (by linarith [hy.1, hε.1]) le_rfl
        (fun h ↦ by linarith [h.1, hε.1]), hLa_eq_Lb]
    dsimp [L]
    rw [show y - ε - y = -ε by ring, show y + ε - y = ε by ring, Real.log_neg_eq_log]; ring
  have hlog := (hF_cont.continuousAt.log (hF_pos y ⟨hy.1.le, hy.2.le⟩).ne').tendsto
  simpa [sub_self, mul_zero] using (((tendsto_const_nhds (x := Sy⁻¹)).mul
    ((hlog.comp (tendsto_nhdsGT_const y).1).sub (hlog.comp (tendsto_nhdsGT_const y).2))).congr'
      hev_sum.symm)

private lemma tendsto_split_integral_of_integrable {g : ℝ → ℝ} {a b y : ℝ}
    (hy : y ∈ Set.Ioo a b) (hg : IntervalIntegrable g volume a b) :
    Tendsto (fun ε : ℝ ↦ (∫ x in a..(y - ε), g x) + ∫ x in (y + ε)..b, g x)
      (𝓝[>] 0) (𝓝 (∫ x in a..b, g x)) := by
  have hab : a ≤ b := (hy.1.trans hy.2).le
  have h1 := ((intervalIntegral.continuousOn_primitive_interval' hg left_mem_uIcc).continuousAt
    ((uIcc_of_le hab).symm ▸ Icc_mem_nhds hy.1 hy.2)).tendsto.comp (tendsto_nhdsGT_const y).2
  have h2 :=
    (((intervalIntegral.continuousOn_primitive_interval' hg right_mem_uIcc).continuousAt
      ((uIcc_of_le hab).symm ▸ Icc_mem_nhds hy.1 hy.2)).tendsto.comp (tendsto_nhdsGT_const y).1).neg
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg.mono_set (by
      rw [uIcc_of_le hy.1.le, uIcc_of_le hab]; exact Set.Icc_subset_Icc le_rfl hy.2.le))
    (hg.mono_set (by
      rw [uIcc_of_le hy.2.le, uIcc_of_le hab]; exact Set.Icc_subset_Icc hy.1.le le_rfl))]
  have hsum := h1.add h2
  simp only [Function.comp_def, intervalIntegral.integral_symm b y] at hsum ⊢
  simpa [intervalIntegral.integral_symm b] using hsum

private lemma tendsto_cauchyPV_linear_chi (g : ℝ → ℝ) {a b y A B C : ℝ} (hy : y ∈ Set.Ioo a b)
    (hg : ∀ x ∈ Set.Ioo a b, x ≠ y → g x = A * ((x - y) * Real.sqrt ((x - a) * (b - x)))⁻¹ +
      (B * x + C) / Real.sqrt ((x - a) * (b - x))) :
    Tendsto (fun ε : ℝ ↦ (∫ x in a..(y - ε), g x) + ∫ x in (y + ε)..b, g x)
      (𝓝[>] 0) (𝓝 (B * (Real.pi * (a + b) / 2) + C * Real.pi)) := by
  have hab : a < b := hy.1.trans hy.2
  have i1 := TauCeti.intervalIntegrable_one_div_sqrt_mul_sub_mul_sub (a := a) (b := b)
  have i2 := TauCeti.intervalIntegrable_div_sqrt_mul_sub_mul_sub (a := a) (b := b)
  let r : ℝ → ℝ := fun x ↦ (B * x + C) / Real.sqrt ((x - a) * (b - x))
  have hr_int : IntervalIntegrable r volume a b := by
    convert (i2.const_mul B).add (i1.const_mul C) using 1; ext x; dsimp [r]; ring
  have hr_val : ∫ x in a..b, r x = B * (Real.pi * (a + b) / 2) + C * Real.pi := by
    rw [show r = fun x ↦ B * (x / Real.sqrt ((x - a) * (b - x))) +
        C * (1 / Real.sqrt ((x - a) * (b - x))) by ext x; dsimp [r]; ring,
      intervalIntegral.integral_add (i2.const_mul B) (i1.const_mul C),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      TauCeti.integral_div_sqrt_mul_sub_mul_sub hab,
      TauCeti.integral_one_div_sqrt_mul_sub_mul_sub hab]
  have hseg {u v : ℝ} (huv : u ≤ v) (hau : a ≤ u) (hvb : v ≤ b) (hyuv : y ∉ Set.Icc u v) :
      ∫ x in u..v, g x = A * (∫ x in u..v, ((x - y) * Real.sqrt ((x - a) * (b - x)))⁻¹) +
        ∫ x in u..v, r x := by
    have hsub : Set.uIcc u v ⊆ Set.uIcc a b := by
      rw [uIcc_of_le huv, uIcc_of_le hab.le]; exact Set.Icc_subset_Icc hau hvb
    have hae : ∀ᵐ x : ℝ, x ∈ Ι u v →
        g x = A * ((x - y) * Real.sqrt ((x - a) * (b - x)))⁻¹ + r x :=
      (ae_ne b).mono fun x hnb hx ↦ by
        rw [uIoc_of_le huv] at hx
        exact hg x ⟨hau.trans_lt hx.1, (hx.2.trans hvb).lt_of_ne hnb⟩
          fun h ↦ hyuv ⟨h ▸ hx.1.le, h ▸ hx.2⟩
    rw [intervalIntegral.integral_congr_ae hae,
      intervalIntegral.integral_add
        ((intervalIntegrable_inv_sub_sqrt hab huv hau hvb hyuv).const_mul A)
        (hr_int.mono_set hsub), intervalIntegral.integral_const_mul]
  have hev : (fun ε : ℝ ↦ (∫ x in a..(y - ε), g x) + ∫ x in (y + ε)..b, g x) =ᶠ[𝓝[>] 0]
      fun ε ↦ A * ((∫ x in a..(y - ε), ((x - y) * Real.sqrt ((x - a) * (b - x)))⁻¹) +
          ∫ x in (y + ε)..b, ((x - y) * Real.sqrt ((x - a) * (b - x)))⁻¹) +
        ((∫ x in a..(y - ε), r x) + ∫ x in (y + ε)..b, r x) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.mpr hy.1) (sub_pos.mpr hy.2))] with ε hε
    rw [hseg (by linarith [hε.2, min_le_left (y - a) (b - y)]) le_rfl (by linarith [hε.1, hy.2])
        (fun h ↦ by linarith [h.2, hε.1]),
      hseg (by linarith [hε.2, min_le_right (y - a) (b - y)]) (by linarith [hy.1, hε.1]) le_rfl
        (fun h ↦ by linarith [h.1, hε.1])]; ring
  simpa using (((tendsto_pv_inv_sub_mul_sqrt_quad hy).const_mul A).add
    (hr_val ▸ tendsto_split_integral_of_integrable hy hr_int)).congr' hev.symm

/-! ### 3. Repaired Eqs. (2.14), (2.17), (B13), (B16) and Case-1 Disproofs -/

private lemma integralEqRHSOp_of_cancel {V' f : ℝ → ℝ} {h : ℝ → ℂ} {a b γ y : ℝ}
    (hγ : 0 < γ) (hc : 1 + (2 * Real.pi)⁻¹ * ∫ x in a..b, f x * hardEdgeKernelPhi h x y = 0)
    (hA3 : (1 + γ) * f y = 2 * V' y * y) : integralEqRHSOp V' h a b γ f y = f y := by
  rw [integralEqRHSOp_def, hc, mul_zero, sub_zero, ← hA3]
  field_simp [(by linarith : (1 + γ : ℝ) ≠ 0)]

private lemma integralEqRHSPrinted_of_cancel {V' f : ℝ → ℝ} {h : ℝ → ℂ} {a b γ y : ℝ}
    (hγ : 0 < γ) (hγ1 : γ ≠ 1) (hfy : f y ≠ 0)
    (hc : 1 + (2 * Real.pi)⁻¹ * ∫ x in a..b, f x * hardEdgeKernelPhi h x y = 0)
    (hA3 : (1 + γ) * f y = 2 * V' y * y) :
    integralEqRHSPrinted V' h a b γ f y = ((1 + γ) / (2 * γ)) * f y ∧
      integralEqRHSPrinted V' h a b γ f y ≠ f y := by
  rw [integralEqRHSPrinted_def, hc, mul_zero, sub_zero]
  have hV : V' y * y = ((1 + γ) / 2) * f y := by linarith
  refine ⟨by rw [hV]; ring, fun hEq ↦ hγ1 ?_⟩
  have h1 : (1 + γ) / (2 * γ) = 1 :=
    mul_right_cancel₀ hfy (by rw [hV] at hEq; field_simp [hγ.ne'] at hEq ⊢; linarith)
  field_simp [hγ.ne'] at h1; linarith

/-- Repaired hard-edge integral cancellation `1 + (2π)⁻¹ ∫₀^{4c} (x/c) φ(x, y) dx = 0`. -/
theorem thetaOne_phi_integral_cancel {c y : ℝ} (hc : 0 < c) (hy : y ∈ Set.Ioo 0 (4 * c)) :
    1 + (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(4 * c),
      (thetaOneTestF c x * hardEdgeKernelPhi (thetaOneInverseH c) x y) = 0 := by
  have hae : ∀ᵐ x : ℝ, x ∈ Ι 0 (4 * c) →
      thetaOneTestF c x * hardEdgeKernelPhi (thetaOneInverseH c) x y =
        -c⁻¹ * (x / Real.sqrt ((x - 0) * (4 * c - x))) :=
    ((ae_ne (4 * c)).and (ae_ne y)).mono fun x ⟨hb, hxy⟩ hx ↦ by
      rw [uIoc_of_le (by linarith)] at hx
      rw [thetaOneTestF_def, hardEdgeKernelPhi_thetaOneInverseH hc ⟨hx.1, hx.2.lt_of_ne hb⟩ hy hxy,
        sub_zero]; ring
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
    TauCeti.integral_div_sqrt_mul_sub_mul_sub (by linarith : (0 : ℝ) < 4 * c)]
  field_simp [hc.ne', Real.pi_ne_zero]; ring

/-- Repaired Eq. (2.14) at `\theta = 1` for `V(x) = 2x` (`c = (1 + γ)/4`, `b = 1 + γ`). -/
theorem hardEdgeIntegralRHSOp_thetaOne_linearTwo {γ y : ℝ} (hγ : 0 < γ)
    (hy : y ∈ Set.Ioo 0 (1 + γ)) :
    hardEdgeIntegralRHSOp (fun _ ↦ 2) (thetaOneInverseH ((1 + γ) / 4)) (1 + γ) γ
      (fun x ↦ (4 / (1 + γ)) * x) y = (4 / (1 + γ)) * y := by
  have hphi := thetaOne_phi_integral_cancel (c := (1 + γ) / 4) (by linarith)
    (by ring_nf at hy ⊢; exact hy)
  simp_rw [thetaOneTestF_linearTwo, show 4 * ((1 + γ) / 4) = 1 + γ by ring] at hphi
  rw [hardEdgeIntegralRHSOp_def]
  exact integralEqRHSOp_of_cancel hγ hphi (by field_simp [(by linarith : (1 + γ : ℝ) ≠ 0)]; ring)

/-- Repaired Eq. (2.14) at `\theta = 1` for Laguerre potential `V(x) = ((1 + γ)/2) x`. -/
theorem hardEdgeIntegralRHSOp_thetaOne_laguerre {γ y : ℝ} (hγ : 0 < γ) (hy : y ∈ Set.Ioo 0 4) :
    hardEdgeIntegralRHSOp (fun _ ↦ (1 + γ) / 2) (thetaOneInverseH 1) 4 γ id y = y := by
  have hphi := thetaOne_phi_integral_cancel (c := 1) one_pos (by simpa using hy)
  simp only [thetaOneTestF_one, show (4 * (1 : ℝ)) = 4 by norm_num] at hphi
  rw [hardEdgeIntegralRHSOp_def]
  exact integralEqRHSOp_of_cancel hγ hphi (by simp only [id_eq]; ring)

/-- Case-1 disproof of printed Eq. (2.14) for `V(x) = 2x`, `γ > 0`, `γ ≠ 1`. -/
theorem refute_hardEdgeIntegralRHSPrinted_thetaOne {γ y : ℝ} (hγ : 0 < γ) (hγ1 : γ ≠ 1)
    (hy : y ∈ Set.Ioo 0 (1 + γ)) :
    hardEdgeIntegralRHSPrinted (fun _ ↦ 2) (thetaOneInverseH ((1 + γ) / 4)) (1 + γ) γ
      (fun x ↦ (4 / (1 + γ)) * x) y = (2 / γ) * y ∧
      hardEdgeIntegralRHSPrinted (fun _ ↦ 2) (thetaOneInverseH ((1 + γ) / 4)) (1 + γ) γ
        (fun x ↦ (4 / (1 + γ)) * x) y ≠ (4 / (1 + γ)) * y := by
  have hphi := thetaOne_phi_integral_cancel (c := (1 + γ) / 4) (by linarith)
    (by ring_nf at hy ⊢; exact hy)
  simp_rw [thetaOneTestF_linearTwo, show 4 * ((1 + γ) / 4) = 1 + γ by ring] at hphi
  have h1γ : (1 + γ : ℝ) ≠ 0 := by linarith
  have hfy : (4 / (1 + γ)) * y ≠ 0 := mul_ne_zero (div_ne_zero (by norm_num) h1γ) hy.1.ne'
  rw [hardEdgeIntegralRHSPrinted_def]
  simpa [show ((1 + γ) / (2 * γ)) * ((4 / (1 + γ)) * y) = (2 / γ) * y by
      field_simp [h1γ]; ring] using
    integralEqRHSPrinted_of_cancel hγ hγ1 hfy hphi (by field_simp [h1γ]; ring)

/-- Soft-edge `\theta = 1` quadratic test function `16 x (x - (a + b) / 2) / (b - a)^2`. -/
def thetaOneSoftF (a b x : ℝ) : ℝ := 16 * x * (x - (a + b) / 2) / (b - a) ^ 2

/-- Definitional expansion of `thetaOneSoftF`. -/
theorem thetaOneSoftF_def (a b x : ℝ) :
    thetaOneSoftF a b x = 16 * x * (x - (a + b) / 2) / (b - a) ^ 2 := by rfl

/-- Soft-edge potential derivative `8 (1 + γ) (x - (a + b) / 2) / (b - a)^2`. -/
def thetaOneSoftVPrime (a b γ x : ℝ) : ℝ := 8 * (1 + γ) / (b - a) ^ 2 * (x - (a + b) / 2)

/-- Definitional expansion of `thetaOneSoftVPrime`. -/
theorem thetaOneSoftVPrime_def (a b γ x : ℝ) :
    thetaOneSoftVPrime a b γ x = 8 * (1 + γ) / (b - a) ^ 2 * (x - (a + b) / 2) := by rfl

/-- Soft-edge integral cancellation `1 + (2π)⁻¹ ∫_a^b thetaOneSoftF a b x * \phi(x, y) dx = 0`. -/
theorem thetaOneSoft_phi_integral_cancel {a b y : ℝ} (ha : 0 < a) (hab : a < b)
    (hy : y ∈ Set.Ioo a b) :
    1 + (2 * Real.pi)⁻¹ * ∫ x in a..b,
      (thetaOneSoftF a b x * hardEdgeKernelPhi (thetaOneSoftInverseH a b) x y) = 0 := by
  have hae : ∀ᵐ x : ℝ, x ∈ Ι a b →
      thetaOneSoftF a b x * hardEdgeKernelPhi (thetaOneSoftInverseH a b) x y =
        -(16 / (b - a) ^ 2) * (x * (x - (a + b) / 2) / Real.sqrt ((x - a) * (b - x))) :=
    ((ae_ne b).and (ae_ne y)).mono fun x ⟨hb, hxy⟩ hx ↦ by
      rw [uIoc_of_le hab.le] at hx
      rw [thetaOneSoftF_def,
        hardEdgeKernelPhi_thetaOneSoftInverseH ha hab ⟨hx.1, hx.2.lt_of_ne hb⟩ hy hxy]; ring
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
    integral_sq_sub_mid_div_sqrt_quad hab]
  field_simp [(sub_pos.mpr hab).ne', Real.pi_ne_zero]; ring

/-- Repaired Eq. (B13) holds identically on `(a, b)` for `0 < a < b` and all `γ > 0`. -/
theorem integralEqRHSOp_thetaOne_soft {a b γ y : ℝ} (ha : 0 < a) (hab : a < b) (hγ : 0 < γ)
    (hy : y ∈ Set.Ioo a b) :
    integralEqRHSOp (thetaOneSoftVPrime a b γ) (thetaOneSoftInverseH a b) a b γ
      (thetaOneSoftF a b) y = thetaOneSoftF a b y :=
  integralEqRHSOp_of_cancel hγ (thetaOneSoft_phi_integral_cancel ha hab hy)
    (by rw [thetaOneSoftF_def, thetaOneSoftVPrime_def]; field_simp [(sub_pos.mpr hab).ne']; ring)

/-- Case-1 disproof of literal printed Eq. (B13) on `(a, b)`. -/
theorem refute_integralEqRHSPrinted_thetaOne_soft {a b γ y : ℝ} (ha : 0 < a) (hab : a < b)
    (hγ : 0 < γ) (hγ1 : γ ≠ 1) (hy : y ∈ Set.Ioo a b) (hym : y ≠ (a + b) / 2) :
    integralEqRHSPrinted (thetaOneSoftVPrime a b γ) (thetaOneSoftInverseH a b) a b γ
      (thetaOneSoftF a b) y = ((1 + γ) / (2 * γ)) * thetaOneSoftF a b y ∧
      integralEqRHSPrinted (thetaOneSoftVPrime a b γ) (thetaOneSoftInverseH a b) a b γ
        (thetaOneSoftF a b) y ≠ thetaOneSoftF a b y := by
  have hba : (b - a : ℝ) ≠ 0 := (sub_pos.mpr hab).ne'
  have hfy : thetaOneSoftF a b y ≠ 0 := by
    rw [thetaOneSoftF_def]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (ha.trans hy.1).ne')
      (sub_ne_zero.mpr hym)) (pow_ne_zero 2 hba)
  exact integralEqRHSPrinted_of_cancel hγ hγ1 hfy (thetaOneSoft_phi_integral_cancel ha hab hy)
    (by rw [thetaOneSoftF_def, thetaOneSoftVPrime_def]; field_simp [hba]; ring)

/-- Totalization guard: raw Bochner `hardEdgeDensityOp` returns `0` because `f * χ` is not
Lebesgue integrable on `[0, 4c]`. -/
theorem not_intervalIntegrable_thetaOne_chi {c y : ℝ} (hc : 0 < c) (hy : y ∈ Set.Ioo 0 (4 * c)) :
    ¬ IntervalIntegrable
        (fun x ↦ thetaOneTestF c x * hardEdgeKernelChi (thetaOneInverseH c) x y) volume 0 (4 * c)
      ∧ hardEdgeDensityOp (thetaOneInverseH c) (4 * c) (thetaOneTestF c) y = 0 := by
  suffices hnot : ¬ IntervalIntegrable
      (fun x ↦ thetaOneTestF c x * hardEdgeKernelChi (thetaOneInverseH c) x y) volume 0 (4 * c) from
    ⟨hnot, by rw [hardEdgeDensityOp_def, densityInversionOp_def,
      intervalIntegral.integral_undef hnot, mul_zero]⟩
  intro hint
  set g : ℝ → ℝ := fun x ↦ thetaOneTestF c x * hardEdgeKernelChi (thetaOneInverseH c) x y
  let Sy := Real.sqrt (y * (4 * c - y)); let K : ℝ := Sy * y / (2 * c ^ 2)
  have hSy : 0 < Sy := Real.sqrt_pos.mpr (mul_pos hy.1 (sub_pos.mpr hy.2))
  have hK : 0 < K := div_pos (mul_pos hSy hy.1) (by positivity)
  have hint_y := hint.mono_set (by
    rw [uIcc_of_le hy.2.le, uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc hy.1.le le_rfl)
  have hlow : ∀ x, y < x → x < 4 * c → K * (x - y)⁻¹ ≤ g x := fun x hxy hxb ↦ by
    have hSx := Real.sqrt_pos.mpr (mul_pos (hy.1.trans hxy) (sub_pos.mpr hxb))
    have hSle : Real.sqrt (x * (4 * c - x)) ≤ 2 * c :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (x - 2 * c)]⟩
    rw [show g x = (Sy * x / (c * Real.sqrt (x * (4 * c - x)))) * (x - y)⁻¹ by
      dsimp [g, Sy]; rw [thetaOneTestF_def,
        hardEdgeKernelChi_thetaOneInverseH hc ⟨hy.1.trans hxy, hxb⟩ hy hxy.ne']
      field_simp [hc.ne', hSx.ne', (sub_pos.mpr hxy).ne'] ]
    exact mul_le_mul_of_nonneg_right (div_le_div₀ (mul_nonneg hSy.le (hy.1.trans hxy).le)
      (mul_le_mul_of_nonneg_left hxy.le hSy.le) (mul_pos hc hSx) (by
        rw [show 2 * c ^ 2 = c * (2 * c) by ring]
        exact mul_le_mul_of_nonneg_left hSle hc.le)) (inv_nonneg.mpr (sub_pos.mpr hxy).le)
  have hi : IntervalIntegrable (fun x ↦ K * (x - y)⁻¹) volume y (4 * c) :=
    ⟨hint_y.1.mono' (((measurable_id.sub_const y).inv.const_mul K).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioc).mpr ((ae_ne (4 * c)).mono fun x hne hx ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg hK.le (inv_nonneg.mpr (sub_pos.mpr hx.1).le))]
        exact hlow x hx.1 (hx.2.lt_of_ne hne))),
      by rw [Ioc_eq_empty_of_le hy.2.le]; exact integrableOn_empty⟩
  have hsub := intervalIntegrable_sub_inv_iff.mp
    (by simpa only [← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul] using hi.const_mul K⁻¹)
  rw [uIcc_of_le hy.2.le] at hsub
  rcases hsub with heq | hmem <;> [linarith [hy.2]; exact hmem (left_mem_Icc.mpr hy.2.le)]

private lemma sqrt_sub_div_eq {b y : ℝ} (hy0 : 0 < y) (hyb : y < b) :
    Real.sqrt ((b - y) / y) = Real.sqrt (y * (b - y)) / y := by
  rw [Real.sqrt_div (sub_pos.mpr hyb).le, Real.sqrt_mul hy0.le]
  field_simp [(Real.sqrt_pos.mpr hy0).ne', hy0.ne']; rw [Real.sq_sqrt hy0.le]

/-- Repaired hard-edge density PV convergence for `thetaOneTestF c` on `(0, 4c)`. -/
theorem tendsto_hardEdgeDensityPV_thetaOne {c y : ℝ} (hc : 0 < c) (hy : y ∈ Set.Ioo 0 (4 * c)) :
    Tendsto (fun ε : ℝ ↦ (2 * Real.pi ^ 2 * y)⁻¹ *
        ((∫ x in (0 : ℝ)..(y - ε), thetaOneTestF c x * hardEdgeKernelChi (thetaOneInverseH c) x y) +
          ∫ x in (y + ε)..(4 * c), thetaOneTestF c x * hardEdgeKernelChi (thetaOneInverseH c) x y))
      (𝓝[>] 0) (𝓝 ((2 * Real.pi * c)⁻¹ * Real.sqrt ((4 * c - y) / y))) := by
  let Sy := Real.sqrt (y * (4 * c - y))
  have hbase := (tendsto_cauchyPV_linear_chi
    (fun x ↦ thetaOneTestF c x * hardEdgeKernelChi (thetaOneInverseH c) x y)
    (a := 0) (b := 4 * c) (y := y) (A := Sy / c * y) (B := 0) (C := Sy / c) hy
    fun x hx hxy ↦ by
      have hSx := (Real.sqrt_pos.mpr (mul_pos hx.1 (sub_pos.mpr hx.2))).ne'
      rw [thetaOneTestF_def, hardEdgeKernelChi_thetaOneInverseH hc hx hy hxy, sub_zero]
      dsimp [Sy]; field_simp [hc.ne', sub_ne_zero.mpr hxy, hSx]; ring).const_mul
    (2 * Real.pi ^ 2 * y)⁻¹
  rw [show (2 * Real.pi ^ 2 * y)⁻¹ * (0 * (Real.pi * (0 + 4 * c) / 2) + Sy / c * Real.pi) =
      (2 * Real.pi * c)⁻¹ * Real.sqrt ((4 * c - y) / y) by
    dsimp [Sy]; rw [sqrt_sub_div_eq hy.1 hy.2, zero_mul, zero_add]
    field_simp [hc.ne', hy.1.ne', Real.pi_ne_zero] ] at hbase
  exact hbase

/-- Repaired Eq. (2.17) at `\theta = 1` for `V(x) = 2x`: exact Laguerre density Eq. (A2). -/
theorem hardEdgeDensityPVOp_thetaOne_linearTwo {γ y : ℝ} (hγ : 0 < γ)
    (hy : y ∈ Set.Ioo 0 (1 + γ)) :
    hardEdgeDensityPVOp (thetaOneInverseH ((1 + γ) / 4)) (1 + γ) (fun x ↦ (4 / (1 + γ)) * x) y =
      (2 / (Real.pi * (1 + γ))) * Real.sqrt ((1 + γ - y) / y) := by
  have hb : 4 * ((1 + γ) / 4) = 1 + γ := by ring
  have hne : (2 * Real.pi ^ 2 * y : ℝ) ≠ 0 := by have := hy.1; positivity
  have ht := (tendsto_hardEdgeDensityPV_thetaOne (by linarith : 0 < (1 + γ) / 4)
    (hb ▸ hy)).const_mul (2 * Real.pi ^ 2 * y)
  simp_rw [thetaOneTestF_linearTwo, hb, mul_inv_cancel_left₀ hne] at ht
  rw [hardEdgeDensityPVOp_def, densityInversionPVOp_def, cauchyPVIntegral_def, ht.limUnder_eq]
  field_simp [hne, (by linarith : (1 + γ : ℝ) ≠ 0), hy.1.ne', Real.pi_ne_zero]; norm_num

/-- Repaired Eq. (2.17) at `\theta = 1`, `c = 1`, `f(x) = x` recovers the Marchenko--Pastur density
on `(0, 4)`. -/
theorem hardEdgeDensityPVOp_thetaOne_laguerre {y : ℝ} (hy : y ∈ Set.Ioo 0 4) :
    hardEdgeDensityPVOp (thetaOneInverseH 1) 4 id y =
      Real.sqrt ((4 - y) * y) / (2 * Real.pi * y) := by
  have hne : (2 * Real.pi ^ 2 * y : ℝ) ≠ 0 := by have := hy.1; positivity
  have ht := (tendsto_hardEdgeDensityPV_thetaOne one_pos (by simpa using hy)).const_mul
    (2 * Real.pi ^ 2 * y)
  simp_rw [thetaOneTestF_one, show (4 * (1 : ℝ)) = 4 by norm_num, mul_inv_cancel_left₀ hne] at ht
  rw [hardEdgeDensityPVOp_def, densityInversionPVOp_def, cauchyPVIntegral_def]
  simp_rw [id_eq]; rw [ht.limUnder_eq]
  rw [show Real.sqrt ((4 - y) / y) = Real.sqrt ((4 - y) * y) / y by
    rw [Real.sqrt_div (sub_pos.mpr hy.2).le, Real.sqrt_mul (sub_pos.mpr hy.2).le]
    field_simp [(Real.sqrt_pos.mpr hy.1).ne', hy.1.ne']; rw [Real.sq_sqrt hy.1.le]; ring ]
  field_simp [hne, hy.1.ne', Real.pi_ne_zero]

/-- Probability normalization of the repaired Eq. (A2) density on `(0, 1 + γ)`. -/
theorem hardEdgeDensityPVOp_thetaOne_linearTwo_integral_eq_one {γ : ℝ} (hγ : 0 < γ) :
    ∫ y in (0 : ℝ)..(1 + γ), hardEdgeDensityPVOp (thetaOneInverseH ((1 + γ) / 4)) (1 + γ)
      (fun x ↦ (4 / (1 + γ)) * x) y = 1 := by
  have h1γ : 0 < 1 + γ := by linarith
  have hae : ∀ᵐ y : ℝ, y ∈ Ι 0 (1 + γ) →
      hardEdgeDensityPVOp (thetaOneInverseH ((1 + γ) / 4)) (1 + γ) (fun x ↦ (4 / (1 + γ)) * x) y =
        (2 / (Real.pi * (1 + γ))) * (Real.sqrt ((y - 0) * ((1 + γ) - y)) / y) :=
    (ae_ne (1 + γ)).mono fun y hne hy ↦ by
      rw [uIoc_of_le h1γ.le] at hy; have hyb := hy.2.lt_of_ne hne
      rw [hardEdgeDensityPVOp_thetaOne_linearTwo hγ ⟨hy.1, hyb⟩, sub_zero, sqrt_sub_div_eq hy.1 hyb]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
    TauCeti.integral_sqrt_mul_sub_mul_sub_div le_rfl h1γ.le, zero_mul, Real.sqrt_zero, sub_zero,
    zero_add]; field_simp [h1γ.ne', Real.pi_ne_zero]

private lemma refute_printed_pv_of_pos {a b γ val : ℝ} {f g : ℝ → ℝ} {y : ℝ} (hγ1 : γ ≠ 1)
    (hrel : ∀ z, f z = γ⁻¹ * g z) (hgy : g y = val) (hval : 0 < val) (hint : ∫ z in a..b, g z = 1) :
    f y = γ⁻¹ * val ∧ f y ≠ val ∧ ∫ z in a..b, f z = γ⁻¹ :=
  ⟨by rw [hrel y, hgy],
   fun hEq ↦ hγ1 (inv_eq_one.mp (mul_right_cancel₀ hval.ne' (by
     calc γ⁻¹ * val = γ⁻¹ * g y := by rw [hgy]
       _ = f y := (hrel y).symm
       _ = 1 * val := by rw [hEq, one_mul]))),
   by simp_rw [hrel]; rw [intervalIntegral.integral_const_mul, hint, mul_one]⟩

/-- Case-1 disproof of literal printed Eq. (2.17). -/
theorem refute_hardEdgeDensityPrinted_thetaOne {γ y : ℝ} (hγ : 0 < γ) (hγ1 : γ ≠ 1)
    (hy : y ∈ Set.Ioo 0 (1 + γ)) :
    hardEdgeDensityPrintedPV (thetaOneInverseH ((1 + γ) / 4)) (1 + γ) γ
      (fun x ↦ (4 / (1 + γ)) * x) y =
      γ⁻¹ * ((2 / (Real.pi * (1 + γ))) * Real.sqrt ((1 + γ - y) / y)) ∧
    hardEdgeDensityPrintedPV (thetaOneInverseH ((1 + γ) / 4)) (1 + γ) γ
      (fun x ↦ (4 / (1 + γ)) * x) y ≠
      (2 / (Real.pi * (1 + γ))) * Real.sqrt ((1 + γ - y) / y) ∧
    ∫ z in (0 : ℝ)..(1 + γ), hardEdgeDensityPrintedPV (thetaOneInverseH ((1 + γ) / 4)) (1 + γ) γ
        (fun x ↦ (4 / (1 + γ)) * x) z = γ⁻¹ :=
  refute_printed_pv_of_pos hγ1
    (fun z ↦ by rw [hardEdgeDensityPrintedPV_def, densityInversionPrintedPV_def,
      hardEdgeDensityPVOp_def, densityInversionPVOp_def]; ring)
    (hardEdgeDensityPVOp_thetaOne_linearTwo hγ hy)
    (mul_pos (by positivity) (Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hy.2) hy.1)))
    (hardEdgeDensityPVOp_thetaOne_linearTwo_integral_eq_one hγ)

/-- Repaired Eq. (B16) at `\theta = 1`: Wigner semicircle density on `(a, b)` integrating to `1`. -/
theorem densityInversionPVOp_thetaOne_soft {a b y : ℝ} (ha : 0 < a) (hab : a < b)
    (hy : y ∈ Set.Ioo a b) :
    densityInversionPVOp (thetaOneSoftInverseH a b) a b (thetaOneSoftF a b) y =
      (8 / (Real.pi * (b - a) ^ 2)) * Real.sqrt ((y - a) * (b - y)) ∧
    ∫ z in a..b, densityInversionPVOp (thetaOneSoftInverseH a b) a b (thetaOneSoftF a b) z = 1 := by
  have hba : (b - a : ℝ) ≠ 0 := (sub_pos.mpr hab).ne'
  have ht_pv : ∀ z ∈ Set.Ioo a b,
      densityInversionPVOp (thetaOneSoftInverseH a b) a b (thetaOneSoftF a b) z =
        (8 / (Real.pi * (b - a) ^ 2)) * Real.sqrt ((z - a) * (b - z)) := fun z hz ↦ by
    let Sz := Real.sqrt ((z - a) * (b - z)); let m := (a + b) / 2; let K := 16 * Sz / (b - a) ^ 2
    have hlim := tendsto_cauchyPV_linear_chi
      (fun x ↦ thetaOneSoftF a b x * hardEdgeKernelChi (thetaOneSoftInverseH a b) x z)
      (a := a) (b := b) (y := z) (A := K * (z * (z - m))) (B := K) (C := K * (z - m)) hz
      fun x hx hxz ↦ by
        have hSx := (Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))).ne'
        rw [thetaOneSoftF_def, hardEdgeKernelChi_thetaOneSoftInverseH ha hab hx hz hxz]
        dsimp [K, Sz, m]; field_simp [hba, sub_ne_zero.mpr hxz, hSx]; ring
    rw [densityInversionPVOp_def, cauchyPVIntegral_def, hlim.limUnder_eq]
    dsimp [K, Sz, m]; field_simp [(ha.trans hz.1).ne', hba, Real.pi_ne_zero]; ring
  refine ⟨ht_pv y hy, ?_⟩
  have hae : ∀ᵐ z : ℝ, z ∈ Ι a b →
      densityInversionPVOp (thetaOneSoftInverseH a b) a b (thetaOneSoftF a b) z =
        (8 / (Real.pi * (b - a) ^ 2)) * Real.sqrt ((z - a) * (b - z)) :=
    ((ae_ne a).and (ae_ne b)).mono fun z ⟨hna, hnb⟩ hz ↦ by
      rw [uIoc_of_le hab.le] at hz
      exact ht_pv z ⟨hz.1, hz.2.lt_of_ne hnb⟩
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul]
  let d := (b - a) / 2; let m := (a + b) / 2
  have hsub := intervalIntegral.mul_integral_comp_add_mul
    (f := fun z ↦ Real.sqrt ((z - a) * (b - z))) (a := (-1 : ℝ)) (b := 1) d m
  rw [show m + d * (-1) = a by dsimp [m, d]; ring, show m + d * 1 = b by dsimp [m, d]; ring,
    intervalIntegral.integral_congr (fun u _ ↦ by
      rw [show (m + d * u - a) * (b - (m + d * u)) = d ^ 2 * (1 - u ^ 2) by dsimp [m, d]; ring,
        Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq (half_pos (sub_pos.mpr hab)).le]),
    intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq] at hsub
  rw [← hsub]; dsimp [d]; field_simp [hba, Real.pi_ne_zero]; ring

/-- Case-1 disproof of literal printed Eq. (B16) on `(a, b)`. -/
theorem refute_densityInversionPrinted_thetaOne_soft {a b γ y : ℝ} (ha : 0 < a) (hab : a < b)
    (hγ : 0 < γ) (hγ1 : γ ≠ 1) (hy : y ∈ Set.Ioo a b) :
    0 < densityInversionPrintedPV (thetaOneSoftInverseH a b) a b γ (thetaOneSoftF a b) y ∧
    densityInversionPrintedPV (thetaOneSoftInverseH a b) a b γ (thetaOneSoftF a b) y =
      γ⁻¹ * ((8 / (Real.pi * (b - a) ^ 2)) * Real.sqrt ((y - a) * (b - y))) ∧
    densityInversionPrintedPV (thetaOneSoftInverseH a b) a b γ (thetaOneSoftF a b) y ≠
      (8 / (Real.pi * (b - a) ^ 2)) * Real.sqrt ((y - a) * (b - y)) ∧
    ∫ z in a..b,
        densityInversionPrintedPV (thetaOneSoftInverseH a b) a b γ (thetaOneSoftF a b) z =
      γ⁻¹ :=
  have ⟨hy_eq, hint_eq⟩ := densityInversionPVOp_thetaOne_soft ha hab hy
  have hval_pos :
      0 < (8 / (Real.pi * (b - a) ^ 2)) * Real.sqrt ((y - a) * (b - y)) :=
    mul_pos (div_pos (by norm_num) (mul_pos Real.pi_pos (sq_pos_of_pos (sub_pos.mpr hab))))
      (Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hy.1) (sub_pos.mpr hy.2)))
  have hres := refute_printed_pv_of_pos hγ1
    (fun z ↦ by rw [densityInversionPrintedPV_def, densityInversionPVOp_def]; ring) hy_eq
    hval_pos hint_eq
  ⟨by rw [hres.1]; exact mul_pos (inv_pos.mpr hγ) hval_pos, hres⟩

end Papers.arxiv_2010_08856
