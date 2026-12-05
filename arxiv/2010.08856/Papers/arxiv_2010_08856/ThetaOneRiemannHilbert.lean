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

import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Appendix A.2: Exact $\theta = 1$ Riemann--Hilbert Solution and Cauchy Contour Integrals

Formalizes Appendix A.2 (`betaensembles_version3.tex` lines 555--585, `arXiv:2010.08856v1`):
inverse Joukowsky maps for hard edge (`thetaOneInverseH`) and soft edge (`thetaOneSoftInverseH`),
collapsing of $\tilde{g}$ and $M(s)$ (`thetaOne_M_reduction`), exact effective potentials
`f(x) = x` and `f(x) = 4 x / (1 + \gamma)` (line 584), and explicit
`circleIntegral` verifications of Eqs. (2.10) and (2.11).

## Main declarations

* `joukowskyUnitUpper`, `thetaOneInverseH`, `thetaOneSoftInverseH`: upper semicircle inverse
  branches of the $\theta = 1$ Joukowsky maps on $[0, 4c]$ and $[a, b]$.
* `thetaOneM`, `thetaOne_M_reduction`, `thetaOne_effectivePotential_laguerre`,
  `thetaOne_effectivePotential_linearTwo`: exact $\theta = 1$ RH reduction and linear effective
  potentials (Eqs. (A3)--(A5) and line 584).
* `thetaOneTestF`, `thetaOne_circleIntegral_eq_two`, `thetaOne_circleIntegral_c_laguerre`,
  `thetaOne_circleIntegral_c_linearTwo`, `thetaOne_circleIntegral_inside`,
  `thetaOne_circleIntegral_outside`, `thetaOneExactN`, `thetaOneExactN_properties`: explicit
  unit-circle Cauchy contour checks of Eqs. (2.10)--(2.11).

## Formalization Notes

None (Appendix A.2 exact $\theta = 1$ solution is exact).
-/

public section

noncomputable section

open Bornology Complex Filter MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2010_08856

private lemma conj_eq_inv_of_normSq {z : ℂ} (h : Complex.normSq z = 1) : starRingEnd ℂ z = z⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [Complex.mul_conj, h, Complex.ofReal_one])

private lemma two_pi_I_ne_zero : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

private lemma hardEdgeJoukowsky_one_eq {c : ℝ} {ξ : ℂ} (hξ : ξ ≠ 0) :
    hardEdgeJoukowsky c 1 ξ = (c : ℂ) * (ξ + 2 + ξ⁻¹) := by
  rw [hardEdgeJoukowsky_def, Complex.ofReal_one, div_one, Complex.cpow_one]
  field_simp [hξ]; ring

/-! ### 1. Upper Semicircle Inverse Branches and Hard-Edge RH Reduction at `\theta = 1` -/

/-- Upper unit semicircle inverse branch mapping `[a, b]` to `sphere 0 1` in the upper
half-plane. -/
def joukowskyUnitUpper (a b x : ℝ) : ℂ :=
  (((2 * x - (a + b)) / (b - a) : ℝ) : ℂ) +
    ((2 * Real.sqrt ((x - a) * (b - x)) / (b - a) : ℝ) : ℂ) * Complex.I

/-- Definitional expansion of `joukowskyUnitUpper`. -/
theorem joukowskyUnitUpper_def (a b x : ℝ) : joukowskyUnitUpper a b x =
    (((2 * x - (a + b)) / (b - a) : ℝ) : ℂ) +
      ((2 * Real.sqrt ((x - a) * (b - x)) / (b - a) : ℝ) : ℂ) * Complex.I := by rfl

/-- Real and imaginary parts of `joukowskyUnitUpper`. -/
theorem joukowskyUnitUpper_re_im (a b x : ℝ) :
    (joukowskyUnitUpper a b x).re = (2 * x - (a + b)) / (b - a) ∧
      (joukowskyUnitUpper a b x).im = 2 * Real.sqrt ((x - a) * (b - x)) / (b - a) := by
  constructor <;> simp only [joukowskyUnitUpper_def, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, sub_zero, add_zero, mul_one, zero_add]

/-- Unit norm squared of `joukowskyUnitUpper a b x` on `[a, b]`. -/
theorem joukowskyUnitUpper_normSq {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    Complex.normSq (joukowskyUnitUpper a b x) = 1 := by
  rw [Complex.normSq_apply, (joukowskyUnitUpper_re_im a b x).1,
    (joukowskyUnitUpper_re_im a b x).2, ← sq, ← sq, div_pow, div_pow, mul_pow,
    Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2))]
  field_simp [(sub_pos.mpr hab).ne']; ring

/-- Upper inverse Joukowsky branch `h(x)` on `[0, 4c]` at `\theta = 1`. -/
def thetaOneInverseH (c x : ℝ) : ℂ :=
  ((x / (2 * c) - 1 : ℝ) : ℂ) + (Real.sqrt (x * (4 * c - x)) / (2 * c) : ℝ) * Complex.I

/-- Definitional expansion of `thetaOneInverseH`. -/
theorem thetaOneInverseH_def (c x : ℝ) : thetaOneInverseH c x =
    ((x / (2 * c) - 1 : ℝ) : ℂ) + (Real.sqrt (x * (4 * c - x)) / (2 * c) : ℝ) * Complex.I := by
  rfl

/-- Agreement of `joukowskyUnitUpper 0 (4 * c)` with `thetaOneInverseH c` for `c ≠ 0`. -/
theorem joukowskyUnitUpper_hardEdge {c : ℝ} (hc : c ≠ 0) :
    joukowskyUnitUpper 0 (4 * c) = thetaOneInverseH c := by
  ext x
  · simp only [joukowskyUnitUpper, thetaOneInverseH, sub_zero, zero_add]
    rw [show (2 * x - 4 * c) / (4 * c) = x / (2 * c) - 1 by field_simp [hc]; ring,
      show 2 * Real.sqrt (x * (4 * c - x)) / (4 * c) = Real.sqrt (x * (4 * c - x)) / (2 * c) by
        field_simp [hc]; ring]

/-- For `0 < c` and `x ∈ [0, 4c]`, `‖thetaOneInverseH c x‖ = 1` and `conj h = h⁻¹`. -/
theorem thetaOneInverseH_norm {c x : ℝ} (hc : 0 < c) (hx : x ∈ Set.Icc 0 (4 * c)) :
    ‖thetaOneInverseH c x‖ = 1 ∧
      starRingEnd ℂ (thetaOneInverseH c x) = (thetaOneInverseH c x)⁻¹ := by
  have hns : Complex.normSq (thetaOneInverseH c x) = 1 := by
    simpa [joukowskyUnitUpper_hardEdge hc.ne'] using joukowskyUnitUpper_normSq (by linarith) hx
  exact ⟨by rw [Complex.norm_def, hns, Real.sqrt_one], conj_eq_inv_of_normSq hns⟩

/-- On `(0, 4c)`, `thetaOneInverseH c x` lies on the upper unit circle and inverts `J_c`. -/
theorem hardEdgeJoukowsky_thetaOneInverseH {c x : ℝ} (hc : 0 < c) (hx : x ∈ Set.Ioo 0 (4 * c)) :
    ‖thetaOneInverseH c x‖ = 1 ∧ 0 < (thetaOneInverseH c x).im ∧
      hardEdgeJoukowsky c 1 (thetaOneInverseH c x) = (x : ℂ) := by
  obtain ⟨hnorm, hconj⟩ := thetaOneInverseH_norm hc ⟨hx.1.le, hx.2.le⟩
  have him : 0 < (thetaOneInverseH c x).im := by
    rw [← joukowskyUnitUpper_hardEdge hc.ne', (joukowskyUnitUpper_re_im 0 (4 * c) x).2, sub_zero]
    exact div_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr (mul_pos hx.1 (sub_pos.mpr hx.2))))
      (by linarith)
  refine ⟨hnorm, him, ?_⟩
  rw [hardEdgeJoukowsky_one_eq (fun h0 ↦ him.ne' (by rw [h0, Complex.zero_im])), add_right_comm,
    show thetaOneInverseH c x + (thetaOneInverseH c x)⁻¹ = ((x / c - 2 : ℝ) : ℂ) by
      rw [← hconj, Complex.add_conj, ← joukowskyUnitUpper_hardEdge hc.ne',
        (joukowskyUnitUpper_re_im 0 (4 * c) x).1]
      norm_cast; field_simp [hc.ne']; ring]
  norm_cast; field_simp [hc.ne']; ring

/-- At `\theta = 1`, `thetaStieltjesTransform` collapses to `stieltjesTransform`. -/
theorem thetaStieltjesTransform_one (μ : Measure ℝ) (z : ℂ) :
    thetaStieltjesTransform 1 μ z = stieltjesTransform μ z := by
  simp [thetaStieltjesTransform_def, stieltjesTransform_def]

/-- At `\theta = 1`, the RH piecewise function `M(s)` (Eq. (A3)). -/
def thetaOneM (μ : Measure ℝ) (c : ℝ) (s : ℂ) : ℂ :=
  if 1 < ‖s‖ then stieltjesTransform μ (hardEdgeJoukowsky c 1 s)
  else thetaStieltjesTransform 1 μ (hardEdgeJoukowsky c 1 s)

/-- Definitional expansion of `thetaOneM`. -/
theorem thetaOneM_def (μ : Measure ℝ) (c : ℝ) (s : ℂ) : thetaOneM μ c s =
    if 1 < ‖s‖ then stieltjesTransform μ (hardEdgeJoukowsky c 1 s)
    else thetaStieltjesTransform 1 μ (hardEdgeJoukowsky c 1 s) := by rfl

/-- Collapse of `thetaOneM` to `stieltjesTransform` across `ℂ` (Appendix A.2). -/
theorem thetaOneM_eq_stieltjesTransform (μ : Measure ℝ) (c : ℝ) (s : ℂ) :
    thetaOneM μ c s = stieltjesTransform μ (hardEdgeJoukowsky c 1 s) := by
  rw [thetaOneM_def, thetaStieltjesTransform_one, ite_self]

/-- Radial half-plane mapping and continuity of `J_c` along `r s₁` and `r s₂`. -/
theorem hardEdgeJoukowsky_theta_one_radial {c x : ℝ} (hc : 0 < c) (hx : x ∈ Set.Ioo 0 (4 * c)) :
    let s₁ := thetaOneInverseH c x; let s₂ := starRingEnd ℂ s₁
    (∀ r : ℝ, 1 < r → 0 < (hardEdgeJoukowsky c 1 ((r : ℂ) * s₁)).im ∧
        (hardEdgeJoukowsky c 1 ((r : ℂ) * s₂)).im < 0) ∧
    (∀ r : ℝ, 0 < r → r < 1 → (hardEdgeJoukowsky c 1 ((r : ℂ) * s₁)).im < 0 ∧
        0 < (hardEdgeJoukowsky c 1 ((r : ℂ) * s₂)).im) ∧
    Tendsto (fun r : ℝ ↦ hardEdgeJoukowsky c 1 ((r : ℂ) * s₁)) (𝓝 1) (𝓝 (x : ℂ)) ∧
    Tendsto (fun r : ℝ ↦ hardEdgeJoukowsky c 1 ((r : ℂ) * s₂)) (𝓝 1) (𝓝 (x : ℂ)) := by
  intro s₁ s₂; obtain ⟨_, him, hJ⟩ := hardEdgeJoukowsky_thetaOneInverseH hc hx
  obtain ⟨_, hconj⟩ := thetaOneInverseH_norm hc ⟨hx.1.le, hx.2.le⟩
  have hne : s₁ ≠ 0 := fun h0 ↦ him.ne' (by change s₁.im = 0; rw [h0, Complex.zero_im])
  have hconj_J {r : ℝ} (hr : r ≠ 0) : hardEdgeJoukowsky c 1 ((r : ℂ) * s₂) =
      starRingEnd ℂ (hardEdgeJoukowsky c 1 ((r : ℂ) * s₁)) := by
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    rw [hardEdgeJoukowsky_one_eq (mul_ne_zero hr0 (by simp [s₂, hne])),
      hardEdgeJoukowsky_one_eq (mul_ne_zero hr0 hne)]
    simp only [s₂, map_mul, map_add, map_inv₀, Complex.conj_ofReal, map_ofNat]
  have hformula {r : ℝ} (hr : 0 < r) :
      (hardEdgeJoukowsky c 1 ((r : ℂ) * s₁)).im = c * (r - r⁻¹) * s₁.im := by
    rw [hardEdgeJoukowsky_one_eq (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hne), mul_inv,
      ← hconj, show (r : ℂ) * s₁ + 2 + (r : ℂ)⁻¹ * starRingEnd ℂ s₁ =
        (r : ℂ) * s₁ + (r⁻¹ : ℂ) * starRingEnd ℂ s₁ + 2 by ring]
    simp [Complex.conj_im]; ring
  have ht1 : Tendsto (fun r : ℝ ↦ hardEdgeJoukowsky c 1 ((r : ℂ) * s₁)) (𝓝 1) (𝓝 (x : ℂ)) := by
    refine Tendsto.congr' ((eventually_ne_nhds one_ne_zero).mono fun r hr ↦
      (hardEdgeJoukowsky_one_eq (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) hne)).symm) ?_
    rw [← hJ, hardEdgeJoukowsky_one_eq hne]
    have hcont : ContinuousAt (fun r : ℝ ↦ (c : ℂ) * ((r : ℂ) * s₁ + 2 + ((r : ℂ) * s₁)⁻¹)) 1 :=
      continuousAt_const.mul ((((Complex.continuous_ofReal.continuousAt.mul continuousAt_const).add
        continuousAt_const).add ((Complex.continuous_ofReal.continuousAt.mul
        continuousAt_const).inv₀ (by simpa using hne))))
    simpa using hcont.tendsto
  have ht2 : Tendsto (fun r : ℝ ↦ hardEdgeJoukowsky c 1 ((r : ℂ) * s₂)) (𝓝 1) (𝓝 (x : ℂ)) := by
    have h := (Complex.continuous_conj.tendsto (x : ℂ)).comp ht1
    rw [Complex.conj_ofReal] at h
    exact h.congr' ((eventually_ne_nhds one_ne_zero).mono fun r hr ↦ (hconj_J hr).symm)
  refine ⟨fun r hr ↦ ?_, fun r hr0 hr1 ↦ ?_, ht1, ht2⟩
  · have hm := mul_pos (mul_pos hc (sub_pos.mpr ((inv_lt_one_of_one_lt₀ hr).trans hr))) him
    rw [hconj_J (zero_lt_one.trans hr).ne', Complex.conj_im, hformula (zero_lt_one.trans hr)]
    exact ⟨hm, neg_lt_zero.mpr hm⟩
  · have hm := mul_pos (mul_pos hc (sub_pos.mpr (hr1.trans ((one_lt_inv₀ hr0).mpr hr1)))) him
    rw [hconj_J hr0.ne', Complex.conj_im, hformula hr0]; exact ⟨by linarith, by linarith⟩

/-- Appendix A.2 reduction (lines 559--576, Eq. (A4)): `M_+(s₁) = M_+(s₂)`,
`M_-(s₁) = M_-(s₂)`, and reduction of Eq. (2.8) to `(1 + γ) (M_+ + M_-) J_c = 2 V' J_c`. -/
theorem thetaOne_M_reduction (μ : Measure ℝ) {c x γ : ℝ} (hc : 0 < c)
    (hx : x ∈ Set.Ioo 0 (4 * c)) {V' : ℝ → ℝ} {Gplus Gminus : ℂ}
    (hGp : Tendsto (stieltjesTransform μ) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 Gplus))
    (hGm : Tendsto (stieltjesTransform μ) (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 Gminus))
    (hEq : Gplus * (x : ℂ) + (γ : ℂ) * (Gminus * (x : ℂ)) +
      Gminus * (x : ℂ) + (γ : ℂ) * (Gplus * (x : ℂ)) = 2 * (V' x : ℂ) * (x : ℂ)) :
    let s₁ := thetaOneInverseH c x; let s₂ := starRingEnd ℂ s₁
    (∀ z : ℂ, thetaStieltjesTransform 1 μ z = stieltjesTransform μ z) ∧
    (Tendsto (fun r : ℝ ↦ thetaOneM μ c ((r : ℂ) * s₁)) (𝓝[>] 1) (𝓝 Gplus) ∧
      Tendsto (fun r : ℝ ↦ thetaOneM μ c ((r : ℂ) * s₂)) (𝓝[<] 1) (𝓝 Gplus) ∧
      Tendsto (fun r : ℝ ↦ thetaOneM μ c ((r : ℂ) * s₁)) (𝓝[<] 1) (𝓝 Gminus) ∧
      Tendsto (fun r : ℝ ↦ thetaOneM μ c ((r : ℂ) * s₂)) (𝓝[>] 1) (𝓝 Gminus)) ∧
    ((1 + (γ : ℂ)) * (Gplus * (x : ℂ) + Gminus * (x : ℂ)) = 2 * (V' x : ℂ) * (x : ℂ) ∧
      Gplus * (x : ℂ) - Gminus * (x : ℂ) + Gminus * (x : ℂ) - Gplus * (x : ℂ) = 0) := by
  intro s₁ s₂; obtain ⟨hgt, hlt, ht1, ht2⟩ := hardEdgeJoukowsky_theta_one_radial hc hx
  have lift {S : Set ℂ} {T : Set ℝ} {G : ℂ} {f : ℝ → ℂ}
      (hG : Tendsto (stieltjesTransform μ) (𝓝[S] (x : ℂ)) (𝓝 G))
      (ht : Tendsto f (𝓝 1) (𝓝 (x : ℂ))) (he : ∀ᶠ r in 𝓝[T] 1, f r ∈ S) :=
    hG.comp (tendsto_nhdsWithin_iff.mpr ⟨ht.mono_left nhdsWithin_le_nhds, he⟩)
  simp_rw [thetaOneM_eq_stieltjesTransform]
  refine ⟨thetaStieltjesTransform_one μ,
    ⟨lift hGp ht1 (Filter.mem_of_superset self_mem_nhdsWithin fun r h ↦ (hgt r h).1),
     lift hGp ht2 (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun r h ↦ (hlt r h.1 h.2).2),
     lift hGm ht1 (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun r h ↦ (hlt r h.1 h.2).1),
     lift hGm ht2 (Filter.mem_of_superset self_mem_nhdsWithin fun r h ↦ (hgt r h).2)⟩,
    ⟨by linear_combination hEq, by ring⟩⟩

/-- Exact Eq. (A5) solution: when `V'(x) = (1 + γ)/2`, Eq. (A4) yields `f(x) = x`. -/
theorem thetaOne_effectivePotential_laguerre {γ : ℝ} (hγ : 0 < γ) {V' f : ℝ → ℝ}
    (hA4 : ∀ x, (1 + γ) * f x = 2 * V' x * x) (hV' : ∀ x, V' x = (1 + γ) / 2) :
    (∀ x, f x = x) ∧ (∀ x ≠ 0, f x / x = 1) :=
  have hf : ∀ x, f x = x := fun x ↦ mul_left_cancel₀ (by linarith : (1 + γ : ℝ) ≠ 0)
    (by have h := hA4 x; rw [hV' x] at h; linarith)
  ⟨hf, fun x hx ↦ by rw [hf x, div_self hx]⟩

/-- Exact line 584 solution: when `V'(x) = 2`, Eq. (A4) yields `f(x) = (4 / (1 + γ)) * x`. -/
theorem thetaOne_effectivePotential_linearTwo {γ : ℝ} (hγ : 0 < γ) {V' f : ℝ → ℝ}
    (hA4 : ∀ x, (1 + γ) * f x = 2 * V' x * x) (hV' : ∀ x, V' x = 2) :
    (∀ x, f x = (4 / (1 + γ)) * x) ∧ (∀ x ≠ 0, f x / x = 4 / (1 + γ)) :=
  have hf : ∀ x, f x = (4 / (1 + γ)) * x := fun x ↦ by
    have h := hA4 x; rw [hV' x] at h; field_simp [(by linarith : (1 + γ : ℝ) ≠ 0)]; linarith
  ⟨hf, fun x hx ↦ by rw [hf x]; field_simp [hx]⟩

/-! ### 2. Explicit `circleIntegral` Verification of Eqs. (2.10) and (2.11) at `\theta = 1` -/

/-- Rescaled linear test function `f_c(x) = x / c` for `\theta = 1`. -/
def thetaOneTestF (c x : ℝ) : ℝ := x / c

/-- Definitional expansion of `thetaOneTestF`. -/
theorem thetaOneTestF_def (c x : ℝ) : thetaOneTestF c x = x / c := by rfl

/-- Unit specialization `thetaOneTestF 1 x = x`. -/
theorem thetaOneTestF_one (x : ℝ) : thetaOneTestF 1 x = x := by rw [thetaOneTestF_def, div_one]

/-- Specialization `thetaOneTestF ((1 + γ) / 4) x = (4 / (1 + γ)) * x`. -/
theorem thetaOneTestF_linearTwo (γ x : ℝ) :
    thetaOneTestF ((1 + γ) / 4) x = (4 / (1 + γ)) * x := by
  rw [thetaOneTestF_def, div_div_eq_mul_div]; ring

/-- On `‖ξ‖ = 1` (`c ≠ 0`), `thetaOneTestF c (hardEdgeJoukowsky c 1 ξ).re = ξ + 2 + ξ⁻¹`. -/
theorem thetaOneTestF_on_circle {c : ℝ} (hc : c ≠ 0) {ξ : ℂ}
    (hξ : ξ ∈ Metric.sphere (0 : ℂ) 1) :
    (thetaOneTestF c (hardEdgeJoukowsky c 1 ξ).re : ℂ) = ξ + 2 + ξ⁻¹ := by
  have hnorm : ‖ξ‖ = 1 := by simpa using hξ
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hnorm
  have hJ := hardEdgeJoukowsky_one_eq (c := c) hξ0
  have him : (hardEdgeJoukowsky c 1 ξ).im = 0 := by
    rw [hJ, show ξ + 2 + ξ⁻¹ = ξ + starRingEnd ℂ ξ + 2 by
      rw [conj_eq_inv_of_normSq (by rw [Complex.normSq_eq_norm_sq, hnorm, one_pow])]; ring]
    simp only [Complex.mul_im, Complex.ofReal_im, zero_mul, Complex.ofReal_re,
      Complex.add_im, Complex.conj_im, add_neg_cancel, Complex.im_ofNat, add_zero, mul_zero]
  have hre : ((hardEdgeJoukowsky c 1 ξ).re : ℂ) = hardEdgeJoukowsky c 1 ξ :=
    Complex.ext rfl (by simp [him])
  rw [thetaOneTestF_def, Complex.ofReal_div, hre, hJ]
  field_simp [Complex.ofReal_ne_zero.mpr hc]

/-- Explicit `circleIntegral` verification of Eq. (2.11) at `\theta = 1`. -/
theorem thetaOne_circleIntegral_eq_two :
    (2 * Real.pi * Complex.I)⁻¹ * (∮ ξ in C(0, 1), ((ξ + 2 + ξ⁻¹) / ξ)) = 2 := by
  have hi (k : ℤ) : CircleIntegrable (fun ξ : ℂ ↦ (ξ - 0) ^ k) 0 1 :=
    circleIntegrable_sub_zpow_iff.mpr (Or.inr (Or.inr (by simp)))
  have h12 : (∮ ξ in C(0, 1), ((ξ - 0) ^ (0 : ℤ) + 2 * (ξ - 0) ^ (-1 : ℤ))) =
      (∮ ξ in C(0, 1), (ξ - 0) ^ (0 : ℤ)) + ∮ ξ in C(0, 1), 2 * (ξ - 0) ^ (-1 : ℤ) :=
    circleIntegral.integral_add (hi 0) ((hi (-1)).const_mul 2)
  have h123 : (∮ ξ in C(0, 1), ((ξ - 0) ^ (0 : ℤ) + 2 * (ξ - 0) ^ (-1 : ℤ) +
        (ξ - 0) ^ (-2 : ℤ))) =
      (∮ ξ in C(0, 1), ((ξ - 0) ^ (0 : ℤ) + 2 * (ξ - 0) ^ (-1 : ℤ))) +
        ∮ ξ in C(0, 1), (ξ - 0) ^ (-2 : ℤ) :=
    circleIntegral.integral_add ((hi 0).add ((hi (-1)).const_mul 2)) (hi (-2))
  rw [circleIntegral.integral_congr zero_le_one (g := fun ξ : ℂ ↦
      (ξ - 0) ^ (0 : ℤ) + 2 * (ξ - 0) ^ (-1 : ℤ) + (ξ - 0) ^ (-2 : ℤ)) (fun ξ hξ ↦ by
      have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξ
      have hm2 : ξ ^ (-2 : ℤ) = ξ⁻¹ ^ 2 := by
        rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, inv_pow]
      dsimp only; rw [zpow_zero, sub_zero, zpow_neg_one, hm2]; field_simp [hξ0]),
    h123, h12, circleIntegral.integral_const_mul,
    show (∮ ξ in C(0, 1), (ξ - 0) ^ (0 : ℤ)) = 0 from
      circleIntegral.integral_sub_zpow_of_ne (by decide) 0 0 1,
    show (∮ ξ in C(0, 1), (ξ - 0) ^ (-2 : ℤ)) = 0 from
      circleIntegral.integral_sub_zpow_of_ne (by decide) 0 0 1]
  simp only [zpow_neg_one, circleIntegral.integral_sub_center_inv 0 one_ne_zero]
  field_simp [two_pi_I_ne_zero]; ring

private lemma circleIntegral_c_iff (α c : ℝ) : ((2 * Real.pi * Complex.I)⁻¹ *
    (∮ ξ in C(0, 1), ((α : ℂ) * hardEdgeJoukowsky c 1 ξ / ξ))) = 2 ↔ α * c = 1 := by
  rw [circleIntegral.integral_congr zero_le_one (fun ξ hξ ↦ by
      have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξ
      rw [hardEdgeJoukowsky_one_eq hξ0, ← mul_assoc, mul_div_assoc]),
    circleIntegral.integral_const_mul, mul_left_comm, thetaOne_circleIntegral_eq_two]
  exact ⟨fun h ↦ Complex.ofReal_inj.mp (mul_right_cancel₀ (two_ne_zero' ℂ) (by simpa using h)),
    fun h ↦ by simp only [← Complex.ofReal_mul, h, Complex.ofReal_one, one_mul]⟩

/-- Deriving `c = 1` from Eq. (2.11) for `f(x) = x` (Eq. (A5)). -/
theorem thetaOne_circleIntegral_c_laguerre {c : ℝ} :
    ((2 * Real.pi * Complex.I)⁻¹ * (∮ ξ in C(0, 1), (hardEdgeJoukowsky c 1 ξ / ξ))) = 2 ↔
      c = 1 := by simpa using circleIntegral_c_iff 1 c

/-- Deriving `c = (1 + γ) / 4` from Eq. (2.11) for `V(x) = 2x` (line 584). -/
theorem thetaOne_circleIntegral_c_linearTwo {γ c : ℝ} (hγ : 0 < γ) :
    ((2 * Real.pi * Complex.I)⁻¹ *
      (∮ ξ in C(0, 1), (((4 / (1 + γ) : ℝ) : ℂ) * hardEdgeJoukowsky c 1 ξ / ξ))) = 2 ↔
      c = (1 + γ) / 4 := by
  rw [circleIntegral_c_iff]; have h1γ : (1 + γ : ℝ) ≠ 0 := by linarith
  exact ⟨fun h ↦ by field_simp [h1γ] at h; linarith, fun h ↦ by rw [h]; field_simp [h1γ]⟩

private lemma circleIntegral_sub_center_s {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ ≠ 1) :
    (∮ ξ in C(0, 1), ((ξ + 2 + ξ⁻¹) / (ξ - s))) =
      (∮ ξ in C(0, 1), (ξ + 2 + s⁻¹) / (ξ - s)) - s⁻¹ * (2 * Real.pi * Complex.I) := by
  have hs_ne : ∀ ξ ∈ Metric.sphere (0 : ℂ) 1, ξ - s ≠ 0 :=
    fun ξ hξ hEq ↦ hs (by rw [← sub_eq_zero.mp hEq]; simpa using hξ)
  have h1 : CircleIntegrable (fun ξ : ℂ ↦ (ξ + 2 + s⁻¹) / (ξ - s)) 0 1 :=
    (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun ξ hξ ↦ hs_ne ξ (by simpa using hξ)).circleIntegrable'
  have h2 : CircleIntegrable (fun ξ : ℂ ↦ s⁻¹ * (ξ - 0)⁻¹) 0 1 := by
    refine ((ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun ξ hξ ↦ ?_).const_mul
      s⁻¹).circleIntegrable'
    have hξ' : ξ ∈ Metric.sphere (0 : ℂ) 1 := by simpa using hξ
    have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξ'
    simpa using hξ0
  rw [← circleIntegral.integral_sub_center_inv 0 one_ne_zero,
    ← circleIntegral.integral_const_mul, ← circleIntegral.integral_sub h1 h2]
  exact circleIntegral.integral_congr zero_le_one fun ξ hξ ↦ by
    have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξ
    rw [sub_zero]; field_simp [hs0, hξ0, hs_ne ξ hξ]; ring

/-- Eq. (2.10) inside the unit circle (`‖s‖ < 1`). -/
theorem thetaOne_circleIntegral_inside {s : ℂ} (hs : ‖s‖ < 1) :
    (2 * Real.pi * Complex.I)⁻¹ * (∮ ξ in C(0, 1), ((ξ + 2 + ξ⁻¹) / (ξ - s))) - 1 = s + 1 := by
  by_cases hs0 : s = 0
  · subst hs0; simp_rw [sub_zero]; rw [thetaOne_circleIntegral_eq_two]; norm_num
  · have h1 : (∮ ξ in C(0, 1), (ξ + 2 + s⁻¹) / (ξ - s)) =
        2 * Real.pi * Complex.I * (s + 2 + s⁻¹) := by
      simpa [div_eq_inv_mul, smul_eq_mul] using
        (((differentiable_id.add (differentiable_const 2)).add
          (differentiable_const s⁻¹)).differentiableOn.circleIntegral_sub_inv_smul
            (by simpa using hs : s ∈ Metric.ball (0 : ℂ) 1))
    rw [circleIntegral_sub_center_s hs0 hs.ne, h1]; field_simp [two_pi_I_ne_zero]; ring

/-- Eq. (2.10) outside the unit circle (`1 < ‖s‖`). -/
theorem thetaOne_circleIntegral_outside {s : ℂ} (hs : 1 < ‖s‖) :
    1 - (2 * Real.pi * Complex.I)⁻¹ * (∮ ξ in C(0, 1), ((ξ + 2 + ξ⁻¹) / (ξ - s))) = 1 + s⁻¹ := by
  have hs0 : s ≠ 0 := by rintro rfl; rw [norm_zero] at hs; linarith
  have hs_cb : ∀ ξ ∈ Metric.closedBall (0 : ℂ) 1, ξ - s ≠ 0 := fun ξ hξ hEq ↦ by
    have hnorm : ‖ξ‖ ≤ 1 := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hξ
    rw [sub_eq_zero.mp hEq] at hnorm; linarith
  have h1 : (∮ ξ in C(0, 1), (ξ + 2 + s⁻¹) / (ξ - s)) = 0 :=
    ((((differentiableOn_id.add (differentiableOn_const 2)).add
      (differentiableOn_const s⁻¹)).div (differentiableOn_id.sub (differentiableOn_const s))
        hs_cb).mono Metric.closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero
      zero_le_one
  rw [circleIntegral_sub_center_s hs0 hs.ne', h1, zero_sub]; field_simp [two_pi_I_ne_zero]; ring

/-- Explicit piecewise `circleIntegral` solution `N(s)` of Eq. (2.10) at `\theta = 1`. -/
def thetaOneExactN (s : ℂ) : ℂ :=
  if 1 < ‖s‖ then 1 - (2 * Real.pi * Complex.I)⁻¹ * (∮ ξ in C(0, 1), ((ξ + 2 + ξ⁻¹) / (ξ - s)))
  else (2 * Real.pi * Complex.I)⁻¹ * (∮ ξ in C(0, 1), ((ξ + 2 + ξ⁻¹) / (ξ - s))) - 1

/-- Definitional expansion of `thetaOneExactN`. -/
theorem thetaOneExactN_def (s : ℂ) : thetaOneExactN s = if 1 < ‖s‖ then
      1 - (2 * Real.pi * Complex.I)⁻¹ * (∮ ξ in C(0, 1), ((ξ + 2 + ξ⁻¹) / (ξ - s)))
    else (2 * Real.pi * Complex.I)⁻¹ * (∮ ξ in C(0, 1), ((ξ + 2 + ξ⁻¹) / (ξ - s))) - 1 := by rfl

/-- `thetaOneExactN` satisfies `N(0) = 1`, `N(s) → 1` at `∞`, and the jump sum on `‖ξ‖ = 1`. -/
theorem thetaOneExactN_properties :
    thetaOneExactN 0 = 1 ∧ Tendsto thetaOneExactN (cobounded ℂ) (𝓝 1) ∧
      ∀ ξ : ℂ, ‖ξ‖ = 1 → (1 + ξ⁻¹) + (ξ + 1) = ξ + 2 + ξ⁻¹ := by
  refine ⟨?_, ?_, fun ξ _ ↦ by ring⟩
  · rw [thetaOneExactN_def]; split_ifs with h
    exacts [by norm_num at h, by simpa using thetaOne_circleIntegral_inside (s := 0) (by simp)]
  · have hev : thetaOneExactN =ᶠ[cobounded ℂ] fun s : ℂ ↦ 1 + s⁻¹ := by
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 1] with s hs
      rw [thetaOneExactN_def]; split_ifs with h
      exacts [thetaOne_circleIntegral_outside hs, absurd hs h]
    rw [tendsto_congr' hev]; simpa using tendsto_const_nhds.add (tendsto_inv₀_cobounded (α := ℂ))

/-! ### 3. Soft-Edge `\theta = 1` Upper Inverse Joukowsky Branch -/

/-- Soft-edge `\theta = 1` upper inverse Joukowsky branch on `(a, b)`. -/
def thetaOneSoftInverseH (a b x : ℝ) : ℂ :=
  (((Real.sqrt b + Real.sqrt a) / (Real.sqrt b - Real.sqrt a) : ℝ) : ℂ) *
    joukowskyUnitUpper a b x

/-- Definitional expansion of `thetaOneSoftInverseH`. -/
theorem thetaOneSoftInverseH_def (a b x : ℝ) : thetaOneSoftInverseH a b x =
    (((Real.sqrt b + Real.sqrt a) / (Real.sqrt b - Real.sqrt a) : ℝ) : ℂ) *
      ((((2 * x - (a + b)) / (b - a) : ℝ) : ℂ) +
        ((2 * Real.sqrt ((x - a) * (b - x)) / (b - a) : ℝ) : ℂ) * Complex.I) := by rfl

/-- Soft-edge Joukowsky inversion at `\theta = 1` on `(a, b)`. -/
theorem softEdgeJoukowsky_thetaOneSoftInverseH {a b x : ℝ} (ha : 0 < a) (hab : a < b)
    (hx : x ∈ Set.Ioo a b) :
    let c₁ := ((Real.sqrt b - Real.sqrt a) / 2) ^ 2
    let c₀ := ((Real.sqrt b + Real.sqrt a) / 2) ^ 2
    softEdgeJoukowsky c₁ c₀ 1 (thetaOneSoftInverseH a b x) = (x : ℂ) := by
  intro c₁ c₀; set R := (Real.sqrt b + Real.sqrt a) / (Real.sqrt b - Real.sqrt a)
  set sx := joukowskyUnitUpper a b x; have hba : (b - a : ℝ) ≠ 0 := (sub_pos.mpr hab).ne'
  have hsb : Real.sqrt a < Real.sqrt b := Real.sqrt_lt_sqrt ha.le hab
  have hR_pos : 0 < R := div_pos (by positivity) (sub_pos.mpr hsb)
  have hns : Complex.normSq sx = 1 := joukowskyUnitUpper_normSq hab ⟨hx.1.le, hx.2.le⟩
  have hsx0 : sx ≠ 0 := fun h ↦ by simp [h] at hns
  have hprod : (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a) = b - a := by
    linear_combination Real.sq_sqrt (ha.trans hab).le - Real.sq_sqrt ha.le
  rw [softEdgeJoukowsky_def, Complex.ofReal_one, div_one, Complex.cpow_one, thetaOneSoftInverseH]
  calc ((c₁ : ℂ) * ((R : ℂ) * sx) + (c₀ : ℂ)) * (((R : ℂ) * sx + 1) / ((R : ℂ) * sx))
      = ((c₁ * R : ℝ) : ℂ) * sx + ((c₀ * R⁻¹ : ℝ) : ℂ) * sx⁻¹ + ((c₁ + c₀ : ℝ) : ℂ) := by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hR_pos.ne', hsx0]; ring
    _ = (((b - a) / 4 : ℝ) : ℂ) * (sx + sx⁻¹) + (((a + b) / 2 : ℝ) : ℂ) := by
        rw [show c₁ * R = (b - a) / 4 by
            dsimp [c₁, R]; rw [← hprod]; field_simp [(sub_pos.mpr hsb).ne']; ring,
          show c₀ * R⁻¹ = (b - a) / 4 by
            dsimp [c₀, R]; rw [← hprod]
            field_simp [show Real.sqrt b + Real.sqrt a ≠ 0 by positivity]; ring,
          show c₁ + c₀ = (a + b) / 2 by
            dsimp [c₁, c₀]
            linear_combination (Real.sq_sqrt ha.le + Real.sq_sqrt (ha.trans hab).le) / 2]
        push_cast; ring
    _ = (x : ℂ) := by
        rw [show sx + sx⁻¹ = ((2 * ((2 * x - (a + b)) / (b - a)) : ℝ) : ℂ) by
          rw [← conj_eq_inv_of_normSq hns, Complex.add_conj, (joukowskyUnitUpper_re_im a b x).1]]
        push_cast; field_simp [sub_ne_zero.mpr (Complex.ofReal_inj.ne.mpr hab.ne')]; ring

end Papers.arxiv_2010_08856
