/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajan Puri, "Non-uniqueness for the ab
   family of equations in periodic case", arXiv:2003.09250v1, https://arxiv.org/abs/2003.09250v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Periodic Wrapper and Peakon Kernels on `AddCircle (2 * π)`

Defines the $2\pi$-periodic wrapper $[x]_p = x - 2\pi\lfloor x / (2\pi)\rfloor$, the periodic
peakon kernel $\cosh([x]_p - \pi)$ and its derivative kernel $\sinh([x]_p - \pi)$ on $\mathbb{R}$
and on `AddCircle (2 * π)`, and the single- and two-peakon spatial ansatzes for Rajan Puri,
*Non-uniqueness for the ab-family of equations in Periodic case* (`arXiv:2003.09250v1`).

## Main declarations

* `Papers.arxiv_2003_09250.two_pi_pos`: positivity of `2 * π`.
* `Papers.arxiv_2003_09250.periodicWrap`:
  $[x]_p = x - 2\pi\lfloor x / (2\pi)\rfloor \in [0, 2\pi)$.
* `Papers.arxiv_2003_09250.addCircle_coe_eq_coe_iff`,
  `Papers.arxiv_2003_09250.addCircle_coe_ne_coe_iff`: equality and distinctness in
  `AddCircle (2 * π)` modulo `2πℤ`.
* `Papers.arxiv_2003_09250.peakonKernel`, `Papers.arxiv_2003_09250.peakonDerivKernel`:
  real periodic peakon kernel $\cosh([x]_p - \pi)$ and derivative kernel $\sinh([x]_p - \pi)$.
* `Papers.arxiv_2003_09250.circlePeakonKernel`,
  `Papers.arxiv_2003_09250.circlePeakonDerivKernel`: lifts to `AddCircle (2 * π)`.
* `Papers.arxiv_2003_09250.circlePeakonProfile`,
  `Papers.arxiv_2003_09250.circlePeakonProfileDeriv`: single-peakon spatial profile and weak
  spatial derivative on `AddCircle (2 * π)`.
* `Papers.arxiv_2003_09250.circleTwoPeakonProfile`,
  `Papers.arxiv_2003_09250.circleTwoPeakonProfileDeriv`: two-peakon spatial profile and weak
  spatial derivative on `AddCircle (2 * π)`.

## Source correspondence

* `periodic_case.tex` (`arXiv:2003.09250v1`):
  * Lines 129–135: periodic operator $[x]_p$ and one-peakon kernel $\cosh([x]_p - \pi)$.
  * Eq. (4) (lines 149–151): `circleTwoPeakonProfile`.
  * Section 2 proof setup (line 216): `peakonKernel` ($E(x)$) and `peakonDerivKernel` ($E'(x)$).

## Formalization notes

None in this module; see `## Formalization Notes` in `README.md`.
-/

public noncomputable section

namespace Papers.arxiv_2003_09250

open Filter Set TopologicalSpace
open scoped Real Topology

/-- Positivity of the period `2 * π`. -/
theorem two_pi_pos : 0 < 2 * Real.pi := by
  positivity

/-- The $2\pi$-periodic representative $[x]_p = x - 2\pi\lfloor x / (2\pi)\rfloor \in [0, 2\pi)$. -/
def periodicWrap (x : ℝ) : ℝ :=
  x - 2 * Real.pi * ⌊x / (2 * Real.pi)⌋

theorem periodicWrap_def (x : ℝ) :
    periodicWrap x = x - 2 * Real.pi * ⌊x / (2 * Real.pi)⌋ :=
  (rfl)

/-- Lower bound `0 ≤ [x]_p` for all `x : ℝ`. -/
theorem periodicWrap_nonneg (x : ℝ) : 0 ≤ periodicWrap x := by
  rw [periodicWrap_def]
  have hfl : (⌊x / (2 * Real.pi)⌋ : ℝ) ≤ x / (2 * Real.pi) := Int.floor_le _
  have hmul := mul_le_mul_of_nonneg_left hfl two_pi_pos.le
  rw [mul_div_cancel₀ _ two_pi_pos.ne'] at hmul
  linarith

/-- Strict upper bound `[x]_p < 2 * π` for all `x : ℝ`. -/
theorem periodicWrap_lt_two_pi (x : ℝ) : periodicWrap x < 2 * Real.pi := by
  rw [periodicWrap_def]
  have hlt : x / (2 * Real.pi) < (⌊x / (2 * Real.pi)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hmul := mul_lt_mul_of_pos_left hlt two_pi_pos
  rw [mul_div_cancel₀ _ two_pi_pos.ne'] at hmul
  linarith

/-- On `[0, 2π)`, `periodicWrap x` equals `x`. -/
theorem periodicWrap_eq_self {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x < 2 * Real.pi) :
    periodicWrap x = x := by
  rw [periodicWrap_def]
  have hdiv0 : 0 ≤ x / (2 * Real.pi) := div_nonneg hx0 two_pi_pos.le
  have hdiv1 : x / (2 * Real.pi) < 1 := (div_lt_one two_pi_pos).2 hx2
  have hfl : ⌊x / (2 * Real.pi)⌋ = 0 :=
    Int.floor_eq_iff.2 ⟨by simpa using hdiv0, by simpa using hdiv1⟩
  simp [hfl]

@[simp]
theorem periodicWrap_zero : periodicWrap 0 = 0 :=
  periodicWrap_eq_self le_rfl two_pi_pos

/-- Integer-period invariance of `periodicWrap`. -/
theorem periodicWrap_add_two_pi_mul_int (x : ℝ) (k : ℤ) :
    periodicWrap (x + 2 * Real.pi * k) = periodicWrap x := by
  rw [periodicWrap_def, periodicWrap_def]
  have hdiv : (x + 2 * Real.pi * k) / (2 * Real.pi) = x / (2 * Real.pi) + k := by
    field_simp [two_pi_pos.ne']
  rw [hdiv, Int.floor_add_intCast]
  push_cast
  ring

theorem periodicWrap_add_two_pi (x : ℝ) :
    periodicWrap (x + 2 * Real.pi) = periodicWrap x := by
  simpa using periodicWrap_add_two_pi_mul_int x 1

theorem periodicWrap_sub_two_pi (x : ℝ) :
    periodicWrap (x - 2 * Real.pi) = periodicWrap x := by
  simpa [sub_eq_add_neg] using periodicWrap_add_two_pi_mul_int x (-1)

/-- Periodicity of `periodicWrap` with period `2 * π`. -/
theorem periodicWrap_periodic : Function.Periodic periodicWrap (2 * Real.pi) :=
  periodicWrap_add_two_pi

@[simp]
theorem periodicWrap_two_pi_mul_int (k : ℤ) :
    periodicWrap (2 * Real.pi * k) = 0 := by
  simpa using periodicWrap_add_two_pi_mul_int 0 k

/-- Characterization of the zeros of `periodicWrap` as `2πℤ`. -/
theorem periodicWrap_eq_zero_iff (x : ℝ) :
    periodicWrap x = 0 ↔ ∃ k : ℤ, x = 2 * Real.pi * k := by
  constructor
  · intro h
    refine ⟨⌊x / (2 * Real.pi)⌋, ?_⟩
    rw [periodicWrap_def] at h
    linarith
  · rintro ⟨k, rfl⟩
    exact periodicWrap_two_pi_mul_int k

/-- Reflection of `periodicWrap` away from `2πℤ`. -/
theorem periodicWrap_neg {x : ℝ} (hx : ∀ k : ℤ, x ≠ 2 * Real.pi * k) :
    periodicWrap (-x) = 2 * Real.pi - periodicWrap x := by
  have hne : periodicWrap x ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := (periodicWrap_eq_zero_iff x).1 h0
    exact hx k hk
  have hpos : 0 < periodicWrap x := lt_of_le_of_ne (periodicWrap_nonneg x) (Ne.symm hne)
  have hlt : periodicWrap x < 2 * Real.pi := periodicWrap_lt_two_pi x
  have hself : periodicWrap (2 * Real.pi - periodicWrap x) = 2 * Real.pi - periodicWrap x :=
    periodicWrap_eq_self (by linarith) (by linarith)
  have heq : 2 * Real.pi - periodicWrap x = -x + 2 * Real.pi * (⌊x / (2 * Real.pi)⌋ + 1) := by
    rw [periodicWrap_def]
    ring
  rw [← hself, heq]
  have hper := periodicWrap_add_two_pi_mul_int (-x) (⌊x / (2 * Real.pi)⌋ + 1)
  simpa only [Int.cast_add, Int.cast_one] using hper.symm

/-- Odd symmetry of `[x]_p - π` away from `2πℤ`. -/
theorem periodicWrap_sub_pi_neg {x : ℝ} (hx : ∀ k : ℤ, x ≠ 2 * Real.pi * k) :
    periodicWrap (-x) - Real.pi = -(periodicWrap x - Real.pi) := by
  rw [periodicWrap_neg hx]
  ring

/-- Equality in `AddCircle (2 * π)` characterized via `2πℤ`. -/
theorem addCircle_coe_eq_coe_iff (x y : ℝ) :
    (x : AddCircle (2 * Real.pi)) = (y : AddCircle (2 * Real.pi)) ↔
      ∃ k : ℤ, x - y = 2 * Real.pi * k := by
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [zsmul_eq_mul] at hk
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [zsmul_eq_mul]
    linarith

/-- Distinctness in `AddCircle (2 * π)` characterized via `2πℤ`. -/
theorem addCircle_coe_ne_coe_iff (x y : ℝ) :
    (x : AddCircle (2 * Real.pi)) ≠ (y : AddCircle (2 * Real.pi)) ↔
      ∀ k : ℤ, x - y ≠ 2 * Real.pi * k := by
  simp [addCircle_coe_eq_coe_iff]

/-- The periodic peakon kernel $\cosh([x]_p - \pi)$ on `ℝ`. -/
def peakonKernel (x : ℝ) : ℝ :=
  Real.cosh (periodicWrap x - Real.pi)

/-- The spatial derivative $\sinh([x]_p - \pi)$ of the periodic peakon kernel away from
$2\pi\mathbb{Z}$. -/
def peakonDerivKernel (x : ℝ) : ℝ :=
  Real.sinh (periodicWrap x - Real.pi)

theorem peakonKernel_def (x : ℝ) :
    peakonKernel x = Real.cosh (periodicWrap x - Real.pi) :=
  (rfl)

theorem peakonDerivKernel_def (x : ℝ) :
    peakonDerivKernel x = Real.sinh (periodicWrap x - Real.pi) :=
  (rfl)

@[simp]
theorem peakonKernel_zero : peakonKernel 0 = Real.cosh Real.pi := by
  simp [peakonKernel_def]

@[simp]
theorem peakonDerivKernel_zero : peakonDerivKernel 0 = -Real.sinh Real.pi := by
  simp [peakonDerivKernel_def]

@[simp]
theorem peakonKernel_pi : peakonKernel Real.pi = 1 := by
  rw [peakonKernel_def, periodicWrap_eq_self Real.pi_pos.le (by linarith [Real.pi_pos])]
  simp

@[simp]
theorem peakonDerivKernel_pi : peakonDerivKernel Real.pi = 0 := by
  rw [peakonDerivKernel_def, periodicWrap_eq_self Real.pi_pos.le (by linarith [Real.pi_pos])]
  simp

theorem peakonKernel_add_two_pi_mul_int (x : ℝ) (k : ℤ) :
    peakonKernel (x + 2 * Real.pi * k) = peakonKernel x := by
  simp [peakonKernel_def, periodicWrap_add_two_pi_mul_int]

theorem peakonDerivKernel_add_two_pi_mul_int (x : ℝ) (k : ℤ) :
    peakonDerivKernel (x + 2 * Real.pi * k) = peakonDerivKernel x := by
  simp [peakonDerivKernel_def, periodicWrap_add_two_pi_mul_int]

/-- Periodicity of `peakonKernel`. -/
theorem peakonKernel_periodic : Function.Periodic peakonKernel (2 * Real.pi) := fun x ↦ by
  simpa using peakonKernel_add_two_pi_mul_int x 1

/-- Periodicity of `peakonDerivKernel`. -/
theorem peakonDerivKernel_periodic : Function.Periodic peakonDerivKernel (2 * Real.pi) := fun x ↦ by
  simpa using peakonDerivKernel_add_two_pi_mul_int x 1

/-- Even symmetry of `peakonKernel` on all of `ℝ`. -/
theorem peakonKernel_neg (x : ℝ) : peakonKernel (-x) = peakonKernel x := by
  by_cases h : ∃ k : ℤ, x = 2 * Real.pi * k
  · obtain ⟨k, rfl⟩ := h
    have hneg : -(2 * Real.pi * (k : ℝ)) = 2 * Real.pi * (-k : ℤ) := by push_cast; ring
    rw [peakonKernel_def, peakonKernel_def, hneg, periodicWrap_two_pi_mul_int,
      periodicWrap_two_pi_mul_int]
  · push Not at h
    rw [peakonKernel_def, peakonKernel_def, periodicWrap_sub_pi_neg h, Real.cosh_neg]

/-- Odd symmetry of `peakonDerivKernel` away from `2πℤ`. -/
theorem peakonDerivKernel_neg {x : ℝ} (hx : ∀ k : ℤ, x ≠ 2 * Real.pi * k) :
    peakonDerivKernel (-x) = -peakonDerivKernel x := by
  rw [peakonDerivKernel_def, peakonDerivKernel_def, periodicWrap_sub_pi_neg hx, Real.sinh_neg]

/-- Hyperbolic identity `peakonKernel x ^ 2 - peakonDerivKernel x ^ 2 = 1`. -/
theorem peakonKernel_sq_sub_deriv_sq (x : ℝ) :
    peakonKernel x ^ 2 - peakonDerivKernel x ^ 2 = 1 := by
  rw [peakonKernel_def, peakonDerivKernel_def, Real.cosh_sq_sub_sinh_sq]

/-- Strict positivity of `peakonKernel`. -/
theorem peakonKernel_pos (x : ℝ) : 0 < peakonKernel x :=
  Real.cosh_pos _

/-- Upper bound `peakonKernel x ≤ cosh π`. -/
theorem peakonKernel_le_cosh_pi (x : ℝ) : peakonKernel x ≤ Real.cosh Real.pi := by
  rw [peakonKernel_def, Real.cosh_le_cosh, abs_of_pos Real.pi_pos, abs_le]
  constructor <;> linarith [periodicWrap_nonneg x, periodicWrap_lt_two_pi x]

/-- Global uniform bound `|peakonDerivKernel x| ≤ sinh π`. -/
theorem abs_peakonDerivKernel_le_sinh_pi (x : ℝ) :
    |peakonDerivKernel x| ≤ Real.sinh Real.pi := by
  rw [peakonDerivKernel_def, Real.abs_sinh]
  refine Real.sinh_le_sinh.mpr ?_
  rw [abs_le]
  constructor <;> linarith [periodicWrap_nonneg x, periodicWrap_lt_two_pi x]

/-- Lower bound `1 ≤ peakonKernel x`. -/
theorem one_le_peakonKernel (x : ℝ) : 1 ≤ peakonKernel x :=
  Real.one_le_cosh _

/-- Differentiability of `peakonKernel` on `(0, 2π)` with derivative `peakonDerivKernel`. -/
theorem hasDerivAt_peakonKernel_Ioo {x : ℝ} (hx0 : 0 < x) (hx2 : x < 2 * Real.pi) :
    HasDerivAt peakonKernel (peakonDerivKernel x) x := by
  have hev : peakonKernel =ᶠ[𝓝 x] fun y ↦ Real.cosh (y - Real.pi) := by
    filter_upwards [Ioo_mem_nhds hx0 hx2] with y hy
    rw [peakonKernel_def, periodicWrap_eq_self hy.1.le hy.2]
  rw [peakonDerivKernel_def, periodicWrap_eq_self hx0.le hx2]
  have hd := (Real.hasDerivAt_cosh (x - Real.pi)).comp x ((hasDerivAt_id' x).sub_const Real.pi)
  rw [mul_one] at hd
  exact hd.congr_of_eventuallyEq hev

/-- Differentiability of `peakonDerivKernel` on `(0, 2π)` with derivative `peakonKernel`. -/
theorem hasDerivAt_peakonDerivKernel_Ioo {x : ℝ} (hx0 : 0 < x) (hx2 : x < 2 * Real.pi) :
    HasDerivAt peakonDerivKernel (peakonKernel x) x := by
  have hev : peakonDerivKernel =ᶠ[𝓝 x] fun y ↦ Real.sinh (y - Real.pi) := by
    filter_upwards [Ioo_mem_nhds hx0 hx2] with y hy
    rw [peakonDerivKernel_def, periodicWrap_eq_self hy.1.le hy.2]
  rw [peakonKernel_def, periodicWrap_eq_self hx0.le hx2]
  have hd := (Real.hasDerivAt_sinh (x - Real.pi)).comp x ((hasDerivAt_id' x).sub_const Real.pi)
  rw [mul_one] at hd
  exact hd.congr_of_eventuallyEq hev

/-- Global continuity of `peakonKernel` on `ℝ`, including across the period cuts `2πℤ`. -/
theorem continuous_peakonKernel : Continuous peakonKernel := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : ∃ k : ℤ, x = 2 * Real.pi * k
  · obtain ⟨k, rfl⟩ := hx
    let addK : ℝ → ℝ := fun y ↦ y + 2 * Real.pi * k
    let subK : ℝ → ℝ := fun y ↦ y + 2 * Real.pi * (-k : ℤ)
    have hshift : ContinuousAt peakonKernel (2 * Real.pi * k) ↔ ContinuousAt peakonKernel 0 := by
      refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
      · have h0 : addK 0 = 2 * Real.pi * k := by simp [addK]
        have hcomp : ContinuousAt (peakonKernel ∘ addK) 0 :=
          ContinuousAt.comp (h0.symm ▸ hc) (by fun_prop : ContinuousAt addK 0)
        simpa [addK, Function.comp_def, peakonKernel_add_two_pi_mul_int] using hcomp
      · have hk : subK (2 * Real.pi * k) = 0 := by simp [subK]
        have hcomp : ContinuousAt (peakonKernel ∘ subK) (2 * Real.pi * k) :=
          ContinuousAt.comp (hk.symm ▸ hc) (by fun_prop : ContinuousAt subK (2 * Real.pi * k))
        have heq : peakonKernel ∘ subK = peakonKernel := by
          ext y
          exact peakonKernel_add_two_pi_mul_int y (-k)
        rw [heq] at hcomp
        exact hcomp
    rw [hshift, ContinuousAt, peakonKernel_zero, Metric.tendsto_nhds]
    intro ε hε
    have hcontR : ContinuousAt (fun y ↦ Real.cosh (y - Real.pi)) 0 := by fun_prop
    have hcontL : ContinuousAt (fun y ↦ Real.cosh (y + Real.pi)) 0 := by fun_prop
    have hR := Metric.tendsto_nhds.1 hcontR.tendsto ε hε
    have hL := Metric.tendsto_nhds.1 hcontL.tendsto ε hε
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 two_pi_pos) two_pi_pos, hR, hL] with
      y hy hyR hyL
    rcases le_or_gt 0 y with hy0 | hy0
    · have hpk : peakonKernel y = Real.cosh (y - Real.pi) := by
        rw [peakonKernel_def, periodicWrap_eq_self hy0 hy.2]
      rw [hpk]
      simpa using hyR
    · have hpk : peakonKernel y = Real.cosh (y + Real.pi) := by
        rw [peakonKernel_def, ← periodicWrap_add_two_pi y,
          periodicWrap_eq_self (by linarith [hy.1]) (by linarith)]
        ring_nf
      rw [hpk]
      simpa using hyL
  · push Not at hx
    set k : ℤ := ⌊x / (2 * Real.pi)⌋
    have hlo : 2 * Real.pi * k < x := by
      refine lt_of_le_of_ne ?_ (hx k).symm
      have hfl : (k : ℝ) ≤ x / (2 * Real.pi) := Int.floor_le _
      have hmul := mul_le_mul_of_nonneg_left hfl two_pi_pos.le
      rwa [mul_div_cancel₀ _ two_pi_pos.ne'] at hmul
    have hhi : x < 2 * Real.pi * (k + 1) := by
      have hlt : x / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have hmul := mul_lt_mul_of_pos_left hlt two_pi_pos
      rwa [mul_div_cancel₀ _ two_pi_pos.ne'] at hmul
    have hcont : ContinuousAt (fun y ↦ Real.cosh (y - 2 * Real.pi * k - Real.pi)) x := by
      fun_prop
    refine hcont.congr ?_
    filter_upwards [Ioo_mem_nhds hlo hhi] with y hy
    rw [peakonKernel_def, ← periodicWrap_add_two_pi_mul_int y (-k)]
    have hy0 : 0 ≤ y + 2 * Real.pi * (-k : ℤ) := by push_cast; linarith [hy.1]
    have hy2 : y + 2 * Real.pi * (-k : ℤ) < 2 * Real.pi := by push_cast; linarith [hy.2]
    rw [periodicWrap_eq_self hy0 hy2]
    push_cast
    ring_nf

/-- The continuous periodic peakon kernel $\cosh([x]_p - \pi)$ lifted to `AddCircle (2 * π)`. -/
def circlePeakonKernel : C(AddCircle (2 * Real.pi), ℝ) where
  toFun := peakonKernel_periodic.lift
  continuous_toFun := continuous_coinduced_dom.2 continuous_peakonKernel

@[simp]
theorem circlePeakonKernel_coe (x : ℝ) :
    circlePeakonKernel (x : AddCircle (2 * Real.pi)) = peakonKernel x :=
  peakonKernel_periodic.lift_coe x

theorem circlePeakonKernel_neg (x : AddCircle (2 * Real.pi)) :
    circlePeakonKernel (-x) = circlePeakonKernel x := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← QuotientAddGroup.mk_neg, circlePeakonKernel_coe, circlePeakonKernel_coe,
    peakonKernel_neg]

/-- The lifted derivative kernel $\sinh([x]_p - \pi)$ on `AddCircle (2 * π)`. -/
def circlePeakonDerivKernel (x : AddCircle (2 * Real.pi)) : ℝ :=
  peakonDerivKernel_periodic.lift x

@[simp]
theorem circlePeakonDerivKernel_coe (x : ℝ) :
    circlePeakonDerivKernel (x : AddCircle (2 * Real.pi)) = peakonDerivKernel x :=
  peakonDerivKernel_periodic.lift_coe x

/-- Single-peakon spatial profile `x ↦ c * cosh([x - q]_p - π)` on `AddCircle (2 * π)`. -/
def circlePeakonProfile (c q : ℝ) (x : AddCircle (2 * Real.pi)) : ℝ :=
  c * circlePeakonKernel (x - (q : AddCircle (2 * Real.pi)))

theorem circlePeakonProfile_def (c q : ℝ) (x : AddCircle (2 * Real.pi)) :
    circlePeakonProfile c q x = c * circlePeakonKernel (x - (q : AddCircle (2 * Real.pi))) :=
  (rfl)

@[simp]
theorem circlePeakonProfile_coe (c q x : ℝ) :
    circlePeakonProfile c q (x : AddCircle (2 * Real.pi)) = c * peakonKernel (x - q) := by
  rw [circlePeakonProfile_def, ← QuotientAddGroup.mk_sub, circlePeakonKernel_coe]

@[simp]
theorem circlePeakonProfile_zero_left (q : ℝ) (x : AddCircle (2 * Real.pi)) :
    circlePeakonProfile 0 q x = 0 := by
  simp [circlePeakonProfile_def]

theorem circlePeakonProfile_neg_x (c q : ℝ) (x : AddCircle (2 * Real.pi)) :
    circlePeakonProfile c q (-x) = circlePeakonProfile c (-q) x := by
  rw [circlePeakonProfile_def, circlePeakonProfile_def,
    show -x - (q : AddCircle (2 * Real.pi)) = -(x - (-q : ℝ)) by
      rw [QuotientAddGroup.mk_neg]; abel,
    circlePeakonKernel_neg]

/-- Spatial weak derivative `x ↦ c * sinh([x - q]_p - π)` of a single periodic peakon on
`AddCircle (2 * π)`. -/
def circlePeakonProfileDeriv (c q : ℝ) (x : AddCircle (2 * Real.pi)) : ℝ :=
  c * circlePeakonDerivKernel (x - (q : AddCircle (2 * Real.pi)))

theorem circlePeakonProfileDeriv_def (c q : ℝ) (x : AddCircle (2 * Real.pi)) :
    circlePeakonProfileDeriv c q x =
      c * circlePeakonDerivKernel (x - (q : AddCircle (2 * Real.pi))) :=
  (rfl)

@[simp]
theorem circlePeakonProfileDeriv_coe (c q x : ℝ) :
    circlePeakonProfileDeriv c q (x : AddCircle (2 * Real.pi)) =
      c * peakonDerivKernel (x - q) := by
  rw [circlePeakonProfileDeriv_def, ← QuotientAddGroup.mk_sub, circlePeakonDerivKernel_coe]

@[simp]
theorem circlePeakonProfileDeriv_zero_left (q : ℝ) (x : AddCircle (2 * Real.pi)) :
    circlePeakonProfileDeriv 0 q x = 0 := by
  simp [circlePeakonProfileDeriv_def]

/-- Space-time two-peakon ansatz
$u(t, x) = p_1(t)\cosh([x - q_1(t)]_p - \pi) + p_2(t)\cosh([x - q_2(t)]_p - \pi)$ on
`AddCircle (2 * π)`. -/
def circleTwoPeakonProfile (q₁ q₂ p₁ p₂ : ℝ → ℝ) (t : ℝ)
    (x : AddCircle (2 * Real.pi)) : ℝ :=
  circlePeakonProfile (p₁ t) (q₁ t) x + circlePeakonProfile (p₂ t) (q₂ t) x

theorem circleTwoPeakonProfile_def (q₁ q₂ p₁ p₂ : ℝ → ℝ) (t : ℝ)
    (x : AddCircle (2 * Real.pi)) :
    circleTwoPeakonProfile q₁ q₂ p₁ p₂ t x =
      circlePeakonProfile (p₁ t) (q₁ t) x + circlePeakonProfile (p₂ t) (q₂ t) x :=
  (rfl)

theorem circleTwoPeakonProfile_comm (q₁ q₂ p₁ p₂ : ℝ → ℝ) (t : ℝ)
    (x : AddCircle (2 * Real.pi)) :
    circleTwoPeakonProfile q₁ q₂ p₁ p₂ t x = circleTwoPeakonProfile q₂ q₁ p₂ p₁ t x :=
  add_comm _ _

/-- Spatial weak derivative of `circleTwoPeakonProfile` on `AddCircle (2 * π)`. -/
def circleTwoPeakonProfileDeriv (q₁ q₂ p₁ p₂ : ℝ → ℝ) (t : ℝ)
    (x : AddCircle (2 * Real.pi)) : ℝ :=
  circlePeakonProfileDeriv (p₁ t) (q₁ t) x + circlePeakonProfileDeriv (p₂ t) (q₂ t) x

theorem circleTwoPeakonProfileDeriv_def (q₁ q₂ p₁ p₂ : ℝ → ℝ) (t : ℝ)
    (x : AddCircle (2 * Real.pi)) :
    circleTwoPeakonProfileDeriv q₁ q₂ p₁ p₂ t x =
      circlePeakonProfileDeriv (p₁ t) (q₁ t) x + circlePeakonProfileDeriv (p₂ t) (q₂ t) x :=
  (rfl)

end Papers.arxiv_2003_09250

end
