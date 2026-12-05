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

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Papers.arxiv_2003_09250.QHWZSystem

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Initial Separation Bounds, Momentum-Difference Monotonicity, and Finite-Time Peakon Collision

Constructs the initial peakon separation `initialSeparation a ∈ (0, π)` and proves sharp sign and
magnitude bounds for the periodic kernel factor `abKernelFactorSmooth a` on
`[0, initialSeparation a]` for all `a ≠ 0`, establishes the derivative identity and monotonicity
of `p(t) = p₂(t)² - p₁(t)² = h(t) * w(t)` together with strict sign preservation of
`z(t) = p₁(t) p₂(t)` and non-vanishing of `p₁(t), p₂(t)` along `IsQHWZSol`, and proves
finite-time two-peakon collision on the circle across all parameter regimes (`a > 0` and `a < 0`,
`b > 2`, `b < 2`, and `b = 2`), including the overtaking-soliton collision regime (`a > 0, b < 2`
with `p₁(0) > p₂(0) > 0`), for *Non-uniqueness for the ab-family of equations in Periodic case*
by Rajan Puri (`arXiv:2003.09250v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2003_09250.initialSeparation`,
  `Papers.arxiv_2003_09250.initialSeparation_mem_Ioo`,
  `Papers.arxiv_2003_09250.abKernelFactor_pos_bounds_of_pos`,
  `Papers.arxiv_2003_09250.abKernelFactor_neg_bounds_of_neg`,
  `Papers.arxiv_2003_09250.abKernelFactorSmooth_ne_zero_of_ne_zero`: initial separation
  `μ(a) ∈ (0, π)` and uniform positive/negative bounds on `L_a` over `[0, μ(a)]` for `a ≠ 0`.
* `Papers.arxiv_2003_09250.qhwz_hasDerivWithinAt_mul_hw`,
  `Papers.arxiv_2003_09250.qhwz_cosh_quad_ge`,
  `Papers.arxiv_2003_09250.qhwz_cosh_quad_pos`,
  `Papers.arxiv_2003_09250.qhwz_z_sign_and_momenta_ne_zero`,
  `Papers.arxiv_2003_09250.qhwz_hw_le_initial`,
  `Papers.arxiv_2003_09250.qhwz_hw_ge_initial`: derivative and monotonicity of `h(t) * w(t)` and
  global non-vanishing of `p₁(t), p₂(t)` prior to collision.
* `Papers.arxiv_2003_09250.exists_finite_time_twoPeakon_collision`: finite-time collision of
  periodic two-peakon ODE solutions with `T_c ≤ (q₂₀ - q₁₀) / ε` and left limits
  `(q*, q*, p₁*, p₂*)` for all `a ≠ 0` and `b ∈ ℝ`.
* `Papers.arxiv_2003_09250.exists_overtaking_twoPeakon_collision`: overtaking-soliton collision
  for `a > 0` and `b < 2` with `0 < p₂₀ < p₁₀`, `q₁₀ < q₂₀`, and `0 < p₁(t), 0 < p₂(t)` on
  `[0, T_c)`.

## Source correspondence

* `periodic_case.tex` (`arXiv:2003.09250v1`):
  * Section 2 initial separation `μ(a)` and kernel bounds (lines 200–208, 356–360, 397–401):
    `initialSeparation`, `initialSeparation_mem_Ioo`, `abKernelFactor_pos_bounds_of_pos`,
    `abKernelFactor_neg_bounds_of_neg`, `abKernelFactorSmooth_ne_zero_of_ne_zero`.
  * Section 2 `p(t) = p₂(t)² - p₁(t)²` derivative and Cases 1–4 monotonicity (lines 193–198,
    293–423): `qhwz_hasDerivWithinAt_mul_hw`, `qhwz_cosh_quad_ge`, `qhwz_cosh_quad_pos`,
    `qhwz_z_sign_and_momenta_ne_zero`, `qhwz_hw_le_initial`, `qhwz_hw_ge_initial`,
    `exists_twoPeakon_collision_case1`, `exists_twoPeakon_collision_case2`,
    `exists_twoPeakon_collision_case3`, `exists_twoPeakon_collision_case4`.
  * Section 2 Theorem 2.3 (lines 290–426) and collision-time remark (line 425):
    `exists_finite_time_twoPeakon_collision`, `exists_overtaking_twoPeakon_collision`.

## Formalization notes

* Restores the omitted `sinh² π` scaling in the target values of `L_a(0) = 2 a sinh² π` and
  `L_a(μ(a))` (lines 202–208, 356–361, 397–405) so that `[0, μ(a)] ⊂ [0, π)` avoids zeros of `L_a`
  for every `a ≠ 0` (see `## Formalization Notes` in `README.md`).
-/

public noncomputable section

namespace Papers.arxiv_2003_09250

open Filter Set
open scoped Real Topology

/-! ## 1. Initial Separation `μ(a) ∈ (0, π)` and Sharp `abKernelFactor` Bounds -/

/-- Initial peakon separation `μ(a) ∈ (0, π)` chosen so that `abKernelFactorSmooth a` has strict
constant sign and explicit uniform bounds on `[0, initialSeparation a]` for every `a ≠ 0`. -/
def initialSeparation (a : ℝ) : ℝ :=
  if 0 ≤ a ∧ a ≤ 1 then
    Real.pi / 2
  else
    Real.pi - Real.arsinh (Real.sqrt ((2 * a - 1) / (3 * a - 1)) * Real.sinh Real.pi)

theorem initialSeparation_def (a : ℝ) :
    initialSeparation a =
      if 0 ≤ a ∧ a ≤ 1 then
        Real.pi / 2
      else
        Real.pi - Real.arsinh (Real.sqrt ((2 * a - 1) / (3 * a - 1)) * Real.sinh Real.pi) :=
  (rfl)

theorem initialSeparation_of_mem_Icc {a : ℝ} (ha : a ∈ Set.Icc 0 1) :
    initialSeparation a = Real.pi / 2 := by
  rw [initialSeparation_def]
  exact ite_eq_left_iff.mpr fun h ↦ (h ⟨ha.1, ha.2⟩).elim

theorem initialSeparation_of_neg {a : ℝ} (ha : a < 0) :
    initialSeparation a =
      Real.pi - Real.arsinh (Real.sqrt ((2 * a - 1) / (3 * a - 1)) * Real.sinh Real.pi) := by
  rw [initialSeparation_def]
  exact ite_eq_right_iff.mpr fun h ↦ (not_le.mpr ha h.1).elim

theorem initialSeparation_of_one_lt {a : ℝ} (ha : 1 < a) :
    initialSeparation a =
      Real.pi - Real.arsinh (Real.sqrt ((2 * a - 1) / (3 * a - 1)) * Real.sinh Real.pi) := by
  rw [initialSeparation_def]
  exact ite_eq_right_iff.mpr fun h ↦ (not_le.mpr ha h.2).elim

private lemma sep_ratio_mem_Ioo_of_neg {a : ℝ} (ha : a < 0) :
    (2 * a - 1) / (3 * a - 1) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hden : 0 < 1 - 3 * a := by linarith
  have heq : (2 * a - 1) / (3 * a - 1) = (1 - 2 * a) / (1 - 3 * a) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring
  rw [heq]
  exact ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩

private lemma sep_ratio_mem_Ioo_of_one_lt {a : ℝ} (ha : 1 < a) :
    (2 * a - 1) / (3 * a - 1) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hden : 0 < 3 * a - 1 := by linarith
  exact ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩

private lemma pi_sub_arsinh_mem_Ioo {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Real.pi - Real.arsinh (Real.sqrt r * Real.sinh Real.pi) ∈ Set.Ioo 0 Real.pi := by
  have hsp : 0 < Real.sinh Real.pi := Real.sinh_pos_iff.mpr Real.pi_pos
  have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr.1
  have hsr_lt : Real.sqrt r < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hr.1.le hr.2
  have hprod_pos : 0 < Real.sqrt r * Real.sinh Real.pi := mul_pos hsr_pos hsp
  have hprod_lt : Real.sqrt r * Real.sinh Real.pi < Real.sinh Real.pi := by nlinarith
  have ha_pos : 0 < Real.arsinh (Real.sqrt r * Real.sinh Real.pi) :=
    Real.arsinh_pos_iff.mpr hprod_pos
  have ha_lt : Real.arsinh (Real.sqrt r * Real.sinh Real.pi) < Real.pi :=
    calc Real.arsinh (Real.sqrt r * Real.sinh Real.pi)
        < Real.arsinh (Real.sinh Real.pi) := Real.arsinh_lt_arsinh.mpr hprod_lt
      _ = Real.pi := Real.arsinh_sinh Real.pi
  exact ⟨by linarith, by linarith⟩

/-- For every `a : ℝ`, the initial separation `initialSeparation a` lies strictly in `(0, π)`. -/
theorem initialSeparation_mem_Ioo (a : ℝ) : initialSeparation a ∈ Set.Ioo 0 Real.pi := by
  by_cases h : 0 ≤ a ∧ a ≤ 1
  · rw [initialSeparation_of_mem_Icc h]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · rcases lt_or_ge a 0 with ha | ha
    · rw [initialSeparation_of_neg ha]
      exact pi_sub_arsinh_mem_Ioo (sep_ratio_mem_Ioo_of_neg ha)
    · have ha1 : 1 < a := lt_of_not_ge fun hle ↦ h ⟨ha, hle⟩
      rw [initialSeparation_of_one_lt ha1]
      exact pi_sub_arsinh_mem_Ioo (sep_ratio_mem_Ioo_of_one_lt ha1)

/-- Strict positivity `0 < initialSeparation a` for all `a : ℝ`. -/
theorem initialSeparation_pos (a : ℝ) : 0 < initialSeparation a :=
  (initialSeparation_mem_Ioo a).1

/-- Strict upper bound `initialSeparation a < π` for all `a : ℝ`. -/
theorem initialSeparation_lt_pi (a : ℝ) : initialSeparation a < Real.pi :=
  (initialSeparation_mem_Ioo a).2

private lemma abKernelFactorSmooth_pi_sub_arsinh {a : ℝ}
    (hr : 0 ≤ (2 * a - 1) / (3 * a - 1)) (hden : 3 * a - 1 ≠ 0) :
    abKernelFactorSmooth a
        (Real.pi - Real.arsinh (Real.sqrt ((2 * a - 1) / (3 * a - 1)) * Real.sinh Real.pi)) =
      a * Real.sinh Real.pi ^ 2 := by
  rw [abKernelFactorSmooth_def]
  have hsub : Real.pi -
      Real.arsinh (Real.sqrt ((2 * a - 1) / (3 * a - 1)) * Real.sinh Real.pi) - Real.pi =
      -Real.arsinh (Real.sqrt ((2 * a - 1) / (3 * a - 1)) * Real.sinh Real.pi) := by ring
  rw [hsub, Real.sinh_neg, neg_sq, Real.sinh_arsinh, mul_pow, Real.sq_sqrt hr]
  have hmul : (3 * a - 1) * ((2 * a - 1) / (3 * a - 1) * Real.sinh Real.pi ^ 2) =
      (2 * a - 1) * Real.sinh Real.pi ^ 2 := by
    rw [← mul_assoc, mul_div_cancel₀ _ hden]
  rw [hmul]
  ring

/-- When `a < 0`, `abKernelFactorSmooth a (initialSeparation a) = a * sinh² π < 0`. -/
theorem abKernelFactorSmooth_initialSeparation_of_neg {a : ℝ} (ha : a < 0) :
    abKernelFactorSmooth a (initialSeparation a) = a * Real.sinh Real.pi ^ 2 := by
  rw [initialSeparation_of_neg ha]
  exact abKernelFactorSmooth_pi_sub_arsinh (sep_ratio_mem_Ioo_of_neg ha).1.le (by linarith)

/-- When `1 < a`, `abKernelFactorSmooth a (initialSeparation a) = a * sinh² π > 0`. -/
theorem abKernelFactorSmooth_initialSeparation_of_one_lt {a : ℝ} (ha : 1 < a) :
    abKernelFactorSmooth a (initialSeparation a) = a * Real.sinh Real.pi ^ 2 := by
  rw [initialSeparation_of_one_lt ha]
  exact abKernelFactorSmooth_pi_sub_arsinh (sep_ratio_mem_Ioo_of_one_lt ha).1.le (by linarith)

private lemma sinh_sub_pi_sq_antitoneOn {q₁ q₂ : ℝ} (hle : q₁ ≤ q₂) (hq₂ : q₂ ≤ Real.pi) :
    Real.sinh (q₂ - Real.pi) ^ 2 ≤ Real.sinh (q₁ - Real.pi) ^ 2 := by
  have h1 : 0 ≤ Real.pi - q₂ := by linarith
  have h2 : Real.pi - q₂ ≤ Real.pi - q₁ := by linarith
  rw [show q₂ - Real.pi = -(Real.pi - q₂) by ring,
    show q₁ - Real.pi = -(Real.pi - q₁) by ring, Real.sinh_neg, Real.sinh_neg, neg_sq, neg_sq]
  exact pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr h1) (Real.sinh_le_sinh.mpr h2) 2

/-- For every `a > 0`, there exists a uniform positive constant `c_lo > 0` bounding
`abKernelFactorSmooth a` from below on `[0, initialSeparation a]`. -/
theorem abKernelFactor_pos_bounds_of_pos {a : ℝ} (ha : 0 < a) :
    ∃ c_lo > (0 : ℝ),
      ∀ q ∈ Set.Icc 0 (initialSeparation a), c_lo ≤ abKernelFactorSmooth a q := by
  rcases le_or_gt a 1 with ha1 | ha1
  · have hμ : initialSeparation a = Real.pi / 2 := initialSeparation_of_mem_Icc ⟨ha.le, ha1⟩
    have hsh_pos : 0 < Real.sinh (Real.pi / 2) :=
      Real.sinh_pos_iff.mpr (by linarith [Real.pi_pos])
    refine ⟨2 * a * Real.sinh (Real.pi / 2) ^ 2, by positivity, fun q hq ↦ ?_⟩
    rw [hμ] at hq
    have hlo : Real.sinh (Real.pi / 2) ^ 2 ≤ Real.sinh (q - Real.pi) ^ 2 := by
      have h := sinh_sub_pi_sq_antitoneOn hq.2 (by linarith [Real.pi_pos])
      rwa [show Real.pi / 2 - Real.pi = -(Real.pi / 2) by ring, Real.sinh_neg, neg_sq] at h
    have hhi : Real.sinh (q - Real.pi) ^ 2 ≤ Real.sinh Real.pi ^ 2 := by
      have h := sinh_sub_pi_sq_antitoneOn hq.1 (by linarith [hq.2, Real.pi_pos])
      rwa [zero_sub, Real.sinh_neg, neg_sq] at h
    have hdecomp : abKernelFactorSmooth a q =
        (1 - a) * (Real.sinh Real.pi ^ 2 - Real.sinh (q - Real.pi) ^ 2) +
          2 * a * Real.sinh (q - Real.pi) ^ 2 := by
      rw [abKernelFactorSmooth_def]; ring
    have hterm1 : 0 ≤ (1 - a) * (Real.sinh Real.pi ^ 2 - Real.sinh (q - Real.pi) ^ 2) :=
      mul_nonneg (by linarith) (by linarith)
    rw [hdecomp]
    nlinarith
  · have hsp : 0 < Real.sinh Real.pi ^ 2 :=
      sq_pos_of_pos (Real.sinh_pos_iff.mpr Real.pi_pos)
    refine ⟨a * Real.sinh Real.pi ^ 2, mul_pos ha hsp, fun q hq ↦ ?_⟩
    have hlo := sinh_sub_pi_sq_antitoneOn hq.2 (initialSeparation_lt_pi a).le
    have h3a : 0 < 3 * a - 1 := by linarith
    calc a * Real.sinh Real.pi ^ 2
        = abKernelFactorSmooth a (initialSeparation a) :=
          (abKernelFactorSmooth_initialSeparation_of_one_lt ha1).symm
      _ = (1 - a) * Real.sinh Real.pi ^ 2 +
            (3 * a - 1) * Real.sinh (initialSeparation a - Real.pi) ^ 2 := by
          rw [abKernelFactorSmooth_def]
      _ ≤ (1 - a) * Real.sinh Real.pi ^ 2 + (3 * a - 1) * Real.sinh (q - Real.pi) ^ 2 := by
          nlinarith
      _ = abKernelFactorSmooth a q := by rw [abKernelFactorSmooth_def]

/-- For every `a < 0`, `abKernelFactorSmooth a` satisfies
`2 * a * sinh² π ≤ abKernelFactorSmooth a q ≤ a * sinh² π < 0` on `[0, initialSeparation a]`. -/
theorem abKernelFactor_neg_bounds_of_neg {a : ℝ} (ha : a < 0) :
    ∀ q ∈ Set.Icc 0 (initialSeparation a),
      2 * a * Real.sinh Real.pi ^ 2 ≤ abKernelFactorSmooth a q ∧
        abKernelFactorSmooth a q ≤ a * Real.sinh Real.pi ^ 2 := by
  intro q hq
  have hμ_le_pi : initialSeparation a ≤ Real.pi := (initialSeparation_lt_pi a).le
  have hlo := sinh_sub_pi_sq_antitoneOn hq.2 hμ_le_pi
  have hhi : Real.sinh (q - Real.pi) ^ 2 ≤ Real.sinh Real.pi ^ 2 := by
    have h := sinh_sub_pi_sq_antitoneOn hq.1 (hq.2.trans hμ_le_pi)
    rwa [zero_sub, Real.sinh_neg, neg_sq] at h
  have h3a : 3 * a - 1 < 0 := by linarith
  refine ⟨?_, ?_⟩
  · rw [abKernelFactorSmooth_def]
    nlinarith
  · calc abKernelFactorSmooth a q
        = (1 - a) * Real.sinh Real.pi ^ 2 + (3 * a - 1) * Real.sinh (q - Real.pi) ^ 2 := by
          rw [abKernelFactorSmooth_def]
      _ ≤ (1 - a) * Real.sinh Real.pi ^ 2 +
            (3 * a - 1) * Real.sinh (initialSeparation a - Real.pi) ^ 2 := by
          nlinarith
      _ = abKernelFactorSmooth a (initialSeparation a) := by rw [abKernelFactorSmooth_def]
      _ = a * Real.sinh Real.pi ^ 2 := abKernelFactorSmooth_initialSeparation_of_neg ha

/-- For every `a ≠ 0`, `abKernelFactorSmooth a` has no zeros on `[0, initialSeparation a]`. -/
theorem abKernelFactorSmooth_ne_zero_of_ne_zero {a : ℝ} (ha : a ≠ 0) :
    ∀ q ∈ Set.Icc 0 (initialSeparation a), abKernelFactorSmooth a q ≠ 0 := by
  rcases lt_trichotomy a 0 with hneg | rfl | hpos
  · intro q hq
    have hsp : 0 < Real.sinh Real.pi ^ 2 :=
      sq_pos_of_pos (Real.sinh_pos_iff.mpr Real.pi_pos)
    have hhi := (abKernelFactor_neg_bounds_of_neg hneg q hq).2
    have haneg : a * Real.sinh Real.pi ^ 2 < 0 := mul_neg_of_neg_of_pos hneg hsp
    linarith
  · exact (ha rfl).elim
  · obtain ⟨c_lo, hc_pos, hlo⟩ := abKernelFactor_pos_bounds_of_pos hpos
    exact fun q hq ↦ (hc_pos.trans_le (hlo q hq)).ne'

/-- For every `a ≠ 0`, the periodic kernel factor `abKernelFactor a` has no zeros on
`[0, initialSeparation a]`. -/
theorem abKernelFactor_ne_zero_of_ne_zero {a : ℝ} (ha : a ≠ 0) :
    ∀ q ∈ Set.Icc 0 (initialSeparation a), abKernelFactor a q ≠ 0 := by
  intro q hq
  have hq2 : q < 2 * Real.pi := by linarith [hq.2, initialSeparation_lt_pi a, Real.pi_pos]
  rw [abKernelFactor_eq_smooth hq.1 hq2]
  exact abKernelFactorSmooth_ne_zero_of_ne_zero ha q hq

/-! ## 2. Monotonicity of `p(t) = h(t) * w(t)` and Non-Vanishing of `p₁(t), p₂(t)` -/

/-- Along any solution `IsQHWZSol` on `[0, T)` with `q(t) ∈ [0, 2π)` and consistent initial data
`h₀ = p₂₀ - p₁₀`, `w₀ = p₁₀ + p₂₀`, `z₀ = p₁₀ * p₂₀`, the squared-momentum difference
`p(t) = p₂(t)² - p₁(t)² = h(t) * w(t)` has right-hand derivative within `[0, T)` equal to
`2 * (b - 2) * z(t) * sinh(π - q(t))` multiplied by
`((h(t)² + w(t)²) / 2) * cosh π + 2 * z(t) * cosh(q(t) - π)`. -/
theorem qhwz_hasDerivWithinAt_mul_hw {a b μ h₀ w₀ z₀ T p₁₀ p₂₀ : ℝ} {q h w z : ℝ → ℝ}
    (hsol : IsQHWZSol a b μ h₀ w₀ z₀ T q h w z)
    (hh₀ : p₂₀ - p₁₀ = h₀) (hw₀ : p₁₀ + p₂₀ = w₀) (hz₀ : p₁₀ * p₂₀ = z₀)
    (hq : ∀ t ∈ Set.Ico 0 T, q t ∈ Set.Ico 0 (2 * Real.pi)) :
    ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt (fun s ↦ h s * w s)
        (2 * (b - 2) * z t * Real.sinh (Real.pi - q t) *
          (((h t ^ 2 + w t ^ 2) / 2) * Real.cosh Real.pi +
            2 * z t * Real.cosh (q t - Real.pi)))
        (Set.Ico 0 T) t := by
  have hp_mul := qhwzP1_mul_qhwzP2 hsol hh₀ hw₀ hz₀
  obtain ⟨_, _, _, _, _, hd⟩ := isQHWZSol_iff.mp hsol
  intro t ht
  obtain ⟨_, hdh, hdw, _⟩ := hd t ht
  have hzt : (w t - h t) / 2 * ((w t + h t) / 2) = z t := by
    simpa only [qhwzP1_apply, qhwzP2_apply] using hp_mul t ht
  have hqt := hq t ht
  have hc : peakonKernel (q t) = Real.cosh (q t - Real.pi) := by
    rw [peakonKernel_def, periodicWrap_eq_self hqt.1 hqt.2]
  have hs : peakonDerivKernel (q t) = -Real.sinh (Real.pi - q t) := by
    rw [peakonDerivKernel_def, periodicWrap_eq_self hqt.1 hqt.2, ← Real.sinh_neg]
    congr 1; ring
  refine (hdh.mul hdw).congr_deriv ?_
  rw [hc, hs, ← hzt]
  ring

/-- Lower bound `w² cosh(q - π) ≤ ((h² + w²) / 2) cosh π + 2 z cosh(q - π)` (and hence
nonnegativity) whenever `q ∈ (0, 2π)` and `w² - h² = 4 z`. -/
theorem qhwz_cosh_quad_ge {q h w z : ℝ} (hq : q ∈ Set.Ioo 0 (2 * Real.pi))
    (hz : w ^ 2 - h ^ 2 = 4 * z) :
    w ^ 2 * Real.cosh (q - Real.pi) ≤
      ((h ^ 2 + w ^ 2) / 2) * Real.cosh Real.pi + 2 * z * Real.cosh (q - Real.pi) := by
  have hc_lt : Real.cosh (q - Real.pi) < Real.cosh Real.pi := by
    rw [Real.cosh_lt_cosh, abs_of_pos Real.pi_pos, abs_lt]
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hdecomp :
      ((h ^ 2 + w ^ 2) / 2) * Real.cosh Real.pi + 2 * z * Real.cosh (q - Real.pi) -
          w ^ 2 * Real.cosh (q - Real.pi) =
        ((h ^ 2 + w ^ 2) / 2) * (Real.cosh Real.pi - Real.cosh (q - Real.pi)) := by
    linear_combination -(Real.cosh (q - Real.pi) / 2) * hz
  have hnonneg :
      0 ≤ ((h ^ 2 + w ^ 2) / 2) * (Real.cosh Real.pi - Real.cosh (q - Real.pi)) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

/-- Strict positivity `0 < ((h² + w²) / 2) cosh π + 2 z cosh(q - π)` whenever `q ∈ (0, 2π)`,
`w² - h² = 4 z`, and `z ≠ 0`. -/
theorem qhwz_cosh_quad_pos {q h w z : ℝ} (hq : q ∈ Set.Ioo 0 (2 * Real.pi))
    (hz : w ^ 2 - h ^ 2 = 4 * z) (hz_ne : z ≠ 0) :
    0 < ((h ^ 2 + w ^ 2) / 2) * Real.cosh Real.pi + 2 * z * Real.cosh (q - Real.pi) := by
  have hc_lt : Real.cosh (q - Real.pi) < Real.cosh Real.pi := by
    rw [Real.cosh_lt_cosh, abs_of_pos Real.pi_pos, abs_lt]
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hhw_pos : 0 < h ^ 2 + w ^ 2 := by
    by_contra hle
    have hh0 : h = 0 := by nlinarith [sq_nonneg h, sq_nonneg w]
    have hw0 : w = 0 := by nlinarith [sq_nonneg h, sq_nonneg w]
    exact hz_ne (by rw [hh0, hw0] at hz; linarith)
  have hdecomp :
      ((h ^ 2 + w ^ 2) / 2) * Real.cosh Real.pi + 2 * z * Real.cosh (q - Real.pi) =
        ((h ^ 2 + w ^ 2) / 2) * (Real.cosh Real.pi - Real.cosh (q - Real.pi)) +
          w ^ 2 * Real.cosh (q - Real.pi) := by
    linear_combination -(Real.cosh (q - Real.pi) / 2) * hz
  have hpos1 :
      0 < ((h ^ 2 + w ^ 2) / 2) * (Real.cosh Real.pi - Real.cosh (q - Real.pi)) :=
    mul_pos (by linarith) (by linarith)
  have hnonneg2 : 0 ≤ w ^ 2 * Real.cosh (q - Real.pi) :=
    mul_nonneg (sq_nonneg w) (Real.cosh_pos _).le
  linarith

private lemma pos_of_continuousOn_Ico_ne_zero {f : ℝ → ℝ} {T : ℝ}
    (hf : ContinuousOn f (Set.Ico 0 T)) (hf0 : 0 < f 0)
    (hne : ∀ t ∈ Set.Ico 0 T, f t ≠ 0) {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    0 < f t := by
  by_contra hle
  have hlt : f t < 0 := lt_of_le_of_ne (not_lt.mp hle) (hne t ht)
  have hsub : Set.Icc 0 t ⊆ Set.Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  obtain ⟨s, hs, hfs⟩ :=
    intermediate_value_Icc' ht.1 (hf.mono hsub) ⟨hlt.le, hf0.le⟩
  exact hne s (hsub hs) hfs

private lemma qhwzZRatio_pos_along_Ico {a b μ h₀ w₀ z₀ T : ℝ} {q h w z : ℝ → ℝ}
    (hsol : IsQHWZSol a b μ h₀ w₀ z₀ T q h w z)
    (hL : ∀ t ∈ Set.Ico 0 T, abKernelFactorSmooth a (q t) ≠ 0) :
    ∀ t ∈ Set.Ico 0 T, 0 < qhwzZRatio a b μ (q t) := by
  obtain ⟨hT, hq0, _, _, _, hd⟩ := isQHWZSol_iff.mp hsol
  have hq_cont : ContinuousOn q (Set.Ico 0 T) := fun s hs ↦ (hd s hs).1.continuousWithinAt
  have hμ_ne : abKernelFactorSmooth a μ ≠ 0 := hq0 ▸ hL 0 ⟨le_rfl, hT⟩
  have hg_cont :
      ContinuousOn (fun s ↦ abKernelFactorSmooth a (q s) / abKernelFactorSmooth a μ)
        (Set.Ico 0 T) :=
    ((contDiff_abKernelFactorSmooth a).continuous.div_const _).comp_continuousOn hq_cont
  intro t ht
  refine qhwzZRatio_pos a b (pos_of_continuousOn_Ico_ne_zero hg_cont ?_ ?_ ht)
  · rw [hq0, div_self hμ_ne]; exact one_pos
  · exact fun s hs ↦ div_ne_zero (hL s hs) hμ_ne

/-- Strict sign preservation of `z(t) = p₁(t) p₂(t)` and global non-vanishing of the reconstructed
amplitudes `qhwzP1 h w t` and `qhwzP2 h w t` along `IsQHWZSol` whenever `q(t) ∈ [0, 2π)` and
`abKernelFactorSmooth a (q t) ≠ 0`. -/
theorem qhwz_z_sign_and_momenta_ne_zero {a b μ h₀ w₀ z₀ T p₁₀ p₂₀ : ℝ} {q h w z : ℝ → ℝ}
    (hsol : IsQHWZSol a b μ h₀ w₀ z₀ T q h w z)
    (hh₀ : p₂₀ - p₁₀ = h₀) (hw₀ : p₁₀ + p₂₀ = w₀) (hz₀ : p₁₀ * p₂₀ = z₀)
    (hq : ∀ t ∈ Set.Ico 0 T, q t ∈ Set.Ico 0 (2 * Real.pi))
    (hL : ∀ t ∈ Set.Ico 0 T, abKernelFactorSmooth a (q t) ≠ 0) :
    (0 < z₀ → ∀ t ∈ Set.Ico 0 T, 0 < z t) ∧
    (z₀ < 0 → ∀ t ∈ Set.Ico 0 T, z t < 0) ∧
    (z₀ ≠ 0 → ∀ t ∈ Set.Ico 0 T, z t ≠ 0 ∧ qhwzP1 h w t ≠ 0 ∧ qhwzP2 h w t ≠ 0) := by
  have hz_eq := qhwz_z_eq hsol hq hL
  have hR_pos := qhwzZRatio_pos_along_Ico hsol hL
  have hp_mul := qhwzP1_mul_qhwzP2 hsol hh₀ hw₀ hz₀
  refine ⟨fun hz_pos t ht ↦ ?_, fun hz_neg t ht ↦ ?_, fun hz_ne t ht ↦ ?_⟩
  · rw [hz_eq t ht]; exact mul_pos hz_pos (hR_pos t ht)
  · rw [hz_eq t ht]; exact mul_neg_of_neg_of_pos hz_neg (hR_pos t ht)
  · have hzt_ne : z t ≠ 0 := by
      rw [hz_eq t ht]
      exact mul_ne_zero hz_ne (hR_pos t ht).ne'
    have hprod_ne : qhwzP1 h w t * qhwzP2 h w t ≠ 0 := by rw [hp_mul t ht]; exact hzt_ne
    exact ⟨hzt_ne, left_ne_zero_of_mul hprod_ne, right_ne_zero_of_mul hprod_ne⟩

private lemma antitoneOn_Ico_of_hasDerivWithinAt_nonpos {f f' : ℝ → ℝ} {T : ℝ}
    (hd : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt f (f' t) (Set.Ico 0 T) t)
    (hle : ∀ t ∈ Set.Ico 0 T, f' t ≤ 0) :
    AntitoneOn f (Set.Ico 0 T) := by
  intro s hs t ht hst
  have hsub : Set.Icc s t ⊆ Set.Ico 0 T := fun u hu ↦ ⟨hs.1.trans hu.1, hu.2.trans_lt ht.2⟩
  have hcont : ContinuousOn f (Set.Icc s t) :=
    fun u hu ↦ (hd u (hsub hu)).continuousWithinAt.mono hsub
  have hint : ∀ u ∈ interior (Set.Icc s t),
      HasDerivWithinAt f (f' u) (interior (Set.Icc s t)) u := by
    rw [interior_Icc]
    exact fun u hu ↦ (hd u (hsub (Set.Ioo_subset_Icc_self hu))).mono
      (Set.Ioo_subset_Icc_self.trans hsub)
  have hneg : ∀ u ∈ interior (Set.Icc s t), f' u ≤ 0 := by
    rw [interior_Icc]
    exact fun u hu ↦ hle u (hsub (Set.Ioo_subset_Icc_self hu))
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s t) hcont hint hneg
    ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst

private lemma monotoneOn_Ico_of_hasDerivWithinAt_nonneg {f f' : ℝ → ℝ} {T : ℝ}
    (hd : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt f (f' t) (Set.Ico 0 T) t)
    (hge : ∀ t ∈ Set.Ico 0 T, 0 ≤ f' t) :
    MonotoneOn f (Set.Ico 0 T) := by
  intro s hs t ht hst
  have hsub : Set.Icc s t ⊆ Set.Ico 0 T := fun u hu ↦ ⟨hs.1.trans hu.1, hu.2.trans_lt ht.2⟩
  have hcont : ContinuousOn f (Set.Icc s t) :=
    fun u hu ↦ (hd u (hsub hu)).continuousWithinAt.mono hsub
  have hint : ∀ u ∈ interior (Set.Icc s t),
      HasDerivWithinAt f (f' u) (interior (Set.Icc s t)) u := by
    rw [interior_Icc]
    exact fun u hu ↦ (hd u (hsub (Set.Ioo_subset_Icc_self hu))).mono
      (Set.Ioo_subset_Icc_self.trans hsub)
  have hpos : ∀ u ∈ interior (Set.Icc s t), 0 ≤ f' u := by
    rw [interior_Icc]
    exact fun u hu ↦ hge u (hsub (Set.Ioo_subset_Icc_self hu))
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t) hcont hint hpos
    ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst

/-- When `q(t) ∈ (0, π)`, `abKernelFactorSmooth a (q t) ≠ 0`, and `(b - 2) * z₀ ≤ 0`, the product
`h(t) * w(t) = p₂(t)² - p₁(t)²` is antitone on `[0, T)` and satisfies `h(t) * w(t) ≤ h₀ * w₀`. -/
theorem qhwz_hw_le_initial {a b μ h₀ w₀ z₀ T p₁₀ p₂₀ : ℝ} {q h w z : ℝ → ℝ}
    (hsol : IsQHWZSol a b μ h₀ w₀ z₀ T q h w z)
    (hh₀ : p₂₀ - p₁₀ = h₀) (hw₀ : p₁₀ + p₂₀ = w₀) (hz₀ : p₁₀ * p₂₀ = z₀)
    (hq : ∀ t ∈ Set.Ico 0 T, q t ∈ Set.Ioo 0 Real.pi)
    (hL : ∀ t ∈ Set.Ico 0 T, abKernelFactorSmooth a (q t) ≠ 0)
    (hbz : (b - 2) * z₀ ≤ 0) :
    ∀ t ∈ Set.Ico 0 T, h t * w t ≤ h₀ * w₀ := by
  have hq_2pi : ∀ t ∈ Set.Ico 0 T, q t ∈ Set.Ioo 0 (2 * Real.pi) :=
    fun t ht ↦ ⟨(hq t ht).1, by linarith [(hq t ht).2, Real.pi_pos]⟩
  have hq_ico : ∀ t ∈ Set.Ico 0 T, q t ∈ Set.Ico 0 (2 * Real.pi) :=
    fun t ht ↦ ⟨(hq t ht).1.le, (hq_2pi t ht).2⟩
  have hd_hw := qhwz_hasDerivWithinAt_mul_hw hsol hh₀ hw₀ hz₀ hq_ico
  have hz_eq := qhwz_z_eq hsol hq_ico hL
  have hR_pos := qhwzZRatio_pos_along_Ico hsol hL
  have hp_mul := qhwzP1_mul_qhwzP2 hsol hh₀ hw₀ hz₀
  obtain ⟨hT, _, hh0, hw0, _, _⟩ := isQHWZSol_iff.mp hsol
  have hanti := antitoneOn_Ico_of_hasDerivWithinAt_nonpos hd_hw fun t ht ↦ by
    have hbz_t : (b - 2) * z t ≤ 0 := by
      rw [hz_eq t ht, show (b - 2) * (z₀ * qhwzZRatio a b μ (q t)) =
        ((b - 2) * z₀) * qhwzZRatio a b μ (q t) by ring]
      exact mul_nonpos_of_nonpos_of_nonneg hbz (hR_pos t ht).le
    have hsh_pos : 0 < Real.sinh (Real.pi - q t) :=
      Real.sinh_pos_iff.mpr (by linarith [(hq t ht).2])
    have hzt_rel : w t ^ 2 - h t ^ 2 = 4 * z t := by
      have hm := hp_mul t ht
      rw [qhwzP1_apply, qhwzP2_apply] at hm
      linarith
    have hquad_nonneg :
        0 ≤ ((h t ^ 2 + w t ^ 2) / 2) * Real.cosh Real.pi +
          2 * z t * Real.cosh (q t - Real.pi) :=
      (mul_nonneg (sq_nonneg (w t)) (Real.cosh_pos _).le).trans
        (qhwz_cosh_quad_ge (hq_2pi t ht) hzt_rel)
    have hfac1 : 2 * (b - 2) * z t * Real.sinh (Real.pi - q t) ≤ 0 := by
      have h2bz : 2 * (b - 2) * z t ≤ 0 := by linarith
      exact mul_nonpos_of_nonpos_of_nonneg h2bz hsh_pos.le
    exact mul_nonpos_of_nonpos_of_nonneg hfac1 hquad_nonneg
  intro t ht
  have hle : h t * w t ≤ h 0 * w 0 := hanti ⟨le_rfl, hT⟩ ht ht.1
  rwa [hh0, hw0] at hle

/-- When `q(t) ∈ (0, π)`, `abKernelFactorSmooth a (q t) ≠ 0`, and `0 ≤ (b - 2) * z₀`, the product
`h(t) * w(t) = p₂(t)² - p₁(t)²` is monotone on `[0, T)` and satisfies `h₀ * w₀ ≤ h(t) * w(t)`. -/
theorem qhwz_hw_ge_initial {a b μ h₀ w₀ z₀ T p₁₀ p₂₀ : ℝ} {q h w z : ℝ → ℝ}
    (hsol : IsQHWZSol a b μ h₀ w₀ z₀ T q h w z)
    (hh₀ : p₂₀ - p₁₀ = h₀) (hw₀ : p₁₀ + p₂₀ = w₀) (hz₀ : p₁₀ * p₂₀ = z₀)
    (hq : ∀ t ∈ Set.Ico 0 T, q t ∈ Set.Ioo 0 Real.pi)
    (hL : ∀ t ∈ Set.Ico 0 T, abKernelFactorSmooth a (q t) ≠ 0)
    (hbz : 0 ≤ (b - 2) * z₀) :
    ∀ t ∈ Set.Ico 0 T, h₀ * w₀ ≤ h t * w t := by
  have hq_2pi : ∀ t ∈ Set.Ico 0 T, q t ∈ Set.Ioo 0 (2 * Real.pi) :=
    fun t ht ↦ ⟨(hq t ht).1, by linarith [(hq t ht).2, Real.pi_pos]⟩
  have hq_ico : ∀ t ∈ Set.Ico 0 T, q t ∈ Set.Ico 0 (2 * Real.pi) :=
    fun t ht ↦ ⟨(hq t ht).1.le, (hq_2pi t ht).2⟩
  have hd_hw := qhwz_hasDerivWithinAt_mul_hw hsol hh₀ hw₀ hz₀ hq_ico
  have hz_eq := qhwz_z_eq hsol hq_ico hL
  have hR_pos := qhwzZRatio_pos_along_Ico hsol hL
  have hp_mul := qhwzP1_mul_qhwzP2 hsol hh₀ hw₀ hz₀
  obtain ⟨hT, _, hh0, hw0, _, _⟩ := isQHWZSol_iff.mp hsol
  have hmono := monotoneOn_Ico_of_hasDerivWithinAt_nonneg hd_hw fun t ht ↦ by
    have hbz_t : 0 ≤ (b - 2) * z t := by
      rw [hz_eq t ht, show (b - 2) * (z₀ * qhwzZRatio a b μ (q t)) =
        ((b - 2) * z₀) * qhwzZRatio a b μ (q t) by ring]
      exact mul_nonneg hbz (hR_pos t ht).le
    have hsh_pos : 0 < Real.sinh (Real.pi - q t) :=
      Real.sinh_pos_iff.mpr (by linarith [(hq t ht).2])
    have hzt_rel : w t ^ 2 - h t ^ 2 = 4 * z t := by
      have hm := hp_mul t ht
      rw [qhwzP1_apply, qhwzP2_apply] at hm
      linarith
    have hquad_nonneg :
        0 ≤ ((h t ^ 2 + w t ^ 2) / 2) * Real.cosh Real.pi +
          2 * z t * Real.cosh (q t - Real.pi) :=
      (mul_nonneg (sq_nonneg (w t)) (Real.cosh_pos _).le).trans
        (qhwz_cosh_quad_ge (hq_2pi t ht) hzt_rel)
    have hfac1 : 0 ≤ 2 * (b - 2) * z t * Real.sinh (Real.pi - q t) := by
      have h2bz : 0 ≤ 2 * (b - 2) * z t := by linarith
      exact mul_nonneg h2bz hsh_pos.le
    exact mul_nonneg hfac1 hquad_nonneg
  intro t ht
  have hge : h 0 * w 0 ≤ h t * w t := hmono ⟨le_rfl, hT⟩ ht ht.1
  rwa [hh0, hw0] at hge

/-! ## 3. Finite-Time Two-Peakon Collision across All Parameter Regimes -/

private lemma exists_q_hi_ne_zero {a : ℝ} (ha : a ≠ 0) :
    ∃ q_hi : ℝ,
      initialSeparation a < q_hi ∧
      q_hi ≤ Real.pi ∧
      ∀ r ∈ Set.Icc 0 q_hi, abKernelFactorSmooth a r ≠ 0 := by
  let μ := initialSeparation a
  have hμ_mem := initialSeparation_mem_Ioo a
  have hμ_ne : abKernelFactorSmooth a μ ≠ 0 :=
    abKernelFactorSmooth_ne_zero_of_ne_zero ha μ ⟨hμ_mem.1.le, le_rfl⟩
  have hev :=
    (contDiff_abKernelFactorSmooth a).continuous.continuousAt.eventually_ne hμ_ne
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  let q_hi := min Real.pi (μ + δ / 2)
  refine ⟨q_hi, lt_min hμ_mem.2 (by linarith), min_le_left _ _, fun r hr ↦ ?_⟩
  rcases le_or_gt r μ with hrμ | hrμ
  · exact abKernelFactorSmooth_ne_zero_of_ne_zero ha r ⟨hr.1, hrμ⟩
  · refine hδ (y := r) ?_
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith [hr.2, min_le_right Real.pi (μ + δ / 2)]⟩

private lemma abKernelFactorSmooth_pos_on_Icc_of_pos {a q_hi : ℝ} (ha : 0 < a)
    (hL : ∀ r ∈ Set.Icc 0 q_hi, abKernelFactorSmooth a r ≠ 0) :
    ∀ r ∈ Set.Icc 0 q_hi, 0 < abKernelFactorSmooth a r := by
  have h0 : 0 < abKernelFactorSmooth a 0 := by
    have hsp : 0 < Real.sinh Real.pi ^ 2 :=
      sq_pos_of_pos (Real.sinh_pos_iff.mpr Real.pi_pos)
    have heq : abKernelFactorSmooth a 0 = 2 * a * Real.sinh Real.pi ^ 2 := by
      rw [abKernelFactorSmooth_def, zero_sub, Real.sinh_neg, neg_sq]; ring
    rw [heq]; positivity
  intro r hr
  by_contra hle
  have hlt : abKernelFactorSmooth a r < 0 := lt_of_le_of_ne (not_lt.mp hle) (hL r hr)
  have hcont : ContinuousOn (abKernelFactorSmooth a) (Set.Icc 0 r) :=
    (contDiff_abKernelFactorSmooth a).continuous.continuousOn
  obtain ⟨s, hs, hzs⟩ := intermediate_value_Icc' hr.1 hcont ⟨hlt.le, h0.le⟩
  exact hL s ⟨hs.1, hs.2.trans hr.2⟩ hzs

private lemma abKernelFactorSmooth_neg_on_Icc_of_neg {a q_hi : ℝ} (ha : a < 0)
    (hL : ∀ r ∈ Set.Icc 0 q_hi, abKernelFactorSmooth a r ≠ 0) :
    ∀ r ∈ Set.Icc 0 q_hi, abKernelFactorSmooth a r < 0 := by
  have h0 : abKernelFactorSmooth a 0 < 0 := by
    have hsp : 0 < Real.sinh Real.pi ^ 2 :=
      sq_pos_of_pos (Real.sinh_pos_iff.mpr Real.pi_pos)
    have heq : abKernelFactorSmooth a 0 = 2 * a * Real.sinh Real.pi ^ 2 := by
      rw [abKernelFactorSmooth_def, zero_sub, Real.sinh_neg, neg_sq]; ring
    rw [heq]; nlinarith
  intro r hr
  by_contra hge
  have hgt : 0 < abKernelFactorSmooth a r :=
    lt_of_le_of_ne (not_lt.mp hge) (hL r hr).symm
  have hcont : ContinuousOn (abKernelFactorSmooth a) (Set.Icc 0 r) :=
    (contDiff_abKernelFactorSmooth a).continuous.continuousOn
  obtain ⟨s, hs, hzs⟩ := intermediate_value_Icc hr.1 hcont ⟨h0.le, hgt.le⟩
  exact hL s ⟨hs.1, hs.2.trans hr.2⟩ hzs

private def collisionFromInitialData (a b q₁₀ p₁₀ p₂₀ ε : ℝ) : Prop :=
  let q₂₀ := q₁₀ + initialSeparation a
  ∃ (T_c q_star p₁_star p₂_star : ℝ) (q₁ q₂ p₁ p₂ : ℝ → ℝ),
    0 < T_c ∧ T_c ≤ (q₂₀ - q₁₀) / ε ∧
    q₁ 0 = q₁₀ ∧ q₂ 0 = q₂₀ ∧ p₁ 0 = p₁₀ ∧ p₂ 0 = p₂₀ ∧
    IsTwoPeakonODESol a b (Set.Ico 0 T_c) q₁ q₂ p₁ p₂ ∧
    (∀ t ∈ Set.Ico 0 T_c,
      q₂ t - q₁ t ∈ Set.Ioo 0 Real.pi ∧ p₁ t ≠ 0 ∧ p₂ t ≠ 0 ∧
      (0 < p₁₀ → 0 < p₁ t) ∧ (0 < p₂₀ → 0 < p₂ t) ∧
      twoPeakonQ2RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t) -
        twoPeakonQ1RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t) ≤ -ε) ∧
    Tendsto q₁ (𝓝[<] T_c) (𝓝 q_star) ∧
    Tendsto q₂ (𝓝[<] T_c) (𝓝 q_star) ∧
    Tendsto p₁ (𝓝[<] T_c) (𝓝 p₁_star) ∧
    Tendsto p₂ (𝓝[<] T_c) (𝓝 p₂_star)

private lemma build_twoPeakon_collision_from_rate {a b q₁₀ p₁₀ p₂₀ q_hi ε : ℝ}
    (ha : a ≠ 0) (hp₁₀ : p₁₀ ≠ 0) (hp₂₀ : p₂₀ ≠ 0) (hε : 0 < ε)
    (hhi : initialSeparation a < q_hi) (hq_hi_pi : q_hi ≤ Real.pi)
    (hL_qhi : ∀ r ∈ Set.Icc 0 q_hi, abKernelFactorSmooth a r ≠ 0)
    (hrate : ∀ (T : ℝ) (q h w z : ℝ → ℝ),
      IsQHWZSol a b (initialSeparation a) (p₂₀ - p₁₀) (p₁₀ + p₂₀) (p₁₀ * p₂₀) T q h w z →
      (∀ t ∈ Set.Ico 0 T, q t ∈ Set.Ioo 0 q_hi) →
      ∀ t ∈ Set.Ico 0 T,
        q t ∈ Set.Ioc 0 (initialSeparation a) ∧
          h t * w t * abKernelFactor a (q t) ≤ -ε) :
    collisionFromInitialData a b q₁₀ p₁₀ p₂₀ ε := by
  dsimp only [collisionFromInitialData]
  let μ := initialSeparation a
  let q₂₀ := q₁₀ + μ
  let h₀ := p₂₀ - p₁₀
  let w₀ := p₁₀ + p₂₀
  let z₀ := p₁₀ * p₂₀
  have hμ_mem := initialSeparation_mem_Ioo a
  have hμ_sub : q₂₀ - q₁₀ = μ := by dsimp [q₂₀]; ring
  have hq_hi2 : q_hi ≤ 2 * Real.pi := by linarith [hq_hi_pi, Real.pi_pos]
  rcases exists_global_or_q_exit_isQHWZSol a b h₀ w₀ z₀ hμ_mem.1 hhi hq_hi2 hL_qhi with
    ⟨q, h, w, z, hglob, hq_glob, _⟩ |
    ⟨T_c, hTc_pos, q, h, w, z, hsol, hq_slab, _, hexit_slab⟩
  · exfalso
    let T_big : ℝ := μ / ε + 1
    have hT_big : 0 < T_big := add_pos (div_pos hμ_mem.1 hε) one_pos
    have hsol_big := hglob T_big hT_big
    have hq_big : ∀ t ∈ Set.Ico 0 T_big, q t ∈ Set.Ioo 0 q_hi :=
      fun t ht ↦ hq_glob t ht.1
    have hr_big := hrate T_big q h w z hsol_big hq_big
    obtain ⟨_, hq0_big, _, _, _, hd_big⟩ := isQHWZSol_iff.mp hsol_big
    have hle_div := (qhwz_time_le_div_of_deriv_le_neg hT_big hq0_big hε
      (fun t ht ↦ (hr_big t ht).1.1)
      (fun t ht ↦ (hd_big t ht).1)
      (fun t ht ↦ (hr_big t ht).2)).2
    dsimp [T_big] at hle_div
    linarith
  · have hr_Tc := hrate T_c q h w z hsol hq_slab
    have hq_pi : ∀ t ∈ Set.Ico 0 T_c, q t ∈ Set.Ioo 0 Real.pi :=
      fun t ht ↦ ⟨(hq_slab t ht).1, (hq_slab t ht).2.trans_le hq_hi_pi⟩
    have hq_2pi : ∀ t ∈ Set.Ico 0 T_c, q t ∈ Set.Ioo 0 (2 * Real.pi) :=
      fun t ht ↦ ⟨(hq_pi t ht).1, by linarith [(hq_pi t ht).2, Real.pi_pos]⟩
    have hq_ico : ∀ t ∈ Set.Ico 0 T_c, q t ∈ Set.Ico 0 (2 * Real.pi) :=
      fun t ht ↦ ⟨(hq_2pi t ht).1.le, (hq_2pi t ht).2⟩
    have hL_traj : ∀ t ∈ Set.Ico 0 T_c, abKernelFactorSmooth a (q t) ≠ 0 :=
      fun t ht ↦ abKernelFactorSmooth_ne_zero_of_ne_zero ha (q t)
        ⟨(hr_Tc t ht).1.1.le, (hr_Tc t ht).1.2⟩
    obtain ⟨_, _, hzne_mom⟩ :=
      qhwz_z_sign_and_momenta_ne_zero hsol rfl rfl rfl hq_ico hL_traj
    have hmom_ne := hzne_mom (mul_ne_zero hp₁₀ hp₂₀)
    obtain ⟨q₁, q₂, p₁, p₂, hode, hq₁0, hq₂0, hp₁0, hp₂0, hrec⟩ :=
      exists_isTwoPeakonODESol_of_isQHWZSol hsol hμ_sub rfl rfl rfl hq_2pi
    have hp₁_eq : Set.EqOn p₁ (qhwzP1 h w) (Set.Ico 0 T_c) := fun t ht ↦ by
      rw [qhwzP1_apply]; exact (hrec t ht).1
    have hp₂_eq : Set.EqOn p₂ (qhwzP2 h w) (Set.Ico 0 T_c) := fun t ht ↦ by
      rw [qhwzP2_apply]; exact (hrec t ht).2.1
    have hq₁_eq : Set.EqOn q₁ (qhwzQ1 a q₁₀ q h w) (Set.Ico 0 T_c) := fun t ht ↦ by
      rw [(hrec t ht).2.2.1, qhwzQ1_def]
      refine congrArg (q₁₀ + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
      rw [Set.uIcc_of_le ht.1] at hs
      have hs' : s ∈ Set.Ico 0 T_c := ⟨hs.1, hs.2.trans_lt ht.2⟩
      have hsub_s : q₁ s - q₂ s = 0 - q s := by linarith [(hrec s hs').2.2.2.2.1]
      rw [twoPeakonQ1RHS_def, twoPeakonQ1RHS_def, hp₁_eq hs', hp₂_eq hs', hsub_s]
    have hq₂_eq : Set.EqOn q₂ (qhwzQ2 a q₂₀ q h w) (Set.Ico 0 T_c) := fun t ht ↦ by
      rw [(hrec t ht).2.2.2.1, qhwzQ2_def]
      refine congrArg (q₂₀ + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
      rw [Set.uIcc_of_le ht.1] at hs
      have hs' : s ∈ Set.Ico 0 T_c := ⟨hs.1, hs.2.trans_lt ht.2⟩
      have hsub_s : q₂ s - q₁ s = q s - 0 := by linarith [(hrec s hs').2.2.2.2.1]
      rw [twoPeakonQ2RHS_def, twoPeakonQ2RHS_def, hp₁_eq hs', hp₂_eq hs', hsub_s]
    have hexit_zero : ∀ δ > 0, ∃ t ∈ Set.Ico 0 T_c, q t < δ := fun δ hδ ↦ by
      let q_min := min δ (μ / 2)
      have hq_min_pos : 0 < q_min := lt_min hδ (by linarith [hμ_mem.1])
      have hsub : Set.Icc q_min μ ⊆ Set.Ioo 0 q_hi :=
        fun r hr ↦ ⟨hq_min_pos.trans_le hr.1, hr.2.trans_lt hhi⟩
      obtain ⟨t₀, ht₀, hout⟩ := hexit_slab q_min μ hsub
      refine ⟨t₀, ht₀, ?_⟩
      have hnot := hout t₀ ⟨le_rfl, ht₀.2⟩
      have hle_μ : q t₀ ≤ μ := (hr_Tc t₀ ht₀).1.2
      have hlt_min : q t₀ < q_min := lt_of_not_ge fun hge ↦ hnot ⟨hge, hle_μ⟩
      exact hlt_min.trans_le (min_le_left _ _)
    obtain ⟨_, _, _, _, _, hd_Tc⟩ := isQHWZSol_iff.mp hsol
    obtain ⟨hTc_le, _, q_star, p₁_star, p₂_star, hq₁_lim, hq₂_lim, hp₁_lim, hp₂_lim⟩ :=
      qhwz_collision_limits hsol hμ_sub rfl rfl rfl
        (by linarith [hμ_mem.2, Real.pi_pos]) hε
        (fun t ht ↦ (hr_Tc t ht).1)
        (abKernelFactorSmooth_ne_zero_of_ne_zero ha)
        (fun t ht ↦ (hd_Tc t ht).1)
        (fun t ht ↦ (hr_Tc t ht).2)
        hexit_zero hq₁_eq hq₂_eq hp₁_eq hp₂_eq
    have hp₁_cont : ContinuousOn p₁ (Set.Ico 0 T_c) :=
      fun t ht ↦ ((isTwoPeakonODESol_iff.mp hode t ht).2.2.1).continuousAt.continuousWithinAt
    have hp₂_cont : ContinuousOn p₂ (Set.Ico 0 T_c) :=
      fun t ht ↦ ((isTwoPeakonODESol_iff.mp hode t ht).2.2.2).continuousAt.continuousWithinAt
    have hp₁_ne_all : ∀ t ∈ Set.Ico 0 T_c, p₁ t ≠ 0 :=
      fun t ht ↦ (hp₁_eq ht).symm ▸ (hmom_ne t ht).2.1
    have hp₂_ne_all : ∀ t ∈ Set.Ico 0 T_c, p₂ t ≠ 0 :=
      fun t ht ↦ (hp₂_eq ht).symm ▸ (hmom_ne t ht).2.2
    refine ⟨T_c, q_star, p₁_star, p₂_star, q₁, q₂, p₁, p₂,
      hTc_pos, hμ_sub.symm ▸ hTc_le, hq₁0, hq₂0, hp₁0, hp₂0, hode, fun t ht ↦ ?_,
      hq₁_lim, hq₂_lim, hp₁_lim, hp₂_lim⟩
    have hdiff_t : q₂ t - q₁ t = q t := (hrec t ht).2.2.2.2.1
    have hp_diff_t : p₂ t - p₁ t = h t := by rw [hp₁_eq ht, hp₂_eq ht]; simp; ring
    have hp_sum_t : p₁ t + p₂ t = w t := by rw [hp₁_eq ht, hp₂_eq ht]; simp; ring
    refine ⟨hdiff_t ▸ hq_pi t ht, hp₁_ne_all t ht, hp₂_ne_all t ht,
      fun hp₁_pos ↦ pos_of_continuousOn_Ico_ne_zero hp₁_cont (hp₁0 ▸ hp₁_pos) hp₁_ne_all ht,
      fun hp₂_pos ↦ pos_of_continuousOn_Ico_ne_zero hp₂_cont (hp₂0 ▸ hp₂_pos) hp₂_ne_all ht, ?_⟩
    rw [twoPeakon_q_deriv, hp_diff_t, hp_sum_t, hdiff_t]
    exact (hr_Tc t ht).2

private lemma twoPeakon_collision_of_pos_a {a b q₁₀ p₁₀ p₂₀ : ℝ} (ha : 0 < a)
    (hp₁₀ : p₁₀ ≠ 0) (hp₂₀ : p₂₀ ≠ 0) (hdiff_neg : p₂₀ ^ 2 - p₁₀ ^ 2 < 0)
    (hbz : (b - 2) * (p₁₀ * p₂₀) ≤ 0) :
    ∃ ε > 0, collisionFromInitialData a b q₁₀ p₁₀ p₂₀ ε := by
  obtain ⟨c_lo, hc_lo_pos, hc_lo⟩ := abKernelFactor_pos_bounds_of_pos ha
  obtain ⟨q_hi, hhi, hq_hi_pi, hL_qhi⟩ := exists_q_hi_ne_zero ha.ne'
  have hL_pos_qhi := abKernelFactorSmooth_pos_on_Icc_of_pos ha hL_qhi
  let h₀ := p₂₀ - p₁₀
  let w₀ := p₁₀ + p₂₀
  have hhw₀_neg : h₀ * w₀ < 0 := by dsimp [h₀, w₀]; linarith
  let ε := -(h₀ * w₀) * c_lo
  have hε_pos : 0 < ε := mul_pos (neg_pos.mpr hhw₀_neg) hc_lo_pos
  refine ⟨ε, hε_pos, build_twoPeakon_collision_from_rate ha.ne' hp₁₀ hp₂₀ hε_pos hhi hq_hi_pi
    hL_qhi fun T q h w z hsol hq_qhi ↦ ?_⟩
  have hq_pi : ∀ s ∈ Set.Ico 0 T, q s ∈ Set.Ioo 0 Real.pi :=
    fun s hs ↦ ⟨(hq_qhi s hs).1, (hq_qhi s hs).2.trans_le hq_hi_pi⟩
  have hL_s : ∀ s ∈ Set.Ico 0 T, abKernelFactorSmooth a (q s) ≠ 0 :=
    fun s hs ↦ hL_qhi (q s) ⟨(hq_qhi s hs).1.le, (hq_qhi s hs).2.le⟩
  have hhw_le := qhwz_hw_le_initial hsol rfl rfl rfl hq_pi hL_s hbz
  obtain ⟨hT, hq0, _, _, _, hd⟩ := isQHWZSol_iff.mp hsol
  have hq_anti := antitoneOn_Ico_of_hasDerivWithinAt_nonpos
    (fun s hs ↦ (hd s hs).1) fun s hs ↦ by
      have hq2 : q s < 2 * Real.pi := by linarith [(hq_pi s hs).2, Real.pi_pos]
      have hLs_pos : 0 < abKernelFactor a (q s) := by
        rw [abKernelFactor_eq_smooth (hq_pi s hs).1.le hq2]
        exact hL_pos_qhi (q s) ⟨(hq_qhi s hs).1.le, (hq_qhi s hs).2.le⟩
      have hhws_neg : h s * w s < 0 := (hhw_le s hs).trans_lt hhw₀_neg
      exact mul_nonpos_of_nonpos_of_nonneg hhws_neg.le hLs_pos.le
  intro t ht
  have hqt_le_μ : q t ≤ initialSeparation a := hq0 ▸ hq_anti ⟨le_rfl, hT⟩ ht ht.1
  have hqt_pos : 0 < q t := (hq_qhi t ht).1
  have hqt2 : q t < 2 * Real.pi := by linarith [(hq_pi t ht).2, Real.pi_pos]
  have hLt_ge : c_lo ≤ abKernelFactor a (q t) := by
    rw [abKernelFactor_eq_smooth hqt_pos.le hqt2]
    exact hc_lo (q t) ⟨hqt_pos.le, hqt_le_μ⟩
  have hLt_nonneg : 0 ≤ abKernelFactor a (q t) := hc_lo_pos.le.trans hLt_ge
  have h1 : h t * w t * abKernelFactor a (q t) ≤
      (h₀ * w₀) * abKernelFactor a (q t) :=
    mul_le_mul_of_nonneg_right (hhw_le t ht) hLt_nonneg
  have h2 : (h₀ * w₀) * abKernelFactor a (q t) ≤ (h₀ * w₀) * c_lo :=
    mul_le_mul_of_nonpos_left hLt_ge hhw₀_neg.le
  exact ⟨⟨hqt_pos, hqt_le_μ⟩, by dsimp [ε]; linarith⟩

private lemma twoPeakon_collision_of_neg_a {a b q₁₀ p₁₀ p₂₀ : ℝ} (ha : a < 0)
    (hp₁₀ : p₁₀ ≠ 0) (hp₂₀ : p₂₀ ≠ 0) (hdiff_pos : 0 < p₂₀ ^ 2 - p₁₀ ^ 2)
    (hbz : 0 ≤ (b - 2) * (p₁₀ * p₂₀)) :
    ∃ ε > 0, collisionFromInitialData a b q₁₀ p₁₀ p₂₀ ε := by
  obtain ⟨q_hi, hhi, hq_hi_pi, hL_qhi⟩ := exists_q_hi_ne_zero ha.ne
  have hL_neg_qhi := abKernelFactorSmooth_neg_on_Icc_of_neg ha hL_qhi
  have hsp : 0 < Real.sinh Real.pi ^ 2 :=
    sq_pos_of_pos (Real.sinh_pos_iff.mpr Real.pi_pos)
  let h₀ := p₂₀ - p₁₀
  let w₀ := p₁₀ + p₂₀
  have hhw₀_pos : 0 < h₀ * w₀ := by dsimp [h₀, w₀]; linarith
  let ε := (h₀ * w₀) * (-a * Real.sinh Real.pi ^ 2)
  have hε_pos : 0 < ε := mul_pos hhw₀_pos (mul_pos (neg_pos.mpr ha) hsp)
  refine ⟨ε, hε_pos, build_twoPeakon_collision_from_rate ha.ne hp₁₀ hp₂₀ hε_pos hhi hq_hi_pi
    hL_qhi fun T q h w z hsol hq_qhi ↦ ?_⟩
  have hq_pi : ∀ s ∈ Set.Ico 0 T, q s ∈ Set.Ioo 0 Real.pi :=
    fun s hs ↦ ⟨(hq_qhi s hs).1, (hq_qhi s hs).2.trans_le hq_hi_pi⟩
  have hL_s : ∀ s ∈ Set.Ico 0 T, abKernelFactorSmooth a (q s) ≠ 0 :=
    fun s hs ↦ hL_qhi (q s) ⟨(hq_qhi s hs).1.le, (hq_qhi s hs).2.le⟩
  have hhw_ge := qhwz_hw_ge_initial hsol rfl rfl rfl hq_pi hL_s hbz
  obtain ⟨hT, hq0, _, _, _, hd⟩ := isQHWZSol_iff.mp hsol
  have hq_anti := antitoneOn_Ico_of_hasDerivWithinAt_nonpos
    (fun s hs ↦ (hd s hs).1) fun s hs ↦ by
      have hq2 : q s < 2 * Real.pi := by linarith [(hq_pi s hs).2, Real.pi_pos]
      have hLs_neg : abKernelFactor a (q s) < 0 := by
        rw [abKernelFactor_eq_smooth (hq_pi s hs).1.le hq2]
        exact hL_neg_qhi (q s) ⟨(hq_qhi s hs).1.le, (hq_qhi s hs).2.le⟩
      have hhws_pos : 0 < h s * w s := hhw₀_pos.trans_le (hhw_ge s hs)
      exact mul_nonpos_of_nonneg_of_nonpos hhws_pos.le hLs_neg.le
  intro t ht
  have hqt_le_μ : q t ≤ initialSeparation a := hq0 ▸ hq_anti ⟨le_rfl, hT⟩ ht ht.1
  have hqt_pos : 0 < q t := (hq_qhi t ht).1
  have hqt2 : q t < 2 * Real.pi := by linarith [(hq_pi t ht).2, Real.pi_pos]
  have hLt_le : abKernelFactor a (q t) ≤ a * Real.sinh Real.pi ^ 2 := by
    rw [abKernelFactor_eq_smooth hqt_pos.le hqt2]
    exact (abKernelFactor_neg_bounds_of_neg ha (q t) ⟨hqt_pos.le, hqt_le_μ⟩).2
  have ha_sinh_neg : a * Real.sinh Real.pi ^ 2 < 0 := mul_neg_of_neg_of_pos ha hsp
  have hLt_nonpos : abKernelFactor a (q t) ≤ 0 := hLt_le.trans ha_sinh_neg.le
  have h1 : h t * w t * abKernelFactor a (q t) ≤
      (h₀ * w₀) * abKernelFactor a (q t) :=
    mul_le_mul_of_nonpos_right (hhw_ge t ht) hLt_nonpos
  have h2 : (h₀ * w₀) * abKernelFactor a (q t) ≤
      (h₀ * w₀) * (a * Real.sinh Real.pi ^ 2) :=
    mul_le_mul_of_nonneg_left hLt_le hhw₀_pos.le
  exact ⟨⟨hqt_pos, hqt_le_μ⟩, by dsimp [ε]; linarith⟩

/-- Peakon-antipeakon finite-time collision for `0 < a` and `2 ≤ b` with general parameters
`α > 0`, `δ > 0`, and initial data `q₁(0) = 0`, `q₂(0) = initialSeparation a`,
`p₁(0) = α + δ`, `p₂(0) = -α`. -/
theorem exists_twoPeakon_collision_case1 {a b α δ : ℝ} (ha : 0 < a) (hb : 2 ≤ b)
    (hα : 0 < α) (hδ : 0 < δ) :
    ∃ (T_c ε q_star p₁_star p₂_star : ℝ) (q₁ q₂ p₁ p₂ : ℝ → ℝ),
      0 < T_c ∧ 0 < ε ∧ T_c ≤ initialSeparation a / ε ∧
      q₁ 0 = 0 ∧ q₂ 0 = initialSeparation a ∧ p₁ 0 = α + δ ∧ p₂ 0 = -α ∧
      IsTwoPeakonODESol a b (Set.Ico 0 T_c) q₁ q₂ p₁ p₂ ∧
      (∀ t ∈ Set.Ico 0 T_c,
        q₂ t - q₁ t ∈ Set.Ioo 0 Real.pi ∧ p₁ t ≠ 0 ∧ p₂ t ≠ 0 ∧
        twoPeakonQ2RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t) -
          twoPeakonQ1RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t) ≤ -ε) ∧
      Tendsto q₁ (𝓝[<] T_c) (𝓝 q_star) ∧
      Tendsto q₂ (𝓝[<] T_c) (𝓝 q_star) ∧
      Tendsto p₁ (𝓝[<] T_c) (𝓝 p₁_star) ∧
      Tendsto p₂ (𝓝[<] T_c) (𝓝 p₂_star) := by
  have hp₁₀ : α + δ ≠ 0 := by linarith
  have hp₂₀ : -α ≠ 0 := by linarith
  have hdiff : (-α) ^ 2 - (α + δ) ^ 2 < 0 := by nlinarith
  have hbz : (b - 2) * ((α + δ) * (-α)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by nlinarith)
  obtain ⟨ε, hε_pos, T_c, q_star, p₁_star, p₂_star, q₁, q₂, p₁, p₂,
    hTc_pos, hTc_le, hq₁0, hq₂0, hp₁0, hp₂0, hode, htraj,
    hq₁_lim, hq₂_lim, hp₁_lim, hp₂_lim⟩ :=
    twoPeakon_collision_of_pos_a (q₁₀ := 0) ha hp₁₀ hp₂₀ hdiff hbz
  rw [zero_add] at hq₂0 hTc_le
  rw [sub_zero] at hTc_le
  exact ⟨T_c, ε, q_star, p₁_star, p₂_star, q₁, q₂, p₁, p₂,
    hTc_pos, hε_pos, hTc_le, hq₁0, hq₂0, hp₁0, hp₂0, hode,
    fun t ht ↦ ⟨(htraj t ht).1, (htraj t ht).2.1, (htraj t ht).2.2.1,
      (htraj t ht).2.2.2.2.2⟩,
    hq₁_lim, hq₂_lim, hp₁_lim, hp₂_lim⟩

/-- Two-peakon finite-time collision for `0 < a` and `b ≤ 2` with general parameters `α > 0`,
`δ > 0`, and positive initial amplitudes `p₁(0) = α + δ > α = p₂(0) > 0` at `q₁(0) = 0`,
`q₂(0) = initialSeparation a`. -/
theorem exists_twoPeakon_collision_case2 {a b α δ : ℝ} (ha : 0 < a) (hb : b ≤ 2)
    (hα : 0 < α) (hδ : 0 < δ) :
    ∃ (T_c ε q_star p₁_star p₂_star : ℝ) (q₁ q₂ p₁ p₂ : ℝ → ℝ),
      0 < T_c ∧ 0 < ε ∧ T_c ≤ initialSeparation a / ε ∧
      q₁ 0 = 0 ∧ q₂ 0 = initialSeparation a ∧ p₁ 0 = α + δ ∧ p₂ 0 = α ∧
      IsTwoPeakonODESol a b (Set.Ico 0 T_c) q₁ q₂ p₁ p₂ ∧
      (∀ t ∈ Set.Ico 0 T_c,
        q₂ t - q₁ t ∈ Set.Ioo 0 Real.pi ∧ 0 < p₁ t ∧ 0 < p₂ t ∧
        twoPeakonQ2RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t) -
          twoPeakonQ1RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t) ≤ -ε) ∧
      Tendsto q₁ (𝓝[<] T_c) (𝓝 q_star) ∧
      Tendsto q₂ (𝓝[<] T_c) (𝓝 q_star) ∧
      Tendsto p₁ (𝓝[<] T_c) (𝓝 p₁_star) ∧
      Tendsto p₂ (𝓝[<] T_c) (𝓝 p₂_star) := by
  have hp₁₀_pos : 0 < α + δ := by linarith
  have hdiff : α ^ 2 - (α + δ) ^ 2 < 0 := by nlinarith
  have hbz : (b - 2) * ((α + δ) * α) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  obtain ⟨ε, hε_pos, T_c, q_star, p₁_star, p₂_star, q₁, q₂, p₁, p₂,
    hTc_pos, hTc_le, hq₁0, hq₂0, hp₁0, hp₂0, hode, htraj,
    hq₁_lim, hq₂_lim, hp₁_lim, hp₂_lim⟩ :=
    twoPeakon_collision_of_pos_a (q₁₀ := 0) ha hp₁₀_pos.ne' hα.ne' hdiff hbz
  rw [zero_add] at hq₂0 hTc_le
  rw [sub_zero] at hTc_le
  exact ⟨T_c, ε, q_star, p₁_star, p₂_star, q₁, q₂, p₁, p₂,
    hTc_pos, hε_pos, hTc_le, hq₁0, hq₂0, hp₁0, hp₂0, hode,
    fun t ht ↦ ⟨(htraj t ht).1, (htraj t ht).2.2.2.1 hp₁₀_pos,
      (htraj t ht).2.2.2.2.1 hα, (htraj t ht).2.2.2.2.2⟩,
    hq₁_lim, hq₂_lim, hp₁_lim, hp₂_lim⟩

/-- Two-peakon finite-time collision for `a < 0` and `2 ≤ b` with general parameters `α > 0`,
`δ > 0`, and positive initial amplitudes `0 < p₁(0) = α < α + δ = p₂(0)` at `q₁(0) = 0`,
`q₂(0) = initialSeparation a`. -/
theorem exists_twoPeakon_collision_case3 {a b α δ : ℝ} (ha : a < 0) (hb : 2 ≤ b)
    (hα : 0 < α) (hδ : 0 < δ) :
    ∃ (T_c ε q_star p₁_star p₂_star : ℝ) (q₁ q₂ p₁ p₂ : ℝ → ℝ),
      0 < T_c ∧ 0 < ε ∧ T_c ≤ initialSeparation a / ε ∧
      q₁ 0 = 0 ∧ q₂ 0 = initialSeparation a ∧ p₁ 0 = α ∧ p₂ 0 = α + δ ∧
      IsTwoPeakonODESol a b (Set.Ico 0 T_c) q₁ q₂ p₁ p₂ ∧
      (∀ t ∈ Set.Ico 0 T_c,
        q₂ t - q₁ t ∈ Set.Ioo 0 Real.pi ∧ 0 < p₁ t ∧ 0 < p₂ t ∧
        twoPeakonQ2RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t) -
          twoPeakonQ1RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t) ≤ -ε) ∧
      Tendsto q₁ (𝓝[<] T_c) (𝓝 q_star) ∧
      Tendsto q₂ (𝓝[<] T_c) (𝓝 q_star) ∧
      Tendsto p₁ (𝓝[<] T_c) (𝓝 p₁_star) ∧
      Tendsto p₂ (𝓝[<] T_c) (𝓝 p₂_star) := by
  have hp₂₀_pos : 0 < α + δ := by linarith
  have hdiff : 0 < (α + δ) ^ 2 - α ^ 2 := by nlinarith
  have hbz : 0 ≤ (b - 2) * (α * (α + δ)) :=
    mul_nonneg (by linarith) (by positivity)
  obtain ⟨ε, hε_pos, T_c, q_star, p₁_star, p₂_star, q₁, q₂, p₁, p₂,
    hTc_pos, hTc_le, hq₁0, hq₂0, hp₁0, hp₂0, hode, htraj,
    hq₁_lim, hq₂_lim, hp₁_lim, hp₂_lim⟩ :=
    twoPeakon_collision_of_neg_a (q₁₀ := 0) ha hα.ne' hp₂₀_pos.ne' hdiff hbz
  rw [zero_add] at hq₂0 hTc_le
  rw [sub_zero] at hTc_le
  exact ⟨T_c, ε, q_star, p₁_star, p₂_star, q₁, q₂, p₁, p₂,
    hTc_pos, hε_pos, hTc_le, hq₁0, hq₂0, hp₁0, hp₂0, hode,
    fun t ht ↦ ⟨(htraj t ht).1, (htraj t ht).2.2.2.1 hα,
      (htraj t ht).2.2.2.2.1 hp₂₀_pos, (htraj t ht).2.2.2.2.2⟩,
    hq₁_lim, hq₂_lim, hp₁_lim, hp₂_lim⟩

/-- Antipeakon-peakon finite-time collision for `a < 0` and `b ≤ 2` with general parameters
`α > 0`, `δ > 0`, and initial data `q₁(0) = 0`, `q₂(0) = initialSeparation a`, `p₁(0) = -α`,
`p₂(0) = α + δ`. -/
theorem exists_twoPeakon_collision_case4 {a b α δ : ℝ} (ha : a < 0) (hb : b ≤ 2)
    (hα : 0 < α) (hδ : 0 < δ) :
    ∃ (T_c ε q_star p₁_star p₂_star : ℝ) (q₁ q₂ p₁ p₂ : ℝ → ℝ),
      0 < T_c ∧ 0 < ε ∧ T_c ≤ initialSeparation a / ε ∧
      q₁ 0 = 0 ∧ q₂ 0 = initialSeparation a ∧ p₁ 0 = -α ∧ p₂ 0 = α + δ ∧
      IsTwoPeakonODESol a b (Set.Ico 0 T_c) q₁ q₂ p₁ p₂ ∧
      (∀ t ∈ Set.Ico 0 T_c,
        q₂ t - q₁ t ∈ Set.Ioo 0 Real.pi ∧ p₁ t ≠ 0 ∧ p₂ t ≠ 0 ∧
        twoPeakonQ2RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t) -
          twoPeakonQ1RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t) ≤ -ε) ∧
      Tendsto q₁ (𝓝[<] T_c) (𝓝 q_star) ∧
      Tendsto q₂ (𝓝[<] T_c) (𝓝 q_star) ∧
      Tendsto p₁ (𝓝[<] T_c) (𝓝 p₁_star) ∧
      Tendsto p₂ (𝓝[<] T_c) (𝓝 p₂_star) := by
  have hp₁₀ : -α ≠ 0 := by linarith
  have hp₂₀ : α + δ ≠ 0 := by linarith
  have hdiff : 0 < (α + δ) ^ 2 - (-α) ^ 2 := by nlinarith
  have hbz : 0 ≤ (b - 2) * ((-α) * (α + δ)) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (by nlinarith)
  obtain ⟨ε, hε_pos, T_c, q_star, p₁_star, p₂_star, q₁, q₂, p₁, p₂,
    hTc_pos, hTc_le, hq₁0, hq₂0, hp₁0, hp₂0, hode, htraj,
    hq₁_lim, hq₂_lim, hp₁_lim, hp₂_lim⟩ :=
    twoPeakon_collision_of_neg_a (q₁₀ := 0) ha hp₁₀ hp₂₀ hdiff hbz
  rw [zero_add] at hq₂0 hTc_le
  rw [sub_zero] at hTc_le
  exact ⟨T_c, ε, q_star, p₁_star, p₂_star, q₁, q₂, p₁, p₂,
    hTc_pos, hε_pos, hTc_le, hq₁0, hq₂0, hp₁0, hp₂0, hode,
    fun t ht ↦ ⟨(htraj t ht).1, (htraj t ht).2.1, (htraj t ht).2.2.1,
      (htraj t ht).2.2.2.2.2⟩,
    hq₁_lim, hq₂_lim, hp₁_lim, hp₂_lim⟩

/-- For all `a ≠ 0` and `b ∈ ℝ`, there exist non-degenerate initial periodic two-peakon data
`(q₁₀, q₂₀, p₁₀, p₂₀)` with `q₂₀ - q₁₀ ∈ (0, π)`, `p₁₀ ≠ 0`, `p₂₀ ≠ 0`, a finite collision time
`0 < T_c ≤ (q₂₀ - q₁₀) / ε` (`ε > 0`), and a classical solution `(q₁, q₂, p₁, p₂)` of
`IsTwoPeakonODESol` on `[0, T_c)` maintaining `q₂(t) - q₁(t) ∈ (0, π)`, `p₁(t) ≠ 0`, `p₂(t) ≠ 0`,
and `q₂'(t) - q₁'(t) ≤ -ε`, such that `q₁(t), q₂(t) → q_star` and `p₁(t) → p₁_star`,
`p₂(t) → p₂_star` as `t → T_c⁻`. -/
theorem exists_finite_time_twoPeakon_collision {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ∃ (q₁₀ q₂₀ p₁₀ p₂₀ T_c ε q_star p₁_star p₂_star : ℝ) (q₁ q₂ p₁ p₂ : ℝ → ℝ),
      0 < T_c ∧ 0 < ε ∧ T_c ≤ (q₂₀ - q₁₀) / ε ∧
      q₁ 0 = q₁₀ ∧ q₂ 0 = q₂₀ ∧ p₁ 0 = p₁₀ ∧ p₂ 0 = p₂₀ ∧
      p₁₀ ≠ 0 ∧ p₂₀ ≠ 0 ∧ q₂₀ - q₁₀ ∈ Set.Ioo 0 Real.pi ∧
      IsTwoPeakonODESol a b (Set.Ico 0 T_c) q₁ q₂ p₁ p₂ ∧
      (∀ t ∈ Set.Ico 0 T_c,
        q₂ t - q₁ t ∈ Set.Ioo 0 Real.pi ∧ p₁ t ≠ 0 ∧ p₂ t ≠ 0 ∧
        twoPeakonQ2RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t) -
          twoPeakonQ1RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t) ≤ -ε) ∧
      Tendsto q₁ (𝓝[<] T_c) (𝓝 q_star) ∧
      Tendsto q₂ (𝓝[<] T_c) (𝓝 q_star) ∧
      Tendsto p₁ (𝓝[<] T_c) (𝓝 p₁_star) ∧
      Tendsto p₂ (𝓝[<] T_c) (𝓝 p₂_star) := by
  have hμ_mem := initialSeparation_mem_Ioo a
  rcases lt_trichotomy a 0 with hneg | rfl | hpos
  · rcases le_or_gt 2 b with hb | hb
    · obtain ⟨T_c, ε, q_star, p₁_star, p₂_star, q₁, q₂, p₁, p₂,
        hTc_pos, hε_pos, hTc_le, hq₁0, hq₂0, hp₁0, hp₂0, hode, htraj,
        hq₁_lim, hq₂_lim, hp₁_lim, hp₂_lim⟩ :=
        exists_twoPeakon_collision_case3 hneg hb one_pos one_pos
      refine ⟨0, initialSeparation a, 1, 2, T_c, ε, q_star, p₁_star, p₂_star,
        q₁, q₂, p₁, p₂, hTc_pos, hε_pos, by simpa using hTc_le,
        hq₁0, hq₂0, hp₁0, by norm_num at hp₂0; exact hp₂0,
        one_ne_zero, two_ne_zero, by simpa using hμ_mem, hode, fun t ht ↦ ?_,
        hq₁_lim, hq₂_lim, hp₁_lim, hp₂_lim⟩
      exact ⟨(htraj t ht).1, (htraj t ht).2.1.ne', (htraj t ht).2.2.1.ne',
        (htraj t ht).2.2.2⟩
    · obtain ⟨T_c, ε, q_star, p₁_star, p₂_star, q₁, q₂, p₁, p₂,
        hTc_pos, hε_pos, hTc_le, hq₁0, hq₂0, hp₁0, hp₂0, hode, htraj,
        hq₁_lim, hq₂_lim, hp₁_lim, hp₂_lim⟩ :=
        exists_twoPeakon_collision_case4 hneg hb.le one_pos one_pos
      exact ⟨0, initialSeparation a, -1, 2, T_c, ε, q_star, p₁_star, p₂_star,
        q₁, q₂, p₁, p₂, hTc_pos, hε_pos, by simpa using hTc_le,
        hq₁0, hq₂0, hp₁0, by norm_num at hp₂0; exact hp₂0,
        by norm_num, two_ne_zero, by simpa using hμ_mem, hode, htraj,
        hq₁_lim, hq₂_lim, hp₁_lim, hp₂_lim⟩
  · exact (ha rfl).elim
  · rcases le_or_gt 2 b with hb | hb
    · obtain ⟨T_c, ε, q_star, p₁_star, p₂_star, q₁, q₂, p₁, p₂,
        hTc_pos, hε_pos, hTc_le, hq₁0, hq₂0, hp₁0, hp₂0, hode, htraj,
        hq₁_lim, hq₂_lim, hp₁_lim, hp₂_lim⟩ :=
        exists_twoPeakon_collision_case1 hpos hb one_pos one_pos
      exact ⟨0, initialSeparation a, 2, -1, T_c, ε, q_star, p₁_star, p₂_star,
        q₁, q₂, p₁, p₂, hTc_pos, hε_pos, by simpa using hTc_le,
        hq₁0, hq₂0, by norm_num at hp₁0; exact hp₁0, hp₂0,
        two_ne_zero, by norm_num, by simpa using hμ_mem, hode, htraj,
        hq₁_lim, hq₂_lim, hp₁_lim, hp₂_lim⟩
    · obtain ⟨T_c, ε, q_star, p₁_star, p₂_star, q₁, q₂, p₁, p₂,
        hTc_pos, hε_pos, hTc_le, hq₁0, hq₂0, hp₁0, hp₂0, hode, htraj,
        hq₁_lim, hq₂_lim, hp₁_lim, hp₂_lim⟩ :=
        exists_twoPeakon_collision_case2 hpos hb.le one_pos one_pos
      refine ⟨0, initialSeparation a, 2, 1, T_c, ε, q_star, p₁_star, p₂_star,
        q₁, q₂, p₁, p₂, hTc_pos, hε_pos, by simpa using hTc_le,
        hq₁0, hq₂0, by norm_num at hp₁0; exact hp₁0, hp₂0,
        two_ne_zero, one_ne_zero, by simpa using hμ_mem, hode, fun t ht ↦ ?_,
        hq₁_lim, hq₂_lim, hp₁_lim, hp₂_lim⟩
      exact ⟨(htraj t ht).1, (htraj t ht).2.1.ne', (htraj t ht).2.2.1.ne',
        (htraj t ht).2.2.2⟩

/-- Overtaking-soliton collision for `0 < a` and `b < 2`: there exist initial periodic two-peakon
data with a taller peakon behind a shorter positive peakon (`0 < p₂₀ < p₁₀` and `q₁₀ < q₂₀`,
`q₂₀ - q₁₀ ∈ (0, π)`) that collide in finite time `0 < T_c ≤ (q₂₀ - q₁₀) / ε` while keeping
`0 < p₁(t)` and `0 < p₂(t)` throughout `[0, T_c)`. -/
theorem exists_overtaking_twoPeakon_collision {a b : ℝ} (ha : 0 < a) (hb : b < 2) :
    ∃ (q₁₀ q₂₀ p₁₀ p₂₀ T_c ε q_star p₁_star p₂_star : ℝ) (q₁ q₂ p₁ p₂ : ℝ → ℝ),
      0 < p₂₀ ∧ p₂₀ < p₁₀ ∧ q₁₀ < q₂₀ ∧
      0 < T_c ∧ 0 < ε ∧ T_c ≤ (q₂₀ - q₁₀) / ε ∧
      q₁ 0 = q₁₀ ∧ q₂ 0 = q₂₀ ∧ p₁ 0 = p₁₀ ∧ p₂ 0 = p₂₀ ∧
      q₂₀ - q₁₀ ∈ Set.Ioo 0 Real.pi ∧
      IsTwoPeakonODESol a b (Set.Ico 0 T_c) q₁ q₂ p₁ p₂ ∧
      (∀ t ∈ Set.Ico 0 T_c,
        q₂ t - q₁ t ∈ Set.Ioo 0 Real.pi ∧ 0 < p₁ t ∧ 0 < p₂ t ∧
        twoPeakonQ2RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t) -
          twoPeakonQ1RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t) ≤ -ε) ∧
      Tendsto q₁ (𝓝[<] T_c) (𝓝 q_star) ∧
      Tendsto q₂ (𝓝[<] T_c) (𝓝 q_star) ∧
      Tendsto p₁ (𝓝[<] T_c) (𝓝 p₁_star) ∧
      Tendsto p₂ (𝓝[<] T_c) (𝓝 p₂_star) := by
  have hμ_mem := initialSeparation_mem_Ioo a
  obtain ⟨T_c, ε, q_star, p₁_star, p₂_star, q₁, q₂, p₁, p₂,
    hTc_pos, hε_pos, hTc_le, hq₁0, hq₂0, hp₁0, hp₂0, hode, htraj,
    hq₁_lim, hq₂_lim, hp₁_lim, hp₂_lim⟩ :=
    exists_twoPeakon_collision_case2 ha hb.le one_pos one_pos
  exact ⟨0, initialSeparation a, 2, 1, T_c, ε, q_star, p₁_star, p₂_star,
    q₁, q₂, p₁, p₂, one_pos, by norm_num, hμ_mem.1,
    hTc_pos, hε_pos, by simpa using hTc_le,
    hq₁0, hq₂0, by norm_num at hp₁0; exact hp₁0, hp₂0,
    by simpa using hμ_mem, hode, htraj,
    hq₁_lim, hq₂_lim, hp₁_lim, hp₂_lim⟩

end Papers.arxiv_2003_09250

end
