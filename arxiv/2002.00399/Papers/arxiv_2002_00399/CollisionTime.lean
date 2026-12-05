/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Holmes, Rajan Puri, "Non-uniqueness
   for the ab-family of equations", arXiv:2002.00399v1, https://arxiv.org/abs/2002.00399v1
   (published in Journal of Mathematical Analysis and Applications 493 (2021), 124563,
   https://doi.org/10.1016/j.jmaa.2020.124563). Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2002_00399.QHWZSystem

/-!
# Initial Separation, Sign-Stable Kernel Bounds, and Finite-Time Peakon Collision

This module formalizes the sign-preserving initial peakon separation `μ(a)`, the case-adapted
initial peakon momenta across all parameter regimes (`a ≠ 0`, `b ∈ ℝ`), and the finite-time
collision or momentum-vanishing trajectory for the `4 × 4` two-peakon ODE system of
*Non-uniqueness for the ab-family of equations* by John Holmes and Rajan Puri
(`arXiv:2002.00399v1`).

## Main declarations

- `Papers.arxiv_2002_00399.initialSeparation`, `Papers.arxiv_2002_00399.initialSeparation_pos`,
  `Papers.arxiv_2002_00399.initialSeparation_lt_one`,
  `Papers.arxiv_2002_00399.abKernelFactor_bounds_of_pos`,
  `Papers.arxiv_2002_00399.abKernelFactor_bounds_of_neg`,
  `Papers.arxiv_2002_00399.abKernelFactor_ne_zero_on_initialSeparation`: explicit initial separation
  `μ(a) ∈ (0, 1)` for `a ≠ 0` keeping `abKernelFactor a` within `|a| / 2` of `2a` (and hence
  nonzero of constant sign) throughout `[0, initialSeparation a]`.
- `Papers.arxiv_2002_00399.initialP1`, `Papers.arxiv_2002_00399.initialP2`,
  `Papers.arxiv_2002_00399.initialP1_ne_zero`, `Papers.arxiv_2002_00399.initialP2_ne_zero`:
  case-adapted nonzero initial peakon momenta for all `a, b ∈ ℝ`.
- `Papers.arxiv_2002_00399.exists_orderedTwoPeakon_collision`,
  `Papers.arxiv_2002_00399.exists_twoPeakon_collision_or_vanishing`,
  `Papers.arxiv_2002_00399.exists_initial_twoPeakon_collision_or_vanishing`: smooth pre-collision
  two-peakon trajectories whose peak separation decreases at uniform rate `< -ε < 0` on `[0, T)` up
  to a finite collision or momentum-vanishing horizon `T > 0`.
- `Papers.arxiv_2002_00399.exists_smaller_behind_larger_collision`: non-classical soliton
  interaction for `a < 0` and `2 < b`, exhibiting a smaller positive peakon starting behind a
  larger positive peakon (`0 < p₁ 0 < p₂ 0` and `q₁ 0 < q₂ 0`) that catches up and collides with it
  in finite time.

## Source correspondence

- `ab-family-illposedness_submitted.tex`:
  - Section 2, choice of `μ(a)`, sign constancy of `L_a` on `[0, μ(a)]` (lines 259–268), and
    Eq. (18): `Papers.arxiv_2002_00399.initialSeparation`,
    `Papers.arxiv_2002_00399.initialSeparation_pos`,
    `Papers.arxiv_2002_00399.initialSeparation_lt_one`,
    `Papers.arxiv_2002_00399.abKernelFactor_bounds_of_pos`,
    `Papers.arxiv_2002_00399.abKernelFactor_bounds_of_neg`,
    `Papers.arxiv_2002_00399.abKernelFactor_ne_zero_on_initialSeparation`.
  - Section 2, Eqs. (16)–(17), and Lemma 2.3 across Cases 1–4 and `b = 2` (lines 350–526):
    `Papers.arxiv_2002_00399.initialP1`, `Papers.arxiv_2002_00399.initialP2`,
    `Papers.arxiv_2002_00399.initialP1_ne_zero`, `Papers.arxiv_2002_00399.initialP2_ne_zero`,
    `Papers.arxiv_2002_00399.exists_orderedTwoPeakon_collision`,
    `Papers.arxiv_2002_00399.exists_twoPeakon_collision_or_vanishing`,
    `Papers.arxiv_2002_00399.exists_initial_twoPeakon_collision_or_vanishing`.
  - Section 1 (line 173) and Section 2, Case 3 (`a < 0`, `b > 2`, lines 454–492):
    `Papers.arxiv_2002_00399.exists_smaller_behind_larger_collision`.
-/

public noncomputable section

namespace Papers.arxiv_2002_00399

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Interval Topology

/-! ## 1. Initial Separation and Sign-Stability of `abKernelFactor` -/

/-- Explicit initial peakon separation `μ(a) = min (1 / 2) (|a| / (4 * (|3a - 1| + 1)))`, chosen in
`(0, 1)` for `a ≠ 0` so `abKernelFactor a` remains within `|a| / 2` of `2a` on `[0, μ(a)]`. -/
def initialSeparation (a : ℝ) : ℝ :=
  min (1 / 2) (|a| / (4 * (|3 * a - 1| + 1)))

theorem initialSeparation_def (a : ℝ) :
    initialSeparation a = min (1 / 2) (|a| / (4 * (|3 * a - 1| + 1))) := by rfl

/-- For every `a ≠ 0`, `initialSeparation a` is strictly positive. -/
theorem initialSeparation_pos {a : ℝ} (ha : a ≠ 0) : 0 < initialSeparation a := by
  rw [initialSeparation_def]
  refine lt_min (by norm_num) (div_pos (abs_pos.mpr ha) ?_)
  positivity

/-- For every real `a`, `initialSeparation a < 1`. -/
theorem initialSeparation_lt_one (a : ℝ) : initialSeparation a < 1 := by
  rw [initialSeparation_def]
  exact (min_le_left _ _).trans_lt (by norm_num)

private lemma abs_abKernelFactor_sub_two_mul_le (a : ℝ) {s : ℝ}
    (hs : s ∈ Set.Icc 0 (initialSeparation a)) :
    |abKernelFactor a s - 2 * a| ≤ |a| / 2 := by
  have hs0 : 0 ≤ s := hs.1
  have hs_le : s ≤ |a| / (4 * (|3 * a - 1| + 1)) := by
    have h := hs.2
    rw [initialSeparation_def] at h
    exact h.trans (min_le_right _ _)
  have hdiff : abKernelFactor a s - 2 * a = (1 - 3 * a) * (1 - Real.exp (-2 * s)) := by
    rw [abKernelFactor_def]; ring
  have hexp_nonneg : 0 ≤ 1 - Real.exp (-2 * s) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hexp_le : 1 - Real.exp (-2 * s) ≤ 2 * s := by
    linarith [Real.add_one_le_exp (-2 * s)]
  have h13 : |1 - 3 * a| = |3 * a - 1| := by rw [← abs_neg]; ring_nf
  rw [hdiff, abs_mul, h13, abs_of_nonneg hexp_nonneg]
  calc |3 * a - 1| * (1 - Real.exp (-2 * s))
      ≤ |3 * a - 1| * (2 * s) :=
        mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
    _ ≤ |3 * a - 1| * (2 * (|a| / (4 * (|3 * a - 1| + 1)))) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = |a| * (2 * |3 * a - 1|) / (4 * (|3 * a - 1| + 1)) := by ring
    _ ≤ |a| * (2 * (|3 * a - 1| + 1)) / (4 * (|3 * a - 1| + 1)) := by
        gcongr; linarith
    _ = |a| / 2 := by
        have hne : |3 * a - 1| + 1 ≠ 0 := by positivity
        field_simp [hne]; ring

/-- For `0 < a` and `s ∈ [0, initialSeparation a]`, `abKernelFactor a s` lies in
`[(3 / 2) * a, (5 / 2) * a]`. -/
theorem abKernelFactor_bounds_of_pos {a : ℝ} (ha : 0 < a) {s : ℝ}
    (hs : s ∈ Set.Icc 0 (initialSeparation a)) :
    (3 / 2) * a ≤ abKernelFactor a s ∧ abKernelFactor a s ≤ (5 / 2) * a := by
  have h := abs_abKernelFactor_sub_two_mul_le a hs
  rw [abs_of_pos ha, abs_le] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- For `a < 0` and `s ∈ [0, initialSeparation a]`, `abKernelFactor a s` lies in
`[(5 / 2) * a, (3 / 2) * a]`. -/
theorem abKernelFactor_bounds_of_neg {a : ℝ} (ha : a < 0) {s : ℝ}
    (hs : s ∈ Set.Icc 0 (initialSeparation a)) :
    (5 / 2) * a ≤ abKernelFactor a s ∧ abKernelFactor a s ≤ (3 / 2) * a := by
  have h := abs_abKernelFactor_sub_two_mul_le a hs
  rw [abs_of_neg ha, abs_le] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- For `a ≠ 0`, `abKernelFactor a` has no zeros on `[0, initialSeparation a]`. -/
theorem abKernelFactor_ne_zero_on_initialSeparation {a : ℝ} (ha : a ≠ 0) :
    ∀ s ∈ Set.Icc 0 (initialSeparation a), abKernelFactor a s ≠ 0 := by
  intro s hs
  rcases ha.lt_or_gt with hlt | hgt
  · linarith [(abKernelFactor_bounds_of_neg hlt hs).2]
  · linarith [(abKernelFactor_bounds_of_pos hgt hs).1]

/-! ## 2. Case-Adapted Initial Peakon Momenta -/

/-- Case-adapted initial momentum `p₁(0)` for the two-peakon ODE system: `2` when `0 < a`, `1` when
`a ≤ 0` and `2 ≤ b`, and `-1` when `a ≤ 0` and `b < 2`. -/
def initialP1 (a b : ℝ) : ℝ :=
  if 0 < a then 2 else if 2 ≤ b then 1 else -1

theorem initialP1_def (a b : ℝ) :
    initialP1 a b = if 0 < a then 2 else if 2 ≤ b then 1 else -1 := by rfl

/-- Case-adapted initial momentum `p₂(0)` for the two-peakon ODE system: `-1` when `0 < a` and
`2 ≤ b`, `1` when `0 < a` and `b < 2`, and `2` when `a ≤ 0`. -/
def initialP2 (a b : ℝ) : ℝ :=
  if 0 < a then (if 2 ≤ b then -1 else 1) else 2

theorem initialP2_def (a b : ℝ) :
    initialP2 a b = if 0 < a then (if 2 ≤ b then -1 else 1) else 2 := by rfl

/-- For all real `a` and `b`, `initialP1 a b` is nonzero. -/
theorem initialP1_ne_zero (a b : ℝ) : initialP1 a b ≠ 0 := by
  rw [initialP1_def]; split_ifs <;> norm_num

/-- For all real `a` and `b`, `initialP2 a b` is nonzero. -/
theorem initialP2_ne_zero (a b : ℝ) : initialP2 a b ≠ 0 := by
  rw [initialP2_def]; split_ifs <;> norm_num

private lemma initialP_sq_sub_of_pos {a : ℝ} (ha : 0 < a) (b : ℝ) :
    initialP2 a b ^ 2 - initialP1 a b ^ 2 = -3 := by
  rw [initialP1_def, initialP2_def, ite_eq_left ha]; split_ifs <;> norm_num

private lemma initialP_sq_sub_of_neg {a : ℝ} (ha : a < 0) (b : ℝ) :
    initialP2 a b ^ 2 - initialP1 a b ^ 2 = 3 := by
  have hna : ¬ 0 < a := not_lt.mpr ha.le
  rw [initialP1_def, initialP2_def, ite_eq_right hna]; split_ifs <;> norm_num

private lemma mul_initialP_nonpos_of_pos {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (b - 2) * (initialP1 a b * initialP2 a b) ≤ 0 := by
  rw [initialP1_def, initialP2_def, ite_eq_left ha]; split_ifs with hb <;> linarith

private lemma mul_initialP_nonneg_of_neg {a : ℝ} (ha : a < 0) (b : ℝ) :
    0 ≤ (b - 2) * (initialP1 a b * initialP2 a b) := by
  have hna : ¬ 0 < a := not_lt.mpr ha.le
  rw [initialP1_def, initialP2_def, ite_eq_right hna]; split_ifs with hb <;> linarith

/-! ## 3. Pre-Collision Differential Inequalities and Finite-Time Collision -/

private lemma orderedTwoPeakon_q_deriv (a q₁ q₂ p₁ p₂ : ℝ) :
    orderedTwoPeakonQ2RHS a q₁ q₂ p₁ p₂ - orderedTwoPeakonQ1RHS a q₁ q₂ p₁ p₂ =
      (p₂ ^ 2 - p₁ ^ 2) * abKernelFactor a (q₂ - q₁) := by
  rw [orderedTwoPeakonQ2RHS_def, orderedTwoPeakonQ1RHS_def, abKernelFactor_def]; ring

private lemma orderedTwoPeakon_p_diff_sq_deriv (b q₁ q₂ p₁ p₂ : ℝ) :
    2 * p₂ * orderedTwoPeakonP2RHS b q₁ q₂ p₁ p₂ -
        2 * p₁ * orderedTwoPeakonP1RHS b q₁ q₂ p₁ p₂ =
      2 * ((b - 2) * (p₁ * p₂)) *
        ((p₁ ^ 2 + p₂ ^ 2) * Real.exp (-(q₂ - q₁)) +
          2 * p₁ * p₂ * Real.exp (-2 * (q₂ - q₁))) := by
  have hexp_sq : Real.exp (-(q₂ - q₁)) * Real.exp (-(q₂ - q₁)) =
      Real.exp (-2 * (q₂ - q₁)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [orderedTwoPeakonP2RHS_def, orderedTwoPeakonP1RHS_def]
  linear_combination 4 * (b - 2) * p₁ ^ 2 * p₂ ^ 2 * hexp_sq

private lemma quad_exp_nonneg (p₁ p₂ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ (p₁ ^ 2 + p₂ ^ 2) * Real.exp (-s) + 2 * p₁ * p₂ * Real.exp (-2 * s) := by
  have hexp_le : Real.exp (-2 * s) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
  have hsq : 0 ≤ (p₁ + p₂) ^ 2 * Real.exp (-2 * s) := by positivity
  have hmul : (p₁ ^ 2 + p₂ ^ 2) * Real.exp (-2 * s) ≤ (p₁ ^ 2 + p₂ ^ 2) * Real.exp (-s) :=
    mul_le_mul_of_nonneg_left hexp_le (by positivity)
  linarith [show (p₁ + p₂) ^ 2 * Real.exp (-2 * s) =
    (p₁ ^ 2 + p₂ ^ 2) * Real.exp (-2 * s) + 2 * p₁ * p₂ * Real.exp (-2 * s) by ring]

private lemma eq_apply_zero_mul_exp_of_hasDerivAt {δ T_hor : ℝ} (hδ : 0 < δ) (hT : 0 < T_hor)
    {f g : ℝ → ℝ} (hg : ContinuousOn g (Ioo (-δ) T_hor))
    (hf : ∀ t ∈ Ioo (-δ) T_hor, HasDerivAt f (f t * g t) t) :
    ∀ t ∈ Ioo (-δ) T_hor, f t = f 0 * Real.exp (∫ s in (0 : ℝ)..t, g s) := by
  let U := Ioo (-δ) T_hor
  have h0U : (0 : ℝ) ∈ U := ⟨by linarith, hT⟩
  let G : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hd_prod : ∀ τ ∈ U, HasDerivWithinAt (fun u ↦ f u * Real.exp (-G u)) 0 U τ := by
    intro τ hτ
    have hsub : uIcc 0 τ ⊆ U := by
      intro s hs
      rcases mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨by linarith [h0U.1, hτ.1], by linarith [h0U.2, hτ.2]⟩
    have hdG : HasDerivAt G (g τ) τ :=
      intervalIntegral.integral_hasDerivAt_right
        (hg.mono hsub).intervalIntegrable
        (hg.stronglyMeasurableAtFilter isOpen_Ioo τ hτ)
        (hg.continuousAt (isOpen_Ioo.mem_nhds hτ))
    exact (((hf τ hτ).mul (hdG.neg.exp)).congr_deriv (by ring)).hasDerivWithinAt
  intro t ht
  have hle := (convex_Ioo (-δ) T_hor).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    hd_prod (fun _ _ ↦ by simp) h0U ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  have hG0 : G 0 = 0 := intervalIntegral.integral_same
  rw [hG0, neg_zero, Real.exp_zero, mul_one] at hle
  calc f t = (f t * Real.exp (-G t)) * Real.exp (G t) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = f 0 * Real.exp (G t) := by rw [hle]

private lemma isOrderedTwoPeakonSol_p_pos_factor {a b δ T_hor : ℝ}
    (hδ : 0 < δ) (hT : 0 < T_hor) {q₁ q₂ p₁ p₂ : ℝ → ℝ}
    (hode : IsOrderedTwoPeakonSol a b (Ioo (-δ) T_hor) q₁ q₂ p₁ p₂) :
    ∀ t ∈ Ioo (-δ) T_hor, ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      p₁ t = p₁ 0 * c₁ ∧ p₂ t = p₂ 0 * c₂ := by
  let U := Ioo (-δ) T_hor
  have hode' := isOrderedTwoPeakonSol_iff.mp hode
  have hcq₁ : ContinuousOn q₁ U := fun u hu ↦ (hode' u hu).1.continuousAt.continuousWithinAt
  have hcq₂ : ContinuousOn q₂ U := fun u hu ↦ (hode' u hu).2.1.continuousAt.continuousWithinAt
  have hcp₁ : ContinuousOn p₁ U := fun u hu ↦ (hode' u hu).2.2.1.continuousAt.continuousWithinAt
  have hcp₂ : ContinuousOn p₂ U := fun u hu ↦ (hode' u hu).2.2.2.continuousAt.continuousWithinAt
  have hcexp : ContinuousOn (fun u ↦ Real.exp (-(q₂ u - q₁ u))) U :=
    Real.continuous_exp.comp_continuousOn (hcq₂.sub hcq₁).neg
  let g₁ : ℝ → ℝ := fun u ↦
    (2 - b) * p₂ u * Real.exp (-(q₂ u - q₁ u)) * (p₁ u + p₂ u * Real.exp (-(q₂ u - q₁ u)))
  let g₂ : ℝ → ℝ := fun u ↦
    -(2 - b) * p₁ u * Real.exp (-(q₂ u - q₁ u)) * (p₁ u * Real.exp (-(q₂ u - q₁ u)) + p₂ u)
  have hg₁ : ContinuousOn g₁ U :=
    ((continuousOn_const.mul hcp₂).mul hcexp).mul (hcp₁.add (hcp₂.mul hcexp))
  have hg₂ : ContinuousOn g₂ U :=
    ((continuousOn_const.mul hcp₁).mul hcexp).mul ((hcp₁.mul hcexp).add hcp₂)
  have hp₁_eq := eq_apply_zero_mul_exp_of_hasDerivAt hδ hT hg₁ fun u hu ↦ by
    refine (hode' u hu).2.2.1.congr_deriv ?_
    rw [orderedTwoPeakonP1RHS_def]; dsimp [g₁]; ring
  have hp₂_eq := eq_apply_zero_mul_exp_of_hasDerivAt hδ hT hg₂ fun u hu ↦ by
    refine (hode' u hu).2.2.2.congr_deriv ?_
    rw [orderedTwoPeakonP2RHS_def]; dsimp [g₂]; ring
  intro t ht
  exact ⟨Real.exp (∫ s in (0 : ℝ)..t, g₁ s), Real.exp (∫ s in (0 : ℝ)..t, g₂ s),
    Real.exp_pos _, Real.exp_pos _, hp₁_eq t ht, hp₂_eq t ht⟩

private lemma apply_zero_le_of_hasDerivAt_nonneg_Ico {T₀ : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Ico 0 T₀, HasDerivAt f (f' t) t)
    (hnn : ∀ t ∈ Ico 0 T₀, 0 ≤ f' t) :
    ∀ t ∈ Ico 0 T₀, f 0 ≤ f t := by
  intro t ht
  have hcont : ContinuousOn f (Icc 0 t) :=
    fun u hu ↦ (hf u ⟨hu.1, hu.2.trans_lt ht.2⟩).continuousAt.continuousWithinAt
  have hmono : MonotoneOn f (Icc 0 t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hcont
      (fun u hu ↦ by
        rw [interior_Icc] at hu
        exact (hf u ⟨hu.1.le, hu.2.trans ht.2⟩).hasDerivWithinAt)
      (fun u hu ↦ by
        rw [interior_Icc] at hu
        exact hnn u ⟨hu.1.le, hu.2.trans ht.2⟩)
  exact hmono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1

private lemma precollision_q_estimates {a b δ T_hor T₀ : ℝ}
    (ha : a ≠ 0) (hδ : 0 < δ) (hT_hor : 0 < T_hor) (hT₀_le : T₀ ≤ T_hor)
    {q₁ q₂ p₁ p₂ : ℝ → ℝ}
    (hq₁0 : q₁ 0 = 0) (hq₂0 : q₂ 0 = initialSeparation a)
    (hp₁0 : p₁ 0 = initialP1 a b) (hp₂0 : p₂ 0 = initialP2 a b)
    (hode : IsOrderedTwoPeakonSol a b (Ioo (-δ) T_hor) q₁ q₂ p₁ p₂)
    (hpos : ∀ t ∈ Ico 0 T₀, q₁ t < q₂ t) :
    ∀ t ∈ Ico 0 T₀,
      q₂ t - q₁ t ∈ Icc 0 (initialSeparation a) ∧
      HasDerivAt (fun u ↦ q₂ u - q₁ u) (deriv q₂ t - deriv q₁ t) t ∧
      deriv q₂ t - deriv q₁ t ≤ -(9 / 2) * |a| ∧
      q₂ t - q₁ t ≤ initialSeparation a - (9 / 2) * |a| * t := by
  have hode' := isOrderedTwoPeakonSol_iff.mp hode
  have hsub_open : Ico 0 T₀ ⊆ Ioo (-δ) T_hor :=
    fun u hu ↦ ⟨by linarith [hu.1], hu.2.trans_le hT₀_le⟩
  let q : ℝ → ℝ := fun u ↦ q₂ u - q₁ u
  let P : ℝ → ℝ := fun u ↦ p₂ u ^ 2 - p₁ u ^ 2
  have hq0 : q 0 = initialSeparation a := by simp [q, hq₁0, hq₂0]
  have hdq : ∀ u ∈ Ico 0 T₀, HasDerivAt q (P u * abKernelFactor a (q u)) u := by
    intro u hu
    obtain ⟨dq₁, dq₂, _, _⟩ := hode' u (hsub_open hu)
    exact (dq₂.sub dq₁).congr_deriv (orderedTwoPeakon_q_deriv a (q₁ u) (q₂ u) (p₁ u) (p₂ u))
  have hdP : ∀ u ∈ Ico 0 T₀, HasDerivAt P
      (2 * ((b - 2) * (p₁ u * p₂ u)) *
        ((p₁ u ^ 2 + p₂ u ^ 2) * Real.exp (-q u) + 2 * p₁ u * p₂ u * Real.exp (-2 * q u))) u := by
    intro u hu
    obtain ⟨_, _, dp₁, dp₂⟩ := hode' u (hsub_open hu)
    have hd1 : HasDerivAt (fun τ ↦ p₁ τ ^ 2)
        (2 * p₁ u * orderedTwoPeakonP1RHS b (q₁ u) (q₂ u) (p₁ u) (p₂ u)) u :=
      (dp₁.pow 2).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun τ ↦ p₂ τ ^ 2)
        (2 * p₂ u * orderedTwoPeakonP2RHS b (q₁ u) (q₂ u) (p₁ u) (p₂ u)) u :=
      (dp₂.pow 2).congr_deriv (by ring)
    exact (hd2.sub hd1).congr_deriv
      (orderedTwoPeakon_p_diff_sq_deriv b (q₁ u) (q₂ u) (p₁ u) (p₂ u))
  have hq_vel_of_le : ∀ u ∈ Ico 0 T₀, q u ≤ initialSeparation a →
      P u * abKernelFactor a (q u) ≤ -(9 / 2) * |a| := by
    intro u hu hqu_le
    have hqu_mem : q u ∈ Icc 0 (initialSeparation a) := ⟨(sub_pos.mpr (hpos u hu)).le, hqu_le⟩
    rcases ha.lt_or_gt with ha_neg | ha_pos
    · have hP_ge : 3 ≤ P u := by
        have h0 := apply_zero_le_of_hasDerivAt_nonneg_Ico hdP (fun τ hτ ↦ by
          obtain ⟨c₁, c₂, hc₁, hc₂, hp₁τ, hp₂τ⟩ :=
            isOrderedTwoPeakonSol_p_pos_factor hδ hT_hor hode τ (hsub_open hτ)
          have hsign : 0 ≤ (b - 2) * (p₁ τ * p₂ τ) := by
            rw [hp₁τ, hp₂τ, hp₁0, hp₂0,
              show (b - 2) * (initialP1 a b * c₁ * (initialP2 a b * c₂)) =
                ((b - 2) * (initialP1 a b * initialP2 a b)) * (c₁ * c₂) by ring]
            exact mul_nonneg (mul_initialP_nonneg_of_neg ha_neg b) (mul_pos hc₁ hc₂).le
          exact mul_nonneg (mul_nonneg zero_le_two hsign)
            (quad_exp_nonneg (p₁ τ) (p₂ τ) (sub_pos.mpr (hpos τ hτ)).le)) u hu
        have hP0 : P 0 = 3 := by
          dsimp [P]; rw [hp₁0, hp₂0, initialP_sq_sub_of_neg ha_neg b]
        linarith
      have hLb := (abKernelFactor_bounds_of_neg ha_neg hqu_mem).2
      rw [abs_of_neg ha_neg]
      nlinarith
    · have hP_le : P u ≤ -3 := by
        have h0 := apply_zero_le_of_hasDerivAt_nonneg_Ico (f := fun τ ↦ -P τ)
          (fun τ hτ ↦ (hdP τ hτ).neg) (fun τ hτ ↦ by
            obtain ⟨c₁, c₂, hc₁, hc₂, hp₁τ, hp₂τ⟩ :=
              isOrderedTwoPeakonSol_p_pos_factor hδ hT_hor hode τ (hsub_open hτ)
            have hsign : (b - 2) * (p₁ τ * p₂ τ) ≤ 0 := by
              rw [hp₁τ, hp₂τ, hp₁0, hp₂0,
                show (b - 2) * (initialP1 a b * c₁ * (initialP2 a b * c₂)) =
                  ((b - 2) * (initialP1 a b * initialP2 a b)) * (c₁ * c₂) by ring]
              exact mul_nonpos_of_nonpos_of_nonneg
                (mul_initialP_nonpos_of_pos ha_pos b) (mul_pos hc₁ hc₂).le
            have hquad := quad_exp_nonneg (p₁ τ) (p₂ τ) (sub_pos.mpr (hpos τ hτ)).le
            nlinarith) u hu
        have hP0 : P 0 = -3 := by
          dsimp [P]; rw [hp₁0, hp₂0, initialP_sq_sub_of_pos ha_pos b]
        linarith
      have hLb := (abKernelFactor_bounds_of_pos ha_pos hqu_mem).1
      rw [abs_of_pos ha_pos]
      nlinarith
  have hq_le_init : ∀ u ∈ Ico 0 T₀, q u ≤ initialSeparation a := by
    intro t ht
    by_contra hgt
    replace hgt : initialSeparation a < q t := not_le.mp hgt
    let S : Set ℝ := Icc 0 t ∩ q ⁻¹' Iic (initialSeparation a)
    have hq_cont : ContinuousOn q (Icc 0 t) :=
      fun u hu ↦ (hdq u ⟨hu.1, hu.2.trans_lt ht.2⟩).continuousAt.continuousWithinAt
    have hS_closed : IsClosed S :=
      hq_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht.1⟩, by simp [hq0]⟩
    have hS_bdd : BddAbove S := ⟨t, fun _ hu ↦ hu.1.2⟩
    let t₀ := sSup S
    have ht₀S : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have ht₀_lt_t : t₀ < t := lt_of_le_of_ne ht₀S.1.2 fun heq ↦ by
      rw [heq] at ht₀S; exact hgt.not_ge ht₀S.2
    have ht₀_ico : t₀ ∈ Ico 0 T₀ := ⟨ht₀S.1.1, ht₀_lt_t.trans ht.2⟩
    have hd_neg : P t₀ * abKernelFactor a (q t₀) < 0 := by
      have hv := hq_vel_of_le t₀ ht₀_ico ht₀S.2
      have ha_abs : 0 < |a| := abs_pos.mpr ha
      linarith
    have hslope : Tendsto (slope q t₀) (𝓝[>] t₀) (𝓝 (P t₀ * abKernelFactor a (q t₀))) :=
      (hasDerivAt_iff_tendsto_slope.mp (hdq t₀ ht₀_ico)).mono_left
        (nhdsWithin_mono t₀ fun _ (hx : t₀ < _) ↦ hx.ne')
    obtain ⟨u, hu_slope, hu_ioo⟩ :=
      ((hslope.eventually (gt_mem_nhds hd_neg)).and (Ioo_mem_nhdsGT ht₀_lt_t)).exists
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hu_ioo.1), zero_mul, sub_lt_zero] at hu_slope
    have huS : u ∈ S := ⟨⟨ht₀S.1.1.trans hu_ioo.1.le, hu_ioo.2.le⟩, hu_slope.le.trans ht₀S.2⟩
    linarith [le_csSup hS_bdd huS, hu_ioo.1]
  have hlin_dec : ∀ t ∈ Ico 0 T₀, q t ≤ initialSeparation a - (9 / 2) * |a| * t := by
    have h0 := apply_zero_le_of_hasDerivAt_nonneg_Ico
      (f := fun u ↦ -q u - (9 / 2) * |a| * u)
      (f' := fun u ↦ -(P u * abKernelFactor a (q u)) - (9 / 2) * |a|)
      (fun u hu ↦ (hdq u hu).neg.sub (((hasDerivAt_id' u).const_mul ((9 / 2) * |a|)).congr_deriv
        (by ring)))
      (fun u hu ↦ by linarith [hq_vel_of_le u hu (hq_le_init u hu)])
    intro t ht
    have hle := h0 t ht
    rw [hq0, mul_zero, sub_zero] at hle
    linarith
  intro t ht
  obtain ⟨dq₁, dq₂, _, _⟩ := hode' t (hsub_open ht)
  have hd_diff : HasDerivAt q (deriv q₂ t - deriv q₁ t) t := by
    rw [dq₁.deriv, dq₂.deriv]; exact dq₂.sub dq₁
  have hderiv_eq : deriv q₂ t - deriv q₁ t = P t * abKernelFactor a (q t) :=
    hd_diff.unique (hdq t ht)
  exact ⟨⟨(sub_pos.mpr (hpos t ht)).le, hq_le_init t ht⟩, hd_diff,
    by rw [hderiv_eq]; exact hq_vel_of_le t ht (hq_le_init t ht), hlin_dec t ht⟩

private lemma exists_orderedTwoPeakon_crossing {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ∃ (δ T_hor t₁ : ℝ) (q₁ q₂ p₁ p₂ : ℝ → ℝ),
      0 < δ ∧ 0 < T_hor ∧ t₁ ∈ Ioo 0 T_hor ∧
      q₁ 0 = 0 ∧ q₂ 0 = initialSeparation a ∧
      p₁ 0 = initialP1 a b ∧ p₂ 0 = initialP2 a b ∧
      ContDiffOn ℝ ∞ q₁ (Ioo (-δ) T_hor) ∧ ContDiffOn ℝ ∞ q₂ (Ioo (-δ) T_hor) ∧
      ContDiffOn ℝ ∞ p₁ (Ioo (-δ) T_hor) ∧ ContDiffOn ℝ ∞ p₂ (Ioo (-δ) T_hor) ∧
      IsOrderedTwoPeakonSol a b (Ioo (-δ) T_hor) q₁ q₂ p₁ p₂ ∧
      q₂ t₁ ≤ q₁ t₁ := by
  have hμ_pos : 0 < initialSeparation a := initialSeparation_pos ha
  have ha_abs : 0 < |a| := abs_pos.mpr ha
  rcases exists_maximal_orderedTwoPeakonSol a b 0 (initialSeparation a)
      (initialP1 a b) (initialP2 a b) with
    ⟨δ, hδ, q₁, q₂, p₁, p₂, hq₁0, hq₂0, hp₁0, hp₂0, hcq₁, hcq₂, hcp₁, hcp₂, hode⟩ |
    ⟨δ, hδ, T_max, hT_max, q₁, q₂, p₁, p₂, hq₁0, hq₂0, hp₁0, hp₂0,
      hcq₁, hcq₂, hcp₁, hcp₂, hode, hblow⟩
  · let t_mid : ℝ := initialSeparation a / (3 * |a|)
    have ht_mid_pos : 0 < t_mid := div_pos hμ_pos (by positivity)
    let T_hor : ℝ := t_mid + 1
    have hT_hor_pos : 0 < T_hor := by linarith
    have hsub : Ioo (-δ) T_hor ⊆ Ioi (-δ) := fun _ ht ↦ ht.1
    have hode_hor : IsOrderedTwoPeakonSol a b (Ioo (-δ) T_hor) q₁ q₂ p₁ p₂ := hode.mono hsub
    have hex : ∃ t₁ ∈ Ioo 0 T_hor, q₂ t₁ ≤ q₁ t₁ := by
      by_contra hno
      push Not at hno
      have hpos : ∀ t ∈ Ico 0 T_hor, q₁ t < q₂ t := by
        intro t ht
        rcases ht.1.eq_or_lt with rfl | hgt
        · linarith [hq₁0, hq₂0]
        · exact hno t ⟨hgt, ht.2⟩
      have hest := (precollision_q_estimates ha hδ hT_hor_pos le_rfl
        hq₁0 hq₂0 hp₁0 hp₂0 hode_hor hpos t_mid ⟨ht_mid_pos.le, by dsimp [T_hor]; linarith⟩).2.2.2
      have hcalc : (9 / 2) * |a| * t_mid = (3 / 2) * initialSeparation a := by
        dsimp [t_mid]; field_simp [ha_abs.ne']; ring
      have hq_pos : 0 < q₂ t_mid - q₁ t_mid :=
        sub_pos.mpr (hpos t_mid ⟨ht_mid_pos.le, by dsimp [T_hor]; linarith⟩)
      linarith
    obtain ⟨t₁, ht₁, hle₁⟩ := hex
    exact ⟨δ, T_hor, t₁, q₁, q₂, p₁, p₂, hδ, hT_hor_pos, ht₁, hq₁0, hq₂0, hp₁0, hp₂0,
      hcq₁.mono hsub, hcq₂.mono hsub, hcp₁.mono hsub, hcp₂.mono hsub, hode_hor, hle₁⟩
  · have hex : ∃ t₁ ∈ Ioo 0 T_max, q₂ t₁ ≤ q₁ t₁ := by
      by_contra hno
      push Not at hno
      have hpos : ∀ t ∈ Ico 0 T_max, q₁ t < q₂ t := by
        intro t ht
        rcases ht.1.eq_or_lt with rfl | hgt
        · linarith [hq₁0, hq₂0]
        · exact hno t ⟨hgt, ht.2⟩
      have hest := precollision_q_estimates ha hδ hT_max le_rfl
        hq₁0 hq₂0 hp₁0 hp₂0 hode hpos
      have hsub_co : Ico 0 T_max ⊆ Ioo (-δ) T_max := fun _ ht ↦ ⟨by linarith [ht.1], ht.2⟩
      have hqhwz := isQHWZSol_of_isOrderedTwoPeakonSol hT_max (hode.mono hsub_co)
      obtain ⟨M, hM0, hM_bd⟩ := isQHWZSol_bounded_of_abKernelFactor_ne_zero a b
        (q₂ 0 - q₁ 0) (p₂ 0 - p₁ 0) (p₁ 0 + p₂ 0) (p₁ 0 * p₂ 0) 0 (initialSeparation a)
        ⟨by linarith, by linarith⟩ (abKernelFactor_ne_zero_on_initialSeparation ha)
      have hhwz_bd := hM_bd hqhwz fun t ht ↦ (hest t ht).1
      have hp_bd : ∀ t ∈ Ico 0 T_max, |p₁ t| ≤ M ∧ |p₂ t| ≤ M := by
        intro t ht
        obtain ⟨hh_le, hw_le, _⟩ := hhwz_bd t ht
        obtain ⟨hh1, hh2⟩ := abs_le.mp hh_le
        obtain ⟨hw1, hw2⟩ := abs_le.mp hw_le
        exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      let C_q : ℝ := (|1 - a| + 2 + |1 - 3 * a|) * M ^ 2
      have hCq_nn : 0 ≤ C_q := by positivity
      have hdq₁_le : ∀ t ∈ Ico 0 T_max,
          ‖orderedTwoPeakonQ1RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t)‖ ≤ C_q := by
        intro t ht
        obtain ⟨hp₁_le, hp₂_le⟩ := hp_bd t ht
        have hqt_nn : 0 ≤ q₂ t - q₁ t := (hest t ht).1.1
        have he1 : Real.exp (-(q₂ t - q₁ t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have he2 : Real.exp (-2 * (q₂ t - q₁ t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hp₁_sq : p₁ t ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs (p₁ t)]; exact pow_le_pow_left₀ (abs_nonneg _) hp₁_le 2
        have hp₂_sq : p₂ t ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs (p₂ t)]; exact pow_le_pow_left₀ (abs_nonneg _) hp₂_le 2
        have hp₁₂ : |p₁ t * p₂ t| ≤ M ^ 2 := by
          rw [abs_mul, sq]; exact mul_le_mul hp₁_le hp₂_le (abs_nonneg _) hM0
        rw [Real.norm_eq_abs, orderedTwoPeakonQ1RHS_def]
        have h1 : |(1 - a) * p₁ t ^ 2| ≤ |1 - a| * M ^ 2 := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg (p₁ t))]
          exact mul_le_mul_of_nonneg_left hp₁_sq (abs_nonneg _)
        have h2 : |2 * p₁ t * p₂ t * Real.exp (-(q₂ t - q₁ t))| ≤ 2 * M ^ 2 := by
          rw [show 2 * p₁ t * p₂ t * Real.exp (-(q₂ t - q₁ t)) =
            2 * (p₁ t * p₂ t) * Real.exp (-(q₂ t - q₁ t)) by ring,
            abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos (Real.exp_pos _)]
          calc 2 * |p₁ t * p₂ t| * Real.exp (-(q₂ t - q₁ t))
              ≤ 2 * M ^ 2 * 1 :=
                mul_le_mul (by linarith) he1 (Real.exp_pos _).le (by positivity)
            _ = 2 * M ^ 2 := mul_one _
        have h3 : |(1 - 3 * a) * p₂ t ^ 2 * Real.exp (-2 * (q₂ t - q₁ t))| ≤
            |1 - 3 * a| * M ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (p₂ t)), abs_of_pos (Real.exp_pos _)]
          calc |1 - 3 * a| * p₂ t ^ 2 * Real.exp (-2 * (q₂ t - q₁ t))
              ≤ (|1 - 3 * a| * M ^ 2) * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hp₂_sq (abs_nonneg _))
                  he2 (Real.exp_pos _).le (by positivity)
            _ = |1 - 3 * a| * M ^ 2 := mul_one _
        have htri1 := abs_add_le
          ((1 - a) * p₁ t ^ 2 + 2 * p₁ t * p₂ t * Real.exp (-(q₂ t - q₁ t)))
          ((1 - 3 * a) * p₂ t ^ 2 * Real.exp (-2 * (q₂ t - q₁ t)))
        have htri2 := abs_add_le
          ((1 - a) * p₁ t ^ 2) (2 * p₁ t * p₂ t * Real.exp (-(q₂ t - q₁ t)))
        dsimp [C_q]
        linarith
      have hode' := isOrderedTwoPeakonSol_iff.mp hode
      have hq₁_bd : ∀ t ∈ Ico 0 T_max, |q₁ t| ≤ C_q * T_max := by
        intro t ht
        have hmv := (convex_Ico 0 T_max).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun u hu ↦ (hode' u (hsub_co hu)).1.hasDerivWithinAt)
          hdq₁_le ⟨le_rfl, hT_max⟩ ht
        rw [hq₁0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg ht.1] at hmv
        exact hmv.trans (mul_le_mul_of_nonneg_left ht.2.le hCq_nn)
      have hub : ∀ᶠ t in 𝓝[<] T_max,
          |q₁ t| + |q₂ t| + |p₁ t| + |p₂ t| ≤ 2 * (C_q * T_max) + initialSeparation a + 2 * M := by
        filter_upwards [Ioo_mem_nhdsLT hT_max] with t ht
        have ht_co : t ∈ Ico 0 T_max := ⟨ht.1.le, ht.2⟩
        have hq₁_t := hq₁_bd t ht_co
        obtain ⟨hp₁_t, hp₂_t⟩ := hp_bd t ht_co
        have hq_diff : |q₂ t - q₁ t| ≤ initialSeparation a := by
          rw [abs_of_nonneg (hest t ht_co).1.1]; exact (hest t ht_co).1.2
        have hq₂_t : |q₂ t| ≤ C_q * T_max + initialSeparation a := by
          rw [show q₂ t = q₁ t + (q₂ t - q₁ t) by ring]
          linarith [abs_add_le (q₁ t) (q₂ t - q₁ t)]
        linarith
      obtain ⟨t, ht⟩ := (((tendsto_atTop.mp hblow
        (2 * (C_q * T_max) + initialSeparation a + 2 * M + 1)).and hub).and
        (Ioo_mem_nhdsLT hT_max)).exists
      linarith [ht.1.1, ht.1.2]
    obtain ⟨t₁, ht₁, hle₁⟩ := hex
    exact ⟨δ, T_max, t₁, q₁, q₂, p₁, p₂, hδ, hT_max, ht₁, hq₁0, hq₂0, hp₁0, hp₂0,
      hcq₁, hcq₂, hcp₁, hcp₂, hode, hle₁⟩

/-- For every `a ≠ 0` and `b ∈ ℝ`, the smooth ordered two-peakon ODE system initialized at
`(0, initialSeparation a, initialP1 a b, initialP2 a b)` admits a first collision time `T > 0`, a
uniform approach rate `ε > 0`, and a two-sided margin `δ > 0` such that `(q₁, q₂, p₁, p₂)` is
`C^∞` and solves `Papers.arxiv_2002_00399.IsOrderedTwoPeakonSol` on `(-δ, T + δ)`, maintains
`q₁ < q₂`, nonvanishing momenta, and `q₂' - q₁' < -ε` on `[0, T)`, and achieves `q₁ T = q₂ T` with
`p₁ T ≠ 0` and `p₂ T ≠ 0`. -/
theorem exists_orderedTwoPeakon_collision {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ∃ (T ε δ : ℝ) (q₁ q₂ p₁ p₂ : ℝ → ℝ),
      0 < T ∧ 0 < ε ∧ 0 < δ ∧
      q₁ 0 = 0 ∧ q₂ 0 = initialSeparation a ∧
      p₁ 0 = initialP1 a b ∧ p₂ 0 = initialP2 a b ∧
      ContDiffOn ℝ ∞ q₁ (Set.Ioo (-δ) (T + δ)) ∧
      ContDiffOn ℝ ∞ q₂ (Set.Ioo (-δ) (T + δ)) ∧
      ContDiffOn ℝ ∞ p₁ (Set.Ioo (-δ) (T + δ)) ∧
      ContDiffOn ℝ ∞ p₂ (Set.Ioo (-δ) (T + δ)) ∧
      IsOrderedTwoPeakonSol a b (Set.Ioo (-δ) (T + δ)) q₁ q₂ p₁ p₂ ∧
      (∀ t ∈ Set.Ico 0 T, q₁ t < q₂ t ∧ p₁ t ≠ 0 ∧ p₂ t ≠ 0 ∧
        HasDerivAt (fun u ↦ q₂ u - q₁ u) (deriv q₂ t - deriv q₁ t) t ∧
        deriv q₂ t - deriv q₁ t < -ε) ∧
      q₁ T = q₂ T ∧ p₁ T ≠ 0 ∧ p₂ T ≠ 0 := by
  obtain ⟨δ₀, T_hor, t₁, q₁, q₂, p₁, p₂, hδ₀, hT_hor, ht₁, hq₁0, hq₂0, hp₁0, hp₂0,
    hcq₁, hcq₂, hcp₁, hcp₂, hode, hle₁⟩ := exists_orderedTwoPeakon_crossing ha b
  have hsub_t₁ : Icc 0 t₁ ⊆ Ioo (-δ₀) T_hor :=
    fun _ hu ↦ ⟨by linarith [hu.1], hu.2.trans_lt ht₁.2⟩
  let B : Set ℝ := Icc 0 t₁ ∩ (fun t ↦ q₂ t - q₁ t) ⁻¹' Iic 0
  have hq_cont : ContinuousOn (fun t ↦ q₂ t - q₁ t) (Icc 0 t₁) :=
    (hcq₂.continuousOn.sub hcq₁.continuousOn).mono hsub_t₁
  have hB_closed : IsClosed B := hq_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hB_ne : B.Nonempty := ⟨t₁, ⟨ht₁.1.le, le_rfl⟩, sub_nonpos.mpr hle₁⟩
  have hB_bdd : BddBelow B := ⟨0, fun _ hu ↦ hu.1.1⟩
  let T := sInf B
  have hTB : T ∈ B := hB_closed.csInf_mem hB_ne hB_bdd
  have hT_pos : 0 < T := by
    refine lt_of_le_of_ne hTB.1.1 fun h0 ↦ ?_
    rw [← h0] at hTB
    have hμ_pos := initialSeparation_pos ha
    have hle0 : q₂ 0 - q₁ 0 ≤ 0 := hTB.2
    linarith [hq₁0, hq₂0]
  have hT_lt_hor : T < T_hor := hTB.1.2.trans_lt ht₁.2
  have hpos_co : ∀ t ∈ Ico 0 T, q₁ t < q₂ t := by
    intro t ht
    by_contra hle
    have htB : t ∈ B := ⟨⟨ht.1, ht.2.le.trans hTB.1.2⟩, sub_nonpos.mpr (not_lt.mp hle)⟩
    linarith [csInf_le hB_bdd htB, ht.2]
  have hqT_eq : q₁ T = q₂ T := by
    have hle : q₂ T - q₁ T ≤ 0 := hTB.2
    have hge : 0 ≤ q₂ T - q₁ T := by
      by_contra hlt
      replace hlt : q₂ T - q₁ T < 0 := not_le.mp hlt
      have hcont_T : ContinuousAt (fun t ↦ q₂ t - q₁ t) T := by
        obtain ⟨dq₁, dq₂, _, _⟩ := isOrderedTwoPeakonSol_iff.mp hode T ⟨by linarith, hT_lt_hor⟩
        exact (dq₂.sub dq₁).continuousAt
      obtain ⟨t, ht_neg, ht_ioo⟩ :=
        (((hcont_T.eventually (gt_mem_nhds hlt)).filter_mono nhdsWithin_le_nhds).and
          (Ioo_mem_nhdsLT hT_pos)).exists
      linarith [hpos_co t ⟨ht_ioo.1.le, ht_ioo.2⟩, ht_neg]
    linarith
  have hp_ne : ∀ t ∈ Ioo (-δ₀) T_hor, p₁ t ≠ 0 ∧ p₂ t ≠ 0 := by
    intro t ht
    obtain ⟨c₁, c₂, hc₁, hc₂, hp₁t, hp₂t⟩ :=
      isOrderedTwoPeakonSol_p_pos_factor hδ₀ hT_hor hode t ht
    rw [hp₁t, hp₂t, hp₁0, hp₂0]
    exact ⟨mul_ne_zero (initialP1_ne_zero a b) hc₁.ne',
      mul_ne_zero (initialP2_ne_zero a b) hc₂.ne'⟩
  let δ := min δ₀ (T_hor - T)
  have hδ : 0 < δ := lt_min hδ₀ (sub_pos.mpr hT_lt_hor)
  have hsub_δ : Ioo (-δ) (T + δ) ⊆ Ioo (-δ₀) T_hor := by
    intro t ht
    exact ⟨by linarith [min_le_left δ₀ (T_hor - T), ht.1],
      by linarith [min_le_right δ₀ (T_hor - T), ht.2]⟩
  let ε := 3 * |a|
  have hε : 0 < ε := mul_pos (by norm_num) (abs_pos.mpr ha)
  have hest := precollision_q_estimates ha hδ₀ hT_hor hT_lt_hor.le
    hq₁0 hq₂0 hp₁0 hp₂0 hode hpos_co
  obtain ⟨hp₁T, hp₂T⟩ := hp_ne T ⟨by linarith, hT_lt_hor⟩
  refine ⟨T, ε, δ, q₁, q₂, p₁, p₂, hT_pos, hε, hδ, hq₁0, hq₂0, hp₁0, hp₂0,
    hcq₁.mono hsub_δ, hcq₂.mono hsub_δ, hcp₁.mono hsub_δ, hcp₂.mono hsub_δ,
    hode.mono hsub_δ, fun t ht ↦ ?_, hqT_eq, hp₁T, hp₂T⟩
  obtain ⟨hp₁t, hp₂t⟩ := hp_ne t ⟨by linarith [ht.1], ht.2.trans hT_lt_hor⟩
  obtain ⟨_, hd_t, hvel_t, _⟩ := hest t ht
  have ha_abs : 0 < |a| := abs_pos.mpr ha
  exact ⟨hpos_co t ht, hp₁t, hp₂t, hd_t, by dsimp [ε]; linarith⟩

/-- For all `a ≠ 0` and `b ∈ ℝ`, there exist a finite horizon `T > 0`, a strict approach rate
`ε > 0`, and `C^∞` functions `q₁, q₂, p₁, p₂` on `[0, T]` with initial values
`(0, initialSeparation a, initialP1 a b, initialP2 a b)` solving
`Papers.arxiv_2002_00399.IsTwoPeakonODESol` on `[0, T)`, keeping `q₁ < q₂`, `p₁ ≠ 0`, `p₂ ≠ 0`, and
`q₂' - q₁' < -ε` on `[0, T)`, and reaching either peak collision `q₁ T = q₂ T` or momentum vanishing
`p₁ T = 0 ∨ p₂ T = 0` at `t = T`. -/
theorem exists_twoPeakon_collision_or_vanishing {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ∃ (T ε : ℝ) (q₁ q₂ p₁ p₂ : ℝ → ℝ),
      0 < T ∧ 0 < ε ∧
      q₁ 0 = 0 ∧ q₂ 0 = initialSeparation a ∧
      p₁ 0 = initialP1 a b ∧ p₂ 0 = initialP2 a b ∧
      ContDiffOn ℝ ∞ q₁ (Set.Icc 0 T) ∧ ContDiffOn ℝ ∞ q₂ (Set.Icc 0 T) ∧
      ContDiffOn ℝ ∞ p₁ (Set.Icc 0 T) ∧ ContDiffOn ℝ ∞ p₂ (Set.Icc 0 T) ∧
      IsTwoPeakonODESol a b (Set.Ico 0 T) q₁ q₂ p₁ p₂ ∧
      (∀ t ∈ Set.Ico 0 T, q₁ t < q₂ t ∧ p₁ t ≠ 0 ∧ p₂ t ≠ 0 ∧
        HasDerivAt (fun u ↦ q₂ u - q₁ u) (deriv q₂ t - deriv q₁ t) t ∧
        deriv q₂ t - deriv q₁ t < -ε) ∧
      (q₁ T = q₂ T ∨ p₁ T = 0 ∨ p₂ T = 0) := by
  obtain ⟨T, ε, δ, q₁, q₂, p₁, p₂, hT, hε, hδ, hq₁0, hq₂0, hp₁0, hp₂0,
    hcq₁, hcq₂, hcp₁, hcp₂, hode, hstrict, hqT, _, _⟩ := exists_orderedTwoPeakon_collision ha b
  have hsub_cc : Icc 0 T ⊆ Ioo (-δ) (T + δ) :=
    fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub_co : Ico 0 T ⊆ Ioo (-δ) (T + δ) := Ico_subset_Icc_self.trans hsub_cc
  refine ⟨T, ε, q₁, q₂, p₁, p₂, hT, hε, hq₁0, hq₂0, hp₁0, hp₂0,
    hcq₁.mono hsub_cc, hcq₂.mono hsub_cc, hcp₁.mono hsub_cc, hcp₂.mono hsub_cc,
    isTwoPeakonODESol_of_isOrderedTwoPeakonSol (hode.mono hsub_co) (fun t ht ↦ (hstrict t ht).1),
    hstrict, Or.inl hqT⟩

/-- Existence of a genuine initial two-peakon configuration (`q₁ 0 < q₂ 0`, `p₁ 0 ≠ 0`,
`p₂ 0 ≠ 0`) for every `a ≠ 0` and `b ∈ ℝ` whose smooth trajectory on `[0, T]` solves the `4 × 4`
two-peakon ODE system on `[0, T)` with uniform negative relative velocity `q₂' - q₁' < -ε < 0` up
to finite-time peak collision or momentum vanishing at `T > 0`. -/
theorem exists_initial_twoPeakon_collision_or_vanishing {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ∃ (T ε : ℝ) (q₁ q₂ p₁ p₂ : ℝ → ℝ),
      0 < T ∧ 0 < ε ∧
      q₁ 0 < q₂ 0 ∧ p₁ 0 ≠ 0 ∧ p₂ 0 ≠ 0 ∧
      ContDiffOn ℝ ∞ q₁ (Set.Icc 0 T) ∧ ContDiffOn ℝ ∞ q₂ (Set.Icc 0 T) ∧
      ContDiffOn ℝ ∞ p₁ (Set.Icc 0 T) ∧ ContDiffOn ℝ ∞ p₂ (Set.Icc 0 T) ∧
      IsTwoPeakonODESol a b (Set.Ico 0 T) q₁ q₂ p₁ p₂ ∧
      (∀ t ∈ Set.Ico 0 T, q₁ t < q₂ t ∧ p₁ t ≠ 0 ∧ p₂ t ≠ 0 ∧
        HasDerivAt (fun u ↦ q₂ u - q₁ u) (deriv q₂ t - deriv q₁ t) t ∧
        deriv q₂ t - deriv q₁ t < -ε) ∧
      (q₁ T = q₂ T ∨ p₁ T = 0 ∨ p₂ T = 0) := by
  obtain ⟨T, ε, q₁, q₂, p₁, p₂, hT, hε, hq₁0, hq₂0, hp₁0, hp₂0,
    hcq₁, hcq₂, hcp₁, hcp₂, hode, hstrict, hexit⟩ := exists_twoPeakon_collision_or_vanishing ha b
  refine ⟨T, ε, q₁, q₂, p₁, p₂, hT, hε, ?_, ?_, ?_,
    hcq₁, hcq₂, hcp₁, hcp₂, hode, hstrict, hexit⟩
  · rw [hq₁0, hq₂0]; exact initialSeparation_pos ha
  · rw [hp₁0]; exact initialP1_ne_zero a b
  · rw [hp₂0]; exact initialP2_ne_zero a b

/-- Non-classical soliton interaction for `a < 0` and `2 < b`: there exists a smooth two-peakon
trajectory on `[0, T]` (`0 < T`) in which a smaller positive peakon starts behind a larger positive
peakon (`0 < p₁ 0 < p₂ 0` and `q₁ 0 < q₂ 0`), `p₁` strictly decreases while remaining positive and
`p₂` strictly increases on `[0, T]`, and the smaller trailing peakon overtakes and collides with
the larger leading peakon (`q₁ T = q₂ T`) at finite time `T > 0`. -/
theorem exists_smaller_behind_larger_collision {a b : ℝ} (ha : a < 0) (hb : 2 < b) :
    ∃ (T ε : ℝ) (q₁ q₂ p₁ p₂ : ℝ → ℝ),
      0 < T ∧ 0 < ε ∧
      0 < p₁ 0 ∧ p₁ 0 < p₂ 0 ∧ q₁ 0 < q₂ 0 ∧
      ContDiffOn ℝ ∞ q₁ (Set.Icc 0 T) ∧ ContDiffOn ℝ ∞ q₂ (Set.Icc 0 T) ∧
      ContDiffOn ℝ ∞ p₁ (Set.Icc 0 T) ∧ ContDiffOn ℝ ∞ p₂ (Set.Icc 0 T) ∧
      IsTwoPeakonODESol a b (Set.Ico 0 T) q₁ q₂ p₁ p₂ ∧
      StrictAntiOn p₁ (Set.Icc 0 T) ∧ StrictMonoOn p₂ (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Ico 0 T, 0 < p₁ t ∧ p₁ t < p₂ t ∧ q₁ t < q₂ t ∧
        HasDerivAt (fun u ↦ q₂ u - q₁ u) (deriv q₂ t - deriv q₁ t) t ∧
        deriv q₂ t - deriv q₁ t < -ε) ∧
      q₁ T = q₂ T ∧ 0 < p₁ T ∧ p₁ T < p₂ T := by
  obtain ⟨T, ε, δ, q₁, q₂, p₁, p₂, hT, hε, hδ, hq₁0, hq₂0, hp₁0, hp₂0,
    hcq₁, hcq₂, hcp₁, hcp₂, hode, hstrict, hqT, _, _⟩ := exists_orderedTwoPeakon_collision ha.ne b
  have hna : ¬ 0 < a := not_lt.mpr ha.le
  have hp₁0_val : p₁ 0 = 1 := by rw [hp₁0, initialP1_def, ite_eq_right hna, ite_eq_left hb.le]
  have hp₂0_val : p₂ 0 = 2 := by rw [hp₂0, initialP2_def, ite_eq_right hna]
  have hode' := isOrderedTwoPeakonSol_iff.mp hode
  have hsub_cc : Icc 0 T ⊆ Ioo (-δ) (T + δ) :=
    fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub_co : Ico 0 T ⊆ Ioo (-δ) (T + δ) := Ico_subset_Icc_self.trans hsub_cc
  have hp_pos : ∀ t ∈ Ioo (-δ) (T + δ), 0 < p₁ t ∧ 0 < p₂ t := by
    intro t ht
    obtain ⟨c₁, c₂, hc₁, hc₂, hp₁t, hp₂t⟩ :=
      isOrderedTwoPeakonSol_p_pos_factor hδ (by linarith) hode t ht
    rw [hp₁t, hp₂t, hp₁0_val, hp₂0_val]
    exact ⟨by positivity, by positivity⟩
  have hanti_p₁ : StrictAntiOn p₁ (Icc 0 T) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 T) (hcp₁.continuousOn.mono hsub_cc)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hode' t (hsub_cc ⟨ht.1.le, ht.2.le⟩)).2.2.1.hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        obtain ⟨hp₁t, hp₂t⟩ := hp_pos t (hsub_cc ⟨ht.1.le, ht.2.le⟩)
        rw [orderedTwoPeakonP1RHS_def]
        have hpos_prod : 0 < p₁ t * p₂ t * Real.exp (-(q₂ t - q₁ t)) *
            (p₁ t + p₂ t * Real.exp (-(q₂ t - q₁ t))) := by positivity
        nlinarith)
  have hmono_p₂ : StrictMonoOn p₂ (Icc 0 T) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 T) (hcp₂.continuousOn.mono hsub_cc)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hode' t (hsub_cc ⟨ht.1.le, ht.2.le⟩)).2.2.2.hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        obtain ⟨hp₁t, hp₂t⟩ := hp_pos t (hsub_cc ⟨ht.1.le, ht.2.le⟩)
        rw [orderedTwoPeakonP2RHS_def]
        have hpos_prod : 0 < p₁ t * p₂ t * Real.exp (-(q₂ t - q₁ t)) *
            (p₁ t * Real.exp (-(q₂ t - q₁ t)) + p₂ t) := by positivity
        nlinarith)
  have hp_lt_cc : ∀ t ∈ Icc 0 T, p₁ t < p₂ t := by
    intro t ht
    have hp₁_le : p₁ t ≤ p₁ 0 := hanti_p₁.antitoneOn ⟨le_rfl, hT.le⟩ ht ht.1
    have hp₂_ge : p₂ 0 ≤ p₂ t := hmono_p₂.monotoneOn ⟨le_rfl, hT.le⟩ ht ht.1
    linarith [hp₁0_val, hp₂0_val]
  refine ⟨T, ε, q₁, q₂, p₁, p₂, hT, hε, ?_, ?_, ?_,
    hcq₁.mono hsub_cc, hcq₂.mono hsub_cc, hcp₁.mono hsub_cc, hcp₂.mono hsub_cc,
    isTwoPeakonODESol_of_isOrderedTwoPeakonSol (hode.mono hsub_co) (fun t ht ↦ (hstrict t ht).1),
    hanti_p₁, hmono_p₂, fun t ht ↦ ?_, hqT,
    (hp_pos T (hsub_cc ⟨hT.le, le_rfl⟩)).1, hp_lt_cc T ⟨hT.le, le_rfl⟩⟩
  · linarith [hp₁0_val]
  · linarith [hp₁0_val, hp₂0_val]
  · rw [hq₁0, hq₂0]; exact initialSeparation_pos ha.ne
  · obtain ⟨hqt, _, _, hd_t, hvel_t⟩ := hstrict t ht
    exact ⟨(hp_pos t (hsub_co ht)).1, hp_lt_cc t ⟨ht.1, ht.2.le⟩, hqt, hd_t, hvel_t⟩

end Papers.arxiv_2002_00399
