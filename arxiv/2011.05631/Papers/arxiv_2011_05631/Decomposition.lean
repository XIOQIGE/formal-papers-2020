module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Zhang, Yanhui Lv, "Supercloseness of
   finite element method on a Bakhvalov-type mesh for a singularly perturbed problem with two
   parameters", arXiv:2011.05631, https://arxiv.org/abs/2011.05631. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05631.Regularity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Derivative Bounds and Shishkin Decomposition of the Exact Solution

Parameter-uniform derivative bounds for the exact solution of the one-dimensional two-parameter
singularly perturbed convection-reaction-diffusion boundary value problem (Lemma 1) and the
resulting Shishkin solution decomposition `u = S + E₀ + E₁` (Eqs. (6)–(7)) constructed via Linß's
iterated-integration argument.

## Main declarations

- `solution_deriv_bounds`, `solution_iteratedDeriv_bounds`: Lemma 1, parameter-uniform bounds
  `|u^{(k)}(x)| ≤ C (1 + μ₀^k e^{-p μ₀ x} + μ₁^k e^{-p μ₁ (1 - x)})` for `0 ≤ k ≤ q`.
- `shishkin_decomposition_of_deriv_bounds`: abstract Linß (2001) decomposition of any `C^q([0, 1])`
  function satisfying the boundary-layer derivative estimates.
- `exists_shishkin_decomposition`, `exists_shishkin_decomposition_Ioo`: Shishkin decomposition
  `u = S + E₀ + E₁` (Eqs. (6)–(7)) for the exact classical solution.

## Source correspondence

Corresponds to Section 2.1 of Jin Zhang and Yanhui Lv,
*Supercloseness of finite element method on a Bakhvalov-type mesh for a singularly perturbed
problem with two parameters*, `arXiv:2011.05631` (Lemma 1, Eqs. (6)–(7)).
-/

public section

noncomputable section

namespace Papers.arxiv_2011_05631

open MeasureTheory Set Filter TopologicalSpace intervalIntegral

/-! ### Private Helpers: Characteristic Roots, Layer Parameters, and Exponential Decay -/

private theorem charRoot0_quad {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) {b c : ℝ → ℝ} {x : ℝ} (hc : 0 ≤ c x) :
    -ε₁ * (charRoot0 ε₁ ε₂ b c x) ^ 2 + ε₂ * b x * charRoot0 ε₁ ε₂ b c x + c x = 0 := by
  rw [charRoot0_def]; set d := Real.sqrt ((ε₂ * b x) ^ 2 + 4 * ε₁ * c x)
  have hsq : d ^ 2 = (ε₂ * b x) ^ 2 + 4 * ε₁ * c x := Real.sq_sqrt (by positivity)
  have hne : (2 * ε₁ : ℝ) ≠ 0 := by positivity
  field_simp; nlinarith

private theorem quad_factor_charRoot1 {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) {b c : ℝ → ℝ} {x t : ℝ}
    (hc : 0 ≤ c x) :
    ε₁ * t ^ 2 - ε₂ * b x * t - c x =
      ε₁ * (t - charRoot1 ε₁ ε₂ b c x) * (t - charRoot0 ε₁ ε₂ b c x) := by
  rw [charRoot0_def, charRoot1_def]; set d := Real.sqrt ((ε₂ * b x) ^ 2 + 4 * ε₁ * c x)
  have hsq : d ^ 2 = (ε₂ * b x) ^ 2 + 4 * ε₁ * c x := Real.sq_sqrt (by positivity)
  have hne : (2 * ε₁ : ℝ) ≠ 0 := by positivity
  field_simp; nlinarith

private theorem neg_charRoot0_eq_div {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) {b c : ℝ → ℝ} {x : ℝ}
    (hbx : 0 ≤ ε₂ * b x) (hc : 0 < c x) :
    -charRoot0 ε₁ ε₂ b c x =
      2 * c x / (ε₂ * b x + Real.sqrt ((ε₂ * b x) ^ 2 + 4 * ε₁ * c x)) := by
  rw [charRoot0_def]; set d := Real.sqrt ((ε₂ * b x) ^ 2 + 4 * ε₁ * c x)
  have hdisc : 0 < (ε₂ * b x) ^ 2 + 4 * ε₁ * c x := by positivity
  have hsq : d ^ 2 = (ε₂ * b x) ^ 2 + 4 * ε₁ * c x := Real.sq_sqrt hdisc.le
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hdisc
  have hne1 : (2 * ε₁ : ℝ) ≠ 0 := by positivity
  have hne2 : ε₂ * b x + d ≠ 0 := by positivity
  field_simp; nlinarith

private theorem charRoot0_neg {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) {b c : ℝ → ℝ} {x : ℝ}
    (hbx : 0 ≤ ε₂ * b x) (hc : 0 < c x) : charRoot0 ε₁ ε₂ b c x < 0 := by
  have hdisc : 0 < (ε₂ * b x) ^ 2 + 4 * ε₁ * c x := by positivity
  linarith [show 0 < -charRoot0 ε₁ ε₂ b c x by rw [neg_charRoot0_eq_div hε₁ hbx hc]; positivity]

private theorem charRoot1_pos {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) {b c : ℝ → ℝ} {x : ℝ}
    (hbx : 0 ≤ ε₂ * b x) (hc : 0 < c x) : 0 < charRoot1 ε₁ ε₂ b c x := by
  rw [charRoot1_def]; have hdisc : 0 < (ε₂ * b x) ^ 2 + 4 * ε₁ * c x := by positivity
  positivity

private theorem mu0_attained {ε₁ ε₂ : ℝ} {b c : ℝ → ℝ}
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1)) :
    ∃ x₀ ∈ Icc (0 : ℝ) 1, mu0 ε₁ ε₂ b c = -charRoot0 ε₁ ε₂ b c x₀ ∧
      ∀ x ∈ Icc (0 : ℝ) 1, mu0 ε₁ ε₂ b c ≤ -charRoot0 ε₁ ε₂ b c x := by
  have hcont : ContinuousOn (charRoot0 ε₁ ε₂ b c) (Icc (0 : ℝ) 1) := by
    rw [show charRoot0 ε₁ ε₂ b c = fun x ↦
      (ε₂ * b x - Real.sqrt ((ε₂ * b x) ^ 2 + 4 * ε₁ * c x)) / (2 * ε₁) from
      funext (charRoot0_def ε₁ ε₂ b c)]
    exact ((continuousOn_const.mul hb).sub
      ((((continuousOn_const.mul hb).pow 2).add (continuousOn_const.mul hc)).sqrt)).div_const _
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hcont
  have hgr : IsGreatest (charRoot0 ε₁ ε₂ b c '' Icc (0 : ℝ) 1) (charRoot0 ε₁ ε₂ b c x₀) :=
    ⟨⟨x₀, hx₀, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hmax hx⟩
  exact ⟨x₀, hx₀, by rw [mu0_def, hgr.csSup_eq], fun x hx ↦ by
    rw [mu0_def, hgr.csSup_eq]; exact neg_le_neg (hmax hx)⟩

private theorem mu1_attained {ε₁ ε₂ : ℝ} {b c : ℝ → ℝ}
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1)) :
    ∃ x₁ ∈ Icc (0 : ℝ) 1, mu1 ε₁ ε₂ b c = charRoot1 ε₁ ε₂ b c x₁ ∧
      ∀ x ∈ Icc (0 : ℝ) 1, mu1 ε₁ ε₂ b c ≤ charRoot1 ε₁ ε₂ b c x := by
  have hcont : ContinuousOn (charRoot1 ε₁ ε₂ b c) (Icc (0 : ℝ) 1) := by
    rw [show charRoot1 ε₁ ε₂ b c = fun x ↦
      (ε₂ * b x + Real.sqrt ((ε₂ * b x) ^ 2 + 4 * ε₁ * c x)) / (2 * ε₁) from
      funext (charRoot1_def ε₁ ε₂ b c)]
    exact ((continuousOn_const.mul hb).add
      ((((continuousOn_const.mul hb).pow 2).add (continuousOn_const.mul hc)).sqrt)).div_const _
  obtain ⟨x₁, hx₁, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hcont
  have hle : IsLeast (charRoot1 ε₁ ε₂ b c '' Icc (0 : ℝ) 1) (charRoot1 ε₁ ε₂ b c x₁) :=
    ⟨⟨x₁, hx₁, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hmin hx⟩
  exact ⟨x₁, hx₁, by rw [mu1_def, hle.csInf_eq], fun x hx ↦ by
    rw [mu1_def, hle.csInf_eq]; exact hmin hx⟩

private theorem mu0_pos {ε₁ ε₂ lam β : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hlam : 0 < lam)
    (hβ : 0 < β) {b c : ℝ → ℝ} (hb : ContinuousOn b (Icc (0 : ℝ) 1))
    (hc : ContinuousOn c (Icc (0 : ℝ) 1)) (hb_ge : ∀ x ∈ Icc (0 : ℝ) 1, lam ≤ b x)
    (hc_ge : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ c x) : 0 < mu0 ε₁ ε₂ b c := by
  obtain ⟨x₀, hx₀, heq, -⟩ := mu0_attained (ε₁ := ε₁) (ε₂ := ε₂) hb hc
  rw [heq]; linarith [charRoot0_neg hε₁ (mul_nonneg hε₂.le (hlam.le.trans (hb_ge x₀ hx₀)))
    (lt_of_lt_of_le hβ (hc_ge x₀ hx₀))]

private theorem mu1_pos {ε₁ ε₂ lam β : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hlam : 0 < lam)
    (hβ : 0 < β) {b c : ℝ → ℝ} (hb : ContinuousOn b (Icc (0 : ℝ) 1))
    (hc : ContinuousOn c (Icc (0 : ℝ) 1)) (hb_ge : ∀ x ∈ Icc (0 : ℝ) 1, lam ≤ b x)
    (hc_ge : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ c x) : 0 < mu1 ε₁ ε₂ b c := by
  obtain ⟨x₁, hx₁, heq, -⟩ := mu1_attained (ε₁ := ε₁) (ε₂ := ε₂) hb hc
  rw [heq]; exact charRoot1_pos hε₁ (mul_nonneg hε₂.le (hlam.le.trans (hb_ge x₁ hx₁)))
    (lt_of_lt_of_le hβ (hc_ge x₁ hx₁))

private theorem mu0_quad_le {ε₁ ε₂ lam β : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hlam : 0 < lam)
    (hβ : 0 < β) {b c : ℝ → ℝ} (hb : ContinuousOn b (Icc (0 : ℝ) 1))
    (hc : ContinuousOn c (Icc (0 : ℝ) 1)) (hb_ge : ∀ x ∈ Icc (0 : ℝ) 1, lam ≤ b x)
    (hc_ge : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ c x) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ε₁ * (mu0 ε₁ ε₂ b c) ^ 2 + ε₂ * b x * mu0 ε₁ ε₂ b c ≤ c x := by
  obtain ⟨_, _, _, hle⟩ := mu0_attained (ε₁ := ε₁) (ε₂ := ε₂) hb hc
  have hμ₀ := mu0_pos hε₁ hε₂ hlam hβ hb hc hb_ge hc_ge; have hr₀ := hle x hx
  have hq := charRoot0_quad hε₁ (b := b) (c := c) (ε₂ := ε₂) (x := x) (hβ.le.trans (hc_ge x hx))
  have hbx : 0 ≤ ε₂ * b x := mul_nonneg hε₂.le (hlam.le.trans (hb_ge x hx))
  have hsq : (mu0 ε₁ ε₂ b c) ^ 2 ≤ (-charRoot0 ε₁ ε₂ b c x) ^ 2 := by nlinarith
  nlinarith

private theorem mu1_quad_le {ε₁ ε₂ lam β : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hlam : 0 < lam)
    (hβ : 0 < β) {b c : ℝ → ℝ} (hb : ContinuousOn b (Icc (0 : ℝ) 1))
    (hc : ContinuousOn c (Icc (0 : ℝ) 1)) (hb_ge : ∀ x ∈ Icc (0 : ℝ) 1, lam ≤ b x)
    (hc_ge : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ c x) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ε₁ * (mu1 ε₁ ε₂ b c) ^ 2 ≤ ε₂ * b x * mu1 ε₁ ε₂ b c + c x := by
  obtain ⟨_, _, _, hle⟩ := mu1_attained (ε₁ := ε₁) (ε₂ := ε₂) hb hc
  have hμ₁ := mu1_pos hε₁ hε₂ hlam hβ hb hc hb_ge hc_ge
  have hfac := quad_factor_charRoot1 hε₁ (b := b) (c := c) (ε₂ := ε₂) (x := x)
    (t := mu1 ε₁ ε₂ b c) (hβ.le.trans (hc_ge x hx))
  have hg₀ := charRoot0_neg hε₁ (mul_nonneg hε₂.le (hlam.le.trans (hb_ge x hx)))
    (lt_of_lt_of_le hβ (hc_ge x hx))
  linarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hε₁.le
    (sub_nonpos.mpr (hle x hx))) (show 0 ≤ mu1 ε₁ ε₂ b c - charRoot0 ε₁ ε₂ b c x by linarith)]

private theorem mu0_step_bound {ε₁ ε₂ lam β B : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hlam : 0 < lam)
    (hβ : 0 < β) {b c : ℝ → ℝ} (hb : ContinuousOn b (Icc (0 : ℝ) 1))
    (hc : ContinuousOn c (Icc (0 : ℝ) 1)) (hb_ge : ∀ x ∈ Icc (0 : ℝ) 1, lam ≤ b x)
    (hb_le : ∀ x ∈ Icc (0 : ℝ) 1, b x ≤ B) (hc_ge : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ c x) :
    min (min (1 / 2 : ℝ) (mu0 ε₁ ε₂ b c)⁻¹ / ε₁) (1 / (ε₂ * lam)) ≤
      (2 * B / (lam * β)) * mu0 ε₁ ε₂ b c := by
  obtain ⟨x₀, hx₀, heq, -⟩ := mu0_attained (ε₁ := ε₁) (ε₂ := ε₂) hb hc
  have hμ₀ := mu0_pos hε₁ hε₂ hlam hβ hb hc hb_ge hc_ge
  have hq := charRoot0_quad hε₁ (b := b) (c := c) (ε₂ := ε₂) (x := x₀) (hβ.le.trans (hc_ge x₀ hx₀))
  have hsum : ε₁ * (mu0 ε₁ ε₂ b c) ^ 2 + ε₂ * b x₀ * mu0 ε₁ ε₂ b c = c x₀ := by rw [heq]; linarith
  have hB : lam ≤ B := (hb_ge x₀ hx₀).trans (hb_le x₀ hx₀)
  rcases show β / 2 ≤ ε₁ * (mu0 ε₁ ε₂ b c) ^ 2 ∨ β / 2 ≤ ε₂ * b x₀ * mu0 ε₁ ε₂ b c by
      by_contra h; push Not at h; linarith [hc_ge x₀ hx₀] with h1 | h2
  · refine (min_le_left _ _).trans ((div_le_div_of_nonneg_right (min_le_right _ _) hε₁.le).trans ?_)
    rw [← one_div, div_div, div_le_iff₀ (by positivity)]
    have hB1 : 1 ≤ B / lam := (one_le_div hlam).mpr hB
    have h2β : 1 ≤ (2 / β) * (ε₁ * (mu0 ε₁ ε₂ b c) ^ 2) := by
      rw [div_mul_eq_mul_div, one_le_div hβ]; linarith
    rw [show 2 * B / (lam * β) * mu0 ε₁ ε₂ b c * (mu0 ε₁ ε₂ b c * ε₁) =
        (B / lam) * ((2 / β) * (ε₁ * (mu0 ε₁ ε₂ b c) ^ 2)) by field_simp]; nlinarith
  · refine (min_le_right _ _).trans ?_; rw [div_le_iff₀ (by positivity)]
    have h2' : β / 2 ≤ ε₂ * B * mu0 ε₁ ε₂ b c := h2.trans (by gcongr; exact hb_le x₀ hx₀)
    have hne : lam * β ≠ 0 := by positivity
    calc (1 : ℝ) = (2 / β) * (β / 2) := by field_simp
      _ ≤ (2 / β) * (ε₂ * B * mu0 ε₁ ε₂ b c) := by gcongr
      _ = 2 * B / (lam * β) * mu0 ε₁ ε₂ b c * (ε₂ * lam) := by field_simp

private theorem mu1_eps1_bounds {ε₁ ε₂ lam β : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hlam : 0 < lam)
    (hβ : 0 < β) {b c : ℝ → ℝ} (hb : ContinuousOn b (Icc (0 : ℝ) 1))
    (hc : ContinuousOn c (Icc (0 : ℝ) 1)) (hb_ge : ∀ x ∈ Icc (0 : ℝ) 1, lam ≤ b x)
    (hc_ge : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ c x) :
    ε₂ * lam ≤ ε₁ * mu1 ε₁ ε₂ b c ∧ β ≤ ε₁ * (mu1 ε₁ ε₂ b c) ^ 2 := by
  obtain ⟨x₁, hx₁, heq, -⟩ := mu1_attained (ε₁ := ε₁) (ε₂ := ε₂) hb hc
  have hμ₁ := mu1_pos hε₁ hε₂ hlam hβ hb hc hb_ge hc_ge
  have hbx : 0 ≤ ε₂ * b x₁ := mul_nonneg hε₂.le (hlam.le.trans (hb_ge x₁ hx₁))
  have hcx0 : 0 ≤ c x₁ := hβ.le.trans (hc_ge x₁ hx₁)
  constructor
  · rw [heq, charRoot1_def]
    have hrt : ε₂ * b x₁ ≤ Real.sqrt ((ε₂ * b x₁) ^ 2 + 4 * ε₁ * c x₁) := by
      nth_rw 1 [← Real.sqrt_sq hbx]; exact Real.sqrt_le_sqrt (by nlinarith)
    rw [show ε₁ * ((ε₂ * b x₁ + Real.sqrt ((ε₂ * b x₁) ^ 2 + 4 * ε₁ * c x₁)) / (2 * ε₁)) =
        (ε₂ * b x₁ + Real.sqrt ((ε₂ * b x₁) ^ 2 + 4 * ε₁ * c x₁)) / 2 by field_simp]
    nlinarith [hb_ge x₁ hx₁]
  · have hq := quad_factor_charRoot1 hε₁ (b := b) (c := c) (ε₂ := ε₂) (x := x₁)
      (t := charRoot1 ε₁ ε₂ b c x₁) hcx0
    rw [sub_self, mul_zero, zero_mul, ← heq] at hq; nlinarith [hc_ge x₁ hx₁]

private theorem charRoot_ratio_bounds {ε₁ ε₂ lam β B Cc : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hlam : 0 < lam) (hβ : 0 < β) {b c : ℝ → ℝ} (hb : ContinuousOn b (Icc (0 : ℝ) 1))
    (hc : ContinuousOn c (Icc (0 : ℝ) 1)) (hb_ge : ∀ x ∈ Icc (0 : ℝ) 1, lam ≤ b x)
    (hb_le : ∀ x ∈ Icc (0 : ℝ) 1, b x ≤ B) (hc_ge : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ c x)
    (hc_le : ∀ x ∈ Icc (0 : ℝ) 1, c x ≤ Cc) :
    let K := max (B / lam) (Cc / β)
    (∀ x ∈ Icc (0 : ℝ) 1, -charRoot0 ε₁ ε₂ b c x ≤ (Cc / β) * K * mu0 ε₁ ε₂ b c) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, charRoot1 ε₁ ε₂ b c x ≤ K * mu1 ε₁ ε₂ b c) := by
  intro K
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hB : lam ≤ B := (hb_ge 0 h0m).trans (hb_le 0 h0m)
  have hCc : β ≤ Cc := (hc_ge 0 h0m).trans (hc_le 0 h0m)
  have hK1 : 1 ≤ K := le_trans ((one_le_div hlam).mpr hB) (le_max_left _ _)
  have hCc_pos : 0 < Cc := hβ.trans_le hCc
  have hdenom : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ε₂ * b x + Real.sqrt ((ε₂ * b x) ^ 2 + 4 * ε₁ * c x) ≤
        K * (ε₂ * b y + Real.sqrt ((ε₂ * b y) ^ 2 + 4 * ε₁ * c y)) := fun x hx y hy ↦ by
    have hbx : b x ≤ K * b y := by
      have h1 : b x ≤ (B / lam) * b y :=
        (hb_le x hx).trans (by rw [div_mul_eq_mul_div, le_div_iff₀ hlam]; nlinarith [hb_ge y hy])
      nlinarith [le_max_left (B / lam) (Cc / β), hb_ge y hy]
    have hcx : c x ≤ K ^ 2 * c y := by
      have h1 : c x ≤ (Cc / β) * c y :=
        (hc_le x hx).trans (by rw [div_mul_eq_mul_div, le_div_iff₀ hβ]; nlinarith [hc_ge y hy])
      have : K ≤ K ^ 2 := by nlinarith
      nlinarith [le_max_right (B / lam) (Cc / β), hc_ge y hy]
    have hrt : Real.sqrt ((ε₂ * b x) ^ 2 + 4 * ε₁ * c x) ≤
        K * Real.sqrt ((ε₂ * b y) ^ 2 + 4 * ε₁ * c y) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ K), ← Real.sqrt_mul (sq_nonneg K)]
      apply Real.sqrt_le_sqrt
      have hnn : 0 ≤ ε₂ * b x := mul_nonneg hε₂.le (hlam.le.trans (hb_ge x hx))
      have : ε₂ * b x ≤ K * (ε₂ * b y) := by nlinarith
      have : (ε₂ * b x) ^ 2 ≤ K ^ 2 * (ε₂ * b y) ^ 2 := by nlinarith
      nlinarith
    nlinarith
  constructor
  · obtain ⟨x₀, hx₀, heq, -⟩ := mu0_attained (ε₁ := ε₁) (ε₂ := ε₂) hb hc
    intro x hx
    have hcx0 : 0 < c x₀ := lt_of_lt_of_le hβ (hc_ge x₀ hx₀)
    have hcx' : 0 < c x := lt_of_lt_of_le hβ (hc_ge x hx)
    have hbx0 : 0 ≤ ε₂ * b x₀ := mul_nonneg hε₂.le (hlam.le.trans (hb_ge x₀ hx₀))
    have hbx' : 0 ≤ ε₂ * b x := mul_nonneg hε₂.le (hlam.le.trans (hb_ge x hx))
    rw [heq, neg_charRoot0_eq_div hε₁ hbx' hcx', neg_charRoot0_eq_div hε₁ hbx0 hcx0,
      mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hcx_le : c x ≤ (Cc / β) * c x₀ :=
      (hc_le x hx).trans (by rw [div_mul_eq_mul_div, le_div_iff₀ hβ]; nlinarith [hc_ge x₀ hx₀])
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hcx_le zero_le_two) (hdenom x₀ hx₀ x hx)
      (by positivity) (by positivity)).trans_eq (by ring)
  · obtain ⟨x₁, hx₁, heq, -⟩ := mu1_attained (ε₁ := ε₁) (ε₂ := ε₂) hb hc
    intro x hx; rw [heq, charRoot1_def, charRoot1_def, mul_div_assoc']
    exact div_le_div_of_nonneg_right (hdenom x hx x₁ hx₁) (by positivity)

private theorem pow_mul_exp_half_le {p t : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (ht : 0 ≤ t)
    {j q : ℕ} (hj : j ≤ q) :
    t ^ j * Real.exp (-(p / 2) * t) ≤ (q.factorial : ℝ) / (p / 2) ^ q := by
  have hp2 : 0 < p / 2 := half_pos hp.1
  have h1 := Real.pow_div_factorial_le_exp (x := (p / 2) * t) (mul_nonneg hp2.le ht) j
  rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos j))] at h1
  have h2 : t ^ j * Real.exp (-(p / 2) * t) ≤ (j.factorial : ℝ) / (p / 2) ^ j := by
    rw [le_div_iff₀ (pow_pos hp2 j), neg_mul, Real.exp_neg]
    have h3 : (p / 2) ^ j * t ^ j * (Real.exp ((p / 2) * t))⁻¹ ≤ (j.factorial : ℝ) := by
      rw [mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
    linarith
  exact h2.trans (div_le_div₀ (by positivity) (Nat.cast_le.mpr (Nat.factorial_le hj))
    (pow_pos hp2 q) (pow_le_pow_of_le_one hp2.le (by linarith [hp.2]) hj))

private theorem pow_mul_exp_le_one_add {μ s : ℝ} (hμ : 0 < μ) (hs : 0 ≤ s) {j k : ℕ}
    (hjk : j ≤ k) : μ ^ j * Real.exp (-s) ≤ 1 + μ ^ k * Real.exp (-s) := by
  rcases le_or_gt μ 1 with hle | hgt
  · have h1 : μ ^ j ≤ 1 := pow_le_one₀ hμ.le hle
    have h2 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.exp_pos (-s), pow_nonneg hμ.le k]
  · nlinarith [pow_le_pow_right₀ hgt.le hjk, Real.exp_pos (-s)]

/-! ### Private Helpers: Boundary Derivative Bounds (`k = 1` and `k ≥ 2`) -/

private theorem boundary_deriv1_bounds {b c f : ℝ → ℝ}
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    (hb_ge : ∀ x ∈ Icc (0 : ℝ) 1, lam ≤ b x) (hc_ge : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ c x) :
    ∃ C > 0, ∀ {ε₁ ε₂ : ℝ} {u : ℝ → ℝ}, 0 < ε₁ → 0 < ε₂ →
      IsClassicalSolution ε₁ ε₂ b c f u →
      |derivWithin u (Icc (0 : ℝ) 1) 0| ≤ C * mu0 ε₁ ε₂ b c ∧
      |derivWithin u (Icc (0 : ℝ) 1) 1| ≤ C * mu1 ε₁ ε₂ b c := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  obtain ⟨Cc, hCc⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hB' : ∀ x ∈ Icc (0 : ℝ) 1, b x ≤ B := fun x hx ↦ (le_abs_self _).trans (hB x hx)
  have hCc' : ∀ x ∈ Icc (0 : ℝ) 1, c x ≤ Cc := fun x hx ↦ (le_abs_self _).trans (hCc x hx)
  have hMf' : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ max Mf 0 := fun x hx ↦ (hMf x hx).trans (le_max_left _ _)
  let K := max (B / lam) (Cc / β); let M₀ := max Mf 0 / β
  have hM₀_nn : 0 ≤ M₀ := div_nonneg (le_max_right _ _) hβ.le
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hK1 : 1 ≤ K := le_trans ((one_le_div hlam).mpr ((hb_ge 0 h0m).trans (hB' 0 h0m)))
    (le_max_left _ _)
  have hCcβ : 1 ≤ Cc / β := (one_le_div hβ).mpr ((hc_ge 0 h0m).trans (hCc' 0 h0m))
  refine ⟨max 1 (M₀ * (Cc / β) * K), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun {ε₁ ε₂ u} hε₁ hε₂ hu ↦ ?_⟩
  have hu' := (isClassicalSolution_iff ..).mp hu
  obtain ⟨hR0, hR1⟩ := charRoot_ratio_bounds hε₁ hε₂ hlam hβ hb hc hb_ge hB' hc_ge hCc'
  have hμ₀ := mu0_pos hε₁ hε₂ hlam hβ hb hc hb_ge hc_ge
  have hμ₁ := mu1_pos hε₁ hε₂ hlam hβ hb hc hb_ge hc_ge
  set Λ₀ := (Cc / β) * K * mu0 ε₁ ε₂ b c; set Λ₁ := K * mu1 ε₁ ε₂ b c
  have hΛ₀_pos : 0 < Λ₀ := by positivity
  have hΛ₁_pos : 0 < Λ₁ := by positivity
  have hMβ : max Mf 0 = M₀ * β := (div_mul_cancel₀ _ hβ.ne').symm
  have hbar_exp : ∀ {A B₀ : ℝ}, A * 0 + B₀ ≤ 0 → A * 1 + B₀ ≤ 0 →
      (∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ ε₁ * A ^ 2 - ε₂ * b x * A - c x) →
      ∀ x ∈ Icc (0 : ℝ) 1, |u x| ≤ M₀ * (1 - Real.exp (A * x + B₀)) := by
    intro A B₀ h0 h1 hquad
    have hd1 : ∀ y, deriv (fun t ↦ 1 - Real.exp (A * t + B₀)) y =
        -(A * Real.exp (A * y + B₀)) := fun y ↦ ((hasDerivAt_exp_affine A B₀ y).const_sub 1).deriv
    have hd2 : ∀ y, deriv (deriv (fun t ↦ 1 - Real.exp (A * t + B₀))) y =
        -(A ^ 2 * Real.exp (A * y + B₀)) := fun y ↦ by
      rw [show deriv (fun t ↦ 1 - Real.exp (A * t + B₀)) =
        fun t ↦ -(A * Real.exp (A * t + B₀)) from funext hd1,
        (((hasDerivAt_exp_affine A B₀ y).const_mul A).fun_neg).deriv]; ring
    refine barrier_comparison_abs hε₁ hu'.1 (Φ := fun t ↦ 1 - Real.exp (A * t + B₀)) (by fun_prop)
      (fun x hx ↦ lt_of_lt_of_le hβ (hc_ge x (Ioo_subset_Icc_self hx))) hu'.2.2.2
      (by rw [hu'.2.1, abs_zero]
          exact mul_nonneg hM₀_nn (sub_nonneg.mpr (Real.exp_le_one_iff.mpr h0)))
      (by rw [hu'.2.2.1, abs_zero]
          exact mul_nonneg hM₀_nn (sub_nonneg.mpr (Real.exp_le_one_iff.mpr h1))) fun x hx ↦ ?_
    rw [hd2 x, hd1 x]
    have hL : β ≤ -ε₁ * -(A ^ 2 * Real.exp (A * x + B₀)) +
        ε₂ * b x * -(A * Real.exp (A * x + B₀)) + c x * (1 - Real.exp (A * x + B₀)) := by
      nlinarith [hquad x hx, hc_ge x (Ioo_subset_Icc_self hx), Real.exp_pos (A * x + B₀)]
    nlinarith [hMf' x (Ioo_subset_Icc_self hx)]
  have hφ₀ : ∀ x ∈ Icc (0 : ℝ) 1, |u x| ≤ M₀ * (1 - Real.exp (-Λ₀ * x)) := fun x hx ↦ by
    simpa [add_zero] using hbar_exp (A := -Λ₀) (B₀ := 0) (by linarith) (by linarith) (fun y hy ↦ by
      have hyI := Ioo_subset_Icc_self hy
      have hq := charRoot0_quad hε₁ (b := b) (c := c) (ε₂ := ε₂) (x := y)
        (hβ.le.trans (hc_ge y hyI))
      have hge := hR0 y hyI
      have hr0 : 0 < -charRoot0 ε₁ ε₂ b c y := by
        linarith [charRoot0_neg hε₁ (mul_nonneg hε₂.le (hlam.le.trans (hb_ge y hyI)))
          (lt_of_lt_of_le hβ (hc_ge y hyI))]
      have hbx : 0 ≤ ε₂ * b y := mul_nonneg hε₂.le (hlam.le.trans (hb_ge y hyI))
      have hsq : (-charRoot0 ε₁ ε₂ b c y) ^ 2 ≤ Λ₀ ^ 2 := by nlinarith
      nlinarith) x hx
  have hφ₁ : ∀ x ∈ Icc (0 : ℝ) 1, |u x| ≤ M₀ * (1 - Real.exp (-Λ₁ * (1 - x))) := fun x hx ↦ by
    have h := hbar_exp (A := Λ₁) (B₀ := -Λ₁) (by linarith) (by linarith) (fun y hy ↦ by
      have hyI := Ioo_subset_Icc_self hy
      have hfac := quad_factor_charRoot1 hε₁ (b := b) (c := c) (ε₂ := ε₂) (x := y) (t := Λ₁)
        (hβ.le.trans (hc_ge y hyI))
      have hg0 := charRoot0_neg hε₁ (mul_nonneg hε₂.le (hlam.le.trans (hb_ge y hyI)))
        (lt_of_lt_of_le hβ (hc_ge y hyI))
      rw [hfac]; exact mul_nonneg (mul_nonneg hε₁.le (sub_nonneg.mpr (hR1 y hyI))) (by linarith))
      x hx
    rwa [show Λ₁ * x + -Λ₁ = -Λ₁ * (1 - x) by ring] at h
  constructor
  · have h0 := abs_derivWithin_zero_le_of_exp ((hu'.1.differentiableOn (by simp)) 0 h0m) hu'.2.1 hφ₀
    exact (show |derivWithin u (Icc (0 : ℝ) 1) 0| ≤ (M₀ * (Cc / β) * K) * mu0 ε₁ ε₂ b c by
      linarith).trans (by gcongr; exact le_max_right _ _)
  · have h1 := abs_derivWithin_one_le_of_exp
      ((hu'.1.differentiableOn (by simp)) 1 (right_mem_Icc.2 zero_le_one)) hu'.2.2.1 hφ₁
    have hK_le : M₀ * Λ₁ ≤ (M₀ * (Cc / β) * K) * mu1 ε₁ ε₂ b c := by
      have : 0 ≤ M₀ * K := by positivity
      have : M₀ * K ≤ M₀ * (Cc / β) * K := by nlinarith
      nlinarith
    exact (h1.trans hK_le).trans (by gcongr; exact le_max_right _ _)

private theorem boundary_deriv_ge2 {b c f : ℝ → ℝ} {q k : ℕ} (hq : 1 ≤ q) (hk2 : 2 ≤ k)
    (hkq : k ≤ q) (hb : ContDiffOn ℝ q b (Icc (0 : ℝ) 1))
    (hc : ContDiffOn ℝ q c (Icc (0 : ℝ) 1)) (hf : ContDiffOn ℝ q f (Icc (0 : ℝ) 1))
    {lam β p κ Cprev : ℝ} (hlam : 0 < lam) (hβ : 0 < β) (hCp : 0 < Cprev)
    (hb_ge : ∀ x ∈ Icc (0 : ℝ) 1, lam ≤ b x) (hc_ge : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ c x)
    (hp : p ∈ Ioo (0 : ℝ) 1) (hκ : κ ∈ Ioo (0 : ℝ) 1) :
    ∃ Cbnd > 0, ∀ {ε₁ ε₂ : ℝ} {u : ℝ → ℝ}, 0 < ε₁ → 0 < ε₂ →
      (q : ℝ) * supNormOn (deriv b) * ε₂ ≤ κ * (1 - p) →
      IsClassicalSolution ε₁ ε₂ b c f u →
      (∀ j < k, ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin j u (Icc (0 : ℝ) 1) x| ≤
        Cprev * (1 + (mu0 ε₁ ε₂ b c) ^ j * Real.exp (-p * mu0 ε₁ ε₂ b c * x) +
          (mu1 ε₁ ε₂ b c) ^ j * Real.exp (-p * mu1 ε₁ ε₂ b c * (1 - x)))) →
      |iteratedDerivWithin k u (Icc (0 : ℝ) 1) 0| ≤ Cbnd * (1 + (mu0 ε₁ ε₂ b c) ^ k) ∧
      |iteratedDerivWithin k u (Icc (0 : ℝ) 1) 1| ≤ Cbnd * (1 + (mu1 ε₁ ε₂ b c) ^ k) := by
  have hp0 : 0 < p := hp.1
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hb.continuousOn
  have hB' : ∀ x ∈ Icc (0 : ℝ) 1, b x ≤ B := fun x hx ↦ (le_abs_self _).trans (hB x hx)
  have hB_pos : 0 < B := hlam.trans_le ((hb_ge 0 (left_mem_Icc.2 zero_le_one)).trans
    (hB' 0 (left_mem_Icc.2 zero_le_one)))
  obtain ⟨Cb, hCb_nn, hCb⟩ := eps2_mul_iteratedDerivWithin_b_bound hq hb hp hκ
  obtain ⟨Mc, hMc_nn, hMc⟩ := exists_all_deriv_bound hc
  obtain ⟨Mf, hMf_nn, hMf⟩ := exists_all_deriv_bound hf
  set m := k - 1; have hm_eq : m + 1 = k := by omega
  have hmq : m ≤ q := by omega
  let Kexp : ℝ := (q.factorial : ℝ) / (p / 2) ^ q; have hKexp_nn : 0 ≤ Kexp := by positivity
  let Kv : ℝ := Cprev * (2 + Kexp); have hKv_nn : 0 ≤ Kv := by positivity
  let Wsum : ℝ := ((Finset.range m).sum fun i ↦ (m.choose (i + 1) : ℝ) * Cb) +
    ((Finset.range (m + 1)).sum fun i ↦ (m.choose i : ℝ) * Mc)
  have hWsum_nn : 0 ≤ Wsum := add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity)
  let Cgt : ℝ := Mf + Wsum * Kv; have hCgt_nn : 0 ≤ Cgt := by positivity
  let C0 : ℝ := 12 * Kv + 2 * Cgt * (2 * B / (lam * β))
  let C1 : ℝ := Real.exp (B / lam) * (12 * Kv + 2 * Cgt / β)
  refine ⟨max 1 (max C0 C1), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun {ε₁ ε₂ u} hε₁ hε₂ hε₂_le hu hprev ↦ ?_⟩
  have hμ₀ := mu0_pos hε₁ hε₂ hlam hβ hb.continuousOn hc.continuousOn hb_ge hc_ge
  have hμ₁ := mu1_pos hε₁ hε₂ hlam hβ hb.continuousOn hc.continuousOn hb_ge hc_ge
  have hu_cd := classicalSolution_contDiffOn_add_two hε₁ hb hc hf hu
  obtain ⟨gtil, hgtil_cont, hgtil_ode, hgtil_bd⟩ := gtil_ode_setup hε₁ hmq hb hc hf hu
    hCb_nn hMc_nn hMf_nn (hCb hε₂ hε₂_le) hMc hMf
  have hv_cd : ContDiffOn ℝ 1 (iteratedDerivWithin m u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    (iteratedDerivWithin_Icc_contDiffOn hu_cd (by omega : m ≤ q + 2)).of_le
      (by exact_mod_cast (by omega : 1 ≤ q + 2 - m))
  have hw_cd : ContDiffOn ℝ 1 (iteratedDerivWithin k u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    (iteratedDerivWithin_Icc_contDiffOn hu_cd (by omega : k ≤ q + 2)).of_le
      (by exact_mod_cast (by omega : 1 ≤ q + 2 - k))
  have hhalf_prev : ∀ {μA μB x : ℝ} (sA sB : ℝ), 0 < μA → 0 < μB → 0 ≤ sA → 1 / 2 ≤ sB →
      (∀ j ≤ m, |iteratedDerivWithin j u (Icc (0 : ℝ) 1) x| ≤
        Cprev * (1 + μA ^ j * Real.exp (-p * μA * sA) + μB ^ j * Real.exp (-p * μB * sB))) →
      ∀ j ≤ m, |iteratedDerivWithin j u (Icc (0 : ℝ) 1) x| ≤ Kv * (1 + μA ^ m) := by
    intro μA μB x sA sB hμA hμB hsA hsB hbd j hj
    have heA : Real.exp (-p * μA * sA) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [show 0 ≤ p * μA * sA by positivity])
    have heB : μB ^ j * Real.exp (-p * μB * sB) ≤ Kexp :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        nlinarith [show 0 ≤ p * μB by positivity])) (pow_nonneg hμB.le j)).trans
          (pow_mul_exp_half_le hp hμB.le (by omega))
    have hpA : μA ^ j * Real.exp (-p * μA * sA) ≤ 1 + μA ^ m :=
      (mul_le_of_le_one_right (pow_nonneg hμA.le j) heA).trans
        (pow_le_one_add_pow hμA.le (by omega))
    have hsum : 1 + μA ^ j * Real.exp (-p * μA * sA) + μB ^ j * Real.exp (-p * μB * sB) ≤
        (2 + Kexp) * (1 + μA ^ m) := by nlinarith [pow_nonneg hμA.le m]
    exact (hbd j hj).trans
      (by simpa only [Kv, mul_assoc] using mul_le_mul_of_nonneg_left hsum hCp.le)
  have hleft_prev : ∀ j ≤ m, ∀ x ∈ Icc (0 : ℝ) (1 / 2),
      |iteratedDerivWithin j u (Icc (0 : ℝ) 1) x| ≤ Kv * (1 + (mu0 ε₁ ε₂ b c) ^ m) :=
    fun j hj x hx ↦ hhalf_prev x (1 - x) hμ₀ hμ₁ hx.1 (by linarith [hx.2])
      (fun i hi ↦ hprev i (by omega) x ⟨hx.1, hx.2.trans (by norm_num)⟩) j hj
  have hright_prev : ∀ j ≤ m, ∀ x ∈ Icc (1 / 2 : ℝ) 1,
      |iteratedDerivWithin j u (Icc (0 : ℝ) 1) x| ≤ Kv * (1 + (mu1 ε₁ ε₂ b c) ^ m) :=
    fun j hj x hx ↦ hhalf_prev (1 - x) x hμ₁ hμ₀ (by linarith [hx.2]) hx.1 (fun i hi ↦ by
      have := hprev i (by omega) x ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hx.1, hx.2⟩
      linarith) j hj
  have hmul_pow : ∀ {μ : ℝ}, 0 ≤ μ → (1 + μ ^ m) * μ ≤ 2 * (1 + μ ^ k) := fun {μ} hμ ↦ by
    have hp1 := pow_le_one_add_pow hμ (j := 1) (k := k) (by omega); rw [pow_one] at hp1
    have hpk : μ ^ m * μ = μ ^ k := by rw [← pow_succ, hm_eq]
    nlinarith
  have hint_b : IntervalIntegrable b volume 0 1 :=
    hb.continuousOn.intervalIntegrable_of_Icc zero_le_one
  have hendpoint_ode : ∀ {a z μ ME KI : ℝ}, a ∈ Icc (0 : ℝ) 1 → z ∈ Icc (0 : ℝ) 1 →
      0 < μ → 0 ≤ ME → 0 ≤ KI → Real.exp (-(ε₂ / ε₁) * ∫ s in a..z, b s) ≤ ME →
      |iteratedDerivWithin k u (Icc (0 : ℝ) 1) z| ≤ 12 * Kv * (1 + μ ^ k) →
      (∀ t ∈ uIcc a z, ∀ j ≤ m, |iteratedDerivWithin j u (Icc (0 : ℝ) 1) t| ≤ Kv * (1 + μ ^ m)) →
      ε₁⁻¹ * |∫ t in a..z, Real.exp (-(ε₂ / ε₁) * ∫ s in a..t, b s)| ≤ KI * μ →
      |iteratedDerivWithin k u (Icc (0 : ℝ) 1) a| ≤
        (ME * (12 * Kv) + 2 * Cgt * KI) * (1 + μ ^ k) := by
    intro a z μ ME KI ha hz hμ hME hKI hEz huk_z hprev_seg hI_E
    set E : ℝ → ℝ := fun t ↦ Real.exp (-(ε₂ / ε₁) * ∫ s in a..t, b s)
    have hE_cont : ContinuousOn E (Icc (0 : ℝ) 1) :=
      Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
        ((intervalIntegral.continuousOn_primitive_interval' hint_b
          (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ha)).mono
            (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ Subset.rfl)))
    have hftc := integrating_factor_ftc (ε₁ := ε₁) (ε₂ := ε₂) hb.continuousOn hw_cd ha ha hz
    dsimp only at hftc
    have hc1 : ∫ t in a..z, E t *
        (derivWithin (iteratedDerivWithin k u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) t -
          (ε₂ / ε₁) * b t * iteratedDerivWithin k u (Icc (0 : ℝ) 1) t) =
        -(ε₁⁻¹ * ∫ t in a..z, E t * gtil t) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have := hgtil_ode t (uIcc_subset_Icc ha hz ht); rw [hm_eq] at this; rw [this]; ring
    simp only [intervalIntegral.integral_same, mul_zero, Real.exp_zero, one_mul] at hftc
    change E z * iteratedDerivWithin k u (Icc (0 : ℝ) 1) z -
        iteratedDerivWithin k u (Icc (0 : ℝ) 1) a = _ at hftc
    have hrew : iteratedDerivWithin k u (Icc (0 : ℝ) 1) a =
        E z * iteratedDerivWithin k u (Icc (0 : ℝ) 1) z + ε₁⁻¹ * ∫ t in a..z, E t * gtil t := by
      rw [hc1] at hftc; linarith
    have hnorm : |∫ t in a..z, E t * gtil t| ≤ (Cgt * (1 + μ ^ m)) * |∫ t in a..z, E t| := by
      have hstep : ∀ {p₁ p₂ : ℝ}, p₁ ≤ p₂ → Icc p₁ p₂ ⊆ uIcc a z →
          |∫ t in p₁..p₂, E t * gtil t| ≤ (Cgt * (1 + μ ^ m)) * ∫ t in p₁..p₂, E t := by
        intro p₁ p₂ hp12 hsub
        have hsub01 : Icc p₁ p₂ ⊆ Icc (0 : ℝ) 1 := hsub.trans (uIcc_subset_Icc ha hz)
        rw [← intervalIntegral.integral_const_mul]
        refine (intervalIntegral.abs_integral_le_integral_abs hp12).trans
          (intervalIntegral.integral_mono_on hp12
            (((hE_cont.mul hgtil_cont).mono hsub01).abs.intervalIntegrable_of_Icc hp12)
            (((continuousOn_const.mul hE_cont).mono hsub01).intervalIntegrable_of_Icc hp12)
            fun t ht ↦ ?_)
        rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
        exact mul_le_mul_of_nonneg_right
          (hgtil_bd (pow_nonneg hμ.le m) (hsub01 ht) fun j hj ↦ hprev_seg t (hsub ht) j hj)
          (Real.exp_pos _).le
      rcases le_total a z with hle | hle
      · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hle fun _ _ ↦ (Real.exp_pos _).le)]
        exact hstep hle (by rw [uIcc_of_le hle])
      · rw [intervalIntegral.integral_symm z a, abs_neg, intervalIntegral.integral_symm z a,
          abs_neg, abs_of_nonneg (intervalIntegral.integral_nonneg hle fun _ _ ↦
            (Real.exp_pos _).le)]
        exact hstep hle (by rw [uIcc_of_ge hle])
    have hint_bd : |ε₁⁻¹ * ∫ t in a..z, E t * gtil t| ≤ 2 * Cgt * KI * (1 + μ ^ k) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hε₁)]
      have h1 := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hε₁.le)
      have h2 : Cgt * (1 + μ ^ m) * (ε₁⁻¹ * |∫ t in a..z, E t|) ≤ Cgt * (1 + μ ^ m) * (KI * μ) :=
        by gcongr
      have h3 := mul_le_mul_of_nonneg_left (hmul_pow hμ.le) (mul_nonneg hCgt_nn hKI); linarith
    have hEz_bd : |E z * iteratedDerivWithin k u (Icc (0 : ℝ) 1) z| ≤
        ME * (12 * Kv) * (1 + μ ^ k) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      linarith [mul_le_mul hEz huk_z (abs_nonneg _) hME]
    rw [hrew]; linarith [abs_add_le (E z * iteratedDerivWithin k u (Icc (0 : ℝ) 1) z)
      (ε₁⁻¹ * ∫ t in a..z, E t * gtil t)]
  constructor
  · set δ₀ := min (1 / 2 : ℝ) (mu0 ε₁ ε₂ b c)⁻¹
    have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (inv_pos.mpr hμ₀)
    have hδ₀_half : δ₀ ≤ 1 / 2 := min_le_left _ _
    obtain ⟨ξ, hξ, huk_ξ⟩ := mvt_endpoint_step hv_cd hμ₀ hKv_nn (by omega)
      (Icc_subset_Icc le_rfl (hδ₀_half.trans (by norm_num))) (sub_zero δ₀)
      (hleft_prev m le_rfl 0 ⟨le_rfl, by norm_num⟩)
      (hleft_prev m le_rfl δ₀ ⟨hδ₀_pos.le, hδ₀_half⟩)
    rw [← iteratedDerivWithin_succ, hm_eq] at huk_ξ
    have hξ1 : ξ ≤ 1 := hξ.2.le.trans (hδ₀_half.trans (by norm_num))
    set E₀ : ℝ → ℝ := fun t ↦ Real.exp (-(ε₂ / ε₁) * ∫ s in (0 : ℝ)..t, b s)
    have hE₀_cont : ContinuousOn E₀ (Icc (0 : ℝ) ξ) :=
      Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
        ((intervalIntegral.continuousOn_primitive_interval' hint_b left_mem_uIcc).mono
          (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ Icc_subset_Icc le_rfl hξ1)))
    have hE₀_exp : ∀ t ∈ Icc (0 : ℝ) ξ, E₀ t ≤ Real.exp (-(ε₂ * lam / ε₁) * t + 0) := fun t ht ↦ by
      apply Real.exp_le_exp.mpr; have ht1 : t ≤ 1 := ht.2.trans hξ1
      have hint_ge : lam * t ≤ ∫ s in (0 : ℝ)..t, b s := by
        simpa [sub_zero, mul_comm] using intervalIntegral.integral_mono_on (μ := volume) ht.1
          continuousOn_const.intervalIntegrable
          ((hb.continuousOn.mono (Icc_subset_Icc le_rfl ht1)).intervalIntegrable_of_Icc ht.1)
          fun s hs ↦ hb_ge s ⟨hs.1, hs.2.trans ht1⟩
      have : 0 < ε₂ / ε₁ := div_pos hε₂ hε₁
      nlinarith [show -(ε₂ * lam / ε₁) * t + 0 = -(ε₂ / ε₁) * (lam * t) by ring]
    have hE₀_one : ∀ t ∈ Icc (0 : ℝ) ξ, E₀ t ≤ 1 := fun t ht ↦
      (hE₀_exp t ht).trans (Real.exp_le_one_iff.mpr (by
        have ht0 : 0 ≤ t := ht.1; linarith [show 0 ≤ ε₂ * lam / ε₁ * t by positivity]))
    have hI_E₀_1 : ε₁⁻¹ * ∫ t in (0 : ℝ)..ξ, E₀ t ≤ δ₀ / ε₁ := by
      have h1 := intervalIntegral.integral_mono_on (μ := volume) hξ.1.le
        (hE₀_cont.intervalIntegrable_of_Icc hξ.1.le) intervalIntegrable_const hE₀_one
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at h1
      rw [div_eq_inv_mul]; gcongr; exact h1.trans hξ.2.le
    have hI_E₀_2 : ε₁⁻¹ * ∫ t in (0 : ℝ)..ξ, E₀ t ≤ 1 / (ε₂ * lam) := by
      set α := ε₂ * lam / ε₁; have hα_pos : 0 < α := by positivity
      have h1 := intervalIntegral.integral_mono_on (μ := volume) hξ.1.le
        (hE₀_cont.intervalIntegrable_of_Icc hξ.1.le)
        ((by fun_prop : Continuous fun t ↦ Real.exp (-α * t + 0)).intervalIntegrable _ _) hE₀_exp
      rw [integral_exp_affine (neg_ne_zero.mpr hα_pos.ne') 0 0 ξ] at h1
      have h2 : (Real.exp (-α * ξ + 0) - Real.exp (-α * 0 + 0)) / (-α) ≤ 1 / α := by
        rw [mul_zero, add_zero, add_zero, Real.exp_zero, div_neg, neg_div', neg_sub]
        exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-α * ξ)]) hα_pos.le
      exact (mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr hε₁.le)).trans_eq
        (by simp only [α]; field_simp)
    have hI_E₀ : ε₁⁻¹ * |∫ t in (0 : ℝ)..ξ, E₀ t| ≤ (2 * B / (lam * β)) * mu0 ε₁ ε₂ b c := by
      rw [abs_of_nonneg (intervalIntegral.integral_nonneg hξ.1.le fun _ _ ↦ (Real.exp_pos _).le)]
      exact (le_min hI_E₀_1 hI_E₀_2).trans
        (mu0_step_bound hε₁ hε₂ hlam hβ hb.continuousOn hc.continuousOn hb_ge hB' hc_ge)
    have hres := hendpoint_ode (left_mem_Icc.2 zero_le_one) ⟨hξ.1.le, hξ1⟩ hμ₀ zero_le_one
      (by positivity) (hE₀_one ξ ⟨hξ.1.le, le_rfl⟩) huk_ξ (fun t ht j hj ↦ by
        rw [uIcc_of_le hξ.1.le] at ht
        exact hleft_prev j hj t ⟨ht.1, ht.2.trans (hξ.2.le.trans hδ₀_half)⟩) hI_E₀
    rw [one_mul] at hres
    exact hres.trans (by gcongr; exact (le_max_left C0 C1).trans (le_max_right 1 _))
  · set δ₁ := min (1 / 2 : ℝ) (mu1 ε₁ ε₂ b c)⁻¹
    have hδ₁_pos : 0 < δ₁ := lt_min (by norm_num) (inv_pos.mpr hμ₁)
    have hδ₁_half : δ₁ ≤ 1 / 2 := min_le_left _ _
    obtain ⟨η, hη, huk_η⟩ := mvt_endpoint_step hv_cd hμ₁ hKv_nn (by omega)
      (Icc_subset_Icc (by linarith) le_rfl) (sub_sub_cancel 1 δ₁)
      (hright_prev m le_rfl (1 - δ₁) ⟨by linarith, by linarith⟩)
      (hright_prev m le_rfl 1 ⟨by norm_num, le_rfl⟩)
    rw [← iteratedDerivWithin_succ, hm_eq] at huk_η; have hη0 : 0 ≤ η := by linarith [hη.1]
    set E₁ : ℝ → ℝ := fun t ↦ Real.exp (-(ε₂ / ε₁) * ∫ s in (1 : ℝ)..t, b s)
    obtain ⟨hμ₁_e2, hμ₁_sq⟩ := mu1_eps1_bounds hε₁ hε₂ hlam hβ hb.continuousOn hc.continuousOn
      hb_ge hc_ge
    have hE₁_cont : ContinuousOn E₁ (Icc η (1 : ℝ)) :=
      Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
        ((intervalIntegral.continuousOn_primitive_interval' hint_b right_mem_uIcc).mono
          (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ Icc_subset_Icc hη0 le_rfl)))
    have hE₁_le : ∀ t ∈ Icc η (1 : ℝ), E₁ t ≤ Real.exp (B / lam) := fun t ht ↦ by
      apply Real.exp_le_exp.mpr; rw [intervalIntegral.integral_symm, mul_neg, neg_mul, neg_neg]
      have hint_le : ∫ s in t..(1 : ℝ), b s ≤ B * (1 - t) := by
        simpa [mul_comm] using intervalIntegral.integral_mono_on (μ := volume) ht.2
          ((hb.continuousOn.mono (Icc_subset_Icc (hη0.trans ht.1) le_rfl)).intervalIntegrable_of_Icc
            ht.2) continuousOn_const.intervalIntegrable
          fun s hs ↦ hB' s ⟨hη0.trans (ht.1.trans hs.1), hs.2⟩
      have h1mt : 1 - t ≤ (mu1 ε₁ ε₂ b c)⁻¹ :=
        (show 1 - t ≤ δ₁ by linarith [ht.1, hη.1]).trans (min_le_right _ _)
      calc (ε₂ / ε₁) * ∫ s in t..(1 : ℝ), b s ≤ (ε₂ / ε₁) * (B * (mu1 ε₁ ε₂ b c)⁻¹) := by
            gcongr; exact hint_le.trans (mul_le_mul_of_nonneg_left h1mt hB_pos.le)
        _ = (B / lam) * ((ε₂ * lam) / (ε₁ * mu1 ε₁ ε₂ b c)) := by field_simp
        _ ≤ B / lam := mul_le_of_le_one_right (by positivity)
            ((div_le_one (by positivity)).mpr hμ₁_e2)
    have hI_E₁ : ε₁⁻¹ * |∫ t in (1 : ℝ)..η, E₁ t| ≤ (Real.exp (B / lam) / β) * mu1 ε₁ ε₂ b c := by
      rw [intervalIntegral.integral_symm η 1, abs_neg,
        abs_of_nonneg (intervalIntegral.integral_nonneg hη.2.le fun _ _ ↦ (Real.exp_pos _).le)]
      have h1 : ∫ t in η..(1 : ℝ), E₁ t ≤ Real.exp (B / lam) * (1 - η) := by
        simpa [mul_comm] using intervalIntegral.integral_mono_on (μ := volume) hη.2.le
          (hE₁_cont.intervalIntegrable_of_Icc hη.2.le) intervalIntegrable_const hE₁_le
      have h2 : 1 - η ≤ (mu1 ε₁ ε₂ b c)⁻¹ :=
        (show 1 - η ≤ δ₁ by linarith [hη.1]).trans (min_le_right _ _)
      have hinv : ε₁⁻¹ * (mu1 ε₁ ε₂ b c)⁻¹ ≤ mu1 ε₁ ε₂ b c / β := by
        rw [← mul_inv, le_div_iff₀ hβ, inv_mul_eq_div, div_le_iff₀ (by positivity)]; nlinarith
      calc ε₁⁻¹ * ∫ t in η..(1 : ℝ), E₁ t ≤ Real.exp (B / lam) * (ε₁⁻¹ * (mu1 ε₁ ε₂ b c)⁻¹) := by
            have := h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos (B / lam)).le)
            linarith [mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hε₁.le)]
        _ ≤ (Real.exp (B / lam) / β) * mu1 ε₁ ε₂ b c :=
            (mul_le_mul_of_nonneg_left hinv (Real.exp_pos (B / lam)).le).trans_eq (by ring)
    have hres := hendpoint_ode (right_mem_Icc.2 zero_le_one) ⟨hη0, hη.2.le⟩ hμ₁
      (Real.exp_pos _).le (by positivity) (hE₁_le η ⟨le_rfl, hη.2.le⟩) huk_η (fun t ht j hj ↦ by
        rw [uIcc_of_ge hη.2.le] at ht
        exact hright_prev j hj t ⟨by linarith [ht.1, hη.1, hδ₁_half], ht.2⟩) hI_E₁
    rw [show Real.exp (B / lam) * (12 * Kv) + 2 * Cgt * (Real.exp (B / lam) / β) = C1 by
      simp only [C1]; ring] at hres
    exact hres.trans (by gcongr; exact (le_max_right C0 C1).trans (le_max_right 1 _))

/-! ### Private Helpers: Differentiated Operator `L_k`, Regime A, and Regime B1 -/

private theorem diff_ode_Lk_step {ε₁ ε₂ lam β p Cprev Cb Mc Mf : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hlam : 0 < lam) (hβ : 0 < β) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hCp : 0 < Cprev) (hCb_nn : 0 ≤ Cb) (hMc_nn : 0 ≤ Mc) (hMf_nn : 0 ≤ Mf)
    {b c f u : ℝ → ℝ} {q m : ℕ} (hmq : m + 1 ≤ q)
    (hb : ContDiffOn ℝ q b (Icc (0 : ℝ) 1)) (hc : ContDiffOn ℝ q c (Icc (0 : ℝ) 1))
    (hf : ContDiffOn ℝ q f (Icc (0 : ℝ) 1))
    (hb_ge : ∀ x ∈ Icc (0 : ℝ) 1, lam ≤ b x) (hc_ge : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ c x)
    (hu : IsClassicalSolution ε₁ ε₂ b c f u)
    (hCb : ∀ j, 1 ≤ j → j ≤ q → ∀ x ∈ Icc (0 : ℝ) 1,
      |ε₂ * iteratedDerivWithin j b (Icc (0 : ℝ) 1) x| ≤ Cb)
    (hMc : ∀ j ≤ q, ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin j c (Icc (0 : ℝ) 1) x| ≤ Mc)
    (hMf : ∀ j ≤ q, ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin j f (Icc (0 : ℝ) 1) x| ≤ Mf)
    (hprev : ∀ j ≤ m, ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin j u (Icc (0 : ℝ) 1) x| ≤
      Cprev * (1 + (mu0 ε₁ ε₂ b c) ^ j * Real.exp (-p * mu0 ε₁ ε₂ b c * x) +
        (mu1 ε₁ ε₂ b c) ^ j * Real.exp (-p * mu1 ε₁ ε₂ b c * (1 - x)))) :
    let k := m + 1
    let Wg := ((Finset.range m).sum fun j ↦ (k.choose (j + 2) : ℝ) * Cb) +
      ((Finset.range (m + 1)).sum fun j ↦ (k.choose (j + 1) : ℝ) * Mc)
    let Cg := Mf + Wg * (3 * Cprev)
    ∃ gk : ℝ → ℝ,
      ContDiffOn ℝ 2 (iteratedDerivWithin k u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1,
        -ε₁ * deriv (deriv (iteratedDerivWithin k u (Icc (0 : ℝ) 1))) x +
          ε₂ * b x * deriv (iteratedDerivWithin k u (Icc (0 : ℝ) 1)) x +
          (c x + (k : ℝ) * ε₂ * derivWithin b (Icc (0 : ℝ) 1) x) *
            iteratedDerivWithin k u (Icc (0 : ℝ) 1) x = gk x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, |gk x| ≤ Cg * (1 +
        (mu0 ε₁ ε₂ b c) ^ k * Real.exp (-p * mu0 ε₁ ε₂ b c * x) +
        (mu1 ε₁ ε₂ b c) ^ k * Real.exp (-p * mu1 ε₁ ε₂ b c * (1 - x)))) := by
  intro k Wg Cg
  have hp0 : 0 < p := hp.1
  have hu_cd := classicalSolution_contDiffOn_add_two hε₁ hb hc hf hu
  have hμ₀ := mu0_pos hε₁ hε₂ hlam hβ hb.continuousOn hc.continuousOn hb_ge hc_ge
  have hμ₁ := mu1_pos hε₁ hε₂ hlam hβ hb.continuousOn hc.continuousOn hb_ge hc_ge
  refine ⟨fun x ↦ iteratedDerivWithin k f (Icc (0 : ℝ) 1) x -
    (∑ j ∈ Finset.range m, (k.choose (j + 2) : ℝ) *
      (ε₂ * iteratedDerivWithin (j + 2) b (Icc (0 : ℝ) 1) x) *
      iteratedDerivWithin (m - j) u (Icc (0 : ℝ) 1) x) -
    (∑ j ∈ Finset.range (m + 1), (k.choose (j + 1) : ℝ) *
      iteratedDerivWithin (j + 1) c (Icc (0 : ℝ) 1) x *
      iteratedDerivWithin (m - j) u (Icc (0 : ℝ) 1) x),
    (iteratedDerivWithin_Icc_contDiffOn hu_cd (by omega : k ≤ q + 2)).of_le
      (by exact_mod_cast (by omega : 2 ≤ q + 2 - k)), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hode := classicalSolution_diff_ode hε₁ hmq hb hc hf hu (Ioo_subset_Icc_self hx)
    rw [deriv_deriv_iteratedDerivWithin_Icc k hx, deriv_iteratedDerivWithin_Icc k hx]
    rw [show k + 1 = (m + 1) + 1 from rfl, Finset.sum_range_succ', Finset.sum_range_succ',
      Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul,
      iteratedDerivWithin_zero, iteratedDerivWithin_one, Nat.sub_zero,
      show k + 1 - 1 = k by omega] at hode
    rw [Finset.sum_range_succ' (f := fun i ↦ (k.choose i : ℝ) *
      iteratedDerivWithin i c (Icc (0 : ℝ) 1) x *
      iteratedDerivWithin (k - i) u (Icc (0 : ℝ) 1) x),
      Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDerivWithin_zero, Nat.sub_zero] at hode
    have hsum_b : ε₂ * ∑ j ∈ Finset.range m, (k.choose (j + 2) : ℝ) *
        iteratedDerivWithin (j + 2) b (Icc (0 : ℝ) 1) x *
        iteratedDerivWithin (k + 1 - (j + 2)) u (Icc (0 : ℝ) 1) x =
        ∑ j ∈ Finset.range m, (k.choose (j + 2) : ℝ) *
          (ε₂ * iteratedDerivWithin (j + 2) b (Icc (0 : ℝ) 1) x) *
          iteratedDerivWithin (m - j) u (Icc (0 : ℝ) 1) x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [show k + 1 - (j + 2) = m - j by omega]; ring
    have hsum_c : ∑ j ∈ Finset.range (m + 1), (k.choose (j + 1) : ℝ) *
        iteratedDerivWithin (j + 1) c (Icc (0 : ℝ) 1) x *
        iteratedDerivWithin (k - (j + 1)) u (Icc (0 : ℝ) 1) x =
        ∑ j ∈ Finset.range (m + 1), (k.choose (j + 1) : ℝ) *
          iteratedDerivWithin (j + 1) c (Icc (0 : ℝ) 1) x *
          iteratedDerivWithin (m - j) u (Icc (0 : ℝ) 1) x :=
      Finset.sum_congr rfl fun j _ ↦ by rw [show k - (j + 1) = m - j by omega]
    rw [mul_add, mul_add, hsum_b, hsum_c] at hode; linarith
  · set Φx := 1 + (mu0 ε₁ ε₂ b c) ^ k * Real.exp (-p * mu0 ε₁ ε₂ b c * x) +
      (mu1 ε₁ ε₂ b c) ^ k * Real.exp (-p * mu1 ε₁ ε₂ b c * (1 - x))
    have hΦx_ge1 : 1 ≤ Φx := by
      linarith [show 0 ≤ (mu0 ε₁ ε₂ b c) ^ k * Real.exp (-p * mu0 ε₁ ε₂ b c * x) by positivity,
        show 0 ≤ (mu1 ε₁ ε₂ b c) ^ k * Real.exp (-p * mu1 ε₁ ε₂ b c * (1 - x)) by positivity]
    have hprev_k : ∀ j ≤ m, |iteratedDerivWithin j u (Icc (0 : ℝ) 1) x| ≤ 3 * Cprev * Φx := by
      intro j hj; have hx0 : 0 ≤ x := hx.1; have h1x : 0 ≤ 1 - x := by linarith [hx.2]
      have h0 := pow_mul_exp_le_one_add hμ₀ (by positivity : 0 ≤ p * mu0 ε₁ ε₂ b c * x)
        (j := j) (k := k) (by omega)
      have h2 := pow_mul_exp_le_one_add hμ₁ (by positivity : 0 ≤ p * mu1 ε₁ ε₂ b c * (1 - x))
        (j := j) (k := k) (by omega)
      rw [show -(p * mu0 ε₁ ε₂ b c * x) = -p * mu0 ε₁ ε₂ b c * x by ring] at h0
      rw [show -(p * mu1 ε₁ ε₂ b c * (1 - x)) = -p * mu1 ε₁ ε₂ b c * (1 - x) by ring] at h2
      have hsum : 1 + (mu0 ε₁ ε₂ b c) ^ j * Real.exp (-p * mu0 ε₁ ε₂ b c * x) +
          (mu1 ε₁ ε₂ b c) ^ j * Real.exp (-p * mu1 ε₁ ε₂ b c * (1 - x)) ≤ 3 * Φx := by
        linarith [show 0 ≤ (mu0 ε₁ ε₂ b c) ^ k * Real.exp (-p * mu0 ε₁ ε₂ b c * x) by positivity,
          show 0 ≤ (mu1 ε₁ ε₂ b c) ^ k * Real.exp (-p * mu1 ε₁ ε₂ b c * (1 - x)) by positivity]
      exact ((hprev j hj x hx).trans (mul_le_mul_of_nonneg_left hsum hCp.le)).trans
        (by rw [show Cprev * (3 * Φx) = 3 * Cprev * Φx by ring])
    have hf_b : |iteratedDerivWithin k f (Icc (0 : ℝ) 1) x| ≤ Mf * Φx :=
      (hMf k hmq x hx).trans (le_mul_of_one_le_right hMf_nn hΦx_ge1)
    set Sb := ∑ j ∈ Finset.range m, (k.choose (j + 2) : ℝ) *
      (ε₂ * iteratedDerivWithin (j + 2) b (Icc (0 : ℝ) 1) x) *
      iteratedDerivWithin (m - j) u (Icc (0 : ℝ) 1) x
    set Sc := ∑ j ∈ Finset.range (m + 1), (k.choose (j + 1) : ℝ) *
      iteratedDerivWithin (j + 1) c (Icc (0 : ℝ) 1) x *
      iteratedDerivWithin (m - j) u (Icc (0 : ℝ) 1) x
    have hb_b : |Sb| ≤ _ := abs_finset_sum_mul_le (n := m) (w := fun j ↦ (k.choose (j + 2) : ℝ))
      (a := fun j ↦ ε₂ * iteratedDerivWithin (j + 2) b (Icc (0 : ℝ) 1) x)
      (u := fun j ↦ iteratedDerivWithin (m - j) u (Icc (0 : ℝ) 1) x)
      (fun _ _ ↦ Nat.cast_nonneg _) hCb_nn
      (fun j hj ↦ hCb (j + 2) (by omega) (by omega) x hx) (fun j hj ↦ hprev_k (m - j) (by omega))
    have hc_b : |Sc| ≤ _ := abs_finset_sum_mul_le (n := m + 1)
      (w := fun j ↦ (k.choose (j + 1) : ℝ))
      (a := fun j ↦ iteratedDerivWithin (j + 1) c (Icc (0 : ℝ) 1) x)
      (u := fun j ↦ iteratedDerivWithin (m - j) u (Icc (0 : ℝ) 1) x)
      (fun _ _ ↦ Nat.cast_nonneg _) hMc_nn
      (fun j hj ↦ hMc (j + 1) (by omega) x hx) (fun j hj ↦ hprev_k (m - j) (by omega))
    have hEq : Mf * Φx + Wg * (3 * Cprev * Φx) = Cg * Φx := by ring
    linarith [abs_sub (iteratedDerivWithin k f (Icc (0 : ℝ) 1) x - Sb) Sc,
      abs_sub (iteratedDerivWithin k f (Icc (0 : ℝ) 1) x) Sb]

private theorem regimeA_step {ε₁ ε₂ lam β p κ Cbnd Cg : ℝ} {k : ℕ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hlam : 0 < lam) (hβ : 0 < β)
    (hp : p ∈ Ioo (0 : ℝ) 1) (hκ : κ ∈ Ioo (0 : ℝ) 1) (hCbnd : 0 < Cbnd)
    {b c uk gk : ℝ → ℝ}
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    (hb_ge : ∀ x ∈ Icc (0 : ℝ) 1, lam ≤ b x) (hc_ge : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ c x)
    (huk_cd : ContDiffOn ℝ 2 uk (Icc (0 : ℝ) 1))
    (hkb : ∀ x ∈ Icc (0 : ℝ) 1, |(k : ℝ) * ε₂ * derivWithin b (Icc (0 : ℝ) 1) x| ≤ κ * (1 - p) * β)
    (hode : ∀ x ∈ Ioo (0 : ℝ) 1, -ε₁ * deriv (deriv uk) x + ε₂ * b x * deriv uk x +
      (c x + (k : ℝ) * ε₂ * derivWithin b (Icc (0 : ℝ) 1) x) * uk x = gk x)
    (hb0 : |uk 0| ≤ Cbnd * (1 + (mu0 ε₁ ε₂ b c) ^ k))
    (hb1 : |uk 1| ≤ Cbnd * (1 + (mu1 ε₁ ε₂ b c) ^ k))
    (hgk : ∀ x ∈ Icc (0 : ℝ) 1, |gk x| ≤ Cg * (1 +
      (mu0 ε₁ ε₂ b c) ^ k * Real.exp (-p * mu0 ε₁ ε₂ b c * x) +
      (mu1 ε₁ ε₂ b c) ^ k * Real.exp (-p * mu1 ε₁ ε₂ b c * (1 - x)))) :
    let cA := (1 - κ) * (1 - p) * β
    ∀ x ∈ Icc (0 : ℝ) 1, |uk x| ≤ max Cbnd (Cg / cA) * (1 +
      (mu0 ε₁ ε₂ b c) ^ k * Real.exp (-p * mu0 ε₁ ε₂ b c * x) +
      (mu1 ε₁ ε₂ b c) ^ k * Real.exp (-p * mu1 ε₁ ε₂ b c * (1 - x))) := by
  intro cA
  have hcA_pos : 0 < cA := mul_pos (mul_pos (sub_pos.mpr hκ.2) (sub_pos.mpr hp.2)) hβ
  set MA := max Cbnd (Cg / cA); have hMA_pos : 0 < MA := lt_of_lt_of_le hCbnd (le_max_left _ _)
  have hμ₀ := mu0_pos hε₁ hε₂ hlam hβ hb hc hb_ge hc_ge
  have hμ₁ := mu1_pos hε₁ hε₂ hlam hβ hb hc hb_ge hc_ge
  set μ₀ := mu0 ε₁ ε₂ b c; set μ₁ := mu1 ε₁ ε₂ b c
  set Φ : ℝ → ℝ := fun x ↦ 1 + μ₀ ^ k * Real.exp (-p * μ₀ * x) +
    μ₁ ^ k * Real.exp (-p * μ₁ * (1 - x))
  refine barrier_comparison_abs hε₁ huk_cd (Φ := Φ) (by fun_prop) (fun x hx ↦ ?_) hode ?_ ?_
    (fun x hx ↦ ?_)
  · have := (abs_le.mp (hkb x (Ioo_subset_Icc_self hx))).1
    have := hc_ge x (Ioo_subset_Icc_self hx)
    have : κ * (1 - p) < 1 := by nlinarith [hκ.1, hκ.2, hp.1, hp.2]
    nlinarith
  · exact hb0.trans (mul_le_mul (le_max_left _ _) (by
      simp only [Φ, mul_zero, Real.exp_zero, mul_one, sub_zero]
      linarith [mul_nonneg (pow_nonneg hμ₁.le k) (Real.exp_pos (-p * μ₁)).le])
        (by positivity) hMA_pos.le)
  · exact hb1.trans (mul_le_mul (le_max_left _ _) (by
      simp only [Φ, sub_self, mul_zero, Real.exp_zero, mul_one]
      linarith [mul_nonneg (pow_nonneg hμ₀.le k) (Real.exp_pos (-p * μ₀)).le])
        (by positivity) hMA_pos.le)
  · have hexp1 : ∀ t, -p * μ₁ * (1 - t) = (p * μ₁) * t + (-p * μ₁) := fun t ↦ by ring
    have hΦ_eq : Φ = fun t ↦ 1 + μ₀ ^ k * Real.exp ((-p * μ₀) * t + 0) +
        μ₁ ^ k * Real.exp ((p * μ₁) * t + (-p * μ₁)) :=
      funext fun t ↦ by simp only [Φ]; rw [add_zero, hexp1 t]
    have hd1 : ∀ y, deriv Φ y = -(p * μ₀) * (μ₀ ^ k * Real.exp (-p * μ₀ * y)) +
        (p * μ₁) * (μ₁ ^ k * Real.exp (-p * μ₁ * (1 - y))) := fun y ↦ by
      rw [hΦ_eq, ((((hasDerivAt_exp_affine (-p * μ₀) 0 y).const_mul (μ₀ ^ k)).const_add 1).fun_add
        ((hasDerivAt_exp_affine (p * μ₁) (-p * μ₁) y).const_mul (μ₁ ^ k))).deriv,
        add_zero, ← hexp1 y]; ring
    have hd2 : deriv (deriv Φ) x = (p * μ₀) ^ 2 * (μ₀ ^ k * Real.exp (-p * μ₀ * x)) +
        (p * μ₁) ^ 2 * (μ₁ ^ k * Real.exp (-p * μ₁ * (1 - x))) := by
      rw [show deriv Φ = fun y ↦ -(p * μ₀) * (μ₀ ^ k * Real.exp ((-p * μ₀) * y + 0)) +
          (p * μ₁) * (μ₁ ^ k * Real.exp ((p * μ₁) * y + (-p * μ₁))) from
        funext fun y ↦ by rw [hd1 y, add_zero, hexp1 y],
        ((((hasDerivAt_exp_affine (-p * μ₀) 0 x).const_mul (μ₀ ^ k)).const_mul (-(p * μ₀))).fun_add
          (((hasDerivAt_exp_affine (p * μ₁) (-p * μ₁) x).const_mul (μ₁ ^ k)).const_mul
            (p * μ₁))).deriv, add_zero, ← hexp1 x]; ring
    rw [hd2, hd1 x]
    have hxI := Ioo_subset_Icc_self hx; have hkbx := (abs_le.mp (hkb x hxI)).1
    have hcx := hc_ge x hxI; have hbx := hb_ge x hxI
    have hq0 := mu0_quad_le hε₁ hε₂ hlam hβ hb hc hb_ge hc_ge hxI
    have hq1 := mu1_quad_le hε₁ hε₂ hlam hβ hb hc hb_ge hc_ge hxI
    have hp2 : p ^ 2 ≤ p := by nlinarith [hp.1, hp.2]
    set rx := c x + (k : ℝ) * ε₂ * derivWithin b (Icc (0 : ℝ) 1) x
    have hcoef1 : cA ≤ rx := by simp only [cA, rx]; nlinarith [hp.1, hp.2, hκ.1, hκ.2]
    have hcoef0 : cA ≤ -ε₁ * (p * μ₀) ^ 2 + ε₂ * b x * -(p * μ₀) + rx := by
      have hεμ : 0 ≤ ε₁ * μ₀ ^ 2 := by positivity
      have h1 : ε₁ * (p * μ₀) ^ 2 + ε₂ * b x * (p * μ₀) ≤ p * c x :=
        (by nlinarith : ε₁ * (p * μ₀) ^ 2 + ε₂ * b x * (p * μ₀) ≤
          p * (ε₁ * μ₀ ^ 2 + ε₂ * b x * μ₀)).trans (mul_le_mul_of_nonneg_left hq0 hp.1.le)
      simp only [cA, rx]; nlinarith [hp.1, hp.2]
    have hcoef2 : cA ≤ -ε₁ * (p * μ₁) ^ 2 + ε₂ * b x * (p * μ₁) + rx := by
      have h1 : p * (1 - p) * (ε₂ * b x * μ₁) + (1 - p ^ 2) * c x ≤
          -ε₁ * (p * μ₁) ^ 2 + ε₂ * b x * (p * μ₁) + c x := by
        linarith [mul_le_mul_of_nonneg_left hq1 (sq_nonneg p)]
      have h2 : 0 ≤ p * (1 - p) * (ε₂ * b x * μ₁) := mul_nonneg (mul_nonneg hp.1.le
        (sub_nonneg.mpr hp.2.le)) (mul_nonneg (mul_nonneg hε₂.le (hlam.le.trans hbx)) hμ₁.le)
      have h3 : (1 - p) * c x ≤ (1 - p ^ 2) * c x := by nlinarith [hβ, hcx]
      simp only [cA, rx]; nlinarith [hp.1, hp.2]
    set e0 := μ₀ ^ k * Real.exp (-p * μ₀ * x); set e1 := μ₁ ^ k * Real.exp (-p * μ₁ * (1 - x))
    have he0 : 0 ≤ e0 := by positivity
    have he1 : 0 ≤ e1 := by positivity
    have hL_ge : cA * Φ x ≤ -ε₁ * ((p * μ₀) ^ 2 * e0 + (p * μ₁) ^ 2 * e1) +
        ε₂ * b x * (-(p * μ₀) * e0 + (p * μ₁) * e1) + rx * Φ x := by
      have hsplit : -ε₁ * ((p * μ₀) ^ 2 * e0 + (p * μ₁) ^ 2 * e1) +
          ε₂ * b x * (-(p * μ₀) * e0 + (p * μ₁) * e1) + rx * Φ x = rx +
          (-ε₁ * (p * μ₀) ^ 2 + ε₂ * b x * -(p * μ₀) + rx) * e0 +
          (-ε₁ * (p * μ₁) ^ 2 + ε₂ * b x * (p * μ₁) + rx) * e1 := by simp only [Φ, e0, e1]; ring
      rw [hsplit, show cA * Φ x = cA + cA * e0 + cA * e1 by simp only [Φ, e0, e1]; ring]
      linarith [mul_le_mul_of_nonneg_right hcoef0 he0, mul_le_mul_of_nonneg_right hcoef2 he1]
    have hMA_cA : Cg ≤ MA * cA := (div_mul_cancel₀ Cg hcA_pos.ne').symm.le.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hcA_pos.le)
    exact (hgk x hxI).trans ((mul_le_mul_of_nonneg_right hMA_cA
      (by change 0 ≤ 1 + e0 + e1; linarith)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hL_ge hMA_pos.le))

private theorem regimeB1_step {ε₁ ε₂ lam β p κ ε₂_min Mμ0 α Cbnd Cg : ℝ} {k : ℕ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hlam : 0 < lam) (hβ : 0 < β)
    (hp : p ∈ Ioo (0 : ℝ) 1) (hκ : κ ∈ Ioo (0 : ℝ) 1)
    (hε₂_ge : ε₂_min ≤ ε₂) (hε₂m_pos : 0 < ε₂_min) (hMμ0_nn : 0 ≤ Mμ0)
    (hα_eq : α = (κ * (1 - p) + 2) / (ε₂_min * lam))
    (hε₁_α2 : ε₁ * α ^ 2 ≤ 1) (h2ε₁α : 2 * ε₁ * α ≤ (1 - p) * lam * ε₂_min)
    (hCbnd : 0 < Cbnd) (hCg_nn : 0 ≤ Cg) {b c uk gk : ℝ → ℝ}
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    (hb_ge : ∀ x ∈ Icc (0 : ℝ) 1, lam ≤ b x) (hc_ge : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ c x)
    (hμ₀_le : mu0 ε₁ ε₂ b c ≤ Mμ0) (huk_cd : ContDiffOn ℝ 2 uk (Icc (0 : ℝ) 1))
    (hkb : ∀ x ∈ Icc (0 : ℝ) 1, |(k : ℝ) * ε₂ * derivWithin b (Icc (0 : ℝ) 1) x| ≤ κ * (1 - p))
    (hode : ∀ x ∈ Ioo (0 : ℝ) 1, -ε₁ * deriv (deriv uk) x + ε₂ * b x * deriv uk x +
      (c x + (k : ℝ) * ε₂ * derivWithin b (Icc (0 : ℝ) 1) x) * uk x = gk x)
    (hb0 : |uk 0| ≤ Cbnd * (1 + (mu0 ε₁ ε₂ b c) ^ k))
    (hb1 : |uk 1| ≤ Cbnd * (1 + (mu1 ε₁ ε₂ b c) ^ k))
    (hgk : ∀ x ∈ Icc (0 : ℝ) 1, |gk x| ≤ Cg * (1 +
      (mu0 ε₁ ε₂ b c) ^ k * Real.exp (-p * mu0 ε₁ ε₂ b c * x) +
      (mu1 ε₁ ε₂ b c) ^ k * Real.exp (-p * mu1 ε₁ ε₂ b c * (1 - x)))) :
    let MB1_in := max (Cbnd * (1 + Mμ0 ^ k)) (Cg * (1 + Mμ0 ^ k))
    ∀ x ∈ Icc (0 : ℝ) 1, |uk x| ≤ (Real.exp α * MB1_in) * (1 +
      (mu0 ε₁ ε₂ b c) ^ k * Real.exp (-p * mu0 ε₁ ε₂ b c * x) +
      (mu1 ε₁ ε₂ b c) ^ k * Real.exp (-p * mu1 ε₁ ε₂ b c * (1 - x))) := by
  intro MB1_in x hx
  have hα_pos : 0 < α := by
    rw [hα_eq]
    exact div_pos (add_pos (mul_pos hκ.1 (sub_pos.mpr hp.2)) two_pos) (mul_pos hε₂m_pos hlam)
  have hMB1_pos : 0 < MB1_in := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hμ₀ := mu0_pos hε₁ hε₂ hlam hβ hb hc hb_ge hc_ge
  have hμ₁ := mu1_pos hε₁ hε₂ hlam hβ hb hc hb_ge hc_ge
  set μ₀ := mu0 ε₁ ε₂ b c; set μ₁ := mu1 ε₁ ε₂ b c
  set w : ℝ → ℝ := fun y ↦ Real.exp (-α * y) * uk y
  set Ψ : ℝ → ℝ := fun y ↦ 1 + μ₁ ^ k * Real.exp (-p * μ₁ * (1 - y))
  have hαb : ∀ y ∈ Icc (0 : ℝ) 1, κ * (1 - p) + 2 ≤ α * ε₂ * b y := fun y hy ↦ by
    have h1 : α * (ε₂_min * lam) = κ * (1 - p) + 2 := by
      rw [hα_eq, div_mul_cancel₀ _ (by positivity)]
    have h2 : ε₂_min * lam ≤ ε₂ * b y := mul_le_mul hε₂_ge (hb_ge y hy) hlam.le hε₂.le
    rw [mul_assoc]; exact h1.symm.le.trans (mul_le_mul_of_nonneg_left h2 hα_pos.le)
  have hr_ge1 : ∀ y ∈ Icc (0 : ℝ) 1,
      1 ≤ c y + (k : ℝ) * ε₂ * derivWithin b (Icc (0 : ℝ) 1) y + α * ε₂ * b y - ε₁ * α ^ 2 :=
    fun y hy ↦ by linarith [(abs_le.mp (hkb y hy)).1, hc_ge y hy, hαb y hy]
  have hw_ode : ∀ y ∈ Ioo (0 : ℝ) 1,
      -ε₁ * deriv (deriv w) y + (ε₂ * b y - 2 * ε₁ * α) * deriv w y +
        (c y + (k : ℝ) * ε₂ * derivWithin b (Icc (0 : ℝ) 1) y +
          α * ε₂ * b y - ε₁ * α ^ 2) * w y = Real.exp (-α * y) * gk y := fun y hy ↦ by
    have h := exp_shift_ode (ε₁ := ε₁) (α := α) (a := fun t ↦ ε₂ * b t)
      (r := fun t ↦ c t + (k : ℝ) * ε₂ * derivWithin b (Icc (0 : ℝ) 1) t) huk_cd hode hy
    rwa [← mul_assoc α ε₂ (b y)] at h
  have hw_cd : ContDiffOn ℝ 2 w (Icc (0 : ℝ) 1) :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn.mul huk_cd
  have hΨ_cd : ContDiff ℝ 2 Ψ := contDiff_const.add (contDiff_const.mul
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))))
  have hw_bd : ∀ y ∈ Icc (0 : ℝ) 1, |w y| ≤ MB1_in * Ψ y := by
    refine barrier_comparison_abs hε₁ hw_cd (Φ := Ψ) hΨ_cd
      (fun y hy ↦ by linarith [hr_ge1 y (Ioo_subset_Icc_self hy)]) hw_ode ?_ ?_ (fun y hy ↦ ?_)
    · rw [show |w 0| = |uk 0| by simp [w]]
      exact ((hb0.trans (by gcongr)).trans (le_max_left _ _)).trans (le_mul_of_one_le_right
        hMB1_pos.le (le_add_of_nonneg_right (mul_nonneg (pow_nonneg hμ₁.le k) (Real.exp_pos _).le)))
    · have hΨ1 : 1 + μ₁ ^ k = Ψ 1 := by simp [Ψ]
      have he1 : Real.exp (-α * 1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [show |w 1| = Real.exp (-α * 1) * |uk 1| by
        change |Real.exp (-α * 1) * uk 1| = _; rw [abs_mul, abs_of_pos (Real.exp_pos _)], ← hΨ1]
      calc Real.exp (-α * 1) * |uk 1| ≤ 1 * (Cbnd * (1 + μ₁ ^ k)) :=
            mul_le_mul he1 hb1 (abs_nonneg _) zero_le_one
        _ ≤ MB1_in * (1 + μ₁ ^ k) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_right ((le_mul_of_one_le_right hCbnd.le
              (by linarith [pow_nonneg hMμ0_nn k])).trans (le_max_left _ _)) (by positivity)
    · have hexp_eq : ∀ t, -p * μ₁ * (1 - t) = (p * μ₁) * t + (-p * μ₁) := fun t ↦ by ring
      have hΨ_eq : Ψ = fun t ↦ 1 + μ₁ ^ k * Real.exp ((p * μ₁) * t + (-p * μ₁)) :=
        funext fun t ↦ by simp only [Ψ, hexp_eq]
      have hd1 : ∀ z, deriv Ψ z = (p * μ₁) * (μ₁ ^ k * Real.exp (-p * μ₁ * (1 - z))) := fun z ↦ by
        rw [hΨ_eq, (((hasDerivAt_exp_affine (p * μ₁) (-p * μ₁) z).const_mul (μ₁ ^ k)).const_add
          1).deriv, ← hexp_eq z]; ring
      have hd2 : deriv (deriv Ψ) y = (p * μ₁) ^ 2 * (μ₁ ^ k * Real.exp (-p * μ₁ * (1 - y))) := by
        rw [show deriv Ψ = fun z ↦ (p * μ₁) * (μ₁ ^ k * Real.exp ((p * μ₁) * z + (-p * μ₁))) from
          funext fun z ↦ by rw [hd1 z, hexp_eq z],
          (((hasDerivAt_exp_affine (p * μ₁) (-p * μ₁) y).const_mul (μ₁ ^ k)).const_mul
            (p * μ₁)).deriv, ← hexp_eq y]; ring
      rw [hd2, hd1 y]
      have hyI := Ioo_subset_Icc_self hy
      set ry := c y + (k : ℝ) * ε₂ * derivWithin b (Icc (0 : ℝ) 1) y + α * ε₂ * b y - ε₁ * α ^ 2
      have hr1 : 1 ≤ ry := hr_ge1 y hyI
      have hq1 := mu1_quad_le hε₁ hε₂ hlam hβ hb hc hb_ge hc_ge hyI
      have h1 : p * (1 - p) * (ε₂ * b y * μ₁) + (1 - p ^ 2) * c y ≤
          -ε₁ * (p * μ₁) ^ 2 + ε₂ * b y * (p * μ₁) + c y := by
        linarith [mul_le_mul_of_nonneg_left hq1 (sq_nonneg p)]
      have h2 : 2 * ε₁ * α * (p * μ₁) ≤ p * (1 - p) * (ε₂ * b y * μ₁) := by
        have hby : lam * ε₂_min ≤ ε₂ * b y := by
          rw [mul_comm]; exact mul_le_mul hε₂_ge (hb_ge y hyI) hlam.le hε₂.le
        have h2' : 2 * ε₁ * α ≤ (1 - p) * (ε₂ * b y) := h2ε₁α.trans (by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hby (sub_nonneg.mpr hp.2.le))
        linarith [mul_le_mul_of_nonneg_right h2' (mul_pos hp.1 hμ₁).le]
      have h3 : 0 ≤ (1 - p ^ 2) * c y := mul_nonneg
        (sub_nonneg.mpr (pow_le_one₀ hp.1.le hp.2.le)) (hβ.le.trans (hc_ge y hyI))
      have hcoef : 1 ≤ -ε₁ * (p * μ₁) ^ 2 + (ε₂ * b y - 2 * ε₁ * α) * (p * μ₁) + ry := by
        simp only [ry]; linarith [(abs_le.mp (hkb y hyI)).1, hαb y hyI]
      set e1 := μ₁ ^ k * Real.exp (-p * μ₁ * (1 - y))
      have he1 : 0 ≤ e1 := mul_nonneg (pow_nonneg hμ₁.le k) (Real.exp_pos _).le
      have hL_ge : Ψ y ≤ -ε₁ * ((p * μ₁) ^ 2 * e1) + (ε₂ * b y - 2 * ε₁ * α) * ((p * μ₁) * e1) +
          ry * Ψ y := by
        have hsplit : -ε₁ * ((p * μ₁) ^ 2 * e1) + (ε₂ * b y - 2 * ε₁ * α) * ((p * μ₁) * e1) +
            ry * Ψ y = ry + (-ε₁ * (p * μ₁) ^ 2 + (ε₂ * b y - 2 * ε₁ * α) * (p * μ₁) + ry) * e1 :=
          by simp only [Ψ, e1]; ring
        rw [hsplit, show Ψ y = 1 + e1 from rfl]; linarith [mul_le_mul_of_nonneg_right hcoef he1]
      have hμ0_term : μ₀ ^ k * Real.exp (-p * μ₀ * y) ≤ Mμ0 ^ k :=
        (mul_le_of_le_one_right (pow_nonneg hμ₀.le k) (Real.exp_le_one_iff.mpr (by
          rw [neg_mul, neg_mul]
          exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hp.1.le hμ₀.le) hy.1.le)))).trans
          (pow_le_pow_left₀ hμ₀.le hμ₀_le k)
      have hΨ_ge : 1 + μ₀ ^ k * Real.exp (-p * μ₀ * y) + e1 ≤ (1 + Mμ0 ^ k) * Ψ y := by
        have hnn : 0 ≤ Mμ0 ^ k * e1 := mul_nonneg (pow_nonneg hMμ0_nn k) he1
        have heq : (1 + Mμ0 ^ k) * Ψ y = 1 + Mμ0 ^ k + e1 + Mμ0 ^ k * e1 := by
          simp only [Ψ, e1]; ring
        linarith
      have he_ay : Real.exp (-α * y) ≤ 1 := Real.exp_le_one_iff.mpr (by
        rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hα_pos.le hy.1.le))
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-α * y) * |gk y| ≤ 1 * (Cg * ((1 + Mμ0 ^ k) * Ψ y)) :=
            mul_le_mul he_ay ((hgk y hyI).trans (mul_le_mul_of_nonneg_left hΨ_ge hCg_nn))
              (abs_nonneg _) zero_le_one
        _ ≤ MB1_in * Ψ y := by
            rw [one_mul, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg zero_le_one he1)
        _ ≤ _ := mul_le_mul_of_nonneg_left hL_ge hMB1_pos.le
  have hrew : |uk x| = Real.exp (α * x) * |w x| := by
    simp only [w, abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [← mul_assoc, ← Real.exp_add, show α * x + -α * x = 0 by ring, Real.exp_zero, one_mul]
  have hΨ_le : Ψ x ≤ 1 + μ₀ ^ k * Real.exp (-p * μ₀ * x) +
      μ₁ ^ k * Real.exp (-p * μ₁ * (1 - x)) := by
    simp only [Ψ]; linarith [mul_nonneg (pow_nonneg hμ₀.le k) (Real.exp_pos (-p * μ₀ * x)).le]
  rw [hrew]
  calc Real.exp (α * x) * |w x| ≤ Real.exp α * (MB1_in * Ψ x) :=
        mul_le_mul (Real.exp_le_exp.mpr (mul_le_of_le_one_right hα_pos.le hx.2)) (hw_bd x hx)
          (abs_nonneg _) (Real.exp_pos α).le
    _ = (Real.exp α * MB1_in) * Ψ x := by ring
    _ ≤ (Real.exp α * MB1_in) * _ := mul_le_mul_of_nonneg_left hΨ_le (by positivity)

/-! ### 1. Lemma 1: Parameter-Uniform Derivative Bounds -/

/-- **Lemma 1**: If `b, c, f ∈ C^q([0, 1])` with `q ≥ 1`, `b ≥ λ > 0`, `c ≥ β > 0`,
and `p, κ ∈ (0, 1)`, then there exists a constant `C > 0` independent of `ε₁, ε₂ > 0` such that
whenever `q ‖b'‖_{L^∞(0,1)} ε₂ ≤ κ(1 - p)` and `u` is a classical solution of
`-ε₁ u'' + ε₂ b u' + c u = f` with `u(0) = u(1) = 0`, we have
`|u^{(k)}(x)| ≤ C (1 + μ₀^k e^{-p μ₀ x} + μ₁^k e^{-p μ₁ (1 - x)})` for all `0 ≤ k ≤ q` and
`x ∈ [0, 1]`. -/
theorem solution_deriv_bounds
    {b c f : ℝ → ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hb : ContDiffOn ℝ q b (Icc (0 : ℝ) 1))
    (hc : ContDiffOn ℝ q c (Icc (0 : ℝ) 1))
    (hf : ContDiffOn ℝ q f (Icc (0 : ℝ) 1))
    {lam β p κ : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    (hb_ge : ∀ x ∈ Icc (0 : ℝ) 1, lam ≤ b x)
    (hc_ge : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ c x)
    (hp : p ∈ Ioo (0 : ℝ) 1) (hκ : κ ∈ Ioo (0 : ℝ) 1) :
    ∃ C > 0, ∀ {ε₁ ε₂ : ℝ} {u : ℝ → ℝ},
      0 < ε₁ → 0 < ε₂ →
      (q : ℝ) * supNormOn (deriv b) * ε₂ ≤ κ * (1 - p) →
      IsClassicalSolution ε₁ ε₂ b c f u →
      ∀ k ≤ q, ∀ x ∈ Icc (0 : ℝ) 1,
        |iteratedDerivWithin k u (Icc (0 : ℝ) 1) x| ≤
          C * (1 + (mu0 ε₁ ε₂ b c) ^ k * Real.exp (-p * mu0 ε₁ ε₂ b c * x) +
            (mu1 ε₁ ε₂ b c) ^ k * Real.exp (-p * mu1 ε₁ ε₂ b c * (1 - x))) := by
  obtain ⟨hMb'_nn, hMb'⟩ := supNormOn_deriv_nonneg (hb.of_le (by exact_mod_cast hq))
  obtain ⟨Cb, hCb_nn, hCb⟩ := eps2_mul_iteratedDerivWithin_b_bound hq hb hp hκ
  obtain ⟨Mc, hMc_nn, hMc⟩ := exists_all_deriv_bound hc
  obtain ⟨Mf, hMf_nn, hMf⟩ := exists_all_deriv_bound hf
  obtain ⟨Cb1, hCb1_pos, hCb1⟩ := boundary_deriv1_bounds hb.continuousOn hc.continuousOn
    hf.continuousOn hlam hβ hb_ge hc_ge
  suffices hind : ∀ m ≤ q, ∃ Cm > 0, ∀ {ε₁ ε₂ : ℝ} {u : ℝ → ℝ}, 0 < ε₁ → 0 < ε₂ →
      (q : ℝ) * supNormOn (deriv b) * ε₂ ≤ κ * (1 - p) →
      IsClassicalSolution ε₁ ε₂ b c f u →
      ∀ k ≤ m, ∀ x ∈ Icc (0 : ℝ) 1,
        |iteratedDerivWithin k u (Icc (0 : ℝ) 1) x| ≤
          Cm * (1 + (mu0 ε₁ ε₂ b c) ^ k * Real.exp (-p * mu0 ε₁ ε₂ b c * x) +
            (mu1 ε₁ ε₂ b c) ^ k * Real.exp (-p * mu1 ε₁ ε₂ b c * (1 - x))) from hind q le_rfl
  intro m hm
  induction m with
  | zero =>
    refine ⟨max 1 (Mf / β), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      fun {ε₁ ε₂ u} hε₁ _ _ hu k hk x hx ↦ ?_⟩
    rw [Nat.le_zero.mp hk, iteratedDerivWithin_zero, pow_zero, pow_zero]
    have h0 := classicalSolution_abs_le hε₁ hβ hMf_nn hc_ge
      (fun y hy ↦ by simpa using hMf 0 (Nat.zero_le q) y hy) hu x hx
    exact (h0.trans (le_max_right 1 _)).trans (le_mul_of_one_le_right (by positivity) (by
      linarith [Real.exp_pos (-p * mu0 ε₁ ε₂ b c * x),
        Real.exp_pos (-p * mu1 ε₁ ε₂ b c * (1 - x))]))
  | succ m ih =>
    obtain ⟨Cprev, hCp_pos, hCp⟩ := ih (Nat.le_of_succ_le hm)
    set k := m + 1
    have hCbnd_ex : ∃ Cbnd > 0, ∀ {ε₁ ε₂ : ℝ} {u : ℝ → ℝ}, 0 < ε₁ → 0 < ε₂ →
        (q : ℝ) * supNormOn (deriv b) * ε₂ ≤ κ * (1 - p) →
        IsClassicalSolution ε₁ ε₂ b c f u →
        |iteratedDerivWithin k u (Icc (0 : ℝ) 1) 0| ≤ Cbnd * (1 + (mu0 ε₁ ε₂ b c) ^ k) ∧
        |iteratedDerivWithin k u (Icc (0 : ℝ) 1) 1| ≤ Cbnd * (1 + (mu1 ε₁ ε₂ b c) ^ k) := by
      rcases eq_or_ne m 0 with rfl | hm0
      · refine ⟨Cb1, hCb1_pos, fun {ε₁ ε₂ u} hε₁ hε₂ _ hu ↦ ?_⟩
        obtain ⟨h0, h1⟩ := hCb1 hε₁ hε₂ hu
        rw [iteratedDerivWithin_one, pow_one, pow_one]
        exact ⟨h0.trans (by nlinarith), h1.trans (by nlinarith)⟩
      · obtain ⟨Cbnd, hCbnd_pos, hCbnd⟩ := boundary_deriv_ge2 (k := k) hq (by omega) hm hb hc hf
          hlam hβ hCp_pos hb_ge hc_ge hp hκ
        exact ⟨Cbnd, hCbnd_pos, fun {ε₁ ε₂ u} hε₁ hε₂ hε₂_le hu ↦
          hCbnd hε₁ hε₂ hε₂_le hu fun j hj x hx ↦ hCp hε₁ hε₂ hε₂_le hu j (by omega) x hx⟩
    obtain ⟨Cbnd, hCbnd_pos, hCbnd⟩ := hCbnd_ex
    let Wg : ℝ := ((Finset.range m).sum fun j ↦ (k.choose (j + 2) : ℝ) * Cb) +
      ((Finset.range (m + 1)).sum fun j ↦ (k.choose (j + 1) : ℝ) * Mc)
    have hWg_nn : 0 ≤ Wg := add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
    let Cg : ℝ := Mf + Wg * (3 * Cprev); have hCg_nn : 0 ≤ Cg := by positivity
    let cA : ℝ := (1 - κ) * (1 - p) * β; let MA : ℝ := max Cbnd (Cg / cA)
    have hkb_gen : ∀ {ε₂ B0 : ℝ}, 0 < ε₂ → (q : ℝ) * supNormOn (deriv b) * ε₂ ≤ B0 →
        ∀ x ∈ Icc (0 : ℝ) 1, |(k : ℝ) * ε₂ * derivWithin b (Icc (0 : ℝ) 1) x| ≤ B0 := by
      intro ε₂ B0 hε₂ hle x hx
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_of_pos hε₂]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hε₂.le) (hMb' x hx)
        (abs_nonneg _) (by positivity)).trans (by linarith)
    have hRegA_fn : ∀ {ε₁ ε₂ : ℝ} {u : ℝ → ℝ}, 0 < ε₁ → 0 < ε₂ →
        (q : ℝ) * supNormOn (deriv b) * ε₂ ≤ κ * (1 - p) →
        (q : ℝ) * supNormOn (deriv b) * ε₂ ≤ κ * (1 - p) * β →
        IsClassicalSolution ε₁ ε₂ b c f u →
        ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin k u (Icc (0 : ℝ) 1) x| ≤ MA * (1 +
          (mu0 ε₁ ε₂ b c) ^ k * Real.exp (-p * mu0 ε₁ ε₂ b c * x) +
          (mu1 ε₁ ε₂ b c) ^ k * Real.exp (-p * mu1 ε₁ ε₂ b c * (1 - x))) := by
      intro ε₁ ε₂ u hε₁ hε₂ hε₂_le hRegA hu
      obtain ⟨gk, huk_cd, hode, hgk⟩ := diff_ode_Lk_step hε₁ hε₂ hlam hβ hp hCp_pos hCb_nn hMc_nn
        hMf_nn hm hb hc hf hb_ge hc_ge hu (hCb hε₂ hε₂_le) hMc hMf (hCp hε₁ hε₂ hε₂_le hu)
      obtain ⟨hb0, hb1⟩ := hCbnd hε₁ hε₂ hε₂_le hu
      exact regimeA_step hε₁ hε₂ hlam hβ hp hκ hCbnd_pos hb.continuousOn hc.continuousOn
        hb_ge hc_ge huk_cd (hkb_gen hε₂ hRegA) hode hb0 hb1 hgk
    suffices hk_step : ∃ Mk > 0, ∀ {ε₁ ε₂ : ℝ} {u : ℝ → ℝ}, 0 < ε₁ → 0 < ε₂ →
        (q : ℝ) * supNormOn (deriv b) * ε₂ ≤ κ * (1 - p) → IsClassicalSolution ε₁ ε₂ b c f u →
        ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin k u (Icc (0 : ℝ) 1) x| ≤ Mk * (1 +
          (mu0 ε₁ ε₂ b c) ^ k * Real.exp (-p * mu0 ε₁ ε₂ b c * x) +
          (mu1 ε₁ ε₂ b c) ^ k * Real.exp (-p * mu1 ε₁ ε₂ b c * (1 - x))) by
      obtain ⟨Mk, hMk_pos, hMk⟩ := hk_step
      refine ⟨max Cprev Mk, lt_of_lt_of_le hCp_pos (le_max_left _ _),
        fun {ε₁ ε₂ u} hε₁ hε₂ hε₂_le hu j hj x hx ↦ ?_⟩
      have hμ₀ := mu0_pos hε₁ hε₂ hlam hβ hb.continuousOn hc.continuousOn hb_ge hc_ge
      have hμ₁ := mu1_pos hε₁ hε₂ hlam hβ hb.continuousOn hc.continuousOn hb_ge hc_ge
      have hΦ_nn : 0 ≤ 1 + (mu0 ε₁ ε₂ b c) ^ j * Real.exp (-p * mu0 ε₁ ε₂ b c * x) +
          (mu1 ε₁ ε₂ b c) ^ j * Real.exp (-p * mu1 ε₁ ε₂ b c * (1 - x)) := by
        linarith [show 0 ≤ (mu0 ε₁ ε₂ b c) ^ j * Real.exp (-p * mu0 ε₁ ε₂ b c * x) by positivity,
          show 0 ≤ (mu1 ε₁ ε₂ b c) ^ j * Real.exp (-p * mu1 ε₁ ε₂ b c * (1 - x)) by positivity]
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · exact (hCp hε₁ hε₂ hε₂_le hu j (Nat.lt_succ_iff.mp hlt) x hx).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hΦ_nn)
      · exact (hMk hε₁ hε₂ hε₂_le hu x hx).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hΦ_nn)
    by_cases hMb'_pos : 0 < supNormOn (deriv b)
    · have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
      have hp1 : 0 < 1 - p := sub_pos.mpr hp.2; have hκ0 : 0 < κ := hκ.1
      let ε₂_min : ℝ := κ * (1 - p) * β / ((q : ℝ) * supNormOn (deriv b))
      let ε₂_max : ℝ := κ * (1 - p) / ((q : ℝ) * supNormOn (deriv b))
      have hε₂_min_pos : 0 < ε₂_min := by positivity
      have hε₂_max_pos : 0 < ε₂_max := by positivity
      let Mμ0 : ℝ := Mc / (lam * ε₂_min); have hMμ0_nn : 0 ≤ Mμ0 := by positivity
      let α : ℝ := (κ * (1 - p) + 2) / (ε₂_min * lam)
      have hα_pos : 0 < α := div_pos (by nlinarith) (mul_pos hε₂_min_pos hlam)
      let ε₁_0 : ℝ := min (1 / α ^ 2) ((1 - p) * lam * ε₂_min / (2 * α))
      have hε₁0_pos : 0 < ε₁_0 := lt_min (by positivity) (by positivity)
      obtain ⟨MB2, hMB2_pos, hMB2⟩ := classicalSolution_deriv_bounds_uniformly_elliptic hb hc hf hβ
        hε₁0_pos hε₂_max_pos.le hc_ge
      let MB1 : ℝ := Real.exp α * max (Cbnd * (1 + Mμ0 ^ k)) (Cg * (1 + Mμ0 ^ k))
      refine ⟨max MA (max MB1 MB2), lt_of_lt_of_le (lt_of_lt_of_le hCbnd_pos (le_max_left _ _))
        (le_max_left _ _), fun {ε₁ ε₂ u} hε₁ hε₂ hε₂_le hu x hx ↦ ?_⟩
      have hμ₀ := mu0_pos hε₁ hε₂ hlam hβ hb.continuousOn hc.continuousOn hb_ge hc_ge
      have hμ₁ := mu1_pos hε₁ hε₂ hlam hβ hb.continuousOn hc.continuousOn hb_ge hc_ge
      have hΦ_ge1 : 1 ≤ 1 + (mu0 ε₁ ε₂ b c) ^ k * Real.exp (-p * mu0 ε₁ ε₂ b c * x) +
          (mu1 ε₁ ε₂ b c) ^ k * Real.exp (-p * mu1 ε₁ ε₂ b c * (1 - x)) := by
        linarith [show 0 ≤ (mu0 ε₁ ε₂ b c) ^ k * Real.exp (-p * mu0 ε₁ ε₂ b c * x) by positivity,
          show 0 ≤ (mu1 ε₁ ε₂ b c) ^ k * Real.exp (-p * mu1 ε₁ ε₂ b c * (1 - x)) by positivity]
      by_cases hRegA : (q : ℝ) * supNormOn (deriv b) * ε₂ ≤ κ * (1 - p) * β
      · exact (hRegA_fn hε₁ hε₂ hε₂_le hRegA hu x hx).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
      · push Not at hRegA
        have hε₂_ge : ε₂_min ≤ ε₂ := (div_le_iff₀ (by positivity)).mpr (by linarith)
        have hε₂_le' : ε₂ ≤ ε₂_max := (le_div_iff₀ (by positivity)).mpr (by linarith)
        by_cases hB1 : ε₁ ≤ ε₁_0
        · obtain ⟨gk, huk_cd, hode, hgk⟩ := diff_ode_Lk_step hε₁ hε₂ hlam hβ hp hCp_pos hCb_nn
            hMc_nn hMf_nn hm hb hc hf hb_ge hc_ge hu (hCb hε₂ hε₂_le) hMc hMf
            (hCp hε₁ hε₂ hε₂_le hu)
          obtain ⟨hb0, hb1⟩ := hCbnd hε₁ hε₂ hε₂_le hu
          have hμ₀_le : mu0 ε₁ ε₂ b c ≤ Mμ0 := by
            have hq0 := mu0_quad_le hε₁ hε₂ hlam hβ hb.continuousOn hc.continuousOn hb_ge hc_ge
              (left_mem_Icc.2 zero_le_one)
            have hc0 : c 0 ≤ Mc := (le_abs_self _).trans
              (by simpa using hMc 0 (Nat.zero_le q) 0 (left_mem_Icc.2 zero_le_one))
            have hprod : lam * ε₂_min ≤ ε₂ * b 0 := by
              rw [mul_comm]
              exact mul_le_mul hε₂_ge (hb_ge 0 (left_mem_Icc.2 zero_le_one)) hlam.le hε₂.le
            exact (le_div_iff₀ (by positivity)).mpr (by
              nlinarith [mul_nonneg hε₁.le (sq_nonneg (mu0 ε₁ ε₂ b c))])
          exact (regimeB1_step hε₁ hε₂ hlam hβ hp hκ hε₂_ge hε₂_min_pos hMμ0_nn rfl
            ((le_div_iff₀ (by positivity)).mp (hB1.trans (min_le_left _ _)))
            (by linarith [(le_div_iff₀ (by positivity)).mp (hB1.trans (min_le_right _ _))])
            hCbnd_pos hCg_nn hb.continuousOn hc.continuousOn hb_ge hc_ge hμ₀_le huk_cd
            (hkb_gen hε₂ hε₂_le) hode hb0 hb1 hgk x hx).trans
            (mul_le_mul_of_nonneg_right ((le_max_left MB1 MB2).trans (le_max_right MA _))
              (by linarith))
        · push Not at hB1
          exact ((hMB2 hB1 hε₂ hε₂_le' hu k hm x hx).trans
            ((le_max_right MB1 MB2).trans (le_max_right MA _))).trans
            (le_mul_of_one_le_right (lt_of_lt_of_le (lt_of_lt_of_le hCbnd_pos (le_max_left _ _))
              (le_max_left _ _)).le hΦ_ge1)
    · have hzero : supNormOn (deriv b) = 0 := le_antisymm (not_lt.mp hMb'_pos) hMb'_nn
      refine ⟨MA, lt_of_lt_of_le hCbnd_pos (le_max_left _ _),
        fun {ε₁ ε₂ u} hε₁ hε₂ hε₂_le hu x hx ↦ hRegA_fn hε₁ hε₂ hε₂_le (by
          rw [hzero, mul_zero, zero_mul]
          exact mul_nonneg (mul_nonneg hκ.1.le (sub_nonneg.mpr hp.2.le)) hβ.le) hu x hx⟩

/-- Open-interval corollary of Lemma 1 stated with `iteratedDeriv`. -/
theorem solution_iteratedDeriv_bounds {b c f : ℝ → ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hb : ContDiffOn ℝ q b (Icc (0 : ℝ) 1)) (hc : ContDiffOn ℝ q c (Icc (0 : ℝ) 1))
    (hf : ContDiffOn ℝ q f (Icc (0 : ℝ) 1)) {lam β p κ : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    (hb_ge : ∀ x ∈ Icc (0 : ℝ) 1, lam ≤ b x) (hc_ge : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ c x)
    (hp : p ∈ Ioo (0 : ℝ) 1) (hκ : κ ∈ Ioo (0 : ℝ) 1) :
    ∃ C > 0, ∀ {ε₁ ε₂ : ℝ} {u : ℝ → ℝ}, 0 < ε₁ → 0 < ε₂ →
      (q : ℝ) * supNormOn (deriv b) * ε₂ ≤ κ * (1 - p) → IsClassicalSolution ε₁ ε₂ b c f u →
      ∀ k ≤ q, ∀ x ∈ Ioo (0 : ℝ) 1, |iteratedDeriv k u x| ≤ C * (1 +
        (mu0 ε₁ ε₂ b c) ^ k * Real.exp (-p * mu0 ε₁ ε₂ b c * x) +
        (mu1 ε₁ ε₂ b c) ^ k * Real.exp (-p * mu1 ε₁ ε₂ b c * (1 - x))) := by
  obtain ⟨C, hC_pos, hC⟩ := solution_deriv_bounds hq hb hc hf hlam hβ hb_ge hc_ge hp hκ
  refine ⟨C, hC_pos, fun {ε₁ ε₂ u} hε₁ hε₂ hε₂_le hu k hk x hx ↦ ?_⟩
  rw [← iteratedDerivWithin_Icc_eq_iteratedDeriv k u hx]
  exact hC hε₁ hε₂ hε₂_le hu k hk x (Ioo_subset_Icc_self hx)

/-! ### 2. Shishkin Decomposition (Eqs. (6)–(7)) -/

private def iterPrim (a : ℝ) (g : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => g x
  | m + 1, x => ∫ t in a..x, iterPrim a g m t

private theorem iterPrim_contDiffOn {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    ∀ m : ℕ, ContDiffOn ℝ m (iterPrim a g m) (Icc (0 : ℝ) 1) ∧
      ∀ j ≤ m, EqOn (iteratedDerivWithin j (iterPrim a g m) (Icc (0 : ℝ) 1))
        (iterPrim a g (m - j)) (Icc (0 : ℝ) 1) := by
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  intro m
  induction m with
  | zero => exact ⟨contDiffOn_zero.mpr hg, fun j hj x _ ↦ by rw [Nat.le_zero.mp hj]; simp⟩
  | succ m ih =>
    obtain ⟨hm_cd, hm_der⟩ := ih
    have hderiv : ∀ x ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (iterPrim a g (m + 1)) (iterPrim a g m x) (Icc (0 : ℝ) 1) x := by
      intro x hx; have : Fact (x ∈ Icc (0 : ℝ) 1) := ⟨hx⟩
      exact intervalIntegral.integral_hasDerivWithinAt_right
        ((hm_cd.continuousOn.intervalIntegrable_of_Icc zero_le_one).mono_set
          (uIcc_subset_uIcc (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ha)
            (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx)))
        (hm_cd.continuousOn.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
        (hm_cd.continuousOn x hx)
    have hdw : EqOn (derivWithin (iterPrim a g (m + 1)) (Icc (0 : ℝ) 1))
        (iterPrim a g m) (Icc (0 : ℝ) 1) := fun x hx ↦ (hderiv x hx).derivWithin (hud x hx)
    have hcd : ContDiffOn ℝ (m + 1 : ℕ) (iterPrim a g (m + 1)) (Icc (0 : ℝ) 1) := by
      rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hud]
      exact ⟨fun x hx ↦ (hderiv x hx).differentiableWithinAt, by simp, hm_cd.congr hdw⟩
    refine ⟨hcd, fun j hj x hx ↦ ?_⟩
    cases j with
    | zero => simp
    | succ j =>
      rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hdw hx,
        hm_der j (Nat.le_of_succ_le_succ hj) hx, Nat.succ_sub_succ]

private theorem iterPrim_exp_bound {a p C μ : ℝ} {q : ℕ} {ψ w : ℝ → ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hp : 0 < p) (hC : 0 < C) (hμ : 0 < μ)
    (hψ_cont : ContinuousOn ψ (Icc (0 : ℝ) 1)) (hw_cont : ContinuousOn w (Icc (0 : ℝ) 1))
    (hw_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t)
    (hψ_bd : ∀ x ∈ Icc (0 : ℝ) 1, |ψ x| ≤ C * μ ^ q * w x)
    (hint_w : ∀ x ∈ Icc (0 : ℝ) 1, |∫ t in a..x, w t| ≤ w x / (p * μ)) :
    ∀ m ≤ q, ∀ x ∈ Icc (0 : ℝ) 1, |iterPrim a ψ m x| ≤ (C / p ^ m) * μ ^ (q - m) * w x := by
  intro m hm
  induction m with
  | zero => intro x hx; simpa [iterPrim] using hψ_bd x hx
  | succ m ih =>
    intro x hx
    have hprev := ih (Nat.le_of_succ_le hm)
    have hcont := (iterPrim_contDiffOn ha hψ_cont m).1.continuousOn
    set K := (C / p ^ m) * μ ^ (q - m); have hK_nn : 0 ≤ K := by positivity
    have hmono : ∀ {p₁ p₂ : ℝ}, p₁ ≤ p₂ → Icc p₁ p₂ ⊆ Icc (0 : ℝ) 1 →
        |∫ t in p₁..p₂, iterPrim a ψ m t| ≤ K * ∫ t in p₁..p₂, w t := fun hp12 hsub ↦ by
      rw [← intervalIntegral.integral_const_mul]
      exact (intervalIntegral.abs_integral_le_integral_abs hp12).trans
        (intervalIntegral.integral_mono_on hp12
          ((hcont.abs.mono hsub).intervalIntegrable_of_Icc hp12)
          (((continuousOn_const.mul hw_cont).mono hsub).intervalIntegrable_of_Icc hp12)
          fun t ht ↦ hprev t (hsub ht))
    have hstep : |∫ t in a..x, iterPrim a ψ m t| ≤ K * |∫ t in a..x, w t| := by
      rcases le_total a x with hle | hle
      · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hle fun t ht ↦
          hw_nn t (Icc_subset_Icc ha.1 hx.2 ht))]
        exact hmono hle (Icc_subset_Icc ha.1 hx.2)
      · rw [intervalIntegral.integral_symm x a, abs_neg, intervalIntegral.integral_symm x a,
          abs_neg, abs_of_nonneg (intervalIntegral.integral_nonneg hle fun t ht ↦
            hw_nn t (Icc_subset_Icc hx.1 ha.2 ht))]
        exact hmono hle (Icc_subset_Icc hx.1 ha.2)
    have hpow : μ ^ (q - m) = μ ^ (q - (m + 1)) * μ := by
      rw [← pow_succ, show q - (m + 1) + 1 = q - m by omega]
    rw [iterPrim]
    calc |∫ t in a..x, iterPrim a ψ m t| ≤ K * (w x / (p * μ)) :=
          hstep.trans (mul_le_mul_of_nonneg_left (hint_w x hx) hK_nn)
      _ = (C / p ^ (m + 1)) * μ ^ (q - (m + 1)) * w x := by
          simp only [K]; rw [hpow, pow_succ]; field_simp

/-- Abstract Linß (2001) Shishkin decomposition: any `C^q([0, 1])` function satisfying
`|u^{(k)}(x)| ≤ C (1 + μ₀^k e^{-p μ₀ x} + μ₁^k e^{-p μ₁ (1 - x)})` decomposes as
`u = S + E₀ + E₁` with separate regular and boundary-layer derivative bounds (Eqs. (6)–(7)). -/
theorem shishkin_decomposition_of_deriv_bounds {q : ℕ} {p C μ₀ μ₁ : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) (hC : 0 < C) (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ q u (Icc (0 : ℝ) 1))
    (hbd : ∀ k ≤ q, ∀ x ∈ Icc (0 : ℝ) 1,
      |iteratedDerivWithin k u (Icc (0 : ℝ) 1) x| ≤
        C * (1 + μ₀ ^ k * Real.exp (-p * μ₀ * x) + μ₁ ^ k * Real.exp (-p * μ₁ * (1 - x)))) :
    let Kexp := (q.factorial : ℝ) / (p / 2) ^ q
    let CS := max (C / p ^ q) (2 * C * (1 + 2 * (1 + p⁻¹ ^ q) * Kexp))
    ∃ S E₀ E₁ : ℝ → ℝ, ContDiffOn ℝ q S (Icc (0 : ℝ) 1) ∧ ContDiffOn ℝ q E₀ (Icc (0 : ℝ) 1) ∧
      ContDiffOn ℝ q E₁ (Icc (0 : ℝ) 1) ∧ (∀ x, u x = S x + E₀ x + E₁ x) ∧
      (∀ k ≤ q, ∀ x ∈ Icc (0 : ℝ) 1,
        |iteratedDerivWithin k S (Icc (0 : ℝ) 1) x| ≤ CS ∧
        |iteratedDerivWithin k E₀ (Icc (0 : ℝ) 1) x| ≤ CS * μ₀ ^ k * Real.exp (-p * μ₀ * x) ∧
        |iteratedDerivWithin k E₁ (Icc (0 : ℝ) 1) x| ≤
          CS * μ₁ ^ k * Real.exp (-p * μ₁ * (1 - x))) := by
  intro Kexp CS
  have hp0 : 0 < p := hp.1
  set g : ℝ → ℝ := iteratedDerivWithin q u (Icc (0 : ℝ) 1)
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) :=
    (iteratedDerivWithin_Icc_contDiffOn hu le_rfl).continuousOn
  set D : ℝ → ℝ := fun x ↦ 1 + μ₀ ^ q * Real.exp (-p * μ₀ * x) +
    μ₁ ^ q * Real.exp (-p * μ₁ * (1 - x))
  have hD_ge1 : ∀ x, 1 ≤ D x := fun x ↦
    le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hD_cont : Continuous D := by fun_prop
  set ψ₀ : ℝ → ℝ := fun x ↦ g x * (μ₀ ^ q * Real.exp (-p * μ₀ * x)) / D x
  set ψ₁ : ℝ → ℝ := fun x ↦ g x * (μ₁ ^ q * Real.exp (-p * μ₁ * (1 - x))) / D x
  have hψ₀_cont : ContinuousOn ψ₀ (Icc (0 : ℝ) 1) :=
    (hg_cont.mul (by fun_prop : Continuous fun x ↦
      μ₀ ^ q * Real.exp (-p * μ₀ * x)).continuousOn).div hD_cont.continuousOn
      fun x _ ↦ (zero_lt_one.trans_le (hD_ge1 x)).ne'
  have hψ₁_cont : ContinuousOn ψ₁ (Icc (0 : ℝ) 1) :=
    (hg_cont.mul (by fun_prop : Continuous fun x ↦
      μ₁ ^ q * Real.exp (-p * μ₁ * (1 - x))).continuousOn).div hD_cont.continuousOn
      fun x _ ↦ (zero_lt_one.trans_le (hD_ge1 x)).ne'
  have hsplit_bd : ∀ {x t : ℝ}, x ∈ Icc (0 : ℝ) 1 → 0 < t → |g x * t / D x| ≤ C * t :=
    fun {x t} hx ht ↦ by
      have hD_pos : 0 < D x := zero_lt_one.trans_le (hD_ge1 x)
      rw [abs_div, abs_mul, abs_of_pos hD_pos, abs_of_pos ht, div_le_iff₀ hD_pos]
      exact (mul_le_mul_of_nonneg_right (hbd q le_rfl x hx) ht.le).trans_eq (by ring)
  have hF_bd := iterPrim_exp_bound (right_mem_Icc.2 zero_le_one) hp0 hC hμ₀ hψ₀_cont
    (by fun_prop : Continuous fun t ↦ Real.exp (-p * μ₀ * t)).continuousOn
    (fun _ _ ↦ (Real.exp_pos _).le)
    (fun x hx ↦ by rw [mul_assoc]; exact hsplit_bd hx (mul_pos (pow_pos hμ₀ q) (Real.exp_pos _)))
    fun x hx ↦ by
      have hne0 : -p * μ₀ ≠ 0 := by rw [neg_mul]; exact neg_ne_zero.mpr (mul_pos hp0 hμ₀).ne'
      rw [intervalIntegral.integral_symm x 1, abs_neg,
        abs_of_nonneg (intervalIntegral.integral_nonneg hx.2 fun _ _ ↦ (Real.exp_pos _).le),
        show (fun t ↦ Real.exp (-p * μ₀ * t)) = fun t ↦ Real.exp ((-p * μ₀) * t + 0) from
          funext fun t ↦ by ring_nf,
        integral_exp_affine hne0 0 x 1, add_zero, add_zero,
        show -p * μ₀ = -(p * μ₀) by ring, div_neg, neg_div', neg_sub]
      exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) (by positivity)
  have hG_bd := iterPrim_exp_bound (left_mem_Icc.2 zero_le_one) hp0 hC hμ₁ hψ₁_cont
    (by fun_prop : Continuous fun t ↦ Real.exp (-p * μ₁ * (1 - t))).continuousOn
    (fun _ _ ↦ (Real.exp_pos _).le)
    (fun x hx ↦ by rw [mul_assoc]; exact hsplit_bd hx (mul_pos (pow_pos hμ₁ q) (Real.exp_pos _)))
    fun x hx ↦ by
      rw [abs_of_nonneg (intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ (Real.exp_pos _).le),
        show (fun t ↦ Real.exp (-p * μ₁ * (1 - t))) =
          fun t ↦ Real.exp ((p * μ₁) * t + (-p * μ₁)) from funext fun t ↦ by ring_nf,
        integral_exp_affine (show p * μ₁ ≠ 0 by positivity) (-p * μ₁) 0 x,
        show p * μ₁ * x + -p * μ₁ = -p * μ₁ * (1 - x) by ring]
      exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) (by positivity)
  set E₀ := iterPrim 1 ψ₀ q; set E₁ := iterPrim 0 ψ₁ q
  set S : ℝ → ℝ := fun x ↦ u x - E₀ x - E₁ x
  obtain ⟨hE₀_cd, hE₀_der⟩ := iterPrim_contDiffOn (right_mem_Icc.2 zero_le_one) hψ₀_cont q
  obtain ⟨hE₁_cd, hE₁_der⟩ := iterPrim_contDiffOn (left_mem_Icc.2 zero_le_one) hψ₁_cont q
  have hS_cd : ContDiffOn ℝ q S (Icc (0 : ℝ) 1) := (hu.sub hE₀_cd).sub hE₁_cd
  have hp_div : ∀ k ≤ q, C / p ^ (q - k) ≤ C / p ^ q := fun k hk ↦
    div_le_div_of_nonneg_left hC.le (pow_pos hp0 q)
      (pow_le_pow_of_le_one hp0.le hp.2.le (Nat.sub_le q k))
  have hE₀_k : ∀ k ≤ q, ∀ x ∈ Icc (0 : ℝ) 1,
      |iteratedDerivWithin k E₀ (Icc (0 : ℝ) 1) x| ≤
        (C / p ^ q) * μ₀ ^ k * Real.exp (-p * μ₀ * x) := fun k hk x hx ↦ by
    rw [hE₀_der k hk hx]
    have h1 := hF_bd (q - k) (Nat.sub_le q k) x hx; rw [Nat.sub_sub_self hk] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hp_div k hk) (pow_nonneg hμ₀.le k)) (Real.exp_pos _).le)
  have hE₁_k : ∀ k ≤ q, ∀ x ∈ Icc (0 : ℝ) 1,
      |iteratedDerivWithin k E₁ (Icc (0 : ℝ) 1) x| ≤
        (C / p ^ q) * μ₁ ^ k * Real.exp (-p * μ₁ * (1 - x)) := fun k hk x hx ↦ by
    rw [hE₁_der k hk hx]
    have h1 := hG_bd (q - k) (Nat.sub_le q k) x hx; rw [Nat.sub_sub_self hk] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hp_div k hk) (pow_nonneg hμ₁.le k)) (Real.exp_pos _).le)
  have hS_der : ∀ k ≤ q, ∀ x ∈ Icc (0 : ℝ) 1,
      iteratedDerivWithin k S (Icc (0 : ℝ) 1) x = iteratedDerivWithin k u (Icc (0 : ℝ) 1) x -
        iteratedDerivWithin k E₀ (Icc (0 : ℝ) 1) x -
        iteratedDerivWithin k E₁ (Icc (0 : ℝ) 1) x := fun k hk x hx ↦ by
    have hud := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
    have hk' : (k : WithTop ℕ∞) ≤ q := by exact_mod_cast hk
    rw [show S = fun y ↦ (u y - E₀ y) + (-E₁ y) from funext fun y ↦ by simp [S, sub_eq_add_neg],
      iteratedDerivWithin_fun_add hx hud
        (((hu.of_le hk') x hx).sub ((hE₀_cd.of_le hk') x hx)) ((hE₁_cd.of_le hk') x hx).neg,
      show (fun y ↦ u y - E₀ y) = fun y ↦ u y + (-E₀ y) from funext fun y ↦ sub_eq_add_neg _ _,
      iteratedDerivWithin_fun_add hx hud ((hu.of_le hk') x hx) ((hE₀_cd.of_le hk') x hx).neg,
      iteratedDerivWithin_fun_neg, iteratedDerivWithin_fun_neg]; ring
  set BS : ℝ := C * (1 + 2 * (1 + p⁻¹ ^ q) * Kexp)
  have hBS_ge_C : C ≤ BS :=
    le_mul_of_one_le_right hC.le (le_add_of_nonneg_right (by positivity))
  have hBS_nn : 0 ≤ BS := hC.le.trans hBS_ge_C
  have hS_half : ∀ k ≤ q, |iteratedDerivWithin k S (Icc (0 : ℝ) 1) (1 / 2)| ≤ BS := fun k hk ↦ by
    have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rw [hS_der k hk (1 / 2) hhalf]
    have hK_bd : ∀ {t : ℝ}, 0 ≤ t → t ^ k * Real.exp (-p * t * (1 / 2)) ≤ Kexp := fun {t} ht ↦ by
      rw [show -p * t * (1 / 2) = -(p / 2) * t by ring]; exact pow_mul_exp_half_le hp ht hk
    have hu_h : |iteratedDerivWithin k u (Icc (0 : ℝ) 1) (1 / 2)| ≤ C * (1 + Kexp + Kexp) := by
      have h1 := hbd k hk (1 / 2) hhalf
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add le_rfl (hK_bd hμ₀.le)) (hK_bd hμ₁.le)) hC.le)
    have h0_h : |iteratedDerivWithin k E₀ (Icc (0 : ℝ) 1) (1 / 2)| ≤ C * p⁻¹ ^ q * Kexp := by
      have h1 := hE₀_k k hk (1 / 2) hhalf
      rw [show C / p ^ q = C * p⁻¹ ^ q by rw [div_eq_mul_inv, inv_pow],
        mul_assoc (C * p⁻¹ ^ q)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hK_bd hμ₀.le) (by positivity))
    have h1_h : |iteratedDerivWithin k E₁ (Icc (0 : ℝ) 1) (1 / 2)| ≤ C * p⁻¹ ^ q * Kexp := by
      have h1 := hE₁_k k hk (1 / 2) hhalf
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        show C / p ^ q = C * p⁻¹ ^ q by rw [div_eq_mul_inv, inv_pow],
        mul_assoc (C * p⁻¹ ^ q)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hK_bd hμ₁.le) (by positivity))
    have htr := (abs_sub (iteratedDerivWithin k u (Icc (0 : ℝ) 1) (1 / 2) -
      iteratedDerivWithin k E₀ (Icc (0 : ℝ) 1) (1 / 2))
      (iteratedDerivWithin k E₁ (Icc (0 : ℝ) 1) (1 / 2))).trans (add_le_add
        (abs_sub (iteratedDerivWithin k u (Icc (0 : ℝ) 1) (1 / 2))
          (iteratedDerivWithin k E₀ (Icc (0 : ℝ) 1) (1 / 2))) le_rfl)
    exact (htr.trans (add_le_add (add_le_add hu_h h0_h) h1_h)).trans_eq (by simp only [BS]; ring)
  have hS_k : ∀ d ≤ q, ∀ x ∈ Icc (0 : ℝ) 1,
      |iteratedDerivWithin (q - d) S (Icc (0 : ℝ) 1) x| ≤ 2 * BS := by
    intro d hd
    induction d with
    | zero =>
      intro x hx
      rw [Nat.sub_zero, hS_der q le_rfl x hx, hE₀_der q le_rfl hx, hE₁_der q le_rfl hx,
        Nat.sub_self, iterPrim, iterPrim]
      have hD_pos : 0 < D x := zero_lt_one.trans_le (hD_ge1 x)
      have h1 : |g x - ψ₀ x - ψ₁ x| ≤ C := by
        rw [show g x - ψ₀ x - ψ₁ x = g x / D x by simp only [ψ₀, ψ₁, D]; field_simp; ring,
          abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos]
        exact hbd q le_rfl x hx
      exact (h1.trans hBS_ge_C).trans (le_mul_of_one_le_left hBS_nn one_le_two)
    | succ d ih =>
      intro x hx
      have hprev := ih (Nat.le_of_succ_le hd)
      set k := q - (d + 1); have hk1 : k + 1 = q - d := by omega
      have hSk_cd : ContDiffOn ℝ 1 (iteratedDerivWithin k S (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
        (iteratedDerivWithin_Icc_contDiffOn hS_cd (by omega : k ≤ q)).of_le
          (by exact_mod_cast (by omega : 1 ≤ q - k))
      have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have hftc : ∫ t in (1 / 2 : ℝ)..x, iteratedDerivWithin (k + 1) S (Icc (0 : ℝ) 1) t =
          iteratedDerivWithin k S (Icc (0 : ℝ) 1) x -
            iteratedDerivWithin k S (Icc (0 : ℝ) 1) (1 / 2) := by
        refine intervalIntegral.integral_eq_sub_of_hasDeriv_right
          (hSk_cd.continuousOn.mono (uIcc_subset_Icc hhalf hx)) (fun t ht ↦ ?_)
          (((iteratedDerivWithin_Icc_contDiffOn hS_cd (by omega : k + 1 ≤ q)).continuousOn.mono
            (uIcc_subset_Icc hhalf hx)).intervalIntegrable)
        have htIoo : t ∈ Ioo (0 : ℝ) 1 :=
          ⟨(le_min hhalf.1 hx.1).trans_lt ht.1, ht.2.trans_le (max_le hhalf.2 hx.2)⟩
        have hd_t := ((hSk_cd.differentiableOn one_ne_zero).differentiableAt
          (Icc_mem_nhds htIoo.1 htIoo.2)).hasDerivAt
        rw [deriv_iteratedDerivWithin_Icc k htIoo] at hd_t; exact hd_t.hasDerivWithinAt
      have hint_le : |∫ t in (1 / 2 : ℝ)..x, iteratedDerivWithin (k + 1) S (Icc (0 : ℝ) 1) t| ≤
          BS := by
        have h1 : |∫ t in (1 / 2 : ℝ)..x, iteratedDerivWithin (k + 1) S (Icc (0 : ℝ) 1) t| ≤
            (2 * BS) * |x - 1 / 2| := by
          simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
            (f := iteratedDerivWithin (k + 1) S (Icc (0 : ℝ) 1)) (C := 2 * BS) fun t ht ↦ by
              rw [Real.norm_eq_abs, hk1]
              exact hprev t (uIcc_subset_Icc hhalf hx (uIoc_subset_uIcc ht))
        have habs : |x - 1 / 2| ≤ 1 / 2 := abs_le.mpr
          ⟨(neg_le_sub_iff_le_add.mpr (by norm_num)).trans (sub_le_sub_right hx.1 _),
            (sub_le_sub_right hx.2 _).trans (by norm_num)⟩
        exact (h1.trans (mul_le_mul_of_nonneg_left habs (mul_nonneg zero_le_two hBS_nn))).trans_eq
          (by ring)
      rw [eq_add_of_sub_eq' hftc.symm]
      exact ((abs_add_le _ _).trans (add_le_add (hS_half k (by omega)) hint_le)).trans_eq (by ring)
  refine ⟨S, E₀, E₁, hS_cd, hE₀_cd, hE₁_cd, fun x ↦ by simp only [S]; ring, fun k hk x hx ↦ ?_⟩
  refine ⟨?_, (hE₀_k k hk x hx).trans (by gcongr; exact le_max_left _ _),
    (hE₁_k k hk x hx).trans (by gcongr; exact le_max_left _ _)⟩
  have h := hS_k (q - k) (Nat.sub_le q k) x hx; rw [Nat.sub_sub_self hk] at h
  exact h.trans (by simpa only [CS, BS, mul_assoc] using le_max_right (C / p ^ q) (2 * BS))

/-- **Shishkin decomposition (Eqs. (6)–(7))**: Under the hypotheses of Lemma 1, there exists `C > 0`
independent of `ε₁, ε₂` such that every classical
solution `u` decomposes as `u = S + E₀ + E₁` with `S, E₀, E₁ ∈ C^q([0, 1])` satisfying
`|S^{(k)}(x)| ≤ C`, `|E₀^{(k)}(x)| ≤ C μ₀^k e^{-p μ₀ x}`, and
`|E₁^{(k)}(x)| ≤ C μ₁^k e^{-p μ₁ (1 - x)}` for all `0 ≤ k ≤ q` and `x ∈ [0, 1]`. -/
theorem exists_shishkin_decomposition {b c f : ℝ → ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hb : ContDiffOn ℝ q b (Icc (0 : ℝ) 1)) (hc : ContDiffOn ℝ q c (Icc (0 : ℝ) 1))
    (hf : ContDiffOn ℝ q f (Icc (0 : ℝ) 1)) {lam β p κ : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    (hb_ge : ∀ x ∈ Icc (0 : ℝ) 1, lam ≤ b x) (hc_ge : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ c x)
    (hp : p ∈ Ioo (0 : ℝ) 1) (hκ : κ ∈ Ioo (0 : ℝ) 1) :
    ∃ C > 0, ∀ {ε₁ ε₂ : ℝ} {u : ℝ → ℝ}, 0 < ε₁ → 0 < ε₂ →
      (q : ℝ) * supNormOn (deriv b) * ε₂ ≤ κ * (1 - p) → IsClassicalSolution ε₁ ε₂ b c f u →
      ∃ S E₀ E₁ : ℝ → ℝ, ContDiffOn ℝ q S (Icc (0 : ℝ) 1) ∧ ContDiffOn ℝ q E₀ (Icc (0 : ℝ) 1) ∧
        ContDiffOn ℝ q E₁ (Icc (0 : ℝ) 1) ∧ (∀ x, u x = S x + E₀ x + E₁ x) ∧
        (∀ k ≤ q, ∀ x ∈ Icc (0 : ℝ) 1,
          |iteratedDerivWithin k S (Icc (0 : ℝ) 1) x| ≤ C ∧
          |iteratedDerivWithin k E₀ (Icc (0 : ℝ) 1) x| ≤
            C * (mu0 ε₁ ε₂ b c) ^ k * Real.exp (-p * mu0 ε₁ ε₂ b c * x) ∧
          |iteratedDerivWithin k E₁ (Icc (0 : ℝ) 1) x| ≤
            C * (mu1 ε₁ ε₂ b c) ^ k * Real.exp (-p * mu1 ε₁ ε₂ b c * (1 - x))) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := solution_deriv_bounds hq hb hc hf hlam hβ hb_ge hc_ge hp hκ
  let Kexp := (q.factorial : ℝ) / (p / 2) ^ q
  let CS := max (C₀ / p ^ q) (2 * C₀ * (1 + 2 * (1 + p⁻¹ ^ q) * Kexp))
  refine ⟨CS, lt_of_lt_of_le (div_pos hC₀_pos (pow_pos hp.1 q)) (le_max_left _ _),
    fun {ε₁ ε₂ u} hε₁ hε₂ hε₂_le hu ↦ ?_⟩
  have hμ₀ := mu0_pos hε₁ hε₂ hlam hβ hb.continuousOn hc.continuousOn hb_ge hc_ge
  have hμ₁ := mu1_pos hε₁ hε₂ hlam hβ hb.continuousOn hc.continuousOn hb_ge hc_ge
  have hu_cd : ContDiffOn ℝ q u (Icc (0 : ℝ) 1) :=
    (classicalSolution_contDiffOn_add_two hε₁ hb hc hf hu).of_le
      (by exact_mod_cast (by omega : q ≤ q + 2))
  exact shishkin_decomposition_of_deriv_bounds hp hC₀_pos hμ₀ hμ₁ hu_cd (hC₀ hε₁ hε₂ hε₂_le hu)

/-- Open-interval corollary of `exists_shishkin_decomposition` stated with `iteratedDeriv`. -/
theorem exists_shishkin_decomposition_Ioo {b c f : ℝ → ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hb : ContDiffOn ℝ q b (Icc (0 : ℝ) 1)) (hc : ContDiffOn ℝ q c (Icc (0 : ℝ) 1))
    (hf : ContDiffOn ℝ q f (Icc (0 : ℝ) 1)) {lam β p κ : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    (hb_ge : ∀ x ∈ Icc (0 : ℝ) 1, lam ≤ b x) (hc_ge : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ c x)
    (hp : p ∈ Ioo (0 : ℝ) 1) (hκ : κ ∈ Ioo (0 : ℝ) 1) :
    ∃ C > 0, ∀ {ε₁ ε₂ : ℝ} {u : ℝ → ℝ}, 0 < ε₁ → 0 < ε₂ →
      (q : ℝ) * supNormOn (deriv b) * ε₂ ≤ κ * (1 - p) → IsClassicalSolution ε₁ ε₂ b c f u →
      ∃ S E₀ E₁ : ℝ → ℝ, ContDiffOn ℝ q S (Icc (0 : ℝ) 1) ∧ ContDiffOn ℝ q E₀ (Icc (0 : ℝ) 1) ∧
        ContDiffOn ℝ q E₁ (Icc (0 : ℝ) 1) ∧ (∀ x, u x = S x + E₀ x + E₁ x) ∧
        (∀ k ≤ q, ∀ x ∈ Ioo (0 : ℝ) 1,
          |iteratedDeriv k S x| ≤ C ∧
          |iteratedDeriv k E₀ x| ≤
            C * (mu0 ε₁ ε₂ b c) ^ k * Real.exp (-p * mu0 ε₁ ε₂ b c * x) ∧
          |iteratedDeriv k E₁ x| ≤
            C * (mu1 ε₁ ε₂ b c) ^ k * Real.exp (-p * mu1 ε₁ ε₂ b c * (1 - x))) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_shishkin_decomposition hq hb hc hf hlam hβ hb_ge hc_ge hp hκ
  refine ⟨C, hC_pos, fun {ε₁ ε₂ u} hε₁ hε₂ hε₂_le hu ↦ ?_⟩
  obtain ⟨S, E₀, E₁, hS, hE₀, hE₁, hdec, hbd⟩ := hC hε₁ hε₂ hε₂_le hu
  refine ⟨S, E₀, E₁, hS, hE₀, hE₁, hdec, fun k hk x hx ↦ ?_⟩
  rw [← iteratedDerivWithin_Icc_eq_iteratedDeriv k S hx,
    ← iteratedDerivWithin_Icc_eq_iteratedDeriv k E₀ hx,
    ← iteratedDerivWithin_Icc_eq_iteratedDeriv k E₁ hx]
  exact hbd k hk x (Ioo_subset_Icc_self hx)

end Papers.arxiv_2011_05631
