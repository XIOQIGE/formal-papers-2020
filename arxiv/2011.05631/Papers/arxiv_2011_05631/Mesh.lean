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

public import Papers.arxiv_2011_05631.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Characteristic Parameter Bounds and Bakhvalov-Type Mesh Properties

Analysis of the characteristic equation parameters `μ₀, μ₁` (Eqs. (4)–(5)) and geometric properties
of the two-layer Bakhvalov-type mesh (Section 2.3, Lemmas 2–4).

## Main declarations

- `charRoot0_neg`, `charRoot1_pos`, `charRoot0_eq_quadratic`, `charRoot1_eq_quadratic`,
  `neg_charRoot0_eq_div`, `exists_mu0_attained`, `exists_mu1_attained`, `mu0_pos`, `mu1_pos`,
  `mu0_le_neg_charRoot0`, `mu1_le_charRoot1`: pointwise and extremal properties of the
  characteristic roots `g₀ < 0 < g₁` and decay parameters `μ₀, μ₁`.
- `mu0_le_mu1`, `max_inv_mu0_eps1_mu1_le`, `eps2_mul_mu0_le`,
  `eps2_mul_inv_sqrt_eps1_mu1_le`, `eps2_add_sqrt_eps1_le_inv_mu0`: inequalities relating `μ₀`,
  `μ₁`, `ε₁`, and `ε₂` (Eqs. (4)–(5) and Eq. (12)).
- `bakhvalovFin_strictMono`, `meshSize_pos`, `exp_neg_left_node`, `exp_neg_right_node`:
  strict monotonicity and exponential layer values at Bakhvalov-type mesh nodes.
- `meshSize_mono_left`, `meshSize_quarter_sub_two_bounds`, `meshSize_quarter_sub_one_bounds`,
  `meshSize_middle_bounds`, `meshSize_three_quarters_bounds`,
  `meshSize_three_quarters_add_one_bounds`, `meshSize_anti_right`, `bakhvalov_meshSize_bounds`,
  `meshSize_le_inv_N`: Lemma 2 step-size bounds across all mesh subregions.
- `bakhvalov_meshSize_pow_mul_exp_left`, `bakhvalov_meshSize_pow_mul_exp_right`: Lemma 3
  (Eqs. (13)–(14)) combined step-size and exponential decay estimates.
- `bakhvalov_meshSize_diff_mul_exp_le`, `bakhvalov_max_meshSize_diff_mul_exp_le`: Lemma 4
  mesh-grading difference estimate `(h_{i+1} - h_i) exp(-p μ₀ x_{i+1}) ≤ C μ₀⁻¹ N⁻²`.

## Source correspondence

Corresponds to Sections 2.1–2.3 of Jin Zhang and Yanhui Lv,
*Supercloseness of finite element method on a Bakhvalov-type mesh for a singularly perturbed
problem with two parameters*, `arXiv:2011.05631` (Eqs. (4)–(5), Eqs. (8)–(9), Eq. (12),
Lemmas 2–4, Eqs. (13)–(14)).
-/

public section

noncomputable section

namespace Papers.arxiv_2011_05631

open Set TopologicalSpace

/-! ### 1. Characteristic parameters `μ₀, μ₁` -/

private theorem abs_lt_sqrt_discriminant {ε₁ ε₂ bx cx : ℝ} (hε₁ : 0 < ε₁) (hcx : 0 < cx) :
    |ε₂ * bx| < Real.sqrt ((ε₂ * bx) ^ 2 + 4 * ε₁ * cx) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [mul_pos hε₁ hcx])

private theorem le_sqrt_discriminant (ε₁ ε₂ bx cx : ℝ) (hε₁ : 0 < ε₁) (hcx : 0 ≤ cx) :
    ε₂ * bx ≤ Real.sqrt ((ε₂ * bx) ^ 2 + 4 * ε₁ * cx) := by
  have h4 : (0 : ℝ) ≤ 4 * ε₁ * cx := mul_nonneg (mul_nonneg (by norm_num) hε₁.le) hcx
  exact Real.le_sqrt_of_sq_le (by linarith)

private theorem sqrt_discriminant_le {ε₁ ε₂ bx cx : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hbx : 0 ≤ bx) (hcx : 0 ≤ cx) :
    Real.sqrt ((ε₂ * bx) ^ 2 + 4 * ε₁ * cx) ≤ ε₂ * bx + 2 * Real.sqrt (ε₁ * cx) := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ ε₂ * bx + 2 * Real.sqrt (ε₁ * cx))]
  apply Real.sqrt_le_sqrt
  have hsq : (Real.sqrt (ε₁ * cx)) ^ 2 = ε₁ * cx := Real.sq_sqrt (mul_nonneg hε₁ hcx)
  nlinarith [mul_nonneg (mul_nonneg hε₂ hbx) (Real.sqrt_nonneg (ε₁ * cx))]

/-- The characteristic root `g₀(x)` is strictly negative when `ε₁, c(x) > 0`. -/
theorem charRoot0_neg {ε₁ ε₂ : ℝ} {b c : ℝ → ℝ} {x : ℝ} (hε₁ : 0 < ε₁) (hc : 0 < c x) :
    charRoot0 ε₁ ε₂ b c x < 0 := by
  rw [charRoot0_def]
  apply div_neg_of_neg_of_pos _ (by positivity)
  have hlt := abs_lt_sqrt_discriminant (ε₁ := ε₁) (ε₂ := ε₂) (bx := b x) (cx := c x) hε₁ hc
  linarith [le_abs_self (ε₂ * b x)]

/-- The characteristic root `g₁(x)` is strictly positive when `ε₁, ε₂, b(x), c(x) > 0`. -/
theorem charRoot1_pos {ε₁ ε₂ : ℝ} {b c : ℝ → ℝ} {x : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hb : 0 < b x) (hc : 0 < c x) :
    0 < charRoot1 ε₁ ε₂ b c x := by
  rw [charRoot1_def]
  apply div_pos _ (by positivity)
  have hdiscr : 0 < (ε₂ * b x) ^ 2 + 4 * ε₁ * c x := by positivity
  linarith [mul_pos hε₂ hb, Real.sqrt_pos.mpr hdiscr]

private theorem charRoot_quadratic_aux {ε₁ ε₂ bx cx s : ℝ} (hε₁ : 0 < ε₁) (hc : 0 ≤ cx)
    (hs : s ^ 2 = 1) :
    -ε₁ * ((ε₂ * bx + s * Real.sqrt ((ε₂ * bx) ^ 2 + 4 * ε₁ * cx)) / (2 * ε₁)) ^ 2 +
      ε₂ * bx * ((ε₂ * bx + s * Real.sqrt ((ε₂ * bx) ^ 2 + 4 * ε₁ * cx)) / (2 * ε₁)) + cx =
      0 := by
  have hsq : Real.sqrt ((ε₂ * bx) ^ 2 + 4 * ε₁ * cx) ^ 2 = (ε₂ * bx) ^ 2 + 4 * ε₁ * cx :=
    Real.sq_sqrt (by positivity)
  have hne : ε₁ ≠ 0 := hε₁.ne'
  field_simp
  rw [show ε₂ ^ 2 * bx ^ 2 + ε₁ * 4 * cx = (ε₂ * bx) ^ 2 + 4 * ε₁ * cx by ring]
  nlinarith [hs, hsq]

/-- `charRoot0` satisfies `-ε₁ g₀(x)² + ε₂ b(x) g₀(x) + c(x) = 0`. -/
theorem charRoot0_eq_quadratic {ε₁ ε₂ : ℝ} {b c : ℝ → ℝ} {x : ℝ} (hε₁ : 0 < ε₁)
    (hc : 0 ≤ c x) :
    -ε₁ * (charRoot0 ε₁ ε₂ b c x) ^ 2 + ε₂ * b x * charRoot0 ε₁ ε₂ b c x + c x = 0 := by
  rw [charRoot0_def]
  simpa only [sub_eq_add_neg, neg_one_mul] using
    charRoot_quadratic_aux (ε₁ := ε₁) (ε₂ := ε₂) (bx := b x) (cx := c x) (s := -1)
      hε₁ hc (by norm_num)

/-- `charRoot1` satisfies `-ε₁ g₁(x)² + ε₂ b(x) g₁(x) + c(x) = 0`. -/
theorem charRoot1_eq_quadratic {ε₁ ε₂ : ℝ} {b c : ℝ → ℝ} {x : ℝ} (hε₁ : 0 < ε₁)
    (hc : 0 ≤ c x) :
    -ε₁ * (charRoot1 ε₁ ε₂ b c x) ^ 2 + ε₂ * b x * charRoot1 ε₁ ε₂ b c x + c x = 0 := by
  rw [charRoot1_def]
  simpa only [one_mul] using
    charRoot_quadratic_aux (ε₁ := ε₁) (ε₂ := ε₂) (bx := b x) (cx := c x) (s := 1)
      hε₁ hc (by norm_num)

/-- Rationalized form `-g₀(x) = 2 c(x) / (ε₂ b(x) + √((ε₂ b(x))² + 4 ε₁ c(x)))`. -/
theorem neg_charRoot0_eq_div {ε₁ ε₂ : ℝ} {b c : ℝ → ℝ} {x : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hb : 0 < b x) (hc : 0 < c x) :
    -charRoot0 ε₁ ε₂ b c x =
      (2 * c x) / (ε₂ * b x + Real.sqrt ((ε₂ * b x) ^ 2 + 4 * ε₁ * c x)) := by
  rw [charRoot0_def]
  have hsq : Real.sqrt ((ε₂ * b x) ^ 2 + 4 * ε₁ * c x) ^ 2 =
      (ε₂ * b x) ^ 2 + 4 * ε₁ * c x := Real.sq_sqrt (by positivity)
  have hne₁ : ε₁ ≠ 0 := hε₁.ne'
  have hne₂ : ε₂ * b x + Real.sqrt ((ε₂ * b x) ^ 2 + 4 * ε₁ * c x) ≠ 0 := by positivity
  field_simp
  rw [show ε₂ ^ 2 * b x ^ 2 + 4 * ε₁ * c x = (ε₂ * b x) ^ 2 + 4 * ε₁ * c x by ring]
  nlinarith

private theorem continuousOn_charRoot_aux {ε₁ ε₂ s : ℝ} {b c : ℝ → ℝ}
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1)) :
    ContinuousOn (fun x ↦
      (ε₂ * b x + s * Real.sqrt ((ε₂ * b x) ^ 2 + 4 * ε₁ * c x)) / (2 * ε₁)) (Icc (0 : ℝ) 1) := by
  have h1 : ContinuousOn (fun x ↦ ε₂ * b x) (Icc (0 : ℝ) 1) := continuousOn_const.mul hb
  have h2 : ContinuousOn (fun x ↦ (ε₂ * b x) ^ 2 + 4 * ε₁ * c x) (Icc (0 : ℝ) 1) :=
    (h1.pow 2).add (continuousOn_const.mul hc)
  exact (h1.add (continuousOn_const.mul h2.sqrt)).div_const (2 * ε₁)

private theorem continuousOn_charRoot0 {ε₁ ε₂ : ℝ} {b c : ℝ → ℝ}
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1)) :
    ContinuousOn (charRoot0 ε₁ ε₂ b c) (Icc (0 : ℝ) 1) := by
  have hfn : charRoot0 ε₁ ε₂ b c = fun x ↦
      (ε₂ * b x + (-1) * Real.sqrt ((ε₂ * b x) ^ 2 + 4 * ε₁ * c x)) / (2 * ε₁) := by
    ext x; rw [charRoot0_def]; ring
  rw [hfn]; exact continuousOn_charRoot_aux hb hc

private theorem continuousOn_charRoot1 {ε₁ ε₂ : ℝ} {b c : ℝ → ℝ}
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1)) :
    ContinuousOn (charRoot1 ε₁ ε₂ b c) (Icc (0 : ℝ) 1) := by
  have hfn : charRoot1 ε₁ ε₂ b c = fun x ↦
      (ε₂ * b x + 1 * Real.sqrt ((ε₂ * b x) ^ 2 + 4 * ε₁ * c x)) / (2 * ε₁) := by
    ext x; rw [charRoot1_def, one_mul]
  rw [hfn]; exact continuousOn_charRoot_aux hb hc

/-- For continuous `b, c` on `[0, 1]`, `μ₀` is attained at some `x_* ∈ [0, 1]`. -/
theorem exists_mu0_attained {ε₁ ε₂ : ℝ} {b c : ℝ → ℝ}
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1)) :
    ∃ x ∈ Icc (0 : ℝ) 1, mu0 ε₁ ε₂ b c = -charRoot0 ε₁ ε₂ b c x := by
  obtain ⟨x, hx, hsup⟩ := isCompact_Icc.exists_sSup_image_eq
    (nonempty_Icc.mpr zero_le_one) (continuousOn_charRoot0 (ε₁ := ε₁) (ε₂ := ε₂) hb hc)
  exact ⟨x, hx, by rw [mu0_def, hsup]⟩

/-- For continuous `b, c` on `[0, 1]`, `μ₁` is attained at some `x_* ∈ [0, 1]`. -/
theorem exists_mu1_attained {ε₁ ε₂ : ℝ} {b c : ℝ → ℝ}
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1)) :
    ∃ x ∈ Icc (0 : ℝ) 1, mu1 ε₁ ε₂ b c = charRoot1 ε₁ ε₂ b c x := by
  obtain ⟨x, hx, hinf⟩ := isCompact_Icc.exists_sInf_image_eq
    (nonempty_Icc.mpr zero_le_one) (continuousOn_charRoot1 (ε₁ := ε₁) (ε₂ := ε₂) hb hc)
  exact ⟨x, hx, by rw [mu1_def, hinf]⟩

/-- `μ₀ ≤ -g₀(x)` for every `x ∈ [0, 1]` when `b, c` are continuous on `[0, 1]`. -/
theorem mu0_le_neg_charRoot0 {ε₁ ε₂ : ℝ} {b c : ℝ → ℝ}
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    mu0 ε₁ ε₂ b c ≤ -charRoot0 ε₁ ε₂ b c x := by
  rw [mu0_def]
  exact neg_le_neg (le_csSup (isCompact_Icc.bddAbove_image (continuousOn_charRoot0 hb hc))
    (mem_image_of_mem _ hx))

/-- `μ₁ ≤ g₁(x)` for every `x ∈ [0, 1]` when `b, c` are continuous on `[0, 1]`. -/
theorem mu1_le_charRoot1 {ε₁ ε₂ : ℝ} {b c : ℝ → ℝ}
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    mu1 ε₁ ε₂ b c ≤ charRoot1 ε₁ ε₂ b c x := by
  rw [mu1_def]
  exact csInf_le (isCompact_Icc.bddBelow_image (continuousOn_charRoot1 hb hc))
    (mem_image_of_mem _ hx)

/-- Positivity of `μ₀` under positive bounds on `c` and `ε₁ > 0`. -/
theorem mu0_pos {ε₁ ε₂ β : ℝ} {b c : ℝ → ℝ}
    (hε₁ : 0 < ε₁) (hβ : 0 < β)
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    (hc_ge : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ c x) :
    0 < mu0 ε₁ ε₂ b c := by
  obtain ⟨x, hx, hmu⟩ := exists_mu0_attained (ε₁ := ε₁) (ε₂ := ε₂) hb hc
  rw [hmu, neg_pos]
  exact charRoot0_neg hε₁ (lt_of_lt_of_le hβ (hc_ge x hx))

/-- Positivity of `μ₁` under positive bounds on `b, c` and `ε₁, ε₂ > 0`. -/
theorem mu1_pos {ε₁ ε₂ lam β : ℝ} {b c : ℝ → ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hlam : 0 < lam) (hβ : 0 < β)
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    (hb_ge : ∀ x ∈ Icc (0 : ℝ) 1, lam ≤ b x)
    (hc_ge : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ c x) :
    0 < mu1 ε₁ ε₂ b c := by
  obtain ⟨x, hx, hmu⟩ := exists_mu1_attained (ε₁ := ε₁) (ε₂ := ε₂) hb hc
  rw [hmu]
  exact charRoot1_pos hε₁ hε₂ (lt_of_lt_of_le hlam (hb_ge x hx)) (lt_of_lt_of_le hβ (hc_ge x hx))

/-- First part of Eq. (4): `μ₀ < μ₁` (hence `μ₀ ≤ μ₁`). -/
theorem mu0_lt_mu1 {ε₁ ε₂ lam : ℝ} {b c : ℝ → ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hlam : 0 < lam)
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    (hb_ge : ∀ x ∈ Icc (0 : ℝ) 1, lam ≤ b x) :
    mu0 ε₁ ε₂ b c < mu1 ε₁ ε₂ b c := by
  obtain ⟨x₁, hx₁, hmu₁⟩ := exists_mu1_attained (ε₁ := ε₁) (ε₂ := ε₂) hb hc
  have hle : mu0 ε₁ ε₂ b c ≤ -charRoot0 ε₁ ε₂ b c x₁ := mu0_le_neg_charRoot0 hb hc hx₁
  have hlt : -charRoot0 ε₁ ε₂ b c x₁ < charRoot1 ε₁ ε₂ b c x₁ := by
    rw [charRoot0_def, charRoot1_def]
    have hb1 : 0 < b x₁ := lt_of_lt_of_le hlam (hb_ge x₁ hx₁)
    have hgap : 0 < 2 * ε₂ * b x₁ / (2 * ε₁) := by positivity
    linarith [show -((ε₂ * b x₁ - Real.sqrt ((ε₂ * b x₁) ^ 2 + 4 * ε₁ * c x₁)) / (2 * ε₁)) +
        2 * ε₂ * b x₁ / (2 * ε₁) =
        (ε₂ * b x₁ + Real.sqrt ((ε₂ * b x₁) ^ 2 + 4 * ε₁ * c x₁)) / (2 * ε₁) by ring]
  rw [hmu₁]; exact lt_of_le_of_lt hle hlt

/-- First part of Eq. (4): `μ₀ ≤ μ₁`. -/
theorem mu0_le_mu1 {ε₁ ε₂ lam : ℝ} {b c : ℝ → ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hlam : 0 < lam)
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    (hb_ge : ∀ x ∈ Icc (0 : ℝ) 1, lam ≤ b x) :
    mu0 ε₁ ε₂ b c ≤ mu1 ε₁ ε₂ b c :=
  (mu0_lt_mu1 hε₁ hε₂ hlam hb hc hb_ge).le

/-- For `ContinuousOn g (Icc 0 1)`, `supNormOn g = sSup ((fun x ↦ |g x|) '' Icc 0 1)`. -/
theorem supNormOn_eq_sSup_Icc {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    supNormOn g = sSup ((fun x ↦ |g x|) '' Icc (0 : ℝ) 1) := by
  rw [supNormOn_def]
  have habs : ContinuousOn (fun x ↦ |g x|) (Icc (0 : ℝ) 1) := continuous_abs.comp_continuousOn hg
  have hbdd_cc : BddAbove ((fun x ↦ |g x|) '' Icc (0 : ℝ) 1) := isCompact_Icc.bddAbove_image habs
  have hne_oo : ((fun x ↦ |g x|) '' Ioo (0 : ℝ) 1).Nonempty :=
    ⟨|g (1 / 2)|, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  refine le_antisymm ?_ ?_
  · exact csSup_le_csSup hbdd_cc hne_oo (image_mono Ioo_subset_Icc_self)
  · have hbdd_oo : BddAbove ((fun x ↦ |g x|) '' Ioo (0 : ℝ) 1) :=
      hbdd_cc.mono (image_mono Ioo_subset_Icc_self)
    refine csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx_cl : x ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo (zero_ne_one' ℝ)]
      exact hx
    have hmem_cl : |g x| ∈ closure ((fun y ↦ |g y|) '' Ioo (0 : ℝ) 1) := by
      rw [← closure_Ioo (zero_ne_one' ℝ)] at habs
      exact habs.image_closure (mem_image_of_mem _ hx_cl)
    have hsub : closure ((fun y ↦ |g y|) '' Ioo (0 : ℝ) 1) ⊆
        Iic (sSup ((fun y ↦ |g y|) '' Ioo (0 : ℝ) 1)) :=
      isClosed_Iic.closure_subset_iff.mpr fun z hz ↦ le_csSup hbdd_oo hz
    exact hsub hmem_cl

/-- Bound `|g x| ≤ supNormOn g` for `x ∈ [0, 1]` when `g` is continuous on `[0, 1]`. -/
theorem abs_le_supNormOn {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |g x| ≤ supNormOn g := by
  rw [supNormOn_eq_sSup_Icc hg]
  have habs : ContinuousOn (fun y ↦ |g y|) (Icc (0 : ℝ) 1) := continuous_abs.comp_continuousOn hg
  exact le_csSup (isCompact_Icc.bddAbove_image habs) (mem_image_of_mem _ hx)

/-- Positivity of `supNormOn g` when `g` is continuous and positive on `[0, 1]`. -/
theorem supNormOn_pos {g : ℝ → ℝ} {β : ℝ} (hβ : 0 < β)
    (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (hg_ge : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ g x) :
    0 < supNormOn g := by
  have hx0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : β ≤ |g 0| := le_trans (hg_ge 0 hx0) (le_abs_self _)
  exact lt_of_lt_of_le hβ (h1.trans (abs_le_supNormOn hg hx0))

private theorem inv_mu0_le {ε₁ ε₂ lam β : ℝ} {b c : ℝ → ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hlam : 0 < lam) (hβ : 0 < β)
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    (hb_ge : ∀ x ∈ Icc (0 : ℝ) 1, lam ≤ b x)
    (hc_ge : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ c x) :
    (mu0 ε₁ ε₂ b c)⁻¹ ≤
      (supNormOn b / β) * ε₂ + ((supNormOn b / β) + 1 / Real.sqrt β) * Real.sqrt ε₁ := by
  obtain ⟨x, hx, hmu⟩ := exists_mu0_attained (ε₁ := ε₁) (ε₂ := ε₂) hb hc
  have hbx_pos : 0 < b x := lt_of_lt_of_le hlam (hb_ge x hx)
  have hcx_pos : 0 < c x := lt_of_lt_of_le hβ (hc_ge x hx)
  have hbx_le : b x ≤ supNormOn b := (le_abs_self _).trans (abs_le_supNormOn hb hx)
  have hinv_eq : (mu0 ε₁ ε₂ b c)⁻¹ =
      (ε₂ * b x + Real.sqrt ((ε₂ * b x) ^ 2 + 4 * ε₁ * c x)) / (2 * c x) := by
    rw [hmu, neg_charRoot0_eq_div hε₁ hε₂ hbx_pos hcx_pos, inv_div]
  have hsqrt_le := sqrt_discriminant_le hε₁.le hε₂.le hbx_pos.le hcx_pos.le
  have hbound : (mu0 ε₁ ε₂ b c)⁻¹ ≤ ε₂ * (b x / c x) + Real.sqrt (ε₁ / c x) := by
    rw [hinv_eq, div_le_iff₀ (by positivity)]
    have hsqrt_div : Real.sqrt (ε₁ * c x) = Real.sqrt (ε₁ / c x) * c x := by
      have hsq_c : Real.sqrt (c x ^ 2) = c x := Real.sqrt_sq hcx_pos.le
      rw [← hsq_c, ← Real.sqrt_mul (by positivity), hsq_c]
      congr 1; field_simp
    have hadd : ε₂ * b x + Real.sqrt ((ε₂ * b x) ^ 2 + 4 * ε₁ * c x) ≤
        2 * (ε₂ * b x + Real.sqrt (ε₁ * c x)) := by linarith
    refine hadd.trans_eq ?_
    rw [hsqrt_div]; field_simp
  have hbc : b x / c x ≤ supNormOn b / β :=
    div_le_div₀ (supNormOn_pos hlam hb hb_ge).le hbx_le hβ (hc_ge x hx)
  have hsqc : Real.sqrt (ε₁ / c x) ≤ (1 / Real.sqrt β) * Real.sqrt ε₁ := by
    rw [Real.sqrt_div hε₁.le, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg ε₁) (Real.sqrt_pos.mpr hβ)
      (Real.sqrt_le_sqrt (hc_ge x hx))
  have h1 : ε₂ * (b x / c x) ≤ (supNormOn b / β) * ε₂ := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hbc hε₂.le
  have h3 : 0 ≤ (supNormOn b / β) * Real.sqrt ε₁ :=
    mul_nonneg (div_nonneg (supNormOn_pos hlam hb hb_ge).le hβ.le) (Real.sqrt_nonneg ε₁)
  linarith

private theorem eps1_mul_mu1_le {ε₁ ε₂ lam β : ℝ} {b c : ℝ → ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hlam : 0 < lam) (hβ : 0 < β)
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    (hb_ge : ∀ x ∈ Icc (0 : ℝ) 1, lam ≤ b x)
    (hc_ge : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ c x) :
    ε₁ * mu1 ε₁ ε₂ b c ≤
      supNormOn b * ε₂ + (supNormOn b + Real.sqrt (supNormOn c)) * Real.sqrt ε₁ := by
  have hx0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hle : mu1 ε₁ ε₂ b c ≤ charRoot1 ε₁ ε₂ b c 0 := mu1_le_charRoot1 hb hc hx0
  have hb0_pos : 0 < b 0 := lt_of_lt_of_le hlam (hb_ge 0 hx0)
  have hc0_pos : 0 < c 0 := lt_of_lt_of_le hβ (hc_ge 0 hx0)
  have hb0_le : b 0 ≤ supNormOn b := (le_abs_self _).trans (abs_le_supNormOn hb hx0)
  have hc0_le : c 0 ≤ supNormOn c := (le_abs_self _).trans (abs_le_supNormOn hc hx0)
  have hprod : ε₁ * charRoot1 ε₁ ε₂ b c 0 =
      (ε₂ * b 0 + Real.sqrt ((ε₂ * b 0) ^ 2 + 4 * ε₁ * c 0)) / 2 := by
    rw [charRoot1_def]; field_simp
  have hsqrt_le := sqrt_discriminant_le hε₁.le hε₂.le hb0_pos.le hc0_pos.le
  have hbound : ε₁ * mu1 ε₁ ε₂ b c ≤ ε₂ * b 0 + Real.sqrt (ε₁ * c 0) := by
    calc
      ε₁ * mu1 ε₁ ε₂ b c ≤ ε₁ * charRoot1 ε₁ ε₂ b c 0 :=
        mul_le_mul_of_nonneg_left hle hε₁.le
      _ ≤ (ε₂ * b 0 + (ε₂ * b 0 + 2 * Real.sqrt (ε₁ * c 0))) / 2 := by
        rw [hprod]; linarith
      _ = ε₂ * b 0 + Real.sqrt (ε₁ * c 0) := by ring
  have h1 : ε₂ * b 0 ≤ supNormOn b * ε₂ := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hb0_le hε₂.le
  have h2 : Real.sqrt (ε₁ * c 0) ≤ Real.sqrt (supNormOn c) * Real.sqrt ε₁ := by
    rw [Real.sqrt_mul hε₁.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hc0_le) (Real.sqrt_nonneg ε₁)
  have h3 : 0 ≤ supNormOn b * Real.sqrt ε₁ :=
    mul_nonneg (supNormOn_pos hlam hb hb_ge).le (Real.sqrt_nonneg ε₁)
  linarith

/-- Second part of Eq. (4):
`∃ C > 0, ∀ ε₁ ε₂ > 0, max (μ₀⁻¹) (ε₁ μ₁) ≤ C (ε₂ + √ε₁)`. -/
theorem max_inv_mu0_eps1_mu1_le {lam β : ℝ} {b c : ℝ → ℝ}
    (hlam : 0 < lam) (hβ : 0 < β)
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    (hb_ge : ∀ x ∈ Icc (0 : ℝ) 1, lam ≤ b x)
    (hc_ge : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ c x) :
    ∃ C > 0, ∀ {ε₁ ε₂ : ℝ}, 0 < ε₁ → 0 < ε₂ →
      max (mu0 ε₁ ε₂ b c)⁻¹ (ε₁ * mu1 ε₁ ε₂ b c) ≤ C * (ε₂ + Real.sqrt ε₁) := by
  let C₁ := (supNormOn b / β) + 1 / Real.sqrt β
  let C₂ := supNormOn b + Real.sqrt (supNormOn c)
  have hMb : 0 < supNormOn b := supNormOn_pos hlam hb hb_ge
  have hC₁ : 0 < C₁ := by positivity
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left C₁ C₂), ?_⟩
  intro ε₁ ε₂ hε₁ hε₂
  refine max_le ?_ ?_
  · have h1 := inv_mu0_le hε₁ hε₂ hlam hβ hb hc hb_ge hc_ge
    have hc1 : supNormOn b / β ≤ max C₁ C₂ :=
      (le_add_of_nonneg_right (by positivity : 0 ≤ 1 / Real.sqrt β)).trans (le_max_left _ _)
    have hc2 : C₁ ≤ max C₁ C₂ := le_max_left _ _
    linarith [mul_le_mul_of_nonneg_right hc1 hε₂.le,
      mul_le_mul_of_nonneg_right hc2 (Real.sqrt_nonneg ε₁)]
  · have h2 := eps1_mul_mu1_le hε₁ hε₂ hlam hβ hb hc hb_ge hc_ge
    have hc1 : supNormOn b ≤ max C₁ C₂ :=
      (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (le_max_right _ _)
    have hc2 : C₂ ≤ max C₁ C₂ := le_max_right _ _
    linarith [mul_le_mul_of_nonneg_right hc1 hε₂.le,
      mul_le_mul_of_nonneg_right hc2 (Real.sqrt_nonneg ε₁)]

/-- First part of Eq. (5): `ε₂ μ₀ ≤ λ⁻¹ ‖c‖_{L^∞(0,1)}`. -/
theorem eps2_mul_mu0_le {ε₁ ε₂ lam β : ℝ} {b c : ℝ → ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hlam : 0 < lam) (hβ : 0 < β)
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    (hb_ge : ∀ x ∈ Icc (0 : ℝ) 1, lam ≤ b x)
    (hc_ge : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ c x) :
    ε₂ * mu0 ε₁ ε₂ b c ≤ lam⁻¹ * supNormOn c := by
  obtain ⟨x, hx, hmu⟩ := exists_mu0_attained (ε₁ := ε₁) (ε₂ := ε₂) hb hc
  have hbx_pos : 0 < b x := lt_of_lt_of_le hlam (hb_ge x hx)
  have hcx_pos : 0 < c x := lt_of_lt_of_le hβ (hc_ge x hx)
  have hcx_le : c x ≤ supNormOn c := (le_abs_self _).trans (abs_le_supNormOn hc hx)
  have hsq := le_sqrt_discriminant ε₁ ε₂ (b x) (c x) hε₁ hcx_pos.le
  have hneg : -charRoot0 ε₁ ε₂ b c x ≤ c x / (ε₂ * b x) := by
    rw [neg_charRoot0_eq_div hε₁ hε₂ hbx_pos hcx_pos,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [hmu]
  calc
    ε₂ * (-charRoot0 ε₁ ε₂ b c x) ≤ ε₂ * (c x / (ε₂ * b x)) :=
      mul_le_mul_of_nonneg_left hneg hε₂.le
    _ = c x / b x := by field_simp
    _ ≤ supNormOn c / lam := div_le_div₀ (supNormOn_pos hβ hc hc_ge).le hcx_le hlam (hb_ge x hx)
    _ = lam⁻¹ * supNormOn c := by rw [div_eq_inv_mul, mul_comm]

/-- Second part of Eq. (5): `ε₂ (√(ε₁ μ₁))⁻¹ ≤ (√λ)⁻¹ √ε₂`. -/
theorem eps2_mul_inv_sqrt_eps1_mu1_le {ε₁ ε₂ lam β : ℝ} {b c : ℝ → ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hlam : 0 < lam) (hβ : 0 < β)
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    (hb_ge : ∀ x ∈ Icc (0 : ℝ) 1, lam ≤ b x)
    (hc_ge : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ c x) :
    ε₂ * (Real.sqrt (ε₁ * mu1 ε₁ ε₂ b c))⁻¹ ≤ (Real.sqrt lam)⁻¹ * Real.sqrt ε₂ := by
  obtain ⟨x, hx, hmu⟩ := exists_mu1_attained (ε₁ := ε₁) (ε₂ := ε₂) hb hc
  have hbx_pos : 0 < b x := lt_of_lt_of_le hlam (hb_ge x hx)
  have hcx_pos : 0 < c x := lt_of_lt_of_le hβ (hc_ge x hx)
  have hlow : ε₂ * lam ≤ ε₁ * mu1 ε₁ ε₂ b c := by
    rw [hmu, charRoot1_def]
    have hmul : ε₁ * ((ε₂ * b x + Real.sqrt ((ε₂ * b x) ^ 2 + 4 * ε₁ * c x)) / (2 * ε₁)) =
        (ε₂ * b x + Real.sqrt ((ε₂ * b x) ^ 2 + 4 * ε₁ * c x)) / 2 := by field_simp
    rw [hmul]
    have hsq := le_sqrt_discriminant ε₁ ε₂ (b x) (c x) hε₁ hcx_pos.le
    have h1 : ε₂ * lam ≤ ε₂ * b x := mul_le_mul_of_nonneg_left (hb_ge x hx) hε₂.le
    linarith
  have hinv : (Real.sqrt (ε₁ * mu1 ε₁ ε₂ b c))⁻¹ ≤ (Real.sqrt (ε₂ * lam))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hε₂ hlam)) (Real.sqrt_le_sqrt hlow)
  calc
    ε₂ * (Real.sqrt (ε₁ * mu1 ε₁ ε₂ b c))⁻¹
      ≤ ε₂ * (Real.sqrt (ε₂ * lam))⁻¹ := mul_le_mul_of_nonneg_left hinv hε₂.le
    _ = (Real.sqrt lam)⁻¹ * Real.sqrt ε₂ := by
      rw [Real.sqrt_mul hε₂.le, mul_inv]
      have hsq : Real.sqrt ε₂ * Real.sqrt ε₂ = ε₂ := Real.mul_self_sqrt hε₂.le
      have hne1 : Real.sqrt ε₂ ≠ 0 := (Real.sqrt_pos.mpr hε₂).ne'
      have hne2 : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
      field_simp
      rw [sq, hsq]

/-- Exponent `-1/2` formulation of the second part of Eq. (5). -/
theorem eps2_mul_rpow_neg_half_eps1_mu1_le {ε₁ ε₂ lam β : ℝ} {b c : ℝ → ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hlam : 0 < lam) (hβ : 0 < β)
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    (hb_ge : ∀ x ∈ Icc (0 : ℝ) 1, lam ≤ b x)
    (hc_ge : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ c x) :
    ε₂ * (ε₁ * mu1 ε₁ ε₂ b c) ^ (-(1 / 2 : ℝ)) ≤ (Real.sqrt lam)⁻¹ * ε₂ ^ (1 / 2 : ℝ) := by
  have hpos : 0 < ε₁ * mu1 ε₁ ε₂ b c :=
    mul_pos hε₁ (mu1_pos hε₁ hε₂ hlam hβ hb hc hb_ge hc_ge)
  rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  exact eps2_mul_inv_sqrt_eps1_mu1_le hε₁ hε₂ hlam hβ hb hc hb_ge hc_ge

/-- Lower bound on `μ₀⁻¹` in terms of `ε₂ + √ε₁` (supporting Remark 1). -/
theorem eps2_add_sqrt_eps1_le_inv_mu0 {lam β : ℝ} {b c : ℝ → ℝ}
    (hlam : 0 < lam) (hβ : 0 < β)
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    (hb_ge : ∀ x ∈ Icc (0 : ℝ) 1, lam ≤ b x)
    (hc_ge : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ c x) :
    ∃ C > 0, ∀ {ε₁ ε₂ : ℝ}, 0 < ε₁ → 0 < ε₂ →
      ε₂ + Real.sqrt ε₁ ≤ C * (mu0 ε₁ ε₂ b c)⁻¹ := by
  have hMc : 0 < supNormOn c := supNormOn_pos hβ hc hc_ge
  refine ⟨supNormOn c / lam + Real.sqrt (supNormOn c), by positivity, ?_⟩
  intro ε₁ ε₂ hε₁ hε₂
  obtain ⟨x, hx, hmu⟩ := exists_mu0_attained (ε₁ := ε₁) (ε₂ := ε₂) hb hc
  have hbx_pos : 0 < b x := lt_of_lt_of_le hlam (hb_ge x hx)
  have hcx_pos : 0 < c x := lt_of_lt_of_le hβ (hc_ge x hx)
  have hmu_pos : 0 < mu0 ε₁ ε₂ b c := mu0_pos hε₁ hβ hb hc hc_ge
  have hinv_eq : (mu0 ε₁ ε₂ b c)⁻¹ =
      (ε₂ * b x + Real.sqrt ((ε₂ * b x) ^ 2 + 4 * ε₁ * c x)) / (2 * c x) := by
    rw [hmu, neg_charRoot0_eq_div hε₁ hε₂ hbx_pos hcx_pos, inv_div]
  have h1 : ε₂ ≤ (supNormOn c / lam) * (mu0 ε₁ ε₂ b c)⁻¹ := by
    have hmul := eps2_mul_mu0_le hε₁ hε₂ hlam hβ hb hc hb_ge hc_ge
    rw [← le_div_iff₀ hmu_pos] at hmul
    simpa [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using hmul
  have h2 : Real.sqrt ε₁ ≤ Real.sqrt (supNormOn c) * (mu0 ε₁ ε₂ b c)⁻¹ := by
    have hsq_lb : 2 * Real.sqrt (ε₁ * c x) ≤ Real.sqrt ((ε₂ * b x) ^ 2 + 4 * ε₁ * c x) := by
      have h4 : (2 : ℝ) * Real.sqrt (ε₁ * c x) = Real.sqrt (4 * (ε₁ * c x)) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (ε₂ * b x)])
    have hmu_lb : Real.sqrt (ε₁ * c x) / c x ≤ (mu0 ε₁ ε₂ b c)⁻¹ := by
      rw [hinv_eq, div_le_div_iff₀ hcx_pos (by positivity)]
      have h0 : 0 ≤ ε₂ * b x * c x := by positivity
      have hmul_c := mul_le_mul_of_nonneg_right hsq_lb hcx_pos.le
      linarith
    have hsqrt_c : Real.sqrt (c x) ≤ Real.sqrt (supNormOn c) :=
      Real.sqrt_le_sqrt ((le_abs_self _).trans (abs_le_supNormOn hc hx))
    have hprod_eq : Real.sqrt ε₁ = (Real.sqrt (ε₁ * c x) / c x) * Real.sqrt (c x) := by
      rw [Real.sqrt_mul hε₁.le]
      have hne : Real.sqrt (c x) ≠ 0 := (Real.sqrt_pos.mpr hcx_pos).ne'
      field_simp [hne]; rw [Real.sq_sqrt hcx_pos.le]
    calc
      Real.sqrt ε₁ = (Real.sqrt (ε₁ * c x) / c x) * Real.sqrt (c x) := hprod_eq
      _ ≤ (mu0 ε₁ ε₂ b c)⁻¹ * Real.sqrt (supNormOn c) :=
        mul_le_mul hmu_lb hsqrt_c (Real.sqrt_nonneg _) (inv_nonneg.mpr hmu_pos.le)
      _ = Real.sqrt (supNormOn c) * (mu0 ε₁ ε₂ b c)⁻¹ := mul_comm _ _
  linarith

/-- Consequence of Eq. (12) (`μ₀⁻¹ ≤ N⁻¹`): `ε₂ ≤ C N⁻¹` and `√ε₁ ≤ C N⁻¹`. -/
theorem eps2_and_sqrt_eps1_le_inv_N {lam β : ℝ} {b c : ℝ → ℝ}
    (hlam : 0 < lam) (hβ : 0 < β)
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    (hb_ge : ∀ x ∈ Icc (0 : ℝ) 1, lam ≤ b x)
    (hc_ge : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ c x) :
    ∃ C > 0, ∀ {ε₁ ε₂ : ℝ} {N : ℕ}, 0 < ε₁ → 0 < ε₂ →
      (mu0 ε₁ ε₂ b c)⁻¹ ≤ (N : ℝ)⁻¹ →
      ε₂ ≤ C * (N : ℝ)⁻¹ ∧ Real.sqrt ε₁ ≤ C * (N : ℝ)⁻¹ := by
  obtain ⟨C, hC, hbound⟩ := eps2_add_sqrt_eps1_le_inv_mu0 hlam hβ hb hc hb_ge hc_ge
  refine ⟨C, hC, ?_⟩
  intro ε₁ ε₂ N hε₁ hε₂ hN
  have hsum : ε₂ + Real.sqrt ε₁ ≤ C * (N : ℝ)⁻¹ :=
    (hbound hε₁ hε₂).trans (mul_le_mul_of_nonneg_left hN hC.le)
  exact ⟨le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hsum,
    le_trans (le_add_of_nonneg_left hε₂.le) hsum⟩

/-! ### 2. Bakhvalov-type mesh properties -/

private theorem mu_ge_sixteen {μ : ℝ} {N : ℕ} (hN : 16 ≤ N)
    (hμ_pos : 0 < μ) (hinv : μ⁻¹ ≤ (N : ℝ)⁻¹) : 16 ≤ μ := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hle : (N : ℝ) ≤ μ := (inv_le_inv₀ hμ_pos hN_pos).mp hinv
  have h16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact h16.trans hle

private theorem quarter_cast_eq {N : ℕ} (hN : 16 ≤ N) (hdiv4 : 4 ∣ N) :
    ((N / 4 : ℕ) : ℝ) / (N : ℝ) = 1 / 4 := by
  obtain ⟨k, hk⟩ := hdiv4
  have hk_pos : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  subst hk
  rw [Nat.mul_div_right k (by norm_num : 0 < 4), Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hk_pos]

private theorem three_quarters_cast_eq {N : ℕ} (hN : 16 ≤ N) (hdiv4 : 4 ∣ N) :
    ((3 * N / 4 : ℕ) : ℝ) / (N : ℝ) = 3 / 4 := by
  obtain ⟨k, hk⟩ := hdiv4
  have hk_pos : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  subst hk
  rw [show 3 * (4 * k) = 4 * (3 * k) by ring,
    Nat.mul_div_right (3 * k) (by norm_num : 0 < 4)]
  push_cast
  field_simp [hk_pos]

/-- `φ₀(0) = 0`. -/
@[simp]
theorem meshGenPhi0_zero (μ₀ : ℝ) : meshGenPhi0 μ₀ 0 = 0 := by
  rw [meshGenPhi0_def, mul_zero, sub_zero, Real.log_one, neg_zero]

/-- `φ₀(1/4) = ln μ₀`. -/
theorem meshGenPhi0_quarter (μ₀ : ℝ) :
    meshGenPhi0 μ₀ (1 / 4) = Real.log μ₀ := by
  rw [meshGenPhi0_def]
  have heq : 1 - 4 * (1 - μ₀⁻¹) * (1 / 4 : ℝ) = μ₀⁻¹ := by ring
  rw [heq, Real.log_inv, neg_neg]

/-- `φ₁(3/4) = ln μ₁`. -/
theorem meshGenPhi1_three_quarters (μ₁ : ℝ) :
    meshGenPhi1 μ₁ (3 / 4) = Real.log μ₁ := by
  rw [meshGenPhi1_def]
  have heq : 1 - 4 * (1 - μ₁⁻¹) * (1 - 3 / 4 : ℝ) = μ₁⁻¹ := by ring
  rw [heq, Real.log_inv, neg_neg]

/-- `φ₁(1) = 0`. -/
@[simp]
theorem meshGenPhi1_one (μ₁ : ℝ) : meshGenPhi1 μ₁ 1 = 0 := by
  rw [meshGenPhi1_def, sub_self, mul_zero, sub_zero, Real.log_one, neg_zero]

/-- `x₀ = 0`. -/
@[simp]
theorem bakhvalovNode_zero (τ p μ₀ μ₁ : ℝ) (N : ℕ) :
    bakhvalovNode τ p μ₀ μ₁ N 0 = 0 := by
  rw [bakhvalovNode_def, ite_eq_left (Nat.zero_le _), Nat.cast_zero, zero_div,
    meshGenPhi0_zero, mul_zero]

/-- `x_{N/4} = σ₀` when `4 ∣ N` and `N ≥ 16`. -/
theorem bakhvalovNode_quarter (τ p μ₀ μ₁ : ℝ) {N : ℕ} (hN : 16 ≤ N) (hdiv4 : 4 ∣ N) :
    bakhvalovNode τ p μ₀ μ₁ N (N / 4) = sigma τ p μ₀ := by
  rw [bakhvalovNode_def, ite_eq_left le_rfl, quarter_cast_eq hN hdiv4,
    meshGenPhi0_quarter, sigma_def]

/-- `x_{3N/4} = 1 - σ₁` when `4 ∣ N` and `N ≥ 16`. -/
theorem bakhvalovNode_three_quarters (τ p μ₀ μ₁ : ℝ) {N : ℕ} (hN : 16 ≤ N) (hdiv4 : 4 ∣ N) :
    bakhvalovNode τ p μ₀ μ₁ N (3 * N / 4) = 1 - sigma τ p μ₁ := by
  rw [bakhvalovNode_def, ite_eq_right (by omega), ite_eq_left le_rfl,
    three_quarters_cast_eq hN hdiv4, sigma_def]
  ring

/-- `x_N = 1` when `N ≥ 16`. -/
theorem bakhvalovNode_N (τ p μ₀ μ₁ : ℝ) {N : ℕ} (hN : 16 ≤ N) :
    bakhvalovNode τ p μ₀ μ₁ N N = 1 := by
  rw [bakhvalovNode_def, ite_eq_right (by omega), ite_eq_right (by omega)]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [div_self hN0, meshGenPhi1_one, mul_zero, sub_zero]

/-- Left branch formula of `bakhvalovNode` for `i ≤ N / 4`. -/
theorem bakhvalovNode_eq_left_of_le (τ p μ₀ μ₁ : ℝ) {N i : ℕ} (hi : i ≤ N / 4) :
    bakhvalovNode τ p μ₀ μ₁ N i =
      (τ / (p * μ₀)) * meshGenPhi0 μ₀ ((i : ℝ) / (N : ℝ)) := by
  rw [bakhvalovNode_def, ite_eq_left hi]

/-- Middle branch formula of `bakhvalovNode` for `N / 4 ≤ i ≤ 3 * N / 4` (including `i = N / 4`). -/
theorem bakhvalovNode_eq_middle_of_mem (τ p μ₀ μ₁ : ℝ) {N i : ℕ} (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
    (hi1 : N / 4 ≤ i) (hi2 : i ≤ 3 * N / 4) :
    bakhvalovNode τ p μ₀ μ₁ N i =
      sigma τ p μ₀ + 2 * ((i : ℝ) / (N : ℝ) - 1 / 4) * (1 - sigma τ p μ₀ - sigma τ p μ₁) := by
  rcases eq_or_lt_of_le hi1 with rfl | hlt
  · rw [bakhvalovNode_quarter τ p μ₀ μ₁ hN hdiv4, quarter_cast_eq hN hdiv4]
    ring
  · rw [bakhvalovNode_def, ite_eq_right (by omega), ite_eq_left hi2]

/-- Right branch formula of `bakhvalovNode` for `3 * N / 4 ≤ i` (including `i = 3 * N / 4`). -/
theorem bakhvalovNode_eq_right_of_mem (τ p μ₀ μ₁ : ℝ) {N i : ℕ} (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
    (hi : 3 * N / 4 ≤ i) :
    bakhvalovNode τ p μ₀ μ₁ N i =
      1 - (τ / (p * μ₁)) * meshGenPhi1 μ₁ ((i : ℝ) / (N : ℝ)) := by
  rcases eq_or_lt_of_le hi with rfl | hlt
  · rw [bakhvalovNode_three_quarters τ p μ₀ μ₁ hN hdiv4, three_quarters_cast_eq hN hdiv4,
      meshGenPhi1_three_quarters, sigma_def]
  · rw [bakhvalovNode_def, ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem left_arg_pos {μ₀ : ℝ} {N i : ℕ} (hN : 16 ≤ N) (hμ₀ : 0 < μ₀)
    (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹) (hi : i ≤ N / 4) :
    0 < 1 - 4 * (1 - μ₀⁻¹) * ((i : ℝ) / (N : ℝ)) := by
  have h16 : 16 ≤ μ₀ := mu_ge_sixteen hN hμ₀ hinv₀
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hi_le : (i : ℝ) / (N : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hN_pos]
    have h4i : (4 : ℝ) * i ≤ N := by exact_mod_cast (by omega : 4 * i ≤ N)
    linarith
  have h01 : 0 ≤ 1 - μ₀⁻¹ := by
    have : μ₀⁻¹ ≤ 1 := by rw [inv_le_one₀ hμ₀]; linarith
    linarith
  have hprod : 4 * (1 - μ₀⁻¹) * ((i : ℝ) / (N : ℝ)) ≤ 4 * (1 - μ₀⁻¹) * (1 / 4) :=
    mul_le_mul_of_nonneg_left hi_le (by linarith)
  have hinv_pos : 0 < μ₀⁻¹ := inv_pos.mpr hμ₀
  linarith

private theorem left_arg_strict_anti {μ₀ : ℝ} {N i j : ℕ} (hN : 16 ≤ N) (hμ₀ : 0 < μ₀)
    (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹) (hij : i < j) :
    1 - 4 * (1 - μ₀⁻¹) * ((j : ℝ) / (N : ℝ)) <
      1 - 4 * (1 - μ₀⁻¹) * ((i : ℝ) / (N : ℝ)) := by
  have h16 : 16 ≤ μ₀ := mu_ge_sixteen hN hμ₀ hinv₀
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1m : 0 < 1 - μ₀⁻¹ := by
    have : μ₀⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have hij' : ((i : ℝ) / (N : ℝ)) < (j : ℝ) / (N : ℝ) :=
    div_lt_div_of_pos_right (by exact_mod_cast hij) hN_pos
  nlinarith

private theorem right_arg_pos {μ₁ : ℝ} {N i : ℕ} (hN : 16 ≤ N) (hdiv4 : 4 ∣ N) (hμ₁ : 0 < μ₁)
    (hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹) (hi1 : 3 * N / 4 ≤ i) :
    0 < 1 - 4 * (1 - μ₁⁻¹) * (1 - (i : ℝ) / (N : ℝ)) := by
  have h16 : 16 ≤ μ₁ := mu_ge_sixteen hN hμ₁ hinv₁
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h34 : (3 : ℝ) / 4 ≤ (i : ℝ) / (N : ℝ) := by
    rw [← three_quarters_cast_eq hN hdiv4]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hi1) hN_pos.le
  have h1i : 1 - (i : ℝ) / (N : ℝ) ≤ 1 / 4 := by linarith
  have h01 : 0 ≤ 1 - μ₁⁻¹ := by
    have : μ₁⁻¹ ≤ 1 := by rw [inv_le_one₀ hμ₁]; linarith
    linarith
  have hprod : 4 * (1 - μ₁⁻¹) * (1 - (i : ℝ) / (N : ℝ)) ≤ 4 * (1 - μ₁⁻¹) * (1 / 4) :=
    mul_le_mul_of_nonneg_left h1i (by linarith)
  have hinv_pos : 0 < μ₁⁻¹ := inv_pos.mpr hμ₁
  linarith

private theorem right_arg_strict_mono {μ₁ : ℝ} {N i j : ℕ} (hN : 16 ≤ N) (hμ₁ : 0 < μ₁)
    (hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹) (hij : i < j) :
    1 - 4 * (1 - μ₁⁻¹) * (1 - (i : ℝ) / (N : ℝ)) <
      1 - 4 * (1 - μ₁⁻¹) * (1 - (j : ℝ) / (N : ℝ)) := by
  have h16 : 16 ≤ μ₁ := mu_ge_sixteen hN hμ₁ hinv₁
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1m : 0 < 1 - μ₁⁻¹ := by
    have : μ₁⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have hij' : ((i : ℝ) / (N : ℝ)) < (j : ℝ) / (N : ℝ) :=
    div_lt_div_of_pos_right (by exact_mod_cast hij) hN_pos
  nlinarith

private theorem bakhvalovNode_step_lt {τ p μ₀ μ₁ : ℝ} {N i : ℕ}
    (hp : 0 < p) (hτ : 1 ≤ τ) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
    (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁)
    (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹) (hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹)
    (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4) :
    bakhvalovNode τ p μ₀ μ₁ N i < bakhvalovNode τ p μ₀ μ₁ N (i + 1) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hcoeff₀ : 0 < τ / (p * μ₀) := by positivity
  have hcoeff₁ : 0 < τ / (p * μ₁) := by positivity
  by_cases hi1 : i + 1 ≤ N / 4
  · rw [bakhvalovNode_eq_left_of_le τ p μ₀ μ₁ (by omega : i ≤ N / 4),
      bakhvalovNode_eq_left_of_le τ p μ₀ μ₁ hi1]
    refine mul_lt_mul_of_pos_left ?_ hcoeff₀
    rw [meshGenPhi0_def, meshGenPhi0_def, neg_lt_neg_iff]
    exact Real.log_lt_log (left_arg_pos hN hμ₀ hinv₀ hi1)
      (left_arg_strict_anti hN hμ₀ hinv₀ (Nat.lt_succ_self i))
  · by_cases hi2 : i + 1 ≤ 3 * N / 4
    · have him : N / 4 ≤ i := by omega
      rw [bakhvalovNode_eq_middle_of_mem τ p μ₀ μ₁ hN hdiv4 him (by omega),
        bakhvalovNode_eq_middle_of_mem τ p μ₀ μ₁ hN hdiv4 (by omega) hi2]
      have hpos_span : 0 < 1 - sigma τ p μ₀ - sigma τ p μ₁ := by linarith
      have hlt_t : ((i : ℝ) / (N : ℝ) - 1 / 4) < ((↑(i + 1) : ℝ) / (N : ℝ) - 1 / 4) := by
        have : ((i : ℝ) / (N : ℝ)) < (↑(i + 1) : ℝ) / (N : ℝ) :=
          div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self i) hN_pos
        linarith
      nlinarith
    · have hi3 : 3 * N / 4 ≤ i := by omega
      rw [bakhvalovNode_eq_right_of_mem τ p μ₀ μ₁ hN hdiv4 hi3,
        bakhvalovNode_eq_right_of_mem τ p μ₀ μ₁ hN hdiv4 (by omega)]
      have hlt_phi : meshGenPhi1 μ₁ ((↑(i + 1) : ℝ) / (N : ℝ)) <
          meshGenPhi1 μ₁ ((i : ℝ) / (N : ℝ)) := by
        rw [meshGenPhi1_def, meshGenPhi1_def, neg_lt_neg_iff]
        exact Real.log_lt_log (right_arg_pos hN hdiv4 hμ₁ hinv₁ hi3)
          (right_arg_strict_mono hN hμ₁ hinv₁ (Nat.lt_succ_self i))
      nlinarith

/-- Strict monotonicity of the Bakhvalov-type mesh nodes `bakhvalovFin`. -/
theorem bakhvalovFin_strictMono {τ p μ₀ μ₁ : ℝ} {N : ℕ}
    (hp : 0 < p) (hτ : 1 ≤ τ) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
    (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁)
    (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹) (hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹)
    (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4) :
    StrictMono (bakhvalovFin τ p μ₀ μ₁ N) := by
  intro i j hij
  have hij' : i.1 < j.1 := hij
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hij'
  have hk_eq : j.1 = i.1 + k + 1 := by omega
  clear hij' hk
  rw [bakhvalovFin_apply, bakhvalovFin_apply, hk_eq]
  clear hk_eq
  induction k with
  | zero =>
    exact bakhvalovNode_step_lt (i := i.1) hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
  | succ k ih =>
    have hstep := bakhvalovNode_step_lt (i := i.1 + k + 1) hp hτ hN hdiv4 hμ₀ hμ₁
      hinv₀ hinv₁ hσ₀ hσ₁
    simpa [Nat.add_assoc] using ih.trans hstep

/-- `bakhvalovFin ... 0 = 0`. -/
theorem bakhvalovFin_zero (τ p μ₀ μ₁ : ℝ) (N : ℕ) :
    bakhvalovFin τ p μ₀ μ₁ N 0 = 0 := by
  rw [bakhvalovFin_apply, Fin.val_zero, bakhvalovNode_zero]

/-- `bakhvalovFin ... (Fin.last N) = 1` when `N ≥ 16`. -/
theorem bakhvalovFin_last (τ p μ₀ μ₁ : ℝ) {N : ℕ} (hN : 16 ≤ N) :
    bakhvalovFin τ p μ₀ μ₁ N (Fin.last N) = 1 := by
  rw [bakhvalovFin_apply, Fin.val_last, bakhvalovNode_N τ p μ₀ μ₁ hN]

/-- Every mesh step `h_i = x_{i+1} - x_i` (`0 ≤ i < N`) is strictly positive. -/
theorem meshSize_pos {τ p μ₀ μ₁ : ℝ} {N i : ℕ}
    (hp : 0 < p) (hτ : 1 ≤ τ) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
    (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁)
    (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹) (hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹)
    (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4) :
    0 < meshSize τ p μ₀ μ₁ N i := by
  rw [meshSize_def, sub_pos]
  exact bakhvalovNode_step_lt hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁

private theorem one_sub_bakhvalovNode_right {τ p μ₀ μ₁ : ℝ} {N i : ℕ}
    (hN : 16 ≤ N) (hdiv4 : 4 ∣ N) (hi : 3 * N / 4 ≤ i) (hiN : i ≤ N) :
    1 - bakhvalovNode τ p μ₀ μ₁ N i =
      bakhvalovNode τ p μ₁ μ₀ N (N - i) := by
  have hle : N - i ≤ N / 4 := by omega
  rw [bakhvalovNode_eq_right_of_mem τ p μ₀ μ₁ hN hdiv4 hi,
    bakhvalovNode_eq_left_of_le τ p μ₁ μ₀ hle, meshGenPhi1_def, meshGenPhi0_def]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hsub : 1 - (i : ℝ) / (N : ℝ) = ((N - i : ℕ) : ℝ) / (N : ℝ) := by
    rw [Nat.cast_sub hiN]; field_simp [hN0]
  rw [hsub]; ring

private theorem meshSize_right_eq_left {τ p μ₀ μ₁ : ℝ} {N i : ℕ}
    (hN : 16 ≤ N) (hdiv4 : 4 ∣ N) (hi : 3 * N / 4 ≤ i) (hiN : i < N) :
    meshSize τ p μ₀ μ₁ N i = meshSize τ p μ₁ μ₀ N (N - 1 - i) := by
  rw [meshSize_def, meshSize_def]
  have h1 := one_sub_bakhvalovNode_right (τ := τ) (p := p) (μ₀ := μ₀) (μ₁ := μ₁) hN hdiv4 hi hiN.le
  have h2 := one_sub_bakhvalovNode_right (τ := τ) (p := p) (μ₀ := μ₀) (μ₁ := μ₁) hN hdiv4
    (by omega : 3 * N / 4 ≤ i + 1) (by omega : i + 1 ≤ N)
  have hidx : N - (i + 1) = N - 1 - i := by omega
  have hidx2 : N - i = N - 1 - i + 1 := by omega
  rw [hidx] at h2
  rw [hidx2] at h1
  linarith

private theorem quarter_sub_one_div_eq {N : ℕ} (hN : 16 ≤ N) (hdiv4 : 4 ∣ N) :
    ((N / 4 - 1 : ℕ) : ℝ) / (N : ℝ) = 1 / 4 - (N : ℝ)⁻¹ := by
  rw [Nat.cast_sub (by omega : 1 ≤ N / 4), Nat.cast_one, sub_div, quarter_cast_eq hN hdiv4,
    one_div]
  ring

private theorem quarter_sub_two_div_eq {N : ℕ} (hN : 16 ≤ N) (hdiv4 : 4 ∣ N) :
    ((N / 4 - 2 : ℕ) : ℝ) / (N : ℝ) = 1 / 4 - 2 * (N : ℝ)⁻¹ := by
  rw [Nat.cast_sub (by omega : 2 ≤ N / 4), Nat.cast_ofNat, sub_div, quarter_cast_eq hN hdiv4]
  ring

/-- Exact decay value `exp(-p μ₀ x_i) = (1 - 4(1 - μ₀⁻¹) i / N)^τ` for `i ≤ N / 4`. -/
theorem exp_neg_left_node {τ p μ₀ μ₁ : ℝ} {N i : ℕ}
    (hp : 0 < p) (hN : 16 ≤ N) (hμ₀ : 0 < μ₀) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹)
    (hi : i ≤ N / 4) :
    Real.exp (-p * μ₀ * bakhvalovNode τ p μ₀ μ₁ N i) =
      (1 - 4 * (1 - μ₀⁻¹) * ((i : ℝ) / (N : ℝ))) ^ τ := by
  rw [bakhvalovNode_eq_left_of_le τ p μ₀ μ₁ hi, meshGenPhi0_def]
  have harg : 0 < 1 - 4 * (1 - μ₀⁻¹) * ((i : ℝ) / (N : ℝ)) := left_arg_pos hN hμ₀ hinv₀ hi
  have hμ₀_ne : μ₀ ≠ 0 := hμ₀.ne'
  have hp_ne : p ≠ 0 := hp.ne'
  have hexp : -p * μ₀ * ((τ / (p * μ₀)) * -Real.log (1 - 4 * (1 - μ₀⁻¹) * ((i : ℝ) / (N : ℝ)))) =
      Real.log (1 - 4 * (1 - μ₀⁻¹) * ((i : ℝ) / (N : ℝ))) * τ := by
    field_simp
  rw [hexp, ← Real.rpow_def_of_pos harg]

/-- Exact decay value `exp(-p μ₁ (1 - x_i)) = (1 - 4(1 - μ₁⁻¹)(1 - i / N))^τ`
for `3 * N / 4 ≤ i ≤ N`. -/
theorem exp_neg_right_node {τ p μ₀ μ₁ : ℝ} {N i : ℕ}
    (hp : 0 < p) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N) (hμ₁ : 0 < μ₁)
    (hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹) (hi : 3 * N / 4 ≤ i) (hiN : i ≤ N) :
    Real.exp (-p * μ₁ * (1 - bakhvalovNode τ p μ₀ μ₁ N i)) =
      (1 - 4 * (1 - μ₁⁻¹) * (1 - (i : ℝ) / (N : ℝ))) ^ τ := by
  rw [one_sub_bakhvalovNode_right hN hdiv4 hi hiN,
    exp_neg_left_node hp hN hμ₁ hinv₁ (by omega : N - i ≤ N / 4)]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hsub : ((N - i : ℕ) : ℝ) / (N : ℝ) = 1 - (i : ℝ) / (N : ℝ) := by
    rw [Nat.cast_sub hiN]; field_simp [hN0]
  rw [hsub]

/-- `exp(-p μ₀ x_{N/4}) = μ₀^{-τ}`. -/
theorem exp_neg_left_transition {τ p μ₀ μ₁ : ℝ} {N : ℕ}
    (hp : 0 < p) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N) (hμ₀ : 0 < μ₀) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹) :
    Real.exp (-p * μ₀ * bakhvalovNode τ p μ₀ μ₁ N (N / 4)) = μ₀ ^ (-τ) := by
  rw [exp_neg_left_node hp hN hμ₀ hinv₀ le_rfl, quarter_cast_eq hN hdiv4]
  have heq : 1 - 4 * (1 - μ₀⁻¹) * (1 / 4 : ℝ) = μ₀⁻¹ := by ring
  rw [heq, Real.inv_rpow hμ₀.le, ← Real.rpow_neg hμ₀.le]

/-- `exp(-p μ₁ (1 - x_{3N/4})) = μ₁^{-τ}`. -/
theorem exp_neg_right_transition {τ p μ₀ μ₁ : ℝ} {N : ℕ}
    (hp : 0 < p) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N) (hμ₁ : 0 < μ₁) (hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹) :
    Real.exp (-p * μ₁ * (1 - bakhvalovNode τ p μ₀ μ₁ N (3 * N / 4))) = μ₁ ^ (-τ) := by
  rw [one_sub_bakhvalovNode_right hN hdiv4 le_rfl (by omega : 3 * N / 4 ≤ N),
    show N - 3 * N / 4 = N / 4 by omega]
  exact exp_neg_left_transition hp hN hdiv4 hμ₁ hinv₁

/-- `exp(-p μ₀ x_{N/4 - 1}) ≤ 5^τ N^{-τ}`. -/
theorem exp_neg_left_transition_prev {τ p μ₀ μ₁ : ℝ} {N : ℕ}
    (hp : 0 < p) (hτ : 0 ≤ τ) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
    (hμ₀ : 0 < μ₀) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹) :
    Real.exp (-p * μ₀ * bakhvalovNode τ p μ₀ μ₁ N (N / 4 - 1)) ≤
      (5 : ℝ) ^ τ * (N : ℝ) ^ (-τ) := by
  have hle : N / 4 - 1 ≤ N / 4 := Nat.sub_le _ _
  rw [exp_neg_left_node hp hN hμ₀ hinv₀ hle, quarter_sub_one_div_eq hN hdiv4]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have harg : 1 - 4 * (1 - μ₀⁻¹) * (1 / 4 - (N : ℝ)⁻¹) =
      μ₀⁻¹ + 4 * (1 - μ₀⁻¹) * (N : ℝ)⁻¹ := by ring
  rw [harg]
  have hbase_nonneg : 0 ≤ μ₀⁻¹ + 4 * (1 - μ₀⁻¹) * (N : ℝ)⁻¹ := by
    rw [← harg, ← quarter_sub_one_div_eq hN hdiv4]; exact (left_arg_pos hN hμ₀ hinv₀ hle).le
  have hbase_le : μ₀⁻¹ + 4 * (1 - μ₀⁻¹) * (N : ℝ)⁻¹ ≤ 5 * (N : ℝ)⁻¹ := by
    have : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hN_pos.le
    have : 1 - μ₀⁻¹ ≤ 1 := by linarith [inv_pos.mpr hμ₀]
    nlinarith
  calc
    (μ₀⁻¹ + 4 * (1 - μ₀⁻¹) * (N : ℝ)⁻¹) ^ τ ≤ (5 * (N : ℝ)⁻¹) ^ τ :=
      Real.rpow_le_rpow hbase_nonneg hbase_le hτ
    _ = (5 : ℝ) ^ τ * ((N : ℝ)⁻¹) ^ τ :=
      Real.mul_rpow (by norm_num) (inv_nonneg.mpr hN_pos.le)
    _ = (5 : ℝ) ^ τ * (N : ℝ) ^ (-τ) := by
      rw [Real.inv_rpow hN_pos.le, ← Real.rpow_neg hN_pos.le]

/-- `exp(-p μ₁ (1 - x_{3N/4 + 1})) ≤ 5^τ N^{-τ}`. -/
theorem exp_neg_right_transition_next {τ p μ₀ μ₁ : ℝ} {N : ℕ}
    (hp : 0 < p) (hτ : 0 ≤ τ) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
    (hμ₁ : 0 < μ₁) (hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹) :
    Real.exp (-p * μ₁ * (1 - bakhvalovNode τ p μ₀ μ₁ N (3 * N / 4 + 1))) ≤
      (5 : ℝ) ^ τ * (N : ℝ) ^ (-τ) := by
  rw [one_sub_bakhvalovNode_right hN hdiv4 (by omega) (by omega),
    show N - (3 * N / 4 + 1) = N / 4 - 1 by omega]
  exact exp_neg_left_transition_prev hp hτ hN hdiv4 hμ₁ hinv₁

/-- `x_{N/4 - 1} ≤ (τ / (p μ₀)) ln N`. -/
theorem bakhvalovNode_quarter_sub_one_le {τ p μ₀ μ₁ : ℝ} {N : ℕ}
    (hp : 0 < p) (hτ : 0 ≤ τ) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
    (hμ₀ : 0 < μ₀) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹) :
    bakhvalovNode τ p μ₀ μ₁ N (N / 4 - 1) ≤ (τ / (p * μ₀)) * Real.log (N : ℝ) := by
  have hle : N / 4 - 1 ≤ N / 4 := Nat.sub_le _ _
  rw [bakhvalovNode_eq_left_of_le τ p μ₀ μ₁ hle, meshGenPhi0_def, quarter_sub_one_div_eq hN hdiv4]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have harg : 1 - 4 * (1 - μ₀⁻¹) * (1 / 4 - (N : ℝ)⁻¹) =
      μ₀⁻¹ + 4 * (1 - μ₀⁻¹) * (N : ℝ)⁻¹ := by ring
  rw [harg]
  have h16 : 16 ≤ μ₀ := mu_ge_sixteen hN hμ₀ hinv₀
  have hlow : (N : ℝ)⁻¹ ≤ μ₀⁻¹ + 4 * (1 - μ₀⁻¹) * (N : ℝ)⁻¹ := by
    have h1m : 1 / 2 ≤ 1 - μ₀⁻¹ := by
      have : μ₀⁻¹ ≤ 1 / 16 := by rw [inv_le_comm₀ hμ₀ (by norm_num)]; linarith
      linarith
    have hinvN : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hN_pos.le
    have hinvμ : 0 < μ₀⁻¹ := inv_pos.mpr hμ₀
    nlinarith
  have hlog : -Real.log (μ₀⁻¹ + 4 * (1 - μ₀⁻¹) * (N : ℝ)⁻¹) ≤ Real.log (N : ℝ) := by
    have hle_log := Real.log_le_log (inv_pos.mpr hN_pos) hlow
    rw [Real.log_inv] at hle_log
    linarith
  exact mul_le_mul_of_nonneg_left hlog (by positivity)

/-! ### 3. Lemma 2 -/

private theorem meshSize_left_eq {τ p μ₀ μ₁ : ℝ} {N i : ℕ}
    (hN : 16 ≤ N) (hμ₀ : 0 < μ₀) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹) (hi : i + 1 ≤ N / 4) :
    meshSize τ p μ₀ μ₁ N i =
      (τ / (p * μ₀)) * Real.log
        ((1 - 4 * (1 - μ₀⁻¹) * ((i : ℝ) / (N : ℝ))) /
          (1 - 4 * (1 - μ₀⁻¹) * ((↑(i + 1) : ℝ) / (N : ℝ)))) := by
  rw [meshSize_def, bakhvalovNode_eq_left_of_le τ p μ₀ μ₁ (by omega : i ≤ N / 4),
    bakhvalovNode_eq_left_of_le τ p μ₀ μ₁ hi, meshGenPhi0_def, meshGenPhi0_def]
  have ha0 := left_arg_pos hN hμ₀ hinv₀ (by omega : i ≤ N / 4)
  have ha1 := left_arg_pos hN hμ₀ hinv₀ hi
  rw [← mul_sub, show -Real.log (1 - 4 * (1 - μ₀⁻¹) * (↑(i + 1) / (N : ℝ))) -
      -Real.log (1 - 4 * (1 - μ₀⁻¹) * ((i : ℝ) / (N : ℝ))) =
      Real.log (1 - 4 * (1 - μ₀⁻¹) * ((i : ℝ) / (N : ℝ))) -
        Real.log (1 - 4 * (1 - μ₀⁻¹) * (↑(i + 1) / (N : ℝ))) by ring,
    ← Real.log_div ha0.ne' ha1.ne']

/-- Monotonicity of left-layer mesh step sizes: `h_i ≤ h_{i+1}` for `i + 1 ≤ N / 4 - 1`. -/
theorem meshSize_mono_left {τ p μ₀ μ₁ : ℝ} {N i : ℕ}
    (hp : 0 < p) (hτ : 0 ≤ τ) (hN : 16 ≤ N) (hμ₀ : 0 < μ₀) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹)
    (hi : i + 1 ≤ N / 4 - 1) :
    meshSize τ p μ₀ μ₁ N i ≤ meshSize τ p μ₀ μ₁ N (i + 1) := by
  have hi0 : i + 1 ≤ N / 4 := by omega
  have hi1 : i + 1 + 1 ≤ N / 4 := by omega
  rw [meshSize_left_eq hN hμ₀ hinv₀ hi0, meshSize_left_eq hN hμ₀ hinv₀ hi1]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  set ξ : ℝ := 4 * (1 - μ₀⁻¹) * (N : ℝ)⁻¹
  have hξ_nonneg : 0 ≤ ξ := by
    have h16 := mu_ge_sixteen hN hμ₀ hinv₀
    have : μ₀⁻¹ ≤ 1 := by rw [inv_le_one₀ hμ₀]; linarith
    positivity
  have ha1 : 0 < 1 - ξ * (i + 1 : ℕ) := by
    have : 1 - ξ * (i + 1 : ℕ) = 1 - 4 * (1 - μ₀⁻¹) * ((↑(i + 1) : ℝ) / (N : ℝ)) := by
      simp only [ξ]; ring
    rw [this]; exact left_arg_pos hN hμ₀ hinv₀ hi0
  have ha2 : 0 < 1 - ξ * (i + 2 : ℕ) := by
    have : 1 - ξ * (i + 2 : ℕ) = 1 - 4 * (1 - μ₀⁻¹) * ((↑(i + 1 + 1) : ℝ) / (N : ℝ)) := by
      simp only [ξ]; push_cast; ring
    rw [this]; exact left_arg_pos hN hμ₀ hinv₀ hi1
  have hr1 : (1 - 4 * (1 - μ₀⁻¹) * ((i : ℝ) / (N : ℝ))) /
      (1 - 4 * (1 - μ₀⁻¹) * ((↑(i + 1) : ℝ) / (N : ℝ))) = 1 + ξ / (1 - ξ * (i + 1 : ℕ)) := by
    rw [show 1 - 4 * (1 - μ₀⁻¹) * ((i : ℝ) / (N : ℝ)) = 1 - ξ * i by simp only [ξ]; ring,
      show 1 - 4 * (1 - μ₀⁻¹) * ((↑(i + 1) : ℝ) / (N : ℝ)) = 1 - ξ * (i + 1 : ℕ) by
        simp only [ξ]; ring,
      one_add_div ha1.ne']
    congr 1; push_cast; ring
  have hr2 : (1 - 4 * (1 - μ₀⁻¹) * ((↑(i + 1) : ℝ) / (N : ℝ))) /
      (1 - 4 * (1 - μ₀⁻¹) * ((↑(i + 1 + 1) : ℝ) / (N : ℝ))) =
      1 + ξ / (1 - ξ * (i + 2 : ℕ)) := by
    rw [show 1 - 4 * (1 - μ₀⁻¹) * ((↑(i + 1) : ℝ) / (N : ℝ)) = 1 - ξ * (i + 1 : ℕ) by
        simp only [ξ]; ring,
      show 1 - 4 * (1 - μ₀⁻¹) * ((↑(i + 1 + 1) : ℝ) / (N : ℝ)) = 1 - ξ * (i + 2 : ℕ) by
        simp only [ξ]; push_cast; ring,
      one_add_div ha2.ne']
    congr 1; push_cast; ring
  rw [hr1, hr2]
  apply Real.log_le_log (by positivity)
  have hden : 1 - ξ * (i + 2 : ℕ) ≤ 1 - ξ * (i + 1 : ℕ) := by push_cast; nlinarith [hξ_nonneg]
  gcongr

private theorem quarter_lt_log_34_div_19 : (1 / 4 : ℝ) < Real.log (34 / 19) := by
  rw [← Real.log_exp (1 / 4 : ℝ)]
  refine Real.log_lt_log (Real.exp_pos _) (lt_of_pow_lt_pow_left₀ 4 (by norm_num) ?_)
  have hpow : Real.exp (1 / 4 : ℝ) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  rw [hpow]; exact Real.exp_one_lt_three.trans (by norm_num)

private theorem half_lt_log_19_div_4 : (1 / 2 : ℝ) < Real.log (19 / 4) := by
  rw [← Real.log_exp (1 / 2 : ℝ)]
  refine Real.log_lt_log (Real.exp_pos _) (lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_)
  have hpow : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  rw [hpow]; exact Real.exp_one_lt_three.trans (by norm_num)

/-- Bounds on `h_{N/4 - 2}`: `τ / (4 p) μ₀⁻¹ ≤ h_{N/4 - 2} ≤ τ / p μ₀⁻¹`. -/
theorem meshSize_quarter_sub_two_bounds {τ p μ₀ μ₁ : ℝ} {N : ℕ}
    (hp : 0 < p) (hτ : 0 ≤ τ) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
    (hμ₀ : 0 < μ₀) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹) :
    (τ / (4 * p)) * μ₀⁻¹ ≤ meshSize τ p μ₀ μ₁ N (N / 4 - 2) ∧
      meshSize τ p μ₀ μ₁ N (N / 4 - 2) ≤ (τ / p) * μ₀⁻¹ := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h16 : 16 ≤ μ₀ := mu_ge_sixteen hN hμ₀ hinv₀
  have hi2 : N / 4 - 2 + 1 ≤ N / 4 := by omega
  have hcast2 : ((↑(N / 4 - 2 + 1) : ℝ) / (N : ℝ)) = 1 / 4 - (N : ℝ)⁻¹ := by
    rw [show N / 4 - 2 + 1 = N / 4 - 1 by omega]
    exact quarter_sub_one_div_eq hN hdiv4
  set δ : ℝ := 4 * (1 - μ₀⁻¹) * (N : ℝ)⁻¹
  have ha2 : 1 - 4 * (1 - μ₀⁻¹) * (((N / 4 - 2 : ℕ) : ℝ) / (N : ℝ)) = μ₀⁻¹ + 2 * δ := by
    rw [quarter_sub_two_div_eq hN hdiv4]; simp only [δ]; ring
  have ha1 : 1 - 4 * (1 - μ₀⁻¹) * (↑(N / 4 - 2 + 1) / (N : ℝ)) = μ₀⁻¹ + δ := by
    rw [hcast2]; simp only [δ]; ring
  rw [meshSize_left_eq hN hμ₀ hinv₀ hi2]
  have hδ_pos : 0 < δ := by
    have h1m : 0 < 1 - μ₀⁻¹ := by have : μ₀⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith); linarith
    have hinvN : 0 < (N : ℝ)⁻¹ := inv_pos.mpr hN_pos
    positivity
  have hμ₀_inv_pos : 0 < μ₀⁻¹ := inv_pos.mpr hμ₀
  have hne : μ₀⁻¹ + δ ≠ 0 := by positivity
  rw [ha2, ha1, show (μ₀⁻¹ + 2 * δ) / (μ₀⁻¹ + δ) = 1 + δ / (μ₀⁻¹ + δ) by
    rw [one_add_div hne]; ring]
  have hδ_ge : 15 / 4 * (N : ℝ)⁻¹ ≤ δ := by
    have h1m : 15 / 16 ≤ 1 - μ₀⁻¹ := by
      have : μ₀⁻¹ ≤ 1 / 16 := by rw [inv_le_comm₀ hμ₀ (by norm_num)]; linarith
      linarith
    have hinvN : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hN_pos.le
    simp only [δ]; nlinarith
  have hr_ge : (15 : ℝ) / 19 ≤ δ / (μ₀⁻¹ + δ) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [hinv₀, hδ_ge]
  have hr_lt : δ / (μ₀⁻¹ + δ) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hlog_ge : (1 / 4 : ℝ) ≤ Real.log (1 + δ / (μ₀⁻¹ + δ)) :=
    quarter_lt_log_34_div_19.le.trans (Real.log_le_log (by norm_num) (by linarith))
  have hlog_le : Real.log (1 + δ / (μ₀⁻¹ + δ)) ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  constructor
  · calc
      (τ / (4 * p)) * μ₀⁻¹ = (τ / (p * μ₀)) * (1 / 4) := by ring
      _ ≤ (τ / (p * μ₀)) * Real.log (1 + δ / (μ₀⁻¹ + δ)) :=
        mul_le_mul_of_nonneg_left hlog_ge (by positivity)
  · calc
      (τ / (p * μ₀)) * Real.log (1 + δ / (μ₀⁻¹ + δ)) ≤ (τ / (p * μ₀)) * 1 :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = (τ / p) * μ₀⁻¹ := by ring

/-- Bounds on `h_{N/4 - 1}`: `τ / (2 p) μ₀⁻¹ ≤ h_{N/4 - 1} ≤ 4 τ / p N⁻¹`. -/
theorem meshSize_quarter_sub_one_bounds {τ p μ₀ μ₁ : ℝ} {N : ℕ}
    (hp : 0 < p) (hτ : 0 ≤ τ) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
    (hμ₀ : 0 < μ₀) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹) :
    (τ / (2 * p)) * μ₀⁻¹ ≤ meshSize τ p μ₀ μ₁ N (N / 4 - 1) ∧
      meshSize τ p μ₀ μ₁ N (N / 4 - 1) ≤ (4 * τ / p) * (N : ℝ)⁻¹ := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h16 : 16 ≤ μ₀ := mu_ge_sixteen hN hμ₀ hinv₀
  have hi1 : N / 4 - 1 + 1 ≤ N / 4 := by omega
  have hcast2 : ((↑(N / 4 - 1 + 1) : ℝ) / (N : ℝ)) = 1 / 4 := by
    rw [show N / 4 - 1 + 1 = N / 4 by omega, quarter_cast_eq hN hdiv4]
  rw [meshSize_left_eq hN hμ₀ hinv₀ hi1, quarter_sub_one_div_eq hN hdiv4, hcast2]
  have hratio : (1 - 4 * (1 - μ₀⁻¹) * (1 / 4 - (N : ℝ)⁻¹)) / (1 - 4 * (1 - μ₀⁻¹) * (1 / 4)) =
      1 + 4 * (μ₀ - 1) * (N : ℝ)⁻¹ := by
    have hμ₀_ne : μ₀ ≠ 0 := hμ₀.ne'
    field_simp; ring
  rw [hratio]
  have h01 : 0 ≤ μ₀ - 1 := by linarith
  have harg_pos : 0 < 1 + 4 * (μ₀ - 1) * (N : ℝ)⁻¹ := by positivity
  have hge_19_4 : (19 / 4 : ℝ) ≤ 1 + 4 * (μ₀ - 1) * (N : ℝ)⁻¹ := by
    have hμN : (N : ℝ) ≤ μ₀ := (inv_le_inv₀ hμ₀ hN_pos).mp hinv₀
    have hN16 : (16 : ℝ) ≤ N := by exact_mod_cast hN
    have h15 : 15 / 16 * (N : ℝ) ≤ μ₀ - 1 := by linarith
    have hmul : 4 * (15 / 16 * (N : ℝ)) * (N : ℝ)⁻¹ ≤ 4 * (μ₀ - 1) * (N : ℝ)⁻¹ := by gcongr
    have hcancel : 4 * (15 / 16 * (N : ℝ)) * (N : ℝ)⁻¹ = 15 / 4 := by
      field_simp [hN_pos.ne']; norm_num
    linarith
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (1 + 4 * (μ₀ - 1) * (N : ℝ)⁻¹) :=
    half_lt_log_19_div_4.le.trans (Real.log_le_log (by norm_num) hge_19_4)
  have hlog_le : Real.log (1 + 4 * (μ₀ - 1) * (N : ℝ)⁻¹) ≤ 4 * μ₀ * (N : ℝ)⁻¹ := by
    have h1 := Real.log_le_sub_one_of_pos harg_pos
    have hinvN : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hN_pos.le
    nlinarith
  constructor
  · calc
      (τ / (2 * p)) * μ₀⁻¹ = (τ / (p * μ₀)) * (1 / 2) := by ring
      _ ≤ (τ / (p * μ₀)) * Real.log (1 + 4 * (μ₀ - 1) * (N : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left hlog_ge (by positivity)
  · calc
      (τ / (p * μ₀)) * Real.log (1 + 4 * (μ₀ - 1) * (N : ℝ)⁻¹) ≤
          (τ / (p * μ₀)) * (4 * μ₀ * (N : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = (4 * τ / p) * (N : ℝ)⁻¹ := by
        have hμ₀_ne : μ₀ ≠ 0 := hμ₀.ne'
        field_simp

/-- Bounds on middle-region step sizes `h_i` (`N/4 ≤ i ≤ 3N/4 - 1`): `N⁻¹ ≤ h_i ≤ 2 N⁻¹`. -/
theorem meshSize_middle_bounds {τ p μ₀ μ₁ : ℝ} {N i : ℕ}
    (hp : 0 < p) (hτ : 0 ≤ τ) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
    (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁)
    (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹) (hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹)
    (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4)
    (hi1 : N / 4 ≤ i) (hi2 : i ≤ 3 * N / 4 - 1) :
    (N : ℝ)⁻¹ ≤ meshSize τ p μ₀ μ₁ N i ∧ meshSize τ p μ₀ μ₁ N i ≤ 2 * (N : ℝ)⁻¹ := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hinvN : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hN_pos.le
  rw [meshSize_def, bakhvalovNode_eq_middle_of_mem τ p μ₀ μ₁ hN hdiv4 hi1 (by omega),
    bakhvalovNode_eq_middle_of_mem τ p μ₀ μ₁ hN hdiv4 (by omega) (by omega)]
  have hdiff : sigma τ p μ₀ + 2 * (↑(i + 1) / (N : ℝ) - 1 / 4) * (1 - sigma τ p μ₀ - sigma τ p μ₁) -
      (sigma τ p μ₀ + 2 * ((i : ℝ) / (N : ℝ) - 1 / 4) * (1 - sigma τ p μ₀ - sigma τ p μ₁)) =
      2 * (1 - sigma τ p μ₀ - sigma τ p μ₁) * (N : ℝ)⁻¹ := by
    push_cast; field_simp [hN_pos.ne']; ring
  have hσ₀_nn : 0 ≤ sigma τ p μ₀ := by
    rw [sigma_def]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith [mu_ge_sixteen hN hμ₀ hinv₀]))
  have hσ₁_nn : 0 ≤ sigma τ p μ₁ := by
    rw [sigma_def]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith [mu_ge_sixteen hN hμ₁ hinv₁]))
  rw [hdiff]
  constructor <;> nlinarith

/-- Bounds on `h_{3N/4}`: `τ / (2 p) μ₁⁻¹ ≤ h_{3N/4} ≤ 4 τ / p N⁻¹`. -/
theorem meshSize_three_quarters_bounds {τ p μ₀ μ₁ : ℝ} {N : ℕ}
    (hp : 0 < p) (hτ : 0 ≤ τ) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
    (hμ₁ : 0 < μ₁) (hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹) :
    (τ / (2 * p)) * μ₁⁻¹ ≤ meshSize τ p μ₀ μ₁ N (3 * N / 4) ∧
      meshSize τ p μ₀ μ₁ N (3 * N / 4) ≤ (4 * τ / p) * (N : ℝ)⁻¹ := by
  rw [meshSize_right_eq_left hN hdiv4 le_rfl (by omega),
    show N - 1 - 3 * N / 4 = N / 4 - 1 by omega]
  exact meshSize_quarter_sub_one_bounds hp hτ hN hdiv4 hμ₁ hinv₁

/-- Bounds on `h_{3N/4 + 1}`: `τ / (4 p) μ₁⁻¹ ≤ h_{3N/4 + 1} ≤ τ / p μ₁⁻¹`. -/
theorem meshSize_three_quarters_add_one_bounds {τ p μ₀ μ₁ : ℝ} {N : ℕ}
    (hp : 0 < p) (hτ : 0 ≤ τ) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
    (hμ₁ : 0 < μ₁) (hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹) :
    (τ / (4 * p)) * μ₁⁻¹ ≤ meshSize τ p μ₀ μ₁ N (3 * N / 4 + 1) ∧
      meshSize τ p μ₀ μ₁ N (3 * N / 4 + 1) ≤ (τ / p) * μ₁⁻¹ := by
  rw [meshSize_right_eq_left hN hdiv4 (by omega) (by omega),
    show N - 1 - (3 * N / 4 + 1) = N / 4 - 2 by omega]
  exact meshSize_quarter_sub_two_bounds hp hτ hN hdiv4 hμ₁ hinv₁

/-- Antitonicity of right-layer mesh step sizes:
`h_{i+1} ≤ h_i` for `3 * N / 4 ≤ i` and `i + 1 ≤ N - 1`. -/
theorem meshSize_anti_right {τ p μ₀ μ₁ : ℝ} {N i : ℕ}
    (hp : 0 < p) (hτ : 0 ≤ τ) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
    (hμ₁ : 0 < μ₁) (hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹) (hi1 : 3 * N / 4 ≤ i) (hi2 : i + 1 ≤ N - 1) :
    meshSize τ p μ₀ μ₁ N (i + 1) ≤ meshSize τ p μ₀ μ₁ N i := by
  rw [meshSize_right_eq_left hN hdiv4 (by omega) (by omega),
    meshSize_right_eq_left hN hdiv4 hi1 (by omega),
    show N - 1 - i = (N - 1 - (i + 1)) + 1 by omega]
  exact meshSize_mono_left hp hτ hN hμ₁ hinv₁ (by omega)

/-- Combined statement of Lemma 2. -/
theorem bakhvalov_meshSize_bounds {τ p μ₀ μ₁ : ℝ} {N : ℕ}
    (hp : 0 < p) (hτ : 0 ≤ τ) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
    (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁)
    (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹) (hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹)
    (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4) :
    (∀ i, i + 1 ≤ N / 4 - 2 → meshSize τ p μ₀ μ₁ N i ≤ meshSize τ p μ₀ μ₁ N (i + 1)) ∧
    ((τ / (4 * p)) * μ₀⁻¹ ≤ meshSize τ p μ₀ μ₁ N (N / 4 - 2) ∧
      meshSize τ p μ₀ μ₁ N (N / 4 - 2) ≤ (τ / p) * μ₀⁻¹) ∧
    ((τ / (2 * p)) * μ₀⁻¹ ≤ meshSize τ p μ₀ μ₁ N (N / 4 - 1) ∧
      meshSize τ p μ₀ μ₁ N (N / 4 - 1) ≤ (4 * τ / p) * (N : ℝ)⁻¹) ∧
    (∀ i, N / 4 ≤ i → i ≤ 3 * N / 4 - 1 →
      (N : ℝ)⁻¹ ≤ meshSize τ p μ₀ μ₁ N i ∧ meshSize τ p μ₀ μ₁ N i ≤ 2 * (N : ℝ)⁻¹) ∧
    ((τ / (2 * p)) * μ₁⁻¹ ≤ meshSize τ p μ₀ μ₁ N (3 * N / 4) ∧
      meshSize τ p μ₀ μ₁ N (3 * N / 4) ≤ (4 * τ / p) * (N : ℝ)⁻¹) ∧
    ((τ / (4 * p)) * μ₁⁻¹ ≤ meshSize τ p μ₀ μ₁ N (3 * N / 4 + 1) ∧
      meshSize τ p μ₀ μ₁ N (3 * N / 4 + 1) ≤ (τ / p) * μ₁⁻¹) ∧
    (∀ i, 3 * N / 4 + 1 ≤ i → i + 1 ≤ N - 1 →
      meshSize τ p μ₀ μ₁ N (i + 1) ≤ meshSize τ p μ₀ μ₁ N i) :=
  ⟨fun _ hi ↦ meshSize_mono_left hp hτ hN hμ₀ hinv₀ (by omega),
   meshSize_quarter_sub_two_bounds hp hτ hN hdiv4 hμ₀ hinv₀,
   meshSize_quarter_sub_one_bounds hp hτ hN hdiv4 hμ₀ hinv₀,
   fun _ hi1 hi2 ↦ meshSize_middle_bounds hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ hi1 hi2,
   meshSize_three_quarters_bounds hp hτ hN hdiv4 hμ₁ hinv₁,
   meshSize_three_quarters_add_one_bounds hp hτ hN hdiv4 hμ₁ hinv₁,
   fun _ hi1 hi2 ↦ meshSize_anti_right hp hτ hN hdiv4 hμ₁ hinv₁ (by omega) hi2⟩

private theorem meshSize_le_of_left_le {τ p μ₀ μ₁ : ℝ} {N i j : ℕ}
    (hp : 0 < p) (hτ : 0 ≤ τ) (hN : 16 ≤ N) (hμ₀ : 0 < μ₀) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹)
    (hij : i ≤ j) (hj : j ≤ N / 4 - 1) :
    meshSize τ p μ₀ μ₁ N i ≤ meshSize τ p μ₀ μ₁ N j := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hij
  subst hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hj' : i + k ≤ N / 4 - 1 := by omega
    have hstep := meshSize_mono_left (τ := τ) (p := p) (μ₀ := μ₀) (μ₁ := μ₁) (N := N) (i := i + k)
      hp hτ hN hμ₀ hinv₀ (by omega)
    exact (ih (Nat.le_add_right i k) hj').trans hstep

/-- Global upper bound `h_i ≤ max 2 (4 τ / p) N⁻¹` for every `i < N`. -/
theorem meshSize_le_inv_N {τ p μ₀ μ₁ : ℝ} {N i : ℕ}
    (hp : 0 < p) (hτ : 0 ≤ τ) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
    (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁)
    (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹) (hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹)
    (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4) (hi : i < N) :
    meshSize τ p μ₀ μ₁ N i ≤ max 2 (4 * τ / p) * (N : ℝ)⁻¹ := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hinvN : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hN_pos.le
  by_cases hi1 : i ≤ N / 4 - 1
  · exact (meshSize_le_of_left_le hp hτ hN hμ₀ hinv₀ hi1 le_rfl).trans
      ((meshSize_quarter_sub_one_bounds hp hτ hN hdiv4 hμ₀ hinv₀).2.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hinvN))
  · by_cases hi2 : i ≤ 3 * N / 4 - 1
    · exact (meshSize_middle_bounds hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
        (by omega) hi2).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hinvN)
    · rw [meshSize_right_eq_left hN hdiv4 (by omega) hi]
      exact (meshSize_le_of_left_le hp hτ hN hμ₁ hinv₁ (by omega) le_rfl).trans
        ((meshSize_quarter_sub_one_bounds hp hτ hN hdiv4 hμ₁ hinv₁).2.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hinvN))

/-! ### 4. Lemma 3 (Eqs. (13)–(14)) -/

/-- First part of Lemma 3 (Eq. (13)): for `0 ≤ m ≤ τ` and `i ≤ N / 4 - 2`,
`h_i^m exp(-p μ₀ x_i) ≤ (8 τ / p)^m μ₀^{-m} N^{-m}`. -/
theorem bakhvalov_meshSize_pow_mul_exp_left {τ p μ₀ μ₁ m : ℝ} {N i : ℕ}
    (hp : 0 < p) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
    (hμ₀ : 0 < μ₀) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹)
    (hm0 : 0 ≤ m) (hmτ : m ≤ τ) (hi : i ≤ N / 4 - 2) :
    (meshSize τ p μ₀ μ₁ N i) ^ m * Real.exp (-p * μ₀ * bakhvalovNode τ p μ₀ μ₁ N i) ≤
      (8 * τ / p) ^ m * μ₀ ^ (-m) * (N : ℝ) ^ (-m) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hi_le : i + 1 ≤ N / 4 := by omega
  set a : ℝ := 1 - 4 * (1 - μ₀⁻¹) * ((i : ℝ) / (N : ℝ))
  set δ : ℝ := 4 * (1 - μ₀⁻¹) * (N : ℝ)⁻¹
  have ha_pos : 0 < a := left_arg_pos hN hμ₀ hinv₀ (by omega)
  have ha1_pos : 0 < 1 - 4 * (1 - μ₀⁻¹) * ((↑(i + 1) : ℝ) / (N : ℝ)) :=
    left_arg_pos hN hμ₀ hinv₀ hi_le
  have h1m_nn : 0 ≤ 1 - μ₀⁻¹ := by
    have : μ₀⁻¹ ≤ 1 := by rw [inv_le_one₀ hμ₀]; linarith [mu_ge_sixteen hN hμ₀ hinv₀]
    linarith
  have hδ_nonneg : 0 ≤ δ := by positivity
  have hδ_le : δ ≤ 4 * (N : ℝ)⁻¹ := by
    have h1m : 1 - μ₀⁻¹ ≤ 1 := by linarith [inv_pos.mpr hμ₀]
    have hinvN : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hN_pos.le
    simp only [δ]; nlinarith
  have hha : 1 - 4 * (1 - μ₀⁻¹) * ((↑(i + 1) : ℝ) / (N : ℝ)) = a - δ := by
    simp only [a, δ]; push_cast; ring
  have ha_ge : a ≥ 2 * δ := by
    have hcast : ((i : ℝ) / (N : ℝ)) ≤ 1 / 4 - 2 * (N : ℝ)⁻¹ := by
      have hi' : (i : ℝ) ≤ ((N / 4 - 2 : ℕ) : ℝ) := by exact_mod_cast hi
      have hdiv := div_le_div_of_nonneg_right hi' hN_pos.le
      linarith [quarter_sub_two_div_eq hN hdiv4]
    have h1 : 4 * (1 - μ₀⁻¹) * ((i : ℝ) / (N : ℝ)) ≤ 4 * (1 - μ₀⁻¹) * (1 / 4 - 2 * (N : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left hcast (by positivity)
    have : 0 < μ₀⁻¹ := inv_pos.mpr hμ₀
    simp only [a, δ] at *; linarith
  have ha_sub_ge : a / 2 ≤ a - δ := by linarith
  have hratio_le : a / (a - δ) ≤ 1 + 2 * δ / a := by
    rw [show 1 + 2 * δ / a = (a + 2 * δ) / a by rw [one_add_div ha_pos.ne']]
    rw [div_le_div_iff₀ (by linarith : 0 < a - δ) ha_pos]
    nlinarith [mul_nonneg hδ_nonneg hδ_nonneg]
  have hlog_le : Real.log (a / (a - δ)) ≤ 8 / (a * (N : ℝ)) := by
    have hlog1 : Real.log (a / (a - δ)) ≤ 2 * δ / a :=
      (Real.log_le_log (div_pos ha_pos (by linarith)) hratio_le).trans
        ((Real.log_le_sub_one_of_pos (by positivity)).trans (by ring_nf; rfl))
    have h2δ : 2 * δ ≤ 8 * (N : ℝ)⁻¹ := by linarith
    calc
      Real.log (a / (a - δ)) ≤ 2 * δ / a := hlog1
      _ ≤ (8 * (N : ℝ)⁻¹) / a := div_le_div_of_nonneg_right h2δ ha_pos.le
      _ = 8 / (a * (N : ℝ)) := by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  have hτ_nn : 0 ≤ τ := hm0.trans hmτ
  have h_le : meshSize τ p μ₀ μ₁ N i ≤ (8 * τ / p) * μ₀⁻¹ * (N : ℝ)⁻¹ * a⁻¹ := by
    rw [meshSize_left_eq hN hμ₀ hinv₀ hi_le]
    change (τ / (p * μ₀)) * Real.log (a / (1 - 4 * (1 - μ₀⁻¹) * ((↑(i + 1) : ℝ) / (N : ℝ)))) ≤ _
    rw [hha]
    calc
      (τ / (p * μ₀)) * Real.log (a / (a - δ)) ≤ (τ / (p * μ₀)) * (8 / (a * (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = (8 * τ / p) * μ₀⁻¹ * (N : ℝ)⁻¹ * a⁻¹ := by simp only [div_eq_mul_inv, mul_inv]; ring
  have h_nonneg : 0 ≤ meshSize τ p μ₀ μ₁ N i := by
    rw [meshSize_left_eq hN hμ₀ hinv₀ hi_le]
    refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
    rw [le_div_iff₀ ha1_pos]
    have harg_le := (left_arg_strict_anti hN hμ₀ hinv₀ (Nat.lt_succ_self i)).le
    linarith
  have hpow : (meshSize τ p μ₀ μ₁ N i) ^ m ≤
      ((8 * τ / p) * μ₀⁻¹ * (N : ℝ)⁻¹) ^ m * a ^ (-m) := by
    have h1 := Real.rpow_le_rpow h_nonneg h_le hm0
    have h2 : ((8 * τ / p) * μ₀⁻¹ * (N : ℝ)⁻¹ * a⁻¹) ^ m =
        ((8 * τ / p) * μ₀⁻¹ * (N : ℝ)⁻¹) ^ m * a ^ (-m) := by
      rw [Real.mul_rpow (by positivity) (inv_nonneg.mpr ha_pos.le),
        Real.inv_rpow ha_pos.le, ← Real.rpow_neg ha_pos.le]
    exact h1.trans_eq h2
  have ha_le1 : a ≤ 1 := by
    have : 0 ≤ 4 * (1 - μ₀⁻¹) * ((i : ℝ) / (N : ℝ)) := by positivity
    simp only [a]; linarith
  have hexp_eq : Real.exp (-p * μ₀ * bakhvalovNode τ p μ₀ μ₁ N i) = a ^ τ :=
    exp_neg_left_node hp hN hμ₀ hinv₀ (by omega)
  have ha_pow : a ^ (-m) * a ^ τ = a ^ (τ - m) := by
    rw [← Real.rpow_add ha_pos]; congr 1; ring
  have ha_sub_le : a ^ (τ - m) ≤ 1 := Real.rpow_le_one ha_pos.le ha_le1 (by linarith)
  have hcoeff_eq : ((8 * τ / p) * μ₀⁻¹ * (N : ℝ)⁻¹) ^ m =
      (8 * τ / p) ^ m * μ₀ ^ (-m) * (N : ℝ) ^ (-m) := by
    rw [Real.mul_rpow (by positivity) (inv_nonneg.mpr hN_pos.le),
      Real.mul_rpow (by positivity) (inv_nonneg.mpr hμ₀.le),
      Real.inv_rpow hμ₀.le, Real.inv_rpow hN_pos.le,
      ← Real.rpow_neg hμ₀.le, ← Real.rpow_neg hN_pos.le]
  rw [hexp_eq]
  calc
    (meshSize τ p μ₀ μ₁ N i) ^ m * a ^ τ
      ≤ (((8 * τ / p) * μ₀⁻¹ * (N : ℝ)⁻¹) ^ m * a ^ (-m)) * a ^ τ :=
        mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg ha_pos.le _)
    _ = ((8 * τ / p) * μ₀⁻¹ * (N : ℝ)⁻¹) ^ m * a ^ (τ - m) := by rw [mul_assoc, ha_pow]
    _ ≤ ((8 * τ / p) * μ₀⁻¹ * (N : ℝ)⁻¹) ^ m * 1 :=
        mul_le_mul_of_nonneg_left ha_sub_le (by positivity)
    _ = (8 * τ / p) ^ m * μ₀ ^ (-m) * (N : ℝ) ^ (-m) := by rw [mul_one, hcoeff_eq]

/-- Second part of Lemma 3 (Eq. (14)): for `0 ≤ m ≤ τ` and `3 * N / 4 + 1 ≤ i ≤ N - 1`,
`h_i^m exp(-p μ₁ (1 - x_{i+1})) ≤ (8 τ / p)^m μ₁^{-m} N^{-m}`. -/
theorem bakhvalov_meshSize_pow_mul_exp_right {τ p μ₀ μ₁ m : ℝ} {N i : ℕ}
    (hp : 0 < p) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
    (hμ₁ : 0 < μ₁) (hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹)
    (hm0 : 0 ≤ m) (hmτ : m ≤ τ) (hi1 : 3 * N / 4 + 1 ≤ i) (hi2 : i ≤ N - 1) :
    (meshSize τ p μ₀ μ₁ N i) ^ m *
        Real.exp (-p * μ₁ * (1 - bakhvalovNode τ p μ₀ μ₁ N (i + 1))) ≤
      (8 * τ / p) ^ m * μ₁ ^ (-m) * (N : ℝ) ^ (-m) := by
  rw [meshSize_right_eq_left hN hdiv4 (by omega) (by omega),
    one_sub_bakhvalovNode_right hN hdiv4 (by omega) (by omega),
    show N - (i + 1) = N - 1 - i by omega]
  exact bakhvalov_meshSize_pow_mul_exp_left hp hN hdiv4 hμ₁ hinv₁ hm0 hmτ (by omega)

/-! ### 5. Lemma 4 -/

/-- Pointwise bound in Lemma 4: under `5/2 ≤ τ` and `i ≤ N / 4 - 3`,
`(h_{i+1} - h_i) exp(-p μ₀ x_{i+1}) ≤ (32 τ / p) μ₀⁻¹ N^{-2}`. -/
theorem bakhvalov_meshSize_diff_mul_exp_le {τ p μ₀ μ₁ : ℝ} {N i : ℕ}
    (hp : 0 < p) (hτ : 5 / 2 ≤ τ) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
    (hμ₀ : 0 < μ₀) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹) (hi : i ≤ N / 4 - 3) :
    (meshSize τ p μ₀ μ₁ N (i + 1) - meshSize τ p μ₀ μ₁ N i) *
        Real.exp (-p * μ₀ * bakhvalovNode τ p μ₀ μ₁ N (i + 1)) ≤
      (32 * τ / p) * μ₀⁻¹ * (N : ℝ) ^ (-2 : ℤ) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hi0 : i ≤ N / 4 := by omega
  have hi1 : i + 1 ≤ N / 4 := by omega
  have hi2 : i + 1 + 1 ≤ N / 4 := by omega
  set ξ : ℝ := 4 * (1 - μ₀⁻¹)
  set a0 : ℝ := 1 - ξ * ((i : ℝ) / (N : ℝ))
  set a1 : ℝ := 1 - ξ * ((↑(i + 1) : ℝ) / (N : ℝ))
  set a2 : ℝ := 1 - ξ * ((↑(i + 1 + 1) : ℝ) / (N : ℝ))
  have ha0 : 0 < a0 := left_arg_pos hN hμ₀ hinv₀ hi0
  have ha1 : 0 < a1 := left_arg_pos hN hμ₀ hinv₀ hi1
  have ha2 : 0 < a2 := left_arg_pos hN hμ₀ hinv₀ hi2
  have h1m_nn : 0 ≤ 1 - μ₀⁻¹ := by
    have : μ₀⁻¹ ≤ 1 := by rw [inv_le_one₀ hμ₀]; linarith [mu_ge_sixteen hN hμ₀ hinv₀]
    linarith
  have hξ_nn : 0 ≤ ξ := by positivity
  have hξ_lt : ξ < 4 := by have : 0 < μ₀⁻¹ := inv_pos.mpr hμ₀; simp only [ξ]; linarith
  have ha_step1 : a0 = a1 + ξ * (N : ℝ)⁻¹ := by simp only [a0, a1]; push_cast; ring
  have ha_step2 : a2 = a1 - ξ * (N : ℝ)⁻¹ := by simp only [a1, a2]; push_cast; ring
  have hprod : a2 * a0 = a1 ^ 2 - (ξ * (N : ℝ)⁻¹) ^ 2 := by rw [ha_step1, ha_step2]; ring
  have ha1_le1 : a1 ≤ 1 := by
    have : 0 ≤ ξ * ((↑(i + 1) : ℝ) / (N : ℝ)) := by positivity
    simp only [a1]; linarith
  have ha1_ge : 2 * (ξ * (N : ℝ)⁻¹) ≤ a1 := by
    have hcast : ((↑(i + 1) : ℝ) / (N : ℝ)) ≤ 1 / 4 - 2 * (N : ℝ)⁻¹ := by
      have hi' : (↑(i + 1) : ℝ) ≤ ((N / 4 - 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : i + 1 ≤ N / 4 - 2)
      have := div_le_div_of_nonneg_right hi' hN_pos.le
      linarith [quarter_sub_two_div_eq hN hdiv4]
    have h1 : ξ * ((↑(i + 1) : ℝ) / (N : ℝ)) ≤ ξ * (1 / 4 - 2 * (N : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left hcast hξ_nn
    have : 0 < μ₀⁻¹ := inv_pos.mpr hμ₀
    simp only [a1, ξ] at *; linarith
  have ha1_lt_2a2 : a1 ≤ 2 * a2 := by linarith
  have ha1_le_a0 : a1 ≤ a0 := by linarith [mul_nonneg hξ_nn (inv_nonneg.mpr hN_pos.le)]
  have hdiff_eq : meshSize τ p μ₀ μ₁ N (i + 1) - meshSize τ p μ₀ μ₁ N i =
      (τ / (p * μ₀)) * Real.log (a1 ^ 2 / (a2 * a0)) := by
    rw [meshSize_left_eq hN hμ₀ hinv₀ hi2, meshSize_left_eq hN hμ₀ hinv₀ hi1]
    change (τ / (p * μ₀)) * Real.log (a1 / a2) - (τ / (p * μ₀)) * Real.log (a0 / a1) = _
    rw [← mul_sub, Real.log_div ha1.ne' ha2.ne', Real.log_div ha0.ne' ha1.ne']
    rw [Real.log_div (pow_pos ha1 2).ne' (mul_pos ha2 ha0).ne', Real.log_mul ha2.ne' ha0.ne',
      Real.log_pow]
    ring
  have hratio_eq : a1 ^ 2 / (a2 * a0) = 1 + (ξ * (N : ℝ)⁻¹) ^ 2 / (a2 * a0) := by
    rw [one_add_div (mul_pos ha2 ha0).ne', hprod]; ring
  have hlog_le : Real.log (a1 ^ 2 / (a2 * a0)) ≤ (ξ * (N : ℝ)⁻¹) ^ 2 / (a2 * a0) := by
    rw [hratio_eq]
    have hpos : 0 < 1 + (ξ * (N : ℝ)⁻¹) ^ 2 / (a2 * a0) := by positivity
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hexp_eq : Real.exp (-p * μ₀ * bakhvalovNode τ p μ₀ μ₁ N (i + 1)) = a1 ^ τ :=
    exp_neg_left_node hp hN hμ₀ hinv₀ hi1
  have hτ2 : (2 : ℝ) ≤ τ := by linarith
  have ha1_split : a1 ^ τ = a1 ^ (2 : ℕ) * a1 ^ (τ - 2) := by
    rw [← Real.rpow_natCast a1 2, ← Real.rpow_add ha1]; norm_num
  have ha1_rem : a1 ^ (τ - 2) ≤ 1 := Real.rpow_le_one ha1.le ha1_le1 (by linarith)
  have ha1_sq_div : a1 ^ 2 / (a2 * a0) ≤ 2 := by
    rw [div_le_iff₀ (mul_pos ha2 ha0)]
    nlinarith [ha1_lt_2a2, ha1_le_a0, mul_nonneg ha1.le ha0.le]
  have h2ξ : 2 * ξ ^ 2 ≤ 32 := by nlinarith
  rw [hdiff_eq, hexp_eq]
  calc
    (τ / (p * μ₀)) * Real.log (a1 ^ 2 / (a2 * a0)) * a1 ^ τ
      ≤ (τ / (p * μ₀)) * ((ξ * (N : ℝ)⁻¹) ^ 2 / (a2 * a0)) * a1 ^ τ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by positivity))
          (Real.rpow_nonneg ha1.le _)
    _ = (τ / (p * μ₀)) * ((ξ * (N : ℝ)⁻¹) ^ 2 * (a1 ^ 2 / (a2 * a0))) * a1 ^ (τ - 2) := by
        rw [ha1_split]; ring
    _ ≤ (τ / (p * μ₀)) * ((ξ * (N : ℝ)⁻¹) ^ 2 * 2) * 1 := by
        have hpos1 : 0 ≤ (τ / (p * μ₀)) * ((ξ * (N : ℝ)⁻¹) ^ 2 * 2) := by positivity
        have h1 : (τ / (p * μ₀)) * ((ξ * (N : ℝ)⁻¹) ^ 2 * (a1 ^ 2 / (a2 * a0))) ≤
            (τ / (p * μ₀)) * ((ξ * (N : ℝ)⁻¹) ^ 2 * 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha1_sq_div (sq_nonneg _))
            (by positivity)
        exact mul_le_mul h1 ha1_rem (by positivity) hpos1
    _ = (τ / p) * (2 * ξ ^ 2) * μ₀⁻¹ * (N : ℝ) ^ (-2 : ℤ) := by
        rw [zpow_neg, show (N : ℝ) ^ (2 : ℤ) = (N : ℝ) ^ (2 : ℕ) from zpow_natCast (N : ℝ) 2]
        field_simp [hμ₀.ne', hp.ne', hN_pos.ne']
    _ ≤ (τ / p) * 32 * μ₀⁻¹ * (N : ℝ) ^ (-2 : ℤ) := by gcongr
    _ = (32 * τ / p) * μ₀⁻¹ * (N : ℝ) ^ (-2 : ℤ) := by ring

/-- Maximum over `0 ≤ i ≤ N / 4 - 3` in Lemma 4:
`max_{0 ≤ i ≤ N/4 - 3} (h_{i+1} - h_i) exp(-p μ₀ x_{i+1}) ≤ (32 τ / p) μ₀⁻¹ N^{-2}`. -/
theorem bakhvalov_max_meshSize_diff_mul_exp_le {τ p μ₀ μ₁ : ℝ} {N : ℕ}
    (hp : 0 < p) (hτ : 5 / 2 ≤ τ) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
    (hμ₀ : 0 < μ₀) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹) :
    (Finset.range (N / 4 - 2)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
      (fun i ↦ (meshSize τ p μ₀ μ₁ N (i + 1) - meshSize τ p μ₀ μ₁ N i) *
        Real.exp (-p * μ₀ * bakhvalovNode τ p μ₀ μ₁ N (i + 1))) ≤
      (32 * τ / p) * μ₀⁻¹ * (N : ℝ) ^ (-2 : ℤ) := by
  have hne : (Finset.range (N / 4 - 2)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  change (Finset.range (N / 4 - 2)).sup' hne _ ≤ _
  rw [Finset.sup'_le_iff]
  intro i hi
  exact bakhvalov_meshSize_diff_mul_exp_le hp hτ hN hdiv4 hμ₀ hinv₀
    (by have := Finset.mem_range.mp hi; omega)

end Papers.arxiv_2011_05631
