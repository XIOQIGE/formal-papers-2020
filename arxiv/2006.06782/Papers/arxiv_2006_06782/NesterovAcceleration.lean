/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You-Lin Chen, Sen Na, Mladen Kolar,
   "Convergence Analysis of Accelerated Stochastic Gradient Descent Under the Growth Condition",
   arXiv:2006.06782, https://arxiv.org/abs/2006.06782, DOI:
   https://doi.org/10.1287/moor.2021.0293. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2006_06782.GrowthConvergence

import Papers.arxiv_2006_06782.ConvexConjugate

/-!
# Nesterov's Accelerated Method (NAM) Under the Growth Condition

Coordinate-free Hilbert-space formalization of Section 3.1 of Chen–Na–Kolar
(`arXiv:2006.06782v4`): Nesterov's Accelerated Method (NAM) recursion, exact dissipativity
identity, expected potential recursion (`Theorem 3.1`), and accelerated convergence under
multiplicative noise `δ ∈ [0, 1)` (`Corollary 3.1`).

## Main declarations

- **NAM recursion and potential**: `namX`, `namYNext`, `namBeta`, `namRhoSq`, `namTau`,
  `namState`, `namPotential`, `namTau_nonneg`, `namPotential_nonneg`, `namState_eq_smul_sub`.
- **Exact dissipativity identity and one-step potential recursion (`Theorem 3.1`)**:
  `nam_dissipativity_identity`, `nam_one_step_pointwise`, `nam_memLp_and_measurable`,
  `nam_expected_potential_step_le`.
- **Accelerated rate and iterate convergence (`Corollary 3.1`)**:
  `nam_iterate_unroll_eq`, `nam_cor_potential_step_le`, `nam_cor_iterate_sq_le_nonasymptotic`,
  `nam_cor_growth_rate`, `nam_cor_growth_rate_of_init_step`, `exists_nontrivial_nam_cor_witness`.

## Source correspondence

Read against `main.tex` (arXiv:2006.06782v4):

- Section 3.1, eqs. (3.1a)–(3.1b) and (3.4): `namX`, `namYNext`, `namBeta`, `namRhoSq`, `namTau`,
  `namState`, `namPotential`.
- Section 3.1, `Theorem 3.1` (eq. (3.5) and eq. (3.11)):
  `nam_dissipativity_identity`, `nam_one_step_pointwise`, `nam_expected_potential_step_le`.
- Section 3.1, `Corollary 3.1`:
  `nam_cor_potential_step_le`, `nam_cor_iterate_sq_le_nonasymptotic`, `nam_cor_growth_rate`,
  `nam_cor_growth_rate_of_init_step`.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory ProbabilityTheory Real Set TauCeti Finset
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2006_06782

/-! ### Section 1: NAM Recursion, Parameters, and Potential -/

section NAMDefs

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Extrapolation point `x_k = y_k + β • (y_k - y_{k-1})` of NAM (eq. (3.1a)). -/
def namX (β : ℝ) (y y_prev : E) : E := y + β • (y - y_prev)

theorem namX_def (β : ℝ) : namX (E := E) β = fun y y_prev ↦ y + β • (y - y_prev) := rfl

@[simp, grind =]
theorem namX_apply (β : ℝ) (y y_prev : E) : namX β y y_prev = y + β • (y - y_prev) := rfl

/-- Iterate update `y_{k+1} = y_k + β • (y_k - y_{k-1}) - η • ω` of NAM (eq. (3.1b)). -/
def namYNext (β η : ℝ) (y y_prev ω : E) : E := y + β • (y - y_prev) - η • ω

theorem namYNext_def (β η : ℝ) :
    namYNext (E := E) β η = fun y y_prev ω ↦ y + β • (y - y_prev) - η • ω := rfl

@[simp, grind =]
theorem namYNext_apply (β η : ℝ) (y y_prev ω : E) :
    namYNext β η y y_prev ω = y + β • (y - y_prev) - η • ω := rfl

/-- Momentum parameter `β = (1 - √(η * m)) / (1 + √(η * m))` of NAM (`Theorem 3.1`). -/
def namBeta (m η : ℝ) : ℝ := (1 - Real.sqrt (η * m)) / (1 + Real.sqrt (η * m))

theorem namBeta_def :
    namBeta = fun m η ↦ (1 - Real.sqrt (η * m)) / (1 + Real.sqrt (η * m)) := rfl

@[simp, grind =]
theorem namBeta_apply (m η : ℝ) :
    namBeta m η = (1 - Real.sqrt (η * m)) / (1 + Real.sqrt (η * m)) := rfl

/-- Contraction factor `ρ^2 = 1 - √(η * m)` of NAM (`Theorem 3.1`). -/
def namRhoSq (m η : ℝ) : ℝ := 1 - Real.sqrt (η * m)

theorem namRhoSq_def : namRhoSq = fun m η ↦ 1 - Real.sqrt (η * m) := rfl

@[simp, grind =]
theorem namRhoSq_apply (m η : ℝ) : namRhoSq m η = 1 - Real.sqrt (η * m) := rfl

/-- Dissipation coefficient `τ(η) = m * (1 - √(η * m)) ^ 3 / (2 * η * m + 2 * √(η * m))`
(`Theorem 3.1`). -/
def namTau (m η : ℝ) : ℝ :=
  m * (1 - Real.sqrt (η * m)) ^ 3 / (2 * η * m + 2 * Real.sqrt (η * m))

theorem namTau_def :
    namTau = fun m η ↦ m * (1 - Real.sqrt (η * m)) ^ 3 / (2 * η * m + 2 * Real.sqrt (η * m)) := rfl

@[simp, grind =]
theorem namTau_apply (m η : ℝ) :
    namTau m η = m * (1 - Real.sqrt (η * m)) ^ 3 / (2 * η * m + 2 * Real.sqrt (η * m)) := rfl

/-- Nonnegativity of `namTau m η` for `0 < m`, `0 < η`, `η * m ≤ 1`. -/
theorem namTau_nonneg {m η : ℝ} (hm : 0 < m) (hη : 0 < η) (hηm : η * m ≤ 1) :
    0 ≤ namTau m η := by
  rw [namTau_apply]
  have ha1 : Real.sqrt (η * m) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hηm
  have h1a : 0 ≤ 1 - Real.sqrt (η * m) := sub_nonneg.mpr ha1
  have hden : 0 < 2 * η * m + 2 * Real.sqrt (η * m) := by positivity
  exact div_nonneg (mul_nonneg hm.le (pow_nonneg h1a 3)) hden.le

/-- Rank-one Lyapunov state vector
`s_k = √(1 / (2 * η)) • (y - x_star) + (√(m / 2) - √(1 / (2 * η))) • (y_prev - x_star)`
such that `‖s_k‖ ^ 2 = ξ_k^⊤ P ξ_k` (eq. (3.4) and `Corollary 3.1`). -/
def namState (m η : ℝ) (x_star y y_prev : E) : E :=
  Real.sqrt (1 / (2 * η)) • (y - x_star) +
    (Real.sqrt (m / 2) - Real.sqrt (1 / (2 * η))) • (y_prev - x_star)

theorem namState_def (m η : ℝ) (x_star : E) :
    namState m η x_star = fun y y_prev ↦
      Real.sqrt (1 / (2 * η)) • (y - x_star) +
        (Real.sqrt (m / 2) - Real.sqrt (1 / (2 * η))) • (y_prev - x_star) := rfl

@[simp, grind =]
theorem namState_apply (m η : ℝ) (x_star y y_prev : E) :
    namState m η x_star y y_prev =
      Real.sqrt (1 / (2 * η)) • (y - x_star) +
        (Real.sqrt (m / 2) - Real.sqrt (1 / (2 * η))) • (y_prev - x_star) := rfl

/-- Factored form of `namState`: when `0 ≤ m` and `0 < η`,
`namState m η x_star y y_prev = √(1 / (2 * η)) • ((y - x_star) - namRhoSq m η • (y_prev - x_star))`.
-/
theorem namState_eq_smul_sub {m η : ℝ} (hm : 0 ≤ m) (hη : 0 < η) (x_star y y_prev : E) :
    namState m η x_star y y_prev =
      Real.sqrt (1 / (2 * η)) • ((y - x_star) - namRhoSq m η • (y_prev - x_star)) := by
  have hprod : Real.sqrt (m / 2) = Real.sqrt (η * m) * Real.sqrt (1 / (2 * η)) := by
    rw [← Real.sqrt_mul (mul_nonneg hη.le hm)]
    congr 1
    field_simp [hη.ne']
  rw [namState_apply, namRhoSq_apply, hprod]
  module

end NAMDefs

section NAMPotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- NAM Lyapunov potential `V_k = ‖namState m η x_star y y_prev‖ ^ 2 + (f y - f x_star)`
(eq. (3.4)). -/
def namPotential (f : E → ℝ) (x_star : E) (m η : ℝ) (y y_prev : E) : ℝ :=
  ‖namState m η x_star y y_prev‖ ^ 2 + (f y - f x_star)

theorem namPotential_def (f : E → ℝ) (x_star : E) (m η : ℝ) :
    namPotential f x_star m η = fun y y_prev ↦
      ‖namState m η x_star y y_prev‖ ^ 2 + (f y - f x_star) := rfl

@[simp, grind =]
theorem namPotential_apply (f : E → ℝ) (x_star : E) (m η : ℝ) (y y_prev : E) :
    namPotential f x_star m η y y_prev =
      ‖namState m η x_star y y_prev‖ ^ 2 + (f y - f x_star) := rfl

/-- Nonnegativity of `namPotential` at any global minimizer `x_star`. -/
theorem namPotential_nonneg {f : E → ℝ} {x_star : E} (hmin : IsMinOn f univ x_star)
    (m η : ℝ) (y y_prev : E) : 0 ≤ namPotential f x_star m η y y_prev := by
  rw [namPotential_apply]
  have hf : 0 ≤ f y - f x_star := sub_nonneg.mpr (hmin (mem_univ y))
  positivity

/-- Exact squared-norm representation of `namState` for `0 ≤ m`, `0 < η`. -/
theorem norm_namState_sq {m η : ℝ} (hm : 0 ≤ m) (hη : 0 < η) (x_star y y_prev : E) :
    ‖namState m η x_star y y_prev‖ ^ 2 =
      (1 / (2 * η)) * ‖(y - x_star) - namRhoSq m η • (y_prev - x_star)‖ ^ 2 := by
  rw [namState_eq_smul_sub hm hη, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (by positivity)]

/-! ### Section 2: Exact Dissipativity Identity and One-Step Pointwise Bound -/

/-- Exact coordinate-free NAM dissipativity matrix identity (eq. (3.11) of `Theorem 3.1`):
for `0 < m`, `0 < η`, `η * m ≤ 1`, writing `u_k = y_k - x_star`, `u_{k-1} = y_{k-1} - x_star`,
`x_k = namX (namBeta m η) y_k y_{k-1}`, and
`y_{k+1} = namYNext (namBeta m η) η y_k y_{k-1} (g_k + e_k)`,
the Lyapunov difference minus the weighted IQC quadratic form equals
`-namTau m η * ‖y_k - y_{k-1}‖ ^ 2 - (η * (1 - L * η) / 2) * ‖g_k‖ ^ 2 + (η / 2) * ‖e_k‖ ^ 2`
plus a linear cross-term in `e_k`. -/
theorem nam_dissipativity_identity {m L η : ℝ} (hm : 0 < m) (hη : 0 < η) (_hηm : η * m ≤ 1)
    (x_star y y_prev g_k e_k : E) :
    let β := namBeta m η
    let ρ2 := namRhoSq m η
    let x_k := namX β y y_prev
    let y_next := namYNext β η y y_prev (g_k + e_k)
    let q1 := ⟪g_k, y - x_k⟫_ℝ + (m / 2) * ‖y - x_k‖ ^ 2 + (η / 2) * (2 - L * η) * ‖g_k‖ ^ 2
    let q2 := ⟪g_k, x_star - x_k⟫_ℝ + (m / 2) * ‖x_star - x_k‖ ^ 2 +
      (η / 2) * (2 - L * η) * ‖g_k‖ ^ 2
    let a := Real.sqrt (η * m)
    let v := -((1 + η * m) / (1 + a)) • (y - x_star) +
      ((1 - a) / (1 + a)) • (y_prev - x_star) + η • g_k
    ‖namState m η x_star y_next y‖ ^ 2 - ρ2 * ‖namState m η x_star y y_prev‖ ^ 2 -
        (ρ2 * q1 + (1 - ρ2) * q2) =
      -namTau m η * ‖y - y_prev‖ ^ 2 - (η * (1 - L * η) / 2) * ‖g_k‖ ^ 2 +
        (η / 2) * ‖e_k‖ ^ 2 + ⟪v, e_k⟫_ℝ := by
  intro β ρ2 x_k y_next q1 q2 a v
  have ha0 : 0 < a := Real.sqrt_pos.mpr (mul_pos hη hm)
  have ha_sq : a ^ 2 = η * m := Real.sq_sqrt (mul_pos hη hm).le
  have h1pa : 1 + a ≠ 0 := (by linarith : 0 < 1 + a).ne'
  have hη0 : η ≠ 0 := hη.ne'
  set u := y - x_star
  set u0 := y_prev - x_star
  have hdiff_y : y - y_prev = u - u0 := by simp only [u, u0]; abel
  have hy_sub_x : y - x_k = (-β) • (u - u0) := by
    simp only [x_k, namX_apply, u, u0]; module
  have hxs_sub_x : x_star - x_k = -(1 + β) • u + β • u0 := by
    simp only [x_k, namX_apply, u, u0]; module
  have hnext_vec : (y_next - x_star) - ρ2 • u = (-v) - η • e_k := by
    have hcoeff : 1 + β - ρ2 = (1 + η * m) / (1 + a) := by
      change 1 + (1 - a) / (1 + a) - (1 - a) = (1 + η * m) / (1 + a)
      rw [← ha_sq]
      field_simp [h1pa]
      ring
    have hβ_eq : β = (1 - a) / (1 + a) := rfl
    have hstep : (y_next - x_star) - ρ2 • u =
        (1 + β - ρ2) • u - β • u0 - η • g_k - η • e_k := by
      simp only [y_next, namYNext_apply, u, u0]; module
    rw [hstep, hcoeff, hβ_eq]
    simp only [v, u, u0]; module
  rw [norm_namState_sq hm.le hη, norm_namState_sq hm.le hη, hnext_vec]
  have hnorm_next : ‖(-v) - η • e_k‖ ^ 2 =
      ‖v‖ ^ 2 + 2 * η * ⟪v, e_k⟫_ℝ + η ^ 2 * ‖e_k‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_neg, norm_smul, Real.norm_of_nonneg hη.le, mul_pow,
      inner_neg_left, real_inner_smul_right]
    ring
  have hnorm_v : ‖v‖ ^ 2 =
      ((1 + η * m) / (1 + a)) ^ 2 * ‖u‖ ^ 2 + ((1 - a) / (1 + a)) ^ 2 * ‖u0‖ ^ 2 +
      η ^ 2 * ‖g_k‖ ^ 2 - 2 * ((1 + η * m) / (1 + a)) * ((1 - a) / (1 + a)) * ⟪u, u0⟫_ℝ -
      2 * ((1 + η * m) / (1 + a)) * η * ⟪u, g_k⟫_ℝ +
      2 * ((1 - a) / (1 + a)) * η * ⟪u0, g_k⟫_ℝ := by
    have hv_eq : v = (-((1 + η * m) / (1 + a)) • u + ((1 - a) / (1 + a)) • u0) + η • g_k := rfl
    rw [hv_eq, norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg hη.le, mul_pow, mul_pow, mul_pow,
      sq_abs, sq_abs, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
    ring
  have hnorm_prev : ‖u - ρ2 • u0‖ ^ 2 =
      ‖u‖ ^ 2 - 2 * ρ2 * ⟪u, u0⟫_ℝ + ρ2 ^ 2 * ‖u0‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
    ring
  have hq1_exp : q1 = (-β) * ⟪u, g_k⟫_ℝ + β * ⟪u0, g_k⟫_ℝ +
      (m / 2) * β ^ 2 * (‖u‖ ^ 2 - 2 * ⟪u, u0⟫_ℝ + ‖u0‖ ^ 2) +
      (η / 2) * (2 - L * η) * ‖g_k‖ ^ 2 := by
    dsimp only [q1]
    rw [hy_sub_x, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_sq_real,
      real_inner_smul_right, inner_sub_right, real_inner_comm g_k u, real_inner_comm g_k u0]
    ring
  have hq2_exp : q2 = (-(1 + β)) * ⟪u, g_k⟫_ℝ + β * ⟪u0, g_k⟫_ℝ +
      (m / 2) * ((1 + β) ^ 2 * ‖u‖ ^ 2 - 2 * (1 + β) * β * ⟪u, u0⟫_ℝ + β ^ 2 * ‖u0‖ ^ 2) +
      (η / 2) * (2 - L * η) * ‖g_k‖ ^ 2 := by
    dsimp only [q2]
    rw [hxs_sub_x, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm g_k u, real_inner_comm g_k u0]
    ring
  have hnorm_diff : ‖y - y_prev‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, u0⟫_ℝ + ‖u0‖ ^ 2 := by
    rw [hdiff_y, norm_sub_sq_real]
  rw [hnorm_next, hnorm_v, hnorm_prev, hq1_exp, hq2_exp, hnorm_diff]
  have htau_eq : namTau m η = a * (1 - a) ^ 3 / (2 * η * (1 + a)) := by
    rw [namTau_apply]
    change m * (1 - a) ^ 3 / (2 * η * m + 2 * a) = a * (1 - a) ^ 3 / (2 * η * (1 + a))
    rw [mul_assoc 2 η m, ← ha_sq]
    have hden1 : 2 * a ^ 2 + 2 * a ≠ 0 := by positivity
    have hden2 : 2 * η * (1 + a) ≠ 0 := by positivity
    rw [div_eq_div_iff hden1 hden2]
    have hm_eq : m * η = a ^ 2 := by rw [mul_comm]; exact ha_sq.symm
    linear_combination (2 * (1 - a) ^ 3 * (1 + a)) * hm_eq
  rw [htau_eq]
  have hm_sub : m = a ^ 2 / η := by rw [ha_sq, mul_div_cancel_left₀ m hη0]
  have hβ_def : β = (1 - a) / (1 + a) := rfl
  have hρ2_def : ρ2 = 1 - a := rfl
  rw [hβ_def, hρ2_def, ← ha_sq, hm_sub]
  field_simp [hη0, h1pa]
  ring

/-- Pointwise one-step NAM potential inequality combining IQCs (3.8)–(3.10) with the exact
dissipativity identity (eq. (3.11)). -/
theorem nam_one_step_pointwise {m L η : ℝ} {f : E → ℝ} {g : E → E} {x_star : E}
    (hf : StrongConvexOn univ m f) (hsmooth : HasLipschitzGrad L f g)
    (hm : 0 < m) (hη : 0 < η) (hηm : η * m ≤ 1) (y y_prev e_k : E) :
    let β := namBeta m η
    let ρ2 := namRhoSq m η
    let x_k := namX β y y_prev
    let y_next := namYNext β η y y_prev (g x_k + e_k)
    let a := Real.sqrt (η * m)
    let v := -((1 + η * m) / (1 + a)) • (y - x_star) +
      ((1 - a) / (1 + a)) • (y_prev - x_star) + η • g x_k
    namPotential f x_star m η y_next y ≤
      ρ2 * namPotential f x_star m η y y_prev -
        (η * (1 - L * η) / 2) * ‖g x_k‖ ^ 2 - namTau m η * ‖y - y_prev‖ ^ 2 +
        (η * (1 + L * η) / 2) * ‖e_k‖ ^ 2 + ⟪v - (η * (1 - L * η)) • g x_k, e_k⟫_ℝ := by
  intro β ρ2 x_k y_next a v
  have ha1 : a ≤ 1 := by
    dsimp only [a]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hηm
  have hρ2_nn : 0 ≤ ρ2 := sub_nonneg.mpr ha1
  have h1mρ2_nn : 0 ≤ 1 - ρ2 := by dsimp only [ρ2, namRhoSq]; linarith [Real.sqrt_nonneg (η * m)]
  have hsc1 := hf.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt x_k) y
  have hsc2 := hf.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt x_k) x_star
  have hsm := hsmooth.apply_le_add_inner_add_div_norm_sq x_k y_next
  have hstep_vec : y_next - x_k = -(η • (g x_k + e_k)) := by
    simp only [y_next, x_k, namYNext_apply, namX_apply]; abel
  rw [hstep_vec, inner_neg_right, real_inner_smul_right, inner_add_right,
    real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_of_nonneg hη.le, mul_pow,
    norm_add_sq_real] at hsm
  set q1 := ⟪g x_k, y - x_k⟫_ℝ + (m / 2) * ‖y - x_k‖ ^ 2 +
    (η / 2) * (2 - L * η) * ‖g x_k‖ ^ 2
  set q2 := ⟪g x_k, x_star - x_k⟫_ℝ + (m / 2) * ‖x_star - x_k‖ ^ 2 +
    (η / 2) * (2 - L * η) * ‖g x_k‖ ^ 2
  have hiqc1 : q1 - (L * η ^ 2 / 2) * ‖e_k‖ ^ 2 + η * (1 - L * η) * ⟪g x_k, e_k⟫_ℝ ≤
      f y - f y_next := by dsimp only [q1]; linarith
  have hiqc2 : q2 - (L * η ^ 2 / 2) * ‖e_k‖ ^ 2 + η * (1 - L * η) * ⟪g x_k, e_k⟫_ℝ ≤
      f x_star - f y_next := by dsimp only [q2]; linarith
  have hcomb : ρ2 * q1 + (1 - ρ2) * q2 - (L * η ^ 2 / 2) * ‖e_k‖ ^ 2 +
      η * (1 - L * η) * ⟪g x_k, e_k⟫_ℝ ≤ ρ2 * (f y - f x_star) - (f y_next - f x_star) := by
    have h1 := mul_le_mul_of_nonneg_left hiqc1 hρ2_nn
    have h2 := mul_le_mul_of_nonneg_left hiqc2 h1mρ2_nn
    linarith
  have hid := nam_dissipativity_identity (L := L) hm hη hηm x_star y y_prev (g x_k) e_k
  have hin : ⟪v - (η * (1 - L * η)) • g x_k, e_k⟫_ℝ =
      ⟪v, e_k⟫_ℝ - η * (1 - L * η) * ⟪g x_k, e_k⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_left]
  rw [namPotential_apply, namPotential_apply, hin]
  dsimp only [q1, q2, β, ρ2, x_k, y_next, a, v] at hcomb hid ⊢
  linarith

/-- Exact pathwise unrolling of NAM iterates from `namState` (`Corollary 3.1`):
for `0 ≤ m`, `0 < η`, and all `k : ℕ`,
`y (k + 1) - x_star = (namRhoSq m η) ^ k • (y 1 - x_star) +`
`√(2 * η) • ∑ t ∈ Finset.Icc 1 k, (namRhoSq m η) ^ (k - t) • namState m η x_star (y (t + 1)) (y t)`.
-/
theorem nam_iterate_unroll_eq {m η : ℝ} (hm : 0 ≤ m) (hη : 0 < η) (x_star : E) (y : ℕ → E)
    (k : ℕ) :
    y (k + 1) - x_star =
      (namRhoSq m η) ^ k • (y 1 - x_star) +
        Real.sqrt (2 * η) •
          ∑ t ∈ Finset.Icc 1 k,
            (namRhoSq m η) ^ (k - t) • namState m η x_star (y (t + 1)) (y t) := by
  have hstep : ∀ n : ℕ, y (n + 2) - x_star =
      namRhoSq m η • (y (n + 1) - x_star) +
        Real.sqrt (2 * η) • namState m η x_star (y (n + 2)) (y (n + 1)) := fun n ↦ by
    rw [namState_eq_smul_sub hm hη, smul_smul, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * η),
      mul_one_div_cancel (by positivity : (2 : ℝ) * η ≠ 0), Real.sqrt_one, one_smul]
    abel
  induction k with
  | zero => simp
  | succ n ih =>
    rw [hstep n, ih, smul_add, smul_smul, ← pow_succ',
      smul_comm (namRhoSq m η) (Real.sqrt (2 * η))]
    rw [smul_sum, sum_Icc_succ_top (Nat.le_add_left 1 n), Nat.sub_self, pow_zero, one_smul,
      smul_add, add_assoc]
    congr 2
    congr 1
    refine sum_congr rfl fun t ht ↦ ?_
    have htn : t ≤ n := (mem_Icc.mp ht).2
    rw [smul_smul, ← pow_succ', show n - t + 1 = n + 1 - t by omega]

end NAMPotential

/-! ### Section 3: Theorem 3.1 (Stochastic NAM Potential Recursion) -/

section StochasticNAM

variable {Ω E : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Inductive measurability and `L²` propagation for stochastic NAM trajectories. -/
theorem nam_memLp_and_measurable [IsFiniteMeasure μ] {𝒢 : Filtration ℕ m0} {L β η : ℝ}
    {f : E → ℝ} {g : E → E} {x_star : E} {x y : ℕ → Ω → E} {ε : ℕ → E → Ω → E}
    (hsmooth : HasLipschitzGrad L f g) (hstar : g x_star = 0)
    (hy0_meas : StronglyMeasurable[𝒢 0] (y 0)) (hy1_meas : StronglyMeasurable[𝒢 1] (y 1))
    (hy0_mem : MemLp (y 0) 2 μ) (hy1_mem : MemLp (y 1) 2 μ)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 x ε)
    (hx_step : ∀ k ≥ 1, ∀ s, x k s = namX β (y k s) (y (k - 1) s))
    (hy_step : ∀ k ≥ 1, ∀ s, y (k + 1) s =
      namYNext β η (y k s) (y (k - 1) s) (g (x k s) + ε k (x k s) s)) :
    ∀ k : ℕ, StronglyMeasurable[𝒢 k] (y k) ∧ MemLp (y k) 2 μ := by
  have hpair : ∀ k : ℕ,
      (StronglyMeasurable[𝒢 k] (y k) ∧ MemLp (y k) 2 μ) ∧
      (StronglyMeasurable[𝒢 (k + 1)] (y (k + 1)) ∧ MemLp (y (k + 1)) 2 μ) := by
    intro k
    induction k with
    | zero => exact ⟨⟨hy0_meas, hy0_mem⟩, ⟨hy1_meas, hy1_mem⟩⟩
    | succ n ih =>
      refine ⟨ih.2, ?_, ?_⟩
      · have hy_n_meas : StronglyMeasurable[𝒢 (n + 1)] (y n) :=
          ih.1.1.mono (𝒢.mono (Nat.le_succ n))
        have hx_meas : StronglyMeasurable[𝒢 (n + 1)] (x (n + 1)) := by
          have heq : x (n + 1) = fun s ↦ y (n + 1) s + β • (y (n + 1) s - y n s) :=
            funext fun s ↦ by simpa [namX_apply] using hx_step (n + 1) (Nat.succ_pos n) s
          rw [heq]
          exact ih.2.1.add ((ih.2.1.sub hy_n_meas).const_smul β)
        have hg_meas : StronglyMeasurable[𝒢 (n + 1)] (fun s ↦ g (x (n + 1) s)) :=
          hsmooth.continuous_grad.comp_stronglyMeasurable hx_meas
        have hε_meas : StronglyMeasurable[𝒢 (n + 2)] (fun s ↦ ε (n + 1) (x (n + 1) s) s) :=
          (hnoise (n + 1)).2.1
        have heq : y (n + 2) = fun s ↦
            x (n + 1) s - η • (g (x (n + 1) s) + ε (n + 1) (x (n + 1) s) s) :=
          funext fun s ↦ by
            have h1 := hy_step (n + 1) (Nat.succ_pos n) s
            have h2 := hx_step (n + 1) (Nat.succ_pos n) s
            simpa [namYNext_apply, namX_apply, h2] using h1
        rw [heq]
        exact (hx_meas.mono (𝒢.mono (Nat.le_succ (n + 1)))).sub
          (((hg_meas.mono (𝒢.mono (Nat.le_succ (n + 1)))).add hε_meas).const_smul η)
      · have hx_mem : MemLp (x (n + 1)) 2 μ := by
          have heq : x (n + 1) = fun s ↦ y (n + 1) s + β • (y (n + 1) s - y n s) :=
            funext fun s ↦ by simpa [namX_apply] using hx_step (n + 1) (Nat.succ_pos n) s
          rw [heq]
          exact ih.2.2.add ((ih.2.2.sub ih.1.2).const_smul β)
        have hg_meas : StronglyMeasurable (fun s ↦ g (x (n + 1) s)) :=
          hsmooth.continuous_grad.comp_stronglyMeasurable
            ((hnoise (n + 1)).1.mono (𝒢.le (n + 1)))
        have hg_mem : MemLp (fun s ↦ g (x (n + 1) s)) 2 μ :=
          (hx_mem.sub (memLp_const x_star)).of_le_mul (c := L) hg_meas.aestronglyMeasurable
            (Eventually.of_forall fun s ↦ by
              simpa only [hstar, sub_zero, Pi.sub_apply] using
                hsmooth.lipschitz (x (n + 1) s) x_star)
        have heq : y (n + 2) = fun s ↦
            x (n + 1) s - η • (g (x (n + 1) s) + ε (n + 1) (x (n + 1) s) s) :=
          funext fun s ↦ by
            have h1 := hy_step (n + 1) (Nat.succ_pos n) s
            have h2 := hx_step (n + 1) (Nat.succ_pos n) s
            simpa [namYNext_apply, namX_apply, h2] using h1
        rw [heq]
        exact hx_mem.sub ((hg_mem.add (hnoise (n + 1)).2.2.1).const_smul η)
  exact fun k ↦ (hpair k).1

omit [CompleteSpace E] in
private lemma integrable_namPotential_of_memLp [IsFiniteMeasure μ] {m L η : ℝ}
    {f : E → ℝ} {g : E → E} {x_star : E} (hf : StrongConvexOn univ m f)
    (hsmooth : HasLipschitzGrad L f g) (hm : 0 < m)
    {y y_prev : Ω → E} (hy_meas : StronglyMeasurable y) (hy_mem : MemLp y 2 μ)
    (hyp_mem : MemLp y_prev 2 μ) :
    Integrable (fun s ↦ namPotential f x_star m η (y s) (y_prev s)) μ := by
  have hstate_mem : MemLp (fun s ↦ namState m η x_star (y s) (y_prev s)) 2 μ := by
    have heq : (fun s ↦ namState m η x_star (y s) (y_prev s)) =
        fun s ↦ Real.sqrt (1 / (2 * η)) • (y s - x_star) +
          (Real.sqrt (m / 2) - Real.sqrt (1 / (2 * η))) • (y_prev s - x_star) := rfl
    rw [heq]
    exact ((hy_mem.sub (memLp_const x_star)).const_smul _).add
      ((hyp_mem.sub (memLp_const x_star)).const_smul _)
  have hnsq_int : Integrable (fun s ↦ ‖namState m η x_star (y s) (y_prev s)‖ ^ 2) μ :=
    hstate_mem.integrable_norm_pow two_ne_zero
  have hf_int : Integrable (fun s ↦ f (y s) - f x_star) μ := by
    have hf_conv : ConvexOn ℝ univ f := strongConvexOn_convexOn hf hm.le
    have hcont : Continuous (fun z ↦ f z - f x_star) := hsmooth.continuous.sub continuous_const
    have hmeas : AEStronglyMeasurable (fun s ↦ f (y s) - f x_star) μ :=
      (hcont.comp_stronglyMeasurable hy_meas).aestronglyMeasurable
    have hy_sub : MemLp (fun s ↦ y s - x_star) 2 μ := hy_mem.sub (memLp_const x_star)
    have hdom : Integrable (fun s ↦ ‖g x_star‖ * ‖y s - x_star‖ +
        (L / 2) * ‖y s - x_star‖ ^ 2) μ :=
      ((hy_sub.integrable one_le_two).norm.const_mul _).add
        ((hy_sub.integrable_norm_pow two_ne_zero).const_mul _)
    refine hdom.mono' hmeas (Eventually.of_forall fun s ↦ ?_)
    have hlow := hf_conv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt x_star) (y s)
    have hup := hsmooth.apply_le_add_inner_add_div_norm_sq x_star (y s)
    have hcs := abs_real_inner_le_norm (g x_star) (y s - x_star)
    rw [Real.norm_eq_abs, abs_le]
    have hnn : 0 ≤ L / 2 * ‖y s - x_star‖ ^ 2 := mul_nonneg (div_nonneg hsmooth.nonneg zero_le_two)
      (sq_nonneg _)
    constructor <;> linarith [(abs_le.mp hcs).1, (abs_le.mp hcs).2]
  exact hnsq_int.add hf_int

/-- **Theorem 3.1 (`\label{thm:nam}`, eq. (3.5))**: expected potential recursion for Nesterov's
Accelerated Method under the multiplicative-plus-additive growth condition (`Definition 1.1`) for
all `0 < η ≤ 1 / m` and all `k ≥ 1`. -/
theorem nam_expected_potential_step_le [IsFiniteMeasure μ] {𝒢 : Filtration ℕ m0}
    {m L η δ σ_sq : ℝ} {f : E → ℝ} {g : E → E} {x_star : E}
    {x y : ℕ → Ω → E} {ε : ℕ → E → Ω → E}
    (hf : StrongConvexOn univ m f) (hsmooth : HasLipschitzGrad L f g) (hstar : g x_star = 0)
    (hm : 0 < m) (hη : 0 < η) (hηm : η * m ≤ 1)
    (hy0_meas : StronglyMeasurable[𝒢 0] (y 0)) (hy1_meas : StronglyMeasurable[𝒢 1] (y 1))
    (hy0_mem : MemLp (y 0) 2 μ) (hy1_mem : MemLp (y 1) 2 μ)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 x ε)
    (hgc : SatisfiesAdaptedGrowthCondition μ g x ε δ σ_sq)
    (hx_step : ∀ k ≥ 1, ∀ s, x k s = namX (namBeta m η) (y k s) (y (k - 1) s))
    (hy_step : ∀ k ≥ 1, ∀ s, y (k + 1) s =
      namYNext (namBeta m η) η (y k s) (y (k - 1) s) (g (x k s) + ε k (x k s) s))
    {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun s ↦ namPotential f x_star m η (y k s) (y (k - 1) s)) μ ∧
    Integrable (fun s ↦ namPotential f x_star m η (y (k + 1) s) (y k s)) μ ∧
    ∫ s, namPotential f x_star m η (y (k + 1) s) (y k s) ∂μ ≤
      namRhoSq m η * ∫ s, namPotential f x_star m η (y k s) (y (k - 1) s) ∂μ -
        (η / 2) * ((1 - L * η) - (1 + L * η) * δ) * ∫ s, ‖g (x k s)‖ ^ 2 ∂μ -
        namTau m η * ∫ s, ‖y k s - y (k - 1) s‖ ^ 2 ∂μ +
        (η * (1 + L * η) / 2) * σ_sq := by
  have hreg := nam_memLp_and_measurable hsmooth hstar hy0_meas hy1_meas hy0_mem hy1_mem hnoise
    hx_step hy_step
  have hyk_meas := (hreg k).1
  have hyk_mem := (hreg k).2
  have hyp_meas : StronglyMeasurable[𝒢 k] (y (k - 1)) :=
    (hreg (k - 1)).1.mono (𝒢.mono (Nat.sub_le k 1))
  have hyp_mem := (hreg (k - 1)).2
  have hy1_meas' := (hreg (k + 1)).1
  have hy1_mem' := (hreg (k + 1)).2
  have hVk_int := integrable_namPotential_of_memLp (x_star := x_star) (η := η) hf hsmooth hm
    (hyk_meas.mono (𝒢.le k)) hyk_mem hyp_mem
  have hVk1_int := integrable_namPotential_of_memLp (x_star := x_star) (η := η) hf hsmooth hm
    (hy1_meas'.mono (𝒢.le (k + 1))) hy1_mem' hyk_mem
  have hx_meas : StronglyMeasurable[𝒢 k] (x k) := (hnoise k).1
  have hx_mem : MemLp (x k) 2 μ := by
    have heq : x k = fun s ↦ y k s + namBeta m η • (y k s - y (k - 1) s) :=
      funext fun s ↦ by simpa [namX_apply] using hx_step k hk s
    rw [heq]
    exact hyk_mem.add ((hyk_mem.sub hyp_mem).const_smul _)
  have hg_meas : StronglyMeasurable[𝒢 k] (fun s ↦ g (x k s)) :=
    hsmooth.continuous_grad.comp_stronglyMeasurable hx_meas
  have hg_mem : MemLp (fun s ↦ g (x k s)) 2 μ :=
    (hx_mem.sub (memLp_const x_star)).of_le_mul (c := L)
      (hg_meas.mono (𝒢.le k)).aestronglyMeasurable
      (Eventually.of_forall fun s ↦ by
        simpa only [hstar, sub_zero, Pi.sub_apply] using hsmooth.lipschitz (x k s) x_star)
  have hg_int : Integrable (fun s ↦ ‖g (x k s)‖ ^ 2) μ := hg_mem.integrable_norm_pow two_ne_zero
  have hdiff_int : Integrable (fun s ↦ ‖y k s - y (k - 1) s‖ ^ 2) μ :=
    (hyk_mem.sub hyp_mem).integrable_norm_pow two_ne_zero
  have hε_mem : MemLp (fun s ↦ ε k (x k s) s) 2 μ := (hnoise k).2.2.1
  have hε_int : Integrable (fun s ↦ ‖ε k (x k s) s‖ ^ 2) μ := hε_mem.integrable_norm_pow two_ne_zero
  set a := Real.sqrt (η * m)
  let w : Ω → E := fun s ↦
    (-((1 + η * m) / (1 + a)) • (y k s - x_star) +
      ((1 - a) / (1 + a)) • (y (k - 1) s - x_star) + η • g (x k s)) -
      (η * (1 - L * η)) • g (x k s)
  have hw_meas : StronglyMeasurable[𝒢 k] w :=
    (((hyk_meas.sub stronglyMeasurable_const).const_smul _).add
      ((hyp_meas.sub stronglyMeasurable_const).const_smul _)).add
      (hg_meas.const_smul _) |>.sub (hg_meas.const_smul _)
  have hw_mem : MemLp w 2 μ :=
    (((hyk_mem.sub (memLp_const x_star)).const_smul _).add
      ((hyp_mem.sub (memLp_const x_star)).const_smul _)).add
      (hg_mem.const_smul _) |>.sub (hg_mem.const_smul _)
  obtain ⟨hcross_int, hcross_zero⟩ :=
    integral_inner_eq_zero_of_condExp_eq_zero (𝒢.le k) hw_meas hw_mem hε_mem (hnoise k).2.2.2
  have hpw : ∀ s, namPotential f x_star m η (y (k + 1) s) (y k s) ≤
      namRhoSq m η * namPotential f x_star m η (y k s) (y (k - 1) s) -
        (η * (1 - L * η) / 2) * ‖g (x k s)‖ ^ 2 - namTau m η * ‖y k s - y (k - 1) s‖ ^ 2 +
        (η * (1 + L * η) / 2) * ‖ε k (x k s) s‖ ^ 2 + ⟪w s, ε k (x k s) s⟫_ℝ := fun s ↦ by
    have hpt := nam_one_step_pointwise (x_star := x_star) hf hsmooth hm hη hηm
      (y k s) (y (k - 1) s) (ε k (x k s) s)
    dsimp only at hpt
    rw [← hx_step k hk s, ← hy_step k hk s] at hpt
    exact hpt
  have h1i : Integrable (fun s ↦
      namRhoSq m η * namPotential f x_star m η (y k s) (y (k - 1) s) -
        (η * (1 - L * η) / 2) * ‖g (x k s)‖ ^ 2) μ :=
    (hVk_int.const_mul _).sub (hg_int.const_mul _)
  have h2i : Integrable (fun s ↦
      namRhoSq m η * namPotential f x_star m η (y k s) (y (k - 1) s) -
        (η * (1 - L * η) / 2) * ‖g (x k s)‖ ^ 2 - namTau m η * ‖y k s - y (k - 1) s‖ ^ 2) μ :=
    h1i.sub (hdiff_int.const_mul _)
  have h3i : Integrable (fun s ↦
      namRhoSq m η * namPotential f x_star m η (y k s) (y (k - 1) s) -
        (η * (1 - L * η) / 2) * ‖g (x k s)‖ ^ 2 - namTau m η * ‖y k s - y (k - 1) s‖ ^ 2 +
        (η * (1 + L * η) / 2) * ‖ε k (x k s) s‖ ^ 2) μ :=
    h2i.add (hε_int.const_mul _)
  have h4i : Integrable (fun s ↦
      namRhoSq m η * namPotential f x_star m η (y k s) (y (k - 1) s) -
        (η * (1 - L * η) / 2) * ‖g (x k s)‖ ^ 2 - namTau m η * ‖y k s - y (k - 1) s‖ ^ 2 +
        (η * (1 + L * η) / 2) * ‖ε k (x k s) s‖ ^ 2 + ⟪w s, ε k (x k s) s⟫_ℝ) μ :=
    h3i.add hcross_int
  have hint := integral_mono hVk1_int h4i hpw
  rw [integral_add h3i hcross_int, integral_add h2i (hε_int.const_mul _),
    integral_sub h1i (hdiff_int.const_mul _),
    integral_sub (hVk_int.const_mul _) (hg_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    hcross_zero, add_zero] at hint
  have hcoeff_nn : 0 ≤ η * (1 + L * η) / 2 := by
    have hL : 0 ≤ L := hsmooth.nonneg
    positivity
  have hgc_k := mul_le_mul_of_nonneg_left (satisfiesAdaptedGrowthCondition_iff.mp hgc k).2 hcoeff_nn
  refine ⟨hVk_int, hVk1_int, ?_⟩
  linarith

/-! ### Section 4: Corollary 3.1 (Accelerated Rate and Iterate Convergence) -/

private lemma sum_geom_le_nam {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    ∑ t ∈ Finset.Icc 1 k, r ^ (k - t) ≤ (1 - r)⁻¹ := by
  have h1r := sub_pos.2 hr1
  induction k with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, sum_empty]
    exact inv_nonneg.2 h1r.le
  | succ n ih =>
    rw [sum_Icc_succ_top (Nat.le_add_left 1 n), Nat.sub_self, pow_zero,
      show ∑ t ∈ Finset.Icc 1 n, r ^ (n + 1 - t) = r * ∑ t ∈ Finset.Icc 1 n, r ^ (n - t) by
        rw [mul_sum]; refine sum_congr rfl fun t ht ↦ ?_; have := (mem_Icc.mp ht).2
        rw [show n + 1 - t = (n - t) + 1 by omega, pow_succ']]
    have : r * (1 - r)⁻¹ + 1 = (1 - r)⁻¹ := by have := h1r.ne'; field_simp; ring
    linarith [mul_le_mul_of_nonneg_left ih hr0]

/-- **Corollary 3.1 (Potential Recursion)**: for `δ ∈ [0, 1)`, `0 < m ≤ L`, and
`η = (1 - δ) / ((1 + δ) * L)`, the NAM potential satisfies
`∫ V_{k+1} ≤ (1 - √((1 - δ) / ((1 + δ) * (L / m)))) * ∫ V_k + ((1 - δ) / ((1 + δ)^2 * L)) * σ²`
for every `k ≥ 1`. -/
theorem nam_cor_potential_step_le [IsFiniteMeasure μ] {𝒢 : Filtration ℕ m0}
    {m L δ σ_sq : ℝ} {f : E → ℝ} {g : E → E} {x_star : E}
    {x y : ℕ → Ω → E} {ε : ℕ → E → Ω → E}
    (hf : StrongConvexOn univ m f) (hsmooth : HasLipschitzGrad L f g) (hstar : g x_star = 0)
    (hm : 0 < m) (hmL : m ≤ L) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hy0_meas : StronglyMeasurable[𝒢 0] (y 0)) (hy1_meas : StronglyMeasurable[𝒢 1] (y 1))
    (hy0_mem : MemLp (y 0) 2 μ) (hy1_mem : MemLp (y 1) 2 μ)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 x ε)
    (hgc : SatisfiesAdaptedGrowthCondition μ g x ε δ σ_sq)
    (hx_step : ∀ k ≥ 1, ∀ s, x k s =
      namX (namBeta m ((1 - δ) / ((1 + δ) * L))) (y k s) (y (k - 1) s))
    (hy_step : ∀ k ≥ 1, ∀ s, y (k + 1) s =
      namYNext (namBeta m ((1 - δ) / ((1 + δ) * L))) ((1 - δ) / ((1 + δ) * L))
        (y k s) (y (k - 1) s) (g (x k s) + ε k (x k s) s))
    {k : ℕ} (hk : 1 ≤ k) :
    let η := (1 - δ) / ((1 + δ) * L)
    let q := 1 - Real.sqrt ((1 - δ) / ((1 + δ) * (L / m)))
    Integrable (fun s ↦ namPotential f x_star m η (y k s) (y (k - 1) s)) μ ∧
    Integrable (fun s ↦ namPotential f x_star m η (y (k + 1) s) (y k s)) μ ∧
    ∫ s, namPotential f x_star m η (y (k + 1) s) (y k s) ∂μ ≤
      q * ∫ s, namPotential f x_star m η (y k s) (y (k - 1) s) ∂μ +
        (1 - δ) / ((1 + δ) ^ 2 * L) * σ_sq := by
  intro η q
  have hL : 0 < L := hm.trans_le hmL
  have h1pδ : 0 < 1 + δ := by linarith
  have h1mδ : 0 < 1 - δ := by linarith
  have hη : 0 < η := by dsimp only [η]; positivity
  have hηL_le : η * L ≤ 1 := by
    have heq : η * L = (1 - δ) / (1 + δ) := by dsimp only [η]; field_simp [hL.ne', h1pδ.ne']
    rw [heq]
    exact (div_le_one h1pδ).mpr (by linarith)
  have hηm : η * m ≤ 1 := (mul_le_mul_of_nonneg_left hmL hη.le).trans hηL_le
  obtain ⟨hVk_int, hVk1_int, hstep⟩ := nam_expected_potential_step_le hf hsmooth hstar hm hη hηm
    hy0_meas hy1_meas hy0_mem hy1_mem hnoise hgc hx_step hy_step hk
  have hmargin0 : (1 - L * η) - (1 + L * η) * δ = 0 := by
    dsimp only [η]; field_simp [hL.ne', h1pδ.ne']; ring
  have hnoise_eq : η * (1 + L * η) / 2 = (1 - δ) / ((1 + δ) ^ 2 * L) := by
    dsimp only [η]; field_simp [hL.ne', h1pδ.ne']; ring
  have hq_eq : namRhoSq m η = q := by
    rw [namRhoSq_apply]
    dsimp only [η, q]
    congr 2
    field_simp [hm.ne', hL.ne', h1pδ.ne']
  have htau_nn : 0 ≤ namTau m η * ∫ s, ‖y k s - y (k - 1) s‖ ^ 2 ∂μ :=
    mul_nonneg (namTau_nonneg hm hη hηm) (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [hmargin0, hnoise_eq, hq_eq] at hstep
  refine ⟨hVk_int, hVk1_int, ?_⟩
  linarith

/-- **Corollary 3.1 (Explicit Non-Asymptotic Iterate Bound)**: under the hypotheses of
`nam_cor_potential_step_le` with `0 ≤ σ_sq`, for every `k : ℕ`, writing
`q = 1 - √((1 - δ) / ((1 + δ) * (L / m)))` and `r = √q ∈ [0, 1)`,
`∫ ‖y (k + 1) - x_star‖ ^ 2 ≤ C₁ * q ^ k + C₂ * σ_sq`. -/
theorem nam_cor_iterate_sq_le_nonasymptotic [IsFiniteMeasure μ] {𝒢 : Filtration ℕ m0}
    {m L δ σ_sq : ℝ} {f : E → ℝ} {g : E → E} {x_star : E}
    {x y : ℕ → Ω → E} {ε : ℕ → E → Ω → E}
    (hf : StrongConvexOn univ m f) (hsmooth : HasLipschitzGrad L f g) (hstar : g x_star = 0)
    (hm : 0 < m) (hmL : m ≤ L) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hσ : 0 ≤ σ_sq)
    (hy0_meas : StronglyMeasurable[𝒢 0] (y 0)) (hy1_meas : StronglyMeasurable[𝒢 1] (y 1))
    (hy0_mem : MemLp (y 0) 2 μ) (hy1_mem : MemLp (y 1) 2 μ)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 x ε)
    (hgc : SatisfiesAdaptedGrowthCondition μ g x ε δ σ_sq)
    (hx_step : ∀ k ≥ 1, ∀ s, x k s =
      namX (namBeta m ((1 - δ) / ((1 + δ) * L))) (y k s) (y (k - 1) s))
    (hy_step : ∀ k ≥ 1, ∀ s, y (k + 1) s =
      namYNext (namBeta m ((1 - δ) / ((1 + δ) * L))) ((1 - δ) / ((1 + δ) * L))
        (y k s) (y (k - 1) s) (g (x k s) + ε k (x k s) s)) (k : ℕ) :
    let η := (1 - δ) / ((1 + δ) * L)
    let q := 1 - Real.sqrt ((1 - δ) / ((1 + δ) * (L / m)))
    let r := Real.sqrt q
    let V1 := ∫ s, namPotential f x_star m η (y 1 s) (y 0 s) ∂μ
    let v_noise := (1 - δ) / ((1 + δ) ^ 2 * L)
    ∫ s, ‖y (k + 1) s - x_star‖ ^ 2 ∂μ ≤
      (2 * ∫ s, ‖y 1 s - x_star‖ ^ 2 ∂μ + 4 * η * V1 / (1 - r) ^ 2) * q ^ k +
        (4 * η * v_noise / ((1 - r) * (1 - q) * (1 - r ^ 3))) * σ_sq := by
  intro η q r V1 v_noise
  have hL : 0 < L := hm.trans_le hmL
  have h1pδ : 0 < 1 + δ := by linarith
  have h1mδ : 0 < 1 - δ := by linarith
  have hη : 0 < η := by dsimp only [η]; positivity
  have hηm : η * m ≤ 1 := by
    have hηL : η * L ≤ 1 := by
      have heq : η * L = (1 - δ) / (1 + δ) := by dsimp only [η]; field_simp [hL.ne', h1pδ.ne']
      rw [heq]; exact (div_le_one h1pδ).mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left hmL hη.le).trans hηL
  have hq_eq : namRhoSq m η = q := by
    rw [namRhoSq_apply]; dsimp only [η, q]; congr 2; field_simp [hm.ne', hL.ne', h1pδ.ne']
  have hq_nn : 0 ≤ q := by
    rw [← hq_eq, namRhoSq_apply]
    linarith [Real.sqrt_le_sqrt hηm, Real.sqrt_one]
  have hq_lt1 : q < 1 := by
    rw [← hq_eq, namRhoSq_apply]
    linarith [Real.sqrt_pos.mpr (mul_pos hη hm)]
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg q
  have hr_sq : r ^ 2 = q := Real.sq_sqrt hq_nn
  have hr_lt1 : r < 1 := by
    dsimp only [r]; rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hq_nn hq_lt1
  have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt1
  have h1mq : 0 < 1 - q := sub_pos.mpr hq_lt1
  have hr3_lt1 : r ^ 3 < 1 := by
    have : r ^ 2 ≤ r := by nlinarith
    nlinarith
  have h1mr3 : 0 < 1 - r ^ 3 := sub_pos.mpr hr3_lt1
  have hmin : IsMinOn f univ x_star := fun z _ ↦ by
    change f x_star ≤ f z
    have hlow := hf.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt x_star) z
    rw [hstar, inner_zero_left, add_zero] at hlow
    linarith [show 0 ≤ m / 2 * ‖z - x_star‖ ^ 2 by positivity]
  have hreg := nam_memLp_and_measurable hsmooth hstar hy0_meas hy1_meas hy0_mem hy1_mem hnoise
    hx_step hy_step
  have hV_step : ∀ j ≥ 1,
      Integrable (fun s ↦ namPotential f x_star m η (y j s) (y (j - 1) s)) μ ∧
      Integrable (fun s ↦ namPotential f x_star m η (y (j + 1) s) (y j s)) μ ∧
      ∫ s, namPotential f x_star m η (y (j + 1) s) (y j s) ∂μ ≤
        q * ∫ s, namPotential f x_star m η (y j s) (y (j - 1) s) ∂μ + v_noise * σ_sq :=
    fun j hj ↦ nam_cor_potential_step_le hf hsmooth hstar hm hmL hδ0 hδ1 hy0_meas hy1_meas
      hy0_mem hy1_mem hnoise hgc hx_step hy_step hj
  have hV_unroll : ∀ t : ℕ,
      ∫ s, namPotential f x_star m η (y (t + 1) s) (y t s) ∂μ ≤
        q ^ t * V1 + v_noise * σ_sq / (1 - q) := fun t ↦ by
    have hrec := rec_const_rate_bound_one
      (e := fun j ↦ ∫ s, namPotential f x_star m η (y j s) (y (j - 1) s) ∂μ)
      (r := 1 - q) (v := v_noise * σ_sq) h1mq (by linarith) (by positivity) (k := t)
      fun j hj ↦ by
        have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
        have hs := (hV_step j hj1).2.2
        simpa only [sub_sub_cancel, Nat.add_sub_cancel] using hs
    simpa only [sub_sub_cancel, Nat.add_sub_cancel] using hrec
  have hstate_mem : ∀ t : ℕ, MemLp (fun s ↦ namState m η x_star (y (t + 1) s) (y t s)) 2 μ :=
    fun t ↦ (((hreg (t + 1)).2.sub (memLp_const x_star)).const_smul _).add
      (((hreg t).2.sub (memLp_const x_star)).const_smul _)
  have hstate_bound : ∀ t : ℕ,
      ∫ s, ‖namState m η x_star (y (t + 1) s) (y t s)‖ ^ 2 ∂μ ≤
        q ^ t * V1 + v_noise * σ_sq / (1 - q) := fun t ↦ by
    have hmono := integral_mono ((hstate_mem t).integrable_norm_pow two_ne_zero)
      (hV_step (t + 1) (Nat.succ_pos t)).1 fun s ↦ by
        rw [namPotential_apply, Nat.add_sub_cancel]
        linarith [sub_nonneg.mpr (hmin (mem_univ (y (t + 1) s)))]
    exact hmono.trans (hV_unroll t)
  set c : ℝ := Real.sqrt r
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg r
  have hc_sq : c ^ 2 = r := Real.sq_sqrt hr_nn
  have hpw : ∀ s, ‖y (k + 1) s - x_star‖ ^ 2 ≤
      2 * q ^ (2 * k) * ‖y 1 s - x_star‖ ^ 2 +
        (4 * η / (1 - r)) *
          ∑ t ∈ Finset.Icc 1 k,
            r ^ (3 * (k - t)) * ‖namState m η x_star (y (t + 1) s) (y t s)‖ ^ 2 :=
    fun s ↦ by
      have hun := nam_iterate_unroll_eq hm.le hη x_star (fun n ↦ y n s) k
      rw [hq_eq] at hun
      set A0 := q ^ k * ‖y 1 s - x_star‖
      set S1 := Real.sqrt (2 * η) *
        ∑ t ∈ Finset.Icc 1 k, q ^ (k - t) * ‖namState m η x_star (y (t + 1) s) (y t s)‖
      have htri : ‖y (k + 1) s - x_star‖ ≤ A0 + S1 := by
        rw [hun]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hq_nn k)]
        · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun t _ ↦ ?_))
            (Real.sqrt_nonneg _)
          rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hq_nn _)]
      have hsq : ‖y (k + 1) s - x_star‖ ^ 2 ≤ 2 * A0 ^ 2 + 2 * S1 ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (A0 - S1)]
      have hA0_sq : 2 * A0 ^ 2 = 2 * q ^ (2 * k) * ‖y 1 s - x_star‖ ^ 2 := by
        dsimp only [A0]; rw [mul_pow, ← pow_mul, mul_comm k 2]; ring
      have hcs := sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 k)
        (fun t ↦ c ^ (k - t))
        (fun t ↦ c ^ (3 * (k - t)) * ‖namState m η x_star (y (t + 1) s) (y t s)‖)
      have hcs_lhs : ∑ t ∈ Finset.Icc 1 k,
          c ^ (k - t) * (c ^ (3 * (k - t)) * ‖namState m η x_star (y (t + 1) s) (y t s)‖) =
          ∑ t ∈ Finset.Icc 1 k, q ^ (k - t) * ‖namState m η x_star (y (t + 1) s) (y t s)‖ := by
        refine sum_congr rfl fun t _ ↦ ?_
        rw [← mul_assoc, ← pow_add, show k - t + 3 * (k - t) = 2 * (2 * (k - t)) by omega,
          pow_mul, hc_sq, pow_mul, hr_sq]
      have hcs_r1 : ∑ t ∈ Finset.Icc 1 k, (c ^ (k - t)) ^ 2 =
          ∑ t ∈ Finset.Icc 1 k, r ^ (k - t) := by
        refine sum_congr rfl fun t _ ↦ ?_
        rw [← pow_mul, mul_comm (k - t) 2, pow_mul, hc_sq]
      have hcs_r2 : ∑ t ∈ Finset.Icc 1 k,
          (c ^ (3 * (k - t)) * ‖namState m η x_star (y (t + 1) s) (y t s)‖) ^ 2 =
          ∑ t ∈ Finset.Icc 1 k,
            r ^ (3 * (k - t)) * ‖namState m η x_star (y (t + 1) s) (y t s)‖ ^ 2 := by
        refine sum_congr rfl fun t _ ↦ ?_
        rw [mul_pow, ← pow_mul, mul_comm (3 * (k - t)) 2, pow_mul, hc_sq]
      rw [hcs_lhs, hcs_r1, hcs_r2] at hcs
      have hgeom := sum_geom_le_nam hr_nn hr_lt1 k
      have hS1_sq : 2 * S1 ^ 2 ≤ (4 * η / (1 - r)) *
          ∑ t ∈ Finset.Icc 1 k,
            r ^ (3 * (k - t)) * ‖namState m η x_star (y (t + 1) s) (y t s)‖ ^ 2 := by
        dsimp only [S1]
        rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * η)]
        have h1 := hcs.trans (mul_le_mul_of_nonneg_right hgeom
          (sum_nonneg fun _ _ ↦ by positivity))
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (2 * η))
        have hcoeff : 2 * (2 * η) * ((1 - r)⁻¹ * ∑ t ∈ Finset.Icc 1 k,
            r ^ (3 * (k - t)) * ‖namState m η x_star (y (t + 1) s) (y t s)‖ ^ 2) =
            (4 * η / (1 - r)) * ∑ t ∈ Finset.Icc 1 k,
              r ^ (3 * (k - t)) * ‖namState m η x_star (y (t + 1) s) (y t s)‖ ^ 2 := by ring
        linarith
      linarith
  have hsum_int : Integrable (fun s ↦
      ∑ t ∈ Finset.Icc 1 k,
        r ^ (3 * (k - t)) * ‖namState m η x_star (y (t + 1) s) (y t s)‖ ^ 2) μ :=
    integrable_finsetSum _ fun t _ ↦ ((hstate_mem t).integrable_norm_pow two_ne_zero).const_mul _
  have hy1_int : Integrable (fun s ↦ ‖y 1 s - x_star‖ ^ 2) μ :=
    ((hreg 1).2.sub (memLp_const x_star)).integrable_norm_pow two_ne_zero
  have hyk1_int : Integrable (fun s ↦ ‖y (k + 1) s - x_star‖ ^ 2) μ :=
    ((hreg (k + 1)).2.sub (memLp_const x_star)).integrable_norm_pow two_ne_zero
  have hrhs_int : Integrable (fun s ↦
      2 * q ^ (2 * k) * ‖y 1 s - x_star‖ ^ 2 +
        (4 * η / (1 - r)) *
          ∑ t ∈ Finset.Icc 1 k,
            r ^ (3 * (k - t)) * ‖namState m η x_star (y (t + 1) s) (y t s)‖ ^ 2) μ :=
    (hy1_int.const_mul (2 * q ^ (2 * k))).add (hsum_int.const_mul (4 * η / (1 - r)))
  have hint := integral_mono hyk1_int hrhs_int hpw
  rw [integral_add (hy1_int.const_mul (2 * q ^ (2 * k))) (hsum_int.const_mul (4 * η / (1 - r))),
    integral_const_mul, integral_const_mul,
    integral_finsetSum (Finset.Icc 1 k) fun t _ ↦
      ((hstate_mem t).integrable_norm_pow two_ne_zero).const_mul _] at hint
  have hsum_le : ∑ t ∈ Finset.Icc 1 k,
      ∫ s, r ^ (3 * (k - t)) * ‖namState m η x_star (y (t + 1) s) (y t s)‖ ^ 2 ∂μ ≤
      (V1 / (1 - r)) * q ^ k + (v_noise * σ_sq / ((1 - q) * (1 - r ^ 3))) := by
    have hterm : ∑ t ∈ Finset.Icc 1 k,
        ∫ s, r ^ (3 * (k - t)) * ‖namState m η x_star (y (t + 1) s) (y t s)‖ ^ 2 ∂μ ≤
        ∑ t ∈ Finset.Icc 1 k,
          (V1 * (r ^ (3 * (k - t)) * q ^ t) + (v_noise * σ_sq / (1 - q)) * r ^ (3 * (k - t))) := by
      refine sum_le_sum fun t _ ↦ ?_
      rw [integral_const_mul]
      have h1 := mul_le_mul_of_nonneg_left (hstate_bound t) (pow_nonneg hr_nn (3 * (k - t)))
      linarith
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hterm
    have h1 : ∑ t ∈ Finset.Icc 1 k, r ^ (3 * (k - t)) * q ^ t ≤ q ^ k * (1 - r)⁻¹ := by
      have heq : ∑ t ∈ Finset.Icc 1 k, r ^ (3 * (k - t)) * q ^ t =
          q ^ k * ∑ t ∈ Finset.Icc 1 k, r ^ (k - t) := by
        rw [mul_sum]
        refine sum_congr rfl fun t ht ↦ ?_
        have htk : t ≤ k := (mem_Icc.mp ht).2
        rw [← hr_sq, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        congr 1; omega
      rw [heq]
      exact mul_le_mul_of_nonneg_left (sum_geom_le_nam hr_nn hr_lt1 k) (pow_nonneg hq_nn k)
    have h2 : ∑ t ∈ Finset.Icc 1 k, r ^ (3 * (k - t)) ≤ (1 - r ^ 3)⁻¹ := by
      have heq : ∑ t ∈ Finset.Icc 1 k, r ^ (3 * (k - t)) =
          ∑ t ∈ Finset.Icc 1 k, (r ^ 3) ^ (k - t) :=
        sum_congr rfl fun t _ ↦ by rw [← pow_mul]
      rw [heq]
      exact sum_geom_le_nam (pow_nonneg hr_nn 3) hr3_lt1 k
    have hV1_nn : 0 ≤ V1 := integral_nonneg fun s ↦ namPotential_nonneg hmin m η (y 1 s) (y 0 s)
    have hb1 := mul_le_mul_of_nonneg_left h1 hV1_nn
    have hb2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ v_noise * σ_sq / (1 - q))
    have heq1 : V1 * (q ^ k * (1 - r)⁻¹) = (V1 / (1 - r)) * q ^ k := by ring
    have heq2 : v_noise * σ_sq / (1 - q) * (1 - r ^ 3)⁻¹ =
        v_noise * σ_sq / ((1 - q) * (1 - r ^ 3)) := by
      field_simp [h1mq.ne', h1mr3.ne']
    linarith
  have hpow2 : q ^ (2 * k) ≤ q ^ k := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg q) (by nlinarith) k
  have hy1_nn : 0 ≤ ∫ s, ‖y 1 s - x_star‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hterm1 : 2 * q ^ (2 * k) * ∫ s, ‖y 1 s - x_star‖ ^ 2 ∂μ ≤
      (2 * ∫ s, ‖y 1 s - x_star‖ ^ 2 ∂μ) * q ^ k := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow2 zero_le_two) hy1_nn
    linarith
  have hterm2 := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 4 * η / (1 - r))
  have halg : 4 * η / (1 - r) *
      ((V1 / (1 - r)) * q ^ k + v_noise * σ_sq / ((1 - q) * (1 - r ^ 3))) =
      (4 * η * V1 / (1 - r) ^ 2) * q ^ k +
        (4 * η * v_noise / ((1 - r) * (1 - q) * (1 - r ^ 3))) * σ_sq := by
    field_simp [h1mr.ne', h1mq.ne', h1mr3.ne']
  linarith

/-- **Corollary 3.1 (`\label{cor:nam}`, Big-O Iterate Convergence for `q > 0`)**:
for `δ ∈ [0, 1)`, `0 < m ≤ L` with `(1 - δ) * m < (1 + δ) * L` (equivalently `q > 0`, which holds
whenever `δ > 0` or `m < L`), there exists `C > 0` such that
`∫ s, ‖y k s - x_star‖ ^ 2 ∂μ ≤ C * ((1 - √((1 - δ) / ((1 + δ) * (L / m)))) ^ k + σ_sq)`
for all `k : ℕ`. -/
theorem nam_cor_growth_rate [IsFiniteMeasure μ] {𝒢 : Filtration ℕ m0}
    {m L δ σ_sq : ℝ} {f : E → ℝ} {g : E → E} {x_star : E}
    {x y : ℕ → Ω → E} {ε : ℕ → E → Ω → E}
    (hf : StrongConvexOn univ m f) (hsmooth : HasLipschitzGrad L f g) (hstar : g x_star = 0)
    (hm : 0 < m) (hmL : m ≤ L) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hσ : 0 ≤ σ_sq)
    (hq_pos : (1 - δ) * m < (1 + δ) * L)
    (hy0_meas : StronglyMeasurable[𝒢 0] (y 0)) (hy1_meas : StronglyMeasurable[𝒢 1] (y 1))
    (hy0_mem : MemLp (y 0) 2 μ) (hy1_mem : MemLp (y 1) 2 μ)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 x ε)
    (hgc : SatisfiesAdaptedGrowthCondition μ g x ε δ σ_sq)
    (hx_step : ∀ k ≥ 1, ∀ s, x k s =
      namX (namBeta m ((1 - δ) / ((1 + δ) * L))) (y k s) (y (k - 1) s))
    (hy_step : ∀ k ≥ 1, ∀ s, y (k + 1) s =
      namYNext (namBeta m ((1 - δ) / ((1 + δ) * L))) ((1 - δ) / ((1 + δ) * L))
        (y k s) (y (k - 1) s) (g (x k s) + ε k (x k s) s)) :
    let q := 1 - Real.sqrt ((1 - δ) / ((1 + δ) * (L / m)))
    ∃ C > 0, ∀ k : ℕ, ∫ s, ‖y k s - x_star‖ ^ 2 ∂μ ≤ C * (q ^ k + σ_sq) := by
  intro q
  have hL : 0 < L := hm.trans_le hmL
  have h1pδ : 0 < 1 + δ := by linarith
  have h1mδ : 0 < 1 - δ := by linarith
  have hfrac_lt1 : (1 - δ) / ((1 + δ) * (L / m)) < 1 := by
    rw [div_lt_one (by positivity)]
    have : (1 + δ) * (L / m) = ((1 + δ) * L) / m := by ring
    rw [this, lt_div_iff₀ hm]
    linarith
  have hq0 : 0 < q := by
    dsimp only [q]
    have hlt : Real.sqrt ((1 - δ) / ((1 + δ) * (L / m))) < 1 :=
      calc Real.sqrt ((1 - δ) / ((1 + δ) * (L / m)))
          < Real.sqrt 1 := Real.sqrt_lt_sqrt (by positivity) hfrac_lt1
        _ = 1 := Real.sqrt_one
    linarith
  set η := (1 - δ) / ((1 + δ) * L)
  set r := Real.sqrt q
  set V1 := ∫ s, namPotential f x_star m η (y 1 s) (y 0 s) ∂μ
  set v_noise := (1 - δ) / ((1 + δ) ^ 2 * L)
  set C1 := (2 * ∫ s, ‖y 1 s - x_star‖ ^ 2 ∂μ + 4 * η * V1 / (1 - r) ^ 2) / q
  set C2 := 4 * η * v_noise / ((1 - r) * (1 - q) * (1 - r ^ 3))
  set C0 := ∫ s, ‖y 0 s - x_star‖ ^ 2 ∂μ
  refine ⟨max 1 (max C0 (max C1 C2)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun k ↦ ?_⟩
  cases k with
  | zero =>
    rw [pow_zero]
    have hC0 : C0 ≤ max 1 (max C0 (max C1 C2)) :=
      (le_max_left C0 _).trans (le_max_right 1 _)
    have hC_pos : 0 ≤ max 1 (max C0 (max C1 C2)) := le_trans zero_le_one (le_max_left _ _)
    nlinarith
  | succ n =>
    have hna := nam_cor_iterate_sq_le_nonasymptotic hf hsmooth hstar hm hmL hδ0 hδ1 hσ
      hy0_meas hy1_meas hy0_mem hy1_mem hnoise hgc hx_step hy_step n
    have hC1 : C1 ≤ max 1 (max C0 (max C1 C2)) :=
      ((le_max_left C1 C2).trans (le_max_right C0 _)).trans (le_max_right 1 _)
    have hC2 : C2 ≤ max 1 (max C0 (max C1 C2)) :=
      ((le_max_right C1 C2).trans (le_max_right C0 _)).trans (le_max_right 1 _)
    have hq_pow : (2 * ∫ s, ‖y 1 s - x_star‖ ^ 2 ∂μ + 4 * η * V1 / (1 - r) ^ 2) * q ^ n =
        C1 * q ^ (n + 1) := by
      dsimp only [C1]; rw [pow_succ]; field_simp [hq0.ne']; ring
    have h1 := mul_le_mul_of_nonneg_right hC1 (pow_nonneg hq0.le (n + 1))
    have h2 := mul_le_mul_of_nonneg_right hC2 hσ
    dsimp only [η, q, r, V1, v_noise] at hna hq_pow h1 h2 ⊢
    linarith

/-- **Corollary 3.1 (`\label{cor:nam}`, All `0 < m ≤ L` with Standard First-Step Initialization)**:
when initialized from `y 0` via `x 0 = y 0` and `y 1 = y 0 - η • (g (y 0) + ε 0 (y 0))`, the
iterate bound `∃ C > 0, ∀ k : ℕ, ∫ ‖y k - x_star‖ ^ 2 ≤ C * (q ^ k + σ_sq)` holds for EVERY
`0 < m ≤ L` and EVERY `δ ∈ [0, 1)`, including the degenerate case `m = L, δ = 0` (`q = 0`). -/
theorem nam_cor_growth_rate_of_init_step [IsFiniteMeasure μ] {𝒢 : Filtration ℕ m0}
    {m L δ σ_sq : ℝ} {f : E → ℝ} {g : E → E} {x_star : E}
    {x y : ℕ → Ω → E} {ε : ℕ → E → Ω → E}
    (hf : StrongConvexOn univ m f) (hsmooth : HasLipschitzGrad L f g) (hstar : g x_star = 0)
    (hm : 0 < m) (hmL : m ≤ L) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hσ : 0 ≤ σ_sq)
    (hy0_meas : StronglyMeasurable[𝒢 0] (y 0)) (hy1_meas : StronglyMeasurable[𝒢 1] (y 1))
    (hy0_mem : MemLp (y 0) 2 μ) (hy1_mem : MemLp (y 1) 2 μ)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 x ε)
    (hgc : SatisfiesAdaptedGrowthCondition μ g x ε δ σ_sq)
    (hx0 : ∀ s, x 0 s = y 0 s)
    (hy1_init : ∀ s, y 1 s = y 0 s - ((1 - δ) / ((1 + δ) * L)) • (g (y 0 s) + ε 0 (y 0 s) s))
    (hx_step : ∀ k ≥ 1, ∀ s, x k s =
      namX (namBeta m ((1 - δ) / ((1 + δ) * L))) (y k s) (y (k - 1) s))
    (hy_step : ∀ k ≥ 1, ∀ s, y (k + 1) s =
      namYNext (namBeta m ((1 - δ) / ((1 + δ) * L))) ((1 - δ) / ((1 + δ) * L))
        (y k s) (y (k - 1) s) (g (x k s) + ε k (x k s) s)) :
    let q := 1 - Real.sqrt ((1 - δ) / ((1 + δ) * (L / m)))
    ∃ C > 0, ∀ k : ℕ, ∫ s, ‖y k s - x_star‖ ^ 2 ∂μ ≤ C * (q ^ k + σ_sq) := by
  intro q
  by_cases hlt : (1 - δ) * m < (1 + δ) * L
  · exact nam_cor_growth_rate hf hsmooth hstar hm hmL hδ0 hδ1 hσ hlt
      hy0_meas hy1_meas hy0_mem hy1_mem hnoise hgc hx_step hy_step
  · have hδ_zero : δ = 0 := by nlinarith
    have hm_eq_L : m = L := by nlinarith
    subst hδ_zero hm_eq_L
    have hq0 : q = 0 := by
      dsimp only [q]
      rw [div_self hm.ne', mul_one, sub_zero, add_zero, div_one, Real.sqrt_one, sub_self]
    have hg_eq : ∀ z : E, g z = m • (z - x_star) := fun z ↦ by
      have hnest := nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad hm hm hf hsmooth
        z x_star
      rw [hstar, sub_zero] at hnest
      have h2m : m + m = 2 * m := by ring
      have hsq : ‖g z - m • (z - x_star)‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hm.le, mul_pow, real_inner_smul_right]
        have hmul := mul_le_mul_of_nonneg_left hnest (by positivity : (0 : ℝ) ≤ 2 * m)
        rw [h2m] at hmul
        have hlhs : 2 * m * (m * m / (2 * m) * ‖z - x_star‖ ^ 2 + 1 / (2 * m) * ‖g z‖ ^ 2) =
            m ^ 2 * ‖z - x_star‖ ^ 2 + ‖g z‖ ^ 2 := by field_simp [hm.ne']
        linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
    have hy1_sub : ∀ s, y 1 s - x_star = -(m⁻¹ • ε 0 (x 0 s) s) := fun s ↦ by
      rw [hy1_init s, hx0 s, hg_eq (y 0 s)]
      have hη_eq : (1 - (0 : ℝ)) / ((1 + 0) * m) = m⁻¹ := by field_simp [hm.ne']; ring
      rw [hη_eq, smul_add, smul_smul, inv_mul_cancel₀ hm.ne', one_smul]
      abel
    have hy1_int_le : ∫ s, ‖y 1 s - x_star‖ ^ 2 ∂μ ≤ m⁻¹ ^ 2 * σ_sq := by
      have heq : (fun s ↦ ‖y 1 s - x_star‖ ^ 2) = fun s ↦ m⁻¹ ^ 2 * ‖ε 0 (x 0 s) s‖ ^ 2 := by
        ext s
        rw [hy1_sub s, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le), mul_pow]
      rw [heq, integral_const_mul]
      have hgc0 := (satisfiesAdaptedGrowthCondition_iff.mp hgc 0).2
      rw [zero_mul, zero_add] at hgc0
      exact mul_le_mul_of_nonneg_left hgc0 (sq_nonneg _)
    set η := (1 - (0 : ℝ)) / ((1 + 0) * m)
    set v_noise := (1 - (0 : ℝ)) / ((1 + 0) ^ 2 * m)
    set C0 := ∫ s, ‖y 0 s - x_star‖ ^ 2 ∂μ
    set C2 := max (m⁻¹ ^ 2) (4 * η * v_noise)
    refine ⟨max 1 (max C0 C2), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun k ↦ ?_⟩
    cases k with
    | zero =>
      rw [pow_zero]
      have hC0 : C0 ≤ max 1 (max C0 C2) := (le_max_left C0 C2).trans (le_max_right 1 _)
      have hC_nn : 0 ≤ max 1 (max C0 C2) := le_trans zero_le_one (le_max_left _ _)
      nlinarith
    | succ n =>
      cases n with
      | zero =>
        simp only [hq0, zero_add, pow_one]
        have hC2 : m⁻¹ ^ 2 ≤ max 1 (max C0 C2) :=
          ((le_max_left _ _).trans (le_max_right C0 C2)).trans (le_max_right 1 _)
        exact hy1_int_le.trans (mul_le_mul_of_nonneg_right hC2 hσ)
      | succ j =>
        have hna := nam_cor_iterate_sq_le_nonasymptotic hf hsmooth hstar hm le_rfl le_rfl
          zero_lt_one hσ hy0_meas hy1_meas hy0_mem hy1_mem hnoise hgc hx_step hy_step (j + 1)
        have hq_val : (1 - Real.sqrt ((1 - (0 : ℝ)) / ((1 + 0) * (m / m)))) = 0 := hq0
        dsimp only at hna
        rw [hq_val, zero_pow (Nat.succ_ne_zero j), Real.sqrt_zero] at hna
        norm_num at hna
        rw [hq0, zero_pow (Nat.succ_ne_zero (j + 1)), zero_add]
        have hC2 : 4 * η * v_noise ≤ max 1 (max C0 C2) :=
          ((le_max_right _ _).trans (le_max_right C0 C2)).trans (le_max_right 1 _)
        have hle := mul_le_mul_of_nonneg_right hC2 hσ
        dsimp only [η, v_noise] at hle
        norm_num at hle
        linarith

end StochasticNAM

/-! ### Section 5: Nontrivial Non-Vacuity Witness -/

section NAMWitness

private def namRadμ : @Measure Bool ⊤ :=
  (2⁻¹ : ℝ≥0∞) • (@Measure.dirac Bool ⊤ true + @Measure.dirac Bool ⊤ false)

private lemma namRad_prob : IsProbabilityMeasure namRadμ := by
  let : MeasurableSpace Bool := ⊤
  exact ⟨(by simp [namRadμ, ← two_mul] : namRadμ univ = 2 * 2⁻¹).trans
    (ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top)⟩

private lemma namRad_int {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (h : Bool → F) : ∫ b, h b ∂namRadμ = (2⁻¹ : ℝ) • (h true + h false) := by
  let : MeasurableSpace Bool := ⊤
  dsimp only [namRadμ]
  rw [integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac]
  simp

/-- Positive Hilbert-space non-vacuity witness for `Theorem 3.1` and `Corollary 3.1` on any
nontrivial real Hilbert space `E` with `δ = 1 / 4`, `m = 1`, `L = 4`, and nonzero Rademacher
gradient noise. -/
theorem exists_nontrivial_nam_cor_witness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E] :
    ∃ (μ : @Measure Bool ⊤) (_ : IsProbabilityMeasure μ) (𝒢 : Filtration ℕ ⊤)
      (f : E → ℝ) (g : E → E) (m L δ σ_sq : ℝ) (x y : ℕ → Bool → E) (ε : ℕ → E → Bool → E),
      StrongConvexOn univ m f ∧ HasLipschitzGrad L f g ∧ g 0 = 0 ∧
      0 < m ∧ m ≤ L ∧ 0 ≤ δ ∧ δ < 1 ∧ 0 ≤ σ_sq ∧ (1 - δ) * m < (1 + δ) * L ∧
      0 < ∫ b, ‖y 0 b‖ ^ 2 ∂μ ∧ 0 < ∫ b, ‖ε 1 (x 1 b) b‖ ^ 2 ∂μ ∧
      IsFilteredZeroMeanNoise μ 𝒢 x ε ∧ SatisfiesAdaptedGrowthCondition μ g x ε δ σ_sq ∧
      (∀ k ≥ 1, ∀ b, x k b = namX (namBeta m ((1 - δ) / ((1 + δ) * L))) (y k b) (y (k - 1) b)) ∧
      (∀ k ≥ 1, ∀ b, y (k + 1) b =
        namYNext (namBeta m ((1 - δ) / ((1 + δ) * L))) ((1 - δ) / ((1 + δ) * L))
          (y k b) (y (k - 1) b) (g (x k b) + ε k (x k b) b)) := by
  let : MeasurableSpace Bool := ⊤
  have := namRad_prob
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv₀)
  let 𝒢 : Filtration ℕ (⊤ : MeasurableSpace Bool) :=
    { seq := fun k ↦ if k ≤ 1 then ⊥ else ⊤
      mono' := fun i j hij ↦ by
        dsimp only; split_ifs <;> [exact le_rfl; exact bot_le; omega; exact le_rfl]
      le' := fun _ ↦ le_top }
  let m : ℝ := 1
  let L : ℝ := 4
  let δ : ℝ := 1 / 4
  let η : ℝ := (1 - δ) / ((1 + δ) * L)
  let β : ℝ := namBeta m η
  let ε : ℕ → E → Bool → E := fun k _ b ↦ if k = 1 then (if b then v₀ else -v₀) else 0
  let yPair : ℕ → Bool → E × E := Nat.rec (fun _ ↦ (v₀, v₀)) fun k p b ↦
    let yk := (p b).2
    let yp := (p b).1
    let xk := namX β yk yp
    (yk, namYNext β η yk yp (adaQuadRegGrad 1 0 xk + ε (k + 1) xk b))
  let y : ℕ → Bool → E := fun k b ↦ match k with
    | 0 => v₀
    | k' + 1 => (yPair k' b).2
  let x : ℕ → Bool → E := fun k b ↦ match k with
    | 0 => v₀
    | k' + 1 => namX β (y (k' + 1) b) (y k' b)
  have hy0 : ∀ b, y 0 b = v₀ := fun _ ↦ rfl
  have hy_prev_eq : ∀ k' b, (yPair k' b).1 = y k' b := fun k' b ↦ by
    cases k' with
    | zero => rfl
    | succ j => rfl
  have hx_step : ∀ k ≥ 1, ∀ b, x k b = namX β (y k b) (y (k - 1) b) := fun k hk b ↦ by
    cases k with
    | zero => omega
    | succ k' => rfl
  have hy_step : ∀ k ≥ 1, ∀ b,
      y (k + 1) b = namYNext β η (y k b) (y (k - 1) b)
        (adaQuadRegGrad 1 0 (x k b) + ε k (x k b) b) :=
    fun k hk b ↦ by
      cases k with
      | zero => omega
      | succ k' =>
        change (yPair (k' + 1) b).2 = _
        simp only [yPair, Nat.add_sub_cancel, hy_prev_eq]
        rfl
  have hnoise : IsFilteredZeroMeanNoise namRadμ 𝒢 x ε := fun k ↦ by
    have hm_x : StronglyMeasurable[𝒢 k] (x k) := by
      cases k with
      | zero =>
        rw [show 𝒢 0 = ⊥ from by simp [𝒢]]
        exact stronglyMeasurable_const
      | succ k' =>
        cases k' with
        | zero =>
          rw [show 𝒢 1 = ⊥ from by simp [𝒢]]
          exact (show x 1 = fun _ ↦ namX β v₀ v₀ from funext fun _ ↦ rfl) ▸
            stronglyMeasurable_const
        | succ j =>
          rw [show 𝒢 (j + 2) = ⊤ from by simp [𝒢]]
          exact @StronglyMeasurable.of_discrete Bool _ ⊤ _ _ _ _
    by_cases hk1 : k = 1
    · subst hk1
      refine ⟨hm_x, ?_, @MemLp.of_discrete Bool _ ⊤ 2 namRadμ _ _ _ _ _, ?_⟩
      · rw [show 𝒢 2 = ⊤ from by simp [𝒢]]
        exact @StronglyMeasurable.of_discrete Bool _ ⊤ _ _ _ _
      · rw [show (fun b ↦ ε 1 (x 1 b) b) = fun b ↦ if b then v₀ else -v₀ from by ext; simp [ε],
          show 𝒢 1 = ⊥ from by simp [𝒢], condExp_bot, namRad_int]
        simp
        rfl
    · have h0 : (fun b ↦ ε k (x k b) b) = 0 := by ext; simp [ε, hk1]
      refine ⟨hm_x, h0 ▸ stronglyMeasurable_zero, h0 ▸ MemLp.zero, ?_⟩
      rw [h0, condExp_zero]
  have hgc : SatisfiesAdaptedGrowthCondition namRadμ (adaQuadRegGrad 1 0) x ε δ (‖v₀‖ ^ 2) :=
    satisfiesAdaptedGrowthCondition_iff.mpr fun k ↦ by
      refine ⟨Integrable.of_finite, ?_⟩
      by_cases hk1 : k = 1
      · subst hk1
        rw [namRad_int]
        simp only [ε, ↓reduceIte, Bool.false_eq_true, norm_neg, smul_eq_mul]
        have hnn : 0 ≤ δ * ∫ b, ‖adaQuadRegGrad 1 0 (x 1 b)‖ ^ 2 ∂namRadμ :=
          mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
        have hhalf : (2⁻¹ : ℝ) * (‖v₀‖ ^ 2 + ‖v₀‖ ^ 2) = ‖v₀‖ ^ 2 := by ring
        rw [hhalf]
        linarith
      · have h0 : (fun b ↦ ‖ε k (x k b) b‖ ^ 2) = fun _ ↦ (0 : ℝ) := by ext; simp [ε, hk1]
        rw [h0, integral_zero]
        have hnn : 0 ≤ δ * ∫ b, ‖adaQuadRegGrad 1 0 (x k b)‖ ^ 2 ∂namRadμ :=
          mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
        linarith [hv_pos]
  refine ⟨namRadμ, namRad_prob, 𝒢, adaQuadReg 1 0, adaQuadRegGrad 1 0, m, L, δ, ‖v₀‖ ^ 2, x, y, ε,
    strongConvexOn_adaQuadReg 1 0, (hasLipschitzGrad_adaQuadReg zero_le_one 0).mono (by norm_num),
    by simp, by norm_num, by norm_num, by norm_num, by norm_num, sq_nonneg _, by norm_num, ?_, ?_,
    hnoise, hgc, hx_step, hy_step⟩
  · rw [namRad_int]; simp only [hy0, smul_eq_mul]; linarith
  · rw [namRad_int]; simp only [ε, ↓reduceIte, Bool.false_eq_true, norm_neg, smul_eq_mul]; linarith

end NAMWitness

end Papers.arxiv_2006_06782

end
