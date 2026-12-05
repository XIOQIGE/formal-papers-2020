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

public import Papers.arxiv_2006_06782.Dissipativity

/-!
# Robust Momentum Method: SNV Reparametrization and Parameter Positivity Window

Formalization of the Synthesized Nesterov Variant (SNV) and Robust Momentum Method (RMM) iterate
recursions, exact one-step and full-trajectory equivalence under the canonical momentum
reparametrization, and sharp positivity, monotonicity, and endpoint range theorems for the RMM
dissipation weights `rmmLambda` and `rmmNu`.

## Main declarations

* **SNV and RMM recursions**: `snvY`, `snvXNext`, `snvStep`, `rmmY`, `rmmZNext`, `rmmXNext`,
  `rmmStep`, `rmmStep_eq_snvStep`, `rmm_trajectory_iff_snv_trajectory`.
* **Parameter positivity window and `ν` range**: `rmm_positivity_window_chain`,
  `rmmLambda_pos_iff`, `rmmLambda_pos_iff_lt_sqrt`, `rmmLambda_nonneg_iff`, `rmmNu_pos_iff`,
  `rmmNu_nonneg_iff`, `rmmNu_pos_iff_one_sub_sqrt_lt`, `rmmNu_lt_one_iff`, `rmmNu_mono`,
  `rmmNu_one_sub_sqrt`, `rmmNu_one_sub_div`, `rmmNu_mem_Icc_on_window`.

## Source correspondence

Read against `main.tex` (arXiv:2006.06782v4):

* Section 3.1–3.2 (eqs. (3.1) and (3.12)):
  `snvY`, `snvXNext`, `snvStep`, `rmmY`, `rmmZNext`, `rmmXNext`, `rmmStep`, `rmmStep_eq_snvStep`,
  `rmm_trajectory_iff_snv_trajectory`.
* Section 3.2 (`Theorem 3.2` and `Corollary 3.2` parameter window):
  `rmm_positivity_window_chain`, `rmmLambda_pos_iff`, `rmmLambda_pos_iff_lt_sqrt`,
  `rmmLambda_nonneg_iff`, `rmmNu_pos_iff`, `rmmNu_nonneg_iff`, `rmmNu_pos_iff_one_sub_sqrt_lt`,
  `rmmNu_lt_one_iff`, `rmmNu_mono`, `rmmNu_one_sub_sqrt`, `rmmNu_one_sub_div`,
  `rmmNu_mem_Icc_on_window`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2006_06782

/-! ### Section 1: SNV ↔ RMM Reparametrization and Parameter Positivity Window -/

section Reparametrization

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Extrapolation point `y_k = x + β₂ • (x - x_prev)` of the Synthesized Nesterov Variant (SNV). -/
def snvY (β₂ : ℝ) (x x_prev : E) : E := x + β₂ • (x - x_prev)

theorem snvY_def (β₂ : ℝ) : snvY (E := E) β₂ = fun x x_prev ↦ x + β₂ • (x - x_prev) := rfl

@[simp, grind =]
theorem snvY_apply (β₂ : ℝ) (x x_prev : E) : snvY β₂ x x_prev = x + β₂ • (x - x_prev) := rfl

/-- Iterate update `x_{k+1} = x + β₁ • (x - x_prev) - η₁ • ω` of the Synthesized Nesterov Variant
(SNV) with oracle input `ω`. -/
def snvXNext (β₁ η₁ : ℝ) (x x_prev ω : E) : E := x + β₁ • (x - x_prev) - η₁ • ω

theorem snvXNext_def (β₁ η₁ : ℝ) :
    snvXNext (E := E) β₁ η₁ = fun x x_prev ω ↦ x + β₁ • (x - x_prev) - η₁ • ω := rfl

@[simp, grind =]
theorem snvXNext_apply (β₁ η₁ : ℝ) (x x_prev ω : E) :
    snvXNext β₁ η₁ x x_prev ω = x + β₁ • (x - x_prev) - η₁ • ω := rfl

/-- Bundled one-step map `(x_{k+1}, y_k)` of the Synthesized Nesterov Variant (SNV). -/
def snvStep (β₁ β₂ η₁ : ℝ) (x x_prev ω : E) : E × E :=
  (snvXNext β₁ η₁ x x_prev ω, snvY β₂ x x_prev)

theorem snvStep_def (β₁ β₂ η₁ : ℝ) :
    snvStep (E := E) β₁ β₂ η₁ = fun x x_prev ω ↦ (snvXNext β₁ η₁ x x_prev ω, snvY β₂ x x_prev) :=
  rfl

@[simp, grind =]
theorem snvStep_apply (β₁ β₂ η₁ : ℝ) (x x_prev ω : E) :
    snvStep β₁ β₂ η₁ x x_prev ω = (snvXNext β₁ η₁ x x_prev ω, snvY β₂ x x_prev) := rfl

/-- Extrapolation point `y_k = x + (β / η) • z` of the Robust Momentum Method (RMM). -/
def rmmY (β η : ℝ) (x z : E) : E := x + (β / η) • z

theorem rmmY_def (β η : ℝ) : rmmY (E := E) β η = fun x z ↦ x + (β / η) • z := rfl

@[simp, grind =]
theorem rmmY_apply (β η : ℝ) (x z : E) : rmmY β η x z = x + (β / η) • z := rfl

/-- Velocity update `z_{k+1} = β • z - (η / L) • ω` of the Robust Momentum Method (RMM). -/
def rmmZNext (β η L : ℝ) (z ω : E) : E := β • z - (η / L) • ω

theorem rmmZNext_def (β η L : ℝ) :
    rmmZNext (E := E) β η L = fun z ω ↦ β • z - (η / L) • ω := rfl

@[simp, grind =]
theorem rmmZNext_apply (β η L : ℝ) (z ω : E) :
    rmmZNext β η L z ω = β • z - (η / L) • ω := rfl

/-- Iterate update `x_{k+1} = x + z_{k+1}` of the Robust Momentum Method (RMM). -/
def rmmXNext (β η L : ℝ) (x z ω : E) : E := x + rmmZNext β η L z ω

theorem rmmXNext_def (β η L : ℝ) :
    rmmXNext (E := E) β η L = fun x z ω ↦ x + rmmZNext β η L z ω := rfl

@[simp, grind =]
theorem rmmXNext_apply (β η L : ℝ) (x z ω : E) :
    rmmXNext β η L x z ω = x + (β • z - (η / L) • ω) := rfl

/-- Bundled one-step map `(x_{k+1}, z_{k+1}, y_k)` of the Robust Momentum Method (RMM). -/
def rmmStep (β η L : ℝ) (x z ω : E) : E × E × E :=
  (rmmXNext β η L x z ω, rmmZNext β η L z ω, rmmY β η x z)

theorem rmmStep_def (β η L : ℝ) :
    rmmStep (E := E) β η L =
      fun x z ω ↦ (rmmXNext β η L x z ω, rmmZNext β η L z ω, rmmY β η x z) := rfl

@[simp, grind =]
theorem rmmStep_apply (β η L : ℝ) (x z ω : E) :
    rmmStep β η L x z ω = (rmmXNext β η L x z ω, rmmZNext β η L z ω, rmmY β η x z) := rfl

/-- One-step equivalence between RMM and SNV: under `z = x - x_prev`, `L * η₁ = η`, `β₁ = β`, and
`η * β₂ = β` with `η ≠ 0` and `L ≠ 0`, `rmmStep` produces the exact SNV `(x_{k+1}, y_k)` pair
together with `z_{k+1} = x_{k+1} - x`. -/
theorem rmmStep_eq_snvStep {β η L β₁ β₂ η₁ : ℝ} (hη : η ≠ 0) (hL : L ≠ 0)
    (hη₁ : L * η₁ = η) (hβ₁ : β₁ = β) (hβ₂ : η * β₂ = β) {x x_prev z ω : E}
    (hz : z = x - x_prev) :
    rmmStep β η L x z ω =
      (snvXNext β₁ η₁ x x_prev ω, snvXNext β₁ η₁ x x_prev ω - x, snvY β₂ x x_prev) := by
  have hη_div : η / L = η₁ := by rw [← hη₁, mul_div_cancel_left₀ η₁ hL]
  have hβ_div : β / η = β₂ := by rw [← hβ₂, mul_div_cancel_left₀ β₂ hη]
  rw [rmmStep_apply, rmmXNext_apply, rmmZNext_apply, rmmY_apply, snvXNext_apply, snvY_apply,
    hz, hη_div, hβ_div, hβ₁]
  exact Prod.ext (by abel) (Prod.ext (by abel) (by abel))

/-- Exact full-trajectory equivalence between RMM and SNV from initial state `(x 0, x_prev)` under
`L * η₁ = η`, `β₁ = β`, and `η * β₂ = β` (`η ≠ 0`, `L ≠ 0`). -/
theorem rmm_trajectory_iff_snv_trajectory {β η L β₁ β₂ η₁ : ℝ} (hη : η ≠ 0) (hL : L ≠ 0)
    (hη₁ : L * η₁ = η) (hβ₁ : β₁ = β) (hβ₂ : η * β₂ = β)
    (x_prev : E) (x z y ω : ℕ → E) :
    (z 0 = x 0 - x_prev ∧
      ∀ k, z (k + 1) = rmmZNext β η L (z k) (ω k) ∧
        x (k + 1) = x k + z (k + 1) ∧ y k = rmmY β η (x k) (z k)) ↔
    (∀ k,
      let x_km1 := match k with | 0 => x_prev | k' + 1 => x k'
      z k = x k - x_km1 ∧
        x (k + 1) = snvXNext β₁ η₁ (x k) x_km1 (ω k) ∧
        y k = snvY β₂ (x k) x_km1) := by
  have hη_div : η / L = η₁ := by rw [← hη₁, mul_div_cancel_left₀ η₁ hL]
  have hβ_div : β / η = β₂ := by rw [← hβ₂, mul_div_cancel_left₀ β₂ hη]
  constructor
  · rintro ⟨hz0, hstep⟩
    have hz_all : ∀ k, z k = x k - (match k with | 0 => x_prev | k' + 1 => x k') := by
      intro k
      cases k with
      | zero => exact hz0
      | succ k' => rw [(hstep k').2.1, add_sub_cancel_left]
    intro k
    refine ⟨hz_all k, ?_, ?_⟩
    · rw [(hstep k).2.1, (hstep k).1, rmmZNext_apply, snvXNext_apply, hz_all k, hη_div, hβ₁]
      abel
    · rw [(hstep k).2.2, rmmY_apply, snvY_apply, hz_all k, hβ_div]
  · intro hsnv
    refine ⟨(hsnv 0).1, fun k ↦ ?_⟩
    have hzk := (hsnv k).1
    have hzk1 : z (k + 1) = x (k + 1) - x k := (hsnv (k + 1)).1
    have hxk1 := (hsnv k).2.1
    have hyk := (hsnv k).2.2
    refine ⟨?_, ?_, ?_⟩
    · rw [hzk1, hxk1, snvXNext_apply, rmmZNext_apply, hzk, hη_div, hβ₁]; abel
    · rw [hzk1, add_sub_cancel]
    · rw [hyk, snvY_apply, rmmY_apply, hzk, hβ_div]

end Reparametrization

section PositivityWindow

/-- Fundamental ordering of the RMM parameter endpoints for `0 < θ`, `0 < m`, and `θ * m < L`:
`0 < 1 - √(θ * m / L) < 1 - θ * m / L < √(1 - θ * m / L) < 1`. -/
theorem rmm_positivity_window_chain {θ m L : ℝ} (hθ : 0 < θ) (hm : 0 < m) (hθmL : θ * m < L) :
    0 < 1 - Real.sqrt (θ * m / L) ∧
      1 - Real.sqrt (θ * m / L) < 1 - θ * m / L ∧
      1 - θ * m / L < Real.sqrt (1 - θ * m / L) ∧
      Real.sqrt (1 - θ * m / L) < 1 := by
  have hθm : 0 < θ * m := mul_pos hθ hm
  have hL : 0 < L := hθm.trans hθmL
  set x : ℝ := θ * m / L
  have hx0 : 0 < x := div_pos hθm hL
  have hx1 : x < 1 := (div_lt_one hL).2 hθmL
  have h1x0 : 0 < 1 - x := sub_pos.2 hx1
  have h1x1 : 1 - x < 1 := by linarith
  have hsqrt_x_lt_one : Real.sqrt x < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx0.le hx1
  have hx_lt_sqrt : x < Real.sqrt x := by
    have hsq : x ^ 2 < x := by nlinarith
    exact (Real.lt_sqrt hx0.le).2 hsq
  have h1x_lt_sqrt : 1 - x < Real.sqrt (1 - x) := by
    have hsq : (1 - x) ^ 2 < 1 - x := by nlinarith
    exact (Real.lt_sqrt h1x0.le).2 hsq
  have hsqrt_1x_lt_one : Real.sqrt (1 - x) < 1 := by
    conv_rhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt h1x0.le h1x1
  exact ⟨sub_pos.2 hsqrt_x_lt_one, by linarith, h1x_lt_sqrt, hsqrt_1x_lt_one⟩

/-- Exact factored form of `rmmLambda θ m L ρ` for `0 < θ`, `0 < m`, `0 < L`:
`rmmLambda θ m L ρ = (θ * m * L) * ((1 - θ * m / L) - ρ ^ 2) /
  (2 * ρ * (1 - ρ) * (1 - ρ ^ 2) ^ 2)`. -/
private lemma rmmLambda_eq_factored {θ m L ρ : ℝ} (hθ : 0 < θ) (hm : 0 < m) (hL : 0 < L) :
    rmmLambda θ m L ρ =
      (θ * m * L) * ((1 - θ * m / L) - ρ ^ 2) / (2 * ρ * (1 - ρ) * (1 - ρ ^ 2) ^ 2) := by
  rw [rmmLambda_apply]
  have hθ0 : θ ≠ 0 := hθ.ne'; have hm0 : m ≠ 0 := hm.ne'; have hL0 : L ≠ 0 := hL.ne'
  by_cases hd : 2 * ρ * (1 - ρ) * (1 - ρ ^ 2) ^ 2 = 0
  · rw [hd, div_zero, div_zero]
  · field_simp; ring

/-- Exact factored form of `rmmNu θ m L ρ` for `0 < θ`, `0 < m`, `0 < L`:
`rmmNu θ m L ρ = (L * (1 + ρ)) * (θ * m / L - (1 - ρ) ^ 2) / (2 * θ * m * ρ)`. -/
private lemma rmmNu_eq_factored {θ m L ρ : ℝ} (hθ : 0 < θ) (hm : 0 < m) (hL : 0 < L) :
    rmmNu θ m L ρ = (L * (1 + ρ)) * (θ * m / L - (1 - ρ) ^ 2) / (2 * θ * m * ρ) := by
  rw [rmmNu_apply]
  have hθ0 : θ ≠ 0 := hθ.ne'; have hm0 : m ≠ 0 := hm.ne'; have hL0 : L ≠ 0 := hL.ne'
  by_cases hρ : ρ = 0
  · simp [hρ]
  · field_simp; ring

/-- Exact factored form of `1 - rmmNu θ m L ρ` for `0 < θ`, `0 < m`, `0 < L`, and `ρ ≠ 0`:
`1 - rmmNu θ m L ρ = (L / (θ * m)) * ((1 - θ * m / L) - ρ ^ 2) * (1 - ρ) / (2 * ρ)`. -/
private lemma one_sub_rmmNu_eq_factored {θ m L ρ : ℝ} (hθ : 0 < θ) (hm : 0 < m) (hL : 0 < L)
    (hρ : ρ ≠ 0) :
    1 - rmmNu θ m L ρ = (L / (θ * m)) * ((1 - θ * m / L) - ρ ^ 2) * (1 - ρ) / (2 * ρ) := by
  rw [rmmNu_apply]
  have hθ0 : θ ≠ 0 := hθ.ne'; have hm0 : m ≠ 0 := hm.ne'; have hL0 : L ≠ 0 := hL.ne'
  field_simp; ring

/-- Strict positivity of `rmmLambda θ m L ρ` for `0 < θ`, `0 < m`, `0 < L`, and `0 < ρ < 1`:
`0 < rmmLambda θ m L ρ ↔ ρ ^ 2 < 1 - θ * m / L`. -/
theorem rmmLambda_pos_iff {θ m L ρ : ℝ} (hθ : 0 < θ) (hm : 0 < m) (hL : 0 < L)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    0 < rmmLambda θ m L ρ ↔ ρ ^ 2 < 1 - θ * m / L := by
  rw [rmmLambda_eq_factored hθ hm hL]
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ1
  have h1ρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hden : 0 < 2 * ρ * (1 - ρ) * (1 - ρ ^ 2) ^ 2 := by positivity
  have hcoef : 0 < θ * m * L := by positivity
  rw [div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_left hcoef, sub_pos]

/-- Square-root characterization of `0 < rmmLambda θ m L ρ` when `θ * m < L` and `0 < ρ < 1`:
`0 < rmmLambda θ m L ρ ↔ ρ < Real.sqrt (1 - θ * m / L)`. -/
theorem rmmLambda_pos_iff_lt_sqrt {θ m L ρ : ℝ} (hθ : 0 < θ) (hm : 0 < m) (hθmL : θ * m < L)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    0 < rmmLambda θ m L ρ ↔ ρ < Real.sqrt (1 - θ * m / L) := by
  have hL : 0 < L := (mul_pos hθ hm).trans hθmL
  rw [rmmLambda_pos_iff hθ hm hL hρ0 hρ1, Real.lt_sqrt hρ0.le]

/-- Nonnegativity of `rmmLambda θ m L ρ` for `0 < θ`, `0 < m`, `0 < L`, and `0 < ρ < 1`:
`0 ≤ rmmLambda θ m L ρ ↔ ρ ^ 2 ≤ 1 - θ * m / L`. -/
theorem rmmLambda_nonneg_iff {θ m L ρ : ℝ} (hθ : 0 < θ) (hm : 0 < m) (hL : 0 < L)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    0 ≤ rmmLambda θ m L ρ ↔ ρ ^ 2 ≤ 1 - θ * m / L := by
  rw [rmmLambda_eq_factored hθ hm hL]
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ1
  have h1ρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hden : 0 < 2 * ρ * (1 - ρ) * (1 - ρ ^ 2) ^ 2 := by positivity
  have hcoef : 0 < θ * m * L := by positivity
  rw [div_nonneg_iff]
  constructor
  · rintro (⟨hnum, _⟩ | ⟨_, hden_le⟩)
    · have hsub : 0 ≤ (1 - θ * m / L) - ρ ^ 2 := nonneg_of_mul_nonneg_right hnum hcoef
      linarith
    · linarith
  · intro hle
    exact Or.inl ⟨mul_nonneg hcoef.le (sub_nonneg.2 hle), hden.le⟩

/-- Strict positivity of `rmmNu θ m L ρ` for `0 < θ`, `0 < m`, `0 < L`, and `0 < ρ`:
`0 < rmmNu θ m L ρ ↔ (1 - ρ) ^ 2 < θ * m / L`. -/
theorem rmmNu_pos_iff {θ m L ρ : ℝ} (hθ : 0 < θ) (hm : 0 < m) (hL : 0 < L) (hρ0 : 0 < ρ) :
    0 < rmmNu θ m L ρ ↔ (1 - ρ) ^ 2 < θ * m / L := by
  rw [rmmNu_eq_factored hθ hm hL]
  have hden : 0 < 2 * θ * m * ρ := by positivity
  have hcoef : 0 < L * (1 + ρ) := by positivity
  rw [div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_left hcoef, sub_pos]

/-- Nonnegativity of `rmmNu θ m L ρ` for `0 < θ`, `0 < m`, `0 < L`, and `0 < ρ`:
`0 ≤ rmmNu θ m L ρ ↔ (1 - ρ) ^ 2 ≤ θ * m / L`. -/
theorem rmmNu_nonneg_iff {θ m L ρ : ℝ} (hθ : 0 < θ) (hm : 0 < m) (hL : 0 < L) (hρ0 : 0 < ρ) :
    0 ≤ rmmNu θ m L ρ ↔ (1 - ρ) ^ 2 ≤ θ * m / L := by
  rw [rmmNu_eq_factored hθ hm hL]
  have hden : 0 < 2 * θ * m * ρ := by positivity
  have hcoef : 0 < L * (1 + ρ) := by positivity
  rw [div_nonneg_iff]
  constructor
  · rintro (⟨hnum, _⟩ | ⟨_, hden_le⟩)
    · have hsub : 0 ≤ θ * m / L - (1 - ρ) ^ 2 := nonneg_of_mul_nonneg_right hnum hcoef
      linarith
    · linarith
  · intro hle
    exact Or.inl ⟨mul_nonneg hcoef.le (sub_nonneg.2 hle), hden.le⟩

/-- Square-root characterization of `0 < rmmNu θ m L ρ` for `0 < θ`, `0 < m`, `0 < L`, and
`0 < ρ < 1`: `0 < rmmNu θ m L ρ ↔ 1 - Real.sqrt (θ * m / L) < ρ`. -/
theorem rmmNu_pos_iff_one_sub_sqrt_lt {θ m L ρ : ℝ} (hθ : 0 < θ) (hm : 0 < m) (hL : 0 < L)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    0 < rmmNu θ m L ρ ↔ 1 - Real.sqrt (θ * m / L) < ρ := by
  rw [rmmNu_pos_iff hθ hm hL hρ0, ← Real.lt_sqrt (sub_pos.2 hρ1).le]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Upper-endpoint equivalence `rmmNu θ m L ρ < 1 ↔ 0 < rmmLambda θ m L ρ` for `0 < θ`, `0 < m`,
`0 < L`, and `0 < ρ < 1` (immediate from `rmmLambda_mul_eta_div_sq`). -/
theorem rmmNu_lt_one_iff {θ m L ρ : ℝ} (hθ : 0 < θ) (hm : 0 < m) (hL : 0 < L)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    rmmNu θ m L ρ < 1 ↔ 0 < rmmLambda θ m L ρ := by
  have hgain := rmmLambda_mul_eta_div_sq hθ hm hL hρ0 hρ1
  have hsq_pos : 0 < (rmmEta θ m L ρ / L) ^ 2 :=
    sq_pos_of_pos (div_pos (rmmEta_pos hθ hm hL hρ0 hρ1) hL)
  rw [← sub_pos, ← hgain, mul_pos_iff_of_pos_right hsq_pos]

/-- Monotonicity of `rmmNu θ m L` on `(0, √(1 - θ * m / L)]` when `0 < θ`, `0 < m`, `θ * m < L`. -/
theorem rmmNu_mono {θ m L ρ₁ ρ₂ : ℝ} (hθ : 0 < θ) (hm : 0 < m) (hθmL : θ * m < L)
    (hρ₁ : 0 < ρ₁) (h₁₂ : ρ₁ ≤ ρ₂) (hρ₂ : ρ₂ ^ 2 ≤ 1 - θ * m / L) :
    rmmNu θ m L ρ₁ ≤ rmmNu θ m L ρ₂ := by
  have hθm : 0 < θ * m := mul_pos hθ hm
  have hL : 0 < L := hθm.trans hθmL
  have hρ₂_pos : 0 < ρ₂ := hρ₁.trans_le h₁₂
  have hρ₂_lt_one : ρ₂ < 1 := by
    have hsq_lt : ρ₂ ^ 2 < 1 := hρ₂.trans_lt (by linarith [div_pos hθm hL])
    nlinarith
  have h1 := one_sub_rmmNu_eq_factored hθ hm hL hρ₁.ne'
  have h2 := one_sub_rmmNu_eq_factored hθ hm hL hρ₂_pos.ne'
  have ha : 0 ≤ (1 - θ * m / L) - ρ₂ ^ 2 := sub_nonneg.2 hρ₂
  have hab : (1 - θ * m / L) - ρ₂ ^ 2 ≤ (1 - θ * m / L) - ρ₁ ^ 2 := by nlinarith
  have hb : 0 ≤ (1 - ρ₂) / (2 * ρ₂) := by positivity
  have hbb : (1 - ρ₂) / (2 * ρ₂) ≤ (1 - ρ₁) / (2 * ρ₁) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hmul : ((1 - θ * m / L) - ρ₂ ^ 2) * ((1 - ρ₂) / (2 * ρ₂)) ≤
      ((1 - θ * m / L) - ρ₁ ^ 2) * ((1 - ρ₁) / (2 * ρ₁)) :=
    mul_le_mul hab hbb hb (ha.trans hab)
  have hscale := mul_le_mul_of_nonneg_left hmul (div_pos hL hθm).le
  have hr1 : (L / (θ * m)) * (((1 - θ * m / L) - ρ₁ ^ 2) * ((1 - ρ₁) / (2 * ρ₁))) =
      1 - rmmNu θ m L ρ₁ := by rw [h1]; ring
  have hr2 : (L / (θ * m)) * (((1 - θ * m / L) - ρ₂ ^ 2) * ((1 - ρ₂) / (2 * ρ₂))) =
      1 - rmmNu θ m L ρ₂ := by rw [h2]; ring
  linarith

/-- Left-endpoint evaluation `rmmNu θ m L (1 - √(θ * m / L)) = 0` for `0 < θ`, `0 < m`,
`θ * m < L`. -/
theorem rmmNu_one_sub_sqrt {θ m L : ℝ} (hθ : 0 < θ) (hm : 0 < m) (hθmL : θ * m < L) :
    rmmNu θ m L (1 - Real.sqrt (θ * m / L)) = 0 := by
  have hθm : 0 < θ * m := mul_pos hθ hm
  have hL : 0 < L := hθm.trans hθmL
  rw [rmmNu_eq_factored hθ hm hL]
  have hsub : 1 - (1 - Real.sqrt (θ * m / L)) = Real.sqrt (θ * m / L) := by ring
  rw [hsub, Real.sq_sqrt (div_pos hθm hL).le, sub_self, mul_zero, zero_div]

/-- Right-endpoint evaluation `rmmNu θ m L (1 - θ * m / L) = 1 - θ * m / (2 * L)` for `0 < θ`,
`0 < m`, `θ * m < L`. -/
theorem rmmNu_one_sub_div {θ m L : ℝ} (hθ : 0 < θ) (hm : 0 < m) (hθmL : θ * m < L) :
    rmmNu θ m L (1 - θ * m / L) = 1 - θ * m / (2 * L) := by
  have hθm : 0 < θ * m := mul_pos hθ hm
  have hL : 0 < L := hθm.trans hθmL
  have hρ0 : 1 - θ * m / L ≠ 0 := (sub_pos.2 ((div_lt_one hL).2 hθmL)).ne'
  rw [rmmNu_eq_factored hθ hm hL]
  have hθ0 : θ ≠ 0 := hθ.ne'; have hm0 : m ≠ 0 := hm.ne'; have hL0 : L ≠ 0 := hL.ne'
  field_simp; ring

/-- Sharp repaired range of `rmmNu θ m L ρ` on the canonical window
`1 - √(θ * m / L) ≤ ρ ≤ 1 - θ * m / L` (`0 < θ`, `0 < m`, `θ * m < L`):
`0 ≤ rmmNu θ m L ρ ∧ rmmNu θ m L ρ ≤ 1 - θ * m / (2 * L) ∧ 0 < rmmLambda θ m L ρ`. -/
theorem rmmNu_mem_Icc_on_window {θ m L ρ : ℝ} (hθ : 0 < θ) (hm : 0 < m) (hθmL : θ * m < L)
    (hlo : 1 - Real.sqrt (θ * m / L) ≤ ρ) (hhi : ρ ≤ 1 - θ * m / L) :
    0 ≤ rmmNu θ m L ρ ∧ rmmNu θ m L ρ ≤ 1 - θ * m / (2 * L) ∧ 0 < rmmLambda θ m L ρ := by
  obtain ⟨h0_lo, _, hhi_sqrt, hsqrt_one⟩ := rmm_positivity_window_chain hθ hm hθmL
  have hL : 0 < L := (mul_pos hθ hm).trans hθmL
  have hρ0 : 0 < ρ := h0_lo.trans_le hlo
  have hρ_sqrt : ρ < Real.sqrt (1 - θ * m / L) := hhi.trans_lt hhi_sqrt
  have hρ1 : ρ < 1 := hρ_sqrt.trans hsqrt_one
  have hlam : 0 < rmmLambda θ m L ρ := (rmmLambda_pos_iff_lt_sqrt hθ hm hθmL hρ0 hρ1).2 hρ_sqrt
  have hhi_sq : (1 - θ * m / L) ^ 2 ≤ 1 - θ * m / L := by
    have hpos : 0 < 1 - θ * m / L := hρ0.trans_le hhi
    have hlt1 : 1 - θ * m / L < 1 := by linarith [div_pos (mul_pos hθ hm) hL]
    nlinarith
  have hmono_lo := rmmNu_mono hθ hm hθmL h0_lo hlo ((rmmLambda_pos_iff hθ hm hL hρ0 hρ1).1 hlam).le
  have hmono_hi := rmmNu_mono hθ hm hθmL hρ0 hhi hhi_sq
  rw [rmmNu_one_sub_sqrt hθ hm hθmL] at hmono_lo
  rw [rmmNu_one_sub_div hθ hm hθmL] at hmono_hi
  exact ⟨hmono_lo, hmono_hi, hlam⟩

end PositivityWindow

end Papers.arxiv_2006_06782
end
