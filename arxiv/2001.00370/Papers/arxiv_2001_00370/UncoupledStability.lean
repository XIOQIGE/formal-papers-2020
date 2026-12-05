module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Miguel de Oliveira Vilaca, Bryan
   Gomez-Vargas, Sarvesh Kumar, Ricardo Ruiz-Baier, Nitesh Verma, "Stability analysis for a new
   model of multispecies convection-diffusion-reaction in poroelastic tissue", arXiv:2001.00370,
   https://arxiv.org/abs/2001.00370, DOI: https://doi.org/10.1016/j.apm.2020.04.014. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_00370.HomogeneousStability

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uncoupled (`γ = 0`) Stability, Affine Dominance, and Turing Threshold Criteria

Formalizes Section 2.3 (`z-for-arxiv.tex:503-568`) of `arXiv:2001.00370`:

1. **Uncoupled (`γ = 0`) real dispersion coefficients and polynomial**:
   `uncoupledCoeffA5`, …, `uncoupledCoeffA0`, `quadA0`, `uncoupledPolyP2`, and exact agreement
   with `dispersionEvalP2` at `γ = 0` (`uncoupledPolyP2_eval_eq`).
2. **Positivity of `A₅, A₄` and affine dominance of `A₁, A₂, A₃` over `A₀`**:
   exact positive-multiplier affine identities `uncoupledCoeffA1_eq_affine_A0`,
   `uncoupledCoeffA2_eq_affine_A0`, `uncoupledCoeffA3_eq_affine_A0`, proving that under `(2.2)`
   and `ρ > 0`, `A₀ ≥ 0` forces `A₁, A₂, A₃ > 0` (`uncoupled_coeff_pos_of_A0_nonneg`), and
   handling the quasistatic `ρ = 0` case (`uncoupledCoeffA3_rho_zero_pos`,
   `uncoupledCoeffA2_rho_zero_pos`, `uncoupledCoeffA1_rho_zero_pos_of_A0_nonneg`, plus the
   negative-intercept remark witness when `(2.2)` fails).
3. **Sharp `A₀ < 0` Turing criterion and `(2.9)` gap (`z-for-arxiv.tex:536-560`)**:
   `exists_kSq_pos_quadA0_neg_iff` and `exists_kSq_pos_uncoupledCoeffA0_neg_iff` characterize
   `∃ k² > 0, A₀(k²) < 0` iff `(2.8)` and `4 D₁ D₂ (β₂ + β₃)² < betaDC²`, prove necessity of
   `(2.8) ∧ (2.9)` (`cond28_and_cond29_necessary`), and refute sufficiency of `(2.8) ∧ (2.9)`
   even alongside `(2.2)` (`cond28_and_cond29_not_sufficient`).
4. **`β₁`-invariance and baseline witnesses**: `beta1_invariance_turing_threshold`,
   `baseline_turing_instability_witness` (`k² = 1000`, giving `A₀ < 0` and a positive real root),
   and `baseline_beta2_6319_pos_witness` (`β₂ = 0.6319` from `z-for-arxiv.tex:723`).

## Main declarations

* `uncoupledCoeffA5`, `uncoupledCoeffA4`, `uncoupledCoeffA3`, `uncoupledCoeffA2`,
  `uncoupledCoeffA1`, `quadA0`, `uncoupledCoeffA0`, `uncoupledPolyP2`, `uncoupledPolyP2_eval_eq`.
* `uncoupledCoeffA1_eq_affine_A0`, `uncoupledCoeffA2_eq_affine_A0`,
  `uncoupledCoeffA3_eq_affine_A0`, `uncoupled_coeff_pos_of_A0_nonneg`.
* `exists_kSq_pos_quadA0_neg_iff`, `exists_kSq_pos_uncoupledCoeffA0_neg_iff`,
  `cond28_and_cond29_necessary`, `cond28_and_cond29_not_sufficient`,
  `beta1_invariance_turing_threshold`.
* `baseline_turing_instability_witness`, `baseline_beta2_6319_pos_witness`.

## Source correspondence

- `z-for-arxiv.tex`, Section 2.3 (`eq:condUC1`, `eq:condUC2`,
  lines 503–568) and Section 2.5 (`β₂ = 0.6319`, line 723).

## Formalization Notes

- Inequality `(2.9)` (`z-for-arxiv.tex:540`) checks only whether `a₀'(k²)` has real roots (ratio
  `> 32/9`), which is necessary (`cond28_and_cond29_necessary`) but not sufficient
  (`cond28_and_cond29_not_sufficient`) for `a₀(k²) < 0` (which sharply requires ratio `> 4`).
-/

public section

noncomputable section

namespace Papers.arxiv_2001_00370

open Elasticity Polynomial

/-! ### 1. Uncoupled (`γ = 0`) Real Dispersion Polynomial and Coefficients -/

section UncoupledCoefficients

/-- Real uncoupled coefficient `A₅(k²) = ρ c₀`. -/
def uncoupledCoeffA5 (ρ c₀ : ℝ) : ℝ := ρ * c₀

/-- Definitional unfolding of `uncoupledCoeffA5`. -/
theorem uncoupledCoeffA5_def (ρ c₀ : ℝ) : uncoupledCoeffA5 ρ c₀ = ρ * c₀ := by rfl

/-- Real uncoupled coefficient `A₄(k²)`. -/
def uncoupledCoeffA4 (ρ c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq : ℝ) : ℝ :=
  ρ * (c₀ * (D₁ + D₂) + κ / η) * kSq - ρ * c₀ * β₁ * betaC β₂ β₃

/-- Definitional unfolding of `uncoupledCoeffA4`. -/
theorem uncoupledCoeffA4_def (ρ c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq : ℝ) :
    uncoupledCoeffA4 ρ c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq =
      ρ * (c₀ * (D₁ + D₂) + κ / η) * kSq - ρ * c₀ * β₁ * betaC β₂ β₃ := by rfl

/-- Real uncoupled coefficient `A₃(k²)` (`γ = 0`). -/
def uncoupledCoeffA3 (ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq : ℝ) : ℝ :=
  ρ * (κ / η * (D₁ + D₂) + c₀ * D₁ * D₂) * kSq ^ 2 +
    (c₀ * (2 * μ + lam) + α ^ 2 - ρ * c₀ * β₁ * betaDC D₁ D₂ β₂ β₃ -
      κ * ρ / η * β₁ * betaC β₂ β₃) * kSq +
    ρ * c₀ * β₁ ^ 2 * (β₂ + β₃) ^ 2

/-- Definitional unfolding of `uncoupledCoeffA3`. -/
theorem uncoupledCoeffA3_def (ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq : ℝ) :
    uncoupledCoeffA3 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq =
      ρ * (κ / η * (D₁ + D₂) + c₀ * D₁ * D₂) * kSq ^ 2 +
        (c₀ * (2 * μ + lam) + α ^ 2 - ρ * c₀ * β₁ * betaDC D₁ D₂ β₂ β₃ -
          κ * ρ / η * β₁ * betaC β₂ β₃) * kSq +
        ρ * c₀ * β₁ ^ 2 * (β₂ + β₃) ^ 2 := by rfl

/-- Real uncoupled coefficient `A₂(k²)` (`γ = 0`). -/
def uncoupledCoeffA2 (ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq : ℝ) : ℝ :=
  κ * ρ / η * D₁ * D₂ * kSq ^ 3 +
    ((c₀ * (2 * μ + lam) + α ^ 2) * (D₁ + D₂) + κ / η * (2 * μ + lam) -
      κ * ρ / η * β₁ * betaDC D₁ D₂ β₂ β₃) * kSq ^ 2 +
    (κ * ρ / η * β₁ ^ 2 * (β₂ + β₃) ^ 2 -
      (c₀ * (2 * μ + lam) + α ^ 2) * β₁ * betaC β₂ β₃) * kSq

/-- Definitional unfolding of `uncoupledCoeffA2`. -/
theorem uncoupledCoeffA2_def (ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq : ℝ) :
    uncoupledCoeffA2 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq =
      κ * ρ / η * D₁ * D₂ * kSq ^ 3 +
        ((c₀ * (2 * μ + lam) + α ^ 2) * (D₁ + D₂) + κ / η * (2 * μ + lam) -
          κ * ρ / η * β₁ * betaDC D₁ D₂ β₂ β₃) * kSq ^ 2 +
        (κ * ρ / η * β₁ ^ 2 * (β₂ + β₃) ^ 2 -
          (c₀ * (2 * μ + lam) + α ^ 2) * β₁ * betaC β₂ β₃) * kSq := by rfl

/-- Real uncoupled coefficient `A₁(k²)` (`γ = 0`). -/
def uncoupledCoeffA1 (μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq : ℝ) : ℝ :=
  (κ / η * (2 * μ + lam) * (D₁ + D₂) + (c₀ * (2 * μ + lam) + α ^ 2) * D₁ * D₂) * kSq ^ 3 -
    ((c₀ * (2 * μ + lam) + α ^ 2) * β₁ * betaDC D₁ D₂ β₂ β₃ +
      κ / η * (2 * μ + lam) * β₁ * betaC β₂ β₃) * kSq ^ 2 +
    (c₀ * (2 * μ + lam) + α ^ 2) * β₁ ^ 2 * (β₂ + β₃) ^ 2 * kSq

/-- Definitional unfolding of `uncoupledCoeffA1`. -/
theorem uncoupledCoeffA1_def (μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq : ℝ) :
    uncoupledCoeffA1 μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq =
      (κ / η * (2 * μ + lam) * (D₁ + D₂) +
          (c₀ * (2 * μ + lam) + α ^ 2) * D₁ * D₂) * kSq ^ 3 -
        ((c₀ * (2 * μ + lam) + α ^ 2) * β₁ * betaDC D₁ D₂ β₂ β₃ +
          κ / η * (2 * μ + lam) * β₁ * betaC β₂ β₃) * kSq ^ 2 +
        (c₀ * (2 * μ + lam) + α ^ 2) * β₁ ^ 2 * (β₂ + β₃) ^ 2 * kSq := by rfl

/-- Quadratic factor `D₁ D₂ (k²)² - β₁ betaDC k² + β₁² (β₂ + β₃)²` governing the sign of
`A₀(k²)`. -/
def quadA0 (D₁ D₂ β₁ β₂ β₃ kSq : ℝ) : ℝ :=
  D₁ * D₂ * kSq ^ 2 - β₁ * betaDC D₁ D₂ β₂ β₃ * kSq + β₁ ^ 2 * (β₂ + β₃) ^ 2

/-- Definitional unfolding of `quadA0`. -/
theorem quadA0_def (D₁ D₂ β₁ β₂ β₃ kSq : ℝ) :
    quadA0 D₁ D₂ β₁ β₂ β₃ kSq =
      D₁ * D₂ * kSq ^ 2 - β₁ * betaDC D₁ D₂ β₂ β₃ * kSq + β₁ ^ 2 * (β₂ + β₃) ^ 2 := by rfl

/-- Real uncoupled coefficient `A₀(k²) = (κ / η) (2 μ + λ) (k²)² quadA0`. -/
def uncoupledCoeffA0 (μ lam κ η D₁ D₂ β₁ β₂ β₃ kSq : ℝ) : ℝ :=
  κ / η * (2 * μ + lam) * kSq ^ 2 * quadA0 D₁ D₂ β₁ β₂ β₃ kSq

/-- Definitional unfolding of `uncoupledCoeffA0`. -/
theorem uncoupledCoeffA0_def (μ lam κ η D₁ D₂ β₁ β₂ β₃ kSq : ℝ) :
    uncoupledCoeffA0 μ lam κ η D₁ D₂ β₁ β₂ β₃ kSq =
      κ / η * (2 * μ + lam) * kSq ^ 2 * quadA0 D₁ D₂ β₁ β₂ β₃ kSq := by rfl

/-- Real uncoupled (`γ = 0`) fifth-order dispersion polynomial `P₂(φ; k²)`. -/
def uncoupledPolyP2 (ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq : ℝ) : ℝ[X] :=
  degree5Poly
    (uncoupledCoeffA5 ρ c₀)
    (uncoupledCoeffA4 ρ c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq)
    (uncoupledCoeffA3 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq)
    (uncoupledCoeffA2 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq)
    (uncoupledCoeffA1 μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq)
    (uncoupledCoeffA0 μ lam κ η D₁ D₂ β₁ β₂ β₃ kSq)

/-- Definitional unfolding of `uncoupledPolyP2`. -/
theorem uncoupledPolyP2_def (ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq : ℝ) :
    uncoupledPolyP2 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq =
      degree5Poly
        (uncoupledCoeffA5 ρ c₀)
        (uncoupledCoeffA4 ρ c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq)
        (uncoupledCoeffA3 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq)
        (uncoupledCoeffA2 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq)
        (uncoupledCoeffA1 μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq)
        (uncoupledCoeffA0 μ lam κ η D₁ D₂ β₁ β₂ β₃ kSq) := by rfl

/-- Complex evaluation of `uncoupledPolyP2` matches `dispersionEvalP2` at `γ = 0`. -/
theorem uncoupledPolyP2_eval_eq (ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ : ℝ)
    (θ₁ θ₂ : ℂ) (kSq : ℝ) (hatUK φ : ℂ) :
    aeval φ (uncoupledPolyP2 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq) =
      dispersionEvalP2 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ 0 θ₁ θ₂ kSq hatUK φ := by
  rw [uncoupledPolyP2_def, degree5Poly_def, dispersionEvalP2_def]
  simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, Complex.coe_algebraMap]
  rw [uncoupledCoeffA5_def, uncoupledCoeffA4_def, uncoupledCoeffA3_def, uncoupledCoeffA2_def,
    uncoupledCoeffA1_def, uncoupledCoeffA0_def, quadA0_def, coeffA5_def, coeffA4_def,
    coeffA3_def, coeffA2_def, coeffA1_def, coeffA0_def]
  push_cast
  ring

/-- At `ρ = 0`, `uncoupledPolyP2` reduces to the degree-3 quasistatic polynomial. -/
theorem uncoupledPolyP2_rho_zero (μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq : ℝ) :
    uncoupledPolyP2 0 μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq =
      degree3Poly
        (uncoupledCoeffA3 0 μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq)
        (uncoupledCoeffA2 0 μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq)
        (uncoupledCoeffA1 μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq)
        (uncoupledCoeffA0 μ lam κ η D₁ D₂ β₁ β₂ β₃ kSq) := by
  rw [uncoupledPolyP2_def, degree5Poly_def, degree3Poly_def, uncoupledCoeffA5_def,
    uncoupledCoeffA4_def]
  simp

end UncoupledCoefficients

/-! ### 2. Positivity of `A₅, A₄` and Affine Dominance of `A₁, A₂, A₃` over `A₀` -/

section AffineDominance

/-- Leading coefficient `A₅ > 0` whenever `ρ > 0` and `c₀ > 0`. -/
theorem uncoupledCoeffA5_pos {ρ c₀ : ℝ} (hρ : 0 < ρ) (hc₀ : 0 < c₀) :
    0 < uncoupledCoeffA5 ρ c₀ := by
  rw [uncoupledCoeffA5_def]
  exact mul_pos hρ hc₀

/-- Under homogeneous stability `(2.2)` and positive parameters, `A₄ > 0`
(`z-for-arxiv.tex:512`). -/
theorem uncoupledCoeffA4_pos {ρ c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq : ℝ}
    (hρ : 0 < ρ) (hc₀ : 0 < c₀) (hκ : 0 < κ) (hη : 0 < η)
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hβ₁ : 0 < β₁) (hbs : 0 < β₂ + β₃)
    (hk : 0 ≤ kSq) (hhom : β₃ - β₂ < (β₂ + β₃) ^ 3) :
    0 < uncoupledCoeffA4 ρ c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq := by
  rw [uncoupledCoeffA4_def]
  have h1 : 0 ≤ ρ * (c₀ * (D₁ + D₂) + κ / η) * kSq := by positivity
  have hneg : betaC β₂ β₃ < 0 := by
    rw [betaC_def]
    exact div_neg_of_neg_of_pos (by linarith) hbs
  have h2 : 0 < -(ρ * c₀ * β₁ * betaC β₂ β₃) := by nlinarith [mul_pos hρ (mul_pos hc₀ hβ₁)]
  linarith

/-- Exact affine identity expressing `A₁(k²)` as a positive-multiplier function of `A₀(k²)` plus
a term linear in `(D₁ + D₂) k² - β₁ betaC`. -/
theorem uncoupledCoeffA1_eq_affine_A0 {μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq : ℝ}
    (hκ : κ ≠ 0) (hη : η ≠ 0) (hL : 2 * μ + lam ≠ 0) (hk : kSq ≠ 0) :
    uncoupledCoeffA1 μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq =
      ((c₀ * (2 * μ + lam) + α ^ 2) / (κ / η * (2 * μ + lam) * kSq)) *
        uncoupledCoeffA0 μ lam κ η D₁ D₂ β₁ β₂ β₃ kSq +
      κ / η * (2 * μ + lam) * kSq ^ 2 * ((D₁ + D₂) * kSq - β₁ * betaC β₂ β₃) := by
  rw [uncoupledCoeffA1_def, uncoupledCoeffA0_def, quadA0_def]
  field_simp [hκ, hη, hL, hk]
  ring

/-- Exact affine identity expressing `A₂(k²)` in terms of `A₀(k²)`. -/
theorem uncoupledCoeffA2_eq_affine_A0 {ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq : ℝ}
    (hL : 2 * μ + lam ≠ 0) (hη : η ≠ 0) (hk : kSq ≠ 0) :
    uncoupledCoeffA2 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq =
      (ρ / ((2 * μ + lam) * kSq)) * uncoupledCoeffA0 μ lam κ η D₁ D₂ β₁ β₂ β₃ kSq +
      (c₀ * (2 * μ + lam) + α ^ 2) * kSq * ((D₁ + D₂) * kSq - β₁ * betaC β₂ β₃) +
      κ / η * (2 * μ + lam) * kSq ^ 2 := by
  rw [uncoupledCoeffA2_def, uncoupledCoeffA0_def, quadA0_def]
  field_simp [hL, hη, hk]
  ring

/-- Exact affine identity expressing `A₃(k²)` in terms of `A₀(k²)`. -/
theorem uncoupledCoeffA3_eq_affine_A0 {ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq : ℝ}
    (hκ : κ ≠ 0) (hη : η ≠ 0) (hL : 2 * μ + lam ≠ 0) (hk : kSq ≠ 0) :
    uncoupledCoeffA3 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq =
      (ρ * c₀ * η / (κ * (2 * μ + lam) * kSq ^ 2)) *
        uncoupledCoeffA0 μ lam κ η D₁ D₂ β₁ β₂ β₃ kSq +
      ρ * (κ / η) * kSq * ((D₁ + D₂) * kSq - β₁ * betaC β₂ β₃) +
      (c₀ * (2 * μ + lam) + α ^ 2) * kSq := by
  rw [uncoupledCoeffA3_def, uncoupledCoeffA0_def, quadA0_def]
  field_simp [hκ, hη, hL, hk]
  ring

/-- Under homogeneous stability `(2.2)` and positive physical parameters (`ρ > 0`, `k² > 0`),
`0 ≤ A₀(k²)` forces `0 < A₁(k²), 0 < A₂(k²), 0 < A₃(k²)` (`z-for-arxiv.tex:515-516`). -/
theorem uncoupled_coeff_pos_of_A0_nonneg {ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq : ℝ}
    (hρ : 0 < ρ) (hL : 0 < 2 * μ + lam) (hc₀ : 0 < c₀) (hκ : 0 < κ) (hη : 0 < η)
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hβ₁ : 0 < β₁) (hbs : 0 < β₂ + β₃) (hk : 0 < kSq)
    (hhom : β₃ - β₂ < (β₂ + β₃) ^ 3)
    (hA0 : 0 ≤ uncoupledCoeffA0 μ lam κ η D₁ D₂ β₁ β₂ β₃ kSq) :
    0 < uncoupledCoeffA1 μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq ∧
      0 < uncoupledCoeffA2 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq ∧
      0 < uncoupledCoeffA3 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq := by
  have hbetaC_neg : betaC β₂ β₃ < 0 := by
    rw [betaC_def]
    exact div_neg_of_neg_of_pos (by linarith) hbs
  have hlin : 0 < (D₁ + D₂) * kSq - β₁ * betaC β₂ β₃ := by
    have hpos1 : 0 < (D₁ + D₂) * kSq := mul_pos (add_pos hD₁ hD₂) hk
    have hpos2 : 0 < -(β₁ * betaC β₂ β₃) := by nlinarith
    linarith
  have hM : 0 < c₀ * (2 * μ + lam) + α ^ 2 := by positivity
  rw [uncoupledCoeffA1_eq_affine_A0 hκ.ne' hη.ne' hL.ne' hk.ne',
    uncoupledCoeffA2_eq_affine_A0 hL.ne' hη.ne' hk.ne',
    uncoupledCoeffA3_eq_affine_A0 hκ.ne' hη.ne' hL.ne' hk.ne']
  have ht1 : 0 ≤ ((c₀ * (2 * μ + lam) + α ^ 2) / (κ / η * (2 * μ + lam) * kSq)) *
      uncoupledCoeffA0 μ lam κ η D₁ D₂ β₁ β₂ β₃ kSq := by positivity
  have hr1 : 0 < κ / η * (2 * μ + lam) * kSq ^ 2 * ((D₁ + D₂) * kSq - β₁ * betaC β₂ β₃) := by
    positivity
  have ht2 : 0 ≤ (ρ / ((2 * μ + lam) * kSq)) *
      uncoupledCoeffA0 μ lam κ η D₁ D₂ β₁ β₂ β₃ kSq := by positivity
  have hr2 : 0 < (c₀ * (2 * μ + lam) + α ^ 2) * kSq * ((D₁ + D₂) * kSq - β₁ * betaC β₂ β₃) := by
    positivity
  have hkL : 0 < κ / η * (2 * μ + lam) * kSq ^ 2 := by positivity
  have ht3 : 0 ≤ (ρ * c₀ * η / (κ * (2 * μ + lam) * kSq ^ 2)) *
      uncoupledCoeffA0 μ lam κ η D₁ D₂ β₁ β₂ β₃ kSq := by positivity
  have hr3 : 0 < ρ * (κ / η) * kSq * ((D₁ + D₂) * kSq - β₁ * betaC β₂ β₃) := by positivity
  have hMk : 0 < (c₀ * (2 * μ + lam) + α ^ 2) * kSq := mul_pos hM hk
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Contrapositive dominance: under `(2.2)` and positive parameters, violating `0 < A_i` for any
`i ∈ {1, 2, 3}` forces `A₀(k²) < 0`. -/
theorem uncoupled_A0_neg_of_coeff_nonpos {ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq : ℝ}
    (hρ : 0 < ρ) (hL : 0 < 2 * μ + lam) (hc₀ : 0 < c₀) (hκ : 0 < κ) (hη : 0 < η)
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hβ₁ : 0 < β₁) (hbs : 0 < β₂ + β₃) (hk : 0 < kSq)
    (hhom : β₃ - β₂ < (β₂ + β₃) ^ 3)
    (hbad : uncoupledCoeffA1 μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq ≤ 0 ∨
      uncoupledCoeffA2 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq ≤ 0 ∨
      uncoupledCoeffA3 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq ≤ 0) :
    uncoupledCoeffA0 μ lam κ η D₁ D₂ β₁ β₂ β₃ kSq < 0 := by
  by_contra hA0
  push Not at hA0
  have hpos := @uncoupled_coeff_pos_of_A0_nonneg ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq
    hρ hL hc₀ hκ hη hD₁ hD₂ hβ₁ hbs hk hhom hA0
  rcases hbad with h1 | h2 | h3 <;> linarith

/-- When `ρ = 0`, `A₃(k²) > 0` unconditionally for all positive parameters
(`z-for-arxiv.tex:532`). -/
theorem uncoupledCoeffA3_rho_zero_pos {μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq : ℝ}
    (hL : 0 < 2 * μ + lam) (hc₀ : 0 < c₀) (hk : 0 < kSq) :
    0 < uncoupledCoeffA3 0 μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq := by
  have hid : uncoupledCoeffA3 0 μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq =
      (c₀ * (2 * μ + lam) + α ^ 2) * kSq := by
    rw [uncoupledCoeffA3_def]; ring
  rw [hid]
  have hM : 0 < c₀ * (2 * μ + lam) + α ^ 2 := by
    have h1 : 0 < c₀ * (2 * μ + lam) := mul_pos hc₀ hL
    positivity
  exact mul_pos hM hk

/-- When `ρ = 0`, `A₂(k²) > 0` under `(2.2)` and positive parameters (`z-for-arxiv.tex:524`). -/
theorem uncoupledCoeffA2_rho_zero_pos {μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq : ℝ}
    (hL : 0 < 2 * μ + lam) (hc₀ : 0 < c₀) (hκ : 0 < κ) (hη : 0 < η)
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hβ₁ : 0 < β₁) (hbs : 0 < β₂ + β₃) (hk : 0 < kSq)
    (hhom : β₃ - β₂ < (β₂ + β₃) ^ 3) :
    0 < uncoupledCoeffA2 0 μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq := by
  rw [uncoupledCoeffA2_eq_affine_A0 hL.ne' hη.ne' hk.ne', uncoupledCoeffA0_def]
  have hbetaC_neg : betaC β₂ β₃ < 0 := by
    rw [betaC_def]
    exact div_neg_of_neg_of_pos (by linarith) hbs
  have hM : 0 < c₀ * (2 * μ + lam) + α ^ 2 := by positivity
  have hlin : 0 < (D₁ + D₂) * kSq - β₁ * betaC β₂ β₃ := by
    have h1 : 0 < (D₁ + D₂) * kSq := mul_pos (add_pos hD₁ hD₂) hk
    have h2 : 0 < -(β₁ * betaC β₂ β₃) := by nlinarith
    linarith
  have ht1 : 0 < (c₀ * (2 * μ + lam) + α ^ 2) * kSq * ((D₁ + D₂) * kSq - β₁ * betaC β₂ β₃) := by
    positivity
  have ht2 : 0 < κ / η * (2 * μ + lam) * kSq ^ 2 := by positivity
  simp only [zero_div, zero_mul, zero_add]
  linarith

/-- At `ρ = 0`, `A₀ ≥ 0` implies `A₁ > 0` whenever `(2.2)` holds (`z-for-arxiv.tex:524`). -/
theorem uncoupledCoeffA1_rho_zero_pos_of_A0_nonneg {μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq : ℝ}
    (hL : 0 < 2 * μ + lam) (hc₀ : 0 < c₀) (hκ : 0 < κ) (hη : 0 < η)
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hβ₁ : 0 < β₁) (hbs : 0 < β₂ + β₃) (hk : 0 < kSq)
    (hhom : β₃ - β₂ < (β₂ + β₃) ^ 3)
    (hA0 : 0 ≤ uncoupledCoeffA0 μ lam κ η D₁ D₂ β₁ β₂ β₃ kSq) :
    0 < uncoupledCoeffA1 μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq := by
  have hbetaC_neg : betaC β₂ β₃ < 0 := by
    rw [betaC_def]
    exact div_neg_of_neg_of_pos (by linarith) hbs
  have hlin : 0 < (D₁ + D₂) * kSq - β₁ * betaC β₂ β₃ := by
    have h1 : 0 < (D₁ + D₂) * kSq := mul_pos (add_pos hD₁ hD₂) hk
    have h2 : 0 < -(β₁ * betaC β₂ β₃) := by nlinarith
    linarith
  rw [uncoupledCoeffA1_eq_affine_A0 hκ.ne' hη.ne' hL.ne' hk.ne']
  have ht1 : 0 ≤ ((c₀ * (2 * μ + lam) + α ^ 2) / (κ / η * (2 * μ + lam) * kSq)) *
      uncoupledCoeffA0 μ lam κ η D₁ D₂ β₁ β₂ β₃ kSq := by positivity
  have hr1 : 0 < κ / η * (2 * μ + lam) * kSq ^ 2 * ((D₁ + D₂) * kSq - β₁ * betaC β₂ β₃) := by
    positivity
  linarith

/-- Without `(2.2)`, the affine intercept of `A₁` at `ρ = 0` (`z-for-arxiv.tex:524`) can indeed be
strictly negative even while `A₀ > 0`. -/
theorem uncoupledCoeffA1_rho_zero_affine_neg_witness :
    let D₁ : ℝ := 1
    let D₂ : ℝ := 1
    let β₁ : ℝ := 10
    let β₂ : ℝ := 1 / 100
    let β₃ : ℝ := 1 / 2
    let kSq : ℝ := 1
    0 < uncoupledCoeffA0 1 1 1 1 D₁ D₂ β₁ β₂ β₃ kSq ∧
      (D₁ + D₂) * kSq - β₁ * betaC β₂ β₃ < 0 := by
  intro D₁ D₂ β₁ β₂ β₃ kSq
  rw [uncoupledCoeffA0_def, quadA0_def, betaDC_def, betaC_def]
  norm_num [D₁, D₂, β₁, β₂, β₃, kSq]

end AffineDominance

/-! ### 3. Sharp `A₀ < 0` Criterion, `(2.9)` Gap, and `β₁`-Invariance -/

section TuringThreshold

/-- Sharp necessary and sufficient criterion for `quadA0(k²) < 0` at some `k² > 0`. -/
theorem exists_kSq_pos_quadA0_neg_iff {D₁ D₂ β₁ β₂ β₃ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hβ₁ : 0 < β₁) (hbs : 0 < β₂ + β₃) :
    (∃ kSq : ℝ, 0 < kSq ∧ quadA0 D₁ D₂ β₁ β₂ β₃ kSq < 0) ↔
      0 < D₂ * (β₃ - β₂) - D₁ * (β₂ + β₃) ^ 3 ∧
      4 * D₁ * D₂ * (β₂ + β₃) ^ 2 < (betaDC D₁ D₂ β₂ β₃) ^ 2 := by
  set a : ℝ := D₁ * D₂
  set b : ℝ := β₁ * betaDC D₁ D₂ β₂ β₃
  set c : ℝ := β₁ ^ 2 * (β₂ + β₃) ^ 2
  have ha : 0 < a := mul_pos hD₁ hD₂
  have hc : 0 < c := by dsimp [c]; positivity
  have hb_iff : 0 < b ↔ 0 < D₂ * (β₃ - β₂) - D₁ * (β₂ + β₃) ^ 3 := by
    dsimp [b]; rw [betaDC_def]
    have hid : β₁ * ((D₂ * (β₃ - β₂) - D₁ * (β₂ + β₃) ^ 3) / (β₂ + β₃)) =
        β₁ * (D₂ * (β₃ - β₂) - D₁ * (β₂ + β₃) ^ 3) / (β₂ + β₃) := by ring
    rw [hid, div_pos_iff_of_pos_right hbs, mul_pos_iff_of_pos_left hβ₁]
  have hdisc_iff : 4 * a * c < b ^ 2 ↔
      4 * D₁ * D₂ * (β₂ + β₃) ^ 2 < (betaDC D₁ D₂ β₂ β₃) ^ 2 := by
    have hid : b ^ 2 - 4 * a * c =
        β₁ ^ 2 * ((betaDC D₁ D₂ β₂ β₃) ^ 2 - 4 * D₁ * D₂ * (β₂ + β₃) ^ 2) := by
      dsimp [a, b, c]; ring
    have hβ1_sq : 0 < β₁ ^ 2 := sq_pos_of_pos hβ₁
    constructor <;> intro h
    · have hpos : 0 < β₁ ^ 2 * ((betaDC D₁ D₂ β₂ β₃) ^ 2 - 4 * D₁ * D₂ * (β₂ + β₃) ^ 2) := by
        linarith [hid]
      have hpos' := pos_of_mul_pos_right hpos hβ1_sq.le
      linarith
    · have hpos : 0 < β₁ ^ 2 * ((betaDC D₁ D₂ β₂ β₃) ^ 2 - 4 * D₁ * D₂ * (β₂ + β₃) ^ 2) :=
        mul_pos hβ1_sq (by linarith)
      linarith [hid]
  rw [← hb_iff, ← hdisc_iff]
  constructor
  · rintro ⟨kSq, hk, hneg⟩
    rw [quadA0_def] at hneg
    have hk_sq : 0 < a * kSq ^ 2 := by positivity
    have hbk : 0 < b * kSq := by change a * kSq ^ 2 - b * kSq + c < 0 at hneg; linarith
    have hb : 0 < b := pos_of_mul_pos_left hbk hk.le
    have hcomp : (2 * a * kSq - b) ^ 2 - (b ^ 2 - 4 * a * c) =
        4 * a * (a * kSq ^ 2 - b * kSq + c) := by ring
    have hprod_neg : 4 * a * (a * kSq ^ 2 - b * kSq + c) < 0 := by nlinarith
    have hsq : 0 ≤ (2 * a * kSq - b) ^ 2 := sq_nonneg _
    exact ⟨hb, by linarith⟩
  · rintro ⟨hb, hdisc⟩
    refine ⟨b / (2 * a), div_pos hb (by linarith), ?_⟩
    rw [quadA0_def]
    have hcomp : 4 * a * (a * (b / (2 * a)) ^ 2 - b * (b / (2 * a)) + c) =
        4 * a * c - b ^ 2 := by
      field_simp [ha.ne']; ring
    have hneg4 : 4 * a * (a * (b / (2 * a)) ^ 2 - b * (b / (2 * a)) + c) < 0 := by linarith
    exact neg_of_mul_neg_right hneg4 (by linarith)

/-- Sharp necessary and sufficient criterion for `A₀(k²) < 0` at some `k² > 0`. -/
theorem exists_kSq_pos_uncoupledCoeffA0_neg_iff {μ lam κ η D₁ D₂ β₁ β₂ β₃ : ℝ}
    (hL : 0 < 2 * μ + lam) (hκ : 0 < κ) (hη : 0 < η)
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hβ₁ : 0 < β₁) (hbs : 0 < β₂ + β₃) :
    (∃ kSq : ℝ, 0 < kSq ∧ uncoupledCoeffA0 μ lam κ η D₁ D₂ β₁ β₂ β₃ kSq < 0) ↔
      0 < D₂ * (β₃ - β₂) - D₁ * (β₂ + β₃) ^ 3 ∧
      4 * D₁ * D₂ * (β₂ + β₃) ^ 2 < (betaDC D₁ D₂ β₂ β₃) ^ 2 := by
  rw [← exists_kSq_pos_quadA0_neg_iff hD₁ hD₂ hβ₁ hbs]
  refine exists_congr fun kSq ↦ and_congr_right fun hk ↦ ?_
  rw [uncoupledCoeffA0_def]
  have hfac : 0 < κ / η * (2 * μ + lam) * kSq ^ 2 := by positivity
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hfac h⟩

/-- Existence of `k² > 0` with `A₀(k²) < 0` implies both `(2.8)` (`eq:condUC1`) and `(2.9)`
(`eq:condUC2`) from `z-for-arxiv.tex:538-540`. -/
theorem cond28_and_cond29_necessary {μ lam κ η D₁ D₂ β₁ β₂ β₃ : ℝ}
    (hL : 0 < 2 * μ + lam) (hκ : 0 < κ) (hη : 0 < η)
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hβ₁ : 0 < β₁) (hbs : 0 < β₂ + β₃)
    (hA0 : ∃ kSq : ℝ, 0 < kSq ∧ uncoupledCoeffA0 μ lam κ η D₁ D₂ β₁ β₂ β₃ kSq < 0) :
    let B : ℝ := β₁ * betaDC D₁ D₂ β₂ β₃
    let E : ℝ := β₁ ^ 2 * (β₂ + β₃) ^ 2
    0 < D₂ * (β₃ - β₂) - D₁ * (β₂ + β₃) ^ 3 ∧
      0 < 36 * B ^ 2 * E ^ 2 - 128 * D₁ * D₂ * E ^ 3 := by
  intro B E
  obtain ⟨h28, hsharp⟩ :=
    (exists_kSq_pos_uncoupledCoeffA0_neg_iff hL hκ hη hD₁ hD₂ hβ₁ hbs).mp hA0
  refine ⟨h28, ?_⟩
  have hE : 0 < E := by dsimp [E]; positivity
  have hB : 4 * D₁ * D₂ * E < B ^ 2 := by
    dsimp [B, E]
    have hmul : 4 * D₁ * D₂ * (β₁ ^ 2 * (β₂ + β₃) ^ 2) <
        β₁ ^ 2 * (betaDC D₁ D₂ β₂ β₃) ^ 2 := by
      have hid1 : 4 * D₁ * D₂ * (β₁ ^ 2 * (β₂ + β₃) ^ 2) =
          β₁ ^ 2 * (4 * D₁ * D₂ * (β₂ + β₃) ^ 2) := by ring
      rw [hid1]
      exact mul_lt_mul_of_pos_left hsharp (sq_pos_of_pos hβ₁)
    linarith
  have hfac : 36 * B ^ 2 * E ^ 2 - 128 * D₁ * D₂ * E ^ 3 =
      4 * E ^ 2 * (9 * B ^ 2 - 32 * D₁ * D₂ * E) := by ring
  rw [hfac]
  have hD : 0 < D₁ * D₂ * E := by positivity
  have hgt : 0 < 9 * B ^ 2 - 32 * D₁ * D₂ * E := by linarith
  positivity

/-- **Section 2.3 `(2.9)` gap (`z-for-arxiv.tex:539-540, 552`)**:
parameters `D₁ = 1, D₂ = 19, β₁ = 1, β₂ = 1/4, β₃ = 3/4` (with baseline `ρ, μ, lam, α, c₀, κ, η`)
satisfy positivity, homogeneous stability `(2.2)`, `(2.8)`, AND `(2.9)`, yet `A₀(k²) ≥ 0` for
all `k² ≥ 0` (and `A₀(k²) > 0` for all `k² > 0`). -/
theorem cond28_and_cond29_not_sufficient :
    let μ := shearModulus baselineE baselineNu
    let lam := lameFirstParam baselineE baselineNu
    let D₁ : ℝ := 1
    let D₂ : ℝ := 19
    let β₁ : ℝ := 1
    let β₂ : ℝ := 1 / 4
    let β₃ : ℝ := 3 / 4
    let B : ℝ := β₁ * betaDC D₁ D₂ β₂ β₃
    let E : ℝ := β₁ ^ 2 * (β₂ + β₃) ^ 2
    β₃ - β₂ < (β₂ + β₃) ^ 3 ∧
      0 < D₂ * (β₃ - β₂) - D₁ * (β₂ + β₃) ^ 3 ∧
      0 < 36 * B ^ 2 * E ^ 2 - 128 * D₁ * D₂ * E ^ 3 ∧
      (∀ kSq : ℝ, 0 ≤ kSq →
        0 ≤ uncoupledCoeffA0 μ lam baselineKappa baselineEta D₁ D₂ β₁ β₂ β₃ kSq) ∧
      (∀ kSq : ℝ, 0 < kSq →
        0 < uncoupledCoeffA0 μ lam baselineKappa baselineEta D₁ D₂ β₁ β₂ β₃ kSq) := by
  intro μ lam D₁ D₂ β₁ β₂ β₃ B E
  have hμ : 0 < μ := baseline_parameters_pos.2.2.2.2.2.1
  have hlam : 0 < lam := baseline_parameters_pos.2.2.2.2.2.2.1
  have hκ : 0 < baselineKappa := baseline_parameters_pos.2.2.2.2.2.2.2.2.2.1
  have hη : 0 < baselineEta := baseline_parameters_pos.2.2.2.2.2.2.2.2.2.2.2.1
  have hL : 0 < 2 * μ + lam := by linarith
  have hquad_pos : ∀ kSq : ℝ, 0 < quadA0 D₁ D₂ β₁ β₂ β₃ kSq := fun kSq ↦ by
    rw [quadA0_def, betaDC_def]
    have hsq : (19 * kSq - 17 / 4) ^ 2 / 19 + 15 / 304 =
        D₁ * D₂ * kSq ^ 2 - β₁ * ((D₂ * (β₃ - β₂) - D₁ * (β₂ + β₃) ^ 3) / (β₂ + β₃)) * kSq +
          β₁ ^ 2 * (β₂ + β₃) ^ 2 := by
      norm_num [D₁, D₂, β₁, β₂, β₃]; ring
    rw [← hsq]
    have hnn : 0 ≤ (19 * kSq - 17 / 4) ^ 2 / 19 := by positivity
    linarith
  refine ⟨by norm_num [β₂, β₃], by norm_num [D₁, D₂, β₂, β₃], ?_, fun kSq _ ↦ ?_,
    fun kSq hk ↦ ?_⟩
  · dsimp [B, E]
    rw [betaDC_def]
    norm_num [D₁, D₂, β₁, β₂, β₃]
  · rw [uncoupledCoeffA0_def]
    have hp := hquad_pos kSq
    positivity
  · rw [uncoupledCoeffA0_def]
    have hp := hquad_pos kSq
    positivity

/-- **`β₁`-invariance of the Turing instability threshold (`z-for-arxiv.tex:558`)**:
rescaling `β₁ ↦ β₁'` scales `quadA0` linearly in `k²`, preserving `∃ k² > 0, quadA0 < 0`. -/
theorem beta1_invariance_turing_threshold {D₁ D₂ β₁ β₁' β₂ β₃ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₁' : 0 < β₁') :
    (∀ kSq : ℝ, quadA0 D₁ D₂ β₁' β₂ β₃ ((β₁' / β₁) * kSq) =
        (β₁' / β₁) ^ 2 * quadA0 D₁ D₂ β₁ β₂ β₃ kSq) ∧
      ((∃ kSq : ℝ, 0 < kSq ∧ quadA0 D₁ D₂ β₁ β₂ β₃ kSq < 0) ↔
        (∃ kSq : ℝ, 0 < kSq ∧ quadA0 D₁ D₂ β₁' β₂ β₃ kSq < 0)) := by
  have hscale : ∀ (b b' kSq : ℝ), b ≠ 0 →
      quadA0 D₁ D₂ b' β₂ β₃ ((b' / b) * kSq) = (b' / b) ^ 2 * quadA0 D₁ D₂ b β₂ β₃ kSq := by
    intro b b' kSq hb
    rw [quadA0_def, quadA0_def]
    field_simp [hb]
  refine ⟨fun kSq ↦ hscale β₁ β₁' kSq hβ₁.ne', ?_⟩
  constructor
  · rintro ⟨kSq, hk, hneg⟩
    refine ⟨(β₁' / β₁) * kSq, mul_pos (div_pos hβ₁' hβ₁) hk, ?_⟩
    rw [hscale β₁ β₁' kSq hβ₁.ne']
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos (div_pos hβ₁' hβ₁)) hneg
  · rintro ⟨kSq, hk, hneg⟩
    refine ⟨(β₁ / β₁') * kSq, mul_pos (div_pos hβ₁ hβ₁') hk, ?_⟩
    rw [hscale β₁' β₁ kSq hβ₁'.ne']
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos (div_pos hβ₁ hβ₁')) hneg

/-- **Baseline Section 2 Turing instability witness (`z-for-arxiv.tex:466-469`)**:
the paper's baseline parameters satisfy homogeneous stability `(2.2)` and yield `A₀(1000) < 0`
at `k² = 1000`, forcing a strictly positive real root `φ > 0` of `uncoupledPolyP2`. -/
theorem baseline_turing_instability_witness :
    let μ := shearModulus baselineE baselineNu
    let lam := lameFirstParam baselineE baselineNu
    let p := uncoupledPolyP2 baselineRho μ lam baselineAlpha baselineC0 baselineKappa
      baselineEta baselineD1 baselineD2 baselineBeta1 baselineBeta2 baselineBeta3 1000
    baselineBeta3 - baselineBeta2 < (baselineBeta2 + baselineBeta3) ^ 3 ∧
      uncoupledCoeffA0 μ lam baselineKappa baselineEta baselineD1 baselineD2 baselineBeta1
        baselineBeta2 baselineBeta3 1000 < 0 ∧
      ¬ p.IsHurwitzStable ∧
      ∃ φ : ℝ, 0 < φ ∧ p.eval φ = 0 := by
  intro μ lam p
  have hμ : 0 < μ := baseline_parameters_pos.2.2.2.2.2.1
  have hlam : 0 < lam := baseline_parameters_pos.2.2.2.2.2.2.1
  have hρ : 0 < baselineRho := baseline_parameters_pos.2.2.2.2.2.2.2.1
  have hc₀ : 0 < baselineC0 := baseline_parameters_pos.2.2.2.2.2.2.2.2.1
  have hκ : 0 < baselineKappa := baseline_parameters_pos.2.2.2.2.2.2.2.2.2.1
  have hη : 0 < baselineEta := baseline_parameters_pos.2.2.2.2.2.2.2.2.2.2.2.1
  have hL : 0 < 2 * μ + lam := by linarith
  have hquad : quadA0 baselineD1 baselineD2 baselineBeta1 baselineBeta2 baselineBeta3 1000 < 0 := by
    rw [quadA0_def, betaDC_def]
    norm_num [baselineD1_def, baselineD2_def, baselineBeta1_def, baselineBeta2_def,
      baselineBeta3_def]
  have hA0 : uncoupledCoeffA0 μ lam baselineKappa baselineEta baselineD1 baselineD2 baselineBeta1
      baselineBeta2 baselineBeta3 1000 < 0 := by
    rw [uncoupledCoeffA0_def]
    have hfac : 0 < baselineKappa / baselineEta * (2 * μ + lam) * (1000 : ℝ) ^ 2 := by positivity
    exact mul_neg_of_pos_of_neg hfac hquad
  have hA5 : uncoupledCoeffA5 baselineRho baselineC0 ≠ 0 :=
    (uncoupledCoeffA5_pos hρ hc₀).ne'
  have hdeg : p.natDegree = 5 := by
    dsimp [p]; rw [uncoupledPolyP2_def]
    have hlow : (C (uncoupledCoeffA4 baselineRho baselineC0 baselineKappa baselineEta baselineD1
          baselineD2 baselineBeta1 baselineBeta2 baselineBeta3 1000) * X ^ 4 +
        C (uncoupledCoeffA3 baselineRho μ lam baselineAlpha baselineC0 baselineKappa baselineEta
          baselineD1 baselineD2 baselineBeta1 baselineBeta2 baselineBeta3 1000) * X ^ 3 +
        C (uncoupledCoeffA2 baselineRho μ lam baselineAlpha baselineC0 baselineKappa baselineEta
          baselineD1 baselineD2 baselineBeta1 baselineBeta2 baselineBeta3 1000) * X ^ 2 +
        C (uncoupledCoeffA1 μ lam baselineAlpha baselineC0 baselineKappa baselineEta baselineD1
          baselineD2 baselineBeta1 baselineBeta2 baselineBeta3 1000) * X +
        C (uncoupledCoeffA0 μ lam baselineKappa baselineEta baselineD1 baselineD2 baselineBeta1
          baselineBeta2 baselineBeta3 1000) : ℝ[X]).natDegree <
        (C (uncoupledCoeffA5 baselineRho baselineC0) * X ^ 5 : ℝ[X]).natDegree := by
      rw [natDegree_C_mul_X_pow 5 _ hA5]; compute_degree!
    rw [degree5Poly_def]
    have hassoc : ∀ a b c d e f : ℝ[X], a + b + c + d + e + f = a + (b + c + d + e + f) := by
      intro a b c d e f; ring
    rw [hassoc, natDegree_add_eq_left_of_natDegree_lt hlow, natDegree_C_mul_X_pow 5 _ hA5]
  have hlc : 0 < p.leadingCoeff := by
    rw [leadingCoeff, hdeg]
    dsimp [p]; rw [uncoupledPolyP2_def, degree5Poly_def]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
    exact uncoupledCoeffA5_pos hρ hc₀
  have hc0_neg : p.coeff 0 < 0 := by
    dsimp [p]; rw [uncoupledPolyP2_def, degree5Poly_def]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    simpa using hA0
  refine ⟨by norm_num [baselineBeta2_def, baselineBeta3_def], hA0,
    not_isHurwitzStable_of_coeff0_neg hlc hc0_neg,
    exists_pos_real_root_of_coeff0_neg hlc hc0_neg⟩

/-- **Baseline `β₂ = 0.6319` positive-`A₀` witness (`z-for-arxiv.tex:723`)**:
setting `β₂ = 6319 / 10000` forces `betaDC < 0`, making `A₀(k²) ≥ 0` for all `k² ≥ 0` and
`A₀(k²) > 0` for all `k² > 0`. -/
theorem baseline_beta2_6319_pos_witness :
    let μ := shearModulus baselineE baselineNu
    let lam := lameFirstParam baselineE baselineNu
    let β₂ : ℝ := 6319 / 10000
    betaDC baselineD1 baselineD2 β₂ baselineBeta3 < 0 ∧
      (∀ kSq : ℝ, 0 ≤ kSq →
        0 ≤ uncoupledCoeffA0 μ lam baselineKappa baselineEta baselineD1 baselineD2
          baselineBeta1 β₂ baselineBeta3 kSq) ∧
      (∀ kSq : ℝ, 0 < kSq →
        0 < uncoupledCoeffA0 μ lam baselineKappa baselineEta baselineD1 baselineD2
          baselineBeta1 β₂ baselineBeta3 kSq) := by
  intro μ lam β₂
  have hμ : 0 < μ := baseline_parameters_pos.2.2.2.2.2.1
  have hlam : 0 < lam := baseline_parameters_pos.2.2.2.2.2.2.1
  have hκ : 0 < baselineKappa := baseline_parameters_pos.2.2.2.2.2.2.2.2.2.1
  have hη : 0 < baselineEta := baseline_parameters_pos.2.2.2.2.2.2.2.2.2.2.2.1
  have hL : 0 < 2 * μ + lam := by linarith
  have hbDC : betaDC baselineD1 baselineD2 β₂ baselineBeta3 < 0 := by
    rw [betaDC_def]
    norm_num [baselineD1_def, baselineD2_def, baselineBeta3_def, β₂]
  have hquad_pos : ∀ kSq : ℝ, 0 ≤ kSq →
      0 < quadA0 baselineD1 baselineD2 baselineBeta1 β₂ baselineBeta3 kSq := fun kSq hk ↦ by
    rw [quadA0_def]
    have h1 : 0 ≤ baselineD1 * baselineD2 * kSq ^ 2 := by
      norm_num [baselineD1_def, baselineD2_def]; positivity
    have h2 : 0 ≤ -(baselineBeta1 * betaDC baselineD1 baselineD2 β₂ baselineBeta3 * kSq) := by
      have hβ1 : 0 < baselineBeta1 := baseline_parameters_pos.2.2.1
      have hle : baselineBeta1 * betaDC baselineD1 baselineD2 β₂ baselineBeta3 * kSq ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_neg_of_pos_of_neg hβ1 hbDC).le hk
      linarith
    have h3 : 0 < baselineBeta1 ^ 2 * (β₂ + baselineBeta3) ^ 2 := by
      norm_num [baselineBeta1_def, baselineBeta3_def, β₂]
    linarith
  refine ⟨hbDC, fun kSq hk ↦ ?_, fun kSq hk ↦ ?_⟩
  · rw [uncoupledCoeffA0_def]
    have hq := (hquad_pos kSq hk).le
    positivity
  · rw [uncoupledCoeffA0_def]
    have hq := hquad_pos kSq hk.le
    positivity

end TuringThreshold

end Papers.arxiv_2001_00370
