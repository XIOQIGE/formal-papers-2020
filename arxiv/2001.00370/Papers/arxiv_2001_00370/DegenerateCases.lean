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

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2001_00370.UncoupledStability

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degenerate Reaction-Rate Cases (`β₁ = 0`, `β₃ = 0`, and `β₂ = 0`)

Formalizes Section 2.4 (`z-for-arxiv.tex:571-691`) of `arXiv:2001.00370`:

1. **Null production/degradation rate `β₁ = 0` (`z-for-arxiv.tex:593-634`, `(2.10)`)**:
   coupling specifications `thetaCoupling1` and `thetaCoupling2`, exact coefficients
   `A₅^(1)..A₀^(1)` (`coeffA4_beta1_zero`..`coeffA0_beta1_zero`), `k² = 0` reduction
   `dispersionEvalP2_beta1_zero_kSq_zero`, exact factorization `uncoupledPolyP2_beta1_zero_factor`
   via `poroelasticCubic`, strict uncoupled Hurwitz stability
   `uncoupledPolyP2_beta1_zero_isHurwitzStable` (requiring `0 < α` when `0 < ρ`, and all `α : ℝ`
   when `ρ = 0`), and coupled instability `coupled_beta1_zero_instability_witness`.
2. **Null inhibitor basal rate `β₃ = 0` (`z-for-arxiv.tex:635-674`)**:
   exact coefficients `A₅^(3)..A₀^(3)` (`coeffA4_beta3_zero`..`coeffA0_beta3_zero`), explicit
   refutation of the `(1 + β₂)²` typographical discrepancy in `z-for-arxiv.tex:149, 661`,
   unconditional positivity of all uncoupled coefficients `uncoupled_beta3_zero_coeff_pos`, exact
   factorization `uncoupledPolyP2_beta3_zero_factor`, strict Hurwitz stability (`ρ > 0` and
   `ρ = 0`), and coupled instability `coupled_beta3_zero_instability_witness`.
3. **Null activator basal rate `β₂ = 0` (`z-for-arxiv.tex:635-676`, erratum disproof & repair)**:
   exact coefficients `A₅^(2)..A₀^(2)`, incompatibility of `0 < β₃ < √(min(1, D₂ / D₁))` with
   homogeneous stability `(2.2)` (`beta2_zero_claimed_cond_incompatible_with_hom`), explicit
   counterexamples refuting both necessity and sufficiency (`beta2_zero_claimed_iff_disproof`), and
   the sharp Turing criterion `beta2_zero_turing_a0_iff`.

## Main declarations

* `thetaCoupling1`, `thetaCoupling2`, `exactActiveGrad2`, `thetaCoupling2_vs_exact_deriv_ne`.
* `coeffA4_beta1_zero`..`coeffA0_beta1_zero`, `dispersionEvalP2_beta1_zero_kSq_zero`,
  `poroelasticCubic`, `uncoupledPolyP2_beta1_zero_factor`,
  `uncoupledPolyP2_beta1_zero_isHurwitzStable`,
  `uncoupledPolyP2_beta1_zero_rho_zero_isHurwitzStable`,
  `coupled_beta1_zero_instability_witness`.
* `betaC_beta3_zero`, `betaDC_beta3_zero`, `coeffA4_beta3_zero`..`coeffA0_beta3_zero`,
  `coeffA1_beta3_zero_printed_discrepancy`, `uncoupled_beta3_zero_coeff_pos`,
  `uncoupledPolyP2_beta3_zero_factor`, `uncoupledPolyP2_beta3_zero_isHurwitzStable`,
  `uncoupledPolyP2_beta3_zero_rho_zero_isHurwitzStable`, `coupled_beta3_zero_instability_witness`.
* `betaC_beta2_zero`, `betaDC_beta2_zero`, `coeffA4_beta2_zero`..`coeffA0_beta2_zero`,
  `beta2_zero_claimed_cond_incompatible_with_hom`, `beta2_zero_claimed_iff_disproof`,
  `beta2_zero_turing_a0_iff`, `beta2_zero_turing_with_hom_iff`.

## Source correspondence

- `z-for-arxiv.tex`, Section 2.4 (`eq:theta`, lines 571–691) and
  coefficient macros (lines 119–154).

## Formalization Notes

- `z-for-arxiv.tex:609` prints `θ^(2) = -2τ(1, 0)ᵀ`, omitting `w₁₀ = β₂ + β₃` from
  `∂_{w}(-τ w₁²)` (`thetaCoupling2_vs_exact_deriv_ne`).
- `z-for-arxiv.tex:149, 661` prints `(1 + β₂)²` instead of `(1 + β₂²)` in `A₁^(3)`
  (`coeffA1_beta3_zero_printed_discrepancy`).
- `z-for-arxiv.tex:673-676` claims `0 < β₃ < √(min(1, D₂ / D₁))` is necessary and sufficient for
  instability at `β₂ = 0`; refuted and sharply repaired in `beta2_zero_claimed_iff_disproof` and
  `beta2_zero_turing_a0_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2001_00370

open Elasticity PaperLib Polynomial

private lemma isHurwitzStable_X_add_C {c : ℝ} (hc : 0 < c) : (X + C c).IsHurwitzStable := by
  have hne : (X + C c : ℝ[X]) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h0
    simp at h1
  rw [Polynomial.isHurwitzStable_iff, and_iff_right hne]
  intro z hz
  simp only [map_add, aeval_X, aeval_C, Complex.coe_algebraMap] at hz
  have hre := congrArg Complex.re hz
  simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
  linarith

private lemma isHurwitzStable_C_mul_X_add_C {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (C a * X + C b).IsHurwitzStable := by
  have hne : (C a * X + C b : ℝ[X]) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h0
    simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C, coeff_zero] at h1
    norm_num at h1
    exact ha.ne' h1
  rw [Polynomial.isHurwitzStable_iff, and_iff_right hne]
  intro z hz
  simp only [map_add, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap] at hz
  have hre := congrArg Complex.re hz
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.zero_re] at hre
  nlinarith only [ha, hb, hre]

private lemma mul_linear_mul_degree3Poly (a b d₃ d₂ d₁ d₀ : ℝ) :
    (X + C a) * (X + C b) * degree3Poly d₃ d₂ d₁ d₀ =
      degree5Poly d₃ (d₂ + (a + b) * d₃) (d₁ + (a + b) * d₂ + a * b * d₃)
        (d₀ + (a + b) * d₁ + a * b * d₂) ((a + b) * d₀ + a * b * d₁) (a * b * d₀) := by
  rw [degree3Poly_def, degree5Poly_def]
  simp only [map_add, map_mul]
  ring

private lemma degree5Poly_leadingCoeff_pos {a₅ : ℝ} (ha₅ : 0 < a₅) (a₄ a₃ a₂ a₁ a₀ : ℝ) :
    0 < (degree5Poly a₅ a₄ a₃ a₂ a₁ a₀).leadingCoeff := by
  rw [degree5Poly_def]
  have hlow : (C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ : ℝ[X]).natDegree <
      (C a₅ * X ^ 5 : ℝ[X]).natDegree := by
    rw [natDegree_C_mul_X_pow 5 a₅ ha₅.ne']
    compute_degree!
  have hassoc : C a₅ * X ^ 5 + C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ =
      C a₅ * X ^ 5 + (C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) := by ring
  have hdeg : (C a₅ * X ^ 5 + C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X +
      C a₀ : ℝ[X]).natDegree = 5 := by
    rw [hassoc, natDegree_add_eq_left_of_natDegree_lt hlow, natDegree_C_mul_X_pow 5 a₅ ha₅.ne']
  rw [leadingCoeff, hdeg]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num
  exact ha₅

private lemma not_isHurwitzStable_degree5Poly_of_a3_neg {a₅ : ℝ} (ha₅ : 0 < a₅)
    (a₄ a₃ a₂ a₁ a₀ : ℝ) (ha₃ : a₃ < 0) :
    ¬ (degree5Poly a₅ a₄ a₃ a₂ a₁ a₀).IsHurwitzStable := by
  rw [degree5_routhHurwitz_iff ha₅]
  intro ⟨⟨_, hpos, _⟩, _⟩
  linarith

/-! ### 1. Degenerate Case `β₁ = 0` (`z-for-arxiv.tex:593-634`, `(2.10)`) -/

section Beta1Zero

/-- Active-stress steady-state gradient `θ^(1) = -τ (1, 1)ᵀ` for `r^(1)(w) = w₁ + w₂`
from `(2.10)` (`eq:theta`, `z-for-arxiv.tex:606-609`). -/
def thetaCoupling1 (τ : ℝ) : ℝ × ℝ := (-τ, -τ)

/-- Definitional unfolding of `thetaCoupling1`. -/
theorem thetaCoupling1_def (τ : ℝ) : thetaCoupling1 τ = (-τ, -τ) := by rfl

/-- Printed active-stress coupling vector `θ^(2) = -2 τ (1, 0)ᵀ` from `(2.10)` (`eq:theta`,
`z-for-arxiv.tex:609`). -/
def thetaCoupling2 (τ : ℝ) : ℝ × ℝ := (-2 * τ, 0)

/-- Definitional unfolding of `thetaCoupling2`. -/
theorem thetaCoupling2_def (τ : ℝ) : thetaCoupling2 τ = (-2 * τ, 0) := by rfl

/-- Exact steady-state derivative `∂_w (-τ w₁²) |_{w₀} = (-2 τ (β₂ + β₃), 0)` for
`r^(2)(w) = w₁²` (`z-for-arxiv.tex:445, 447`). -/
def exactActiveGrad2 (τ β₂ β₃ : ℝ) : ℝ × ℝ := (-2 * τ * steadyStateW1 β₂ β₃, 0)

/-- Definitional unfolding of `exactActiveGrad2`. -/
theorem exactActiveGrad2_def (τ β₂ β₃ : ℝ) :
    exactActiveGrad2 τ β₂ β₃ = (-2 * τ * steadyStateW1 β₂ β₃, 0) := by rfl

/-- **Source erratum note (`z-for-arxiv.tex:609`)**: `(2.10)` omits the steady-state factor
`w₁₀ = β₂ + β₃` in `θ^(2)`, differing from the exact derivative of `-τ w₁²` whenever `τ ≠ 0` and
`β₂ + β₃ ≠ 1`. -/
theorem thetaCoupling2_vs_exact_deriv_ne {τ β₂ β₃ : ℝ} (hτ : τ ≠ 0) (hs : β₂ + β₃ ≠ 1) :
    exactActiveGrad2 τ β₂ β₃ ≠ thetaCoupling2 τ := by
  rw [exactActiveGrad2_def, thetaCoupling2_def, steadyStateW1_def]
  intro h
  have hfst := congrArg Prod.fst h
  have hfac : -2 * τ * (β₂ + β₃ - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact hτ (by linarith)
  · exact hs (by linarith)

/-- Exact `β₁ = 0` coefficient `A₄^(1)(k²) = ρ (c₀ (D₁ + D₂) + κ / η) k²`. -/
theorem coeffA4_beta1_zero (ρ c₀ κ η D₁ D₂ β₂ β₃ kSq : ℝ) :
    coeffA4 ρ c₀ κ η D₁ D₂ 0 β₂ β₃ kSq =
      ((ρ * (c₀ * (D₁ + D₂) + κ / η) * kSq : ℝ) : ℂ) := by
  rw [coeffA4_def]
  push_cast
  ring

/-- Exact `β₁ = 0` isotropic coefficient `A₃^(1)(k²)` (`z-for-arxiv.tex:597`). -/
theorem coeffA3_beta1_zero (ρ μ lam α c₀ κ η D₁ D₂ β₂ β₃ γ θ₁ θ₂ kSq : ℝ) :
    coeffA3Iso ρ μ lam α c₀ κ η D₁ D₂ 0 β₂ β₃ γ θ₁ θ₂ kSq =
      ρ * (κ / η * (D₁ + D₂) + c₀ * D₁ * D₂) * kSq ^ 2 +
        (c₀ * (2 * μ + lam) + α ^ 2 +
          γ * c₀ * ((β₂ + β₃) * θ₁ + β₃ / (β₂ + β₃) ^ 2 * θ₂)) * kSq := by
  rw [coeffA3Iso_def]
  ring

/-- Exact `β₁ = 0` isotropic coefficient `A₂^(1)(k²)` (`z-for-arxiv.tex:598-599`). -/
theorem coeffA2_beta1_zero (ρ μ lam α c₀ κ η D₁ D₂ β₂ β₃ γ θ₁ θ₂ kSq : ℝ) :
    coeffA2Iso ρ μ lam α c₀ κ η D₁ D₂ 0 β₂ β₃ γ θ₁ θ₂ kSq =
      κ * ρ / η * D₁ * D₂ * kSq ^ 3 +
        ((c₀ * (2 * μ + lam) + α ^ 2) * (D₁ + D₂) + κ / η * (2 * μ + lam) +
          γ * (κ / η * ((β₂ + β₃) * θ₁ + β₃ / (β₂ + β₃) ^ 2 * θ₂) +
            c₀ * ((β₂ + β₃) * θ₁ * D₂ + β₃ / (β₂ + β₃) ^ 2 * θ₂ * D₁))) * kSq ^ 2 := by
  rw [coeffA2Iso_def]
  ring

/-- Exact `β₁ = 0` isotropic coefficient `A₁^(1)(k²)` (`z-for-arxiv.tex:600`). -/
theorem coeffA1_beta1_zero (μ lam α c₀ κ η D₁ D₂ β₂ β₃ γ θ₁ θ₂ kSq : ℝ) :
    coeffA1Iso μ lam α c₀ κ η D₁ D₂ 0 β₂ β₃ γ θ₁ θ₂ kSq =
      (κ / η * (2 * μ + lam) * (D₁ + D₂) + (c₀ * (2 * μ + lam) + α ^ 2) * D₁ * D₂ +
        γ * κ / η * ((β₂ + β₃) * θ₁ * D₂ + β₃ / (β₂ + β₃) ^ 2 * θ₂ * D₁)) * kSq ^ 3 := by
  rw [coeffA1Iso_def]
  ring

/-- Exact `β₁ = 0` coefficient `A₀^(1)(k²) = (κ / η) (2 μ + λ) D₁ D₂ (k²)⁴`. -/
theorem coeffA0_beta1_zero (μ lam κ η D₁ D₂ β₂ β₃ kSq : ℝ) :
    coeffA0 μ lam κ η D₁ D₂ 0 β₂ β₃ kSq =
      ((κ / η * (2 * μ + lam) * D₁ * D₂ * kSq ^ 4 : ℝ) : ℂ) := by
  rw [coeffA0_def]
  push_cast
  ring

/-- At `β₁ = 0`, `k² = 0`, and `hatUK = 0`, `P₂(φ; 0) = ρ c₀ φ⁵`, whose roots are all `φ = 0`
(`z-for-arxiv.tex:612`). -/
theorem dispersionEvalP2_beta1_zero_kSq_zero (ρ μ lam α c₀ κ η D₁ D₂ β₂ β₃ γ : ℝ)
    (θ₁ θ₂ φ : ℂ) :
    dispersionEvalP2 ρ μ lam α c₀ κ η D₁ D₂ 0 β₂ β₃ γ θ₁ θ₂ 0 0 φ =
      ((ρ * c₀ : ℝ) : ℂ) * φ ^ 5 := by
  rw [dispersionEvalP2_kSq_zero, homogeneousCharPoly_def]
  simp only [map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X, Complex.coe_algebraMap]
  push_cast
  ring

/-- Third-order poroelastic subsystem characteristic polynomial
`ρ c₀ φ³ + ρ (κ / η) k² φ² + (c₀ (2 μ + λ) + α²) k² φ + (κ / η) (2 μ + λ) (k²)²`. -/
def poroelasticCubic (ρ μ lam α c₀ κ η kSq : ℝ) : ℝ[X] :=
  degree3Poly (ρ * c₀) (ρ * (κ / η) * kSq)
    ((c₀ * (2 * μ + lam) + α ^ 2) * kSq) (κ / η * (2 * μ + lam) * kSq ^ 2)

/-- Definitional unfolding of `poroelasticCubic`. -/
theorem poroelasticCubic_def (ρ μ lam α c₀ κ η kSq : ℝ) :
    poroelasticCubic ρ μ lam α c₀ κ η kSq =
      degree3Poly (ρ * c₀) (ρ * (κ / η) * kSq)
        ((c₀ * (2 * μ + lam) + α ^ 2) * kSq) (κ / η * (2 * μ + lam) * kSq ^ 2) := by rfl

/-- Exact factorization of the uncoupled (`γ = 0`) dispersion polynomial at `β₁ = 0` into two
pure diffusion factors `(φ + D₁ k²) (φ + D₂ k²)` and `poroelasticCubic`. -/
theorem uncoupledPolyP2_beta1_zero_factor (ρ μ lam α c₀ κ η D₁ D₂ β₂ β₃ kSq : ℝ) :
    uncoupledPolyP2 ρ μ lam α c₀ κ η D₁ D₂ 0 β₂ β₃ kSq =
      (X + C (D₁ * kSq)) * (X + C (D₂ * kSq)) * poroelasticCubic ρ μ lam α c₀ κ η kSq := by
  rw [uncoupledPolyP2_def, poroelasticCubic_def, mul_linear_mul_degree3Poly]
  congr 1
  · rw [uncoupledCoeffA5_def]
  · rw [uncoupledCoeffA4_def]; ring
  · rw [uncoupledCoeffA3_def]; ring
  · rw [uncoupledCoeffA2_def]; ring
  · rw [uncoupledCoeffA1_def]; ring
  · rw [uncoupledCoeffA0_def, quadA0_def]; ring

/-- Strict Hurwitz stability of `poroelasticCubic` whenever `ρ, 2 μ + λ, α, c₀, κ, η, k² > 0`. -/
theorem poroelasticCubic_isHurwitzStable {ρ μ lam α c₀ κ η kSq : ℝ}
    (hρ : 0 < ρ) (hL : 0 < 2 * μ + lam) (hα : 0 < α) (hc₀ : 0 < c₀) (hκ : 0 < κ)
    (hη : 0 < η) (hk : 0 < kSq) :
    (poroelasticCubic ρ μ lam α c₀ κ η kSq).IsHurwitzStable := by
  rw [poroelasticCubic_def, degree3_routhHurwitz_iff (mul_pos hρ hc₀)]
  refine ⟨⟨by positivity, by positivity, by positivity⟩, ?_⟩
  have hdiff : ((c₀ * (2 * μ + lam) + α ^ 2) * kSq) * (ρ * (κ / η) * kSq) -
      (κ / η * (2 * μ + lam) * kSq ^ 2) * (ρ * c₀) = ρ * (κ / η) * kSq ^ 2 * α ^ 2 := by
    ring
  rw [hdiff]
  positivity

/-- Sharpness of `0 < α` in `poroelasticCubic_isHurwitzStable`: when `α = 0` and `ρ > 0`, the
third-order Routh–Hurwitz margin vanishes and `poroelasticCubic` is not Hurwitz stable. -/
theorem poroelasticCubic_alpha_zero_not_isHurwitzStable {ρ μ lam c₀ κ η kSq : ℝ}
    (hρ : 0 < ρ) (hc₀ : 0 < c₀) :
    ¬ (poroelasticCubic ρ μ lam 0 c₀ κ η kSq).IsHurwitzStable := by
  rw [poroelasticCubic_def, degree3_routhHurwitz_iff (mul_pos hρ hc₀)]
  intro ⟨_, hrh⟩
  have hzero : ((c₀ * (2 * μ + lam) + (0 : ℝ) ^ 2) * kSq) * (ρ * (κ / η) * kSq) -
      (κ / η * (2 * μ + lam) * kSq ^ 2) * (ρ * c₀) = 0 := by ring
  linarith

/-- Strict Hurwitz stability of `uncoupledPolyP2` at `β₁ = 0` whenever `ρ, α, c₀, κ, η, D₁, D₂,
k² > 0` and `2 μ + λ > 0` (`z-for-arxiv.tex:612, 618`). -/
theorem uncoupledPolyP2_beta1_zero_isHurwitzStable {ρ μ lam α c₀ κ η D₁ D₂ β₂ β₃ kSq : ℝ}
    (hρ : 0 < ρ) (hL : 0 < 2 * μ + lam) (hα : 0 < α) (hc₀ : 0 < c₀) (hκ : 0 < κ)
    (hη : 0 < η) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hk : 0 < kSq) :
    (uncoupledPolyP2 ρ μ lam α c₀ κ η D₁ D₂ 0 β₂ β₃ kSq).IsHurwitzStable := by
  rw [uncoupledPolyP2_beta1_zero_factor]
  exact isHurwitzStable_mul
    (isHurwitzStable_mul (isHurwitzStable_X_add_C (mul_pos hD₁ hk))
      (isHurwitzStable_X_add_C (mul_pos hD₂ hk)))
    (poroelasticCubic_isHurwitzStable hρ hL hα hc₀ hκ hη hk)

/-- Quasistatic (`ρ = 0`) degree-3 Hurwitz stability of `uncoupledPolyP2` at `β₁ = 0` for all
`2 μ + λ, c₀, κ, η, D₁, D₂, k² > 0` and all `α : ℝ`. -/
theorem uncoupledPolyP2_beta1_zero_rho_zero_isHurwitzStable
    {μ lam α c₀ κ η D₁ D₂ β₂ β₃ kSq : ℝ} (hL : 0 < 2 * μ + lam) (hc₀ : 0 < c₀)
    (hκ : 0 < κ) (hη : 0 < η) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hk : 0 < kSq) :
    (uncoupledPolyP2 0 μ lam α c₀ κ η D₁ D₂ 0 β₂ β₃ kSq).IsHurwitzStable := by
  rw [uncoupledPolyP2_beta1_zero_factor, poroelasticCubic_def, degree3Poly_def]
  simp only [zero_mul, map_zero, zero_add]
  have ha : 0 < (c₀ * (2 * μ + lam) + α ^ 2) * kSq := by
    have : 0 < c₀ * (2 * μ + lam) := mul_pos hc₀ hL
    positivity
  have hb : 0 < κ / η * (2 * μ + lam) * kSq ^ 2 := by positivity
  exact isHurwitzStable_mul
    (isHurwitzStable_mul (isHurwitzStable_X_add_C (mul_pos hD₁ hk))
      (isHurwitzStable_X_add_C (mul_pos hD₂ hk)))
    (isHurwitzStable_C_mul_X_add_C ha hb)

/-- **Coupled instability witness at `β₁ = 0` (`z-for-arxiv.tex:618`)**:
with baseline positive parameters (`γ = baselineGamma > 0`), choosing `θ = thetaCoupling1 (10¹⁰)`
(or `thetaCoupling2 (10¹⁰)`) makes `A₃^(1)(1) < 0`, violating Routh–Hurwitz stability despite
unconditional uncoupled stability. -/
theorem coupled_beta1_zero_instability_witness :
    let μ := shearModulus baselineE baselineNu
    let lam := lameFirstParam baselineE baselineNu
    let θ₁ := thetaCoupling1 ((10 : ℝ) ^ 10)
    let θ₂ := thetaCoupling2 ((10 : ℝ) ^ 10)
    let p₁ := degree5Poly
      (uncoupledCoeffA5 baselineRho baselineC0)
      (uncoupledCoeffA4 baselineRho baselineC0 baselineKappa baselineEta baselineD1 baselineD2
        0 baselineBeta2 baselineBeta3 1)
      (coeffA3Iso baselineRho μ lam baselineAlpha baselineC0 baselineKappa baselineEta baselineD1
        baselineD2 0 baselineBeta2 baselineBeta3 baselineGamma θ₁.1 θ₁.2 1)
      (coeffA2Iso baselineRho μ lam baselineAlpha baselineC0 baselineKappa baselineEta baselineD1
        baselineD2 0 baselineBeta2 baselineBeta3 baselineGamma θ₁.1 θ₁.2 1)
      (coeffA1Iso μ lam baselineAlpha baselineC0 baselineKappa baselineEta baselineD1 baselineD2
        0 baselineBeta2 baselineBeta3 baselineGamma θ₁.1 θ₁.2 1)
      (uncoupledCoeffA0 μ lam baselineKappa baselineEta baselineD1 baselineD2 0 baselineBeta2
        baselineBeta3 1)
    let p₂ := degree5Poly
      (uncoupledCoeffA5 baselineRho baselineC0)
      (uncoupledCoeffA4 baselineRho baselineC0 baselineKappa baselineEta baselineD1 baselineD2
        0 baselineBeta2 baselineBeta3 1)
      (coeffA3Iso baselineRho μ lam baselineAlpha baselineC0 baselineKappa baselineEta baselineD1
        baselineD2 0 baselineBeta2 baselineBeta3 baselineGamma θ₂.1 θ₂.2 1)
      (coeffA2Iso baselineRho μ lam baselineAlpha baselineC0 baselineKappa baselineEta baselineD1
        baselineD2 0 baselineBeta2 baselineBeta3 baselineGamma θ₂.1 θ₂.2 1)
      (coeffA1Iso μ lam baselineAlpha baselineC0 baselineKappa baselineEta baselineD1 baselineD2
        0 baselineBeta2 baselineBeta3 baselineGamma θ₂.1 θ₂.2 1)
      (uncoupledCoeffA0 μ lam baselineKappa baselineEta baselineD1 baselineD2 0 baselineBeta2
        baselineBeta3 1)
    coeffA3Iso baselineRho μ lam baselineAlpha baselineC0 baselineKappa baselineEta baselineD1
      baselineD2 0 baselineBeta2 baselineBeta3 baselineGamma θ₁.1 θ₁.2 1 < 0 ∧
    coeffA3Iso baselineRho μ lam baselineAlpha baselineC0 baselineKappa baselineEta baselineD1
      baselineD2 0 baselineBeta2 baselineBeta3 baselineGamma θ₂.1 θ₂.2 1 < 0 ∧
    ¬ p₁.IsHurwitzStable ∧ ¬ p₂.IsHurwitzStable := by
  intro μ lam θ₁ θ₂ p₁ p₂
  have hμ : μ = 3000000 / 299 := by
    dsimp [μ]; rw [shearModulus_def, baselineE_def, baselineNu_def]; norm_num
  have hlam : lam = 297000000 / 299 := by
    dsimp [lam]; rw [lameFirstParam_def, baselineE_def, baselineNu_def]; norm_num
  have hA3₁ : coeffA3Iso baselineRho μ lam baselineAlpha baselineC0 baselineKappa baselineEta
      baselineD1 baselineD2 0 baselineBeta2 baselineBeta3 baselineGamma θ₁.1 θ₁.2 1 < 0 := by
    rw [coeffA3_beta1_zero]
    dsimp only [θ₁]; rw [thetaCoupling1_def, hμ, hlam]
    norm_num [baselineRho_def, baselineKappa_def, baselineEta_def, baselineD1_def, baselineD2_def,
      baselineC0_def, baselineAlpha_def, baselineGamma_def, baselineBeta2_def, baselineBeta3_def]
  have hA3₂ : coeffA3Iso baselineRho μ lam baselineAlpha baselineC0 baselineKappa baselineEta
      baselineD1 baselineD2 0 baselineBeta2 baselineBeta3 baselineGamma θ₂.1 θ₂.2 1 < 0 := by
    rw [coeffA3_beta1_zero]
    dsimp only [θ₂]; rw [thetaCoupling2_def, hμ, hlam]
    norm_num [baselineRho_def, baselineKappa_def, baselineEta_def, baselineD1_def, baselineD2_def,
      baselineC0_def, baselineAlpha_def, baselineGamma_def, baselineBeta2_def, baselineBeta3_def]
  have hρ : 0 < baselineRho := baseline_parameters_pos.2.2.2.2.2.2.2.1
  have hc₀ : 0 < baselineC0 := baseline_parameters_pos.2.2.2.2.2.2.2.2.1
  have hA5 : 0 < uncoupledCoeffA5 baselineRho baselineC0 := uncoupledCoeffA5_pos hρ hc₀
  refine ⟨hA3₁, hA3₂, not_isHurwitzStable_degree5Poly_of_a3_neg hA5 _ _ _ _ _ hA3₁,
    not_isHurwitzStable_degree5Poly_of_a3_neg hA5 _ _ _ _ _ hA3₂⟩

end Beta1Zero

/-! ### 2. Degenerate Case `β₃ = 0` (`z-for-arxiv.tex:635-674`) -/

section Beta3Zero

/-- Simplification `betaC β₂ 0 = -(1 + β₂²)` when `β₂ ≠ 0`. -/
theorem betaC_beta3_zero {β₂ : ℝ} (hβ₂ : β₂ ≠ 0) :
    betaC β₂ 0 = -(1 + β₂ ^ 2) := by
  rw [betaC_def]
  field_simp [hβ₂]
  ring

/-- Simplification `betaDC D₁ D₂ β₂ 0 = -(D₂ + D₁ β₂²)` when `β₂ ≠ 0`. -/
theorem betaDC_beta3_zero (D₁ D₂ : ℝ) {β₂ : ℝ} (hβ₂ : β₂ ≠ 0) :
    betaDC D₁ D₂ β₂ 0 = -(D₂ + D₁ * β₂ ^ 2) := by
  rw [betaDC_def]
  field_simp [hβ₂]
  ring

/-- Exact `β₃ = 0` (`β₂ ≠ 0`) coefficient `A₄^(3)(k²)` (`z-for-arxiv.tex:639`). -/
theorem coeffA4_beta3_zero (ρ c₀ κ η D₁ D₂ β₁ : ℝ) {β₂ : ℝ} (hβ₂ : β₂ ≠ 0) (kSq : ℝ) :
    coeffA4 ρ c₀ κ η D₁ D₂ β₁ β₂ 0 kSq =
      ((ρ * (c₀ * (D₁ + D₂) + κ / η) * kSq + ρ * c₀ * β₁ * (1 + β₂ ^ 2) : ℝ) : ℂ) := by
  rw [coeffA4_def, betaC_beta3_zero hβ₂]
  push_cast
  ring

/-- Exact `β₃ = 0` (`β₂ ≠ 0`) isotropic coefficient `A₃^(3)(k²)` (`z-for-arxiv.tex:641-644`). -/
theorem coeffA3_beta3_zero (ρ μ lam α c₀ κ η D₁ D₂ β₁ : ℝ) {β₂ : ℝ} (hβ₂ : β₂ ≠ 0)
    (γ θ₁ θ₂ kSq : ℝ) :
    coeffA3Iso ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ 0 γ θ₁ θ₂ kSq =
      ρ * (κ / η * (D₁ + D₂) + c₀ * D₁ * D₂) * kSq ^ 2 +
        (c₀ * (2 * μ + lam) + α ^ 2 + ρ * c₀ * β₁ * (D₂ + D₁ * β₂ ^ 2) +
          κ * ρ / η * β₁ * (1 + β₂ ^ 2) + γ * c₀ * β₂ * θ₁) * kSq +
        c₀ * ρ * β₁ ^ 2 * β₂ ^ 2 := by
  rw [coeffA3Iso_def, betaC_beta3_zero hβ₂, betaDC_beta3_zero D₁ D₂ hβ₂]
  ring

/-- Exact `β₃ = 0` (`β₂ ≠ 0`) isotropic coefficient `A₂^(3)(k²)` (`z-for-arxiv.tex:646-653`). -/
theorem coeffA2_beta3_zero (ρ μ lam α c₀ κ η D₁ D₂ β₁ : ℝ) {β₂ : ℝ} (hβ₂ : β₂ ≠ 0)
    (γ θ₁ θ₂ kSq : ℝ) :
    coeffA2Iso ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ 0 γ θ₁ θ₂ kSq =
      κ * ρ / η * D₁ * D₂ * kSq ^ 3 +
        ((c₀ * (2 * μ + lam) + α ^ 2) * (D₁ + D₂) + κ / η * (2 * μ + lam) +
          κ * ρ / η * β₁ * (D₂ + D₁ * β₂ ^ 2) +
          γ * (κ / η * β₂ * θ₁ + c₀ * β₂ * θ₁ * D₂)) * kSq ^ 2 +
        (κ * ρ / η * β₁ ^ 2 * β₂ ^ 2 + (c₀ * (2 * μ + lam) + α ^ 2) * β₁ * (1 + β₂ ^ 2) +
          γ * c₀ * β₁ * β₂ ^ 3 * θ₁) * kSq := by
  rw [coeffA2Iso_def, betaC_beta3_zero hβ₂, betaDC_beta3_zero D₁ D₂ hβ₂]
  ring

/-- Exact `β₃ = 0` (`β₂ ≠ 0`) isotropic coefficient `A₁^(3)(k²)` (`z-for-arxiv.tex:655-666`,
corrected with `(1 + β₂²)` in place of `(1 + β₂)²`). -/
theorem coeffA1_beta3_zero (μ lam α c₀ κ η D₁ D₂ β₁ : ℝ) {β₂ : ℝ} (hβ₂ : β₂ ≠ 0)
    (γ θ₁ θ₂ kSq : ℝ) :
    coeffA1Iso μ lam α c₀ κ η D₁ D₂ β₁ β₂ 0 γ θ₁ θ₂ kSq =
      (κ / η * (2 * μ + lam) * (D₁ + D₂) + (c₀ * (2 * μ + lam) + α ^ 2) * D₁ * D₂ +
        γ * κ / η * β₂ * θ₁ * D₂) * kSq ^ 3 +
        ((c₀ * (2 * μ + lam) + α ^ 2) * β₁ * (D₂ + D₁ * β₂ ^ 2) +
          κ / η * (2 * μ + lam) * β₁ * (1 + β₂ ^ 2) +
          γ * κ / η * β₁ * β₂ ^ 3 * θ₁) * kSq ^ 2 +
        (c₀ * (2 * μ + lam) + α ^ 2) * β₁ ^ 2 * β₂ ^ 2 * kSq := by
  rw [coeffA1Iso_def, betaC_beta3_zero hβ₂, betaDC_beta3_zero D₁ D₂ hβ₂]
  ring

/-- Exact `β₃ = 0` (`β₂ ≠ 0`) coefficient `A₀^(3)(k²)` (`z-for-arxiv.tex:669`). -/
theorem coeffA0_beta3_zero (μ lam κ η D₁ D₂ β₁ : ℝ) {β₂ : ℝ} (hβ₂ : β₂ ≠ 0) (kSq : ℝ) :
    coeffA0 μ lam κ η D₁ D₂ β₁ β₂ 0 kSq =
      ((κ / η * (2 * μ + lam) * kSq ^ 2 *
        (D₁ * D₂ * kSq ^ 2 + β₁ * (D₂ + D₁ * β₂ ^ 2) * kSq + β₁ ^ 2 * β₂ ^ 2) : ℝ) : ℂ) := by
  rw [coeffA0_def, betaDC_beta3_zero D₁ D₂ hβ₂]
  push_cast
  ring

/-- **Source erratum check (`z-for-arxiv.tex:149, 661`)**: the printed macro for `A₁^(3)` uses
`(1 + β₂)²` instead of `(1 + β₂²)`, differing from the exact uncoupled coefficient
`uncoupledCoeffA1 ... (β₃ := 0)` by `2 β₁ β₂ (κ / η) (2 μ + λ) (k²)²` whenever these factors are
nonzero (and in particular at the paper's baseline parameters). -/
theorem coeffA1_beta3_zero_printed_discrepancy {μ lam α c₀ κ η D₁ D₂ β₁ β₂ kSq : ℝ}
    (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) (hκ : κ ≠ 0) (hη : η ≠ 0) (hL : 2 * μ + lam ≠ 0)
    (hk : kSq ≠ 0) :
    let printedA1 : ℝ :=
      (κ / η * (2 * μ + lam) * (D₁ + D₂) + (c₀ * (2 * μ + lam) + α ^ 2) * D₁ * D₂) * kSq ^ 3 +
        ((c₀ * (2 * μ + lam) + α ^ 2) * β₁ * (D₂ + D₁ * β₂ ^ 2) +
          κ / η * (2 * μ + lam) * β₁ * (1 + β₂) ^ 2) * kSq ^ 2 +
        (c₀ * (2 * μ + lam) + α ^ 2) * β₁ ^ 2 * β₂ ^ 2 * kSq
    printedA1 - uncoupledCoeffA1 μ lam α c₀ κ η D₁ D₂ β₁ β₂ 0 kSq =
        2 * β₁ * β₂ * (κ / η) * (2 * μ + lam) * kSq ^ 2 ∧
      printedA1 ≠ uncoupledCoeffA1 μ lam α c₀ κ η D₁ D₂ β₁ β₂ 0 kSq := by
  intro printedA1
  have hdiff : printedA1 - uncoupledCoeffA1 μ lam α c₀ κ η D₁ D₂ β₁ β₂ 0 kSq =
      2 * β₁ * β₂ * (κ / η) * (2 * μ + lam) * kSq ^ 2 := by
    dsimp only [printedA1]
    rw [uncoupledCoeffA1_def, betaC_beta3_zero hβ₂, betaDC_beta3_zero D₁ D₂ hβ₂]
    ring
  refine ⟨hdiff, ?_⟩
  intro heq
  have h0 : 2 * β₁ * β₂ * (κ / η) * (2 * μ + lam) * kSq ^ 2 = 0 := by linarith
  have hne : 2 * β₁ * β₂ * (κ / η) * (2 * μ + lam) * kSq ^ 2 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hβ₁)
      hβ₂) (div_ne_zero hκ hη)) hL) (pow_ne_zero 2 hk)
  exact hne h0

/-- Unconditional strict positivity of all uncoupled coefficients `A₄..A₀` (and `A₅` when `ρ > 0`)
at `β₃ = 0` for all positive parameters `β₁, β₂, D₁, D₂, c₀, κ, η, k², 2 μ + λ > 0` and
`0 ≤ ρ` (`z-for-arxiv.tex:673-674`). -/
theorem uncoupled_beta3_zero_coeff_pos {ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ kSq : ℝ}
    (hρ : 0 ≤ ρ) (hL : 0 < 2 * μ + lam) (hc₀ : 0 < c₀) (hκ : 0 < κ)
    (hη : 0 < η) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hk : 0 < kSq) :
    (0 < ρ → 0 < uncoupledCoeffA4 ρ c₀ κ η D₁ D₂ β₁ β₂ 0 kSq) ∧
      0 < uncoupledCoeffA3 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ 0 kSq ∧
      0 < uncoupledCoeffA2 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ 0 kSq ∧
      0 < uncoupledCoeffA1 μ lam α c₀ κ η D₁ D₂ β₁ β₂ 0 kSq ∧
      0 < uncoupledCoeffA0 μ lam κ η D₁ D₂ β₁ β₂ 0 kSq := by
  have hbC : betaC β₂ 0 = -(1 + β₂ ^ 2) := betaC_beta3_zero hβ₂.ne'
  have hbDC : betaDC D₁ D₂ β₂ 0 = -(D₂ + D₁ * β₂ ^ 2) := betaDC_beta3_zero D₁ D₂ hβ₂.ne'
  refine ⟨fun hρ_pos ↦ ?_, ?_, ?_, ?_, ?_⟩
  · rw [uncoupledCoeffA4_def, hbC]
    have h1 : 0 < ρ * (c₀ * (D₁ + D₂) + κ / η) * kSq := by positivity
    have h2 : 0 < ρ * c₀ * β₁ * (1 + β₂ ^ 2) := by positivity
    linarith
  · rw [uncoupledCoeffA3_def, hbC, hbDC]
    have hM : 0 < (c₀ * (2 * μ + lam) + α ^ 2) * kSq := by
      have : 0 < c₀ * (2 * μ + lam) := mul_pos hc₀ hL
      positivity
    have h1 : 0 ≤ ρ * (κ / η * (D₁ + D₂) + c₀ * D₁ * D₂) * kSq ^ 2 := by positivity
    have h2 : 0 ≤ ρ * c₀ * β₁ * (D₂ + D₁ * β₂ ^ 2) * kSq := by positivity
    have h3 : 0 ≤ κ * ρ / η * β₁ * (1 + β₂ ^ 2) * kSq := by positivity
    have h4 : 0 ≤ ρ * c₀ * β₁ ^ 2 * (β₂ + 0) ^ 2 := by positivity
    linarith
  · rw [uncoupledCoeffA2_def, hbC, hbDC]
    have h1 : 0 ≤ κ * ρ / η * D₁ * D₂ * kSq ^ 3 := by positivity
    have h2 : 0 ≤ (c₀ * (2 * μ + lam) + α ^ 2) * (D₁ + D₂) * kSq ^ 2 := by
      have : 0 < c₀ * (2 * μ + lam) := mul_pos hc₀ hL
      positivity
    have h3 : 0 < κ / η * (2 * μ + lam) * kSq ^ 2 := by positivity
    have h4 : 0 ≤ κ * ρ / η * β₁ * (D₂ + D₁ * β₂ ^ 2) * kSq ^ 2 := by positivity
    have h5 : 0 ≤ κ * ρ / η * β₁ ^ 2 * (β₂ + 0) ^ 2 * kSq := by positivity
    have h6 : 0 ≤ (c₀ * (2 * μ + lam) + α ^ 2) * β₁ * (1 + β₂ ^ 2) * kSq := by
      have : 0 < c₀ * (2 * μ + lam) := mul_pos hc₀ hL
      positivity
    linarith
  · rw [uncoupledCoeffA1_def, hbC, hbDC]
    have hM : 0 < c₀ * (2 * μ + lam) + α ^ 2 := by
      have : 0 < c₀ * (2 * μ + lam) := mul_pos hc₀ hL
      positivity
    have h1 : 0 < (κ / η * (2 * μ + lam) * (D₁ + D₂) +
        (c₀ * (2 * μ + lam) + α ^ 2) * D₁ * D₂) * kSq ^ 3 := by positivity
    have h2 : 0 ≤ ((c₀ * (2 * μ + lam) + α ^ 2) * β₁ * (D₂ + D₁ * β₂ ^ 2) +
        κ / η * (2 * μ + lam) * β₁ * (1 + β₂ ^ 2)) * kSq ^ 2 := by positivity
    have h3 : 0 ≤ (c₀ * (2 * μ + lam) + α ^ 2) * β₁ ^ 2 * (β₂ + 0) ^ 2 * kSq := by positivity
    linarith
  · rw [uncoupledCoeffA0_def, quadA0_def, hbDC]
    have hfac : 0 < κ / η * (2 * μ + lam) * kSq ^ 2 := by positivity
    have hquad : 0 < D₁ * D₂ * kSq ^ 2 + β₁ * (D₂ + D₁ * β₂ ^ 2) * kSq +
        β₁ ^ 2 * (β₂ + 0) ^ 2 := by positivity
    have hgoal : D₁ * D₂ * kSq ^ 2 - β₁ * -(D₂ + D₁ * β₂ ^ 2) * kSq + β₁ ^ 2 * (β₂ + 0) ^ 2 =
        D₁ * D₂ * kSq ^ 2 + β₁ * (D₂ + D₁ * β₂ ^ 2) * kSq + β₁ ^ 2 * (β₂ + 0) ^ 2 := by ring
    rw [hgoal]
    exact mul_pos hfac hquad

/-- Exact factorization of the uncoupled (`γ = 0`) dispersion polynomial at `β₃ = 0` (`β₂ ≠ 0`)
into two stable linear reaction-diffusion factors `(φ + D₁ k² + β₁) (φ + D₂ k² + β₁ β₂²)` and
`poroelasticCubic`. -/
theorem uncoupledPolyP2_beta3_zero_factor (ρ μ lam α c₀ κ η D₁ D₂ β₁ : ℝ) {β₂ : ℝ}
    (hβ₂ : β₂ ≠ 0) (kSq : ℝ) :
    uncoupledPolyP2 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ 0 kSq =
      (X + C (D₁ * kSq + β₁)) * (X + C (D₂ * kSq + β₁ * β₂ ^ 2)) *
        poroelasticCubic ρ μ lam α c₀ κ η kSq := by
  rw [uncoupledPolyP2_def, poroelasticCubic_def, mul_linear_mul_degree3Poly]
  congr 1
  · rw [uncoupledCoeffA5_def]
  · rw [uncoupledCoeffA4_def, betaC_beta3_zero hβ₂]; ring
  · rw [uncoupledCoeffA3_def, betaC_beta3_zero hβ₂, betaDC_beta3_zero D₁ D₂ hβ₂]; ring
  · rw [uncoupledCoeffA2_def, betaC_beta3_zero hβ₂, betaDC_beta3_zero D₁ D₂ hβ₂]; ring
  · rw [uncoupledCoeffA1_def, betaC_beta3_zero hβ₂, betaDC_beta3_zero D₁ D₂ hβ₂]; ring
  · rw [uncoupledCoeffA0_def, quadA0_def, betaDC_beta3_zero D₁ D₂ hβ₂]; ring

/-- Full Hurwitz stability of `uncoupledPolyP2` at `β₃ = 0` for all `ρ, 2 μ + λ, α, c₀, κ, η,
D₁, D₂, β₁, β₂, k² > 0` (`z-for-arxiv.tex:673-674`). -/
theorem uncoupledPolyP2_beta3_zero_isHurwitzStable {ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ kSq : ℝ}
    (hρ : 0 < ρ) (hL : 0 < 2 * μ + lam) (hα : 0 < α) (hc₀ : 0 < c₀) (hκ : 0 < κ)
    (hη : 0 < η) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hk : 0 < kSq) :
    (uncoupledPolyP2 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ 0 kSq).IsHurwitzStable := by
  rw [uncoupledPolyP2_beta3_zero_factor ρ μ lam α c₀ κ η D₁ D₂ β₁ hβ₂.ne' kSq]
  have hf1 : 0 < D₁ * kSq + β₁ := by positivity
  have hf2 : 0 < D₂ * kSq + β₁ * β₂ ^ 2 := by positivity
  exact isHurwitzStable_mul
    (isHurwitzStable_mul (isHurwitzStable_X_add_C hf1) (isHurwitzStable_X_add_C hf2))
    (poroelasticCubic_isHurwitzStable hρ hL hα hc₀ hκ hη hk)

/-- Quasistatic (`ρ = 0`) degree-3 Hurwitz stability of `uncoupledPolyP2` at `β₃ = 0` for all
`2 μ + λ, c₀, κ, η, D₁, D₂, β₁, β₂, k² > 0` and all `α : ℝ`. -/
theorem uncoupledPolyP2_beta3_zero_rho_zero_isHurwitzStable
    {μ lam α c₀ κ η D₁ D₂ β₁ β₂ kSq : ℝ} (hL : 0 < 2 * μ + lam) (hc₀ : 0 < c₀)
    (hκ : 0 < κ) (hη : 0 < η) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hk : 0 < kSq) :
    (uncoupledPolyP2 0 μ lam α c₀ κ η D₁ D₂ β₁ β₂ 0 kSq).IsHurwitzStable := by
  rw [uncoupledPolyP2_beta3_zero_factor 0 μ lam α c₀ κ η D₁ D₂ β₁ hβ₂.ne' kSq,
    poroelasticCubic_def, degree3Poly_def]
  simp only [zero_mul, map_zero, zero_add]
  have hf1 : 0 < D₁ * kSq + β₁ := by positivity
  have hf2 : 0 < D₂ * kSq + β₁ * β₂ ^ 2 := by positivity
  have ha : 0 < (c₀ * (2 * μ + lam) + α ^ 2) * kSq := by
    have : 0 < c₀ * (2 * μ + lam) := mul_pos hc₀ hL
    positivity
  have hb : 0 < κ / η * (2 * μ + lam) * kSq ^ 2 := by positivity
  exact isHurwitzStable_mul
    (isHurwitzStable_mul (isHurwitzStable_X_add_C hf1) (isHurwitzStable_X_add_C hf2))
    (isHurwitzStable_C_mul_X_add_C ha hb)

/-- **Coupled instability witness at `β₃ = 0` (`z-for-arxiv.tex:690`)**:
with baseline parameters (`γ = baselineGamma > 0`) and `θ = thetaCoupling1 (10¹¹)`, `A₃^(3)(1) < 0`
at `β₃ = 0`, bypassing uncoupled stability. -/
theorem coupled_beta3_zero_instability_witness :
    let μ := shearModulus baselineE baselineNu
    let lam := lameFirstParam baselineE baselineNu
    let θ := thetaCoupling1 ((10 : ℝ) ^ 11)
    let p := degree5Poly
      (uncoupledCoeffA5 baselineRho baselineC0)
      (uncoupledCoeffA4 baselineRho baselineC0 baselineKappa baselineEta baselineD1 baselineD2
        baselineBeta1 baselineBeta2 0 1)
      (coeffA3Iso baselineRho μ lam baselineAlpha baselineC0 baselineKappa baselineEta baselineD1
        baselineD2 baselineBeta1 baselineBeta2 0 baselineGamma θ.1 θ.2 1)
      (coeffA2Iso baselineRho μ lam baselineAlpha baselineC0 baselineKappa baselineEta baselineD1
        baselineD2 baselineBeta1 baselineBeta2 0 baselineGamma θ.1 θ.2 1)
      (coeffA1Iso μ lam baselineAlpha baselineC0 baselineKappa baselineEta baselineD1 baselineD2
        baselineBeta1 baselineBeta2 0 baselineGamma θ.1 θ.2 1)
      (uncoupledCoeffA0 μ lam baselineKappa baselineEta baselineD1 baselineD2 baselineBeta1
        baselineBeta2 0 1)
    coeffA3Iso baselineRho μ lam baselineAlpha baselineC0 baselineKappa baselineEta baselineD1
      baselineD2 baselineBeta1 baselineBeta2 0 baselineGamma θ.1 θ.2 1 < 0 ∧
    ¬ p.IsHurwitzStable := by
  intro μ lam θ p
  have hμ : μ = 3000000 / 299 := by
    dsimp [μ]; rw [shearModulus_def, baselineE_def, baselineNu_def]; norm_num
  have hlam : lam = 297000000 / 299 := by
    dsimp [lam]; rw [lameFirstParam_def, baselineE_def, baselineNu_def]; norm_num
  have hβ₂ : baselineBeta2 ≠ 0 := baseline_parameters_pos.2.2.2.1.ne'
  have hA3 : coeffA3Iso baselineRho μ lam baselineAlpha baselineC0 baselineKappa baselineEta
      baselineD1 baselineD2 baselineBeta1 baselineBeta2 0 baselineGamma θ.1 θ.2 1 < 0 := by
    rw [coeffA3_beta3_zero _ _ _ _ _ _ _ _ _ _ hβ₂]
    dsimp only [θ]; rw [thetaCoupling1_def, hμ, hlam]
    norm_num [baselineRho_def, baselineKappa_def, baselineEta_def, baselineD1_def, baselineD2_def,
      baselineC0_def, baselineAlpha_def, baselineGamma_def, baselineBeta1_def, baselineBeta2_def]
  have hρ : 0 < baselineRho := baseline_parameters_pos.2.2.2.2.2.2.2.1
  have hc₀ : 0 < baselineC0 := baseline_parameters_pos.2.2.2.2.2.2.2.2.1
  have hA5 : 0 < uncoupledCoeffA5 baselineRho baselineC0 := uncoupledCoeffA5_pos hρ hc₀
  exact ⟨hA3, not_isHurwitzStable_degree5Poly_of_a3_neg hA5 _ _ _ _ _ hA3⟩

end Beta3Zero

/-! ### 3. Degenerate Case `β₂ = 0` (`z-for-arxiv.tex:635-676`, Erratum Disproof & Repair) -/

section Beta2Zero

/-- Simplification `betaC 0 β₃ = 1 - β₃²` when `β₃ ≠ 0`. -/
theorem betaC_beta2_zero {β₃ : ℝ} (hβ₃ : β₃ ≠ 0) :
    betaC 0 β₃ = 1 - β₃ ^ 2 := by
  rw [betaC_def]
  field_simp [hβ₃]
  ring

/-- Simplification `betaDC D₁ D₂ 0 β₃ = D₂ - D₁ β₃²` when `β₃ ≠ 0`. -/
theorem betaDC_beta2_zero (D₁ D₂ : ℝ) {β₃ : ℝ} (hβ₃ : β₃ ≠ 0) :
    betaDC D₁ D₂ 0 β₃ = D₂ - D₁ * β₃ ^ 2 := by
  rw [betaDC_def]
  field_simp [hβ₃]
  ring

/-- Exact `β₂ = 0` (`β₃ ≠ 0`) coefficient `A₄^(2)(k²)` (`z-for-arxiv.tex:639`). -/
theorem coeffA4_beta2_zero (ρ c₀ κ η D₁ D₂ β₁ : ℝ) {β₃ : ℝ} (hβ₃ : β₃ ≠ 0) (kSq : ℝ) :
    coeffA4 ρ c₀ κ η D₁ D₂ β₁ 0 β₃ kSq =
      ((ρ * (c₀ * (D₁ + D₂) + κ / η) * kSq - ρ * c₀ * β₁ * (1 - β₃ ^ 2) : ℝ) : ℂ) := by
  rw [coeffA4_def, betaC_beta2_zero hβ₃]

/-- Exact `β₂ = 0` (`β₃ ≠ 0`) isotropic coefficient `A₃^(2)(k²)` (`z-for-arxiv.tex:641-643`). -/
theorem coeffA3_beta2_zero (ρ μ lam α c₀ κ η D₁ D₂ β₁ : ℝ) {β₃ : ℝ} (hβ₃ : β₃ ≠ 0)
    (γ θ₁ θ₂ kSq : ℝ) :
    coeffA3Iso ρ μ lam α c₀ κ η D₁ D₂ β₁ 0 β₃ γ θ₁ θ₂ kSq =
      ρ * (κ / η * (D₁ + D₂) + c₀ * D₁ * D₂) * kSq ^ 2 +
        (c₀ * (2 * μ + lam) + α ^ 2 - ρ * c₀ * β₁ * (D₂ - D₁ * β₃ ^ 2) -
          κ * ρ / η * β₁ * (1 - β₃ ^ 2) +
          γ * c₀ * (β₃ * θ₁ + β₃⁻¹ * θ₂)) * kSq +
        c₀ * ρ * β₁ ^ 2 * β₃ ^ 2 := by
  rw [coeffA3Iso_def, betaC_beta2_zero hβ₃, betaDC_beta2_zero D₁ D₂ hβ₃]
  have hid : β₃ / (0 + β₃) ^ 2 = β₃⁻¹ := by field_simp [hβ₃]; ring
  rw [hid]
  ring

/-- Exact `β₂ = 0` (`β₃ ≠ 0`) isotropic coefficient `A₂^(2)(k²)` (`z-for-arxiv.tex:646-652`). -/
theorem coeffA2_beta2_zero (ρ μ lam α c₀ κ η D₁ D₂ β₁ : ℝ) {β₃ : ℝ} (hβ₃ : β₃ ≠ 0)
    (γ θ₁ θ₂ kSq : ℝ) :
    coeffA2Iso ρ μ lam α c₀ κ η D₁ D₂ β₁ 0 β₃ γ θ₁ θ₂ kSq =
      κ * ρ / η * D₁ * D₂ * kSq ^ 3 +
        ((c₀ * (2 * μ + lam) + α ^ 2) * (D₁ + D₂) + κ / η * (2 * μ + lam) -
          κ * ρ / η * β₁ * (D₂ - D₁ * β₃ ^ 2) +
          γ * (κ / η * (β₃ * θ₁ + β₃⁻¹ * θ₂) + c₀ * (β₃ * θ₁ * D₂ + β₃⁻¹ * θ₂ * D₁))) *
          kSq ^ 2 +
        (κ * ρ / η * β₁ ^ 2 * β₃ ^ 2 - (c₀ * (2 * μ + lam) + α ^ 2) * β₁ * (1 - β₃ ^ 2) +
          γ * c₀ * (-2 * β₁ * β₃ * θ₂ + β₁ * β₃ * θ₁ + β₁ * β₃ ^ 3 * θ₁ -
            β₁ * θ₂ / β₃)) * kSq := by
  rw [coeffA2Iso_def, betaC_beta2_zero hβ₃, betaDC_beta2_zero D₁ D₂ hβ₃]
  have hid1 : β₃ / (0 + β₃) ^ 2 = β₃⁻¹ := by field_simp [hβ₃]; ring
  have hid2 : β₁ * β₃ * (β₃ - 0) / (0 + β₃) ^ 3 * θ₂ = β₁ * θ₂ / β₃ := by
    field_simp [hβ₃]; ring
  rw [hid1, hid2]
  ring

/-- Exact `β₂ = 0` (`β₃ ≠ 0`) isotropic coefficient `A₁^(2)(k²)` (`z-for-arxiv.tex:655-665`). -/
theorem coeffA1_beta2_zero (μ lam α c₀ κ η D₁ D₂ β₁ : ℝ) {β₃ : ℝ} (hβ₃ : β₃ ≠ 0)
    (γ θ₁ θ₂ kSq : ℝ) :
    coeffA1Iso μ lam α c₀ κ η D₁ D₂ β₁ 0 β₃ γ θ₁ θ₂ kSq =
      (κ / η * (2 * μ + lam) * (D₁ + D₂) + (c₀ * (2 * μ + lam) + α ^ 2) * D₁ * D₂ +
        γ * κ / η * (β₃ * θ₁ * D₂ + β₃⁻¹ * θ₂ * D₁)) * kSq ^ 3 -
        (γ * κ / η * (2 * β₁ * β₃ * θ₂ - β₁ * β₃ * θ₁ - β₁ * β₃ ^ 3 * θ₁ +
            β₁ * θ₂ / β₃) +
          (c₀ * (2 * μ + lam) + α ^ 2) * β₁ * (D₂ - D₁ * β₃ ^ 2) +
          κ / η * (2 * μ + lam) * β₁ * (1 - β₃ ^ 2)) * kSq ^ 2 +
        (c₀ * (2 * μ + lam) + α ^ 2) * β₁ ^ 2 * β₃ ^ 2 * kSq := by
  rw [coeffA1Iso_def, betaC_beta2_zero hβ₃, betaDC_beta2_zero D₁ D₂ hβ₃]
  have hid1 : β₃ / (0 + β₃) ^ 2 = β₃⁻¹ := by field_simp [hβ₃]; ring
  have hid2 : β₁ * β₃ * (β₃ - 0) / (0 + β₃) ^ 3 * θ₂ = β₁ * θ₂ / β₃ := by
    field_simp [hβ₃]; ring
  rw [hid1, hid2]
  ring

/-- Exact `β₂ = 0` (`β₃ ≠ 0`) coefficient `A₀^(2)(k²)` (`z-for-arxiv.tex:668`). -/
theorem coeffA0_beta2_zero (μ lam κ η D₁ D₂ β₁ : ℝ) {β₃ : ℝ} (hβ₃ : β₃ ≠ 0) (kSq : ℝ) :
    coeffA0 μ lam κ η D₁ D₂ β₁ 0 β₃ kSq =
      ((κ / η * (2 * μ + lam) * kSq ^ 2 *
        (D₁ * D₂ * kSq ^ 2 - β₁ * (D₂ - D₁ * β₃ ^ 2) * kSq + β₁ ^ 2 * β₃ ^ 2) : ℝ) : ℂ) := by
  rw [coeffA0_def, betaDC_beta2_zero D₁ D₂ hβ₃]
  push_cast
  ring

/-- Homogeneous stability `(2.2)` at `β₂ = 0` (`β₃ > 0`) holds if and only if `1 < β₃`. -/
theorem beta2_zero_hom_iff {β₃ : ℝ} (hβ₃ : 0 < β₃) :
    β₃ - 0 < (0 + β₃) ^ 3 ↔ 1 < β₃ := by
  have hid : (0 + β₃) ^ 3 - (β₃ - 0) = β₃ * (β₃ - 1) * (β₃ + 1) := by ring
  constructor <;> intro h
  · have hpos : 0 < β₃ * (β₃ - 1) * (β₃ + 1) := by linarith
    have hbp : 0 < β₃ * (β₃ + 1) := by positivity
    nlinarith
  · have hpos : 0 < β₃ * (β₃ - 1) * (β₃ + 1) := by positivity
    linarith

/-- **Section 2.4 incompatibility lemma (`z-for-arxiv.tex:673-676`)**:
under `0 < β₃`, the claimed condition `β₃ < √(min 1 (D₂ / D₁))` implies `β₃ < 1`, directly
contradicting homogeneous stability `(2.2)` (`1 < β₃`). -/
theorem beta2_zero_claimed_cond_incompatible_with_hom {D₁ D₂ β₃ : ℝ}
    (hβ₃ : 0 < β₃) (hhom : β₃ - 0 < (0 + β₃) ^ 3)
    (hclaimed : β₃ < Real.sqrt (min 1 (D₂ / D₁))) : False := by
  have hgt1 : 1 < β₃ := (beta2_zero_hom_iff hβ₃).mp hhom
  have hle1 : Real.sqrt (min 1 (D₂ / D₁)) ≤ 1 := by
    calc Real.sqrt (min 1 (D₂ / D₁)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (min_le_left _ _)
      _ = 1 := Real.sqrt_one
  linarith

/-- **Refutation of the `β₂ = 0` `iff` claim (`z-for-arxiv.tex:673-676`)**:
with baseline mechanical/fluid parameters and `γ = 0`, `0 < β₃ < √(min 1 (D₂ / D₁))` is:
1. **Not necessary** (even alongside `(2.2)`): `D₁ = 1, D₂ = 25, β₁ = 1, β₂ = 0, β₃ = 2` satisfies
   `(2.2)` and violates `β₃ < √(min 1 (D₂ / D₁))`, yet at `k² = 1 / 2` has `A₀ < 0`, fails
   Hurwitz stability (`ρ > 0` and `ρ = 0`), and admits a positive real root `φ > 0`;
2. **Not sufficient for `A₀ < 0` Turing patterning**: `D₁ = 1, D₂ = 1, β₁ = 1, β₂ = 0, β₃ = 1 / 2`
   satisfies `0 < β₃ < √(min 1 (D₂ / D₁))`, yet `A₀(k²) ≥ 0` for all `k² ≥ 0` (`A₀(k²) > 0` for all
   `k² > 0`), and at `ρ = 0, k² = 1` the dispersion polynomial is Hurwitz stable (`β₃ < 1` violates
   homogeneous stability `(2.2)`, so unstable modes still exist at small `k² > 0`). -/
theorem beta2_zero_claimed_iff_disproof :
    let μ := shearModulus baselineE baselineNu
    let lam := lameFirstParam baselineE baselineNu
    (let D₁ : ℝ := 1; let D₂ : ℝ := 25; let β₁ : ℝ := 1; let β₃ : ℝ := 2
      let p₅ := uncoupledPolyP2 baselineRho μ lam baselineAlpha baselineC0 baselineKappa
        baselineEta D₁ D₂ β₁ 0 β₃ (1 / 2)
      let p₃ := uncoupledPolyP2 0 μ lam baselineAlpha baselineC0 baselineKappa
        baselineEta D₁ D₂ β₁ 0 β₃ (1 / 2)
      (β₃ - 0 < (0 + β₃) ^ 3) ∧
      ¬ (β₃ < Real.sqrt (min 1 (D₂ / D₁))) ∧
      uncoupledCoeffA0 μ lam baselineKappa baselineEta D₁ D₂ β₁ 0 β₃ (1 / 2) < 0 ∧
      ¬ p₅.IsHurwitzStable ∧ ¬ p₃.IsHurwitzStable ∧
      (∃ φ : ℝ, 0 < φ ∧ p₅.eval φ = 0)) ∧
    (let D₁ : ℝ := 1; let D₂ : ℝ := 1; let β₁ : ℝ := 1; let β₃ : ℝ := 1 / 2
      (0 < β₃ ∧ β₃ < Real.sqrt (min 1 (D₂ / D₁))) ∧
      (∀ kSq : ℝ, 0 ≤ kSq →
        0 ≤ uncoupledCoeffA0 μ lam baselineKappa baselineEta D₁ D₂ β₁ 0 β₃ kSq) ∧
      (∀ kSq : ℝ, 0 < kSq →
        0 < uncoupledCoeffA0 μ lam baselineKappa baselineEta D₁ D₂ β₁ 0 β₃ kSq) ∧
      (uncoupledPolyP2 0 μ lam baselineAlpha baselineC0 baselineKappa baselineEta
        D₁ D₂ β₁ 0 β₃ 1).IsHurwitzStable) := by
  intro μ lam
  have hμ : μ = 3000000 / 299 := by
    dsimp [μ]; rw [shearModulus_def, baselineE_def, baselineNu_def]; norm_num
  have hlam : lam = 297000000 / 299 := by
    dsimp [lam]; rw [lameFirstParam_def, baselineE_def, baselineNu_def]; norm_num
  have hμ_pos : 0 < μ := baseline_parameters_pos.2.2.2.2.2.1
  have hlam_pos : 0 < lam := baseline_parameters_pos.2.2.2.2.2.2.1
  have hρ_pos : 0 < baselineRho := baseline_parameters_pos.2.2.2.2.2.2.2.1
  have hc₀_pos : 0 < baselineC0 := baseline_parameters_pos.2.2.2.2.2.2.2.2.1
  have hκ_pos : 0 < baselineKappa := baseline_parameters_pos.2.2.2.2.2.2.2.2.2.1
  have hη_pos : 0 < baselineEta := baseline_parameters_pos.2.2.2.2.2.2.2.2.2.2.2.1
  have hL : 0 < 2 * μ + lam := by linarith
  refine ⟨?_, ?_⟩
  · intro D₁ D₂ β₁ β₃ p₅ p₃
    have hnot : ¬ (β₃ < Real.sqrt (min 1 (D₂ / D₁))) := by
      have hsq : Real.sqrt (min 1 (D₂ / D₁)) = 1 := by
        rw [show min (1 : ℝ) (D₂ / D₁) = 1 from by dsimp [D₁, D₂]; norm_num, Real.sqrt_one]
      rw [hsq]
      norm_num [β₃]
    have hA0 : uncoupledCoeffA0 μ lam baselineKappa baselineEta D₁ D₂ β₁ 0 β₃ (1 / 2) < 0 := by
      rw [uncoupledCoeffA0_def, quadA0_def, betaDC_beta2_zero D₁ D₂ (by norm_num [β₃]), hμ, hlam]
      norm_num [D₁, D₂, β₁, β₃, baselineKappa_def, baselineEta_def]
    have hp5_lc : 0 < p₅.leadingCoeff := by
      dsimp only [p₅]; rw [uncoupledPolyP2_def]
      exact degree5Poly_leadingCoeff_pos (uncoupledCoeffA5_pos hρ_pos hc₀_pos) _ _ _ _ _
    have hp5_c0 : p₅.coeff 0 < 0 := by
      dsimp only [p₅]; rw [uncoupledPolyP2_def, degree5Poly_def]
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      simpa using hA0
    have hp3_not : ¬ p₃.IsHurwitzStable := by
      dsimp only [p₃]
      rw [uncoupledPolyP2_rho_zero,
        degree3_routhHurwitz_iff (uncoupledCoeffA3_rho_zero_pos hL hc₀_pos (by norm_num))]
      intro ⟨⟨_, _, hA0_pos⟩, _⟩
      linarith
    exact ⟨by norm_num [β₃], hnot, hA0, not_isHurwitzStable_of_coeff0_neg hp5_lc hp5_c0,
      hp3_not, exists_pos_real_root_of_coeff0_neg hp5_lc hp5_c0⟩
  · intro D₁ D₂ β₁ β₃
    have hmin : Real.sqrt (min 1 (D₂ / D₁)) = 1 := by
      rw [show min (1 : ℝ) (D₂ / D₁) = 1 from by dsimp [D₁, D₂]; norm_num, Real.sqrt_one]
    have hquad_pos : ∀ kSq : ℝ, 0 < quadA0 D₁ D₂ β₁ 0 β₃ kSq := fun kSq ↦ by
      rw [quadA0_def, betaDC_beta2_zero D₁ D₂ (by norm_num [β₃])]
      have hsq : (kSq - 3 / 8) ^ 2 + 7 / 64 =
          D₁ * D₂ * kSq ^ 2 - β₁ * (D₂ - D₁ * β₃ ^ 2) * kSq + β₁ ^ 2 * (0 + β₃) ^ 2 := by
        norm_num [D₁, D₂, β₁, β₃]; ring
      rw [← hsq]
      have hsq_nn : 0 ≤ (kSq - 3 / 8) ^ 2 := sq_nonneg _
      linarith
    refine ⟨⟨by norm_num [β₃], by rw [hmin]; norm_num [β₃]⟩, fun kSq _ ↦ ?_,
      fun kSq hk ↦ ?_, ?_⟩
    · rw [uncoupledCoeffA0_def]; have hq := (hquad_pos kSq).le; positivity
    · rw [uncoupledCoeffA0_def]; have hq := hquad_pos kSq; positivity
    · have hbC : betaC 0 β₃ = 1 - β₃ ^ 2 := betaC_beta2_zero (by norm_num [β₃])
      have hbDC : betaDC D₁ D₂ 0 β₃ = D₂ - D₁ * β₃ ^ 2 := betaDC_beta2_zero D₁ D₂ (by norm_num [β₃])
      have hA3_eq : uncoupledCoeffA3 0 μ lam baselineAlpha baselineC0 baselineKappa baselineEta
          D₁ D₂ β₁ 0 β₃ 1 = 30300299 / 29900 := by
        rw [uncoupledCoeffA3_def, hbC, hbDC, hμ, hlam]
        norm_num [D₁, D₂, β₁, β₃, baselineC0_def, baselineAlpha_def, baselineKappa_def,
          baselineEta_def]
      have hA2_eq : uncoupledCoeffA2 0 μ lam baselineAlpha baselineC0 baselineKappa baselineEta
          D₁ D₂ β₁ 0 β₃ 1 = 32724299 / 23920 := by
        rw [uncoupledCoeffA2_def, hbC, hbDC, hμ, hlam]
        norm_num [D₁, D₂, β₁, β₃, baselineC0_def, baselineAlpha_def, baselineKappa_def,
          baselineEta_def]
      have hA1_eq : uncoupledCoeffA1 μ lam baselineAlpha baselineC0 baselineKappa baselineEta
          D₁ D₂ β₁ 0 β₃ 1 = 37875299 / 59800 := by
        rw [uncoupledCoeffA1_def, hbC, hbDC, hμ, hlam]
        norm_num [D₁, D₂, β₁, β₃, baselineC0_def, baselineAlpha_def, baselineKappa_def,
          baselineEta_def]
      have hA0_eq : uncoupledCoeffA0 μ lam baselineKappa baselineEta D₁ D₂ β₁ 0 β₃ 1 =
          15150 / 299 := by
        rw [uncoupledCoeffA0_def, quadA0_def, hbDC, hμ, hlam]
        norm_num [D₁, D₂, β₁, β₃, baselineKappa_def, baselineEta_def]
      rw [uncoupledPolyP2_rho_zero,
        degree3_routhHurwitz_iff (uncoupledCoeffA3_rho_zero_pos hL hc₀_pos zero_lt_one),
        hA3_eq, hA2_eq, hA1_eq, hA0_eq]
      norm_num

/-- **Sharp `β₂ = 0` uncoupled Turing instability equivalence (repair of
`z-for-arxiv.tex:673-676`)**:
for `β₁, β₃, D₁, D₂, κ, η, 2 μ + λ > 0`, `∃ k² > 0, A₀(k²) < 0` holds if and only if
`2 √(D₁ D₂) β₃ < D₂ - D₁ β₃²` (equivalently `β₃ < (√2 - 1) √(D₂ / D₁)`). -/
theorem beta2_zero_turing_a0_iff {μ lam κ η D₁ D₂ β₁ β₃ : ℝ}
    (hL : 0 < 2 * μ + lam) (hκ : 0 < κ) (hη : 0 < η)
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hβ₁ : 0 < β₁) (hβ₃ : 0 < β₃) :
    (∃ kSq : ℝ, 0 < kSq ∧ uncoupledCoeffA0 μ lam κ η D₁ D₂ β₁ 0 β₃ kSq < 0) ↔
      2 * Real.sqrt (D₁ * D₂) * β₃ < D₂ - D₁ * β₃ ^ 2 := by
  rw [exists_kSq_pos_uncoupledCoeffA0_neg_iff hL hκ hη hD₁ hD₂ hβ₁ (by linarith),
    betaDC_beta2_zero D₁ D₂ hβ₃.ne']
  have hsq : (2 * Real.sqrt (D₁ * D₂) * β₃) ^ 2 = 4 * D₁ * D₂ * β₃ ^ 2 := by
    have hmul : (2 * Real.sqrt (D₁ * D₂) * β₃) ^ 2 =
        4 * (Real.sqrt (D₁ * D₂)) ^ 2 * β₃ ^ 2 := by ring
    rw [hmul, Real.sq_sqrt (mul_pos hD₁ hD₂).le]
    ring
  have hr_pos : 0 < 2 * Real.sqrt (D₁ * D₂) * β₃ := by
    have hsq_pos : 0 < Real.sqrt (D₁ * D₂) := Real.sqrt_pos.mpr (mul_pos hD₁ hD₂)
    positivity
  constructor
  · rintro ⟨h28, hdisc⟩
    have h28' : 0 < β₃ * (D₂ - D₁ * β₃ ^ 2) := by
      have hid : D₂ * (β₃ - 0) - D₁ * (0 + β₃) ^ 3 = β₃ * (D₂ - D₁ * β₃ ^ 2) := by ring
      linarith
    have hu : 0 < D₂ - D₁ * β₃ ^ 2 := pos_of_mul_pos_right h28' hβ₃.le
    have hdisc' : (2 * Real.sqrt (D₁ * D₂) * β₃) ^ 2 < (D₂ - D₁ * β₃ ^ 2) ^ 2 := by
      have hid : 4 * D₁ * D₂ * (0 + β₃) ^ 2 = (2 * Real.sqrt (D₁ * D₂) * β₃) ^ 2 := by
        rw [hsq]; ring
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 hu.le hdisc'
  · intro hlt
    have hu : 0 < D₂ - D₁ * β₃ ^ 2 := lt_trans hr_pos hlt
    have h28 : 0 < D₂ * (β₃ - 0) - D₁ * (0 + β₃) ^ 3 := by
      have hid : D₂ * (β₃ - 0) - D₁ * (0 + β₃) ^ 3 = β₃ * (D₂ - D₁ * β₃ ^ 2) := by ring
      rw [hid]
      exact mul_pos hβ₃ hu
    have hdisc' : (2 * Real.sqrt (D₁ * D₂) * β₃) ^ 2 < (D₂ - D₁ * β₃ ^ 2) ^ 2 :=
      pow_lt_pow_left₀ hlt hr_pos.le (by decide : 2 ≠ 0)
    have hdisc : 4 * D₁ * D₂ * (0 + β₃) ^ 2 < (D₂ - D₁ * β₃ ^ 2) ^ 2 := by
      have hid : 4 * D₁ * D₂ * (0 + β₃) ^ 2 = (2 * Real.sqrt (D₁ * D₂) * β₃) ^ 2 := by
        rw [hsq]; ring
      linarith
    exact ⟨h28, hdisc⟩

/-- Combined homogeneous-stability `(2.2)` and uncoupled Turing `A₀ < 0` criterion at `β₂ = 0`. -/
theorem beta2_zero_turing_with_hom_iff {μ lam κ η D₁ D₂ β₁ β₃ : ℝ}
    (hL : 0 < 2 * μ + lam) (hκ : 0 < κ) (hη : 0 < η)
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hβ₁ : 0 < β₁) (hβ₃ : 0 < β₃) :
    ((β₃ - 0 < (0 + β₃) ^ 3) ∧
        (∃ kSq : ℝ, 0 < kSq ∧ uncoupledCoeffA0 μ lam κ η D₁ D₂ β₁ 0 β₃ kSq < 0)) ↔
      (1 < β₃ ∧ 2 * Real.sqrt (D₁ * D₂) * β₃ < D₂ - D₁ * β₃ ^ 2) :=
  and_congr (beta2_zero_hom_iff hβ₃) (beta2_zero_turing_a0_iff hL hκ hη hD₁ hD₂ hβ₁ hβ₃)

end Beta2Zero

end Papers.arxiv_2001_00370
