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

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2001_00370.Model

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linearized Dispersion Relation, Symbol Matrix, and Isotropic Specialization

Formalizes the linearized Fourier–Laplace symbol matrix and dispersion polynomial coefficients
from Section 2.1 of `arXiv:2001.00370`:

1. The transverse shear dispersion polynomial `P₁(φ; k²) = ρ φ² + μ k²` (`shearDispersionPoly`),
   whose complex roots are purely imaginary (`z.re = 0`) for `ρ > 0`, `μ ≥ 0`, `k² ≥ 0`.
2. The fifth-order longitudinal-fluid-chemical dispersion polynomial `P₂(φ; k²)`
   (`dispersionPolyP2`) and its exact coefficients `coeffA5`, …, `coeffA0`.
3. The `(d + 4) × (d + 4)` linearized Fourier–Laplace symbol matrix `symbolMatrix` on
   `Fin d ⊕ Fin 4` around the homogeneous steady state `(w₁₀, w₂₀)` (its determinant factorization
   is proved in `SymbolFactorization.lean`).
4. Specialization to isotropic active stress `Υ = I`, plus exact verification of the missing `c₀`
   factor in the `γ k²` coupling bracket of `A₂` in Section 2.1 (`z-for-arxiv.tex:454-455`).

## Main declarations

* `betaC`, `betaDC`, `shearDispersionPoly`, `shearDispersionEval`,
  `shearDispersionPoly_roots_re_zero`.
* `coeffA5`, `coeffA4`, `coeffA3`, `coeffA2`, `coeffA1`, `coeffA0`, `dispersionPolyP2`,
  `dispersionEvalP2`.
* `symbolElasticBlock`, `symbolUpperRightBlock`, `symbolLowerLeftBlock`, `symbolLowerRightBlock`,
  `symbolMatrix`.
* `coeffA3Iso`, `coeffA2Iso`, `coeffA1Iso`, `coeffA3_iso_eq`, `coeffA2_iso_eq`,
  `coeffA1_iso_eq`, `coeffA2_iso_missing_c0_discrepancy`.

## Source correspondence

- `z-for-arxiv.tex`, Section 2.1 (`eq:la-poly` and preceding and
  following unnumbered dispersion formulas, lines 409–461).

## Formalization Notes

- In Section 2.1 (`z-for-arxiv.tex:454-455`), the `γ k²` active-stress bracket of `A₂(k²)` for
  `Υ = I` omits the factor `c₀` present in the general formula (`z-for-arxiv.tex:435`); see
  `coeffA2_iso_eq` and `coeffA2_iso_missing_c0_discrepancy`.
-/

public section

noncomputable section

namespace Papers.arxiv_2001_00370

open Elasticity Matrix Polynomial
open scoped Matrix

/-! ### 1. Dispersion Coefficients and Transverse Shear Factor `P₁` -/

section DispersionCoefficients

/-- Auxiliary kinetic parameter `((β₃ - β₂) - (β₂ + β₃)³) / (β₂ + β₃)`. -/
def betaC (β₂ β₃ : ℝ) : ℝ :=
  (β₃ - β₂ - (β₂ + β₃) ^ 3) / (β₂ + β₃)

/-- Definitional unfolding of `betaC`. -/
theorem betaC_def (β₂ β₃ : ℝ) :
    betaC β₂ β₃ = (β₃ - β₂ - (β₂ + β₃) ^ 3) / (β₂ + β₃) := by rfl

/-- Auxiliary diffusive-kinetic parameter `(D₂ (β₃ - β₂) - D₁ (β₂ + β₃)³) / (β₂ + β₃)`. -/
def betaDC (D₁ D₂ β₂ β₃ : ℝ) : ℝ :=
  (D₂ * (β₃ - β₂) - D₁ * (β₂ + β₃) ^ 3) / (β₂ + β₃)

/-- Definitional unfolding of `betaDC`. -/
theorem betaDC_def (D₁ D₂ β₂ β₃ : ℝ) :
    betaDC D₁ D₂ β₂ β₃ = (D₂ * (β₃ - β₂) - D₁ * (β₂ + β₃) ^ 3) / (β₂ + β₃) := by rfl

/-- Transverse shear dispersion polynomial `P₁(φ; k²) = ρ φ² + μ k²` over `ℝ`. -/
def shearDispersionPoly (ρ μ kSq : ℝ) : ℝ[X] :=
  C ρ * X ^ 2 + C (μ * kSq)

/-- Definitional unfolding of `shearDispersionPoly`. -/
theorem shearDispersionPoly_def (ρ μ kSq : ℝ) :
    shearDispersionPoly ρ μ kSq = C ρ * X ^ 2 + C (μ * kSq) := by rfl

/-- Complex evaluation `P₁(φ; k²) = ρ φ² + μ k²` over `ℂ`. -/
def shearDispersionEval (ρ μ kSq : ℝ) (φ : ℂ) : ℂ :=
  (ρ : ℂ) * φ ^ 2 + (μ : ℂ) * (kSq : ℂ)

/-- Definitional unfolding of `shearDispersionEval`. -/
theorem shearDispersionEval_def (ρ μ kSq : ℝ) (φ : ℂ) :
    shearDispersionEval ρ μ kSq φ = (ρ : ℂ) * φ ^ 2 + (μ : ℂ) * (kSq : ℂ) := by rfl

/-- `aeval φ (shearDispersionPoly ρ μ kSq) = shearDispersionEval ρ μ kSq φ`. -/
@[simp]
theorem aeval_shearDispersionPoly (ρ μ kSq : ℝ) (φ : ℂ) :
    aeval φ (shearDispersionPoly ρ μ kSq) = shearDispersionEval ρ μ kSq φ := by
  rw [shearDispersionPoly_def, shearDispersionEval_def]
  simp

/-- Every complex root `z` of the transverse shear factor `P₁(z; k²) = ρ z² + μ k² = 0`
(for `ρ > 0`, `μ ≥ 0`, `k² ≥ 0`) is purely imaginary (`z.re = 0`). -/
theorem shearDispersionPoly_roots_re_zero {ρ μ kSq : ℝ}
    (hρ : 0 < ρ) (hμ : 0 ≤ μ) (hk : 0 ≤ kSq) {z : ℂ}
    (hz : aeval z (shearDispersionPoly ρ μ kSq) = 0) : z.re = 0 := by
  rw [aeval_shearDispersionPoly, shearDispersionEval_def] at hz
  have him := congrArg Complex.im hz
  have hre := congrArg Complex.re hz
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_im, zero_mul, add_zero, sq] at him
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_re, zero_mul, sub_zero, sq] at hre
  have hmul : ρ * (z.re * z.im) = 0 := by linarith
  have him_prod : z.re * z.im = 0 := (mul_eq_zero.mp hmul).resolve_left hρ.ne'
  rcases mul_eq_zero.mp him_prod with hzr | hzi
  · exact hzr
  · have hle : ρ * (z.re * z.re) ≤ 0 := by
      have hm := mul_nonneg hμ hk
      nlinarith
    have hsq : z.re * z.re ≤ 0 := nonpos_of_mul_nonpos_right hle hρ
    have hsq0 : z.re * z.re = 0 := le_antisymm hsq (mul_self_nonneg z.re)
    exact mul_self_eq_zero.mp hsq0

/-- Leading coefficient `A₅(k²) = ρ c₀` of `P₂` from `(2.1)`. -/
def coeffA5 (ρ c₀ : ℝ) : ℂ := ((ρ * c₀ : ℝ) : ℂ)

/-- Definitional unfolding of `coeffA5`. -/
theorem coeffA5_def (ρ c₀ : ℝ) : coeffA5 ρ c₀ = ((ρ * c₀ : ℝ) : ℂ) := by rfl

/-- Coefficient `A₄(k²)` of `φ⁴` in `P₂` from `(2.1)`. -/
def coeffA4 (ρ c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq : ℝ) : ℂ :=
  ((ρ * (c₀ * (D₁ + D₂) + κ / η) * kSq - ρ * c₀ * β₁ * betaC β₂ β₃ : ℝ) : ℂ)

/-- Definitional unfolding of `coeffA4`. -/
theorem coeffA4_def (ρ c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq : ℝ) :
    coeffA4 ρ c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq =
      ((ρ * (c₀ * (D₁ + D₂) + κ / η) * kSq - ρ * c₀ * β₁ * betaC β₂ β₃ : ℝ) : ℂ) := by rfl

/-- Coefficient `A₃(k²)` of `φ³` in `P₂` from `(2.1)`, with `hatUK = ∑ j, hatU j * k j`. -/
def coeffA3 (ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ : ℝ) (θ₁ θ₂ : ℂ)
    (kSq : ℝ) (hatUK : ℂ) : ℂ :=
  ((ρ * (κ / η * (D₁ + D₂) + c₀ * D₁ * D₂) * kSq ^ 2 +
      (c₀ * (2 * μ + lam) + α ^ 2 - ρ * c₀ * β₁ * betaDC D₁ D₂ β₂ β₃ -
        κ * ρ / η * β₁ * betaC β₂ β₃) * kSq +
      ρ * c₀ * β₁ ^ 2 * (β₂ + β₃) ^ 2 : ℝ) : ℂ) -
    Complex.I * (γ : ℂ) * hatUK * (c₀ : ℂ) *
      ((steadyStateW1 β₂ β₃ : ℂ) * θ₁ + (steadyStateW2 β₂ β₃ : ℂ) * θ₂)

/-- Definitional unfolding of `coeffA3`. -/
theorem coeffA3_def (ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ : ℝ) (θ₁ θ₂ : ℂ)
    (kSq : ℝ) (hatUK : ℂ) :
    coeffA3 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ kSq hatUK =
      ((ρ * (κ / η * (D₁ + D₂) + c₀ * D₁ * D₂) * kSq ^ 2 +
          (c₀ * (2 * μ + lam) + α ^ 2 - ρ * c₀ * β₁ * betaDC D₁ D₂ β₂ β₃ -
            κ * ρ / η * β₁ * betaC β₂ β₃) * kSq +
          ρ * c₀ * β₁ ^ 2 * (β₂ + β₃) ^ 2 : ℝ) : ℂ) -
        Complex.I * (γ : ℂ) * hatUK * (c₀ : ℂ) *
          ((steadyStateW1 β₂ β₃ : ℂ) * θ₁ + (steadyStateW2 β₂ β₃ : ℂ) * θ₂) := by rfl

/-- Coefficient `A₂(k²)` of `φ²` in `P₂` from `(2.1)`, with `hatUK = ∑ j, hatU j * k j`. -/
def coeffA2 (ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ : ℝ) (θ₁ θ₂ : ℂ)
    (kSq : ℝ) (hatUK : ℂ) : ℂ :=
  ((κ * ρ / η * D₁ * D₂ * kSq ^ 3 +
      ((c₀ * (2 * μ + lam) + α ^ 2) * (D₁ + D₂) + κ / η * (2 * μ + lam) -
        κ * ρ / η * β₁ * betaDC D₁ D₂ β₂ β₃) * kSq ^ 2 +
      (κ * ρ / η * β₁ ^ 2 * (β₂ + β₃) ^ 2 -
        (c₀ * (2 * μ + lam) + α ^ 2) * β₁ * betaC β₂ β₃) * kSq : ℝ) : ℂ) -
    Complex.I * (γ : ℂ) * hatUK *
      ((((κ / η : ℝ) : ℂ) * ((steadyStateW1 β₂ β₃ : ℂ) * θ₁ + (steadyStateW2 β₂ β₃ : ℂ) * θ₂) +
          (c₀ : ℂ) * ((steadyStateW1 β₂ β₃ : ℂ) * θ₁ * (D₂ : ℂ) +
            (steadyStateW2 β₂ β₃ : ℂ) * θ₂ * (D₁ : ℂ))) * (kSq : ℂ) +
        (c₀ : ℂ) * (-(steadyStateW1 β₂ β₃ : ℂ) * θ₂ * ((2 * β₁ * β₃ / (β₂ + β₃) : ℝ) : ℂ) +
          (steadyStateW2 β₂ β₃ : ℂ) * θ₁ * ((β₁ * (β₂ + β₃) ^ 2 : ℝ) : ℂ) +
          (steadyStateW1 β₂ β₃ : ℂ) * θ₁ * ((β₁ * (β₂ + β₃) ^ 2 : ℝ) : ℂ) -
          (steadyStateW2 β₂ β₃ : ℂ) * θ₂ * ((β₁ * (β₃ - β₂) / (β₂ + β₃) : ℝ) : ℂ)))

/-- Definitional unfolding of `coeffA2`. -/
theorem coeffA2_def (ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ : ℝ) (θ₁ θ₂ : ℂ)
    (kSq : ℝ) (hatUK : ℂ) :
    coeffA2 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ kSq hatUK =
      ((κ * ρ / η * D₁ * D₂ * kSq ^ 3 +
          ((c₀ * (2 * μ + lam) + α ^ 2) * (D₁ + D₂) + κ / η * (2 * μ + lam) -
            κ * ρ / η * β₁ * betaDC D₁ D₂ β₂ β₃) * kSq ^ 2 +
          (κ * ρ / η * β₁ ^ 2 * (β₂ + β₃) ^ 2 -
            (c₀ * (2 * μ + lam) + α ^ 2) * β₁ * betaC β₂ β₃) * kSq : ℝ) : ℂ) -
        Complex.I * (γ : ℂ) * hatUK *
          ((((κ / η : ℝ) : ℂ) * ((steadyStateW1 β₂ β₃ : ℂ) * θ₁ +
              (steadyStateW2 β₂ β₃ : ℂ) * θ₂) +
              (c₀ : ℂ) * ((steadyStateW1 β₂ β₃ : ℂ) * θ₁ * (D₂ : ℂ) +
                (steadyStateW2 β₂ β₃ : ℂ) * θ₂ * (D₁ : ℂ))) * (kSq : ℂ) +
            (c₀ : ℂ) * (-(steadyStateW1 β₂ β₃ : ℂ) * θ₂ * ((2 * β₁ * β₃ / (β₂ + β₃) : ℝ) : ℂ) +
              (steadyStateW2 β₂ β₃ : ℂ) * θ₁ * ((β₁ * (β₂ + β₃) ^ 2 : ℝ) : ℂ) +
              (steadyStateW1 β₂ β₃ : ℂ) * θ₁ * ((β₁ * (β₂ + β₃) ^ 2 : ℝ) : ℂ) -
              (steadyStateW2 β₂ β₃ : ℂ) * θ₂ * ((β₁ * (β₃ - β₂) / (β₂ + β₃) : ℝ) : ℂ))) := by
  rfl

/-- Coefficient `A₁(k²)` of `φ` in `P₂` from `(2.1)`, with `hatUK = ∑ j, hatU j * k j`. -/
def coeffA1 (μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ : ℝ) (θ₁ θ₂ : ℂ)
    (kSq : ℝ) (hatUK : ℂ) : ℂ :=
  (((κ / η * (2 * μ + lam) * (D₁ + D₂) + (c₀ * (2 * μ + lam) + α ^ 2) * D₁ * D₂) * kSq ^ 3 -
      ((c₀ * (2 * μ + lam) + α ^ 2) * β₁ * betaDC D₁ D₂ β₂ β₃ +
        κ / η * (2 * μ + lam) * β₁ * betaC β₂ β₃) * kSq ^ 2 +
      (c₀ * (2 * μ + lam) + α ^ 2) * β₁ ^ 2 * (β₂ + β₃) ^ 2 * kSq : ℝ) : ℂ) -
    Complex.I * ((κ * γ / η : ℝ) : ℂ) * hatUK *
      (((steadyStateW1 β₂ β₃ : ℂ) * θ₁ * (D₂ : ℂ) +
          (steadyStateW2 β₂ β₃ : ℂ) * θ₂ * (D₁ : ℂ)) * (kSq : ℂ) -
        (steadyStateW1 β₂ β₃ : ℂ) * θ₂ * ((2 * β₁ * β₃ / (β₂ + β₃) : ℝ) : ℂ) +
        (steadyStateW2 β₂ β₃ : ℂ) * θ₁ * ((β₁ * (β₂ + β₃) ^ 2 : ℝ) : ℂ) +
        (steadyStateW1 β₂ β₃ : ℂ) * θ₁ * ((β₁ * (β₂ + β₃) ^ 2 : ℝ) : ℂ) -
        (steadyStateW2 β₂ β₃ : ℂ) * θ₂ * ((β₁ * (β₃ - β₂) / (β₂ + β₃) : ℝ) : ℂ)) * (kSq : ℂ)

/-- Definitional unfolding of `coeffA1`. -/
theorem coeffA1_def (μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ : ℝ) (θ₁ θ₂ : ℂ)
    (kSq : ℝ) (hatUK : ℂ) :
    coeffA1 μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ kSq hatUK =
      (((κ / η * (2 * μ + lam) * (D₁ + D₂) +
            (c₀ * (2 * μ + lam) + α ^ 2) * D₁ * D₂) * kSq ^ 3 -
          ((c₀ * (2 * μ + lam) + α ^ 2) * β₁ * betaDC D₁ D₂ β₂ β₃ +
            κ / η * (2 * μ + lam) * β₁ * betaC β₂ β₃) * kSq ^ 2 +
          (c₀ * (2 * μ + lam) + α ^ 2) * β₁ ^ 2 * (β₂ + β₃) ^ 2 * kSq : ℝ) : ℂ) -
        Complex.I * ((κ * γ / η : ℝ) : ℂ) * hatUK *
          (((steadyStateW1 β₂ β₃ : ℂ) * θ₁ * (D₂ : ℂ) +
              (steadyStateW2 β₂ β₃ : ℂ) * θ₂ * (D₁ : ℂ)) * (kSq : ℂ) -
            (steadyStateW1 β₂ β₃ : ℂ) * θ₂ * ((2 * β₁ * β₃ / (β₂ + β₃) : ℝ) : ℂ) +
            (steadyStateW2 β₂ β₃ : ℂ) * θ₁ * ((β₁ * (β₂ + β₃) ^ 2 : ℝ) : ℂ) +
            (steadyStateW1 β₂ β₃ : ℂ) * θ₁ * ((β₁ * (β₂ + β₃) ^ 2 : ℝ) : ℂ) -
            (steadyStateW2 β₂ β₃ : ℂ) * θ₂ * ((β₁ * (β₃ - β₂) / (β₂ + β₃) : ℝ) : ℂ)) *
          (kSq : ℂ) := by rfl

/-- Constant coefficient `A₀(k²)` of `P₂` from `(2.1)`. -/
def coeffA0 (μ lam κ η D₁ D₂ β₁ β₂ β₃ kSq : ℝ) : ℂ :=
  ((κ / η * (2 * μ + lam) * kSq ^ 2 *
      (D₁ * D₂ * kSq ^ 2 - β₁ * betaDC D₁ D₂ β₂ β₃ * kSq + β₁ ^ 2 * (β₂ + β₃) ^ 2) : ℝ) : ℂ)

/-- Definitional unfolding of `coeffA0`. -/
theorem coeffA0_def (μ lam κ η D₁ D₂ β₁ β₂ β₃ kSq : ℝ) :
    coeffA0 μ lam κ η D₁ D₂ β₁ β₂ β₃ kSq =
      ((κ / η * (2 * μ + lam) * kSq ^ 2 *
          (D₁ * D₂ * kSq ^ 2 - β₁ * betaDC D₁ D₂ β₂ β₃ * kSq +
            β₁ ^ 2 * (β₂ + β₃) ^ 2) : ℝ) : ℂ) := by rfl

/-- Fifth-order complex dispersion polynomial `P₂(φ; k²)` from `(2.1)` (`eq:la-poly`). -/
def dispersionPolyP2 (ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ : ℝ) (θ₁ θ₂ : ℂ)
    (kSq : ℝ) (hatUK : ℂ) : ℂ[X] :=
  C (coeffA5 ρ c₀) * X ^ 5 +
    C (coeffA4 ρ c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq) * X ^ 4 +
    C (coeffA3 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ kSq hatUK) * X ^ 3 +
    C (coeffA2 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ kSq hatUK) * X ^ 2 +
    C (coeffA1 μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ kSq hatUK) * X +
    C (coeffA0 μ lam κ η D₁ D₂ β₁ β₂ β₃ kSq)

/-- Definitional unfolding of `dispersionPolyP2`. -/
theorem dispersionPolyP2_def (ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ : ℝ) (θ₁ θ₂ : ℂ)
    (kSq : ℝ) (hatUK : ℂ) :
    dispersionPolyP2 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ kSq hatUK =
      C (coeffA5 ρ c₀) * X ^ 5 +
        C (coeffA4 ρ c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq) * X ^ 4 +
        C (coeffA3 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ kSq hatUK) * X ^ 3 +
        C (coeffA2 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ kSq hatUK) * X ^ 2 +
        C (coeffA1 μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ kSq hatUK) * X +
        C (coeffA0 μ lam κ η D₁ D₂ β₁ β₂ β₃ kSq) := by rfl

/-- Evaluation of `dispersionPolyP2` at `φ : ℂ`. -/
def dispersionEvalP2 (ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ : ℝ) (θ₁ θ₂ : ℂ)
    (kSq : ℝ) (hatUK φ : ℂ) : ℂ :=
  coeffA5 ρ c₀ * φ ^ 5 +
    coeffA4 ρ c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq * φ ^ 4 +
    coeffA3 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ kSq hatUK * φ ^ 3 +
    coeffA2 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ kSq hatUK * φ ^ 2 +
    coeffA1 μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ kSq hatUK * φ +
    coeffA0 μ lam κ η D₁ D₂ β₁ β₂ β₃ kSq

/-- Definitional unfolding of `dispersionEvalP2`. -/
theorem dispersionEvalP2_def (ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ : ℝ) (θ₁ θ₂ : ℂ)
    (kSq : ℝ) (hatUK φ : ℂ) :
    dispersionEvalP2 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ kSq hatUK φ =
      coeffA5 ρ c₀ * φ ^ 5 +
        coeffA4 ρ c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq * φ ^ 4 +
        coeffA3 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ kSq hatUK * φ ^ 3 +
        coeffA2 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ kSq hatUK * φ ^ 2 +
        coeffA1 μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ kSq hatUK * φ +
        coeffA0 μ lam κ η D₁ D₂ β₁ β₂ β₃ kSq := by rfl

/-- `eval φ (dispersionPolyP2 ...) = dispersionEvalP2 ... φ`. -/
@[simp]
theorem eval_dispersionPolyP2 (ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ : ℝ) (θ₁ θ₂ : ℂ)
    (kSq : ℝ) (hatUK φ : ℂ) :
    (dispersionPolyP2 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ kSq hatUK).eval φ =
      dispersionEvalP2 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ kSq hatUK φ := by
  rw [dispersionPolyP2_def, dispersionEvalP2_def]
  simp

end DispersionCoefficients

/-! ### 2. Linearized `(d + 4) × (d + 4)` Symbol Matrix Definitions -/

section SymbolMatrixDefs

/-- Upper-left `d × d` elastic-inertial block `(ρ φ² + μ ‖k‖²) I + μ k ⊗ k`. -/
def symbolElasticBlock {d : ℕ} (ρ μ : ℝ) (k : Fin d → ℝ) (φ : ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  let kSq : ℝ := ∑ j, k j ^ 2
  ((ρ : ℂ) * φ ^ 2 + (μ : ℂ) * (kSq : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) +
    (μ : ℂ) • Matrix.vecMulVec (fun i ↦ (k i : ℂ)) (fun j ↦ (k j : ℂ))

/-- Definitional unfolding of `symbolElasticBlock`. -/
theorem symbolElasticBlock_def {d : ℕ} (ρ μ : ℝ) (k : Fin d → ℝ) (φ : ℂ) :
    symbolElasticBlock ρ μ k φ =
      ((ρ : ℂ) * φ ^ 2 + (μ : ℂ) * ((∑ j, k j ^ 2 : ℝ) : ℂ)) •
        (1 : Matrix (Fin d) (Fin d) ℂ) +
        (μ : ℂ) • Matrix.vecMulVec (fun i ↦ (k i : ℂ)) (fun j ↦ (k j : ℂ)) := by rfl

/-- Upper-right `d × 4` coupling block from `(p, ψ, w₁, w₂)` to the momentum equation. -/
def symbolUpperRightBlock {d : ℕ} (k : Fin d → ℝ) (hatU : Fin d → ℂ) (θ₁ θ₂ : ℂ) :
    Matrix (Fin d) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ match j with
    | 0 => 0
    | 1 => Complex.I * (k i : ℂ)
    | 2 => -(hatU i * θ₁)
    | 3 => -(hatU i * θ₂)

/-- Definitional unfolding of `symbolUpperRightBlock`. -/
theorem symbolUpperRightBlock_def {d : ℕ} (k : Fin d → ℝ) (hatU : Fin d → ℂ) (θ₁ θ₂ : ℂ) :
    symbolUpperRightBlock k hatU θ₁ θ₂ =
      Matrix.of fun i j ↦ match j with
        | 0 => 0
        | 1 => Complex.I * (k i : ℂ)
        | 2 => -(hatU i * θ₁)
        | 3 => -(hatU i * θ₂) := by rfl

/-- Lower-left `4 × d` divergence coupling block from displacement `u` to `(p, ψ, w₁, w₂)`. -/
def symbolLowerLeftBlock {d : ℕ} (lam β₂ β₃ γ : ℝ) (k : Fin d → ℝ) (φ : ℂ) :
    Matrix (Fin 4) (Fin d) ℂ :=
  Matrix.of fun i j ↦ match i with
    | 0 => 0
    | 1 => (lam : ℂ) * Complex.I * (k j : ℂ)
    | 2 => -(γ : ℂ) * (steadyStateW1 β₂ β₃ : ℂ) * φ * Complex.I * (k j : ℂ)
    | 3 => -(γ : ℂ) * (steadyStateW2 β₂ β₃ : ℂ) * φ * Complex.I * (k j : ℂ)

/-- Definitional unfolding of `symbolLowerLeftBlock`. -/
theorem symbolLowerLeftBlock_def {d : ℕ} (lam β₂ β₃ γ : ℝ) (k : Fin d → ℝ) (φ : ℂ) :
    symbolLowerLeftBlock lam β₂ β₃ γ k φ =
      Matrix.of fun i j ↦ match i with
        | 0 => 0
        | 1 => (lam : ℂ) * Complex.I * (k j : ℂ)
        | 2 => -(γ : ℂ) * (steadyStateW1 β₂ β₃ : ℂ) * φ * Complex.I * (k j : ℂ)
        | 3 => -(γ : ℂ) * (steadyStateW2 β₂ β₃ : ℂ) * φ * Complex.I * (k j : ℂ) := by rfl

/-- Lower-right `4 × 4` fluid-pressure-reaction symbol block on `(p, ψ, w₁, w₂)`. -/
def symbolLowerRightBlock (lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq : ℝ) (φ : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => ((c₀ + α ^ 2 / lam : ℝ) : ℂ) * φ + ((κ / η : ℝ) : ℂ) * (kSq : ℂ)
    | 0, 1 => -((α / lam : ℝ) : ℂ) * φ
    | 0, 2 => 0
    | 0, 3 => 0
    | 1, 0 => -(α : ℂ)
    | 1, 1 => 1
    | 1, 2 => 0
    | 1, 3 => 0
    | 2, 0 => 0
    | 2, 1 => 0
    | 2, 2 => φ + (D₁ : ℂ) * (kSq : ℂ) - ((β₁ * (β₃ - β₂) / (β₂ + β₃) : ℝ) : ℂ)
    | 2, 3 => -((β₁ * (β₂ + β₃) ^ 2 : ℝ) : ℂ)
    | 3, 0 => 0
    | 3, 1 => 0
    | 3, 2 => -((-(2 * β₁ * β₃) / (β₂ + β₃) : ℝ) : ℂ)
    | 3, 3 => φ + (D₂ : ℂ) * (kSq : ℂ) - ((-β₁ * (β₂ + β₃) ^ 2 : ℝ) : ℂ)

/-- Definitional unfolding of `symbolLowerRightBlock`. -/
theorem symbolLowerRightBlock_def (lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq : ℝ) (φ : ℂ) :
    symbolLowerRightBlock lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ kSq φ =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => ((c₀ + α ^ 2 / lam : ℝ) : ℂ) * φ + ((κ / η : ℝ) : ℂ) * (kSq : ℂ)
        | 0, 1 => -((α / lam : ℝ) : ℂ) * φ
        | 0, 2 => 0
        | 0, 3 => 0
        | 1, 0 => -(α : ℂ)
        | 1, 1 => 1
        | 1, 2 => 0
        | 1, 3 => 0
        | 2, 0 => 0
        | 2, 1 => 0
        | 2, 2 => φ + (D₁ : ℂ) * (kSq : ℂ) - ((β₁ * (β₃ - β₂) / (β₂ + β₃) : ℝ) : ℂ)
        | 2, 3 => -((β₁ * (β₂ + β₃) ^ 2 : ℝ) : ℂ)
        | 3, 0 => 0
        | 3, 1 => 0
        | 3, 2 => -((-(2 * β₁ * β₃) / (β₂ + β₃) : ℝ) : ℂ)
        | 3, 3 => φ + (D₂ : ℂ) * (kSq : ℂ) - ((-β₁ * (β₂ + β₃) ^ 2 : ℝ) : ℂ) := by rfl

/-- Full `(d + 4) × (d + 4)` Fourier–Laplace symbol matrix of the linearized coupled
poroelasticity and two-species Schnakenberg system around the homogeneous steady state. -/
def symbolMatrix {d : ℕ} (ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ : ℝ) (θ₁ θ₂ : ℂ)
    (k : Fin d → ℝ) (hatU : Fin d → ℂ) (φ : ℂ) :
    Matrix (Fin d ⊕ Fin 4) (Fin d ⊕ Fin 4) ℂ :=
  Matrix.fromBlocks
    (symbolElasticBlock ρ μ k φ)
    (symbolUpperRightBlock k hatU θ₁ θ₂)
    (symbolLowerLeftBlock lam β₂ β₃ γ k φ)
    (symbolLowerRightBlock lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ (∑ j, k j ^ 2) φ)

/-- Definitional unfolding of `symbolMatrix`. -/
theorem symbolMatrix_def {d : ℕ} (ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ : ℝ) (θ₁ θ₂ : ℂ)
    (k : Fin d → ℝ) (hatU : Fin d → ℂ) (φ : ℂ) :
    symbolMatrix ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ k hatU φ =
      Matrix.fromBlocks
        (symbolElasticBlock ρ μ k φ)
        (symbolUpperRightBlock k hatU θ₁ θ₂)
        (symbolLowerLeftBlock lam β₂ β₃ γ k φ)
        (symbolLowerRightBlock lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ (∑ j, k j ^ 2) φ) := by rfl

end SymbolMatrixDefs

/-! ### 3. Isotropic Active Stress Specialization (`Υ = I`) -/

section IsotropicActiveStress

/-- Isotropic (`Υ = I`) coefficient `A₃(k²)` from Section 2.1 (`z-for-arxiv.tex:449-451`). -/
def coeffA3Iso (ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ kSq : ℝ) : ℝ :=
  ρ * (κ / η * (D₁ + D₂) + c₀ * D₁ * D₂) * kSq ^ 2 +
    (c₀ * (2 * μ + lam) + α ^ 2 - ρ * c₀ * β₁ * betaDC D₁ D₂ β₂ β₃ -
      κ * ρ / η * β₁ * betaC β₂ β₃ +
      γ * c₀ * ((β₂ + β₃) * θ₁ + β₃ / (β₂ + β₃) ^ 2 * θ₂)) * kSq +
    ρ * c₀ * β₁ ^ 2 * (β₂ + β₃) ^ 2

/-- Definitional unfolding of `coeffA3Iso`. -/
theorem coeffA3Iso_def (ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ kSq : ℝ) :
    coeffA3Iso ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ kSq =
      ρ * (κ / η * (D₁ + D₂) + c₀ * D₁ * D₂) * kSq ^ 2 +
        (c₀ * (2 * μ + lam) + α ^ 2 - ρ * c₀ * β₁ * betaDC D₁ D₂ β₂ β₃ -
          κ * ρ / η * β₁ * betaC β₂ β₃ +
          γ * c₀ * ((β₂ + β₃) * θ₁ + β₃ / (β₂ + β₃) ^ 2 * θ₂)) * kSq +
        ρ * c₀ * β₁ ^ 2 * (β₂ + β₃) ^ 2 := by rfl

/-- Isotropic (`Υ = I`) coefficient `A₂(k²)` from Section 2.1 (`z-for-arxiv.tex:452-455`)
with the exact `c₀` factor retained in the `γ k²` reaction-coupling bracket. -/
def coeffA2Iso (ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ kSq : ℝ) : ℝ :=
  κ * ρ / η * D₁ * D₂ * kSq ^ 3 +
    ((c₀ * (2 * μ + lam) + α ^ 2) * (D₁ + D₂) + κ / η * (2 * μ + lam) -
      κ * ρ / η * β₁ * betaDC D₁ D₂ β₂ β₃ +
      γ * (κ / η * ((β₂ + β₃) * θ₁ + β₃ / (β₂ + β₃) ^ 2 * θ₂) +
        c₀ * ((β₂ + β₃) * θ₁ * D₂ + β₃ / (β₂ + β₃) ^ 2 * θ₂ * D₁))) * kSq ^ 2 +
    (κ * ρ / η * β₁ ^ 2 * (β₂ + β₃) ^ 2 - (c₀ * (2 * μ + lam) + α ^ 2) * β₁ * betaC β₂ β₃ +
      γ * c₀ * (-(2 * β₁ * β₃ * θ₂) + β₁ * β₃ * θ₁ + β₁ * (β₂ + β₃) ^ 3 * θ₁ -
        β₁ * β₃ * (β₃ - β₂) / (β₂ + β₃) ^ 3 * θ₂)) * kSq

/-- Definitional unfolding of `coeffA2Iso`. -/
theorem coeffA2Iso_def (ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ kSq : ℝ) :
    coeffA2Iso ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ kSq =
      κ * ρ / η * D₁ * D₂ * kSq ^ 3 +
        ((c₀ * (2 * μ + lam) + α ^ 2) * (D₁ + D₂) + κ / η * (2 * μ + lam) -
          κ * ρ / η * β₁ * betaDC D₁ D₂ β₂ β₃ +
          γ * (κ / η * ((β₂ + β₃) * θ₁ + β₃ / (β₂ + β₃) ^ 2 * θ₂) +
            c₀ * ((β₂ + β₃) * θ₁ * D₂ + β₃ / (β₂ + β₃) ^ 2 * θ₂ * D₁))) * kSq ^ 2 +
        (κ * ρ / η * β₁ ^ 2 * (β₂ + β₃) ^ 2 -
          (c₀ * (2 * μ + lam) + α ^ 2) * β₁ * betaC β₂ β₃ +
          γ * c₀ * (-(2 * β₁ * β₃ * θ₂) + β₁ * β₃ * θ₁ + β₁ * (β₂ + β₃) ^ 3 * θ₁ -
            β₁ * β₃ * (β₃ - β₂) / (β₂ + β₃) ^ 3 * θ₂)) * kSq := by rfl

/-- Isotropic (`Υ = I`) coefficient `A₁(k²)` from Section 2.1 (`z-for-arxiv.tex:456-459`). -/
def coeffA1Iso (μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ kSq : ℝ) : ℝ :=
  (κ / η * (2 * μ + lam) * (D₁ + D₂) + (c₀ * (2 * μ + lam) + α ^ 2) * D₁ * D₂ +
    γ * κ / η * ((β₂ + β₃) * θ₁ * D₂ + β₃ / (β₂ + β₃) ^ 2 * θ₂ * D₁)) * kSq ^ 3 -
    (γ * κ / η * (2 * β₁ * β₃ * θ₂ - β₁ * β₃ * θ₁ - β₁ * (β₂ + β₃) ^ 3 * θ₁ +
      β₁ * β₃ * (β₃ - β₂) / (β₂ + β₃) ^ 3 * θ₂) +
      (c₀ * (2 * μ + lam) + α ^ 2) * β₁ * betaDC D₁ D₂ β₂ β₃ +
      κ / η * (2 * μ + lam) * β₁ * betaC β₂ β₃) * kSq ^ 2 +
    (c₀ * (2 * μ + lam) + α ^ 2) * β₁ ^ 2 * (β₂ + β₃) ^ 2 * kSq

/-- Definitional unfolding of `coeffA1Iso`. -/
theorem coeffA1Iso_def (μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ kSq : ℝ) :
    coeffA1Iso μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ kSq =
      (κ / η * (2 * μ + lam) * (D₁ + D₂) + (c₀ * (2 * μ + lam) + α ^ 2) * D₁ * D₂ +
        γ * κ / η * ((β₂ + β₃) * θ₁ * D₂ + β₃ / (β₂ + β₃) ^ 2 * θ₂ * D₁)) * kSq ^ 3 -
        (γ * κ / η * (2 * β₁ * β₃ * θ₂ - β₁ * β₃ * θ₁ - β₁ * (β₂ + β₃) ^ 3 * θ₁ +
          β₁ * β₃ * (β₃ - β₂) / (β₂ + β₃) ^ 3 * θ₂) +
          (c₀ * (2 * μ + lam) + α ^ 2) * β₁ * betaDC D₁ D₂ β₂ β₃ +
          κ / η * (2 * μ + lam) * β₁ * betaC β₂ β₃) * kSq ^ 2 +
        (c₀ * (2 * μ + lam) + α ^ 2) * β₁ ^ 2 * (β₂ + β₃) ^ 2 * kSq := by rfl

private lemma bracket_iso_a2_real (β₁ : ℝ) {β₂ β₃ : ℝ} (hbs : β₂ + β₃ ≠ 0) (θ₁ θ₂ : ℝ) :
    -(steadyStateW1 β₂ β₃) * θ₂ * (2 * β₁ * β₃ / (β₂ + β₃)) +
      steadyStateW2 β₂ β₃ * θ₁ * (β₁ * (β₂ + β₃) ^ 2) +
      steadyStateW1 β₂ β₃ * θ₁ * (β₁ * (β₂ + β₃) ^ 2) -
      steadyStateW2 β₂ β₃ * θ₂ * (β₁ * (β₃ - β₂) / (β₂ + β₃)) =
      -(2 * β₁ * β₃ * θ₂) + β₁ * β₃ * θ₁ + β₁ * (β₂ + β₃) ^ 3 * θ₁ -
        β₁ * β₃ * (β₃ - β₂) / (β₂ + β₃) ^ 3 * θ₂ := by
  rw [steadyStateW1_def, steadyStateW2_def]
  field_simp

private lemma bracket_iso_a1_real (D₁ D₂ β₁ : ℝ) {β₂ β₃ : ℝ} (hbs : β₂ + β₃ ≠ 0)
    (θ₁ θ₂ kSq : ℝ) :
    (steadyStateW1 β₂ β₃ * θ₁ * D₂ + steadyStateW2 β₂ β₃ * θ₂ * D₁) * kSq -
      steadyStateW1 β₂ β₃ * θ₂ * (2 * β₁ * β₃ / (β₂ + β₃)) +
      steadyStateW2 β₂ β₃ * θ₁ * (β₁ * (β₂ + β₃) ^ 2) +
      steadyStateW1 β₂ β₃ * θ₁ * (β₁ * (β₂ + β₃) ^ 2) -
      steadyStateW2 β₂ β₃ * θ₂ * (β₁ * (β₃ - β₂) / (β₂ + β₃)) =
      ((β₂ + β₃) * θ₁ * D₂ + β₃ / (β₂ + β₃) ^ 2 * θ₂ * D₁) * kSq -
        (2 * β₁ * β₃ * θ₂ - β₁ * β₃ * θ₁ - β₁ * (β₂ + β₃) ^ 3 * θ₁ +
          β₁ * β₃ * (β₃ - β₂) / (β₂ + β₃) ^ 3 * θ₂) := by
  rw [steadyStateW1_def, steadyStateW2_def]
  field_simp
  ring

/-- For `Υ = I` (`hatUK = I * k²`), `coeffA3` specializes to `coeffA3Iso`. -/
theorem coeffA3_iso_eq (ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ kSq : ℝ) :
    coeffA3 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ (θ₁ : ℂ) (θ₂ : ℂ) kSq
        (Complex.I * (kSq : ℂ)) =
      (coeffA3Iso ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ kSq : ℂ) := by
  rw [coeffA3_def, coeffA3Iso_def, steadyStateW1_def, steadyStateW2_def]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- For `Υ = I` (`hatUK = I * k²`) and `β₂ + β₃ ≠ 0`, `coeffA2` specializes to `coeffA2Iso`
(with `c₀` retained in the `γ k²` coupling bracket). -/
theorem coeffA2_iso_eq (ρ μ lam α c₀ κ η D₁ D₂ β₁ : ℝ) {β₂ β₃ : ℝ}
    (hbs : β₂ + β₃ ≠ 0) (γ θ₁ θ₂ kSq : ℝ) :
    coeffA2 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ (θ₁ : ℂ) (θ₂ : ℂ) kSq
        (Complex.I * (kSq : ℂ)) =
      (coeffA2Iso ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ kSq : ℂ) := by
  have hbr :
      -(steadyStateW1 β₂ β₃ : ℂ) * (θ₂ : ℂ) * ((2 * β₁ * β₃ / (β₂ + β₃) : ℝ) : ℂ) +
        (steadyStateW2 β₂ β₃ : ℂ) * (θ₁ : ℂ) * ((β₁ * (β₂ + β₃) ^ 2 : ℝ) : ℂ) +
        (steadyStateW1 β₂ β₃ : ℂ) * (θ₁ : ℂ) * ((β₁ * (β₂ + β₃) ^ 2 : ℝ) : ℂ) -
        (steadyStateW2 β₂ β₃ : ℂ) * (θ₂ : ℂ) * ((β₁ * (β₃ - β₂) / (β₂ + β₃) : ℝ) : ℂ) =
        ((-(2 * β₁ * β₃ * θ₂) + β₁ * β₃ * θ₁ + β₁ * (β₂ + β₃) ^ 3 * θ₁ -
          β₁ * β₃ * (β₃ - β₂) / (β₂ + β₃) ^ 3 * θ₂ : ℝ) : ℂ) := by
    exact_mod_cast bracket_iso_a2_real β₁ hbs θ₁ θ₂
  rw [coeffA2_def, coeffA2Iso_def, hbr, steadyStateW1_def, steadyStateW2_def]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- For `Υ = I` (`hatUK = I * k²`) and `β₂ + β₃ ≠ 0`, `coeffA1` specializes to `coeffA1Iso`. -/
theorem coeffA1_iso_eq (μ lam α c₀ κ η D₁ D₂ β₁ : ℝ) {β₂ β₃ : ℝ}
    (hbs : β₂ + β₃ ≠ 0) (γ θ₁ θ₂ kSq : ℝ) :
    coeffA1 μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ (θ₁ : ℂ) (θ₂ : ℂ) kSq
        (Complex.I * (kSq : ℂ)) =
      (coeffA1Iso μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ kSq : ℂ) := by
  have hbr :
      ((steadyStateW1 β₂ β₃ : ℂ) * (θ₁ : ℂ) * (D₂ : ℂ) +
          (steadyStateW2 β₂ β₃ : ℂ) * (θ₂ : ℂ) * (D₁ : ℂ)) * (kSq : ℂ) -
        (steadyStateW1 β₂ β₃ : ℂ) * (θ₂ : ℂ) * ((2 * β₁ * β₃ / (β₂ + β₃) : ℝ) : ℂ) +
        (steadyStateW2 β₂ β₃ : ℂ) * (θ₁ : ℂ) * ((β₁ * (β₂ + β₃) ^ 2 : ℝ) : ℂ) +
        (steadyStateW1 β₂ β₃ : ℂ) * (θ₁ : ℂ) * ((β₁ * (β₂ + β₃) ^ 2 : ℝ) : ℂ) -
        (steadyStateW2 β₂ β₃ : ℂ) * (θ₂ : ℂ) * ((β₁ * (β₃ - β₂) / (β₂ + β₃) : ℝ) : ℂ) =
        ((((β₂ + β₃) * θ₁ * D₂ + β₃ / (β₂ + β₃) ^ 2 * θ₂ * D₁) * kSq -
          (2 * β₁ * β₃ * θ₂ - β₁ * β₃ * θ₁ - β₁ * (β₂ + β₃) ^ 3 * θ₁ +
            β₁ * β₃ * (β₃ - β₂) / (β₂ + β₃) ^ 3 * θ₂) : ℝ) : ℂ) := by
    exact_mod_cast bracket_iso_a1_real D₁ D₂ β₁ hbs θ₁ θ₂ kSq
  rw [coeffA1_def, coeffA1Iso_def, hbr]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- **Source erratum check (`z-for-arxiv.tex:454-455`)**: the printed `A₂(k²)` formula for `Υ = I`
omits the factor `c₀` from the `γ k²` coupling bracket, creating a mismatch against `coeffA2Iso`
at baseline parameters (`kSq = 1`, `γ = 10⁻⁴`, `θ₁ = -1`, `θ₂ = 0`). -/
theorem coeffA2_iso_missing_c0_discrepancy :
    let μ := shearModulus baselineE baselineNu
    let lam := lameFirstParam baselineE baselineNu
    let bracket : ℝ := -(2 * baselineBeta1 * baselineBeta3 * 0) +
      baselineBeta1 * baselineBeta3 * (-1) +
      baselineBeta1 * (baselineBeta2 + baselineBeta3) ^ 3 * (-1) -
      baselineBeta1 * baselineBeta3 * (baselineBeta3 - baselineBeta2) /
        (baselineBeta2 + baselineBeta3) ^ 3 * 0
    let printedA2 : ℝ :=
      baselineKappa * baselineRho / baselineEta * baselineD1 * baselineD2 * 1 ^ 3 +
        ((baselineC0 * (2 * μ + lam) + baselineAlpha ^ 2) * (baselineD1 + baselineD2) +
          baselineKappa / baselineEta * (2 * μ + lam) -
          baselineKappa * baselineRho / baselineEta * baselineBeta1 *
            betaDC baselineD1 baselineD2 baselineBeta2 baselineBeta3 +
          baselineGamma * (baselineKappa / baselineEta *
            ((baselineBeta2 + baselineBeta3) * (-1) +
              baselineBeta3 / (baselineBeta2 + baselineBeta3) ^ 2 * 0) +
            baselineC0 * ((baselineBeta2 + baselineBeta3) * (-1) * baselineD2 +
              baselineBeta3 / (baselineBeta2 + baselineBeta3) ^ 2 * 0 * baselineD1))) *
          1 ^ 2 +
        (baselineKappa * baselineRho / baselineEta * baselineBeta1 ^ 2 *
            (baselineBeta2 + baselineBeta3) ^ 2 -
          (baselineC0 * (2 * μ + lam) + baselineAlpha ^ 2) * baselineBeta1 *
            betaC baselineBeta2 baselineBeta3 +
          baselineGamma * bracket) * 1
    coeffA2Iso baselineRho μ lam baselineAlpha baselineC0 baselineKappa baselineEta
      baselineD1 baselineD2 baselineBeta1 baselineBeta2 baselineBeta3 baselineGamma
      (-1) 0 1 ≠ printedA2 := by
  intro μ lam bracket printedA2
  have hdiff : printedA2 -
      coeffA2Iso baselineRho μ lam baselineAlpha baselineC0 baselineKappa baselineEta
        baselineD1 baselineD2 baselineBeta1 baselineBeta2 baselineBeta3 baselineGamma
        (-1) 0 1 =
      baselineGamma * (1 - baselineC0) * bracket := by
    rw [coeffA2Iso_def]
    dsimp only [printedA2, bracket]
    ring
  have hne : baselineGamma * (1 - baselineC0) * bracket ≠ 0 := by
    dsimp only [bracket]
    norm_num [baselineGamma_def, baselineC0_def, baselineBeta1_def,
      baselineBeta2_def, baselineBeta3_def]
  intro heq
  apply hne
  linarith

end IsotropicActiveStress

end Papers.arxiv_2001_00370
