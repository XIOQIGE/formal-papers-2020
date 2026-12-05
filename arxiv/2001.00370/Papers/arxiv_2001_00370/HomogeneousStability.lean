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

public import PaperLib.Analysis.ODE.PlanarStability
public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.Analysis.Polynomial.PolyaFrequency.Basic
public import PaperLib.Analysis.Polynomial.PolyaFrequency.HurwitzCriterion
public import Papers.arxiv_2001_00370.Dispersion

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spatially Homogeneous Stability and Routh–Hurwitz Criteria

Formalizes Section 2.2 (`z-for-arxiv.tex:475-525`) of `arXiv:2001.00370` together with the
fifth-order and third-order Routh–Hurwitz stability equivalences used throughout Section 2:

1. **Spatially homogeneous dispersion (`k² = 0`)**: factorization
   `P₂(φ; 0) = φ³ (ρ c₀ φ² - ρ c₀ β₁ betaC φ + ρ c₀ β₁² (β₂ + β₃)²)` (`dispersionEvalP2_kSq_zero`),
   identification with `(ρ c₀) * charpoly(chemicalJacobian)`
   (`homogeneousCharPoly_eq_smul_chemicalJacobian`), and the exact homogeneous stability
   equivalence `(2.2)` (`β₃ - β₂ < (β₂ + β₃)³`, and `≤` for `{z : Re(z) ≤ 0}`).
2. **Erratum at `z-for-arxiv.tex:488` (`ρ = 0`)**: `P₂(φ; 0) ≡ 0` at `ρ = 0`
   (`dispersionEvalP2_rho_zero_kSq_zero`), yet `chemicalJacobian` can remain unstable with a
   positive real eigenvalue and the quasistatic `ρ = 0` dispersion cubic at small `k² > 0` admits
   a positive real root (`rho_zero_homogeneous_instability_counterexample`).
3. **Degree-5 and degree-3 Routh–Hurwitz criteria**: `degree5_routhHurwitz_iff` matching
   `(2.3)`–`(2.6)` (`z-for-arxiv.tex:506-511`), noting that `(2.6)` equals `a₄ * Δ₄`, and
   `degree3_routhHurwitz_iff` matching `(2.7)` (`z-for-arxiv.tex:522`).
4. **Real positive root from negative constant term**: `exists_pos_real_root_of_coeff0_neg` and
   positive/negative witnesses.

## Main declarations

* `homogeneousCharPoly`, `dispersionEvalP2_kSq_zero`,
  `homogeneousCharPoly_eq_smul_chemicalJacobian`, `homogeneousStability_iff`,
  `homogeneousCharPoly_isHurwitzStable_iff`, `chemicalJacobian_isHurwitzStable_iff`,
  `dispersionEvalP2_kSq_zero_nonpos_iff`.
* `dispersionEvalP2_rho_zero_kSq_zero`, `rho_zero_homogeneous_instability_counterexample`.
* `degree5Poly`, `degree3Poly`, `degree5_routhHurwitz_iff`, `degree3_routhHurwitz_iff`,
  `exists_pos_real_root_of_coeff0_neg`, `not_isHurwitzStable_of_coeff0_neg`.

## Source correspondence

- `z-for-arxiv.tex`, Section 2.2 (`eq:cond-hom`, lines 475–500)
  and Section 2.3 (`eq:rh-cond1`–`eq:rh2-cond`, lines 505–525).

## Formalization Notes

- `z-for-arxiv.tex:488` claims the system is homogeneously stable for all parameter values when
  `ρ = 0`. Refuted under standard Lean axioms in `rho_zero_homogeneous_instability_counterexample`.
-/

public section

noncomputable section

namespace Polynomial
export PaperLib.Polynomial (IsHurwitzStable hurwitzMinor hurwitzMatrix)
end Polynomial

namespace Papers.arxiv_2001_00370

open Elasticity Matrix PaperLib Polynomial
open scoped Matrix

/-! ### 1. Spatially Homogeneous Dispersion (`k² = 0`) and Condition `(2.2)` -/

section HomogeneousDispersion

/-- Quadratic homogeneous dispersion factor
`ρ c₀ φ² - ρ c₀ β₁ betaC(β₂, β₃) φ + ρ c₀ β₁² (β₂ + β₃)²` from Section 2.2. -/
def homogeneousCharPoly (ρ c₀ β₁ β₂ β₃ : ℝ) : ℝ[X] :=
  C (ρ * c₀) * X ^ 2 - C (ρ * c₀ * β₁ * betaC β₂ β₃) * X +
    C (ρ * c₀ * β₁ ^ 2 * (β₂ + β₃) ^ 2)

/-- Definitional unfolding of `homogeneousCharPoly`. -/
theorem homogeneousCharPoly_def (ρ c₀ β₁ β₂ β₃ : ℝ) :
    homogeneousCharPoly ρ c₀ β₁ β₂ β₃ =
      C (ρ * c₀) * X ^ 2 - C (ρ * c₀ * β₁ * betaC β₂ β₃) * X +
        C (ρ * c₀ * β₁ ^ 2 * (β₂ + β₃) ^ 2) := by rfl

/-- At `k² = 0` and `hatUK = 0`, the fifth-order dispersion polynomial `P₂(φ; 0)` factors as
`φ³ * aeval φ (homogeneousCharPoly ρ c₀ β₁ β₂ β₃)` (`z-for-arxiv.tex:479`). -/
theorem dispersionEvalP2_kSq_zero (ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ : ℝ)
    (θ₁ θ₂ φ : ℂ) :
    dispersionEvalP2 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ 0 0 φ =
      φ ^ 3 * aeval φ (homogeneousCharPoly ρ c₀ β₁ β₂ β₃) := by
  rw [dispersionEvalP2_def, coeffA5_def, coeffA4_def, coeffA3_def, coeffA2_def, coeffA1_def,
    coeffA0_def, homogeneousCharPoly_def]
  simp only [map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X, Complex.coe_algebraMap]
  push_cast
  ring

/-- Whenever `β₂ + β₃ ≠ 0`, `homogeneousCharPoly` equals `(ρ * c₀)` times the characteristic
polynomial of the steady-state `2 × 2` chemical Jacobian `chemicalJacobian β₁ β₂ β₃`. -/
theorem homogeneousCharPoly_eq_smul_chemicalJacobian {β₂ β₃ : ℝ} (hbs : β₂ + β₃ ≠ 0)
    (ρ c₀ β₁ : ℝ) :
    homogeneousCharPoly ρ c₀ β₁ β₂ β₃ =
      C (ρ * c₀) * (chemicalJacobian β₁ β₂ β₃).charpoly := by
  have htr : chemicalJacobian β₁ β₂ β₃ 0 0 + chemicalJacobian β₁ β₂ β₃ 1 1 =
      β₁ * betaC β₂ β₃ := by
    rw [← Matrix.trace_fin_two, trace_chemicalJacobian β₁ hbs, betaC_def]
    ring
  have hdet : chemicalJacobian β₁ β₂ β₃ 0 0 * chemicalJacobian β₁ β₂ β₃ 1 1 -
      chemicalJacobian β₁ β₂ β₃ 0 1 * chemicalJacobian β₁ β₂ β₃ 1 0 =
      β₁ ^ 2 * (β₂ + β₃) ^ 2 := by
    rw [← Matrix.det_fin_two, det_chemicalJacobian β₁ hbs]
  have hchar : (chemicalJacobian β₁ β₂ β₃).charpoly =
      X ^ 2 - C (β₁ * betaC β₂ β₃) * X + C (β₁ ^ 2 * (β₂ + β₃) ^ 2) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0)]
    have hexp : ∀ a b c d : ℝ,
        (X - C a) * (X - C b) - -C c * -C d = X ^ 2 - C (a + b) * X + C (a * b - c * d) := by
      intro a b c d
      simp only [map_add, map_sub, map_mul]
      ring
    rw [hexp, htr, hdet]
  rw [homogeneousCharPoly_def, hchar]
  simp only [map_mul]
  ring

private lemma neg_beta1_mul_betaC_pos_iff {β₁ β₂ β₃ : ℝ} (hβ₁ : 0 < β₁) (hbs : 0 < β₂ + β₃) :
    0 < -(β₁ * betaC β₂ β₃) ↔ β₃ - β₂ < (β₂ + β₃) ^ 3 := by
  rw [betaC_def]
  have hid : -(β₁ * ((β₃ - β₂ - (β₂ + β₃) ^ 3) / (β₂ + β₃))) =
      β₁ * ((β₂ + β₃) ^ 3 - (β₃ - β₂)) / (β₂ + β₃) := by ring
  rw [hid, div_pos_iff_of_pos_right hbs, mul_pos_iff_of_pos_left hβ₁]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Homogeneous stability criterion `(2.2)` (`z-for-arxiv.tex:486`)**: for positive `ρ, c₀, β₁`
and `β₂ + β₃ > 0`, all complex roots of `homogeneousCharPoly` satisfy `z.re < 0` if and only if
`β₃ - β₂ < (β₂ + β₃)³`. -/
theorem homogeneousStability_iff {ρ c₀ β₁ β₂ β₃ : ℝ}
    (hρ : 0 < ρ) (hc₀ : 0 < c₀) (hβ₁ : 0 < β₁) (hbs : 0 < β₂ + β₃) :
    (∀ z : ℂ, aeval z (homogeneousCharPoly ρ c₀ β₁ β₂ β₃) = 0 → z.re < 0) ↔
      β₃ - β₂ < (β₂ + β₃) ^ 3 := by
  have hrc : (ρ : ℂ) * (c₀ : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne') (Complex.ofReal_ne_zero.mpr hc₀.ne')
  have heq : ∀ z : ℂ, aeval z (homogeneousCharPoly ρ c₀ β₁ β₂ β₃) =
      (ρ : ℂ) * (c₀ : ℂ) * (z ^ 2 + ((-(β₁ * betaC β₂ β₃) : ℝ) : ℂ) * z +
        ((β₁ ^ 2 * (β₂ + β₃) ^ 2 : ℝ) : ℂ)) := fun z ↦ by
    rw [homogeneousCharPoly_def]
    simp only [map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X, Complex.coe_algebraMap]
    push_cast
    ring
  have hiff : (∀ z : ℂ, aeval z (homogeneousCharPoly ρ c₀ β₁ β₂ β₃) = 0 → z.re < 0) ↔
      ∀ z : ℂ, z ^ 2 + ((-(β₁ * betaC β₂ β₃) : ℝ) : ℂ) * z +
        ((β₁ ^ 2 * (β₂ + β₃) ^ 2 : ℝ) : ℂ) = 0 → z.re < 0 := by
    refine forall_congr' fun z ↦ ?_
    rw [heq z, mul_eq_zero, or_iff_right hrc]
  rw [hiff, ODE.forall_re_neg_of_quadratic_iff, neg_beta1_mul_betaC_pos_iff hβ₁ hbs]
  have hq : 0 < β₁ ^ 2 * (β₂ + β₃) ^ 2 := by positivity
  exact ⟨And.left, fun h ↦ ⟨h, hq⟩⟩

/-- Hurwitz stability equivalence for `homogeneousCharPoly`. -/
theorem homogeneousCharPoly_isHurwitzStable_iff {ρ c₀ β₁ β₂ β₃ : ℝ}
    (hρ : 0 < ρ) (hc₀ : 0 < c₀) (hβ₁ : 0 < β₁) (hbs : 0 < β₂ + β₃) :
    (homogeneousCharPoly ρ c₀ β₁ β₂ β₃).IsHurwitzStable ↔ β₃ - β₂ < (β₂ + β₃) ^ 3 := by
  have hne : homogeneousCharPoly ρ c₀ β₁ β₂ β₃ ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 2) h0
    rw [homogeneousCharPoly_def] at hc
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      coeff_zero] at hc
    norm_num at hc
    rcases hc with h1 | h2 <;> linarith
  rw [Polynomial.isHurwitzStable_iff, and_iff_right hne]
  exact homogeneousStability_iff hρ hc₀ hβ₁ hbs

/-- The `2 × 2` chemical Jacobian is Hurwitz stable if and only if `(2.2)` holds. -/
theorem chemicalJacobian_isHurwitzStable_iff {β₁ β₂ β₃ : ℝ}
    (hβ₁ : 0 < β₁) (hbs : 0 < β₂ + β₃) :
    (chemicalJacobian β₁ β₂ β₃).IsHurwitzStable ↔ β₃ - β₂ < (β₂ + β₃) ^ 3 := by
  rw [Matrix.isHurwitzStable_fin_two_iff, trace_chemicalJacobian β₁ hbs.ne',
    det_chemicalJacobian β₁ hbs.ne']
  have hdet : 0 < β₁ ^ 2 * (β₂ + β₃) ^ 2 := by positivity
  have htr : β₁ * (β₃ - β₂ - (β₂ + β₃) ^ 3) / (β₂ + β₃) < 0 ↔ β₃ - β₂ < (β₂ + β₃) ^ 3 := by
    constructor
    · intro h
      have hneg := (div_neg_iff.mp h).resolve_left fun h1 ↦ by linarith [h1.2]
      nlinarith [hneg.1]
    · intro h
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hβ₁ (by linarith)) hbs
  rw [htr]
  exact ⟨And.left, fun h ↦ ⟨h, hdet⟩⟩

/-- Non-positive real-part characterization (`{z ∈ ℂ : Re(z) ≤ 0}`) for all roots of `P₂(φ; 0)`
from `z-for-arxiv.tex:484`, accounting for the triple zero root `φ³ = 0`. -/
theorem dispersionEvalP2_kSq_zero_nonpos_iff {ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ : ℝ}
    (θ₁ θ₂ : ℂ) (hρ : 0 < ρ) (hc₀ : 0 < c₀) (hβ₁ : 0 < β₁) (hbs : 0 < β₂ + β₃) :
    (∀ φ : ℂ, dispersionEvalP2 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ 0 0 φ = 0 →
      φ.re ≤ 0) ↔ β₃ - β₂ ≤ (β₂ + β₃) ^ 3 := by
  set p : ℝ := -(β₁ * betaC β₂ β₃)
  set q : ℝ := β₁ ^ 2 * (β₂ + β₃) ^ 2
  have hq : 0 < q := by dsimp [q]; positivity
  have hrc : (ρ : ℂ) * (c₀ : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne') (Complex.ofReal_ne_zero.mpr hc₀.ne')
  have hfac : ∀ φ : ℂ,
      dispersionEvalP2 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ 0 0 φ =
        (ρ : ℂ) * (c₀ : ℂ) * (φ ^ 3 * (φ ^ 2 + (p : ℂ) * φ + (q : ℂ))) := fun φ ↦ by
    rw [dispersionEvalP2_kSq_zero, homogeneousCharPoly_def]
    simp only [map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X, Complex.coe_algebraMap]
    dsimp [p, q]
    push_cast
    ring
  have hp_nonneg_iff : 0 ≤ p ↔ β₃ - β₂ ≤ (β₂ + β₃) ^ 3 := by
    dsimp [p]
    rw [betaC_def]
    constructor
    · intro h
      by_contra hlt; push Not at hlt
      have hneg : -(β₁ * ((β₃ - β₂ - (β₂ + β₃) ^ 3) / (β₂ + β₃))) < 0 := by
        have hpos : 0 < β₁ * ((β₃ - β₂ - (β₂ + β₃) ^ 3) / (β₂ + β₃)) :=
          mul_pos hβ₁ (div_pos (by linarith) hbs)
        linarith
      linarith
    · intro hle
      have hid : -(β₁ * ((β₃ - β₂ - (β₂ + β₃) ^ 3) / (β₂ + β₃))) =
          β₁ * ((β₂ + β₃) ^ 3 - (β₃ - β₂)) / (β₂ + β₃) := by ring
      rw [hid]
      exact div_nonneg (mul_nonneg hβ₁.le (by linarith)) hbs.le
  constructor
  · intro hall
    rw [← hp_nonneg_iff]
    by_contra hp_neg; push Not at hp_neg
    by_cases hdisc : 0 ≤ p ^ 2 - 4 * q
    · set r : ℝ := (-p + Real.sqrt (p ^ 2 - 4 * q)) / 2
      have hr_pos : 0 < r := by
        have hsq : 0 ≤ Real.sqrt (p ^ 2 - 4 * q) := Real.sqrt_nonneg _
        dsimp [r]; linarith
      have hr_root : r ^ 2 + p * r + q = 0 := by
        dsimp [r]
        have hsq : Real.sqrt (p ^ 2 - 4 * q) ^ 2 = p ^ 2 - 4 * q := Real.sq_sqrt hdisc
        have hid : ((-p + Real.sqrt (p ^ 2 - 4 * q)) / 2) ^ 2 +
            p * ((-p + Real.sqrt (p ^ 2 - 4 * q)) / 2) + q =
            (Real.sqrt (p ^ 2 - 4 * q) ^ 2 - (p ^ 2 - 4 * q)) / 4 := by ring
        rw [hid, hsq]; ring
      have hzero : dispersionEvalP2 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ 0 0 (r : ℂ) = 0 := by
        rw [hfac]
        have hrC : (r : ℂ) ^ 2 + (p : ℂ) * (r : ℂ) + (q : ℂ) = 0 := by exact_mod_cast hr_root
        rw [hrC, mul_zero, mul_zero]
      have hle := hall (r : ℂ) hzero
      simp only [Complex.ofReal_re] at hle
      linarith
    · push Not at hdisc
      set y : ℝ := Real.sqrt (4 * q - p ^ 2) / 2
      have hy_sq : y ^ 2 = q - p ^ 2 / 4 := by
        dsimp [y]
        have hsq : Real.sqrt (4 * q - p ^ 2) ^ 2 = 4 * q - p ^ 2 :=
          Real.sq_sqrt (by linarith)
        rw [div_pow, hsq]; ring
      set φ : ℂ := ⟨-p / 2, y⟩
      have hφ_re : φ.re = -p / 2 := rfl
      have hφ_root : φ ^ 2 + (p : ℂ) * φ + (q : ℂ) = 0 := by
        apply Complex.ext
        · simp only [φ, sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.zero_re]
          have hid : -p / 2 * (-p / 2) - y * y + (p * (-p / 2) - 0 * y) + q =
              q - p ^ 2 / 4 - y ^ 2 := by ring
          rw [hid, hy_sq, sub_self]
        · simp only [φ, sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.zero_im]
          ring
      have hzero : dispersionEvalP2 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ 0 0 φ = 0 := by
        rw [hfac, hφ_root, mul_zero, mul_zero]
      have hle := hall φ hzero
      linarith
  · intro hle φ hzero
    have hp_nonneg : 0 ≤ p := hp_nonneg_iff.mpr hle
    rw [hfac, mul_eq_zero, or_iff_right hrc, mul_eq_zero] at hzero
    rcases hzero with hφ3 | hquad
    · have hφ0 : φ = 0 := by
        by_contra hne
        exact pow_ne_zero 3 hne hφ3
      simp [hφ0]
    · rcases eq_or_lt_of_le hp_nonneg with hp0 | hp_pos
      · have hsq : φ ^ 2 = -(q : ℂ) := by
          rw [← hp0] at hquad
          simp only [Complex.ofReal_zero, zero_mul, add_zero] at hquad
          exact add_eq_zero_iff_eq_neg.mp hquad
        have him := congrArg Complex.im hsq
        simp only [sq, Complex.mul_im, Complex.neg_im, Complex.ofReal_im, neg_zero] at him
        have him0 : φ.re * φ.im = 0 := by linarith
        rcases mul_eq_zero.mp him0 with hre | him_z
        · linarith
        · have hre := congrArg Complex.re hsq
          simp only [sq, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, him_z, mul_zero,
            sub_zero] at hre
          nlinarith [sq_nonneg φ.re]
      · exact ((ODE.forall_re_neg_of_quadratic_iff p q).mpr ⟨hp_pos, hq⟩ φ hquad).le

/-- **Section 2.2 erratum (`z-for-arxiv.tex:488`)**: at `ρ = 0` and `k² = 0`, `P₂(φ; 0)` vanishes
identically for all `φ`. -/
theorem dispersionEvalP2_rho_zero_kSq_zero (μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ : ℝ)
    (θ₁ θ₂ φ : ℂ) :
    dispersionEvalP2 0 μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ 0 0 φ = 0 := by
  rw [dispersionEvalP2_kSq_zero, homogeneousCharPoly_def]
  simp

/-- Cubic dispersion polynomial `a₃ φ³ + a₂ φ² + a₁ φ + a₀` over `ℝ` (`ρ = 0`, `(2.7)`). -/
def degree3Poly (a₃ a₂ a₁ a₀ : ℝ) : ℝ[X] :=
  C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀

/-- Definitional unfolding of `degree3Poly`. -/
theorem degree3Poly_def (a₃ a₂ a₁ a₀ : ℝ) :
    degree3Poly a₃ a₂ a₁ a₀ = C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ := by rfl

/-- Fifth-order dispersion polynomial `a₅ φ⁵ + a₄ φ⁴ + a₃ φ³ + a₂ φ² + a₁ φ + a₀` over `ℝ`. -/
def degree5Poly (a₅ a₄ a₃ a₂ a₁ a₀ : ℝ) : ℝ[X] :=
  C a₅ * X ^ 5 + C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀

/-- Definitional unfolding of `degree5Poly`. -/
theorem degree5Poly_def (a₅ a₄ a₃ a₂ a₁ a₀ : ℝ) :
    degree5Poly a₅ a₄ a₃ a₂ a₁ a₀ =
      C a₅ * X ^ 5 + C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ := by rfl

/-- **Refutation of the `ρ = 0` homogeneous stability claim (`z-for-arxiv.tex:488`)**:
with `ρ = 0`, positive parameters (`β₁ = 1, β₂ = 1/100, β₃ = 1/5`, and baseline
`μ, lam, α, c₀, κ, η, D₁, D₂`), `P₂(φ; 0) ≡ 0`, yet `chemicalJacobian` is not Hurwitz stable
(with an explicit positive real eigenvalue `z > 0`), and at `k² = 1/100 > 0` the quasistatic `ρ = 0`
dispersion cubic violates Routh–Hurwitz (`A₂ < 0`) and admits a positive real root `φ > 0`. -/
theorem rho_zero_homogeneous_instability_counterexample :
    let μ := shearModulus baselineE baselineNu
    let lam := lameFirstParam baselineE baselineNu
    let β₁ : ℝ := 1
    let β₂ : ℝ := 1 / 100
    let β₃ : ℝ := 1 / 5
    let kSq : ℝ := 1 / 100
    let A₂ : ℝ := ((baselineC0 * (2 * μ + lam) + baselineAlpha ^ 2) *
      (baselineD1 + baselineD2) + baselineKappa / baselineEta * (2 * μ + lam)) * kSq ^ 2 -
      (baselineC0 * (2 * μ + lam) + baselineAlpha ^ 2) * β₁ * betaC β₂ β₃ * kSq
    (∀ φ : ℂ, dispersionEvalP2 0 μ lam baselineAlpha baselineC0 baselineKappa baselineEta
        baselineD1 baselineD2 β₁ β₂ β₃ 0 0 0 0 0 φ = 0) ∧
      ¬ (chemicalJacobian β₁ β₂ β₃).IsHurwitzStable ∧
      (∃ z : ℝ, 0 < z ∧ aeval (z : ℂ) (chemicalJacobian β₁ β₂ β₃).charpoly = 0) ∧
      A₂ < 0 ∧
      (∃ φ : ℝ, 0 < φ ∧
        dispersionEvalP2 0 μ lam baselineAlpha baselineC0 baselineKappa baselineEta
          baselineD1 baselineD2 β₁ β₂ β₃ 0 0 0 kSq 0 (φ : ℂ) = 0) := by
  intro μ lam β₁ β₂ β₃ kSq A₂
  have hμ : shearModulus baselineE baselineNu = 3000000 / 299 := by
    rw [shearModulus_def, baselineE_def, baselineNu_def]; norm_num
  have hlam : lameFirstParam baselineE baselineNu = 297000000 / 299 := by
    rw [lameFirstParam_def, baselineE_def, baselineNu_def]; norm_num
  refine ⟨fun φ ↦ dispersionEvalP2_rho_zero_kSq_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
    ?_, ?_, ?_, ?_⟩
  · rw [chemicalJacobian_isHurwitzStable_iff (by norm_num [β₁]) (by norm_num [β₂, β₃])]
    norm_num [β₂, β₃]
  · have htr : (chemicalJacobian β₁ β₂ β₃).trace = 180739 / 210000 := by
      rw [trace_chemicalJacobian β₁ (by norm_num [β₂, β₃])]
      norm_num [β₁, β₂, β₃]
    have hdet : (chemicalJacobian β₁ β₂ β₃).det = 441 / 10000 := by
      rw [det_chemicalJacobian β₁ (by norm_num [β₂, β₃])]
      norm_num [β₁, β₂, β₃]
    have hchar : (chemicalJacobian β₁ β₂ β₃).charpoly =
        X ^ 2 - C (180739 / 210000 : ℝ) * X + C (441 / 10000 : ℝ) := by
      rw [Matrix.charpoly, Matrix.det_fin_two]
      simp only [Matrix.charmatrix_apply_eq,
        Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
        Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0)]
      have h0011 : chemicalJacobian β₁ β₂ β₃ 0 0 + chemicalJacobian β₁ β₂ β₃ 1 1 =
          180739 / 210000 := by
        simpa [Matrix.trace_fin_two] using htr
      have hdet' : chemicalJacobian β₁ β₂ β₃ 0 0 * chemicalJacobian β₁ β₂ β₃ 1 1 -
          chemicalJacobian β₁ β₂ β₃ 0 1 * chemicalJacobian β₁ β₂ β₃ 1 0 = 441 / 10000 := by
        simpa [Matrix.det_fin_two] using hdet
      have hexp : ∀ a b c d : ℝ,
          (X - C a) * (X - C b) - -C c * -C d = X ^ 2 - C (a + b) * X + C (a * b - c * d) := by
        intro a b c d; simp only [map_add, map_sub, map_mul]; ring
      rw [hexp, h0011, hdet']
    let q : ℝ[X] := (chemicalJacobian β₁ β₂ β₃).charpoly
    have hq_half : q.eval (1 / 2) < 0 := by
      dsimp [q]; rw [hchar]; simp; norm_num
    have hq_one : 0 < q.eval 1 := by
      dsimp [q]; rw [hchar]; simp; norm_num
    have hivt := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1) q.continuous.continuousOn
    obtain ⟨z, hzI, hz0⟩ := hivt ⟨hq_half.le, hq_one.le⟩
    refine ⟨z, lt_of_lt_of_le (by norm_num) hzI.1, ?_⟩
    have hmap : aeval (z : ℂ) q = ((q.eval z : ℝ) : ℂ) := by
      dsimp [q]
      rw [hchar]
      simp [Complex.coe_algebraMap]
    rw [show aeval (z : ℂ) (chemicalJacobian β₁ β₂ β₃).charpoly = aeval (z : ℂ) q from rfl,
      hmap]
    have hz0' : q.eval z = 0 := hz0
    rw [hz0', Complex.ofReal_zero]
  · dsimp only [A₂, μ, lam]
    rw [hμ, hlam, betaC_def, baselineC0_def, baselineAlpha_def, baselineD1_def, baselineD2_def,
      baselineKappa_def, baselineEta_def]
    norm_num [β₁, β₂, β₃, kSq]
  · let A₃ : ℝ := (baselineC0 * (2 * μ + lam) + baselineAlpha ^ 2) * kSq
    let A₁ : ℝ := (baselineKappa / baselineEta * (2 * μ + lam) * (baselineD1 + baselineD2) +
      (baselineC0 * (2 * μ + lam) + baselineAlpha ^ 2) * baselineD1 * baselineD2) * kSq ^ 3 -
      ((baselineC0 * (2 * μ + lam) + baselineAlpha ^ 2) * β₁ *
        betaDC baselineD1 baselineD2 β₂ β₃ +
        baselineKappa / baselineEta * (2 * μ + lam) * β₁ * betaC β₂ β₃) * kSq ^ 2 +
      (baselineC0 * (2 * μ + lam) + baselineAlpha ^ 2) * β₁ ^ 2 * (β₂ + β₃) ^ 2 * kSq
    let A₀ : ℝ := baselineKappa / baselineEta * (2 * μ + lam) * kSq ^ 2 *
      (baselineD1 * baselineD2 * kSq ^ 2 -
        β₁ * betaDC baselineD1 baselineD2 β₂ β₃ * kSq + β₁ ^ 2 * (β₂ + β₃) ^ 2)
    let p : ℝ[X] := degree3Poly A₃ A₂ A₁ A₀
    have heval_eq : ∀ φ : ℝ,
        dispersionEvalP2 0 μ lam baselineAlpha baselineC0 baselineKappa baselineEta
          baselineD1 baselineD2 β₁ β₂ β₃ 0 0 0 kSq 0 (φ : ℂ) =
          ((p.eval φ : ℝ) : ℂ) := fun φ ↦ by
      rw [dispersionEvalP2_def, coeffA5_def, coeffA4_def, coeffA3_def, coeffA2_def, coeffA1_def,
        coeffA0_def]
      dsimp only [p, degree3Poly, A₃, A₂, A₁, A₀]
      simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
      push_cast
      ring
    have hp_half : p.eval (1 / 2) < 0 := by
      dsimp only [p, degree3Poly, A₃, A₂, A₁, A₀, μ, lam]
      simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
      rw [hμ, hlam, betaC_def, betaDC_def, baselineC0_def, baselineAlpha_def, baselineD1_def,
        baselineD2_def, baselineKappa_def, baselineEta_def]
      norm_num [β₁, β₂, β₃, kSq]
    have hp_one : 0 < p.eval 1 := by
      dsimp only [p, degree3Poly, A₃, A₂, A₁, A₀, μ, lam]
      simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
      rw [hμ, hlam, betaC_def, betaDC_def, baselineC0_def, baselineAlpha_def, baselineD1_def,
        baselineD2_def, baselineKappa_def, baselineEta_def]
      norm_num [β₁, β₂, β₃, kSq]
    have hivt := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1) p.continuous.continuousOn
    obtain ⟨φ, hφI, hφ0⟩ := hivt ⟨hp_half.le, hp_one.le⟩
    have hφ0' : p.eval φ = 0 := hφ0
    exact ⟨φ, lt_of_lt_of_le (by norm_num) hφI.1, by rw [heval_eq, hφ0', Complex.ofReal_zero]⟩

end HomogeneousDispersion

/-! ### 2. Degree-5 and Degree-3 Routh–Hurwitz Equivalences and IVT Positive Real Root -/

section RouthHurwitzCriteria

private lemma coeff_degree5Poly (a₅ a₄ a₃ a₂ a₁ a₀ : ℝ) :
    (degree5Poly a₅ a₄ a₃ a₂ a₁ a₀).coeff 5 = a₅ ∧
    (degree5Poly a₅ a₄ a₃ a₂ a₁ a₀).coeff 4 = a₄ ∧
    (degree5Poly a₅ a₄ a₃ a₂ a₁ a₀).coeff 3 = a₃ ∧
    (degree5Poly a₅ a₄ a₃ a₂ a₁ a₀).coeff 2 = a₂ ∧
    (degree5Poly a₅ a₄ a₃ a₂ a₁ a₀).coeff 1 = a₁ ∧
    (degree5Poly a₅ a₄ a₃ a₂ a₁ a₀).coeff 0 = a₀ := by
  rw [degree5Poly_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]

private lemma coeff_degree5Poly_hi (a₅ a₄ a₃ a₂ a₁ a₀ : ℝ) :
    (degree5Poly a₅ a₄ a₃ a₂ a₁ a₀).coeff 6 = 0 ∧
    (degree5Poly a₅ a₄ a₃ a₂ a₁ a₀).coeff 7 = 0 := by
  rw [degree5Poly_def]
  constructor <;> simp [coeff_C_mul, coeff_X_pow]

private lemma degree5Poly_natDegree {a₅ : ℝ} (ha₅ : a₅ ≠ 0) (a₄ a₃ a₂ a₁ a₀ : ℝ) :
    (degree5Poly a₅ a₄ a₃ a₂ a₁ a₀).natDegree = 5 := by
  rw [degree5Poly_def]
  have hlow : (C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ : ℝ[X]).natDegree <
      (C a₅ * X ^ 5 : ℝ[X]).natDegree := by
    rw [natDegree_C_mul_X_pow 5 a₅ ha₅]
    compute_degree!
  have hassoc : C a₅ * X ^ 5 + C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ =
      C a₅ * X ^ 5 + (C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) := by ring
  rw [hassoc, natDegree_add_eq_left_of_natDegree_lt hlow, natDegree_C_mul_X_pow 5 a₅ ha₅]

private lemma degree5Poly_leadingCoeff {a₅ : ℝ} (ha₅ : a₅ ≠ 0) (a₄ a₃ a₂ a₁ a₀ : ℝ) :
    (degree5Poly a₅ a₄ a₃ a₂ a₁ a₀).leadingCoeff = a₅ := by
  rw [leadingCoeff, degree5Poly_natDegree ha₅]
  exact (coeff_degree5Poly a₅ a₄ a₃ a₂ a₁ a₀).1

private lemma degree5Poly_hurwitzMinor_one {a₅ : ℝ} (ha₅ : a₅ ≠ 0) (a₄ a₃ a₂ a₁ a₀ : ℝ) :
    (degree5Poly a₅ a₄ a₃ a₂ a₁ a₀).hurwitzMinor 1 = a₄ := by
  have hdeg : (degree5Poly a₅ a₄ a₃ a₂ a₁ a₀).natDegree = 5 :=
    degree5Poly_natDegree ha₅ a₄ a₃ a₂ a₁ a₀
  rw [Polynomial.hurwitzMinor_one (hdeg ▸ by norm_num), hdeg]
  exact (coeff_degree5Poly a₅ a₄ a₃ a₂ a₁ a₀).2.1

private lemma degree5Poly_hurwitzMinor_two {a₅ : ℝ} (ha₅ : a₅ ≠ 0) (a₄ a₃ a₂ a₁ a₀ : ℝ) :
    (degree5Poly a₅ a₄ a₃ a₂ a₁ a₀).hurwitzMinor 2 = a₃ * a₄ - a₂ * a₅ := by
  set p := degree5Poly a₅ a₄ a₃ a₂ a₁ a₀
  have hdeg : p.natDegree = 5 := degree5Poly_natDegree ha₅ a₄ a₃ a₂ a₁ a₀
  have hc := coeff_degree5Poly a₅ a₄ a₃ a₂ a₁ a₀
  rw [Polynomial.hurwitzMinor_def]
  split_ifs with hle
  · rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, Polynomial.hurwitzMatrix_apply, hdeg]
    norm_num
    rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1]
    ring
  · omega

private lemma degree5Poly_hurwitzMinor_three {a₅ : ℝ} (ha₅ : a₅ ≠ 0) (a₄ a₃ a₂ a₁ a₀ : ℝ) :
    (degree5Poly a₅ a₄ a₃ a₂ a₁ a₀).hurwitzMinor 3 =
      a₂ * a₃ * a₄ - a₂ ^ 2 * a₅ - a₁ * a₄ ^ 2 + a₀ * a₄ * a₅ := by
  set p := degree5Poly a₅ a₄ a₃ a₂ a₁ a₀
  have hdeg : p.natDegree = 5 := degree5Poly_natDegree ha₅ a₄ a₃ a₂ a₁ a₀
  have hc := coeff_degree5Poly a₅ a₄ a₃ a₂ a₁ a₀
  have hhi := coeff_degree5Poly_hi a₅ a₄ a₃ a₂ a₁ a₀
  rw [Polynomial.hurwitzMinor_def]
  split_ifs with hle
  · rw [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, Polynomial.hurwitzMatrix_apply, hdeg]
    norm_num
    rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2, hhi.1]
    ring
  · omega

private lemma degree5Poly_hurwitzMinor_four {a₅ : ℝ} (ha₅ : a₅ ≠ 0) (a₄ a₃ a₂ a₁ a₀ : ℝ) :
    (degree5Poly a₅ a₄ a₃ a₂ a₁ a₀).hurwitzMinor 4 =
      a₀ * a₂ * a₃ * a₅ - a₀ * a₃ ^ 2 * a₄ + a₁ * a₂ * a₃ * a₄ -
        a₁ * a₂ ^ 2 * a₅ - a₁ ^ 2 * a₄ ^ 2 + 2 * a₀ * a₁ * a₄ * a₅ - a₀ ^ 2 * a₅ ^ 2 := by
  set p := degree5Poly a₅ a₄ a₃ a₂ a₁ a₀
  have hdeg : p.natDegree = 5 := degree5Poly_natDegree ha₅ a₄ a₃ a₂ a₁ a₀
  have hc := coeff_degree5Poly a₅ a₄ a₃ a₂ a₁ a₀
  have hhi := coeff_degree5Poly_hi a₅ a₄ a₃ a₂ a₁ a₀
  rw [Polynomial.hurwitzMinor_def]
  split_ifs with hle
  · rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
      Matrix.det_fin_three, Matrix.submatrix_apply, Polynomial.hurwitzMatrix_apply,
      hdeg, Fin.succAbove]
    norm_num
    rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2, hhi.1, hhi.2]
    ring
  · omega

private lemma degree5Poly_hurwitzMinor_five {a₅ : ℝ} (ha₅ : a₅ ≠ 0) (a₄ a₃ a₂ a₁ a₀ : ℝ) :
    (degree5Poly a₅ a₄ a₃ a₂ a₁ a₀).hurwitzMinor 5 =
      a₀ * (degree5Poly a₅ a₄ a₃ a₂ a₁ a₀).hurwitzMinor 4 := by
  set p := degree5Poly a₅ a₄ a₃ a₂ a₁ a₀
  have hdeg : p.natDegree = 5 := degree5Poly_natDegree ha₅ a₄ a₃ a₂ a₁ a₀
  have hc := coeff_degree5Poly a₅ a₄ a₃ a₂ a₁ a₀
  let e : Fin 4 ⊕ Fin 1 ≃ Fin 5 :=
    { toFun := fun x ↦ match x with
        | Sum.inl i => i.castSucc
        | Sum.inr _ => 4
      invFun := fun i ↦ if hi : i.val < 4 then Sum.inl ⟨i.val, hi⟩ else Sum.inr 0
      left_inv := fun x ↦ by
        rcases x with i | j
        · simp [i.isLt]
        · fin_cases j; simp
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hsub : p.hurwitzMatrix.submatrix (Fin.castLE (by omega : 5 ≤ p.natDegree) ∘ e)
      (Fin.castLE (by omega : 5 ≤ p.natDegree) ∘ e) =
      Matrix.fromBlocks
        (p.hurwitzMatrix.submatrix (Fin.castLE (by omega : 4 ≤ p.natDegree))
          (Fin.castLE (by omega : 4 ≤ p.natDegree)))
        0
        (Matrix.of fun (_ : Fin 1) (j : Fin 4) ↦ p.hurwitzMatrix ⟨4, by omega⟩ ⟨j.val, by omega⟩)
        (Matrix.of fun (_ _ : Fin 1) ↦ a₀) := by
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · simp [e, Fin.castLE]
    · fin_cases j
      simp only [Matrix.submatrix_apply, Function.comp_apply, e, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, Polynomial.hurwitzMatrix_apply, hdeg]
      fin_cases i <;> norm_num
    · fin_cases i
      simp [e, Fin.castLE]
    · fin_cases i; fin_cases j
      simp only [Matrix.submatrix_apply, Function.comp_apply, e, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, Polynomial.hurwitzMatrix_apply, hdeg]
      dsimp
      exact hc.2.2.2.2.2
  rw [Polynomial.hurwitzMinor_def, Polynomial.hurwitzMinor_def]
  split_ifs with h5 h4
  · have hdet_eq : (p.hurwitzMatrix.submatrix (Fin.castLE h5) (Fin.castLE h5)).det =
        (p.hurwitzMatrix.submatrix (Fin.castLE h5 ∘ e) (Fin.castLE h5 ∘ e)).det := by
      simpa [Matrix.submatrix_submatrix] using
        (Matrix.det_submatrix_equiv_self e
          (p.hurwitzMatrix.submatrix (Fin.castLE h5) (Fin.castLE h5))).symm
    have hsub' : p.hurwitzMatrix.submatrix (Fin.castLE h5 ∘ e) (Fin.castLE h5 ∘ e) =
        Matrix.fromBlocks
          (p.hurwitzMatrix.submatrix (Fin.castLE h4) (Fin.castLE h4))
          0
          (Matrix.of fun (_ : Fin 1) (j : Fin 4) ↦ p.hurwitzMatrix ⟨4, by omega⟩ ⟨j.val, by omega⟩)
          (Matrix.of fun (_ _ : Fin 1) ↦ a₀) := by
      simpa using hsub
    rw [hdet_eq, hsub', Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_one]
    simp
    ring
  · omega
  · omega
  · omega

/-- **Fifth-order Routh–Hurwitz criterion (`(2.3)`–`(2.6)`, `z-for-arxiv.tex:506-511`)**:
for `0 < a₅`, `degree5Poly a₅ a₄ a₃ a₂ a₁ a₀` is Hurwitz stable if and only if all coefficients
`a₄, a₃, a₂, a₁, a₀` are strictly positive and the printed Routh–Hurwitz inequalities
`(2.4)`, `(2.5)`, and `(2.6)` hold (noting that `(2.6)` equals `a₄ * Δ₄`). -/
theorem degree5_routhHurwitz_iff {a₅ : ℝ} (ha₅ : 0 < a₅) (a₄ a₃ a₂ a₁ a₀ : ℝ) :
    (degree5Poly a₅ a₄ a₃ a₂ a₁ a₀).IsHurwitzStable ↔
      (0 < a₄ ∧ 0 < a₃ ∧ 0 < a₂ ∧ 0 < a₁ ∧ 0 < a₀) ∧
      0 < a₃ * a₄ - a₂ * a₅ ∧
      0 < a₂ * a₃ * a₄ - a₂ ^ 2 * a₅ - a₁ * a₄ ^ 2 + a₀ * a₄ * a₅ ∧
      0 < a₀ * a₂ * a₃ * a₄ * a₅ - a₀ * a₃ ^ 2 * a₄ ^ 2 + a₁ * a₂ * a₃ * a₄ ^ 2 -
        a₁ * a₂ ^ 2 * a₄ * a₅ - a₁ ^ 2 * a₄ ^ 3 + 2 * a₀ * a₁ * a₄ ^ 2 * a₅ -
        a₀ ^ 2 * a₄ * a₅ ^ 2 := by
  set p := degree5Poly a₅ a₄ a₃ a₂ a₁ a₀
  have hdeg : p.natDegree = 5 := degree5Poly_natDegree ha₅.ne' a₄ a₃ a₂ a₁ a₀
  have hlc : 0 < p.leadingCoeff := by
    rwa [degree5Poly_leadingCoeff ha₅.ne']
  have hm1 := degree5Poly_hurwitzMinor_one ha₅.ne' a₄ a₃ a₂ a₁ a₀
  have hm2 := degree5Poly_hurwitzMinor_two ha₅.ne' a₄ a₃ a₂ a₁ a₀
  have hm3 := degree5Poly_hurwitzMinor_three ha₅.ne' a₄ a₃ a₂ a₁ a₀
  have hm4 := degree5Poly_hurwitzMinor_four ha₅.ne' a₄ a₃ a₂ a₁ a₀
  have hm5 := degree5Poly_hurwitzMinor_five ha₅.ne' a₄ a₃ a₂ a₁ a₀
  have hfac : a₀ * a₂ * a₃ * a₄ * a₅ - a₀ * a₃ ^ 2 * a₄ ^ 2 + a₁ * a₂ * a₃ * a₄ ^ 2 -
      a₁ * a₂ ^ 2 * a₄ * a₅ - a₁ ^ 2 * a₄ ^ 3 + 2 * a₀ * a₁ * a₄ ^ 2 * a₅ -
      a₀ ^ 2 * a₄ * a₅ ^ 2 = a₄ * p.hurwitzMinor 4 := by
    rw [hm4]; ring
  rw [Polynomial.isHurwitzStable_iff_hurwitzMinor_pos_range hlc, hdeg]
  constructor
  · intro hall
    have h1 : 0 < p.hurwitzMinor 1 := hall 1 (by norm_num) (by norm_num)
    have h2 : 0 < p.hurwitzMinor 2 := hall 2 (by norm_num) (by norm_num)
    have h3 : 0 < p.hurwitzMinor 3 := hall 3 (by norm_num) (by norm_num)
    have h4 : 0 < p.hurwitzMinor 4 := hall 4 (by norm_num) (by norm_num)
    have hstab : p.IsHurwitzStable :=
      (Polynomial.isHurwitzStable_iff_hurwitzMinor_pos_range hlc).mpr (fun m hm1' hm' ↦
        hall m hm1' (hdeg ▸ hm'))
    have hc := coeff_degree5Poly a₅ a₄ a₃ a₂ a₁ a₀
    have hc4 : 0 < a₄ := hc.2.1 ▸ hstab.coeff_pos hlc 4 (by omega)
    have hc3 : 0 < a₃ := hc.2.2.1 ▸ hstab.coeff_pos hlc 3 (by omega)
    have hc2 : 0 < a₂ := hc.2.2.2.1 ▸ hstab.coeff_pos hlc 2 (by omega)
    have hc1 : 0 < a₁ := hc.2.2.2.2.1 ▸ hstab.coeff_pos hlc 1 (by omega)
    have hc0 : 0 < a₀ := hc.2.2.2.2.2 ▸ hstab.coeff_pos hlc 0 (by omega)
    refine ⟨⟨hc4, hc3, hc2, hc1, hc0⟩, hm2 ▸ h2, hm3 ▸ h3, ?_⟩
    rw [hfac]
    exact mul_pos hc4 h4
  · rintro ⟨⟨ha₄, _, _, _, ha₀⟩, h2, h3, h4prod⟩ m hm1' hm5'
    rw [hfac] at h4prod
    have h4 : 0 < p.hurwitzMinor 4 := pos_of_mul_pos_right h4prod ha₄.le
    obtain rfl | rfl | rfl | rfl | rfl : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
    · rwa [hm1]
    · rwa [hm2]
    · rwa [hm3]
    · exact h4
    · rw [hm5]; exact mul_pos ha₀ h4

/-- **Third-order Routh–Hurwitz criterion (`(2.7)`, `z-for-arxiv.tex:522`)**:
for `0 < a₃`, `degree3Poly a₃ a₂ a₁ a₀` is Hurwitz stable if and only if `0 < a₂`, `0 < a₁`,
`0 < a₀`, and `0 < a₁ * a₂ - a₀ * a₃`. -/
theorem degree3_routhHurwitz_iff {a₃ : ℝ} (ha₃ : 0 < a₃) (a₂ a₁ a₀ : ℝ) :
    (degree3Poly a₃ a₂ a₁ a₀).IsHurwitzStable ↔
      (0 < a₂ ∧ 0 < a₁ ∧ 0 < a₀) ∧ 0 < a₁ * a₂ - a₀ * a₃ := by
  set p := degree3Poly a₃ a₂ a₁ a₀
  have hp_ne : p ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun q : ℝ[X] ↦ q.coeff 3) h0
    dsimp [p] at hc
    rw [degree3Poly_def] at hc
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc
    norm_num at hc
    exact ha₃.ne' hc
  have ha3C : (a₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₃.ne'
  have heq : ∀ z : ℂ, aeval z p =
      (a₃ : ℂ) * (z ^ 3 + ((a₂ / a₃ : ℝ) : ℂ) * z ^ 2 + ((a₁ / a₃ : ℝ) : ℂ) * z +
        ((a₀ / a₃ : ℝ) : ℂ)) := fun z ↦ by
    dsimp [p]; rw [degree3Poly_def]
    simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, Complex.coe_algebraMap]
    push_cast; field_simp [ha3C]
  rw [Polynomial.isHurwitzStable_iff, and_iff_right hp_ne]
  have hiff : (∀ z : ℂ, aeval z p = 0 → z.re < 0) ↔
      ∀ z : ℂ, z ^ 3 + ((a₂ / a₃ : ℝ) : ℂ) * z ^ 2 + ((a₁ / a₃ : ℝ) : ℂ) * z +
        ((a₀ / a₃ : ℝ) : ℂ) = 0 → z.re < 0 := by
    refine forall_congr' fun z ↦ ?_
    rw [heq z, mul_eq_zero, or_iff_right ha3C]
  rw [hiff, Polynomial.forall_re_neg_of_cubic_iff]
  have hd2 : 0 < a₂ / a₃ ↔ 0 < a₂ := div_pos_iff_of_pos_right ha₃
  have hd1 : 0 < a₁ / a₃ ↔ 0 < a₁ := div_pos_iff_of_pos_right ha₃
  have hd0 : 0 < a₀ / a₃ ↔ 0 < a₀ := div_pos_iff_of_pos_right ha₃
  have hprod : a₀ / a₃ < (a₂ / a₃) * (a₁ / a₃) ↔ 0 < a₁ * a₂ - a₀ * a₃ := by
    have hmul : a₀ / a₃ < (a₂ / a₃) * (a₁ / a₃) ↔
        a₃ ^ 2 * (a₀ / a₃) < a₃ ^ 2 * ((a₂ / a₃) * (a₁ / a₃)) :=
      (mul_lt_mul_iff_right₀ (sq_pos_of_pos ha₃)).symm
    rw [hmul]
    have hL : a₃ ^ 2 * (a₀ / a₃) = a₀ * a₃ := by field_simp [ha₃.ne']
    have hR : a₃ ^ 2 * ((a₂ / a₃) * (a₁ / a₃)) = a₁ * a₂ := by field_simp [ha₃.ne']
    rw [hL, hR]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hd2, hd1, hd0, hprod]
  exact ⟨fun ⟨h2, h1, h0, hp⟩ ↦ ⟨⟨h2, h1, h0⟩, hp⟩, fun ⟨⟨h2, h1, h0⟩, hp⟩ ↦ ⟨h2, h1, h0, hp⟩⟩

/-- Every real polynomial `p` with positive leading coefficient and negative constant term
`p.coeff 0 < 0` admits a strictly positive real root `0 < x`, `p.eval x = 0`. -/
theorem exists_pos_real_root_of_coeff0_neg {p : ℝ[X]} (hlc : 0 < p.leadingCoeff)
    (hc0 : p.coeff 0 < 0) : ∃ x : ℝ, 0 < x ∧ p.eval x = 0 := by
  have hdeg_pos : 0 < p.natDegree := by
    by_contra h0
    have hd0 : p.natDegree = 0 := Nat.eq_zero_of_not_pos h0
    have hce : p.leadingCoeff = p.coeff 0 := by rw [leadingCoeff, hd0]
    linarith
  set n := p.natDegree
  set Csum : ℝ := ∑ i ∈ Finset.range n, |p.coeff i|
  set M : ℝ := max 1 ((Csum + 1) / p.leadingCoeff)
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  have hM_big : Csum + 1 ≤ p.leadingCoeff * M := by
    have hle : (Csum + 1) / p.leadingCoeff ≤ M := le_max_right _ _
    exact (div_le_iff₀' hlc).mp hle
  have hbound : -(Csum * M ^ (n - 1)) ≤ ∑ i ∈ Finset.range n, p.coeff i * M ^ i := by
    have h1 : ∀ i ∈ Finset.range n, -(|p.coeff i| * M ^ (n - 1)) ≤ p.coeff i * M ^ i := by
      intro i hi
      have hi_lt : i < n := Finset.mem_range.mp hi
      have hpow : M ^ i ≤ M ^ (n - 1) := pow_le_pow_right₀ hM_ge1 (by omega)
      have habs : |p.coeff i * M ^ i| ≤ |p.coeff i| * M ^ (n - 1) := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hM_pos.le i)]
        exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
      exact (abs_le.mp habs).1
    calc -(Csum * M ^ (n - 1))
        = ∑ i ∈ Finset.range n, -(|p.coeff i| * M ^ (n - 1)) := by
          dsimp [Csum]; rw [Finset.sum_mul, Finset.sum_neg_distrib]
      _ ≤ ∑ i ∈ Finset.range n, p.coeff i * M ^ i := Finset.sum_le_sum h1
  have heval_M : 0 < p.eval M := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
    have hlead : p.coeff n = p.leadingCoeff := rfl
    rw [hlead]
    have hpow_eq : M ^ n = M * M ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hdeg_pos, pow_succ']
    have hdiff : p.leadingCoeff * M ^ n - Csum * M ^ (n - 1) =
        (p.leadingCoeff * M - Csum) * M ^ (n - 1) := by rw [hpow_eq]; ring
    have hpow_pos : 0 < M ^ (n - 1) := pow_pos hM_pos _
    nlinarith
  have heval_0 : p.eval 0 < 0 := by rwa [← Polynomial.coeff_zero_eq_eval_zero]
  have hivt := intermediate_value_Icc hM_pos.le p.continuous.continuousOn
  obtain ⟨x, hxI, hx0⟩ := hivt ⟨heval_0.le, heval_M.le⟩
  have hx_ne : x ≠ 0 := fun hx_zero ↦ by rw [hx_zero] at hx0; linarith
  exact ⟨x, lt_of_le_of_ne hxI.1 hx_ne.symm, hx0⟩

/-- Any real polynomial with positive leading coefficient and negative constant term is not
Hurwitz stable (having a strictly positive real root). -/
theorem not_isHurwitzStable_of_coeff0_neg {p : ℝ[X]} (hlc : 0 < p.leadingCoeff)
    (hc0 : p.coeff 0 < 0) : ¬ p.IsHurwitzStable := by
  intro hstab
  obtain ⟨x, hx_pos, hx0⟩ := exists_pos_real_root_of_coeff0_neg hlc hc0
  have hxC : aeval (x : ℂ) p = 0 := by
    have hmap : aeval (x : ℂ) p = ((p.eval x : ℝ) : ℂ) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range,
        Complex.coe_algebraMap]
      push_cast
      rfl
    rw [hmap, hx0, Complex.ofReal_zero]
  have hlt := hstab.re_neg_of_aeval_eq_zero hxC
  simp only [Complex.ofReal_re] at hlt
  linarith

/-- Non-vacuity positive and negative witnesses for `homogeneousStability_iff` and
`degree5_routhHurwitz_iff`: `(X + 1)^5` is Hurwitz stable, and `β₂ = 1/2, β₃ = 1/2` satisfies
`(2.2)` whereas `β₂ = 1/10, β₃ = 1/2` violates `(2.2)`. -/
theorem homogeneous_and_degree5_witnesses :
    (degree5Poly 1 5 10 10 5 1).IsHurwitzStable ∧
      (∀ z : ℂ, aeval z (homogeneousCharPoly 1 1 1 (1 / 2) (1 / 2)) = 0 → z.re < 0) ∧
      ¬ (∀ z : ℂ, aeval z (homogeneousCharPoly 1 1 1 (1 / 10) (1 / 2)) = 0 → z.re < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [degree5_routhHurwitz_iff zero_lt_one]
    norm_num
  · have hpos := homogeneousStability_iff
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2 + 1 / 2)
    rw [hpos]
    norm_num
  · have hneg := homogeneousStability_iff
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 10 + 1 / 2)
    rw [hneg]
    norm_num

end RouthHurwitzCriteria

end Papers.arxiv_2001_00370
