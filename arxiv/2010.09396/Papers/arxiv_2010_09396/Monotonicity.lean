module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calin Iulian Martin, Ronald Quirchmayr,
   "Explicit and exact solutions concerning the Antarctic Circumpolar Current with variable
   density in spherical coordinates", arXiv:2010.09396 (v1), https://arxiv.org/abs/2010.09396,
   DOI: https://doi.org/10.1063/1.5120627. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2010_09396.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Surface Pressure-Elevation Monotonicity Relations for the ACC

Formalization of Section 4 of Martin and Quirchmayr (`arXiv:2010.09396v1`), relating the
meridional derivatives of the dimensionless surface pressure `Pcal(θ)` and free-surface elevation
`hcal(θ)` along the Antarctic Circumpolar Current (ACC) latitude band
`I = [3π / 4 - π / 18, 3π / 4 + π / 18]`.

## Main declarations

- `Papers.arxiv_2010_09396.SatisfiesSurfaceDerivRelation`: differential relation (4.1)
  between `deriv Pcal θ` and `deriv hcal θ`.
- `Papers.arxiv_2010_09396.pressure_elevation_deriv_relation`: derivation of (4.1) by
  differentiating the dimensionless surface pressure `Pcal(θ) = p((1 + hcal(θ)) R, θ) / P_a`.
- `Papers.arxiv_2010_09396.forcing_expansion_identity`: algebraic identity (4.4) rewriting
  the Coriolis-centripetal and meridional forcing combination under `G = -2 Ω w₀ cos θ`.
- `Papers.arxiv_2010_09396.accLatSet_forcing_sum_neg`,
  `Papers.arxiv_2010_09396.accLatSet_grav_centripetal_neg`: strict sign bounds on the two
  coefficient blocks of (4.1) in the physical ACC regime.
- `Papers.arxiv_2010_09396.acc_monotonicity`,
  `Papers.arxiv_2010_09396.acc_monotonicity_pressure_of_elevation`,
  `Papers.arxiv_2010_09396.acc_monotonicity_elevation_of_pressure`: Proposition 4.1, showing
  that `0 ≤ deriv hcal θ → deriv Pcal θ < 0` and `0 ≤ deriv Pcal θ → deriv hcal θ < 0` on `I`.
- `Papers.arxiv_2010_09396.acc_physical_regime_nonempty`: concrete physical oceanic parameter
  witness confirming joint satisfiability of all hypotheses of `acc_monotonicity`.

## Source correspondence

- `SatisfiesSurfaceDerivRelation`, `pressure_elevation_deriv_relation`: differential relation
  between dimensionless surface pressure and elevation (`ACCdensity_final.tex`, Section 4,
  Eq. (4.1)).
- `forcing_expansion_identity`: leading-order meridional forcing relation and expansion
  (`ACCdensity_final.tex`, Section 4, Eqs. (4.3)–(4.4)).
- `acc_monotonicity`, `acc_monotonicity_pressure_of_elevation`,
  `acc_monotonicity_elevation_of_pressure`: Proposition 4.1 (`ACCdensity_final.tex`, Section 4).
-/

public section

namespace Papers.arxiv_2010_09396

/-- Differential relation `(4.1)` between the meridional derivatives of the dimensionless
surface pressure `Pcal(θ)` and dimensionless free-surface elevation `hcal(θ)` at `θ`. -/
def SatisfiesSurfaceDerivRelation (ρ : ℝ → ℝ → ℝ) (g Ω : ℝ) (G w : ℝ → ℝ → ℝ)
    (Pa R : ℝ) (hcal Pcal : ℝ → ℝ) (θ : ℝ) : Prop :=
  (Pa / ρ ((1 + hcal θ) * R) θ) * deriv Pcal θ =
    (-g * R +
        (w ((1 + hcal θ) * R) θ + Ω * (1 + hcal θ) * R * Real.sin θ) ^ 2 / (1 + hcal θ)) *
      deriv hcal θ +
    (w ((1 + hcal θ) * R) θ + Ω * (1 + hcal θ) * R * Real.sin θ) ^ 2 * Real.cot θ +
    (1 + hcal θ) * R * G ((1 + hcal θ) * R) θ

/-- Unfolding characterization of `SatisfiesSurfaceDerivRelation`. -/
@[simp]
lemma satisfiesSurfaceDerivRelation_iff (ρ : ℝ → ℝ → ℝ) (g Ω : ℝ) (G w : ℝ → ℝ → ℝ)
    (Pa R : ℝ) (hcal Pcal : ℝ → ℝ) (θ : ℝ) :
    SatisfiesSurfaceDerivRelation ρ g Ω G w Pa R hcal Pcal θ ↔
      (Pa / ρ ((1 + hcal θ) * R) θ) * deriv Pcal θ =
        (-g * R +
            (w ((1 + hcal θ) * R) θ + Ω * (1 + hcal θ) * R * Real.sin θ) ^ 2 / (1 + hcal θ)) *
          deriv hcal θ +
        (w ((1 + hcal θ) * R) θ + Ω * (1 + hcal θ) * R * Real.sin θ) ^ 2 * Real.cot θ +
        (1 + hcal θ) * R * G ((1 + hcal θ) * R) θ := by
  unfold SatisfiesSurfaceDerivRelation; rfl

/-- Derivation of the differential relation `(4.1)` (`\label{rel_ph}`) between `deriv Pcal θ₀`
and `deriv hcal θ₀` from the chain rule applied to `Pcal(θ) = p((1 + hcal(θ)) R, θ) / P_a`
together with the explicit pressure partial derivatives `p_r` and `p_θ`. -/
theorem pressure_elevation_deriv_relation
    {ρ ρθ Hr G pr pθ H : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    {g Ω Pa a b R θ₀ : ℝ} {hcal Pcal : ℝ → ℝ}
    (hPcal : ∀ᶠ θ in nhds θ₀,
      Pcal θ = explicitPressure g ρ ρθ Hr F H a b ((1 + hcal θ) * R) θ / Pa)
    (hhcal : DifferentiableAt ℝ hcal θ₀)
    (hp : HasFDerivAt (Function.uncurry (explicitPressure g ρ ρθ Hr F H a b))
      ((pr ((1 + hcal θ₀) * R) θ₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (pθ ((1 + hcal θ₀) * R) θ₀) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((1 + hcal θ₀) * R, θ₀))
    (hPa : Pa ≠ 0)
    (hρ : ρ ((1 + hcal θ₀) * R) θ₀ ≠ 0)
    (hh1 : 1 + hcal θ₀ ≠ 0)
    (hR : R ≠ 0)
    (hH : H ((1 + hcal θ₀) * R) θ₀ = forcingTermH ρ G ((1 + hcal θ₀) * R) θ₀)
    (hpr : pr ((1 + hcal θ₀) * R) θ₀ =
      -g * ρ ((1 + hcal θ₀) * R) θ₀ +
        (1 / ((1 + hcal θ₀) * R)) *
          (ρ ((1 + hcal θ₀) * R) θ₀ *
            (explicitAzimuthalVel Ω g ρ ρθ Hr F ((1 + hcal θ₀) * R) θ₀ +
              Ω * (1 + hcal θ₀) * R * Real.sin θ₀) ^ 2))
    (hpθ : pθ ((1 + hcal θ₀) * R) θ₀ =
      H ((1 + hcal θ₀) * R) θ₀ +
        Real.cot θ₀ *
          (ρ ((1 + hcal θ₀) * R) θ₀ *
            (explicitAzimuthalVel Ω g ρ ρθ Hr F ((1 + hcal θ₀) * R) θ₀ +
              Ω * (1 + hcal θ₀) * R * Real.sin θ₀) ^ 2)) :
    SatisfiesSurfaceDerivRelation ρ g Ω G (explicitAzimuthalVel Ω g ρ ρθ Hr F)
      Pa R hcal Pcal θ₀ := by
  set r₀ : ℝ := (1 + hcal θ₀) * R
  set w₀ : ℝ := explicitAzimuthalVel Ω g ρ ρθ Hr F r₀ θ₀
  set ρ₀ : ℝ := ρ r₀ θ₀
  have hr : HasDerivAt (fun θ ↦ (1 + hcal θ) * R) (deriv hcal θ₀ * R) θ₀ := by
    have h1 : HasDerivAt (fun θ ↦ 1 + hcal θ) (deriv hcal θ₀) θ₀ :=
      (hhcal.hasDerivAt).const_add 1
    simpa using h1.mul_const R
  have hpair : HasDerivAt (fun θ ↦ ((1 + hcal θ) * R, θ)) (deriv hcal θ₀ * R, 1) θ₀ :=
    hr.prodMk (hasDerivAt_id θ₀)
  have hcomp : HasDerivAt
      (fun θ ↦ explicitPressure g ρ ρθ Hr F H a b ((1 + hcal θ) * R) θ)
      (pr r₀ θ₀ * (deriv hcal θ₀ * R) + pθ r₀ θ₀) θ₀ := by
    have h0 := hp.comp_hasDerivAt_of_eq θ₀ hpair rfl
    simpa [Function.comp_def, r₀, mul_comm] using h0
  have hdiv : HasDerivAt
      (fun θ ↦ explicitPressure g ρ ρθ Hr F H a b ((1 + hcal θ) * R) θ / Pa)
      ((pr r₀ θ₀ * (deriv hcal θ₀ * R) + pθ r₀ θ₀) / Pa) θ₀ :=
    hcomp.div_const Pa
  have hP_deriv : deriv Pcal θ₀ = (pr r₀ θ₀ * (deriv hcal θ₀ * R) + pθ r₀ θ₀) / Pa :=
    (hdiv.congr_of_eventuallyEq hPcal).deriv
  rw [satisfiesSurfaceDerivRelation_iff, hP_deriv]
  have hH' : H r₀ θ₀ = r₀ * ρ₀ * G r₀ θ₀ := by
    simpa [forcingTermH_def, r₀, ρ₀] using hH
  have hpr' : pr r₀ θ₀ =
      -g * ρ₀ +
        (1 / r₀) * (ρ₀ * (w₀ + Ω * (1 + hcal θ₀) * R * Real.sin θ₀) ^ 2) := by
    simpa [r₀, w₀, ρ₀] using hpr
  have hpθ' : pθ r₀ θ₀ =
      H r₀ θ₀ + Real.cot θ₀ * (ρ₀ * (w₀ + Ω * (1 + hcal θ₀) * R * Real.sin θ₀) ^ 2) := by
    simpa [r₀, w₀, ρ₀] using hpθ
  have hρ₀ : ρ₀ ≠ 0 := hρ
  have hr₀_ne : r₀ ≠ 0 := mul_ne_zero hh1 hR
  change (Pa / ρ₀) * ((pr r₀ θ₀ * (deriv hcal θ₀ * R) + pθ r₀ θ₀) / Pa) =
    (-g * R + (w₀ + Ω * (1 + hcal θ₀) * R * Real.sin θ₀) ^ 2 / (1 + hcal θ₀)) *
      deriv hcal θ₀ +
    (w₀ + Ω * (1 + hcal θ₀) * R * Real.sin θ₀) ^ 2 * Real.cot θ₀ +
    (1 + hcal θ₀) * R * G r₀ θ₀
  rw [hpr', hpθ', hH']
  dsimp only [r₀] at hr₀_ne ⊢
  field_simp [hPa, hρ₀, hh1, hR, hr₀_ne]
  ring

/-- Algebraic expansion `(4.4)` (`\label{second_third}`) of the Coriolis-centripetal and
meridional forcing terms under the leading-order balance `G((1 + h) R, θ) = -2 Ω w₀ cos θ`
(`\label{forcing}`). -/
theorem forcing_expansion_identity {G w₀ : ℝ → ℝ → ℝ} {Ω R hθ wθ θ : ℝ}
    (hG : G ((1 + hθ) * R) θ = -2 * Ω * w₀ ((1 + hθ) * R) θ * Real.cos θ) :
    (wθ + Ω * (1 + hθ) * R * Real.sin θ) ^ 2 * Real.cot θ +
        (1 + hθ) * R * G ((1 + hθ) * R) θ =
      (wθ ^ 2 + 2 * Ω * R * (1 + hθ) * wθ * Real.sin θ) * Real.cot θ +
        Ω * R * (1 + hθ) *
          (Ω * R * (1 + hθ) * Real.sin θ - 2 * w₀ ((1 + hθ) * R) θ) * Real.cos θ := by
  rw [hG]
  by_cases hsin : Real.sin θ = 0
  · simp [hsin]
    ring
  · rw [Real.cot_eq_cos_div_sin]
    field_simp [hsin]
    ring

/-- Polar angles `θ ∈ accLatSet` lie strictly between `π / 2` and `π`. -/
lemma accLatSet_pi_div_two_lt_and_lt_pi {θ : ℝ} (hθ : θ ∈ accLatSet) :
    Real.pi / 2 < θ ∧ θ < Real.pi := by
  rw [accLatSet_def, Set.mem_Icc] at hθ
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor <;> linarith [hθ.1, hθ.2]

/-- Trigonometric bounds `1 / 2 ≤ sin θ`, `sin θ ≤ 1`, and `cos θ < 0` across the ACC latitude
band `accLatSet = [3π / 4 - π / 18, 3π / 4 + π / 18]`. -/
lemma accLatSet_trig_bounds {θ : ℝ} (hθ : θ ∈ accLatSet) :
    1 / 2 ≤ Real.sin θ ∧ Real.sin θ ≤ 1 ∧ Real.cos θ < 0 := by
  rcases accLatSet_pi_div_two_lt_and_lt_pi hθ with ⟨hgt, hlt⟩
  rw [accLatSet_def, Set.mem_Icc] at hθ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
  have hcos_neg : Real.cos θ < 0 := by
    apply Real.cos_neg_of_pi_div_two_lt_of_lt hgt
    linarith
  have hsin_ge : 1 / 2 ≤ Real.sin θ := by
    have h1 : -(Real.pi / 2) ≤ Real.pi / 6 := by linarith
    have h2 : Real.pi - θ ≤ Real.pi / 2 := by linarith
    have h3 : Real.pi / 6 ≤ Real.pi - θ := by linarith [hθ.2]
    have hle := Real.sin_le_sin_of_le_of_le_pi_div_two h1 h2 h3
    rw [Real.sin_pi_div_six, Real.sin_pi_sub] at hle
    exact hle
  exact ⟨hsin_ge, hsin_le, hcos_neg⟩

/-- In the physical ACC regime (`|w| ≤ 3`, `|w₀| ≤ 3`, `|h| < 10⁻⁵`, `400 ≤ Ω R`,
`G = -2 Ω w₀ cos θ`), the combined forcing and Coriolis-centripetal expression `(4.4)` is
strictly negative throughout `accLatSet`. -/
theorem accLatSet_forcing_sum_neg {G w₀ : ℝ → ℝ → ℝ} {Ω R hθ wθ θ : ℝ}
    (hθ_mem : θ ∈ accLatSet)
    (hR : 0 < R)
    (hΩ : 0 < Ω)
    (hh : |hθ| < (10 : ℝ) ^ (-5 : ℤ))
    (hw : |wθ| ≤ 3)
    (hw₀ : |w₀ ((1 + hθ) * R) θ| ≤ 3)
    (hΩR : 400 ≤ Ω * R)
    (hG : G ((1 + hθ) * R) θ = -2 * Ω * w₀ ((1 + hθ) * R) θ * Real.cos θ) :
    (wθ + Ω * (1 + hθ) * R * Real.sin θ) ^ 2 * Real.cot θ +
      (1 + hθ) * R * G ((1 + hθ) * R) θ < 0 := by
  rw [forcing_expansion_identity hG]
  rcases accLatSet_trig_bounds hθ_mem with ⟨hsin_ge, hsin_le, hcos_neg⟩
  have hsin_pos : 0 < Real.sin θ := by linarith
  have hnegcos_pos : 0 < -Real.cos θ := by linarith
  rcases abs_lt.mp hh with ⟨hh_lo, _⟩
  have heps : (10 : ℝ) ^ (-5 : ℤ) = 1 / 100000 := by norm_num
  rw [heps] at hh_lo
  have h1h_gt : 99999 / 100000 < 1 + hθ := by linarith
  have h1h_pos : 0 < 1 + hθ := by linarith
  set X : ℝ := Ω * R * (1 + hθ)
  have hX_gt : 399 < X := by
    have : 400 * (99999 / 100000 : ℝ) < Ω * R * (1 + hθ) := by
      nlinarith [mul_pos hΩ hR]
    linarith
  rcases abs_le.mp hw with ⟨hw_lo, hw_hi⟩
  rcases abs_le.mp hw₀ with ⟨_, hw₀_hi⟩
  have hw_sq : wθ ^ 2 ≤ 9 := by nlinarith
  have hw_lin : -(2 * X * 3 * Real.sin θ) ≤ 2 * Ω * R * (1 + hθ) * wθ * Real.sin θ := by
    have hcoeff : 0 ≤ 2 * X * Real.sin θ := by positivity
    have hmul : 2 * X * Real.sin θ * (-3) ≤ 2 * X * Real.sin θ * wθ :=
      mul_le_mul_of_nonneg_left hw_lo hcoeff
    have heq1 : 2 * X * Real.sin θ * (-3) = -(2 * X * 3 * Real.sin θ) := by ring
    have heq2 : 2 * X * Real.sin θ * wθ = 2 * Ω * R * (1 + hθ) * wθ * Real.sin θ := by
      dsimp only [X]; ring
    linarith
  have hcot_eq : Real.cot θ = -((-Real.cos θ) / Real.sin θ) := by
    rw [Real.cot_eq_cos_div_sin]; ring
  have hterm1 : (wθ ^ 2 + 2 * Ω * R * (1 + hθ) * wθ * Real.sin θ) * Real.cot θ ≤
      (18 + 12 * X) * (-Real.cos θ) := by
    have hnum_ge : -(9 + 6 * X * Real.sin θ) ≤
        wθ ^ 2 + 2 * Ω * R * (1 + hθ) * wθ * Real.sin θ := by
      have : 0 ≤ wθ ^ 2 := sq_nonneg wθ
      linarith
    have hratio : (-Real.cos θ) / Real.sin θ ≤ 2 * (-Real.cos θ) := by
      rw [div_le_iff₀ hsin_pos]
      nlinarith
    have hneg_cot : 0 ≤ -Real.cot θ := by
      rw [hcot_eq]
      have : 0 ≤ (-Real.cos θ) / Real.sin θ := div_nonneg hnegcos_pos.le hsin_pos.le
      linarith
    have hstep1 : (wθ ^ 2 + 2 * Ω * R * (1 + hθ) * wθ * Real.sin θ) * Real.cot θ ≤
        (9 + 6 * X * Real.sin θ) * (-Real.cot θ) := by
      nlinarith
    have hstep2 : (9 + 6 * X * Real.sin θ) * (-Real.cot θ) ≤
        (9 + 6 * X) * (2 * (-Real.cos θ)) := by
      have hnonneg1 : 0 ≤ 9 + 6 * X * Real.sin θ := by positivity
      have hnonneg2 : 0 ≤ 9 + 6 * X := by positivity
      have h1 : 9 + 6 * X * Real.sin θ ≤ 9 + 6 * X := by nlinarith
      have h2 : -Real.cot θ ≤ 2 * (-Real.cos θ) := by rw [hcot_eq]; linarith
      exact mul_le_mul h1 h2 hneg_cot hnonneg2
    linarith
  have hterm2 : Ω * R * (1 + hθ) *
      (Ω * R * (1 + hθ) * Real.sin θ - 2 * w₀ ((1 + hθ) * R) θ) * Real.cos θ ≤
      -(X * (X / 2 - 6)) * (-Real.cos θ) := by
    have hbracket : X / 2 - 6 ≤ Ω * R * (1 + hθ) * Real.sin θ - 2 * w₀ ((1 + hθ) * R) θ := by
      have : X * (1 / 2) ≤ X * Real.sin θ := mul_le_mul_of_nonneg_left hsin_ge (by linarith)
      dsimp only [X] at this ⊢
      linarith
    have hprod : X * (X / 2 - 6) ≤
        Ω * R * (1 + hθ) * (Ω * R * (1 + hθ) * Real.sin θ - 2 * w₀ ((1 + hθ) * R) θ) := by
      dsimp only [X] at hbracket ⊢
      exact mul_le_mul_of_nonneg_left hbracket (by positivity)
    have hcos_eq : Real.cos θ = -(-Real.cos θ) := by ring
    rw [hcos_eq]
    nlinarith
  have hquad : (18 + 12 * X) - X * (X / 2 - 6) < 0 := by nlinarith
  nlinarith

/-- In the physical ACC regime (`(Ω R (1 + 10⁻⁵) + 3)² < g R (1 - 10⁻⁵)`), the gravitational
restoring term `-g R` dominates the centripetal-azimuthal term `(w + Ω (1 + h) R sin θ)² / (1 + h)`
throughout `accLatSet`. -/
theorem accLatSet_grav_centripetal_neg {g Ω R hθ wθ θ : ℝ}
    (hθ_mem : θ ∈ accLatSet)
    (hR : 0 < R)
    (hΩ : 0 < Ω)
    (hh : |hθ| < (10 : ℝ) ^ (-5 : ℤ))
    (hw : |wθ| ≤ 3)
    (hgrav : (Ω * R * (1 + (10 : ℝ) ^ (-5 : ℤ)) + 3) ^ 2 <
      g * R * (1 - (10 : ℝ) ^ (-5 : ℤ))) :
    -g * R + (wθ + Ω * (1 + hθ) * R * Real.sin θ) ^ 2 / (1 + hθ) < 0 := by
  rcases accLatSet_trig_bounds hθ_mem with ⟨hsin_ge, hsin_le, _⟩
  have hsin_pos : 0 < Real.sin θ := by linarith
  rcases abs_lt.mp hh with ⟨hh_lo, hh_hi⟩
  have heps : (10 : ℝ) ^ (-5 : ℤ) = 1 / 100000 := by norm_num
  have h1eps_pos : 0 < 1 - (10 : ℝ) ^ (-5 : ℤ) := by norm_num
  have h1h_pos : 0 < 1 + hθ := by linarith [heps, hh_lo]
  rcases abs_le.mp hw with ⟨hw_lo, hw_hi⟩
  have hvel_hi : wθ + Ω * (1 + hθ) * R * Real.sin θ ≤
      Ω * R * (1 + (10 : ℝ) ^ (-5 : ℤ)) + 3 := by
    have h1 : Ω * (1 + hθ) * R * Real.sin θ ≤ Ω * R * (1 + (10 : ℝ) ^ (-5 : ℤ)) := by
      have : Ω * (1 + hθ) * R * Real.sin θ ≤ Ω * (1 + hθ) * R * 1 :=
        mul_le_mul_of_nonneg_left hsin_le (by positivity)
      nlinarith [mul_pos hΩ hR]
    linarith
  have hvel_lo : -(Ω * R * (1 + (10 : ℝ) ^ (-5 : ℤ)) + 3) ≤
      wθ + Ω * (1 + hθ) * R * Real.sin θ := by
    have : 0 ≤ Ω * (1 + hθ) * R * Real.sin θ := by positivity
    have : 0 ≤ Ω * R * (1 + (10 : ℝ) ^ (-5 : ℤ)) := by positivity
    linarith
  have hsq : (wθ + Ω * (1 + hθ) * R * Real.sin θ) ^ 2 ≤
      (Ω * R * (1 + (10 : ℝ) ^ (-5 : ℤ)) + 3) ^ 2 := by
    nlinarith
  have hgR_pos : 0 < g * R := by
    have hpos_sq : 0 < (Ω * R * (1 + (10 : ℝ) ^ (-5 : ℤ)) + 3) ^ 2 := by positivity
    nlinarith
  have hrhs : (Ω * R * (1 + (10 : ℝ) ^ (-5 : ℤ)) + 3) ^ 2 < g * R * (1 + hθ) := by
    nlinarith
  have hdiv : (wθ + Ω * (1 + hθ) * R * Real.sin θ) ^ 2 / (1 + hθ) < g * R := by
    rw [div_lt_iff₀ h1h_pos]
    linarith
  linarith

/-- **Proposition 4.1** (`\label{mon_prop}`): in the Antarctic Circumpolar Current region
`θ ∈ accLatSet` under the leading-order forcing relation `G((1 + hcal(θ)) R, θ) = -2 Ω w₀ cos θ`
and physical oceanic parameter bounds, the dimensionless surface pressure `Pcal(θ)` and
dimensionless free-surface elevation `hcal(θ)` satisfy the opposite-sign monotonicity relations:
- (i) if `0 ≤ deriv hcal θ`, then `deriv Pcal θ < 0`;
- (ii) if `0 ≤ deriv Pcal θ`, then `deriv hcal θ < 0`. -/
theorem acc_monotonicity {ρ : ℝ → ℝ → ℝ} {g Ω Pa R θ : ℝ} {G w w₀ : ℝ → ℝ → ℝ}
    {hcal Pcal : ℝ → ℝ}
    (hθ : θ ∈ accLatSet)
    (hrel : SatisfiesSurfaceDerivRelation ρ g Ω G w Pa R hcal Pcal θ)
    (hG : G ((1 + hcal θ) * R) θ = -2 * Ω * w₀ ((1 + hcal θ) * R) θ * Real.cos θ)
    (hR : 0 < R)
    (hΩ : 0 < Ω)
    (hPa : 0 < Pa)
    (hρ : 0 < ρ ((1 + hcal θ) * R) θ)
    (hh : |hcal θ| < (10 : ℝ) ^ (-5 : ℤ))
    (hw : |w ((1 + hcal θ) * R) θ| ≤ 3)
    (hw₀ : |w₀ ((1 + hcal θ) * R) θ| ≤ 3)
    (hΩR : 400 ≤ Ω * R)
    (hgrav : (Ω * R * (1 + (10 : ℝ) ^ (-5 : ℤ)) + 3) ^ 2 <
      g * R * (1 - (10 : ℝ) ^ (-5 : ℤ))) :
    (0 ≤ deriv hcal θ → deriv Pcal θ < 0) ∧ (0 ≤ deriv Pcal θ → deriv hcal θ < 0) := by
  have hA : -g * R +
      (w ((1 + hcal θ) * R) θ + Ω * (1 + hcal θ) * R * Real.sin θ) ^ 2 / (1 + hcal θ) < 0 :=
    accLatSet_grav_centripetal_neg hθ hR hΩ hh hw hgrav
  have hB : (w ((1 + hcal θ) * R) θ + Ω * (1 + hcal θ) * R * Real.sin θ) ^ 2 * Real.cot θ +
      (1 + hcal θ) * R * G ((1 + hcal θ) * R) θ < 0 :=
    accLatSet_forcing_sum_neg hθ hR hΩ hh hw hw₀ hΩR hG
  have hcoeff : 0 < Pa / ρ ((1 + hcal θ) * R) θ := div_pos hPa hρ
  rw [satisfiesSurfaceDerivRelation_iff] at hrel
  refine ⟨fun hh' ↦ ?_, fun hP' ↦ ?_⟩
  · have hAh' : (-g * R +
        (w ((1 + hcal θ) * R) θ + Ω * (1 + hcal θ) * R * Real.sin θ) ^ 2 / (1 + hcal θ)) *
        deriv hcal θ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hA.le hh'
    have hlhs : (Pa / ρ ((1 + hcal θ) * R) θ) * deriv Pcal θ < 0 := by linarith
    by_contra! hP'
    have hnonneg : 0 ≤ (Pa / ρ ((1 + hcal θ) * R) θ) * deriv Pcal θ :=
      mul_nonneg hcoeff.le hP'
    linarith
  · have hlhs : 0 ≤ (Pa / ρ ((1 + hcal θ) * R) θ) * deriv Pcal θ :=
      mul_nonneg hcoeff.le hP'
    have hAh' : 0 < (-g * R +
        (w ((1 + hcal θ) * R) θ + Ω * (1 + hcal θ) * R * Real.sin θ) ^ 2 / (1 + hcal θ)) *
        deriv hcal θ := by linarith
    by_contra! hh'
    have hnonpos : (-g * R +
        (w ((1 + hcal θ) * R) θ + Ω * (1 + hcal θ) * R * Real.sin θ) ^ 2 / (1 + hcal θ)) *
        deriv hcal θ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hA.le hh'
    linarith

/-- Part (i) of Proposition 4.1 (`\label{prop_mon_i}`): non-decreasing free-surface elevation
(`0 ≤ deriv hcal θ`) implies strictly decreasing surface pressure (`deriv Pcal θ < 0`). -/
theorem acc_monotonicity_pressure_of_elevation {ρ : ℝ → ℝ → ℝ} {g Ω Pa R θ : ℝ}
    {G w w₀ : ℝ → ℝ → ℝ} {hcal Pcal : ℝ → ℝ}
    (hθ : θ ∈ accLatSet)
    (hrel : SatisfiesSurfaceDerivRelation ρ g Ω G w Pa R hcal Pcal θ)
    (hG : G ((1 + hcal θ) * R) θ = -2 * Ω * w₀ ((1 + hcal θ) * R) θ * Real.cos θ)
    (hR : 0 < R)
    (hΩ : 0 < Ω)
    (hPa : 0 < Pa)
    (hρ : 0 < ρ ((1 + hcal θ) * R) θ)
    (hh : |hcal θ| < (10 : ℝ) ^ (-5 : ℤ))
    (hw : |w ((1 + hcal θ) * R) θ| ≤ 3)
    (hw₀ : |w₀ ((1 + hcal θ) * R) θ| ≤ 3)
    (hΩR : 400 ≤ Ω * R)
    (hgrav : (Ω * R * (1 + (10 : ℝ) ^ (-5 : ℤ)) + 3) ^ 2 <
      g * R * (1 - (10 : ℝ) ^ (-5 : ℤ)))
    (hh' : 0 ≤ deriv hcal θ) :
    deriv Pcal θ < 0 :=
  (acc_monotonicity hθ hrel hG hR hΩ hPa hρ hh hw hw₀ hΩR hgrav).1 hh'

/-- Part (ii) of Proposition 4.1 (`\label{prop_mon_ii}`): non-decreasing surface pressure
(`0 ≤ deriv Pcal θ`) implies strictly decreasing free-surface elevation (`deriv hcal θ < 0`). -/
theorem acc_monotonicity_elevation_of_pressure {ρ : ℝ → ℝ → ℝ} {g Ω Pa R θ : ℝ}
    {G w w₀ : ℝ → ℝ → ℝ} {hcal Pcal : ℝ → ℝ}
    (hθ : θ ∈ accLatSet)
    (hrel : SatisfiesSurfaceDerivRelation ρ g Ω G w Pa R hcal Pcal θ)
    (hG : G ((1 + hcal θ) * R) θ = -2 * Ω * w₀ ((1 + hcal θ) * R) θ * Real.cos θ)
    (hR : 0 < R)
    (hΩ : 0 < Ω)
    (hPa : 0 < Pa)
    (hρ : 0 < ρ ((1 + hcal θ) * R) θ)
    (hh : |hcal θ| < (10 : ℝ) ^ (-5 : ℤ))
    (hw : |w ((1 + hcal θ) * R) θ| ≤ 3)
    (hw₀ : |w₀ ((1 + hcal θ) * R) θ| ≤ 3)
    (hΩR : 400 ≤ Ω * R)
    (hgrav : (Ω * R * (1 + (10 : ℝ) ^ (-5 : ℤ)) + 3) ^ 2 <
      g * R * (1 - (10 : ℝ) ^ (-5 : ℤ)))
    (hP' : 0 ≤ deriv Pcal θ) :
    deriv hcal θ < 0 :=
  (acc_monotonicity hθ hrel hG hR hΩ hPa hρ hh hw hw₀ hΩR hgrav).2 hP'

/-- Non-vacuity witness on physical oceanic parameters for the Antarctic Circumpolar Current:
Earth radius `R = 6371000` m, gravity `g = 9.81` m/s², Earth rotation rate `Ω = 7.29 × 10⁻⁵` rad/s,
reference atmospheric pressure `P_a = 101325` Pa, seawater density `ρ = 1027` kg/m³, undisturbed
free surface `hcal = 0`, eastward flow speed `w = w₀ = 1` m/s, and center polar angle
`θ = 3π / 4` simultaneously satisfy every hypothesis of `acc_monotonicity` and yield
`deriv Pcal (3π / 4) < 0`. -/
theorem acc_physical_regime_nonempty :
    ∃ (ρ : ℝ → ℝ → ℝ) (g Ω Pa R θ : ℝ) (G w w₀ : ℝ → ℝ → ℝ) (hcal Pcal : ℝ → ℝ),
      R = 6371000 ∧ g = 9.81 ∧ Ω = 7.29e-5 ∧ Pa = 101325 ∧
      θ ∈ accLatSet ∧
      SatisfiesSurfaceDerivRelation ρ g Ω G w Pa R hcal Pcal θ ∧
      G ((1 + hcal θ) * R) θ = -2 * Ω * w₀ ((1 + hcal θ) * R) θ * Real.cos θ ∧
      0 < R ∧ 0 < Ω ∧ 0 < Pa ∧ 0 < ρ ((1 + hcal θ) * R) θ ∧
      |hcal θ| < (10 : ℝ) ^ (-5 : ℤ) ∧
      |w ((1 + hcal θ) * R) θ| ≤ 3 ∧
      |w₀ ((1 + hcal θ) * R) θ| ≤ 3 ∧
      400 ≤ Ω * R ∧
      (Ω * R * (1 + (10 : ℝ) ^ (-5 : ℤ)) + 3) ^ 2 <
        g * R * (1 - (10 : ℝ) ^ (-5 : ℤ)) ∧
      0 ≤ deriv hcal θ ∧
      deriv Pcal θ < 0 := by
  let R : ℝ := 6371000
  let g : ℝ := 9.81
  let Ω : ℝ := 7.29e-5
  let Pa : ℝ := 101325
  let θ : ℝ := 3 * Real.pi / 4
  let ρ : ℝ → ℝ → ℝ := fun _ _ ↦ 1027
  let w : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let w₀ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let G : ℝ → ℝ → ℝ := fun _ θ' ↦ -2 * Ω * 1 * Real.cos θ'
  let hcal : ℝ → ℝ := fun _ ↦ 0
  let slope : ℝ := (1027 / Pa) *
    ((1 + Ω * R * Real.sin θ) ^ 2 * Real.cot θ + R * (-2 * Ω * 1 * Real.cos θ))
  let Pcal : ℝ → ℝ := fun θ' ↦ 1 + slope * (θ' - θ)
  have hθ : θ ∈ accLatSet := by
    rw [accLatSet_def, Set.mem_Icc]
    have hpi : 0 < Real.pi := Real.pi_pos
    constructor <;> dsimp only [θ] <;> linarith
  have hderiv_h : deriv hcal θ = 0 := deriv_const θ (0 : ℝ)
  have hderiv_P : deriv Pcal θ = slope := by
    have h1 : HasDerivAt (fun θ' ↦ θ' - θ) 1 θ := (hasDerivAt_id θ).sub_const θ
    have h2 : HasDerivAt Pcal slope θ := by
      simpa [Pcal] using (h1.const_mul slope).const_add 1
    exact h2.deriv
  have hrel : SatisfiesSurfaceDerivRelation ρ g Ω G w Pa R hcal Pcal θ := by
    rw [satisfiesSurfaceDerivRelation_iff, hderiv_h, hderiv_P]
    dsimp only [slope, ρ, w, G, hcal, Pa, R]
    field_simp
    ring
  have hG : G ((1 + hcal θ) * R) θ = -2 * Ω * w₀ ((1 + hcal θ) * R) θ * Real.cos θ := by
    dsimp only [G, w₀, hcal]
  have hR : 0 < R := by norm_num [R]
  have hΩ : 0 < Ω := by norm_num [Ω]
  have hPa : 0 < Pa := by norm_num [Pa]
  have hρ : 0 < ρ ((1 + hcal θ) * R) θ := by norm_num [ρ]
  have hh : |hcal θ| < 10 ^ (-5 : ℤ) := by norm_num [hcal]
  have hw : |w ((1 + hcal θ) * R) θ| ≤ 3 := by norm_num [w]
  have hw₀ : |w₀ ((1 + hcal θ) * R) θ| ≤ 3 := by norm_num [w₀]
  have hΩR : 400 ≤ Ω * R := by norm_num [Ω, R]
  have hgrav : (Ω * R * (1 + 10 ^ (-5 : ℤ)) + 3) ^ 2 < g * R * (1 - 10 ^ (-5 : ℤ)) := by
    norm_num [Ω, R, g]
  have hh' : 0 ≤ deriv hcal θ := by simp [hderiv_h]
  have hP' : deriv Pcal θ < 0 :=
    acc_monotonicity_pressure_of_elevation hθ hrel hG hR hΩ hPa hρ hh hw hw₀ hΩR hgrav hh'
  exact ⟨ρ, g, Ω, Pa, R, θ, G, w, w₀, hcal, Pcal,
    rfl, rfl, rfl, rfl, hθ, hrel, hG, hR, hΩ, hPa, hρ, hh, hw, hw₀, hΩR, hgrav, hh', hP'⟩

end Papers.arxiv_2010_09396
