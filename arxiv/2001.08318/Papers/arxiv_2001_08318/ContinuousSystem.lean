module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esteban Jiménez-Rodríguez,
   Rodrigo Aldana-López, Juan D. Sánchez-Torres, David Gómez-Gutiérrez, and
   Alexander G. Loukianov, "Consistent Discretization of a Class of Predefined-Time Stable
   Systems", arXiv:2001.08318v1, https://arxiv.org/abs/2001.08318 (2020-01-22). Original paper
   copyright (c) 2020 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ClassKOne
public import PaperLib.Analysis.ODE.FilippovStability

import PaperLib.Analysis.ODE.Caratheodory
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Continuous-Time Predefined-Time Stable Class-$\mathcal{K}^1$ Systems

This module formalizes the continuous-time autonomous predefined-time stable class-$\mathcal{K}^1$
dynamical systems of Section 2 and Appendix A of `arXiv:2001.08318v1`:

1. **Scalar class-$\mathcal{K}^1$ vector field, Filippov set-valued field, settling formula, and
   closed-form trajectory** (`Papers.arxiv_2001_08318.ptsysVectorField`,
   `Papers.arxiv_2001_08318.ptsysSetField`,
   `Papers.arxiv_2001_08318.ptsysSettlingFormula`, `Papers.arxiv_2001_08318.ptsysClosedSol`):
   single-valued right-hand side, Filippov
   signum set-valued extension, singleton collapse for positive exponents vs. compact interval at
   the origin for zero exponent, exact settling-time bound `ptsysSettlingFormula κ ρ₁ ρ₂ x₀ < ρ₁`,
   and closed-form forward trajectory properties.
2. **Forward Filippov well-posedness, exact settling time, and predefined-time stability**
   (`Papers.arxiv_2001_08318.isAutFilippovSol_ptsysClosedSol`,
   `Papers.arxiv_2001_08318.eq_ptsysClosedSol_of_isAutFilippovSol`,
   `Papers.arxiv_2001_08318.isForwardWellPosedFilippov_ptsysSetField`,
   `Papers.arxiv_2001_08318.sysSettlingTime_ptsysSetField`,
   `Papers.arxiv_2001_08318.sSup_range_sysSettlingTime_ptsysSetField`,
   `Papers.arxiv_2001_08318.isPredefinedTimeStableOn_ptsysSetField`):
   existence and forward uniqueness of global Filippov solutions on $[0, \infty)$, exact evaluation
   of `ODE.sysSettlingTime` and its global supremum $\rho_1$, Lyapunov, finite-time, fixed-time,
   and parameter-tuned predefined-time stability over `Papers.arxiv_2001_08318.ptsysParamSet`,
   together with concrete
   instantiation on `ODE.arctanClassKOne 1`
   (`Papers.arxiv_2001_08318.isPredefinedTimeStableOn_ptsysSetField_arctan`).
3. **Regularity, non-Lipschitzness, and derivative-positivity sharpness**
   (`Papers.arxiv_2001_08318.continuous_ptsysVectorField_of_pos_exp`,
   `Papers.arxiv_2001_08318.not_lipschitzOnWith_nhds_zero_ptsysVectorField`,
   `Papers.arxiv_2001_08318.not_continuousAt_zero_ptsysVectorField_zero_exp`,
   `Papers.arxiv_2001_08318.not_exists_pos_density_betaClassKOne_two_one`,
   `Papers.arxiv_2001_08318.not_exists_tendsto_nhdsNE_zero_ptsysVectorField_beta_two_one`,
   `Papers.arxiv_2001_08318.tendsto_abs_ptsysVectorField_classKOneDeg_nhdsNE_one`): continuity vs.
   local
   non-Lipschitzness for $0 < \rho_2 < 1$ and jump discontinuity at $0$ for $\rho_2 = 0$ under
   strict derivative positivity $\kappa'(r) > 0$, alongside explicit smooth counterexamples showing
   what fails when $\kappa'$ vanishes at the boundary or at an interior point.

## Main declarations

- `Papers.arxiv_2001_08318.ptsysVectorField`, `Papers.arxiv_2001_08318.ptsysSetField`,
  `Papers.arxiv_2001_08318.ptsysSettlingFormula`, `Papers.arxiv_2001_08318.ptsysClosedSol`:
  scalar right-hand side, Filippov set-valued vector field, settling-time formula, and closed-form
  forward trajectory.
- `Papers.arxiv_2001_08318.isAutFilippovSol_ptsysClosedSol`,
  `Papers.arxiv_2001_08318.eq_ptsysClosedSol_of_isAutFilippovSol`,
  `Papers.arxiv_2001_08318.isForwardWellPosedFilippov_ptsysSetField`: global forward Filippov
  existence, uniqueness,
  and well-posedness.
- `Papers.arxiv_2001_08318.sysSettlingTime_ptsysSetField`,
  `Papers.arxiv_2001_08318.sysSettlingTime_ptsysSetField_lt`,
  `Papers.arxiv_2001_08318.sSup_range_sysSettlingTime_ptsysSetField`: exact system settling time,
  strict upper bound
  `< ρ₁`, and least upper bound `ρ₁`.
- `Papers.arxiv_2001_08318.isLyapunovStableOrigin_ptsysSetField`,
  `Papers.arxiv_2001_08318.isFiniteTimeStableOrigin_ptsysSetField`,
  `Papers.arxiv_2001_08318.isFixedTimeStableOrigin_ptsysSetField`,
  `Papers.arxiv_2001_08318.ptsysParamSet`,
  `Papers.arxiv_2001_08318.sysSettlingTime_ptsysSetField_tune_lt`,
  `Papers.arxiv_2001_08318.isPredefinedTimeStableOn_ptsysSetField`,
  `Papers.arxiv_2001_08318.isPredefinedTimeStableOn_ptsysSetField_arctan`: autonomous Filippov
  stability hierarchy,
  explicit `ρ₁ = Tc` parameter tuning, and concrete arctangent instantiation.
- `Papers.arxiv_2001_08318.continuous_ptsysVectorField_of_pos_exp`,
  `Papers.arxiv_2001_08318.not_lipschitzOnWith_nhds_zero_ptsysVectorField`,
  `Papers.arxiv_2001_08318.tendsto_ptsysVectorField_zero_exp_nhdsGT`,
  `Papers.arxiv_2001_08318.tendsto_ptsysVectorField_zero_exp_nhdsLT`,
  `Papers.arxiv_2001_08318.not_continuousAt_zero_ptsysVectorField_zero_exp`: continuity,
  non-Lipschitzness, and
  $\rho_2 = 0$ jump discontinuity at the origin.
- `Papers.arxiv_2001_08318.not_exists_pos_density_betaClassKOne_two_one`,
  `Papers.arxiv_2001_08318.ptsysVectorField_betaClassKOne_two_one_of_ne_zero`,
  `Papers.arxiv_2001_08318.not_exists_tendsto_nhdsNE_zero_ptsysVectorField_beta_two_one`,
  `Papers.arxiv_2001_08318.tendsto_abs_ptsysVectorField_classKOneDeg_nhdsNE_one`,
  `Papers.arxiv_2001_08318.not_exists_tendsto_nhdsNE_one_ptsysVectorField_classKOneDeg`:
  counterexamples when strict
  positivity $\kappa'(r) > 0$ on $[0, \infty)$ is omitted.

## Source correspondence

Formalized from `arXiv:2001.08318v1` (*Consistent Discretization of a Class of Predefined-Time
Stable Systems*):

- Section 2.1, Definition 1 and Remark 2 (invertibility): re-exported via
  `ODE.IsClassKOne`, `ODE.classKOneInv`, `ODE.IsClassKOne.bijOn`, `ODE.IsClassKOne.orderIso`, and
  `ODE.IsClassKOne.homeomorph`.
- Section 2.1, Remark 3 (probability-density representation): re-exported via
  `ODE.IsClassKOne.eq_intervalIntegral_of_hasDerivWithinAt`,
  `ODE.IsClassKOne.integrableOn_Ioi_and_integral_eq_one_of_hasDerivWithinAt`, and
  `ODE.IsClassKOne.exists_pos_density_iff`, together with the boundary-vanishing counterexample
  `Papers.arxiv_2001_08318.not_exists_pos_density_betaClassKOne_two_one`.
- Section 2.1, Example 4 (five class-$\mathcal{K}^1$ families): re-exported via
  `ODE.arctanClassKOne`, `ODE.ratClassKOne`, `ODE.expClassKOne`, `ODE.gammaClassKOne`, and
  `ODE.betaClassKOne`.
- Section 2.2, Eqs. (1) and (2): `Papers.arxiv_2001_08318.ptsysVectorField`,
  `Papers.arxiv_2001_08318.ptsysSetField`,
  `Papers.arxiv_2001_08318.ptsysSettlingFormula`, `Papers.arxiv_2001_08318.ptsysClosedSol`,
  `Papers.arxiv_2001_08318.isAutFilippovSol_ptsysClosedSol`,
  `Papers.arxiv_2001_08318.eq_ptsysClosedSol_of_isAutFilippovSol`,
  `Papers.arxiv_2001_08318.isForwardWellPosedFilippov_ptsysSetField`,
  `Papers.arxiv_2001_08318.sysSettlingTime_ptsysSetField`,
  `Papers.arxiv_2001_08318.sysSettlingTime_ptsysSetField_lt`,
  `Papers.arxiv_2001_08318.sSup_range_sysSettlingTime_ptsysSetField`,
  `Papers.arxiv_2001_08318.isLyapunovStableOrigin_ptsysSetField`,
  `Papers.arxiv_2001_08318.isFiniteTimeStableOrigin_ptsysSetField`,
  `Papers.arxiv_2001_08318.isFixedTimeStableOrigin_ptsysSetField`,
  `Papers.arxiv_2001_08318.sysSettlingTime_ptsysSetField_tune_lt`,
  `Papers.arxiv_2001_08318.isPredefinedTimeStableOn_ptsysSetField`, and
  `Papers.arxiv_2001_08318.isPredefinedTimeStableOn_ptsysSetField_arctan`.
- Section 2.2, Remark 5 (continuity vs. non-Lipschitzness for $0 < \rho_2 < 1$ and discontinuity
  for $\rho_2 = 0$): `Papers.arxiv_2001_08318.continuous_ptsysVectorField_of_pos_exp`,
  `Papers.arxiv_2001_08318.not_lipschitzOnWith_nhds_zero_ptsysVectorField`,
  `Papers.arxiv_2001_08318.tendsto_ptsysVectorField_zero_exp_nhdsGT`,
  `Papers.arxiv_2001_08318.tendsto_ptsysVectorField_zero_exp_nhdsLT`,
  `Papers.arxiv_2001_08318.not_continuousAt_zero_ptsysVectorField_zero_exp`,
  `Papers.arxiv_2001_08318.not_exists_tendsto_nhdsNE_zero_ptsysVectorField_beta_two_one`, and
  `Papers.arxiv_2001_08318.tendsto_abs_ptsysVectorField_classKOneDeg_nhdsNE_one`.
- Appendix A, Eq. (A.1) and Definition 12: re-exported via `ODE.IsAutFilippovSol`,
  `ODE.IsForwardWellPosedFilippov`, `ODE.sysSettlingTime`, `ODE.IsFixedTimeStableOrigin`, and
  `ODE.IsPredefinedTimeStableOn`, instantiated on `Papers.arxiv_2001_08318.ptsysParamSet` by
  `Papers.arxiv_2001_08318.isPredefinedTimeStableOn_ptsysSetField`.

## Formalization notes

Statement discrepancies regarding derivative positivity of $\kappa \in \mathcal{K}^1$:

1. **Missing strict positivity $\kappa'(r) > 0$ on $[0, \infty)$ in Remark 3, Eq. (1), and
   Remark 5.**
   - *Remark 3* states that for every continuously differentiable $\kappa \in \mathcal{K}^1$ there
     exists a continuous strictly positive function $\Phi : \mathbb{R}_{\geq 0} \to \mathbb{R}_+$
     such that $\kappa(r) = \int_0^r \Phi(z)\,\mathrm{d}z$. However, Example 4(v) with
     $(a_1, a_2) = (2, 1)$ gives $\kappa(r) = (r / (r + 1))^2$ (`ODE.betaClassKOne 2 1`), which
     belongs to $\mathcal{K}^1$ and is smooth on $[0, \infty)$ with derivative
     $\kappa'(r) = 2r / (r + 1)^3$ vanishing at $r = 0$, so no continuous strictly positive density
     $\Phi > 0$ on $[0, \infty)$ exists
     (`Papers.arxiv_2001_08318.not_exists_pos_density_betaClassKOne_two_one`).
   - *Eq. (1) and Remark 5* divide by $\kappa'(|x|)$ assuming only that
     $\kappa \in \mathcal{K}^1$ is continuously differentiable, and claim that the right-hand side
     is continuous on $\mathbb{R}$ whenever $0 < \rho_2 < 1$. For `ODE.betaClassKOne 2 1` with
     $\rho_1 = 1$ and $\rho_2 = 1/2$, at every $x \neq 0$ (where $\kappa'(|x|) > 0$) the right-hand
     side equals $-(|x| + 1)^2 \mathrm{sign}(x)$, which tends to $-1$ as $x \to 0^+$ and $+1$ as
     $x \to 0^-$, admitting no continuous extension at $0$
     (`Papers.arxiv_2001_08318.not_exists_tendsto_nhdsNE_zero_ptsysVectorField_beta_two_one`).
     Furthermore, the smooth
     comparison function $\kappa(r) = (r^3 + 3r) / (r + 1)^3$ (`ODE.classKOneDeg`) belongs to
     $\mathcal{K}^1$ and even satisfies $\kappa'(r) \leq \kappa'(0) = 3$ for all $r \geq 0$, yet
     $\kappa'(1) = 0$ causes the right-hand side to blow up in magnitude as $x \to 1$ ($x \neq 1$)
     for all $\rho_1 > 0$ and $\rho_2 < 1$
     (`Papers.arxiv_2001_08318.tendsto_abs_ptsysVectorField_classKOneDeg_nhdsNE_one`). Imposing
     $\kappa'(r) > 0$ for all
     $r \geq 0$ resolves all three statements
     (`Papers.arxiv_2001_08318.isForwardWellPosedFilippov_ptsysSetField`,
     `Papers.arxiv_2001_08318.continuous_ptsysVectorField_of_pos_exp`).
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped NNReal Topology InnerProductSpace

namespace Papers.arxiv_2001_08318

open ODE

/-! ## 1. Vector Field, Filippov Set-Valued Field, Settling Formula, and Closed-Form Trajectory -/

section CoreDefs

/-- Single-valued scalar predefined-time vector field
`-(1 / (ρ₁ * (1 - ρ₂))) * (κ |x| ^ ρ₂ / κ' |x|) * scalarSgn x` on `ℝ`. -/
noncomputable def ptsysVectorField (κ κ' : ℝ → ℝ) (ρ₁ ρ₂ x : ℝ) : ℝ :=
  -(1 / (ρ₁ * (1 - ρ₂))) * (κ |x| ^ ρ₂ / κ' |x|) * scalarSgn x

theorem ptsysVectorField_def (κ κ' : ℝ → ℝ) (ρ₁ ρ₂ x : ℝ) :
    ptsysVectorField κ κ' ρ₁ ρ₂ x =
      -(1 / (ρ₁ * (1 - ρ₂))) * (κ |x| ^ ρ₂ / κ' |x|) * scalarSgn x := rfl

@[simp, grind =]
theorem ptsysVectorField_zero (κ κ' : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) :
    ptsysVectorField κ κ' ρ₁ ρ₂ 0 = 0 := by
  simp [ptsysVectorField_def]

@[simp, grind =]
theorem ptsysVectorField_neg (κ κ' : ℝ → ℝ) (ρ₁ ρ₂ x : ℝ) :
    ptsysVectorField κ κ' ρ₁ ρ₂ (-x) = -ptsysVectorField κ κ' ρ₁ ρ₂ x := by
  simp [ptsysVectorField_def]

/-- Filippov set-valued predefined-time vector field obtained by replacing `scalarSgn x` in
`Papers.arxiv_2001_08318.ptsysVectorField` with `ODE.setValuedSgn x`. -/
noncomputable def ptsysSetField (κ κ' : ℝ → ℝ) (ρ₁ ρ₂ x : ℝ) : Set ℝ :=
  (fun η ↦ -(1 / (ρ₁ * (1 - ρ₂))) * (κ |x| ^ ρ₂ / κ' |x|) * η) '' setValuedSgn x

theorem ptsysSetField_def (κ κ' : ℝ → ℝ) (ρ₁ ρ₂ x : ℝ) :
    ptsysSetField κ κ' ρ₁ ρ₂ x =
      (fun η ↦ -(1 / (ρ₁ * (1 - ρ₂))) * (κ |x| ^ ρ₂ / κ' |x|) * η) '' setValuedSgn x := rfl

/-- The single-valued vector field `Papers.arxiv_2001_08318.ptsysVectorField` is a pointwise
selection of
`Papers.arxiv_2001_08318.ptsysSetField`. -/
theorem ptsysVectorField_mem_ptsysSetField (κ κ' : ℝ → ℝ) (ρ₁ ρ₂ x : ℝ) :
    ptsysVectorField κ κ' ρ₁ ρ₂ x ∈ ptsysSetField κ κ' ρ₁ ρ₂ x :=
  ⟨scalarSgn x, scalarSgn_mem_setValuedSgn x, rfl⟩

/-- Away from the origin (`x ≠ 0`), `Papers.arxiv_2001_08318.ptsysSetField` reduces to the
singleton
`{ptsysVectorField κ κ' ρ₁ ρ₂ x}`. -/
theorem ptsysSetField_of_ne_zero (κ κ' : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    ptsysSetField κ κ' ρ₁ ρ₂ x = {ptsysVectorField κ κ' ρ₁ ρ₂ x} := by
  rcases lt_or_gt_of_ne hx with h | h <;>
    simp [ptsysSetField_def, ptsysVectorField_def, h]

/-- When `κ 0 = 0` and `0 < ρ₂`, `Papers.arxiv_2001_08318.ptsysSetField` collapses to the
singleton
`{ptsysVectorField κ κ' ρ₁ ρ₂ x}` at every state `x : ℝ`, including `x = 0`. -/
theorem ptsysSetField_eq_singleton_of_pos_exp {κ : ℝ → ℝ} (κ' : ℝ → ℝ) (ρ₁ : ℝ) {ρ₂ : ℝ}
    (hκ0 : κ 0 = 0) (hρ₂ : 0 < ρ₂) (x : ℝ) :
    ptsysSetField κ κ' ρ₁ ρ₂ x = {ptsysVectorField κ κ' ρ₁ ρ₂ x} := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hne : Set.Nonempty (Set.Icc (-1 : ℝ) 1) := ⟨0, by norm_num⟩
    simp [ptsysSetField_def, hκ0, Real.zero_rpow hρ₂.ne', hne]
  · exact ptsysSetField_of_ne_zero κ κ' ρ₁ ρ₂ hx

/-- For zero exponent `ρ₂ = 0` with `0 < ρ₁` and `0 < κ' 0`,
`Papers.arxiv_2001_08318.ptsysSetField` at the origin
equals the nondegenerate Filippov interval `[-(1 / (ρ₁ * κ' 0)), 1 / (ρ₁ * κ' 0)]`. -/
theorem ptsysSetField_zero_of_zero_exp (κ : ℝ → ℝ) {κ' : ℝ → ℝ} {ρ₁ : ℝ}
    (hρ₁ : 0 < ρ₁) (hκ'0 : 0 < κ' 0) :
    ptsysSetField κ κ' ρ₁ 0 0 =
      Set.Icc (-(1 / (ρ₁ * κ' 0))) (1 / (ρ₁ * κ' 0)) := by
  have hc_pos : 0 < 1 / (ρ₁ * κ' 0) := one_div_pos.mpr (mul_pos hρ₁ hκ'0)
  rw [ptsysSetField_def, abs_zero, Real.rpow_zero, sub_zero, mul_one, setValuedSgn_zero]
  have hfun : (fun η : ℝ ↦ -(1 / ρ₁) * (1 / κ' 0) * η) =
      fun η : ℝ ↦ -(1 / (ρ₁ * κ' 0)) * η := by
    ext η; ring
  rw [hfun]
  ext v
  simp only [mem_image, mem_Icc]
  refine ⟨?_, fun hv ↦ ⟨-(ρ₁ * κ' 0) * v, ?_, ?_⟩⟩
  · rintro ⟨η, ⟨hη1, hη2⟩, rfl⟩
    exact ⟨by nlinarith, by nlinarith⟩
  · have hprod : 0 < ρ₁ * κ' 0 := mul_pos hρ₁ hκ'0
    have hmul1 : (ρ₁ * κ' 0) * (-(1 / (ρ₁ * κ' 0))) = -1 := by field_simp [hprod.ne']
    have hmul2 : (ρ₁ * κ' 0) * (1 / (ρ₁ * κ' 0)) = 1 := by field_simp [hprod.ne']
    exact ⟨by nlinarith [hv.2], by nlinarith [hv.1]⟩
  · have hprod : ρ₁ * κ' 0 ≠ 0 := (mul_pos hρ₁ hκ'0).ne'
    field_simp [hprod]

/-- Oddness symmetry of `Papers.arxiv_2001_08318.ptsysSetField`: `-v ∈ ptsysSetField κ κ' ρ₁ ρ₂
(-x)` holds if and only
if `v ∈ ptsysSetField κ κ' ρ₁ ρ₂ x`. -/
@[simp, grind =]
theorem neg_mem_ptsysSetField_neg_iff {κ κ' : ℝ → ℝ} {ρ₁ ρ₂ x v : ℝ} :
    -v ∈ ptsysSetField κ κ' ρ₁ ρ₂ (-x) ↔ v ∈ ptsysSetField κ κ' ρ₁ ρ₂ x := by
  have himp : ∀ a w : ℝ, w ∈ ptsysSetField κ κ' ρ₁ ρ₂ a →
      -w ∈ ptsysSetField κ κ' ρ₁ ρ₂ (-a) := by
    rintro a _ ⟨η, hη, rfl⟩
    exact ⟨-η, neg_mem_setValuedSgn_neg hη, by rw [abs_neg]; ring⟩
  exact ⟨fun h ↦ by simpa using himp (-x) (-v) h, himp x v⟩

/-- Closed-form settling-time formula `ρ₁ * κ |x₀| ^ (1 - ρ₂)` for
`Papers.arxiv_2001_08318.ptsysSetField`. -/
noncomputable def ptsysSettlingFormula (κ : ℝ → ℝ) (ρ₁ ρ₂ x₀ : ℝ) : ℝ :=
  ρ₁ * κ |x₀| ^ (1 - ρ₂)

theorem ptsysSettlingFormula_def (κ : ℝ → ℝ) (ρ₁ ρ₂ x₀ : ℝ) :
    ptsysSettlingFormula κ ρ₁ ρ₂ x₀ = ρ₁ * κ |x₀| ^ (1 - ρ₂) := rfl

@[simp, grind =]
theorem ptsysSettlingFormula_zero {κ : ℝ → ℝ} (ρ₁ : ℝ) {ρ₂ : ℝ} (hκ0 : κ 0 = 0)
    (hρ₂ : ρ₂ < 1) : ptsysSettlingFormula κ ρ₁ ρ₂ 0 = 0 := by
  simp [ptsysSettlingFormula_def, hκ0, Real.zero_rpow (sub_pos.mpr hρ₂).ne']

@[simp, grind =]
theorem ptsysSettlingFormula_neg (κ : ℝ → ℝ) (ρ₁ ρ₂ x₀ : ℝ) :
    ptsysSettlingFormula κ ρ₁ ρ₂ (-x₀) = ptsysSettlingFormula κ ρ₁ ρ₂ x₀ := by
  simp [ptsysSettlingFormula_def]

/-- Nonnegativity of `Papers.arxiv_2001_08318.ptsysSettlingFormula` for `IsClassKOne κ` and `0 ≤
ρ₁`. -/
theorem ptsysSettlingFormula_nonneg {κ : ℝ → ℝ} {ρ₁ : ℝ} (ρ₂ : ℝ) (hκ : IsClassKOne κ)
    (hρ₁ : 0 ≤ ρ₁) (x₀ : ℝ) : 0 ≤ ptsysSettlingFormula κ ρ₁ ρ₂ x₀ :=
  mul_nonneg hρ₁ (Real.rpow_nonneg (hκ.apply_nonneg (abs_nonneg x₀)) _)

/-- Strict positivity characterization `0 < ptsysSettlingFormula κ ρ₁ ρ₂ x₀ ↔ x₀ ≠ 0` for
`IsClassKOne κ`, `0 < ρ₁`, and `ρ₂ < 1`. -/
theorem ptsysSettlingFormula_pos_iff {κ : ℝ → ℝ} {ρ₁ ρ₂ x₀ : ℝ} (hκ : IsClassKOne κ)
    (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ < 1) :
    0 < ptsysSettlingFormula κ ρ₁ ρ₂ x₀ ↔ x₀ ≠ 0 := by
  rw [ptsysSettlingFormula_def, mul_pos_iff_of_pos_left hρ₁,
    (hκ.rpow (sub_pos.mpr hρ₂)).apply_pos_iff (abs_nonneg x₀), abs_pos]

/-- Global strict upper bound `ptsysSettlingFormula κ ρ₁ ρ₂ x₀ < ρ₁` for `IsClassKOne κ`,
`0 < ρ₁`, and `ρ₂ < 1`. -/
theorem ptsysSettlingFormula_lt {κ : ℝ → ℝ} {ρ₁ ρ₂ : ℝ} (hκ : IsClassKOne κ)
    (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ < 1) (x₀ : ℝ) :
    ptsysSettlingFormula κ ρ₁ ρ₂ x₀ < ρ₁ :=
  mul_lt_of_lt_one_right hρ₁ ((hκ.rpow (sub_pos.mpr hρ₂)).apply_lt_one (abs_nonneg x₀))

/-- Closed-form forward trajectory of the predefined-time system starting from `x₀` at `t = 0`. -/
noncomputable def ptsysClosedSol (κ : ℝ → ℝ) (ρ₁ ρ₂ x₀ t : ℝ) : ℝ :=
  if t ≤ ptsysSettlingFormula κ ρ₁ ρ₂ x₀ then
    classKOneInv κ ((κ |x₀| ^ (1 - ρ₂) - t / ρ₁) ^ (1 / (1 - ρ₂))) * scalarSgn x₀
  else 0

theorem ptsysClosedSol_def (κ : ℝ → ℝ) (ρ₁ ρ₂ x₀ t : ℝ) :
    ptsysClosedSol κ ρ₁ ρ₂ x₀ t =
      if t ≤ ptsysSettlingFormula κ ρ₁ ρ₂ x₀ then
        classKOneInv κ ((κ |x₀| ^ (1 - ρ₂) - t / ρ₁) ^ (1 / (1 - ρ₂))) * scalarSgn x₀
      else 0 := rfl

@[simp, grind =]
theorem ptsysClosedSol_zero_init (κ : ℝ → ℝ) (ρ₁ ρ₂ t : ℝ) :
    ptsysClosedSol κ ρ₁ ρ₂ 0 t = 0 := by
  rw [ptsysClosedSol_def]; split_ifs <;> simp

@[simp, grind =]
theorem ptsysClosedSol_neg_init (κ : ℝ → ℝ) (ρ₁ ρ₂ x₀ t : ℝ) :
    ptsysClosedSol κ ρ₁ ρ₂ (-x₀) t = -ptsysClosedSol κ ρ₁ ρ₂ x₀ t := by
  rw [ptsysClosedSol_def, ptsysClosedSol_def, ptsysSettlingFormula_neg, abs_neg, scalarSgn_neg]
  split_ifs <;> ring

/-- Evaluating `Papers.arxiv_2001_08318.ptsysClosedSol` at initial time `t = 0` recovers the
initial state `x₀`. -/
@[grind =]
theorem ptsysClosedSol_zero_time {κ : ℝ → ℝ} {ρ₁ ρ₂ : ℝ} (hκ : IsClassKOne κ)
    (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ < 1) (x₀ : ℝ) :
    ptsysClosedSol κ ρ₁ ρ₂ x₀ 0 = x₀ := by
  have hp : 1 - ρ₂ ≠ 0 := (sub_pos.mpr hρ₂).ne'
  rw [ptsysClosedSol_def, ite_eq_left (ptsysSettlingFormula_nonneg ρ₂ hκ hρ₁.le x₀),
    zero_div, sub_zero, ← Real.rpow_mul (hκ.apply_nonneg (abs_nonneg x₀)),
    mul_one_div_cancel hp, Real.rpow_one, hκ.classKOneInv_apply (abs_nonneg x₀)]
  rcases lt_trichotomy x₀ 0 with hx | rfl | hx
  · rw [abs_of_neg hx, scalarSgn_of_neg hx]; ring
  · simp
  · rw [abs_of_pos hx, scalarSgn_of_pos hx, mul_one]

/-- Branch-free `max`-clamped representation of `Papers.arxiv_2001_08318.ptsysClosedSol` when `0 <
ρ₁` and `ρ₂ < 1`. -/
theorem ptsysClosedSol_eq_max (κ : ℝ → ℝ) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ < 1)
    (x₀ t : ℝ) :
    ptsysClosedSol κ ρ₁ ρ₂ x₀ t =
      classKOneInv κ (max (κ |x₀| ^ (1 - ρ₂) - t / ρ₁) 0 ^ (1 / (1 - ρ₂))) * scalarSgn x₀ := by
  rw [ptsysClosedSol_def, ptsysSettlingFormula_def]
  split_ifs with ht
  · have hu : 0 ≤ κ |x₀| ^ (1 - ρ₂) - t / ρ₁ :=
      sub_nonneg.mpr ((div_le_iff₀ hρ₁).mpr (by linarith))
    rw [max_eq_left hu]
  · push Not at ht
    have hu : κ |x₀| ^ (1 - ρ₂) - t / ρ₁ ≤ 0 :=
      sub_nonpos.mpr ((le_div_iff₀ hρ₁).mpr (by linarith))
    rw [max_eq_right hu, Real.zero_rpow (one_div_ne_zero (sub_pos.mpr hρ₂).ne'),
      classKOneInv_zero, zero_mul]

/-- `Papers.arxiv_2001_08318.ptsysClosedSol` vanishes for all `t ≥ ptsysSettlingFormula κ ρ₁ ρ₂
x₀` when `0 < ρ₁` and
`ρ₂ < 1`. -/
theorem ptsysClosedSol_eq_zero_of_ge (κ : ℝ → ℝ) {ρ₁ ρ₂ x₀ t : ℝ} (hρ₁ : 0 < ρ₁)
    (hρ₂ : ρ₂ < 1) (ht : ptsysSettlingFormula κ ρ₁ ρ₂ x₀ ≤ t) :
    ptsysClosedSol κ ρ₁ ρ₂ x₀ t = 0 := by
  rw [ptsysClosedSol_eq_max κ hρ₁ hρ₂]
  rw [ptsysSettlingFormula_def] at ht
  have hu : κ |x₀| ^ (1 - ρ₂) - t / ρ₁ ≤ 0 :=
    sub_nonpos.mpr ((le_div_iff₀ hρ₁).mpr (by linarith))
  rw [max_eq_right hu, Real.zero_rpow (one_div_ne_zero (sub_pos.mpr hρ₂).ne'),
    classKOneInv_zero, zero_mul]

/-- Helper bound: for `0 ≤ t < ptsysSettlingFormula κ ρ₁ ρ₂ x₀`, the inner `classKOneInv` factor of
`Papers.arxiv_2001_08318.ptsysClosedSol` is strictly positive. -/
private lemma classKOneInv_factor_pos_of_lt {κ : ℝ → ℝ} {ρ₁ ρ₂ x₀ t : ℝ} (hκ : IsClassKOne κ)
    (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ < 1) (ht0 : 0 ≤ t) (ht : t < ptsysSettlingFormula κ ρ₁ ρ₂ x₀) :
    0 < classKOneInv κ ((κ |x₀| ^ (1 - ρ₂) - t / ρ₁) ^ (1 / (1 - ρ₂))) := by
  have hp : 0 < 1 - ρ₂ := sub_pos.mpr hρ₂
  have hκp : IsClassKOne (fun r ↦ κ r ^ (1 - ρ₂)) := hκ.rpow hp
  rw [ptsysSettlingFormula_def] at ht
  have hu0 : 0 < κ |x₀| ^ (1 - ρ₂) - t / ρ₁ :=
    sub_pos.mpr ((div_lt_iff₀ hρ₁).mpr (by linarith))
  have hu1 : κ |x₀| ^ (1 - ρ₂) - t / ρ₁ < 1 := by
    linarith [div_nonneg ht0 hρ₁.le, hκp.apply_lt_one (abs_nonneg x₀)]
  rw [← hκ.classKOneInv_rpow hp hu0.le]
  exact (hκp.classKOneInv_pos_iff hu0.le hu1).mpr hu0

/-- Before the settling time (`0 ≤ t < ptsysSettlingFormula κ ρ₁ ρ₂ x₀`),
`Papers.arxiv_2001_08318.ptsysClosedSol` is
strictly nonzero. -/
theorem ptsysClosedSol_ne_zero_of_lt {κ : ℝ → ℝ} {ρ₁ ρ₂ x₀ t : ℝ} (hκ : IsClassKOne κ)
    (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ < 1) (ht0 : 0 ≤ t) (ht : t < ptsysSettlingFormula κ ρ₁ ρ₂ x₀) :
    ptsysClosedSol κ ρ₁ ρ₂ x₀ t ≠ 0 := by
  have hx₀ : x₀ ≠ 0 := (ptsysSettlingFormula_pos_iff hκ hρ₁ hρ₂).mp (ht0.trans_lt ht)
  have hpos := classKOneInv_factor_pos_of_lt hκ hρ₁ hρ₂ ht0 ht
  rw [ptsysClosedSol_def, ite_eq_left ht.le]
  refine mul_ne_zero hpos.ne' ?_
  rcases lt_or_gt_of_ne hx₀ with hx | hx
  · rw [scalarSgn_of_neg hx]; norm_num
  · rw [scalarSgn_of_pos hx]; norm_num

/-- Before the settling time (`0 ≤ t < ptsysSettlingFormula κ ρ₁ ρ₂ x₀`),
`Papers.arxiv_2001_08318.ptsysClosedSol`
preserves the scalar sign of `x₀`. -/
theorem scalarSgn_ptsysClosedSol_of_lt {κ : ℝ → ℝ} {ρ₁ ρ₂ x₀ t : ℝ} (hκ : IsClassKOne κ)
    (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ < 1) (ht0 : 0 ≤ t) (ht : t < ptsysSettlingFormula κ ρ₁ ρ₂ x₀) :
    scalarSgn (ptsysClosedSol κ ρ₁ ρ₂ x₀ t) = scalarSgn x₀ := by
  have hpos := classKOneInv_factor_pos_of_lt hκ hρ₁ hρ₂ ht0 ht
  rw [ptsysClosedSol_def, ite_eq_left ht.le]
  rcases lt_trichotomy x₀ 0 with hx | rfl | hx
  · rw [scalarSgn_of_neg hx, mul_neg_one, scalarSgn_of_neg (neg_lt_zero.mpr hpos)]
  · simp
  · rw [scalarSgn_of_pos hx, mul_one, scalarSgn_of_pos hpos]

/-- Separation-of-variables affine decay law
`κ |ptsysClosedSol κ ρ₁ ρ₂ x₀ t| ^ (1 - ρ₂) = κ |x₀| ^ (1 - ρ₂) - t / ρ₁` on
`[0, ptsysSettlingFormula κ ρ₁ ρ₂ x₀]`. -/
theorem apply_abs_ptsysClosedSol_rpow {κ : ℝ → ℝ} {ρ₁ ρ₂ x₀ t : ℝ} (hκ : IsClassKOne κ)
    (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ < 1) (ht0 : 0 ≤ t) (ht : t ≤ ptsysSettlingFormula κ ρ₁ ρ₂ x₀) :
    κ |ptsysClosedSol κ ρ₁ ρ₂ x₀ t| ^ (1 - ρ₂) = κ |x₀| ^ (1 - ρ₂) - t / ρ₁ := by
  have hp : 0 < 1 - ρ₂ := sub_pos.mpr hρ₂
  have hκp : IsClassKOne (fun r ↦ κ r ^ (1 - ρ₂)) := hκ.rpow hp
  rcases eq_or_ne x₀ 0 with rfl | hx₀
  · have hT0 : ptsysSettlingFormula κ ρ₁ ρ₂ 0 = 0 := ptsysSettlingFormula_zero ρ₁ hκ.map_zero hρ₂
    have ht_eq : t = 0 := le_antisymm (ht.trans_eq hT0) ht0
    subst ht_eq
    simp [hκp.map_zero]
  · have hsgn : |scalarSgn x₀| = 1 := by rcases lt_or_gt_of_ne hx₀ with h | h <;> simp [h]
    have hu0 : 0 ≤ κ |x₀| ^ (1 - ρ₂) - t / ρ₁ := by
      rw [ptsysSettlingFormula_def] at ht
      exact sub_nonneg.mpr ((div_le_iff₀ hρ₁).mpr (by linarith))
    have hu1 : κ |x₀| ^ (1 - ρ₂) - t / ρ₁ < 1 := by
      linarith [div_nonneg ht0 hρ₁.le, hκp.apply_lt_one (abs_nonneg x₀)]
    rw [ptsysClosedSol_def, ite_eq_left ht, abs_mul, abs_of_nonneg (classKOneInv_nonneg κ _),
      hsgn, mul_one, ← hκ.classKOneInv_rpow hp hu0]
    exact hκp.apply_classKOneInv hu0 hu1

/-- Amplitude bound `|ptsysClosedSol κ ρ₁ ρ₂ x₀ t| ≤ |x₀|` for all `t ≥ 0`. -/
theorem abs_ptsysClosedSol_le_init {κ : ℝ → ℝ} {ρ₁ ρ₂ : ℝ} (hκ : IsClassKOne κ)
    (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ < 1) (x₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |ptsysClosedSol κ ρ₁ ρ₂ x₀ t| ≤ |x₀| := by
  rcases le_or_gt t (ptsysSettlingFormula κ ρ₁ ρ₂ x₀) with hle | hgt
  · have hκp := hκ.rpow (sub_pos.mpr hρ₂)
    rw [← hκp.strictMonoOn.le_iff_le (abs_nonneg _) (abs_nonneg _)]
    change κ |ptsysClosedSol κ ρ₁ ρ₂ x₀ t| ^ (1 - ρ₂) ≤ κ |x₀| ^ (1 - ρ₂)
    rw [apply_abs_ptsysClosedSol_rpow hκ hρ₁ hρ₂ ht hle]
    linarith [div_nonneg ht hρ₁.le]
  · rw [ptsysClosedSol_eq_zero_of_ge κ hρ₁ hρ₂ hgt.le, abs_zero]
    exact abs_nonneg x₀

/-- Continuity of `Papers.arxiv_2001_08318.ptsysClosedSol` on `[0, ∞)` for `IsClassKOne κ`, `0 <
ρ₁`, and `ρ₂ < 1`. -/
theorem continuousOn_ptsysClosedSol {κ : ℝ → ℝ} {ρ₁ ρ₂ : ℝ} (hκ : IsClassKOne κ)
    (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ < 1) (x₀ : ℝ) :
    ContinuousOn (ptsysClosedSol κ ρ₁ ρ₂ x₀) (Set.Ici 0) := by
  have hp : 0 < 1 - ρ₂ := sub_pos.mpr hρ₂
  have hκp : IsClassKOne (fun r ↦ κ r ^ (1 - ρ₂)) := hκ.rpow hp
  let m : ℝ → ℝ := fun t ↦ max (κ |x₀| ^ (1 - ρ₂) - t / ρ₁) 0
  have hm_cont : Continuous m :=
    (continuous_const.sub (continuous_id.div_const ρ₁)).max continuous_const
  have hm_maps : MapsTo m (Set.Ici 0) (Set.Ico 0 1) := fun t (ht : 0 ≤ t) ↦ by
    have hlt : κ |x₀| ^ (1 - ρ₂) - t / ρ₁ < 1 := by
      linarith [div_nonneg ht hρ₁.le, hκp.apply_lt_one (abs_nonneg x₀)]
    exact ⟨le_max_right _ _, max_lt hlt zero_lt_one⟩
  have hcomp : ContinuousOn (fun t ↦ classKOneInv (fun r ↦ κ r ^ (1 - ρ₂)) (m t) * scalarSgn x₀)
      (Set.Ici 0) :=
    (hκp.continuousOn_classKOneInv.comp hm_cont.continuousOn hm_maps).mul continuousOn_const
  refine hcomp.congr fun t _ ↦ ?_
  dsimp only [m]
  rw [ptsysClosedSol_eq_max κ hρ₁ hρ₂, hκ.classKOneInv_rpow hp (le_max_right _ _)]

end CoreDefs

/-! ## 2. Filippov Well-Posedness, Exact Settling Time, and Predefined-Time Stability -/

section WellPosedAndStability

/-- Oddness symmetry for global forward Filippov solutions of
`Papers.arxiv_2001_08318.ptsysSetField`. -/
private lemma neg_isAutFilippovSol_ptsysSetField {κ κ' : ℝ → ℝ} {ρ₁ ρ₂ x₀ : ℝ} {γ : ℝ → ℝ}
    (hγ : IsAutFilippovSol (ptsysSetField κ κ' ρ₁ ρ₂) x₀ γ) :
    IsAutFilippovSol (ptsysSetField κ κ' ρ₁ ρ₂) (-x₀) (fun t ↦ -γ t) := by
  rw [isAutFilippovSol_iff, isNonautDiffInclusionSolFrom_iff]
  refine ⟨by simp [hγ.init], hγ.continuousOn.neg, fun T hT ↦ isNonautDiffInclusionSolOn_iff.mpr ?_⟩
  obtain ⟨v, hv, hrep, hae⟩ :=
    isNonautDiffInclusionSolOn_iff.mp ((isNonautDiffInclusionSolFrom_iff.mp hγ.solFrom).2 T hT)
  refine ⟨fun s ↦ -v s, hv.neg,
    fun t ht ↦ by rw [hrep t ht, neg_add, intervalIntegral.integral_neg], ?_⟩
  filter_upwards [hae] with s hs
  exact neg_mem_ptsysSetField_neg_iff.mpr hs

/-- Pointwise derivative of `Papers.arxiv_2001_08318.ptsysClosedSol` on `(0, ptsysSettlingFormula
κ ρ₁ ρ₂ x₀)` for
`x₀ > 0`. -/
private lemma hasDerivAt_ptsysClosedSol_of_pos {κ κ' : ℝ → ℝ} {ρ₁ ρ₂ x₀ s : ℝ}
    (hκ : IsClassKOne κ) (hderiv : ∀ r ≥ 0, HasDerivWithinAt κ (κ' r) (Set.Ici 0) r)
    (hκ'_pos : ∀ r ≥ 0, 0 < κ' r) (hρ₁ : 0 < ρ₁) (hρ₂1 : ρ₂ < 1) (hx₀ : 0 < x₀)
    (hs : s ∈ Set.Ioo 0 (ptsysSettlingFormula κ ρ₁ ρ₂ x₀)) :
    HasDerivAt (ptsysClosedSol κ ρ₁ ρ₂ x₀)
      (-(1 / (ρ₁ * (1 - ρ₂))) *
        (κ |ptsysClosedSol κ ρ₁ ρ₂ x₀ s| ^ ρ₂ / κ' |ptsysClosedSol κ ρ₁ ρ₂ x₀ s|)) s := by
  have hp : 0 < 1 - ρ₂ := sub_pos.mpr hρ₂1
  have hκp : IsClassKOne (fun r ↦ κ r ^ (1 - ρ₂)) := hκ.rpow hp
  let u : ℝ → ℝ := fun τ ↦ κ |x₀| ^ (1 - ρ₂) - τ / ρ₁
  let y : ℝ → ℝ := fun τ ↦ u τ ^ (1 / (1 - ρ₂))
  have hu_pos : 0 < u s := by
    have hlt := hs.2; rw [ptsysSettlingFormula_def] at hlt
    exact sub_pos.mpr ((div_lt_iff₀ hρ₁).mpr (by linarith))
  have hu_lt : u s < 1 := by
    linarith [div_nonneg hs.1.le hρ₁.le, hκp.apply_lt_one (abs_nonneg x₀)]
  have hy_pos : 0 < y s := Real.rpow_pos_of_pos hu_pos _
  have hy_lt : y s < 1 := by
    simpa only [y, Real.one_rpow] using Real.rpow_lt_rpow hu_pos.le hu_lt (one_div_pos.mpr hp)
  set r : ℝ := classKOneInv κ (y s)
  have hr_pos : 0 < r := (hκ.classKOneInv_pos_iff hy_pos.le hy_lt).mpr hy_pos
  have hγs_eq : ptsysClosedSol κ ρ₁ ρ₂ x₀ s = r := by
    rw [ptsysClosedSol_def, ite_eq_left hs.2.le, scalarSgn_of_pos hx₀, mul_one]
  have hκr : κ r = y s := hκ.apply_classKOneInv hy_pos.le hy_lt
  have hd_inv : HasDerivAt (classKOneInv κ) (κ' r)⁻¹ (y s) := by
    refine HasDerivAt.of_local_left_inverse
      ((hκ.continuousOn_classKOneInv (y s) ⟨hy_pos.le, hy_lt⟩).continuousAt
        (Ico_mem_nhds hy_pos hy_lt))
      ((hderiv r hr_pos.le).hasDerivAt (Ici_mem_nhds hr_pos))
      (hκ'_pos r hr_pos.le).ne' ?_
    filter_upwards [Ioo_mem_nhds hy_pos hy_lt] with z hz
    exact hκ.apply_classKOneInv hz.1.le hz.2
  have hd_u : HasDerivAt u (-(1 / ρ₁)) s := by
    simpa [u, neg_div, one_div] using ((hasDerivAt_id s).div_const ρ₁).const_sub (κ |x₀| ^ (1 - ρ₂))
  have hd_y : HasDerivAt y (-(1 / (ρ₁ * (1 - ρ₂))) * κ r ^ ρ₂) s := by
    have hexp : 1 / (1 - ρ₂) - 1 = (1 / (1 - ρ₂)) * ρ₂ := by
      field_simp [hp.ne']; ring
    have hpow : u s ^ (1 / (1 - ρ₂) - 1) = κ r ^ ρ₂ := by
      rw [hexp, Real.rpow_mul hu_pos.le]
      change y s ^ ρ₂ = κ r ^ ρ₂
      rw [hκr]
    exact (hd_u.rpow_const (Or.inl hu_pos.ne')).congr_deriv
      (by rw [hpow]; field_simp [hp.ne', hρ₁.ne'])
  have hd_comp : HasDerivAt (fun τ ↦ classKOneInv κ (y τ))
      (-(1 / (ρ₁ * (1 - ρ₂))) * (κ r ^ ρ₂ / κ' r)) s :=
    (hd_inv.comp s hd_y).congr_deriv (by ring)
  rw [hγs_eq, abs_of_pos hr_pos]
  refine hd_comp.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with τ hτ
  rw [ptsysClosedSol_def, ite_eq_left hτ.2.le, scalarSgn_of_pos hx₀, mul_one]

/-- Positive-initial-state helper for `Papers.arxiv_2001_08318.isAutFilippovSol_ptsysClosedSol`.
-/
private lemma isAutFilippovSol_ptsysClosedSol_of_pos {κ κ' : ℝ → ℝ} {ρ₁ ρ₂ x₀ : ℝ}
    (hκ : IsClassKOne κ) (hκ'_cont : ContinuousOn κ' (Set.Ici 0))
    (hderiv : ∀ r ≥ 0, HasDerivWithinAt κ (κ' r) (Set.Ici 0) r)
    (hκ'_pos : ∀ r ≥ 0, 0 < κ' r) (hρ₁ : 0 < ρ₁) (hρ₂0 : 0 ≤ ρ₂) (hρ₂1 : ρ₂ < 1)
    (hx₀ : 0 < x₀) :
    IsAutFilippovSol (ptsysSetField κ κ' ρ₁ ρ₂) x₀ (ptsysClosedSol κ ρ₁ ρ₂ x₀) := by
  set γ : ℝ → ℝ := ptsysClosedSol κ ρ₁ ρ₂ x₀
  set T₀ : ℝ := ptsysSettlingFormula κ ρ₁ ρ₂ x₀
  have hT₀_pos : 0 < T₀ := (ptsysSettlingFormula_pos_iff hκ hρ₁ hρ₂1).mpr hx₀.ne'
  have hγ_cont : ContinuousOn γ (Set.Ici 0) := continuousOn_ptsysClosedSol hκ hρ₁ hρ₂1 x₀
  let g : ℝ → ℝ := fun r ↦ -(1 / (ρ₁ * (1 - ρ₂))) * (κ r ^ ρ₂ / κ' r)
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    continuousOn_const.mul <|
      ((Real.continuous_rpow_const hρ₂0).comp_continuousOn hκ.continuousOn).div hκ'_cont
        fun r hr ↦ (hκ'_pos r hr).ne'
  let w : ℝ → ℝ := fun s ↦ g |γ s|
  have hw_cont : ContinuousOn w (Set.Icc 0 T₀) :=
    hg_cont.comp (continuous_abs.comp_continuousOn (hγ_cont.mono Icc_subset_Ici_self))
      fun _ _ ↦ abs_nonneg _
  have hsol_T₀ : IsNonautDiffInclusionSolOn
      (fun _ x ↦ ptsysSetField κ κ' ρ₁ ρ₂ x) 0 T₀ γ := by
    rw [isNonautDiffInclusionSolOn_iff]
    refine ⟨w, hw_cont.intervalIntegrable_of_Icc hT₀_pos.le, fun t ht ↦ ?_, ?_⟩
    · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (hγ_cont.mono (Icc_subset_Ici_self))
        (fun s hs ↦ hasDerivAt_ptsysClosedSol_of_pos hκ hderiv hκ'_pos hρ₁ hρ₂1 hx₀
          ⟨hs.1, hs.2.trans_le ht.2⟩)
        ((hw_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      linarith
    · have hnull : ({0, T₀} : Set ℝ)ᶜ ∈ ae (volume.restrict (Set.Icc 0 T₀)) :=
        ae_restrict_of_ae (compl_mem_ae_iff.mpr
          (Set.Countable.measure_zero (Set.to_countable _) volume))
      filter_upwards [ae_restrict_mem measurableSet_Icc, hnull] with s hsIcc hsne
      have hs_oo : s ∈ Set.Ioo 0 T₀ :=
        ⟨hsIcc.1.lt_of_ne' fun h0 ↦ hsne (by simp [h0]),
          hsIcc.2.lt_of_ne fun hT ↦ hsne (by simp [hT])⟩
      have hγ_pos : 0 < γ s := by
        have hsgn := scalarSgn_ptsysClosedSol_of_lt hκ hρ₁ hρ₂1 hs_oo.1.le hs_oo.2
        rw [scalarSgn_of_pos hx₀] at hsgn
        by_contra hnp; push Not at hnp
        rcases hnp.eq_or_lt with h0 | hneg
        · simp [γ, h0] at hsgn
        · rw [scalarSgn_of_neg hneg] at hsgn; norm_num at hsgn
      have hw_eq : w s = ptsysVectorField κ κ' ρ₁ ρ₂ (γ s) := by
        simp [w, g, ptsysVectorField_def, scalarSgn_of_pos hγ_pos]
      rw [hw_eq]
      exact ptsysVectorField_mem_ptsysSetField κ κ' ρ₁ ρ₂ (γ s)
  rw [isAutFilippovSol_iff, isNonautDiffInclusionSolFrom_iff]
  refine ⟨ptsysClosedSol_zero_time hκ hρ₁ hρ₂1 x₀, hγ_cont, fun T hT ↦ ?_⟩
  rcases le_or_gt T T₀ with hle | hgt
  · exact hsol_T₀.mono le_rfl hT.le hle
  · have hzero_mem : (0 : ℝ) ∈ ptsysSetField κ κ' ρ₁ ρ₂ 0 := by
      simpa using ptsysVectorField_mem_ptsysSetField κ κ' ρ₁ ρ₂ 0
    have hsol_zero : IsNonautDiffInclusionSolOn
        (fun _ x ↦ ptsysSetField κ κ' ρ₁ ρ₂ x) T₀ T (fun _ ↦ 0) :=
      isNonautDiffInclusionSolOn_iff.mpr ⟨fun _ ↦ 0, intervalIntegrable_const,
        fun _ _ ↦ by simp, Eventually.of_forall fun _ ↦ hzero_mem⟩
    have hcat := hsol_T₀.concat hT₀_pos.le hgt.le hsol_zero
      (ptsysClosedSol_eq_zero_of_ge κ hρ₁ hρ₂1 le_rfl).symm
    have hfun_eq : (fun t ↦ if t ≤ T₀ then γ t else 0) = γ := by
      ext t; split_ifs with ht
      · rfl
      · push Not at ht; exact (ptsysClosedSol_eq_zero_of_ge κ hρ₁ hρ₂1 ht.le).symm
    rwa [hfun_eq] at hcat

/-- **Global forward Filippov existence.** Under `IsClassKOne κ`, continuous strictly positive
derivative `κ'` on `[0, ∞)`, `0 < ρ₁`, and `0 ≤ ρ₂ < 1`, `Papers.arxiv_2001_08318.ptsysClosedSol κ
ρ₁ ρ₂ x₀` is a
global forward Filippov solution of `Papers.arxiv_2001_08318.ptsysSetField κ κ' ρ₁ ρ₂` starting
from `x₀`. -/
theorem isAutFilippovSol_ptsysClosedSol {κ κ' : ℝ → ℝ} {ρ₁ ρ₂ : ℝ} (hκ : IsClassKOne κ)
    (hκ'_cont : ContinuousOn κ' (Set.Ici 0))
    (hderiv : ∀ r ≥ 0, HasDerivWithinAt κ (κ' r) (Set.Ici 0) r)
    (hκ'_pos : ∀ r ≥ 0, 0 < κ' r) (hρ₁ : 0 < ρ₁) (hρ₂0 : 0 ≤ ρ₂) (hρ₂1 : ρ₂ < 1) (x₀ : ℝ) :
    IsAutFilippovSol (ptsysSetField κ κ' ρ₁ ρ₂) x₀ (ptsysClosedSol κ ρ₁ ρ₂ x₀) := by
  rcases lt_trichotomy x₀ 0 with hx₀ | rfl | hx₀
  · have hpos := isAutFilippovSol_ptsysClosedSol_of_pos hκ hκ'_cont hderiv hκ'_pos hρ₁ hρ₂0 hρ₂1
      (neg_pos.mpr hx₀)
    have hneg := neg_isAutFilippovSol_ptsysSetField hpos
    rw [neg_neg] at hneg
    convert hneg using 1
    ext t; exact (ptsysClosedSol_neg_init κ ρ₁ ρ₂ (-x₀) t).symm ▸ by simp
  · have hzero : (0 : ℝ) ∈ ptsysSetField κ κ' ρ₁ ρ₂ 0 := by
      simpa using ptsysVectorField_mem_ptsysSetField κ κ' ρ₁ ρ₂ 0
    convert isAutFilippovSol_zero_const_of_zero_mem hzero using 1
    ext t; exact ptsysClosedSol_zero_init κ ρ₁ ρ₂ t
  · exact isAutFilippovSol_ptsysClosedSol_of_pos hκ hκ'_cont hderiv hκ'_pos hρ₁ hρ₂0 hρ₂1 hx₀

/-- Monotonicity of `|γ|` along any global forward Filippov solution `γ` of
`Papers.arxiv_2001_08318.ptsysSetField`. -/
private lemma abs_antitone_of_isAutFilippovSol_ptsysSetField {κ κ' : ℝ → ℝ} {ρ₁ ρ₂ x₀ : ℝ}
    {γ : ℝ → ℝ} (hκ : IsClassKOne κ) (hκ'_pos : ∀ r ≥ 0, 0 < κ' r) (hρ₁ : 0 < ρ₁)
    (hρ₂1 : ρ₂ < 1) (hγ : IsAutFilippovSol (ptsysSetField κ κ' ρ₁ ρ₂) x₀ γ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |γ b| ≤ |γ a| := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hsol_b := (isNonautDiffInclusionSolFrom_iff.mp hγ.solFrom).2 b (ha.trans_lt hlt)
    obtain ⟨v, hv, hrep, hae⟩ := isNonautDiffInclusionSolOn_iff.mp (hsol_b.mono ha hab le_rfl)
    have hsq := (norm_sq_sub_eq_intervalIntegral hab hv hrep).2
    have hinner_nonpos : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), inner ℝ (γ s) (v s) ≤ 0 := by
      filter_upwards [hae] with s ⟨η, hη, hv_eq⟩
      have hmul : γ s * v s =
          -((1 / (ρ₁ * (1 - ρ₂))) * (κ |γ s| ^ ρ₂ / κ' |γ s|) * |γ s|) := by
        rw [← hv_eq, show γ s * (-(1 / (ρ₁ * (1 - ρ₂))) * (κ |γ s| ^ ρ₂ / κ' |γ s|) * η) =
          -((1 / (ρ₁ * (1 - ρ₂))) * (κ |γ s| ^ ρ₂ / κ' |γ s|) * (γ s * η)) by ring,
          (mem_setValuedSgn_iff.mp hη).2]
      have hnn : 0 ≤ (1 / (ρ₁ * (1 - ρ₂))) * (κ |γ s| ^ ρ₂ / κ' |γ s|) * |γ s| :=
        mul_nonneg (mul_nonneg (one_div_nonneg.mpr (mul_pos hρ₁ (sub_pos.mpr hρ₂1)).le)
          (div_nonneg (Real.rpow_nonneg (hκ.apply_nonneg (abs_nonneg _)) _)
            (hκ'_pos |γ s| (abs_nonneg _)).le)) (abs_nonneg _)
      simpa only [RCLike.inner_apply, conj_trivial, mul_comm (v s) (γ s), hmul] using
        neg_nonpos.mpr hnn
    have hint_int : IntervalIntegrable (fun s ↦ inner ℝ (γ s) (v s)) volume a b := by
      have hcont_γ : ContinuousOn γ (Set.Icc a b) :=
        hγ.continuousOn.mono fun _ ht ↦ ha.trans ht.1
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hcont_γ
      have hv_int := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hv
      have hint_on : IntegrableOn (fun s ↦ γ s * v s) (Set.Icc a b) volume := by
        refine (hv_int.norm.const_mul C).mono'
          ((hcont_γ.aestronglyMeasurable measurableSet_Icc).mul hv_int.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hC s hs) (norm_nonneg _)
      exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hint_on).congr
        fun _ _ ↦ by simp [mul_comm]
    have hint_le : ∫ s in a..b, inner ℝ (γ s) (v s) ≤ 0 := by
      rw [← intervalIntegral.integral_zero (a := a) (b := b)]
      exact intervalIntegral.integral_mono_ae_restrict hab hint_int intervalIntegrable_const
        hinner_nonpos
    have hnorm_sq : ‖γ b‖ ^ 2 ≤ ‖γ a‖ ^ 2 := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_le_sq] at hnorm_sq
    simpa only [abs_abs] using hnorm_sq

/-- Along any Filippov solution `γ` of `Papers.arxiv_2001_08318.ptsysSetField` from `x₀ > 0` that
stays strictly
positive on `[0, t₁]`, `κ (γ t₁) ^ (1 - ρ₂) = κ x₀ ^ (1 - ρ₂) - t₁ / ρ₁`. -/
private lemma apply_rpow_eq_of_pos_on_Icc {κ κ' : ℝ → ℝ} {ρ₁ ρ₂ x₀ t₁ : ℝ} {γ : ℝ → ℝ}
    (hκ : IsClassKOne κ) (hκ'_cont : ContinuousOn κ' (Set.Ici 0))
    (hderiv : ∀ r ≥ 0, HasDerivWithinAt κ (κ' r) (Set.Ici 0) r)
    (hκ'_pos : ∀ r ≥ 0, 0 < κ' r) (hρ₁ : 0 < ρ₁) (hρ₂1 : ρ₂ < 1)
    (hγ : IsAutFilippovSol (ptsysSetField κ κ' ρ₁ ρ₂) x₀ γ) (ht₁ : 0 ≤ t₁)
    (hpos : ∀ s ∈ Set.Icc 0 t₁, 0 < γ s) :
    κ (γ t₁) ^ (1 - ρ₂) = κ x₀ ^ (1 - ρ₂) - t₁ / ρ₁ := by
  rcases ht₁.eq_or_lt with rfl | hlt
  · simp [hγ.init]
  · have hp : 0 < 1 - ρ₂ := sub_pos.mpr hρ₂1
    have hcont_Icc : ContinuousOn γ (Set.Icc 0 t₁) := hγ.continuousOn.mono Icc_subset_Ici_self
    obtain ⟨s_min, hs_min_mem, hs_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr ht₁⟩ hcont_Icc
    set m : ℝ := γ s_min
    have hm_pos : 0 < m := hpos s_min hs_min_mem
    have hx₀_pos : 0 < x₀ := hγ.init ▸ hpos 0 (left_mem_Icc.mpr ht₁)
    have hmaps_J : MapsTo γ (Set.Icc 0 t₁) (Set.Icc m x₀) := fun s hs ↦ by
      refine ⟨hs_min hs, ?_⟩
      have habs := abs_antitone_of_isAutFilippovSol_ptsysSetField hκ hκ'_pos hρ₁ hρ₂1 hγ
        le_rfl hs.1
      rwa [abs_of_pos (hpos s hs), hγ.init, abs_of_pos hx₀_pos] at habs
    let φ : ℝ → ℝ := fun r ↦ κ r ^ (1 - ρ₂)
    let φ' : ℝ → ℝ := fun r ↦ (1 - ρ₂) * κ r ^ (-ρ₂) * κ' r
    have hφ_deriv : ∀ r > 0, HasDerivAt φ (φ' r) r := fun r hr ↦ by
      have hκr_pos : 0 < κ r := hκ.isClassK.pos hr
      have hdκ : HasDerivAt κ (κ' r) r := (hderiv r hr.le).hasDerivAt (Ici_mem_nhds hr)
      exact (hdκ.rpow_const (Or.inl hκr_pos.ne')).congr_deriv
        (by dsimp [φ']; rw [show 1 - ρ₂ - 1 = -ρ₂ by ring]; ring)
    have hφ'_cont : ContinuousOn φ' (Set.Icc m x₀) := by
      refine (continuousOn_const.mul ?_).mul (hκ'_cont.mono fun r hr ↦ hm_pos.le.trans hr.1)
      refine ContinuousOn.rpow_const (hκ.continuousOn.mono fun r hr ↦ hm_pos.le.trans hr.1)
        fun r hr ↦ Or.inl (hκ.isClassK.pos (hm_pos.trans_le hr.1)).ne'
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ'_cont
    let Cnn : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
    have hLip : LipschitzOnWith Cnn φ (Set.Icc m x₀) :=
      (convex_Icc m x₀).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun r hr ↦ (hφ_deriv r (hm_pos.trans_le hr.1)).hasDerivWithinAt)
        fun r hr ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm]; exact (hC r hr).trans (le_max_left C 0)
    obtain ⟨v, hv, hrep, hae⟩ :=
      isNonautDiffInclusionSolOn_iff.mp ((isNonautDiffInclusionSolFrom_iff.mp hγ.solFrom).2 t₁ hlt)
    have hγ_ac := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral ht₁
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₁).mp hv)).mpr hrep
    have hψ_ac : AbsolutelyContinuousOnInterval (fun s ↦ φ (γ s)) 0 t₁ :=
      hLip.comp_absolutelyContinuousOnInterval (by rwa [uIcc_of_le ht₁]) hγ_ac.1
    have hderiv_ae : ∀ᵐ s ∂volume,
        s ∈ Set.uIoc 0 t₁ → deriv (fun u ↦ φ (γ u)) s = -(1 / ρ₁) := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hγ_ac.2,
        (ae_restrict_iff' measurableSet_Icc).mp hae] with s hdt hv_mem hsmem
      have hsIcc : s ∈ Set.Icc 0 t₁ := Ioc_subset_Icc_self (uIoc_of_le ht₁ ▸ hsmem)
      have hs_pos : 0 < γ s := hpos s hsIcc
      have hκ_pos : 0 < κ (γ s) := hκ.isClassK.pos hs_pos
      have hκ'_ne : κ' (γ s) ≠ 0 := (hκ'_pos (γ s) hs_pos.le).ne'
      have hv_eq : v s = -(1 / (ρ₁ * (1 - ρ₂))) * (κ (γ s) ^ ρ₂ / κ' (γ s)) := by
        have hm := hv_mem hsIcc
        rw [ptsysSetField_of_ne_zero κ κ' ρ₁ ρ₂ hs_pos.ne', mem_singleton_iff,
          ptsysVectorField_def, abs_of_pos hs_pos, scalarSgn_of_pos hs_pos, mul_one] at hm
        exact hm
      have hd_comp := (hφ_deriv (γ s) hs_pos).comp s (hdt hsIcc)
      change deriv (φ ∘ γ) s = -(1 / ρ₁)
      rw [hd_comp.deriv, hv_eq]
      dsimp only [φ']
      have hpow_mul : κ (γ s) ^ (-ρ₂) * κ (γ s) ^ ρ₂ = 1 := by
        rw [← Real.rpow_add hκ_pos, neg_add_cancel, Real.rpow_zero]
      calc (1 - ρ₂) * κ (γ s) ^ (-ρ₂) * κ' (γ s) *
              (-(1 / (ρ₁ * (1 - ρ₂))) * (κ (γ s) ^ ρ₂ / κ' (γ s)))
          = -(1 / (ρ₁ * (1 - ρ₂))) * (1 - ρ₂) * (κ (γ s) ^ (-ρ₂) * κ (γ s) ^ ρ₂) *
              (κ' (γ s) / κ' (γ s)) := by ring
        _ = -(1 / ρ₁) := by
            rw [hpow_mul, div_self hκ'_ne]; field_simp [hp.ne', hρ₁.ne']
    have hftc := hψ_ac.integral_deriv_eq_sub
    have hint_eq : ∫ s in (0 : ℝ)..t₁, deriv (fun u ↦ φ (γ u)) s = -(t₁ / ρ₁) := by
      rw [intervalIntegral.integral_congr_ae hderiv_ae, intervalIntegral.integral_const]
      simp [smul_eq_mul]; ring
    dsimp only [φ] at hftc hint_eq
    rw [hγ.init] at hftc
    linarith

/-- Forward uniqueness for `Papers.arxiv_2001_08318.ptsysSetField` when `0 < x₀`. -/
private lemma eq_ptsysClosedSol_of_pos {κ κ' : ℝ → ℝ} {ρ₁ ρ₂ x₀ : ℝ} {γ : ℝ → ℝ}
    (hκ : IsClassKOne κ) (hκ'_cont : ContinuousOn κ' (Set.Ici 0))
    (hderiv : ∀ r ≥ 0, HasDerivWithinAt κ (κ' r) (Set.Ici 0) r)
    (hκ'_pos : ∀ r ≥ 0, 0 < κ' r) (hρ₁ : 0 < ρ₁) (hρ₂1 : ρ₂ < 1) (hx₀ : 0 < x₀)
    (hγ : IsAutFilippovSol (ptsysSetField κ κ' ρ₁ ρ₂) x₀ γ) {t : ℝ} (ht : 0 ≤ t) :
    γ t = ptsysClosedSol κ ρ₁ ρ₂ x₀ t := by
  have hp : 0 < 1 - ρ₂ := sub_pos.mpr hρ₂1
  have hκp : IsClassKOne (fun r ↦ κ r ^ (1 - ρ₂)) := hκ.rpow hp
  set τ₀ : ℝ := ptsysSettlingFormula κ ρ₁ ρ₂ x₀
  have hτ₀_pos : 0 < τ₀ := (ptsysSettlingFormula_pos_iff hκ hρ₁ hρ₂1).mpr hx₀.ne'
  have hformula_of_pos : ∀ u ∈ Set.Ico 0 τ₀, (∀ w ∈ Set.Icc 0 u, 0 < γ w) →
      γ u = ptsysClosedSol κ ρ₁ ρ₂ x₀ u := fun u hu hpos_u ↦ by
    have hpow := apply_rpow_eq_of_pos_on_Icc hκ hκ'_cont hderiv hκ'_pos hρ₁ hρ₂1 hγ hu.1 hpos_u
    have hu_nn : 0 ≤ κ |x₀| ^ (1 - ρ₂) - u / ρ₁ := by
      have hlt : u < ptsysSettlingFormula κ ρ₁ ρ₂ x₀ := hu.2
      rw [ptsysSettlingFormula_def] at hlt
      exact sub_nonneg.mpr ((div_le_iff₀ hρ₁).mpr (by linarith))
    rw [abs_of_pos hx₀] at hu_nn
    rw [ptsysClosedSol_def, ite_eq_left hu.2.le, scalarSgn_of_pos hx₀, mul_one, abs_of_pos hx₀,
      ← hκ.classKOneInv_rpow hp hu_nn, ← hpow,
      hκp.classKOneInv_apply (hpos_u u ⟨hu.1, le_rfl⟩).le]
  have hpos_Ico : ∀ s ∈ Set.Ico 0 τ₀, 0 < γ s := by
    intro s ⟨hs0, hsτ⟩
    by_contra hnp; push Not at hnp
    let S₀ : Set ℝ := {u ∈ Set.Icc 0 s | γ u ≤ 0}
    have hS₀_ne : S₀.Nonempty := ⟨s, ⟨hs0, le_rfl⟩, hnp⟩
    have hS₀_bdd : BddBelow S₀ := ⟨0, fun _ hu ↦ hu.1.1⟩
    have hS₀_closed : IsClosed S₀ :=
      (hγ.continuousOn.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_Iic
    set u₀ : ℝ := sInf S₀
    have hu₀_mem : u₀ ∈ S₀ := hS₀_closed.csInf_mem hS₀_ne hS₀_bdd
    have hu₀_pos : 0 < u₀ := hu₀_mem.1.1.lt_of_ne' fun h0 ↦ by
      have hγ0 : γ 0 ≤ 0 := h0 ▸ hu₀_mem.2; linarith [hγ.init]
    have hpos_before : ∀ u ∈ Set.Ico 0 u₀, 0 < γ u := fun u ⟨hu0, hu_lt⟩ ↦ by
      by_contra hle; push Not at hle
      exact not_le_of_gt hu_lt (csInf_le hS₀_bdd ⟨⟨hu0, hu_lt.le.trans hu₀_mem.1.2⟩, hle⟩)
    have hEqOn : Set.EqOn γ (ptsysClosedSol κ ρ₁ ρ₂ x₀) (Set.Ico 0 u₀) := fun u hu ↦
      hformula_of_pos u ⟨hu.1, hu.2.trans (hu₀_mem.1.2.trans_lt hsτ)⟩
        fun w hw ↦ hpos_before w ⟨hw.1, hw.2.trans_lt hu.2⟩
    have hγ_u₀ : γ u₀ = ptsysClosedSol κ ρ₁ ρ₂ x₀ u₀ :=
      hEqOn.of_subset_closure (hγ.continuousOn.mono Icc_subset_Ici_self)
        ((continuousOn_ptsysClosedSol hκ hρ₁ hρ₂1 x₀).mono Icc_subset_Ici_self)
        Ico_subset_Icc_self (by rw [closure_Ico hu₀_pos.ne]) ⟨hu₀_pos.le, le_rfl⟩
    have hsgn := scalarSgn_ptsysClosedSol_of_lt hκ hρ₁ hρ₂1 hu₀_pos.le
      (hu₀_mem.1.2.trans_lt hsτ)
    rw [← hγ_u₀, scalarSgn_of_pos hx₀] at hsgn
    rcases hu₀_mem.2.eq_or_lt with h0 | hneg
    · simp [h0] at hsgn
    · rw [scalarSgn_of_neg hneg] at hsgn; norm_num at hsgn
  have hEqOn_τ₀ : Set.EqOn γ (ptsysClosedSol κ ρ₁ ρ₂ x₀) (Set.Ico 0 τ₀) := fun s hs ↦
    hformula_of_pos s hs fun w hw ↦ hpos_Ico w ⟨hw.1, hw.2.trans_lt hs.2⟩
  have hγ_τ₀ : γ τ₀ = 0 := by
    have heq := hEqOn_τ₀.of_subset_closure (hγ.continuousOn.mono Icc_subset_Ici_self)
      ((continuousOn_ptsysClosedSol hκ hρ₁ hρ₂1 x₀).mono Icc_subset_Ici_self)
      Ico_subset_Icc_self (by rw [closure_Ico hτ₀_pos.ne]) ⟨hτ₀_pos.le, le_rfl⟩
    rwa [ptsysClosedSol_eq_zero_of_ge κ hρ₁ hρ₂1 le_rfl] at heq
  rcases lt_or_ge t τ₀ with ht_lt | ht_ge
  · exact hEqOn_τ₀ ⟨ht, ht_lt⟩
  · have habs := abs_antitone_of_isAutFilippovSol_ptsysSetField hκ hκ'_pos hρ₁ hρ₂1 hγ
      hτ₀_pos.le ht_ge
    rw [hγ_τ₀, abs_zero, abs_nonpos_iff] at habs
    rw [habs, ptsysClosedSol_eq_zero_of_ge κ hρ₁ hρ₂1 ht_ge]

/-- **Global forward Filippov uniqueness.** Any global forward Filippov solution `γ` of
`Papers.arxiv_2001_08318.ptsysSetField κ κ' ρ₁ ρ₂` from `x₀` coincides with
`Papers.arxiv_2001_08318.ptsysClosedSol κ ρ₁ ρ₂ x₀` on
`[0, ∞)`. -/
theorem eq_ptsysClosedSol_of_isAutFilippovSol {κ κ' : ℝ → ℝ} {ρ₁ ρ₂ x₀ : ℝ} {γ : ℝ → ℝ}
    (hκ : IsClassKOne κ) (hκ'_cont : ContinuousOn κ' (Set.Ici 0))
    (hderiv : ∀ r ≥ 0, HasDerivWithinAt κ (κ' r) (Set.Ici 0) r)
    (hκ'_pos : ∀ r ≥ 0, 0 < κ' r) (hρ₁ : 0 < ρ₁) (hρ₂1 : ρ₂ < 1)
    (hγ : IsAutFilippovSol (ptsysSetField κ κ' ρ₁ ρ₂) x₀ γ) {t : ℝ} (ht : 0 ≤ t) :
    γ t = ptsysClosedSol κ ρ₁ ρ₂ x₀ t := by
  rcases lt_trichotomy x₀ 0 with hx₀ | rfl | hx₀
  · have hneg := eq_ptsysClosedSol_of_pos hκ hκ'_cont hderiv hκ'_pos hρ₁ hρ₂1 (neg_pos.mpr hx₀)
      (neg_isAutFilippovSol_ptsysSetField hγ) ht
    rw [ptsysClosedSol_neg_init] at hneg
    linarith
  · have habs := abs_antitone_of_isAutFilippovSol_ptsysSetField hκ hκ'_pos hρ₁ hρ₂1 hγ le_rfl ht
    rw [hγ.init, abs_zero, abs_nonpos_iff] at habs
    simp [habs]
  · exact eq_ptsysClosedSol_of_pos hκ hκ'_cont hderiv hκ'_pos hρ₁ hρ₂1 hx₀ hγ ht

/-- Forward well-posedness of `Papers.arxiv_2001_08318.ptsysSetField` on `[0, ∞)` under
`IsClassKOne κ`, continuous
strictly positive derivative `κ'` on `[0, ∞)`, `0 < ρ₁`, and `0 ≤ ρ₂ < 1`. -/
theorem isForwardWellPosedFilippov_ptsysSetField {κ κ' : ℝ → ℝ} {ρ₁ ρ₂ : ℝ}
    (hκ : IsClassKOne κ) (hκ'_cont : ContinuousOn κ' (Set.Ici 0))
    (hderiv : ∀ r ≥ 0, HasDerivWithinAt κ (κ' r) (Set.Ici 0) r)
    (hκ'_pos : ∀ r ≥ 0, 0 < κ' r) (hρ₁ : 0 < ρ₁) (hρ₂0 : 0 ≤ ρ₂) (hρ₂1 : ρ₂ < 1) :
    IsForwardWellPosedFilippov (ptsysSetField κ κ' ρ₁ ρ₂) :=
  ⟨fun x₀ ↦ ⟨_, isAutFilippovSol_ptsysClosedSol hκ hκ'_cont hderiv hκ'_pos hρ₁ hρ₂0 hρ₂1 x₀⟩,
    fun _ _ _ h₁ h₂ _ ht ↦ by
      rw [eq_ptsysClosedSol_of_isAutFilippovSol hκ hκ'_cont hderiv hκ'_pos hρ₁ hρ₂1 h₁ ht,
        eq_ptsysClosedSol_of_isAutFilippovSol hκ hκ'_cont hderiv hκ'_pos hρ₁ hρ₂1 h₂ ht]⟩

/-- Exact system settling time
`sysSettlingTime (ptsysSetField κ κ' ρ₁ ρ₂) x₀ = ptsysSettlingFormula κ ρ₁ ρ₂ x₀`. -/
theorem sysSettlingTime_ptsysSetField {κ κ' : ℝ → ℝ} {ρ₁ ρ₂ : ℝ}
    (hκ : IsClassKOne κ) (hκ'_cont : ContinuousOn κ' (Set.Ici 0))
    (hderiv : ∀ r ≥ 0, HasDerivWithinAt κ (κ' r) (Set.Ici 0) r)
    (hκ'_pos : ∀ r ≥ 0, 0 < κ' r) (hρ₁ : 0 < ρ₁) (hρ₂0 : 0 ≤ ρ₂) (hρ₂1 : ρ₂ < 1) (x₀ : ℝ) :
    sysSettlingTime (ptsysSetField κ κ' ρ₁ ρ₂) x₀ = ptsysSettlingFormula κ ρ₁ ρ₂ x₀ :=
  (isForwardWellPosedFilippov_ptsysSetField hκ hκ'_cont hderiv hκ'_pos hρ₁ hρ₂0
    hρ₂1).sysSettlingTime_eq_of_unique_sol
      (isAutFilippovSol_ptsysClosedSol hκ hκ'_cont hderiv hκ'_pos hρ₁ hρ₂0 hρ₂1 x₀)
      (ptsysSettlingFormula_nonneg ρ₂ hκ hρ₁.le x₀)
      (fun _ ht ↦ ptsysClosedSol_ne_zero_of_lt hκ hρ₁ hρ₂1 ht.1 ht.2)
      fun _ ht ↦ ptsysClosedSol_eq_zero_of_ge κ hρ₁ hρ₂1 ht

/-- Uniform strict settling-time bound `sysSettlingTime (ptsysSetField κ κ' ρ₁ ρ₂) x₀ < ρ₁` for
every initial state `x₀ : ℝ`. -/
theorem sysSettlingTime_ptsysSetField_lt {κ κ' : ℝ → ℝ} {ρ₁ ρ₂ : ℝ}
    (hκ : IsClassKOne κ) (hκ'_cont : ContinuousOn κ' (Set.Ici 0))
    (hderiv : ∀ r ≥ 0, HasDerivWithinAt κ (κ' r) (Set.Ici 0) r)
    (hκ'_pos : ∀ r ≥ 0, 0 < κ' r) (hρ₁ : 0 < ρ₁) (hρ₂0 : 0 ≤ ρ₂) (hρ₂1 : ρ₂ < 1) (x₀ : ℝ) :
    sysSettlingTime (ptsysSetField κ κ' ρ₁ ρ₂) x₀ < ρ₁ := by
  rw [sysSettlingTime_ptsysSetField hκ hκ'_cont hderiv hκ'_pos hρ₁ hρ₂0 hρ₂1]
  exact ptsysSettlingFormula_lt hκ hρ₁ hρ₂1 x₀

/-- Exact least upper bound `sSup (Set.range (sysSettlingTime (ptsysSetField κ κ' ρ₁ ρ₂))) = ρ₁`
across all initial states `x₀ : ℝ`. -/
theorem sSup_range_sysSettlingTime_ptsysSetField {κ κ' : ℝ → ℝ} {ρ₁ ρ₂ : ℝ}
    (hκ : IsClassKOne κ) (hκ'_cont : ContinuousOn κ' (Set.Ici 0))
    (hderiv : ∀ r ≥ 0, HasDerivWithinAt κ (κ' r) (Set.Ici 0) r)
    (hκ'_pos : ∀ r ≥ 0, 0 < κ' r) (hρ₁ : 0 < ρ₁) (hρ₂0 : 0 ≤ ρ₂) (hρ₂1 : ρ₂ < 1) :
    sSup (Set.range (sysSettlingTime (ptsysSetField κ κ' ρ₁ ρ₂))) = ρ₁ := by
  have hfn : sysSettlingTime (ptsysSetField κ κ' ρ₁ ρ₂) = ptsysSettlingFormula κ ρ₁ ρ₂ :=
    funext (sysSettlingTime_ptsysSetField hκ hκ'_cont hderiv hκ'_pos hρ₁ hρ₂0 hρ₂1)
  rw [hfn]
  have hbdd : BddAbove (Set.range (ptsysSettlingFormula κ ρ₁ ρ₂)) :=
    ⟨ρ₁, by rintro _ ⟨x₀, rfl⟩; exact (ptsysSettlingFormula_lt hκ hρ₁ hρ₂1 x₀).le⟩
  refine le_antisymm
    (csSup_le ⟨ptsysSettlingFormula κ ρ₁ ρ₂ 0, 0, rfl⟩ fun _ ⟨x₀, hx₀⟩ ↦
      hx₀ ▸ (ptsysSettlingFormula_lt hκ hρ₁ hρ₂1 x₀).le) ?_
  have hlim : Tendsto (fun r : ℝ ↦ ptsysSettlingFormula κ ρ₁ ρ₂ r) atTop (𝓝 ρ₁) := by
    have hpow := (hκ.rpow (sub_pos.mpr hρ₂1)).tendsto_atTop
    have hmul : Tendsto (fun r : ℝ ↦ ρ₁ * κ r ^ (1 - ρ₂)) atTop (𝓝 ρ₁) := by
      simpa using tendsto_const_nhds.mul hpow
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    rw [ptsysSettlingFormula_def, abs_of_nonneg hr]
  exact le_of_tendsto hlim <| Eventually.of_forall fun r ↦ le_csSup hbdd ⟨r, rfl⟩

/-- Lyapunov stability of the origin for `Papers.arxiv_2001_08318.ptsysSetField` under
`IsClassKOne κ`, `0 < κ'` on
`[0, ∞)`, `0 < ρ₁`, and `ρ₂ < 1`. -/
theorem isLyapunovStableOrigin_ptsysSetField {κ κ' : ℝ → ℝ} {ρ₁ ρ₂ : ℝ}
    (hκ : IsClassKOne κ) (hκ'_pos : ∀ r ≥ 0, 0 < κ' r) (hρ₁ : 0 < ρ₁) (hρ₂1 : ρ₂ < 1) :
    IsLyapunovStableOrigin (ptsysSetField κ κ' ρ₁ ρ₂) := by
  refine isLyapunovStableOrigin_of_norm_le_init
    (by simpa using ptsysVectorField_mem_ptsysSetField κ κ' ρ₁ ρ₂ 0) fun x₀ γ hγ t ht ↦ ?_
  simpa only [Real.norm_eq_abs, hγ.init] using
    abs_antitone_of_isAutFilippovSol_ptsysSetField hκ hκ'_pos hρ₁ hρ₂1 hγ le_rfl ht

/-- Global finite-time stability of the origin for `Papers.arxiv_2001_08318.ptsysSetField`. -/
theorem isFiniteTimeStableOrigin_ptsysSetField {κ κ' : ℝ → ℝ} {ρ₁ ρ₂ : ℝ}
    (hκ : IsClassKOne κ) (hκ'_cont : ContinuousOn κ' (Set.Ici 0))
    (hderiv : ∀ r ≥ 0, HasDerivWithinAt κ (κ' r) (Set.Ici 0) r)
    (hκ'_pos : ∀ r ≥ 0, 0 < κ' r) (hρ₁ : 0 < ρ₁) (hρ₂0 : 0 ≤ ρ₂) (hρ₂1 : ρ₂ < 1) :
    IsFiniteTimeStableOrigin (ptsysSetField κ κ' ρ₁ ρ₂) := by
  refine ⟨isForwardWellPosedFilippov_ptsysSetField hκ hκ'_cont hderiv hκ'_pos hρ₁ hρ₂0 hρ₂1,
    isLyapunovStableOrigin_ptsysSetField hκ hκ'_pos hρ₁ hρ₂1,
    fun x₀ ↦ ⟨ptsysSettlingFormula κ ρ₁ ρ₂ x₀,
      ptsysSettlingFormula_nonneg ρ₂ hκ hρ₁.le x₀, fun γ hγ t ht ↦ ?_⟩⟩
  rw [eq_ptsysClosedSol_of_isAutFilippovSol hκ hκ'_cont hderiv hκ'_pos hρ₁ hρ₂1 hγ
    ((ptsysSettlingFormula_nonneg ρ₂ hκ hρ₁.le x₀).trans ht)]
  exact ptsysClosedSol_eq_zero_of_ge κ hρ₁ hρ₂1 ht

/-- Global fixed-time stability of the origin for `Papers.arxiv_2001_08318.ptsysSetField`. -/
theorem isFixedTimeStableOrigin_ptsysSetField {κ κ' : ℝ → ℝ} {ρ₁ ρ₂ : ℝ}
    (hκ : IsClassKOne κ) (hκ'_cont : ContinuousOn κ' (Set.Ici 0))
    (hderiv : ∀ r ≥ 0, HasDerivWithinAt κ (κ' r) (Set.Ici 0) r)
    (hκ'_pos : ∀ r ≥ 0, 0 < κ' r) (hρ₁ : 0 < ρ₁) (hρ₂0 : 0 ≤ ρ₂) (hρ₂1 : ρ₂ < 1) :
    IsFixedTimeStableOrigin (ptsysSetField κ κ' ρ₁ ρ₂) :=
  isFixedTimeStableOrigin_iff_exists_bound.mpr
    ⟨isFiniteTimeStableOrigin_ptsysSetField hκ hκ'_cont hderiv hκ'_pos hρ₁ hρ₂0 hρ₂1,
      ρ₁, hρ₁.le, fun x₀ ↦
        (sysSettlingTime_ptsysSetField_lt hκ hκ'_cont hderiv hκ'_pos hρ₁ hρ₂0 hρ₂1 x₀).le⟩

/-- Admissible tunable parameter domain `Ω = {(ρ₁, ρ₂) ∈ ℝ × ℝ | 0 < ρ₁ ∧ 0 ≤ ρ₂ ∧ ρ₂ < 1}` for
`Papers.arxiv_2001_08318.ptsysSetField`. -/
def ptsysParamSet : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 < 1}

theorem ptsysParamSet_def :
    ptsysParamSet = {p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 < 1} := rfl

@[simp, grind =]
theorem mem_ptsysParamSet_iff {p : ℝ × ℝ} :
    p ∈ ptsysParamSet ↔ 0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 < 1 := Iff.rfl

/-- Explicit `ρ₁ = Tc` parameter tuning: for any desired time bound `Tc > 0` and any exponent
`0 ≤ ρ₂ < 1`, `(Tc, ρ₂) ∈ ptsysParamSet` and every initial state settles strictly before `Tc`. -/
theorem sysSettlingTime_ptsysSetField_tune_lt {κ κ' : ℝ → ℝ} (hκ : IsClassKOne κ)
    (hκ'_cont : ContinuousOn κ' (Set.Ici 0))
    (hderiv : ∀ r ≥ 0, HasDerivWithinAt κ (κ' r) (Set.Ici 0) r)
    (hκ'_pos : ∀ r ≥ 0, 0 < κ' r) {Tc ρ₂ : ℝ} (hTc : 0 < Tc) (hρ₂0 : 0 ≤ ρ₂) (hρ₂1 : ρ₂ < 1) :
    (Tc, ρ₂) ∈ ptsysParamSet ∧
      ∀ x₀ : ℝ, sysSettlingTime (ptsysSetField κ κ' Tc ρ₂) x₀ < Tc :=
  ⟨⟨hTc, hρ₂0, hρ₂1⟩,
    sysSettlingTime_ptsysSetField_lt hκ hκ'_cont hderiv hκ'_pos hTc hρ₂0 hρ₂1⟩

/-- **Predefined-time stability over `Papers.arxiv_2001_08318.ptsysParamSet`.** Under `IsClassKOne
κ` and a continuous
strictly positive derivative `κ'` on `[0, ∞)`, the parameterized Filippov family
`(ρ₁, ρ₂) ↦ ptsysSetField κ κ' ρ₁ ρ₂` is predefined-time stable on
`Papers.arxiv_2001_08318.ptsysParamSet`. -/
theorem isPredefinedTimeStableOn_ptsysSetField {κ κ' : ℝ → ℝ} (hκ : IsClassKOne κ)
    (hκ'_cont : ContinuousOn κ' (Set.Ici 0))
    (hderiv : ∀ r ≥ 0, HasDerivWithinAt κ (κ' r) (Set.Ici 0) r)
    (hκ'_pos : ∀ r ≥ 0, 0 < κ' r) :
    IsPredefinedTimeStableOn (fun p : ℝ × ℝ ↦ ptsysSetField κ κ' p.1 p.2) ptsysParamSet := by
  rw [isPredefinedTimeStableOn_iff_forall_le]
  refine ⟨fun p hp ↦ isFixedTimeStableOrigin_ptsysSetField hκ hκ'_cont hderiv hκ'_pos
      hp.1 hp.2.1 hp.2.2, fun Tc hTc ↦ ?_⟩
  have htune := sysSettlingTime_ptsysSetField_tune_lt hκ hκ'_cont hderiv hκ'_pos hTc
    (le_rfl : (0 : ℝ) ≤ 0) zero_lt_one
  exact ⟨(Tc, 0), htune.1, fun x₀ ↦ (htune.2 x₀).le⟩

/-- Concrete intended-domain instantiation: the scaled arctangent comparison function
`ODE.arctanClassKOne 1` (`r ↦ (2 / π) * arctan r`) with derivative
`r ↦ 2 / (π * (1 + r ^ 2))` jointly satisfies all hypotheses of
`Papers.arxiv_2001_08318.isPredefinedTimeStableOn_ptsysSetField`. -/
theorem isPredefinedTimeStableOn_ptsysSetField_arctan :
    IsPredefinedTimeStableOn
      (fun p : ℝ × ℝ ↦
        ptsysSetField (arctanClassKOne 1) (fun r ↦ 2 / (Real.pi * (1 + r ^ 2))) p.1 p.2)
      ptsysParamSet := by
  refine isPredefinedTimeStableOn_ptsysSetField (isClassKOne_arctanClassKOne one_pos)
    (continuousOn_const.div
      (continuousOn_const.mul (continuousOn_const.add (continuousOn_id.pow 2)))
      fun r _ ↦ (mul_pos Real.pi_pos (by positivity)).ne')
    (fun r _ ↦ ?_) (fun r _ ↦ by positivity)
  simpa using (hasDerivAt_arctanClassKOne 1 r).hasDerivWithinAt

end WellPosedAndStability

/-! ## 3. Regularity, Non-Lipschitzness, and Derivative-Positivity Counterexamples -/

section RegularityAndCounterexamples

/-- Global continuity of `Papers.arxiv_2001_08318.ptsysVectorField` on `ℝ` when `IsClassKOne κ`,
`κ'` is continuous
and strictly positive on `[0, ∞)`, and `0 < ρ₂`. -/
theorem continuous_ptsysVectorField_of_pos_exp {κ κ' : ℝ → ℝ} (ρ₁ : ℝ) {ρ₂ : ℝ}
    (hκ : IsClassKOne κ) (hκ'_cont : ContinuousOn κ' (Set.Ici 0))
    (hκ'_pos : ∀ r ≥ 0, 0 < κ' r) (hρ₂ : 0 < ρ₂) :
    Continuous (ptsysVectorField κ κ' ρ₁ ρ₂) := by
  let g : ℝ → ℝ := fun r ↦ -(1 / (ρ₁ * (1 - ρ₂))) * (κ r ^ ρ₂ / κ' r)
  have hg0 : g 0 = 0 := by simp [g, hκ.map_zero, Real.zero_rpow hρ₂.ne']
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    continuousOn_const.mul <|
      ((Real.continuous_rpow_const hρ₂.le).comp_continuousOn hκ.continuousOn).div hκ'_cont
        fun r hr ↦ (hκ'_pos r hr).ne'
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hc : ContinuousAt (fun y ↦ -g (-y)) x :=
      ((hg_cont (-x) (neg_pos.mpr hx).le).continuousAt
        (Ici_mem_nhds (neg_pos.mpr hx))).comp continuous_neg.continuousAt |>.neg
    refine hc.congr ?_
    filter_upwards [Iio_mem_nhds hx] with y (hy : y < 0)
    simp [ptsysVectorField_def, g, abs_of_neg hy, scalarSgn_of_neg hy]
  · have hpos : ContinuousWithinAt (ptsysVectorField κ κ' ρ₁ ρ₂) (Set.Ici 0) 0 := by
      refine (hg_cont 0 le_rfl).congr (fun y (hy : 0 ≤ y) ↦ ?_) (by simp [hg0])
      rcases hy.eq_or_lt with rfl | hy_pos
      · simp [hg0]
      · simp [ptsysVectorField_def, g, abs_of_pos hy_pos, scalarSgn_of_pos hy_pos]
    have hg0' : ContinuousWithinAt g (Set.Ici 0) (-(0 : ℝ)) := by simpa using hg_cont 0 le_rfl
    have hneg : ContinuousWithinAt (ptsysVectorField κ κ' ρ₁ ρ₂) (Set.Iic 0) 0 := by
      refine ((hg0'.comp (s := Set.Iic 0) continuous_neg.continuousWithinAt
        (fun _ (hy : _ ≤ 0) ↦ neg_nonneg.mpr hy)).neg).congr
        (fun y (hy : y ≤ 0) ↦ ?_) (by simp [hg0])
      rcases hy.eq_or_lt with rfl | hy_neg
      · simp [hg0]
      · simp [ptsysVectorField_def, g, abs_of_neg hy_neg, scalarSgn_of_neg hy_neg]
    have hunion : Set.Ici (0 : ℝ) ∪ Set.Iic 0 = Set.univ := by
      ext y; simp
    rw [← continuousWithinAt_univ, ← hunion]
    exact hpos.union hneg
  · have hc : ContinuousAt g x := (hg_cont x hx.le).continuousAt (Ici_mem_nhds hx)
    refine hc.congr ?_
    filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
    simp [ptsysVectorField_def, g, abs_of_pos hy, scalarSgn_of_pos hy]

/-- Local non-Lipschitzness at the origin: for `0 < ρ₁` and `ρ₂ < 1`,
`Papers.arxiv_2001_08318.ptsysVectorField` is not
`K`-Lipschitz on `(-δ, δ)` for any `K : ℝ≥0` and `δ > 0`. -/
theorem not_lipschitzOnWith_nhds_zero_ptsysVectorField {κ κ' : ℝ → ℝ} {ρ₁ ρ₂ : ℝ}
    (hκ : IsClassKOne κ) (hκ'_cont : ContinuousOn κ' (Set.Ici 0))
    (hderiv : ∀ r ≥ 0, HasDerivWithinAt κ (κ' r) (Set.Ici 0) r)
    (hκ'_pos : ∀ r ≥ 0, 0 < κ' r) (hρ₁ : 0 < ρ₁) (hρ₂1 : ρ₂ < 1)
    (K : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ¬ LipschitzOnWith K (ptsysVectorField κ κ' ρ₁ ρ₂) (Set.Ioo (-δ) δ) := by
  intro hLip
  have hκ'0 : 0 < κ' 0 := hκ'_pos 0 le_rfl
  have hd0 : HasDerivWithinAt κ (κ' 0) (Set.Ioi 0) 0 :=
    (hderiv 0 le_rfl).mono Ioi_subset_Ici_self
  rw [hasDerivWithinAt_iff_tendsto_slope,
    sdiff_eq_left.mpr (disjoint_singleton_right.mpr (lt_irrefl 0))] at hd0
  have hslope : Tendsto (fun x : ℝ ↦ κ x / x) (𝓝[>] 0) (𝓝 (κ' 0)) := by
    refine hd0.congr fun x ↦ ?_
    rw [slope_def_field, hκ.map_zero, sub_zero, sub_zero]
  have hpow : Tendsto (fun x : ℝ ↦ (κ x / x) ^ ρ₂) (𝓝[>] 0) (𝓝 (κ' 0 ^ ρ₂)) :=
    (Real.continuousAt_rpow_const (κ' 0) ρ₂ (Or.inl hκ'0.ne')).tendsto.comp hslope
  have hκ'_lim : Tendsto κ' (𝓝[>] 0) (𝓝 (κ' 0)) :=
    (hκ'_cont 0 le_rfl).mono Ioi_subset_Ici_self
  let c : ℝ := (1 / (ρ₁ * (1 - ρ₂))) * (κ' 0 ^ ρ₂ / κ' 0)
  have hc_pos : 0 < c :=
    mul_pos (one_div_pos.mpr (mul_pos hρ₁ (sub_pos.mpr hρ₂1)))
      (div_pos (Real.rpow_pos_of_pos hκ'0 ρ₂) hκ'0)
  have hcoef : Tendsto (fun x : ℝ ↦ (1 / (ρ₁ * (1 - ρ₂))) * ((κ x / x) ^ ρ₂ / κ' x))
      (𝓝[>] 0) (𝓝 c) :=
    tendsto_const_nhds.mul (hpow.div hκ'_lim hκ'0.ne')
  have hdiv_atTop : Tendsto (fun x : ℝ ↦ |ptsysVectorField κ κ' ρ₁ ρ₂ x| / x)
      (𝓝[>] 0) atTop := by
    refine (Filter.Tendsto.pos_mul_atTop hc_pos hcoef
      (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hρ₂1))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hκx : 0 ≤ κ x := hκ.apply_nonneg hx.le
    have hκ'x : 0 < κ' x := hκ'_pos x hx.le
    have hc0 : 0 < 1 / (ρ₁ * (1 - ρ₂)) := one_div_pos.mpr (mul_pos hρ₁ (sub_pos.mpr hρ₂1))
    rw [ptsysVectorField_def, abs_of_pos hx, scalarSgn_of_pos hx, mul_one, neg_mul, abs_neg,
      abs_mul, abs_of_pos hc0, abs_div, abs_of_nonneg (Real.rpow_nonneg hκx ρ₂),
      abs_of_pos hκ'x, Real.div_rpow hκx hx.le ρ₂, Real.rpow_sub hx, Real.rpow_one]
    have hxp : x ^ ρ₂ ≠ 0 := (Real.rpow_pos_of_pos hx ρ₂).ne'
    field_simp [hx.ne', hκ'x.ne', hxp]
  have hev := ((tendsto_atTop.mp hdiv_atTop (K + 1)).and (Ioo_mem_nhdsGT hδ)).exists
  obtain ⟨x, hx_gt, hx_Ioo⟩ := hev
  have hdist := hLip.dist_le_mul (x := x) ⟨by linarith [hx_Ioo.1], hx_Ioo.2⟩
    (y := 0) ⟨by linarith, hδ⟩
  simp only [ptsysVectorField_zero, dist_zero_right, Real.norm_eq_abs, abs_of_pos hx_Ioo.1] at hdist
  have hle : |ptsysVectorField κ κ' ρ₁ ρ₂ x| / x ≤ K := (div_le_iff₀ hx_Ioo.1).mpr hdist
  linarith

/-- Right-hand limit `ptsysVectorField κ κ' ρ₁ 0 x → -(1 / (ρ₁ * κ' 0))` as `x → 0⁺`. -/
theorem tendsto_ptsysVectorField_zero_exp_nhdsGT (κ : ℝ → ℝ) {κ' : ℝ → ℝ} {ρ₁ : ℝ}
    (hκ'_cont : ContinuousOn κ' (Set.Ici 0)) (hρ₁ : 0 < ρ₁) (hκ'0 : 0 < κ' 0) :
    Tendsto (ptsysVectorField κ κ' ρ₁ 0) (𝓝[>] 0) (𝓝 (-(1 / (ρ₁ * κ' 0)))) := by
  have hκ'_lim : Tendsto κ' (𝓝[>] 0) (𝓝 (κ' 0)) :=
    (hκ'_cont 0 le_rfl).mono Ioi_subset_Ici_self
  have hlim : Tendsto (fun x : ℝ ↦ -(1 / (ρ₁ * κ' x))) (𝓝[>] 0) (𝓝 (-(1 / (ρ₁ * κ' 0)))) :=
    (tendsto_const_nhds.div (tendsto_const_nhds.mul hκ'_lim) (mul_pos hρ₁ hκ'0).ne').neg
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [ptsysVectorField_def, sub_zero, mul_one, Real.rpow_zero, scalarSgn_of_pos hx,
    abs_of_pos hx, mul_one]
  ring

/-- Left-hand limit `ptsysVectorField κ κ' ρ₁ 0 x → 1 / (ρ₁ * κ' 0)` as `x → 0⁻`. -/
theorem tendsto_ptsysVectorField_zero_exp_nhdsLT (κ : ℝ → ℝ) {κ' : ℝ → ℝ} {ρ₁ : ℝ}
    (hκ'_cont : ContinuousOn κ' (Set.Ici 0)) (hρ₁ : 0 < ρ₁) (hκ'0 : 0 < κ' 0) :
    Tendsto (ptsysVectorField κ κ' ρ₁ 0) (𝓝[<] 0) (𝓝 (1 / (ρ₁ * κ' 0))) := by
  have hneg_map : Tendsto (fun x : ℝ ↦ -x) (𝓝[<] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0) using neg_pos.mpr hx)
  have hcomp := ((tendsto_ptsysVectorField_zero_exp_nhdsGT κ hκ'_cont hρ₁ hκ'0).comp hneg_map).neg
  rw [neg_neg] at hcomp
  exact hcomp.congr fun x ↦ by simp

/-- Jump discontinuity of `Papers.arxiv_2001_08318.ptsysVectorField` at the origin when `ρ₂ = 0`,
`0 < ρ₁`, and
`0 < κ' 0`. -/
theorem not_continuousAt_zero_ptsysVectorField_zero_exp (κ : ℝ → ℝ) {κ' : ℝ → ℝ} {ρ₁ : ℝ}
    (hκ'_cont : ContinuousOn κ' (Set.Ici 0)) (hρ₁ : 0 < ρ₁) (hκ'0 : 0 < κ' 0) :
    ¬ ContinuousAt (ptsysVectorField κ κ' ρ₁ 0) 0 := by
  intro hcont
  have hlim0 : Tendsto (ptsysVectorField κ κ' ρ₁ 0) (𝓝[>] 0) (𝓝 0) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have heq := tendsto_nhds_unique
    (tendsto_ptsysVectorField_zero_exp_nhdsGT κ hκ'_cont hρ₁ hκ'0) hlim0
  have hpos : 0 < 1 / (ρ₁ * κ' 0) := one_div_pos.mpr (mul_pos hρ₁ hκ'0)
  linarith

/-- Right-hand derivative `2 * r / (r + 1) ^ 3` of `ODE.betaClassKOne 2 1` on `[0, ∞)`. -/
theorem hasDerivWithinAt_betaClassKOne_two_one {r : ℝ} (hr : 0 ≤ r) :
    HasDerivWithinAt (betaClassKOne 2 1) (2 * r / (r + 1) ^ 3) (Set.Ici 0) r :=
  (hasDerivWithinAt_classKOneSq hr).congr
    (fun _ hu ↦ betaClassKOne_two_one_eq_classKOneSq hu)
    (betaClassKOne_two_one_eq_classKOneSq hr)

/-- `ODE.betaClassKOne 2 1` belongs to class $\mathcal{K}^1$ and is continuously differentiable on
`[0, ∞)`, yet admits no continuous strictly positive integral density `Φ > 0` on `[0, ∞)`. -/
theorem not_exists_pos_density_betaClassKOne_two_one :
    ¬ ∃ Φ : ℝ → ℝ, ContinuousOn Φ (Set.Ici 0) ∧ (∀ r ≥ 0, 0 < Φ r) ∧
      ∀ r ≥ 0, betaClassKOne 2 1 r = ∫ z in (0 : ℝ)..r, Φ z := by
  rintro ⟨Φ, hcont, hpos, heq⟩
  exact not_exists_pos_density_classKOneSq ⟨Φ, hcont, hpos, fun r hr ↦ by
    rw [← betaClassKOne_two_one_eq_classKOneSq hr, heq r hr]⟩

/-- Away from the origin (`x ≠ 0`), where `2 * |x| / (|x| + 1) ^ 3 > 0`,
`Papers.arxiv_2001_08318.ptsysVectorField`
for `ODE.betaClassKOne 2 1` with `ρ₁ = 1` and `ρ₂ = 1 / 2` simplifies to
`-(|x| + 1) ^ 2 * scalarSgn x`. -/
theorem ptsysVectorField_betaClassKOne_two_one_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    ptsysVectorField (betaClassKOne 2 1) (fun r ↦ 2 * r / (r + 1) ^ 3) 1 (1 / 2) x =
      -(|x| + 1) ^ 2 * scalarSgn x := by
  have habs_pos : 0 < |x| := abs_pos.mpr hx
  have hden_pos : 0 < |x| + 1 := by linarith
  have hdiv_nn : 0 ≤ |x| / (|x| + 1) := div_nonneg habs_pos.le hden_pos.le
  have hrpow : betaClassKOne 2 1 |x| ^ (1 / 2 : ℝ) = |x| / (|x| + 1) := by
    rw [betaClassKOne_two_one_eq_classKOneSq habs_pos.le, classKOneSq_def, ← Real.rpow_two,
      ← Real.rpow_mul hdiv_nn]
    norm_num
  rw [ptsysVectorField_def, hrpow]
  field_simp [habs_pos.ne', hden_pos.ne']
  ring

/-- Right-hand limit `-1` at `0` of `Papers.arxiv_2001_08318.ptsysVectorField` for
`ODE.betaClassKOne 2 1` with
`ρ₁ = 1` and `ρ₂ = 1 / 2`. -/
theorem tendsto_ptsysVectorField_beta_two_one_nhdsGT :
    Tendsto (ptsysVectorField (betaClassKOne 2 1) (fun r ↦ 2 * r / (r + 1) ^ 3) 1 (1 / 2))
      (𝓝[>] 0) (𝓝 (-1)) := by
  have hlim : Tendsto (fun x : ℝ ↦ -(|x| + 1) ^ 2) (𝓝[>] 0) (𝓝 (-1)) := by
    have hc : Continuous (fun x : ℝ ↦ -(|x| + 1) ^ 2) :=
      ((continuous_abs.add continuous_const).pow 2).neg
    simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [ptsysVectorField_betaClassKOne_two_one_of_ne_zero hx.ne', scalarSgn_of_pos hx, mul_one]

/-- Left-hand limit `1` at `0` of `Papers.arxiv_2001_08318.ptsysVectorField` for
`ODE.betaClassKOne 2 1` with
`ρ₁ = 1` and `ρ₂ = 1 / 2`. -/
theorem tendsto_ptsysVectorField_beta_two_one_nhdsLT :
    Tendsto (ptsysVectorField (betaClassKOne 2 1) (fun r ↦ 2 * r / (r + 1) ^ 3) 1 (1 / 2))
      (𝓝[<] 0) (𝓝 1) := by
  have hlim : Tendsto (fun x : ℝ ↦ (|x| + 1) ^ 2) (𝓝[<] 0) (𝓝 1) := by
    have hc : Continuous (fun x : ℝ ↦ (|x| + 1) ^ 2) :=
      (continuous_abs.add continuous_const).pow 2
    simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
  rw [ptsysVectorField_betaClassKOne_two_one_of_ne_zero hx.ne, scalarSgn_of_neg hx]
  ring

/-- Non-removable jump discontinuity at `0` for `ODE.betaClassKOne 2 1` with `ρ₁ = 1` and
`ρ₂ = 1 / 2 ∈ (0, 1)`: `Papers.arxiv_2001_08318.ptsysVectorField` has no limit along `𝓝[≠] 0`, so
no choice of value
at `0` renders the right-hand side continuous at `0`. -/
theorem not_exists_tendsto_nhdsNE_zero_ptsysVectorField_beta_two_one :
    ¬ ∃ y₀ : ℝ, Tendsto
      (ptsysVectorField (betaClassKOne 2 1) (fun r ↦ 2 * r / (r + 1) ^ 3) 1 (1 / 2))
      (𝓝[≠] 0) (𝓝 y₀) := by
  rintro ⟨y₀, hy₀⟩
  have hgt : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun _ (hx : 0 < _) ↦ hx.ne'
  have hlt : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun _ (hx : _ < 0) ↦ hx.ne
  have h1 : y₀ = -1 := tendsto_nhds_unique (hy₀.mono_left hgt)
    tendsto_ptsysVectorField_beta_two_one_nhdsGT
  have h2 : y₀ = 1 := tendsto_nhds_unique (hy₀.mono_left hlt)
    tendsto_ptsysVectorField_beta_two_one_nhdsLT
  linarith

/-- Interior blowup at `x = 1` for `ODE.classKOneDeg` (`r ↦ (r ^ 3 + 3 * r) / (r + 1) ^ 3`, whose
derivative `3 * (r - 1) ^ 2 / (r + 1) ^ 4` satisfies `κ' r ≤ κ' 0 = 3` on `[0, ∞)` yet vanishes at
`r = 1`): for every `0 < ρ₁` and `ρ₂ < 1`, `|ptsysVectorField ... x| → +∞` along `𝓝[≠] 1` (where
`κ' |x| > 0`). -/
theorem tendsto_abs_ptsysVectorField_classKOneDeg_nhdsNE_one {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂1 : ρ₂ < 1) :
    Tendsto
      (fun x ↦ |ptsysVectorField classKOneDeg (fun r ↦ 3 * (r - 1) ^ 2 / (r + 1) ^ 4) ρ₁ ρ₂ x|)
      (𝓝[≠] 1) atTop := by
  have hc_pos : 0 < 1 / (ρ₁ * (1 - ρ₂)) := one_div_pos.mpr (mul_pos hρ₁ (sub_pos.mpr hρ₂1))
  have hdeg1 : classKOneDeg 1 = 1 / 2 := by rw [classKOneDeg_def]; norm_num
  let g : ℝ → ℝ := fun x ↦ (1 / (ρ₁ * (1 - ρ₂))) * (classKOneDeg x ^ ρ₂ * (x + 1) ^ 4 / 3)
  have hg1_pos : 0 < g 1 := by
    dsimp only [g]; rw [hdeg1]
    exact mul_pos hc_pos (div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) ρ₂)
      (by norm_num)) (by norm_num))
  have hg_cont : ContinuousAt g 1 := by
    have hd_cont : ContinuousAt classKOneDeg 1 :=
      (hasDerivAt_classKOneDeg (by norm_num : (-1 : ℝ) < 1)).continuousAt
    have hrpow_cont : ContinuousAt (fun x : ℝ ↦ classKOneDeg x ^ ρ₂) 1 :=
      (Real.continuousAt_rpow_const (classKOneDeg 1) ρ₂
        (Or.inl (by rw [hdeg1]; norm_num))).comp hd_cont
    exact continuousAt_const.mul
      ((hrpow_cont.mul ((continuousAt_id.add continuousAt_const).pow 4)).div_const 3)
  have hsq_lim : Tendsto (fun x : ℝ ↦ (x - 1) ^ 2) (𝓝[≠] 1) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ ↦ (x - 1) ^ 2) := (continuous_id.sub continuous_const).pow 2
    simpa using (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  have hsq_pos : Tendsto (fun x : ℝ ↦ (x - 1) ^ 2) (𝓝[≠] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsq_lim
      (by filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 1) using
        sq_pos_of_ne_zero (sub_ne_zero.mpr hx))
  have hinv_atTop : Tendsto (fun x : ℝ ↦ ((x - 1) ^ 2)⁻¹) (𝓝[≠] 1) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsq_pos
  refine (Filter.Tendsto.pos_mul_atTop hg1_pos
    (hg_cont.tendsto.mono_left nhdsWithin_le_nhds) hinv_atTop).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3 / 2)),
    self_mem_nhdsWithin] with x hx_Ioo (hx_ne : x ≠ 1)
  have hx_pos : 0 < x := by linarith [hx_Ioo.1]
  have hx1_ne : (x - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx_ne)
  have hx_add_pos : 0 < (x + 1) ^ 4 := pow_pos (by linarith) 4
  have hdeg_nn : 0 ≤ classKOneDeg x := isClassKOne_classKOneDeg.apply_nonneg hx_pos.le
  have hκ'_pos : 0 < 3 * (x - 1) ^ 2 / (x + 1) ^ 4 :=
    div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hx_ne))) hx_add_pos
  dsimp only [g, Function.comp_def]
  rw [ptsysVectorField_def, abs_of_pos hx_pos, scalarSgn_of_pos hx_pos, mul_one, neg_mul,
    abs_neg, abs_mul, abs_of_pos hc_pos, abs_div, abs_of_nonneg (Real.rpow_nonneg hdeg_nn ρ₂),
    abs_of_pos hκ'_pos]
  field_simp [hx1_ne, hx_add_pos.ne']

/-- No real value at `x = 1` extends `Papers.arxiv_2001_08318.ptsysVectorField` for
`ODE.classKOneDeg` continuously
across `1` when `0 < ρ₁` and `ρ₂ < 1`. -/
theorem not_exists_tendsto_nhdsNE_one_ptsysVectorField_classKOneDeg {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂1 : ρ₂ < 1) :
    ¬ ∃ y₁ : ℝ, Tendsto
      (ptsysVectorField classKOneDeg (fun r ↦ 3 * (r - 1) ^ 2 / (r + 1) ^ 4) ρ₁ ρ₂)
      (𝓝[≠] 1) (𝓝 y₁) := by
  rintro ⟨y₁, hy₁⟩
  exact not_tendsto_nhds_of_tendsto_atTop
    (tendsto_abs_ptsysVectorField_classKOneDeg_nhdsNE_one hρ₁ hρ₂1) |y₁| hy₁.abs

end RegularityAndCounterexamples

end Papers.arxiv_2001_08318
