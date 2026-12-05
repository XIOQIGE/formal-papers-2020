module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surendra Nepal, Robert Meyer, Nils Hendrik
   Kröger, Toyohiko Aiki, Adrian Muntean, Yosief Wondmagegne, Ulrich Giese, "A moving boundary
   approach of capturing diffusants penetration into rubber: FEM approximation and comparison
   with laboratory measurements", arXiv:2012.07591, https://arxiv.org/abs/2012.07591. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_07591.MovingBoundaryModel
public import Papers.arxiv_2012_07591.LandauTransform
public import Papers.arxiv_2012_07591.WeakFormulation
public import Papers.arxiv_2012_07591.GalerkinFEM

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Model Calibration, Fitted Power-Law Exponents, Non-Vacuity & Asymptotic Conjecture

Formalization of Sections 5, 6, and 7 of Nepal et al. (`arXiv:2012.07591v1`):

1. **Calibrated physical parameters (Table `\ref{parameter}`, Sections 5–6)**:
   `ModelParameters`, `denseEPDMParams`, and `foamEPDMParams`, with verified values and exact
   bounds for the Biot number `Bi ≈ 1.54 × 10⁴ = O(10⁴)` and Thiele modulus
   `A₀ ≈ 1.37 × 10⁶ = O(10⁶)` (dense) and `A₀ ≈ 5.46 × 10⁶` (foam).
2. **Fitted power-law exponents `γ` (Tables `\ref{tab:1}`–`\ref{tab:4}`)**:
   Formalization of the fitted power-law exponents entering `s(t) = t^γ` for dense and foamed EPDM
   over short (`T = 40` min) and large (`T = 5000` min) time spans, proving strict monotonicity
   in the swelling stiffness `σ` and kinetic speed coefficient `a₀`, plus sub-diffusive (`γ < 1/2`)
   and super-diffusive (`γ > 1/2`) regime classifications.
3. **Joint intended-domain non-vacuity witnesses**:
   - `exists_travelingWave_pde_solution`: explicit non-constant traveling-wave solution
     `m(t, x) = exp(t - x)`, `s(t) = 1 + t` (`s'(t) = 1 > 0`) jointly satisfying
     `SolvesDimensionalModel`, `SolvesDimensionlessModel`, `SolvesLandauModel`, and
     `SolvesWeakLandauModel`.
   - `exists_galerkinFEM_solution`: explicit global trajectory jointly satisfying
     `SolvesGalerkinFEM`, `SolvesSemiDiscreteMatrixODE`, and `SolvesSemiDiscreteExplicitODE`
     for every `n : ℕ`.
4. **Large-time asymptotic conjecture (`\eqref{conjecture}`, Section 7)**:
   `HasLargeTimePowerLawBounds` and `AsymptoticPenetrationConjecture : Prop`
   (`c₁ t^γ ≤ s(t) ≤ c₂ t^γ` for sufficiently large `t`), together with `s(t) → ∞` for `γ > 0`.

## Main declarations
- `Papers.arxiv_2012_07591.ModelParameters`
- `Papers.arxiv_2012_07591.denseEPDMParams`
- `Papers.arxiv_2012_07591.foamEPDMParams`
- `Papers.arxiv_2012_07591.denseEPDMParams_biotNumber_bounds`
- `Papers.arxiv_2012_07591.denseEPDMParams_thieleModulus_bounds`
- `Papers.arxiv_2012_07591.foamEPDMParams_thieleModulus_eq_four_mul`
- `Papers.arxiv_2012_07591.denseShortTimeExponent`
- `Papers.arxiv_2012_07591.foamShortTimeExponent`
- `Papers.arxiv_2012_07591.denseLargeTimeExponent`
- `Papers.arxiv_2012_07591.foamLargeTimeExponent`
- `Papers.arxiv_2012_07591.exists_travelingWave_pde_solution`
- `Papers.arxiv_2012_07591.exists_galerkinFEM_solution`
- `Papers.arxiv_2012_07591.HasLargeTimePowerLawBounds`
- `Papers.arxiv_2012_07591.AsymptoticPenetrationConjecture`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2012_07591

open Filter MeasureTheory Set

/-! ### 1. Calibrated Physical and Dimensionless Parameters (Sections 5–6) -/

/-- Dimensional and reference parameter bundle for the rubber diffusant penetration model
(Section 5, Table `\ref{parameter}`). -/
@[ext]
structure ModelParameters where
  /-- Diffusion coefficient `D` (`mm²/min`). -/
  D : ℝ
  /-- Absorption / mass transfer rate `β` (`mm/min`). -/
  β : ℝ
  /-- Kinetic constant in the moving-front speed `a₀` (`mm⁴/min/gram`). -/
  a₀ : ℝ
  /-- Initial position of the penetration front `s₀` (`mm`). -/
  s₀ : ℝ
  /-- Initial diffusant concentration `m₀` (`gram/mm³`). -/
  m₀ : ℝ
  /-- Lower-surface bath concentration `b` (`gram/mm³`). -/
  b : ℝ
  /-- Dimensionless Henry's constant `H`. -/
  H : ℝ
  /-- Characteristic spatial length scale `x_ref` (`mm`). -/
  xRef : ℝ
  /-- Reference diffusant concentration `m_ref` (`gram/mm³`). -/
  mRef : ℝ
  /-- Observation time `T` (`min`). -/
  T : ℝ

/-- Dimensionless mass-transfer Biot number `Bi = β x_ref / D` for `p : ModelParameters`. -/
def ModelParameters.biotNumber (p : ModelParameters) : ℝ :=
  Papers.arxiv_2012_07591.biotNumber p.β p.xRef p.D

/-- Definitional expansion of `ModelParameters.biotNumber`. -/
theorem ModelParameters.biotNumber_def (p : ModelParameters) :
    p.biotNumber = p.β * p.xRef / p.D :=
  rfl

/-- Dimensionless Thiele modulus `A₀ = (x_ref / D) m_ref a₀` for `p : ModelParameters`. -/
def ModelParameters.thieleModulus (p : ModelParameters) : ℝ :=
  Papers.arxiv_2012_07591.thieleModulus p.xRef p.D p.mRef p.a₀

/-- Definitional expansion of `ModelParameters.thieleModulus`. -/
theorem ModelParameters.thieleModulus_def (p : ModelParameters) :
    p.thieleModulus = (p.xRef / p.D) * p.mRef * p.a₀ :=
  rfl

/-- Dimensionless observation time `T* = T D / x_ref²` for `p : ModelParameters`. -/
def ModelParameters.dimensionlessTime (p : ModelParameters) : ℝ :=
  Papers.arxiv_2012_07591.dimensionlessTime p.T p.D p.xRef

/-- Definitional expansion of `ModelParameters.dimensionlessTime`. -/
theorem ModelParameters.dimensionlessTime_def (p : ModelParameters) :
    p.dimensionlessTime = p.T * p.D / p.xRef ^ 2 :=
  rfl

/-- Calibrated parameter set for dense EPDM rubber (Section 5, Table `\ref{parameter}`,
with `T = 40` min, `x_ref = 10` mm, `m_ref = 0.1` gram/mm³). -/
def denseEPDMParams : ModelParameters where
  D := 3.66e-4
  β := 0.564
  a₀ := 500
  s₀ := 0.01
  m₀ := 0.1
  b := 1
  H := 2.50
  xRef := 10
  mRef := 0.1
  T := 40

/-- Calibrated parameter set for foamed EPDM rubber (Section 6, line 803: same physical and
reference constants as dense rubber except `a₀ = 2000` mm⁴/min/gram). -/
def foamEPDMParams : ModelParameters where
  D := 3.66e-4
  β := 0.564
  a₀ := 2000
  s₀ := 0.01
  m₀ := 0.1
  b := 1
  H := 2.50
  xRef := 10
  mRef := 0.1
  T := 40

/-- Linear mechanical swelling function `σ(s) = κ s`. -/
def linearSwelling (κ s : ℝ) : ℝ :=
  κ * s

/-- Definitional expansion of `linearSwelling`. -/
theorem linearSwelling_def (κ s : ℝ) :
    linearSwelling κ s = κ * s :=
  rfl

@[simp, grind =]
theorem linearSwelling_apply (κ s : ℝ) :
    linearSwelling κ s = κ * s :=
  rfl

/-- Positivity of all physical and reference parameters in `denseEPDMParams`. -/
theorem denseEPDMParams_pos :
    0 < denseEPDMParams.D ∧ 0 < denseEPDMParams.β ∧ 0 < denseEPDMParams.a₀ ∧
    0 < denseEPDMParams.s₀ ∧ 0 < denseEPDMParams.m₀ ∧ 0 < denseEPDMParams.b ∧
    0 < denseEPDMParams.H ∧ 0 < denseEPDMParams.xRef ∧ 0 < denseEPDMParams.mRef ∧
    0 < denseEPDMParams.T := by
  dsimp [denseEPDMParams]
  norm_num

/-- Positivity of all physical and reference parameters in `foamEPDMParams`. -/
theorem foamEPDMParams_pos :
    0 < foamEPDMParams.D ∧ 0 < foamEPDMParams.β ∧ 0 < foamEPDMParams.a₀ ∧
    0 < foamEPDMParams.s₀ ∧ 0 < foamEPDMParams.m₀ ∧ 0 < foamEPDMParams.b ∧
    0 < foamEPDMParams.H ∧ 0 < foamEPDMParams.xRef ∧ 0 < foamEPDMParams.mRef ∧
    0 < foamEPDMParams.T := by
  dsimp [foamEPDMParams]
  norm_num

/-- Order-of-magnitude verification for dense rubber Biot number (`Bi = O(10⁴)` in Section 5). -/
theorem denseEPDMParams_biotNumber_bounds :
    (10 : ℝ) ^ 4 < denseEPDMParams.biotNumber ∧ denseEPDMParams.biotNumber < 2 * (10 : ℝ) ^ 4 := by
  dsimp [ModelParameters.biotNumber, biotNumber, denseEPDMParams]
  norm_num

/-- Order-of-magnitude verification for dense rubber Thiele modulus (`A₀ = O(10⁶)` in Section 5). -/
theorem denseEPDMParams_thieleModulus_bounds :
    (10 : ℝ) ^ 6 < denseEPDMParams.thieleModulus ∧
    denseEPDMParams.thieleModulus < 2 * (10 : ℝ) ^ 6 := by
  dsimp [ModelParameters.thieleModulus, thieleModulus, denseEPDMParams]
  norm_num

/-- Comparison between foamed and dense EPDM dimensionless numbers (Section 6):
`Bi` is identical (`Bi_foam = Bi_dense`), while `A₀` increases by a factor of `4`
(`A₀_foam = 4 A₀_dense > 5 × 10⁶`). -/
theorem foamEPDMParams_thieleModulus_eq_four_mul :
    foamEPDMParams.biotNumber = denseEPDMParams.biotNumber ∧
    foamEPDMParams.thieleModulus = 4 * denseEPDMParams.thieleModulus ∧
    5 * (10 : ℝ) ^ 6 < foamEPDMParams.thieleModulus := by
  dsimp [ModelParameters.biotNumber, ModelParameters.thieleModulus,
    biotNumber, thieleModulus, denseEPDMParams, foamEPDMParams]
  norm_num

/-! ### 2. Fitted Power-Law Exponents `γ` (Tables `\ref{tab:1}`–`\ref{tab:4}`) -/

/-- Short-time (`T = 40` min) fitted power-law exponent `γ` in `s(t) = t^γ` for dense EPDM rubber
(Table `\ref{tab:1}`), indexed by row `i ∈ {0, 1, 2}` (`a₀ ∈ ![100, 500, 1000]`) and
column `j ∈ {0, 1, 2}` (`σ(s) ∈ ![s/20, s/10, s/5]`). -/
def denseShortTimeExponent (i j : Fin 3) : ℝ :=
  ![![0.25684094, 0.18829908, 0.11140718],
    ![0.37263160, 0.26559534, 0.16501296],
    ![0.40093566, 0.28627561, 0.18102778]] i j

/-- Definitional expansion of `denseShortTimeExponent`. -/
theorem denseShortTimeExponent_def (i j : Fin 3) :
    denseShortTimeExponent i j =
      ![![0.25684094, 0.18829908, 0.11140718],
        ![0.37263160, 0.26559534, 0.16501296],
        ![0.40093566, 0.28627561, 0.18102778]] i j :=
  rfl

/-- Short-time (`T = 40` min) fitted power-law exponent `γ` in `s(t) = t^γ` for foamed EPDM rubber
(Table `\ref{tab:3}`), indexed by row `i ∈ {0, 1, 2}` (`a₀ ∈ ![500, 1000, 2000]`) and
column `j ∈ {0, 1, 2}` (`σ(s) ∈ ![s/100, s/50, s/25]`). -/
def foamShortTimeExponent (i j : Fin 3) : ℝ :=
  ![![0.63059691, 0.52306905, 0.40861496],
    ![0.70484987, 0.56983803, 0.44029209],
    ![0.74367275, 0.59585696, 0.45929860]] i j

/-- Definitional expansion of `foamShortTimeExponent`. -/
theorem foamShortTimeExponent_def (i j : Fin 3) :
    foamShortTimeExponent i j =
      ![![0.63059691, 0.52306905, 0.40861496],
        ![0.70484987, 0.56983803, 0.44029209],
        ![0.74367275, 0.59585696, 0.45929860]] i j :=
  rfl

/-- Large-time (`T = 5000` min) fitted power-law exponent `γ` in `s(t) = t^γ` for dense EPDM
rubber (Table `\ref{tab:2}`), indexed by `i ∈ {0, 1, 2}` (`a₀ ∈ ![100, 500, 1000]`) and
`j ∈ {0, 1, 2}` (`σ(s) ∈ ![s/20, s/10, s/5]`). -/
def denseLargeTimeExponent (i j : Fin 3) : ℝ :=
  ![![0.30145999, 0.26945110, 0.23967876],
    ![0.30531516, 0.26961346, 0.23571825],
    ![0.30841906, 0.27189137, 0.23634618]] i j

/-- Definitional expansion of `denseLargeTimeExponent`. -/
theorem denseLargeTimeExponent_def (i j : Fin 3) :
    denseLargeTimeExponent i j =
      ![![0.30145999, 0.26945110, 0.23967876],
        ![0.30531516, 0.26961346, 0.23571825],
        ![0.30841906, 0.27189137, 0.23634618]] i j :=
  rfl

/-- Large-time (`T = 5000` min) fitted power-law exponent `γ` in `s(t) = t^γ` for foamed EPDM
rubber (Table `\ref{tab:4}`), indexed by `i ∈ {0, 1, 2}` (`a₀ ∈ ![500, 1000, 2000]`) and
`j ∈ {0, 1, 2}` (`σ(s) ∈ ![s/100, s/50, s/25]`). -/
def foamLargeTimeExponent (i j : Fin 3) : ℝ :=
  ![![0.39449518, 0.35425142, 0.31698023],
    ![0.39890782, 0.35803523, 0.32025865],
    ![0.40184547, 0.36058810, 0.32252626]] i j

/-- Definitional expansion of `foamLargeTimeExponent`. -/
theorem foamLargeTimeExponent_def (i j : Fin 3) :
    foamLargeTimeExponent i j =
      ![![0.39449518, 0.35425142, 0.31698023],
        ![0.39890782, 0.35803523, 0.32025865],
        ![0.40184547, 0.36058810, 0.32252626]] i j :=
  rfl

/-- Every short-time dense EPDM configuration in Table `\ref{tab:1}` is strictly sub-diffusive
(`0 < γ < 1/2`). -/
theorem denseShortTimeExponent_subdiffusive (i j : Fin 3) :
    0 < denseShortTimeExponent i j ∧ denseShortTimeExponent i j < 1 / 2 := by
  fin_cases i <;> fin_cases j <;> simp [denseShortTimeExponent] <;> norm_num

/-- Every large-time dense EPDM configuration in Table `\ref{tab:2}` is strictly sub-diffusive
(`0 < γ < 1/2`). -/
theorem denseLargeTimeExponent_subdiffusive (i j : Fin 3) :
    0 < denseLargeTimeExponent i j ∧ denseLargeTimeExponent i j < 1 / 2 := by
  fin_cases i <;> fin_cases j <;> simp [denseLargeTimeExponent] <;> norm_num

/-- Short-time foam EPDM classification (Table `\ref{tab:3}`): weak and intermediate swelling
(`j = 0, 1`, `σ(s) = s/100, s/50`) yield super-diffusive exponents `γ > 1/2`, whereas strong
swelling (`j = 2`, `σ(s) = s/25`) yields sub-diffusive exponents `γ < 1/2`. -/
theorem foamShortTimeExponent_superdiffusive_iff (i j : Fin 3) :
    (1 / 2 < foamShortTimeExponent i j ↔ j.val ≤ 1) ∧
    0 < foamShortTimeExponent i j ∧ foamShortTimeExponent i j < 1 := by
  fin_cases i <;> fin_cases j <;> simp [foamShortTimeExponent] <;> norm_num

/-- Over the large-time horizon (`T = 5000` min), every foamed EPDM configuration in
Table `\ref{tab:4}` transitions to sub-diffusive scaling (`0 < γ < 1/2`). -/
theorem foamLargeTimeExponent_subdiffusive (i j : Fin 3) :
    0 < foamLargeTimeExponent i j ∧ foamLargeTimeExponent i j < 1 / 2 := by
  fin_cases i <;> fin_cases j <;> simp [foamLargeTimeExponent] <;> norm_num

/-- Mechanical braking monotonicity in Table `\ref{tab:1}`: stronger swelling `σ` strictly reduces
the fitted exponent `γ` for every fixed kinetic constant `a₀`. -/
theorem denseShortTimeExponent_strictAnti_swelling (i : Fin 3) :
    StrictAnti (fun j : Fin 3 ↦ denseShortTimeExponent i j) := by
  intro j₁ j₂ hj
  fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> simp at hj ⊢ <;>
    simp [denseShortTimeExponent] <;> norm_num

/-- Mechanical braking monotonicity in Table `\ref{tab:2}` (large-time dense EPDM). -/
theorem denseLargeTimeExponent_strictAnti_swelling (i : Fin 3) :
    StrictAnti (fun j : Fin 3 ↦ denseLargeTimeExponent i j) := by
  intro j₁ j₂ hj
  fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> simp at hj ⊢ <;>
    simp [denseLargeTimeExponent] <;> norm_num

/-- Mechanical braking monotonicity in Table `\ref{tab:3}` (short-time foam EPDM). -/
theorem foamShortTimeExponent_strictAnti_swelling (i : Fin 3) :
    StrictAnti (fun j : Fin 3 ↦ foamShortTimeExponent i j) := by
  intro j₁ j₂ hj
  fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> simp at hj ⊢ <;>
    simp [foamShortTimeExponent] <;> norm_num

/-- Mechanical braking monotonicity in Table `\ref{tab:4}` (large-time foam EPDM). -/
theorem foamLargeTimeExponent_strictAnti_swelling (i : Fin 3) :
    StrictAnti (fun j : Fin 3 ↦ foamLargeTimeExponent i j) := by
  intro j₁ j₂ hj
  fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> simp at hj ⊢ <;>
    simp [foamLargeTimeExponent] <;> norm_num

/-- Kinetic acceleration monotonicity in Table `\ref{tab:1}`: larger `a₀` strictly increases
the fitted exponent `γ` for every swelling law `σ` in dense EPDM. -/
theorem denseShortTimeExponent_strictMono_kinetic (j : Fin 3) :
    StrictMono (fun i : Fin 3 ↦ denseShortTimeExponent i j) := by
  intro i₁ i₂ hi
  fin_cases j <;> fin_cases i₁ <;> fin_cases i₂ <;> simp at hi ⊢ <;>
    simp [denseShortTimeExponent] <;> norm_num

/-- Kinetic acceleration monotonicity in Table `\ref{tab:3}` (short-time foam EPDM). -/
theorem foamShortTimeExponent_strictMono_kinetic (j : Fin 3) :
    StrictMono (fun i : Fin 3 ↦ foamShortTimeExponent i j) := by
  intro i₁ i₂ hi
  fin_cases j <;> fin_cases i₁ <;> fin_cases i₂ <;> simp at hi ⊢ <;>
    simp [foamShortTimeExponent] <;> norm_num

/-- Kinetic acceleration monotonicity in Table `\ref{tab:4}` (large-time foam EPDM). -/
theorem foamLargeTimeExponent_strictMono_kinetic (j : Fin 3) :
    StrictMono (fun i : Fin 3 ↦ foamLargeTimeExponent i j) := by
  intro i₁ i₂ hi
  fin_cases j <;> fin_cases i₁ <;> fin_cases i₂ <;> simp at hi ⊢ <;>
    simp [foamLargeTimeExponent] <;> norm_num

/-! ### 3. Joint Intended-Domain Non-Vacuity Witnesses -/

private lemma hasDerivAt_travelingWave_time (t x : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.exp (τ - x)) (Real.exp (t - x)) t := by
  have h := (Real.hasDerivAt_exp (t - x)).comp t ((hasDerivAt_id t).sub_const x)
  rwa [mul_one] at h

private lemma hasDerivAt_travelingWave_space (t x : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ Real.exp (t - ξ)) (-Real.exp (t - x)) x := by
  have hlin : HasDerivAt (fun ξ : ℝ ↦ t - ξ) (-1 : ℝ) x := by
    have h0 := (hasDerivAt_const x t).sub (hasDerivAt_id x)
    rwa [zero_sub] at h0
  have h := (Real.hasDerivAt_exp (t - x)).comp x hlin
  rwa [mul_neg_one] at h

private lemma hasDerivAt_neg_travelingWave_space (t x : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ -Real.exp (t - ξ)) (Real.exp (t - x)) x := by
  have h := (hasDerivAt_travelingWave_space t x).neg
  rwa [neg_neg] at h

/-- **Joint Continuous-to-Weak PDE Non-Vacuity Witness**:
for positive physical parameters `D = 1, β = 1, a₀ = exp 1, H = 1, s₀ = 1, T = 1`, positive
boundary bath concentration `b(t) = 2 exp t`, `σ(s) = 0`, and initial profile `m₀(x) = exp(-x)`,
the non-constant traveling-wave pair `m(t, x) = exp(t - x)` and strictly expanding front
`s(t) = 1 + t` (`s'(t) = 1 > 0`) jointly satisfies:
1. the dimensional moving-boundary PDE system `SolvesDimensionalModel`,
2. the non-dimensionalized moving-boundary PDE system `SolvesDimensionlessModel`
   (with `x_ref = 1`, `m_ref = 1`),
3. the fixed-domain Landau PDE system `SolvesLandauModel`, and
4. the Sobolev `H¹(0, 1)` weak formulation `SolvesWeakLandauModel`. -/
theorem exists_travelingWave_pde_solution :
    ∃ (D β a₀ H s₀ T : ℝ) (b σ m₀ : ℝ → ℝ) (m : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
      0 < D ∧ 0 < β ∧ 0 < a₀ ∧ 0 < H ∧ 0 < s₀ ∧ 0 < T ∧
      (∀ t ∈ Set.Icc 0 T, 0 < b t) ∧
      (∀ t ∈ Set.Ioo 0 T, 0 < deriv s t) ∧
      SolvesDimensionalModel D β a₀ H s₀ T b σ m₀ m s ∧
      SolvesDimensionlessModel (biotNumber β 1 D) (thieleModulus 1 D 1 a₀) H
        (s₀ / 1) (dimensionlessTime T D 1)
        (fun τ ↦ b (1 ^ 2 / D * τ) / 1) (fun η ↦ σ (1 * η) / 1)
        (fun z ↦ m₀ (1 * z) / 1)
        (rescaleConc m 1 D 1) (rescaleFront s 1 D) ∧
      SolvesLandauModel (biotNumber β 1 D) (thieleModulus 1 D 1 a₀) H
        (s₀ / 1) (dimensionlessTime T D 1)
        (fun τ ↦ b (1 ^ 2 / D * τ) / 1) (fun η ↦ σ (1 * η) / 1)
        (fun y ↦ m₀ (1 * (y * (s₀ / 1))) / 1)
        (landauPullback (rescaleConc m 1 D 1) (rescaleFront s 1 D))
        (rescaleFront s 1 D) ∧
      SolvesWeakLandauModel (biotNumber β 1 D) (thieleModulus 1 D 1 a₀) H
        (s₀ / 1) (dimensionlessTime T D 1)
        (fun τ ↦ b (1 ^ 2 / D * τ) / 1) (fun η ↦ σ (1 * η) / 1)
        (fun y ↦ m₀ (1 * (y * (s₀ / 1))) / 1)
        (landauPullback (rescaleConc m 1 D 1) (rescaleFront s 1 D))
        (rescaleFront s 1 D) := by
  let D : ℝ := 1
  let β : ℝ := 1
  let a₀ : ℝ := Real.exp 1
  let H : ℝ := 1
  let s₀ : ℝ := 1
  let T : ℝ := 1
  let b : ℝ → ℝ := fun t ↦ 2 * Real.exp t
  let σ : ℝ → ℝ := fun _ ↦ 0
  let m₀ : ℝ → ℝ := fun x ↦ Real.exp (-x)
  let m : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (t - x)
  let s : ℝ → ℝ := fun t ↦ 1 + t
  have hsPos : ∀ t ∈ Set.Icc 0 T, 0 < s t := fun t ht ↦ by simp only [s]; linarith [ht.1]
  have hsDiff : Differentiable ℝ s := by simp only [s]; fun_prop
  have hsDeriv : ∀ t : ℝ, HasDerivAt s 1 t := fun t ↦ by
    have h1 : HasDerivAt s (0 + 1 : ℝ) t := (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
    rwa [zero_add] at h1
  have hmUncurryDiff : Differentiable ℝ (Function.uncurry m) := by
    change Differentiable ℝ (fun p : ℝ × ℝ ↦ Real.exp (p.1 - p.2))
    fun_prop
  have hdx_eq : ∀ {t : ℝ}, 0 < s t →
      derivWithin (m t) (Set.Icc 0 (s t)) =
        Set.indicator (Set.Icc 0 (s t)) (fun x ↦ -Real.exp (t - x)) := by
    intro t ht
    ext x
    by_cases hx : x ∈ Set.Icc 0 (s t)
    · have hud : UniqueDiffWithinAt ℝ (Set.Icc 0 (s t)) x := uniqueDiffOn_Icc ht x hx
      rw [((hasDerivAt_travelingWave_space t x).hasDerivWithinAt).derivWithin hud,
        Set.indicator_of_mem hx]
    · rw [derivWithin_zero_of_notMem_closure (by rwa [closure_Icc]),
        Set.indicator_of_notMem hx]
  have hReg : IsMovingDomainRegular s T m := by
    refine ⟨by dsimp [s]; norm_num, hsPos, hsDiff.continuous.continuousOn, hsDiff.differentiableOn,
      hmUncurryDiff.continuous.continuousOn, fun t _ ↦ ?_, fun t ht x hx ↦ ?_⟩
    · exact Differentiable.differentiableOn
        (fun x ↦ (hasDerivAt_travelingWave_space t x).differentiableAt)
    · refine ⟨hmUncurryDiff.differentiableAt, ?_⟩
      have hnhds : Set.Icc 0 (s t) ∈ nhds x :=
        mem_nhds_iff.mpr ⟨Set.Ioo 0 (s t), Ioo_subset_Icc_self, isOpen_Ioo, hx⟩
      have hev : derivWithin (m t) (Set.Icc 0 (s t)) =ᶠ[nhds x]
          (fun ξ : ℝ ↦ -Real.exp (t - ξ)) := by
        filter_upwards [hnhds] with ξ hξ
        rw [hdx_eq (hsPos t (Ioo_subset_Icc_self ht)), Set.indicator_of_mem hξ]
      exact hev.differentiableAt_iff.mpr
        (hasDerivAt_neg_travelingWave_space t x).differentiableAt
  have hDim : SolvesDimensionalModel D β a₀ H s₀ T b σ m₀ m s := by
    refine ⟨hReg, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t x htx
      rw [mem_movingDomain_iff] at htx
      have hnhds : Set.Icc 0 (s t) ∈ nhds x :=
        mem_nhds_iff.mpr ⟨Set.Ioo 0 (s t), Ioo_subset_Icc_self, isOpen_Ioo, htx.2⟩
      have hev : derivWithin (m t) (Set.Icc 0 (s t)) =ᶠ[nhds x]
          (fun ξ : ℝ ↦ -Real.exp (t - ξ)) := by
        filter_upwards [hnhds] with ξ hξ
        rw [hdx_eq (hsPos t (Ioo_subset_Icc_self htx.1)), Set.indicator_of_mem hξ]
      have hd1 : deriv (fun τ : ℝ ↦ m τ x) t = Real.exp (t - x) :=
        (hasDerivAt_travelingWave_time t x).deriv
      have hd2 : deriv (derivWithin (m t) (Set.Icc 0 (s t))) x = Real.exp (t - x) := by
        rw [hev.deriv.eq_of_nhds, (hasDerivAt_neg_travelingWave_space t x).deriv]
      rw [hd1, hd2]
      dsimp only [D]
      ring
    · intro t ht
      have hL : 0 < s t := hsPos t (Ioo_subset_Icc_self ht)
      have hmem : (0 : ℝ) ∈ Set.Icc 0 (s t) := ⟨le_rfl, hL.le⟩
      rw [hdx_eq hL, Set.indicator_of_mem hmem]
      dsimp only [D, β, b, H, m]
      rw [sub_zero]
      ring
    · intro t ht
      have hL : 0 < s t := hsPos t (Ioo_subset_Icc_self ht)
      have hmem : s t ∈ Set.Icc 0 (s t) := ⟨hL.le, le_rfl⟩
      rw [hdx_eq hL, Set.indicator_of_mem hmem, (hsDeriv t).deriv]
      dsimp only [D, m]
      ring
    · intro t _
      rw [(hsDeriv t).deriv]
      dsimp only [a₀, m, s, σ]
      rw [show t - (1 + t) = -1 by ring, sub_zero, Real.exp_neg,
        mul_inv_cancel₀ (Real.exp_pos 1).ne']
    · intro x _
      dsimp only [m, m₀]
      rw [zero_sub]
    · simp [s, s₀]
  have hDimless : SolvesDimensionlessModel (biotNumber β 1 D) (thieleModulus 1 D 1 a₀) H
      (s₀ / 1) (dimensionlessTime T D 1)
      (fun τ ↦ b (1 ^ 2 / D * τ) / 1) (fun η ↦ σ (1 * η) / 1)
      (fun z ↦ m₀ (1 * z) / 1)
      (rescaleConc m 1 D 1) (rescaleFront s 1 D) :=
    (solvesDimensionlessModel_iff_solvesDimensionalModel
      (by norm_num : (0 : ℝ) < D) zero_lt_one zero_lt_one b σ m₀ m s).mpr hDim
  have hrf0 : rescaleFront s 1 D 0 = s₀ / 1 := by
    simp [rescaleFront_apply, s, s₀]
  have hLandau : SolvesLandauModel (biotNumber β 1 D) (thieleModulus 1 D 1 a₀) H
      (s₀ / 1) (dimensionlessTime T D 1)
      (fun τ ↦ b (1 ^ 2 / D * τ) / 1) (fun η ↦ σ (1 * η) / 1)
      (fun y ↦ m₀ (1 * (y * (s₀ / 1))) / 1)
      (landauPullback (rescaleConc m 1 D 1) (rescaleFront s 1 D))
      (rescaleFront s 1 D) := by
    have hL := (solvesLandauModel_iff_solvesDimensionlessModel
      (fun τ ↦ b (1 ^ 2 / D * τ) / 1) (fun η ↦ σ (1 * η) / 1)
      (fun z ↦ m₀ (1 * z) / 1)
      (rescaleConc m 1 D 1) (rescaleFront s 1 D)).mpr hDimless
    rwa [hrf0] at hL
  have hRegLandau : IsFixedDomainRegular (dimensionlessTime T D 1)
      (landauPullback (rescaleConc m 1 D 1) (rescaleFront s 1 D)) :=
    hLandau.2.2.2.2.1
  have hSmooth : ∀ τ ∈ Set.Ioo 0 (dimensionlessTime T D 1),
      ContDiffOn ℝ 2 (landauPullback (rescaleConc m 1 D 1) (rescaleFront s 1 D) τ)
        (Set.Icc 0 1) ∧
      ContinuousOn (fun y ↦
        deriv (fun τ' ↦ landauPullback (rescaleConc m 1 D 1) (rescaleFront s 1 D) τ' y) τ)
        (Set.Icc 0 1) := by
    intro τ _
    have hEq : landauPullback (rescaleConc m 1 D 1) (rescaleFront s 1 D) =
        fun τ' y ↦ Real.exp (τ' - y * (1 + τ')) := by
      ext τ' y
      simp [landauPullback_apply, rescaleConc_apply, rescaleFront_apply, D, m, s]
    rw [hEq]
    refine ⟨?_, ?_⟩
    · exact (by fun_prop : ContDiff ℝ 2 (fun y : ℝ ↦ Real.exp (τ - y * (1 + τ)))).contDiffOn
    · have hderiv_eq : (fun y : ℝ ↦ deriv (fun τ' ↦ Real.exp (τ' - y * (1 + τ'))) τ) =
          fun y : ℝ ↦ (1 - y) * Real.exp (τ - y * (1 + τ)) := by
        ext y
        have hlin : HasDerivAt (fun τ' : ℝ ↦ τ' - y * (1 + τ')) (1 - y) τ := by
          have h1 : HasDerivAt (fun τ' : ℝ ↦ τ' - (y + y * τ')) (1 - (0 + y * 1) : ℝ) τ :=
            (hasDerivAt_id τ).sub ((hasDerivAt_const τ y).add ((hasDerivAt_id τ).const_mul y))
          rw [show (1 - (0 + y * 1) : ℝ) = 1 - y by ring] at h1
          exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ' ↦ by ring)
        have hexp := ((Real.hasDerivAt_exp (τ - y * (1 + τ))).comp τ hlin).deriv
        exact hexp.trans (mul_comm _ _)
      rw [hderiv_eq]
      exact (by fun_prop : Continuous fun y : ℝ ↦ (1 - y) * Real.exp (τ - y * (1 + τ))).continuousOn
  have hWeak : SolvesWeakLandauModel (biotNumber β 1 D) (thieleModulus 1 D 1 a₀) H
      (s₀ / 1) (dimensionlessTime T D 1)
      (fun τ ↦ b (1 ^ 2 / D * τ) / 1) (fun η ↦ σ (1 * η) / 1)
      (fun y ↦ m₀ (1 * (y * (s₀ / 1))) / 1)
      (landauPullback (rescaleConc m 1 D 1) (rescaleFront s 1 D))
      (rescaleFront s 1 D) :=
    (solvesWeakLandauModel_iff_solvesLandauModel
      (fun τ ↦ b (1 ^ 2 / D * τ) / 1) (fun η ↦ σ (1 * η) / 1)
      (fun y ↦ m₀ (1 * (y * (s₀ / 1))) / 1)
      (landauPullback (rescaleConc m 1 D 1) (rescaleFront s 1 D))
      (rescaleFront s 1 D) hRegLandau hSmooth).mpr hLandau
  refine ⟨D, β, a₀, H, s₀, T, b, σ, m₀, m, s,
    zero_lt_one, zero_lt_one, Real.exp_pos 1, zero_lt_one, zero_lt_one, zero_lt_one, ?_, ?_,
    hDim, hDimless, hLandau, hWeak⟩
  · intro t _
    exact mul_pos two_pos (Real.exp_pos t)
  · intro t _
    rw [(hsDeriv t).deriv]
    exact zero_lt_one

/-- **Galerkin FEM & Semi-Discrete ODE Non-Vacuity Witness**:
for every mesh parameter `n : ℕ` (`N = n + 2` nodes), the spatially uniform state
`α(τ, j) = 1`, `h(τ) = 1` jointly satisfies:
1. the Galerkin finite element variational problem `SolvesGalerkinFEM`,
2. the implicit semi-discrete matrix ODE system `SolvesSemiDiscreteMatrixODE`, and
3. the explicit solved semi-discrete ODE system `SolvesSemiDiscreteExplicitODE`. -/
theorem exists_galerkinFEM_solution (n : ℕ) :
    ∃ (Bi A₀ H h₀ Tstar : ℝ) (bDim σDim : ℝ → ℝ)
      (α : ℝ → Fin (n + 2) → ℝ) (h : ℝ → ℝ),
      0 < Bi ∧ 0 < A₀ ∧ 0 < H ∧ 0 < h₀ ∧ 0 < Tstar ∧
      SolvesGalerkinFEM n Bi A₀ H h₀ Tstar bDim σDim α h ∧
      SolvesSemiDiscreteMatrixODE n Bi A₀ H h₀ Tstar bDim σDim α h ∧
      SolvesSemiDiscreteExplicitODE n Bi A₀ H h₀ Tstar bDim σDim α h := by
  let Bi : ℝ := 1
  let A₀ : ℝ := 1
  let H : ℝ := 1
  let h₀ : ℝ := 1
  let Tstar : ℝ := 1
  let bDim : ℝ → ℝ := fun _ ↦ 1
  let σDim : ℝ → ℝ := fun _ ↦ 1
  let α : ℝ → Fin (n + 2) → ℝ := fun _ _ ↦ 1
  let h : ℝ → ℝ := fun _ ↦ 1
  have hGal : SolvesGalerkinFEM n Bi A₀ H h₀ Tstar bDim σDim α h := by
    refine ⟨fun _ _ ↦ zero_lt_one, differentiableOn_const 1, fun _ _ _ ↦ differentiableAt_const 1,
      fun τ _ χ _ ↦ ?_, fun τ _ ↦ ?_, fun _ ↦ rfl, rfl⟩
    · have hdh : deriv h τ = 0 := deriv_const τ 1
      have hdt : ∀ y, deriv (fun τ' ↦ femAnsatz n α τ' y) τ = 0 := fun y ↦ by
        simp only [femAnsatz_apply, α, one_mul, deriv_const]
      have hfx : ∀ y ∈ Set.Icc (0 : ℝ) 1, femAnsatz n α τ y = 1 := fun y hy ↦ by
        rw [femAnsatz_apply]
        simp only [α, one_mul]
        exact sum_femHatBasis_eq_one n hy
      have hdy : ∀ y ∈ Set.Ioo (0 : ℝ) 1, deriv (femAnsatz n α τ) y = 0 := fun y hy ↦ by
        have hnhds : Set.Icc (0 : ℝ) 1 ∈ nhds y :=
          mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Ioo_subset_Icc_self, isOpen_Ioo, hy⟩
        have hev : femAnsatz n α τ =ᶠ[nhds y] fun _ ↦ (1 : ℝ) := by
          filter_upwards [hnhds] with y' hy'
          exact hfx y' hy'
        rw [hev.deriv.eq_of_nhds, deriv_const y 1]
      have hI1 : (∫ y in (0 : ℝ)..1, deriv (fun τ' ↦ femAnsatz n α τ' y) τ * χ y) = 0 := by
        rw [intervalIntegral.integral_congr (a := (0 : ℝ)) (b := 1) fun y _ ↦ by
          rw [hdt y, zero_mul]]
        exact intervalIntegral.integral_zero
      have hI2 : (∫ y in (0 : ℝ)..1, y * deriv (femAnsatz n α τ) y * χ y) = 0 := by
        rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        exact (MeasureTheory.integral_congr_ae (by
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with y hy
          exact show y * deriv (femAnsatz n α τ) y * χ y = (0 : ℝ) by
            rw [hdy y hy, mul_zero, zero_mul])).trans
          (MeasureTheory.integral_zero (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (G := ℝ))
      have hI3 : (∫ y in (0 : ℝ)..1, deriv (femAnsatz n α τ) y * deriv χ y) = 0 := by
        rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        exact (MeasureTheory.integral_congr_ae (by
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with y hy
          exact show deriv (femAnsatz n α τ) y * deriv χ y = (0 : ℝ) by
            rw [hdy y hy, zero_mul])).trans
          (MeasureTheory.integral_zero (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (G := ℝ))
      rw [hI1, hI2, hI3, hdh]
      have h0 : femAnsatz n α τ 0 = 1 := hfx 0 ⟨le_rfl, zero_le_one⟩
      rw [h0]
      dsimp only [Bi, bDim, H]
      ring
    · rw [deriv_const τ 1]
      simp [A₀, α, σDim]
  exact ⟨Bi, A₀, H, h₀, Tstar, bDim, σDim, α, h,
    zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
    hGal,
    (solvesGalerkinFEM_iff_matrixODE bDim σDim α h).mp hGal,
    (solvesGalerkinFEM_iff_explicitODE bDim σDim α h).mp hGal⟩

/-! ### 4. Large-Time Power-Law Conjecture (`\eqref{conjecture}`, Section 7) -/

/-- Large-time two-sided power-law estimate `\eqref{conjecture}` from Section 7:
there exist positive constants `c₁, c₂ > 0` and a threshold time `T₀ > 0` such that
`c₁ t^γ ≤ s(t) ≤ c₂ t^γ` for all `t ≥ T₀`. -/
def HasLargeTimePowerLawBounds (s : ℝ → ℝ) (γ : ℝ) : Prop :=
  ∃ c₁ c₂ T₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < T₀ ∧
    ∀ t : ℝ, T₀ ≤ t → c₁ * t ^ γ ≤ s t ∧ s t ≤ c₂ * t ^ γ

/-- Definitional expansion of `HasLargeTimePowerLawBounds`. -/
theorem hasLargeTimePowerLawBounds_def (s : ℝ → ℝ) (γ : ℝ) :
    HasLargeTimePowerLawBounds s γ =
      (∃ c₁ c₂ T₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < T₀ ∧
        ∀ t : ℝ, T₀ ≤ t → c₁ * t ^ γ ≤ s t ∧ s t ≤ c₂ * t ^ γ) :=
  rfl

/-- An exact power-law front `s(t) = c t^γ` (`c > 0`) satisfies `HasLargeTimePowerLawBounds`. -/
theorem hasLargeTimePowerLawBounds_rpow {c γ : ℝ} (hc : 0 < c) :
    HasLargeTimePowerLawBounds (fun t : ℝ ↦ c * t ^ γ) γ :=
  ⟨c, c, 1, hc, hc, zero_lt_one, fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩

/-- Any moving boundary satisfying `HasLargeTimePowerLawBounds s γ` with `γ > 0` penetrates
unboundedly deep (`s(t) → ∞` as `t → ∞`). -/
theorem tendsto_atTop_of_hasLargeTimePowerLawBounds {s : ℝ → ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hs : HasLargeTimePowerLawBounds s γ) :
    Tendsto s atTop atTop := by
  obtain ⟨c₁, _, T₀, hc₁, _, _, hbound⟩ := hs
  have hpow : Tendsto (fun t : ℝ ↦ c₁ * t ^ γ) atTop atTop :=
    (tendsto_rpow_atTop hγ).const_mul_atTop hc₁
  exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨T₀, fun t ht ↦ (hbound t ht).1⟩) hpow

/-- **Section 7 Open Conjecture (`\eqref{conjecture}`)** of Nepal et al. (`arXiv:2012.07591v1`):
under positive physical parameters `(D, β, a₀, H, s₀)`, positive constant boundary bath
concentration `b(t) = bConst > 0`, vanishing mechanical resistance `σ ≡ 0` (the non-saturating
one-phase kinetic Stefan regime of `template.tex:313, 955`), and non-negative initial
diffusant profile `m₀`, if `(m, s)` solves the moving-boundary diffusion model globally
(on `[0, T]` for every `T > 0`), then there exist an exponent `γ > 0` and constants
`c₁, c₂ > 0` such that `c₁ t^γ ≤ s(t) ≤ c₂ t^γ` for all sufficiently large `t`. -/
def AsymptoticPenetrationConjecture : Prop :=
  ∀ (D β a₀ H s₀ bConst : ℝ) (m₀ : ℝ → ℝ) (m : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
    0 < D → 0 < β → 0 < a₀ → 0 < H → 0 < s₀ → 0 < bConst →
    (∀ x ∈ Set.Icc 0 s₀, 0 ≤ m₀ x) →
    (∀ T : ℝ, 0 < T →
      SolvesDimensionalModel D β a₀ H s₀ T (fun _ ↦ bConst) (fun _ ↦ 0) m₀ m s) →
    ∃ γ : ℝ, 0 < γ ∧ HasLargeTimePowerLawBounds s γ

/-- Definitional expansion of `AsymptoticPenetrationConjecture`. -/
theorem asymptoticPenetrationConjecture_def :
    AsymptoticPenetrationConjecture =
      (∀ (D β a₀ H s₀ bConst : ℝ) (m₀ : ℝ → ℝ) (m : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
        0 < D → 0 < β → 0 < a₀ → 0 < H → 0 < s₀ → 0 < bConst →
        (∀ x ∈ Set.Icc 0 s₀, 0 ≤ m₀ x) →
        (∀ T : ℝ, 0 < T →
          SolvesDimensionalModel D β a₀ H s₀ T (fun _ ↦ bConst) (fun _ ↦ 0) m₀ m s) →
        ∃ γ : ℝ, 0 < γ ∧ HasLargeTimePowerLawBounds s γ) :=
  rfl

/-- Under `AsymptoticPenetrationConjecture`, any global moving front `s(t)` satisfies
`s(t) → ∞` as `t → ∞`. -/
theorem AsymptoticPenetrationConjecture.tendsto_front_atTop
    (hConj : AsymptoticPenetrationConjecture)
    {D β a₀ H s₀ bConst : ℝ} {m₀ : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hD : 0 < D) (hβ : 0 < β) (ha₀ : 0 < a₀) (hH : 0 < H) (hs₀ : 0 < s₀)
    (hb : 0 < bConst) (hm₀ : ∀ x ∈ Set.Icc 0 s₀, 0 ≤ m₀ x)
    (hGlobal : ∀ T : ℝ, 0 < T →
      SolvesDimensionalModel D β a₀ H s₀ T (fun _ ↦ bConst) (fun _ ↦ 0) m₀ m s) :
    Tendsto s atTop atTop := by
  obtain ⟨γ, hγ, hbound⟩ := hConj D β a₀ H s₀ bConst m₀ m s hD hβ ha₀ hH hs₀ hb hm₀ hGlobal
  exact tendsto_atTop_of_hasLargeTimePowerLawBounds hγ hbound

end Papers.arxiv_2012_07591
end
