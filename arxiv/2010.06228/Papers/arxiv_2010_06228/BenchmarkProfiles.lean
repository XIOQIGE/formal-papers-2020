module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houwang Tu, Yongxian Wang, Qiang Lan, Wei
   Liu, Wenbin Xiao, Shuqing Ma, "A Chebyshev-Tau spectral method for normal modes of underwater
   sound propagation with a layered marine environment", arXiv:2010.06228 (v1),
   https://arxiv.org/abs/2010.06228, DOI: https://doi.org/10.1016/j.jsv.2020.115784. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2010_06228.SchurReduction
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Analytical Test Profiles and Two-Layer Benchmark Waveguide Instantiations

This module formalizes the analytical acoustic profiles and benchmark waveguide environments of
Section 4 of Tu et al. (`arXiv:2010.06228v1`, Eqs. (41)-(46) and Table 1), together with joint
non-vacuity instantiations of the boundary/interface equivalence and Schur-complement boundary
elimination theorems proved in earlier modules.

## Main declarations

* `Papers.arxiv_2010_06228.pseudolinearSoundSpeed`: $c_1(z) = 1/\sqrt{a z + b}$ (`Eq. (41)`).
* `Papers.arxiv_2010_06228.linearBottomSoundSpeed`: $c_3(z) = 0.4 z + 1950$ (`Eq. (42)`).
* `Papers.arxiv_2010_06228.exponentialBottomSoundSpeed`:
  $c_4(z) = 2000 - 50 \exp(-(z - 100)/10)$ (`Eq. (43)`).
* `Papers.arxiv_2010_06228.segmentedWaterSoundSpeed`: piecewise-linear segmented profile
  $c_5(z)$ (`Eq. (44)`) together with continuity across $[0, 200]$ and slope-discontinuity /
  non-differentiability proofs at the thermocline corners $z = 20$ and $z = 30$.
* `Papers.arxiv_2010_06228.sedimentLinearSoundSpeed`: $c_6(z) = 0.5 z + 1500$ (`Eq. (45)`).
* `Papers.arxiv_2010_06228.linearAttenuationProfile`: $\alpha_1(z) = 0.0001875 z + 0.0125$
  (`Eq. (46)`).
* `Papers.arxiv_2010_06228.example1Env`, `Papers.arxiv_2010_06228.example2Env`,
  `Papers.arxiv_2010_06228.example3Env`, `Papers.arxiv_2010_06228.example4Env`,
  `Papers.arxiv_2010_06228.example5Env`, `Papers.arxiv_2010_06228.example6Env`,
  `Papers.arxiv_2010_06228.example7Env`: exact `LayeredEnvironment` instantiations of
  Examples 1-7 from `Table 1` (with `example3Env` and `example4Env` parameterized by the
  empirical surface-duct function `cw : ℝ → ℝ` plotted in Fig. 2(b)).
* `Papers.arxiv_2010_06228.example1Env_interface_continuity` and
  `Papers.arxiv_2010_06228.example6_boundaryBlock_isUnit_and_schurReduction`: joint domain
  instantiations verifying non-vacuity of the main theorems (`det ≠ 0`, Schur-complement reduction,
  and physical/spectral boundary equivalence) on realistic two-layer waveguides.

## Source correspondence

`main.tex` (`arXiv:2010.06228v1`, Section 4):
* Pseudolinear profile (`Eq. (41)`): `pseudolinearSoundSpeed`.
* Linear bottom profile (`Eq. (42)`): `linearBottomSoundSpeed`.
* Exponential bottom profile (`Eq. (43)`): `exponentialBottomSoundSpeed`.
* Segmented water profile (`Eq. (44)`): `segmentedWaterSoundSpeed`,
  `segmentedWaterSoundSpeed_continuous`, `segmentedWaterSoundSpeed_not_differentiableAt_20`,
  `segmentedWaterSoundSpeed_not_differentiableAt_30`.
* Sediment linear profile (`Eq. (45)`): `sedimentLinearSoundSpeed`.
* Bottom attenuation profile (`Eq. (46)`): `linearAttenuationProfile`.
* Test examples (`Table 1`): `example1Env` through `example7Env` (with `example3Env`,
  `example4Env` parameterized over `cw` for the empirical curve $c_2(z)$ in Fig. 2(b)).

## Formalization notes

* `main.tex` line 443 prints the units of $b$ in Eq. `(41)` as $\mathrm{s}^2/\mathrm{m}^3$ rather
  than $\mathrm{s}^2/\mathrm{m}^2$, without affecting the real numerical formula
  $c_1(z) = (5.94\times 10^{-10} z + 4.16\times 10^{-7})^{-1/2}$.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2010_06228

open Polynomial.Chebyshev
open PaperLib.Polynomial.Chebyshev

/-! ### Section 1: Analytical Acoustic Profiles (`Eqs. (41)-(46)`) -/

/-- Pseudolinear water-column sound speed profile $c_1(z) = 1 / \sqrt{a z + b}$ with
$a = 5.94 \times 10^{-10}$ and $b = 4.16 \times 10^{-7}$ (`Eq. (41)`). -/
noncomputable def pseudolinearSoundSpeed (z : ℝ) : ℝ :=
  (Real.sqrt ((5.94e-10 : ℝ) * z + 4.16e-7))⁻¹

theorem pseudolinearSoundSpeed_def (z : ℝ) :
    pseudolinearSoundSpeed z = (Real.sqrt ((5.94e-10 : ℝ) * z + 4.16e-7))⁻¹ := by
  rfl

/-- Positivity of $c_1(z)$ on $z \ge 0$ (`Eq. (41)`). -/
theorem pseudolinearSoundSpeed_pos {z : ℝ} (hz : 0 ≤ z) : 0 < pseudolinearSoundSpeed z := by
  rw [pseudolinearSoundSpeed_def]
  have hrad : 0 < (5.94e-10 : ℝ) * z + 4.16e-7 := by positivity
  exact inv_pos.mpr (Real.sqrt_pos.mpr hrad)

/-- Monotonic decrease of $c_1(z)$ with depth on $0 \le z_1 < z_2$ (`Fig. 2(a)`). -/
theorem pseudolinearSoundSpeed_strictAntiOn :
    StrictAntiOn pseudolinearSoundSpeed (Set.Ici (0 : ℝ)) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  rw [pseudolinearSoundSpeed_def, pseudolinearSoundSpeed_def]
  have h1 : 0 < (5.94e-10 : ℝ) * z₁ + 4.16e-7 := by
    have : 0 ≤ z₁ := hz₁
    positivity
  have hrad : (5.94e-10 : ℝ) * z₁ + 4.16e-7 < (5.94e-10 : ℝ) * z₂ + 4.16e-7 := by linarith
  have hsqrt : Real.sqrt ((5.94e-10 : ℝ) * z₁ + 4.16e-7) <
      Real.sqrt ((5.94e-10 : ℝ) * z₂ + 4.16e-7) := Real.sqrt_lt_sqrt h1.le hrad
  exact inv_strictAnti₀ (Real.sqrt_pos.mpr h1) hsqrt

/-- Linearly increasing bottom sound speed profile $c_3(z) = 0.4 z + 1950$ (`Eq. (42)`). -/
def linearBottomSoundSpeed (z : ℝ) : ℝ :=
  (0.4 : ℝ) * z + 1950

theorem linearBottomSoundSpeed_def (z : ℝ) :
    linearBottomSoundSpeed z = (0.4 : ℝ) * z + 1950 := by
  rfl

theorem linearBottomSoundSpeed_pos {z : ℝ} (hz : 0 ≤ z) : 0 < linearBottomSoundSpeed z := by
  rw [linearBottomSoundSpeed_def]
  linarith

/-- Exponentially increasing bottom sound speed profile
$c_4(z) = 2000 - 50 \exp(-(z - 100)/10)$ (`Eq. (43)`). -/
noncomputable def exponentialBottomSoundSpeed (z : ℝ) : ℝ :=
  2000 - 50 * Real.exp (-((z - 100) / 10))

theorem exponentialBottomSoundSpeed_def (z : ℝ) :
    exponentialBottomSoundSpeed z = 2000 - 50 * Real.exp (-((z - 100) / 10)) := by
  rfl

@[simp]
theorem exponentialBottomSoundSpeed_at_100 : exponentialBottomSoundSpeed 100 = 1950 := by
  simp only [exponentialBottomSoundSpeed]
  norm_num

theorem exponentialBottomSoundSpeed_pos {z : ℝ} (hz : 100 ≤ z) :
    0 < exponentialBottomSoundSpeed z := by
  rw [exponentialBottomSoundSpeed_def]
  have hle : -((z - 100) / 10) ≤ 0 := by linarith
  have hexp : Real.exp (-((z - 100) / 10)) ≤ 1 := Real.exp_le_one_iff.mpr hle
  linarith

theorem exponentialBottomSoundSpeed_lt_2000 (z : ℝ) : exponentialBottomSoundSpeed z < 2000 := by
  rw [exponentialBottomSoundSpeed_def]
  have hexp : 0 < Real.exp (-((z - 100) / 10)) := Real.exp_pos _
  linarith

/-- Segmented water-column sound speed profile $c_5(z)$ (`Eq. (44)`): $1520$ on $[0, 20]$,
$1600 - 4z$ on $[20, 30]$, and $1480$ on $[30, \infty)$ (representing $z \in [30, 200]$). -/
noncomputable def segmentedWaterSoundSpeed (z : ℝ) : ℝ :=
  if z ≤ 20 then 1520 else if z ≤ 30 then 1600 - 4 * z else 1480

theorem segmentedWaterSoundSpeed_of_le_20 {z : ℝ} (hz : z ≤ 20) :
    segmentedWaterSoundSpeed z = 1520 := by
  simp [segmentedWaterSoundSpeed, hz]

theorem segmentedWaterSoundSpeed_of_mem_20_30 {z : ℝ} (hz1 : 20 ≤ z) (hz2 : z ≤ 30) :
    segmentedWaterSoundSpeed z = 1600 - 4 * z := by
  rw [segmentedWaterSoundSpeed]
  by_cases h20 : z ≤ 20
  · have hz20 : z = 20 := le_antisymm h20 hz1
    subst hz20
    norm_num
  · simp [h20, hz2]

theorem segmentedWaterSoundSpeed_of_ge_30 {z : ℝ} (hz : 30 ≤ z) :
    segmentedWaterSoundSpeed z = 1480 := by
  rw [segmentedWaterSoundSpeed]
  have h20 : ¬ z ≤ 20 := by linarith
  by_cases h30 : z ≤ 30
  · have hz30 : z = 30 := le_antisymm h30 hz
    subst hz30
    norm_num
  · simp [h20, h30]

theorem segmentedWaterSoundSpeed_pos (z : ℝ) : 0 < segmentedWaterSoundSpeed z := by
  rw [segmentedWaterSoundSpeed]
  split_ifs <;> linarith

/-- Continuity of the piecewise-linear profile $c_5(z)$ on all of $\mathbb{R}$ (`Eq. (44)`). -/
theorem segmentedWaterSoundSpeed_continuous : Continuous segmentedWaterSoundSpeed := by
  have hmin :
      segmentedWaterSoundSpeed =
        fun z : ℝ ↦ max 1480 (min 1520 (1600 - 4 * z)) := by
    ext z
    rw [segmentedWaterSoundSpeed]
    by_cases h20 : z ≤ 20
    · simp only [h20, ↓reduceIte]
      have hm : min (1520 : ℝ) (1600 - 4 * z) = 1520 := min_eq_left (by linarith)
      rw [hm, max_eq_right (by norm_num)]
    · simp only [h20, ↓reduceIte]
      by_cases h30 : z ≤ 30
      · simp only [h30, ↓reduceIte]
        have hm : min (1520 : ℝ) (1600 - 4 * z) = 1600 - 4 * z := min_eq_right (by linarith)
        rw [hm, max_eq_right (by linarith)]
      · simp only [h30, ↓reduceIte]
        have hm : min (1520 : ℝ) (1600 - 4 * z) = 1600 - 4 * z := min_eq_right (by linarith)
        rw [hm, max_eq_left (by linarith)]
  rw [hmin]
  fun_prop

/-- Corner non-differentiability of $c_5(z)$ at $z = 20$ (slope jumps from $0$ to $-4$, matching
Section 4's note on discontinuous derivatives in Example 7). -/
theorem segmentedWaterSoundSpeed_not_differentiableAt_20 :
    ¬ DifferentiableAt ℝ segmentedWaterSoundSpeed 20 := by
  intro hdiff
  have h1 : HasDerivWithinAt segmentedWaterSoundSpeed 0 (Set.Iic (20 : ℝ)) 20 := by
    refine (hasDerivAt_const (20 : ℝ) (1520 : ℝ)).hasDerivWithinAt.congr ?_
      (segmentedWaterSoundSpeed_of_le_20 (by norm_num))
    intro z hz
    exact segmentedWaterSoundSpeed_of_le_20 hz
  have h2 : HasDerivWithinAt segmentedWaterSoundSpeed (-4) (Set.Ici (20 : ℝ)) 20 := by
    have hm : HasDerivAt (fun z : ℝ ↦ 4 * z) 4 20 := by
      simpa using (hasDerivAt_id (20 : ℝ)).const_mul (4 : ℝ)
    have haff : HasDerivAt (fun z : ℝ ↦ 1600 - 4 * z) (-4) 20 := by
      simpa using hm.const_sub (1600 : ℝ)
    refine haff.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · rw [Filter.EventuallyEq, Filter.eventually_iff_exists_mem]
      refine ⟨Set.Ico (20 : ℝ) 30, ?_, ?_⟩
      · exact Ico_mem_nhdsGE (by norm_num)
      · intro z hz
        exact segmentedWaterSoundSpeed_of_mem_20_30 hz.1 hz.2.le
    · exact segmentedWaterSoundSpeed_of_mem_20_30 (by norm_num) (by norm_num)
  have hL0 : deriv segmentedWaterSoundSpeed 20 = 0 :=
    (uniqueDiffWithinAt_Iic (20 : ℝ)).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt h1
  have hL4 : deriv segmentedWaterSoundSpeed 20 = -4 :=
    (uniqueDiffWithinAt_Ici (20 : ℝ)).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt h2
  linarith

/-- Corner non-differentiability of $c_5(z)$ at $z = 30$ (slope jumps from $-4$ to $0$, matching
Section 4's note on discontinuous derivatives in Example 7). -/
theorem segmentedWaterSoundSpeed_not_differentiableAt_30 :
    ¬ DifferentiableAt ℝ segmentedWaterSoundSpeed 30 := by
  intro hdiff
  have h1 : HasDerivWithinAt segmentedWaterSoundSpeed (-4) (Set.Iic (30 : ℝ)) 30 := by
    have hm : HasDerivAt (fun z : ℝ ↦ 4 * z) 4 30 := by
      simpa using (hasDerivAt_id (30 : ℝ)).const_mul (4 : ℝ)
    have haff : HasDerivAt (fun z : ℝ ↦ 1600 - 4 * z) (-4) 30 := by
      simpa using hm.const_sub (1600 : ℝ)
    refine haff.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · rw [Filter.EventuallyEq, Filter.eventually_iff_exists_mem]
      refine ⟨Set.Ioc (20 : ℝ) 30, ?_, ?_⟩
      · exact Ioc_mem_nhdsLE (by norm_num)
      · intro z hz
        exact segmentedWaterSoundSpeed_of_mem_20_30 hz.1.le hz.2
    · exact segmentedWaterSoundSpeed_of_mem_20_30 (by norm_num) (by norm_num)
  have h2 : HasDerivWithinAt segmentedWaterSoundSpeed 0 (Set.Ici (30 : ℝ)) 30 := by
    refine (hasDerivAt_const (30 : ℝ) (1480 : ℝ)).hasDerivWithinAt.congr ?_
      (segmentedWaterSoundSpeed_of_ge_30 (by norm_num))
    intro z hz
    exact segmentedWaterSoundSpeed_of_ge_30 hz
  have hL4 : deriv segmentedWaterSoundSpeed 30 = -4 :=
    (uniqueDiffWithinAt_Iic (30 : ℝ)).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt h1
  have hL0 : deriv segmentedWaterSoundSpeed 30 = 0 :=
    (uniqueDiffWithinAt_Ici (30 : ℝ)).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt h2
  linarith

/-- Linearly increasing sediment sound speed profile $c_6(z) = 0.5 z + 1500$ (`Eq. (45)`). -/
def sedimentLinearSoundSpeed (z : ℝ) : ℝ :=
  (0.5 : ℝ) * z + 1500

theorem sedimentLinearSoundSpeed_def (z : ℝ) :
    sedimentLinearSoundSpeed z = (0.5 : ℝ) * z + 1500 := by
  rfl

theorem sedimentLinearSoundSpeed_pos {z : ℝ} (hz : 0 ≤ z) : 0 < sedimentLinearSoundSpeed z := by
  rw [sedimentLinearSoundSpeed_def]
  linarith

/-- Linearly increasing bottom attenuation profile $\alpha_1(z) = 0.0001875 z + 0.0125$
(`Eq. (46)`). -/
def linearAttenuationProfile (z : ℝ) : ℝ :=
  (0.0001875 : ℝ) * z + 0.0125

theorem linearAttenuationProfile_def (z : ℝ) :
    linearAttenuationProfile z = (0.0001875 : ℝ) * z + 0.0125 := by
  rfl

theorem linearAttenuationProfile_pos {z : ℝ} (hz : 0 ≤ z) : 0 < linearAttenuationProfile z := by
  rw [linearAttenuationProfile_def]
  linarith

/-! ### Section 2: Benchmark Two-Layer Waveguide Environments (`Table 1`) -/

/-- Example 1 of `Table 1`: single-layer pseudolinear waveguide split at $h = 50$ with
$H = 100$, $\rho_w = \rho_b = 1.0$, $\alpha_w = \alpha_b = 0.0$, $c_w = c_b = c_1$, and rigid bottom
(`Eq. (7)`). -/
noncomputable def example1Env : LayeredEnvironment where
  h := 50
  H := 100
  hh := by norm_num
  hH := by norm_num
  cw := pseudolinearSoundSpeed
  cb := pseudolinearSoundSpeed
  ρw := fun _ ↦ 1.0
  ρb := fun _ ↦ 1.0
  αw := fun _ ↦ 0.0
  αb := fun _ ↦ 0.0

/-- Example 2 of `Table 1`: Pekeris-type two-layer waveguide with constant profiles
($\rho_w = 1.0, c_w = 1500, \alpha_w = 0, h = 50, \rho_b = 1.5, c_b = 1800, \alpha_b = 1.5,
H = 100$, free bottom `Eq. (6)`). -/
noncomputable def example2Env : LayeredEnvironment where
  h := 50
  H := 100
  hh := by norm_num
  hH := by norm_num
  cw := fun _ ↦ 1500
  cb := fun _ ↦ 1800
  ρw := fun _ ↦ 1.0
  ρb := fun _ ↦ 1.5
  αw := fun _ ↦ 0.0
  αb := fun _ ↦ 1.5

/-- Example 3 of `Table 1`: surface-duct water profile `cw` (representing the empirical curve
$c_2(z)$ in Fig. 2(b)), linear bottom speed $c_3$, lossless bottom ($\alpha_b = 0$), $h = 100$,
$H = 150$, $\rho_w = 1.0$, $\rho_b = 2.0$, free bottom `Eq. (6)`. -/
noncomputable def example3Env (cw : ℝ → ℝ) : LayeredEnvironment where
  h := 100
  H := 150
  hh := by norm_num
  hH := by norm_num
  cw := cw
  cb := linearBottomSoundSpeed
  ρw := fun _ ↦ 1.0
  ρb := fun _ ↦ 2.0
  αw := fun _ ↦ 0.0
  αb := fun _ ↦ 0.0

/-- Example 4 of `Table 1`: attenuated variant of Example 3 with $\alpha_b = 0.5$ and
$\alpha_w = 0.0$. -/
noncomputable def example4Env (cw : ℝ → ℝ) : LayeredEnvironment where
  h := 100
  H := 150
  hh := by norm_num
  hH := by norm_num
  cw := cw
  cb := linearBottomSoundSpeed
  ρw := fun _ ↦ 1.0
  ρb := fun _ ↦ 2.0
  αw := fun _ ↦ 0.0
  αb := fun _ ↦ 0.5

/-- Example 5 of `Table 1`: pseudolinear water $c_1$, exponential bottom $c_4$,
$\alpha_b = 0.5$, $h = 100$, $H = 200$, $\rho_w = 1.0$, $\rho_b = 2.0$, rigid bottom `Eq. (7)`. -/
noncomputable def example5Env : LayeredEnvironment where
  h := 100
  H := 200
  hh := by norm_num
  hH := by norm_num
  cw := pseudolinearSoundSpeed
  cb := exponentialBottomSoundSpeed
  ρw := fun _ ↦ 1.0
  ρb := fun _ ↦ 2.0
  αw := fun _ ↦ 0.0
  αb := fun _ ↦ 0.5

/-- Example 6 of `Table 1`: identical to Example 5 except with a perfectly free bottom `Eq. (6)`. -/
noncomputable def example6Env : LayeredEnvironment where
  h := 100
  H := 200
  hh := by norm_num
  hH := by norm_num
  cw := pseudolinearSoundSpeed
  cb := exponentialBottomSoundSpeed
  ρw := fun _ ↦ 1.0
  ρb := fun _ ↦ 2.0
  αw := fun _ ↦ 0.0
  αb := fun _ ↦ 0.5

/-- Example 7 of `Table 1`: segmented water sound speed $c_5$, linear sediment speed $c_6$,
linear attenuation $\alpha_1$, $h = 200$, $H = 1000$, $\rho_w = 1.0$, $\rho_b = 1.5$, free bottom
`Eq. (6)`. -/
noncomputable def example7Env : LayeredEnvironment where
  h := 200
  H := 1000
  hh := by norm_num
  hH := by norm_num
  cw := segmentedWaterSoundSpeed
  cb := sedimentLinearSoundSpeed
  ρw := fun _ ↦ 1.0
  ρb := fun _ ↦ 1.5
  αw := fun _ ↦ 0.0
  αb := linearAttenuationProfile

/-! ### Section 3: Joint Non-Vacuity & Theorem Instantiations on Table 1 Waveguides -/

/-- Sound speed and density continuity across the artificial domain-decomposition interface
$z = 50$ in `example1Env` (`Section 4.1`). -/
theorem example1Env_interface_continuity (z : ℝ) :
    example1Env.soundSpeed z = pseudolinearSoundSpeed z ∧
      example1Env.density z = 1.0 ∧
      example1Env.attenuation z = 0.0 := by
  by_cases hz : z ≤ example1Env.h
  · refine ⟨example1Env.soundSpeed_of_le hz, example1Env.density_of_le hz,
      example1Env.attenuation_of_le hz⟩
  · have hzgt : example1Env.h < z := lt_of_not_ge hz
    refine ⟨example1Env.soundSpeed_of_gt hzgt, example1Env.density_of_gt hzgt,
      example1Env.attenuation_of_gt hzgt⟩

/-- Interface density jump and joint non-vacuity of the boundary/interface spectral equivalence,
nonsingularity of $\mathbf{L}_{22}$, and Schur-complement reduction (`Eqs. (38)-(40)`) on
`example6Env` (and similarly any Table 1 benchmark with $N \ge 2$). -/
theorem example6_boundaryBlock_isUnit_and_schurReduction {N : ℕ} (hN : 2 ≤ N)
    (bc : BottomBoundaryCondition) (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (ψ₁ : TwoLayerInteriorIndex N → ℂ) (ψ₂ : TauBoundaryEqIndex → ℂ) (μ : ℂ) :
    let pRow := rowPCorrected N example6Env.h (example6Env.ρw example6Env.h)
    let qRow := rowQCorrected N example6Env.h example6Env.H (example6Env.ρb example6Env.h)
    IsUnit (tauBlockL22Sq hN bc pRow qRow).det ∧
      (∀ [Invertible (tauBlockL22Sq hN bc pRow qRow)],
        (tauBlockL11 hN A B *ᵥ ψ₁ + tauBlockL12Sq hN A B *ᵥ ψ₂ = μ • ψ₁ ∧
          tauBlockL21 hN bc pRow qRow *ᵥ ψ₁ + tauBlockL22Sq hN bc pRow qRow *ᵥ ψ₂ = 0) ↔
        (ψ₂ = -(⅟(tauBlockL22Sq hN bc pRow qRow) *ᵥ (tauBlockL21 hN bc pRow qRow *ᵥ ψ₁)) ∧
          schurReducedOperator hN bc A B pRow qRow *ᵥ ψ₁ = μ • ψ₁)) := by
  dsimp only
  let pRow := rowPCorrected N example6Env.h (example6Env.ρw example6Env.h)
  let qRow := rowQCorrected N example6Env.h example6Env.H (example6Env.ρb example6Env.h)
  have hcw : (0 : ℝ) < (example6Env.h * example6Env.ρw example6Env.h)⁻¹ := by
    simp only [example6Env]
    norm_num
  have hcb : (0 : ℝ) < ((example6Env.H - example6Env.h) * example6Env.ρb example6Env.h)⁻¹ := by
    simp only [example6Env]
    norm_num
  have hp :
      pRow =
        (((example6Env.h * example6Env.ρw example6Env.h)⁻¹ : ℝ) : ℂ) •
          (rowS N ᵥ* chebyshevDiffMatrix ℂ N) :=
    rowPCorrected_def N example6Env.h (example6Env.ρw example6Env.h)
  have hq :
      qRow =
        ((((example6Env.H - example6Env.h) * example6Env.ρb example6Env.h)⁻¹ : ℝ) : ℂ) •
          (rowT N ᵥ* chebyshevDiffMatrix ℂ N) :=
    rowQCorrected_def N example6Env.h example6Env.H (example6Env.ρb example6Env.h)
  refine ⟨?_, ?_⟩
  · change IsUnit (tauBlockL22Sq hN bc pRow qRow).det
    rw [hp, hq]
    exact tauBlockL22_det_ne_zero hN bc hcw hcb
  · intro _
    exact schurComplementReduction_iff hN bc A B pRow qRow ψ₁ ψ₂ μ

/-- Non-degenerate concrete instantiation of `boundary_interface_conditions_iff_spectral` on
`example2Env` (free bottom, $h = 50, H = 100, \rho_w = 1.0, \rho_b = 1.5$), confirming joint
inhabitability and exact agreement between physical and spectral interface rows (`H = 2h`). -/
theorem example2_physical_spectral_bc_iff (N : ℕ) (ψwCoeff ψbCoeff : Fin (N + 1) → ℂ) :
    let ψw : ℝ → ℂ := fun z ↦
      ∑ k : Fin (N + 1), ψwCoeff k * (T ℂ k.1).eval (waterToChebyshev example2Env.h z : ℂ)
    let ψb : ℝ → ℂ := fun z ↦
      ∑ k : Fin (N + 1), ψbCoeff k * (T ℂ k.1).eval
        (bottomToChebyshev example2Env.h example2Env.H z : ℂ)
    (ψw 0 = 0 ∧ ψb example2Env.H = 0 ∧ ψw example2Env.h = ψb example2Env.h ∧
      ((example2Env.ρw example2Env.h : ℂ)⁻¹) * deriv ψw example2Env.h =
        ((example2Env.ρb example2Env.h : ℂ)⁻¹) * deriv ψb example2Env.h) ↔
    (rowT N ⬝ᵥ ψwCoeff = 0 ∧ rowS N ⬝ᵥ ψbCoeff = 0 ∧
      rowS N ⬝ᵥ ψwCoeff - rowT N ⬝ᵥ ψbCoeff = 0 ∧
      rowPCorrected N example2Env.h (example2Env.ρw example2Env.h) ⬝ᵥ ψwCoeff -
        rowQCorrected N example2Env.h example2Env.H (example2Env.ρb example2Env.h) ⬝ᵥ
          ψbCoeff = 0) := by
  have hρwh : example2Env.ρw example2Env.h ≠ 0 := by
    simp only [example2Env]
    norm_num
  have hρbh : example2Env.ρb example2Env.h ≠ 0 := by
    simp only [example2Env]
    norm_num
  simpa using boundary_interface_conditions_iff_spectral example2Env .free N ψwCoeff ψbCoeff
    hρwh hρbh

end Papers.arxiv_2010_06228

end
