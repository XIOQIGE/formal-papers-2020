module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calin Iulian Martin, Ronald Quirchmayr, "A
   steady stratified purely azimuthal flow representing the Antarctic Circumpolar Current",
   arXiv:2010.09389 (v1), https://arxiv.org/abs/2010.09389, DOI:
   https://doi.org/10.1007/s00605-019-01332. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Papers.arxiv_2010_09389.Model

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit Solution of the Stratified Azimuthal ACC Model

Formalizes Theorem 3.1 of Martin and Quirchmayr, establishing both uniqueness (derivation of the
closed-form azimuthal velocity $u(y, z)$, pressure $P(y, z)$, and recovered meridional forcing
$F(y, z)$ from the governing equations and boundary conditions) and existence (verification that
the explicit formulas define a $C^2$ solution on $\mathcal{D} = \mathbb{R}^2 \times [-d, 0]$).

## Main declarations

- `Papers.arxiv_2010_09389.grad_partialX_P_eq_zero` and
  `Papers.arxiv_2010_09389.partialX_P_eq_zero`: vanishing of $\nabla P_x = 0$
  (equation (3.3)) and $P_x = 0$ throughout $\mathcal{D}$.
- `Papers.arxiv_2010_09389.viscous_stress_eq_surface_stress`: constancy of $\nu(z) u_z(y, z) =
  \tau_0 / \rho(y, 0)$ in depth.
- `Papers.arxiv_2010_09389.solution_velocity_eq`: derivation of the explicit azimuthal velocity
  formula (equation (3.1)).
- `Papers.arxiv_2010_09389.solution_pressure_eq`: derivation of the explicit pressure formula
  (equation (3.2)).
- `Papers.arxiv_2010_09389.solution_forcing_eq`: recovery of the forcing $F(y, z)$ from (2.4).
- `Papers.arxiv_2010_09389.solution_formulas_of_isAzimuthalACCSolution`: necessity direction of
  Theorem 3.1.
- `Papers.arxiv_2010_09389.explicitSolution_isAzimuthalACCSolution`: sufficiency direction of
  Theorem 3.1.
- `Papers.arxiv_2010_09389.azimuthalACCSolution_iff`: full equivalence characterizing solutions
  on $\mathcal{D}$.
- `Papers.arxiv_2010_09389.exists_stratified_acc_solution_example`: concrete non-vacuity witness
  with non-trivial $(y, z)$-stratified density $\rho$, depth-dependent viscosity $\nu$, and
  $\tau_0 \neq 0$.

## Source correspondence

- `arXiv:2010.09389v1`, Section 3, Theorem 3.1 (equations (3.1)--(3.3)).
-/

namespace Papers.arxiv_2010_09389

public section

section SliceHelpers

private lemma mem_fluidDomain_of_mem_Icc {d x y z : ℝ} (hz : z ∈ Set.Icc (-d) 0) :
    (x, y, z) ∈ fluidDomain d :=
  mem_fluidDomain_iff.mpr hz

private lemma contDiffOn_partialX {d : ℝ} (hd : 0 < d) {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (fluidDomain d)) :
    ContDiffOn ℝ 1 (partialX f) (fluidDomain d) := by
  have h1 : ContDiffOn ℝ 1 (fun q ↦ fderivWithin ℝ f (fluidDomain d) q (1, 0, 0))
      (fluidDomain d) :=
    (ContinuousLinearMap.apply ℝ ℝ (1, 0, 0)).contDiff.comp_contDiffOn
      (hf.fderivWithin (uniqueDiffOn_fluidDomain hd) (by norm_num))
  exact h1.congr fun q hq ↦
    partialX_eq_fderivWithin hq ((hf q hq).differentiableWithinAt (by norm_num))

private lemma contDiffOn_partialZ {d : ℝ} (hd : 0 < d) {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (fluidDomain d)) :
    ContDiffOn ℝ 1 (partialZ d f) (fluidDomain d) := by
  have h1 : ContDiffOn ℝ 1 (fun q ↦ fderivWithin ℝ f (fluidDomain d) q (0, 0, 1))
      (fluidDomain d) :=
    (ContinuousLinearMap.apply ℝ ℝ (0, 0, 1)).contDiff.comp_contDiffOn
      (hf.fderivWithin (uniqueDiffOn_fluidDomain hd) (by norm_num))
  exact h1.congr fun q hq ↦
    partialZ_eq_fderivWithin hd hq ((hf q hq).differentiableWithinAt (by norm_num))

private lemma partialX_eq_zero_of_const {f : ℝ × ℝ × ℝ → ℝ} {x y z c : ℝ}
    (hconst : ∀ x', f (x', y, z) = c) :
    partialX f (x, y, z) = 0 := by
  have h : HasDerivAt (fun x' ↦ f (x', y, z)) 0 x := by
    simpa [hconst] using hasDerivAt_const x c
  exact partialX_eq_of_hasDerivAt h

private lemma partialZ_eq_zero_of_const_on {d : ℝ} (hd : 0 < d) {f : ℝ × ℝ × ℝ → ℝ}
    {x y z c : ℝ} (hz : z ∈ Set.Icc (-d) 0)
    (hconst : ∀ z' ∈ Set.Icc (-d) 0, f (x, y, z') = c) :
    partialZ d f (x, y, z) = 0 := by
  have h : HasDerivWithinAt (fun z' ↦ f (x, y, z')) 0 (Set.Icc (-d) 0) z :=
    (hasDerivAt_const z c).hasDerivWithinAt.congr hconst (hconst z hz)
  exact partialZ_eq_of_hasDerivWithinAt hd hz h

private lemma differentiableAt_sliceX_of_contDiffOn {d : ℝ} {g : ℝ × ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (fluidDomain d)) {y z : ℝ} (hz : z ∈ Set.Icc (-d) 0) (x : ℝ) :
    DifferentiableAt ℝ (fun x' ↦ g (x', y, z)) x := by
  have hmaps : Set.MapsTo (fun x' : ℝ ↦ (x', y, z)) Set.univ (fluidDomain d) :=
    fun x' _ ↦ mem_fluidDomain_of_mem_Icc hz
  have hdiff : DifferentiableOn ℝ (fun x' : ℝ ↦ g (x', y, z)) Set.univ :=
    (hg.differentiableOn (by norm_num)).comp
      ((differentiable_id.prodMk (differentiable_const y |>.prodMk (differentiable_const z)))
        |>.differentiableOn) hmaps
  exact (hdiff x (Set.mem_univ x)).differentiableAt Filter.univ_mem

private lemma differentiableOn_sliceZ_of_contDiffOn {d : ℝ} {g : ℝ × ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (fluidDomain d)) (x y : ℝ) :
    DifferentiableOn ℝ (fun z' ↦ g (x, y, z')) (Set.Icc (-d) 0) := by
  have hmaps : Set.MapsTo (fun z' : ℝ ↦ (x, y, z')) (Set.Icc (-d) 0) (fluidDomain d) :=
    fun _ hz' ↦ mem_fluidDomain_of_mem_Icc hz'
  exact (hg.differentiableOn (by norm_num)).comp
    (((differentiable_const x).prodMk ((differentiable_const y).prodMk differentiable_id))
      |>.differentiableOn) hmaps

end SliceHelpers

section Uniqueness

private lemma solution_u_independent_of_x {d Ω g P_atm τ₀ : ℝ} {ρ : ℝ × ℝ → ℝ} {ν : ℝ → ℝ}
    {F : ℝ × ℝ → ℝ} {u P : ℝ × ℝ × ℝ → ℝ}
    (hsol : IsAzimuthalACCSolution d Ω g P_atm τ₀ ρ ν F u P)
    {y z : ℝ} (hz : z ∈ Set.Icc (-d) 0) (x : ℝ) :
    u (x, y, z) = u (0, y, z) :=
  eq_of_partialX_eq_zero
    (differentiableAt_sliceX_of_contDiffOn (hsol.contDiffOn_u.of_le (by norm_num)) hz)
    (fun x' ↦ hsol.continuity hz) x

/-- Vanishing of the spatial gradient $\nabla P_x = 0$ throughout $\mathcal{D}$
(equation (3.3)). -/
theorem grad_partialX_P_eq_zero {d Ω g P_atm τ₀ : ℝ} {ρ : ℝ × ℝ → ℝ} {ν : ℝ → ℝ}
    {F : ℝ × ℝ → ℝ} {u P : ℝ × ℝ × ℝ → ℝ}
    (hd : 0 < d) (hρ : ∀ y z, z ∈ Set.Icc (-d) 0 → ρ (y, z) ≠ 0)
    (hsol : IsAzimuthalACCSolution d Ω g P_atm τ₀ ρ ν F u P) :
    (∀ x y z, z ∈ Set.Icc (-d) 0 → partialX (partialX P) (x, y, z) = 0) ∧
    (∀ x y z, z ∈ Set.Icc (-d) 0 → partialY (partialX P) (x, y, z) = 0) ∧
    (∀ x y z, z ∈ Set.Icc (-d) 0 → partialZ d (partialX P) (x, y, z) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z hz
    refine partialX_eq_zero_of_const (c := partialX P (0, y, z)) fun x' ↦ ?_
    have hz_eq : ∀ z' ∈ Set.Icc (-d) 0,
        ν z' * partialZ d u (x', y, z') = ν z' * partialZ d u (0, y, z') := by
      intro z' hz'
      have hu_eq : Set.EqOn (fun ζ ↦ u (x', y, ζ)) (fun ζ ↦ u (0, y, ζ)) (Set.Icc (-d) 0) :=
        fun ζ hζ ↦ solution_u_independent_of_x hsol hζ x'
      rw [partialZ_def, partialZ_def, derivWithin_congr hu_eq (hu_eq hz')]
    have hzz_eq : partialZ d (fun q ↦ ν q.2.2 * partialZ d u q) (x', y, z) =
        partialZ d (fun q ↦ ν q.2.2 * partialZ d u q) (0, y, z) := by
      rw [partialZ_def, partialZ_def]
      exact derivWithin_congr hz_eq (hz_eq z hz)
    have h1x' := hsol.momentumX (x := x') (y := y) (z := z) hz
    have h10 := hsol.momentumX (x := 0) (y := y) (z := z) hz
    have hρne := hρ y z hz
    rw [hzz_eq] at h1x'
    have hdiff : -(1 / ρ (y, z)) * partialX P (x', y, z) =
        -(1 / ρ (y, z)) * partialX P (0, y, z) := by linarith
    have hcoeff : -(1 / ρ (y, z)) ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero hρne)
    exact mul_left_cancel₀ hcoeff hdiff
  · intro x y z hz
    rw [partialY_partialX_eq hd hsol.contDiffOn_P (mem_fluidDomain_of_mem_Icc hz)]
    refine partialX_eq_zero_of_const (c := partialY P (0, y, z)) fun x' ↦ ?_
    have h2x' := hsol.momentumY (x := x') (y := y) (z := z) hz
    have h20 := hsol.momentumY (x := 0) (y := y) (z := z) hz
    have hρne := hρ y z hz
    rw [solution_u_independent_of_x hsol hz x'] at h2x'
    have hdiff : -(1 / ρ (y, z)) * partialY P (x', y, z) =
        -(1 / ρ (y, z)) * partialY P (0, y, z) := by linarith
    have hcoeff : -(1 / ρ (y, z)) ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero hρne)
    exact mul_left_cancel₀ hcoeff hdiff
  · intro x y z hz
    rw [partialZ_partialX_eq hd hsol.contDiffOn_P (mem_fluidDomain_of_mem_Icc hz)]
    refine partialX_eq_zero_of_const (c := partialZ d P (0, y, z)) fun x' ↦ ?_
    have h3x' := hsol.momentumZ (x := x') (y := y) (z := z) hz
    have h30 := hsol.momentumZ (x := 0) (y := y) (z := z) hz
    have hρne := hρ y z hz
    rw [solution_u_independent_of_x hsol hz x'] at h3x'
    have hdiff : -(1 / ρ (y, z)) * partialZ d P (x', y, z) =
        -(1 / ρ (y, z)) * partialZ d P (0, y, z) := by linarith
    have hcoeff : -(1 / ρ (y, z)) ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero hρne)
    exact mul_left_cancel₀ hcoeff hdiff

/-- Vanishing of the zonal pressure gradient $P_x = 0$ throughout $\mathcal{D}$
(Theorem 3.1). -/
theorem partialX_P_eq_zero {d Ω g P_atm τ₀ : ℝ} {ρ : ℝ × ℝ → ℝ} {ν : ℝ → ℝ}
    {F : ℝ × ℝ → ℝ} {u P : ℝ × ℝ × ℝ → ℝ}
    (hd : 0 < d) (hρ : ∀ y z, z ∈ Set.Icc (-d) 0 → ρ (y, z) ≠ 0)
    (hsol : IsAzimuthalACCSolution d Ω g P_atm τ₀ ρ ν F u P) :
    ∀ x y z, z ∈ Set.Icc (-d) 0 → partialX P (x, y, z) = 0 := by
  have hPx_c1 : ContDiffOn ℝ 1 (partialX P) (fluidDomain d) :=
    contDiffOn_partialX hd hsol.contDiffOn_P
  have hPx_z := (grad_partialX_P_eq_zero hd hρ hsol).2.2
  have hPx_surf : ∀ x y, partialX P (x, y, 0) = 0 := fun x y ↦
    partialX_eq_zero_of_const (c := P_atm) fun x' ↦ hsol.surf_pressure x' y
  intro x y z hz
  have h0mem : (0 : ℝ) ∈ Set.Icc (-d) 0 := ⟨by linarith, le_rfl⟩
  calc partialX P (x, y, z)
      = partialX P (x, y, 0) :=
        eq_of_partialZ_eq_zero (differentiableOn_sliceZ_of_contDiffOn hPx_c1 x y)
          (fun z' hz' ↦ hPx_z x y z' hz') hz h0mem
    _ = 0 := hPx_surf x y

/-- Constancy of the vertical viscous stress $\nu(z) u_z(x, y, z) = \tau_0 / \rho(y, 0)$
throughout the water column (Theorem 3.1). -/
theorem viscous_stress_eq_surface_stress {d Ω g P_atm τ₀ : ℝ} {ρ : ℝ × ℝ → ℝ} {ν : ℝ → ℝ}
    {F : ℝ × ℝ → ℝ} {u P : ℝ × ℝ × ℝ → ℝ}
    (hd : 0 < d) (hρ0 : ∀ y, ρ (y, 0) ≠ 0)
    (hρ : ∀ y z, z ∈ Set.Icc (-d) 0 → ρ (y, z) ≠ 0)
    (hν_diff : DifferentiableOn ℝ ν (Set.Icc (-d) 0))
    (hsol : IsAzimuthalACCSolution d Ω g P_atm τ₀ ρ ν F u P) :
    ∀ x y z, z ∈ Set.Icc (-d) 0 → ν z * partialZ d u (x, y, z) = τ₀ / ρ (y, 0) := by
  have hPx := partialX_P_eq_zero hd hρ hsol
  have huz_c1 : ContDiffOn ℝ 1 (partialZ d u) (fluidDomain d) :=
    contDiffOn_partialZ hd hsol.contDiffOn_u
  have h0mem : (0 : ℝ) ∈ Set.Icc (-d) 0 := ⟨by linarith, le_rfl⟩
  intro x y z hz
  have hdiff_prod : DifferentiableOn ℝ (fun z' ↦ ν z' * partialZ d u (x, y, z'))
      (Set.Icc (-d) 0) :=
    hν_diff.mul (differentiableOn_sliceZ_of_contDiffOn huz_c1 x y)
  have hzero_prod : ∀ z' ∈ Set.Icc (-d) 0,
      partialZ d (fun q ↦ ν q.2.2 * partialZ d u q) (x, y, z') = 0 := by
    intro z' hz'
    have h1 := hsol.momentumX (x := x) (y := y) (z := z') hz'
    rw [hPx x y z' hz'] at h1
    linarith
  have hconst := eq_of_partialZ_eq_zero (f := fun q ↦ ν q.2.2 * partialZ d u q)
    hdiff_prod hzero_prod hz h0mem
  have hsurf := hsol.surf_windStress x y
  rw [windStress_def] at hsurf
  have hsurf' : ν 0 * partialZ d u (x, y, 0) = τ₀ / ρ (y, 0) :=
    eq_div_of_mul_eq (hρ0 y) (by linear_combination hsurf)
  exact hconst.trans hsurf'

/-- Derivation of the explicit azimuthal velocity profile (equation (3.1)) in Theorem 3.1. -/
theorem solution_velocity_eq {d Ω g P_atm τ₀ : ℝ} {ρ : ℝ × ℝ → ℝ} {ν : ℝ → ℝ}
    {F : ℝ × ℝ → ℝ} {u P : ℝ × ℝ × ℝ → ℝ}
    (hd : 0 < d) (hρ0 : ∀ y, ρ (y, 0) ≠ 0)
    (hρ : ∀ y z, z ∈ Set.Icc (-d) 0 → ρ (y, z) ≠ 0)
    (hν_diff : DifferentiableOn ℝ ν (Set.Icc (-d) 0))
    (hν : ∀ z ∈ Set.Icc (-d) 0, ν z ≠ 0)
    (hsol : IsAzimuthalACCSolution d Ω g P_atm τ₀ ρ ν F u P) :
    ∀ x y z, z ∈ Set.Icc (-d) 0 → u (x, y, z) = explicitVelocity d τ₀ ρ ν y z := by
  have hstress := viscous_stress_eq_surface_stress hd hρ0 hρ hν_diff hsol
  have hu_diff : ∀ x y, DifferentiableOn ℝ (fun z' ↦ u (x, y, z')) (Set.Icc (-d) 0) :=
    fun x y ↦ differentiableOn_sliceZ_of_contDiffOn (hsol.contDiffOn_u.of_le (by norm_num)) x y
  have hν_inv_cont : ContinuousOn (fun ζ ↦ (ν ζ)⁻¹) (Set.Icc (-d) 0) :=
    hν_diff.continuousOn.inv₀ hν
  intro x y z hz
  have hsub : Set.Icc (-d) z ⊆ Set.Icc (-d) 0 := Set.Icc_subset_Icc_right hz.2
  have hint : IntervalIntegrable (fun ζ ↦ (τ₀ / ρ (y, 0)) * (ν ζ)⁻¹)
      MeasureTheory.volume (-d) z :=
    ((hν_inv_cont.mono hsub).const_mul (τ₀ / ρ (y, 0))).intervalIntegrable_of_Icc hz.1
  have hderiv : ∀ ζ ∈ Set.Ioo (-d) z,
      HasDerivAt (fun z' ↦ u (x, y, z')) ((τ₀ / ρ (y, 0)) * (ν ζ)⁻¹) ζ := by
    intro ζ hζ
    have hζ_mem : ζ ∈ Set.Icc (-d) 0 := ⟨hζ.1.le, hζ.2.le.trans hz.2⟩
    have hwithin : HasDerivWithinAt (fun z' ↦ u (x, y, z'))
        (partialZ d u (x, y, ζ)) (Set.Icc (-d) 0) ζ := by
      rw [partialZ_def]
      exact (hu_diff x y ζ hζ_mem).hasDerivWithinAt
    have hat : HasDerivAt (fun z' ↦ u (x, y, z')) (partialZ d u (x, y, ζ)) ζ :=
      hwithin.hasDerivAt (Icc_mem_nhds hζ.1 (hζ.2.trans_le hz.2))
    have hval : partialZ d u (x, y, ζ) = (τ₀ / ρ (y, 0)) * (ν ζ)⁻¹ := by
      have hs := hstress x y ζ hζ_mem
      calc partialZ d u (x, y, ζ)
          = (ν ζ * partialZ d u (x, y, ζ)) * (ν ζ)⁻¹ := by field_simp [hν ζ hζ_mem]
        _ = (τ₀ / ρ (y, 0)) * (ν ζ)⁻¹ := by rw [hs]
    rwa [hval] at hat
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.1
    ((hu_diff x y).continuousOn.mono hsub) hderiv hint
  rw [intervalIntegral.integral_const_mul, hsol.bottom_vel x y, sub_zero] at hftc
  rw [explicitVelocity_def, ← hftc]

/-- Derivation of the explicit pressure field (equation (3.2)) in Theorem 3.1. -/
theorem solution_pressure_eq {d Ω g P_atm τ₀ : ℝ} {ρ : ℝ × ℝ → ℝ} {ν : ℝ → ℝ}
    {F : ℝ × ℝ → ℝ} {u P : ℝ × ℝ × ℝ → ℝ}
    (hd : 0 < d) (hρ0 : ∀ y, ρ (y, 0) ≠ 0)
    (hρ : ∀ y z, z ∈ Set.Icc (-d) 0 → ρ (y, z) ≠ 0)
    (hρ_cont : ∀ y, ContinuousOn (fun ζ ↦ ρ (y, ζ)) (Set.Icc (-d) 0))
    (hν_diff : DifferentiableOn ℝ ν (Set.Icc (-d) 0))
    (hν : ∀ z ∈ Set.Icc (-d) 0, ν z ≠ 0)
    (hsol : IsAzimuthalACCSolution d Ω g P_atm τ₀ ρ ν F u P) :
    ∀ x y z, z ∈ Set.Icc (-d) 0 → P (x, y, z) = explicitPressure d Ω g P_atm τ₀ ρ ν y z := by
  have hu_eq := solution_velocity_eq hd hρ0 hρ hν_diff hν hsol
  have hP_diff : ∀ x y, DifferentiableOn ℝ (fun z' ↦ P (x, y, z')) (Set.Icc (-d) 0) :=
    fun x y ↦ differentiableOn_sliceZ_of_contDiffOn (hsol.contDiffOn_P.of_le (by norm_num)) x y
  have hu_cont : ∀ x y, ContinuousOn (fun ζ ↦ u (x, y, ζ)) (Set.Icc (-d) 0) :=
    fun x y ↦
      (differentiableOn_sliceZ_of_contDiffOn
        (hsol.contDiffOn_u.of_le (by norm_num)) x y).continuousOn
  intro x y z hz
  have hsub : Set.Icc z 0 ⊆ Set.Icc (-d) 0 := Set.Icc_subset_Icc_left hz.1
  have hrhs_cont : ContinuousOn
      (fun ζ ↦ Real.sqrt 2 * Ω * (ρ (y, ζ) * u (x, y, ζ)) - g * ρ (y, ζ)) (Set.Icc (-d) 0) :=
    ((hρ_cont y).mul (hu_cont x y) |>.const_mul (Real.sqrt 2 * Ω)).sub
      ((hρ_cont y).const_mul g)
  have hint : IntervalIntegrable
      (fun ζ ↦ Real.sqrt 2 * Ω * (ρ (y, ζ) * u (x, y, ζ)) - g * ρ (y, ζ))
      MeasureTheory.volume z 0 :=
    (hrhs_cont.mono hsub).intervalIntegrable_of_Icc hz.2
  have hderiv : ∀ ζ ∈ Set.Ioo z 0, HasDerivAt (fun z' ↦ P (x, y, z'))
      (Real.sqrt 2 * Ω * (ρ (y, ζ) * u (x, y, ζ)) - g * ρ (y, ζ)) ζ := by
    intro ζ hζ
    have hζ_mem : ζ ∈ Set.Icc (-d) 0 := ⟨hz.1.trans hζ.1.le, hζ.2.le⟩
    have hwithin : HasDerivWithinAt (fun z' ↦ P (x, y, z'))
        (partialZ d P (x, y, ζ)) (Set.Icc (-d) 0) ζ := by
      rw [partialZ_def]
      exact (hP_diff x y ζ hζ_mem).hasDerivWithinAt
    have hat : HasDerivAt (fun z' ↦ P (x, y, z')) (partialZ d P (x, y, ζ)) ζ :=
      hwithin.hasDerivAt (Icc_mem_nhds (hz.1.trans_lt hζ.1) hζ.2)
    have h3 := hsol.momentumZ (x := x) (y := y) (z := ζ) hζ_mem
    have hρne := hρ y ζ hζ_mem
    have hval : partialZ d P (x, y, ζ) =
        Real.sqrt 2 * Ω * (ρ (y, ζ) * u (x, y, ζ)) - g * ρ (y, ζ) := by
      have hm : -(1 / ρ (y, ζ)) * partialZ d P (x, y, ζ) =
          -(Real.sqrt 2 * Ω * u (x, y, ζ)) + g := by linarith
      have hm' := congrArg (fun t ↦ -(ρ (y, ζ)) * t) hm
      have hcancel : -(ρ (y, ζ)) * (-(1 / ρ (y, ζ)) * partialZ d P (x, y, ζ)) =
          partialZ d P (x, y, ζ) := by
        field_simp [hρne]
      rw [hcancel] at hm'
      calc partialZ d P (x, y, ζ)
          = -ρ (y, ζ) * (-(Real.sqrt 2 * Ω * u (x, y, ζ)) + g) := hm'
        _ = Real.sqrt 2 * Ω * (ρ (y, ζ) * u (x, y, ζ)) - g * ρ (y, ζ) := by ring
    rwa [hval] at hat
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.2
    ((hP_diff x y).continuousOn.mono hsub) hderiv hint
  rw [hsol.surf_pressure x y, intervalIntegral.integral_symm 0 z] at hftc
  have hcongr : ∫ ζ in (0 : ℝ)..z,
      (Real.sqrt 2 * Ω * (ρ (y, ζ) * u (x, y, ζ)) - g * ρ (y, ζ)) =
      ∫ ζ in (0 : ℝ)..z,
        (Real.sqrt 2 * Ω * (ρ (y, ζ) * explicitVelocity d τ₀ ρ ν y ζ) - g * ρ (y, ζ)) := by
    refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
    rw [Set.uIcc_of_ge hz.2] at hζ
    rw [hu_eq x y ζ (hsub hζ)]
  have hint1 : IntervalIntegrable
      (fun ζ ↦ Real.sqrt 2 * Ω * (ρ (y, ζ) * explicitVelocity d τ₀ ρ ν y ζ))
      MeasureTheory.volume 0 z := by
    have h1 : IntervalIntegrable (fun ζ ↦ Real.sqrt 2 * Ω * (ρ (y, ζ) * u (x, y, ζ)))
        MeasureTheory.volume 0 z :=
      (((hρ_cont y).mul (hu_cont x y) |>.const_mul (Real.sqrt 2 * Ω)).mono hsub)
        |>.intervalIntegrable_of_Icc hz.2 |>.symm
    refine h1.congr fun ζ hζ ↦ ?_
    rw [Set.uIoc_of_ge hz.2] at hζ
    rw [hu_eq x y ζ (hsub ⟨hζ.1.le, hζ.2⟩)]
  have hint2 : IntervalIntegrable (fun ζ ↦ g * ρ (y, ζ)) MeasureTheory.volume 0 z :=
    (((hρ_cont y).const_mul g).mono hsub).intervalIntegrable_of_Icc hz.2 |>.symm
  rw [hcongr, intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  rw [explicitPressure_def]
  linarith

/-- Recovery of the meridional forcing $F(y, z)$ from equation (2.4) in Theorem 3.1. -/
theorem solution_forcing_eq {d Ω g P_atm τ₀ : ℝ} {ρ : ℝ × ℝ → ℝ} {ν : ℝ → ℝ}
    {F : ℝ × ℝ → ℝ} {u P : ℝ × ℝ × ℝ → ℝ}
    (hd : 0 < d) (hρ0 : ∀ y, ρ (y, 0) ≠ 0)
    (hρ : ∀ y z, z ∈ Set.Icc (-d) 0 → ρ (y, z) ≠ 0)
    (hρ_cont : ∀ y, ContinuousOn (fun ζ ↦ ρ (y, ζ)) (Set.Icc (-d) 0))
    (hν_diff : DifferentiableOn ℝ ν (Set.Icc (-d) 0))
    (hν : ∀ z ∈ Set.Icc (-d) 0, ν z ≠ 0)
    (hsol : IsAzimuthalACCSolution d Ω g P_atm τ₀ ρ ν F u P) :
    ∀ y z, z ∈ Set.Icc (-d) 0 → F (y, z) = recoveredForcing d Ω g P_atm τ₀ ρ ν y z := by
  have hu_eq := solution_velocity_eq hd hρ0 hρ hν_diff hν hsol
  have hP_eq := solution_pressure_eq hd hρ0 hρ hρ_cont hν_diff hν hsol
  intro y z hz
  have hPy : partialY P (0, y, z) =
      partialY (fun q ↦ explicitPressure d Ω g P_atm τ₀ ρ ν q.2.1 q.2.2) (0, y, z) := by
    rw [partialY_def, partialY_def]
    congr 1
    funext y'
    exact hP_eq 0 y' z hz
  have h2 := hsol.momentumY (x := 0) (y := y) (z := z) hz
  rw [hu_eq 0 y z hz, hPy] at h2
  rw [recoveredForcing_def]
  linarith

/-- Necessity direction of Theorem 3.1: every solution $(u, P)$ of (2.3)--(2.9) is given on
$\mathcal{D}$ by the explicit velocity, pressure, and recovered forcing formulas. -/
theorem solution_formulas_of_isAzimuthalACCSolution {d Ω g P_atm τ₀ : ℝ}
    {ρ : ℝ × ℝ → ℝ} {ν : ℝ → ℝ} {F : ℝ × ℝ → ℝ} {u P : ℝ × ℝ × ℝ → ℝ}
    (hd : 0 < d) (hρ0 : ∀ y, ρ (y, 0) ≠ 0)
    (hρ : ∀ y z, z ∈ Set.Icc (-d) 0 → ρ (y, z) ≠ 0)
    (hρ_cont : ∀ y, ContinuousOn (fun ζ ↦ ρ (y, ζ)) (Set.Icc (-d) 0))
    (hν_diff : DifferentiableOn ℝ ν (Set.Icc (-d) 0))
    (hν : ∀ z ∈ Set.Icc (-d) 0, ν z ≠ 0)
    (hsol : IsAzimuthalACCSolution d Ω g P_atm τ₀ ρ ν F u P) :
    (∀ y z, z ∈ Set.Icc (-d) 0 → F (y, z) = recoveredForcing d Ω g P_atm τ₀ ρ ν y z) ∧
    (∀ x y z, z ∈ Set.Icc (-d) 0 → u (x, y, z) = explicitVelocity d τ₀ ρ ν y z) ∧
    (∀ x y z, z ∈ Set.Icc (-d) 0 → P (x, y, z) = explicitPressure d Ω g P_atm τ₀ ρ ν y z) :=
  ⟨solution_forcing_eq hd hρ0 hρ hρ_cont hν_diff hν hsol,
   solution_velocity_eq hd hρ0 hρ hν_diff hν hsol,
   solution_pressure_eq hd hρ0 hρ hρ_cont hν_diff hν hsol⟩

end Uniqueness

section ParametricRegularity

private lemma hasDerivAt_integral_Ioc_param {H H' : ℝ → ℝ → ℝ}
    (hH_cont : Continuous (Function.uncurry H))
    (hH'_cont : Continuous (Function.uncurry H'))
    (hderiv : ∀ y ζ, HasDerivAt (fun y' ↦ H y' ζ) (H' y ζ) y)
    (y₀ a b : ℝ) :
    HasDerivAt (fun y ↦ ∫ ζ in Set.Ioc a b, H y ζ)
      (∫ ζ in Set.Ioc a b, H' y₀ ζ) y₀ := by
  let K : Set (ℝ × ℝ) := Set.Icc (y₀ - 1) (y₀ + 1) ×ˢ Set.uIcc a b
  have hK : IsCompact K := isCompact_Icc.prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hH'_cont.continuousOn
  have hdom : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ C) (Set.Ioc a b) MeasureTheory.volume :=
    MeasureTheory.integrableOn_const (by simp)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball y₀ 1)
    (F := H) (F' := H') (bound := fun _ ↦ C)
    (Metric.ball_mem_nhds y₀ zero_lt_one)
    (Filter.Eventually.of_forall fun y ↦
      (hH_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (hH_cont.comp (continuous_const.prodMk continuous_id)).integrableOn_Ioc
    (hH'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    ?_ hdom (Filter.Eventually.of_forall fun ζ y _ ↦ hderiv y ζ)).2
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with ζ hζ y hy
  have hy_mem : y ∈ Set.Icc (y₀ - 1) (y₀ + 1) := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    exact ⟨by linarith, by linarith⟩
  have hζ_mem : ζ ∈ Set.uIcc a b := by
    rw [Set.mem_uIcc]
    exact Or.inl ⟨hζ.1.le, hζ.2⟩
  exact hC (y, ζ) ⟨hy_mem, hζ_mem⟩

private lemma hasDerivAt_intervalIntegral_param {H : ℝ × ℝ → ℝ}
    (hH : ContDiff ℝ 1 H) (y₀ a b : ℝ) :
    HasDerivAt (fun y ↦ ∫ ζ in a..b, H (y, ζ))
      (∫ ζ in a..b, deriv (fun y' ↦ H (y', ζ)) y₀) y₀ := by
  let H' : ℝ → ℝ → ℝ := fun y ζ ↦ deriv (fun y' ↦ H (y', ζ)) y
  have hderiv : ∀ y ζ, HasDerivAt (fun y' ↦ H (y', ζ)) (H' y ζ) y := by
    intro y ζ
    have hdiff : DifferentiableAt ℝ (fun y' ↦ H (y', ζ)) y :=
      (hH.differentiable (by norm_num)).comp
        (differentiable_id.prodMk (differentiable_const ζ)) y
    exact hdiff.hasDerivAt
  have hH'_eq : Function.uncurry H' =
      fun p : ℝ × ℝ ↦ fderiv ℝ H p (1, 0) := by
    funext p
    have hslice : HasDerivAt (fun y' : ℝ ↦ (y', p.2)) (1, 0) p.1 := by
      simpa using
        ((hasDerivAt_id p.1).hasFDerivAt.prodMk (hasDerivAt_const p.1 p.2).hasFDerivAt).hasDerivAt
    have hd : HasDerivAt (fun y' ↦ H (y', p.2)) (fderiv ℝ H p (1, 0)) p.1 := by
      simpa [Function.comp_def] using
        (hH.differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt p.1 hslice
    exact hd.deriv
  have hH'_cont : Continuous (Function.uncurry H') := by
    rw [hH'_eq]
    exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp
      ((hH.continuous_fderiv (by norm_num)))
  have h1 := hasDerivAt_integral_Ioc_param (H := fun y ζ ↦ H (y, ζ)) hH.continuous hH'_cont
    hderiv y₀ a b
  have h2 := hasDerivAt_integral_Ioc_param (H := fun y ζ ↦ H (y, ζ)) hH.continuous hH'_cont
    hderiv y₀ b a
  exact h1.sub h2

private lemma continuous_intervalIntegral_left {H : ℝ × ℝ → ℝ} (hH : Continuous H) :
    Continuous (fun p : ℝ × ℝ ↦ ∫ ζ in (0 : ℝ)..p.2, H (p.1, ζ)) := by
  rw [continuous_iff_continuousAt]
  intro ⟨y₀, z₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let R : ℝ := |z₀| + 1
  let K : Set (ℝ × ℝ) := Set.Icc (y₀ - 1) (y₀ + 1) ×ˢ Set.Icc (-R) R
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hH.continuousOn
  have h0R : (0 : ℝ) ∈ Set.Icc (-R) R := by
    dsimp [R]; constructor <;> linarith [abs_nonneg z₀]
  have hM_nonneg : 0 ≤ M :=
    (norm_nonneg (H (y₀, 0))).trans (hM (y₀, 0) ⟨⟨by linarith, by linarith⟩, h0R⟩)
  have hunif : UniformContinuousOn H K := hK.uniformContinuousOn_of_continuous hH.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hunif
  have hε1 : 0 < ε / (2 * (|z₀| + 1)) := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hunif (ε / (2 * (|z₀| + 1))) hε1
  refine ⟨min (min 1 δ₁) (ε / (2 * (M + 1))), by positivity, ?_⟩
  intro ⟨y, z⟩ hp
  rw [Prod.dist_eq, max_lt_iff] at hp
  obtain ⟨hy, hz⟩ := hp
  rw [lt_min_iff, lt_min_iff, Real.dist_eq] at hy hz
  rcases hy with ⟨⟨hy1, hyδ⟩, _⟩
  rcases hz with ⟨⟨hz1, _⟩, hzM⟩
  have hsplit : (∫ ζ in (0 : ℝ)..z, H (y, ζ)) - (∫ ζ in (0 : ℝ)..z₀, H (y₀, ζ)) =
      (∫ ζ in (0 : ℝ)..z₀, (H (y, ζ) - H (y₀, ζ))) +
        (∫ ζ in z₀..z, H (y, ζ)) := by
    have hi1 : IntervalIntegrable (fun ζ ↦ H (y, ζ)) MeasureTheory.volume 0 z₀ :=
      (hH.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 z₀
    have hi2 : IntervalIntegrable (fun ζ ↦ H (y₀, ζ)) MeasureTheory.volume 0 z₀ :=
      (hH.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 z₀
    have hi3 : IntervalIntegrable (fun ζ ↦ H (y, ζ)) MeasureTheory.volume z₀ z :=
      (hH.comp (continuous_const.prodMk continuous_id)).intervalIntegrable z₀ z
    rw [intervalIntegral.integral_sub hi1 hi2,
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi3]
    ring
  rw [Real.dist_eq, hsplit]
  have hbound1 : ‖∫ ζ in (0 : ℝ)..z₀, (H (y, ζ) - H (y₀, ζ))‖ ≤
      (ε / (2 * (|z₀| + 1))) * |z₀ - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun ζ hζ ↦ ?_
    have hζR : ζ ∈ Set.Icc (-R) R := by
      dsimp [R]
      have hζ' := Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hζ)
      rcases hζ' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (constructor <;> linarith [neg_abs_le z₀, le_abs_self z₀])
    refine (hδ₁ (y, ζ) ⟨⟨by linarith [abs_lt.mp hy1], by linarith [abs_lt.mp hy1]⟩, hζR⟩
      (y₀, ζ) ⟨⟨by linarith, by linarith⟩, hζR⟩ ?_).le
    rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)]
    exact hyδ
  have hbound2 : ‖∫ ζ in z₀..z, H (y, ζ)‖ ≤ M * |z - z₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun ζ hζ ↦ ?_
    have hζR : ζ ∈ Set.Icc (-R) R := by
      dsimp [R]
      have hζ' := Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hζ)
      rcases hζ' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (constructor <;> linarith [neg_abs_le z₀, le_abs_self z₀, abs_lt.mp hz1])
    exact hM (y, ζ) ⟨⟨by linarith [abs_lt.mp hy1], by linarith [abs_lt.mp hy1]⟩, hζR⟩
  have hstep1 : (ε / (2 * (|z₀| + 1))) * |z₀ - 0| < ε / 2 := by
    rw [sub_zero, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [abs_nonneg z₀]
  have hstep2 : M * |z - z₀| < ε / 2 := by
    calc M * |z - z₀| ≤ (M + 1) * |z - z₀| := by nlinarith [abs_nonneg (z - z₀)]
      _ < (M + 1) * (ε / (2 * (M + 1))) := mul_lt_mul_of_pos_left hzM (by positivity)
      _ = ε / 2 := by field_simp [show M + 1 ≠ 0 by positivity]
  rw [Real.norm_eq_abs] at hbound1 hbound2
  linarith [abs_add_le (∫ ζ in (0 : ℝ)..z₀, (H (y, ζ) - H (y₀, ζ))) (∫ ζ in z₀..z, H (y, ζ))]

private lemma hasFDerivAt_intervalIntegral_left {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 1 H)
    (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ ∫ ζ in (0 : ℝ)..q.2, H (q.1, ζ))
      ((∫ ζ in (0 : ℝ)..p.2, deriv (fun y' ↦ H (y', ζ)) p.1) •
        ContinuousLinearMap.fst ℝ ℝ ℝ + H p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  let I : ℝ × ℝ → ℝ := fun q ↦ ∫ ζ in (0 : ℝ)..q.2, H (q.1, ζ)
  let a : ℝ := ∫ ζ in (0 : ℝ)..p.2, deriv (fun y' ↦ H (y', ζ)) p.1
  let L : ℝ × ℝ →L[ℝ] ℝ :=
    a • ContinuousLinearMap.fst ℝ ℝ ℝ + H p • ContinuousLinearMap.snd ℝ ℝ ℝ
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hdy : HasDerivAt (fun y ↦ I (y, p.2)) a p.1 :=
    hasDerivAt_intervalIntegral_param hH p.1 0 p.2
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hdy
  have hc2 : 0 < c / 2 := half_pos hc
  have h1 := hdy hc2
  rw [Metric.eventually_nhds_iff] at h1
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := h1
  have hcont := Metric.continuousAt_iff.mp (hH.continuous.continuousAt (x := p)) (c / 2) hc2
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hcont
  rw [Metric.eventually_nhds_iff]
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, ?_⟩
  intro h hh
  rw [dist_zero_right, Prod.norm_def, max_lt_iff, lt_min_iff, lt_min_iff] at hh
  rcases hh with ⟨⟨hh1_δ₁, hh1_δ₂⟩, ⟨_, hh2_δ₂⟩⟩
  have hdecomp : I (p + h) - I p - L h =
      (I (p.1 + h.1, p.2) - I (p.1, p.2) - a * h.1) +
        ((I (p.1 + h.1, p.2 + h.2) - H p * (p.2 + h.2)) -
          (I (p.1 + h.1, p.2) - H p * p.2)) := by
    simp only [I, L, FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add,
      Prod.snd_add]
    ring
  have hterm1 : ‖I (p.1 + h.1, p.2) - I (p.1, p.2) - a * h.1‖ ≤ (c / 2) * ‖h‖ := by
    have h1' := hδ₁ (y := h.1) (by rw [dist_zero_right]; exact hh1_δ₁)
    rw [smul_eq_mul, mul_comm h.1 a] at h1'
    exact h1'.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hc2.le)
  have hterm2 : ‖(I (p.1 + h.1, p.2 + h.2) - H p * (p.2 + h.2)) -
      (I (p.1 + h.1, p.2) - H p * p.2)‖ ≤ (c / 2) * ‖h‖ := by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z' ↦ I (p.1 + h.1, z') - H p * z')
      (f' := fun z' ↦ H (p.1 + h.1, z') - H p) (s := Set.uIcc p.2 (p.2 + h.2))
      (C := c / 2)
      (fun z' _ ↦
        ((intervalIntegral.integral_hasDerivAt_right
          ((hH.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 z')
          ((hH.continuous.comp
            (continuous_const.prodMk continuous_id)).stronglyMeasurableAtFilter _ _)
          ((hH.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt)).sub
          (by simpa using (hasDerivAt_id z').const_mul (H p))).hasDerivWithinAt)
      (fun z' hz' ↦ by
        refine (hδ₂ (x := (p.1 + h.1, z')) ?_).le
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨by simpa [Real.dist_eq] using hh1_δ₂, ?_⟩
        rw [Real.dist_eq]
        rcases Set.mem_uIcc.mp hz' with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
        · have : |z' - p.2| ≤ |h.2| := by
            rw [abs_le]; constructor <;> linarith [neg_abs_le h.2, le_abs_self h.2]
          exact this.trans_lt hh2_δ₂
        · have : |z' - p.2| ≤ |h.2| := by
            rw [abs_le]; constructor <;> linarith [neg_abs_le h.2, le_abs_self h.2]
          exact this.trans_lt hh2_δ₂)
      (convex_uIcc _ _) (Set.left_mem_uIcc) (Set.right_mem_uIcc)
    rw [Real.norm_eq_abs, add_sub_cancel_left] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hc2.le)
  rw [hdecomp]
  calc ‖(I (p.1 + h.1, p.2) - I (p.1, p.2) - a * h.1) +
        ((I (p.1 + h.1, p.2 + h.2) - H p * (p.2 + h.2)) -
          (I (p.1 + h.1, p.2) - H p * p.2))‖
      ≤ ‖I (p.1 + h.1, p.2) - I (p.1, p.2) - a * h.1‖ +
          ‖(I (p.1 + h.1, p.2 + h.2) - H p * (p.2 + h.2)) -
            (I (p.1 + h.1, p.2) - H p * p.2)‖ := norm_add_le _ _
    _ ≤ (c / 2) * ‖h‖ + (c / 2) * ‖h‖ := add_le_add hterm1 hterm2
    _ = c * ‖h‖ := by ring

private lemma contDiff_one_intervalIntegral_left {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 1 H) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ ∫ ζ in (0 : ℝ)..p.2, H (p.1, ζ)) := by
  change ContDiff ℝ ((0 : ℕ) + 1) (fun p : ℝ × ℝ ↦ ∫ ζ in (0 : ℝ)..p.2, H (p.1, ζ))
  rw [contDiff_succ_iff_fderiv]
  refine ⟨fun p ↦ (hasFDerivAt_intervalIntegral_left hH p).differentiableAt, ?_, ?_⟩
  · intro h0; cases h0
  · rw [Nat.cast_zero, contDiff_zero]
    have hfeq : fderiv ℝ (fun p : ℝ × ℝ ↦ ∫ ζ in (0 : ℝ)..p.2, H (p.1, ζ)) =
        fun p : ℝ × ℝ ↦
          (∫ ζ in (0 : ℝ)..p.2, deriv (fun y' ↦ H (y', ζ)) p.1) •
            ContinuousLinearMap.fst ℝ ℝ ℝ + H p • ContinuousLinearMap.snd ℝ ℝ ℝ :=
      funext fun p ↦ (hasFDerivAt_intervalIntegral_left hH p).fderiv
    rw [hfeq]
    have hHy : Continuous (fun p : ℝ × ℝ ↦ deriv (fun y' ↦ H (y', p.2)) p.1) := by
      have heq : (fun p : ℝ × ℝ ↦ deriv (fun y' ↦ H (y', p.2)) p.1) =
          fun p : ℝ × ℝ ↦ fderiv ℝ H p (1, 0) := by
        funext p
        have hslice : HasDerivAt (fun y' : ℝ ↦ (y', p.2)) (1, 0) p.1 := by
          simpa using
            ((hasDerivAt_id p.1).hasFDerivAt.prodMk
              (hasDerivAt_const p.1 p.2).hasFDerivAt).hasDerivAt
        have hd : HasDerivAt (fun y' ↦ H (y', p.2)) (fderiv ℝ H p (1, 0)) p.1 := by
          simpa [Function.comp_def] using
            (hH.differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt p.1 hslice
        exact hd.deriv
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp
        (hH.continuous_fderiv (by norm_num))
    exact ((continuous_intervalIntegral_left hHy).smul continuous_const).add
      (hH.continuous.smul continuous_const)

private lemma contDiff_two_intervalIntegral_left {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 2 H) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ ∫ ζ in (0 : ℝ)..p.2, H (p.1, ζ)) := by
  change ContDiff ℝ ((1 : ℕ) + 1) (fun p : ℝ × ℝ ↦ ∫ ζ in (0 : ℝ)..p.2, H (p.1, ζ))
  rw [contDiff_succ_iff_fderiv]
  refine ⟨fun p ↦ (hasFDerivAt_intervalIntegral_left (hH.of_le (by norm_num)) p).differentiableAt,
    ?_, ?_⟩
  · intro h0; cases h0
  · have hfeq : fderiv ℝ (fun p : ℝ × ℝ ↦ ∫ ζ in (0 : ℝ)..p.2, H (p.1, ζ)) =
        fun p : ℝ × ℝ ↦
          (∫ ζ in (0 : ℝ)..p.2, deriv (fun y' ↦ H (y', ζ)) p.1) •
            ContinuousLinearMap.fst ℝ ℝ ℝ + H p • ContinuousLinearMap.snd ℝ ℝ ℝ :=
      funext fun p ↦ (hasFDerivAt_intervalIntegral_left (hH.of_le (by norm_num)) p).fderiv
    rw [hfeq]
    have hHy : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun y' ↦ H (y', p.2)) p.1) := by
      have heq : (fun p : ℝ × ℝ ↦ deriv (fun y' ↦ H (y', p.2)) p.1) =
          fun p : ℝ × ℝ ↦ fderiv ℝ H p (1, 0) := by
        funext p
        have hslice : HasDerivAt (fun y' : ℝ ↦ (y', p.2)) (1, 0) p.1 := by
          simpa using
            ((hasDerivAt_id p.1).hasFDerivAt.prodMk
              (hasDerivAt_const p.1 p.2).hasFDerivAt).hasDerivAt
        have hd : HasDerivAt (fun y' ↦ H (y', p.2)) (fderiv ℝ H p (1, 0)) p.1 := by
          simpa [Function.comp_def] using
            (hH.differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt p.1 hslice
        exact hd.deriv
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).contDiff.comp
        (hH.fderiv_right (m := 1) (by norm_num))
    exact ((contDiff_one_intervalIntegral_left hHy).smul contDiff_const).add
      ((hH.of_le (by norm_num)).smul contDiff_const)

end ParametricRegularity

section Existence

private lemma contDiff_explicitVelocity {d τ₀ : ℝ} {ρ : ℝ × ℝ → ℝ} {ν : ℝ → ℝ}
    (hρ_c2 : ContDiff ℝ 2 ρ) (hρ_pos : ∀ y z, 0 < ρ (y, z))
    (hν_c2 : ContDiff ℝ 2 ν) (hν_pos : ∀ z, 0 < ν z) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ explicitVelocity d τ₀ ρ ν p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ explicitVelocity d τ₀ ρ ν p.1 p.2) =
      fun p : ℝ × ℝ ↦ (τ₀ / ρ (p.1, 0)) * ∫ ζ in (-d)..p.2, (ν ζ)⁻¹ := by
    funext p; exact explicitVelocity_def d τ₀ ρ ν p.1 p.2
  rw [heq]
  have h1 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ τ₀ / ρ (p.1, 0)) :=
    contDiff_const.div (hρ_c2.comp (contDiff_fst.prodMk contDiff_const))
      fun p ↦ (hρ_pos p.1 0).ne'
  have h2 : ContDiff ℝ 2 (fun z : ℝ ↦ ∫ ζ in (-d)..z, (ν ζ)⁻¹) := by
    change ContDiff ℝ ((1 : ℕ) + 1) (fun z : ℝ ↦ ∫ ζ in (-d)..z, (ν ζ)⁻¹)
    rw [contDiff_succ_iff_deriv]
    have hinv_c2 : ContDiff ℝ 2 (fun ζ : ℝ ↦ (ν ζ)⁻¹) :=
      hν_c2.inv fun ζ ↦ (hν_pos ζ).ne'
    have hderiv : ∀ z : ℝ,
        HasDerivAt (fun z' : ℝ ↦ ∫ ζ in (-d)..z', (ν ζ)⁻¹) ((ν z)⁻¹) z := fun z ↦
      intervalIntegral.integral_hasDerivAt_right
        (hinv_c2.continuous.intervalIntegrable (-d) z)
        (hinv_c2.continuous.stronglyMeasurableAtFilter _ _)
        hinv_c2.continuous.continuousAt
    refine ⟨fun z ↦ (hderiv z).differentiableAt, ?_, ?_⟩
    · intro h0; cases h0
    · have hdeq : deriv (fun z' : ℝ ↦ ∫ ζ in (-d)..z', (ν ζ)⁻¹) = fun z : ℝ ↦ (ν z)⁻¹ :=
        funext fun z ↦ (hderiv z).deriv
      rw [hdeq]
      exact hinv_c2.of_le (by norm_num)
  exact h1.mul (h2.comp contDiff_snd)

private lemma contDiff_explicitPressure {d Ω g P_atm τ₀ : ℝ} {ρ : ℝ × ℝ → ℝ} {ν : ℝ → ℝ}
    (hρ_c2 : ContDiff ℝ 2 ρ) (hρ_pos : ∀ y z, 0 < ρ (y, z))
    (hν_c2 : ContDiff ℝ 2 ν) (hν_pos : ∀ z, 0 < ν z) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ explicitPressure d Ω g P_atm τ₀ ρ ν p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ explicitPressure d Ω g P_atm τ₀ ρ ν p.1 p.2) =
      fun p : ℝ × ℝ ↦
        Real.sqrt 2 * Ω * (∫ ζ in (0 : ℝ)..p.2, ρ (p.1, ζ) * explicitVelocity d τ₀ ρ ν p.1 ζ) -
          g * (∫ ζ in (0 : ℝ)..p.2, ρ (p.1, ζ)) + P_atm := by
    funext p; exact explicitPressure_def d Ω g P_atm τ₀ ρ ν p.1 p.2
  rw [heq]
  have hu2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ explicitVelocity d τ₀ ρ ν p.1 p.2) :=
    contDiff_explicitVelocity hρ_c2 hρ_pos hν_c2 hν_pos
  have hI1 := contDiff_two_intervalIntegral_left
    (H := fun q : ℝ × ℝ ↦ ρ q * explicitVelocity d τ₀ ρ ν q.1 q.2) (hρ_c2.mul hu2)
  have hI2 := contDiff_two_intervalIntegral_left hρ_c2
  simpa only [] using (((contDiff_const (c := Real.sqrt 2 * Ω)).mul hI1).sub
    ((contDiff_const (c := g)).mul hI2)).add (contDiff_const (c := P_atm))

/-- Sufficiency direction of Theorem 3.1: for $C^2$ strictly positive density $\rho(y, z)$ and
viscosity $\nu(z)$, the explicit velocity and pressure formulas together with the recovered
forcing define a $C^2$ solution of (2.3)--(2.9) on $\mathcal{D}$. -/
theorem explicitSolution_isAzimuthalACCSolution {d Ω g P_atm τ₀ : ℝ}
    {ρ : ℝ × ℝ → ℝ} {ν : ℝ → ℝ}
    (hd : 0 < d) (hρ_c2 : ContDiff ℝ 2 ρ) (hρ_pos : ∀ y z, 0 < ρ (y, z))
    (hν_c2 : ContDiff ℝ 2 ν) (hν_pos : ∀ z, 0 < ν z) :
    IsAzimuthalACCSolution d Ω g P_atm τ₀ ρ ν
      (fun p ↦ recoveredForcing d Ω g P_atm τ₀ ρ ν p.1 p.2)
      (fun q ↦ explicitVelocity d τ₀ ρ ν q.2.1 q.2.2)
      (fun q ↦ explicitPressure d Ω g P_atm τ₀ ρ ν q.2.1 q.2.2) := by
  let uExp : ℝ × ℝ × ℝ → ℝ := fun q ↦ explicitVelocity d τ₀ ρ ν q.2.1 q.2.2
  let PExp : ℝ × ℝ × ℝ → ℝ := fun q ↦ explicitPressure d Ω g P_atm τ₀ ρ ν q.2.1 q.2.2
  have hu2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ explicitVelocity d τ₀ ρ ν p.1 p.2) :=
    contDiff_explicitVelocity hρ_c2 hρ_pos hν_c2 hν_pos
  have hP2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ explicitPressure d Ω g P_atm τ₀ ρ ν p.1 p.2) :=
    contDiff_explicitPressure hρ_c2 hρ_pos hν_c2 hν_pos
  have hu_c2 : ContDiffOn ℝ 2 uExp (fluidDomain d) :=
    (hu2.comp (contDiff_snd.fst.prodMk contDiff_snd.snd)).contDiffOn
  have hP_c2 : ContDiffOn ℝ 2 PExp (fluidDomain d) :=
    (hP2.comp (contDiff_snd.fst.prodMk contDiff_snd.snd)).contDiffOn
  have hinv_cont : Continuous (fun ζ : ℝ ↦ (ν ζ)⁻¹) :=
    hν_c2.continuous.inv₀ fun ζ ↦ (hν_pos ζ).ne'
  have huz : ∀ x y z, z ∈ Set.Icc (-d) 0 →
      partialZ d uExp (x, y, z) = (τ₀ / ρ (y, 0)) * (ν z)⁻¹ := by
    intro x y z hz
    have hderiv : HasDerivAt (fun z' ↦ uExp (x, y, z')) ((τ₀ / ρ (y, 0)) * (ν z)⁻¹) z := by
      have heq : (fun z' ↦ uExp (x, y, z')) =
          fun z' ↦ (τ₀ / ρ (y, 0)) * ∫ ζ in (-d)..z', (ν ζ)⁻¹ := by
        funext z'; exact explicitVelocity_def d τ₀ ρ ν y z'
      rw [heq]
      exact (intervalIntegral.integral_hasDerivAt_right
        (hinv_cont.intervalIntegrable (-d) z)
        (hinv_cont.stronglyMeasurableAtFilter _ _)
        hinv_cont.continuousAt).const_mul (τ₀ / ρ (y, 0))
    exact partialZ_eq_of_hasDerivAt hd hz hderiv
  have hstress : ∀ x y z, z ∈ Set.Icc (-d) 0 →
      ν z * partialZ d uExp (x, y, z) = τ₀ / ρ (y, 0) := by
    intro x y z hz
    rw [huz x y z hz]
    field_simp [(hν_pos z).ne']
  refine isAzimuthalACCSolution_of_equations hu_c2 hP_c2 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x y z hz
    have hPx : partialX PExp (x, y, z) = 0 :=
      partialX_eq_zero_of_const (c := PExp (0, y, z)) fun _ ↦ rfl
    have hzz : partialZ d (fun q ↦ ν q.2.2 * partialZ d uExp q) (x, y, z) = 0 :=
      partialZ_eq_zero_of_const_on hd hz (c := τ₀ / ρ (y, 0)) fun z' hz' ↦ hstress x y z' hz'
    rw [hPx, hzz]
    ring
  · intro x y z _
    have hPy : partialY PExp (x, y, z) = partialY PExp (0, y, z) := by
      rw [partialY_def, partialY_def]
    rw [hPy, recoveredForcing_def]
    dsimp [uExp, PExp]
    ring
  · intro x y z hz
    have hPz : partialZ d PExp (x, y, z) =
        Real.sqrt 2 * Ω * (ρ (y, z) * uExp (x, y, z)) - g * ρ (y, z) := by
      have heq : (fun z' ↦ PExp (x, y, z')) =
          fun z' ↦
            Real.sqrt 2 * Ω * (∫ ζ in (0 : ℝ)..z', ρ (y, ζ) * explicitVelocity d τ₀ ρ ν y ζ) -
              g * (∫ ζ in (0 : ℝ)..z', ρ (y, ζ)) + P_atm := by
        funext z'; exact explicitPressure_def d Ω g P_atm τ₀ ρ ν y z'
      have hc1 : Continuous (fun ζ : ℝ ↦ ρ (y, ζ) * explicitVelocity d τ₀ ρ ν y ζ) :=
        (hρ_c2.continuous.comp (continuous_const.prodMk continuous_id)).mul
          (hu2.continuous.comp (continuous_const.prodMk continuous_id))
      have hc2 : Continuous (fun ζ : ℝ ↦ ρ (y, ζ)) :=
        hρ_c2.continuous.comp (continuous_const.prodMk continuous_id)
      have hd1 := (intervalIntegral.integral_hasDerivAt_right
        (hc1.intervalIntegrable 0 z) (hc1.stronglyMeasurableAtFilter _ _)
        hc1.continuousAt).const_mul (Real.sqrt 2 * Ω)
      have hd2 := (intervalIntegral.integral_hasDerivAt_right
        (hc2.intervalIntegrable 0 z) (hc2.stronglyMeasurableAtFilter _ _)
        hc2.continuousAt).const_mul g
      have hderiv : HasDerivAt (fun z' ↦ PExp (x, y, z'))
          (Real.sqrt 2 * Ω * (ρ (y, z) * uExp (x, y, z)) - g * ρ (y, z)) z := by
        rw [heq]
        simpa only [uExp, Pi.sub_apply] using (hd1.sub hd2).add_const P_atm
      exact partialZ_eq_of_hasDerivAt hd hz hderiv
    rw [hPz]
    have hρne := (hρ_pos y z).ne'
    field_simp [hρne]
    ring
  · intro x y z _
    exact partialX_eq_zero_of_const (c := uExp (0, y, z)) fun _ ↦ rfl
  · intro x y
    dsimp [uExp]
    rw [explicitVelocity_def, intervalIntegral.integral_same, mul_zero]
  · intro x y
    dsimp [PExp]
    simp [explicitPressure_def]
  · intro x y
    have h0mem : (0 : ℝ) ∈ Set.Icc (-d) 0 := ⟨by linarith, le_rfl⟩
    rw [windStress_def, mul_assoc, hstress x y 0 h0mem]
    exact mul_div_cancel₀ τ₀ (hρ_pos y 0).ne'

private lemma isAzimuthalACCSolution_congr {d Ω g P_atm τ₀ : ℝ} {ρ : ℝ × ℝ → ℝ} {ν : ℝ → ℝ}
    {F₁ F₂ : ℝ × ℝ → ℝ} {u₁ u₂ P₁ P₂ : ℝ × ℝ × ℝ → ℝ}
    (hd : 0 < d)
    (hF : ∀ y z, z ∈ Set.Icc (-d) 0 → F₁ (y, z) = F₂ (y, z))
    (hu : ∀ x y z, z ∈ Set.Icc (-d) 0 → u₁ (x, y, z) = u₂ (x, y, z))
    (hP : ∀ x y z, z ∈ Set.Icc (-d) 0 → P₁ (x, y, z) = P₂ (x, y, z))
    (hsol : IsAzimuthalACCSolution d Ω g P_atm τ₀ ρ ν F₂ u₂ P₂) :
    IsAzimuthalACCSolution d Ω g P_atm τ₀ ρ ν F₁ u₁ P₁ := by
  have h0mem : (0 : ℝ) ∈ Set.Icc (-d) 0 := ⟨by linarith, le_rfl⟩
  have hdmem : (-d : ℝ) ∈ Set.Icc (-d) 0 := ⟨le_rfl, by linarith⟩
  have huz : ∀ x y z, z ∈ Set.Icc (-d) 0 →
      partialZ d u₁ (x, y, z) = partialZ d u₂ (x, y, z) := by
    intro x y z hz
    rw [partialZ_def, partialZ_def]
    exact derivWithin_congr (fun z' hz' ↦ hu x y z' hz') (hu x y z hz)
  refine isAzimuthalACCSolution_of_equations
    (hsol.contDiffOn_u.congr fun q hq ↦ hu q.1 q.2.1 q.2.2 (mem_fluidDomain_iff.mp hq))
    (hsol.contDiffOn_P.congr fun q hq ↦ hP q.1 q.2.1 q.2.2 (mem_fluidDomain_iff.mp hq))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x y z hz
    have hPx : partialX P₁ (x, y, z) = partialX P₂ (x, y, z) := by
      rw [partialX_def, partialX_def]; congr 1; funext x'; exact hP x' y z hz
    have hzz : partialZ d (fun q ↦ ν q.2.2 * partialZ d u₁ q) (x, y, z) =
        partialZ d (fun q ↦ ν q.2.2 * partialZ d u₂ q) (x, y, z) := by
      rw [partialZ_def, partialZ_def]
      refine derivWithin_congr (fun z' hz' ↦ ?_) ?_
      · rw [huz x y z' hz']
      · rw [huz x y z hz]
    rw [hPx, hzz]; exact hsol.momentumX hz
  · intro x y z hz
    have hPy : partialY P₁ (x, y, z) = partialY P₂ (x, y, z) := by
      rw [partialY_def, partialY_def]; congr 1; funext y'; exact hP x y' z hz
    rw [hu x y z hz, hPy, hF y z hz]; exact hsol.momentumY hz
  · intro x y z hz
    have hPz : partialZ d P₁ (x, y, z) = partialZ d P₂ (x, y, z) := by
      rw [partialZ_def, partialZ_def]
      exact derivWithin_congr (fun z' hz' ↦ hP x y z' hz') (hP x y z hz)
    rw [hu x y z hz, hPz]; exact hsol.momentumZ hz
  · intro x y z hz
    have hux : partialX u₁ (x, y, z) = partialX u₂ (x, y, z) := by
      rw [partialX_def, partialX_def]; congr 1; funext x'; exact hu x' y z hz
    rw [hux]; exact hsol.continuity hz
  · intro x y; rw [hu x y (-d) hdmem]; exact hsol.bottom_vel x y
  · intro x y; rw [hP x y 0 h0mem]; exact hsol.surf_pressure x y
  · intro x y
    rw [windStress_def, huz x y 0 h0mem, ← windStress_def]
    exact hsol.surf_windStress x y

/-- Complete characterization of $C^2$ solutions $(u, P)$ and forcing $F$ of the stratified
azimuthal ACC boundary-value problem (2.3)--(2.9) on $\mathcal{D}$ (Theorem 3.1). -/
theorem azimuthalACCSolution_iff {d Ω g P_atm τ₀ : ℝ} {ρ : ℝ × ℝ → ℝ} {ν : ℝ → ℝ}
    {F : ℝ × ℝ → ℝ} {u P : ℝ × ℝ × ℝ → ℝ}
    (hd : 0 < d) (hρ_c2 : ContDiff ℝ 2 ρ) (hρ_pos : ∀ y z, 0 < ρ (y, z))
    (hν_c2 : ContDiff ℝ 2 ν) (hν_pos : ∀ z, 0 < ν z) :
    IsAzimuthalACCSolution d Ω g P_atm τ₀ ρ ν F u P ↔
      (∀ y z, z ∈ Set.Icc (-d) 0 → F (y, z) = recoveredForcing d Ω g P_atm τ₀ ρ ν y z) ∧
      (∀ x y z, z ∈ Set.Icc (-d) 0 → u (x, y, z) = explicitVelocity d τ₀ ρ ν y z) ∧
      (∀ x y z, z ∈ Set.Icc (-d) 0 → P (x, y, z) = explicitPressure d Ω g P_atm τ₀ ρ ν y z) := by
  refine ⟨fun hsol ↦ solution_formulas_of_isAzimuthalACCSolution hd
    (fun y ↦ (hρ_pos y 0).ne')
    (fun y z _ ↦ (hρ_pos y z).ne')
    (fun y ↦ (hρ_c2.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
    ((hν_c2.differentiable (by norm_num)).differentiableOn)
    (fun z _ ↦ (hν_pos z).ne') hsol, ?_⟩
  rintro ⟨hF, hu, hP⟩
  exact isAzimuthalACCSolution_congr hd hF hu hP
    (explicitSolution_isAzimuthalACCSolution hd hρ_c2 hρ_pos hν_c2 hν_pos)

end Existence

section NonVacuity

/-- Concrete non-vacuity witness showing all hypotheses and conclusions of Theorem 3.1 hold
jointly for a non-trivial $(y, z)$-stratified density $\rho(y, z) = 2 + \frac{1}{2}\sin y +
\frac{1}{2}\cos z$, depth-dependent eddy viscosity $\nu(z) = 2 + \sin z$, and non-zero surface
wind stress $\tau_0 = 1$. -/
theorem exists_stratified_acc_solution_example :
    ∃ (d Ω g P_atm τ₀ : ℝ) (ρ : ℝ × ℝ → ℝ) (ν : ℝ → ℝ) (F : ℝ × ℝ → ℝ)
      (u P : ℝ × ℝ × ℝ → ℝ),
      0 < d ∧ τ₀ ≠ 0 ∧
      ContDiff ℝ 2 ρ ∧ (∀ y z, 0 < ρ (y, z)) ∧
      ContDiff ℝ 2 ν ∧ (∀ z, 0 < ν z) ∧
      ρ (0, 0) ≠ ρ (Real.pi / 2, 0) ∧
      ρ (0, 0) ≠ ρ (0, Real.pi / 2) ∧
      ν 0 ≠ ν (Real.pi / 2) ∧
      IsAzimuthalACCSolution d Ω g P_atm τ₀ ρ ν F u P := by
  let ρ : ℝ × ℝ → ℝ := fun p ↦ 2 + Real.sin p.1 / 2 + Real.cos p.2 / 2
  let ν : ℝ → ℝ := fun z ↦ 2 + Real.sin z
  have hρ_c2 : ContDiff ℝ 2 ρ :=
    (contDiff_const.add ((Real.contDiff_sin.comp contDiff_fst).div_const 2)).add
      ((Real.contDiff_cos.comp contDiff_snd).div_const 2)
  have hρ_pos : ∀ y z, 0 < ρ (y, z) := fun y z ↦ by
    dsimp [ρ]
    linarith [Real.neg_one_le_sin y, Real.neg_one_le_cos z]
  have hν_c2 : ContDiff ℝ 2 ν := contDiff_const.add Real.contDiff_sin
  have hν_pos : ∀ z, 0 < ν z := fun z ↦ by
    dsimp [ν]
    linarith [Real.neg_one_le_sin z]
  refine ⟨1, 1, 10, 1, 1, ρ, ν,
    (fun p ↦ recoveredForcing 1 1 10 1 1 ρ ν p.1 p.2),
    (fun q ↦ explicitVelocity 1 1 ρ ν q.2.1 q.2.2),
    (fun q ↦ explicitPressure 1 1 10 1 1 ρ ν q.2.1 q.2.2),
    zero_lt_one, one_ne_zero, hρ_c2, hρ_pos, hν_c2, hν_pos, ?_, ?_, ?_,
    explicitSolution_isAzimuthalACCSolution zero_lt_one hρ_c2 hρ_pos hν_c2 hν_pos⟩
  · dsimp [ρ]
    rw [Real.sin_zero, Real.cos_zero, Real.sin_pi_div_two]
    norm_num
  · dsimp [ρ]
    rw [Real.sin_zero, Real.cos_zero, Real.cos_pi_div_two]
    norm_num
  · dsimp [ν]
    rw [Real.sin_zero, Real.sin_pi_div_two]
    norm_num

end NonVacuity

end

end Papers.arxiv_2010_09389
