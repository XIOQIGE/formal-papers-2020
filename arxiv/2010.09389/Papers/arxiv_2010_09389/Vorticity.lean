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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Defs.Basic
public import Papers.arxiv_2010_09389.Model

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Vorticity of the Stratified Purely Azimuthal Antarctic Circumpolar Current

Formalizes the three-dimensional vorticity computation and non-vanishing analysis for the explicit
steady stratified purely azimuthal Antarctic Circumpolar Current (ACC) velocity profile.

## Main declarations

- `Papers.arxiv_2010_09389.curl3D`: three-dimensional curl operator
  $\nabla \times \mathbf{V} = (V^{(3)}_y - V^{(2)}_z, V^{(1)}_z - V^{(3)}_x,
  V^{(2)}_x - V^{(1)}_y)$ on $\mathcal{D} = \mathbb{R}^2 \times [-d, 0]$.
- `Papers.arxiv_2010_09389.azimuthalVelocityVec`: three-dimensional purely azimuthal velocity
  field $\mathbf{u}(x, y, z) = (u(x, y, z), 0, 0)$.
- `Papers.arxiv_2010_09389.curl3D_azimuthalVelocityVec`: reduction of the curl of a purely
  azimuthal flow $(u, 0, 0)$ to $(0, u_z, -u_y)$.
- `Papers.arxiv_2010_09389.partialZ_explicitVelocity` and
  `Papers.arxiv_2010_09389.partialY_explicitVelocity`: vertical and meridional partial
  derivatives of the explicit velocity profile.
- `Papers.arxiv_2010_09389.vorticity_explicitVelocity`: explicit formula for the vorticity vector
  of the stratified azimuthal flow.
- `Papers.arxiv_2010_09389.vorticity_stratified_nonvanishing`: non-vanishing of both the second
  (vertical-shear) and third (meridional-shear) vorticity components when $\tau_0 \neq 0$,
  $\rho_y(y, 0) \neq 0$, $\nu > 0$, and $z \in (-d, 0]$.
- `Papers.arxiv_2010_09389.vorticity_homogeneous_third_eq_zero` and
  `Papers.arxiv_2010_09389.vorticity_const_surfaceDensity_third_eq_zero`: vanishing of the third
  vorticity component in the homogeneous (latitudinally constant surface density) regime.

## Source correspondence

- `arXiv:2010.09389v1`, Section 3, Remark 3.2 (contrasting stratified flows with the homogeneous
  case of Quirchmayr, *Monatsh. Math.* 187(3), 565--572, 2018).
-/

namespace Papers.arxiv_2010_09389

public section

/-- Three-dimensional curl $\nabla \times \mathbf{V} = (V^{(3)}_y - V^{(2)}_z,
V^{(1)}_z - V^{(3)}_x, V^{(2)}_x - V^{(1)}_y)$ on the fluid domain
$\mathcal{D} = \mathbb{R}^2 \times [-d, 0]$. -/
noncomputable def curl3D (d : ℝ) (V : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (partialY (fun q ↦ (V q).2.2) p - partialZ d (fun q ↦ (V q).2.1) p,
   partialZ d (fun q ↦ (V q).1) p - partialX (fun q ↦ (V q).2.2) p,
   partialX (fun q ↦ (V q).2.1) p - partialY (fun q ↦ (V q).1) p)

theorem curl3D_def (d : ℝ) (V : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (p : ℝ × ℝ × ℝ) :
    curl3D d V p =
      (partialY (fun q ↦ (V q).2.2) p - partialZ d (fun q ↦ (V q).2.1) p,
       partialZ d (fun q ↦ (V q).1) p - partialX (fun q ↦ (V q).2.2) p,
       partialX (fun q ↦ (V q).2.1) p - partialY (fun q ↦ (V q).1) p) := by
  unfold curl3D; rfl

/-- Three-dimensional purely azimuthal velocity vector field $\mathbf{u}(x, y, z) = (u(x, y, z),
0, 0)$ with vanishing meridional and vertical components. -/
def azimuthalVelocityVec (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (u p, 0, 0)

theorem azimuthalVelocityVec_def (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    azimuthalVelocityVec u p = (u p, 0, 0) := by
  unfold azimuthalVelocityVec; rfl

private lemma partialX_const_zero (c : ℝ) (p : ℝ × ℝ × ℝ) :
    partialX (fun _ ↦ c) p = 0 :=
  partialX_eq_of_hasDerivAt (hasDerivAt_const p.1 c)

private lemma partialY_const_zero (c : ℝ) (p : ℝ × ℝ × ℝ) :
    partialY (fun _ ↦ c) p = 0 :=
  partialY_eq_of_hasDerivAt (hasDerivAt_const p.2.1 c)

private lemma partialZ_const_zero (d c : ℝ) (p : ℝ × ℝ × ℝ) :
    partialZ d (fun _ ↦ c) p = 0 := by
  rw [partialZ_def]
  exact congrFun (derivWithin_const _ _) _

/-- For a purely azimuthal velocity field $\mathbf{u} = (u, 0, 0)$, the three-dimensional
vorticity vector reduces to $\nabla \times \mathbf{u} = (0, u_z, -u_y)$. -/
theorem curl3D_azimuthalVelocityVec {d : ℝ} {u : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ} :
    curl3D d (azimuthalVelocityVec u) p = (0, partialZ d u p, -partialY u p) := by
  rw [curl3D_def]
  have h1 : (fun q ↦ (azimuthalVelocityVec u q).1) = u := by
    ext q; rw [azimuthalVelocityVec_def]
  have h21 : (fun q ↦ (azimuthalVelocityVec u q).2.1) = fun _ ↦ 0 := by
    ext q; rw [azimuthalVelocityVec_def]
  have h22 : (fun q ↦ (azimuthalVelocityVec u q).2.2) = fun _ ↦ 0 := by
    ext q; rw [azimuthalVelocityVec_def]
  rw [h1, h21, h22, partialY_const_zero, partialZ_const_zero, partialX_const_zero]
  ring_nf

/-- Vertical partial derivative of the explicit azimuthal velocity profile:
$$u_z(y, z) = \frac{\tau_0}{\rho(y, 0)\,\nu(z)} \quad \text{for } z \in [-d, 0].$$ -/
theorem partialZ_explicitVelocity {d τ₀ : ℝ} {ρ : ℝ × ℝ → ℝ} {ν : ℝ → ℝ}
    (hd : 0 < d) (hν_cont : ContinuousOn ν (Set.Icc (-d) 0))
    (hν_ne : ∀ ζ ∈ Set.Icc (-d) 0, ν ζ ≠ 0)
    {x y z : ℝ} (hz : z ∈ Set.Icc (-d) 0) :
    partialZ d (fun q ↦ explicitVelocity d τ₀ ρ ν q.2.1 q.2.2) (x, y, z) =
      τ₀ / (ρ (y, 0) * ν z) := by
  have hg_cont : ContinuousOn (fun ζ ↦ (ν ζ)⁻¹) (Set.Icc (-d) 0) :=
    hν_cont.inv₀ hν_ne
  have hg_int : IntervalIntegrable (fun ζ ↦ (ν ζ)⁻¹) MeasureTheory.volume (-d) z := by
    refine (hg_cont.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hz.1]
    exact Set.Icc_subset_Icc_right hz.2
  have : Fact (z ∈ Set.Icc (-d) 0) := ⟨hz⟩
  have hg_meas : StronglyMeasurableAtFilter (fun ζ ↦ (ν ζ)⁻¹) (nhdsWithin z (Set.Icc (-d) 0)) :=
    hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc z
  have hint_deriv : HasDerivWithinAt (fun z' ↦ ∫ ζ in (-d)..z', (ν ζ)⁻¹)
      (ν z)⁻¹ (Set.Icc (-d) 0) z :=
    intervalIntegral.integral_hasDerivWithinAt_right hg_int hg_meas (hg_cont z hz)
  have hprod : HasDerivWithinAt
      (fun z' ↦ explicitVelocity d τ₀ ρ ν (x, y, z').2.1 (x, y, z').2.2)
      ((τ₀ / ρ (y, 0)) * (ν z)⁻¹) (Set.Icc (-d) 0) z := by
    simpa only [explicitVelocity_def] using hint_deriv.const_mul (τ₀ / ρ (y, 0))
  rw [partialZ_eq_of_hasDerivWithinAt hd (p := (x, y, z)) hz hprod]
  ring

/-- Meridional partial derivative of the explicit azimuthal velocity profile:
$$u_y(y, z) = -\frac{\tau_0\,\rho_y(y, 0)}{\rho(y, 0)^2}
  \int_{-d}^z \frac{\mathrm{d}\zeta}{\nu(\zeta)}.$$ -/
theorem partialY_explicitVelocity {d τ₀ : ℝ} {ρ : ℝ × ℝ → ℝ} {ν : ℝ → ℝ}
    {x y z : ℝ} (hρ_diff : DifferentiableAt ℝ (fun y' ↦ ρ (y', 0)) y)
    (hρ_ne : ρ (y, 0) ≠ 0) :
    partialY (fun q ↦ explicitVelocity d τ₀ ρ ν q.2.1 q.2.2) (x, y, z) =
      -(τ₀ * deriv (fun y' ↦ ρ (y', 0)) y / ρ (y, 0) ^ 2) * ∫ ζ in (-d)..z, (ν ζ)⁻¹ := by
  have hinv : HasDerivAt (fun y' ↦ τ₀ / ρ (y', 0))
      (τ₀ * (-deriv (fun y' ↦ ρ (y', 0)) y / ρ (y, 0) ^ 2)) y := by
    simpa only [Pi.inv_apply, div_eq_mul_inv] using
      (hρ_diff.hasDerivAt.inv hρ_ne).const_mul τ₀
  have hprod : HasDerivAt
      (fun y' ↦ explicitVelocity d τ₀ ρ ν (x, y', z).2.1 (x, y', z).2.2)
      ((τ₀ * (-deriv (fun y' ↦ ρ (y', 0)) y / ρ (y, 0) ^ 2)) * ∫ ζ in (-d)..z, (ν ζ)⁻¹) y := by
    simpa only [explicitVelocity_def] using hinv.mul_const (∫ ζ in (-d)..z, (ν ζ)⁻¹)
  rw [partialY_eq_of_hasDerivAt (p := (x, y, z)) hprod]
  ring

/-- Explicit vorticity vector associated with the stratified purely azimuthal flow:
$$\nabla \times (u, 0, 0) = \left(0,\; \frac{\tau_0}{\rho(y, 0)\,\nu(z)},\;
\frac{\tau_0\,\rho_y(y, 0)}{\rho(y, 0)^2}\int_{-d}^z \frac{\mathrm{d}\zeta}{\nu(\zeta)}\right).$$ -/
theorem vorticity_explicitVelocity {d τ₀ : ℝ} {ρ : ℝ × ℝ → ℝ} {ν : ℝ → ℝ}
    (hd : 0 < d) (hν_cont : ContinuousOn ν (Set.Icc (-d) 0))
    (hν_ne : ∀ ζ ∈ Set.Icc (-d) 0, ν ζ ≠ 0)
    {x y z : ℝ} (hz : z ∈ Set.Icc (-d) 0)
    (hρ_diff : DifferentiableAt ℝ (fun y' ↦ ρ (y', 0)) y) (hρ_ne : ρ (y, 0) ≠ 0) :
    curl3D d (azimuthalVelocityVec (fun q ↦ explicitVelocity d τ₀ ρ ν q.2.1 q.2.2)) (x, y, z) =
      (0, τ₀ / (ρ (y, 0) * ν z),
       (τ₀ * deriv (fun y' ↦ ρ (y', 0)) y / ρ (y, 0) ^ 2) * ∫ ζ in (-d)..z, (ν ζ)⁻¹) := by
  rw [curl3D_azimuthalVelocityVec,
    partialZ_explicitVelocity hd hν_cont hν_ne hz,
    partialY_explicitVelocity hρ_diff hρ_ne]
  simp only [Prod.mk.injEq, true_and]
  ring

/-- In the stratified setting ($\rho_y(y, 0) \neq 0$) with non-vanishing surface wind stress
($\tau_0 \neq 0$) and positive eddy viscosity ($\nu > 0$ on $[-d, 0]$), both the second
(vertical-shear) and third (meridional-shear) components of the vorticity vector are non-zero at
every depth $z \in (-d, 0]$. -/
theorem vorticity_stratified_nonvanishing {d τ₀ : ℝ} {ρ : ℝ × ℝ → ℝ} {ν : ℝ → ℝ}
    (hd : 0 < d) (hτ₀ : τ₀ ≠ 0) {x y z : ℝ}
    (hρ_ne : ρ (y, 0) ≠ 0) (hρ_diff : DifferentiableAt ℝ (fun y' ↦ ρ (y', 0)) y)
    (hρ_deriv : deriv (fun y' ↦ ρ (y', 0)) y ≠ 0)
    (hν_cont : ContinuousOn ν (Set.Icc (-d) 0))
    (hν_pos : ∀ ζ ∈ Set.Icc (-d) 0, 0 < ν ζ)
    (hz : z ∈ Set.Ioc (-d) 0) :
    (curl3D d (azimuthalVelocityVec (fun q ↦ explicitVelocity d τ₀ ρ ν q.2.1 q.2.2))
        (x, y, z)).2.1 ≠ 0 ∧
      (curl3D d (azimuthalVelocityVec (fun q ↦ explicitVelocity d τ₀ ρ ν q.2.1 q.2.2))
        (x, y, z)).2.2 ≠ 0 := by
  have hz_Icc : z ∈ Set.Icc (-d) 0 := Set.Ioc_subset_Icc_self hz
  have hν_ne : ∀ ζ ∈ Set.Icc (-d) 0, ν ζ ≠ 0 := fun ζ hζ ↦ (hν_pos ζ hζ).ne'
  rw [vorticity_explicitVelocity hd hν_cont hν_ne hz_Icc hρ_diff hρ_ne]
  refine ⟨div_ne_zero hτ₀ (mul_ne_zero hρ_ne (hν_ne z hz_Icc)), ?_⟩
  have hint_pos : 0 < ∫ ζ in (-d)..z, (ν ζ)⁻¹ := by
    refine intervalIntegral.integral_pos hz.1
      ((hν_cont.inv₀ hν_ne).mono (Set.Icc_subset_Icc_right hz.2))
      (fun ζ hζ ↦ inv_nonneg.mpr (hν_pos ζ ⟨hζ.1.le, hζ.2.trans hz.2⟩).le)
      ⟨z, ⟨hz.1.le, le_rfl⟩, inv_pos.mpr (hν_pos z hz_Icc)⟩
  exact mul_ne_zero (div_ne_zero (mul_ne_zero hτ₀ hρ_deriv) (pow_ne_zero 2 hρ_ne))
    hint_pos.ne'

/-- When the surface density has vanishing meridional derivative ($\rho_y(y, 0) = 0$), the third
vorticity component vanishes identically, recovering the homogeneous-flow vorticity structure
$\nabla \times \mathbf{u} = (0, u_z, 0)$ of Quirchmayr (2018). -/
theorem vorticity_homogeneous_third_eq_zero {d τ₀ : ℝ} {ρ : ℝ × ℝ → ℝ} {ν : ℝ → ℝ}
    {x y z : ℝ} (hρ_diff : DifferentiableAt ℝ (fun y' ↦ ρ (y', 0)) y)
    (hρ_ne : ρ (y, 0) ≠ 0) (hρ_deriv : deriv (fun y' ↦ ρ (y', 0)) y = 0) :
    (curl3D d (azimuthalVelocityVec (fun q ↦ explicitVelocity d τ₀ ρ ν q.2.1 q.2.2))
      (x, y, z)).2.2 = 0 := by
  rw [curl3D_azimuthalVelocityVec,
    partialY_explicitVelocity hρ_diff hρ_ne, hρ_deriv]
  ring

/-- When the surface density $y' \mapsto \rho(y', 0)$ is identically equal to a constant $\rho_0$,
the third component of the vorticity vector vanishes everywhere. -/
theorem vorticity_const_surfaceDensity_third_eq_zero {d τ₀ ρ₀ : ℝ} {ρ : ℝ × ℝ → ℝ}
    {ν : ℝ → ℝ} (hρ_const : ∀ y', ρ (y', 0) = ρ₀) (x y z : ℝ) :
    (curl3D d (azimuthalVelocityVec (fun q ↦ explicitVelocity d τ₀ ρ ν q.2.1 q.2.2))
      (x, y, z)).2.2 = 0 := by
  have hy : partialY (fun q ↦ explicitVelocity d τ₀ ρ ν q.2.1 q.2.2) (x, y, z) = 0 := by
    have hconst : (fun y' ↦ explicitVelocity d τ₀ ρ ν (x, y', z).2.1 (x, y', z).2.2) =
        fun _ ↦ (τ₀ / ρ₀) * ∫ ζ in (-d)..z, (ν ζ)⁻¹ := by
      ext y'
      rw [explicitVelocity_def, hρ_const]
    rw [partialY_def, hconst, deriv_const]
  rw [curl3D_azimuthalVelocityVec, hy, neg_zero]

end

end Papers.arxiv_2010_09389
