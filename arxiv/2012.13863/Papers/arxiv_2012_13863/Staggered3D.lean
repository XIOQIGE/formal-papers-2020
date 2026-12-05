module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Longfei Gao, Omar Ghattas, and David Keyes, "Nonuniform 3D finite difference elastic wave
simulation on staggered grids", arXiv:2012.13863 (v1), https://arxiv.org/abs/2012.13863v1.
Original paper copyright (c) 2020 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.NumericalAnalysis.SummationByParts.StaggeredGrid
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Three-Dimensional Staggered-Grid Elastic Wave SBP-SAT Discretization

Formalization of Section 2.4 of Longfei Gao, Omar Ghattas, and David
Keyes, *"Nonuniform 3D finite difference elastic wave simulation on staggered grids"*,
`arXiv:2012.13863v1`.

## Main declarations

* **1D directional operators & 3D sub-grid carriers**: `StaggeredDir1D`, `StaggeredDir1D.IsSBP`,
  `StaggeredDir1D.IsPeriodic`, `Grid3DOps`, `Grid3DOps.IsSBP`, `StaggeredWaveField` (with
  `AddCommGroup` and `Module ℝ` instances), 9 diagonal 3D norm matrices (`norm3DVx`, ...,
  `norm3DSxz`) and weight vectors (`weight3DVx`, ...), and 18 directional 3D difference operators
  (`diff3DSxxX`, ..., `diff3DVzZ`).
* **Material parameters, compliance/stiffness equivalence & discrete energy**:
  `IsotropicMedium3D`, `homogeneousMedium3D`, `IsotropicMedium3D.IsPhysical`,
  `sDiagN`, `sOffN`, `discreteElasticEnergy3D`, `discreteElasticEnergy3D_nonneg`,
  `discreteElasticEnergy3D_eq_zero_iff`, `einstein_shear_compliance_identity`,
  `normalCompliance3x3`, `normalStiffness3x3`.
* **Parameterized `z`-derivative hook, boundary fluxes & energy balance**: `ZDerivApprox`,
  `standardZDerivApprox`, `IsElasticODEStep`, `IsElasticStiffnessODEStep`,
  `isElasticODEStep_iff_stiffness`, `yzFaceFlux3D`, `xzFaceFlux3D`, `xyFaceFlux3D`,
  `xyFaceFlux3DBottom`, `xyFaceFlux3DTop`, `zVolumePower3D`, `zVolumePower3D_standard`,
  `hasDerivAt_discreteElasticEnergy3D_with_zDeriv`,
  `hasDerivAt_discreteElasticEnergy3D_boundary`.
* **Free-surface SAT penalties and conservation**: `freeSurfaceTopZPenalty`,
  `freeSurfaceBottomZPenalty`, `freeSurfaceBothZDerivApprox`,
  `isElasticODEStep_freeSurfaceBoth_iff_normForm`, `zVolumePower3D_freeSurfaceTop`,
  `zVolumePower3D_freeSurfaceBottom`, `hasDerivAt_discreteElasticEnergy3D_freeSurface`,
  `hasDerivAt_discreteElasticEnergy3D_freeSurface_periodicXY`,
  `discreteElasticEnergy3D_eq_of_freeSurface_periodicXY`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2012.13863v1`):

* Section 2.1:
  `\eqref{Elastic_wave_equation_succinct}`, `\eqref{Elastic_wave_equation_succinct_isotropic}`,
  `\eqref{Elastic_wave_equation_verbose}`, staggered sub-grid layout.
* Section 2.4: `\eqref{Q_definitions}`,
  `\eqref{SBP_norm_matrices_3D}`, `\eqref{SBP_difference_operators_3D}`,
  `\eqref{Semi_discretized_system_succinct}`, `\eqref{3D_discrete_energy}`,
  `\eqref{3D_discrete_energy_time_derivative_boundary}`,
  `\eqref{3D_semi_discretized_system_modified_velocities}`,
  `\eqref{3D_modified_spatial_derivative_approximations_velocities}`.
* Section 3: horizontal periodic boundary conditions combined with
  top/bottom free-surface boundary conditions.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_13863

open scoped Matrix
open NumericalAnalysis.SummationByParts

/-! ### 1. 1D Directional Staggered SBP Building Blocks and 3D Carriers -/

/-- Directional 1D staggered-grid finite-difference and boundary-projection data bundling nodal
quadrature weights `(aN, aM)`, staggered difference matrices `(DN, DM)`, and boundary selectors and
extrapolation vectors `(eL, eR, pL, pR)`. -/
structure StaggeredDir1D (n m : ℕ) where
  /-- Primal-grid (`N`-grid) diagonal quadrature weights. -/
  aN : Fin n → ℝ
  /-- Dual-grid (`M`-grid) diagonal quadrature weights. -/
  aM : Fin m → ℝ
  /-- Primal-to-dual staggered difference matrix `D^N`. -/
  DN : Matrix (Fin m) (Fin n) ℝ
  /-- Dual-to-primal staggered difference matrix `D^M`. -/
  DM : Matrix (Fin n) (Fin m) ℝ
  /-- Left primal boundary selector `E^L`. -/
  eL : Fin n → ℝ
  /-- Right primal boundary selector `E^R`. -/
  eR : Fin n → ℝ
  /-- Left dual boundary extrapolation vector `P^L`. -/
  pL : Fin m → ℝ
  /-- Right dual boundary extrapolation vector `P^R`. -/
  pR : Fin m → ℝ

namespace StaggeredDir1D
/-- Summation-by-parts property for a 1D staggered operator bundle `op : StaggeredDir1D n m`. -/
def IsSBP {n m : ℕ} (op : StaggeredDir1D n m) : Prop :=
  IsStaggeredSBPOperator op.aN op.aM op.DN op.DM op.eL op.eR op.pL op.pR
/-- Unfolding identity for `StaggeredDir1D.IsSBP`. -/
theorem isSBP_def {n m : ℕ} (op : StaggeredDir1D n m) :
    op.IsSBP = IsStaggeredSBPOperator op.aN op.aM op.DN op.DM op.eL op.eR op.pL op.pR := rfl
@[simp, grind =] theorem isSBP_iff {n m : ℕ} (op : StaggeredDir1D n m) :
    op.IsSBP ↔ IsStaggeredSBPOperator op.aN op.aM op.DN op.DM op.eL op.eR op.pL op.pR := Iff.rfl
/-- Periodic staggered SBP property for `op : StaggeredDir1D n m`, requiring vanishing boundary
operators `(eL, eR, pL, pR) = (0, 0, 0, 0)` and `IsPeriodicStaggeredSBP`. -/
def IsPeriodic {n m : ℕ} (op : StaggeredDir1D n m) : Prop :=
  op.eL = 0 ∧ op.eR = 0 ∧ op.pL = 0 ∧ op.pR = 0 ∧ IsPeriodicStaggeredSBP op.aN op.aM op.DN op.DM
/-- Unfolding identity for `StaggeredDir1D.IsPeriodic`. -/
theorem isPeriodic_def {n m : ℕ} (op : StaggeredDir1D n m) :
    op.IsPeriodic = (op.eL = 0 ∧ op.eR = 0 ∧ op.pL = 0 ∧ op.pR = 0 ∧
      IsPeriodicStaggeredSBP op.aN op.aM op.DN op.DM) := rfl
@[simp, grind =] theorem isPeriodic_iff {n m : ℕ} (op : StaggeredDir1D n m) :
    op.IsPeriodic ↔ op.eL = 0 ∧ op.eR = 0 ∧ op.pL = 0 ∧ op.pR = 0 ∧
      IsPeriodicStaggeredSBP op.aN op.aM op.DN op.DM := Iff.rfl
/-- Every periodic 1D staggered operator `op` satisfies `op.IsSBP`. -/
theorem IsPeriodic.isSBP {n m : ℕ} {op : StaggeredDir1D n m} (h : op.IsPeriodic) : op.IsSBP := by
  rcases h with ⟨heL, heR, hpL, hpR, hper⟩; rw [isSBP_iff, heL, heR, hpL, hpR]; exact hper
end StaggeredDir1D

/-- Collection of 1D staggered-grid operators along the `x`, `y`, and `z` coordinate axes of a 3D
cuboid layer. -/
structure Grid3DOps (nx mx ny my nz mz : ℕ) where
  /-- 1D staggered operators along the `x`-axis. -/
  ox : StaggeredDir1D nx mx
  /-- 1D staggered operators along the `y`-axis. -/
  oy : StaggeredDir1D ny my
  /-- 1D staggered operators along the `z`-axis. -/
  oz : StaggeredDir1D nz mz

namespace Grid3DOps
/-- Summation-by-parts property for a 3D tensor-product operator bundle `G`. -/
def IsSBP {nx mx ny my nz mz : ℕ} (G : Grid3DOps nx mx ny my nz mz) : Prop :=
  G.ox.IsSBP ∧ G.oy.IsSBP ∧ G.oz.IsSBP
/-- Unfolding identity for `Grid3DOps.IsSBP`. -/
theorem isSBP_def {nx mx ny my nz mz : ℕ} (G : Grid3DOps nx mx ny my nz mz) :
    G.IsSBP = (G.ox.IsSBP ∧ G.oy.IsSBP ∧ G.oz.IsSBP) := rfl
@[simp, grind =] theorem isSBP_iff {nx mx ny my nz mz : ℕ} (G : Grid3DOps nx mx ny my nz mz) :
    G.IsSBP ↔ G.ox.IsSBP ∧ G.oy.IsSBP ∧ G.oz.IsSBP := Iff.rfl
end Grid3DOps

/-- Discrete 3D elastic velocity-stress state storing the 9 solution fields on their 7 occupied
staggered sub-grids: `(v_x, v_y, v_z)` and `(σ_{xx}, σ_{yy}, σ_{zz}, σ_{xy}, σ_{yz}, σ_{xz})`. -/
@[ext]
structure StaggeredWaveField (nx mx ny my nz mz : ℕ) where
  /-- `x`-velocity component on `M_x × N_y × N_z`. -/
  vx : Fin mx × Fin ny × Fin nz → ℝ
  /-- `y`-velocity component on `N_x × M_y × N_z`. -/
  vy : Fin nx × Fin my × Fin nz → ℝ
  /-- `z`-velocity component on `N_x × N_y × M_z`. -/
  vz : Fin nx × Fin ny × Fin mz → ℝ
  /-- Normal stress component `σ_{xx}` on `N_x × N_y × N_z`. -/
  sxx : Fin nx × Fin ny × Fin nz → ℝ
  /-- Normal stress component `σ_{yy}` on `N_x × N_y × N_z`. -/
  syy : Fin nx × Fin ny × Fin nz → ℝ
  /-- Normal stress component `σ_{zz}` on `N_x × N_y × N_z`. -/
  szz : Fin nx × Fin ny × Fin nz → ℝ
  /-- Shear stress component `σ_{xy}` on `M_x × M_y × N_z`. -/
  sxy : Fin mx × Fin my × Fin nz → ℝ
  /-- Shear stress component `σ_{yz}` on `N_x × M_y × M_z`. -/
  syz : Fin nx × Fin my × Fin mz → ℝ
  /-- Shear stress component `σ_{xz}` on `M_x × N_y × M_z`. -/
  sxz : Fin mx × Fin ny × Fin mz → ℝ

namespace StaggeredWaveField
section Algebra
variable {nx mx ny my nz mz : ℕ}
instance : Zero (StaggeredWaveField nx mx ny my nz mz) := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : Add (StaggeredWaveField nx mx ny my nz mz) :=
  ⟨fun U V ↦ ⟨U.vx + V.vx, U.vy + V.vy, U.vz + V.vz, U.sxx + V.sxx, U.syy + V.syy,
    U.szz + V.szz, U.sxy + V.sxy, U.syz + V.syz, U.sxz + V.sxz⟩⟩
instance : Sub (StaggeredWaveField nx mx ny my nz mz) :=
  ⟨fun U V ↦ ⟨U.vx - V.vx, U.vy - V.vy, U.vz - V.vz, U.sxx - V.sxx, U.syy - V.syy,
    U.szz - V.szz, U.sxy - V.sxy, U.syz - V.syz, U.sxz - V.sxz⟩⟩
instance : Neg (StaggeredWaveField nx mx ny my nz mz) :=
  ⟨fun U ↦ ⟨-U.vx, -U.vy, -U.vz, -U.sxx, -U.syy, -U.szz, -U.sxy, -U.syz, -U.sxz⟩⟩
instance : SMul ℝ (StaggeredWaveField nx mx ny my nz mz) :=
  ⟨fun c U ↦ ⟨c • U.vx, c • U.vy, c • U.vz, c • U.sxx, c • U.syy, c • U.szz,
    c • U.sxy, c • U.syz, c • U.sxz⟩⟩
instance : AddCommGroup (StaggeredWaveField nx mx ny my nz mz) where
  add_assoc a b c := by ext p <;> exact add_assoc _ _ _
  zero_add a := by ext p <;> exact zero_add _
  add_zero a := by ext p <;> exact add_zero _
  neg_add_cancel a := by ext p <;> exact neg_add_cancel _
  add_comm a b := by ext p <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext p <;> exact sub_eq_add_neg _ _
  nsmul := nsmulRec; zsmul := zsmulRec
instance : Module ℝ (StaggeredWaveField nx mx ny my nz mz) where
  one_smul a := by ext p <;> exact one_mul _
  mul_smul r s a := by ext p <;> exact mul_assoc _ _ _
  smul_zero r := by ext p <;> exact mul_zero _
  smul_add r a b := by ext p <;> exact mul_add _ _ _
  add_smul r s a := by ext p <;> exact add_mul _ _ _
  zero_smul a := by ext p <;> exact zero_mul _
end Algebra
end StaggeredWaveField

/-! ### 2. Three-Dimensional Norm Matrices and Finite-Difference Operators -/

section Operators3D
variable {nx mx ny my nz mz : ℕ} (G : Grid3DOps nx mx ny my nz mz)

/-- Nodal 3D quadrature weight vector `a^M_x ⊗ a^N_y ⊗ a^N_z` on the `v_x` sub-grid. -/
def weight3DVx (p : Fin mx × Fin ny × Fin nz) : ℝ := G.ox.aM p.1 * G.oy.aN p.2.1 * G.oz.aN p.2.2
/-- Nodal 3D quadrature weight vector `a^N_x ⊗ a^M_y ⊗ a^N_z` on the `v_y` sub-grid. -/
def weight3DVy (p : Fin nx × Fin my × Fin nz) : ℝ := G.ox.aN p.1 * G.oy.aM p.2.1 * G.oz.aN p.2.2
/-- Nodal 3D quadrature weight vector `a^N_x ⊗ a^N_y ⊗ a^M_z` on the `v_z` sub-grid. -/
def weight3DVz (p : Fin nx × Fin ny × Fin mz) : ℝ := G.ox.aN p.1 * G.oy.aN p.2.1 * G.oz.aM p.2.2
/-- Nodal 3D quadrature weight vector `a^N_x ⊗ a^N_y ⊗ a^N_z` on the normal-stress sub-grid. -/
def weight3DNormal (p : Fin nx × Fin ny × Fin nz) : ℝ := G.ox.aN p.1 * G.oy.aN p.2.1 * G.oz.aN p.2.2
/-- Nodal 3D quadrature weight vector `a^M_x ⊗ a^M_y ⊗ a^N_z` on the `σ_{xy}` sub-grid. -/
def weight3DSxy (p : Fin mx × Fin my × Fin nz) : ℝ := G.ox.aM p.1 * G.oy.aM p.2.1 * G.oz.aN p.2.2
/-- Nodal 3D quadrature weight vector `a^N_x ⊗ a^M_y ⊗ a^M_z` on the `σ_{yz}` sub-grid. -/
def weight3DSyz (p : Fin nx × Fin my × Fin mz) : ℝ := G.ox.aN p.1 * G.oy.aM p.2.1 * G.oz.aM p.2.2
/-- Nodal 3D quadrature weight vector `a^M_x ⊗ a^N_y ⊗ a^M_z` on the `σ_{xz}` sub-grid. -/
def weight3DSxz (p : Fin mx × Fin ny × Fin mz) : ℝ := G.ox.aM p.1 * G.oy.aN p.2.1 * G.oz.aM p.2.2
@[simp, grind =] theorem weight3DVx_apply (p : Fin mx × Fin ny × Fin nz) :
    weight3DVx G p = G.ox.aM p.1 * G.oy.aN p.2.1 * G.oz.aN p.2.2 := rfl
@[simp, grind =] theorem weight3DVy_apply (p : Fin nx × Fin my × Fin nz) :
    weight3DVy G p = G.ox.aN p.1 * G.oy.aM p.2.1 * G.oz.aN p.2.2 := rfl
@[simp, grind =] theorem weight3DVz_apply (p : Fin nx × Fin ny × Fin mz) :
    weight3DVz G p = G.ox.aN p.1 * G.oy.aN p.2.1 * G.oz.aM p.2.2 := rfl
@[simp, grind =] theorem weight3DNormal_apply (p : Fin nx × Fin ny × Fin nz) :
    weight3DNormal G p = G.ox.aN p.1 * G.oy.aN p.2.1 * G.oz.aN p.2.2 := rfl
@[simp, grind =] theorem weight3DSxy_apply (p : Fin mx × Fin my × Fin nz) :
    weight3DSxy G p = G.ox.aM p.1 * G.oy.aM p.2.1 * G.oz.aN p.2.2 := rfl
@[simp, grind =] theorem weight3DSyz_apply (p : Fin nx × Fin my × Fin mz) :
    weight3DSyz G p = G.ox.aN p.1 * G.oy.aM p.2.1 * G.oz.aM p.2.2 := rfl
@[simp, grind =] theorem weight3DSxz_apply (p : Fin mx × Fin ny × Fin mz) :
    weight3DSxz G p = G.ox.aM p.1 * G.oy.aN p.2.1 * G.oz.aM p.2.2 := rfl
/-- 3D diagonal norm matrix `A^{V_x} = A^M_x ⊗ A^N_y ⊗ A^N_z`. -/
def norm3DVx : Matrix (Fin mx × Fin ny × Fin nz) (Fin mx × Fin ny × Fin nz) ℝ :=
  kronecker3 (Matrix.diagonal G.ox.aM) (Matrix.diagonal G.oy.aN) (Matrix.diagonal G.oz.aN)
/-- 3D diagonal norm matrix `A^{V_y} = A^N_x ⊗ A^M_y ⊗ A^N_z`. -/
def norm3DVy : Matrix (Fin nx × Fin my × Fin nz) (Fin nx × Fin my × Fin nz) ℝ :=
  kronecker3 (Matrix.diagonal G.ox.aN) (Matrix.diagonal G.oy.aM) (Matrix.diagonal G.oz.aN)
/-- 3D diagonal norm matrix `A^{V_z} = A^N_x ⊗ A^N_y ⊗ A^M_z`. -/
def norm3DVz : Matrix (Fin nx × Fin ny × Fin mz) (Fin nx × Fin ny × Fin mz) ℝ :=
  kronecker3 (Matrix.diagonal G.ox.aN) (Matrix.diagonal G.oy.aN) (Matrix.diagonal G.oz.aM)
/-- 3D diagonal norm matrix `A^{\Sigma_{xx}} = A^N_x ⊗ A^N_y ⊗ A^N_z`. -/
def norm3DSxx : Matrix (Fin nx × Fin ny × Fin nz) (Fin nx × Fin ny × Fin nz) ℝ :=
  kronecker3 (Matrix.diagonal G.ox.aN) (Matrix.diagonal G.oy.aN) (Matrix.diagonal G.oz.aN)
/-- 3D diagonal norm matrix `A^{\Sigma_{yy}} = A^N_x ⊗ A^N_y ⊗ A^N_z`. -/
def norm3DSyy : Matrix (Fin nx × Fin ny × Fin nz) (Fin nx × Fin ny × Fin nz) ℝ :=
  kronecker3 (Matrix.diagonal G.ox.aN) (Matrix.diagonal G.oy.aN) (Matrix.diagonal G.oz.aN)
/-- 3D diagonal norm matrix `A^{\Sigma_{zz}} = A^N_x ⊗ A^N_y ⊗ A^N_z`. -/
def norm3DSzz : Matrix (Fin nx × Fin ny × Fin nz) (Fin nx × Fin ny × Fin nz) ℝ :=
  kronecker3 (Matrix.diagonal G.ox.aN) (Matrix.diagonal G.oy.aN) (Matrix.diagonal G.oz.aN)
/-- 3D diagonal norm matrix `A^{\Sigma_{xy}} = A^M_x ⊗ A^M_y ⊗ A^N_z`. -/
def norm3DSxy : Matrix (Fin mx × Fin my × Fin nz) (Fin mx × Fin my × Fin nz) ℝ :=
  kronecker3 (Matrix.diagonal G.ox.aM) (Matrix.diagonal G.oy.aM) (Matrix.diagonal G.oz.aN)
/-- 3D diagonal norm matrix `A^{\Sigma_{yz}} = A^N_x ⊗ A^M_y ⊗ A^M_z`. -/
def norm3DSyz : Matrix (Fin nx × Fin my × Fin mz) (Fin nx × Fin my × Fin mz) ℝ :=
  kronecker3 (Matrix.diagonal G.ox.aN) (Matrix.diagonal G.oy.aM) (Matrix.diagonal G.oz.aM)
/-- 3D diagonal norm matrix `A^{\Sigma_{xz}} = A^M_x ⊗ A^N_y ⊗ A^M_z`. -/
def norm3DSxz : Matrix (Fin mx × Fin ny × Fin mz) (Fin mx × Fin ny × Fin mz) ℝ :=
  kronecker3 (Matrix.diagonal G.ox.aM) (Matrix.diagonal G.oy.aN) (Matrix.diagonal G.oz.aM)
/-- Diagonal identity `A^{V_x} = \mathrm{diag}(w^{V_x})`. -/
theorem norm3DVx_eq_diagonal : norm3DVx G = Matrix.diagonal (weight3DVx G) :=
  kronecker3_diagonal _ _ _
/-- Diagonal identity `A^{V_y} = \mathrm{diag}(w^{V_y})`. -/
theorem norm3DVy_eq_diagonal : norm3DVy G = Matrix.diagonal (weight3DVy G) :=
  kronecker3_diagonal _ _ _
/-- Diagonal identity `A^{V_z} = \mathrm{diag}(w^{V_z})`. -/
theorem norm3DVz_eq_diagonal : norm3DVz G = Matrix.diagonal (weight3DVz G) :=
  kronecker3_diagonal _ _ _
/-- Diagonal identity `A^{\Sigma_{xx}} = \mathrm{diag}(w^N)`. -/
theorem norm3DSxx_eq_diagonal : norm3DSxx G = Matrix.diagonal (weight3DNormal G) :=
  kronecker3_diagonal _ _ _
/-- Diagonal identity `A^{\Sigma_{yy}} = \mathrm{diag}(w^N)`. -/
theorem norm3DSyy_eq_diagonal : norm3DSyy G = Matrix.diagonal (weight3DNormal G) :=
  kronecker3_diagonal _ _ _
/-- Diagonal identity `A^{\Sigma_{zz}} = \mathrm{diag}(w^N)`. -/
theorem norm3DSzz_eq_diagonal : norm3DSzz G = Matrix.diagonal (weight3DNormal G) :=
  kronecker3_diagonal _ _ _
/-- Diagonal identity `A^{\Sigma_{xy}} = \mathrm{diag}(w^{\Sigma_{xy}})`. -/
theorem norm3DSxy_eq_diagonal : norm3DSxy G = Matrix.diagonal (weight3DSxy G) :=
  kronecker3_diagonal _ _ _
/-- Diagonal identity `A^{\Sigma_{yz}} = \mathrm{diag}(w^{\Sigma_{yz}})`. -/
theorem norm3DSyz_eq_diagonal : norm3DSyz G = Matrix.diagonal (weight3DSyz G) :=
  kronecker3_diagonal _ _ _
/-- Diagonal identity `A^{\Sigma_{xz}} = \mathrm{diag}(w^{\Sigma_{xz}})`. -/
theorem norm3DSxz_eq_diagonal : norm3DSxz G = Matrix.diagonal (weight3DSxz G) :=
  kronecker3_diagonal _ _ _
/-- 3D difference operator `D^{\Sigma_{xx}}_x = D^N_x ⊗ I^N_y ⊗ I^N_z`. -/
def diff3DSxxX : Matrix (Fin mx × Fin ny × Fin nz) (Fin nx × Fin ny × Fin nz) ℝ :=
  kronecker3 G.ox.DN 1 1
/-- 3D difference operator `D^{\Sigma_{xy}}_y = I^M_x ⊗ D^M_y ⊗ I^N_z`. -/
def diff3DSxyY : Matrix (Fin mx × Fin ny × Fin nz) (Fin mx × Fin my × Fin nz) ℝ :=
  kronecker3 1 G.oy.DM 1
/-- 3D difference operator `D^{\Sigma_{xz}}_z = I^M_x ⊗ I^N_y ⊗ D^M_z`. -/
def diff3DSxzZ : Matrix (Fin mx × Fin ny × Fin nz) (Fin mx × Fin ny × Fin mz) ℝ :=
  kronecker3 1 1 G.oz.DM
/-- 3D difference operator `D^{\Sigma_{xy}}_x = D^M_x ⊗ I^M_y ⊗ I^N_z`. -/
def diff3DSxyX : Matrix (Fin nx × Fin my × Fin nz) (Fin mx × Fin my × Fin nz) ℝ :=
  kronecker3 G.ox.DM 1 1
/-- 3D difference operator `D^{\Sigma_{yy}}_y = I^N_x ⊗ D^N_y ⊗ I^N_z`. -/
def diff3DSyyY : Matrix (Fin nx × Fin my × Fin nz) (Fin nx × Fin ny × Fin nz) ℝ :=
  kronecker3 1 G.oy.DN 1
/-- 3D difference operator `D^{\Sigma_{yz}}_z = I^N_x ⊗ I^M_y ⊗ D^M_z`. -/
def diff3DSyzZ : Matrix (Fin nx × Fin my × Fin nz) (Fin nx × Fin my × Fin mz) ℝ :=
  kronecker3 1 1 G.oz.DM
/-- 3D difference operator `D^{\Sigma_{xz}}_x = D^M_x ⊗ I^N_y ⊗ I^M_z`. -/
def diff3DSxzX : Matrix (Fin nx × Fin ny × Fin mz) (Fin mx × Fin ny × Fin mz) ℝ :=
  kronecker3 G.ox.DM 1 1
/-- 3D difference operator `D^{\Sigma_{yz}}_y = I^N_x ⊗ D^M_y ⊗ I^M_z`. -/
def diff3DSyzY : Matrix (Fin nx × Fin ny × Fin mz) (Fin nx × Fin my × Fin mz) ℝ :=
  kronecker3 1 G.oy.DM 1
/-- 3D difference operator `D^{\Sigma_{zz}}_z = I^N_x ⊗ I^N_y ⊗ D^N_z`. -/
def diff3DSzzZ : Matrix (Fin nx × Fin ny × Fin mz) (Fin nx × Fin ny × Fin nz) ℝ :=
  kronecker3 1 1 G.oz.DN
/-- 3D difference operator `D^{V_x}_x = D^M_x ⊗ I^N_y ⊗ I^N_z`. -/
def diff3DVxX : Matrix (Fin nx × Fin ny × Fin nz) (Fin mx × Fin ny × Fin nz) ℝ :=
  kronecker3 G.ox.DM 1 1
/-- 3D difference operator `D^{V_x}_y = I^M_x ⊗ D^N_y ⊗ I^N_z`. -/
def diff3DVxY : Matrix (Fin mx × Fin my × Fin nz) (Fin mx × Fin ny × Fin nz) ℝ :=
  kronecker3 1 G.oy.DN 1
/-- 3D difference operator `D^{V_x}_z = I^M_x ⊗ I^N_y ⊗ D^N_z`. -/
def diff3DVxZ : Matrix (Fin mx × Fin ny × Fin mz) (Fin mx × Fin ny × Fin nz) ℝ :=
  kronecker3 1 1 G.oz.DN
/-- 3D difference operator `D^{V_y}_x = D^N_x ⊗ I^M_y ⊗ I^N_z`. -/
def diff3DVyX : Matrix (Fin mx × Fin my × Fin nz) (Fin nx × Fin my × Fin nz) ℝ :=
  kronecker3 G.ox.DN 1 1
/-- 3D difference operator `D^{V_y}_y = I^N_x ⊗ D^M_y ⊗ I^N_z`. -/
def diff3DVyY : Matrix (Fin nx × Fin ny × Fin nz) (Fin nx × Fin my × Fin nz) ℝ :=
  kronecker3 1 G.oy.DM 1
/-- 3D difference operator `D^{V_y}_z = I^N_x ⊗ I^M_y ⊗ D^N_z`. -/
def diff3DVyZ : Matrix (Fin nx × Fin my × Fin mz) (Fin nx × Fin my × Fin nz) ℝ :=
  kronecker3 1 1 G.oz.DN
/-- 3D difference operator `D^{V_z}_x = D^N_x ⊗ I^N_y ⊗ I^M_z`. -/
def diff3DVzX : Matrix (Fin mx × Fin ny × Fin mz) (Fin nx × Fin ny × Fin mz) ℝ :=
  kronecker3 G.ox.DN 1 1
/-- 3D difference operator `D^{V_z}_y = I^N_x ⊗ D^N_y ⊗ I^M_z`. -/
def diff3DVzY : Matrix (Fin nx × Fin my × Fin mz) (Fin nx × Fin ny × Fin mz) ℝ :=
  kronecker3 1 G.oy.DN 1
/-- 3D difference operator `D^{V_z}_z = I^N_x ⊗ I^N_y ⊗ D^M_z`. -/
def diff3DVzZ : Matrix (Fin nx × Fin ny × Fin nz) (Fin nx × Fin ny × Fin mz) ℝ :=
  kronecker3 1 1 G.oz.DM
theorem diff3DVzZ_def : diff3DVzZ G = kronecker3 1 1 G.oz.DM := rfl
end Operators3D

/-! ### 3. Physical Parameters, Isotropic Compliance, and Discrete Elastic Energy -/
/-- Heterogeneous nodal density and isotropic Lamé parameters on the 3D staggered sub-grids. -/
structure IsotropicMedium3D (nx mx ny my nz mz : ℕ) where
  /-- Mass density on the `v_x` sub-grid. -/
  rhoVx : Fin mx × Fin ny × Fin nz → ℝ
  /-- Mass density on the `v_y` sub-grid. -/
  rhoVy : Fin nx × Fin my × Fin nz → ℝ
  /-- Mass density on the `v_z` sub-grid. -/
  rhoVz : Fin nx × Fin ny × Fin mz → ℝ
  /-- First Lamé parameter `λ` on the normal-stress sub-grid. -/
  lamN : Fin nx × Fin ny × Fin nz → ℝ
  /-- Shear modulus `μ` on the normal-stress sub-grid. -/
  muN : Fin nx × Fin ny × Fin nz → ℝ
  /-- Shear modulus `μ` on the `σ_{xy}` sub-grid. -/
  muXY : Fin mx × Fin my × Fin nz → ℝ
  /-- Shear modulus `μ` on the `σ_{yz}` sub-grid. -/
  muYZ : Fin nx × Fin my × Fin mz → ℝ
  /-- Shear modulus `μ` on the `σ_{xz}` sub-grid. -/
  muXZ : Fin mx × Fin ny × Fin mz → ℝ
/-- Homogeneous (spatially constant) physical parameter bundle with density `rho` and Lamé
parameters `(lam, mu)`. -/
def homogeneousMedium3D {nx mx ny my nz mz : ℕ} (rho lam mu : ℝ) :
    IsotropicMedium3D nx mx ny my nz mz where
  rhoVx := fun _ ↦ rho; rhoVy := fun _ ↦ rho; rhoVz := fun _ ↦ rho
  lamN := fun _ ↦ lam; muN := fun _ ↦ mu
  muXY := fun _ ↦ mu; muYZ := fun _ ↦ mu; muXZ := fun _ ↦ mu

namespace IsotropicMedium3D
section Physical
variable {nx mx ny my nz mz : ℕ}
/-- Physical positivity conditions ensuring strictly positive kinetic and elastic strain energy
density: positive densities, positive shear moduli, and positive bulk modulus `λ + (2/3) μ > 0`
(equivalently `3 λ + 2 μ > 0`). -/
def IsPhysical (P : IsotropicMedium3D nx mx ny my nz mz) : Prop :=
  (∀ p, 0 < P.rhoVx p) ∧ (∀ p, 0 < P.rhoVy p) ∧ (∀ p, 0 < P.rhoVz p) ∧
    (∀ p, 0 < P.muN p ∧ 0 < 3 * P.lamN p + 2 * P.muN p) ∧
    (∀ p, 0 < P.muXY p) ∧ (∀ p, 0 < P.muYZ p) ∧ (∀ p, 0 < P.muXZ p)
/-- Unfolding identity for `IsotropicMedium3D.IsPhysical`. -/
theorem isPhysical_def (P : IsotropicMedium3D nx mx ny my nz mz) :
    P.IsPhysical =
      ((∀ p, 0 < P.rhoVx p) ∧ (∀ p, 0 < P.rhoVy p) ∧ (∀ p, 0 < P.rhoVz p) ∧
        (∀ p, 0 < P.muN p ∧ 0 < 3 * P.lamN p + 2 * P.muN p) ∧
        (∀ p, 0 < P.muXY p) ∧ (∀ p, 0 < P.muYZ p) ∧ (∀ p, 0 < P.muXZ p)) := rfl
@[simp, grind =] theorem isPhysical_iff (P : IsotropicMedium3D nx mx ny my nz mz) :
    P.IsPhysical ↔
      (∀ p, 0 < P.rhoVx p) ∧ (∀ p, 0 < P.rhoVy p) ∧ (∀ p, 0 < P.rhoVz p) ∧
        (∀ p, 0 < P.muN p ∧ 0 < 3 * P.lamN p + 2 * P.muN p) ∧
        (∀ p, 0 < P.muXY p) ∧ (∀ p, 0 < P.muYZ p) ∧ (∀ p, 0 < P.muXZ p) := Iff.rfl
/-- Diagonal isotropic normal compliance coefficient `(λ + μ) / (μ (3λ + 2μ))`. -/
noncomputable def sDiagN (P : IsotropicMedium3D nx mx ny my nz mz)
    (p : Fin nx × Fin ny × Fin nz) : ℝ :=
  (P.lamN p + P.muN p) / (P.muN p * (3 * P.lamN p + 2 * P.muN p))
/-- Off-diagonal isotropic normal compliance coefficient `-λ / (2 μ (3λ + 2μ))`. -/
noncomputable def sOffN (P : IsotropicMedium3D nx mx ny my nz mz)
    (p : Fin nx × Fin ny × Fin nz) : ℝ :=
  -(P.lamN p) / (2 * P.muN p * (3 * P.lamN p + 2 * P.muN p))
/-- Pointwise `3 × 3` isotropic normal compliance matrix `S^N` relating normal stresses to normal
strains at node `p`. -/
noncomputable def normalCompliance3x3 (P : IsotropicMedium3D nx mx ny my nz mz)
    (p : Fin nx × Fin ny × Fin nz) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then sDiagN P p else sOffN P p
/-- Pointwise `3 × 3` isotropic normal stiffness matrix `C^N` with diagonal `λ + 2μ` and
off-diagonal `λ` at node `p`. -/
def normalStiffness3x3 (P : IsotropicMedium3D nx mx ny my nz mz)
    (p : Fin nx × Fin ny × Fin nz) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then P.lamN p + 2 * P.muN p else P.lamN p
private lemma div_mul_mul_cancel {x y z k : ℝ} (hy : y ≠ 0) :
    (x / y) * z * (k * y) = x * z * k := by
  rw [mul_right_comm (x / y) z, mul_comm k y, ← mul_assoc (x / y), div_mul_cancel₀ _ hy]; ring
private lemma normalCompliance_diag_entry {l m : ℝ} (hm : m ≠ 0) (hb : 3 * l + 2 * m ≠ 0) :
    ((l + m) / (m * (3 * l + 2 * m))) * (l + 2 * m) +
      (-(l) / (2 * m * (3 * l + 2 * m))) * l +
      (-(l) / (2 * m * (3 * l + 2 * m))) * l = 1 := by
  have h2 := mul_ne_zero (mul_ne_zero two_ne_zero hm) hb
  apply mul_right_cancel₀ h2; rw [one_mul, add_mul, add_mul]
  have ha := div_mul_mul_cancel (x := l + m) (z := l + 2 * m) (k := 2) (mul_ne_zero hm hb)
  have hc := div_mul_mul_cancel (x := -l) (z := l) (k := 1) h2
  rw [show 2 * (m * (3 * l + 2 * m)) = 2 * m * (3 * l + 2 * m) by ring] at ha
  rw [one_mul] at hc; rw [ha, hc]; ring
private lemma normalCompliance_off_entry {l m : ℝ} (hm : m ≠ 0) (hb : 3 * l + 2 * m ≠ 0) :
    ((l + m) / (m * (3 * l + 2 * m))) * l +
      (-(l) / (2 * m * (3 * l + 2 * m))) * (l + 2 * m) +
      (-(l) / (2 * m * (3 * l + 2 * m))) * l = 0 := by
  have h2 := mul_ne_zero (mul_ne_zero two_ne_zero hm) hb
  apply mul_right_cancel₀ h2; rw [zero_mul, add_mul, add_mul]
  have ha := div_mul_mul_cancel (x := l + m) (z := l) (k := 2) (mul_ne_zero hm hb)
  have hb' := div_mul_mul_cancel (x := -l) (z := l + 2 * m) (k := 1) h2
  have hc := div_mul_mul_cancel (x := -l) (z := l) (k := 1) h2
  rw [show 2 * (m * (3 * l + 2 * m)) = 2 * m * (3 * l + 2 * m) by ring] at ha
  rw [one_mul] at hb' hc; rw [ha, hb', hc]; ring
/-- Exact inverse identity `S^N * C^N = 1` for the pointwise `3 × 3` isotropic normal compliance
and stiffness matrices whenever `μ > 0` and `3λ + 2μ > 0`. -/
theorem normalCompliance3x3_mul_stiffness {P : IsotropicMedium3D nx mx ny my nz mz}
    {p : Fin nx × Fin ny × Fin nz} (hmu : 0 < P.muN p) (hbulk : 0 < 3 * P.lamN p + 2 * P.muN p) :
    normalCompliance3x3 P p * normalStiffness3x3 P p = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
  have h1 : sDiagN P p * (P.lamN p + 2 * P.muN p) + sOffN P p * P.lamN p +
      sOffN P p * P.lamN p = 1 := normalCompliance_diag_entry hmu.ne' hbulk.ne'
  have h0 : sDiagN P p * P.lamN p + sOffN P p * (P.lamN p + 2 * P.muN p) +
      sOffN P p * P.lamN p = 0 := normalCompliance_off_entry hmu.ne' hbulk.ne'
  fin_cases i <;> fin_cases j <;>
    simp only [normalCompliance3x3, normalStiffness3x3, Matrix.of_apply, Matrix.one_apply,
      ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
      one_ne_zero, zero_ne_one] <;>
    first | exact h1 | exact h0 | (rw [← h1]; ring) | (rw [← h0]; ring)
/-- Exact inverse identity `C^N * S^N = 1` for the pointwise `3 × 3` isotropic normal stiffness
and compliance matrices whenever `μ > 0` and `3λ + 2μ > 0`. -/
theorem normalStiffness3x3_mul_compliance {P : IsotropicMedium3D nx mx ny my nz mz}
    {p : Fin nx × Fin ny × Fin nz} (hmu : 0 < P.muN p) (hbulk : 0 < 3 * P.lamN p + 2 * P.muN p) :
    normalStiffness3x3 P p * normalCompliance3x3 P p = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
  have h1 : sDiagN P p * (P.lamN p + 2 * P.muN p) + sOffN P p * P.lamN p +
      sOffN P p * P.lamN p = 1 := normalCompliance_diag_entry hmu.ne' hbulk.ne'
  have h0 : sDiagN P p * P.lamN p + sOffN P p * (P.lamN p + 2 * P.muN p) +
      sOffN P p * P.lamN p = 0 := normalCompliance_off_entry hmu.ne' hbulk.ne'
  fin_cases i <;> fin_cases j <;>
    simp only [normalCompliance3x3, normalStiffness3x3, Matrix.of_apply, Matrix.one_apply,
      ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
      one_ne_zero, zero_ne_one] <;>
    first | (rw [← h1]; ring) | (rw [← h0]; ring)
/-- Einstein summation identity for an isotropic shear stress pair `(xy, yx)` with `S_{xyxy} =
S_{xyyx} = S_{yxxy} = S_{yxyx} = 1 / (4 μ)`: the four Einstein-summed terms simplify to
`(1 / 2) * (1 / μ) * σ_{xy}^2`. -/
theorem einstein_shear_compliance_identity (mu sxy : ℝ) :
    (1 / 2 : ℝ) * (sxy * (1 / (4 * mu) * sxy + 1 / (4 * mu) * sxy) +
        sxy * (1 / (4 * mu) * sxy + 1 / (4 * mu) * sxy)) = (1 / 2 : ℝ) * (1 / mu) * sxy ^ 2 := by
  ring
private lemma normalCompliance_quad_eq {P : IsotropicMedium3D nx mx ny my nz mz}
    {p : Fin nx × Fin ny × Fin nz} (hmu : 0 < P.muN p) (hbulk : 0 < 3 * P.lamN p + 2 * P.muN p)
    (a b c : ℝ) :
    sDiagN P p * (a * a + b * b + c * c) +
        sOffN P p * (a * b + b * a + b * c + c * b + c * a + a * c) =
      (a + b + c) ^ 2 / (3 * (3 * P.lamN p + 2 * P.muN p)) +
        ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / (6 * P.muN p) := by
  let l := P.lamN p; let m := P.muN p; change sDiagN P p * _ + sOffN P p * _ = _
  rw [sDiagN, sOffN]; change (l + m) / (m * (3 * l + 2 * m)) * _ + _ = _
  have hm : m ≠ 0 := hmu.ne'; have hb : 3 * l + 2 * m ≠ 0 := hbulk.ne'
  have h1 : m * (3 * l + 2 * m) ≠ 0 := mul_ne_zero hm hb
  have h2 : 2 * m * (3 * l + 2 * m) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hm) hb
  have h3 : 3 * (3 * l + 2 * m) ≠ 0 := mul_ne_zero (by norm_num) hb
  have h4 : 6 * m ≠ 0 := mul_ne_zero (by norm_num) hm
  apply mul_right_cancel₀ (mul_ne_zero h4 hb); rw [add_mul, add_mul]
  have e1 := div_mul_mul_cancel (x := l + m) (z := a * a + b * b + c * c) (k := 6) h1
  have e2 := div_mul_mul_cancel (x := -l)
    (z := a * b + b * a + b * c + c * b + c * a + a * c) (k := 3) h2
  have e3 := div_mul_mul_cancel (x := (a + b + c) ^ 2) (z := 1) (k := 2 * m) h3
  have e4 := div_mul_mul_cancel (x := (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2)
    (z := 1) (k := 3 * l + 2 * m) h4
  rw [show 6 * (m * (3 * l + 2 * m)) = 6 * m * (3 * l + 2 * m) by ring] at e1
  rw [show 3 * (2 * m * (3 * l + 2 * m)) = 6 * m * (3 * l + 2 * m) by ring] at e2
  rw [show 2 * m * (3 * (3 * l + 2 * m)) = 6 * m * (3 * l + 2 * m) by ring, mul_one] at e3
  rw [show (3 * l + 2 * m) * (6 * m) = 6 * m * (3 * l + 2 * m) by ring, mul_one] at e4
  linear_combination e1 + e2 - e3 - e4

end Physical
end IsotropicMedium3D

section Energy
variable {nx mx ny my nz mz : ℕ}
/-- Discrete 3D mechanical energy
`E = (1/2) V_i^T A^{V_i} ρ^{V_i} V_i + (1/2) Σ_{ij}^T A^{\Sigma_{ij}} S_{ijkl} Σ_{kl}`
combining staggered kinetic energy on the three velocity sub-grids and isotropic elastic strain
energy on the normal and shear stress sub-grids. -/
noncomputable def discreteElasticEnergy3D (G : Grid3DOps nx mx ny my nz mz)
    (P : IsotropicMedium3D nx mx ny my nz mz)
    (U : StaggeredWaveField nx mx ny my nz mz) : ℝ :=
  (1 / 2 : ℝ) * wInner (weight3DVx G * P.rhoVx) U.vx U.vx +
    (1 / 2 : ℝ) * wInner (weight3DVy G * P.rhoVy) U.vy U.vy +
    (1 / 2 : ℝ) * wInner (weight3DVz G * P.rhoVz) U.vz U.vz +
    (1 / 2 : ℝ) * (wInner (weight3DNormal G * P.sDiagN) U.sxx U.sxx +
      wInner (weight3DNormal G * P.sDiagN) U.syy U.syy +
      wInner (weight3DNormal G * P.sDiagN) U.szz U.szz +
      2 * wInner (weight3DNormal G * P.sOffN) U.sxx U.syy +
      2 * wInner (weight3DNormal G * P.sOffN) U.syy U.szz +
      2 * wInner (weight3DNormal G * P.sOffN) U.szz U.sxx) +
    (1 / 2 : ℝ) * wInner (weight3DSxy G * fun p ↦ (P.muXY p)⁻¹) U.sxy U.sxy +
    (1 / 2 : ℝ) * wInner (weight3DSyz G * fun p ↦ (P.muYZ p)⁻¹) U.syz U.syz +
    (1 / 2 : ℝ) * wInner (weight3DSxz G * fun p ↦ (P.muXZ p)⁻¹) U.sxz U.sxz
/-- Unfolding identity for `discreteElasticEnergy3D`. -/
theorem discreteElasticEnergy3D_def (G : Grid3DOps nx mx ny my nz mz)
    (P : IsotropicMedium3D nx mx ny my nz mz)
    (U : StaggeredWaveField nx mx ny my nz mz) :
    discreteElasticEnergy3D G P U =
      (1 / 2 : ℝ) * wInner (weight3DVx G * P.rhoVx) U.vx U.vx +
        (1 / 2 : ℝ) * wInner (weight3DVy G * P.rhoVy) U.vy U.vy +
        (1 / 2 : ℝ) * wInner (weight3DVz G * P.rhoVz) U.vz U.vz +
        (1 / 2 : ℝ) * (wInner (weight3DNormal G * P.sDiagN) U.sxx U.sxx +
          wInner (weight3DNormal G * P.sDiagN) U.syy U.syy +
          wInner (weight3DNormal G * P.sDiagN) U.szz U.szz +
          2 * wInner (weight3DNormal G * P.sOffN) U.sxx U.syy +
          2 * wInner (weight3DNormal G * P.sOffN) U.syy U.szz +
          2 * wInner (weight3DNormal G * P.sOffN) U.szz U.sxx) +
        (1 / 2 : ℝ) * wInner (weight3DSxy G * fun p ↦ (P.muXY p)⁻¹) U.sxy U.sxy +
        (1 / 2 : ℝ) * wInner (weight3DSyz G * fun p ↦ (P.muYZ p)⁻¹) U.syz U.syz +
        (1 / 2 : ℝ) * wInner (weight3DSxz G * fun p ↦ (P.muXZ p)⁻¹) U.sxz U.sxz := rfl
private lemma normalStrainEnergy_eq_sum (G : Grid3DOps nx mx ny my nz mz)
    {P : IsotropicMedium3D nx mx ny my nz mz}
    (hPhys : P.IsPhysical) (U : StaggeredWaveField nx mx ny my nz mz) :
    wInner (weight3DNormal G * P.sDiagN) U.sxx U.sxx +
        wInner (weight3DNormal G * P.sDiagN) U.syy U.syy +
        wInner (weight3DNormal G * P.sDiagN) U.szz U.szz +
        2 * wInner (weight3DNormal G * P.sOffN) U.sxx U.syy +
        2 * wInner (weight3DNormal G * P.sOffN) U.syy U.szz +
        2 * wInner (weight3DNormal G * P.sOffN) U.szz U.sxx =
      ∑ p : Fin nx × Fin ny × Fin nz, weight3DNormal G p *
        ((U.sxx p + U.syy p + U.szz p) ^ 2 / (3 * (3 * P.lamN p + 2 * P.muN p)) +
          ((U.sxx p - U.syy p) ^ 2 + (U.syy p - U.szz p) ^ 2 +
            (U.szz p - U.sxx p) ^ 2) / (6 * P.muN p)) := by
  have hmu := hPhys.2.2.2.1
  simp only [wInner_def, Pi.mul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  linear_combination weight3DNormal G p * IsotropicMedium3D.normalCompliance_quad_eq
    (hmu p).1 (hmu p).2 (U.sxx p) (U.syy p) (U.szz p)
private lemma weight3D_pos_of_sbp {G : Grid3DOps nx mx ny my nz mz} (hG : G.IsSBP) :
    (∀ p, 0 < weight3DVx G p) ∧ (∀ p, 0 < weight3DVy G p) ∧ (∀ p, 0 < weight3DVz G p) ∧
      (∀ p, 0 < weight3DNormal G p) ∧ (∀ p, 0 < weight3DSxy G p) ∧
      (∀ p, 0 < weight3DSyz G p) ∧ (∀ p, 0 < weight3DSxz G p) :=
  ⟨fun _ ↦ mul_pos (mul_pos (hG.1.aM_pos _) (hG.2.1.aN_pos _)) (hG.2.2.aN_pos _),
    fun _ ↦ mul_pos (mul_pos (hG.1.aN_pos _) (hG.2.1.aM_pos _)) (hG.2.2.aN_pos _),
    fun _ ↦ mul_pos (mul_pos (hG.1.aN_pos _) (hG.2.1.aN_pos _)) (hG.2.2.aM_pos _),
    fun _ ↦ mul_pos (mul_pos (hG.1.aN_pos _) (hG.2.1.aN_pos _)) (hG.2.2.aN_pos _),
    fun _ ↦ mul_pos (mul_pos (hG.1.aM_pos _) (hG.2.1.aM_pos _)) (hG.2.2.aN_pos _),
    fun _ ↦ mul_pos (mul_pos (hG.1.aN_pos _) (hG.2.1.aM_pos _)) (hG.2.2.aM_pos _),
    fun _ ↦ mul_pos (mul_pos (hG.1.aM_pos _) (hG.2.1.aN_pos _)) (hG.2.2.aM_pos _)⟩
private lemma normalTerm_nonneg {G : Grid3DOps nx mx ny my nz mz}
    (hwN : ∀ p, 0 < weight3DNormal G p)
    {P : IsotropicMedium3D nx mx ny my nz mz} (hP : P.IsPhysical)
    (U : StaggeredWaveField nx mx ny my nz mz) (p : Fin nx × Fin ny × Fin nz) :
    0 ≤ weight3DNormal G p *
      ((U.sxx p + U.syy p + U.szz p) ^ 2 / (3 * (3 * P.lamN p + 2 * P.muN p)) +
        ((U.sxx p - U.syy p) ^ 2 + (U.syy p - U.szz p) ^ 2 +
          (U.szz p - U.sxx p) ^ 2) / (6 * P.muN p)) :=
  mul_nonneg (hwN p).le (by have h1 := (hP.2.2.2.1 p).1; have h2 := (hP.2.2.2.1 p).2; positivity)
private lemma half_wInner_nonneg {ι : Type*} [Fintype ι] {w a : ι → ℝ} (hw : ∀ p, 0 < w p)
    (ha : ∀ p, 0 < a p) (u : ι → ℝ) : 0 ≤ (1 / 2 : ℝ) * wInner (w * a) u u :=
  mul_nonneg (by norm_num) (wInner_self_nonneg (fun p ↦ mul_nonneg (hw p).le (ha p).le) u)
private lemma half_wInner_inv_nonneg {ι : Type*} [Fintype ι] {w a : ι → ℝ} (hw : ∀ p, 0 < w p)
    (ha : ∀ p, 0 < a p) (u : ι → ℝ) : 0 ≤ (1 / 2 : ℝ) * wInner (w * fun p ↦ (a p)⁻¹) u u :=
  mul_nonneg (by norm_num)
    (wInner_self_nonneg (fun p ↦ mul_nonneg (hw p).le (inv_nonneg.mpr (ha p).le)) u)
/-- Non-negativity of the discrete 3D elastic energy whenever `G.IsSBP` and `P.IsPhysical`. -/
theorem discreteElasticEnergy3D_nonneg {G : Grid3DOps nx mx ny my nz mz} (hG : G.IsSBP)
    {P : IsotropicMedium3D nx mx ny my nz mz} (hP : P.IsPhysical)
    (U : StaggeredWaveField nx mx ny my nz mz) :
    0 ≤ discreteElasticEnergy3D G P U := by
  obtain ⟨hwVx, hwVy, hwVz, hwN, hwXY, hwYZ, hwXZ⟩ := weight3D_pos_of_sbp hG
  have h4 : 0 ≤ (1 / 2 : ℝ) * ∑ p : Fin nx × Fin ny × Fin nz, weight3DNormal G p *
      ((U.sxx p + U.syy p + U.szz p) ^ 2 / (3 * (3 * P.lamN p + 2 * P.muN p)) +
        ((U.sxx p - U.syy p) ^ 2 + (U.syy p - U.szz p) ^ 2 +
          (U.szz p - U.sxx p) ^ 2) / (6 * P.muN p)) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ ↦ normalTerm_nonneg hwN hP U p)
  rw [discreteElasticEnergy3D_def, normalStrainEnergy_eq_sum G hP U]
  linarith [half_wInner_nonneg hwVx hP.1 U.vx, half_wInner_nonneg hwVy hP.2.1 U.vy,
    half_wInner_nonneg hwVz hP.2.2.1 U.vz, half_wInner_inv_nonneg hwXY hP.2.2.2.2.1 U.sxy,
    half_wInner_inv_nonneg hwYZ hP.2.2.2.2.2.1 U.syz,
    half_wInner_inv_nonneg hwXZ hP.2.2.2.2.2.2 U.sxz]
private lemma normalStrainEnergy_eq_zero_iff {G : Grid3DOps nx mx ny my nz mz}
    (hwN : ∀ p, 0 < weight3DNormal G p) {P : IsotropicMedium3D nx mx ny my nz mz}
    (hP : P.IsPhysical) (U : StaggeredWaveField nx mx ny my nz mz) :
    (∑ p : Fin nx × Fin ny × Fin nz, weight3DNormal G p *
        ((U.sxx p + U.syy p + U.szz p) ^ 2 / (3 * (3 * P.lamN p + 2 * P.muN p)) +
          ((U.sxx p - U.syy p) ^ 2 + (U.syy p - U.szz p) ^ 2 +
            (U.szz p - U.sxx p) ^ 2) / (6 * P.muN p)) = 0) →
      ∀ p, U.sxx p = 0 ∧ U.syy p = 0 ∧ U.szz p = 0 := by
  intro hnZero p
  rw [Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ normalTerm_nonneg hwN hP U q] at hnZero
  have hterm := (mul_eq_zero.mp (hnZero p (Finset.mem_univ p))).resolve_left (hwN p).ne'
  have h1 : 0 ≤ (U.sxx p + U.syy p + U.szz p) ^ 2 /
      (3 * (3 * P.lamN p + 2 * P.muN p)) := by have hb := (hP.2.2.2.1 p).2; positivity
  have h2 : 0 ≤ ((U.sxx p - U.syy p) ^ 2 + (U.syy p - U.szz p) ^ 2 +
      (U.szz p - U.sxx p) ^ 2) / (6 * P.muN p) := by have hm := (hP.2.2.2.1 p).1; positivity
  have h1z : (U.sxx p + U.syy p + U.szz p) ^ 2 / (3 * (3 * P.lamN p + 2 * P.muN p)) = 0 :=
    le_antisymm (by rw [← hterm]; exact le_add_of_nonneg_right h2) h1
  have h2z : ((U.sxx p - U.syy p) ^ 2 + (U.syy p - U.szz p) ^ 2 +
      (U.szz p - U.sxx p) ^ 2) / (6 * P.muN p) = 0 :=
    le_antisymm (by rw [← hterm]; exact le_add_of_nonneg_left h1) h2
  have hs : U.sxx p + U.syy p + U.szz p = 0 := sq_eq_zero_iff.mp
    ((div_eq_zero_iff.mp h1z).resolve_right (by linarith [(hP.2.2.2.1 p).2]))
  have hdiff : (U.sxx p - U.syy p) ^ 2 + (U.syy p - U.szz p) ^ 2 +
      (U.szz p - U.sxx p) ^ 2 = 0 :=
    (div_eq_zero_iff.mp h2z).resolve_right (by linarith [(hP.2.2.2.1 p).1])
  have he1 : U.sxx p = U.syy p := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
    nlinarith [sq_nonneg (U.syy p - U.szz p), sq_nonneg (U.szz p - U.sxx p)]))
  have he2 : U.syy p = U.szz p := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
    nlinarith [sq_nonneg (U.sxx p - U.syy p), sq_nonneg (U.szz p - U.sxx p)]))
  exact ⟨by linarith, by linarith, by linarith⟩
private lemma seven_nonneg_sum_eq_zero {a b c d e f g : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hsum : a + b + c + d + e + f + g = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 :=
  ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
/-- Positive-definiteness of the discrete 3D elastic energy: `E = 0 ↔ U = 0` whenever `G.IsSBP`
and `P.IsPhysical`. -/
theorem discreteElasticEnergy3D_eq_zero_iff {G : Grid3DOps nx mx ny my nz mz} (hG : G.IsSBP)
    {P : IsotropicMedium3D nx mx ny my nz mz} (hP : P.IsPhysical)
    (U : StaggeredWaveField nx mx ny my nz mz) :
    discreteElasticEnergy3D G P U = 0 ↔ U = 0 := by
  refine ⟨fun hzero ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hwVx, hwVy, hwVz, hwN, hwXY, hwYZ, hwXZ⟩ := weight3D_pos_of_sbp hG
    have hn : 0 ≤ (1 / 2 : ℝ) * ∑ p : Fin nx × Fin ny × Fin nz, weight3DNormal G p *
        ((U.sxx p + U.syy p + U.szz p) ^ 2 / (3 * (3 * P.lamN p + 2 * P.muN p)) +
          ((U.sxx p - U.syy p) ^ 2 + (U.syy p - U.szz p) ^ 2 +
            (U.szz p - U.sxx p) ^ 2) / (6 * P.muN p)) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ ↦ normalTerm_nonneg hwN hP U p)
    rw [discreteElasticEnergy3D_def, normalStrainEnergy_eq_sum G hP U] at hzero
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := seven_nonneg_sum_eq_zero
      (half_wInner_nonneg hwVx hP.1 U.vx) (half_wInner_nonneg hwVy hP.2.1 U.vy)
      (half_wInner_nonneg hwVz hP.2.2.1 U.vz) hn
      (half_wInner_inv_nonneg hwXY hP.2.2.2.2.1 U.sxy)
      (half_wInner_inv_nonneg hwYZ hP.2.2.2.2.2.1 U.syz)
      (half_wInner_inv_nonneg hwXZ hP.2.2.2.2.2.2 U.sxz) hzero
    have hvx : U.vx = 0 := (wInner_self_eq_zero_iff (fun p ↦ mul_pos (hwVx p) (hP.1 p)) U.vx).mp
      ((mul_eq_zero.mp e1).resolve_left (by norm_num))
    have hvy : U.vy = 0 := (wInner_self_eq_zero_iff (fun p ↦ mul_pos (hwVy p) (hP.2.1 p)) U.vy).mp
      ((mul_eq_zero.mp e2).resolve_left (by norm_num))
    have hvz : U.vz = 0 := (wInner_self_eq_zero_iff
      (fun p ↦ mul_pos (hwVz p) (hP.2.2.1 p)) U.vz).mp
      ((mul_eq_zero.mp e3).resolve_left (by norm_num))
    have hsxy : U.sxy = 0 := (wInner_self_eq_zero_iff
      (fun p ↦ mul_pos (hwXY p) (inv_pos.mpr (hP.2.2.2.2.1 p))) U.sxy).mp
      ((mul_eq_zero.mp e5).resolve_left (by norm_num))
    have hsyz : U.syz = 0 := (wInner_self_eq_zero_iff
      (fun p ↦ mul_pos (hwYZ p) (inv_pos.mpr (hP.2.2.2.2.2.1 p))) U.syz).mp
      ((mul_eq_zero.mp e6).resolve_left (by norm_num))
    have hsxz : U.sxz = 0 := (wInner_self_eq_zero_iff
      (fun p ↦ mul_pos (hwXZ p) (inv_pos.mpr (hP.2.2.2.2.2.2 p))) U.sxz).mp
      ((mul_eq_zero.mp e7).resolve_left (by norm_num))
    have hnComp := normalStrainEnergy_eq_zero_iff hwN hP U
      ((mul_eq_zero.mp e4).resolve_left (by norm_num))
    ext p
    exacts [congrFun hvx p, congrFun hvy p, congrFun hvz p, (hnComp p).1, (hnComp p).2.1,
      (hnComp p).2.2, congrFun hsxy p, congrFun hsyz p, congrFun hsxz p]
  · subst h
    have z0 : ∀ {α : Type} [Fintype α] (w : α → ℝ), wInner w 0 0 = 0 := fun w ↦ by
      simp [wInner_def]
    simp only [discreteElasticEnergy3D_def]
    repeat erw [z0]
    ring

end Energy

/-! ### 4. Parameterized `z`-Derivative Hook, Semi-Discrete System, and Master Energy Balance -/

section ZDerivAndFlux
variable {nx mx ny my nz mz : ℕ}
/-- Six `z`-direction spatial derivative vectors `(dzSxz, dzSyz, dzSzz, dzVx, dzVy, dzVz)`
parameterizing unmodified, free-surface SAT-modified, and nonconforming interface SAT-modified
semi-discretizations on a 3D staggered cuboid. -/
@[ext]
structure ZDerivApprox (nx mx ny my nz mz : ℕ) where
  /-- Approximate `z`-derivative of `σ_{xz}` on the `v_x` sub-grid. -/
  dzSxz : Fin mx × Fin ny × Fin nz → ℝ
  /-- Approximate `z`-derivative of `σ_{yz}` on the `v_y` sub-grid. -/
  dzSyz : Fin nx × Fin my × Fin nz → ℝ
  /-- Approximate `z`-derivative of `σ_{zz}` on the `v_z` sub-grid. -/
  dzSzz : Fin nx × Fin ny × Fin mz → ℝ
  /-- Approximate `z`-derivative of `v_x` on the `σ_{xz}` sub-grid. -/
  dzVx : Fin mx × Fin ny × Fin mz → ℝ
  /-- Approximate `z`-derivative of `v_y` on the `σ_{yz}` sub-grid. -/
  dzVy : Fin nx × Fin my × Fin mz → ℝ
  /-- Approximate `z`-derivative of `v_z` on the normal-stress sub-grid. -/
  dzVz : Fin nx × Fin ny × Fin nz → ℝ

namespace ZDerivApprox
instance : Zero (ZDerivApprox nx mx ny my nz mz) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
instance : Add (ZDerivApprox nx mx ny my nz mz) :=
  ⟨fun A B ↦ ⟨A.dzSxz + B.dzSxz, A.dzSyz + B.dzSyz, A.dzSzz + B.dzSzz,
    A.dzVx + B.dzVx, A.dzVy + B.dzVy, A.dzVz + B.dzVz⟩⟩
instance : Sub (ZDerivApprox nx mx ny my nz mz) :=
  ⟨fun A B ↦ ⟨A.dzSxz - B.dzSxz, A.dzSyz - B.dzSyz, A.dzSzz - B.dzSzz,
    A.dzVx - B.dzVx, A.dzVy - B.dzVy, A.dzVz - B.dzVz⟩⟩
instance : Neg (ZDerivApprox nx mx ny my nz mz) :=
  ⟨fun A ↦ ⟨-A.dzSxz, -A.dzSyz, -A.dzSzz, -A.dzVx, -A.dzVy, -A.dzVz⟩⟩
instance : SMul ℝ (ZDerivApprox nx mx ny my nz mz) :=
  ⟨fun c A ↦ ⟨c • A.dzSxz, c • A.dzSyz, c • A.dzSzz, c • A.dzVx, c • A.dzVy, c • A.dzVz⟩⟩
instance : AddCommGroup (ZDerivApprox nx mx ny my nz mz) where
  add_assoc a b c := by ext p <;> exact add_assoc _ _ _
  zero_add a := by ext p <;> exact zero_add _
  add_zero a := by ext p <;> exact add_zero _
  neg_add_cancel a := by ext p <;> exact neg_add_cancel _
  add_comm a b := by ext p <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext p <;> exact sub_eq_add_neg _ _
  nsmul := nsmulRec; zsmul := zsmulRec
end ZDerivApprox
/-- Unmodified 3D `z`-direction finite-difference approximations `(D^{\Sigma_{xz}}_z \Sigma_{xz},
..., D^{V_z}_z V_z)`. -/
def standardZDerivApprox (G : Grid3DOps nx mx ny my nz mz)
    (U : StaggeredWaveField nx mx ny my nz mz) : ZDerivApprox nx mx ny my nz mz where
  dzSxz := diff3DSxzZ G *ᵥ U.sxz; dzSyz := diff3DSyzZ G *ᵥ U.syz; dzSzz := diff3DSzzZ G *ᵥ U.szz
  dzVx := diff3DVxZ G *ᵥ U.vx; dzVy := diff3DVyZ G *ᵥ U.vy; dzVz := diff3DVzZ G *ᵥ U.vz
/-- Compliance form of the semi-discretized 3D elastic wave ODEs parameterized by a `z`-derivative
evaluation `dz : ZDerivApprox nx mx ny my nz mz`. -/
def IsElasticODEStep (G : Grid3DOps nx mx ny my nz mz)
    (P : IsotropicMedium3D nx mx ny my nz mz)
    (U : StaggeredWaveField nx mx ny my nz mz)
    (dz : ZDerivApprox nx mx ny my nz mz)
    (U' : StaggeredWaveField nx mx ny my nz mz) : Prop :=
  (norm3DVx G * Matrix.diagonal P.rhoVx) *ᵥ U'.vx =
      norm3DVx G *ᵥ (diff3DSxxX G *ᵥ U.sxx + diff3DSxyY G *ᵥ U.sxy + dz.dzSxz) ∧
    (norm3DVy G * Matrix.diagonal P.rhoVy) *ᵥ U'.vy =
      norm3DVy G *ᵥ (diff3DSxyX G *ᵥ U.sxy + diff3DSyyY G *ᵥ U.syy + dz.dzSyz) ∧
    (norm3DVz G * Matrix.diagonal P.rhoVz) *ᵥ U'.vz =
      norm3DVz G *ᵥ (diff3DSxzX G *ᵥ U.sxz + diff3DSyzY G *ᵥ U.syz + dz.dzSzz) ∧
    (norm3DSxx G * Matrix.diagonal P.sDiagN) *ᵥ U'.sxx +
        (norm3DSxx G * Matrix.diagonal P.sOffN) *ᵥ U'.syy +
        (norm3DSxx G * Matrix.diagonal P.sOffN) *ᵥ U'.szz =
      norm3DSxx G *ᵥ (diff3DVxX G *ᵥ U.vx) ∧
    (norm3DSyy G * Matrix.diagonal P.sOffN) *ᵥ U'.sxx +
        (norm3DSyy G * Matrix.diagonal P.sDiagN) *ᵥ U'.syy +
        (norm3DSyy G * Matrix.diagonal P.sOffN) *ᵥ U'.szz =
      norm3DSyy G *ᵥ (diff3DVyY G *ᵥ U.vy) ∧
    (norm3DSzz G * Matrix.diagonal P.sOffN) *ᵥ U'.sxx +
        (norm3DSzz G * Matrix.diagonal P.sOffN) *ᵥ U'.syy +
        (norm3DSzz G * Matrix.diagonal P.sDiagN) *ᵥ U'.szz =
      norm3DSzz G *ᵥ dz.dzVz ∧
    (norm3DSxy G * Matrix.diagonal fun p ↦ (P.muXY p)⁻¹) *ᵥ U'.sxy =
      norm3DSxy G *ᵥ (diff3DVyX G *ᵥ U.vy + diff3DVxY G *ᵥ U.vx) ∧
    (norm3DSyz G * Matrix.diagonal fun p ↦ (P.muYZ p)⁻¹) *ᵥ U'.syz =
      norm3DSyz G *ᵥ (diff3DVzY G *ᵥ U.vz + dz.dzVy) ∧
    (norm3DSxz G * Matrix.diagonal fun p ↦ (P.muXZ p)⁻¹) *ᵥ U'.sxz =
      norm3DSxz G *ᵥ (dz.dzVx + diff3DVzX G *ᵥ U.vz)
/-- Explicit stiffness form of the 3D semi-discretized elastic wave ODEs parameterized by a
`z`-derivative evaluation `dz`. -/
def IsElasticStiffnessODEStep (G : Grid3DOps nx mx ny my nz mz)
    (P : IsotropicMedium3D nx mx ny my nz mz)
    (U : StaggeredWaveField nx mx ny my nz mz)
    (dz : ZDerivApprox nx mx ny my nz mz)
    (U' : StaggeredWaveField nx mx ny my nz mz) : Prop :=
  (∀ p, U'.vx p = (P.rhoVx p)⁻¹ *
      (diff3DSxxX G *ᵥ U.sxx + diff3DSxyY G *ᵥ U.sxy + dz.dzSxz) p) ∧
    (∀ p, U'.vy p = (P.rhoVy p)⁻¹ *
      (diff3DSxyX G *ᵥ U.sxy + diff3DSyyY G *ᵥ U.syy + dz.dzSyz) p) ∧
    (∀ p, U'.vz p = (P.rhoVz p)⁻¹ *
      (diff3DSxzX G *ᵥ U.sxz + diff3DSyzY G *ᵥ U.syz + dz.dzSzz) p) ∧
    (∀ p, U'.sxx p = (P.lamN p + 2 * P.muN p) * (diff3DVxX G *ᵥ U.vx) p +
      P.lamN p * (diff3DVyY G *ᵥ U.vy) p + P.lamN p * dz.dzVz p) ∧
    (∀ p, U'.syy p = P.lamN p * (diff3DVxX G *ᵥ U.vx) p +
      (P.lamN p + 2 * P.muN p) * (diff3DVyY G *ᵥ U.vy) p + P.lamN p * dz.dzVz p) ∧
    (∀ p, U'.szz p = P.lamN p * (diff3DVxX G *ᵥ U.vx) p +
      P.lamN p * (diff3DVyY G *ᵥ U.vy) p + (P.lamN p + 2 * P.muN p) * dz.dzVz p) ∧
    (∀ p, U'.sxy p = P.muXY p * (diff3DVyX G *ᵥ U.vy + diff3DVxY G *ᵥ U.vx) p) ∧
    (∀ p, U'.syz p = P.muYZ p * (diff3DVzY G *ᵥ U.vz + dz.dzVy) p) ∧
    (∀ p, U'.sxz p = P.muXZ p * (dz.dzVx + diff3DVzX G *ᵥ U.vz) p)
private lemma norm_diag_mulVec_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w a : ι → ℝ} (hw : ∀ p, 0 < w p) (ha : ∀ p, 0 < a p) (u rhs : ι → ℝ) :
    (Matrix.diagonal w * Matrix.diagonal a) *ᵥ u = Matrix.diagonal w *ᵥ rhs ↔
      ∀ p, u p = (a p)⁻¹ * rhs p := by
  rw [Matrix.diagonal_mul_diagonal]; simp only [funext_iff, Matrix.mulVec_diagonal]
  refine ⟨fun h p ↦ ?_, fun h p ↦ ?_⟩
  · have hp : a p * u p = rhs p := mul_left_cancel₀ (hw p).ne' (by linarith [h p])
    calc u p = (a p)⁻¹ * (a p * u p) := by rw [← mul_assoc, inv_mul_cancel₀ (ha p).ne', one_mul]
      _ = (a p)⁻¹ * rhs p := by rw [hp]
  · calc w p * a p * u p = w p * (a p * (a p)⁻¹ * rhs p) := by rw [h p]; ring
      _ = w p * (1 * rhs p) := by rw [mul_inv_cancel₀ (ha p).ne']
      _ = w p * rhs p := by rw [one_mul]
private lemma norm_invDiag_mulVec_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w a : ι → ℝ} (hw : ∀ p, 0 < w p) (ha : ∀ p, 0 < a p) (u rhs : ι → ℝ) :
    (Matrix.diagonal w * Matrix.diagonal fun p ↦ (a p)⁻¹) *ᵥ u = Matrix.diagonal w *ᵥ rhs ↔
      ∀ p, u p = a p * rhs p := by
  rw [Matrix.diagonal_mul_diagonal]; simp only [funext_iff, Matrix.mulVec_diagonal]
  refine ⟨fun h p ↦ ?_, fun h p ↦ ?_⟩
  · have hp : (a p)⁻¹ * u p = rhs p := mul_left_cancel₀ (hw p).ne' (by linarith [h p])
    calc u p = a p * ((a p)⁻¹ * u p) := by rw [← mul_assoc, mul_inv_cancel₀ (ha p).ne', one_mul]
      _ = a p * rhs p := by rw [hp]
  · calc w p * (a p)⁻¹ * u p = w p * ((a p)⁻¹ * a p * rhs p) := by rw [h p]; ring
      _ = w p * (1 * rhs p) := by rw [inv_mul_cancel₀ (ha p).ne']
      _ = w p * rhs p := by rw [one_mul]
private lemma normalCompliance_pointwise_iff (lam mu : ℝ) (hmu : 0 < mu)
    (hbulk : 0 < 3 * lam + 2 * mu) (u1 u2 u3 r1 r2 r3 : ℝ) :
    let sd := (lam + mu) / (mu * (3 * lam + 2 * mu))
    let so := -lam / (2 * mu * (3 * lam + 2 * mu))
    (sd * u1 + so * u2 + so * u3 = r1 ∧
        so * u1 + sd * u2 + so * u3 = r2 ∧
        so * u1 + so * u2 + sd * u3 = r3) ↔
      (u1 = (lam + 2 * mu) * r1 + lam * r2 + lam * r3 ∧
        u2 = lam * r1 + (lam + 2 * mu) * r2 + lam * r3 ∧
        u3 = lam * r1 + lam * r2 + (lam + 2 * mu) * r3) := by
  intro sd so
  have h1 : mu * (3 * lam + 2 * mu) ≠ 0 := mul_ne_zero hmu.ne' hbulk.ne'
  have h2 : 2 * mu * (3 * lam + 2 * mu) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hmu.ne') hbulk.ne'
  have hsd : sd * (2 * mu * (3 * lam + 2 * mu)) = 2 * (lam + mu) := by
    have ht := IsotropicMedium3D.div_mul_mul_cancel (x := lam + mu) (z := 1) (k := 2) h1
    rw [show 2 * (mu * (3 * lam + 2 * mu)) = 2 * mu * (3 * lam + 2 * mu) by ring, mul_one] at ht
    dsimp [sd]; rw [ht]; ring
  have hso : so * (2 * mu * (3 * lam + 2 * mu)) = -lam := div_mul_cancel₀ _ h2
  refine ⟨fun ⟨e1, e2, e3⟩ ↦ ?_, fun ⟨u1eq, u2eq, u3eq⟩ ↦ ?_⟩
  · let d := 2 * mu * (3 * lam + 2 * mu)
    have f1 : 2 * (lam + mu) * u1 - lam * u2 - lam * u3 = d * r1 := by
      linear_combination congrArg (· * d) e1 - u1 * hsd - u2 * hso - u3 * hso
    have f2 : -lam * u1 + 2 * (lam + mu) * u2 - lam * u3 = d * r2 := by
      linear_combination congrArg (· * d) e2 - u1 * hso - u2 * hsd - u3 * hso
    have f3 : -lam * u1 - lam * u2 + 2 * (lam + mu) * u3 = d * r3 := by
      linear_combination congrArg (· * d) e3 - u1 * hso - u2 * hso - u3 * hsd
    have hsum : u1 + u2 + u3 = (3 * lam + 2 * mu) * (r1 + r2 + r3) := by
      apply mul_left_cancel₀ hmu.ne'; linear_combination (f1 + f2 + f3) / 2
    have hd1 : u1 - u2 = 2 * mu * (r1 - r2) := by
      apply mul_left_cancel₀ hbulk.ne'; linear_combination f1 - f2
    have hd2 : u1 - u3 = 2 * mu * (r1 - r3) := by
      apply mul_left_cancel₀ hbulk.ne'; linear_combination f1 - f3
    exact ⟨by linarith, by linarith, by linarith⟩
  · rw [u1eq, u2eq, u3eq]
    refine ⟨?_, ?_, ?_⟩ <;> apply mul_right_cancel₀ h2 <;>
      [linear_combination ((lam + 2 * mu) * r1 + lam * r2 + lam * r3) * hsd +
        (lam * r1 + (lam + 2 * mu) * r2 + lam * r3) * hso +
        (lam * r1 + lam * r2 + (lam + 2 * mu) * r3) * hso;
       linear_combination (lam * r1 + (lam + 2 * mu) * r2 + lam * r3) * hsd +
        ((lam + 2 * mu) * r1 + lam * r2 + lam * r3) * hso +
        (lam * r1 + lam * r2 + (lam + 2 * mu) * r3) * hso;
       linear_combination (lam * r1 + lam * r2 + (lam + 2 * mu) * r3) * hsd +
        ((lam + 2 * mu) * r1 + lam * r2 + lam * r3) * hso +
        (lam * r1 + (lam + 2 * mu) * r2 + lam * r3) * hso]
private lemma normal_three_iff_stiffness {nx mx ny my nz mz : ℕ}
    {G : Grid3DOps nx mx ny my nz mz} (hwN : ∀ p, 0 < weight3DNormal G p)
    {P : IsotropicMedium3D nx mx ny my nz mz} (hP : P.IsPhysical)
    (U U' : StaggeredWaveField nx mx ny my nz mz) (dz : ZDerivApprox nx mx ny my nz mz) :
    ((norm3DSxx G * Matrix.diagonal P.sDiagN) *ᵥ U'.sxx +
          (norm3DSxx G * Matrix.diagonal P.sOffN) *ᵥ U'.syy +
          (norm3DSxx G * Matrix.diagonal P.sOffN) *ᵥ U'.szz =
        norm3DSxx G *ᵥ (diff3DVxX G *ᵥ U.vx) ∧
      (norm3DSyy G * Matrix.diagonal P.sOffN) *ᵥ U'.sxx +
          (norm3DSyy G * Matrix.diagonal P.sDiagN) *ᵥ U'.syy +
          (norm3DSyy G * Matrix.diagonal P.sOffN) *ᵥ U'.szz =
        norm3DSyy G *ᵥ (diff3DVyY G *ᵥ U.vy) ∧
      (norm3DSzz G * Matrix.diagonal P.sOffN) *ᵥ U'.sxx +
          (norm3DSzz G * Matrix.diagonal P.sOffN) *ᵥ U'.syy +
          (norm3DSzz G * Matrix.diagonal P.sDiagN) *ᵥ U'.szz =
        norm3DSzz G *ᵥ dz.dzVz) ↔
      ((∀ p, U'.sxx p = (P.lamN p + 2 * P.muN p) * (diff3DVxX G *ᵥ U.vx) p +
          P.lamN p * (diff3DVyY G *ᵥ U.vy) p + P.lamN p * dz.dzVz p) ∧
        (∀ p, U'.syy p = P.lamN p * (diff3DVxX G *ᵥ U.vx) p +
          (P.lamN p + 2 * P.muN p) * (diff3DVyY G *ᵥ U.vy) p + P.lamN p * dz.dzVz p) ∧
        (∀ p, U'.szz p = P.lamN p * (diff3DVxX G *ᵥ U.vx) p +
          P.lamN p * (diff3DVyY G *ᵥ U.vy) p + (P.lamN p + 2 * P.muN p) * dz.dzVz p)) := by
  rw [norm3DSxx_eq_diagonal, norm3DSyy_eq_diagonal, norm3DSzz_eq_diagonal]
  simp only [Matrix.diagonal_mul_diagonal, funext_iff, Pi.add_apply, Matrix.mulVec_diagonal]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  · have hw := fun p ↦ (hwN p).ne'
    have hp : ∀ p, U'.sxx p = _ ∧ U'.syy p = _ ∧ U'.szz p = _ := fun p ↦ by
      have he1 : P.sDiagN p * U'.sxx p + P.sOffN p * U'.syy p + P.sOffN p * U'.szz p =
          (diff3DVxX G *ᵥ U.vx) p := mul_left_cancel₀ (hw p) (by
        have k1 := h1 p; rw [mul_add, mul_add]; linear_combination k1)
      have he2 : P.sOffN p * U'.sxx p + P.sDiagN p * U'.syy p + P.sOffN p * U'.szz p =
          (diff3DVyY G *ᵥ U.vy) p := mul_left_cancel₀ (hw p) (by
        have k2 := h2 p; rw [mul_add, mul_add]; linear_combination k2)
      have he3 : P.sOffN p * U'.sxx p + P.sOffN p * U'.syy p + P.sDiagN p * U'.szz p =
          dz.dzVz p := mul_left_cancel₀ (hw p) (by
        have k3 := h3 p; rw [mul_add, mul_add]; linear_combination k3)
      exact (normalCompliance_pointwise_iff (P.lamN p) (P.muN p) (hP.2.2.2.1 p).1
        (hP.2.2.2.1 p).2 (U'.sxx p) (U'.syy p) (U'.szz p)
        ((diff3DVxX G *ᵥ U.vx) p) ((diff3DVyY G *ᵥ U.vy) p) (dz.dzVz p)).mp ⟨he1, he2, he3⟩
    exact ⟨fun p ↦ (hp p).1, fun p ↦ (hp p).2.1, fun p ↦ (hp p).2.2⟩
  · have hp : ∀ p, P.sDiagN p * U'.sxx p + P.sOffN p * U'.syy p + P.sOffN p * U'.szz p = _ ∧
        P.sOffN p * U'.sxx p + P.sDiagN p * U'.syy p + P.sOffN p * U'.szz p = _ ∧
        P.sOffN p * U'.sxx p + P.sOffN p * U'.syy p + P.sDiagN p * U'.szz p = dz.dzVz p :=
      fun p ↦ (normalCompliance_pointwise_iff (P.lamN p) (P.muN p) (hP.2.2.2.1 p).1
        (hP.2.2.2.1 p).2 (U'.sxx p) (U'.syy p) (U'.szz p)
        ((diff3DVxX G *ᵥ U.vx) p) ((diff3DVyY G *ᵥ U.vy) p) (dz.dzVz p)).mpr ⟨h1 p, h2 p, h3 p⟩
    exact ⟨fun p ↦ by rw [← (hp p).1]; ring, fun p ↦ by rw [← (hp p).2.1]; ring,
      fun p ↦ by rw [← (hp p).2.2]; ring⟩
/-- Equivalence between the compliance semi-discretized ODE `IsElasticODEStep` and the explicit
stiffness form `IsElasticStiffnessODEStep` whenever `G.IsSBP` and `P.IsPhysical`. -/
theorem isElasticODEStep_iff_stiffness {G : Grid3DOps nx mx ny my nz mz} (hG : G.IsSBP)
    {P : IsotropicMedium3D nx mx ny my nz mz} (hP : P.IsPhysical)
    (U : StaggeredWaveField nx mx ny my nz mz)
    (dz : ZDerivApprox nx mx ny my nz mz)
    (U' : StaggeredWaveField nx mx ny my nz mz) :
    IsElasticODEStep G P U dz U' ↔ IsElasticStiffnessODEStep G P U dz U' := by
  obtain ⟨hwVx, hwVy, hwVz, hwN, hwXY, hwYZ, hwXZ⟩ := weight3D_pos_of_sbp hG
  have hVx := norm_diag_mulVec_iff hwVx hP.1 U'.vx
    (diff3DSxxX G *ᵥ U.sxx + diff3DSxyY G *ᵥ U.sxy + dz.dzSxz)
  have hVy := norm_diag_mulVec_iff hwVy hP.2.1 U'.vy
    (diff3DSxyX G *ᵥ U.sxy + diff3DSyyY G *ᵥ U.syy + dz.dzSyz)
  have hVz := norm_diag_mulVec_iff hwVz hP.2.2.1 U'.vz
    (diff3DSxzX G *ᵥ U.sxz + diff3DSyzY G *ᵥ U.syz + dz.dzSzz)
  have hXY := norm_invDiag_mulVec_iff hwXY hP.2.2.2.2.1 U'.sxy
    (diff3DVyX G *ᵥ U.vy + diff3DVxY G *ᵥ U.vx)
  have hYZ := norm_invDiag_mulVec_iff hwYZ hP.2.2.2.2.2.1 U'.syz (diff3DVzY G *ᵥ U.vz + dz.dzVy)
  have hXZ := norm_invDiag_mulVec_iff hwXZ hP.2.2.2.2.2.2 U'.sxz (dz.dzVx + diff3DVzX G *ᵥ U.vz)
  have hNorm := normal_three_iff_stiffness hwN hP U U' dz
  rw [← norm3DVx_eq_diagonal G] at hVx; rw [← norm3DVy_eq_diagonal G] at hVy
  rw [← norm3DVz_eq_diagonal G] at hVz; rw [← norm3DSxy_eq_diagonal G] at hXY
  rw [← norm3DSyz_eq_diagonal G] at hYZ; rw [← norm3DSxz_eq_diagonal G] at hXZ
  unfold IsElasticODEStep IsElasticStiffnessODEStep; rw [hVx, hVy, hVz, hXY, hYZ, hXZ]
  exact ⟨fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ ↦ let h := hNorm.mp ⟨a4, a5, a6⟩
      ⟨a1, a2, a3, h.1, h.2.1, h.2.2, a7, a8, a9⟩,
    fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ ↦ let h := hNorm.mpr ⟨a4, a5, a6⟩
      ⟨a1, a2, a3, h.1, h.2.1, h.2.2, a7, a8, a9⟩⟩
/-- Sum of the six `yz`-face boundary energy flux terms (along `x = x_L` and `x = x_R`). -/
def yzFaceFlux3D (G : Grid3DOps nx mx ny my nz mz)
    (U : StaggeredWaveField nx mx ny my nz mz) : ℝ :=
  -wInner (faceWeight2D G.oy.aN G.oz.aN) (trace3D1 G.ox.eL U.sxx) (trace3D1 G.ox.pL U.vx) +
    wInner (faceWeight2D G.oy.aN G.oz.aN) (trace3D1 G.ox.eR U.sxx) (trace3D1 G.ox.pR U.vx) -
    wInner (faceWeight2D G.oy.aM G.oz.aN) (trace3D1 G.ox.pL U.sxy) (trace3D1 G.ox.eL U.vy) +
    wInner (faceWeight2D G.oy.aM G.oz.aN) (trace3D1 G.ox.pR U.sxy) (trace3D1 G.ox.eR U.vy) -
    wInner (faceWeight2D G.oy.aN G.oz.aM) (trace3D1 G.ox.pL U.sxz) (trace3D1 G.ox.eL U.vz) +
    wInner (faceWeight2D G.oy.aN G.oz.aM) (trace3D1 G.ox.pR U.sxz) (trace3D1 G.ox.eR U.vz)
/-- Sum of the six `xz`-face boundary energy flux terms (along `y = y_L` and `y = y_R`). -/
def xzFaceFlux3D (G : Grid3DOps nx mx ny my nz mz)
    (U : StaggeredWaveField nx mx ny my nz mz) : ℝ :=
  -wInner (faceWeight2D G.ox.aM G.oz.aN) (trace3D2 G.oy.pL U.sxy) (trace3D2 G.oy.eL U.vx) +
    wInner (faceWeight2D G.ox.aM G.oz.aN) (trace3D2 G.oy.pR U.sxy) (trace3D2 G.oy.eR U.vx) -
    wInner (faceWeight2D G.ox.aN G.oz.aN) (trace3D2 G.oy.eL U.syy) (trace3D2 G.oy.pL U.vy) +
    wInner (faceWeight2D G.ox.aN G.oz.aN) (trace3D2 G.oy.eR U.syy) (trace3D2 G.oy.pR U.vy) -
    wInner (faceWeight2D G.ox.aN G.oz.aM) (trace3D2 G.oy.pL U.syz) (trace3D2 G.oy.eL U.vz) +
    wInner (faceWeight2D G.ox.aN G.oz.aM) (trace3D2 G.oy.pR U.syz) (trace3D2 G.oy.eR U.vz)
/-- Top (`z = z_L`) three `xy`-face boundary energy flux terms. -/
def xyFaceFlux3DTop (G : Grid3DOps nx mx ny my nz mz)
    (U : StaggeredWaveField nx mx ny my nz mz) : ℝ :=
  -wInner (faceWeight2D G.ox.aM G.oy.aN) (trace3D3 G.oz.pL U.sxz) (trace3D3 G.oz.eL U.vx) -
    wInner (faceWeight2D G.ox.aN G.oy.aM) (trace3D3 G.oz.pL U.syz) (trace3D3 G.oz.eL U.vy) -
    wInner (faceWeight2D G.ox.aN G.oy.aN) (trace3D3 G.oz.eL U.szz) (trace3D3 G.oz.pL U.vz)
theorem xyFaceFlux3DTop_def (G : Grid3DOps nx mx ny my nz mz)
    (U : StaggeredWaveField nx mx ny my nz mz) :
    xyFaceFlux3DTop G U =
      -wInner (faceWeight2D G.ox.aM G.oy.aN) (trace3D3 G.oz.pL U.sxz) (trace3D3 G.oz.eL U.vx) -
        wInner (faceWeight2D G.ox.aN G.oy.aM) (trace3D3 G.oz.pL U.syz) (trace3D3 G.oz.eL U.vy) -
        wInner (faceWeight2D G.ox.aN G.oy.aN) (trace3D3 G.oz.eL U.szz) (trace3D3 G.oz.pL U.vz) :=
  rfl
/-- Bottom (`z = z_R`) three `xy`-face boundary energy flux terms. -/
def xyFaceFlux3DBottom (G : Grid3DOps nx mx ny my nz mz)
    (U : StaggeredWaveField nx mx ny my nz mz) : ℝ :=
  wInner (faceWeight2D G.ox.aM G.oy.aN) (trace3D3 G.oz.pR U.sxz) (trace3D3 G.oz.eR U.vx) +
    wInner (faceWeight2D G.ox.aN G.oy.aM) (trace3D3 G.oz.pR U.syz) (trace3D3 G.oz.eR U.vy) +
    wInner (faceWeight2D G.ox.aN G.oy.aN) (trace3D3 G.oz.eR U.szz) (trace3D3 G.oz.pR U.vz)
theorem xyFaceFlux3DBottom_def (G : Grid3DOps nx mx ny my nz mz)
    (U : StaggeredWaveField nx mx ny my nz mz) :
    xyFaceFlux3DBottom G U =
      wInner (faceWeight2D G.ox.aM G.oy.aN) (trace3D3 G.oz.pR U.sxz) (trace3D3 G.oz.eR U.vx) +
        wInner (faceWeight2D G.ox.aN G.oy.aM) (trace3D3 G.oz.pR U.syz) (trace3D3 G.oz.eR U.vy) +
        wInner (faceWeight2D G.ox.aN G.oy.aN) (trace3D3 G.oz.eR U.szz) (trace3D3 G.oz.pR U.vz) :=
  rfl
/-- Sum of all six `xy`-face boundary energy flux terms (along `z = z_L` and `z = z_R`). -/
def xyFaceFlux3D (G : Grid3DOps nx mx ny my nz mz)
    (U : StaggeredWaveField nx mx ny my nz mz) : ℝ :=
  -wInner (faceWeight2D G.ox.aM G.oy.aN) (trace3D3 G.oz.pL U.sxz) (trace3D3 G.oz.eL U.vx) +
    wInner (faceWeight2D G.ox.aM G.oy.aN) (trace3D3 G.oz.pR U.sxz) (trace3D3 G.oz.eR U.vx) -
    wInner (faceWeight2D G.ox.aN G.oy.aM) (trace3D3 G.oz.pL U.syz) (trace3D3 G.oz.eL U.vy) +
    wInner (faceWeight2D G.ox.aN G.oy.aM) (trace3D3 G.oz.pR U.syz) (trace3D3 G.oz.eR U.vy) -
    wInner (faceWeight2D G.ox.aN G.oy.aN) (trace3D3 G.oz.eL U.szz) (trace3D3 G.oz.pL U.vz) +
    wInner (faceWeight2D G.ox.aN G.oy.aN) (trace3D3 G.oz.eR U.szz) (trace3D3 G.oz.pR U.vz)
/-- Splitting `xyFaceFlux3D` into top (`z = z_L`) and bottom (`z = z_R`) `xy`-face parts. -/
theorem xyFaceFlux3D_eq_top_add_bottom (G : Grid3DOps nx mx ny my nz mz)
    (U : StaggeredWaveField nx mx ny my nz mz) :
    xyFaceFlux3D G U = xyFaceFlux3DTop G U + xyFaceFlux3DBottom G U := by
  simp only [xyFaceFlux3D, xyFaceFlux3DTop, xyFaceFlux3DBottom]; ring
/-- Vertical (`z`-direction) volume power pairing `U` with `z`-derivative approximations `dz`. -/
def zVolumePower3D (G : Grid3DOps nx mx ny my nz mz)
    (U : StaggeredWaveField nx mx ny my nz mz) (dz : ZDerivApprox nx mx ny my nz mz) : ℝ :=
  U.vx ⬝ᵥ (norm3DVx G *ᵥ dz.dzSxz) + U.sxz ⬝ᵥ (norm3DSxz G *ᵥ dz.dzVx) +
    (U.vy ⬝ᵥ (norm3DVy G *ᵥ dz.dzSyz) + U.syz ⬝ᵥ (norm3DSyz G *ᵥ dz.dzVy)) +
    (U.vz ⬝ᵥ (norm3DVz G *ᵥ dz.dzSzz) + U.szz ⬝ᵥ (norm3DSzz G *ᵥ dz.dzVz))
theorem zVolumePower3D_def (G : Grid3DOps nx mx ny my nz mz)
    (U : StaggeredWaveField nx mx ny my nz mz) (dz : ZDerivApprox nx mx ny my nz mz) :
    zVolumePower3D G U dz =
      U.vx ⬝ᵥ (norm3DVx G *ᵥ dz.dzSxz) + U.sxz ⬝ᵥ (norm3DSxz G *ᵥ dz.dzVx) +
        (U.vy ⬝ᵥ (norm3DVy G *ᵥ dz.dzSyz) + U.syz ⬝ᵥ (norm3DSyz G *ᵥ dz.dzVy)) +
        (U.vz ⬝ᵥ (norm3DVz G *ᵥ dz.dzSzz) + U.szz ⬝ᵥ (norm3DSzz G *ᵥ dz.dzVz)) := rfl
/-- Additive splitting of `zVolumePower3D` in `dz`. -/
theorem zVolumePower3D_add (G : Grid3DOps nx mx ny my nz mz)
    (U : StaggeredWaveField nx mx ny my nz mz) (dz₁ dz₂ : ZDerivApprox nx mx ny my nz mz) :
    zVolumePower3D G U (dz₁ + dz₂) = zVolumePower3D G U dz₁ + zVolumePower3D G U dz₂ := by
  change U.vx ⬝ᵥ (norm3DVx G *ᵥ (dz₁.dzSxz + dz₂.dzSxz)) +
      U.sxz ⬝ᵥ (norm3DSxz G *ᵥ (dz₁.dzVx + dz₂.dzVx)) +
      (U.vy ⬝ᵥ (norm3DVy G *ᵥ (dz₁.dzSyz + dz₂.dzSyz)) +
        U.syz ⬝ᵥ (norm3DSyz G *ᵥ (dz₁.dzVy + dz₂.dzVy))) +
      (U.vz ⬝ᵥ (norm3DVz G *ᵥ (dz₁.dzSzz + dz₂.dzSzz)) +
        U.szz ⬝ᵥ (norm3DSzz G *ᵥ (dz₁.dzVz + dz₂.dzVz))) = _
  simp only [zVolumePower3D, Matrix.mulVec_add, dotProduct_add]; ring
/-- Vanishing of `yz`-face fluxes under periodic `x` boundary conditions. -/
theorem yzFaceFlux3D_eq_zero_of_periodic {G : Grid3DOps nx mx ny my nz mz}
    (hx : G.ox.IsPeriodic) (U : StaggeredWaveField nx mx ny my nz mz) :
    yzFaceFlux3D G U = 0 := by
  rcases hx with ⟨heL, heR, hpL, hpR, _⟩; simp [yzFaceFlux3D, heL, heR, hpL, hpR, trace3D1_def]
/-- Vanishing of `xz`-face fluxes under periodic `y` boundary conditions. -/
theorem xzFaceFlux3D_eq_zero_of_periodic {G : Grid3DOps nx mx ny my nz mz}
    (hy : G.oy.IsPeriodic) (U : StaggeredWaveField nx mx ny my nz mz) :
    xzFaceFlux3D G U = 0 := by
  rcases hy with ⟨heL, heR, hpL, hpR, _⟩; simp [xzFaceFlux3D, heL, heR, hpL, hpR, trace3D2_def]
private lemma hasDerivAt_half_wInner {ι : Type*} [Fintype ι] (w : ι → ℝ)
    {U : ℝ → ι → ℝ} {U' : ι → ℝ} {t : ℝ} (hU : ∀ i, HasDerivAt (fun s ↦ U s i) (U' i) t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * wInner w (U s) (U s)) (wInner w (U t) U') t := by
  have hfun : (fun s ↦ (1 / 2 : ℝ) * wInner w (U s) (U s)) =
      fun s ↦ ∑ i : ι, (1 / 2 : ℝ) * w i * (U s i * U s i) := by
    ext s; simp only [wInner_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hval : wInner w (U t) U' = ∑ i : ι, (1 / 2 : ℝ) * w i * (U' i * U t i + U t i * U' i) := by
    simp only [wInner_def]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfun, hval]
  exact HasDerivAt.fun_sum fun i _ ↦ ((hU i).fun_mul (hU i)).const_mul ((1 / 2 : ℝ) * w i)

private lemma hasDerivAt_wInner_pair {ι : Type*} [Fintype ι] (w : ι → ℝ)
    {A B : ℝ → ι → ℝ} {A' B' : ι → ℝ} {t : ℝ}
    (hA : ∀ i, HasDerivAt (fun s ↦ A s i) (A' i) t)
    (hB : ∀ i, HasDerivAt (fun s ↦ B s i) (B' i) t) :
    HasDerivAt (fun s ↦ wInner w (A s) (B s)) (wInner w (A t) B' + wInner w (B t) A') t := by
  have hfun : (fun s ↦ wInner w (A s) (B s)) = fun s ↦ ∑ i : ι, w i * (A s i * B s i) := by
    ext s; simp only [wInner_def]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hval : wInner w (A t) B' + wInner w (B t) A' =
      ∑ i : ι, w i * (A' i * B t i + A t i * B' i) := by
    simp only [wInner_def, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfun, hval]; exact HasDerivAt.fun_sum fun i _ ↦ ((hA i).fun_mul (hB i)).const_mul (w i)

private lemma wInner_diag_mulVec_add3 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {w a : ι → ℝ} (hM : M = Matrix.diagonal w) {u u' r1 r2 r3 : ι → ℝ}
    (heq : (M * Matrix.diagonal a) *ᵥ u' = M *ᵥ (r1 + r2 + r3)) :
    wInner (w * a) u u' = u ⬝ᵥ (M *ᵥ r1) + u ⬝ᵥ (M *ᵥ r2) + u ⬝ᵥ (M *ᵥ r3) := by
  rw [wInner_eq_dotProduct_diagonal]
  change u ⬝ᵥ (Matrix.diagonal (fun p ↦ w p * a p) *ᵥ u') = _
  rw [← Matrix.diagonal_mul_diagonal, ← hM, heq, Matrix.mulVec_add, Matrix.mulVec_add,
    dotProduct_add, dotProduct_add]

private lemma wInner_diag_mulVec_add2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {w a : ι → ℝ} (hM : M = Matrix.diagonal w) {u u' r1 r2 : ι → ℝ}
    (heq : (M * Matrix.diagonal a) *ᵥ u' = M *ᵥ (r1 + r2)) :
    wInner (w * a) u u' = u ⬝ᵥ (M *ᵥ r1) + u ⬝ᵥ (M *ᵥ r2) := by
  rw [wInner_eq_dotProduct_diagonal]
  change u ⬝ᵥ (Matrix.diagonal (fun p ↦ w p * a p) *ᵥ u') = _
  rw [← Matrix.diagonal_mul_diagonal, ← hM, heq, Matrix.mulVec_add, dotProduct_add]

private lemma wInner_normal_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {w : ι → ℝ} (sd so1 so2 : ι → ℝ) (hM : M = Matrix.diagonal w)
    {u u1 u2 u3 rhs : ι → ℝ}
    (heq : (M * Matrix.diagonal sd) *ᵥ u1 + (M * Matrix.diagonal so1) *ᵥ u2 +
      (M * Matrix.diagonal so2) *ᵥ u3 = M *ᵥ rhs) :
    wInner (w * sd) u u1 + wInner (w * so1) u u2 + wInner (w * so2) u u3 = u ⬝ᵥ (M *ᵥ rhs) := by
  rw [wInner_eq_dotProduct_diagonal, wInner_eq_dotProduct_diagonal, wInner_eq_dotProduct_diagonal]
  have d1 : Matrix.diagonal (w * sd) = M * Matrix.diagonal sd := by
    rw [hM, Matrix.diagonal_mul_diagonal]; rfl
  have d2 : Matrix.diagonal (w * so1) = M * Matrix.diagonal so1 := by
    rw [hM, Matrix.diagonal_mul_diagonal]; rfl
  have d3 : Matrix.diagonal (w * so2) = M * Matrix.diagonal so2 := by
    rw [hM, Matrix.diagonal_mul_diagonal]; rfl
  rw [d1, d2, d3, ← dotProduct_add, ← dotProduct_add, heq]
private lemma hasDerivAt_normalStrainEnergy {G : Grid3DOps nx mx ny my nz mz}
    (P : IsotropicMedium3D nx mx ny my nz mz)
    {U : ℝ → StaggeredWaveField nx mx ny my nz mz} {U' : StaggeredWaveField nx mx ny my nz mz}
    {t : ℝ} (hSxx : ∀ p, HasDerivAt (fun s ↦ (U s).sxx p) (U'.sxx p) t)
    (hSyy : ∀ p, HasDerivAt (fun s ↦ (U s).syy p) (U'.syy p) t)
    (hSzz : ∀ p, HasDerivAt (fun s ↦ (U s).szz p) (U'.szz p) t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) *
      (wInner (weight3DNormal G * P.sDiagN) (U s).sxx (U s).sxx +
        wInner (weight3DNormal G * P.sDiagN) (U s).syy (U s).syy +
        wInner (weight3DNormal G * P.sDiagN) (U s).szz (U s).szz +
        2 * wInner (weight3DNormal G * P.sOffN) (U s).sxx (U s).syy +
        2 * wInner (weight3DNormal G * P.sOffN) (U s).syy (U s).szz +
        2 * wInner (weight3DNormal G * P.sOffN) (U s).szz (U s).sxx))
      ((wInner (weight3DNormal G * P.sDiagN) (U t).sxx U'.sxx +
          wInner (weight3DNormal G * P.sOffN) (U t).sxx U'.syy +
          wInner (weight3DNormal G * P.sOffN) (U t).sxx U'.szz) +
        (wInner (weight3DNormal G * P.sOffN) (U t).syy U'.sxx +
          wInner (weight3DNormal G * P.sDiagN) (U t).syy U'.syy +
          wInner (weight3DNormal G * P.sOffN) (U t).syy U'.szz) +
        (wInner (weight3DNormal G * P.sOffN) (U t).szz U'.sxx +
          wInner (weight3DNormal G * P.sOffN) (U t).szz U'.syy +
          wInner (weight3DNormal G * P.sDiagN) (U t).szz U'.szz)) t := by
  have h1 := ((hasDerivAt_half_wInner (weight3DNormal G * P.sDiagN) hSxx).fun_add
    (hasDerivAt_half_wInner (weight3DNormal G * P.sDiagN) hSyy)).fun_add
    (hasDerivAt_half_wInner (weight3DNormal G * P.sDiagN) hSzz)
  have hd1 := ((hasDerivAt_wInner_pair (weight3DNormal G * P.sOffN) hSxx hSyy).const_mul
    2).const_mul (1 / 2 : ℝ)
  have hd2 := ((hasDerivAt_wInner_pair (weight3DNormal G * P.sOffN) hSyy hSzz).const_mul
    2).const_mul (1 / 2 : ℝ)
  have hd3 := ((hasDerivAt_wInner_pair (weight3DNormal G * P.sOffN) hSzz hSxx).const_mul
    2).const_mul (1 / 2 : ℝ)
  convert h1.fun_add (hd1.fun_add (hd2.fun_add hd3)) using 1 <;> [ext s; skip] <;> ring
/-- Master time-derivative energy balance for any 3D trajectory `U` solving `IsElasticODEStep`
with arbitrary `z`-derivative approximation `dz`: `dE/dt = yzFaceFlux3D + xzFaceFlux3D +
zVolumePower3D`. -/
theorem hasDerivAt_discreteElasticEnergy3D_with_zDeriv
    {G : Grid3DOps nx mx ny my nz mz} (hG : G.IsSBP) (P : IsotropicMedium3D nx mx ny my nz mz)
    {U : ℝ → StaggeredWaveField nx mx ny my nz mz} {U' : StaggeredWaveField nx mx ny my nz mz}
    {dz : ZDerivApprox nx mx ny my nz mz} {t : ℝ}
    (hVx : ∀ p, HasDerivAt (fun s ↦ (U s).vx p) (U'.vx p) t)
    (hVy : ∀ p, HasDerivAt (fun s ↦ (U s).vy p) (U'.vy p) t)
    (hVz : ∀ p, HasDerivAt (fun s ↦ (U s).vz p) (U'.vz p) t)
    (hSxx : ∀ p, HasDerivAt (fun s ↦ (U s).sxx p) (U'.sxx p) t)
    (hSyy : ∀ p, HasDerivAt (fun s ↦ (U s).syy p) (U'.syy p) t)
    (hSzz : ∀ p, HasDerivAt (fun s ↦ (U s).szz p) (U'.szz p) t)
    (hSxy : ∀ p, HasDerivAt (fun s ↦ (U s).sxy p) (U'.sxy p) t)
    (hSyz : ∀ p, HasDerivAt (fun s ↦ (U s).syz p) (U'.syz p) t)
    (hSxz : ∀ p, HasDerivAt (fun s ↦ (U s).sxz p) (U'.sxz p) t)
    (hODE : IsElasticODEStep G P (U t) dz U') :
    HasDerivAt (fun s ↦ discreteElasticEnergy3D G P (U s))
      (yzFaceFlux3D G (U t) + xzFaceFlux3D G (U t) + zVolumePower3D G (U t) dz) t := by
  have hdAll := ((((((hasDerivAt_half_wInner (weight3DVx G * P.rhoVx) hVx).fun_add
    (hasDerivAt_half_wInner (weight3DVy G * P.rhoVy) hVy)).fun_add
    (hasDerivAt_half_wInner (weight3DVz G * P.rhoVz) hVz)).fun_add
    (hasDerivAt_normalStrainEnergy (G := G) P hSxx hSyy hSzz)).fun_add
    (hasDerivAt_half_wInner (weight3DSxy G * fun p ↦ (P.muXY p)⁻¹) hSxy)).fun_add
    (hasDerivAt_half_wInner (weight3DSyz G * fun p ↦ (P.muYZ p)⁻¹) hSyz)).fun_add
    (hasDerivAt_half_wInner (weight3DSxz G * fun p ↦ (P.muXZ p)⁻¹) hSxz)
  rcases hODE with ⟨eVx, eVy, eVz, eSxx, eSyy, eSzz, eSxy, eSyz, eSxz⟩
  have hL_vx := wInner_diag_mulVec_add3 (norm3DVx_eq_diagonal G) (u := (U t).vx) eVx
  have hL_vy := wInner_diag_mulVec_add3 (norm3DVy_eq_diagonal G) (u := (U t).vy) eVy
  have hL_vz := wInner_diag_mulVec_add3 (norm3DVz_eq_diagonal G) (u := (U t).vz) eVz
  have hL_sxx := wInner_normal_row P.sDiagN P.sOffN P.sOffN (norm3DSxx_eq_diagonal G)
    (u := (U t).sxx) eSxx
  have hL_syy := wInner_normal_row P.sOffN P.sDiagN P.sOffN (norm3DSyy_eq_diagonal G)
    (u := (U t).syy) eSyy
  have hL_szz := wInner_normal_row P.sOffN P.sOffN P.sDiagN (norm3DSzz_eq_diagonal G)
    (u := (U t).szz) eSzz
  have hL_sxy := wInner_diag_mulVec_add2 (norm3DSxy_eq_diagonal G) (u := (U t).sxy) eSxy
  have hL_syz := wInner_diag_mulVec_add2 (norm3DSyz_eq_diagonal G) (u := (U t).syz) eSyz
  have hL_sxz := wInner_diag_mulVec_add2 (norm3DSxz_eq_diagonal G) (u := (U t).sxz) eSxz
  convert hdAll using 1
  · ext s; rfl
  · rw [hL_vx, hL_vy, hL_vz, hL_sxx, hL_syy, hL_szz, hL_sxy, hL_syz, hL_sxz]
    simp only [yzFaceFlux3D, xzFaceFlux3D, zVolumePower3D, norm3DSxx, norm3DSyy, norm3DVx,
      norm3DVy, norm3DVz, norm3DSxy, norm3DSyz, norm3DSxz, diff3DVxX, diff3DSxxX, diff3DSxyX,
      diff3DVyX, diff3DSxzX, diff3DVzX, diff3DSxyY, diff3DVxY, diff3DSyyY, diff3DVyY, diff3DSyzY,
      diff3DVzY] at *
    linarith [ibp_kronecker3_dir1 hG.1 G.oy.aN G.oz.aN (U t).sxx (U t).vx,
      ibp_kronecker3_dir1 hG.1.dual G.oy.aM G.oz.aN (U t).sxy (U t).vy,
      ibp_kronecker3_dir1 hG.1.dual G.oy.aN G.oz.aM (U t).sxz (U t).vz,
      ibp_kronecker3_dir2 hG.2.1.dual G.ox.aM G.oz.aN (U t).sxy (U t).vx,
      ibp_kronecker3_dir2 hG.2.1 G.ox.aN G.oz.aN (U t).syy (U t).vy,
      ibp_kronecker3_dir2 hG.2.1.dual G.ox.aN G.oz.aM (U t).syz (U t).vz]
/-- Exact reduction of `zVolumePower3D` on `standardZDerivApprox` to the six `xy`-face flux terms
via 3D directional SBP integration by parts along the `z`-axis. -/
theorem zVolumePower3D_standard {G : Grid3DOps nx mx ny my nz mz} (hG : G.IsSBP)
    (U : StaggeredWaveField nx mx ny my nz mz) :
    zVolumePower3D G U (standardZDerivApprox G U) = xyFaceFlux3D G U := by
  have hz1 := ibp_kronecker3_dir3 hG.2.2.dual G.ox.aM G.oy.aN (U.sxz) (U.vx)
  have hz2 := ibp_kronecker3_dir3 hG.2.2.dual G.ox.aN G.oy.aM (U.syz) (U.vy)
  have hz3 := ibp_kronecker3_dir3 hG.2.2 G.ox.aN G.oy.aN (U.szz) (U.vz)
  simp only [zVolumePower3D, standardZDerivApprox, norm3DVx, norm3DSxz, norm3DVy, norm3DSyz,
    norm3DVz, norm3DSzz, diff3DSxzZ, diff3DVxZ, diff3DSyzZ, diff3DVyZ, diff3DSzzZ, diff3DVzZ,
    xyFaceFlux3D] at *
  linarith [hz1, hz2, hz3]
/-- Time-derivative boundary flux theorem for the unmodified 3D semi-discretized elastic wave
system: `dE/dt` equals the 18-term boundary flux sum on the `yz`, `xz`, and `xy` faces. -/
theorem hasDerivAt_discreteElasticEnergy3D_boundary
    {G : Grid3DOps nx mx ny my nz mz} (hG : G.IsSBP) (P : IsotropicMedium3D nx mx ny my nz mz)
    {U : ℝ → StaggeredWaveField nx mx ny my nz mz}
    {U' : StaggeredWaveField nx mx ny my nz mz} {t : ℝ}
    (hVx : ∀ p, HasDerivAt (fun s ↦ (U s).vx p) (U'.vx p) t)
    (hVy : ∀ p, HasDerivAt (fun s ↦ (U s).vy p) (U'.vy p) t)
    (hVz : ∀ p, HasDerivAt (fun s ↦ (U s).vz p) (U'.vz p) t)
    (hSxx : ∀ p, HasDerivAt (fun s ↦ (U s).sxx p) (U'.sxx p) t)
    (hSyy : ∀ p, HasDerivAt (fun s ↦ (U s).syy p) (U'.syy p) t)
    (hSzz : ∀ p, HasDerivAt (fun s ↦ (U s).szz p) (U'.szz p) t)
    (hSxy : ∀ p, HasDerivAt (fun s ↦ (U s).sxy p) (U'.sxy p) t)
    (hSyz : ∀ p, HasDerivAt (fun s ↦ (U s).syz p) (U'.syz p) t)
    (hSxz : ∀ p, HasDerivAt (fun s ↦ (U s).sxz p) (U'.sxz p) t)
    (hODE : IsElasticODEStep G P (U t) (standardZDerivApprox G (U t)) U') :
    HasDerivAt (fun s ↦ discreteElasticEnergy3D G P (U s))
      (yzFaceFlux3D G (U t) + xzFaceFlux3D G (U t) + xyFaceFlux3D G (U t)) t := by
  have hd := hasDerivAt_discreteElasticEnergy3D_with_zDeriv hG P hVx hVy hVz hSxx hSyy hSzz
    hSxy hSyz hSxz hODE
  rwa [zVolumePower3D_standard hG (U t)] at hd

end ZDerivAndFlux

/-! ### 5. Free-Surface SATs on `xy`-Faces and Global Energy Conservation -/

section FreeSurfaceSAT
variable {nx mx ny my nz mz : ℕ}
/-- Lifted top (`z = z_L`) free-surface SAT penalty increment to the `z`-derivatives of
`(σ_{xz}, σ_{yz}, σ_{zz})`. -/
noncomputable def freeSurfaceTopZPenalty (G : Grid3DOps nx mx ny my nz mz)
    (U : StaggeredWaveField nx mx ny my nz mz) : ZDerivApprox nx mx ny my nz mz where
  dzSxz := kronecker3 (1 : Matrix (Fin mx) (Fin mx) ℝ) (1 : Matrix (Fin ny) (Fin ny) ℝ)
    (Matrix.replicateCol Unit ((Matrix.diagonal G.oz.aN)⁻¹ *ᵥ G.oz.eL)) *ᵥ
      fun q : Fin mx × Fin ny × Unit ↦ trace3D3 G.oz.pL U.sxz (q.1, q.2.1)
  dzSyz := kronecker3 (1 : Matrix (Fin nx) (Fin nx) ℝ) (1 : Matrix (Fin my) (Fin my) ℝ)
    (Matrix.replicateCol Unit ((Matrix.diagonal G.oz.aN)⁻¹ *ᵥ G.oz.eL)) *ᵥ
      fun q : Fin nx × Fin my × Unit ↦ trace3D3 G.oz.pL U.syz (q.1, q.2.1)
  dzSzz := kronecker3 (1 : Matrix (Fin nx) (Fin nx) ℝ) (1 : Matrix (Fin ny) (Fin ny) ℝ)
    (Matrix.replicateCol Unit ((Matrix.diagonal G.oz.aM)⁻¹ *ᵥ G.oz.pL)) *ᵥ
      fun q : Fin nx × Fin ny × Unit ↦ trace3D3 G.oz.eL U.szz (q.1, q.2.1)
  dzVx := 0; dzVy := 0; dzVz := 0
/-- Lifted bottom (`z = z_R`) free-surface SAT penalty increment to the `z`-derivatives of
`(σ_{xz}, σ_{yz}, σ_{zz})`. -/
noncomputable def freeSurfaceBottomZPenalty (G : Grid3DOps nx mx ny my nz mz)
    (U : StaggeredWaveField nx mx ny my nz mz) : ZDerivApprox nx mx ny my nz mz where
  dzSxz := -(kronecker3 (1 : Matrix (Fin mx) (Fin mx) ℝ) (1 : Matrix (Fin ny) (Fin ny) ℝ)
    (Matrix.replicateCol Unit ((Matrix.diagonal G.oz.aN)⁻¹ *ᵥ G.oz.eR)) *ᵥ
      fun q : Fin mx × Fin ny × Unit ↦ trace3D3 G.oz.pR U.sxz (q.1, q.2.1))
  dzSyz := -(kronecker3 (1 : Matrix (Fin nx) (Fin nx) ℝ) (1 : Matrix (Fin my) (Fin my) ℝ)
    (Matrix.replicateCol Unit ((Matrix.diagonal G.oz.aN)⁻¹ *ᵥ G.oz.eR)) *ᵥ
      fun q : Fin nx × Fin my × Unit ↦ trace3D3 G.oz.pR U.syz (q.1, q.2.1))
  dzSzz := -(kronecker3 (1 : Matrix (Fin nx) (Fin nx) ℝ) (1 : Matrix (Fin ny) (Fin ny) ℝ)
    (Matrix.replicateCol Unit ((Matrix.diagonal G.oz.aM)⁻¹ *ᵥ G.oz.pR)) *ᵥ
      fun q : Fin nx × Fin ny × Unit ↦ trace3D3 G.oz.eR U.szz (q.1, q.2.1))
  dzVx := 0; dzVy := 0; dzVz := 0
/-- Modified `z`-derivative approximation imposing homogeneous free-surface SATs on both the top
(`z = z_L`) and bottom (`z = z_R`) `xy`-faces. -/
noncomputable def freeSurfaceBothZDerivApprox (G : Grid3DOps nx mx ny my nz mz)
    (U : StaggeredWaveField nx mx ny my nz mz) : ZDerivApprox nx mx ny my nz mz :=
  standardZDerivApprox G U + freeSurfaceTopZPenalty G U + freeSurfaceBottomZPenalty G U

private lemma kronecker3_id_id_repCol_mulVec {Ix Iy Iz : Type*}
    [Fintype Ix] [Fintype Iy] [DecidableEq Ix] [DecidableEq Iy]
    (v : Iz → ℝ) (g : Ix × Iy → ℝ) (p : Ix × Iy × Iz) :
    (kronecker3 (1 : Matrix Ix Ix ℝ) (1 : Matrix Iy Iy ℝ)
      (Matrix.replicateCol Unit v) *ᵥ fun q : Ix × Iy × Unit ↦ g (q.1, q.2.1)) p =
      v p.2.2 * g (p.1, p.2.1) := by
  rw [kronecker3_one_one_mulVec]; simp [Matrix.mulVec, dotProduct, Matrix.replicateCol]

private lemma norm3D_mulVec_lift {Ix Iy Iz : Type*} [Fintype Ix] [Fintype Iy] [Fintype Iz]
    [DecidableEq Ix] [DecidableEq Iy] [DecidableEq Iz] (wx : Ix → ℝ) (wy : Iy → ℝ)
    {az : Iz → ℝ} (haz : ∀ i, 0 < az i) (b : Iz → ℝ) (g : Ix × Iy → ℝ) :
    kronecker3 (Matrix.diagonal wx) (Matrix.diagonal wy) (Matrix.diagonal az) *ᵥ
        (kronecker3 (1 : Matrix Ix Ix ℝ) (1 : Matrix Iy Iy ℝ)
          (Matrix.replicateCol Unit ((Matrix.diagonal az)⁻¹ *ᵥ b)) *ᵥ
            fun q : Ix × Iy × Unit ↦ g (q.1, q.2.1)) =
      fun p : Ix × Iy × Iz ↦ wx p.1 * wy p.2.1 * b p.2.2 * g (p.1, p.2.1) := by
  have hdiag : (Matrix.diagonal az)⁻¹ = Matrix.diagonal (fun i ↦ (az i)⁻¹) :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
          mul_inv_cancel₀ (haz i).ne']
      · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij])
  ext ⟨ix, iy, iz⟩
  rw [kronecker3_diagonal, Matrix.mulVec_diagonal, kronecker3_id_id_repCol_mulVec, hdiag,
    Matrix.mulVec_diagonal]
  dsimp only
  calc wx ix * wy iy * az iz * ((az iz)⁻¹ * b iz * g (ix, iy))
      = wx ix * wy iy * (az iz * (az iz)⁻¹) * b iz * g (ix, iy) := by ring
    _ = wx ix * wy iy * b iz * g (ix, iy) := by rw [mul_inv_cancel₀ (haz iz).ne', mul_one]

private lemma norm3D_mulVec_neg_lift {Ix Iy Iz : Type*} [Fintype Ix] [Fintype Iy] [Fintype Iz]
    [DecidableEq Ix] [DecidableEq Iy] [DecidableEq Iz] (wx : Ix → ℝ) (wy : Iy → ℝ)
    {az : Iz → ℝ} (haz : ∀ i, 0 < az i) (b : Iz → ℝ) (g : Ix × Iy → ℝ) :
    kronecker3 (Matrix.diagonal wx) (Matrix.diagonal wy) (Matrix.diagonal az) *ᵥ
        (-(kronecker3 (1 : Matrix Ix Ix ℝ) (1 : Matrix Iy Iy ℝ)
          (Matrix.replicateCol Unit ((Matrix.diagonal az)⁻¹ *ᵥ b)) *ᵥ
            fun q : Ix × Iy × Unit ↦ g (q.1, q.2.1))) =
      -(fun p : Ix × Iy × Iz ↦ wx p.1 * wy p.2.1 * b p.2.2 * g (p.1, p.2.1)) := by
  rw [Matrix.mulVec_neg]; exact congrArg Neg.neg (norm3D_mulVec_lift wx wy haz b g)
/-- Exact equivalence between the norm-weighted velocity equations with appended free-surface
penalty terms and `IsElasticODEStep` evaluated at `freeSurfaceBothZDerivApprox` whenever
`G.IsSBP`. -/
theorem isElasticODEStep_freeSurfaceBoth_iff_normForm
    {G : Grid3DOps nx mx ny my nz mz} (hG : G.IsSBP)
    (P : IsotropicMedium3D nx mx ny my nz mz)
    (U U' : StaggeredWaveField nx mx ny my nz mz) :
    IsElasticODEStep G P U (freeSurfaceBothZDerivApprox G U) U' ↔
      ((norm3DVx G * Matrix.diagonal P.rhoVx) *ᵥ U'.vx =
          norm3DVx G *ᵥ (diff3DSxxX G *ᵥ U.sxx + diff3DSxyY G *ᵥ U.sxy +
              diff3DSxzZ G *ᵥ U.sxz) +
            (fun p ↦ G.ox.aM p.1 * G.oy.aN p.2.1 * G.oz.eL p.2.2 *
              trace3D3 G.oz.pL U.sxz (p.1, p.2.1)) -
            (fun p ↦ G.ox.aM p.1 * G.oy.aN p.2.1 * G.oz.eR p.2.2 *
              trace3D3 G.oz.pR U.sxz (p.1, p.2.1)) ∧
        (norm3DVy G * Matrix.diagonal P.rhoVy) *ᵥ U'.vy =
          norm3DVy G *ᵥ (diff3DSxyX G *ᵥ U.sxy + diff3DSyyY G *ᵥ U.syy +
              diff3DSyzZ G *ᵥ U.syz) +
            (fun p ↦ G.ox.aN p.1 * G.oy.aM p.2.1 * G.oz.eL p.2.2 *
              trace3D3 G.oz.pL U.syz (p.1, p.2.1)) -
            (fun p ↦ G.ox.aN p.1 * G.oy.aM p.2.1 * G.oz.eR p.2.2 *
              trace3D3 G.oz.pR U.syz (p.1, p.2.1)) ∧
        (norm3DVz G * Matrix.diagonal P.rhoVz) *ᵥ U'.vz =
          norm3DVz G *ᵥ (diff3DSxzX G *ᵥ U.sxz + diff3DSyzY G *ᵥ U.syz +
              diff3DSzzZ G *ᵥ U.szz) +
            (fun p ↦ G.ox.aN p.1 * G.oy.aN p.2.1 * G.oz.pL p.2.2 *
              trace3D3 G.oz.eL U.szz (p.1, p.2.1)) -
            (fun p ↦ G.ox.aN p.1 * G.oy.aN p.2.1 * G.oz.pR p.2.2 *
              trace3D3 G.oz.eR U.szz (p.1, p.2.1)) ∧
        (norm3DSxx G * Matrix.diagonal P.sDiagN) *ᵥ U'.sxx +
            (norm3DSxx G * Matrix.diagonal P.sOffN) *ᵥ U'.syy +
            (norm3DSxx G * Matrix.diagonal P.sOffN) *ᵥ U'.szz =
          norm3DSxx G *ᵥ (diff3DVxX G *ᵥ U.vx) ∧
        (norm3DSyy G * Matrix.diagonal P.sOffN) *ᵥ U'.sxx +
            (norm3DSyy G * Matrix.diagonal P.sDiagN) *ᵥ U'.syy +
            (norm3DSyy G * Matrix.diagonal P.sOffN) *ᵥ U'.szz =
          norm3DSyy G *ᵥ (diff3DVyY G *ᵥ U.vy) ∧
        (norm3DSzz G * Matrix.diagonal P.sOffN) *ᵥ U'.sxx +
            (norm3DSzz G * Matrix.diagonal P.sOffN) *ᵥ U'.syy +
            (norm3DSzz G * Matrix.diagonal P.sDiagN) *ᵥ U'.szz =
          norm3DSzz G *ᵥ (diff3DVzZ G *ᵥ U.vz) ∧
        (norm3DSxy G * Matrix.diagonal fun p ↦ (P.muXY p)⁻¹) *ᵥ U'.sxy =
          norm3DSxy G *ᵥ (diff3DVyX G *ᵥ U.vy + diff3DVxY G *ᵥ U.vx) ∧
        (norm3DSyz G * Matrix.diagonal fun p ↦ (P.muYZ p)⁻¹) *ᵥ U'.syz =
          norm3DSyz G *ᵥ (diff3DVzY G *ᵥ U.vz + diff3DVyZ G *ᵥ U.vy) ∧
        (norm3DSxz G * Matrix.diagonal fun p ↦ (P.muXZ p)⁻¹) *ᵥ U'.sxz =
          norm3DSxz G *ᵥ (diff3DVxZ G *ᵥ U.vx + diff3DVzX G *ᵥ U.vz)) := by
  have hzN := hG.2.2.aN_pos; have hzM := hG.2.2.aM_pos
  have hVz : (freeSurfaceBothZDerivApprox G U).dzVz = diff3DVzZ G *ᵥ U.vz := by
    change diff3DVzZ G *ᵥ U.vz + 0 + 0 = _; rw [add_zero, add_zero]
  have hVy : (freeSurfaceBothZDerivApprox G U).dzVy = diff3DVyZ G *ᵥ U.vy := by
    change diff3DVyZ G *ᵥ U.vy + 0 + 0 = _; rw [add_zero, add_zero]
  have hVx : (freeSurfaceBothZDerivApprox G U).dzVx = diff3DVxZ G *ᵥ U.vx := by
    change diff3DVxZ G *ᵥ U.vx + 0 + 0 = _; rw [add_zero, add_zero]
  unfold IsElasticODEStep
  change (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ↔ _
  rw [hVz, hVy, hVx]
  have hSxz : (freeSurfaceBothZDerivApprox G U).dzSxz =
      diff3DSxzZ G *ᵥ U.sxz + (freeSurfaceTopZPenalty G U).dzSxz +
        (freeSurfaceBottomZPenalty G U).dzSxz := rfl
  have hSyz : (freeSurfaceBothZDerivApprox G U).dzSyz =
      diff3DSyzZ G *ᵥ U.syz + (freeSurfaceTopZPenalty G U).dzSyz +
        (freeSurfaceBottomZPenalty G U).dzSyz := rfl
  have hSzz : (freeSurfaceBothZDerivApprox G U).dzSzz =
      diff3DSzzZ G *ᵥ U.szz + (freeSurfaceTopZPenalty G U).dzSzz +
        (freeSurfaceBottomZPenalty G U).dzSzz := rfl
  rw [hSxz, hSyz, hSzz]; simp only [Matrix.mulVec_add, ← add_assoc, sub_eq_add_neg]
  rw [show norm3DVx G *ᵥ (freeSurfaceTopZPenalty G U).dzSxz = _ from
      norm3D_mulVec_lift G.ox.aM G.oy.aN hzN G.oz.eL (trace3D3 G.oz.pL U.sxz),
    show norm3DVx G *ᵥ (freeSurfaceBottomZPenalty G U).dzSxz = _ from
      norm3D_mulVec_neg_lift G.ox.aM G.oy.aN hzN G.oz.eR (trace3D3 G.oz.pR U.sxz),
    show norm3DVy G *ᵥ (freeSurfaceTopZPenalty G U).dzSyz = _ from
      norm3D_mulVec_lift G.ox.aN G.oy.aM hzN G.oz.eL (trace3D3 G.oz.pL U.syz),
    show norm3DVy G *ᵥ (freeSurfaceBottomZPenalty G U).dzSyz = _ from
      norm3D_mulVec_neg_lift G.ox.aN G.oy.aM hzN G.oz.eR (trace3D3 G.oz.pR U.syz),
    show norm3DVz G *ᵥ (freeSurfaceTopZPenalty G U).dzSzz = _ from
      norm3D_mulVec_lift G.ox.aN G.oy.aN hzM G.oz.pL (trace3D3 G.oz.eL U.szz),
    show norm3DVz G *ᵥ (freeSurfaceBottomZPenalty G U).dzSzz = _ from
      norm3D_mulVec_neg_lift G.ox.aN G.oy.aN hzM G.oz.pR (trace3D3 G.oz.eR U.szz)]

private lemma dotProduct_norm3D_lift {Ix Iy Iz : Type*} [Fintype Ix] [Fintype Iy] [Fintype Iz]
    [DecidableEq Ix] [DecidableEq Iy] [DecidableEq Iz] (wx : Ix → ℝ) (wy : Iy → ℝ)
    {az : Iz → ℝ} (haz : ∀ i, 0 < az i) (b : Iz → ℝ) (g : Ix × Iy → ℝ) (u : Ix × Iy × Iz → ℝ) :
    u ⬝ᵥ (kronecker3 (Matrix.diagonal wx) (Matrix.diagonal wy) (Matrix.diagonal az) *ᵥ
        (kronecker3 (1 : Matrix Ix Ix ℝ) (1 : Matrix Iy Iy ℝ)
          (Matrix.replicateCol Unit ((Matrix.diagonal az)⁻¹ *ᵥ b)) *ᵥ
            fun q : Ix × Iy × Unit ↦ g (q.1, q.2.1))) =
      wInner (faceWeight2D wx wy) g (trace3D3 b u) := by
  rw [norm3D_mulVec_lift wx wy haz b g, dotProduct_lift3D3, wInner_comm]
/-- Exact cancellation of the three top (`z = z_L`) `xy`-face flux terms by
`freeSurfaceTopZPenalty`. -/
theorem zVolumePower3D_freeSurfaceTop {G : Grid3DOps nx mx ny my nz mz} (hG : G.IsSBP)
    (U : StaggeredWaveField nx mx ny my nz mz) :
    zVolumePower3D G U (freeSurfaceTopZPenalty G U) = -xyFaceFlux3DTop G U := by
  have hx := dotProduct_norm3D_lift G.ox.aM G.oy.aN hG.2.2.aN_pos G.oz.eL (trace3D3 G.oz.pL U.sxz)
    U.vx
  have hy := dotProduct_norm3D_lift G.ox.aN G.oy.aM hG.2.2.aN_pos G.oz.eL (trace3D3 G.oz.pL U.syz)
    U.vy
  have hz := dotProduct_norm3D_lift G.ox.aN G.oy.aN hG.2.2.aM_pos G.oz.pL (trace3D3 G.oz.eL U.szz)
    U.vz
  simp only [zVolumePower3D, freeSurfaceTopZPenalty, norm3DVx, norm3DVy, norm3DVz,
    Matrix.mulVec_zero, dotProduct_zero, add_zero] at hx hy hz ⊢
  rw [hx, hy, hz, xyFaceFlux3DTop]; ring
/-- Exact cancellation of the three bottom (`z = z_R`) `xy`-face flux terms by
`freeSurfaceBottomZPenalty`. -/
theorem zVolumePower3D_freeSurfaceBottom {G : Grid3DOps nx mx ny my nz mz} (hG : G.IsSBP)
    (U : StaggeredWaveField nx mx ny my nz mz) :
    zVolumePower3D G U (freeSurfaceBottomZPenalty G U) = -xyFaceFlux3DBottom G U := by
  have hx := congrArg Neg.neg (dotProduct_norm3D_lift G.ox.aM G.oy.aN hG.2.2.aN_pos G.oz.eR
    (trace3D3 G.oz.pR U.sxz) U.vx)
  have hy := congrArg Neg.neg (dotProduct_norm3D_lift G.ox.aN G.oy.aM hG.2.2.aN_pos G.oz.eR
    (trace3D3 G.oz.pR U.syz) U.vy)
  have hz := congrArg Neg.neg (dotProduct_norm3D_lift G.ox.aN G.oy.aN hG.2.2.aM_pos G.oz.pR
    (trace3D3 G.oz.eR U.szz) U.vz)
  simp only [zVolumePower3D, freeSurfaceBottomZPenalty, norm3DVx, norm3DVy, norm3DVz,
    Matrix.mulVec_neg, dotProduct_neg, Matrix.mulVec_zero, dotProduct_zero, add_zero] at hx hy hz ⊢
  rw [hx, hy, hz, xyFaceFlux3DBottom]; ring

/-- With homogeneous free-surface SAT penalties on both `xy`-faces (`freeSurfaceBothZDerivApprox`),
the time derivative of `discreteElasticEnergy3D` reduces to the `yz`- and `xz`-face fluxes. -/
theorem hasDerivAt_discreteElasticEnergy3D_freeSurface
    {G : Grid3DOps nx mx ny my nz mz} (hG : G.IsSBP) (P : IsotropicMedium3D nx mx ny my nz mz)
    {U : ℝ → StaggeredWaveField nx mx ny my nz mz}
    {U' : StaggeredWaveField nx mx ny my nz mz} {t : ℝ}
    (hVx : ∀ p, HasDerivAt (fun s ↦ (U s).vx p) (U'.vx p) t)
    (hVy : ∀ p, HasDerivAt (fun s ↦ (U s).vy p) (U'.vy p) t)
    (hVz : ∀ p, HasDerivAt (fun s ↦ (U s).vz p) (U'.vz p) t)
    (hSxx : ∀ p, HasDerivAt (fun s ↦ (U s).sxx p) (U'.sxx p) t)
    (hSyy : ∀ p, HasDerivAt (fun s ↦ (U s).syy p) (U'.syy p) t)
    (hSzz : ∀ p, HasDerivAt (fun s ↦ (U s).szz p) (U'.szz p) t)
    (hSxy : ∀ p, HasDerivAt (fun s ↦ (U s).sxy p) (U'.sxy p) t)
    (hSyz : ∀ p, HasDerivAt (fun s ↦ (U s).syz p) (U'.syz p) t)
    (hSxz : ∀ p, HasDerivAt (fun s ↦ (U s).sxz p) (U'.sxz p) t)
    (hODE : IsElasticODEStep G P (U t) (freeSurfaceBothZDerivApprox G (U t)) U') :
    HasDerivAt (fun s ↦ discreteElasticEnergy3D G P (U s))
      (yzFaceFlux3D G (U t) + xzFaceFlux3D G (U t)) t := by
  have hd := hasDerivAt_discreteElasticEnergy3D_with_zDeriv hG P hVx hVy hVz hSxx hSyy hSzz
    hSxy hSyz hSxz hODE
  have hz : zVolumePower3D G (U t) (freeSurfaceBothZDerivApprox G (U t)) = 0 := by
    rw [freeSurfaceBothZDerivApprox, zVolumePower3D_add, zVolumePower3D_add,
      zVolumePower3D_standard hG, zVolumePower3D_freeSurfaceTop hG,
      zVolumePower3D_freeSurfaceBottom hG, xyFaceFlux3D_eq_top_add_bottom]; ring
  rwa [hz, add_zero] at hd

/-- Zero time derivative of `discreteElasticEnergy3D` for free-surface `xy`-faces combined with
periodic horizontal `(x, y)` operators. -/
theorem hasDerivAt_discreteElasticEnergy3D_freeSurface_periodicXY
    {G : Grid3DOps nx mx ny my nz mz} (hx : G.ox.IsPeriodic) (hy : G.oy.IsPeriodic)
    (hz : G.oz.IsSBP) (P : IsotropicMedium3D nx mx ny my nz mz)
    {U : ℝ → StaggeredWaveField nx mx ny my nz mz}
    {U' : StaggeredWaveField nx mx ny my nz mz} {t : ℝ}
    (hVx : ∀ p, HasDerivAt (fun s ↦ (U s).vx p) (U'.vx p) t)
    (hVy : ∀ p, HasDerivAt (fun s ↦ (U s).vy p) (U'.vy p) t)
    (hVz : ∀ p, HasDerivAt (fun s ↦ (U s).vz p) (U'.vz p) t)
    (hSxx : ∀ p, HasDerivAt (fun s ↦ (U s).sxx p) (U'.sxx p) t)
    (hSyy : ∀ p, HasDerivAt (fun s ↦ (U s).syy p) (U'.syy p) t)
    (hSzz : ∀ p, HasDerivAt (fun s ↦ (U s).szz p) (U'.szz p) t)
    (hSxy : ∀ p, HasDerivAt (fun s ↦ (U s).sxy p) (U'.sxy p) t)
    (hSyz : ∀ p, HasDerivAt (fun s ↦ (U s).syz p) (U'.syz p) t)
    (hSxz : ∀ p, HasDerivAt (fun s ↦ (U s).sxz p) (U'.sxz p) t)
    (hODE : IsElasticODEStep G P (U t) (freeSurfaceBothZDerivApprox G (U t)) U') :
    HasDerivAt (fun s ↦ discreteElasticEnergy3D G P (U s)) 0 t := by
  have hd := hasDerivAt_discreteElasticEnergy3D_freeSurface ⟨hx.isSBP, hy.isSBP, hz⟩ P
    hVx hVy hVz hSxx hSyy hSzz hSxy hSyz hSxz hODE
  rwa [yzFaceFlux3D_eq_zero_of_periodic hx, xzFaceFlux3D_eq_zero_of_periodic hy, add_zero] at hd

/-- Global-in-time conservation of `discreteElasticEnergy3D` under homogeneous free-surface SATs on
the top and bottom `xy`-faces and periodic horizontal `(x, y)` boundary conditions. -/
theorem discreteElasticEnergy3D_eq_of_freeSurface_periodicXY
    {G : Grid3DOps nx mx ny my nz mz} (hx : G.ox.IsPeriodic) (hy : G.oy.IsPeriodic)
    (hz : G.oz.IsSBP) (P : IsotropicMedium3D nx mx ny my nz mz)
    {U U' : ℝ → StaggeredWaveField nx mx ny my nz mz}
    (hVx : ∀ t p, HasDerivAt (fun s ↦ (U s).vx p) ((U' t).vx p) t)
    (hVy : ∀ t p, HasDerivAt (fun s ↦ (U s).vy p) ((U' t).vy p) t)
    (hVz : ∀ t p, HasDerivAt (fun s ↦ (U s).vz p) ((U' t).vz p) t)
    (hSxx : ∀ t p, HasDerivAt (fun s ↦ (U s).sxx p) ((U' t).sxx p) t)
    (hSyy : ∀ t p, HasDerivAt (fun s ↦ (U s).syy p) ((U' t).syy p) t)
    (hSzz : ∀ t p, HasDerivAt (fun s ↦ (U s).szz p) ((U' t).szz p) t)
    (hSxy : ∀ t p, HasDerivAt (fun s ↦ (U s).sxy p) ((U' t).sxy p) t)
    (hSyz : ∀ t p, HasDerivAt (fun s ↦ (U s).syz p) ((U' t).syz p) t)
    (hSxz : ∀ t p, HasDerivAt (fun s ↦ (U s).sxz p) ((U' t).sxz p) t)
    (hODE : ∀ t, IsElasticODEStep G P (U t) (freeSurfaceBothZDerivApprox G (U t)) (U' t))
    (t s : ℝ) :
    discreteElasticEnergy3D G P (U t) = discreteElasticEnergy3D G P (U s) := by
  have hd := fun r ↦ hasDerivAt_discreteElasticEnergy3D_freeSurface_periodicXY hx hy hz P
    (hVx r) (hVy r) (hVz r) (hSxx r) (hSyy r) (hSzz r) (hSxy r) (hSyz r) (hSxz r) (hODE r)
  exact is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt) (fun r ↦ (hd r).deriv) t s

end FreeSurfaceSAT
end Papers.arxiv_2012_13863
