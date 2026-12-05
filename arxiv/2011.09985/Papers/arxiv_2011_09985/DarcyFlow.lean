module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peng Chen and Omar Ghattas, "Taylor approximation for chance constrained optimization problems
governed by partial differential equations with high-dimensional random parameters",
arXiv:2011.09985 (v1), https://arxiv.org/abs/2011.09985v1. Original paper copyright (c) 2020 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TauCeti.Analysis.PDE.DirichletProblem
public import Papers.arxiv_2011_09985.AdjointDerivatives
public import Papers.arxiv_2011_09985.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Steady-State Darcy Groundwater Flow PDE, Mixed Velocity, and Weak Residual Calculus

Steady-state Darcy groundwater flow PDE model from Section 5 of Peng Chen and Omar Ghattas
(`arXiv:2011.09985v1`) on Sobolev spaces `H¹(D)` and `H¹₀(D)` (`TauCeti.W1p`, `TauCeti.W1p0`) and
bounded continuous log-permeability fields `D →ᵇ ℝ` under standard Lean axioms.

## Main declarations

* `darcyDomain`, `darcyROI`, `darcyDomainOpens`, `darcyROIOpens`: unit square `D = (0, 1)²` and
  region of interest `D_o = (1/4, 3/4)²` with openness, inclusion, ball bound, and finite measure.
* `wellMollifier`, `darcySource`, `darcySourceLp`: Gaussian well mollifiers and `L²(D)` source.
* `darcyDiffusivity`, `uniformlyEllipticOn_darcyDiffusivity`, `existsUnique_darcyWeakSolution`,
  `darcyWeakSolution`, `norm_darcyWeakSolution_le`: log-normal diffusivity `(e^m / μ) I₂`,
  Lax--Milgram existence and uniqueness, and `H¹` energy estimate.
* `darcyVelocity`, `darcyVelocity_add_flux_eq_zero`, `memLp_darcyVelocity`,
  `darcyVelocity_weak_div_iff_isWeakSolutionDirichlet`: mixed Darcy velocity `v = -(e^m / μ) ∇ u`
  in `L²(D; ℝ²)` and equivalence between weak divergence `∇ · v = h(z)` and the pressure PDE.
* `darcyWeakResidual`, `darcyStiffnessBilin`, `isCoercive_darcyStiffnessBilin`,
  `isInvertible_darcyStiffnessBilin`, `darcyWeakResidualTestCLM`,
  `darcyWeakResidual_eq_defs_weakResidual`, and Fréchet derivatives in `(u, v, z, m)`.

## Source correspondence

* Domain `D = (0, 1)²`, ROI `D_o = (0.25, 0.75)²`, wells `h_ℓ`, source `h(z)`: Section 5
  (`sec:numerics`, `article.tex` lines 1014--1022, 1043).
* Mixed Darcy system (`eq:darcy`) and elimination of `v` to `-∇ · ((e^m / μ) ∇ u) = h(z)`
  (`eq:lognormal-pde`): Section 5 (`article.tex` lines 1008--1032).
* Weak residual `R(u, v, m, z)`, stiffness invertibility, and Fréchet derivatives: Sections 2,
  3.4, and 5 (`eq:PDE`, `article.tex` lines 200--207, 408--553, 1008--1032).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2011_09985

open MeasureTheory Set TopologicalSpace BoundedContinuousFunction ContinuousLinearMap
open scoped ENNReal InnerProductSpace Matrix Topology

attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p
  TauCeti.PDE.instNormedSpaceW1p

/-! ### 1. Domain geometry: `D = (0, 1)²` and `D_o = (1/4, 3/4)²` -/

/-- The physical unit-square domain `D = (0, 1)² ⊆ ℝ²` of the steady-state Darcy flow PDE. -/
def darcyDomain : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 2, 0 < x i ∧ x i < 1}

theorem darcyDomain_def :
    darcyDomain = {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 < x i ∧ x i < 1} := by rfl

@[simp] theorem mem_darcyDomain {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ darcyDomain ↔ ∀ i : Fin 2, 0 < x i ∧ x i < 1 := by rfl

/-- The aquifer region of interest `D_o = (1/4, 3/4)² ⊆ D` for the pressure constraint. -/
def darcyROI : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 2, (1 / 4 : ℝ) < x i ∧ x i < 3 / 4}

theorem darcyROI_def :
    darcyROI = {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, (1 / 4 : ℝ) < x i ∧ x i < 3 / 4} := by
  rfl

@[simp] theorem mem_darcyROI {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ darcyROI ↔ ∀ i : Fin 2, (1 / 4 : ℝ) < x i ∧ x i < 3 / 4 := by rfl

/-- `darcyDomain` is an open subset of `ℝ²`. -/
theorem isOpen_darcyDomain : IsOpen darcyDomain := by
  have heq : darcyDomain = ⋂ i : Fin 2, {x : EuclideanSpace ℝ (Fin 2) | 0 < x i ∧ x i < 1} := by
    ext x; simp [darcyDomain]
  exact heq ▸ isOpen_iInter_of_finite fun i =>
    (isOpen_lt continuous_const (EuclideanSpace.proj i).continuous).inter
      (isOpen_lt (EuclideanSpace.proj i).continuous continuous_const)

/-- `darcyROI` is an open subset of `ℝ²`. -/
theorem isOpen_darcyROI : IsOpen darcyROI := by
  have heq : darcyROI =
      ⋂ i : Fin 2, {x : EuclideanSpace ℝ (Fin 2) | (1 / 4 : ℝ) < x i ∧ x i < 3 / 4} := by
    ext x; simp [darcyROI]
  exact heq ▸ isOpen_iInter_of_finite fun i =>
    (isOpen_lt continuous_const (EuclideanSpace.proj i).continuous).inter
      (isOpen_lt (EuclideanSpace.proj i).continuous continuous_const)

/-- The physical domain `D = (0, 1)²` bundled as an open set in `ℝ²`. -/
def darcyDomainOpens : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨darcyDomain, isOpen_darcyDomain⟩

/-- The aquifer region of interest `D_o = (1/4, 3/4)²` bundled as an open set in `ℝ²`. -/
def darcyROIOpens : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨darcyROI, isOpen_darcyROI⟩

theorem coe_darcyDomainOpens :
    (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2))) = darcyDomain := by rfl

theorem coe_darcyROIOpens : (darcyROIOpens : Set (EuclideanSpace ℝ (Fin 2))) = darcyROI := by rfl

private theorem setIntegral_darcyDomainOpens {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin 2) → E) :
    ∫ x in (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2))), f x = ∫ x in darcyDomain, f x := by
  rw [coe_darcyDomainOpens]

/-- The region of interest `D_o = (1/4, 3/4)²` is contained in `D = (0, 1)²`. -/
theorem darcyROI_subset_darcyDomain : darcyROI ⊆ darcyDomain := fun _ hx i =>
  ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

/-- Order inclusion `darcyROIOpens ≤ darcyDomainOpens` in `Opens (EuclideanSpace ℝ (Fin 2))`. -/
theorem darcyROIOpens_le_darcyDomainOpens : darcyROIOpens ≤ darcyDomainOpens := by
  exact darcyROI_subset_darcyDomain

/-- The unit square `D = (0, 1)²` is contained in the open ball `B(0, 2) ⊆ ℝ²`. -/
theorem darcyDomain_subset_ball : darcyDomain ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right]
  have h0sq : ‖x 0‖ ^ 2 < 1 := by rw [Real.norm_eq_abs, sq_abs]; nlinarith [hx 0]
  have h1sq : ‖x 1‖ ^ 2 < 1 := by rw [Real.norm_eq_abs, sq_abs]; nlinarith [hx 1]
  have hsq : ‖x‖ ^ 2 < (2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; linarith
  nlinarith [norm_nonneg x]

/-- The point `(1/2, 1/2)` lies in `D_o`, so `darcyROI` is nonempty. -/
theorem darcyROI_nonempty : darcyROI.Nonempty :=
  ⟨WithLp.toLp 2 (fun _ : Fin 2 => (1 / 2 : ℝ)), fun _ => by constructor <;> norm_num⟩

/-- `darcyDomain` is nonempty because it contains `darcyROI`. -/
theorem darcyDomain_nonempty : darcyDomain.Nonempty :=
  darcyROI_nonempty.mono darcyROI_subset_darcyDomain

/-- The physical domain `D = (0, 1)²` has finite Lebesgue measure. -/
theorem volume_darcyDomain_lt_top : volume darcyDomain < ⊤ :=
  (measure_mono darcyDomain_subset_ball).trans_lt measure_ball_lt_top

/-- The region of interest `D_o = (1/4, 3/4)²` has finite Lebesgue measure. -/
theorem volume_darcyROI_lt_top : volume darcyROI < ⊤ :=
  (measure_mono darcyROI_subset_darcyDomain).trans_lt volume_darcyDomain_lt_top

/-- Finite-measure instance for the restricted Lebesgue measure on `darcyDomain`. -/
scoped instance instIsFiniteMeasureDarcyDomain : IsFiniteMeasure (volume.restrict darcyDomain) :=
  ⟨by simpa using volume_darcyDomain_lt_top⟩

/-- Finite-measure instance for the restricted Lebesgue measure on `darcyDomainOpens`. -/
scoped instance instIsFiniteMeasureDarcyDomainOpens :
    IsFiniteMeasure (volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2)))) := by
  rw [coe_darcyDomainOpens]; infer_instance

/-- Finite-measure instance for the restricted Lebesgue measure on `darcyROI`. -/
scoped instance instIsFiniteMeasureDarcyROI : IsFiniteMeasure (volume.restrict darcyROI) :=
  ⟨by simpa using volume_darcyROI_lt_top⟩

/-- Finite-measure instance for the restricted Lebesgue measure on `darcyROIOpens`. -/
scoped instance instIsFiniteMeasureDarcyROIOpens :
    IsFiniteMeasure (volume.restrict (darcyROIOpens : Set (EuclideanSpace ℝ (Fin 2)))) := by
  rw [coe_darcyROIOpens]; infer_instance

/-! ### 2. Well extraction mollifiers and Darcy source term -/

/-- Gaussian extraction-well mollifier `h_ℓ(x) = exp(-‖x - x_ℓ‖² / ε²)` centered at `x_ℓ`. -/
def wellMollifier (ε : ℝ) (x_l x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-(‖x - x_l‖ ^ 2 / ε ^ 2))

/-- The Darcy source term `h(z)(x) = -∑_ℓ z_ℓ h_ℓ(x)` driven by `L` extraction wells. -/
def darcySource {L : ℕ} (ε : ℝ) (wells : Fin L → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin L)) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -∑ l : Fin L, z l * wellMollifier ε (wells l) x

/-- Every Gaussian well mollifier is strictly positive everywhere. -/
theorem wellMollifier_pos (ε : ℝ) (x_l x : EuclideanSpace ℝ (Fin 2)) :
    0 < wellMollifier ε x_l x := Real.exp_pos _

/-- Every Gaussian well mollifier is bounded above by `1`. -/
theorem wellMollifier_le_one (ε : ℝ) (x_l x : EuclideanSpace ℝ (Fin 2)) :
    wellMollifier ε x_l x ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- The norm of `wellMollifier ε x_l x` is at most `1`. -/
theorem norm_wellMollifier_le_one (ε : ℝ) (x_l x : EuclideanSpace ℝ (Fin 2)) :
    ‖wellMollifier ε x_l x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (wellMollifier_pos ε x_l x)]; exact wellMollifier_le_one ε x_l x

/-- The Gaussian well mollifier is continuous in `x`. -/
theorem continuous_wellMollifier (ε : ℝ) (x_l : EuclideanSpace ℝ (Fin 2)) :
    Continuous (wellMollifier ε x_l) := by unfold wellMollifier; fun_prop

/-- The Gaussian well mollifier is measurable in `x`. -/
theorem measurable_wellMollifier (ε : ℝ) (x_l : EuclideanSpace ℝ (Fin 2)) :
    Measurable (wellMollifier ε x_l) := (continuous_wellMollifier ε x_l).measurable

/-- The Darcy source term `x ↦ h(z)(x)` is continuous on `ℝ²`. -/
theorem continuous_darcySource {L : ℕ} (ε : ℝ) (wells : Fin L → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin L)) : Continuous (darcySource ε wells z) := by
  unfold darcySource
  have h : ∀ l : Fin L, Continuous fun x => z l * wellMollifier ε (wells l) x := fun l =>
    continuous_const.mul (continuous_wellMollifier ε (wells l))
  fun_prop

/-- The Darcy source term `x ↦ h(z)(x)` is measurable. -/
theorem measurable_darcySource {L : ℕ} (ε : ℝ) (wells : Fin L → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin L)) : Measurable (darcySource ε wells z) :=
  (continuous_darcySource ε wells z).measurable

/-- Uniform pointwise bound on `darcySource ε wells z`. -/
theorem norm_darcySource_le {L : ℕ} (ε : ℝ) (wells : Fin L → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin L)) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖darcySource ε wells z x‖ ≤ ∑ l : Fin L, ‖z l‖ := by
  rw [darcySource, norm_neg]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_wellMollifier_le_one ε (wells l) x)

/-- The Darcy source term belongs to `L²(D)` on `darcyDomain`. -/
theorem memLp_darcySource {L : ℕ} (ε : ℝ) (wells : Fin L → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin L)) :
    MemLp (darcySource ε wells z) 2 (volume.restrict darcyDomain) :=
  MemLp.of_bound (continuous_darcySource ε wells z).aestronglyMeasurable
    (∑ l : Fin L, ‖z l‖) (Filter.Eventually.of_forall (norm_darcySource_le ε wells z))

private theorem memLp_darcySource_opens {L : ℕ} (ε : ℝ)
    (wells : Fin L → EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin L)) :
    MemLp (darcySource ε wells z) 2
      (volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2)))) := by
  rw [coe_darcyDomainOpens]; exact memLp_darcySource ε wells z

/-- The Darcy source term as an element of `L²(D)`. -/
def darcySourceLp {L : ℕ} (ε : ℝ) (wells : Fin L → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin L)) :
    Lp ℝ 2 (volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (memLp_darcySource_opens ε wells z).toLp (darcySource ε wells z)

/-- `darcySourceLp` agrees almost everywhere on `D` with `darcySource`. -/
theorem darcySourceLp_ae_eq {L : ℕ} (ε : ℝ) (wells : Fin L → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin L)) :
    (darcySourceLp ε wells z : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
      volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2)))]
      darcySource ε wells z := by exact (memLp_darcySource_opens ε wells z).coeFn_toLp

/-- Additivity of the Darcy source term in `z`. -/
@[simp] theorem darcySource_add {L : ℕ} (ε : ℝ) (wells : Fin L → EuclideanSpace ℝ (Fin 2))
    (z₁ z₂ : EuclideanSpace ℝ (Fin L)) (x : EuclideanSpace ℝ (Fin 2)) :
    darcySource ε wells (z₁ + z₂) x = darcySource ε wells z₁ x + darcySource ε wells z₂ x := by
  simp only [darcySource, PiLp.add_apply, add_mul, Finset.sum_add_distrib, neg_add]

/-- Homogeneity of the Darcy source term in `z`. -/
@[simp] theorem darcySource_smul {L : ℕ} (ε : ℝ) (wells : Fin L → EuclideanSpace ℝ (Fin 2))
    (c : ℝ) (z : EuclideanSpace ℝ (Fin L)) (x : EuclideanSpace ℝ (Fin 2)) :
    darcySource ε wells (c • z) x = c * darcySource ε wells z x := by
  simp only [darcySource, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_neg]

/-- Zero control produces the zero Darcy source term. -/
@[simp] theorem darcySource_zero {L : ℕ} (ε : ℝ) (wells : Fin L → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : darcySource ε wells 0 x = 0 := by simp [darcySource]

/-- Additivity of `darcySourceLp` in `z`. -/
theorem darcySourceLp_add {L : ℕ} (ε : ℝ) (wells : Fin L → EuclideanSpace ℝ (Fin 2))
    (z₁ z₂ : EuclideanSpace ℝ (Fin L)) :
    darcySourceLp ε wells (z₁ + z₂) = darcySourceLp ε wells z₁ + darcySourceLp ε wells z₂ := by
  apply Lp.ext
  filter_upwards [darcySourceLp_ae_eq ε wells (z₁ + z₂), darcySourceLp_ae_eq ε wells z₁,
    darcySourceLp_ae_eq ε wells z₂,
    Lp.coeFn_add (darcySourceLp ε wells z₁) (darcySourceLp ε wells z₂)] with x h12 h1 h2 hadd
  rw [h12, hadd, Pi.add_apply, h1, h2, darcySource_add]

/-- Homogeneity of `darcySourceLp` in `z`. -/
theorem darcySourceLp_smul {L : ℕ} (ε : ℝ) (wells : Fin L → EuclideanSpace ℝ (Fin 2))
    (c : ℝ) (z : EuclideanSpace ℝ (Fin L)) :
    darcySourceLp ε wells (c • z) = c • darcySourceLp ε wells z := by
  apply Lp.ext
  filter_upwards [darcySourceLp_ae_eq ε wells (c • z), darcySourceLp_ae_eq ε wells z,
    Lp.coeFn_smul c (darcySourceLp ε wells z)] with x hcz hz hsmul
  rw [hcz, hsmul, Pi.smul_apply, smul_eq_mul, hz, darcySource_smul]

/-- Zero control produces the zero `L²(D)` Darcy source element. -/
@[simp] theorem darcySourceLp_zero {L : ℕ} (ε : ℝ) (wells : Fin L → EuclideanSpace ℝ (Fin 2)) :
    darcySourceLp ε wells 0 = 0 := by simpa using darcySourceLp_smul ε wells 0 0

/-! ### 3. Steady-state Darcy elliptic PDE, mixed velocity, and Lax--Milgram well-posedness -/

/-- The isotropic Darcy diffusivity tensor `a(x) = (e^{m(x)} / μ) I₂`. -/
def darcyDiffusivity (μ : ℝ) (m : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.exp (m x) / μ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- `darcyDiffusivity` is symmetric at every point `x`. -/
theorem darcyDiffusivity_isSymm (μ : ℝ) (m : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : (darcyDiffusivity μ m x).IsSymm := Matrix.isSymm_one.smul _

/-- Uniform ellipticity of `darcyDiffusivity μ m` on `D` for `μ > 0` and `|m(x)| ≤ M`. -/
theorem uniformlyEllipticOn_darcyDiffusivity {μ M : ℝ} (hμ : 0 < μ)
    {m : EuclideanSpace ℝ (Fin 2) → ℝ} (hm : ∀ x ∈ darcyDomain, |m x| ≤ M) :
    TauCeti.PDE.UniformlyEllipticOn darcyDomain (darcyDiffusivity μ m)
      (Real.exp (-M) / μ) (Real.exp M / μ) := by
  obtain ⟨x₀, hx₀⟩ := darcyDomain_nonempty
  have hM : 0 ≤ M := (abs_nonneg _).trans (hm x₀ hx₀)
  refine TauCeti.PDE.uniformlyEllipticOn_smul_one darcyDomain (fun x => Real.exp (m x) / μ)
    (div_pos (Real.exp_pos _) hμ)
    (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hμ.le) fun x hx => ?_
  have habs := abs_le.mp (hm x hx)
  exact ⟨div_le_div_of_nonneg_right (Real.exp_le_exp.mpr habs.1) hμ.le,
    div_le_div_of_nonneg_right (Real.exp_le_exp.mpr habs.2) hμ.le⟩

private theorem aestronglyMeasurable_exp_div (μ : ℝ) {m : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hm : AEStronglyMeasurable m (volume.restrict darcyDomain)) :
    AEStronglyMeasurable (fun x => Real.exp (m x) / μ) (volume.restrict darcyDomain) :=
  (Real.continuous_exp.div_const μ).comp_aestronglyMeasurable hm

/-- Measurability of `darcyDiffusivity μ m` on `D` from measurability of `m`. -/
theorem aestronglyMeasurable_darcyDiffusivity (μ : ℝ) {m : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hm : AEStronglyMeasurable m (volume.restrict darcyDomain)) :
    AEStronglyMeasurable (darcyDiffusivity μ m) (volume.restrict darcyDomain) :=
  (aestronglyMeasurable_exp_div μ hm).smul aestronglyMeasurable_const

private theorem uniformlyEllipticOn_darcyDomainOpens {μ M : ℝ} (hμ : 0 < μ)
    {m : EuclideanSpace ℝ (Fin 2) → ℝ} (hm : ∀ x ∈ darcyDomain, |m x| ≤ M) :
    TauCeti.PDE.UniformlyEllipticOn (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2)))
      (darcyDiffusivity μ m) (Real.exp (-M) / μ) (Real.exp M / μ) := by
  rw [coe_darcyDomainOpens]; exact uniformlyEllipticOn_darcyDiffusivity hμ hm

private theorem aestronglyMeasurable_darcyDiffusivity_opens (μ : ℝ)
    {m : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hm : AEStronglyMeasurable m (volume.restrict darcyDomain)) :
    AEStronglyMeasurable (darcyDiffusivity μ m)
      (volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2)))) := by
  rw [coe_darcyDomainOpens]; exact aestronglyMeasurable_darcyDiffusivity μ hm

private theorem darcyDomainOpens_subset_ball :
    (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
  rw [coe_darcyDomainOpens]; exact darcyDomain_subset_ball

/-- Essential boundedness of the Darcy energy integrand on `D`. -/
theorem memLp_darcyEnergyIntegrand {μ M : ℝ} (hμ : 0 < μ) {m : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hm_meas : AEStronglyMeasurable m (volume.restrict darcyDomain))
    (hm_bound : ∀ x ∈ darcyDomain, |m x| ≤ M) :
    MemLp (fun x => TauCeti.PDE.energyIntegrand (darcyDiffusivity μ m x)
      ((0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x)
      ((0 : EuclideanSpace ℝ (Fin 2) → ℝ) x)) ⊤
      (volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hell := uniformlyEllipticOn_darcyDomainOpens hμ hm_bound
  exact TauCeti.PDE.memLp_energyIntegrand_of_bounds (Omega := darcyDomainOpens) (beta := 0)
    (gamma := 0) hell.upper_nonneg (aestronglyMeasurable_darcyDiffusivity_opens μ hm_meas)
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ hx η ξ => hell.upper_bound hx η ξ) (fun _ _ => by simp) (fun _ _ => by simp)

/-- The Darcy energy form `a_m(u, v) = ∫_D (e^{m(x)} / μ) ⟪∇ u(x), ∇ v(x)⟫ dx`. -/
theorem darcyEnergyForm_eq_setIntegral (μ : ℝ) (m : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u v : TauCeti.W1p volume darcyDomainOpens 2) :
    TauCeti.PDE.energyFormH1 (darcyDiffusivity μ m) 0 0 u v =
      ∫ x in darcyDomain,
        (Real.exp (m x) / μ) * ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ := by
  rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral, setIntegral_darcyDomainOpens]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only [darcyDiffusivity]
  rw [TauCeti.PDE.matrixBilinearForm_smul_apply, TauCeti.PDE.matrixBilinearForm_apply,
    Matrix.one_mulVec, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- Coercivity lower bound `(exp(-M) / (17 μ)) ‖w‖²_{H¹} ≤ a_m(w, w)` on `H¹₀(D)`. -/
theorem darcy_coercivity_lower_bound {μ M : ℝ} (hμ : 0 < μ) {m : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hm_meas : AEStronglyMeasurable m (volume.restrict darcyDomain))
    (hm_bound : ∀ x ∈ darcyDomain, |m x| ≤ M)
    (w : TauCeti.W1p0 volume darcyDomainOpens 2) :
    Real.exp (-M) / (17 * μ) * ‖w‖ ^ 2 ≤
      TauCeti.PDE.energyFormH1 (darcyDiffusivity μ m) 0 0
        (w : TauCeti.W1p volume darcyDomainOpens 2)
        (w : TauCeti.W1p volume darcyDomainOpens 2) := by
  have hell := uniformlyEllipticOn_darcyDomainOpens hμ hm_bound
  have hpoin := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball
    (Omega := darcyDomainOpens) (c := 0) (R := 2) darcyDomainOpens_subset_ball w.2
  have hdiv := hell.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift
    (Omega := darcyDomainOpens) (b := 0) (c := 0) (gamma := 0)
    (aestronglyMeasurable_darcyDiffusivity_opens μ hm_meas) aestronglyMeasurable_const
    (fun _ _ => rfl) (fun _ _ => by simp) (fun _ _ => le_rfl) hpoin
  rw [Submodule.norm_coe w] at hdiv
  have hconst : Real.exp (-M) / μ / ((2 * (2 : ℝ)) ^ 2 + 1) = Real.exp (-M) / (17 * μ) := by ring
  rwa [hconst] at hdiv

/-- **Existence and uniqueness of the weak steady-state Darcy solution** via Lax--Milgram. -/
theorem existsUnique_darcyWeakSolution {L : ℕ} {μ M : ℝ} (hμ : 0 < μ)
    (ε : ℝ) (wells : Fin L → EuclideanSpace ℝ (Fin 2)) {m : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hm_meas : AEStronglyMeasurable m (volume.restrict darcyDomain))
    (hm_bound : ∀ x ∈ darcyDomain, |m x| ≤ M) (z : EuclideanSpace ℝ (Fin L)) :
    ∃! u : TauCeti.W1p0 volume darcyDomainOpens 2,
      TauCeti.PDE.IsWeakSolutionDirichlet (darcyDiffusivity μ m) 0 0
        (darcySourceLp ε wells z) u := by
  have hell := uniformlyEllipticOn_darcyDomainOpens hμ hm_bound
  exact hell.existsUnique_isWeakSolutionDirichlet_of_subset_ball
    (Omega := darcyDomainOpens) (b := 0) (c := 0) (beta := 0) (gamma := 0)
    (aestronglyMeasurable_darcyDiffusivity_opens μ hm_meas) aestronglyMeasurable_const
    aestronglyMeasurable_const (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => le_rfl)
    darcyDomainOpens_subset_ball (by simp [div_pos (Real.exp_pos _) hμ]) (darcySourceLp ε wells z)

/-- The unique weak solution `u(m, z) ∈ H¹₀(D)` of the steady-state Darcy flow PDE. -/
def darcyWeakSolution {L : ℕ} {μ M : ℝ} (hμ : 0 < μ)
    (ε : ℝ) (wells : Fin L → EuclideanSpace ℝ (Fin 2)) {m : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hm_meas : AEStronglyMeasurable m (volume.restrict darcyDomain))
    (hm_bound : ∀ x ∈ darcyDomain, |m x| ≤ M)
    (z : EuclideanSpace ℝ (Fin L)) : TauCeti.W1p0 volume darcyDomainOpens 2 :=
  (existsUnique_darcyWeakSolution hμ ε wells hm_meas hm_bound z).choose

/-- `darcyWeakSolution` satisfies the Darcy Dirichlet weak formulation. -/
theorem isWeakSolutionDirichlet_darcyWeakSolution {L : ℕ} {μ M : ℝ} (hμ : 0 < μ)
    (ε : ℝ) (wells : Fin L → EuclideanSpace ℝ (Fin 2)) {m : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hm_meas : AEStronglyMeasurable m (volume.restrict darcyDomain))
    (hm_bound : ∀ x ∈ darcyDomain, |m x| ≤ M) (z : EuclideanSpace ℝ (Fin L)) :
    TauCeti.PDE.IsWeakSolutionDirichlet (darcyDiffusivity μ m) 0 0
      (darcySourceLp ε wells z) (darcyWeakSolution hμ ε wells hm_meas hm_bound z) :=
  (existsUnique_darcyWeakSolution hμ ε wells hm_meas hm_bound z).choose_spec.1

/-- Any weak solution of the Darcy PDE equals `darcyWeakSolution`. -/
theorem eq_darcyWeakSolution {L : ℕ} {μ M : ℝ} (hμ : 0 < μ)
    (ε : ℝ) (wells : Fin L → EuclideanSpace ℝ (Fin 2)) {m : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hm_meas : AEStronglyMeasurable m (volume.restrict darcyDomain))
    (hm_bound : ∀ x ∈ darcyDomain, |m x| ≤ M)
    {z : EuclideanSpace ℝ (Fin L)} {u : TauCeti.W1p0 volume darcyDomainOpens 2}
    (hu : TauCeti.PDE.IsWeakSolutionDirichlet (darcyDiffusivity μ m) 0 0
      (darcySourceLp ε wells z) u) :
    u = darcyWeakSolution hμ ε wells hm_meas hm_bound z :=
  (existsUnique_darcyWeakSolution hμ ε wells hm_meas hm_bound z).choose_spec.2 u hu

/-- **`H¹` energy estimate:** `‖u(m, z)‖_{H¹} ≤ 17 μ e^M ‖h(z)‖_{L²(D)}`. -/
theorem norm_darcyWeakSolution_le {L : ℕ} {μ M : ℝ} (hμ : 0 < μ)
    (ε : ℝ) (wells : Fin L → EuclideanSpace ℝ (Fin 2)) {m : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hm_meas : AEStronglyMeasurable m (volume.restrict darcyDomain))
    (hm_bound : ∀ x ∈ darcyDomain, |m x| ≤ M) (z : EuclideanSpace ℝ (Fin L)) :
    ‖darcyWeakSolution hμ ε wells hm_meas hm_bound z‖ ≤
      17 * μ * Real.exp M * ‖darcySourceLp ε wells z‖ := by
  have hC : 0 < Real.exp (-M) / (17 * μ) := div_pos (Real.exp_pos _) (by positivity)
  refine (TauCeti.PDE.norm_le_of_isWeakSolutionDirichlet hC
    (darcy_coercivity_lower_bound hμ hm_meas hm_bound)
    (isWeakSolutionDirichlet_darcyWeakSolution hμ ε wells hm_meas hm_bound z)).trans_eq ?_
  simp only [Real.exp_neg, div_eq_mul_inv, mul_inv, inv_inv]; ring

/-- Extension by zero of a bounded continuous log-permeability field `m : D →ᵇ ℝ` to `ℝ²`. -/
def extendParam (m : darcyDomain →ᵇ ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ := by
  classical exact if h : x ∈ darcyDomain then m ⟨x, h⟩ else 0

@[simp] theorem extendParam_of_mem (m : darcyDomain →ᵇ ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ darcyDomain) : extendParam m x = m ⟨x, hx⟩ := by classical simp [extendParam, hx]

/-- Pointwise bound `|extendParam m x| ≤ ‖m‖` for every `x ∈ ℝ²`. -/
theorem abs_extendParam_le (m : darcyDomain →ᵇ ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    |extendParam m x| ≤ ‖m‖ := by
  classical
  by_cases hx : x ∈ darcyDomain
  · rw [extendParam_of_mem m hx, ← Real.norm_eq_abs]; exact norm_coe_le_norm m ⟨x, hx⟩
  · simp [extendParam, hx, norm_nonneg]

/-- `extendParam m` is a.e. strongly measurable on `darcyDomain`. -/
theorem aestronglyMeasurable_extendParam (m : darcyDomain →ᵇ ℝ) :
    AEStronglyMeasurable (extendParam m) (volume.restrict darcyDomain) := by
  have hcont : ContinuousOn (extendParam m) darcyDomain :=
    continuousOn_iff_continuous_domRestrict.mpr
      (m.continuous.congr fun ⟨_, hx⟩ => (extendParam_of_mem m hx).symm)
  exact hcont.aestronglyMeasurable isOpen_darcyDomain.measurableSet

private theorem norm_exp_div_le (μ : ℝ) (m : darcyDomain →ᵇ ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖Real.exp (extendParam m x) / μ‖ ≤ Real.exp ‖m‖ / |μ| := by
  rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_extendParam_le m x))) (abs_nonneg _)

/-- The Darcy velocity field `v(x) = -(e^{m(x)} / μ) ∇ u(x)` for `u ∈ H¹₀(D)` and `m : D →ᵇ ℝ`. -/
def darcyVelocity (μ : ℝ) (m : darcyDomain →ᵇ ℝ)
    (u : TauCeti.W1p0 volume darcyDomainOpens 2) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun x ↦ -(Real.exp (extendParam m x) / μ) •
    TauCeti.W1p.gradient (u : TauCeti.W1p volume darcyDomainOpens 2) x

@[simp] theorem darcyVelocity_apply (μ : ℝ) (m : darcyDomain →ᵇ ℝ)
    (u : TauCeti.W1p0 volume darcyDomainOpens 2) (x : EuclideanSpace ℝ (Fin 2)) :
    darcyVelocity μ m u x = -(Real.exp (extendParam m x) / μ) •
      TauCeti.W1p.gradient (u : TauCeti.W1p volume darcyDomainOpens 2) x := by rfl

/-- Pointwise Darcy constitutive law `v(x) + (e^{m(x)} / μ) ∇ u(x) = 0`. -/
theorem darcyVelocity_add_flux_eq_zero (μ : ℝ) (m : darcyDomain →ᵇ ℝ)
    (u : TauCeti.W1p0 volume darcyDomainOpens 2) (x : EuclideanSpace ℝ (Fin 2)) :
    darcyVelocity μ m u x + (Real.exp (extendParam m x) / μ) •
      TauCeti.W1p.gradient (u : TauCeti.W1p volume darcyDomainOpens 2) x = 0 := by
  simp [darcyVelocity_apply]

/-- Square-integrability `v ∈ L²(D; ℝ²)` of the Darcy velocity field on `D`. -/
theorem memLp_darcyVelocity (μ : ℝ) (m : darcyDomain →ᵇ ℝ)
    (u : TauCeti.W1p0 volume darcyDomainOpens 2) :
    MemLp (darcyVelocity μ m u) 2 (volume.restrict darcyDomain) := by
  set gu := TauCeti.W1p.gradient (u : TauCeti.W1p volume darcyDomainOpens 2)
  have hgu : MemLp gu 2 (volume.restrict darcyDomain) := by
    rw [← coe_darcyDomainOpens]; exact Lp.memLp gu
  refine (hgu.norm.const_mul (Real.exp ‖m‖ / |μ|)).mono'
    ((aestronglyMeasurable_exp_div μ (aestronglyMeasurable_extendParam m)).neg.smul
      hgu.aestronglyMeasurable) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [darcyVelocity_apply, norm_smul, norm_neg]
  exact mul_le_mul_of_nonneg_right (norm_exp_div_le μ m x) (norm_nonneg _)

/-- **Elimination of the mixed Darcy velocity.** Weak satisfaction of `∇ · v = h(z)` against all
test functions `φ ∈ H¹₀(D)`, namely `-∫_D ⟪v, ∇ φ⟫ dx = ∫_D h(z) φ dx` for
`v = darcyVelocity μ m u`, holds iff `u` solves `-∇ · ((e^m / μ) ∇ u) = h(z)` weakly in `H¹₀(D)`. -/
theorem darcyVelocity_weak_div_iff_isWeakSolutionDirichlet {L : ℕ} (μ ε : ℝ)
    (wells : Fin L → EuclideanSpace ℝ (Fin 2)) (m : darcyDomain →ᵇ ℝ)
    (z : EuclideanSpace ℝ (Fin L)) (u : TauCeti.W1p0 volume darcyDomainOpens 2) :
    (∀ φ : TauCeti.W1p0 volume darcyDomainOpens 2,
      -∫ x in darcyDomain,
        ⟪darcyVelocity μ m u x,
         TauCeti.W1p.gradient (φ : TauCeti.W1p volume darcyDomainOpens 2) x⟫_ℝ =
        ∫ x in darcyDomain,
          darcySource ε wells z x *
            TauCeti.W1p.value (φ : TauCeti.W1p volume darcyDomainOpens 2) x) ↔
      TauCeti.PDE.IsWeakSolutionDirichlet (darcyDiffusivity μ (extendParam m)) 0 0
        (darcySourceLp ε wells z) u := by
  rw [TauCeti.PDE.isWeakSolutionDirichlet_iff]
  refine forall_congr' fun φ ↦ ?_
  have hL : -∫ x in darcyDomain,
      ⟪darcyVelocity μ m u x,
       TauCeti.W1p.gradient (φ : TauCeti.W1p volume darcyDomainOpens 2) x⟫_ℝ =
      TauCeti.PDE.energyFormH1 (darcyDiffusivity μ (extendParam m)) 0 0
        (u : TauCeti.W1p volume darcyDomainOpens 2)
        (φ : TauCeti.W1p volume darcyDomainOpens 2) := by
    rw [darcyEnergyForm_eq_setIntegral, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [darcyVelocity_apply, real_inner_smul_left, neg_mul, neg_neg]
  have hR : ∫ x in darcyDomain,
      darcySource ε wells z x *
        TauCeti.W1p.value (φ : TauCeti.W1p volume darcyDomainOpens 2) x =
      ∫ x in (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2))),
        darcySourceLp ε wells z x *
          TauCeti.W1p.value (φ : TauCeti.W1p volume darcyDomainOpens 2) x := by
    rw [setIntegral_darcyDomainOpens]
    have hae : (darcySourceLp ε wells z : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        volume.restrict darcyDomain] darcySource ε wells z := by
      rw [← coe_darcyDomainOpens]; exact darcySourceLp_ae_eq ε wells z
    refine integral_congr_ae (hae.mono fun x hx => ?_)
    exact congrArg (· * TauCeti.W1p.value (φ : TauCeti.W1p volume darcyDomainOpens 2) x) hx.symm
  exact Eq.congr hL hR

/-! ### 4. Darcy weak residual on `H¹₀(D) × H¹₀(D) × (D →ᵇ ℝ) × ℝ^L` and Fréchet derivatives -/

/-- The PDE stiffness bilinear part `a(u, v; m) = ∫_D (e^{m(x)} / μ) ⟪∇ u(x), ∇ v(x)⟫ dx`. -/
def darcyStiffness (μ : ℝ) (u v : TauCeti.W1p0 volume darcyDomainOpens 2)
    (m : darcyDomain →ᵇ ℝ) : ℝ :=
  TauCeti.PDE.energyFormH1 (darcyDiffusivity μ (extendParam m)) 0 0
    (u : TauCeti.W1p volume darcyDomainOpens 2) (v : TauCeti.W1p volume darcyDomainOpens 2)

/-- The Darcy weak residual `R(u, v, m, z) = a(u, v; m) - ∫_D h(z) v dx`. -/
def darcyWeakResidual {L : ℕ} (μ ε : ℝ) (wells : Fin L → EuclideanSpace ℝ (Fin 2))
    (u v : TauCeti.W1p0 volume darcyDomainOpens 2) (m : darcyDomain →ᵇ ℝ)
    (z : EuclideanSpace ℝ (Fin L)) : ℝ :=
  darcyStiffness μ u v m - TauCeti.PDE.dirichletForcing (darcySourceLp ε wells z) v

theorem darcyWeakResidual_def {L : ℕ} (μ ε : ℝ) (wells : Fin L → EuclideanSpace ℝ (Fin 2))
    (u v : TauCeti.W1p0 volume darcyDomainOpens 2) (m : darcyDomain →ᵇ ℝ)
    (z : EuclideanSpace ℝ (Fin L)) :
    darcyWeakResidual μ ε wells u v m z =
      darcyStiffness μ u v m - TauCeti.PDE.dirichletForcing (darcySourceLp ε wells z) v := by rfl

/-- Integral form of `darcyStiffness`. -/
theorem darcyStiffness_eq_setIntegral (μ : ℝ)
    (u v : TauCeti.W1p0 volume darcyDomainOpens 2) (m : darcyDomain →ᵇ ℝ) :
    darcyStiffness μ u v m =
      ∫ x in darcyDomain, (Real.exp (extendParam m x) / μ) *
        ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume darcyDomainOpens 2) x,
         TauCeti.W1p.gradient (v : TauCeti.W1p volume darcyDomainOpens 2) x⟫_ℝ :=
  darcyEnergyForm_eq_setIntegral μ (extendParam m) _ _

/-- `darcyStiffness` is symmetric in `(u, v)`. -/
theorem darcyStiffness_symm (μ : ℝ) (u v : TauCeti.W1p0 volume darcyDomainOpens 2)
    (m : darcyDomain →ᵇ ℝ) : darcyStiffness μ u v m = darcyStiffness μ v u m :=
  TauCeti.PDE.energyFormH1_comm_of_isSymm_ae
    (Filter.Eventually.of_forall (darcyDiffusivity_isSymm μ (extendParam m))) _ _

/-- `darcyWeakResidual u v m z = 0` for all `v ∈ H¹₀(D)` iff `u` is the weak Dirichlet solution. -/
theorem darcyWeakResidual_eq_zero_iff_isWeakSolutionDirichlet {L : ℕ} (μ ε : ℝ)
    (wells : Fin L → EuclideanSpace ℝ (Fin 2)) (u : TauCeti.W1p0 volume darcyDomainOpens 2)
    (m : darcyDomain →ᵇ ℝ) (z : EuclideanSpace ℝ (Fin L)) :
    (∀ v : TauCeti.W1p0 volume darcyDomainOpens 2, darcyWeakResidual μ ε wells u v m z = 0) ↔
      TauCeti.PDE.IsWeakSolutionDirichlet (darcyDiffusivity μ (extendParam m)) 0 0
        (darcySourceLp ε wells z) u := by
  simp only [darcyWeakResidual, darcyStiffness, sub_eq_zero,
    TauCeti.PDE.isWeakSolutionDirichlet_iff, TauCeti.PDE.dirichletForcing_apply_eq_setIntegral]

/-- Bundled continuous bilinear stiffness form `(u, v) ↦ darcyStiffness μ u v m` on `H¹₀(D)`. -/
def darcyStiffnessBilin {μ : ℝ} (hμ : 0 < μ) (m : darcyDomain →ᵇ ℝ) :
    TauCeti.W1p0 volume darcyDomainOpens 2 →L[ℝ]
      TauCeti.W1p0 volume darcyDomainOpens 2 →L[ℝ] ℝ :=
  TauCeti.PDE.energyFormH1L0
    (memLp_darcyEnergyIntegrand hμ (aestronglyMeasurable_extendParam m)
      (fun x _ => abs_extendParam_le m x))

@[simp] theorem darcyStiffnessBilin_apply {μ : ℝ} (hμ : 0 < μ) (m : darcyDomain →ᵇ ℝ)
    (u v : TauCeti.W1p0 volume darcyDomainOpens 2) :
    darcyStiffnessBilin hμ m u v = darcyStiffness μ u v m := by
  exact TauCeti.PDE.energyFormH1L0_apply _ u v

/-- **Coercivity of the bundled Darcy stiffness form** on `H¹₀(D)`. -/
theorem isCoercive_darcyStiffnessBilin {μ : ℝ} (hμ : 0 < μ) (m : darcyDomain →ᵇ ℝ) :
    IsCoercive (darcyStiffnessBilin hμ m) :=
  TauCeti.PDE.isCoercive_energyFormH1L0
    (memLp_darcyEnergyIntegrand hμ (aestronglyMeasurable_extendParam m)
      (fun x _ => abs_extendParam_le m x))
    (div_pos (Real.exp_pos (-‖m‖)) (by positivity))
    (darcy_coercivity_lower_bound hμ (aestronglyMeasurable_extendParam m)
      (fun x _ => abs_extendParam_le m x))

section StiffnessInvertible

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace

/-- **Lax--Milgram invertibility of the Darcy stiffness operator** on `H¹₀(D)`. -/
theorem isInvertible_darcyStiffnessBilin {μ : ℝ} (hμ : 0 < μ) (m : darcyDomain →ᵇ ℝ) :
    (darcyStiffnessBilin hμ m).IsInvertible := by
  have hcoerc := isCoercive_darcyStiffnessBilin hμ m
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := hcoerc.solutionOfFunctional) ?_ ?_
  · refine ContinuousLinearMap.ext fun ℓ => ContinuousLinearMap.ext fun v => ?_
    exact hcoerc.apply_solutionOfFunctional_eq ℓ v
  · refine ContinuousLinearMap.ext fun u => ?_
    exact (hcoerc.eq_solutionOfFunctional (fun _ => rfl)).symm

end StiffnessInvertible

/-- `darcyStiffness` is additive in `u`. -/
theorem darcyStiffness_add_left {μ : ℝ} (hμ : 0 < μ)
    (u₁ u₂ v : TauCeti.W1p0 volume darcyDomainOpens 2) (m : darcyDomain →ᵇ ℝ) :
    darcyStiffness μ (u₁ + u₂) v m = darcyStiffness μ u₁ v m + darcyStiffness μ u₂ v m := by
  simp only [← darcyStiffnessBilin_apply hμ, map_add, add_apply]

/-- `darcyStiffness` is homogeneous in `u`. -/
theorem darcyStiffness_smul_left (μ c : ℝ) (u v : TauCeti.W1p0 volume darcyDomainOpens 2)
    (m : darcyDomain →ᵇ ℝ) : darcyStiffness μ (c • u) v m = c * darcyStiffness μ u v m :=
  TauCeti.PDE.energyFormH1_smul_left _ _ _ c _ _

/-- `darcyWeakResidual` is additive in the test function `v`. -/
theorem darcyWeakResidual_add_test {L : ℕ} {μ : ℝ} (hμ : 0 < μ) (ε : ℝ)
    (wells : Fin L → EuclideanSpace ℝ (Fin 2))
    (u v₁ v₂ : TauCeti.W1p0 volume darcyDomainOpens 2) (m : darcyDomain →ᵇ ℝ)
    (z : EuclideanSpace ℝ (Fin L)) :
    darcyWeakResidual μ ε wells u (v₁ + v₂) m z =
      darcyWeakResidual μ ε wells u v₁ m z + darcyWeakResidual μ ε wells u v₂ m z := by
  simp only [darcyWeakResidual, ← darcyStiffnessBilin_apply hμ, map_add]; ring

/-- `darcyWeakResidual` is homogeneous in the test function `v`. -/
theorem darcyWeakResidual_smul_test {L : ℕ} (μ ε c : ℝ)
    (wells : Fin L → EuclideanSpace ℝ (Fin 2))
    (u v : TauCeti.W1p0 volume darcyDomainOpens 2) (m : darcyDomain →ᵇ ℝ)
    (z : EuclideanSpace ℝ (Fin L)) :
    darcyWeakResidual μ ε wells u (c • v) m z = c * darcyWeakResidual μ ε wells u v m z := by
  simp only [darcyWeakResidual, darcyStiffness, Submodule.coe_smul, map_smul, smul_eq_mul,
    TauCeti.PDE.energyFormH1_smul_right]; ring

/-- The forcing pairing `z ↦ ∫_D h(z) v dx` as a continuous linear functional on `ℝ^L`. -/
def darcyForcingControlCLM {L : ℕ} (ε : ℝ) (wells : Fin L → EuclideanSpace ℝ (Fin 2))
    (v : TauCeti.W1p0 volume darcyDomainOpens 2) : EuclideanSpace ℝ (Fin L) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => TauCeti.PDE.dirichletForcing (darcySourceLp ε wells z) v
      map_add' := fun z₁ z₂ => by
        simp only [darcySourceLp_add, TauCeti.PDE.dirichletForcing_apply, inner_add_left]
      map_smul' := fun c z => by
        simp only [darcySourceLp_smul, TauCeti.PDE.dirichletForcing_apply, real_inner_smul_left,
          RingHom.id_apply, smul_eq_mul] }

@[simp] theorem darcyForcingControlCLM_apply {L : ℕ} (ε : ℝ)
    (wells : Fin L → EuclideanSpace ℝ (Fin 2))
    (v : TauCeti.W1p0 volume darcyDomainOpens 2) (z : EuclideanSpace ℝ (Fin L)) :
    darcyForcingControlCLM ε wells v z =
      TauCeti.PDE.dirichletForcing (darcySourceLp ε wells z) v := by rfl

/-- `darcyWeakResidual` is affine in the control `z`. -/
theorem darcyWeakResidual_affine_control {L : ℕ} (μ ε : ℝ)
    (wells : Fin L → EuclideanSpace ℝ (Fin 2))
    (u v : TauCeti.W1p0 volume darcyDomainOpens 2) (m : darcyDomain →ᵇ ℝ)
    (z₁ z₂ : EuclideanSpace ℝ (Fin L)) :
    darcyWeakResidual μ ε wells u v m (z₁ + z₂) - darcyWeakResidual μ ε wells u v m z₁ =
      -TauCeti.PDE.dirichletForcing (darcySourceLp ε wells z₂) v := by
  simp only [darcyWeakResidual, ← darcyForcingControlCLM_apply, map_add]; ring

private theorem hasFDerivAt_sub_const_of_ext_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → ℝ) (L : E →L[ℝ] ℝ) (c : ℝ) (x : E)
    (hf : ∀ y, f y = L y - c) : HasFDerivAt f L x :=
  ((L.hasFDerivAt (x := x)).sub_const c).congr_of_eventuallyEq (Filter.Eventually.of_forall hf)

/-- Exact Fréchet derivative of `darcyWeakResidual` with respect to the state `u`. -/
theorem hasFDerivAt_darcyWeakResidual_state {L : ℕ} {μ : ℝ} (hμ : 0 < μ) (ε : ℝ)
    (wells : Fin L → EuclideanSpace ℝ (Fin 2))
    (u v : TauCeti.W1p0 volume darcyDomainOpens 2) (m : darcyDomain →ᵇ ℝ)
    (z : EuclideanSpace ℝ (Fin L)) :
    HasFDerivAt (fun u' => darcyWeakResidual μ ε wells u' v m z)
      (darcyStiffnessBilin hμ m v) u :=
  hasFDerivAt_sub_const_of_ext_eq (E := TauCeti.W1p0 volume darcyDomainOpens 2)
    (fun u' => darcyWeakResidual μ ε wells u' v m z) (darcyStiffnessBilin hμ m v)
    (TauCeti.PDE.dirichletForcing (darcySourceLp ε wells z) v) u fun u' =>
    congrArg (· - TauCeti.PDE.dirichletForcing (darcySourceLp ε wells z) v)
      ((darcyStiffness_symm μ u' v m).trans (darcyStiffnessBilin_apply hμ m v u').symm)

/-- The strong Darcy PDE residual operator `R(u, m, z) ∈ StrongDual ℝ (H¹₀(D))`. -/
def darcyWeakResidualTestCLM {L : ℕ} {μ : ℝ} (hμ : 0 < μ) (ε : ℝ)
    (wells : Fin L → EuclideanSpace ℝ (Fin 2))
    (u : TauCeti.W1p0 volume darcyDomainOpens 2) (m : darcyDomain →ᵇ ℝ)
    (z : EuclideanSpace ℝ (Fin L)) : TauCeti.W1p0 volume darcyDomainOpens 2 →L[ℝ] ℝ :=
  darcyStiffnessBilin hμ m u - TauCeti.PDE.dirichletForcing (darcySourceLp ε wells z)

@[simp] theorem darcyWeakResidualTestCLM_apply {L : ℕ} {μ : ℝ} (hμ : 0 < μ) (ε : ℝ)
    (wells : Fin L → EuclideanSpace ℝ (Fin 2))
    (u v' : TauCeti.W1p0 volume darcyDomainOpens 2) (m : darcyDomain →ᵇ ℝ)
    (z : EuclideanSpace ℝ (Fin L)) :
    darcyWeakResidualTestCLM hμ ε wells u m z v' = darcyWeakResidual μ ε wells u v' m z := by
  change darcyStiffnessBilin hμ m u v' -
    TauCeti.PDE.dirichletForcing (darcySourceLp ε wells z) v' =
    darcyWeakResidual μ ε wells u v' m z
  rw [darcyStiffnessBilin_apply, darcyWeakResidual]

/-- Bridge identifying `darcyWeakResidual` with `weakResidual (darcyWeakResidualTestCLM ...)`. -/
theorem darcyWeakResidual_eq_defs_weakResidual {L : ℕ} {μ : ℝ} (hμ : 0 < μ) (ε : ℝ)
    (wells : Fin L → EuclideanSpace ℝ (Fin 2))
    (u v : TauCeti.W1p0 volume darcyDomainOpens 2) (m : darcyDomain →ᵇ ℝ)
    (z : EuclideanSpace ℝ (Fin L)) :
    darcyWeakResidual μ ε wells u v m z =
      weakResidual (darcyWeakResidualTestCLM hμ ε wells) u v m z := by
  rw [weakResidual_def, darcyWeakResidualTestCLM_apply]

/-- Exact Fréchet derivative of `u' ↦ darcyWeakResidualTestCLM` with respect to the state `u`. -/
theorem hasFDerivAt_darcyWeakResidualTestCLM_state {L : ℕ} {μ : ℝ} (hμ : 0 < μ) (ε : ℝ)
    (wells : Fin L → EuclideanSpace ℝ (Fin 2))
    (u : TauCeti.W1p0 volume darcyDomainOpens 2) (m : darcyDomain →ᵇ ℝ)
    (z : EuclideanSpace ℝ (Fin L)) :
    HasFDerivAt (fun u' => darcyWeakResidualTestCLM hμ ε wells u' m z)
      (darcyStiffnessBilin hμ m) u :=
  ((darcyStiffnessBilin hμ m).hasFDerivAt (x := u)).sub_const
    (TauCeti.PDE.dirichletForcing (darcySourceLp ε wells z))

/-- Exact Fréchet derivative of `darcyWeakResidual` with respect to the test function `v`. -/
theorem hasFDerivAt_darcyWeakResidual_test {L : ℕ} {μ : ℝ} (hμ : 0 < μ) (ε : ℝ)
    (wells : Fin L → EuclideanSpace ℝ (Fin 2))
    (u v : TauCeti.W1p0 volume darcyDomainOpens 2) (m : darcyDomain →ᵇ ℝ)
    (z : EuclideanSpace ℝ (Fin L)) :
    HasFDerivAt (fun v' => darcyWeakResidual μ ε wells u v' m z)
      (darcyWeakResidualTestCLM hμ ε wells u m z) v := by
  have heq : (fun v' => darcyWeakResidual μ ε wells u v' m z) =
      fun v' => darcyWeakResidualTestCLM hμ ε wells u m z v' :=
    funext fun v' => (darcyWeakResidualTestCLM_apply hμ ε wells u v' m z).symm
  rw [heq]; exact (darcyWeakResidualTestCLM hμ ε wells u m z).hasFDerivAt (x := v)

/-- Exact Fréchet derivative of `darcyWeakResidual` with respect to the control `z`. -/
theorem hasFDerivAt_darcyWeakResidual_control {L : ℕ} (μ ε : ℝ)
    (wells : Fin L → EuclideanSpace ℝ (Fin 2))
    (u v : TauCeti.W1p0 volume darcyDomainOpens 2) (m : darcyDomain →ᵇ ℝ)
    (z : EuclideanSpace ℝ (Fin L)) :
    HasFDerivAt (fun z' => darcyWeakResidual μ ε wells u v m z')
      (-darcyForcingControlCLM ε wells v) z := by
  have heq : (fun z' => darcyWeakResidual μ ε wells u v m z') =
      fun z' => darcyStiffness μ u v m - darcyForcingControlCLM ε wells v z' :=
    funext fun _ => by simp only [darcyWeakResidual, darcyForcingControlCLM_apply]
  rw [heq]; exact ((darcyForcingControlCLM ε wells v).hasFDerivAt (x := z)).const_sub _

private abbrev gradInner (u v : TauCeti.W1p0 volume darcyDomainOpens 2)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume darcyDomainOpens 2) x,
   TauCeti.W1p.gradient (v : TauCeti.W1p volume darcyDomainOpens 2) x⟫_ℝ

private theorem integrable_inner_gradient (u v : TauCeti.W1p0 volume darcyDomainOpens 2) :
    Integrable (gradInner u v) (volume.restrict darcyDomain) := by
  rw [← coe_darcyDomainOpens]
  exact L2.integrable_inner (𝕜 := ℝ)
    (TauCeti.W1p.gradient (u : TauCeti.W1p volume darcyDomainOpens 2))
    (TauCeti.W1p.gradient (v : TauCeti.W1p volume darcyDomainOpens 2))

private theorem integral_abs_inner_gradient_le (u v : TauCeti.W1p0 volume darcyDomainOpens 2) :
    ∫ x in darcyDomain, |gradInner u v x| ≤ ‖u‖ * ‖v‖ := by
  set gu := TauCeti.W1p.gradient (u : TauCeti.W1p volume darcyDomainOpens 2)
  set gv := TauCeti.W1p.gradient (v : TauCeti.W1p volume darcyDomainOpens 2)
  have hgu_dom : MemLp gu 2 (volume.restrict darcyDomain) := by
    rw [← coe_darcyDomainOpens]; exact Lp.memLp gu
  have hgv_dom : MemLp gv 2 (volume.restrict darcyDomain) := by
    rw [← coe_darcyDomainOpens]; exact Lp.memLp gv
  have hmono : ∫ x in darcyDomain, |gradInner u v x| ≤ ∫ x in darcyDomain, ‖gu x‖ * ‖gv x‖ :=
    integral_mono (integrable_inner_gradient u v).abs (hgu_dom.norm.integrable_mul hgv_dom.norm)
      (fun _ => abs_real_inner_le_norm _ _)
  have hholder : ∫ x in darcyDomain, ‖gu x‖ * ‖gv x‖ ≤
      √(∫ x in darcyDomain, ‖gu x‖ ^ 2) * √(∫ x in darcyDomain, ‖gv x‖ ^ 2) := by
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using
      integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
        (by simpa using hgu_dom : MemLp gu (ENNReal.ofReal (2 : ℝ)) _)
        (by simpa using hgv_dom : MemLp gv (ENNReal.ofReal (2 : ℝ)) _)
  have hgu_sq : ∫ x in darcyDomain, ‖gu x‖ ^ 2 = ‖gu‖ ^ 2 :=
    (setIntegral_darcyDomainOpens _).symm.trans
      (TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq
        (u : TauCeti.W1p volume darcyDomainOpens 2))
  have hgv_sq : ∫ x in darcyDomain, ‖gv x‖ ^ 2 = ‖gv‖ ^ 2 :=
    (setIntegral_darcyDomainOpens _).symm.trans
      (TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq
        (v : TauCeti.W1p volume darcyDomainOpens 2))
  rw [hgu_sq, hgv_sq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hholder
  exact (hmono.trans hholder).trans (mul_le_mul
    ((TauCeti.W1p.norm_gradient_le (u : TauCeti.W1p volume darcyDomainOpens 2)).trans_eq
      (Submodule.norm_coe u))
    ((TauCeti.W1p.norm_gradient_le (v : TauCeti.W1p volume darcyDomainOpens 2)).trans_eq
      (Submodule.norm_coe v))
    (norm_nonneg _) (norm_nonneg _))

private theorem norm_integral_weighted_grad_le {w : EuclideanSpace ℝ (Fin 2) → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hw : ∀ x, ‖w x‖ ≤ B) (u v : TauCeti.W1p0 volume darcyDomainOpens 2) :
    ‖∫ x in darcyDomain, w x * gradInner u v x‖ ≤ B * (‖u‖ * ‖v‖) := by
  have hpt : ∀ x, ‖w x * gradInner u v x‖ ≤ B * |gradInner u v x| := fun x => by
    rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hw x) (abs_nonneg _)
  calc ‖∫ x in darcyDomain, w x * gradInner u v x‖
      ≤ ∫ x in darcyDomain, ‖w x * gradInner u v x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in darcyDomain, B * |gradInner u v x| :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          ((integrable_inner_gradient u v).abs.const_mul B) (Filter.Eventually.of_forall hpt)
    _ = B * ∫ x in darcyDomain, |gradInner u v x| := integral_const_mul B _
    _ ≤ B * (‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_left (integral_abs_inner_gradient_le u v) hB

private theorem integrable_exp_grad (μ : ℝ) (m : darcyDomain →ᵇ ℝ)
    (u v : TauCeti.W1p0 volume darcyDomainOpens 2) :
    Integrable (fun x => (Real.exp (extendParam m x) / μ) * gradInner u v x)
      (volume.restrict darcyDomain) :=
  (integrable_inner_gradient u v).bdd_mul
    (aestronglyMeasurable_exp_div μ (aestronglyMeasurable_extendParam m))
    (Filter.Eventually.of_forall (norm_exp_div_le μ m))

private theorem integrable_dm_exp_grad (μ : ℝ) (m dm : darcyDomain →ᵇ ℝ)
    (u v : TauCeti.W1p0 volume darcyDomainOpens 2) :
    Integrable (fun x => extendParam dm x * (Real.exp (extendParam m x) / μ) * gradInner u v x)
      (volume.restrict darcyDomain) :=
  (integrable_inner_gradient u v).bdd_mul
    ((aestronglyMeasurable_extendParam dm).mul
      (aestronglyMeasurable_exp_div μ (aestronglyMeasurable_extendParam m)))
    (c := ‖dm‖ * (Real.exp ‖m‖ / |μ|)) (Filter.Eventually.of_forall fun x => by
      change ‖extendParam dm x * (Real.exp (extendParam m x) / μ)‖ ≤ _
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul (abs_extendParam_le dm x) (norm_exp_div_le μ m x) (norm_nonneg _)
        (norm_nonneg _))

private theorem integrable_dm1_dm2_exp_grad (μ : ℝ) (m dm₁ dm₂ : darcyDomain →ᵇ ℝ)
    (u v : TauCeti.W1p0 volume darcyDomainOpens 2) :
    Integrable (fun x =>
      extendParam dm₁ x * extendParam dm₂ x * (Real.exp (extendParam m x) / μ) * gradInner u v x)
      (volume.restrict darcyDomain) :=
  (integrable_inner_gradient u v).bdd_mul
    (((aestronglyMeasurable_extendParam dm₁).mul (aestronglyMeasurable_extendParam dm₂)).mul
      (aestronglyMeasurable_exp_div μ (aestronglyMeasurable_extendParam m)))
    (c := ‖dm₁‖ * ‖dm₂‖ * (Real.exp ‖m‖ / |μ|)) (Filter.Eventually.of_forall fun x => by
      change ‖extendParam dm₁ x * extendParam dm₂ x * (Real.exp (extendParam m x) / μ)‖ ≤ _
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (mul_le_mul (abs_extendParam_le dm₁ x) (abs_extendParam_le dm₂ x)
        (abs_nonneg _) (norm_nonneg _)) (norm_exp_div_le μ m x) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

private def mkWeightedGradCLM (w : EuclideanSpace ℝ (Fin 2) → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hw_meas : AEStronglyMeasurable w (volume.restrict darcyDomain)) (hw_bd : ∀ x, ‖w x‖ ≤ B)
    (u v : TauCeti.W1p0 volume darcyDomainOpens 2) : (darcyDomain →ᵇ ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun dm => ∫ x in darcyDomain, extendParam dm x * w x * gradInner u v x
      map_add' := fun dm₁ dm₂ => by
        have hi (dm : darcyDomain →ᵇ ℝ) :
            Integrable (fun x => extendParam dm x * w x * gradInner u v x)
              (volume.restrict darcyDomain) :=
          (integrable_inner_gradient u v).bdd_mul
            ((aestronglyMeasurable_extendParam dm).mul hw_meas)
            (c := ‖dm‖ * B) (Filter.Eventually.of_forall fun x => by
              change ‖extendParam dm x * w x‖ ≤ _
              rw [norm_mul, Real.norm_eq_abs]
              exact mul_le_mul (abs_extendParam_le dm x) (hw_bd x) (norm_nonneg _)
                (norm_nonneg dm))
        rw [← integral_add (hi dm₁) (hi dm₂)]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem isOpen_darcyDomain.measurableSet] with x hx
        simp only [extendParam_of_mem _ hx, FunLike.coe_add, Pi.add_apply]; ring
      map_smul' := fun c dm => by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem isOpen_darcyDomain.measurableSet] with x hx
        simp only [extendParam_of_mem _ hx, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring }
    (B * (‖u‖ * ‖v‖))
    (fun dm => (norm_integral_weighted_grad_le (B := ‖dm‖ * B) (by positivity) (fun x => by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul (abs_extendParam_le dm x) (hw_bd x) (norm_nonneg _)
        (norm_nonneg dm)) u v).trans_eq (by ring))

/-- First-order parameter derivative of the Darcy stiffness form in direction `m̃ : D →ᵇ ℝ`. -/
def darcyStiffnessParamDeriv (μ : ℝ) (u v : TauCeti.W1p0 volume darcyDomainOpens 2)
    (m : darcyDomain →ᵇ ℝ) : (darcyDomain →ᵇ ℝ) →L[ℝ] ℝ :=
  mkWeightedGradCLM (fun x => Real.exp (extendParam m x) / μ) (Real.exp ‖m‖ / |μ|) (by positivity)
    (aestronglyMeasurable_exp_div μ (aestronglyMeasurable_extendParam m)) (norm_exp_div_le μ m) u v

@[simp] theorem darcyStiffnessParamDeriv_apply (μ : ℝ)
    (u v : TauCeti.W1p0 volume darcyDomainOpens 2) (m dm : darcyDomain →ᵇ ℝ) :
    darcyStiffnessParamDeriv μ u v m dm =
      ∫ x in darcyDomain, extendParam dm x * (Real.exp (extendParam m x) / μ) *
        ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume darcyDomainOpens 2) x,
         TauCeti.W1p.gradient (v : TauCeti.W1p volume darcyDomainOpens 2) x⟫_ℝ := by rfl

/-- Second-order parameter derivative of the Darcy stiffness form in directions `(m̂, m̃)`. -/
def darcyStiffnessParamDeriv₂ (μ : ℝ) (u v : TauCeti.W1p0 volume darcyDomainOpens 2)
    (m : darcyDomain →ᵇ ℝ) : (darcyDomain →ᵇ ℝ) →L[ℝ] (darcyDomain →ᵇ ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun dm₁ =>
        mkWeightedGradCLM (fun x => extendParam dm₁ x * (Real.exp (extendParam m x) / μ))
          (‖dm₁‖ * (Real.exp ‖m‖ / |μ|)) (by positivity)
          ((aestronglyMeasurable_extendParam dm₁).mul
            (aestronglyMeasurable_exp_div μ (aestronglyMeasurable_extendParam m)))
          (fun x => by
            rw [norm_mul, Real.norm_eq_abs]
            exact mul_le_mul (abs_extendParam_le dm₁ x) (norm_exp_div_le μ m x) (norm_nonneg _)
              (norm_nonneg _)) u v
      map_add' := fun dm₁ dm₁' => by
        ext dm₂
        simp only [mkWeightedGradCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
          AddHom.coe_mk, add_apply]
        have hcongr (d : darcyDomain →ᵇ ℝ) :
            (fun x => extendParam dm₂ x * (extendParam d x * (Real.exp (extendParam m x) / μ)) *
              gradInner u v x) =
            fun x => extendParam dm₂ x * extendParam d x * (Real.exp (extendParam m x) / μ) *
              gradInner u v x := by ext x; ring
        rw [hcongr dm₁, hcongr dm₁',
          ← integral_add (integrable_dm1_dm2_exp_grad μ m dm₂ dm₁ u v)
            (integrable_dm1_dm2_exp_grad μ m dm₂ dm₁' u v)]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem isOpen_darcyDomain.measurableSet] with x hx
        simp only [extendParam_of_mem _ hx, FunLike.coe_add, Pi.add_apply]; ring
      map_smul' := fun c dm₁ => by
        ext dm₂
        simp only [mkWeightedGradCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
          AddHom.coe_mk, smul_apply, RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem isOpen_darcyDomain.measurableSet] with x hx
        simp only [extendParam_of_mem _ hx, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring }
    ((Real.exp ‖m‖ / |μ|) * (‖u‖ * ‖v‖))
    (fun dm₁ => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun dm₂ => by
      simp only [mkWeightedGradCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      exact (norm_integral_weighted_grad_le (B := ‖dm₂‖ * ‖dm₁‖ * (Real.exp ‖m‖ / |μ|))
        (by positivity) (fun x => by
          rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc]
          exact mul_le_mul (mul_le_mul (abs_extendParam_le dm₂ x) (abs_extendParam_le dm₁ x)
            (abs_nonneg _) (norm_nonneg _)) (norm_exp_div_le μ m x) (norm_nonneg _)
            (by positivity)) u v).trans_eq (by ring))

@[simp] theorem darcyStiffnessParamDeriv₂_apply (μ : ℝ)
    (u v : TauCeti.W1p0 volume darcyDomainOpens 2) (m dm₁ dm₂ : darcyDomain →ᵇ ℝ) :
    darcyStiffnessParamDeriv₂ μ u v m dm₁ dm₂ =
      ∫ x in darcyDomain,
        extendParam dm₁ x * extendParam dm₂ x * (Real.exp (extendParam m x) / μ) *
          ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume darcyDomainOpens 2) x,
           TauCeti.W1p.gradient (v : TauCeti.W1p volume darcyDomainOpens 2) x⟫_ℝ := by
  simp only [darcyStiffnessParamDeriv₂, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk, mkWeightedGradCLM]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by dsimp only; ring)

private theorem norm_exp_rem_le {dm : darcyDomain →ᵇ ℝ} (hdm : ‖dm‖ ≤ 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖Real.exp (extendParam dm x) - 1 - extendParam dm x‖ ≤ ‖dm‖ ^ 2 := by
  rw [Real.norm_eq_abs]
  refine (Real.abs_exp_sub_one_sub_id_le ((abs_extendParam_le dm x).trans hdm)).trans ?_
  rw [← sq_abs]
  nlinarith [abs_extendParam_le dm x, abs_nonneg (extendParam dm x)]

private theorem isLittleO_of_quadratic_bound {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {f : E → F} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ h : E, ‖h‖ ≤ 1 → ‖f h‖ ≤ C * ‖h‖ ^ 2) :
    f =o[𝓝 (0 : E)] (id : E → E) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.closedBall_mem_nhds (0 : E)
    (lt_min zero_lt_one (div_pos hc (by linarith : 0 < C + 1)))] with h hh
  rw [Metric.mem_closedBall, dist_zero_right] at hh
  refine (hbound h (hh.trans (min_le_left _ _))).trans ?_
  have hmul : (C + 1) * ‖h‖ ≤ c := (le_div_iff₀' (by linarith)).mp (hh.trans (min_le_right _ _))
  calc C * ‖h‖ ^ 2 = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg h]) (norm_nonneg _)

/-- Exact first-order Fréchet derivative of `darcyWeakResidual` with respect to `m ∈ D →ᵇ ℝ`. -/
theorem hasFDerivAt_darcyWeakResidual_param {L : ℕ} (μ ε : ℝ)
    (wells : Fin L → EuclideanSpace ℝ (Fin 2))
    (u v : TauCeti.W1p0 volume darcyDomainOpens 2) (m : darcyDomain →ᵇ ℝ)
    (z : EuclideanSpace ℝ (Fin L)) :
    HasFDerivAt (fun m' => darcyWeakResidual μ ε wells u v m' z)
      (darcyStiffnessParamDeriv μ u v m) m := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine isLittleO_of_quadratic_bound (C := (Real.exp ‖m‖ / |μ|) * (‖u‖ * ‖v‖))
    (by positivity) fun dm hdm => ?_
  have hint12 : Integrable (fun x =>
      Real.exp (extendParam (m + dm) x) / μ * gradInner u v x -
      Real.exp (extendParam m x) / μ * gradInner u v x) (volume.restrict darcyDomain) :=
    (integrable_exp_grad μ (m + dm) u v).sub (integrable_exp_grad μ m u v)
  have hdiff : darcyWeakResidual μ ε wells u v (m + dm) z -
      darcyWeakResidual μ ε wells u v m z - darcyStiffnessParamDeriv μ u v m dm =
      ∫ x in darcyDomain, ((Real.exp (extendParam m x) / μ) *
        (Real.exp (extendParam dm x) - 1 - extendParam dm x)) * gradInner u v x := by
    simp only [darcyWeakResidual, sub_sub_sub_cancel_right, darcyStiffness_eq_setIntegral,
      darcyStiffnessParamDeriv_apply]
    change (∫ x in darcyDomain, (Real.exp (extendParam (m + dm) x) / μ) * gradInner u v x) -
        (∫ x in darcyDomain, (Real.exp (extendParam m x) / μ) * gradInner u v x) -
        (∫ x in darcyDomain, extendParam dm x * (Real.exp (extendParam m x) / μ) *
          gradInner u v x) = _
    rw [← integral_sub (integrable_exp_grad μ (m + dm) u v) (integrable_exp_grad μ m u v),
      ← integral_sub hint12 (integrable_dm_exp_grad μ m dm u v)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem isOpen_darcyDomain.measurableSet] with x hx
    simp only [extendParam_of_mem _ hx, FunLike.coe_add, Pi.add_apply, Real.exp_add]; ring
  rw [hdiff]
  exact (norm_integral_weighted_grad_le (B := (Real.exp ‖m‖ / |μ|) * ‖dm‖ ^ 2) (by positivity)
    (fun x => by
      rw [norm_mul]
      exact mul_le_mul (norm_exp_div_le μ m x) (norm_exp_rem_le hdm x) (norm_nonneg _)
        (by positivity)) u v).trans_eq (by ring)

/-- Exact second-order Fréchet derivative of `darcyWeakResidual` with respect to `m ∈ D →ᵇ ℝ`. -/
theorem hasFDerivAt_darcyWeakResidual_paramDeriv (μ : ℝ)
    (u v : TauCeti.W1p0 volume darcyDomainOpens 2) (m : darcyDomain →ᵇ ℝ) :
    HasFDerivAt (fun m' => darcyStiffnessParamDeriv μ u v m')
      (darcyStiffnessParamDeriv₂ μ u v m) m := by
  have hiff := @hasFDerivAt_iff_isLittleO_nhds_zero ℝ _ (darcyDomain →ᵇ ℝ) _ _
    ((darcyDomain →ᵇ ℝ) →L[ℝ] ℝ) _ _ (fun m' => darcyStiffnessParamDeriv μ u v m')
    (darcyStiffnessParamDeriv₂ μ u v m) m
  refine hiff.mpr (isLittleO_of_quadratic_bound (C := (Real.exp ‖m‖ / |μ|) * (‖u‖ * ‖v‖))
    (by positivity) fun dm₁ hdm₁ => ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun dm₂ => ?_
  have hint12 : Integrable (fun x =>
      extendParam dm₂ x * (Real.exp (extendParam (m + dm₁) x) / μ) * gradInner u v x -
      extendParam dm₂ x * (Real.exp (extendParam m x) / μ) * gradInner u v x)
      (volume.restrict darcyDomain) :=
    (integrable_dm_exp_grad μ (m + dm₁) dm₂ u v).sub (integrable_dm_exp_grad μ m dm₂ u v)
  have hdiff : ((darcyStiffnessParamDeriv μ u v (m + dm₁) - darcyStiffnessParamDeriv μ u v m -
      darcyStiffnessParamDeriv₂ μ u v m dm₁) dm₂) =
      ∫ x in darcyDomain, (extendParam dm₂ x * (Real.exp (extendParam m x) / μ) *
        (Real.exp (extendParam dm₁ x) - 1 - extendParam dm₁ x)) * gradInner u v x := by
    simp only [sub_apply, darcyStiffnessParamDeriv_apply, darcyStiffnessParamDeriv₂_apply]
    change (∫ x in darcyDomain, extendParam dm₂ x * (Real.exp (extendParam (m + dm₁) x) / μ) *
        gradInner u v x) -
      (∫ x in darcyDomain, extendParam dm₂ x * (Real.exp (extendParam m x) / μ) *
        gradInner u v x) -
      (∫ x in darcyDomain, extendParam dm₁ x * extendParam dm₂ x *
        (Real.exp (extendParam m x) / μ) * gradInner u v x) = _
    rw [← integral_sub (integrable_dm_exp_grad μ (m + dm₁) dm₂ u v)
        (integrable_dm_exp_grad μ m dm₂ u v),
      ← integral_sub hint12 (integrable_dm1_dm2_exp_grad μ m dm₁ dm₂ u v)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem isOpen_darcyDomain.measurableSet] with x hx
    simp only [extendParam_of_mem _ hx, FunLike.coe_add, Pi.add_apply, Real.exp_add]; ring
  rw [hdiff]
  exact (norm_integral_weighted_grad_le (B := ‖dm₂‖ * (Real.exp ‖m‖ / |μ|) * ‖dm₁‖ ^ 2)
    (by positivity) (fun x => by
      rw [norm_mul, norm_mul, Real.norm_eq_abs]
      refine mul_le_mul ?_ (norm_exp_rem_le hdm₁ x) (norm_nonneg _) (by positivity)
      exact mul_le_mul (abs_extendParam_le dm₂ x) (norm_exp_div_le μ m x) (norm_nonneg _)
        (norm_nonneg _)) u v).trans_eq (by ring)

end Papers.arxiv_2011_09985

end
