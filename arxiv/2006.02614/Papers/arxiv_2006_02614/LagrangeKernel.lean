module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achilles D. Speliotopoulos, "Constrained
   Dynamics: Generalized Lie Symmetries, Singular Lagrangians, and the Passage to Hamiltonian
   Mechanics", arXiv:2006.02614 (v1), https://arxiv.org/abs/2006.02614, DOI:
   https://doi.org/10.1088/2399-6528/ab923c. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Legendre.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange

import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Lagrangian Phase Space, Lagrange Two-Form, and Kernel Decomposition

Coordinate-free differential calculus, exterior geometry, and linear-algebraic kernel classification
on the velocity phase space `E × E` of an autonomous Lagrangian `L : E × E → ℝ` over a real normed
space `E`, bridged to `TauCeti`'s bundle primitives on `TangentBundle 𝓘(ℝ, E) E`, under standard
Lean axioms.

## Main declarations

- **Inhomogeneous linear solvability**: `linearRightKernel`, `inhomogeneous_linear_solvable_iff`,
  `strongDualRightKernel`, `inhomogeneous_strongDual_solvable_iff`.
- **Energy, Hessian, mixed derivative, and force form**: `lagrangianLinearEnergy`
  (`lagrangianEnergy_totalSpaceMk_eq_lagrangianLinearEnergy`), `lagrangianHessian`
  (`lagrangianHessian_symm`, `fiberHessian_totalSpaceMk_eq_lagrangianHessian`),
  `lagrangianMixedDeriv`, `hasFDerivAt_linearLegendreMap`, `fderiv_linearLegendreMap_apply`,
  `lagrangianForceBilin`, `lagrangianForceForm`, `fderiv_lagrangianLinearEnergy_fst_apply`,
  `energy_posDeriv_add_force_eq`, `fderiv_lagrangianLinearEnergy_apply`,
  `fderiv_lagrangianLinearEnergy_vertNull`.
- **Splittings, Cartan forms, and lowering maps**: `horizSubspace`, `vertSubspace`,
  `isCompl_horizSubspace_vertSubspace`, `horizProj`, `vertProj`, `IsSecondOrderVectorFieldOn`,
  `horizDualSubspace`, `vertDualSubspace`, `isCompl_horizDualSubspace_vertDualSubspace`,
  `lagrangianTheta`, `lagrangianOmega`, `lagrangianOmegaF`, `lagrangianOmegaM`,
  `lagrangianTheta_eq_pullback_liouville`, `lagrangianOmega_apply`, `lagrangianOmega_eq_add`,
  `lagrangianOmegaF_eq_horizProj`, `lagrangianOmega_eq_pullback_symplectic`,
  `extDeriv_lagrangianOmega_eq_zero`, `omegaLFlat`, `omegaFFlat`, `omegaMFlat`, `omegaMqFlat`,
  `omegaMvFlat`.
- **Null subspaces, reduced force form, and kernel decomposition**: `hessianKer`,
  `horizNullSubspace`, `vertNullSubspace`, `reducedForceBilin`, `reducedForceMatrix`,
  `reducedHessianKer`, `reducedHorizNullSubspace`, `omegaLKer`, `mem_omegaLKer_iff`,
  `fst_mem_reducedHessianKer_of_mem_omegaLKer`, `vertNullSubspace_le_omegaLKer`,
  `existsUnique_vertLift`, `horizToVertLift`, `mem_omegaLKer_iff_decomp`, `omegaLKerEquiv`,
  `finrank_omegaLKer`, `finrank_reducedHessianKer_le`, `finrank_omegaLKer_eq_two_mul_iff`,
  `mem_vertSubspace_iff_mem_vertNullSubspace_of_mem_omegaLKer`,
  `lieBracket_mem_vertSubspace_iff_mem_vertNullSubspace`.
- **Almost regular Lagrangians, involutivity, and benchmark witness**:
  `IsAlmostRegularLagrangianOn`, `finrank_range_fderiv_linearLegendreMap`,
  `fderiv_mem_hessianKer_of_section`, `lieBracket_mem_vertNullSubspace`,
  `lieBracket_mem_omegaLKer`, `singularBenchmarkLagrangian`.

## Source correspondence

Corresponds to `arXiv:2006.02614v1`
(`CombConDyn_JOPC_PublishedVersion_20200519.tex`):
- Almost regular Lagrangians (lines 261–272): `IsAlmostRegularLagrangianOn`,
  `finrank_range_fderiv_linearLegendreMap`.
- Energy, `M`, `N`, and `F` (`\label{2ndEL1}`, `\label{Leng}`, `\label{delta}`, lines 365–403,
  2047): `lagrangianLinearEnergy`, `lagrangianHessian`, `lagrangianMixedDeriv`,
  `lagrangianForceBilin`, `energy_posDeriv_add_force_eq`, `fderiv_lagrangianLinearEnergy_vertNull`.
- Splittings, `θ_L`, `Ω_L = Ω_F + Ω_M`, and lowering maps (`\label{Pass1}`, `\label{VecFld1}`,
  `\label{OmLxct}`, `\label{OmG}`, `\label{kerOmL66}`, `\label{Prop}`, lines 572–781):
  `horizSubspace`, `vertSubspace`, `IsSecondOrderVectorFieldOn`, `lagrangianTheta`,
  `lagrangianOmega`, `omegaLFlat`, `ker_omegaMvFlat`, `ker_omegaMqFlat`.
- Involutivity of `G` and `ker Ω_L` (lines 806–811): `lieBracket_mem_vertNullSubspace`,
  `lieBracket_mem_omegaLKer`.
- Inhomogeneous linear solvability (`\label{@Inhomeq}`, `\label{inhomGen}`, `\label{cnd11}`,
  `\label{defA}`, lines 871–889): `linearRightKernel`, `inhomogeneous_linear_solvable_iff`,
  `inhomogeneous_strongDual_solvable_iff`.
- Kernel structure and dimension (`\label{WKV99}`, `\label{NS555}`, `\label{FbarCbar=0}`,
  `\label{FCbar}`, `\label{@NVGen}`, `\label{Kgen}`, `\label{dim}`, lines 860–1050):
  `mem_omegaLKer_iff`, `reducedForceMatrix`, `existsUnique_vertLift`, `horizToVertLift`,
  `mem_omegaLKer_iff_decomp`, `omegaLKerEquiv`, `finrank_omegaLKer`,
  `finrank_omegaLKer_eq_two_mul_iff`.
- Vertical kernel intersection (`\label{basic}`, lines 1221–1239):
  `mem_vertSubspace_iff_mem_vertNullSubspace_of_mem_omegaLKer`,
  `lieBracket_mem_vertSubspace_iff_mem_vertNullSubspace`.

## Formalization notes

None for the results formalized in this module. `finrank_omegaLKer_eq_two_mul_iff` proves the exact
criterion `dim(ker Ω_L) = 2 N_0 ↔ F̄ = 0` clarifying `\label{dim}` (line 1048).
-/

public section

namespace Papers.arxiv_2006_02614

open Filter Set TauCeti ContinuousLinearMap
open scoped Topology ContDiff Manifold

/-! ### 1. Inhomogeneous linear solvability -/

section InhomogeneousLinearAlgebraic
variable {K E F : Type*} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]

/-- The right kernel `{e : E | ∀ f : F, A f e = 0}` of `A : F →ₗ[K] Module.Dual K E`. -/
def linearRightKernel (A : F →ₗ[K] Module.Dual K E) : Submodule K E := LinearMap.ker A.flip
theorem linearRightKernel_def (A : F →ₗ[K] Module.Dual K E) :
    linearRightKernel A = LinearMap.ker A.flip := by rfl
@[simp, grind =] theorem mem_linearRightKernel_iff {A : F →ₗ[K] Module.Dual K E} {e : E} :
    e ∈ linearRightKernel A ↔ ∀ f : F, A f e = 0 := by simp [linearRightKernel, LinearMap.ext_iff]

/-- Solvability of `A f = φ` in `Module.Dual K E` over a finite-dimensional space `E`: a solution
exists if and only if `φ` vanishes on `linearRightKernel A`. -/
theorem inhomogeneous_linear_solvable_iff [FiniteDimensional K E]
    (A : F →ₗ[K] Module.Dual K E) (φ : Module.Dual K E) :
    (∃ f : F, A f = φ) ↔ ∀ e ∈ linearRightKernel A, φ e = 0 := by
  have hco : linearRightKernel A = (LinearMap.range A).dualCoannihilator := by
    ext e
    simp only [mem_linearRightKernel_iff, Submodule.mem_dualCoannihilator, LinearMap.mem_range,
      forall_exists_index, forall_apply_eq_imp_iff]
  change φ ∈ LinearMap.range A ↔ _
  rw [hco]
  have hEq : (LinearMap.range A).dualCoannihilator.dualAnnihilator = LinearMap.range A :=
    Subspace.dualCoannihilator_dualAnnihilator_eq
  nth_rw 1 [← hEq]
  rw [Submodule.mem_dualAnnihilator]

end InhomogeneousLinearAlgebraic

section InhomogeneousStrongDual
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The right kernel `{e : E | ∀ f : F, A f e = 0}` of `A : F →L[ℝ] StrongDual ℝ E`. -/
noncomputable def strongDualRightKernel (A : F →L[ℝ] StrongDual ℝ E) : Submodule ℝ E :=
  LinearMap.ker A.flip.toLinearMap
theorem strongDualRightKernel_def (A : F →L[ℝ] StrongDual ℝ E) :
    strongDualRightKernel A = LinearMap.ker A.flip.toLinearMap := by rfl
@[simp, grind =] theorem mem_strongDualRightKernel_iff {A : F →L[ℝ] StrongDual ℝ E} {e : E} :
    e ∈ strongDualRightKernel A ↔ ∀ f : F, A f e = 0 := by
  simp [strongDualRightKernel, ContinuousLinearMap.ext_iff]

/-- Solvability of `A f = φ` in `StrongDual ℝ E` over a finite-dimensional real normed space `E`. -/
theorem inhomogeneous_strongDual_solvable_iff [FiniteDimensional ℝ E]
    (A : F →L[ℝ] StrongDual ℝ E) (φ : StrongDual ℝ E) :
    (∃ f : F, A f = φ) ↔ ∀ e ∈ strongDualRightKernel A, φ e = 0 := by
  let A₀ : F →ₗ[ℝ] Module.Dual ℝ E := (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap
  have heq : (∃ f : F, A f = φ) ↔ ∃ f : F, A₀ f = (φ : Module.Dual ℝ E) :=
    exists_congr fun f ↦ by simp [A₀, ContinuousLinearMap.ext_iff, LinearMap.ext_iff]
  have hker : strongDualRightKernel A = linearRightKernel A₀ := by ext e; simp [A₀]
  rw [heq, inhomogeneous_linear_solvable_iff, ← hker]; rfl

end InhomogeneousStrongDual

/-! ### 2. Lagrangian energy, Hessian, mixed derivative, and force form -/

section LagrangianCalculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem contDiffAt_linearLegendreMap_snd {L : E × E → ℝ} {u : E × E} {m n : ℕ∞ω}
    (hL : ContDiffAt ℝ n L u) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun x : E × E ↦ (linearLegendreMap L x).2) u := by
  rw [show (fun x : E × E ↦ (linearLegendreMap L x).2) =
      fun x : E × E ↦ fderiv ℝ (fun v ↦ L (x.1, v)) x.2 from funext (linearLegendreMap_snd L)]
  exact ContDiffAt.fderiv
    (hL.comp (u, u.2) ((contDiffAt_fst.comp (u, u.2) contDiffAt_fst).prodMk contDiffAt_snd))
    contDiffAt_snd hmn

/-- The energy `E(q, v) = ∂_v L(q, v)(v) - L(q, v)` of a Lagrangian `L : E × E → ℝ` on `E × E`. -/
noncomputable def lagrangianLinearEnergy (L : E × E → ℝ) (u : E × E) : ℝ :=
  (linearLegendreMap L u).2 u.2 - L u
theorem lagrangianLinearEnergy_def (L : E × E → ℝ) (u : E × E) :
    lagrangianLinearEnergy L u = (linearLegendreMap L u).2 u.2 - L u := by rfl
theorem lagrangianLinearEnergy_eq_fderiv (L : E × E → ℝ) (u : E × E) :
    lagrangianLinearEnergy L u = fderiv ℝ (fun v ↦ L (u.1, v)) u.2 u.2 - L u := by
  rw [lagrangianLinearEnergy_def, linearLegendreMap_snd]
@[simp, grind =] theorem lagrangianLinearEnergy_zero_snd (L : E × E → ℝ) (q : E) :
    lagrangianLinearEnergy L (q, 0) = -L (q, 0) := by simp [lagrangianLinearEnergy_def]
@[simp] theorem lagrangianLinearEnergy_sub_comp_fst (L : E × E → ℝ) (V : E → ℝ) (u : E × E) :
    lagrangianLinearEnergy (fun x ↦ L x - V x.1) u = lagrangianLinearEnergy L u + V u.1 := by
  simp only [lagrangianLinearEnergy_eq_fderiv, fderiv_sub_const (V u.1)]; ring

/-- Bridge identifying `lagrangianLinearEnergy` with `TauCeti.lagrangianEnergy` on
`TangentBundle 𝓘(ℝ, E) E`. -/
@[simp] theorem lagrangianEnergy_totalSpaceMk_eq_lagrangianLinearEnergy (L : E × E → ℝ)
    (u : E × E) :
    lagrangianEnergy (I := 𝓘(ℝ, E)) (fun x : TangentBundle 𝓘(ℝ, E) E ↦ L (x.proj, x.2))
        (Bundle.TotalSpace.mk' E u.1 u.2) = lagrangianLinearEnergy L u := by
  rw [lagrangianEnergy_apply, legendreMap_snd, lagrangianLinearEnergy_eq_fderiv]; simp; rfl

/-- The fibre Hessian `M(q, v) = ∂_v (∂_v L)(q, v)` of a Lagrangian `L : E × E → ℝ` at `u`. -/
noncomputable def lagrangianHessian (L : E × E → ℝ) (u : E × E) : E →L[ℝ] StrongDual ℝ E :=
  fderiv ℝ (fun v ↦ (linearLegendreMap L (u.1, v)).2) u.2
theorem lagrangianHessian_def (L : E × E → ℝ) (u : E × E) :
    lagrangianHessian L u = fderiv ℝ (fun v ↦ (linearLegendreMap L (u.1, v)).2) u.2 := by rfl
theorem lagrangianHessian_eq_fderiv (L : E × E → ℝ) (u : E × E) :
    lagrangianHessian L u = fderiv ℝ (fderiv ℝ (fun v ↦ L (u.1, v))) u.2 := by
  simp only [lagrangianHessian_def, linearLegendreMap_snd]
@[simp, grind =] theorem lagrangianHessian_zero_left (u : E × E) :
    lagrangianHessian (0 : E × E → ℝ) u = 0 := by simp [lagrangianHessian_eq_fderiv]

/-- Bridge identifying `lagrangianHessian` with `TauCeti.fiberHessian` on
`TangentBundle 𝓘(ℝ, E) E`. -/
@[simp] theorem fiberHessian_totalSpaceMk_eq_lagrangianHessian (L : E × E → ℝ) (u : E × E) :
    fiberHessian (I := 𝓘(ℝ, E)) (fun x : TangentBundle 𝓘(ℝ, E) E ↦ L (x.proj, x.2))
        (Bundle.TotalSpace.mk' E u.1 u.2) = lagrangianHessian L u := by
  rw [fiberHessian_def, lagrangianHessian_eq_fderiv]

/-- Symmetry of the fibre Hessian `lagrangianHessian L u` when `L` is `C^2` at `u`. -/
theorem lagrangianHessian_symm {L : E × E → ℝ} {u : E × E} (hL : ContDiffAt ℝ 2 L u)
    (w₁ w₂ : E) : lagrangianHessian L u w₁ w₂ = lagrangianHessian L u w₂ w₁ := by
  have hf : ContDiffAt ℝ 2 (fun v ↦ L (u.1, v)) u.2 :=
    hL.comp u.2 (contDiffAt_const.prodMk contDiffAt_id)
  simpa only [lagrangianHessian_eq_fderiv] using (hf.isSymmSndFDerivAt (by simp)).eq w₁ w₂

/-- The mixed position-velocity derivative `N(q, v) = ∂_q (∂_v L)(q, v)` of `L : E × E → ℝ`. -/
noncomputable def lagrangianMixedDeriv (L : E × E → ℝ) (u : E × E) : E →L[ℝ] StrongDual ℝ E :=
  fderiv ℝ (fun q ↦ (linearLegendreMap L (q, u.2)).2) u.1
theorem lagrangianMixedDeriv_def (L : E × E → ℝ) (u : E × E) :
    lagrangianMixedDeriv L u = fderiv ℝ (fun q ↦ (linearLegendreMap L (q, u.2)).2) u.1 := by rfl
@[simp, grind =] theorem lagrangianMixedDeriv_zero_left (u : E × E) :
    lagrangianMixedDeriv (0 : E × E → ℝ) u = 0 := by simp [lagrangianMixedDeriv_def]

/-- Joint `HasFDerivAt` of `linearLegendreMap L` at `u` when `L` is `C^2` at `u`. -/
theorem hasFDerivAt_linearLegendreMap {L : E × E → ℝ} {u : E × E} (hL : ContDiffAt ℝ 2 L u) :
    HasFDerivAt (linearLegendreMap L)
      ((ContinuousLinearMap.fst ℝ E E).prod
        ((lagrangianMixedDeriv L u).comp (ContinuousLinearMap.fst ℝ E E) +
          (lagrangianHessian L u).comp (ContinuousLinearMap.snd ℝ E E))) u := by
  have hp_diff : DifferentiableAt ℝ (fun x : E × E ↦ (linearLegendreMap L x).2) u :=
    (contDiffAt_linearLegendreMap_snd hL (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hp : HasFDerivAt (fun x : E × E ↦ (linearLegendreMap L x).2)
      ((lagrangianMixedDeriv L u).comp (ContinuousLinearMap.fst ℝ E E) +
        (lagrangianHessian L u).comp (ContinuousLinearMap.snd ℝ E E)) u := by
    refine hp_diff.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
    simpa only [lagrangianMixedDeriv_def, lagrangianHessian_def, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd'] using
      fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right (a := u.1) (b := u.2) hp_diff δ
  rw [show linearLegendreMap L = fun x : E × E ↦ (x.1, (linearLegendreMap L x).2) from
    funext fun x ↦ Prod.ext (linearLegendreMap_fst L x) rfl]
  exact hasFDerivAt_fst.prodMk hp

/-- Joint Fréchet derivative of `linearLegendreMap L` evaluated on `(δq, δv)`. -/
theorem fderiv_linearLegendreMap_apply {L : E × E → ℝ} {u : E × E} (hL : ContDiffAt ℝ 2 L u)
    (δq δv : E) :
    fderiv ℝ (linearLegendreMap L) u (δq, δv) =
      (δq, lagrangianMixedDeriv L u δq + lagrangianHessian L u δv) := by
  rw [(hasFDerivAt_linearLegendreMap hL).fderiv]; rfl

/-- Skew-symmetric force bilinear form `F(q, v)` defined by
`lagrangianForceBilin L u w₁ w₂ = lagrangianMixedDeriv L u w₂ w₁ - lagrangianMixedDeriv L u w₁ w₂`.
-/
noncomputable def lagrangianForceBilin (L : E × E → ℝ) (u : E × E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (lagrangianMixedDeriv L u).flip - lagrangianMixedDeriv L u
theorem lagrangianForceBilin_def (L : E × E → ℝ) (u : E × E) :
    lagrangianForceBilin L u = (lagrangianMixedDeriv L u).flip - lagrangianMixedDeriv L u := by rfl
@[simp, grind =] theorem lagrangianForceBilin_apply (L : E × E → ℝ) (u : E × E) (w₁ w₂ : E) :
    lagrangianForceBilin L u w₁ w₂ =
      lagrangianMixedDeriv L u w₂ w₁ - lagrangianMixedDeriv L u w₁ w₂ := by rfl
/-- Self-annihilation of `lagrangianForceBilin`. -/
theorem lagrangianForceBilin_self (L : E × E → ℝ) (u : E × E) (w : E) :
    lagrangianForceBilin L u w w = 0 := by simp
/-- Skew-symmetry of `lagrangianForceBilin`. -/
theorem lagrangianForceBilin_swap (L : E × E → ℝ) (u : E × E) (w₁ w₂ : E) :
    lagrangianForceBilin L u w₁ w₂ = -lagrangianForceBilin L u w₂ w₁ := by
  simp only [lagrangianForceBilin_apply, neg_sub]

/-- Continuous-dual force operator satisfying
`(lagrangianForceForm L u w₂) w₁ = lagrangianForceBilin L u w₁ w₂`. -/
noncomputable def lagrangianForceForm (L : E × E → ℝ) (u : E × E) : E →L[ℝ] StrongDual ℝ E :=
  (lagrangianForceBilin L u).flip
theorem lagrangianForceForm_def (L : E × E → ℝ) (u : E × E) :
    lagrangianForceForm L u = (lagrangianForceBilin L u).flip := by rfl
@[simp, grind =] theorem lagrangianForceForm_apply (L : E × E → ℝ) (u : E × E) (w₂ w₁ : E) :
    lagrangianForceForm L u w₂ w₁ = lagrangianForceBilin L u w₁ w₂ := by rfl

/-- Position partial derivative of `lagrangianLinearEnergy` when `L` is `C^2` at `u`. -/
theorem fderiv_lagrangianLinearEnergy_fst_apply {L : E × E → ℝ} {u : E × E}
    (hL : ContDiffAt ℝ 2 L u) (w : E) :
    fderiv ℝ (fun q ↦ lagrangianLinearEnergy L (q, u.2)) u.1 w =
      lagrangianMixedDeriv L u w u.2 - fderiv ℝ (fun q ↦ L (q, u.2)) u.1 w := by
  have hp_diff : DifferentiableAt ℝ (fun q ↦ (linearLegendreMap L (q, u.2)).2) u.1 :=
    ((contDiffAt_linearLegendreMap_snd hL (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt_slice_fst.differentiableAt
  have hLq_diff : DifferentiableAt ℝ (fun q ↦ L (q, u.2)) u.1 :=
    (hL.differentiableAt two_ne_zero).hasFDerivAt_slice_fst.differentiableAt
  have hsub : HasFDerivAt (fun q ↦ lagrangianLinearEnergy L (q, u.2))
      ((ContinuousLinearMap.apply ℝ ℝ u.2).comp (lagrangianMixedDeriv L u) -
        fderiv ℝ (fun q ↦ L (q, u.2)) u.1) u.1 :=
    ((ContinuousLinearMap.apply ℝ ℝ u.2).hasFDerivAt.comp u.1 hp_diff.hasFDerivAt).sub
      hLq_diff.hasFDerivAt
  rw [hsub.fderiv]; rfl

/-- Euler–Lagrange force identity `∂_q E · w + F(w, v) = N(v, w) - ∂_q L · w`. -/
theorem energy_posDeriv_add_force_eq {L : E × E → ℝ} {u : E × E}
    (hL : ContDiffAt ℝ 2 L u) (w : E) :
    fderiv ℝ (fun q ↦ lagrangianLinearEnergy L (q, u.2)) u.1 w +
        lagrangianForceBilin L u w u.2 =
      lagrangianMixedDeriv L u u.2 w - fderiv ℝ (fun q ↦ L (q, u.2)) u.1 w := by
  rw [fderiv_lagrangianLinearEnergy_fst_apply hL w, lagrangianForceBilin_apply]; ring

/-- Joint Fréchet derivative of `lagrangianLinearEnergy L` evaluated on `(δq, δv)`. -/
theorem fderiv_lagrangianLinearEnergy_apply {L : E × E → ℝ} {u : E × E}
    (hL : ContDiffAt ℝ 2 L u) (δq δv : E) :
    fderiv ℝ (lagrangianLinearEnergy L) u (δq, δv) =
      fderiv ℝ (fun q ↦ lagrangianLinearEnergy L (q, u.2)) u.1 δq +
        lagrangianHessian L u δv u.2 := by
  have hdL : DifferentiableAt ℝ L u := hL.differentiableAt two_ne_zero
  have hraw : HasFDerivAt (lagrangianLinearEnergy L) _ u :=
    (((hasFDerivAt_linearLegendreMap hL).snd).clm_apply hasFDerivAt_snd).sub hdL.hasFDerivAt
  have hsplit := fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right (a := u.1) (b := u.2)
    hdL (δq, δv)
  have hpv : fderiv ℝ (fun v ↦ L (u.1, v)) u.2 = (linearLegendreMap L u).2 :=
    (linearLegendreMap_snd L u).symm
  rw [hraw.fderiv]
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    hsplit, hpv, fderiv_lagrangianLinearEnergy_fst_apply hL δq]
  ring

/-- Every vertical Hessian-null vector `(0, g)` with `g ∈ ker (lagrangianHessian L u)` annihilates
`fderiv ℝ (lagrangianLinearEnergy L) u`. -/
theorem fderiv_lagrangianLinearEnergy_vertNull {L : E × E → ℝ} {u : E × E}
    (hL : ContDiffAt ℝ 2 L u) {g : E}
    (hg : g ∈ LinearMap.ker (lagrangianHessian L u).toLinearMap) :
    fderiv ℝ (lagrangianLinearEnergy L) u (0, g) = 0 := by
  have hg0 : lagrangianHessian L u g = 0 := LinearMap.mem_ker.mp hg
  rw [fderiv_lagrangianLinearEnergy_apply hL, map_zero, zero_add, hg0, zero_apply]

end LagrangianCalculus

/-! ### 3. Horizontal/vertical splitting, Cartan forms, and musical lowering maps -/

section SecondOrderVectorField
variable {E : Type*}

/-- A vector field `X : E × E → E × E` is second-order on `U` when `(X u).1 = u.2` for `u ∈ U`. -/
def IsSecondOrderVectorFieldOn (U : Set (E × E)) (X : E × E → E × E) : Prop :=
  ∀ u ∈ U, (X u).1 = u.2
theorem isSecondOrderVectorFieldOn_def (U : Set (E × E)) (X : E × E → E × E) :
    IsSecondOrderVectorFieldOn U X = ∀ u ∈ U, (X u).1 = u.2 := by rfl
@[simp, grind =] theorem isSecondOrderVectorFieldOn_iff {U : Set (E × E)} {X : E × E → E × E} :
    IsSecondOrderVectorFieldOn U X ↔ ∀ u ∈ U, (X u).1 = u.2 := Iff.rfl

end SecondOrderVectorField

section HorizVertProjections
variable {E : Type*} [Zero E]

/-- Horizontal projection `(q, v) ↦ (q, 0)` on `E × E`. -/
def horizProj (X : E × E) : E × E := (X.1, 0)
theorem horizProj_def (X : E × E) : horizProj X = (X.1, 0) := by rfl
@[simp, grind =] theorem horizProj_fst (X : E × E) : (horizProj X).1 = X.1 := by rfl
@[simp, grind =] theorem horizProj_snd (X : E × E) : (horizProj X).2 = 0 := by rfl

/-- Vertical projection `(q, v) ↦ (0, v)` on `E × E`. -/
def vertProj (X : E × E) : E × E := (0, X.2)
theorem vertProj_def (X : E × E) : vertProj X = (0, X.2) := by rfl
@[simp, grind =] theorem vertProj_fst (X : E × E) : (vertProj X).1 = 0 := by rfl
@[simp, grind =] theorem vertProj_snd (X : E × E) : (vertProj X).2 = X.2 := by rfl

end HorizVertProjections

section HorizVertProjAdd
variable {E : Type*} [AddZeroClass E]

@[simp] theorem horizProj_add_vertProj (X : E × E) : horizProj X + vertProj X = X := by ext <;> simp

end HorizVertProjAdd

section HorizVertSubspaces
variable (E : Type*) [AddCommGroup E] [Module ℝ E]

/-- Horizontal tangent subspace `E × {0}` of `E × E`. -/
def horizSubspace : Submodule ℝ (E × E) := LinearMap.range (LinearMap.inl ℝ E E)
theorem horizSubspace_def : horizSubspace E = LinearMap.range (LinearMap.inl ℝ E E) := by rfl

/-- Vertical tangent subspace `{0} × E` of `E × E`. -/
def vertSubspace : Submodule ℝ (E × E) := LinearMap.range (LinearMap.inr ℝ E E)
theorem vertSubspace_def : vertSubspace E = LinearMap.range (LinearMap.inr ℝ E E) := by rfl

variable {E}
@[simp, grind =] theorem mem_horizSubspace_iff {X : E × E} : X ∈ horizSubspace E ↔ X.2 = 0 := by
  simp [horizSubspace, LinearMap.range_inl]
@[simp, grind =] theorem mem_vertSubspace_iff {X : E × E} : X ∈ vertSubspace E ↔ X.1 = 0 := by
  simp [vertSubspace, LinearMap.range_inr]

/-- Direct-sum complement decomposition `E × E = horizSubspace E ⊕ vertSubspace E`. -/
theorem isCompl_horizSubspace_vertSubspace : IsCompl (horizSubspace E) (vertSubspace E) := by
  refine IsCompl.of_eq (by ext X; simp [Prod.ext_iff, and_comm]) ?_
  ext X; simp only [Submodule.mem_top, iff_true]
  rw [← horizProj_add_vertProj X]
  exact Submodule.add_mem_sup (by simp) (by simp)

end HorizVertSubspaces

section DualAndForms
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Horizontal continuous 1-form subspace `{α : StrongDual ℝ (E × E) | ∀ v, α (0, v) = 0}`. -/
noncomputable def horizDualSubspace : Submodule ℝ (StrongDual ℝ (E × E)) :=
  LinearMap.ker ((ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip
    (ContinuousLinearMap.inr ℝ E E)).toLinearMap
theorem horizDualSubspace_def :
    horizDualSubspace E = LinearMap.ker ((ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip
      (ContinuousLinearMap.inr ℝ E E)).toLinearMap := by rfl

/-- Vertical continuous 1-form subspace `{α : StrongDual ℝ (E × E) | ∀ q, α (q, 0) = 0}`. -/
noncomputable def vertDualSubspace : Submodule ℝ (StrongDual ℝ (E × E)) :=
  LinearMap.ker ((ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip
    (ContinuousLinearMap.inl ℝ E E)).toLinearMap
theorem vertDualSubspace_def :
    vertDualSubspace E = LinearMap.ker ((ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip
      (ContinuousLinearMap.inl ℝ E E)).toLinearMap := by rfl

variable {E}
@[simp, grind =] theorem mem_horizDualSubspace_iff {α : StrongDual ℝ (E × E)} :
    α ∈ horizDualSubspace E ↔ ∀ v : E, α (0, v) = 0 := by
  simp [horizDualSubspace, ContinuousLinearMap.ext_iff]
@[simp, grind =] theorem mem_vertDualSubspace_iff {α : StrongDual ℝ (E × E)} :
    α ∈ vertDualSubspace E ↔ ∀ q : E, α (q, 0) = 0 := by
  simp [vertDualSubspace, ContinuousLinearMap.ext_iff]

/-- Direct-sum complement decomposition of `StrongDual ℝ (E × E)` into horizontal and vertical
1-forms. -/
theorem isCompl_horizDualSubspace_vertDualSubspace :
    IsCompl (horizDualSubspace E) (vertDualSubspace E) := by
  refine IsCompl.of_eq ?_ ?_
  · ext α; simp only [Submodule.mem_inf, mem_horizDualSubspace_iff, mem_vertDualSubspace_iff,
      Submodule.mem_bot]
    refine ⟨fun ⟨hh, hv⟩ ↦ ContinuousLinearMap.ext fun ⟨q, v⟩ ↦ ?_, fun h ↦ by simp [h]⟩
    rw [zero_apply, show (q, v) = (q, (0 : E)) + ((0 : E), v) by ext <;> simp, map_add, hv q, hh v,
      add_zero]
  · ext α; simp only [Submodule.mem_top, iff_true]
    let αq := (α.comp (ContinuousLinearMap.inl ℝ E E)).comp (ContinuousLinearMap.fst ℝ E E)
    let αv := (α.comp (ContinuousLinearMap.inr ℝ E E)).comp (ContinuousLinearMap.snd ℝ E E)
    have hsum : αq + αv = α := ContinuousLinearMap.ext fun ⟨q, v⟩ ↦ by
      change α (q, 0) + α (0, v) = α (q, v); rw [← map_add]; congr 1; ext <;> simp
    exact hsum ▸ Submodule.add_mem_sup (mem_horizDualSubspace_iff.mpr fun _ ↦ map_zero α)
      (mem_vertDualSubspace_iff.mpr fun _ ↦ map_zero α)

private noncomputable def oneFormEquiv :
    StrongDual ℝ (E × E) ≃L[ℝ] ((E × E) [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E × E) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv
@[simp] private theorem oneFormEquiv_apply (α : StrongDual ℝ (E × E)) (v : Fin 1 → E × E) :
    oneFormEquiv α v = α (v 0) := by simp [oneFormEquiv]
private noncomputable def horizOneFormCLM :
    StrongDual ℝ E →L[ℝ] ((E × E) [⋀^Fin 1]→L[ℝ] ℝ) :=
  (oneFormEquiv (E := E)).toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ (E × E) E ℝ).flip (ContinuousLinearMap.fst ℝ E E))
private noncomputable def pullBilinCLM (T : E →L[ℝ] StrongDual ℝ E)
    (p₁ p₂ : (E × E) →L[ℝ] E) : (E × E) →L[ℝ] StrongDual ℝ (E × E) :=
  ((ContinuousLinearMap.compL ℝ (E × E) E ℝ).flip p₂).comp (T.comp p₁)
private noncomputable def twoFormFlatCLM :
    ((E × E) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ((E × E) →L[ℝ] StrongDual ℝ (E × E)) :=
  ((ContinuousLinearMap.compL ℝ (E × E) ((E × E) [⋀^Fin 1]→L[ℝ] ℝ) (StrongDual ℝ (E × E)))
    (oneFormEquiv (E := E)).symm.toContinuousLinearMap).comp
    ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap
@[simp] private theorem twoFormFlatCLM_apply (η : (E × E) [⋀^Fin 2]→L[ℝ] ℝ) (X Y : E × E) :
    twoFormFlatCLM η X Y = η ![X, Y] := by
  change (η.curryLeft X) (fun _ : Fin 1 ↦ Y) = η ![X, Y]
  rw [ContinuousAlternatingMap.curryLeft_apply_apply]; congr 1; funext i; fin_cases i <;> rfl

/-- The Cartan 1-form `θ_L` on `E × E`, sending `![X]` to `(linearLegendreMap L u).2 X.1`. -/
noncomputable def lagrangianTheta (L : E × E → ℝ) (u : E × E) : (E × E) [⋀^Fin 1]→L[ℝ] ℝ :=
  horizOneFormCLM (linearLegendreMap L u).2
theorem lagrangianTheta_def (L : E × E → ℝ) (u : E × E) :
    lagrangianTheta L u =
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E × E) (F := ℝ) (0 : Fin 1))
        ((linearLegendreMap L u).2.comp (ContinuousLinearMap.fst ℝ E E)) := by rfl
@[simp, grind =] theorem lagrangianTheta_apply (L : E × E → ℝ) (u : E × E) (v : Fin 1 → E × E) :
    lagrangianTheta L u v = (linearLegendreMap L u).2 (v 0).1 := by rw [lagrangianTheta_def]; simp

private theorem contDiffAt_lagrangianTheta {L : E × E → ℝ} {u : E × E} {m n : ℕ∞ω}
    (hL : ContDiffAt ℝ n L u) (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (lagrangianTheta L) u :=
  (horizOneFormCLM (E := E)).contDiff.contDiffAt.comp u (contDiffAt_linearLegendreMap_snd hL hmn)

/-- Bridge identifying `lagrangianTheta L u` with the pullback of `cotangentLiouvilleForm` along
`linearLegendreMap L` when `L` is `C^2` at `u`. -/
theorem lagrangianTheta_eq_pullback_liouville {L : E × E → ℝ} {u : E × E}
    (hL : ContDiffAt ℝ 2 L u) :
    lagrangianTheta L u =
      (cotangentLiouvilleForm (linearLegendreMap L u)).compContinuousLinearMap
        (fderiv ℝ (linearLegendreMap L) u) := by
  ext v
  simp only [lagrangianTheta_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    cotangentLiouvilleForm_apply, Function.comp_apply]
  rw [← Prod.eta (v 0), fderiv_linearLegendreMap_apply hL]

/-- The Lagrange 2-form `Ω_L = -dθ_L` on `E × E`. -/
noncomputable def lagrangianOmega (L : E × E → ℝ) (u : E × E) : (E × E) [⋀^Fin 2]→L[ℝ] ℝ :=
  -extDeriv (lagrangianTheta L) u
theorem lagrangianOmega_def (L : E × E → ℝ) (u : E × E) :
    lagrangianOmega L u = -extDeriv (lagrangianTheta L) u := by rfl

/-- Musical lowering map `Ω_F^♭` sending `X` to `Y ↦ lagrangianForceBilin L u X.1 Y.1`. -/
noncomputable def omegaFFlat (L : E × E → ℝ) (u : E × E) : (E × E) →L[ℝ] StrongDual ℝ (E × E) :=
  pullBilinCLM (lagrangianForceBilin L u)
    (ContinuousLinearMap.fst ℝ E E) (ContinuousLinearMap.fst ℝ E E)
theorem omegaFFlat_def (L : E × E → ℝ) (u : E × E) :
    omegaFFlat L u =
      ((ContinuousLinearMap.compL ℝ (E × E) E ℝ).flip (ContinuousLinearMap.fst ℝ E E)).comp
        ((lagrangianForceBilin L u).comp (ContinuousLinearMap.fst ℝ E E)) := by rfl
@[simp, grind =] theorem omegaFFlat_apply (L : E × E → ℝ) (u X Y : E × E) :
    omegaFFlat L u X Y = lagrangianForceBilin L u X.1 Y.1 := by rfl

/-- Horizontal component `Ω_M^{q♭}` sending `X` to `Y ↦ -lagrangianHessian L u X.2 Y.1`. -/
noncomputable def omegaMqFlat (L : E × E → ℝ) (u : E × E) : (E × E) →L[ℝ] StrongDual ℝ (E × E) :=
  pullBilinCLM (-lagrangianHessian L u)
    (ContinuousLinearMap.snd ℝ E E) (ContinuousLinearMap.fst ℝ E E)
theorem omegaMqFlat_def (L : E × E → ℝ) (u : E × E) :
    omegaMqFlat L u =
      ((ContinuousLinearMap.compL ℝ (E × E) E ℝ).flip (ContinuousLinearMap.fst ℝ E E)).comp
        ((-lagrangianHessian L u).comp (ContinuousLinearMap.snd ℝ E E)) := by rfl
@[simp, grind =] theorem omegaMqFlat_apply (L : E × E → ℝ) (u X Y : E × E) :
    omegaMqFlat L u X Y = -lagrangianHessian L u X.2 Y.1 := by rfl

/-- Vertical component `Ω_M^{v♭}` sending `X` to `Y ↦ lagrangianHessian L u X.1 Y.2`. -/
noncomputable def omegaMvFlat (L : E × E → ℝ) (u : E × E) : (E × E) →L[ℝ] StrongDual ℝ (E × E) :=
  pullBilinCLM (lagrangianHessian L u)
    (ContinuousLinearMap.fst ℝ E E) (ContinuousLinearMap.snd ℝ E E)
theorem omegaMvFlat_def (L : E × E → ℝ) (u : E × E) :
    omegaMvFlat L u =
      ((ContinuousLinearMap.compL ℝ (E × E) E ℝ).flip (ContinuousLinearMap.snd ℝ E E)).comp
        ((lagrangianHessian L u).comp (ContinuousLinearMap.fst ℝ E E)) := by rfl
@[simp, grind =] theorem omegaMvFlat_apply (L : E × E → ℝ) (u X Y : E × E) :
    omegaMvFlat L u X Y = lagrangianHessian L u X.1 Y.2 := by rfl

/-- The horizontal force 2-form `Ω_F(u)(![X, Y]) = lagrangianForceBilin L u X.1 Y.1`. -/
noncomputable def lagrangianOmegaF (L : E × E → ℝ) (u : E × E) : (E × E) [⋀^Fin 2]→L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ContinuousAlternatingMap.alternatizeUncurryFin
    ((oneFormEquiv (E := E)).toContinuousLinearMap.comp (omegaFFlat L u))
theorem lagrangianOmegaF_def (L : E × E → ℝ) (u : E × E) :
    lagrangianOmegaF L u = (1 / 2 : ℝ) • ContinuousAlternatingMap.alternatizeUncurryFin
      ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E × E) (F := ℝ)
        (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp (omegaFFlat L u)) := by rfl
@[simp, grind =] theorem lagrangianOmegaF_apply (L : E × E → ℝ) (u X Y : E × E) :
    lagrangianOmegaF L u ![X, Y] = lagrangianForceBilin L u X.1 Y.1 := by
  unfold lagrangianOmegaF
  have hr0 : Fin.removeNth (0 : Fin 2) ![X, Y] 0 = Y := rfl
  have hr1 : Fin.removeNth (1 : Fin 2) ![X, Y] 0 = X := rfl
  rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Fin.sum_univ_two]
  simp only [Fin.isValue, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, oneFormEquiv_apply, hr0, hr1, omegaFFlat_apply,
    lagrangianForceBilin_apply, smul_eq_mul]
  ring

/-- The mixed Hessian 2-form
`Ω_M(u)(![X, Y]) = lagrangianHessian L u Y.2 X.1 - lagrangianHessian L u X.2 Y.1`. -/
noncomputable def lagrangianOmegaM (L : E × E → ℝ) (u : E × E) : (E × E) [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((oneFormEquiv (E := E)).toContinuousLinearMap.comp (omegaMqFlat L u))
theorem lagrangianOmegaM_def (L : E × E → ℝ) (u : E × E) :
    lagrangianOmegaM L u = ContinuousAlternatingMap.alternatizeUncurryFin
      ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E × E) (F := ℝ)
        (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp (omegaMqFlat L u)) := by
  rfl
@[simp, grind =] theorem lagrangianOmegaM_apply (L : E × E → ℝ) (u X Y : E × E) :
    lagrangianOmegaM L u ![X, Y] =
      lagrangianHessian L u Y.2 X.1 - lagrangianHessian L u X.2 Y.1 := by
  unfold lagrangianOmegaM
  have hr0 : Fin.removeNth (0 : Fin 2) ![X, Y] 0 = Y := rfl
  have hr1 : Fin.removeNth (1 : Fin 2) ![X, Y] 0 = X := rfl
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, oneFormEquiv_apply, hr0, hr1, omegaMqFlat_apply]
  ring

/-- Evaluation formula for `lagrangianOmega L u ![X, Y]` when `L` is `C^2` at `u`. -/
theorem lagrangianOmega_apply {L : E × E → ℝ} {u : E × E} (hL : ContDiffAt ℝ 2 L u)
    (X Y : E × E) :
    lagrangianOmega L u ![X, Y] =
      lagrangianForceBilin L u X.1 Y.1 +
        (lagrangianHessian L u Y.2 X.1 - lagrangianHessian L u X.2 Y.1) := by
  have hθ_diff : DifferentiableAt ℝ (lagrangianTheta L) u :=
    (contDiffAt_lagrangianTheta hL (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hval (Z : E × E) : HasFDerivAt (fun x : E × E ↦ lagrangianTheta L x ![Z])
      ((ContinuousLinearMap.apply ℝ ℝ Z.1).comp
        ((lagrangianMixedDeriv L u).comp (ContinuousLinearMap.fst ℝ E E) +
          (lagrangianHessian L u).comp (ContinuousLinearMap.snd ℝ E E))) u := by
    rw [show (fun x : E × E ↦ lagrangianTheta L x ![Z]) =
      fun x : E × E ↦ (linearLegendreMap L x).2 Z.1 from funext fun x ↦ lagrangianTheta_apply L x _]
    exact (ContinuousLinearMap.apply ℝ ℝ Z.1).hasFDerivAt.comp u
      (hasFDerivAt_linearLegendreMap hL).snd
  have hrem0 : Fin.removeNth (0 : Fin 2) ![X, Y] = ![Y] := funext fun i ↦ by fin_cases i; rfl
  have hrem1 : Fin.removeNth (1 : Fin 2) ![X, Y] = ![X] := funext fun i ↦ by fin_cases i; rfl
  rw [lagrangianOmega_def, ContinuousAlternatingMap.neg_apply, extDeriv_apply hθ_diff,
    Fin.sum_univ_two]
  simp only [Fin.isValue, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hrem0, hrem1,
    (hval Y).fderiv, (hval X).fderiv, ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.apply_apply,
    lagrangianForceBilin_apply]
  ring

/-- Decomposition `Ω_L = Ω_F + Ω_M` of alternating 2-forms when `L` is `C^2` at `u`. -/
theorem lagrangianOmega_eq_add {L : E × E → ℝ} {u : E × E} (hL : ContDiffAt ℝ 2 L u) :
    lagrangianOmega L u = lagrangianOmegaF L u + lagrangianOmegaM L u := by
  ext v
  rw [show v = ![v 0, v 1] from funext fun i ↦ by fin_cases i <;> rfl,
    ContinuousAlternatingMap.add_apply, lagrangianOmega_apply hL, lagrangianOmegaF_apply,
    lagrangianOmegaM_apply]

/-- Horizontal projection formula `Ω_F(u)(![X, Y]) = Ω_L(u)(![horizProj X, horizProj Y])` when `L`
is `C^2` at `u`. -/
theorem lagrangianOmegaF_eq_horizProj {L : E × E → ℝ} {u : E × E} (hL : ContDiffAt ℝ 2 L u)
    (X Y : E × E) :
    lagrangianOmegaF L u ![X, Y] = lagrangianOmega L u ![horizProj X, horizProj Y] := by
  rw [lagrangianOmega_apply hL, lagrangianOmegaF_apply]; simp

/-- Pullback identity `Ω_L(u)(![X, Y]) = ω_can(d(FL)_u X, d(FL)_u Y)` when `L` is `C^2` at `u`. -/
theorem lagrangianOmega_eq_pullback_symplectic {L : E × E → ℝ} {u : E × E}
    (hL : ContDiffAt ℝ 2 L u) (X Y : E × E) :
    lagrangianOmega L u ![X, Y] =
      strongDualCotangentSymplecticForm
        (fderiv ℝ (linearLegendreMap L) u X) (fderiv ℝ (linearLegendreMap L) u Y) := by
  rcases X with ⟨Xq, Xv⟩; rcases Y with ⟨Yq, Yv⟩
  rw [lagrangianOmega_apply hL, fderiv_linearLegendreMap_apply hL,
    fderiv_linearLegendreMap_apply hL, strongDualCotangentSymplecticForm_apply]
  simp only [add_apply, lagrangianForceBilin_apply]; ring

/-- Closedness `dΩ_L = 0` at `u` when `L` is `C^3` at `u`. -/
theorem extDeriv_lagrangianOmega_eq_zero {L : E × E → ℝ} {u : E × E}
    (hL : ContDiffAt ℝ 3 L u) : extDeriv (lagrangianOmega L) u = 0 := by
  have hθ : ContDiffAt ℝ 2 (lagrangianTheta L) u := contDiffAt_lagrangianTheta hL (by norm_num)
  rw [show lagrangianOmega L = (-1 : ℝ) • extDeriv (lagrangianTheta L) by
    ext x v; simp [lagrangianOmega_def], extDeriv_smul, extDeriv_extDeriv_apply hθ (by simp),
    smul_zero]

/-- Musical lowering map `Ω_L^♭ : E × E →L[ℝ] StrongDual ℝ (E × E)` sending `X` to `Y ↦ Ω_L(X, Y)`.
-/
noncomputable def omegaLFlat (L : E × E → ℝ) (u : E × E) : (E × E) →L[ℝ] StrongDual ℝ (E × E) :=
  twoFormFlatCLM (lagrangianOmega L u)
theorem omegaLFlat_def (L : E × E → ℝ) (u : E × E) :
    omegaLFlat L u = ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E × E) (F := ℝ)
      (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
        (lagrangianOmega L u).curryLeft := by rfl
@[simp, grind =] theorem omegaLFlat_apply (L : E × E → ℝ) (u X Y : E × E) :
    omegaLFlat L u X Y = lagrangianOmega L u ![X, Y] :=
  twoFormFlatCLM_apply (lagrangianOmega L u) _ _

/-- Musical lowering map `Ω_M^♭` sending `X` to `Y ↦ lagrangianOmegaM L u ![X, Y]`. -/
noncomputable def omegaMFlat (L : E × E → ℝ) (u : E × E) : (E × E) →L[ℝ] StrongDual ℝ (E × E) :=
  twoFormFlatCLM (lagrangianOmegaM L u)
theorem omegaMFlat_def (L : E × E → ℝ) (u : E × E) :
    omegaMFlat L u = ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E × E) (F := ℝ)
      (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
        (lagrangianOmegaM L u).curryLeft := by rfl
@[simp, grind =] theorem omegaMFlat_apply (L : E × E → ℝ) (u X Y : E × E) :
    omegaMFlat L u X Y = lagrangianHessian L u Y.2 X.1 - lagrangianHessian L u X.2 Y.1 := by
  change twoFormFlatCLM (lagrangianOmegaM L u) X Y = _
  rw [twoFormFlatCLM_apply, lagrangianOmegaM_apply]

/-- Splitting `Ω_L^♭ = Ω_F^♭ + Ω_M^♭` when `L` is `C^2` at `u`. -/
theorem omegaLFlat_eq_add {L : E × E → ℝ} {u : E × E} (hL : ContDiffAt ℝ 2 L u) :
    omegaLFlat L u = omegaFFlat L u + omegaMFlat L u :=
  ContinuousLinearMap.ext fun X ↦ ContinuousLinearMap.ext fun Y ↦ by
    simp [lagrangianOmega_apply hL]

/-- Splitting `Ω_M^♭ = Ω_M^{q♭} + Ω_M^{v♭}` when `L` is `C^2` at `u`. -/
theorem omegaMFlat_eq_add {L : E × E → ℝ} {u : E × E} (hL : ContDiffAt ℝ 2 L u) :
    omegaMFlat L u = omegaMqFlat L u + omegaMvFlat L u :=
  ContinuousLinearMap.ext fun X ↦ ContinuousLinearMap.ext fun Y ↦ by
    simp only [omegaMFlat_apply, add_apply, omegaMqFlat_apply, omegaMvFlat_apply,
      lagrangianHessian_symm hL Y.2 X.1]
    ring

/-- Range inclusion `range (omegaFFlat L u) ≤ horizDualSubspace E`. -/
theorem range_omegaFFlat_le_horizDualSubspace (L : E × E → ℝ) (u : E × E) :
    LinearMap.range (omegaFFlat L u).toLinearMap ≤ horizDualSubspace E := by rintro _ ⟨_, rfl⟩; simp

/-- Range inclusion `range (omegaMqFlat L u) ≤ horizDualSubspace E`. -/
theorem range_omegaMqFlat_le_horizDualSubspace (L : E × E → ℝ) (u : E × E) :
    LinearMap.range (omegaMqFlat L u).toLinearMap ≤ horizDualSubspace E := by
  rintro _ ⟨_, rfl⟩; simp

/-- Range inclusion `range (omegaMvFlat L u) ≤ vertDualSubspace E`. -/
theorem range_omegaMvFlat_le_vertDualSubspace (L : E × E → ℝ) (u : E × E) :
    LinearMap.range (omegaMvFlat L u).toLinearMap ≤ vertDualSubspace E := by rintro _ ⟨_, rfl⟩; simp

end DualAndForms

/-! ### 4. Null subspaces, reduced force form, and kernel decomposition -/

section NullSubspaces
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Kernel `ker M(u)` of the fibre Hessian `lagrangianHessian L u`. -/
noncomputable def hessianKer (L : E × E → ℝ) (u : E × E) : Submodule ℝ E :=
  LinearMap.ker (lagrangianHessian L u).toLinearMap
theorem hessianKer_def (L : E × E → ℝ) (u : E × E) :
    hessianKer L u = LinearMap.ker (lagrangianHessian L u).toLinearMap := by rfl
@[simp, grind =] theorem mem_hessianKer_iff {L : E × E → ℝ} {u : E × E} {z : E} :
    z ∈ hessianKer L u ↔ lagrangianHessian L u z = 0 := LinearMap.mem_ker
private theorem mem_hessianKer_iff_forall {L : E × E → ℝ} {u : E × E} {z : E} :
    z ∈ hessianKer L u ↔ ∀ w : E, lagrangianHessian L u z w = 0 := by
  simp [ContinuousLinearMap.ext_iff]

/-- Horizontal Hessian-null subspace `C(u) = hessianKer L u × {0}` of `E × E`. -/
noncomputable def horizNullSubspace (L : E × E → ℝ) (u : E × E) : Submodule ℝ (E × E) :=
  (hessianKer L u).prod ⊥
theorem horizNullSubspace_def (L : E × E → ℝ) (u : E × E) :
    horizNullSubspace L u = (hessianKer L u).prod ⊥ := by rfl
@[simp, grind =] theorem mem_horizNullSubspace_iff {L : E × E → ℝ} {u X : E × E} :
    X ∈ horizNullSubspace L u ↔ X.1 ∈ hessianKer L u ∧ X.2 = 0 := by simp [horizNullSubspace]

/-- Vertical Hessian-null subspace `G(u) = {0} × hessianKer L u` of `E × E`. -/
noncomputable def vertNullSubspace (L : E × E → ℝ) (u : E × E) : Submodule ℝ (E × E) :=
  (⊥ : Submodule ℝ E).prod (hessianKer L u)
theorem vertNullSubspace_def (L : E × E → ℝ) (u : E × E) :
    vertNullSubspace L u = (⊥ : Submodule ℝ E).prod (hessianKer L u) := by rfl
@[simp, grind =] theorem mem_vertNullSubspace_iff {L : E × E → ℝ} {u X : E × E} :
    X ∈ vertNullSubspace L u ↔ X.1 = 0 ∧ X.2 ∈ hessianKer L u := by simp [vertNullSubspace]

/-- Characterization `C(u) = horizSubspace E ⊓ ker (omegaMFlat L u)` when `L` is `C^2` at `u`. -/
theorem horizNullSubspace_eq_horizSubspace_inf_ker_omegaMFlat {L : E × E → ℝ} {u : E × E}
    (hL : ContDiffAt ℝ 2 L u) :
    horizNullSubspace L u = horizSubspace E ⊓ LinearMap.ker (omegaMFlat L u).toLinearMap := by
  ext ⟨q, v⟩
  simp only [mem_horizNullSubspace_iff, Submodule.mem_inf, mem_horizSubspace_iff, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.ext_iff, omegaMFlat_apply, zero_apply,
    Prod.forall, mem_hessianKer_iff_forall]
  exact ⟨fun ⟨hq, hv⟩ ↦ ⟨hv, fun _ y₂ ↦ by
      rw [hv, map_zero, zero_apply, sub_zero, lagrangianHessian_symm hL y₂ q, hq y₂]⟩,
    fun ⟨hv, hω⟩ ↦ ⟨fun w ↦ by simpa [hv, lagrangianHessian_symm hL w q] using hω 0 w, hv⟩⟩

/-- Characterization `G(u) = vertSubspace E ⊓ ker (omegaMFlat L u)`. -/
theorem vertNullSubspace_eq_vertSubspace_inf_ker_omegaMFlat (L : E × E → ℝ) (u : E × E) :
    vertNullSubspace L u = vertSubspace E ⊓ LinearMap.ker (omegaMFlat L u).toLinearMap := by
  ext ⟨q, v⟩
  simp only [mem_vertNullSubspace_iff, Submodule.mem_inf, mem_vertSubspace_iff, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.ext_iff, omegaMFlat_apply, zero_apply,
    Prod.forall, mem_hessianKer_iff_forall]
  exact ⟨fun ⟨hq, hv⟩ ↦ ⟨hq, fun y₁ _ ↦ by simp [hq, hv y₁]⟩,
    fun ⟨hq, hω⟩ ↦ ⟨hq, fun w ↦ by simpa [hq] using hω w 0⟩⟩

/-- Exact kernel decomposition `ker (omegaMvFlat L u) = horizNullSubspace L u ⊔ vertSubspace E`. -/
theorem ker_omegaMvFlat (L : E × E → ℝ) (u : E × E) :
    LinearMap.ker (omegaMvFlat L u).toLinearMap = horizNullSubspace L u ⊔ vertSubspace E := by
  ext ⟨q, v⟩
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.ext_iff,
    omegaMvFlat_apply, zero_apply, Prod.forall]
  refine ⟨fun h ↦ ?_, fun h _ y₂ ↦ ?_⟩
  · have hq : (q, (0 : E)) ∈ horizNullSubspace L u :=
      mem_horizNullSubspace_iff.mpr ⟨mem_hessianKer_iff_forall.mpr fun w ↦ h 0 w, rfl⟩
    simpa using Submodule.add_mem_sup hq (by simp : ((0 : E), v) ∈ vertSubspace E)
  · rcases Submodule.mem_sup.mp h with ⟨⟨q₁, _⟩, h₁, ⟨q₂, _⟩, h₂, hsum⟩
    rcases mem_horizNullSubspace_iff.mp h₁ with ⟨hq₁, rfl⟩
    have hq₂ : q₂ = 0 := mem_vertSubspace_iff.mp h₂
    have hq : q = q₁ := by simpa [hq₂] using (Prod.ext_iff.mp hsum).1.symm
    rw [hq, mem_hessianKer_iff.mp hq₁, zero_apply]

/-- Exact kernel decomposition `ker (omegaMqFlat L u) = horizSubspace E ⊔ vertNullSubspace L u`. -/
theorem ker_omegaMqFlat (L : E × E → ℝ) (u : E × E) :
    LinearMap.ker (omegaMqFlat L u).toLinearMap = horizSubspace E ⊔ vertNullSubspace L u := by
  ext ⟨q, v⟩
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.ext_iff,
    omegaMqFlat_apply, zero_apply, neg_eq_zero, Prod.forall]
  refine ⟨fun h ↦ ?_, fun h y₁ _ ↦ ?_⟩
  · have hv : ((0 : E), v) ∈ vertNullSubspace L u :=
      mem_vertNullSubspace_iff.mpr ⟨rfl, mem_hessianKer_iff_forall.mpr fun w ↦ h w 0⟩
    simpa using Submodule.add_mem_sup (by simp : (q, (0 : E)) ∈ horizSubspace E) hv
  · rcases Submodule.mem_sup.mp h with ⟨⟨_, v₁⟩, h₁, ⟨_, v₂⟩, h₂, hsum⟩
    rcases mem_vertNullSubspace_iff.mp h₂ with ⟨rfl, hv₂⟩
    have hv₁ : v₁ = 0 := mem_horizSubspace_iff.mp h₁
    have hv : v = v₂ := by simpa [hv₁] using (Prod.ext_iff.mp hsum).2.symm
    rw [hv, mem_hessianKer_iff.mp hv₂, zero_apply]

/-- `ker (fderiv ℝ (linearLegendreMap L) u) = vertNullSubspace L u` when `L` is `C^2` at `u`. -/
theorem ker_fderiv_linearLegendreMap {L : E × E → ℝ} {u : E × E} (hL : ContDiffAt ℝ 2 L u) :
    LinearMap.ker (fderiv ℝ (linearLegendreMap L) u).toLinearMap = vertNullSubspace L u := by
  ext ⟨δq, δv⟩
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, fderiv_linearLegendreMap_apply hL,
    Prod.mk_eq_zero, mem_vertNullSubspace_iff, mem_hessianKer_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, by simpa [h₁] using h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, by simp [h₁, h₂]⟩⟩

/-- Restriction `F̄(u)` of `lagrangianForceBilin L u` to `hessianKer L u`. -/
noncomputable def reducedForceBilin (L : E × E → ℝ) (u : E × E) :
    hessianKer L u →ₗ[ℝ] hessianKer L u →ₗ[ℝ] ℝ :=
  (((ContinuousLinearMap.coeLM ℝ).comp (lagrangianForceBilin L u).toLinearMap).compl₁₂
    (hessianKer L u).subtype (hessianKer L u).subtype)
theorem reducedForceBilin_def (L : E × E → ℝ) (u : E × E) :
    reducedForceBilin L u =
      ((ContinuousLinearMap.coeLM ℝ).comp (lagrangianForceBilin L u).toLinearMap).compl₁₂
        (hessianKer L u).subtype (hessianKer L u).subtype := by rfl
@[simp, grind =] theorem reducedForceBilin_apply (L : E × E → ℝ) (u : E × E)
    (z₁ z₂ : hessianKer L u) :
    reducedForceBilin L u z₁ z₂ = lagrangianForceBilin L u (z₁ : E) (z₂ : E) := by rfl
/-- Self-annihilation of `reducedForceBilin`. -/
theorem reducedForceBilin_self (L : E × E → ℝ) (u : E × E) (z : hessianKer L u) :
    reducedForceBilin L u z z = 0 := by simp

/-- Matrix `F̄_{nm} = F(z_n, z_m)` of `reducedForceBilin L u` in a basis `b` of `hessianKer L u`. -/
noncomputable def reducedForceMatrix (L : E × E → ℝ) (u : E × E) {ι : Type*}
    (b : Module.Basis ι ℝ (hessianKer L u)) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ reducedForceBilin L u (b i) (b j)
theorem reducedForceMatrix_def (L : E × E → ℝ) (u : E × E) {ι : Type*}
    (b : Module.Basis ι ℝ (hessianKer L u)) :
    reducedForceMatrix L u b = Matrix.of fun i j ↦ reducedForceBilin L u (b i) (b j) := by rfl
@[simp, grind =] theorem reducedForceMatrix_apply (L : E × E → ℝ) (u : E × E) {ι : Type*}
    (b : Module.Basis ι ℝ (hessianKer L u)) (i j : ι) :
    reducedForceMatrix L u b i j = lagrangianForceBilin L u (b i : E) (b j : E) := by rfl

/-- Reduced Hessian-null subspace
`{c ∈ hessianKer L u | ∀ z ∈ hessianKer L u, lagrangianForceBilin L u z c = 0}`. -/
noncomputable def reducedHessianKer (L : E × E → ℝ) (u : E × E) : Submodule ℝ E :=
  (LinearMap.ker (reducedForceBilin L u).flip).map (hessianKer L u).subtype
theorem reducedHessianKer_def (L : E × E → ℝ) (u : E × E) :
    reducedHessianKer L u =
      (LinearMap.ker (reducedForceBilin L u).flip).map (hessianKer L u).subtype := by rfl
@[simp, grind =] theorem mem_reducedHessianKer_iff {L : E × E → ℝ} {u : E × E} {c : E} :
    c ∈ reducedHessianKer L u ↔
      c ∈ hessianKer L u ∧ ∀ z ∈ hessianKer L u, lagrangianForceBilin L u z c = 0 := by
  simp only [reducedHessianKer, Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype,
    LinearMap.ext_iff, LinearMap.flip_apply, reducedForceBilin_apply, LinearMap.zero_apply,
    Subtype.forall]
  exact ⟨fun ⟨⟨_, hc'⟩, hz, hce⟩ ↦ hce ▸ ⟨hc', hz⟩, fun ⟨hc, hz⟩ ↦ ⟨⟨c, hc⟩, hz, rfl⟩⟩

private theorem reducedHessianKer_eq_hessianKer_iff (L : E × E → ℝ) (u : E × E) :
    reducedHessianKer L u = hessianKer L u ↔ reducedForceBilin L u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ le_antisymm (fun _ hc ↦ (mem_reducedHessianKer_iff.mp hc).1) ?_⟩
  · ext z c
    have hc : (c : E) ∈ reducedHessianKer L u := by rw [h]; exact c.prop
    simpa using (mem_reducedHessianKer_iff.mp hc).2 z z.prop
  · intro c hc; refine mem_reducedHessianKer_iff.mpr ⟨hc, fun z hz ↦ ?_⟩
    simpa using congr_arg (fun B : hessianKer L u →ₗ[ℝ] hessianKer L u →ₗ[ℝ] ℝ ↦
      B ⟨z, hz⟩ ⟨c, hc⟩) h

/-- Reduced horizontal null subspace `C̄(u) = reducedHessianKer L u × {0}` of `E × E`. -/
noncomputable def reducedHorizNullSubspace (L : E × E → ℝ) (u : E × E) : Submodule ℝ (E × E) :=
  (reducedHessianKer L u).prod ⊥
theorem reducedHorizNullSubspace_def (L : E × E → ℝ) (u : E × E) :
    reducedHorizNullSubspace L u = (reducedHessianKer L u).prod ⊥ := by rfl
@[simp, grind =] theorem mem_reducedHorizNullSubspace_iff {L : E × E → ℝ} {u X : E × E} :
    X ∈ reducedHorizNullSubspace L u ↔ X.1 ∈ reducedHessianKer L u ∧ X.2 = 0 := by
  simp [reducedHorizNullSubspace]

/-- Kernel `ker Ω_L(u)` of the Lagrange 2-form `lagrangianOmega L u`. -/
noncomputable def omegaLKer (L : E × E → ℝ) (u : E × E) : Submodule ℝ (E × E) :=
  LinearMap.ker (omegaLFlat L u).toLinearMap
theorem omegaLKer_def (L : E × E → ℝ) (u : E × E) :
    omegaLKer L u = LinearMap.ker (omegaLFlat L u).toLinearMap := by rfl
@[simp, grind =] theorem mem_omegaLKer_iff_flat {L : E × E → ℝ} {u K : E × E} :
    K ∈ omegaLKer L u ↔ omegaLFlat L u K = 0 := LinearMap.mem_ker

/-- Component characterization of `K ∈ omegaLKer L u` when `L` is `C^2` at `u`:
`K.1 ∈ hessianKer L u` and `∀ w, lagrangianHessian L u K.2 w = -lagrangianForceBilin L u w K.1`. -/
theorem mem_omegaLKer_iff {L : E × E → ℝ} {u K : E × E} (hL : ContDiffAt ℝ 2 L u) :
    K ∈ omegaLKer L u ↔
      K.1 ∈ hessianKer L u ∧
        ∀ w : E, lagrangianHessian L u K.2 w = -lagrangianForceBilin L u w K.1 := by
  simp only [mem_omegaLKer_iff_flat, ContinuousLinearMap.ext_iff, omegaLFlat_apply, zero_apply]
  refine ⟨fun h ↦ ⟨mem_hessianKer_iff_forall.mpr fun z ↦ ?_, fun w ↦ ?_⟩, fun ⟨h1, h2⟩ ⟨w, z⟩ ↦ ?_⟩
  · simpa [lagrangianOmega_apply hL, lagrangianHessian_symm hL z K.1] using h (0, z)
  · have h0 := h (w, 0)
    rw [lagrangianOmega_apply hL] at h0
    simp only [map_zero, zero_apply, zero_sub, add_neg_eq_zero] at h0
    rw [← h0, lagrangianForceBilin_swap]
  · rw [lagrangianOmega_apply hL, lagrangianHessian_symm hL z K.1,
      mem_hessianKer_iff_forall.mp h1 z, zero_sub, h2 w, lagrangianForceBilin_swap L u K.1 w]
    ring

/-- If `K ∈ omegaLKer L u` and `L` is `C^2` at `u`, then `K.1 ∈ reducedHessianKer L u`. -/
theorem fst_mem_reducedHessianKer_of_mem_omegaLKer {L : E × E → ℝ} {u K : E × E}
    (hL : ContDiffAt ℝ 2 L u) (hK : K ∈ omegaLKer L u) : K.1 ∈ reducedHessianKer L u := by
  rcases (mem_omegaLKer_iff hL).mp hK with ⟨hK1, hK2⟩
  refine mem_reducedHessianKer_iff.mpr ⟨hK1, fun z hz ↦ ?_⟩
  have hz0 : lagrangianHessian L u K.2 z = 0 := by
    rw [lagrangianHessian_symm hL K.2 z, mem_hessianKer_iff_forall.mp hz K.2]
  linarith [hK2 z]

/-- Inclusion `vertNullSubspace L u ≤ omegaLKer L u` when `L` is `C^2` at `u`. -/
theorem vertNullSubspace_le_omegaLKer {L : E × E → ℝ} {u : E × E} (hL : ContDiffAt ℝ 2 L u) :
    vertNullSubspace L u ≤ omegaLKer L u := by
  intro G hG; rcases mem_vertNullSubspace_iff.mp hG with ⟨hG1, hG2⟩
  exact (mem_omegaLKer_iff hL).mpr ⟨by simp [hG1], fun w ↦ by
    simp [hG1, mem_hessianKer_iff_forall.mp hG2 w]⟩

/-- A vector `Z ∈ omegaLKer L u` lies in `vertSubspace E` if and only if
`Z ∈ vertNullSubspace L u` when `L` is `C^2` at `u`. -/
theorem mem_vertSubspace_iff_mem_vertNullSubspace_of_mem_omegaLKer {L : E × E → ℝ} {u Z : E × E}
    (hL : ContDiffAt ℝ 2 L u) (hZ : Z ∈ omegaLKer L u) :
    Z ∈ vertSubspace E ↔ Z ∈ vertNullSubspace L u := by
  refine ⟨fun hv ↦ ?_, fun hg ↦ mem_vertSubspace_iff.mpr (mem_vertNullSubspace_iff.mp hg).1⟩
  have hZ1 : Z.1 = 0 := mem_vertSubspace_iff.mp hv
  exact mem_vertNullSubspace_iff.mpr ⟨hZ1, mem_hessianKer_iff_forall.mpr fun w ↦ by
    simpa [hZ1] using ((mem_omegaLKer_iff hL).mp hZ).2 w⟩

/-- Lie-bracket specialization: if `[G, X](u) ∈ omegaLKer L u` and `L` is `C^2` at `u`, then
`[G, X](u) ∈ vertSubspace E ↔ [G, X](u) ∈ vertNullSubspace L u`. -/
theorem lieBracket_mem_vertSubspace_iff_mem_vertNullSubspace {L : E × E → ℝ} {u : E × E}
    (hL : ContDiffAt ℝ 2 L u) {G X : E × E → E × E}
    (hGX : VectorField.lieBracket ℝ G X u ∈ omegaLKer L u) :
    VectorField.lieBracket ℝ G X u ∈ vertSubspace E ↔
      VectorField.lieBracket ℝ G X u ∈ vertNullSubspace L u :=
  mem_vertSubspace_iff_mem_vertNullSubspace_of_mem_omegaLKer hL hGX

end NullSubspaces

section FiniteDimensionalKernelDecomposition
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Given a direct-sum complement `W` of `hessianKer L u`, every `c ∈ reducedHessianKer L u`
admits a unique `w ∈ W` solving `∀ y, lagrangianHessian L u w y = -lagrangianForceBilin L u y c`.
-/
theorem existsUnique_vertLift {L : E × E → ℝ} {u : E × E} (hL : ContDiffAt ℝ 2 L u)
    {W : Submodule ℝ E} (hW : IsCompl (hessianKer L u) W) {c : E}
    (hc : c ∈ reducedHessianKer L u) :
    ∃! w, w ∈ W ∧ ∀ y : E, lagrangianHessian L u w y = -lagrangianForceBilin L u y c := by
  let A : W →L[ℝ] StrongDual ℝ E := (lagrangianHessian L u).comp W.subtypeL
  have hker : strongDualRightKernel A = hessianKer L u := by
    ext y; simp only [mem_strongDualRightKernel_iff, A, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, Subtype.forall, mem_hessianKer_iff_forall]
    refine ⟨fun hy x ↦ ?_, fun hy w _ ↦ by rw [lagrangianHessian_symm hL w y, hy w]⟩
    rcases Submodule.mem_sup.mp (hW.sup_eq_top.symm ▸ Submodule.mem_top : x ∈ _) with
      ⟨z, hz, w, hw, rfl⟩
    rw [map_add, lagrangianHessian_symm hL y z, mem_hessianKer_iff_forall.mp hz y,
      lagrangianHessian_symm hL y w, hy w hw, add_zero]
  have hsol : ∃ w : W, A w = -lagrangianForceForm L u c := by
    rw [inhomogeneous_strongDual_solvable_iff, hker]
    exact fun z hz ↦ by simp [(mem_reducedHessianKer_iff.mp hc).2 z hz]
  rcases hsol with ⟨⟨w, hw⟩, hAw⟩
  have hwy (y : E) : lagrangianHessian L u w y = -lagrangianForceBilin L u y c := by
    simpa [A] using congr_arg (fun β : StrongDual ℝ E ↦ β y) hAw
  refine ⟨w, ⟨hw, hwy⟩, fun w' ⟨hw', hAw'⟩ ↦ ?_⟩
  have hdiff : w' - w ∈ hessianKer L u := mem_hessianKer_iff_forall.mpr fun y ↦ by
    rw [map_sub, sub_apply, hAw' y, hwy y, sub_self]
  exact sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp (hW.inf_eq_bot ▸ ⟨hdiff, W.sub_mem hw' hw⟩))

/-- Unique vertical lift operator `horizToVertLift L u hW : reducedHessianKer L u →ₗ[ℝ] W` sending
`c` to the unique `w ∈ W` solving `M w = -F(·, c)`. -/
noncomputable def horizToVertLift (L : E × E → ℝ) (u : E × E)
    {W : Submodule ℝ E} (hW : IsCompl (hessianKer L u) W) : reducedHessianKer L u →ₗ[ℝ] W := by
  classical
  exact if hL : ContDiffAt ℝ 2 L u then
    { toFun := fun c ↦
        ⟨Classical.choose (existsUnique_vertLift hL hW c.prop),
          (Classical.choose_spec (existsUnique_vertLift hL hW c.prop)).1.1⟩
      map_add' := fun c₁ c₂ ↦ Subtype.ext <| by
        have hs₁ := (Classical.choose_spec (existsUnique_vertLift hL hW c₁.prop)).1
        have hs₂ := (Classical.choose_spec (existsUnique_vertLift hL hW c₂.prop)).1
        refine ((Classical.choose_spec (existsUnique_vertLift hL hW (c₁ + c₂).prop)).2 _
          ⟨W.add_mem hs₁.1 hs₂.1, fun y ↦ ?_⟩).symm
        rw [map_add, add_apply, hs₁.2 y, hs₂.2 y, Submodule.coe_add, map_add]; ring
      map_smul' := fun r c ↦ Subtype.ext <| by
        have hs := (Classical.choose_spec (existsUnique_vertLift hL hW c.prop)).1
        refine ((Classical.choose_spec (existsUnique_vertLift hL hW (r • c).prop)).2 _
          ⟨W.smul_mem r hs.1, fun y ↦ ?_⟩).symm
        rw [map_smul, smul_apply, hs.2 y, Submodule.coe_smul_of_tower, map_smul, smul_eq_mul,
          smul_eq_mul]; ring }
  else 0

/-- Defining equation for `horizToVertLift L u hW c` when `L` is `C^2` at `u`. -/
theorem horizToVertLift_spec {L : E × E → ℝ} {u : E × E} (hL : ContDiffAt ℝ 2 L u)
    {W : Submodule ℝ E} (hW : IsCompl (hessianKer L u) W)
    (c : reducedHessianKer L u) (y : E) :
    lagrangianHessian L u (horizToVertLift L u hW c : E) y =
      -lagrangianForceBilin L u y (c : E) := by
  classical
  simp only [horizToVertLift, hL, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_vertLift hL hW c.prop)).1.2 y

/-- Decomposition of `K ∈ omegaLKer L u` as `(c, g + horizToVertLift L u hW c)` when `L` is `C^2`
at `u`. -/
theorem mem_omegaLKer_iff_decomp {L : E × E → ℝ} {u : E × E} (hL : ContDiffAt ℝ 2 L u)
    {W : Submodule ℝ E} (hW : IsCompl (hessianKer L u) W) {K : E × E} :
    K ∈ omegaLKer L u ↔
      ∃ (c : reducedHessianKer L u) (g : hessianKer L u),
        K = ((c : E), (g : E) + (horizToVertLift L u hW c : E)) := by
  refine ⟨fun hK ↦ ?_, ?_⟩
  · let c : reducedHessianKer L u := ⟨K.1, fst_mem_reducedHessianKer_of_mem_omegaLKer hL hK⟩
    refine ⟨c, ⟨K.2 - (horizToVertLift L u hW c : E), mem_hessianKer_iff_forall.mpr fun y ↦ ?_⟩,
      by ext <;> simp [c]⟩
    rw [map_sub, sub_apply, ((mem_omegaLKer_iff hL).mp hK).2 y, horizToVertLift_spec hL hW c y,
      sub_self]
  · rintro ⟨c, g, rfl⟩
    refine (mem_omegaLKer_iff hL).mpr ⟨(mem_reducedHessianKer_iff.mp c.prop).1, fun w ↦ ?_⟩
    rw [map_add, add_apply, mem_hessianKer_iff_forall.mp g.prop w, zero_add,
      horizToVertLift_spec hL hW c w]

/-- Linear isomorphism `(reducedHessianKer L u × hessianKer L u) ≃ₗ[ℝ] omegaLKer L u` induced by
`hW : IsCompl (hessianKer L u) W` when `L` is `C^2` at `u`. -/
noncomputable def omegaLKerEquiv {L : E × E → ℝ} {u : E × E} (hL : ContDiffAt ℝ 2 L u)
    {W : Submodule ℝ E} (hW : IsCompl (hessianKer L u) W) :
    (reducedHessianKer L u × hessianKer L u) ≃ₗ[ℝ] omegaLKer L u where
  toFun cg := ⟨((cg.1 : E), (cg.2 : E) + (horizToVertLift L u hW cg.1 : E)),
    (mem_omegaLKer_iff_decomp hL hW).mpr ⟨cg.1, cg.2, rfl⟩⟩
  map_add' _ _ := Subtype.ext <| by ext <;> simp [add_add_add_comm]
  map_smul' _ _ := Subtype.ext <| by ext <;> simp [smul_add]
  invFun K :=
    let c : reducedHessianKer L u :=
      ⟨(K : E × E).1, fst_mem_reducedHessianKer_of_mem_omegaLKer hL K.prop⟩
    (c, ⟨(K : E × E).2 - (horizToVertLift L u hW c : E),
      mem_hessianKer_iff_forall.mpr fun y ↦ by
        rw [map_sub, sub_apply, ((mem_omegaLKer_iff hL).mp K.prop).2 y,
          horizToVertLift_spec hL hW c y, sub_self]⟩)
  left_inv _ := by ext <;> simp
  right_inv _ := Subtype.ext <| by ext <;> simp

@[simp] theorem omegaLKerEquiv_apply {L : E × E → ℝ} {u : E × E} (hL : ContDiffAt ℝ 2 L u)
    {W : Submodule ℝ E} (hW : IsCompl (hessianKer L u) W)
    (cg : reducedHessianKer L u × hessianKer L u) :
    (omegaLKerEquiv hL hW cg : E × E) =
      ((cg.1 : E), (cg.2 : E) + (horizToVertLift L u hW cg.1 : E)) := by rfl
@[simp] theorem omegaLKerEquiv_symm_apply_fst {L : E × E → ℝ} {u : E × E} (hL : ContDiffAt ℝ 2 L u)
    {W : Submodule ℝ E} (hW : IsCompl (hessianKer L u) W) (K : omegaLKer L u) :
    (((omegaLKerEquiv hL hW).symm K).1 : E) = (K : E × E).1 := by rfl
@[simp] theorem omegaLKerEquiv_symm_apply_snd {L : E × E → ℝ} {u : E × E} (hL : ContDiffAt ℝ 2 L u)
    {W : Submodule ℝ E} (hW : IsCompl (hessianKer L u) W) (K : omegaLKer L u) :
    (((omegaLKerEquiv hL hW).symm K).2 : E) =
      (K : E × E).2 - (horizToVertLift L u hW ((omegaLKerEquiv hL hW).symm K).1 : E) := by rfl

/-- Dimension bound `finrank (reducedHessianKer L u) ≤ finrank (hessianKer L u)`. -/
theorem finrank_reducedHessianKer_le (L : E × E → ℝ) (u : E × E) :
    Module.finrank ℝ (reducedHessianKer L u) ≤ Module.finrank ℝ (hessianKer L u) :=
  Submodule.finrank_mono fun _ hc ↦ (mem_reducedHessianKer_iff.mp hc).1

/-- Dimension formula `finrank (omegaLKer L u) = finrank (hessianKer L u) +
finrank (reducedHessianKer L u)` when `L` is `C^2` at `u`. -/
theorem finrank_omegaLKer {L : E × E → ℝ} {u : E × E} (hL : ContDiffAt ℝ 2 L u) :
    Module.finrank ℝ (omegaLKer L u) =
      Module.finrank ℝ (hessianKer L u) + Module.finrank ℝ (reducedHessianKer L u) := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (hessianKer L u)
  rw [← (omegaLKerEquiv hL hW).finrank_eq, Module.finrank_prod, add_comm]

/-- Maximal-kernel criterion `finrank (omegaLKer L u) = 2 * finrank (hessianKer L u) ↔
reducedForceBilin L u = 0` when `L` is `C^2` at `u`. -/
theorem finrank_omegaLKer_eq_two_mul_iff {L : E × E → ℝ} {u : E × E}
    (hL : ContDiffAt ℝ 2 L u) :
    Module.finrank ℝ (omegaLKer L u) = 2 * Module.finrank ℝ (hessianKer L u) ↔
      reducedForceBilin L u = 0 := by
  rw [finrank_omegaLKer hL, ← reducedHessianKer_eq_hessianKer_iff]
  have hle := finrank_reducedHessianKer_le L u
  exact ⟨fun h ↦ Submodule.eq_of_le_of_finrank_eq (fun _ hc ↦ (mem_reducedHessianKer_iff.mp hc).1)
    (by omega), fun h ↦ by rw [h]; omega⟩

/-- Differential rank formula `finrank (range (fderiv ℝ (linearLegendreMap L) u)) =
2 * finrank E - finrank (hessianKer L u)` when `L` is `C^2` at `u`. -/
theorem finrank_range_fderiv_linearLegendreMap {L : E × E → ℝ} {u : E × E}
    (hL : ContDiffAt ℝ 2 L u) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (linearLegendreMap L) u).toLinearMap) =
      2 * Module.finrank ℝ E - Module.finrank ℝ (hessianKer L u) := by
  let e : hessianKer L u ≃ₗ[ℝ] vertNullSubspace L u :=
    LinearEquiv.ofBijective
      (((LinearMap.inr ℝ E E).comp (hessianKer L u).subtype).codRestrict (vertNullSubspace L u)
        fun g ↦ by simp)
      ⟨fun _ _ h ↦ Subtype.ext (Prod.ext_iff.mp (Subtype.ext_iff.mp h)).2,
        fun ⟨⟨_, v⟩, hX⟩ ↦ ⟨⟨v, (mem_vertNullSubspace_iff.mp hX).2⟩,
          Subtype.ext (Prod.ext (mem_vertNullSubspace_iff.mp hX).1.symm rfl)⟩⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (fderiv ℝ (linearLegendreMap L) u).toLinearMap
  rw [ker_fderiv_linearLegendreMap hL, ← e.finrank_eq, Module.finrank_prod] at hrn
  omega

end FiniteDimensionalKernelDecomposition

/-! ### 5. Almost regular Lagrangians, involutivity, and benchmark witness -/

section AlmostRegularAndInvolutivity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An autonomous Lagrangian `L : E × E → ℝ` on a finite-dimensional real normed space `E` is
almost regular on `U` with Hessian nullity `N₀` when `U` is open and nonempty, `L` is `C^∞` on
`U`, `hessianKer L u` has constant dimension `N₀` on `U`, `omegaLKer L u` has constant dimension
on `U`, and every Legendre fiber inside `U` is connected. -/
def IsAlmostRegularLagrangianOn (L : E × E → ℝ) (U : Set (E × E)) (N₀ : ℕ) : Prop :=
  IsOpen U ∧ U.Nonempty ∧ ContDiffOn ℝ ∞ L U ∧
    (∀ u ∈ U, Module.finrank ℝ (hessianKer L u) = N₀) ∧
    (∃ k, ∀ u ∈ U, Module.finrank ℝ (omegaLKer L u) = k) ∧
    (∀ s ∈ linearLegendreMap L '' U, IsConnected {u ∈ U | linearLegendreMap L u = s}) ∧
    FiniteDimensional ℝ E
theorem isAlmostRegularLagrangianOn_def (L : E × E → ℝ) (U : Set (E × E)) (N₀ : ℕ) :
    IsAlmostRegularLagrangianOn L U N₀ =
      (IsOpen U ∧ U.Nonempty ∧ ContDiffOn ℝ ∞ L U ∧
        (∀ u ∈ U, Module.finrank ℝ (hessianKer L u) = N₀) ∧
        (∃ k, ∀ u ∈ U, Module.finrank ℝ (omegaLKer L u) = k) ∧
        (∀ s ∈ linearLegendreMap L '' U, IsConnected {u ∈ U | linearLegendreMap L u = s}) ∧
        FiniteDimensional ℝ E) := by
  rfl
@[simp, grind =] theorem isAlmostRegularLagrangianOn_iff {L : E × E → ℝ} {U : Set (E × E)}
    {N₀ : ℕ} :
    IsAlmostRegularLagrangianOn L U N₀ ↔
      IsOpen U ∧ U.Nonempty ∧ ContDiffOn ℝ ∞ L U ∧
        (∀ u ∈ U, Module.finrank ℝ (hessianKer L u) = N₀) ∧
        (∃ k, ∀ u ∈ U, Module.finrank ℝ (omegaLKer L u) = k) ∧
        (∀ s ∈ linearLegendreMap L '' U, IsConnected {u ∈ U | linearLegendreMap L u = s}) ∧
        FiniteDimensional ℝ E :=
  Iff.rfl

/-- Third-derivative Hessian-kernel section invariance on an open domain `U`. -/
theorem fderiv_mem_hessianKer_of_section {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) {u : E × E} (hu : u ∈ U)
    {z g : E × E → E} (hz_diff : DifferentiableAt ℝ z u)
    (hz : ∀ᶠ x in 𝓝 u, z x ∈ hessianKer L x) (hg : ∀ᶠ x in 𝓝 u, g x ∈ hessianKer L x) :
    fderiv ℝ z u (0, g u) ∈ hessianKer L u := by
  have hL3 : ContDiffAt ℝ 3 L u := hL.contDiffAt (hU.mem_nhds hu)
  have hg₀ : g u ∈ hessianKer L u := hg.self_of_nhds
  let ψ : E → StrongDual ℝ E := fderiv ℝ (fun v ↦ L (u.1, v))
  let H : E → E →L[ℝ] StrongDual ℝ E := fderiv ℝ ψ
  let ζ : E → E := fun v ↦ z (u.1, v)
  have hψ2 : ContDiffAt ℝ 2 ψ u.2 :=
    (hL3.comp u.2 (contDiffAt_const.prodMk contDiffAt_id)).fderiv_right (m := 2) (by norm_num)
  have hH_diff : DifferentiableAt ℝ H u.2 :=
    (hψ2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hζ_diff : DifferentiableAt ℝ ζ u.2 :=
    hz_diff.comp u.2 ((differentiableAt_const u.1).prodMk differentiableAt_id)
  have hH_eq (v : E) : H v = lagrangianHessian L (u.1, v) :=
    (lagrangianHessian_eq_fderiv L (u.1, v)).symm
  have hderiv_prod (d c : E) : fderiv ℝ H u.2 d (ζ u.2) c + H u.2 (fderiv ℝ ζ u.2 d) c = 0 := by
    have hprod : (fun v ↦ H v (ζ v)) =ᶠ[𝓝 u.2] fun _ ↦ (0 : StrongDual ℝ E) := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually hz] with v hv
      rw [hH_eq v]; exact mem_hessianKer_iff.mp hv
    have hd := (hH_diff.hasFDerivAt.clm_apply hζ_diff.hasFDerivAt).fderiv
    have hzero := hprod.fderiv_eq.trans (hasFDerivAt_const (𝕜 := ℝ) (0 : StrongDual ℝ E) u.2).fderiv
    simpa [add_comm] using (congr_arg (fun T : E →L[ℝ] StrongDual ℝ E ↦ T d c)
      (hzero.symm.trans hd)).symm
  have hsymm12 : IsSymmSndFDerivAt ℝ ψ u.2 := hψ2.isSymmSndFDerivAt (by simp)
  have hsymm23 (a b c : E) : fderiv ℝ H u.2 a b c = fderiv ℝ H u.2 a c b := by
    have hev : (fun v ↦ H v b c) =ᶠ[𝓝 u.2] fun v ↦ H v c b := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually
        ((hL3.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).eventually (by simp))] with v hv
      rw [hH_eq v]; exact lagrangianHessian_symm hv b c
    have heval (x y : E) : HasFDerivAt (fun v ↦ H v x y)
        ((ContinuousLinearMap.apply ℝ ℝ y).comp
          ((ContinuousLinearMap.apply ℝ (StrongDual ℝ E) x).comp (fderiv ℝ H u.2))) u.2 :=
      (ContinuousLinearMap.apply ℝ ℝ y).hasFDerivAt.comp u.2
        ((ContinuousLinearMap.apply ℝ (StrongDual ℝ E) x).hasFDerivAt.comp u.2 hH_diff.hasFDerivAt)
    have hfeq : fderiv ℝ (fun v ↦ H v b c) u.2 = fderiv ℝ (fun v ↦ H v c b) u.2 := hev.fderiv_eq
    rw [(heval b c).fderiv, (heval c b).fderiv] at hfeq
    exact congr_arg (fun α : StrongDual ℝ E ↦ α a) hfeq
  refine mem_hessianKer_iff_forall.mpr fun w ↦ ?_
  have hslice_ζ : fderiv ℝ ζ u.2 (g u) = fderiv ℝ z u (0, g u) := by
    rw [fderiv_slice_right hz_diff]; rfl
  rw [← hslice_ζ, ← Prod.eta u, ← hH_eq u.2]
  have h1 := hderiv_prod (g u) w; have h2 := hderiv_prod w (g u)
  have hHg₀ : H u.2 (fderiv ℝ ζ u.2 w) (g u) = 0 := by
    rw [hH_eq u.2, Prod.eta u, lagrangianHessian_symm (hL3.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)),
      mem_hessianKer_iff_forall.mp hg₀]
  have hchain : fderiv ℝ H u.2 (g u) (ζ u.2) w = 0 := by
    calc fderiv ℝ H u.2 (g u) (ζ u.2) w
        = fderiv ℝ H u.2 (g u) w (ζ u.2) := hsymm23 (g u) (ζ u.2) w
      _ = fderiv ℝ H u.2 w (g u) (ζ u.2) := congr_arg (· (ζ u.2)) (hsymm12.eq (g u) w)
      _ = fderiv ℝ H u.2 w (ζ u.2) (g u) := hsymm23 w (g u) (ζ u.2)
      _ = 0 := by linarith
  linarith

/-- Involutivity of `G = vertNullSubspace L` on an open domain `U` with `ContDiffOn ℝ 3 L U`. -/
theorem lieBracket_mem_vertNullSubspace {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) {G₁ G₂ : E × E → E × E}
    (hG₁_diff : DifferentiableOn ℝ G₁ U) (hG₂_diff : DifferentiableOn ℝ G₂ U)
    (hG₁ : ∀ x ∈ U, G₁ x ∈ vertNullSubspace L x) (hG₂ : ∀ x ∈ U, G₂ x ∈ vertNullSubspace L x) :
    ∀ u ∈ U, VectorField.lieBracket ℝ G₁ G₂ u ∈ vertNullSubspace L u := by
  intro u hu
  have hnhds : U ∈ 𝓝 u := hU.mem_nhds hu
  have hstep {A B : E × E → E × E} (hdA : DifferentiableAt ℝ A u)
      (hA : ∀ x ∈ U, A x ∈ vertNullSubspace L x) (hB : ∀ x ∈ U, B x ∈ vertNullSubspace L x) :
      fderiv ℝ A u (B u) ∈ vertNullSubspace L u := by
    have hfst_eq : fderiv ℝ (fun x ↦ (A x).1) u = 0 := by
      have hev : (fun x ↦ (A x).1) =ᶠ[𝓝 u] fun _ ↦ (0 : E) := by
        filter_upwards [hnhds] with x hx; exact (mem_vertNullSubspace_iff.mp (hA x hx)).1
      exact hev.fderiv_eq.trans (hasFDerivAt_const (𝕜 := ℝ) (0 : E) u).fderiv
    have hprod : fderiv ℝ A u =
        (fderiv ℝ (fun x ↦ (A x).1) u).prod (fderiv ℝ (fun x ↦ (A x).2) u) := by
      conv_lhs => rw [show A = fun x ↦ ((A x).1, (A x).2) from funext fun x ↦ (Prod.eta (A x)).symm]
      exact (hdA.fst.hasFDerivAt.prodMk hdA.snd.hasFDerivAt).fderiv
    rw [hprod, show B u = (0, (B u).2) from Prod.ext (mem_vertNullSubspace_iff.mp (hB u hu)).1 rfl,
      ContinuousLinearMap.prod_apply, hfst_eq, zero_apply]
    exact mem_vertNullSubspace_iff.mpr ⟨rfl, fderiv_mem_hessianKer_of_section (g := fun x ↦ (B x).2)
      hU hL hu hdA.snd
      (by filter_upwards [hnhds] with x hx; exact (mem_vertNullSubspace_iff.mp (hA x hx)).2)
      (by filter_upwards [hnhds] with x hx; exact (mem_vertNullSubspace_iff.mp (hB x hx)).2)⟩
  exact Submodule.sub_mem _ (hstep (hG₂_diff.differentiableAt hnhds) hG₂ hG₁)
    (hstep (hG₁_diff.differentiableAt hnhds) hG₁ hG₂)

/-- Involutivity of `ker Ω_L = omegaLKer L` on an open domain `U` with `ContDiffOn ℝ 3 L U`. -/
theorem lieBracket_mem_omegaLKer {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) {K₁ K₂ : E × E → E × E}
    (hK₁_diff : DifferentiableOn ℝ K₁ U) (hK₂_diff : DifferentiableOn ℝ K₂ U)
    (hK₁ : ∀ x ∈ U, K₁ x ∈ omegaLKer L x) (hK₂ : ∀ x ∈ U, K₂ x ∈ omegaLKer L x) :
    ∀ u ∈ U, VectorField.lieBracket ℝ K₁ K₂ u ∈ omegaLKer L u := by
  intro u hu
  have hnhds : U ∈ 𝓝 u := hU.mem_nhds hu
  have hL3 : ContDiffAt ℝ 3 L u := hL.contDiffAt hnhds
  have hdK₁ : DifferentiableAt ℝ K₁ u := hK₁_diff.differentiableAt hnhds
  have hdK₂ : DifferentiableAt ℝ K₂ u := hK₂_diff.differentiableAt hnhds
  have hdΩ : DifferentiableAt ℝ (lagrangianOmega L) u :=
    ((((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (E × E) ℝ).contDiff.contDiffAt.comp u
      ((contDiffAt_lagrangianTheta (m := 2) hL3 (by norm_num)).fderiv_right (m := 1)
        (by norm_num))).neg)).differentiableAt one_ne_zero
  let B : E × E → (E × E) →L[ℝ] StrongDual ℝ (E × E) := omegaLFlat L
  have hdB : DifferentiableAt ℝ B u := (twoFormFlatCLM (E := E)).differentiableAt.comp u hdΩ
  have hfB {A C : E × E → E × E} (hdA : DifferentiableAt ℝ A u) (hdC : DifferentiableAt ℝ C u)
      (d : E × E) : fderiv ℝ (fun x ↦ B x (A x) (C x)) u d =
        B u (A u) (fderiv ℝ C u d) + B u (fderiv ℝ A u d) (C u) + fderiv ℝ B u d (A u) (C u) := by
    have h := ((hdB.hasFDerivAt.clm_apply hdA.hasFDerivAt).clm_apply hdC.hasFDerivAt).fderiv
    rw [h]; simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    ring
  refine mem_omegaLKer_iff_flat.mpr (ContinuousLinearMap.ext fun Y ↦ ?_)
  have hclosed : extDeriv (lagrangianOmega L) u ![K₁ u, K₂ u, Y] = 0 := by
    rw [extDeriv_lagrangianOmega_eq_zero hL3]; rfl
  rw [extDeriv_apply hdΩ, Fin.sum_univ_three] at hclosed
  have hrem0 : Fin.removeNth (0 : Fin 3) ![K₁ u, K₂ u, Y] = ![K₂ u, Y] :=
    funext fun i ↦ by fin_cases i <;> rfl
  have hrem1 : Fin.removeNth (1 : Fin 3) ![K₁ u, K₂ u, Y] = ![K₁ u, Y] :=
    funext fun i ↦ by fin_cases i <;> rfl
  have hrem2 : Fin.removeNth (2 : Fin 3) ![K₁ u, K₂ u, Y] = ![K₁ u, K₂ u] :=
    funext fun i ↦ by fin_cases i <;> rfl
  have hconst (a b d : E × E) :
      fderiv ℝ (fun x ↦ lagrangianOmega L x ![a, b]) u d = fderiv ℝ B u d a b := by
    rw [show (fun x ↦ lagrangianOmega L x ![a, b]) = fun x ↦ B x a b from
      funext fun x ↦ (omegaLFlat_apply L x a b).symm,
      hfB (differentiableAt_const a) (differentiableAt_const b) d]
    simp [(hasFDerivAt_const (𝕜 := ℝ) a u).fderiv, (hasFDerivAt_const (𝕜 := ℝ) b u).fderiv]
  have hvar (K : E × E → E × E) (hdK : DifferentiableAt ℝ K u)
      (hK : ∀ x ∈ U, K x ∈ omegaLKer L x) (d : E × E) :
      fderiv ℝ B u d (K u) Y + B u (fderiv ℝ K u d) Y = 0 := by
    have hev0 : (fun x ↦ B x (K x) Y) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hnhds] with x hx
      change omegaLFlat L x (K x) Y = 0; rw [mem_omegaLKer_iff_flat.mp (hK x hx), zero_apply]
    have h0 : fderiv ℝ (fun x ↦ B x (K x) Y) u d = 0 := by
      rw [hev0.fderiv_eq, (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) u).fderiv]; rfl
    rw [hfB hdK (differentiableAt_const Y) d, (hasFDerivAt_const (𝕜 := ℝ) Y u).fderiv] at h0
    simpa [add_comm] using h0
  have hpair : fderiv ℝ B u Y (K₁ u) (K₂ u) = 0 := by
    have hev0 : (fun x ↦ B x (K₁ x) (K₂ x)) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hnhds] with x hx
      change omegaLFlat L x (K₁ x) (K₂ x) = 0; rw [mem_omegaLKer_iff_flat.mp (hK₁ x hx), zero_apply]
    have h0 : fderiv ℝ (fun x ↦ B x (K₁ x) (K₂ x)) u Y = 0 := by
      rw [hev0.fderiv_eq, (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) u).fderiv]; rfl
    rw [hfB hdK₁ hdK₂ Y] at h0
    have ht1 : B u (K₁ u) (fderiv ℝ K₂ u Y) = 0 := by
      change omegaLFlat L u (K₁ u) (fderiv ℝ K₂ u Y) = 0
      rw [mem_omegaLKer_iff_flat.mp (hK₁ u hu), zero_apply]
    have ht2 : B u (fderiv ℝ K₁ u Y) (K₂ u) = 0 := by
      have hsw : (![K₂ u, fderiv ℝ K₁ u Y] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) =
          ![fderiv ℝ K₁ u Y, K₂ u] := funext fun i ↦ by fin_cases i <;> rfl
      have hskew : lagrangianOmega L u ![fderiv ℝ K₁ u Y, K₂ u] =
          -lagrangianOmega L u ![K₂ u, fderiv ℝ K₁ u Y] := by
        rw [← hsw]
        exact (lagrangianOmega L u).toAlternatingMap.map_swap ![K₂ u, fderiv ℝ K₁ u Y] (by decide)
      have hK₂0 : lagrangianOmega L u ![K₂ u, fderiv ℝ K₁ u Y] = 0 := by
        rw [← omegaLFlat_apply, mem_omegaLKer_iff_flat.mp (hK₂ u hu), zero_apply]
      change omegaLFlat L u (fderiv ℝ K₁ u Y) (K₂ u) = 0
      rw [omegaLFlat_apply, hskew, hK₂0, neg_zero]
    linarith
  have hc0 : (![K₁ u, K₂ u, Y] : Fin 3 → E × E) 0 = K₁ u := rfl
  have hc1 : (![K₁ u, K₂ u, Y] : Fin 3 → E × E) 1 = K₂ u := rfl
  have hc2 : (![K₁ u, K₂ u, Y] : Fin 3 → E × E) 2 = Y := rfl
  rw [hrem0, hrem1, hrem2, hc0, hc1, hc2, hconst (K₂ u) Y (K₁ u), hconst (K₁ u) Y (K₂ u),
    hconst (K₁ u) (K₂ u) Y] at hclosed
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
    even_two, Even.neg_pow, one_pow] at hclosed
  have hb₁ := hvar K₂ hdK₂ hK₂ (K₁ u); have hb₂ := hvar K₁ hdK₁ hK₁ (K₂ u)
  have hdiff : B u (VectorField.lieBracket ℝ K₁ K₂ u) Y =
      B u (fderiv ℝ K₂ u (K₁ u)) Y - B u (fderiv ℝ K₁ u (K₂ u)) Y := by
    rw [VectorField.lieBracket, map_sub, sub_apply]
  change B u (VectorField.lieBracket ℝ K₁ K₂ u) Y = 0; linarith

end AlmostRegularAndInvolutivity

/-! ### Concrete non-degenerate singular Lagrangian benchmark witness -/

section BenchmarkWitness

/-- Singular almost-regular Lagrangian `L((q₁, q₂), (v₁, v₂)) = (1/2) v₁² - q₁²` on
`(ℝ × ℝ) × (ℝ × ℝ)`, having constant Hessian nullity `N₀ = 1` and `dim(ker Ω_L) = 2`. -/
noncomputable def singularBenchmarkLagrangian (u : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  (1 / 2 : ℝ) * u.2.1 ^ 2 - u.1.1 ^ 2
theorem singularBenchmarkLagrangian_def (u : (ℝ × ℝ) × (ℝ × ℝ)) :
    singularBenchmarkLagrangian u = (1 / 2 : ℝ) * u.2.1 ^ 2 - u.1.1 ^ 2 := by rfl
@[simp, grind =] theorem singularBenchmarkLagrangian_apply (q v : ℝ × ℝ) :
    singularBenchmarkLagrangian (q, v) = (1 / 2 : ℝ) * v.1 ^ 2 - q.1 ^ 2 := by rfl

/-- Smoothness (`C^∞`) of `singularBenchmarkLagrangian`. -/
theorem contDiff_singularBenchmarkLagrangian : ContDiff ℝ ∞ singularBenchmarkLagrangian := by
  unfold singularBenchmarkLagrangian; fun_prop

/-- Momentum fiber derivative of `singularBenchmarkLagrangian`. -/
theorem linearLegendreMap_singularBenchmarkLagrangian_snd (u : (ℝ × ℝ) × (ℝ × ℝ)) :
    (linearLegendreMap singularBenchmarkLagrangian u).2 =
      u.2.1 • ContinuousLinearMap.fst ℝ ℝ ℝ := by
  rw [linearLegendreMap_snd]
  have h1 : HasFDerivAt (fun v : ℝ × ℝ ↦ v.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) u.2 := hasFDerivAt_fst
  have hd : HasFDerivAt (fun v : ℝ × ℝ ↦ (1 / 2 : ℝ) * v.1 ^ 2 - u.1.1 ^ 2)
      (u.2.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) u.2 := by
    rw [show (fun v : ℝ × ℝ ↦ (1 / 2 : ℝ) * v.1 ^ 2 - u.1.1 ^ 2) =
      fun v : ℝ × ℝ ↦ (1 / 2 : ℝ) * (v.1 * v.1) - u.1.1 ^ 2 from funext fun _ ↦ by ring]
    refine (((h1.mul h1).const_mul (1 / 2 : ℝ)).sub_const (u.1.1 ^ 2)).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [smul_apply, add_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]; ring
  exact hd.fderiv

@[simp] theorem lagrangianHessian_singularBenchmarkLagrangian_apply
    (u : (ℝ × ℝ) × (ℝ × ℝ)) (w₁ w₂ : ℝ × ℝ) :
    lagrangianHessian singularBenchmarkLagrangian u w₁ w₂ = w₁.1 * w₂.1 := by
  let T : (ℝ × ℝ) →L[ℝ] StrongDual ℝ (ℝ × ℝ) :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)).comp
      (ContinuousLinearMap.fst ℝ ℝ ℝ)
  rw [lagrangianHessian_def, show (fun v ↦ (linearLegendreMap singularBenchmarkLagrangian
    (u.1, v)).2) = T from funext fun v ↦ linearLegendreMap_singularBenchmarkLagrangian_snd _,
    T.fderiv]
  simp [T]

/-- Exact identification `hessianKer singularBenchmarkLagrangian u = ℝ ∙ (0, 1)`. -/
theorem hessianKer_singularBenchmarkLagrangian (u : (ℝ × ℝ) × (ℝ × ℝ)) :
    hessianKer singularBenchmarkLagrangian u = ℝ ∙ ((0 : ℝ), (1 : ℝ)) := by
  ext ⟨z₁, z₂⟩
  simp only [mem_hessianKer_iff, ContinuousLinearMap.ext_iff, zero_apply,
    lagrangianHessian_singularBenchmarkLagrangian_apply, Submodule.mem_span_singleton,
    Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk.injEq]
  exact ⟨fun h ↦ ⟨z₂, by simpa using (h (1, 0)).symm, rfl⟩, fun ⟨c, hc₁, _⟩ w ↦ by simp [← hc₁]⟩

@[simp] theorem finrank_hessianKer_singularBenchmarkLagrangian (u : (ℝ × ℝ) × (ℝ × ℝ)) :
    Module.finrank ℝ (hessianKer singularBenchmarkLagrangian u) = 1 := by
  rw [hessianKer_singularBenchmarkLagrangian]; exact finrank_span_singleton (by simp)

/-- Constant `2`-dimensional `Ω_L` kernel of `singularBenchmarkLagrangian`. -/
@[simp] theorem finrank_omegaLKer_singularBenchmarkLagrangian (u : (ℝ × ℝ) × (ℝ × ℝ)) :
    Module.finrank ℝ (omegaLKer singularBenchmarkLagrangian u) = 2 := by
  have hL2 : ContDiffAt ℝ 2 singularBenchmarkLagrangian u :=
    contDiff_singularBenchmarkLagrangian.contDiffAt.of_le (by simp)
  have hN0 : lagrangianMixedDeriv singularBenchmarkLagrangian u = 0 := by
    rw [lagrangianMixedDeriv_def, show (fun q ↦ (linearLegendreMap singularBenchmarkLagrangian
      (q, u.2)).2) = fun _ ↦ u.2.1 • ContinuousLinearMap.fst ℝ ℝ ℝ from
      funext fun q ↦ linearLegendreMap_singularBenchmarkLagrangian_snd (q, u.2),
      (hasFDerivAt_const (𝕜 := ℝ) (u.2.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) u.1).fderiv]
  have hF0 : reducedForceBilin singularBenchmarkLagrangian u = 0 := by
    ext z₁ z₂; simp [lagrangianForceBilin_apply, hN0]
  have h2 := (finrank_omegaLKer_eq_two_mul_iff hL2).mpr hF0
  rwa [finrank_hessianKer_singularBenchmarkLagrangian] at h2

/-- Global almost-regularity witness: `singularBenchmarkLagrangian` is almost regular on `Set.univ`
with Hessian nullity `N₀ = 1`. -/
theorem isAlmostRegularLagrangianOn_singularBenchmarkLagrangian :
    IsAlmostRegularLagrangianOn singularBenchmarkLagrangian Set.univ 1 := by
  refine ⟨isOpen_univ, Set.univ_nonempty, contDiff_singularBenchmarkLagrangian.contDiffOn,
    fun u _ ↦ finrank_hessianKer_singularBenchmarkLagrangian u,
    ⟨2, fun u _ ↦ finrank_omegaLKer_singularBenchmarkLagrangian u⟩, ?_, inferInstance⟩
  rintro _ ⟨u₀, -, rfl⟩
  have hfib : {u ∈ (Set.univ : Set ((ℝ × ℝ) × (ℝ × ℝ))) |
      linearLegendreMap singularBenchmarkLagrangian u =
        linearLegendreMap singularBenchmarkLagrangian u₀} =
      (fun t : ℝ ↦ (u₀.1, (u₀.2.1, t))) '' Set.univ := by
    ext ⟨q, v₁, v₂⟩
    simp only [Set.mem_ofPred_eq, mem_univ, true_and, Prod.ext_iff, linearLegendreMap_fst,
      linearLegendreMap_singularBenchmarkLagrangian_snd, ContinuousLinearMap.ext_iff, smul_apply,
      ContinuousLinearMap.coe_fst', smul_eq_mul, mem_image]
    refine ⟨fun ⟨⟨hq₁, hq₂⟩, hv⟩ ↦ ⟨v₂, ⟨hq₁.symm, hq₂.symm⟩, ?_, rfl⟩, ?_⟩
    · simpa using (hv (1, 0)).symm
    · rintro ⟨t, ⟨hq₁, hq₂⟩, hv₁, rfl⟩
      exact ⟨⟨hq₁.symm, hq₂.symm⟩, fun x ↦ by rw [hv₁]⟩
  rw [hfib]; exact isConnected_univ.image _ (by fun_prop)

end BenchmarkWitness

end Papers.arxiv_2006_02614
