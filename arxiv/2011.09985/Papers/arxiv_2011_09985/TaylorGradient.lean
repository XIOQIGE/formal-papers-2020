module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peng Chen and Omar Ghattas, "Taylor approximation for chance constrained optimization problems
governed by partial differential equations with high-dimensional random parameters",
arXiv:2011.09985 (v1), https://arxiv.org/abs/2011.09985v1. Original paper copyright (c) 2020 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2011_09985.TaylorBlockGrads

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Low-Rank Quadratic Taylor Gradient Equations (`eq:vStar` and `eq:gradient_z`)

This module formalizes the state and optimization-variable variations of the full 23-argument
Lagrangian `taylorLagrangian` and the exact cost-gradient theorems in Section 4.4.2 of Chen and
Ghattas (`arXiv:2011.09985v1`):

1. **State variation (`eq:vStar`) and variable gradient (`eq:gradient_z`)**: explicit strong-dual
   functionals `taylorLagrangianGradU` and `taylorLagrangianGradZ`, exact partial Fréchet
   derivatives `hasFDerivAt_taylorLagrangian_u` and `hasFDerivAt_taylorLagrangian_z`, and
   equivalence `fderiv_taylorLagrangian_u_eq_zero_iff` of `∂_u L_2 = 0` with `eq:vStar`.
2. **Master Lagrangian chain rule and gradient theorems**: `hasFDerivAt_taylorLagrangian_along`,
   the full-stationarity gradient identity `taylorCostApprox_gradient_eq_of_stationary`, and
   the Algorithm 3 gradient identity `taylorCostApprox_gradient_eq_of_alg3_weights` exhibiting the
   exact eigenvector-sensitivity remainder `∑ n, (taylorPsiFCostGrad ... n).comp (DpsiF n)`.

## Main declarations

- `Papers.arxiv_2011_09985.taylorLagrangianGradU`,
  `Papers.arxiv_2011_09985.hasFDerivAt_taylorLagrangian_u`,
  `Papers.arxiv_2011_09985.fderiv_taylorLagrangian_u_eq_zero_iff`.
- `Papers.arxiv_2011_09985.taylorLagrangianGradZ`,
  `Papers.arxiv_2011_09985.hasFDerivAt_taylorLagrangian_z`.
- `Papers.arxiv_2011_09985.hasFDerivAt_taylorLagrangian_along`,
  `Papers.arxiv_2011_09985.taylorCostApprox_gradient_eq_of_stationary`,
  `Papers.arxiv_2011_09985.taylorCostApprox_gradient_eq_of_alg3_weights`.

## Source correspondence

- `arXiv:2011.09985v1` (`article.tex`, Section 4.4.2,
  lines 875–970):
  -  (lines 875–920): `taylorLagrangianGradU`,
    `hasFDerivAt_taylorLagrangian_u`, `fderiv_taylorLagrangian_u_eq_zero_iff`.
  -  (lines 923–970): `taylorLagrangianGradZ`,
    `hasFDerivAt_taylorLagrangian_z`, `taylorCostApprox_gradient_eq_of_stationary`,
    `taylorCostApprox_gradient_eq_of_alg3_weights`.

## Formalization Notes

- Omitted `ψ_n^f` variation in Section 4.4.2 (`article.tex` lines 832–970): under Algorithm 3's
  proportional multipliers, differentiating `E(z)` leaves the eigenvector-sensitivity remainder
  `∑ n, (taylorPsiFCostGrad ... n).comp (DpsiF n)` (`taylorCostApprox_gradient_eq_of_alg3_weights`,
  specialized and disproved in general in `Alg3Gradient.lean`).
-/

public section
noncomputable section

open Filter Topology ContinuousLinearMap

namespace Papers.arxiv_2011_09985

/-! ### 1. Lagrangian Variations wrt State `u` (`eq:vStar`) and Variable `z` (`eq:gradient_z`) -/

section UZVariations

variable {U V M Z : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Explicit state-gradient functional `⟨ũ, ∂_u L_2⟩` matching `eq:vStar`. -/
def taylorLagrangianGradU {Mf Nq Nf : ℕ} (q f : U × M × Z → ℝ)
    (R : U × M × Z → StrongDual ℝ V) (Cinv : M →L[ℝ] StrongDual ℝ M)
    (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    (z : Z) (u : U) (vStar vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq)
    (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) : StrongDual ℝ U :=
  let dF := taylorMeanWeightF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z
  let mF := taylorSampleDirectionF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z
  (apply ℝ ℝ vStar).comp (partial3U R u mBar z) +
    partial3U q u mBar z + dF • partial3U f u mBar z +
    d2SliceR (inj3U U M Z) R (u, mBar, z) vF (0, mF, 0) +
    d2Slice (inj3U U M Z) f (u, mBar, z) (0, mF, 0) +
    eigenBlockUGrad q R u vQ mBar z uQStar eigQ eigQStar +
    eigenBlockUGrad f R u vF mBar z uFStar eigF eigFStar

theorem taylorLagrangianGradU_def {Mf Nq Nf : ℕ} (q f : U × M × Z → ℝ)
    (R : U × M × Z → StrongDual ℝ V) (Cinv : M →L[ℝ] StrongDual ℝ M)
    (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    (z : Z) (u : U) (vStar vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq)
    (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) :
    taylorLagrangianGradU q f R Cinv mBar mSamples β γ α z u vStar vQ uQStar
        eigQ eigQStar vF uFStar eigF eigFStar =
      let dF := taylorMeanWeightF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z
      let mF := taylorSampleDirectionF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z
      (apply ℝ ℝ vStar).comp (partial3U R u mBar z) +
        partial3U q u mBar z + dF • partial3U f u mBar z +
        d2SliceR (inj3U U M Z) R (u, mBar, z) vF (0, mF, 0) +
        d2Slice (inj3U U M Z) f (u, mBar, z) (0, mF, 0) +
        eigenBlockUGrad q R u vQ mBar z uQStar eigQ eigQStar +
        eigenBlockUGrad f R u vF mBar z uFStar eigF eigFStar := by
  rfl

@[simp]
theorem taylorLagrangianGradU_apply {Mf Nq Nf : ℕ} (q f : U × M × Z → ℝ)
    (R : U × M × Z → StrongDual ℝ V) (Cinv : M →L[ℝ] StrongDual ℝ M)
    (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    (z : Z) (u : U) (vStar vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq)
    (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) (uTilde : U) :
    taylorLagrangianGradU q f R Cinv mBar mSamples β γ α z u vStar vQ uQStar
        eigQ eigQStar vF uFStar eigF eigFStar uTilde =
      partial3U R u mBar z uTilde vStar +
        partial3U q u mBar z uTilde +
        taylorMeanWeightF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z *
          partial3U f u mBar z uTilde +
        secondDir R (u, mBar, z)
          (0, taylorSampleDirectionF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z, 0)
          (uTilde, 0, 0) vF +
        secondDir f (u, mBar, z)
          (0, taylorSampleDirectionF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z, 0)
          (uTilde, 0, 0) +
        eigenBlockUGrad q R u vQ mBar z uQStar eigQ eigQStar uTilde +
        eigenBlockUGrad f R u vF mBar z uFStar eigF eigFStar uTilde := by
  simp [taylorLagrangianGradU_def]

/-- Partial Fréchet derivative of `taylorLagrangian` with respect to the state `u` for `C³` maps
`q, f, R`. -/
theorem hasFDerivAt_taylorLagrangian_u {Mf Nq Nf : ℕ} {q f : U × M × Z → ℝ} (P : Z → ℝ)
    {R : U × M × Z → StrongDual ℝ V} (Cinv : M →L[ℝ] StrongDual ℝ M)
    (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    {z : Z} {u : U} (vStar vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq)
    (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf)
    (hq : ContDiffAt ℝ 3 q (u, mBar, z))
    (hf : ContDiffAt ℝ 3 f (u, mBar, z))
    (hR : ContDiffAt ℝ 3 R (u, mBar, z)) :
    HasFDerivAt
      (fun u' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z u' vStar vQ uQStar
        eigQ eigQStar vF uFStar eigF eigFStar)
      (taylorLagrangianGradU q f R Cinv mBar mSamples β γ α z u vStar vQ uQStar
        eigQ eigQStar vF uFStar eigF eigFStar) u := by
  have hq0 := (hq.differentiableAt (by simp)).hasFDerivAt.comp u (hasFDerivAt_prodMk3_u u mBar z)
  have hR0 := (apply ℝ ℝ vStar).hasFDerivAt.comp u
    ((hR.differentiableAt (by simp)).hasFDerivAt.comp u (hasFDerivAt_prodMk3_u u mBar z))
  have hpen := hasFDerivAt_taylorSmoothPenalty_along Cinv mBar mSamples β γ α
    (uPath := fun u' : U ↦ u') (vFPath := fun _ : U ↦ vF)
    (lamFPath := fun n _ ↦ eigF.lam n) (psiFPath := fun n _ ↦ eigF.psi n)
    (zPath := fun _ : U ↦ z)
    (Du := ContinuousLinearMap.id ℝ U) (DvF := 0) (DlamF := fun _ ↦ 0)
    (DpsiF := fun _ ↦ 0) (Dz := 0)
    (hf.of_le (by norm_num)) (hR.of_le (by norm_num))
    (hasFDerivAt_id u) (hasFDerivAt_const vF u) (fun _ ↦ hasFDerivAt_const _ _)
    (fun _ ↦ hasFDerivAt_const _ _) (hasFDerivAt_const z u)
  have hbQ := hasFDerivAt_eigenBlockPairing_u Cinv mBar vQ uQStar eigQ eigQStar hq hR
  have hbF := hasFDerivAt_eigenBlockPairing_u Cinv mBar vF uFStar eigF eigFStar hf hR
  have hconst : HasFDerivAt
      (fun _ : U ↦ (1 / 2 : ℝ) * (∑ n : Fin Nq, eigQ.lam n) + P z)
      (0 : StrongDual ℝ U) u := hasFDerivAt_const _ _
  have htot := ((((hq0.fun_add hpen).fun_add hR0).fun_add hbQ).fun_add hbF).fun_add hconst
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun u' ↦ ?_)).congr_fderiv ?_
  · dsimp only [Function.comp_apply]
    simp only [apply_apply]
    rw [taylorLagrangian_def, taylorCostApprox_def]
    ring
  · ext uTilde
    simp [taylorLagrangianGradU_apply, partial3U_apply, inj3U_apply, secondDir_def,
      ContinuousLinearMap.prod_apply]
    ring

/-- **Adjoint equation `eq:vStar` for `v^*`:** stationarity of `taylorLagrangian` with respect to
`u` holds if and only if `v^*` solves `⟨ũ, ∂_{uv} r̄ v^*⟩ = -(⟨ũ, ∂_u q̄ + ...⟩)`. -/
theorem fderiv_taylorLagrangian_u_eq_zero_iff {Mf Nq Nf : ℕ} {q f : U × M × Z → ℝ} (P : Z → ℝ)
    {R : U × M × Z → StrongDual ℝ V} (Cinv : M →L[ℝ] StrongDual ℝ M)
    (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    (z : Z) (u : U) (vStar vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq)
    (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf)
    (hq : ContDiffAt ℝ 3 q (u, mBar, z))
    (hf : ContDiffAt ℝ 3 f (u, mBar, z))
    (hR : ContDiffAt ℝ 3 R (u, mBar, z)) :
    fderiv ℝ (fun u' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z u' vStar vQ uQStar
        eigQ eigQStar vF uFStar eigF eigFStar) u = 0 ↔
      ∀ uTilde : U, partial3U R u mBar z uTilde vStar =
        -(partial3U q u mBar z uTilde +
            taylorMeanWeightF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z *
              partial3U f u mBar z uTilde +
            secondDir R (u, mBar, z)
              (0, taylorSampleDirectionF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z, 0)
              (uTilde, 0, 0) vF +
            secondDir f (u, mBar, z)
              (0, taylorSampleDirectionF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z, 0)
              (uTilde, 0, 0) +
            eigenBlockUGrad q R u vQ mBar z uQStar eigQ eigQStar uTilde +
            eigenBlockUGrad f R u vF mBar z uFStar eigF eigFStar uTilde) := by
  rw [(hasFDerivAt_taylorLagrangian_u P Cinv mBar mSamples β γ α vStar vQ uQStar eigQ eigQStar
    vF uFStar eigF eigFStar hq hf hR).fderiv]
  refine ⟨fun h uTilde ↦ ?_, fun h ↦ ?_⟩
  · have hu := congrArg (fun L : StrongDual ℝ U ↦ L uTilde) h
    rw [taylorLagrangianGradU_apply, zero_apply] at hu
    linarith
  · ext uTilde
    rw [taylorLagrangianGradU_apply, zero_apply, h uTilde]
    ring

/-- Explicit optimization-variable gradient functional `⟨z̃, ∂_z L_2⟩` matching `eq:gradient_z`. -/
def taylorLagrangianGradZ {Mf Nq Nf : ℕ} (q f : U × M × Z → ℝ) (P : Z → ℝ)
    (R : U × M × Z → StrongDual ℝ V) (Cinv : M →L[ℝ] StrongDual ℝ M)
    (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    (z : Z) (u : U) (vStar vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq)
    (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) : StrongDual ℝ Z :=
  let dF := taylorMeanWeightF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z
  let mF := taylorSampleDirectionF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z
  partial3Z q u mBar z + fderiv ℝ P z + dF • partial3Z f u mBar z +
    d2SliceR (inj3Z U M Z) R (u, mBar, z) vF (0, mF, 0) +
    d2Slice (inj3Z U M Z) f (u, mBar, z) (0, mF, 0) +
    (apply ℝ ℝ vStar).comp (partial3Z R u mBar z) +
    eigenBlockZGrad q R u vQ mBar z uQStar eigQ eigQStar +
    eigenBlockZGrad f R u vF mBar z uFStar eigF eigFStar

theorem taylorLagrangianGradZ_def {Mf Nq Nf : ℕ} (q f : U × M × Z → ℝ) (P : Z → ℝ)
    (R : U × M × Z → StrongDual ℝ V) (Cinv : M →L[ℝ] StrongDual ℝ M)
    (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    (z : Z) (u : U) (vStar vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq)
    (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) :
    taylorLagrangianGradZ q f P R Cinv mBar mSamples β γ α z u vStar vQ uQStar
        eigQ eigQStar vF uFStar eigF eigFStar =
      let dF := taylorMeanWeightF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z
      let mF := taylorSampleDirectionF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z
      partial3Z q u mBar z + fderiv ℝ P z + dF • partial3Z f u mBar z +
        d2SliceR (inj3Z U M Z) R (u, mBar, z) vF (0, mF, 0) +
        d2Slice (inj3Z U M Z) f (u, mBar, z) (0, mF, 0) +
        (apply ℝ ℝ vStar).comp (partial3Z R u mBar z) +
        eigenBlockZGrad q R u vQ mBar z uQStar eigQ eigQStar +
        eigenBlockZGrad f R u vF mBar z uFStar eigF eigFStar := by
  rfl

@[simp]
theorem taylorLagrangianGradZ_apply {Mf Nq Nf : ℕ} (q f : U × M × Z → ℝ) (P : Z → ℝ)
    (R : U × M × Z → StrongDual ℝ V) (Cinv : M →L[ℝ] StrongDual ℝ M)
    (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    (z : Z) (u : U) (vStar vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq)
    (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) (zTilde : Z) :
    taylorLagrangianGradZ q f P R Cinv mBar mSamples β γ α z u vStar vQ uQStar
        eigQ eigQStar vF uFStar eigF eigFStar zTilde =
      partial3Z q u mBar z zTilde +
        fderiv ℝ P z zTilde +
        taylorMeanWeightF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z *
          partial3Z f u mBar z zTilde +
        secondDir R (u, mBar, z)
          (0, taylorSampleDirectionF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z, 0)
          (0, 0, zTilde) vF +
        secondDir f (u, mBar, z)
          (0, taylorSampleDirectionF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z, 0)
          (0, 0, zTilde) +
        partial3Z R u mBar z zTilde vStar +
        eigenBlockZGrad q R u vQ mBar z uQStar eigQ eigQStar zTilde +
        eigenBlockZGrad f R u vF mBar z uFStar eigF eigFStar zTilde := by
  simp [taylorLagrangianGradZ_def]

/-- Partial Fréchet derivative of `z' ↦ taylorLagrangian ... z' ...` at `z` for `C³` maps
`q, f, R` and differentiable `P`. -/
theorem hasFDerivAt_taylorLagrangian_z {Mf Nq Nf : ℕ} {q f : U × M × Z → ℝ} {P : Z → ℝ}
    {R : U × M × Z → StrongDual ℝ V} (Cinv : M →L[ℝ] StrongDual ℝ M)
    (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    {z : Z} (u : U) (vStar vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq)
    (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf)
    (hq : ContDiffAt ℝ 3 q (u, mBar, z))
    (hf : ContDiffAt ℝ 3 f (u, mBar, z))
    (hP : DifferentiableAt ℝ P z)
    (hR : ContDiffAt ℝ 3 R (u, mBar, z)) :
    HasFDerivAt
      (fun z' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z' u vStar vQ uQStar
        eigQ eigQStar vF uFStar eigF eigFStar)
      (taylorLagrangianGradZ q f P R Cinv mBar mSamples β γ α z u vStar vQ uQStar
        eigQ eigQStar vF uFStar eigF eigFStar) z := by
  have hq0 := (hq.differentiableAt (by simp)).hasFDerivAt.comp z (hasFDerivAt_prodMk3_z u mBar z)
  have hR0 := (apply ℝ ℝ vStar).hasFDerivAt.comp z
    ((hR.differentiableAt (by simp)).hasFDerivAt.comp z (hasFDerivAt_prodMk3_z u mBar z))
  have hpen := hasFDerivAt_taylorSmoothPenalty_along Cinv mBar mSamples β γ α
    (uPath := fun _ : Z ↦ u) (vFPath := fun _ : Z ↦ vF)
    (lamFPath := fun n _ ↦ eigF.lam n) (psiFPath := fun n _ ↦ eigF.psi n)
    (zPath := fun z' : Z ↦ z')
    (Du := 0) (DvF := 0) (DlamF := fun _ ↦ 0)
    (DpsiF := fun _ ↦ 0) (Dz := ContinuousLinearMap.id ℝ Z)
    (hf.of_le (by norm_num)) (hR.of_le (by norm_num))
    (hasFDerivAt_const u z) (hasFDerivAt_const vF z) (fun _ ↦ hasFDerivAt_const _ _)
    (fun _ ↦ hasFDerivAt_const _ _) (hasFDerivAt_id z)
  have hbQ := hasFDerivAt_eigenBlockPairing_z Cinv mBar vQ uQStar eigQ eigQStar hq hR
  have hbF := hasFDerivAt_eigenBlockPairing_z Cinv mBar vF uFStar eigF eigFStar hf hR
  have hconst : HasFDerivAt (fun _ : Z ↦ (1 / 2 : ℝ) * (∑ n : Fin Nq, eigQ.lam n))
      (0 : StrongDual ℝ Z) z := hasFDerivAt_const _ _
  have htot :=
    (((((hq0.fun_add hP.hasFDerivAt).fun_add hpen).fun_add hR0).fun_add hbQ).fun_add hbF).fun_add
      hconst
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun z' ↦ ?_)).congr_fderiv ?_
  · dsimp only [Function.comp_apply]
    simp only [apply_apply]
    rw [taylorLagrangian_def, taylorCostApprox_def]
    ring
  · ext zTilde
    simp [taylorLagrangianGradZ_apply, partial3Z_apply, inj3Z_apply, secondDir_def,
      ContinuousLinearMap.prod_apply]
    ring

end UZVariations

/-! ### 2. Total Cost-Functional Gradient Theorems Along Solution Curves -/

section GradientTheorems

variable {U V M Z : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Master Lagrangian chain rule along differentiable state, adjoint, eigenpair, and incremental
solution trajectories `z' ↦ (u(z'), vQ(z'), eigQ(z'), vF(z'), eigF(z'))`. -/
theorem hasFDerivAt_taylorLagrangian_along {Mf Nq Nf : ℕ} {q f : U × M × Z → ℝ} {P : Z → ℝ}
    {R : U × M × Z → StrongDual ℝ V} (Cinv : M →L[ℝ] StrongDual ℝ M)
    (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    {z : Z} (vStar : V) (uQStar uFStar : U)
    (eigQStar : EigenBlockDual U V M Nq) (eigFStar : EigenBlockDual U V M Nf)
    {uPath : Z → U} {vQPath : Z → V} {eigQPath : Z → EigenBlockPrimal U V M Nq}
    {vFPath : Z → V} {eigFPath : Z → EigenBlockPrimal U V M Nf}
    {Du : Z →L[ℝ] U} {DvQ : Z →L[ℝ] V}
    {DlamQ : Fin Nq → StrongDual ℝ Z} {DpsiQ : Fin Nq → Z →L[ℝ] M}
    {DuHatQ : Fin Nq → Z →L[ℝ] U} {DvHatQ : Fin Nq → Z →L[ℝ] V}
    {DvF : Z →L[ℝ] V}
    {DlamF : Fin Nf → StrongDual ℝ Z} {DpsiF : Fin Nf → Z →L[ℝ] M}
    {DuHatF : Fin Nf → Z →L[ℝ] U} {DvHatF : Fin Nf → Z →L[ℝ] V}
    (hq : ContDiffAt ℝ 3 q (uPath z, mBar, z))
    (hf : ContDiffAt ℝ 3 f (uPath z, mBar, z))
    (hP : DifferentiableAt ℝ P z)
    (hR : ContDiffAt ℝ 3 R (uPath z, mBar, z))
    (hu : HasFDerivAt uPath Du z) (hvQ : HasFDerivAt vQPath DvQ z)
    (hlamQ : ∀ n, HasFDerivAt (fun z' ↦ (eigQPath z').lam n) (DlamQ n) z)
    (hpsiQ : ∀ n, HasFDerivAt (fun z' ↦ (eigQPath z').psi n) (DpsiQ n) z)
    (huHatQ : ∀ n, HasFDerivAt (fun z' ↦ (eigQPath z').uHat n) (DuHatQ n) z)
    (hvHatQ : ∀ n, HasFDerivAt (fun z' ↦ (eigQPath z').vHat n) (DvHatQ n) z)
    (hvF : HasFDerivAt vFPath DvF z)
    (hlamF : ∀ n, HasFDerivAt (fun z' ↦ (eigFPath z').lam n) (DlamF n) z)
    (hpsiF : ∀ n, HasFDerivAt (fun z' ↦ (eigFPath z').psi n) (DpsiF n) z)
    (huHatF : ∀ n, HasFDerivAt (fun z' ↦ (eigFPath z').uHat n) (DuHatF n) z)
    (hvHatF : ∀ n, HasFDerivAt (fun z' ↦ (eigFPath z').vHat n) (DvHatF n) z) :
    HasFDerivAt
      (fun z' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z' (uPath z') vStar
        (vQPath z') uQStar (eigQPath z') eigQStar (vFPath z') uFStar (eigFPath z') eigFStar)
      (taylorLagrangianGradZ q f P R Cinv mBar mSamples β γ α z (uPath z) vStar
          (vQPath z) uQStar (eigQPath z) eigQStar (vFPath z) uFStar (eigFPath z) eigFStar +
        (taylorLagrangianGradU q f R Cinv mBar mSamples β γ α z (uPath z) vStar
          (vQPath z) uQStar (eigQPath z) eigQStar (vFPath z) uFStar
          (eigFPath z) eigFStar).comp Du +
        (eigenBlockVGrad R (uPath z) mBar z uQStar (eigQPath z) eigQStar).comp DvQ +
        ∑ n : Fin Nq, (1 / 2 - Cinv ((eigQPath z).psi n) (eigQStar.psiStar n)) • DlamQ n +
        ∑ n : Fin Nq,
          (partial3M R (uPath z) mBar z (eigQStar.psiStar n) +
            partial3U R (uPath z) mBar z (eigQStar.uHatStar n)).comp (DvHatQ n) +
        ∑ n : Fin Nq,
          (eigenBlockUHatGrad q R (uPath z) (vQPath z) mBar z
            (eigQStar.psiStar n) (eigQStar.uHatStar n) (eigQStar.vHatStar n)).comp (DuHatQ n) +
        ∑ n : Fin Nq,
          (eigenBlockPsiGrad q R Cinv (uPath z) (vQPath z) mBar z
            (eigQPath z) eigQStar n).comp (DpsiQ n) +
        (partial3M R (uPath z) mBar z
            (taylorSampleDirectionF f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
              (eigFPath z).lam (eigFPath z).psi z) +
          eigenBlockVGrad R (uPath z) mBar z uFStar (eigFPath z) eigFStar).comp DvF +
        ∑ n : Fin Nf,
          (taylorEigenWeightF f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
              (eigFPath z).lam (eigFPath z).psi z n -
            Cinv ((eigFPath z).psi n) (eigFStar.psiStar n)) • DlamF n +
        ∑ n : Fin Nf,
          (partial3M R (uPath z) mBar z (eigFStar.psiStar n) +
            partial3U R (uPath z) mBar z (eigFStar.uHatStar n)).comp (DvHatF n) +
        ∑ n : Fin Nf,
          (eigenBlockUHatGrad f R (uPath z) (vFPath z) mBar z
            (eigFStar.psiStar n) (eigFStar.uHatStar n) (eigFStar.vHatStar n)).comp (DuHatF n) +
        ∑ n : Fin Nf,
          (taylorPsiFCostGrad f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
              (eigFPath z).lam (eigFPath z).psi z n +
            eigenBlockPsiGrad f R Cinv (uPath z) (vFPath z) mBar z
              (eigFPath z) eigFStar n).comp (DpsiF n)) z := by
  let xPath : Z → U × M × Z := fun z' ↦ (uPath z', mBar, z')
  let Dx : Z →L[ℝ] U × M × Z := Du.prod ((0 : Z →L[ℝ] M).prod (ContinuousLinearMap.id ℝ Z))
  have hx : HasFDerivAt xPath Dx z :=
    hu.prodMk ((hasFDerivAt_const mBar z).prodMk (hasFDerivAt_id z))
  have hq0 := (hq.differentiableAt (by simp)).hasFDerivAt.comp z hx
  have hlamQ_sum : HasFDerivAt (fun z' ↦ (1 / 2 : ℝ) * ∑ n : Fin Nq, (eigQPath z').lam n)
      ((1 / 2 : ℝ) • ∑ n : Fin Nq, DlamQ n) z :=
    (HasFDerivAt.fun_sum fun n _ ↦ hlamQ n).const_mul (1 / 2 : ℝ)
  have hpen := hasFDerivAt_taylorSmoothPenalty_along Cinv mBar mSamples β γ α
    (uPath := uPath) (vFPath := vFPath)
    (lamFPath := fun n z' ↦ (eigFPath z').lam n) (psiFPath := fun n z' ↦ (eigFPath z').psi n)
    (zPath := fun z' ↦ z')
    (hf.of_le (by norm_num)) (hR.of_le (by norm_num)) hu hvF hlamF hpsiF (hasFDerivAt_id z)
  have hR0 := (apply ℝ ℝ vStar).hasFDerivAt.comp z
    ((hR.differentiableAt (by simp)).hasFDerivAt.comp z hx)
  have hbQ := hasFDerivAt_eigenBlockPairing_along Cinv mBar uQStar eigQStar
    (zPath := fun z' ↦ z') hq hR hu (hasFDerivAt_id z) hvQ hlamQ hpsiQ huHatQ hvHatQ
  have hbF := hasFDerivAt_eigenBlockPairing_along Cinv mBar uFStar eigFStar
    (zPath := fun z' ↦ z') hf hR hu (hasFDerivAt_id z) hvF hlamF hpsiF huHatF hvHatF
  have htot :=
    (((((hq0.fun_add hlamQ_sum).fun_add hP.hasFDerivAt).fun_add hpen).fun_add hR0).fun_add
      hbQ).fun_add hbF
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun z' ↦ ?_)).congr_fderiv ?_
  · dsimp only [Function.comp_apply, xPath]
    simp only [apply_apply]
    rw [taylorLagrangian_def, taylorCostApprox_def]
  · ext zTilde
    have hsplit_dx : (Du zTilde, (0 : M), zTilde) =
        (Du zTilde, (0 : M), (0 : Z)) + ((0 : U), (0 : M), zTilde) := by ext <;> simp
    have hq_dx : fderiv ℝ q (uPath z, mBar, z) (Du zTilde, 0, zTilde) =
        partial3U q (uPath z) mBar z (Du zTilde) + partial3Z q (uPath z) mBar z zTilde := by
      rw [hsplit_dx, map_add, partial3U_apply, partial3Z_apply]
    have hR_dx : fderiv ℝ R (uPath z, mBar, z) (Du zTilde, 0, zTilde) vStar =
        partial3U R (uPath z) mBar z (Du zTilde) vStar +
        partial3Z R (uPath z) mBar z zTilde vStar := by
      rw [hsplit_dx, map_add, add_apply, partial3U_apply, partial3Z_apply]
    have hRm_dx :
        fderiv ℝ (fderiv ℝ R) (uPath z, mBar, z)
            (0, taylorSampleDirectionF f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
              (eigFPath z).lam (eigFPath z).psi z, 0)
            (Du zTilde, 0, zTilde) (vFPath z) =
          secondDir R (uPath z, mBar, z)
              (0, taylorSampleDirectionF f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
                (eigFPath z).lam (eigFPath z).psi z, 0) (Du zTilde, 0, 0) (vFPath z) +
            secondDir R (uPath z, mBar, z)
              (0, taylorSampleDirectionF f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
                (eigFPath z).lam (eigFPath z).psi z, 0) (0, 0, zTilde) (vFPath z) := by
      rw [← secondDir_def R, hsplit_dx, secondDir_add_right, add_apply]
    have hfm_dx :
        fderiv ℝ (fderiv ℝ f) (uPath z, mBar, z)
            (0, taylorSampleDirectionF f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
              (eigFPath z).lam (eigFPath z).psi z, 0)
            (Du zTilde, 0, zTilde) =
          secondDir f (uPath z, mBar, z)
              (0, taylorSampleDirectionF f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
                (eigFPath z).lam (eigFPath z).psi z, 0) (Du zTilde, 0, 0) +
            secondDir f (uPath z, mBar, z)
              (0, taylorSampleDirectionF f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
                (eigFPath z).lam (eigFPath z).psi z, 0) (0, 0, zTilde) := by
      rw [← secondDir_def f, hsplit_dx, secondDir_add_right]
    have hQeta : (⟨fun n ↦ (eigQPath z).lam n, fun n ↦ (eigQPath z).psi n,
        fun n ↦ (eigQPath z).uHat n, fun n ↦ (eigQPath z).vHat n⟩ :
        EigenBlockPrimal U V M Nq) = eigQPath z := rfl
    have hFeta : (⟨fun n ↦ (eigFPath z).lam n, fun n ↦ (eigFPath z).psi n,
        fun n ↦ (eigFPath z).uHat n, fun n ↦ (eigFPath z).vHat n⟩ :
        EigenBlockPrimal U V M Nf) = eigFPath z := rfl
    simp only [add_apply, smul_apply, sum_apply, comp_apply, apply_apply,
      ContinuousLinearMap.prod_apply, zero_apply, id_apply, smul_eq_mul,
      taylorLagrangianGradZ_apply, taylorLagrangianGradU_apply, Dx, hQeta, hFeta]
    rw [hq_dx, hR_dx, hRm_dx, hfm_dx]
    simp only [Finset.mul_sum, Finset.sum_add_distrib, neg_mul]
    have hsumQ : (∑ x : Fin Nq, (1 / 2 : ℝ) * (DlamQ x) zTilde) +
        ∑ x : Fin Nq, -(Cinv ((eigQPath z).psi x) (eigQStar.psiStar x) * (DlamQ x) zTilde) =
        ∑ x : Fin Nq, (1 / 2 - Cinv ((eigQPath z).psi x) (eigQStar.psiStar x)) *
          (DlamQ x) zTilde := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    have hsumF : (∑ x : Fin Nf, taylorEigenWeightF f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
          (fun n ↦ (eigFPath z).lam n) (fun n ↦ (eigFPath z).psi n) z x * (DlamF x) zTilde) +
        ∑ x : Fin Nf, -(Cinv ((eigFPath z).psi x) (eigFStar.psiStar x) * (DlamF x) zTilde) =
        ∑ x : Fin Nf, (taylorEigenWeightF f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
            (eigFPath z).lam (eigFPath z).psi z x -
          Cinv ((eigFPath z).psi x) (eigFStar.psiStar x)) * (DlamF x) zTilde := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    linear_combination hsumQ + hsumF

/-- **Full-stationarity gradient theorem:** if differentiable trajectories `(u, vQ, eigQ, vF, eigF)`
solve all primal PDE, adjoint, generalized eigenpair, `C⁻¹`-orthonormality, and incremental
equations near `z`, and **every** primal variation of `taylorLagrangian` vanishes at `z`
(including the `ψ_n^f` variation), then the total Fréchet derivative of `E(z)` at `z` equals
`taylorLagrangianGradZ`. -/
theorem taylorCostApprox_gradient_eq_of_stationary {Mf Nq Nf : ℕ} {q f : U × M × Z → ℝ}
    {P : Z → ℝ} {R : U × M × Z → StrongDual ℝ V} (Cinv : M →L[ℝ] StrongDual ℝ M)
    (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    {z : Z} (vStar : V) (uQStar uFStar : U)
    (eigQStar : EigenBlockDual U V M Nq) (eigFStar : EigenBlockDual U V M Nf)
    {uPath : Z → U} {vQPath : Z → V} {eigQPath : Z → EigenBlockPrimal U V M Nq}
    {vFPath : Z → V} {eigFPath : Z → EigenBlockPrimal U V M Nf}
    {Du : Z →L[ℝ] U} {DvQ : Z →L[ℝ] V}
    {DlamQ : Fin Nq → StrongDual ℝ Z} {DpsiQ : Fin Nq → Z →L[ℝ] M}
    {DuHatQ : Fin Nq → Z →L[ℝ] U} {DvHatQ : Fin Nq → Z →L[ℝ] V}
    {DvF : Z →L[ℝ] V}
    {DlamF : Fin Nf → StrongDual ℝ Z} {DpsiF : Fin Nf → Z →L[ℝ] M}
    {DuHatF : Fin Nf → Z →L[ℝ] U} {DvHatF : Fin Nf → Z →L[ℝ] V}
    (hq : ContDiffAt ℝ 3 q (uPath z, mBar, z))
    (hf : ContDiffAt ℝ 3 f (uPath z, mBar, z))
    (hP : DifferentiableAt ℝ P z)
    (hR : ContDiffAt ℝ 3 R (uPath z, mBar, z))
    (hu : HasFDerivAt uPath Du z) (hvQ : HasFDerivAt vQPath DvQ z)
    (hlamQ : ∀ n, HasFDerivAt (fun z' ↦ (eigQPath z').lam n) (DlamQ n) z)
    (hpsiQ : ∀ n, HasFDerivAt (fun z' ↦ (eigQPath z').psi n) (DpsiQ n) z)
    (huHatQ : ∀ n, HasFDerivAt (fun z' ↦ (eigQPath z').uHat n) (DuHatQ n) z)
    (hvHatQ : ∀ n, HasFDerivAt (fun z' ↦ (eigQPath z').vHat n) (DvHatQ n) z)
    (hvF : HasFDerivAt vFPath DvF z)
    (hlamF : ∀ n, HasFDerivAt (fun z' ↦ (eigFPath z').lam n) (DlamF n) z)
    (hpsiF : ∀ n, HasFDerivAt (fun z' ↦ (eigFPath z').psi n) (DpsiF n) z)
    (huHatF : ∀ n, HasFDerivAt (fun z' ↦ (eigFPath z').uHat n) (DuHatF n) z)
    (hvHatF : ∀ n, HasFDerivAt (fun z' ↦ (eigFPath z').vHat n) (DvHatF n) z)
    (hstate : ∀ᶠ z' in 𝓝 z, R (uPath z', mBar, z') = 0)
    (hadjQ : ∀ᶠ z' in 𝓝 z, ∀ uTilde : U,
      partial3U R (uPath z') mBar z' uTilde (vQPath z') = -partial3U q (uPath z') mBar z' uTilde)
    (heigQ : ∀ᶠ z' in 𝓝 z, ∀ (n : Fin Nq) (mTilde : M),
      hessianAction3 q R (uPath z') (vQPath z') mBar z'
          ((eigQPath z').uHat n) ((eigQPath z').vHat n) ((eigQPath z').psi n) mTilde =
        (eigQPath z').lam n * Cinv ((eigQPath z').psi n) mTilde)
    (horthQ : ∀ᶠ z' in 𝓝 z, IsCInvOrthonormal Cinv (eigQPath z').psi)
    (hincFwdQ : ∀ᶠ z' in 𝓝 z, ∀ (n : Fin Nq) (vTilde : V),
      partial3U R (uPath z') mBar z' ((eigQPath z').uHat n) vTilde =
        -partial3M R (uPath z') mBar z' ((eigQPath z').psi n) vTilde)
    (hincAdjQ : ∀ᶠ z' in 𝓝 z, ∀ (n : Fin Nq) (uTilde : U),
      partial3U R (uPath z') mBar z' uTilde ((eigQPath z').vHat n) =
        -(secondDir R (uPath z', mBar, z') ((eigQPath z').uHat n, 0, 0)
              (uTilde, 0, 0) (vQPath z') +
            secondDir q (uPath z', mBar, z') ((eigQPath z').uHat n, 0, 0) (uTilde, 0, 0) +
            secondDir R (uPath z', mBar, z') (0, (eigQPath z').psi n, 0)
              (uTilde, 0, 0) (vQPath z') +
            secondDir q (uPath z', mBar, z') (0, (eigQPath z').psi n, 0) (uTilde, 0, 0)))
    (hadjF : ∀ᶠ z' in 𝓝 z, ∀ uTilde : U,
      partial3U R (uPath z') mBar z' uTilde (vFPath z') = -partial3U f (uPath z') mBar z' uTilde)
    (heigF : ∀ᶠ z' in 𝓝 z, ∀ (n : Fin Nf) (mTilde : M),
      hessianAction3 f R (uPath z') (vFPath z') mBar z'
          ((eigFPath z').uHat n) ((eigFPath z').vHat n) ((eigFPath z').psi n) mTilde =
        (eigFPath z').lam n * Cinv ((eigFPath z').psi n) mTilde)
    (horthF : ∀ᶠ z' in 𝓝 z, IsCInvOrthonormal Cinv (eigFPath z').psi)
    (hincFwdF : ∀ᶠ z' in 𝓝 z, ∀ (n : Fin Nf) (vTilde : V),
      partial3U R (uPath z') mBar z' ((eigFPath z').uHat n) vTilde =
        -partial3M R (uPath z') mBar z' ((eigFPath z').psi n) vTilde)
    (hincAdjF : ∀ᶠ z' in 𝓝 z, ∀ (n : Fin Nf) (uTilde : U),
      partial3U R (uPath z') mBar z' uTilde ((eigFPath z').vHat n) =
        -(secondDir R (uPath z', mBar, z') ((eigFPath z').uHat n, 0, 0)
              (uTilde, 0, 0) (vFPath z') +
            secondDir f (uPath z', mBar, z') ((eigFPath z').uHat n, 0, 0) (uTilde, 0, 0) +
            secondDir R (uPath z', mBar, z') (0, (eigFPath z').psi n, 0)
              (uTilde, 0, 0) (vFPath z') +
            secondDir f (uPath z', mBar, z') (0, (eigFPath z').psi n, 0) (uTilde, 0, 0)))
    (hstatU : fderiv ℝ (fun u' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z u' vStar
      (vQPath z) uQStar (eigQPath z) eigQStar (vFPath z) uFStar (eigFPath z) eigFStar)
      (uPath z) = 0)
    (hstatVQ : fderiv ℝ (fun vQ' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z (uPath z)
      vStar vQ' uQStar (eigQPath z) eigQStar (vFPath z) uFStar (eigFPath z) eigFStar)
      (vQPath z) = 0)
    (hstatLamQ : ∀ n, deriv (fun lam' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z
      (uPath z) vStar (vQPath z) uQStar
      { eigQPath z with lam := Function.update (eigQPath z).lam n lam' } eigQStar
      (vFPath z) uFStar (eigFPath z) eigFStar) ((eigQPath z).lam n) = 0)
    (hstatVHatQ : ∀ n, fderiv ℝ (fun vHat' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z
      (uPath z) vStar (vQPath z) uQStar
      { eigQPath z with vHat := Function.update (eigQPath z).vHat n vHat' } eigQStar
      (vFPath z) uFStar (eigFPath z) eigFStar) ((eigQPath z).vHat n) = 0)
    (hstatUHatQ : ∀ n, fderiv ℝ (fun uHat' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z
      (uPath z) vStar (vQPath z) uQStar
      { eigQPath z with uHat := Function.update (eigQPath z).uHat n uHat' } eigQStar
      (vFPath z) uFStar (eigFPath z) eigFStar) ((eigQPath z).uHat n) = 0)
    (hstatPsiQ : ∀ n, fderiv ℝ (fun psi' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z
      (uPath z) vStar (vQPath z) uQStar
      { eigQPath z with psi := Function.update (eigQPath z).psi n psi' } eigQStar
      (vFPath z) uFStar (eigFPath z) eigFStar) ((eigQPath z).psi n) = 0)
    (hstatVF : fderiv ℝ (fun vF' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z (uPath z)
      vStar (vQPath z) uQStar (eigQPath z) eigQStar vF' uFStar (eigFPath z) eigFStar)
      (vFPath z) = 0)
    (hstatLamF : ∀ n, deriv (fun lam' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z
      (uPath z) vStar (vQPath z) uQStar (eigQPath z) eigQStar (vFPath z) uFStar
      { eigFPath z with lam := Function.update (eigFPath z).lam n lam' } eigFStar)
      ((eigFPath z).lam n) = 0)
    (hstatVHatF : ∀ n, fderiv ℝ (fun vHat' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z
      (uPath z) vStar (vQPath z) uQStar (eigQPath z) eigQStar (vFPath z) uFStar
      { eigFPath z with vHat := Function.update (eigFPath z).vHat n vHat' } eigFStar)
      ((eigFPath z).vHat n) = 0)
    (hstatUHatF : ∀ n, fderiv ℝ (fun uHat' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z
      (uPath z) vStar (vQPath z) uQStar (eigQPath z) eigQStar (vFPath z) uFStar
      { eigFPath z with uHat := Function.update (eigFPath z).uHat n uHat' } eigFStar)
      ((eigFPath z).uHat n) = 0)
    (hstatPsiF : ∀ n, fderiv ℝ (fun psi' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z
      (uPath z) vStar (vQPath z) uQStar (eigQPath z) eigQStar (vFPath z) uFStar
      { eigFPath z with psi := Function.update (eigFPath z).psi n psi' } eigFStar)
      ((eigFPath z).psi n) = 0) :
    HasFDerivAt
      (fun z' ↦ taylorCostApprox q f P R Cinv mBar mSamples β γ α (uPath z') (vFPath z')
        (eigQPath z').lam (eigFPath z').lam (eigFPath z').psi z')
      (taylorLagrangianGradZ q f P R Cinv mBar mSamples β γ α z (uPath z) vStar (vQPath z) uQStar
        (eigQPath z) eigQStar (vFPath z) uFStar (eigFPath z) eigFStar) z := by
  have hev :
      (fun z' ↦ taylorCostApprox q f P R Cinv mBar mSamples β γ α (uPath z') (vFPath z')
        (eigQPath z').lam (eigFPath z').lam (eigFPath z').psi z') =ᶠ[𝓝 z]
      fun z' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z' (uPath z') vStar
        (vQPath z') uQStar (eigQPath z') eigQStar (vFPath z') uFStar (eigFPath z') eigFStar := by
    filter_upwards [hstate, hadjQ, heigQ, horthQ, hincFwdQ, hincAdjQ, hadjF, heigF, horthF,
      hincFwdF, hincAdjF] with z' hs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    exact (taylorLagrangian_eq_taylorCostApprox q f P R Cinv mBar mSamples β γ α vStar uQStar
      eigQStar uFStar eigFStar hs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).symm
  have hL := hasFDerivAt_taylorLagrangian_along Cinv mBar mSamples β γ α vStar uQStar uFStar
    eigQStar eigFStar hq hf hP hR hu hvQ hlamQ hpsiQ huHatQ hvHatQ hvF hlamF hpsiF huHatF hvHatF
  rw [(hasFDerivAt_taylorLagrangian_u P Cinv mBar mSamples β γ α vStar (vQPath z) uQStar
    (eigQPath z) eigQStar (vFPath z) uFStar (eigFPath z) eigFStar hq hf hR).fderiv] at hstatU
  rw [(hasFDerivAt_taylorLagrangian_vQ q f P R Cinv mBar mSamples β γ α z (uPath z) vStar
    (vQPath z) uQStar (eigQPath z) eigQStar (vFPath z) uFStar (eigFPath z) eigFStar).fderiv]
    at hstatVQ
  have hlamQ0 : ∀ n, 1 / 2 - Cinv ((eigQPath z).psi n) (eigQStar.psiStar n) = 0 := fun n ↦ by
    have hd := hstatLamQ n
    rw [(hasDerivAt_taylorLagrangian_lamQ q f P R Cinv mBar mSamples β γ α z (uPath z) vStar
      (vQPath z) uQStar (eigQPath z) eigQStar (vFPath z) uFStar (eigFPath z) eigFStar n).deriv]
      at hd
    exact hd
  have hvHatQ0 : ∀ n, partial3M R (uPath z) mBar z (eigQStar.psiStar n) +
      partial3U R (uPath z) mBar z (eigQStar.uHatStar n) = 0 := fun n ↦ by
    have hd := hstatVHatQ n
    rwa [(hasFDerivAt_taylorLagrangian_vHatQ q f P R Cinv mBar mSamples β γ α z (uPath z) vStar
      (vQPath z) uQStar (eigQPath z) eigQStar (vFPath z) uFStar (eigFPath z) eigFStar n).fderiv]
      at hd
  have huHatQ0 : ∀ n, eigenBlockUHatGrad q R (uPath z) (vQPath z) mBar z
      (eigQStar.psiStar n) (eigQStar.uHatStar n) (eigQStar.vHatStar n) = 0 := fun n ↦ by
    have hd := hstatUHatQ n
    rwa [(hasFDerivAt_taylorLagrangian_uHatQ f P Cinv mBar mSamples β γ α vStar (vQPath z) uQStar
      (eigQPath z) eigQStar (vFPath z) uFStar (eigFPath z) eigFStar n
      (hq.of_le (by norm_num)) (hR.of_le (by norm_num))).fderiv] at hd
  have hpsiQ0 : ∀ n, eigenBlockPsiGrad q R Cinv (uPath z) (vQPath z) mBar z
      (eigQPath z) eigQStar n = 0 := fun n ↦ by
    have hd := hstatPsiQ n
    rwa [(hasFDerivAt_taylorLagrangian_psiQ f P Cinv mBar mSamples β γ α vStar (vQPath z) uQStar
      (eigQPath z) eigQStar (vFPath z) uFStar (eigFPath z) eigFStar n
      (hq.of_le (by norm_num)) (hR.of_le (by norm_num))).fderiv] at hd
  rw [(hasFDerivAt_taylorLagrangian_vF q f P R Cinv mBar mSamples β γ α z (uPath z) vStar
    (vQPath z) uQStar (eigQPath z) eigQStar (vFPath z) uFStar (eigFPath z) eigFStar).fderiv]
    at hstatVF
  have hlamF0 : ∀ n, taylorEigenWeightF f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
      (eigFPath z).lam (eigFPath z).psi z n -
      Cinv ((eigFPath z).psi n) (eigFStar.psiStar n) = 0 := fun n ↦ by
    have hd := hstatLamF n
    rw [(hasDerivAt_taylorLagrangian_lamF q f P R Cinv mBar mSamples β γ α z (uPath z) vStar
      (vQPath z) uQStar (eigQPath z) eigQStar (vFPath z) uFStar (eigFPath z) eigFStar n).deriv]
      at hd
    exact hd
  have hvHatF0 : ∀ n, partial3M R (uPath z) mBar z (eigFStar.psiStar n) +
      partial3U R (uPath z) mBar z (eigFStar.uHatStar n) = 0 := fun n ↦ by
    have hd := hstatVHatF n
    rwa [(hasFDerivAt_taylorLagrangian_vHatF q f P R Cinv mBar mSamples β γ α z (uPath z) vStar
      (vQPath z) uQStar (eigQPath z) eigQStar (vFPath z) uFStar (eigFPath z) eigFStar n).fderiv]
      at hd
  have huHatF0 : ∀ n, eigenBlockUHatGrad f R (uPath z) (vFPath z) mBar z
      (eigFStar.psiStar n) (eigFStar.uHatStar n) (eigFStar.vHatStar n) = 0 := fun n ↦ by
    have hd := hstatUHatF n
    rwa [(hasFDerivAt_taylorLagrangian_uHatF q P Cinv mBar mSamples β γ α vStar (vQPath z) uQStar
      (eigQPath z) eigQStar (vFPath z) uFStar (eigFPath z) eigFStar n
      (hf.of_le (by norm_num)) (hR.of_le (by norm_num))).fderiv] at hd
  have hpsiF0 : ∀ n, taylorPsiFCostGrad f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
      (eigFPath z).lam (eigFPath z).psi z n +
      eigenBlockPsiGrad f R Cinv (uPath z) (vFPath z) mBar z (eigFPath z) eigFStar n = 0 :=
    fun n ↦ by
      have hd := hstatPsiF n
      rwa [(hasFDerivAt_taylorLagrangian_psiF q P Cinv mBar mSamples β γ α vStar (vQPath z) uQStar
        (eigQPath z) eigQStar (vFPath z) uFStar (eigFPath z) eigFStar n
        (hf.of_le (by norm_num)) (hR.of_le (by norm_num))).fderiv] at hd
  refine (hL.congr_of_eventuallyEq hev).congr_fderiv ?_
  simp only [hstatU, hstatVQ, hlamQ0, hvHatQ0, huHatQ0, hpsiQ0, hstatVF, hlamF0, hvHatF0,
    huHatF0, hpsiF0, zero_comp, zero_smul, Finset.sum_const_zero, add_zero]

/-- **Algorithm 3 cost-gradient identity with explicit eigenvector-sensitivity remainder.**
Under the exact Algorithm 3 multiplier choices (`lamQStar = 0`, `1/2` `q`-weights, `eq:uStar_q`,
`lamFStar = 0`, `c_n^f` `f`-weights, `eq:uStar_f`, and `eq:vStar`), the Fréchet derivative of
`E(z)` at `z` equals `taylorLagrangianGradZ` plus
`∑ n, (taylorPsiFCostGrad ... n).comp (DpsiF n)`. -/
theorem taylorCostApprox_gradient_eq_of_alg3_weights {Mf Nq Nf : ℕ} {q f : U × M × Z → ℝ}
    {P : Z → ℝ} {R : U × M × Z → StrongDual ℝ V} {Cinv : M →L[ℝ] StrongDual ℝ M}
    (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    {z : Z} (vStar : V) (uQStar uFStar : U)
    (eigQStar : EigenBlockDual U V M Nq) (eigFStar : EigenBlockDual U V M Nf)
    {uPath : Z → U} {vQPath : Z → V} {eigQPath : Z → EigenBlockPrimal U V M Nq}
    {vFPath : Z → V} {eigFPath : Z → EigenBlockPrimal U V M Nf}
    {Du : Z →L[ℝ] U} {DvQ : Z →L[ℝ] V}
    {DlamQ : Fin Nq → StrongDual ℝ Z} {DpsiQ : Fin Nq → Z →L[ℝ] M}
    {DuHatQ : Fin Nq → Z →L[ℝ] U} {DvHatQ : Fin Nq → Z →L[ℝ] V}
    {DvF : Z →L[ℝ] V}
    {DlamF : Fin Nf → StrongDual ℝ Z} {DpsiF : Fin Nf → Z →L[ℝ] M}
    {DuHatF : Fin Nf → Z →L[ℝ] U} {DvHatF : Fin Nf → Z →L[ℝ] V}
    (hq : ContDiffAt ℝ 3 q (uPath z, mBar, z))
    (hf : ContDiffAt ℝ 3 f (uPath z, mBar, z))
    (hP : DifferentiableAt ℝ P z)
    (hR : ContDiffAt ℝ 3 R (uPath z, mBar, z))
    (hCinv : ∀ m₁ m₂ : M, Cinv m₁ m₂ = Cinv m₂ m₁)
    (hu : HasFDerivAt uPath Du z) (hvQ : HasFDerivAt vQPath DvQ z)
    (hlamQ : ∀ n, HasFDerivAt (fun z' ↦ (eigQPath z').lam n) (DlamQ n) z)
    (hpsiQ : ∀ n, HasFDerivAt (fun z' ↦ (eigQPath z').psi n) (DpsiQ n) z)
    (huHatQ : ∀ n, HasFDerivAt (fun z' ↦ (eigQPath z').uHat n) (DuHatQ n) z)
    (hvHatQ : ∀ n, HasFDerivAt (fun z' ↦ (eigQPath z').vHat n) (DvHatQ n) z)
    (hvF : HasFDerivAt vFPath DvF z)
    (hlamF : ∀ n, HasFDerivAt (fun z' ↦ (eigFPath z').lam n) (DlamF n) z)
    (hpsiF : ∀ n, HasFDerivAt (fun z' ↦ (eigFPath z').psi n) (DpsiF n) z)
    (huHatF : ∀ n, HasFDerivAt (fun z' ↦ (eigFPath z').uHat n) (DuHatF n) z)
    (hvHatF : ∀ n, HasFDerivAt (fun z' ↦ (eigFPath z').vHat n) (DvHatF n) z)
    (hstate : ∀ᶠ z' in 𝓝 z, R (uPath z', mBar, z') = 0)
    (hadjQ : ∀ᶠ z' in 𝓝 z, ∀ uTilde : U,
      partial3U R (uPath z') mBar z' uTilde (vQPath z') = -partial3U q (uPath z') mBar z' uTilde)
    (heigQ : ∀ᶠ z' in 𝓝 z, ∀ (n : Fin Nq) (mTilde : M),
      hessianAction3 q R (uPath z') (vQPath z') mBar z'
          ((eigQPath z').uHat n) ((eigQPath z').vHat n) ((eigQPath z').psi n) mTilde =
        (eigQPath z').lam n * Cinv ((eigQPath z').psi n) mTilde)
    (horthQ : ∀ᶠ z' in 𝓝 z, IsCInvOrthonormal Cinv (eigQPath z').psi)
    (hincFwdQ : ∀ᶠ z' in 𝓝 z, ∀ (n : Fin Nq) (vTilde : V),
      partial3U R (uPath z') mBar z' ((eigQPath z').uHat n) vTilde =
        -partial3M R (uPath z') mBar z' ((eigQPath z').psi n) vTilde)
    (hincAdjQ : ∀ᶠ z' in 𝓝 z, ∀ (n : Fin Nq) (uTilde : U),
      partial3U R (uPath z') mBar z' uTilde ((eigQPath z').vHat n) =
        -(secondDir R (uPath z', mBar, z') ((eigQPath z').uHat n, 0, 0)
              (uTilde, 0, 0) (vQPath z') +
            secondDir q (uPath z', mBar, z') ((eigQPath z').uHat n, 0, 0) (uTilde, 0, 0) +
            secondDir R (uPath z', mBar, z') (0, (eigQPath z').psi n, 0)
              (uTilde, 0, 0) (vQPath z') +
            secondDir q (uPath z', mBar, z') (0, (eigQPath z').psi n, 0) (uTilde, 0, 0)))
    (hadjF : ∀ᶠ z' in 𝓝 z, ∀ uTilde : U,
      partial3U R (uPath z') mBar z' uTilde (vFPath z') = -partial3U f (uPath z') mBar z' uTilde)
    (heigF : ∀ᶠ z' in 𝓝 z, ∀ (n : Fin Nf) (mTilde : M),
      hessianAction3 f R (uPath z') (vFPath z') mBar z'
          ((eigFPath z').uHat n) ((eigFPath z').vHat n) ((eigFPath z').psi n) mTilde =
        (eigFPath z').lam n * Cinv ((eigFPath z').psi n) mTilde)
    (horthF : ∀ᶠ z' in 𝓝 z, IsCInvOrthonormal Cinv (eigFPath z').psi)
    (hincFwdF : ∀ᶠ z' in 𝓝 z, ∀ (n : Fin Nf) (vTilde : V),
      partial3U R (uPath z') mBar z' ((eigFPath z').uHat n) vTilde =
        -partial3M R (uPath z') mBar z' ((eigFPath z').psi n) vTilde)
    (hincAdjF : ∀ᶠ z' in 𝓝 z, ∀ (n : Fin Nf) (uTilde : U),
      partial3U R (uPath z') mBar z' uTilde ((eigFPath z').vHat n) =
        -(secondDir R (uPath z', mBar, z') ((eigFPath z').uHat n, 0, 0)
              (uTilde, 0, 0) (vFPath z') +
            secondDir f (uPath z', mBar, z') ((eigFPath z').uHat n, 0, 0) (uTilde, 0, 0) +
            secondDir R (uPath z', mBar, z') (0, (eigFPath z').psi n, 0)
              (uTilde, 0, 0) (vFPath z') +
            secondDir f (uPath z', mBar, z') (0, (eigFPath z').psi n, 0) (uTilde, 0, 0)))
    (hlamStarQ : eigQStar.lamStar = 0)
    (hpsiStarQ : ∀ n, eigQStar.psiStar n = (1 / 2 : ℝ) • (eigQPath z).psi n)
    (huHatStarQ : ∀ n, eigQStar.uHatStar n = (1 / 2 : ℝ) • (eigQPath z).uHat n)
    (hvHatStarQ : ∀ n, eigQStar.vHatStar n = (1 / 2 : ℝ) • (eigQPath z).vHat n)
    (huQStar : ∀ vTilde : V,
      partial3U R (uPath z) mBar z uQStar vTilde =
        -(∑ n : Fin Nq,
            (secondDir R (uPath z, mBar, z) ((eigQPath z).uHat n, 0, 0)
                (0, eigQStar.psiStar n, 0) vTilde +
              secondDir R (uPath z, mBar, z) (0, (eigQPath z).psi n, 0)
                (0, eigQStar.psiStar n, 0) vTilde)) -
          (∑ n : Fin Nq,
            (secondDir R (uPath z, mBar, z) ((eigQPath z).uHat n, 0, 0)
                (eigQStar.uHatStar n, 0, 0) vTilde +
              secondDir R (uPath z, mBar, z) (0, (eigQPath z).psi n, 0)
                (eigQStar.uHatStar n, 0, 0) vTilde)))
    (hlamStarF : eigFStar.lamStar = 0)
    (hpsiStarF : ∀ n, eigFStar.psiStar n =
      taylorEigenWeightF f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
        (eigFPath z).lam (eigFPath z).psi z n • (eigFPath z).psi n)
    (huHatStarF : ∀ n, eigFStar.uHatStar n =
      taylorEigenWeightF f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
        (eigFPath z).lam (eigFPath z).psi z n • (eigFPath z).uHat n)
    (hvHatStarF : ∀ n, eigFStar.vHatStar n =
      taylorEigenWeightF f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
        (eigFPath z).lam (eigFPath z).psi z n • (eigFPath z).vHat n)
    (huFStar : ∀ vTilde : V,
      partial3U R (uPath z) mBar z uFStar vTilde =
        -(∑ n : Fin Nf,
            (secondDir R (uPath z, mBar, z) ((eigFPath z).uHat n, 0, 0)
                (0, eigFStar.psiStar n, 0) vTilde +
              secondDir R (uPath z, mBar, z) (0, (eigFPath z).psi n, 0)
                (0, eigFStar.psiStar n, 0) vTilde)) -
          (∑ n : Fin Nf,
            (secondDir R (uPath z, mBar, z) ((eigFPath z).uHat n, 0, 0)
                (eigFStar.uHatStar n, 0, 0) vTilde +
              secondDir R (uPath z, mBar, z) (0, (eigFPath z).psi n, 0)
                (eigFStar.uHatStar n, 0, 0) vTilde)) -
          partial3M R (uPath z) mBar z
            (taylorSampleDirectionF f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
              (eigFPath z).lam (eigFPath z).psi z) vTilde)
    (hvStar : ∀ uTilde : U, partial3U R (uPath z) mBar z uTilde vStar =
      -(partial3U q (uPath z) mBar z uTilde +
          taylorMeanWeightF f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
            (eigFPath z).lam (eigFPath z).psi z * partial3U f (uPath z) mBar z uTilde +
          secondDir R (uPath z, mBar, z)
            (0, taylorSampleDirectionF f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
              (eigFPath z).lam (eigFPath z).psi z, 0) (uTilde, 0, 0) (vFPath z) +
          secondDir f (uPath z, mBar, z)
            (0, taylorSampleDirectionF f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
              (eigFPath z).lam (eigFPath z).psi z, 0) (uTilde, 0, 0) +
          eigenBlockUGrad q R (uPath z) (vQPath z) mBar z uQStar (eigQPath z) eigQStar uTilde +
          eigenBlockUGrad f R (uPath z) (vFPath z) mBar z uFStar (eigFPath z) eigFStar uTilde)) :
    HasFDerivAt
      (fun z' ↦ taylorCostApprox q f P R Cinv mBar mSamples β γ α (uPath z') (vFPath z')
        (eigQPath z').lam (eigFPath z').lam (eigFPath z').psi z')
      (taylorLagrangianGradZ q f P R Cinv mBar mSamples β γ α z (uPath z) vStar (vQPath z) uQStar
          (eigQPath z) eigQStar (vFPath z) uFStar (eigFPath z) eigFStar +
        ∑ n : Fin Nf,
          (taylorPsiFCostGrad f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
            (eigFPath z).lam (eigFPath z).psi z n).comp (DpsiF n)) z := by
  have hev :
      (fun z' ↦ taylorCostApprox q f P R Cinv mBar mSamples β γ α (uPath z') (vFPath z')
        (eigQPath z').lam (eigFPath z').lam (eigFPath z').psi z') =ᶠ[𝓝 z]
      fun z' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z' (uPath z') vStar
        (vQPath z') uQStar (eigQPath z') eigQStar (vFPath z') uFStar (eigFPath z') eigFStar := by
    filter_upwards [hstate, hadjQ, heigQ, horthQ, hincFwdQ, hincAdjQ, hadjF, heigF, horthF,
      hincFwdF, hincAdjF] with z' hs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    exact (taylorLagrangian_eq_taylorCostApprox q f P R Cinv mBar mSamples β γ α vStar uQStar
      eigQStar uFStar eigFStar hs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).symm
  have hL := hasFDerivAt_taylorLagrangian_along Cinv mBar mSamples β γ α vStar uQStar uFStar
    eigQStar eigFStar hq hf hP hR hu hvQ hlamQ hpsiQ huHatQ hvHatQ hvF hlamF hpsiF huHatF hvHatF
  have hq2 := hq.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hf2 := hf.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hR2 := hR.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have heigQ_z := heigQ.self_of_nhds
  have horthQ_z := isCInvOrthonormal_iff.mp horthQ.self_of_nhds
  have hincFwdQ_z := hincFwdQ.self_of_nhds
  have hincAdjQ_z := hincAdjQ.self_of_nhds
  have heigF_z := heigF.self_of_nhds
  have horthF_z := isCInvOrthonormal_iff.mp horthF.self_of_nhds
  have hincFwdF_z := hincFwdF.self_of_nhds
  have hincAdjF_z := hincAdjF.self_of_nhds
  have hstatU : taylorLagrangianGradU q f R Cinv mBar mSamples β γ α z (uPath z) vStar
      (vQPath z) uQStar (eigQPath z) eigQStar (vFPath z) uFStar (eigFPath z) eigFStar = 0 := by
    rw [← (hasFDerivAt_taylorLagrangian_u P Cinv mBar mSamples β γ α vStar (vQPath z) uQStar
      (eigQPath z) eigQStar (vFPath z) uFStar (eigFPath z) eigFStar hq hf hR).fderiv]
    exact (fderiv_taylorLagrangian_u_eq_zero_iff P Cinv mBar mSamples β γ α z (uPath z) vStar
      (vQPath z) uQStar (eigQPath z) eigQStar (vFPath z) uFStar (eigFPath z) eigFStar
      hq hf hR).mpr hvStar
  have hstatVQ : eigenBlockVGrad R (uPath z) mBar z uQStar (eigQPath z) eigQStar = 0 := by
    rw [← (hasFDerivAt_taylorLagrangian_vQ q f P R Cinv mBar mSamples β γ α z (uPath z) vStar
      (vQPath z) uQStar (eigQPath z) eigQStar (vFPath z) uFStar (eigFPath z) eigFStar).fderiv]
    exact (fderiv_taylorLagrangian_vQ_eq_zero_iff q f P R Cinv mBar mSamples β γ α z (uPath z)
      vStar (vQPath z) uQStar (eigQPath z) eigQStar (vFPath z) uFStar (eigFPath z) eigFStar).mpr
      huQStar
  have hlamQ0 : ∀ n, 1 / 2 - Cinv ((eigQPath z).psi n) (eigQStar.psiStar n) = 0 := fun n ↦ by
    rw [← (hasDerivAt_taylorLagrangian_lamQ q f P R Cinv mBar mSamples β γ α z (uPath z) vStar
      (vQPath z) uQStar (eigQPath z) eigQStar (vFPath z) uFStar (eigFPath z) eigFStar n).deriv]
    exact deriv_taylorLagrangian_lamQ_eq_zero_of_half q f P R Cinv mBar mSamples β γ α z
      (uPath z) vStar (vQPath z) uQStar (eigQPath z) eigQStar (vFPath z) uFStar
      (eigFPath z) eigFStar n (by simpa using horthQ_z n n) (hpsiStarQ n)
  have hvHatQ0 : ∀ n, partial3M R (uPath z) mBar z (eigQStar.psiStar n) +
      partial3U R (uPath z) mBar z (eigQStar.uHatStar n) = 0 := fun n ↦ by
    rw [← (hasFDerivAt_taylorLagrangian_vHatQ q f P R Cinv mBar mSamples β γ α z (uPath z) vStar
      (vQPath z) uQStar (eigQPath z) eigQStar (vFPath z) uFStar (eigFPath z) eigFStar n).fderiv]
    exact fderiv_taylorLagrangian_vHatQ_eq_zero_of_half q f P R Cinv mBar mSamples β γ α z
      (uPath z) vStar (vQPath z) uQStar (eigQPath z) eigQStar (vFPath z) uFStar
      (eigFPath z) eigFStar n (hincFwdQ_z n) (hpsiStarQ n) (huHatStarQ n)
  have huHatQ0 : ∀ n, eigenBlockUHatGrad q R (uPath z) (vQPath z) mBar z
      (eigQStar.psiStar n) (eigQStar.uHatStar n) (eigQStar.vHatStar n) = 0 := fun n ↦ by
    rw [← (hasFDerivAt_taylorLagrangian_uHatQ f P Cinv mBar mSamples β γ α vStar (vQPath z) uQStar
      (eigQPath z) eigQStar (vFPath z) uFStar (eigFPath z) eigFStar n hq2 hR2).fderiv]
    exact fderiv_taylorLagrangian_uHatQ_eq_zero_of_half f P Cinv mBar mSamples β γ α vStar
      (vQPath z) uQStar (eigQPath z) eigQStar (vFPath z) uFStar (eigFPath z) eigFStar n hq2 hR2
      (hincAdjQ_z n) (hpsiStarQ n) (huHatStarQ n) (hvHatStarQ n)
  have hpsiQ0 : ∀ n, eigenBlockPsiGrad q R Cinv (uPath z) (vQPath z) mBar z
      (eigQPath z) eigQStar n = 0 := fun n ↦
    eigenBlockPsiGrad_eq_zero_of_scaled hCinv (heigQ_z n) (hpsiStarQ n) (huHatStarQ n)
      (hvHatStarQ n) hlamStarQ
  have hstatVF : partial3M R (uPath z) mBar z
      (taylorSampleDirectionF f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
        (eigFPath z).lam (eigFPath z).psi z) +
      eigenBlockVGrad R (uPath z) mBar z uFStar (eigFPath z) eigFStar = 0 := by
    rw [← (hasFDerivAt_taylorLagrangian_vF q f P R Cinv mBar mSamples β γ α z (uPath z) vStar
      (vQPath z) uQStar (eigQPath z) eigQStar (vFPath z) uFStar (eigFPath z) eigFStar).fderiv]
    exact (fderiv_taylorLagrangian_vF_eq_zero_iff q f P R Cinv mBar mSamples β γ α z (uPath z)
      vStar (vQPath z) uQStar (eigQPath z) eigQStar (vFPath z) uFStar (eigFPath z) eigFStar).mpr
      huFStar
  have hlamF0 : ∀ n, taylorEigenWeightF f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
      (eigFPath z).lam (eigFPath z).psi z n -
      Cinv ((eigFPath z).psi n) (eigFStar.psiStar n) = 0 := fun n ↦ by
    rw [← (hasDerivAt_taylorLagrangian_lamF q f P R Cinv mBar mSamples β γ α z (uPath z) vStar
      (vQPath z) uQStar (eigQPath z) eigQStar (vFPath z) uFStar (eigFPath z) eigFStar n).deriv]
    exact deriv_taylorLagrangian_lamF_eq_zero_of_weight q f P R Cinv mBar mSamples β γ α z
      (uPath z) vStar (vQPath z) uQStar (eigQPath z) eigQStar (vFPath z) uFStar
      (eigFPath z) eigFStar n (by simpa using horthF_z n n) (hpsiStarF n)
  have hvHatF0 : ∀ n, partial3M R (uPath z) mBar z (eigFStar.psiStar n) +
      partial3U R (uPath z) mBar z (eigFStar.uHatStar n) = 0 := fun n ↦ by
    rw [← (hasFDerivAt_taylorLagrangian_vHatF q f P R Cinv mBar mSamples β γ α z (uPath z) vStar
      (vQPath z) uQStar (eigQPath z) eigQStar (vFPath z) uFStar (eigFPath z) eigFStar n).fderiv]
    exact fderiv_taylorLagrangian_vHatF_eq_zero_of_weight q f P R Cinv mBar mSamples β γ α z
      (uPath z) vStar (vQPath z) uQStar (eigQPath z) eigQStar (vFPath z) uFStar
      (eigFPath z) eigFStar n (hincFwdF_z n) (hpsiStarF n) (huHatStarF n)
  have huHatF0 : ∀ n, eigenBlockUHatGrad f R (uPath z) (vFPath z) mBar z
      (eigFStar.psiStar n) (eigFStar.uHatStar n) (eigFStar.vHatStar n) = 0 := fun n ↦ by
    rw [← (hasFDerivAt_taylorLagrangian_uHatF q P Cinv mBar mSamples β γ α vStar (vQPath z) uQStar
      (eigQPath z) eigQStar (vFPath z) uFStar (eigFPath z) eigFStar n hf2 hR2).fderiv]
    exact fderiv_taylorLagrangian_uHatF_eq_zero_of_weight q P Cinv mBar mSamples β γ α vStar
      (vQPath z) uQStar (eigQPath z) eigQStar (vFPath z) uFStar (eigFPath z) eigFStar n hf2 hR2
      (hincAdjF_z n) (hpsiStarF n) (huHatStarF n) (hvHatStarF n)
  have hpsiF_blk : ∀ n, eigenBlockPsiGrad f R Cinv (uPath z) (vFPath z) mBar z
      (eigFPath z) eigFStar n = 0 := fun n ↦
    eigenBlockPsiGrad_eq_zero_of_scaled hCinv (heigF_z n) (hpsiStarF n) (huHatStarF n)
      (hvHatStarF n) hlamStarF
  refine (hL.congr_of_eventuallyEq hev).congr_fderiv ?_
  simp only [hstatU, hstatVQ, hlamQ0, hvHatQ0, huHatQ0, hpsiQ0, hstatVF, hlamF0, hvHatF0,
    huHatF0, hpsiF_blk, zero_comp, zero_smul, Finset.sum_const_zero, add_zero]

end GradientTheorems

end Papers.arxiv_2011_09985

end
