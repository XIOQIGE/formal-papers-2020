module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peng Chen and Omar Ghattas, "Taylor approximation for chance constrained optimization problems
governed by partial differential equations with high-dimensional random parameters",
arXiv:2011.09985 (v1), https://arxiv.org/abs/2011.09985v1. Original paper copyright (c) 2020 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2011_09985.RandomizedEigen
public import Papers.arxiv_2011_09985.TaylorGradient

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Algorithm 3 Gradient Specializations, Counterexample, and Solve-Count Summary

This module specializes `taylorCostApprox_gradient_eq_of_alg3_weights` (`TaylorGradient.lean`) and
ties Section 4.4.2 together with the Algorithm 3 PDE-solve counts (`RandomizedEigen.lean`) from
Chen and Ghattas (`arXiv:2011.09985v1`):

1. **Degenerate `λ_n^f = 0` and linear (`N_q = N_f = 0`) Taylor gradient identities**:
   `taylorCostApprox_gradient_eq_of_lamF_eq_zero` and `linearTaylorCostApprox_gradient_eq`
   (recovering the first-order Taylor gradient without eigenblocks or incremental solves).
2. **Non-vanishing eigenvector-sensitivity counterexample for Algorithm 3**:
   `alg3_gradient_eigenvector_sensitivity_counterexample` constructs explicit `C³` functionals `q`,
   `f`, `P`, `R`, symmetric positive definite `Cinv` on `M = EuclideanSpace ℝ (Fin 2)` with
   `Nq = 0, Nf = 1, Mf = 1`, differentiable paths `uPath`, `vFPath`, `eigFPath`, and exact
   Algorithm 3 multipliers solving all state, adjoint, eigenpair, `C⁻¹`-orthonormality,
   incremental, and `eq:vStar` equations near `z = 0`, for which
   `fderiv ℝ (fun z' ↦ taylorCostApprox ...) 0 ≠ taylorLagrangianGradZ ...` due to the omitted
   `ψ_n^f` sensitivity remainder `∑ n, (taylorPsiFCostGrad ... n).comp (DpsiF n)`.
3. **Combined single-step Algorithm 3 complexity and gradient summary**:
   `alg3_single_step_summary` links `taylorCostApprox`,
   `taylorCostApprox_gradient_eq_of_alg3_weights`, `saaTotalPDESolves`,
   `taylorCostLinearizedPDESolvesActual`, and `taylorGradLinearizedPDESolves`.

## Main declarations

- `Papers.arxiv_2011_09985.taylorCostApprox_gradient_eq_of_lamF_eq_zero`,
  `Papers.arxiv_2011_09985.linearTaylorCostApprox_gradient_eq`,
  `Papers.arxiv_2011_09985.alg3_gradient_eigenvector_sensitivity_counterexample`,
  `Papers.arxiv_2011_09985.alg3_single_step_summary`.

## Source correspondence

- `arXiv:2011.09985v1` (`article.tex`, Section 4.4.2,
  lines 832–999):  and .

## Formalization Notes

- Omitted `ψ_n^f` variation in Section 4.4.2 (`article.tex` lines 832–970): formalized and
  demonstrated by `alg3_gradient_eigenvector_sensitivity_counterexample`, showing that the
  Algorithm 3 formula `taylorLagrangianGradZ` differs from the exact gradient of `E(z)` by the
  explicit eigenvector-sensitivity term `∑ n, (taylorPsiFCostGrad ... n).comp (DpsiF n)`.
- Algorithm 3 cost evaluation solve count (`article.tex` lines 973–986): combined in
  `alg3_single_step_summary` with `taylorCostLinearizedPDESolvesActual`.
-/

public section

noncomputable section

open Filter Topology ContinuousLinearMap

namespace Papers.arxiv_2011_09985

/-! ### 1. Specializations of the Algorithm 3 Cost-Gradient Identity -/

section Alg3Specializations

variable {U V M Z : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- When all retained constraint eigenvalues satisfy `(eigFPath z).lam n = 0`, the eigenvector
sensitivity remainder `taylorPsiFCostGrad` vanishes identically, so Algorithm 3's
`taylorLagrangianGradZ` equals the exact Fréchet derivative of `E(z)` at `z`. -/
theorem taylorCostApprox_gradient_eq_of_lamF_eq_zero {Mf Nq Nf : ℕ} {q f : U × M × Z → ℝ}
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
          eigenBlockUGrad f R (uPath z) (vFPath z) mBar z uFStar (eigFPath z) eigFStar uTilde))
    (hlamZero : ∀ n : Fin Nf, (eigFPath z).lam n = 0) :
    HasFDerivAt
      (fun z' ↦ taylorCostApprox q f P R Cinv mBar mSamples β γ α (uPath z') (vFPath z')
        (eigQPath z').lam (eigFPath z').lam (eigFPath z').psi z')
      (taylorLagrangianGradZ q f P R Cinv mBar mSamples β γ α z (uPath z) vStar (vQPath z) uQStar
        (eigQPath z) eigQStar (vFPath z) uFStar (eigFPath z) eigFStar) z := by
  have h := taylorCostApprox_gradient_eq_of_alg3_weights mBar mSamples β γ α vStar uQStar uFStar
    eigQStar eigFStar hq hf hP hR hCinv hu hvQ hlamQ hpsiQ huHatQ hvHatQ hvF hlamF hpsiF huHatF
    hvHatF hstate hadjQ heigQ horthQ hincFwdQ hincAdjQ hadjF heigF horthF hincFwdF hincAdjF
    hlamStarQ hpsiStarQ huHatStarQ hvHatStarQ huQStar hlamStarF hpsiStarF huHatStarF hvHatStarF
    huFStar hvStar
  refine h.congr_fderiv ?_
  have hrem : ∑ n : Fin Nf,
      (taylorPsiFCostGrad f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
        (eigFPath z).lam (eigFPath z).psi z n).comp (DpsiF n) = 0 := by
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    have hz : taylorPsiFCostGrad f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
        (eigFPath z).lam (eigFPath z).psi z n = 0 := by
      ext mTilde
      rw [taylorPsiFCostGrad_apply, hlamZero n, zero_mul, zero_mul, zero_mul, zero_apply]
    rw [hz, zero_comp]
  rw [hrem, add_zero]

/-- **First-order (`K = 1`, `N_q = N_f = 0`) Taylor gradient identity.** Without low-rank Hessian
eigenblocks, no `Cinv`, `vQPath`, or `eigQ`/`eigF` solves are needed: only `uPath`, `vFPath`,
`uFStar`, and `vStar` enter `eq:gradient_z`. -/
theorem linearTaylorCostApprox_gradient_eq {Mf : ℕ} {q f : U × M × Z → ℝ} {P : Z → ℝ}
    {R : U × M × Z → StrongDual ℝ V} (Cinv : M →L[ℝ] StrongDual ℝ M)
    (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    {z : Z} (vStar : V) (uFStar : U)
    {uPath : Z → U} {vFPath : Z → V} {Du : Z →L[ℝ] U} {DvF : Z →L[ℝ] V}
    (hq : ContDiffAt ℝ 3 q (uPath z, mBar, z))
    (hf : ContDiffAt ℝ 3 f (uPath z, mBar, z))
    (hP : DifferentiableAt ℝ P z)
    (hR : ContDiffAt ℝ 3 R (uPath z, mBar, z))
    (hu : HasFDerivAt uPath Du z) (hvF : HasFDerivAt vFPath DvF z)
    (hstate : ∀ᶠ z' in 𝓝 z, R (uPath z', mBar, z') = 0)
    (hadjF : ∀ᶠ z' in 𝓝 z, ∀ uTilde : U,
      partial3U R (uPath z') mBar z' uTilde (vFPath z') = -partial3U f (uPath z') mBar z' uTilde)
    (huFStar : ∀ vTilde : V,
      partial3U R (uPath z) mBar z uFStar vTilde =
        -partial3M R (uPath z) mBar z
          (taylorSampleDirectionF f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
            Fin.elim0 Fin.elim0 z) vTilde)
    (hvStar : ∀ uTilde : U, partial3U R (uPath z) mBar z uTilde vStar =
      -(partial3U q (uPath z) mBar z uTilde +
          taylorMeanWeightF f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
            Fin.elim0 Fin.elim0 z * partial3U f (uPath z) mBar z uTilde +
          secondDir R (uPath z, mBar, z)
            (0, taylorSampleDirectionF f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
              Fin.elim0 Fin.elim0 z, 0) (uTilde, 0, 0) (vFPath z) +
          secondDir f (uPath z, mBar, z)
            (0, taylorSampleDirectionF f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
              Fin.elim0 Fin.elim0 z, 0) (uTilde, 0, 0) +
          secondDir R (uPath z, mBar, z) (uFStar, 0, 0) (uTilde, 0, 0) (vFPath z) +
          secondDir f (uPath z, mBar, z) (uFStar, 0, 0) (uTilde, 0, 0))) :
    HasFDerivAt
      (fun z' ↦ taylorCostApprox (Nq := 0) (Nf := 0) q f P R Cinv mBar mSamples β γ α
        (uPath z') (vFPath z') Fin.elim0 Fin.elim0 Fin.elim0 z')
      (partial3Z q (uPath z) mBar z + fderiv ℝ P z +
        taylorMeanWeightF f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
            Fin.elim0 Fin.elim0 z • partial3Z f (uPath z) mBar z +
        d2SliceR (inj3Z U M Z) R (uPath z, mBar, z) (vFPath z)
          (0, taylorSampleDirectionF f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
            Fin.elim0 Fin.elim0 z, 0) +
        d2Slice (inj3Z U M Z) f (uPath z, mBar, z)
          (0, taylorSampleDirectionF f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
            Fin.elim0 Fin.elim0 z, 0) +
        (apply ℝ ℝ vStar).comp (partial3Z R (uPath z) mBar z) +
        d2SliceR (inj3Z U M Z) R (uPath z, mBar, z) (vFPath z) (uFStar, 0, 0) +
        d2Slice (inj3Z U M Z) f (uPath z, mBar, z) (uFStar, 0, 0)) z := by
  let eig0Q : EigenBlockPrimal U V M 0 := ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0⟩
  let eig0QStar : EigenBlockDual U V M 0 := ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0⟩
  let eig0F : EigenBlockPrimal U V M 0 := ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0⟩
  let eig0FStar : EigenBlockDual U V M 0 := ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0⟩
  have hlamQEq : eig0Q.lam = Fin.elim0 := rfl
  have hlamEq : eig0F.lam = Fin.elim0 := rfl
  have hpsiEq : eig0F.psi = Fin.elim0 := rfl
  have hev :
      (fun z' ↦ taylorCostApprox (Nq := 0) (Nf := 0) q f P R Cinv mBar mSamples β γ α
        (uPath z') (vFPath z') Fin.elim0 Fin.elim0 Fin.elim0 z') =ᶠ[𝓝 z]
      fun z' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z' (uPath z') vStar
        (0 : V) (0 : U) eig0Q eig0QStar (vFPath z') uFStar eig0F eig0FStar := by
    filter_upwards [hstate, hadjF] with z' hs h6
    have heigQ0 : eigenBlockPairing q R Cinv (uPath z') mBar z' (0 : V) (0 : U)
        eig0Q eig0QStar = 0 := by
      rw [eigenBlockPairing_def]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, map_zero]
    have heigF0 : eigenBlockPairing f R Cinv (uPath z') mBar z' (vFPath z') uFStar
        eig0F eig0FStar = 0 := by
      rw [eigenBlockPairing_def, h6 uFStar]
      simp [Finset.univ_eq_empty]
    rw [taylorLagrangian_def, heigQ0, heigF0, hs, zero_apply]
    simp only [hlamQEq, hlamEq, hpsiEq, add_zero]
  have hL := hasFDerivAt_taylorLagrangian_along Cinv mBar mSamples β γ α vStar (0 : U) uFStar
    eig0QStar eig0FStar (uPath := uPath) (vQPath := fun _ ↦ 0) (eigQPath := fun _ ↦ eig0Q)
    (vFPath := vFPath) (eigFPath := fun _ ↦ eig0F)
    (Du := Du) (DvQ := 0) (DlamQ := Fin.elim0) (DpsiQ := Fin.elim0)
    (DuHatQ := Fin.elim0) (DvHatQ := Fin.elim0) (DvF := DvF)
    (DlamF := Fin.elim0) (DpsiF := Fin.elim0) (DuHatF := Fin.elim0) (DvHatF := Fin.elim0)
    hq hf hP hR hu (hasFDerivAt_const (0 : V) z)
    (fun n ↦ n.elim0) (fun n ↦ n.elim0) (fun n ↦ n.elim0) (fun n ↦ n.elim0)
    hvF (fun n ↦ n.elim0) (fun n ↦ n.elim0) (fun n ↦ n.elim0) (fun n ↦ n.elim0)
  have hstatU : taylorLagrangianGradU q f R Cinv mBar mSamples β γ α z (uPath z) vStar
      (0 : V) (0 : U) eig0Q eig0QStar (vFPath z) uFStar eig0F eig0FStar = 0 := by
    ext uTilde
    rw [taylorLagrangianGradU_apply, zero_apply, eigenBlockUGrad_apply, eigenBlockUGrad_apply]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, secondDir_def,
      show ((0 : U), (0 : M), (0 : Z)) = (0 : U × M × Z) from rfl, map_zero, zero_apply,
      hlamEq, hpsiEq]
    have hv := hvStar uTilde
    simp only [secondDir_def] at hv
    linarith
  have hvQ : eigenBlockVGrad R (uPath z) mBar z 0 eig0Q eig0QStar = 0 := by
    ext vTilde
    rw [eigenBlockVGrad_apply]
    simp [Finset.univ_eq_empty, zero_apply,
      show ((0 : U), (0 : M), (0 : Z)) = (0 : U × M × Z) from rfl]
  have hvF : partial3M R (uPath z) mBar z
      (taylorSampleDirectionF f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
        eig0F.lam eig0F.psi z) +
      eigenBlockVGrad R (uPath z) mBar z uFStar eig0F eig0FStar = 0 := by
    ext vTilde
    rw [add_apply, eigenBlockVGrad_apply]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_apply, hlamEq, hpsiEq]
    change partial3M R (uPath z) mBar z
        (taylorSampleDirectionF f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
          Fin.elim0 Fin.elim0 z) vTilde +
        partial3U R (uPath z) mBar z uFStar vTilde = 0
    rw [huFStar vTilde, add_neg_cancel]
  refine (hL.congr_of_eventuallyEq hev).congr_fderiv ?_
  simp only [hstatU, hvQ, hvF, zero_comp, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  ext zTilde
  rw [taylorLagrangianGradZ_apply]
  simp only [eigenBlockZGrad_apply, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    d2SliceR_apply, d2Slice_apply, add_apply, smul_apply, comp_apply, apply_apply, inj3Z_apply,
    smul_eq_mul, secondDir_def, show ((0 : U), (0 : M), (0 : Z)) = (0 : U × M × Z) from rfl,
    map_zero, zero_apply, hlamEq, hpsiEq]
  ring

end Alg3Specializations

/-! ### 2. Concrete Algorithm 3 Eigenvector-Sensitivity Counterexample -/

section Alg3Counterexample

/-- **Explicit counterexample to the Algorithm 3 gradient identity when `Dψ_n^f ≠ 0`.**
On `U = V = Z = ℝ` and `M = EuclideanSpace ℝ (Fin 2)` with `Nq = 0, Nf = 1, Mf = 1`, `β = 1`,
`γ = 1`, `α = 1 / 2`, `mBar = 0`, `mSamples 0 = e₀ + e₁`, symmetric positive definite
`Cinv = InnerProductSpace.toDual ℝ M`, `q = 0`, `P = 0`, `R (u, m, z) v = u * v`, and
`f (u, m, z) = u + 1 + (m 0 * cos z + m 1 * sin z)^2`, differentiable solution paths at `z = 0`
satisfy every state, adjoint, generalized eigenpair, `C⁻¹`-orthonormality, incremental, proportional
`f`-multiplier, and `eq:vStar` condition, yet
`fderiv ℝ (fun z' ↦ taylorCostApprox ...) 0 ≠ taylorLagrangianGradZ ...` because the omitted
eigenvector-sensitivity term `(taylorPsiFCostGrad ... 0).comp (DpsiF 0)` is strictly positive on
direction `1`. -/
theorem alg3_gradient_eigenvector_sensitivity_counterexample :
    ∃ (q f : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (P : ℝ → ℝ)
      (R : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ → StrongDual ℝ ℝ)
      (Cinv : EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (mBar : EuclideanSpace ℝ (Fin 2)) (mSamples : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (β γ α z : ℝ) (vStar : ℝ) (uQStar uFStar : ℝ)
      (eigQStar : EigenBlockDual ℝ ℝ (EuclideanSpace ℝ (Fin 2)) 0)
      (eigFStar : EigenBlockDual ℝ ℝ (EuclideanSpace ℝ (Fin 2)) 1)
      (uPath : ℝ → ℝ) (vQPath : ℝ → ℝ)
      (eigQPath : ℝ → EigenBlockPrimal ℝ ℝ (EuclideanSpace ℝ (Fin 2)) 0)
      (vFPath : ℝ → ℝ)
      (eigFPath : ℝ → EigenBlockPrimal ℝ ℝ (EuclideanSpace ℝ (Fin 2)) 1)
      (Du DvQ : ℝ →L[ℝ] ℝ)
      (DlamQ : Fin 0 → StrongDual ℝ ℝ) (DpsiQ : Fin 0 → ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (DuHatQ : Fin 0 → ℝ →L[ℝ] ℝ) (DvHatQ : Fin 0 → ℝ →L[ℝ] ℝ)
      (DvF : ℝ →L[ℝ] ℝ)
      (DlamF : Fin 1 → StrongDual ℝ ℝ) (DpsiF : Fin 1 → ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (DuHatF : Fin 1 → ℝ →L[ℝ] ℝ) (DvHatF : Fin 1 → ℝ →L[ℝ] ℝ),
      0 < α ∧ α < 1 ∧ 0 < β ∧ 0 < γ ∧
      ContDiffAt ℝ 3 q (uPath z, mBar, z) ∧ ContDiffAt ℝ 3 f (uPath z, mBar, z) ∧
      DifferentiableAt ℝ P z ∧ ContDiffAt ℝ 3 R (uPath z, mBar, z) ∧
      (∀ m₁ m₂, Cinv m₁ m₂ = Cinv m₂ m₁) ∧ (∀ m, m ≠ 0 → 0 < Cinv m m) ∧
      HasFDerivAt uPath Du z ∧ HasFDerivAt vQPath DvQ z ∧
      (∀ n, HasFDerivAt (fun z' ↦ (eigQPath z').lam n) (DlamQ n) z) ∧
      (∀ n, HasFDerivAt (fun z' ↦ (eigQPath z').psi n) (DpsiQ n) z) ∧
      (∀ n, HasFDerivAt (fun z' ↦ (eigQPath z').uHat n) (DuHatQ n) z) ∧
      (∀ n, HasFDerivAt (fun z' ↦ (eigQPath z').vHat n) (DvHatQ n) z) ∧
      HasFDerivAt vFPath DvF z ∧
      (∀ n, HasFDerivAt (fun z' ↦ (eigFPath z').lam n) (DlamF n) z) ∧
      (∀ n, HasFDerivAt (fun z' ↦ (eigFPath z').psi n) (DpsiF n) z) ∧
      (∀ n, HasFDerivAt (fun z' ↦ (eigFPath z').uHat n) (DuHatF n) z) ∧
      (∀ n, HasFDerivAt (fun z' ↦ (eigFPath z').vHat n) (DvHatF n) z) ∧
      (∀ᶠ z' in 𝓝 z, R (uPath z', mBar, z') = 0) ∧
      (∀ᶠ z' in 𝓝 z, ∀ uTilde : ℝ,
        partial3U R (uPath z') mBar z' uTilde (vQPath z') =
          -partial3U q (uPath z') mBar z' uTilde) ∧
      (∀ᶠ z' in 𝓝 z, ∀ uTilde : ℝ,
        partial3U R (uPath z') mBar z' uTilde (vFPath z') =
          -partial3U f (uPath z') mBar z' uTilde) ∧
      (∀ᶠ z' in 𝓝 z, ∀ (n : Fin 1) (mTilde : EuclideanSpace ℝ (Fin 2)),
        hessianAction3 f R (uPath z') (vFPath z') mBar z'
            ((eigFPath z').uHat n) ((eigFPath z').vHat n) ((eigFPath z').psi n) mTilde =
          (eigFPath z').lam n * Cinv ((eigFPath z').psi n) mTilde) ∧
      (∀ᶠ z' in 𝓝 z, IsCInvOrthonormal Cinv (eigFPath z').psi) ∧
      (∀ᶠ z' in 𝓝 z, ∀ (n : Fin 1) (vTilde : ℝ),
        partial3U R (uPath z') mBar z' ((eigFPath z').uHat n) vTilde =
          -partial3M R (uPath z') mBar z' ((eigFPath z').psi n) vTilde) ∧
      (∀ᶠ z' in 𝓝 z, ∀ (n : Fin 1) (uTilde : ℝ),
        partial3U R (uPath z') mBar z' uTilde ((eigFPath z').vHat n) =
          -(secondDir R (uPath z', mBar, z') ((eigFPath z').uHat n, 0, 0)
                (uTilde, 0, 0) (vFPath z') +
              secondDir f (uPath z', mBar, z') ((eigFPath z').uHat n, 0, 0) (uTilde, 0, 0) +
              secondDir R (uPath z', mBar, z') (0, (eigFPath z').psi n, 0)
                (uTilde, 0, 0) (vFPath z') +
              secondDir f (uPath z', mBar, z') (0, (eigFPath z').psi n, 0) (uTilde, 0, 0))) ∧
      (∀ vTilde : ℝ, partial3U R (uPath z) mBar z uQStar vTilde =
        -(∑ n : Fin 0,
            (secondDir R (uPath z, mBar, z) ((eigQPath z).uHat n, 0, 0)
                (0, eigQStar.psiStar n, 0) vTilde +
              secondDir R (uPath z, mBar, z) (0, (eigQPath z).psi n, 0)
                (0, eigQStar.psiStar n, 0) vTilde)) -
          (∑ n : Fin 0,
            (secondDir R (uPath z, mBar, z) ((eigQPath z).uHat n, 0, 0)
                (eigQStar.uHatStar n, 0, 0) vTilde +
              secondDir R (uPath z, mBar, z) (0, (eigQPath z).psi n, 0)
                (eigQStar.uHatStar n, 0, 0) vTilde))) ∧
      eigFStar.lamStar = 0 ∧
      (∀ n, eigFStar.psiStar n =
        taylorEigenWeightF f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
          (eigFPath z).lam (eigFPath z).psi z n • (eigFPath z).psi n) ∧
      (∀ n, eigFStar.uHatStar n =
        taylorEigenWeightF f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
          (eigFPath z).lam (eigFPath z).psi z n • (eigFPath z).uHat n) ∧
      (∀ n, eigFStar.vHatStar n =
        taylorEigenWeightF f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
          (eigFPath z).lam (eigFPath z).psi z n • (eigFPath z).vHat n) ∧
      (∀ vTilde : ℝ, partial3U R (uPath z) mBar z uFStar vTilde =
        -(∑ n : Fin 1,
            (secondDir R (uPath z, mBar, z) ((eigFPath z).uHat n, 0, 0)
                (0, eigFStar.psiStar n, 0) vTilde +
              secondDir R (uPath z, mBar, z) (0, (eigFPath z).psi n, 0)
                (0, eigFStar.psiStar n, 0) vTilde)) -
          (∑ n : Fin 1,
            (secondDir R (uPath z, mBar, z) ((eigFPath z).uHat n, 0, 0)
                (eigFStar.uHatStar n, 0, 0) vTilde +
              secondDir R (uPath z, mBar, z) (0, (eigFPath z).psi n, 0)
                (eigFStar.uHatStar n, 0, 0) vTilde)) -
          partial3M R (uPath z) mBar z
            (taylorSampleDirectionF f R Cinv mBar mSamples β γ α (uPath z) (vFPath z)
              (eigFPath z).lam (eigFPath z).psi z) vTilde) ∧
      (∀ uTilde : ℝ, partial3U R (uPath z) mBar z uTilde vStar =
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
            eigenBlockUGrad f R (uPath z) (vFPath z) mBar z uFStar (eigFPath z) eigFStar uTilde)) ∧
      fderiv ℝ (fun z' ↦ taylorCostApprox q f P R Cinv mBar mSamples β γ α (uPath z') (vFPath z')
        (eigQPath z').lam (eigFPath z').lam (eigFPath z').psi z') z ≠
      taylorLagrangianGradZ q f P R Cinv mBar mSamples β γ α z (uPath z) vStar (vQPath z) uQStar
        (eigQPath z) eigQStar (vFPath z) uFStar (eigFPath z) eigFStar := by
  let H := EuclideanSpace ℝ (Fin 2)
  let e₀ : H := EuclideanSpace.single 0 1
  let e₁ : H := EuclideanSpace.single 1 1
  let Cinv : H →L[ℝ] StrongDual ℝ H :=
    (InnerProductSpace.toDual ℝ H).toLinearIsometry.toContinuousLinearMap
  let Lu : StrongDual ℝ (ℝ × H × ℝ) := ContinuousLinearMap.fst ℝ ℝ (H × ℝ)
  let projM : (ℝ × H × ℝ) →L[ℝ] H :=
    (ContinuousLinearMap.fst ℝ H ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (H × ℝ))
  let L0 : StrongDual ℝ (ℝ × H × ℝ) := (EuclideanSpace.proj (𝕜 := ℝ) 0).comp projM
  let L1 : StrongDual ℝ (ℝ × H × ℝ) := (EuclideanSpace.proj (𝕜 := ℝ) 1).comp projM
  let Lz : StrongDual ℝ (ℝ × H × ℝ) :=
    (ContinuousLinearMap.snd ℝ H ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (H × ℝ))
  let q : ℝ × H × ℝ → ℝ := fun _ ↦ 0
  let P : ℝ → ℝ := fun _ ↦ 0
  let R : ℝ × H × ℝ → StrongDual ℝ ℝ :=
    (Lu.smulRight (ContinuousLinearMap.id ℝ ℝ) : (ℝ × H × ℝ) →L[ℝ] StrongDual ℝ ℝ)
  let phi : ℝ × H × ℝ → ℝ := fun x ↦ L0 x * Real.cos (Lz x) + L1 x * Real.sin (Lz x)
  let f : ℝ × H × ℝ → ℝ := fun x ↦ Lu x + 1 + (phi x) ^ 2
  let mBar : H := 0
  let mSamples : Fin 1 → H := fun _ ↦ e₀ + e₁
  let eig0Q : EigenBlockPrimal ℝ ℝ H 0 := ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0⟩
  let eig0QStar : EigenBlockDual ℝ ℝ H 0 := ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0⟩
  let psiPath0 : ℝ → H := fun z' ↦ Real.cos z' • e₀ + Real.sin z' • e₁
  let Dpsi0 : ℝ →L[ℝ] H := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e₁
  let eigFPath : ℝ → EigenBlockPrimal ℝ ℝ H 1 :=
    fun z' ↦ ⟨fun _ ↦ 2, fun _ ↦ psiPath0 z', fun _ ↦ 0, fun _ ↦ 0⟩
  let eigF0 := eigFPath 0
  let cF : ℝ := taylorEigenWeightF f R Cinv 0 mSamples 1 1 (1 / 2) 0 (-1) eigF0.lam eigF0.psi 0 0
  let eigFStar : EigenBlockDual ℝ ℝ H 1 := ⟨0, fun _ ↦ cF • e₀, fun _ ↦ 0, fun _ ↦ 0⟩
  let mF : H := taylorSampleDirectionF f R Cinv 0 mSamples 1 1 (1 / 2) 0 (-1) eigF0.lam eigF0.psi 0
  let dF : ℝ := taylorMeanWeightF f R Cinv 0 mSamples 1 1 (1 / 2) 0 (-1) eigF0.lam eigF0.psi 0
  have hCinv_symm : ∀ m₁ m₂ : H, Cinv m₁ m₂ = Cinv m₂ m₁ := fun m₁ m₂ ↦ real_inner_comm m₂ m₁
  have hCinv_e0 : ∀ y : H, Cinv e₀ y = y 0 := fun y ↦ by
    change inner ℝ e₀ y = y 0; rw [EuclideanSpace.inner_single_left]; simp
  have hCinv_e1 : ∀ y : H, Cinv e₁ y = y 1 := fun y ↦ by
    change inner ℝ e₁ y = y 1; rw [EuclideanSpace.inner_single_left]; simp
  have hCinv_symm_e0 : ∀ y : H, Cinv y e₀ = y 0 := fun y ↦ by rw [hCinv_symm, hCinv_e0]
  have hCinv_symm_e1 : ∀ y : H, Cinv y e₁ = y 1 := fun y ↦ by rw [hCinv_symm, hCinv_e1]
  have he0_0 : e₀ 0 = 1 := by simp [e₀]
  have he0_1 : e₀ 1 = 0 := by simp [e₀]
  have he1_0 : e₁ 0 = 0 := by simp [e₁]
  have he1_1 : e₁ 1 = 1 := by simp [e₁]
  have hphiC : ContDiff ℝ ⊤ phi := by
    change ContDiff ℝ ⊤ (fun x ↦ L0 x * Real.cos (Lz x) + L1 x * Real.sin (Lz x))
    exact (L0.contDiff.mul (Real.contDiff_cos.comp Lz.contDiff)).add
      (L1.contDiff.mul (Real.contDiff_sin.comp Lz.contDiff))
  have hfC : ContDiffAt ℝ 3 f (0, mBar, 0) :=
    (((Lu.contDiff.add contDiff_const).add (hphiC.pow 2)).of_le le_top).contDiffAt
  have hqC : ContDiffAt ℝ 3 q (0, mBar, 0) := contDiffAt_const
  have hRC : ContDiffAt ℝ 3 R (0, mBar, 0) := by
    let Rclm : (ℝ × H × ℝ) →L[ℝ] StrongDual ℝ ℝ := Lu.smulRight (ContinuousLinearMap.id ℝ ℝ)
    exact (Rclm.contDiff.of_le le_top).contDiffAt
  have hR_eval : ∀ x : ℝ × H × ℝ, ∀ v : ℝ, R x v = Lu x * v := fun _ _ ↦ rfl
  have hR_fderiv : ∀ x d : ℝ × H × ℝ, ∀ v : ℝ, fderiv ℝ R x d v = Lu d * v := fun x d v ↦ by
    let Rclm : (ℝ × H × ℝ) →L[ℝ] StrongDual ℝ ℝ := Lu.smulRight (ContinuousLinearMap.id ℝ ℝ)
    change fderiv ℝ Rclm x d v = Lu d * v
    rw [Rclm.fderiv]; rfl
  have hR_sec : ∀ x d₁ d₂ : ℝ × H × ℝ, ∀ v : ℝ, secondDir R x d₁ d₂ v = 0 := fun x d₁ d₂ v ↦ by
    let Rclm : (ℝ × H × ℝ) →L[ℝ] StrongDual ℝ ℝ := Lu.smulRight (ContinuousLinearMap.id ℝ ℝ)
    have hfR : fderiv ℝ R = fun _ ↦ Rclm := funext fun _ ↦ Rclm.fderiv
    rw [secondDir_def, hfR, (hasFDerivAt_const Rclm x).fderiv]; simp
  have hR_u : ∀ x : ℝ × H × ℝ, ∀ uTilde v : ℝ, partial3U R x.1 x.2.1 x.2.2 uTilde v = uTilde * v :=
    fun x uTilde v ↦ by rw [partial3U_apply, hR_fderiv]; simp [Lu]
  have hR_m : ∀ x : ℝ × H × ℝ, ∀ mTilde : H, ∀ v : ℝ, partial3M R x.1 x.2.1 x.2.2 mTilde v = 0 :=
    fun x mTilde v ↦ by rw [partial3M_apply, hR_fderiv]; simp [Lu]
  have hq_u : ∀ x : ℝ × H × ℝ, ∀ uTilde : ℝ, partial3U q x.1 x.2.1 x.2.2 uTilde = 0 := by
    intro x uTilde; rw [partial3U_apply]; change fderiv ℝ (fun _ : ℝ × H × ℝ ↦ (0 : ℝ)) _ _ = 0
    simp
  have hphi_deriv : ∀ x : ℝ × H × ℝ, HasFDerivAt phi
      (Real.cos (Lz x) • L0 + Real.sin (Lz x) • L1 +
        (L1 x * Real.cos (Lz x) - L0 x * Real.sin (Lz x)) • Lz) x := fun x ↦ by
    have hc : HasFDerivAt (fun y : ℝ × H × ℝ ↦ Real.cos (Lz y))
        (-Real.sin (Lz x) • Lz) x :=
      (Real.hasDerivAt_cos (Lz x)).comp_hasFDerivAt x Lz.hasFDerivAt
    have hs : HasFDerivAt (fun y : ℝ × H × ℝ ↦ Real.sin (Lz y))
        (Real.cos (Lz x) • Lz) x :=
      (Real.hasDerivAt_sin (Lz x)).comp_hasFDerivAt x Lz.hasFDerivAt
    have hL0c := L0.hasFDerivAt.mul hc
    have hL1s := L1.hasFDerivAt.mul hs
    refine (hL0c.fun_add hL1s).congr_fderiv (ext fun d ↦ ?_)
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hf_hasFDeriv : ∀ x : ℝ × H × ℝ, HasFDerivAt f
      (Lu + (2 * phi x) • (Real.cos (Lz x) • L0 + Real.sin (Lz x) • L1 +
        (L1 x * Real.cos (Lz x) - L0 x * Real.sin (Lz x)) • Lz)) x := fun x ↦ by
    have hpow := (hasDerivAt_pow 2 (phi x)).comp_hasFDerivAt x (hphi_deriv x)
    have h1 := (Lu.hasFDerivAt.add_const (1 : ℝ)).fun_add hpow
    refine h1.congr_fderiv (ext fun d ↦ ?_)
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hf_fderiv : ∀ x d : ℝ × H × ℝ,
      fderiv ℝ f x d = Lu d + 2 * phi x * (Real.cos (Lz x) * L0 d + Real.sin (Lz x) * L1 d +
        (L1 x * Real.cos (Lz x) - L0 x * Real.sin (Lz x)) * Lz d) := fun x d ↦ by
    rw [(hf_hasFDeriv x).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
  have hL0_u : ∀ uTilde : ℝ, L0 (uTilde, (0 : H), (0 : ℝ)) = 0 := fun _ ↦ rfl
  have hL1_u : ∀ uTilde : ℝ, L1 (uTilde, (0 : H), (0 : ℝ)) = 0 := fun _ ↦ rfl
  have hLz_u : ∀ uTilde : ℝ, Lz (uTilde, (0 : H), (0 : ℝ)) = 0 := fun _ ↦ rfl
  have hLu_u : ∀ uTilde : ℝ, Lu (uTilde, (0 : H), (0 : ℝ)) = uTilde := fun _ ↦ rfl
  have hL0_m : ∀ mTilde : H, L0 ((0 : ℝ), mTilde, (0 : ℝ)) = mTilde 0 := fun _ ↦ rfl
  have hL1_m : ∀ mTilde : H, L1 ((0 : ℝ), mTilde, (0 : ℝ)) = mTilde 1 := fun _ ↦ rfl
  have hLz_m : ∀ mTilde : H, Lz ((0 : ℝ), mTilde, (0 : ℝ)) = 0 := fun _ ↦ rfl
  have hLu_m : ∀ mTilde : H, Lu ((0 : ℝ), mTilde, (0 : ℝ)) = 0 := fun _ ↦ rfl
  have hf_u : ∀ x : ℝ × H × ℝ, ∀ uTilde : ℝ, partial3U f x.1 x.2.1 x.2.2 uTilde = uTilde :=
    fun x uTilde ↦ by
      rw [partial3U_apply, hf_fderiv, hLu_u, hL0_u, hL1_u, hLz_u]
      ring
  have hf_fderiv_m0 : ∀ (u' z' : ℝ) (mTilde : H),
      fderiv ℝ f (u', mBar, z') (0, mTilde, 0) = 0 := fun u' z' mTilde ↦ by
    have hp0 : phi (u', mBar, z') = 0 := by
      change (0 : ℝ) * Real.cos z' + (0 : ℝ) * Real.sin z' = 0
      ring
    rw [hf_fderiv, hp0, hLu_m]
    ring
  have hf_m_fun : ∀ mTilde : H,
      (fun x : ℝ × H × ℝ ↦ fderiv ℝ f x (0, mTilde, 0)) =
        fun x ↦ 2 * phi x * (Real.cos (Lz x) * mTilde 0 + Real.sin (Lz x) * mTilde 1) := by
    intro mTilde
    ext x
    rw [hf_fderiv, hLu_m, hL0_m, hL1_m, hLz_m]
    ring
  have hf_Cont : ContDiff ℝ 3 f := ((Lu.contDiff.add contDiff_const).add (hphiC.pow 2)).of_le le_top
  have hf_mm : ∀ (u' z' : ℝ) (m₁ m₂ : H),
      secondDir f (u', mBar, z') (0, m₁, 0) (0, m₂, 0) =
        2 * (Real.cos z' * m₁ 0 + Real.sin z' * m₁ 1) *
          (Real.cos z' * m₂ 0 + Real.sin z' * m₂ 1) := fun u' z' m₁ m₂ ↦ by
    have hfun : (fun x : ℝ × H × ℝ ↦ fderiv ℝ f x (0, m₁, 0)) =
        (fun y ↦ 2 * phi y) * fun x ↦ Real.cos (Lz x) * m₁ 0 + Real.sin (Lz x) * m₁ 1 := by
      ext x
      have hm := congrFun (hf_m_fun m₁) x
      dsimp at hm ⊢
      rw [hm]
    have hp0 : phi (u', mBar, z') = 0 := by
      change (0 : ℝ) * Real.cos z' + (0 : ℝ) * Real.sin z' = 0
      ring
    have hlz : Lz (u', mBar, z') = z' := rfl
    have hc_deriv : HasFDerivAt
        (fun x : ℝ × H × ℝ ↦ Real.cos (Lz x) * m₁ 0 + Real.sin (Lz x) * m₁ 1)
        ((-Real.sin z' * m₁ 0 + Real.cos z' * m₁ 1) • Lz) (u', mBar, z') := by
      have hc := ((Real.hasDerivAt_cos (Lz (u', mBar, z'))).comp_hasFDerivAt
        (u', mBar, z') Lz.hasFDerivAt).mul_const (m₁ 0)
      have hs := ((Real.hasDerivAt_sin (Lz (u', mBar, z'))).comp_hasFDerivAt
        (u', mBar, z') Lz.hasFDerivAt).mul_const (m₁ 1)
      refine (hc.fun_add hs).congr_fderiv (ext fun d ↦ ?_)
      simp only [add_apply, smul_apply, smul_eq_mul, hlz]; ring
    have hprod := ((hphi_deriv (u', mBar, z')).const_mul 2).mul hc_deriv
    have hderiv := congrArg (fun L : StrongDual ℝ (ℝ × H × ℝ) ↦ L (0, m₂, 0)) hprod.fderiv
    have hfa := (hasFDerivAt_fderiv_apply ((hf_Cont.of_le (by norm_num)).contDiffAt
      (x := (u', mBar, z'))) (0, m₁, 0)).fderiv
    have hfe := congrArg (fun L : StrongDual ℝ (ℝ × H × ℝ) ↦ L (0, m₂, 0)) hfa
    rw [comp_apply, apply_apply] at hfe
    rw [secondDir_symm ((hf_Cont.of_le (by norm_num)).contDiffAt), secondDir_def, ← hfe, hfun,
      hderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, hp0, hlz, mul_zero]
    rw [hL0_m, hL1_m, hLz_m]
    ring
  have hf_u_fun : ∀ uTilde : ℝ,
      (fun x : ℝ × H × ℝ ↦ fderiv ℝ f x (uTilde, 0, 0)) = fun _ ↦ uTilde := fun uTilde ↦ by
    ext x
    rw [hf_fderiv, hLu_u, hL0_u, hL1_u, hLz_u]
    ring
  have hf_u_right : ∀ (x d₁ : ℝ × H × ℝ) (uTilde : ℝ),
      secondDir f x d₁ (uTilde, 0, 0) = 0 := fun x d₁ uTilde ↦ by
    rw [secondDir_def]
    have hf1 : fderiv ℝ (fun y : ℝ × H × ℝ ↦ fderiv ℝ f y (uTilde, 0, 0)) x = 0 := by
      rw [hf_u_fun uTilde, (hasFDerivAt_const uTilde x).fderiv]
    have hf2 : (fderiv ℝ (fun y : ℝ × H × ℝ ↦ fderiv ℝ f y (uTilde, 0, 0)) x) d₁ = 0 := by
      rw [hf1, zero_apply]
    have hfa := (hasFDerivAt_fderiv_apply ((hf_Cont.of_le (by norm_num)).contDiffAt (x := x))
      (uTilde, 0, 0)).fderiv
    have hfe := congrArg (fun L : StrongDual ℝ (ℝ × H × ℝ) ↦ L d₁) hfa
    rw [comp_apply, apply_apply] at hfe
    exact hfe.symm.trans hf2
  have hf_u_left : ∀ (x d₂ : ℝ × H × ℝ) (uTilde : ℝ),
      secondDir f x (uTilde, 0, 0) d₂ = 0 := fun x d₂ uTilde ↦ by
    rw [secondDir_symm ((hf_Cont.of_le (by norm_num)).contDiffAt)]
    exact hf_u_right x d₂ uTilde
  have hpsi_deriv : HasFDerivAt psiPath0 Dpsi0 0 := by
    have hc : HasDerivAt Real.cos (-Real.sin 0) 0 := Real.hasDerivAt_cos 0
    have hs : HasDerivAt Real.sin (Real.cos 0) 0 := Real.hasDerivAt_sin 0
    have h1 := ((hc.smul_const e₀).add (hs.smul_const e₁)).hasFDerivAt
    refine h1.congr_fderiv (ext fun dx ↦ ?_)
    simp [Dpsi0, Real.sin_zero, Real.cos_zero]
  have hpsi0_eq : eigF0.psi 0 = e₀ := by
    change Real.cos 0 • e₀ + Real.sin 0 • e₁ = e₀
    rw [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
  have heigF : ∀ (z' : ℝ) (n : Fin 1) (mTilde : H),
      hessianAction3 f R 0 (-1) mBar z' ((eigFPath z').uHat n) ((eigFPath z').vHat n)
          ((eigFPath z').psi n) mTilde =
        (eigFPath z').lam n * Cinv ((eigFPath z').psi n) mTilde := fun z' n mTilde ↦ by
    have hm_zero : partial3M R 0 mBar z' mTilde ((eigFPath z').vHat n) = 0 :=
      hR_m (0, mBar, z') mTilde ((eigFPath z').vHat n)
    have hsecR1 : secondDir R (0, mBar, z') ((eigFPath z').uHat n, 0, 0) (0, mTilde, 0) (-1) = 0 :=
      hR_sec (0, mBar, z') ((eigFPath z').uHat n, 0, 0) (0, mTilde, 0) (-1)
    have hsecR2 : secondDir R (0, mBar, z') (0, (eigFPath z').psi n, 0) (0, mTilde, 0) (-1) = 0 :=
      hR_sec (0, mBar, z') (0, (eigFPath z').psi n, 0) (0, mTilde, 0) (-1)
    have hsecf1 : secondDir f (0, mBar, z') ((eigFPath z').uHat n, 0, 0) (0, mTilde, 0) = 0 :=
      hf_u_left (0, mBar, z') (0, mTilde, 0) ((eigFPath z').uHat n)
    have hsecf2 := hf_mm 0 z' ((eigFPath z').psi n) mTilde
    have hpsi_eval : (eigFPath z').psi n = Real.cos z' • e₀ + Real.sin z' • e₁ := rfl
    have hpsi_0 : ((eigFPath z').psi n) 0 = Real.cos z' := by
      rw [hpsi_eval, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, he0_0, he1_0]
      simp
    have hpsi_1 : ((eigFPath z').psi n) 1 = Real.sin z' := by
      rw [hpsi_eval, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, he0_1, he1_1]
      simp
    have hCpsi : Cinv ((eigFPath z').psi n) mTilde =
        Real.cos z' * mTilde 0 + Real.sin z' * mTilde 1 := by
      rw [hpsi_eval, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply, smul_eq_mul,
        smul_eq_mul, hCinv_e0, hCinv_e1]
    have hlam2 : (eigFPath z').lam n = 2 := rfl
    rw [hessianAction3_def, hm_zero, hsecR1, hsecR2, hsecf1, hsecf2, hpsi_0, hpsi_1, hCpsi, hlam2]
    have hsc := Real.cos_sq_add_sin_sq z'
    have hmul : Real.cos z' * Real.cos z' + Real.sin z' * Real.sin z' = 1 := by nlinarith
    rw [hmul]; ring
  have horthF : ∀ z' : ℝ, IsCInvOrthonormal Cinv (eigFPath z').psi := by
    intro z'
    rw [isCInvOrthonormal_iff]
    intro i j
    fin_cases i; fin_cases j
    have hpsi_eval : (eigFPath z').psi 0 = Real.cos z' • e₀ + Real.sin z' • e₁ := rfl
    have hp0 : ((eigFPath z').psi 0) 0 = Real.cos z' := by
      rw [hpsi_eval, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, he0_0, he1_0]
      simp
    have hp1 : ((eigFPath z').psi 0) 1 = Real.sin z' := by
      rw [hpsi_eval, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, he0_1, he1_1]
      simp
    rw [hpsi_eval, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      hCinv_symm_e0, hCinv_symm_e1, ← hpsi_eval, hp0, hp1]
    simp only [↓reduceIte]
    nlinarith [Real.cos_sq_add_sin_sq z']
  have hvStar_eq : ∀ uTilde : ℝ, partial3U R 0 mBar 0 uTilde (-dF) =
      -(partial3U q 0 mBar 0 uTilde +
          taylorMeanWeightF f R Cinv mBar mSamples 1 1 (1 / 2) 0 (-1) eigF0.lam eigF0.psi 0 *
            partial3U f 0 mBar 0 uTilde +
          secondDir R (0, mBar, 0) (0, mF, 0) (uTilde, 0, 0) (-1) +
          secondDir f (0, mBar, 0) (0, mF, 0) (uTilde, 0, 0) +
          eigenBlockUGrad q R 0 0 mBar 0 0 eig0Q eig0QStar uTilde +
          eigenBlockUGrad f R 0 (-1) mBar 0 0 eigF0 eigFStar uTilde) := by
    intro uTilde
    have hq_2 : ∀ x d₁ d₂ : ℝ × H × ℝ, secondDir q x d₁ d₂ = 0 := fun x d₁ d₂ ↦ by
      have hfd : fderiv ℝ q = fun _ ↦ 0 := funext fun y ↦ by
        exact (hasFDerivAt_const (0 : ℝ) y).fderiv
      rw [secondDir_def, hfd, (hasFDerivAt_const _ x).fderiv]
      simp
    have hq_grad : eigenBlockUGrad q R 0 0 mBar 0 0 eig0Q eig0QStar uTilde = 0 := by
      rw [eigenBlockUGrad_apply]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, hR_sec, hq_2]
    have hf_grad : eigenBlockUGrad f R 0 (-1) mBar 0 0 eigF0 eigFStar uTilde = 0 := by
      rw [eigenBlockUGrad_apply, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
      have h3r : ∀ a b : ℝ × H × ℝ, ∀ v : ℝ, thirdDir R (0, mBar, 0) (uTilde, 0, 0) a b v = 0 :=
        fun a b v ↦ by
          let Rclm : (ℝ × H × ℝ) →L[ℝ] StrongDual ℝ ℝ :=
            Lu.smulRight (ContinuousLinearMap.id ℝ ℝ)
          have hf1 : fderiv ℝ R = fun _ ↦ Rclm := funext fun _ ↦ Rclm.fderiv
          have hf2 : fderiv ℝ (fderiv ℝ R) = fun _ ↦ 0 :=
            funext fun x ↦ by rw [hf1, (hasFDerivAt_const Rclm x).fderiv]
          rw [thirdDir_def, hf2, (hasFDerivAt_const _ _).fderiv]
          simp
      have h3f : ∀ a b : ℝ × H × ℝ, thirdDir f (0, mBar, 0) (uTilde, 0, 0) a b = 0 := fun a b ↦ by
        rw [thirdDir_swap_23 hfC, thirdDir_swap_12 hfC, thirdDir_def]
        have hf2 := hasFDerivAt_fderiv_fderiv hfC
        have hf_u2 : (fun x : ℝ × H × ℝ ↦ fderiv ℝ (fderiv ℝ f) x (uTilde, 0, 0)) = fun _ ↦ 0 :=
          funext fun x ↦ ext fun d' ↦ by rw [← secondDir_def]; exact hf_u_left x d' uTilde
        have hcomp : HasFDerivAt
            (fun x : ℝ × H × ℝ ↦ fderiv ℝ (fderiv ℝ f) x (uTilde, 0, 0))
            ((apply ℝ ((ℝ × H × ℝ) →L[ℝ] ℝ) (uTilde, 0, 0)).comp
              (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (0, mBar, 0)))
            (0, mBar, 0) :=
          ((apply ℝ ((ℝ × H × ℝ) →L[ℝ] ℝ) (uTilde, 0, 0)).hasFDerivAt (x :=
            fderiv ℝ (fderiv ℝ f) (0, mBar, 0))).comp (0, mBar, 0) hf2
        have hzero : ((apply ℝ ((ℝ × H × ℝ) →L[ℝ] ℝ) (uTilde, 0, 0)).comp
            (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (0, mBar, 0))) = 0 :=
          hcomp.unique (by rw [hf_u2]; exact hasFDerivAt_const 0 (0, mBar, 0))
        have hval := congrArg (fun T : (ℝ × H × ℝ) →L[ℝ] ((ℝ × H × ℝ) →L[ℝ] ℝ) ↦ T b a) hzero
        simpa [comp_apply, apply_apply] using hval
      have huhat0 : eigF0.uHat 0 = 0 := rfl
      have hvhat0 : eigF0.vHat 0 = 0 := rfl
      have huhatstar0 : eigFStar.uHatStar 0 = 0 := rfl
      have hvhatstar0 : eigFStar.vHatStar 0 = 0 := rfl
      rw [huhat0, hvhat0, huhatstar0, hvhatstar0]
      simp only [hR_sec (0, mBar, 0), hf_u_right (0, mBar, 0), h3r, h3f, add_zero]
    rw [hq_grad, hf_grad, hR_u (0, mBar, 0), hq_u (0, mBar, 0), hf_u (0, mBar, 0),
      hR_sec (0, mBar, 0), hf_u_right (0, mBar, 0)]
    ring
  have hval : taylorLRValue f R Cinv mBar 0 (-1) eigF0.lam eigF0.psi 0 (mSamples 0) = 2 := by
    have he0m : Cinv (eigF0.psi 0) (mSamples 0 - mBar) = 1 := by
      rw [hpsi0_eq, sub_zero, hCinv_e0]
      change (e₀ + e₁) 0 = 1
      rw [PiLp.add_apply, he0_0, he1_0, add_zero]
    have hf0 : f (0, mBar, 0) = 1 := by
      change Lu (0, mBar, 0) + 1 +
        (L0 (0, mBar, 0) * Real.cos 0 + L1 (0, mBar, 0) * Real.sin 0) ^ 2 = 1
      simp [Lu, L0, L1, projM, mBar]
    have hm0 : fderiv ℝ f (0, mBar, 0) (0, mSamples 0 - mBar, 0) = 0 :=
      hf_fderiv_m0 0 0 (mSamples 0 - mBar)
    have hrm0 : fderiv ℝ R (0, mBar, 0) (0, mSamples 0 - mBar, 0) (-1) = 0 := by
      rw [hR_fderiv]; simp [Lu]
    have hlam2 : eigF0.lam 0 = 2 := rfl
    rw [taylorLRValue_def, taylorLowRankQuad_def, reducedGradM_apply, partial3M_apply,
      partial3M_apply, hm0, hrm0, Fin.sum_univ_one, he0m, hlam2, hf0]
    norm_num
  have hgap_pos : 0 <
      taylorSmoothChanceGap f R Cinv mBar mSamples 1 (1 / 2) 0 (-1) eigF0.lam eigF0.psi 0 := by
    rw [taylorSmoothChanceGap_def, saaMean_def, Fin.sum_univ_one, hval]
    have hgt := strictMono_logisticSmooth zero_lt_one (by norm_num : (0 : ℝ) < 2)
    rw [logisticSmooth_zero] at hgt
    norm_num
    linarith
  have hqd_pos : 0 < quadPenaltyDeriv 1
      (taylorSmoothChanceGap f R Cinv mBar mSamples 1 (1 / 2) 0 (-1) eigF0.lam eigF0.psi 0) := by
    rw [quadPenaltyDeriv_def, max_eq_right hgap_pos.le, one_mul]
    exact hgap_pos
  have hrem_pos : 0 <
      ((taylorPsiFCostGrad f R Cinv mBar mSamples 1 1 (1 / 2) 0 (-1)
        eigF0.lam eigF0.psi 0 0).comp Dpsi0) 1 := by
    rw [comp_apply, taylorPsiFCostGrad_apply, Fin.sum_univ_one]
    have hd1 : Dpsi0 1 = e₁ := by simp [Dpsi0]
    have hc0 : Cinv (eigF0.psi 0) (mSamples 0 - mBar) = 1 := by
      rw [hpsi0_eq, sub_zero, hCinv_e0]
      change (e₀ + e₁) 0 = 1
      rw [PiLp.add_apply, he0_0, he1_0, add_zero]
    have hc1 : Cinv (Dpsi0 1) (mSamples 0 - mBar) = 1 := by
      rw [hd1, sub_zero, hCinv_e1]
      change (e₀ + e₁) 1 = 1
      rw [PiLp.add_apply, he0_1, he1_1, zero_add]
    have hld : 0 < logisticSmoothDeriv 1 2 := by rw [logisticSmoothDeriv_def]; positivity
    have hlam2 : eigF0.lam 0 = 2 := rfl
    rw [hval, hc0, hc1, hlam2]
    positivity
  have hR_state : ∀ z' : ℝ, R (0, mBar, z') = 0 := fun z' ↦
    ContinuousLinearMap.ext fun v ↦ by rw [hR_eval]; simp [Lu]
  have hq_adj : ∀ (z' uTilde : ℝ), partial3U R 0 mBar z' uTilde 0 = -partial3U q 0 mBar z' uTilde :=
    fun z' uTilde ↦ by rw [hR_u (0, mBar, z'), hq_u (0, mBar, z')]; ring
  have hf_adj : ∀ (z' uTilde : ℝ),
      partial3U R 0 mBar z' uTilde (-1) = -partial3U f 0 mBar z' uTilde := fun z' uTilde ↦ by
    rw [hR_u (0, mBar, z'), hf_u (0, mBar, z')]; ring
  have hincFwdF : ∀ (z' : ℝ) (n : Fin 1) (vTilde : ℝ),
      partial3U R 0 mBar z' ((eigFPath z').uHat n) vTilde =
        -partial3M R 0 mBar z' ((eigFPath z').psi n) vTilde := fun z' n vTilde ↦ by
    have hu0 : (eigFPath z').uHat n = 0 := rfl
    rw [hu0, hR_u (0, mBar, z'), hR_m (0, mBar, z')]; ring
  have hincAdjF : ∀ (z' : ℝ) (n : Fin 1) (uTilde : ℝ),
      partial3U R 0 mBar z' uTilde ((eigFPath z').vHat n) =
        -(secondDir R (0, mBar, z') ((eigFPath z').uHat n, 0, 0) (uTilde, 0, 0) (-1) +
            secondDir f (0, mBar, z') ((eigFPath z').uHat n, 0, 0) (uTilde, 0, 0) +
            secondDir R (0, mBar, z') (0, (eigFPath z').psi n, 0) (uTilde, 0, 0) (-1) +
            secondDir f (0, mBar, z') (0, (eigFPath z').psi n, 0) (uTilde, 0, 0)) :=
    fun z' n uTilde ↦ by
      have hv0 : (eigFPath z').vHat n = 0 := rfl
      rw [hv0, hR_u (0, mBar, z'), hR_sec, hR_sec, hf_u_right, hf_u_right]; ring
  have hpsiStarF_eq : ∀ n : Fin 1, eigFStar.psiStar n =
      taylorEigenWeightF f R Cinv mBar mSamples 1 1 (1 / 2) 0 (-1) eigF0.lam eigF0.psi 0 n •
        eigF0.psi n := fun n ↦ by
    fin_cases n
    exact congrArg (cF • ·) hpsi0_eq.symm
  have huHatStarF_eq : ∀ n : Fin 1, eigFStar.uHatStar n =
      taylorEigenWeightF f R Cinv mBar mSamples 1 1 (1 / 2) 0 (-1) eigF0.lam eigF0.psi 0 n •
        eigF0.uHat n := fun n ↦ by
    fin_cases n
    change (0 : ℝ) = _ • (0 : ℝ)
    simp
  have hvHatStarF_eq : ∀ n : Fin 1, eigFStar.vHatStar n =
      taylorEigenWeightF f R Cinv mBar mSamples 1 1 (1 / 2) 0 (-1) eigF0.lam eigF0.psi 0 n •
        eigF0.vHat n := fun n ↦ by
    fin_cases n
    change (0 : ℝ) = _ • (0 : ℝ)
    simp
  have huFStar_eq : ∀ vTilde : ℝ, partial3U R 0 mBar 0 0 vTilde =
      -(∑ n : Fin 1,
          (secondDir R (0, mBar, 0) (eigF0.uHat n, 0, 0) (0, eigFStar.psiStar n, 0) vTilde +
            secondDir R (0, mBar, 0) (0, eigF0.psi n, 0) (0, eigFStar.psiStar n, 0) vTilde)) -
        (∑ n : Fin 1,
          (secondDir R (0, mBar, 0) (eigF0.uHat n, 0, 0) (eigFStar.uHatStar n, 0, 0) vTilde +
            secondDir R (0, mBar, 0) (0, eigF0.psi n, 0) (eigFStar.uHatStar n, 0, 0) vTilde)) -
        partial3M R 0 mBar 0 mF vTilde := fun vTilde ↦ by
    rw [hR_u (0, mBar, 0), hR_m (0, mBar, 0)]
    simp only [Fin.sum_univ_one, hR_sec]
    ring
  refine ⟨q, f, P, R, Cinv, mBar, mSamples, 1, 1, 1 / 2, 0, -dF, 0, 0, eig0QStar, eigFStar,
    fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ eig0Q, fun _ ↦ -1, eigFPath,
    0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, 0, fun _ ↦ 0, fun _ ↦ Dpsi0,
    fun _ ↦ 0, fun _ ↦ 0,
    by norm_num, by norm_num, zero_lt_one, zero_lt_one, hqC, hfC, differentiableAt_const 0, hRC,
    hCinv_symm, fun m hm ↦ real_inner_self_pos.mpr hm,
    hasFDerivAt_const 0 0, hasFDerivAt_const 0 0,
    fun n ↦ n.elim0, fun n ↦ n.elim0, fun n ↦ n.elim0, fun n ↦ n.elim0,
    hasFDerivAt_const (-1 : ℝ) 0, fun _ ↦ hasFDerivAt_const 2 0,
    fun n ↦ by fin_cases n; exact hpsi_deriv,
    fun _ ↦ hasFDerivAt_const 0 0, fun _ ↦ hasFDerivAt_const 0 0,
    Eventually.of_forall hR_state,
    Eventually.of_forall hq_adj,
    Eventually.of_forall hf_adj,
    Eventually.of_forall heigF,
    Eventually.of_forall horthF,
    Eventually.of_forall hincFwdF,
    Eventually.of_forall hincAdjF,
    (fun vTilde ↦ by
      rw [hR_u (0, mBar, 0)]; simp only [Finset.univ_eq_empty, Finset.sum_empty]; ring),
    rfl, hpsiStarF_eq, huHatStarF_eq, hvHatStarF_eq, huFStar_eq, hvStar_eq,
    ?_⟩
  have hgrad := taylorCostApprox_gradient_eq_of_alg3_weights (U := ℝ) (V := ℝ) (M := H) (Z := ℝ)
    (P := P) (Cinv := Cinv) mBar mSamples 1 1 (1 / 2) (-dF) 0 0 eig0QStar eigFStar
    (uPath := fun _ ↦ 0) (vQPath := fun _ ↦ 0) (eigQPath := fun _ ↦ eig0Q)
    (vFPath := fun _ ↦ -1) (eigFPath := eigFPath)
    (Du := 0) (DvQ := 0) (DlamQ := Fin.elim0) (DpsiQ := Fin.elim0)
    (DuHatQ := Fin.elim0) (DvHatQ := Fin.elim0) (DvF := 0)
    (DlamF := fun _ ↦ 0) (DpsiF := fun _ ↦ Dpsi0) (DuHatF := fun _ ↦ 0) (DvHatF := fun _ ↦ 0)
    hqC hfC (differentiableAt_const 0) hRC hCinv_symm
    (hasFDerivAt_const 0 0) (hasFDerivAt_const 0 0)
    (fun n ↦ n.elim0) (fun n ↦ n.elim0) (fun n ↦ n.elim0) (fun n ↦ n.elim0)
    (hasFDerivAt_const (-1 : ℝ) 0) (fun _ ↦ hasFDerivAt_const 2 0)
    (fun n ↦ by fin_cases n; exact hpsi_deriv)
    (fun _ ↦ hasFDerivAt_const 0 0) (fun _ ↦ hasFDerivAt_const 0 0)
    (Eventually.of_forall hR_state)
    (Eventually.of_forall hq_adj)
    (Eventually.of_forall fun _ n ↦ n.elim0)
    (Eventually.of_forall fun _ ↦ by rw [isCInvOrthonormal_iff]; intro i; exact i.elim0)
    (Eventually.of_forall fun _ n ↦ n.elim0) (Eventually.of_forall fun _ n ↦ n.elim0)
    (Eventually.of_forall hf_adj)
    (Eventually.of_forall heigF)
    (Eventually.of_forall horthF)
    (Eventually.of_forall hincFwdF)
    (Eventually.of_forall hincAdjF)
    (by ext i; exact i.elim0) (fun n ↦ n.elim0) (fun n ↦ n.elim0) (fun n ↦ n.elim0)
    (fun vTilde ↦ by
      rw [hR_u (0, mBar, 0)]; simp only [Finset.univ_eq_empty, Finset.sum_empty]; ring)
    rfl hpsiStarF_eq huHatStarF_eq hvHatStarF_eq huFStar_eq hvStar_eq
  rw [hgrad.fderiv, Fin.sum_univ_one]
  intro heq
  have heval := congrArg (fun L : StrongDual ℝ ℝ ↦ L 1) heq
  simp only [add_apply] at heval
  linarith

end Alg3Counterexample

/-! ### 3. Combined Single-Step Algorithm 3 Summary -/

section Alg3Summary

variable {U V M Z : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **Single-step Algorithm 3 summary**: ties the cost functional `E(z)`, its exact gradient with
explicit eigenvector-sensitivity remainder (`taylorCostApprox_gradient_eq_of_alg3_weights`), and
the linearized PDE solve counts (`saaTotalPDESolves`, `taylorCostLinearizedPDESolvesActual`,
`taylorGradLinearizedPDESolves`) together at step `z`. -/
theorem alg3_single_step_summary {Mq Mf Nq Nf c : ℕ} {q f : U × M × Z → ℝ} {P : Z → ℝ}
    {R : U × M × Z → StrongDual ℝ V} {Cinv : M →L[ℝ] StrongDual ℝ M}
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
              (eigFPath z).lam (eigFPath z).psi z n).comp (DpsiF n)) z ∧
      taylorCostLinearizedPDESolvesActual Nq Nf c = 4 * (Nq + c) + 4 * (Nf + c) + 2 ∧
      taylorGradLinearizedPDESolves Nq Nf = 2 * Nq + 2 * Nf + 3 ∧
      saaTotalPDESolves Mq Mf = 2 * (Mq + Mf) :=
  ⟨taylorCostApprox_gradient_eq_of_alg3_weights mBar mSamples β γ α vStar uQStar uFStar
      eigQStar eigFStar hq hf hP hR hCinv hu hvQ hlamQ hpsiQ huHatQ hvHatQ hvF hlamF hpsiF huHatF
      hvHatF hstate hadjQ heigQ horthQ hincFwdQ hincAdjQ hadjF heigF horthF hincFwdF hincAdjF
      hlamStarQ hpsiStarQ huHatStarQ hvHatStarQ huQStar hlamStarF hpsiStarF huHatStarF hvHatStarF
      huFStar hvStar,
    taylorCostLinearizedPDESolvesActual_eq Nq Nf c,
    taylorGradLinearizedPDESolves_eq Nq Nf,
    saaTotalPDESolves_def Mq Mf⟩

end Alg3Summary

end Papers.arxiv_2011_09985

end
