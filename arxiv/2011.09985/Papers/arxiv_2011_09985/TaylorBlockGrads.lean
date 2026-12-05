module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peng Chen and Omar Ghattas, "Taylor approximation for chance constrained optimization problems
governed by partial differential equations with high-dimensional random parameters",
arXiv:2011.09985 (v1), https://arxiv.org/abs/2011.09985v1. Original paper copyright (c) 2020 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2011_09985.TaylorFBlock

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Eigenblock State and Control Partial Gradients and Smooth-Penalty Chain Rule

This module provides the state (`u`) and control (`z`) partial gradients and total-path chain rules
for the eigenblock pairings and smoothed low-rank Taylor penalty term used in Section 4.4.2 of
Chen and Ghattas (`arXiv:2011.09985v1`):

1. **Slice derivative helpers (`d2Slice`, `d2SliceR`, `d3Slice`, `d3SliceR`)** and block-gradient
   functionals `eigenBlockUGrad` (`∂_u`) and `eigenBlockZGrad` (`∂_z`).
2. **Master eigenblock chain rule (`hasFDerivAt_eigenBlockPairing_along`)** and partial Fréchet
   derivatives `hasFDerivAt_eigenBlockPairing_u`, `hasFDerivAt_eigenBlockPairing_z`.
3. **Smoothed low-rank Taylor penalty chain rule (`hasFDerivAt_taylorSmoothPenalty_along`)** along
   arbitrary differentiable state, adjoint, eigenvalue, eigenvector, and control trajectories.

## Main declarations

- `Papers.arxiv_2011_09985.d2Slice`, `Papers.arxiv_2011_09985.d2SliceR`:
  second-order partial slices along a continuous linear embedding `X →L[ℝ] U × M × Z`.
- `Papers.arxiv_2011_09985.eigenBlockUGrad`, `Papers.arxiv_2011_09985.eigenBlockZGrad`,
  `Papers.arxiv_2011_09985.hasFDerivAt_eigenBlockPairing_along`,
  `Papers.arxiv_2011_09985.hasFDerivAt_eigenBlockPairing_u`,
  `Papers.arxiv_2011_09985.hasFDerivAt_eigenBlockPairing_z`.
- `Papers.arxiv_2011_09985.hasFDerivAt_taylorSmoothPenalty_along`.

## Source correspondence

- `arXiv:2011.09985v1` (`article.tex`, Section 4.4.2,
  lines 753–970): differentiability building blocks for `eq:vStar` and `eq:gradient_z`.

## Formalization Notes

None (the omitted `ψ_n^f` sensitivity term and Algorithm 3 discrepancy are formalized in
`TaylorFBlock.lean`, `TaylorGradient.lean`, and `Alg3Gradient.lean`).
-/

public section
noncomputable section

open Filter Topology ContinuousLinearMap

namespace Papers.arxiv_2011_09985

/-! ### 1. Eigenblock State and Control Partial Gradients -/

section EigenBlockUZ

variable {U V M Z X F : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Second-order partial directional functional `dx ↦ secondDir g x d₁ (ι dx)` along a
continuous linear slice `ι : X →L[ℝ] U × M × Z`. -/
def d2Slice (ι : X →L[ℝ] U × M × Z) (g : U × M × Z → F) (x d₁ : U × M × Z) : X →L[ℝ] F :=
  (fderiv ℝ (fderiv ℝ g) x d₁).comp ι

/-- Second-order weak-residual partial functional `dx ↦ secondDir R x d₁ (ι dx) v` along a
continuous linear slice `ι : X →L[ℝ] U × M × Z`. -/
def d2SliceR (ι : X →L[ℝ] U × M × Z) (R : U × M × Z → StrongDual ℝ V)
    (x : U × M × Z) (v : V) (d₁ : U × M × Z) : StrongDual ℝ X :=
  (apply ℝ ℝ v).comp ((fderiv ℝ (fderiv ℝ R) x d₁).comp ι)

private def d3Slice (ι : X →L[ℝ] U × M × Z) (g : U × M × Z → F) (x d₁ d₂ : U × M × Z) :
    X →L[ℝ] F :=
  ((apply ℝ F d₂).comp ((fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x).flip d₁)).comp ι

private def d3SliceR (ι : X →L[ℝ] U × M × Z) (R : U × M × Z → StrongDual ℝ V)
    (x : U × M × Z) (v : V) (d₁ d₂ : U × M × Z) : StrongDual ℝ X :=
  (apply ℝ ℝ v).comp
    (((apply ℝ (StrongDual ℝ V) d₂).comp
      ((fderiv ℝ (fderiv ℝ (fderiv ℝ R)) x).flip d₁)).comp ι)

@[simp]
theorem d2Slice_apply (ι : X →L[ℝ] U × M × Z) (g : U × M × Z → F) (x d₁ : U × M × Z)
    (dx : X) :
    d2Slice ι g x d₁ dx = secondDir g x d₁ (ι dx) := by
  rw [d2Slice, comp_apply, secondDir_def]

@[simp]
theorem d2SliceR_apply (ι : X →L[ℝ] U × M × Z) (R : U × M × Z → StrongDual ℝ V)
    (x : U × M × Z) (v : V) (d₁ : U × M × Z) (dx : X) :
    d2SliceR ι R x v d₁ dx = secondDir R x d₁ (ι dx) v := by
  rw [d2SliceR, comp_apply, apply_apply, comp_apply, secondDir_def]

@[simp]
private lemma d3Slice_apply (ι : X →L[ℝ] U × M × Z) (g : U × M × Z → F)
    (x d₁ d₂ : U × M × Z) (dx : X) :
    d3Slice ι g x d₁ d₂ dx = thirdDir g x (ι dx) d₁ d₂ := by
  rw [d3Slice, comp_apply, comp_apply, apply_apply, flip_apply, thirdDir_def]

@[simp]
private lemma d3SliceR_apply (ι : X →L[ℝ] U × M × Z) (R : U × M × Z → StrongDual ℝ V)
    (x : U × M × Z) (v : V) (d₁ d₂ : U × M × Z) (dx : X) :
    d3SliceR ι R x v d₁ d₂ dx = thirdDir R x (ι dx) d₁ d₂ v := by
  rw [d3SliceR, comp_apply, apply_apply, comp_apply, comp_apply, apply_apply, flip_apply,
    thirdDir_def]

private def eigenBlockSliceGrad {N : ℕ} (ι : X →L[ℝ] U × M × Z) (g : U × M × Z → ℝ)
    (R : U × M × Z → StrongDual ℝ V) (u : U) (v : V) (mBar : M) (z : Z) (uStar : U)
    (eig : EigenBlockPrimal U V M N) (eigStar : EigenBlockDual U V M N) : StrongDual ℝ X :=
  d2SliceR ι R (u, mBar, z) v (uStar, 0, 0) + d2Slice ι g (u, mBar, z) (uStar, 0, 0) +
    (∑ n : Fin N,
      (d2SliceR ι R (u, mBar, z) (eig.vHat n) (0, eigStar.psiStar n, 0) +
        d3SliceR ι R (u, mBar, z) v (0, eigStar.psiStar n, 0) (eig.uHat n, 0, 0) +
        d3Slice ι g (u, mBar, z) (0, eigStar.psiStar n, 0) (eig.uHat n, 0, 0) +
        d3SliceR ι R (u, mBar, z) v (0, eigStar.psiStar n, 0) (0, eig.psi n, 0) +
        d3Slice ι g (u, mBar, z) (0, eigStar.psiStar n, 0) (0, eig.psi n, 0))) +
    (∑ n : Fin N,
      (d2SliceR ι R (u, mBar, z) (eigStar.vHatStar n) (eig.uHat n, 0, 0) +
        d2SliceR ι R (u, mBar, z) (eigStar.vHatStar n) (0, eig.psi n, 0))) +
    (∑ n : Fin N,
      (d2SliceR ι R (u, mBar, z) (eig.vHat n) (eigStar.uHatStar n, 0, 0) +
        d3SliceR ι R (u, mBar, z) v (eigStar.uHatStar n, 0, 0) (eig.uHat n, 0, 0) +
        d3Slice ι g (u, mBar, z) (eigStar.uHatStar n, 0, 0) (eig.uHat n, 0, 0) +
        d3SliceR ι R (u, mBar, z) v (eigStar.uHatStar n, 0, 0) (0, eig.psi n, 0) +
        d3Slice ι g (u, mBar, z) (eigStar.uHatStar n, 0, 0) (0, eig.psi n, 0)))

private lemma eigenBlockSliceGrad_apply {N : ℕ} (ι : X →L[ℝ] U × M × Z) (g : U × M × Z → ℝ)
    (R : U × M × Z → StrongDual ℝ V) (u : U) (v : V) (mBar : M) (z : Z) (uStar : U)
    (eig : EigenBlockPrimal U V M N) (eigStar : EigenBlockDual U V M N) (dx : X) :
    eigenBlockSliceGrad ι g R u v mBar z uStar eig eigStar dx =
      (secondDir R (u, mBar, z) (uStar, 0, 0) (ι dx) v +
          secondDir g (u, mBar, z) (uStar, 0, 0) (ι dx)) +
        (∑ n : Fin N,
          (secondDir R (u, mBar, z) (0, eigStar.psiStar n, 0) (ι dx) (eig.vHat n) +
            thirdDir R (u, mBar, z) (ι dx) (0, eigStar.psiStar n, 0) (eig.uHat n, 0, 0) v +
            thirdDir g (u, mBar, z) (ι dx) (0, eigStar.psiStar n, 0) (eig.uHat n, 0, 0) +
            thirdDir R (u, mBar, z) (ι dx) (0, eigStar.psiStar n, 0) (0, eig.psi n, 0) v +
            thirdDir g (u, mBar, z) (ι dx) (0, eigStar.psiStar n, 0) (0, eig.psi n, 0))) +
        (∑ n : Fin N,
          (secondDir R (u, mBar, z) (eig.uHat n, 0, 0) (ι dx) (eigStar.vHatStar n) +
            secondDir R (u, mBar, z) (0, eig.psi n, 0) (ι dx) (eigStar.vHatStar n))) +
        (∑ n : Fin N,
          (secondDir R (u, mBar, z) (eigStar.uHatStar n, 0, 0) (ι dx) (eig.vHat n) +
            thirdDir R (u, mBar, z) (ι dx) (eigStar.uHatStar n, 0, 0) (eig.uHat n, 0, 0) v +
            thirdDir g (u, mBar, z) (ι dx) (eigStar.uHatStar n, 0, 0) (eig.uHat n, 0, 0) +
            thirdDir R (u, mBar, z) (ι dx) (eigStar.uHatStar n, 0, 0) (0, eig.psi n, 0) v +
            thirdDir g (u, mBar, z) (ι dx) (eigStar.uHatStar n, 0, 0) (0, eig.psi n, 0))) := by
  simp [eigenBlockSliceGrad]

/-- Partial gradient functional `∂_u` of a single Hessian block `eigenBlockPairing`. -/
def eigenBlockUGrad {N : ℕ} (g : U × M × Z → ℝ) (R : U × M × Z → StrongDual ℝ V)
    (u : U) (v : V) (mBar : M) (z : Z) (uStar : U)
    (eig : EigenBlockPrimal U V M N) (eigStar : EigenBlockDual U V M N) : StrongDual ℝ U :=
  eigenBlockSliceGrad (inj3U U M Z) g R u v mBar z uStar eig eigStar

@[simp]
theorem eigenBlockUGrad_apply {N : ℕ} (g : U × M × Z → ℝ) (R : U × M × Z → StrongDual ℝ V)
    (u : U) (v : V) (mBar : M) (z : Z) (uStar : U)
    (eig : EigenBlockPrimal U V M N) (eigStar : EigenBlockDual U V M N) (uTilde : U) :
    eigenBlockUGrad g R u v mBar z uStar eig eigStar uTilde =
      (secondDir R (u, mBar, z) (uStar, 0, 0) (uTilde, 0, 0) v +
          secondDir g (u, mBar, z) (uStar, 0, 0) (uTilde, 0, 0)) +
        (∑ n : Fin N,
          (secondDir R (u, mBar, z) (0, eigStar.psiStar n, 0) (uTilde, 0, 0) (eig.vHat n) +
            thirdDir R (u, mBar, z) (uTilde, 0, 0) (0, eigStar.psiStar n, 0) (eig.uHat n, 0, 0) v +
            thirdDir g (u, mBar, z) (uTilde, 0, 0) (0, eigStar.psiStar n, 0) (eig.uHat n, 0, 0) +
            thirdDir R (u, mBar, z) (uTilde, 0, 0) (0, eigStar.psiStar n, 0) (0, eig.psi n, 0) v +
            thirdDir g (u, mBar, z) (uTilde, 0, 0) (0, eigStar.psiStar n, 0) (0, eig.psi n, 0))) +
        (∑ n : Fin N,
          (secondDir R (u, mBar, z) (eig.uHat n, 0, 0) (uTilde, 0, 0) (eigStar.vHatStar n) +
            secondDir R (u, mBar, z) (0, eig.psi n, 0) (uTilde, 0, 0) (eigStar.vHatStar n))) +
        (∑ n : Fin N,
          (secondDir R (u, mBar, z) (eigStar.uHatStar n, 0, 0) (uTilde, 0, 0) (eig.vHat n) +
            thirdDir R (u, mBar, z) (uTilde, 0, 0) (eigStar.uHatStar n, 0, 0)
              (eig.uHat n, 0, 0) v +
            thirdDir g (u, mBar, z) (uTilde, 0, 0) (eigStar.uHatStar n, 0, 0)
              (eig.uHat n, 0, 0) +
            thirdDir R (u, mBar, z) (uTilde, 0, 0) (eigStar.uHatStar n, 0, 0)
              (0, eig.psi n, 0) v +
            thirdDir g (u, mBar, z) (uTilde, 0, 0) (eigStar.uHatStar n, 0, 0)
              (0, eig.psi n, 0))) := by
  simp [eigenBlockUGrad, eigenBlockSliceGrad_apply]

/-- Partial gradient functional `∂_z` of a single Hessian block `eigenBlockPairing`. -/
def eigenBlockZGrad {N : ℕ} (g : U × M × Z → ℝ) (R : U × M × Z → StrongDual ℝ V)
    (u : U) (v : V) (mBar : M) (z : Z) (uStar : U)
    (eig : EigenBlockPrimal U V M N) (eigStar : EigenBlockDual U V M N) : StrongDual ℝ Z :=
  eigenBlockSliceGrad (inj3Z U M Z) g R u v mBar z uStar eig eigStar

@[simp]
theorem eigenBlockZGrad_apply {N : ℕ} (g : U × M × Z → ℝ) (R : U × M × Z → StrongDual ℝ V)
    (u : U) (v : V) (mBar : M) (z : Z) (uStar : U)
    (eig : EigenBlockPrimal U V M N) (eigStar : EigenBlockDual U V M N) (zTilde : Z) :
    eigenBlockZGrad g R u v mBar z uStar eig eigStar zTilde =
      (secondDir R (u, mBar, z) (uStar, 0, 0) (0, 0, zTilde) v +
          secondDir g (u, mBar, z) (uStar, 0, 0) (0, 0, zTilde)) +
        (∑ n : Fin N,
          (secondDir R (u, mBar, z) (0, eigStar.psiStar n, 0) (0, 0, zTilde) (eig.vHat n) +
            thirdDir R (u, mBar, z) (0, 0, zTilde) (0, eigStar.psiStar n, 0)
              (eig.uHat n, 0, 0) v +
            thirdDir g (u, mBar, z) (0, 0, zTilde) (0, eigStar.psiStar n, 0) (eig.uHat n, 0, 0) +
            thirdDir R (u, mBar, z) (0, 0, zTilde) (0, eigStar.psiStar n, 0) (0, eig.psi n, 0) v +
            thirdDir g (u, mBar, z) (0, 0, zTilde) (0, eigStar.psiStar n, 0) (0, eig.psi n, 0))) +
        (∑ n : Fin N,
          (secondDir R (u, mBar, z) (eig.uHat n, 0, 0) (0, 0, zTilde) (eigStar.vHatStar n) +
            secondDir R (u, mBar, z) (0, eig.psi n, 0) (0, 0, zTilde) (eigStar.vHatStar n))) +
        (∑ n : Fin N,
          (secondDir R (u, mBar, z) (eigStar.uHatStar n, 0, 0) (0, 0, zTilde) (eig.vHat n) +
            thirdDir R (u, mBar, z) (0, 0, zTilde) (eigStar.uHatStar n, 0, 0)
              (eig.uHat n, 0, 0) v +
            thirdDir g (u, mBar, z) (0, 0, zTilde) (eigStar.uHatStar n, 0, 0)
              (eig.uHat n, 0, 0) +
            thirdDir R (u, mBar, z) (0, 0, zTilde) (eigStar.uHatStar n, 0, 0)
              (0, eig.psi n, 0) v +
            thirdDir g (u, mBar, z) (0, 0, zTilde) (eigStar.uHatStar n, 0, 0)
              (0, eig.psi n, 0))) := by
  simp [eigenBlockZGrad, eigenBlockSliceGrad_apply]

end EigenBlockUZ

section EigenBlockChainRule

variable {U V M Z X : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma hasFDerivAt_partial3_const_clm
    {R : U × M × Z → StrongDual ℝ V} (mBar : M)
    {uPath : X → U} {zPath : X → Z} {vPath : X → V}
    {Du : X →L[ℝ] U} {Dz : X →L[ℝ] Z} {Dv : X →L[ℝ] V} {x₀ : X}
    (hR2 : ContDiffAt ℝ 2 R (uPath x₀, mBar, zPath x₀))
    (hu : HasFDerivAt uPath Du x₀) (hz : HasFDerivAt zPath Dz x₀) (hv : HasFDerivAt vPath Dv x₀)
    (dConst : U × M × Z) :
    HasFDerivAt (fun y ↦ fderiv ℝ R (uPath y, mBar, zPath y) dConst (vPath y))
      ((d2SliceR (inj3U U M Z) R (uPath x₀, mBar, zPath x₀) (vPath x₀) dConst).comp Du +
        (d2SliceR (inj3Z U M Z) R (uPath x₀, mBar, zPath x₀) (vPath x₀) dConst).comp Dz +
        (fderiv ℝ R (uPath x₀, mBar, zPath x₀) dConst).comp Dv) x₀ := by
  let xPath : X → U × M × Z := fun y ↦ (uPath y, mBar, zPath y)
  let Dx : X →L[ℝ] U × M × Z := Du.prod ((0 : X →L[ℝ] M).prod Dz)
  have hx : HasFDerivAt xPath Dx x₀ := hu.prodMk ((hasFDerivAt_const mBar x₀).prodMk hz)
  have h1 := ((hasFDerivAt_fderiv_apply hR2 dConst).comp x₀ hx).clm_apply hv
  refine h1.congr_fderiv (ext fun dx ↦ ?_)
  have hDx : Dx dx = inj3U U M Z (Du dx) + inj3Z U M Z (Dz dx) := by ext <;> simp [Dx]
  have hs := congrArg (fun L : StrongDual ℝ V ↦ L (vPath x₀))
    (secondDir_symm hR2 (Dx dx) dConst)
  simp only [secondDir_def] at hs
  simp only [add_apply, comp_apply, Function.comp_apply, flip_apply, apply_apply,
    d2SliceR_apply, xPath]
  rw [hs, hDx, map_add, add_apply, secondDir_def, secondDir_def]
  ring

private lemma hasFDerivAt_partial3_const_R
    {g : U × M × Z → ℝ} (mBar : M)
    {uPath : X → U} {zPath : X → Z}
    {Du : X →L[ℝ] U} {Dz : X →L[ℝ] Z} {x₀ : X}
    (hg2 : ContDiffAt ℝ 2 g (uPath x₀, mBar, zPath x₀))
    (hu : HasFDerivAt uPath Du x₀) (hz : HasFDerivAt zPath Dz x₀)
    (dConst : U × M × Z) :
    HasFDerivAt (fun y ↦ fderiv ℝ g (uPath y, mBar, zPath y) dConst)
      ((d2Slice (inj3U U M Z) g (uPath x₀, mBar, zPath x₀) dConst).comp Du +
        (d2Slice (inj3Z U M Z) g (uPath x₀, mBar, zPath x₀) dConst).comp Dz) x₀ := by
  let xPath : X → U × M × Z := fun y ↦ (uPath y, mBar, zPath y)
  let Dx : X →L[ℝ] U × M × Z := Du.prod ((0 : X →L[ℝ] M).prod Dz)
  have hx : HasFDerivAt xPath Dx x₀ := hu.prodMk ((hasFDerivAt_const mBar x₀).prodMk hz)
  have h1 := (hasFDerivAt_fderiv_apply hg2 dConst).comp x₀ hx
  refine h1.congr_fderiv (ext fun dx ↦ ?_)
  have hDx : Dx dx = inj3U U M Z (Du dx) + inj3Z U M Z (Dz dx) := by ext <;> simp [Dx]
  have hs := secondDir_symm hg2 (Dx dx) dConst
  simp only [secondDir_def] at hs
  simp only [add_apply, comp_apply, apply_apply, d2Slice_apply]
  rw [hs, hDx, map_add, secondDir_def, secondDir_def]

private lemma hasFDerivAt_partial3_var_const
    {R : U × M × Z → StrongDual ℝ V} (mBar : M)
    {uPath : X → U} {zPath : X → Z} {wPath : X → U × M × Z}
    {Du : X →L[ℝ] U} {Dz : X →L[ℝ] Z} {Dw : X →L[ℝ] U × M × Z} {x₀ : X}
    (hR2 : ContDiffAt ℝ 2 R (uPath x₀, mBar, zPath x₀))
    (hu : HasFDerivAt uPath Du x₀) (hz : HasFDerivAt zPath Dz x₀)
    (hw : HasFDerivAt wPath Dw x₀) (vConst : V) :
    HasFDerivAt (fun y ↦ fderiv ℝ R (uPath y, mBar, zPath y) (wPath y) vConst)
      ((d2SliceR (inj3U U M Z) R (uPath x₀, mBar, zPath x₀) vConst (wPath x₀)).comp Du +
        (d2SliceR (inj3Z U M Z) R (uPath x₀, mBar, zPath x₀) vConst (wPath x₀)).comp Dz +
        ((apply ℝ ℝ vConst).comp (fderiv ℝ R (uPath x₀, mBar, zPath x₀))).comp Dw) x₀ := by
  let xPath : X → U × M × Z := fun y ↦ (uPath y, mBar, zPath y)
  let Dx : X →L[ℝ] U × M × Z := Du.prod ((0 : X →L[ℝ] M).prod Dz)
  have hx : HasFDerivAt xPath Dx x₀ := hu.prodMk ((hasFDerivAt_const mBar x₀).prodMk hz)
  have hR1 : HasFDerivAt (fun y ↦ fderiv ℝ R (xPath y))
      ((fderiv ℝ (fderiv ℝ R) (xPath x₀)).comp Dx) x₀ :=
    (hR2.hasFDerivAt_fderiv le_rfl).comp x₀ hx
  have h1 := (hR1.clm_apply hw).clm_apply (hasFDerivAt_const vConst x₀)
  refine h1.congr_fderiv (ext fun dx ↦ ?_)
  have hDx : Dx dx = inj3U U M Z (Du dx) + inj3Z U M Z (Dz dx) := by ext <;> simp [Dx]
  have hs := congrArg (fun L : StrongDual ℝ V ↦ L vConst)
    (secondDir_symm hR2 (Dx dx) (wPath x₀))
  simp only [secondDir_def] at hs
  simp only [add_apply, comp_apply, flip_apply, apply_apply, zero_apply, map_zero, zero_add,
    d2SliceR_apply, xPath]
  rw [hs, hDx, map_add, add_apply, secondDir_def, secondDir_def]
  ring

private lemma hasFDerivAt_secondDir3_R
    {R : U × M × Z → StrongDual ℝ V} (mBar : M)
    {uPath : X → U} {zPath : X → Z} {vPath : X → V} {wPath : X → U × M × Z}
    {Du : X →L[ℝ] U} {Dz : X →L[ℝ] Z} {Dv : X →L[ℝ] V} {Dw : X →L[ℝ] U × M × Z} {x₀ : X}
    (hR : ContDiffAt ℝ 3 R (uPath x₀, mBar, zPath x₀))
    (hu : HasFDerivAt uPath Du x₀) (hz : HasFDerivAt zPath Dz x₀)
    (hv : HasFDerivAt vPath Dv x₀) (hw : HasFDerivAt wPath Dw x₀) (dStar : U × M × Z) :
    HasFDerivAt (fun y ↦ secondDir R (uPath y, mBar, zPath y) (wPath y) dStar (vPath y))
      ((d3SliceR (inj3U U M Z) R (uPath x₀, mBar, zPath x₀)
          (vPath x₀) dStar (wPath x₀)).comp Du +
        (d3SliceR (inj3Z U M Z) R (uPath x₀, mBar, zPath x₀)
          (vPath x₀) dStar (wPath x₀)).comp Dz +
        ((apply ℝ ℝ (vPath x₀)).comp
          (fderiv ℝ (fderiv ℝ R) (uPath x₀, mBar, zPath x₀) dStar)).comp Dw +
        (secondDir R (uPath x₀, mBar, zPath x₀) (wPath x₀) dStar).comp Dv) x₀ := by
  let xPath : X → U × M × Z := fun y ↦ (uPath y, mBar, zPath y)
  let Dx : X →L[ℝ] U × M × Z := Du.prod ((0 : X →L[ℝ] M).prod Dz)
  have hx : HasFDerivAt xPath Dx x₀ := hu.prodMk ((hasFDerivAt_const mBar x₀).prodMk hz)
  have hR2 : ContDiffAt ℝ 2 R (xPath x₀) := hR.of_le (by norm_num)
  have hR2f : HasFDerivAt (fun y ↦ fderiv ℝ (fderiv ℝ R) (xPath y))
      ((fderiv ℝ (fderiv ℝ (fderiv ℝ R)) (xPath x₀)).comp Dx) x₀ :=
    (hasFDerivAt_fderiv_fderiv hR).comp x₀ hx
  have h1 := ((hR2f.clm_apply hw).clm_apply (hasFDerivAt_const dStar x₀)).clm_apply hv
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_fderiv
    (ext fun dx ↦ ?_)
  · simp [secondDir_def, xPath]
  · have hDx : Dx dx = inj3U U M Z (Du dx) + inj3Z U M Z (Dz dx) := by ext <;> simp [Dx]
    have h3 : fderiv ℝ (fderiv ℝ (fderiv ℝ R)) (xPath x₀) (Dx dx) (wPath x₀) dStar (vPath x₀) =
        thirdDir R (xPath x₀) (inj3U U M Z (Du dx)) dStar (wPath x₀) (vPath x₀) +
        thirdDir R (xPath x₀) (inj3Z U M Z (Dz dx)) dStar (wPath x₀) (vPath x₀) := by
      rw [← thirdDir_def R, thirdDir_swap_23 hR, hDx]
      simp only [thirdDir_def, map_add, add_apply, xPath]
    have h2 := congrArg (fun L : StrongDual ℝ V ↦ L (vPath x₀))
      (secondDir_symm hR2 (Dw dx) dStar)
    simp only [secondDir_def] at h2
    simp only [add_apply, comp_apply, flip_apply, apply_apply, zero_apply, map_zero,
      d3SliceR_apply, xPath]
    rw [h3, h2, ← secondDir_def R (xPath x₀)]
    simp only [thirdDir_def]
    ring

private lemma hasFDerivAt_secondDir3_g
    {g : U × M × Z → ℝ} (mBar : M)
    {uPath : X → U} {zPath : X → Z} {wPath : X → U × M × Z}
    {Du : X →L[ℝ] U} {Dz : X →L[ℝ] Z} {Dw : X →L[ℝ] U × M × Z} {x₀ : X}
    (hg : ContDiffAt ℝ 3 g (uPath x₀, mBar, zPath x₀))
    (hu : HasFDerivAt uPath Du x₀) (hz : HasFDerivAt zPath Dz x₀)
    (hw : HasFDerivAt wPath Dw x₀) (dStar : U × M × Z) :
    HasFDerivAt (fun y ↦ secondDir g (uPath y, mBar, zPath y) (wPath y) dStar)
      ((d3Slice (inj3U U M Z) g (uPath x₀, mBar, zPath x₀) dStar (wPath x₀)).comp Du +
        (d3Slice (inj3Z U M Z) g (uPath x₀, mBar, zPath x₀) dStar (wPath x₀)).comp Dz +
        (fderiv ℝ (fderiv ℝ g) (uPath x₀, mBar, zPath x₀) dStar).comp Dw) x₀ := by
  let xPath : X → U × M × Z := fun y ↦ (uPath y, mBar, zPath y)
  let Dx : X →L[ℝ] U × M × Z := Du.prod ((0 : X →L[ℝ] M).prod Dz)
  have hx : HasFDerivAt xPath Dx x₀ := hu.prodMk ((hasFDerivAt_const mBar x₀).prodMk hz)
  have hg2 : ContDiffAt ℝ 2 g (xPath x₀) := hg.of_le (by norm_num)
  have hg2f : HasFDerivAt (fun y ↦ fderiv ℝ (fderiv ℝ g) (xPath y))
      ((fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (xPath x₀)).comp Dx) x₀ :=
    (hasFDerivAt_fderiv_fderiv hg).comp x₀ hx
  have h1 := (hg2f.clm_apply hw).clm_apply (hasFDerivAt_const dStar x₀)
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_fderiv
    (ext fun dx ↦ ?_)
  · simp [secondDir_def, xPath]
  · have hDx : Dx dx = inj3U U M Z (Du dx) + inj3Z U M Z (Dz dx) := by ext <;> simp [Dx]
    have h3 : fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (xPath x₀) (Dx dx) (wPath x₀) dStar =
        thirdDir g (xPath x₀) (inj3U U M Z (Du dx)) dStar (wPath x₀) +
        thirdDir g (xPath x₀) (inj3Z U M Z (Dz dx)) dStar (wPath x₀) := by
      rw [← thirdDir_def g, thirdDir_swap_23 hg, hDx]
      simp only [thirdDir_def, map_add, add_apply, xPath]
    have h2 := secondDir_symm hg2 (Dw dx) dStar
    simp only [secondDir_def] at h2
    simp only [add_apply, comp_apply, flip_apply, zero_apply, map_zero, d3Slice_apply, xPath]
    rw [h3, h2]
    simp only [thirdDir_def]
    ring

private lemma hasFDerivAt_ebPairedBlock {g : U × M × Z → ℝ}
    {R : U × M × Z → StrongDual ℝ V} (mBar : M) (dStar : U × M × Z)
    {uPath : X → U} {zPath : X → Z} {vPath : X → V}
    {psi : X → M} {uHat : X → U} {vHat : X → V}
    {Du : X →L[ℝ] U} {Dz : X →L[ℝ] Z} {Dv : X →L[ℝ] V}
    {Dpsi : X →L[ℝ] M} {DuHat : X →L[ℝ] U} {DvHat : X →L[ℝ] V} {x₀ : X}
    (hg : ContDiffAt ℝ 3 g (uPath x₀, mBar, zPath x₀))
    (hR : ContDiffAt ℝ 3 R (uPath x₀, mBar, zPath x₀))
    (hu : HasFDerivAt uPath Du x₀) (hz : HasFDerivAt zPath Dz x₀) (hv : HasFDerivAt vPath Dv x₀)
    (hpsi : HasFDerivAt psi Dpsi x₀) (huHat : HasFDerivAt uHat DuHat x₀)
    (hvHat : HasFDerivAt vHat DvHat x₀) :
    let x₀P : U × M × Z := (uPath x₀, mBar, zPath x₀)
    HasFDerivAt
      (fun y ↦ fderiv ℝ R (uPath y, mBar, zPath y) dStar (vHat y) +
        secondDir R (uPath y, mBar, zPath y) (uHat y, 0, 0) dStar (vPath y) +
        secondDir g (uPath y, mBar, zPath y) (uHat y, 0, 0) dStar +
        secondDir R (uPath y, mBar, zPath y) (0, psi y, 0) dStar (vPath y) +
        secondDir g (uPath y, mBar, zPath y) (0, psi y, 0) dStar)
      ((d2SliceR (inj3U U M Z) R x₀P (vHat x₀) dStar +
          d3SliceR (inj3U U M Z) R x₀P (vPath x₀) dStar (uHat x₀, 0, 0) +
          d3Slice (inj3U U M Z) g x₀P dStar (uHat x₀, 0, 0) +
          d3SliceR (inj3U U M Z) R x₀P (vPath x₀) dStar (0, psi x₀, 0) +
          d3Slice (inj3U U M Z) g x₀P dStar (0, psi x₀, 0)).comp Du +
        (d2SliceR (inj3Z U M Z) R x₀P (vHat x₀) dStar +
          d3SliceR (inj3Z U M Z) R x₀P (vPath x₀) dStar (uHat x₀, 0, 0) +
          d3Slice (inj3Z U M Z) g x₀P dStar (uHat x₀, 0, 0) +
          d3SliceR (inj3Z U M Z) R x₀P (vPath x₀) dStar (0, psi x₀, 0) +
          d3Slice (inj3Z U M Z) g x₀P dStar (0, psi x₀, 0)).comp Dz +
        (secondDir R x₀P (uHat x₀, 0, 0) dStar +
          secondDir R x₀P (0, psi x₀, 0) dStar).comp Dv +
        (fderiv ℝ R x₀P dStar).comp DvHat +
        ((apply ℝ ℝ (vPath x₀)).comp ((fderiv ℝ (fderiv ℝ R) x₀P dStar).comp (inj3U U M Z)) +
          (fderiv ℝ (fderiv ℝ g) x₀P dStar).comp (inj3U U M Z)).comp DuHat +
        ((apply ℝ ℝ (vPath x₀)).comp ((fderiv ℝ (fderiv ℝ R) x₀P dStar).comp (inj3M U M Z)) +
          (fderiv ℝ (fderiv ℝ g) x₀P dStar).comp (inj3M U M Z)).comp Dpsi) x₀ := by
  intro x₀P
  have hR2 : ContDiffAt ℝ 2 R x₀P := hR.of_le (by norm_num)
  have huHat3 : HasFDerivAt (fun y ↦ (uHat y, (0 : M), (0 : Z))) ((inj3U U M Z).comp DuHat) x₀ :=
    (huHat.prodMk (hasFDerivAt_const (0 : M × Z) x₀)).congr_fderiv
      (ext fun _ ↦ (inj3U_apply _).symm)
  have hpsi3 : HasFDerivAt (fun y ↦ ((0 : U), psi y, (0 : Z))) ((inj3M U M Z).comp Dpsi) x₀ :=
    ((hasFDerivAt_const (0 : U) x₀).prodMk
      (hpsi.prodMk (hasFDerivAt_const (0 : Z) x₀))).congr_fderiv
      (ext fun _ ↦ (inj3M_apply _).symm)
  have h1 := hasFDerivAt_partial3_const_clm mBar hR2 hu hz hvHat dStar
  have h2 := hasFDerivAt_secondDir3_R mBar hR hu hz hv huHat3 dStar
  have h3 := hasFDerivAt_secondDir3_g mBar hg hu hz huHat3 dStar
  have h4 := hasFDerivAt_secondDir3_R mBar hR hu hz hv hpsi3 dStar
  have h5 := hasFDerivAt_secondDir3_g mBar hg hu hz hpsi3 dStar
  refine ((((h1.fun_add h2).fun_add h3).fun_add h4).fun_add h5).congr_fderiv (ext fun dx ↦ ?_)
  simp only [add_apply, comp_apply, apply_apply]
  ring

private lemma hasFDerivAt_ebOrthBlock {N : ℕ} (Cinv : M →L[ℝ] StrongDual ℝ M)
    (lamStar : Fin N → Fin N → ℝ) {psiPath : Fin N → X → M}
    {Dpsi : Fin N → X →L[ℝ] M} {x₀ : X}
    (hpsi : ∀ n, HasFDerivAt (psiPath n) (Dpsi n) x₀) :
    HasFDerivAt
      (fun y ↦ ∑ n : Fin N, ∑ n' : Fin N,
        lamStar n n' * (Cinv (psiPath n' y) (psiPath n y) - if n = n' then 1 else 0))
      (∑ n : Fin N,
        (∑ k : Fin N, (lamStar k n • ((apply ℝ ℝ (psiPath k x₀)).comp Cinv) +
          lamStar n k • Cinv (psiPath k x₀))).comp (Dpsi n)) x₀ := by
  have hraw := HasFDerivAt.fun_sum fun n (_ : n ∈ Finset.univ) ↦
    HasFDerivAt.fun_sum fun n' (_ : n' ∈ Finset.univ) ↦
      (((Cinv.hasFDerivAt.comp x₀ (hpsi n')).clm_apply (hpsi n)).sub_const
        (if n = n' then (1 : ℝ) else 0)).const_mul (lamStar n n')
  refine hraw.congr_fderiv (ext fun dx ↦ ?_)
  simp only [sum_apply, smul_apply, add_apply, comp_apply, Function.comp_apply, flip_apply,
    apply_apply, smul_eq_mul]
  have hsplit :
      (∑ n : Fin N, ∑ n' : Fin N,
        lamStar n n' * (Cinv (psiPath n' x₀) (Dpsi n dx) + Cinv (Dpsi n' dx) (psiPath n x₀))) =
      (∑ n : Fin N, ∑ k : Fin N, lamStar k n * Cinv (Dpsi n dx) (psiPath k x₀)) +
      (∑ n : Fin N, ∑ k : Fin N, lamStar n k * Cinv (psiPath k x₀) (Dpsi n dx)) := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    exact Finset.sum_comm
  rw [hsplit, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← Finset.sum_add_distrib]

/-- Master chain rule differentiating `eigenBlockPairing` along arbitrary `HasFDerivAt` curves
`(uPath, zPath, vPath, eigPath)` into the state, parameter, adjoint, and eigenblock factors. -/
theorem hasFDerivAt_eigenBlockPairing_along {N : ℕ} {g : U × M × Z → ℝ}
    {R : U × M × Z → StrongDual ℝ V} (Cinv : M →L[ℝ] StrongDual ℝ M) (mBar : M)
    (uStar : U) (eigStar : EigenBlockDual U V M N)
    {uPath : X → U} {zPath : X → Z} {vPath : X → V}
    {lamPath : Fin N → X → ℝ} {psiPath : Fin N → X → M}
    {uHatPath : Fin N → X → U} {vHatPath : Fin N → X → V}
    {Du : X →L[ℝ] U} {Dz : X →L[ℝ] Z} {Dv : X →L[ℝ] V}
    {Dlam : Fin N → StrongDual ℝ X} {Dpsi : Fin N → X →L[ℝ] M}
    {DuHat : Fin N → X →L[ℝ] U} {DvHat : Fin N → X →L[ℝ] V} {x₀ : X}
    (hg : ContDiffAt ℝ 3 g (uPath x₀, mBar, zPath x₀))
    (hR : ContDiffAt ℝ 3 R (uPath x₀, mBar, zPath x₀))
    (hu : HasFDerivAt uPath Du x₀) (hz : HasFDerivAt zPath Dz x₀) (hv : HasFDerivAt vPath Dv x₀)
    (hlam : ∀ n, HasFDerivAt (lamPath n) (Dlam n) x₀)
    (hpsi : ∀ n, HasFDerivAt (psiPath n) (Dpsi n) x₀)
    (huHat : ∀ n, HasFDerivAt (uHatPath n) (DuHat n) x₀)
    (hvHat : ∀ n, HasFDerivAt (vHatPath n) (DvHat n) x₀) :
    let eig₀ : EigenBlockPrimal U V M N :=
      ⟨fun n ↦ lamPath n x₀, fun n ↦ psiPath n x₀, fun n ↦ uHatPath n x₀, fun n ↦ vHatPath n x₀⟩
    HasFDerivAt
      (fun y ↦ eigenBlockPairing g R Cinv (uPath y) mBar (zPath y) (vPath y) uStar
        ⟨fun n ↦ lamPath n y, fun n ↦ psiPath n y, fun n ↦ uHatPath n y, fun n ↦ vHatPath n y⟩
        eigStar)
      ((eigenBlockUGrad g R (uPath x₀) (vPath x₀) mBar (zPath x₀) uStar eig₀ eigStar).comp Du +
        (eigenBlockZGrad g R (uPath x₀) (vPath x₀) mBar (zPath x₀) uStar eig₀ eigStar).comp Dz +
        (eigenBlockVGrad R (uPath x₀) mBar (zPath x₀) uStar eig₀ eigStar).comp Dv +
        ∑ n : Fin N, (-Cinv (psiPath n x₀) (eigStar.psiStar n)) • Dlam n +
        ∑ n : Fin N,
          (partial3M R (uPath x₀) mBar (zPath x₀) (eigStar.psiStar n) +
            partial3U R (uPath x₀) mBar (zPath x₀) (eigStar.uHatStar n)).comp (DvHat n) +
        ∑ n : Fin N,
          (eigenBlockUHatGrad g R (uPath x₀) (vPath x₀) mBar (zPath x₀)
            (eigStar.psiStar n) (eigStar.uHatStar n) (eigStar.vHatStar n)).comp (DuHat n) +
        ∑ n : Fin N,
          (eigenBlockPsiGrad g R Cinv (uPath x₀) (vPath x₀) mBar (zPath x₀)
            eig₀ eigStar n).comp (Dpsi n)) x₀ := by
  intro eig₀
  have hg2 : ContDiffAt ℝ 2 g (uPath x₀, mBar, zPath x₀) := hg.of_le (by norm_num)
  have hR2 : ContDiffAt ℝ 2 R (uPath x₀, mBar, zPath x₀) := hR.of_le (by norm_num)
  have ht1 := (hasFDerivAt_partial3_const_clm mBar hR2 hu hz hv (uStar, 0, 0)).fun_add
    (hasFDerivAt_partial3_const_R mBar hg2 hu hz (uStar, 0, 0))
  have ht2 := HasFDerivAt.fun_sum fun n (_ : n ∈ Finset.univ) ↦ by
    have hb := hasFDerivAt_ebPairedBlock mBar (0, eigStar.psiStar n, 0)
      hg hR hu hz hv (hpsi n) (huHat n) (hvHat n)
    have hc : HasFDerivAt (fun y ↦ Cinv (psiPath n y) (eigStar.psiStar n))
        (((apply ℝ ℝ (eigStar.psiStar n)).comp Cinv).comp (Dpsi n)) x₀ :=
      ((apply ℝ ℝ (eigStar.psiStar n)).comp Cinv).hasFDerivAt.comp x₀ (hpsi n)
    exact hb.fun_sub ((hlam n).mul hc)
  have ht3 := hasFDerivAt_ebOrthBlock Cinv eigStar.lamStar hpsi
  have ht4 := HasFDerivAt.fun_sum fun n (_ : n ∈ Finset.univ) ↦ by
    have hu3 : HasFDerivAt (fun y ↦ (uHatPath n y, (0 : M), (0 : Z)))
        ((inj3U U M Z).comp (DuHat n)) x₀ :=
      ((huHat n).prodMk (hasFDerivAt_const (0 : M × Z) x₀)).congr_fderiv
        (ext fun _ ↦ (inj3U_apply _).symm)
    have hp3 : HasFDerivAt (fun y ↦ ((0 : U), psiPath n y, (0 : Z)))
        ((inj3M U M Z).comp (Dpsi n)) x₀ :=
      ((hasFDerivAt_const (0 : U) x₀).prodMk
        ((hpsi n).prodMk (hasFDerivAt_const (0 : Z) x₀))).congr_fderiv
        (ext fun _ ↦ (inj3M_apply _).symm)
    exact (hasFDerivAt_partial3_var_const mBar hR2 hu hz hu3 (eigStar.vHatStar n)).fun_add
      (hasFDerivAt_partial3_var_const mBar hR2 hu hz hp3 (eigStar.vHatStar n))
  have ht5 := HasFDerivAt.fun_sum fun n (_ : n ∈ Finset.univ) ↦
    hasFDerivAt_ebPairedBlock mBar (eigStar.uHatStar n, 0, 0)
      hg hR hu hz hv (hpsi n) (huHat n) (hvHat n)
  have htot := (((ht1.fun_add ht2).fun_add ht3).fun_add ht4).fun_add ht5
  clear ht1 ht2 ht3 ht4 ht5 hg2 hR2 hg hR hu hz hv hlam hpsi huHat hvHat
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · dsimp only [Function.comp_def]
    rw [eigenBlockPairing_def]
    simp only [hessianAction3_def, partial3U_apply, partial3M_apply, Pi.mul_apply]
  · clear htot
    ext dx
    simp only [add_apply, sub_apply, sum_apply, smul_apply, comp_apply, apply_apply, smul_eq_mul,
      eigenBlockUGrad_apply, eigenBlockZGrad_apply, eigenBlockVGrad_apply,
      eigenBlockUHatGrad_apply, eigenBlockPsiGrad_apply, d2Slice_apply, d2SliceR_apply,
      d3Slice_apply, d3SliceR_apply, partial3U_apply, partial3M_apply, inj3U_apply, inj3M_apply,
      inj3Z_apply, secondDir_def, eig₀]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib]
    ring

/-- Partial Fréchet derivative of `eigenBlockPairing` with respect to `u` for `C³` maps `g, R`. -/
theorem hasFDerivAt_eigenBlockPairing_u {N : ℕ} {g : U × M × Z → ℝ}
    {R : U × M × Z → StrongDual ℝ V} (Cinv : M →L[ℝ] StrongDual ℝ M)
    {u : U} (mBar : M) {z : Z} (v : V) (uStar : U)
    (eig : EigenBlockPrimal U V M N) (eigStar : EigenBlockDual U V M N)
    (hg : ContDiffAt ℝ 3 g (u, mBar, z)) (hR : ContDiffAt ℝ 3 R (u, mBar, z)) :
    HasFDerivAt (fun u' ↦ eigenBlockPairing g R Cinv u' mBar z v uStar eig eigStar)
      (eigenBlockUGrad g R u v mBar z uStar eig eigStar) u := by
  have h := hasFDerivAt_eigenBlockPairing_along Cinv mBar uStar eigStar
    (uPath := fun u' : U ↦ u') (zPath := fun _ : U ↦ z) (vPath := fun _ : U ↦ v)
    (lamPath := fun n _ ↦ eig.lam n) (psiPath := fun n _ ↦ eig.psi n)
    (uHatPath := fun n _ ↦ eig.uHat n) (vHatPath := fun n _ ↦ eig.vHat n)
    (Du := ContinuousLinearMap.id ℝ U) (Dz := 0) (Dv := 0)
    (Dlam := fun _ ↦ 0) (Dpsi := fun _ ↦ 0) (DuHat := fun _ ↦ 0) (DvHat := fun _ ↦ 0)
    hg hR (hasFDerivAt_id u) (hasFDerivAt_const z u) (hasFDerivAt_const v u)
    (fun _ ↦ hasFDerivAt_const _ _) (fun _ ↦ hasFDerivAt_const _ _)
    (fun _ ↦ hasFDerivAt_const _ _) (fun _ ↦ hasFDerivAt_const _ _)
  refine h.congr_fderiv ?_
  ext uTilde; simp

/-- Partial Fréchet derivative of `eigenBlockPairing` with respect to `z` for `C³` maps `g, R`. -/
theorem hasFDerivAt_eigenBlockPairing_z {N : ℕ} {g : U × M × Z → ℝ}
    {R : U × M × Z → StrongDual ℝ V} (Cinv : M →L[ℝ] StrongDual ℝ M)
    {u : U} (mBar : M) {z : Z} (v : V) (uStar : U)
    (eig : EigenBlockPrimal U V M N) (eigStar : EigenBlockDual U V M N)
    (hg : ContDiffAt ℝ 3 g (u, mBar, z)) (hR : ContDiffAt ℝ 3 R (u, mBar, z)) :
    HasFDerivAt (fun z' ↦ eigenBlockPairing g R Cinv u mBar z' v uStar eig eigStar)
      (eigenBlockZGrad g R u v mBar z uStar eig eigStar) z := by
  have h := hasFDerivAt_eigenBlockPairing_along Cinv mBar uStar eigStar
    (uPath := fun _ : Z ↦ u) (zPath := fun z' : Z ↦ z') (vPath := fun _ : Z ↦ v)
    (lamPath := fun n _ ↦ eig.lam n) (psiPath := fun n _ ↦ eig.psi n)
    (uHatPath := fun n _ ↦ eig.uHat n) (vHatPath := fun n _ ↦ eig.vHat n)
    (Du := 0) (Dz := ContinuousLinearMap.id ℝ Z) (Dv := 0)
    (Dlam := fun _ ↦ 0) (Dpsi := fun _ ↦ 0) (DuHat := fun _ ↦ 0) (DvHat := fun _ ↦ 0)
    hg hR (hasFDerivAt_const u z) (hasFDerivAt_id z) (hasFDerivAt_const v z)
    (fun _ ↦ hasFDerivAt_const _ _) (fun _ ↦ hasFDerivAt_const _ _)
    (fun _ ↦ hasFDerivAt_const _ _) (fun _ ↦ hasFDerivAt_const _ _)
  refine h.congr_fderiv ?_
  ext zTilde; simp

end EigenBlockChainRule

section SmoothPenaltyChainRule

variable {U V M Z X : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Master Fréchet chain rule for the penalized smoothed low-rank Taylor chance gap
`y ↦ quadPenalty γ (taylorSmoothChanceGap ...)` along arbitrary differentiable trajectories
`(uPath, vFPath, lamFPath, psiFPath, zPath)`. -/
theorem hasFDerivAt_taylorSmoothPenalty_along {Mf Nf : ℕ}
    {f : U × M × Z → ℝ} {R : U × M × Z → StrongDual ℝ V}
    (Cinv : M →L[ℝ] StrongDual ℝ M) (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    {uPath : X → U} {vFPath : X → V} {lamFPath : Fin Nf → X → ℝ} {psiFPath : Fin Nf → X → M}
    {zPath : X → Z} {Du : X →L[ℝ] U} {DvF : X →L[ℝ] V}
    {DlamF : Fin Nf → StrongDual ℝ X} {DpsiF : Fin Nf → X →L[ℝ] M} {Dz : X →L[ℝ] Z} {x₀ : X}
    (hf : ContDiffAt ℝ 2 f (uPath x₀, mBar, zPath x₀))
    (hR : ContDiffAt ℝ 2 R (uPath x₀, mBar, zPath x₀))
    (hu : HasFDerivAt uPath Du x₀) (hvF : HasFDerivAt vFPath DvF x₀)
    (hlamF : ∀ n, HasFDerivAt (lamFPath n) (DlamF n) x₀)
    (hpsiF : ∀ n, HasFDerivAt (psiFPath n) (DpsiF n) x₀)
    (hz : HasFDerivAt zPath Dz x₀) :
    let u₀ := uPath x₀
    let vF₀ := vFPath x₀
    let lamF₀ := fun n ↦ lamFPath n x₀
    let psiF₀ := fun n ↦ psiFPath n x₀
    let z₀ := zPath x₀
    let dF := taylorMeanWeightF f R Cinv mBar mSamples β γ α u₀ vF₀ lamF₀ psiF₀ z₀
    let mF := taylorSampleDirectionF f R Cinv mBar mSamples β γ α u₀ vF₀ lamF₀ psiF₀ z₀
    HasFDerivAt
      (fun y ↦ quadPenalty γ (taylorSmoothChanceGap f R Cinv mBar mSamples β α
        (uPath y) (vFPath y) (fun n ↦ lamFPath n y) (fun n ↦ psiFPath n y) (zPath y)))
      (dF • ((partial3U f u₀ mBar z₀).comp Du + (partial3Z f u₀ mBar z₀).comp Dz) +
        (apply ℝ ℝ vF₀).comp
          ((fderiv ℝ (fderiv ℝ R) (u₀, mBar, z₀) (0, mF, 0)).comp
            (Du.prod ((0 : X →L[ℝ] M).prod Dz))) +
        (fderiv ℝ (fderiv ℝ f) (u₀, mBar, z₀) (0, mF, 0)).comp
          (Du.prod ((0 : X →L[ℝ] M).prod Dz)) +
        (partial3M R u₀ mBar z₀ mF).comp DvF +
        (∑ n : Fin Nf,
          taylorEigenWeightF f R Cinv mBar mSamples β γ α u₀ vF₀ lamF₀ psiF₀ z₀ n • DlamF n) +
        (∑ n : Fin Nf,
          (taylorPsiFCostGrad f R Cinv mBar mSamples β γ α u₀ vF₀ lamF₀ psiF₀ z₀ n).comp
            (DpsiF n))) x₀ := by
  intro u₀ vF₀ lamF₀ psiF₀ z₀ dF mF
  let xPath : X → U × M × Z := fun y ↦ (uPath y, mBar, zPath y)
  let Dx : X →L[ℝ] U × M × Z := Du.prod ((0 : X →L[ℝ] M).prod Dz)
  have hx : HasFDerivAt xPath Dx x₀ :=
    hu.prodMk ((hasFDerivAt_const mBar x₀).prodMk hz)
  have hg_i (i : Fin Mf) : HasFDerivAt
      (fun y ↦ taylorLRValue f R Cinv mBar (uPath y) (vFPath y)
        (fun n ↦ lamFPath n y) (fun n ↦ psiFPath n y) (zPath y) (mSamples i))
      ((fderiv ℝ f (xPath x₀)).comp Dx +
        (fderiv ℝ (fderiv ℝ f) (xPath x₀) (0, mSamples i - mBar, 0)).comp Dx +
        (apply ℝ ℝ vF₀).comp
          ((fderiv ℝ (fderiv ℝ R) (xPath x₀) (0, mSamples i - mBar, 0)).comp Dx) +
        (partial3M R u₀ mBar z₀ (mSamples i - mBar)).comp DvF +
        (1 / 2 : ℝ) • ∑ n : Fin Nf,
          ((Cinv (psiF₀ n) (mSamples i - mBar)) ^ 2 • DlamF n +
            (2 * lamF₀ n * Cinv (psiF₀ n) (mSamples i - mBar)) •
              (((apply ℝ ℝ (mSamples i - mBar)).comp Cinv).comp (DpsiF n)))) x₀ := by
    let Δ := mSamples i - mBar
    have hf0 := hf.differentiableAt (by simp) |>.hasFDerivAt.comp x₀ hx
    have hf1 := (hasFDerivAt_fderiv_apply hf (0, Δ, 0)).comp x₀ hx
    have hR0 := ((hasFDerivAt_fderiv_apply hR (0, Δ, 0)).comp x₀ hx).clm_apply hvF
    have hR0' : HasFDerivAt (fun y ↦ partial3M R (uPath y) mBar (zPath y) Δ (vFPath y))
        ((apply ℝ ℝ vF₀).comp ((fderiv ℝ (fderiv ℝ R) (xPath x₀) (0, Δ, 0)).comp Dx) +
          (partial3M R u₀ mBar z₀ Δ).comp DvF) x₀ := by
      refine (hR0.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_fderiv
        (ext fun dx ↦ ?_)
      · simp [xPath, partial3M_apply]
      · simp only [add_apply, comp_apply, apply_apply, flip_apply, partial3M_apply, xPath,
          u₀, z₀, vF₀]
        rw [add_comm]; congr 1
        have hs := congrArg (fun L : StrongDual ℝ V ↦ L (vFPath x₀))
          (secondDir_symm hR (0, Δ, 0) (Dx dx))
        simpa only [secondDir_def] using hs.symm
    have hsum : HasFDerivAt
        (fun y ↦ ∑ n : Fin Nf, lamFPath n y * (Cinv (psiFPath n y) Δ) ^ 2)
        (∑ n : Fin Nf,
          ((Cinv (psiF₀ n) Δ) ^ 2 • DlamF n +
            (2 * lamF₀ n * Cinv (psiF₀ n) Δ) • (((apply ℝ ℝ Δ).comp Cinv).comp (DpsiF n))))
        x₀ := by
      refine HasFDerivAt.fun_sum fun n _ ↦ ?_
      let LΔ : StrongDual ℝ M := (apply ℝ ℝ Δ).comp Cinv
      have hL : HasFDerivAt (fun y ↦ LΔ (psiFPath n y)) (LΔ.comp (DpsiF n)) x₀ :=
        LΔ.hasFDerivAt.comp x₀ (hpsiF n)
      have hsq : HasFDerivAt (fun y ↦ (LΔ (psiFPath n y)) ^ 2)
          ((2 * LΔ (psiF₀ n)) • (LΔ.comp (DpsiF n))) x₀ := by
        have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * LΔ (psiF₀ n)) (LΔ (psiF₀ n)) := by
          simpa [pow_one] using hasDerivAt_pow 2 (LΔ (psiF₀ n))
        exact hp.comp_hasFDerivAt x₀ hL
      refine ((hlamF n).mul hsq).congr_fderiv (ext fun dx ↦ ?_)
      simp only [add_apply, smul_apply, comp_apply, apply_apply, smul_eq_mul, LΔ, psiF₀, lamF₀]
      ring
    have hq := (((hf0.fun_add hf1).fun_add hR0').fun_add (hsum.const_mul (1 / 2 : ℝ)))
    refine (hq.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
    · dsimp only [Function.comp_def]
      rw [taylorLRValue_def, taylorLowRankQuad_def, reducedGradM_apply, partial3M_apply]
      ring
    · ext dx
      simp only [add_apply, smul_apply, sum_apply, comp_apply, apply_apply, smul_eq_mul, xPath, Δ]
      have hsf :=
        secondDir_symm (x := (uPath x₀, mBar, zPath x₀)) hf (Dx dx) (0, mSamples i - mBar, 0)
      simp only [secondDir_def] at hsf
      rw [← hsf]
      ring
  have hpen := hasFDerivAt_quadPenalty_taylorSmoothChanceGap f R Cinv mBar mSamples β γ α
    uPath vFPath (fun y n ↦ lamFPath n y) (fun y n ↦ psiFPath n y) zPath hg_i
  refine hpen.congr_fderiv ?_
  ext dx
  have hlin_f :
      fderiv ℝ (fderiv ℝ f) (uPath x₀, mBar, zPath x₀) (0, mF, 0) (Dx dx) =
        quadPenaltyDeriv γ
            (taylorSmoothChanceGap f R Cinv mBar mSamples β α u₀ vF₀ lamF₀ psiF₀ z₀) *
          ((Mf : ℝ)⁻¹ * ∑ i : Fin Mf,
            logisticSmoothDeriv β (taylorLRValue f R Cinv mBar u₀ vF₀ lamF₀ psiF₀ z₀ (mSamples i)) *
              fderiv ℝ (fderiv ℝ f) (uPath x₀, mBar, zPath x₀)
                (0, mSamples i - mBar, 0) (Dx dx)) := by
    have h := dual_apply_taylorSampleDirectionF
      ((fderiv ℝ (fderiv ℝ f) (uPath x₀, mBar, zPath x₀)).flip (Dx dx) |>.comp (inj3M U M Z))
      f R Cinv mBar mSamples β γ α u₀ vF₀ lamF₀ psiF₀ z₀
    have hflip : ∀ m' : M,
        (((fderiv ℝ (fderiv ℝ f) (uPath x₀, mBar, zPath x₀)).flip (Dx dx)).comp
          (inj3M U M Z)) m' =
          fderiv ℝ (fderiv ℝ f) (uPath x₀, mBar, zPath x₀) (0, m', 0) (Dx dx) := fun m' ↦ by
      simp [comp_apply, flip_apply, inj3M_apply]
    simpa [hflip, mF] using h
  have hlin_R :
      fderiv ℝ (fderiv ℝ R) (uPath x₀, mBar, zPath x₀) (0, mF, 0) (Dx dx) vF₀ =
        quadPenaltyDeriv γ
            (taylorSmoothChanceGap f R Cinv mBar mSamples β α u₀ vF₀ lamF₀ psiF₀ z₀) *
          ((Mf : ℝ)⁻¹ * ∑ i : Fin Mf,
            logisticSmoothDeriv β (taylorLRValue f R Cinv mBar u₀ vF₀ lamF₀ psiF₀ z₀ (mSamples i)) *
              fderiv ℝ (fderiv ℝ R) (uPath x₀, mBar, zPath x₀) (0, mSamples i - mBar, 0)
                (Dx dx) vF₀) := by
    let L_R : StrongDual ℝ M :=
      (apply ℝ ℝ vF₀).comp
        (((fderiv ℝ (fderiv ℝ R) (uPath x₀, mBar, zPath x₀)).flip (Dx dx)).comp (inj3M U M Z))
    have h := dual_apply_taylorSampleDirectionF L_R
      f R Cinv mBar mSamples β γ α u₀ vF₀ lamF₀ psiF₀ z₀
    have hflip : ∀ m' : M,
        L_R m' = fderiv ℝ (fderiv ℝ R) (uPath x₀, mBar, zPath x₀) (0, m', 0) (Dx dx) vF₀ := by
      intro m'
      simp [L_R]
    simpa [hflip, mF] using h
  have hlin_Rm :
      partial3M R u₀ mBar z₀ mF (DvF dx) =
        quadPenaltyDeriv γ
            (taylorSmoothChanceGap f R Cinv mBar mSamples β α u₀ vF₀ lamF₀ psiF₀ z₀) *
          ((Mf : ℝ)⁻¹ * ∑ i : Fin Mf,
            logisticSmoothDeriv β (taylorLRValue f R Cinv mBar u₀ vF₀ lamF₀ psiF₀ z₀ (mSamples i)) *
              partial3M R u₀ mBar z₀ (mSamples i - mBar) (DvF dx)) := by
    simpa [mF] using dual_apply_taylorSampleDirectionF
      ((apply ℝ ℝ (DvF dx)).comp (partial3M R u₀ mBar z₀))
      f R Cinv mBar mSamples β γ α u₀ vF₀ lamF₀ psiF₀ z₀
  have hdx_f : fderiv ℝ f (xPath x₀) (Dx dx) =
      partial3U f u₀ mBar z₀ (Du dx) + partial3Z f u₀ mBar z₀ (Dz dx) := by
    have hs : Dx dx = (Du dx, (0 : M), (0 : Z)) + ((0 : U), (0 : M), Dz dx) := by
      ext <;> simp [Dx]
    rw [hs, map_add, partial3U_apply, partial3Z_apply]
  simp only [add_apply, smul_apply, sum_apply, comp_apply, apply_apply, smul_eq_mul, xPath]
  rw [hlin_f, hlin_R, hlin_Rm, hdx_f]
  simp only [taylorMeanWeightF_def, taylorEigenWeightF_def, taylorPsiFCostGrad_apply,
    dF, u₀, vF₀, lamF₀, psiF₀, z₀]
  have hsum_lam :
      (∑ n : Fin Nf,
        quadPenaltyDeriv γ
            (taylorSmoothChanceGap f R Cinv mBar mSamples β α (uPath x₀) (vFPath x₀)
              (fun n ↦ lamFPath n x₀) (fun n ↦ psiFPath n x₀) (zPath x₀)) *
          ((2 * (Mf : ℝ))⁻¹ * ∑ i : Fin Mf,
            logisticSmoothDeriv β (taylorLRValue f R Cinv mBar (uPath x₀) (vFPath x₀)
              (fun n ↦ lamFPath n x₀) (fun n ↦ psiFPath n x₀) (zPath x₀) (mSamples i)) *
              (Cinv (psiFPath n x₀) (mSamples i - mBar)) ^ 2) * DlamF n dx) =
      quadPenaltyDeriv γ
          (taylorSmoothChanceGap f R Cinv mBar mSamples β α (uPath x₀) (vFPath x₀)
            (fun n ↦ lamFPath n x₀) (fun n ↦ psiFPath n x₀) (zPath x₀)) * (Mf : ℝ)⁻¹ *
        ∑ i : Fin Mf,
          logisticSmoothDeriv β (taylorLRValue f R Cinv mBar (uPath x₀) (vFPath x₀)
            (fun n ↦ lamFPath n x₀) (fun n ↦ psiFPath n x₀) (zPath x₀) (mSamples i)) *
            ((1 / 2 : ℝ) * ∑ n : Fin Nf,
              (Cinv (psiFPath n x₀) (mSamples i - mBar)) ^ 2 * DlamF n dx) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_inv]; ring
  have hsum_psi :
      (∑ n : Fin Nf,
        lamFPath n x₀ *
          quadPenaltyDeriv γ (taylorSmoothChanceGap f R Cinv mBar mSamples β α (uPath x₀)
            (vFPath x₀) (fun n ↦ lamFPath n x₀) (fun n ↦ psiFPath n x₀) (zPath x₀)) *
          (Mf : ℝ)⁻¹ *
          ∑ i : Fin Mf,
            logisticSmoothDeriv β (taylorLRValue f R Cinv mBar (uPath x₀) (vFPath x₀)
              (fun n ↦ lamFPath n x₀) (fun n ↦ psiFPath n x₀) (zPath x₀) (mSamples i)) *
              Cinv (psiFPath n x₀) (mSamples i - mBar) * Cinv (DpsiF n dx) (mSamples i - mBar)) =
      quadPenaltyDeriv γ
          (taylorSmoothChanceGap f R Cinv mBar mSamples β α (uPath x₀) (vFPath x₀)
            (fun n ↦ lamFPath n x₀) (fun n ↦ psiFPath n x₀) (zPath x₀)) * (Mf : ℝ)⁻¹ *
        ∑ i : Fin Mf,
          logisticSmoothDeriv β (taylorLRValue f R Cinv mBar (uPath x₀) (vFPath x₀)
            (fun n ↦ lamFPath n x₀) (fun n ↦ psiFPath n x₀) (zPath x₀) (mSamples i)) *
            ((1 / 2 : ℝ) * ∑ n : Fin Nf,
              2 * lamFPath n x₀ * Cinv (psiFPath n x₀) (mSamples i - mBar) *
                Cinv (DpsiF n dx) (mSamples i - mBar)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hsum_lam, hsum_psi]
  have hU :
      quadPenaltyDeriv γ
            (taylorSmoothChanceGap f R Cinv mBar mSamples β α (uPath x₀) (vFPath x₀)
              (fun n ↦ lamFPath n x₀) (fun n ↦ psiFPath n x₀) (zPath x₀)) *
          ((Mf : ℝ)⁻¹ * ∑ i : Fin Mf,
            logisticSmoothDeriv β (taylorLRValue f R Cinv mBar (uPath x₀) (vFPath x₀)
              (fun n ↦ lamFPath n x₀) (fun n ↦ psiFPath n x₀) (zPath x₀) (mSamples i))) *
          (partial3U f (uPath x₀) mBar (zPath x₀) (Du dx) +
            partial3Z f (uPath x₀) mBar (zPath x₀) (Dz dx)) =
        quadPenaltyDeriv γ
            (taylorSmoothChanceGap f R Cinv mBar mSamples β α (uPath x₀) (vFPath x₀)
              (fun n ↦ lamFPath n x₀) (fun n ↦ psiFPath n x₀) (zPath x₀)) *
          ((Mf : ℝ)⁻¹ * ∑ i : Fin Mf,
            logisticSmoothDeriv β (taylorLRValue f R Cinv mBar (uPath x₀) (vFPath x₀)
              (fun n ↦ lamFPath n x₀) (fun n ↦ psiFPath n x₀) (zPath x₀) (mSamples i)) *
              (partial3U f (uPath x₀) mBar (zPath x₀) (Du dx) +
                partial3Z f (uPath x₀) mBar (zPath x₀) (Dz dx))) := by
    rw [mul_assoc]; congr 1; rw [mul_assoc, Finset.sum_mul]
  rw [hU]
  rw [show ∀ (c a : ℝ) (s₁ s₂ s₃ s₄ s₅ s₆ : ℝ),
      c * (a * s₁) + c * (a * s₂) + c * (a * s₃) + c * (a * s₄) + c * a * s₅ + c * a * s₆ =
        c * a * (s₁ + s₂ + s₃ + s₄ + s₅ + s₆) from fun _ _ _ _ _ _ _ _ ↦ by ring]
  simp only [← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have ha1 :
      (∑ x : Fin Nf,
        logisticSmoothDeriv β (taylorLRValue f R Cinv mBar (uPath x₀) (vFPath x₀)
            (fun n ↦ lamFPath n x₀) (fun n ↦ psiFPath n x₀) (zPath x₀) (mSamples i)) *
          (1 / 2 * ((Cinv (psiFPath x x₀) (mSamples i - mBar)) ^ 2 * DlamF x dx))) =
      ∑ x : Fin Nf,
        logisticSmoothDeriv β (taylorLRValue f R Cinv mBar (uPath x₀) (vFPath x₀)
            (fun n ↦ lamFPath n x₀) (fun n ↦ psiFPath n x₀) (zPath x₀) (mSamples i)) *
          ((Cinv (psiFPath x x₀) (mSamples i - mBar)) ^ 2 * DlamF x dx) * (1 / 2) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have ha2 :
      (∑ x : Fin Nf,
        logisticSmoothDeriv β (taylorLRValue f R Cinv mBar (uPath x₀) (vFPath x₀)
            (fun n ↦ lamFPath n x₀) (fun n ↦ psiFPath n x₀) (zPath x₀) (mSamples i)) *
          (1 / 2 * (2 * lamFPath x x₀ * Cinv (psiFPath x x₀) (mSamples i - mBar) *
            Cinv (DpsiF x dx) (mSamples i - mBar)))) =
      ∑ x : Fin Nf,
        logisticSmoothDeriv β (taylorLRValue f R Cinv mBar (uPath x₀) (vFPath x₀)
            (fun n ↦ lamFPath n x₀) (fun n ↦ psiFPath n x₀) (zPath x₀) (mSamples i)) *
          (lamFPath x x₀ * Cinv (psiFPath x x₀) (mSamples i - mBar) *
            Cinv (DpsiF x dx) (mSamples i - mBar) * 2) * (1 / 2) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [ha1, ha2]
  ring

end SmoothPenaltyChainRule

end Papers.arxiv_2011_09985

end
