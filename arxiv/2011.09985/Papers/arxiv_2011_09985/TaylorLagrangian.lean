module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peng Chen and Omar Ghattas, "Taylor approximation for chance constrained optimization problems
governed by partial differential equations with high-dimensional random parameters",
arXiv:2011.09985 (v1), https://arxiv.org/abs/2011.09985v1. Original paper copyright (c) 2020 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2011_09985.CostGradient

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Low-Rank Quadratic Taylor Cost Approximation, Full Lagrangian, and Objective Eigenblock Variations

This module formalizes the first part of Section 4.4.2 of Chen and Ghattas (`arXiv:2011.09985v1`):

1. **Low-rank quadratic Taylor chance approximation and cost functional**: reduced parameter
   gradient `reducedGradM`, triple-product meta-Lagrangian Hessian action `hessianAction3` (and
   its identification with the slice `metaLagrangian` of `AdjointDerivatives`), sampled low-rank
   quadratic Taylor value `taylorLRValue`, smoothed chance-constraint gap `taylorSmoothChanceGap`,
   and exterior-penalized Taylor cost functional `taylorCostApprox`.
2. **Full 23-argument Lagrangian `L_2` and primal feasibility collapse**: primal and multiplier
   eigenblock structures `EigenBlockPrimal` and `EigenBlockDual`, eigenblock constraint pairing
   `eigenBlockPairing`, full Lagrangian `taylorLagrangian`, and collapse
   `taylorLagrangian_eq_taylorCostApprox` whenever the state, adjoint, generalized eigenpair,
   `C⁻¹`-orthonormality, and incremental state/adjoint equations hold.
3. **Generic eigenblock variations and `q`-block multiplier stationarity**: exact partial Fréchet
   derivatives of `eigenBlockPairing` (`lam`, `vHat`, `uHat`, `psi`, `v`) and of `taylorLagrangian`
   with respect to `lamQ`, `vHatQ`, `uHatQ`, `psiQ`, and `vQ`, closed-form multiplier scaling
   identities (`1 / 2` for the `q`-block), and automatic vanishing of the `psiQ`-variation under
   the closed-form `q`-multipliers.

## Main declarations

- `Papers.arxiv_2011_09985.reducedGradM`, `Papers.arxiv_2011_09985.hessianAction3`,
  `Papers.arxiv_2011_09985.hessianAction3_eq_fderiv_metaLagrangian_m`.
- `Papers.arxiv_2011_09985.taylorLRValue`, `Papers.arxiv_2011_09985.taylorSmoothChanceGap`,
  `Papers.arxiv_2011_09985.taylorCostApprox`.
- `Papers.arxiv_2011_09985.EigenBlockPrimal`, `Papers.arxiv_2011_09985.EigenBlockDual`,
  `Papers.arxiv_2011_09985.eigenBlockPairing`, `Papers.arxiv_2011_09985.taylorLagrangian`,
  `Papers.arxiv_2011_09985.taylorLagrangian_eq_taylorCostApprox`.
- `Papers.arxiv_2011_09985.hasDerivAt_eigenBlockPairing_lam`,
  `Papers.arxiv_2011_09985.hasFDerivAt_eigenBlockPairing_vHat`,
  `Papers.arxiv_2011_09985.hasFDerivAt_eigenBlockPairing_uHat`,
  `Papers.arxiv_2011_09985.hasFDerivAt_eigenBlockPairing_psi`,
  `Papers.arxiv_2011_09985.hasFDerivAt_eigenBlockPairing_v`,
  `Papers.arxiv_2011_09985.hasDerivAt_taylorLagrangian_lamQ`,
  `Papers.arxiv_2011_09985.hasFDerivAt_taylorLagrangian_vHatQ`,
  `Papers.arxiv_2011_09985.hasFDerivAt_taylorLagrangian_uHatQ`,
  `Papers.arxiv_2011_09985.hasFDerivAt_taylorLagrangian_psiQ`,
  `Papers.arxiv_2011_09985.fderiv_taylorLagrangian_psiQ_eq_zero`,
  `Papers.arxiv_2011_09985.hasFDerivAt_taylorLagrangian_vQ`,
  `Papers.arxiv_2011_09985.fderiv_taylorLagrangian_vQ_eq_zero_iff`.

## Source correspondence

- `arXiv:2011.09985v1` (`article.tex`, Section 4.4.2,
  lines 753–830):
  -  and smoothed low-rank Taylor gap (lines 753–766): `reducedGradM`,
    `hessianAction3`, `taylorLRValue`, `taylorSmoothChanceGap`, `taylorCostApprox`.
  -  (lines 771–790): `EigenBlockPrimal`, `EigenBlockDual`,
    `eigenBlockPairing`, `taylorLagrangian`, `taylorLagrangian_expanded`,
    `taylorLagrangian_eq_taylorCostApprox`.
  - , , ,
     (lines 803–830): `hasDerivAt_taylorLagrangian_lamQ`,
    `deriv_taylorLagrangian_lamQ_eq_zero_of_half`, `hasFDerivAt_taylorLagrangian_vHatQ`,
    `fderiv_taylorLagrangian_vHatQ_eq_zero_iff`, `fderiv_taylorLagrangian_vHatQ_eq_zero_of_half`,
    `hasFDerivAt_taylorLagrangian_uHatQ`, `fderiv_taylorLagrangian_uHatQ_eq_zero_iff`,
    `fderiv_taylorLagrangian_uHatQ_eq_zero_of_half`, `hasFDerivAt_taylorLagrangian_psiQ`,
    `fderiv_taylorLagrangian_psiQ_eq_zero`, `hasFDerivAt_taylorLagrangian_vQ`,
    `fderiv_taylorLagrangian_vQ_eq_zero_iff`.

## Formalization Notes

None (constraint-block and eigenvector-sensitivity discrepancies in lines 832–970 are formalized
in `TaylorGradient.lean`).
-/

public section

noncomputable section

open Filter Topology ContinuousLinearMap

namespace Papers.arxiv_2011_09985

/-! ### 1. Low-Rank Quadratic Taylor Chance Approximation and Cost Functional -/

section TaylorCostDefs

variable {U V M Z : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Reduced parameter gradient functional
`mTilde ↦ ∂_m f(u, mBar, z) mTilde + ∂_m R(u, mBar, z) mTilde vF` at `(u, vF, mBar, z)`. -/
def reducedGradM (f : U × M × Z → ℝ) (R : U × M × Z → StrongDual ℝ V)
    (u : U) (vF : V) (mBar : M) (z : Z) : StrongDual ℝ M :=
  partial3M f u mBar z + (apply ℝ ℝ vF).comp (partial3M R u mBar z)

/-- Definitional unfolding of `reducedGradM`. -/
theorem reducedGradM_def (f : U × M × Z → ℝ) (R : U × M × Z → StrongDual ℝ V)
    (u : U) (vF : V) (mBar : M) (z : Z) :
    reducedGradM f R u vF mBar z =
      partial3M f u mBar z + (apply ℝ ℝ vF).comp (partial3M R u mBar z) := by rfl

@[simp]
theorem reducedGradM_apply (f : U × M × Z → ℝ) (R : U × M × Z → StrongDual ℝ V)
    (u : U) (vF : V) (mBar : M) (z : Z) (mTilde : M) :
    reducedGradM f R u vF mBar z mTilde =
      partial3M f u mBar z mTilde + partial3M R u mBar z mTilde vF := by rfl

/-- Meta-Lagrangian Hessian action functional `⟨mTilde, ∇_m² ḡ mHat⟩` on the triple product
`U × M × Z` evaluated at `(u, v, mBar, z; uHat, vHat, mHat)` in direction `mTilde`. -/
def hessianAction3 (g : U × M × Z → ℝ) (R : U × M × Z → StrongDual ℝ V)
    (u : U) (v : V) (mBar : M) (z : Z) (uHat : U) (vHat : V) (mHat mTilde : M) : ℝ :=
  partial3M R u mBar z mTilde vHat +
    secondDir R (u, mBar, z) (uHat, 0, 0) (0, mTilde, 0) v +
    secondDir g (u, mBar, z) (uHat, 0, 0) (0, mTilde, 0) +
    secondDir R (u, mBar, z) (0, mHat, 0) (0, mTilde, 0) v +
    secondDir g (u, mBar, z) (0, mHat, 0) (0, mTilde, 0)

/-- Definitional unfolding of `hessianAction3`. -/
theorem hessianAction3_def (g : U × M × Z → ℝ) (R : U × M × Z → StrongDual ℝ V)
    (u : U) (v : V) (mBar : M) (z : Z) (uHat : U) (vHat : V) (mHat mTilde : M) :
    hessianAction3 g R u v mBar z uHat vHat mHat mTilde =
      partial3M R u mBar z mTilde vHat +
        secondDir R (u, mBar, z) (uHat, 0, 0) (0, mTilde, 0) v +
        secondDir g (u, mBar, z) (uHat, 0, 0) (0, mTilde, 0) +
        secondDir R (u, mBar, z) (0, mHat, 0) (0, mTilde, 0) v +
        secondDir g (u, mBar, z) (0, mHat, 0) (0, mTilde, 0) := by rfl

/-- Identification of `hessianAction3` with the `m`-variation of the fixed-`z` `metaLagrangian`
for `C²` maps `g` and `R`. -/
theorem hessianAction3_eq_fderiv_metaLagrangian_m {g : U × M × Z → ℝ}
    {R : U × M × Z → StrongDual ℝ V} {u : U} {v : V} {mBar : M} {z : Z}
    (uHat : U) (vHat : V) (mHat mTilde : M)
    (hg : ContDiffAt ℝ 2 g (u, mBar, z))
    (hR : ContDiffAt ℝ 2 R (u, mBar, z)) :
    hessianAction3 g R u v mBar z uHat vHat mHat mTilde =
      fderiv ℝ (fun m' ↦ metaLagrangian (fun p : U × M ↦ g (p.1, p.2, z))
        (fun p : U × M ↦ R (p.1, p.2, z)) u v m' uHat vHat mHat) mBar mTilde := by
  let gSlice : U × M → ℝ := fun p ↦ g (p.1, p.2, z)
  let RSlice : U × M → StrongDual ℝ V := fun p ↦ R (p.1, p.2, z)
  have hφ : ContDiffAt ℝ 2 (fun p : U × M ↦ (p.1, p.2, z)) (u, mBar) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const)
  have hgS : ContDiffAt ℝ 2 gSlice (u, mBar) := hg.comp (u, mBar) hφ
  have hRS : ContDiffAt ℝ 2 RSlice (u, mBar) := hR.comp (u, mBar) hφ
  rw [fderiv_metaLagrangian_m_apply uHat vHat mHat hgS hRS mTilde]
  have hR1 : partialFDerivM RSlice (u, mBar) mTilde = partial3M R u mBar z mTilde :=
    sliceZ_partialM (hR.differentiableAt (by simp)) mTilde
  have hRv : ContDiffAt ℝ 2 (fun x : U × M × Z ↦ R x v) (u, mBar, z) :=
    (apply ℝ ℝ v).contDiff.contDiffAt.comp (u, mBar, z) hR
  have hMU_R : secondPartialMU (fun p ↦ RSlice p v) (u, mBar) uHat mTilde =
      secondDir R (u, mBar, z) (uHat, 0, 0) (0, mTilde, 0) v := by
    rw [secondPartialMU_def]
    have hs := sliceZ_secondDir hRv (uHat, 0) (0, mTilde)
    dsimp only [RSlice] at *
    rw [hs]
    exact secondDir_clm_comp (apply ℝ ℝ v) hR (uHat, 0, 0) (0, mTilde, 0)
  have hMM_R : secondPartialMM (fun p ↦ RSlice p v) (u, mBar) mHat mTilde =
      secondDir R (u, mBar, z) (0, mHat, 0) (0, mTilde, 0) v := by
    rw [secondPartialMM_def]
    have hs := sliceZ_secondDir hRv (0, mHat) (0, mTilde)
    dsimp only [RSlice] at *
    rw [hs]
    exact secondDir_clm_comp (apply ℝ ℝ v) hR (0, mHat, 0) (0, mTilde, 0)
  have hMU_g : secondPartialMU gSlice (u, mBar) uHat mTilde =
      secondDir g (u, mBar, z) (uHat, 0, 0) (0, mTilde, 0) := by
    rw [secondPartialMU_def]
    exact sliceZ_secondDir hg (uHat, 0) (0, mTilde)
  have hMM_g : secondPartialMM gSlice (u, mBar) mHat mTilde =
      secondDir g (u, mBar, z) (0, mHat, 0) (0, mTilde, 0) := by
    rw [secondPartialMM_def]
    exact sliceZ_secondDir hg (0, mHat) (0, mTilde)
  rw [hessianAction3_def, hR1, hMU_R, hMM_R, hMU_g, hMM_g]

/-- Sampled low-rank quadratic Taylor value `T_2^{LR} f(m, z)` evaluated at parameter `m`. -/
def taylorLRValue {Nf : ℕ} (f : U × M × Z → ℝ) (R : U × M × Z → StrongDual ℝ V)
    (Cinv : M →L[ℝ] StrongDual ℝ M) (mBar : M) (u : U) (vF : V)
    (lamF : Fin Nf → ℝ) (psiF : Fin Nf → M) (z : Z) (m : M) : ℝ :=
  taylorLowRankQuad (f (u, mBar, z)) (reducedGradM f R u vF mBar z) Cinv lamF psiF mBar m

/-- Definitional unfolding of `taylorLRValue`. -/
theorem taylorLRValue_def {Nf : ℕ} (f : U × M × Z → ℝ) (R : U × M × Z → StrongDual ℝ V)
    (Cinv : M →L[ℝ] StrongDual ℝ M) (mBar : M) (u : U) (vF : V)
    (lamF : Fin Nf → ℝ) (psiF : Fin Nf → M) (z : Z) (m : M) :
    taylorLRValue f R Cinv mBar u vF lamF psiF z m =
      taylorLowRankQuad (f (u, mBar, z)) (reducedGradM f R u vF mBar z) Cinv lamF psiF mBar m := by
  rfl

/-- Smoothed sample-averaged low-rank quadratic Taylor chance gap
`g_{β, M_f}(T_2^{LR} f(·, z)) = M_f⁻¹ ∑ i, ℓ_β(T_2^{LR} f(m_i, z)) - α`. -/
def taylorSmoothChanceGap {Mf Nf : ℕ} (f : U × M × Z → ℝ) (R : U × M × Z → StrongDual ℝ V)
    (Cinv : M →L[ℝ] StrongDual ℝ M) (mBar : M) (mSamples : Fin Mf → M) (β α : ℝ)
    (u : U) (vF : V) (lamF : Fin Nf → ℝ) (psiF : Fin Nf → M) (z : Z) : ℝ :=
  saaMean mSamples (fun m ↦ logisticSmooth β (taylorLRValue f R Cinv mBar u vF lamF psiF z m)) - α

/-- Definitional unfolding of `taylorSmoothChanceGap`. -/
theorem taylorSmoothChanceGap_def {Mf Nf : ℕ} (f : U × M × Z → ℝ)
    (R : U × M × Z → StrongDual ℝ V) (Cinv : M →L[ℝ] StrongDual ℝ M) (mBar : M)
    (mSamples : Fin Mf → M) (β α : ℝ) (u : U) (vF : V) (lamF : Fin Nf → ℝ)
    (psiF : Fin Nf → M) (z : Z) :
    taylorSmoothChanceGap f R Cinv mBar mSamples β α u vF lamF psiF z =
      saaMean mSamples
        (fun m ↦ logisticSmooth β (taylorLRValue f R Cinv mBar u vF lamF psiF z m)) - α := by
  rfl

/-- Exterior-penalized low-rank quadratic Taylor cost functional
`E(z) = q(u, mBar, z) + (1 / 2) ∑ n, lamQ n + P z + S_γ(g_{β, M_f}(T_2^{LR} f(·, z)))`. -/
def taylorCostApprox {Mf Nq Nf : ℕ} (q f : U × M × Z → ℝ) (P : Z → ℝ)
    (R : U × M × Z → StrongDual ℝ V) (Cinv : M →L[ℝ] StrongDual ℝ M)
    (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    (u : U) (vF : V) (lamQ : Fin Nq → ℝ) (lamF : Fin Nf → ℝ) (psiF : Fin Nf → M) (z : Z) : ℝ :=
  q (u, mBar, z) + (1 / 2 : ℝ) * (∑ n : Fin Nq, lamQ n) + P z +
    quadPenalty γ (taylorSmoothChanceGap f R Cinv mBar mSamples β α u vF lamF psiF z)

/-- Definitional unfolding of `taylorCostApprox`. -/
theorem taylorCostApprox_def {Mf Nq Nf : ℕ} (q f : U × M × Z → ℝ) (P : Z → ℝ)
    (R : U × M × Z → StrongDual ℝ V) (Cinv : M →L[ℝ] StrongDual ℝ M)
    (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    (u : U) (vF : V) (lamQ : Fin Nq → ℝ) (lamF : Fin Nf → ℝ) (psiF : Fin Nf → M) (z : Z) :
    taylorCostApprox q f P R Cinv mBar mSamples β γ α u vF lamQ lamF psiF z =
      q (u, mBar, z) + (1 / 2 : ℝ) * (∑ n : Fin Nq, lamQ n) + P z +
        quadPenalty γ (taylorSmoothChanceGap f R Cinv mBar mSamples β α u vF lamF psiF z) := by
  rfl

end TaylorCostDefs

/-! ### 2. Primal/Dual Eigenblock Bundles and the Full 23-Argument Lagrangian -/

/-- Primal spectral and incremental PDE variables `(λ_n, ψ_n, û_n, v̂_n)_{n=1}^N` for a low-rank
Hessian block (`q` or `f`). -/
@[ext]
structure EigenBlockPrimal (U V M : Type*) (N : ℕ) where
  /-- Dominant generalized eigenvalues `λ_n`. -/
  lam : Fin N → ℝ
  /-- Generalized eigenvectors `ψ_n`. -/
  psi : Fin N → M
  /-- Incremental forward state solutions `û_n` at direction `ψ_n`. -/
  uHat : Fin N → U
  /-- Incremental adjoint solutions `v̂_n` at direction `ψ_n`. -/
  vHat : Fin N → V

/-- Lagrange multipliers `(λ_{nn'}^*, ψ_n^*, û_n^*, v̂_n^*)` associated with the generalized
eigenvalue, `C⁻¹`-orthonormality, incremental state, and incremental adjoint constraints of a
low-rank Hessian block (`q` or `f`). -/
@[ext]
structure EigenBlockDual (U V M : Type*) (N : ℕ) where
  /-- Scalar multipliers `λ_{nn'}^*` for the `C⁻¹`-orthonormality constraints. -/
  lamStar : Fin N → Fin N → ℝ
  /-- Parameter-space multipliers `ψ_n^*` for the generalized eigenvalue equations. -/
  psiStar : Fin N → M
  /-- State-space multipliers `û_n^*` for the incremental adjoint equations. -/
  uHatStar : Fin N → U
  /-- Adjoint-space multipliers `v̂_n^*` for the incremental forward state equations. -/
  vHatStar : Fin N → V

section FullLagrangian

variable {U V M Z : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Constraint pairing of a single Hessian block (`q` or `f`), enforcing the adjoint equation,
the `N` generalized eigenvalue equations, the `N × N` `C⁻¹`-orthonormality conditions, the `N`
incremental forward state equations, and the `N` incremental adjoint equations. -/
def eigenBlockPairing {N : ℕ} (g : U × M × Z → ℝ) (R : U × M × Z → StrongDual ℝ V)
    (Cinv : M →L[ℝ] StrongDual ℝ M) (u : U) (mBar : M) (z : Z)
    (v : V) (uStar : U) (eig : EigenBlockPrimal U V M N)
    (eigStar : EigenBlockDual U V M N) : ℝ :=
  (partial3U R u mBar z uStar v + partial3U g u mBar z uStar) +
    (∑ n : Fin N,
      (hessianAction3 g R u v mBar z (eig.uHat n) (eig.vHat n) (eig.psi n) (eigStar.psiStar n) -
        eig.lam n * Cinv (eig.psi n) (eigStar.psiStar n))) +
    (∑ n : Fin N, ∑ n' : Fin N,
      eigStar.lamStar n n' * (Cinv (eig.psi n') (eig.psi n) - if n = n' then 1 else 0)) +
    (∑ n : Fin N,
      (partial3U R u mBar z (eig.uHat n) (eigStar.vHatStar n) +
        partial3M R u mBar z (eig.psi n) (eigStar.vHatStar n))) +
    (∑ n : Fin N,
      (partial3U R u mBar z (eigStar.uHatStar n) (eig.vHat n) +
        secondDir R (u, mBar, z) (eig.uHat n, 0, 0) (eigStar.uHatStar n, 0, 0) v +
        secondDir g (u, mBar, z) (eig.uHat n, 0, 0) (eigStar.uHatStar n, 0, 0) +
        secondDir R (u, mBar, z) (0, eig.psi n, 0) (eigStar.uHatStar n, 0, 0) v +
        secondDir g (u, mBar, z) (0, eig.psi n, 0) (eigStar.uHatStar n, 0, 0)))

/-- Definitional unfolding of `eigenBlockPairing`. -/
theorem eigenBlockPairing_def {N : ℕ} (g : U × M × Z → ℝ) (R : U × M × Z → StrongDual ℝ V)
    (Cinv : M →L[ℝ] StrongDual ℝ M) (u : U) (mBar : M) (z : Z)
    (v : V) (uStar : U) (eig : EigenBlockPrimal U V M N)
    (eigStar : EigenBlockDual U V M N) :
    eigenBlockPairing g R Cinv u mBar z v uStar eig eigStar =
      (partial3U R u mBar z uStar v + partial3U g u mBar z uStar) +
        (∑ n : Fin N,
          (hessianAction3 g R u v mBar z (eig.uHat n) (eig.vHat n) (eig.psi n)
              (eigStar.psiStar n) -
            eig.lam n * Cinv (eig.psi n) (eigStar.psiStar n))) +
        (∑ n : Fin N, ∑ n' : Fin N,
          eigStar.lamStar n n' * (Cinv (eig.psi n') (eig.psi n) - if n = n' then 1 else 0)) +
        (∑ n : Fin N,
          (partial3U R u mBar z (eig.uHat n) (eigStar.vHatStar n) +
            partial3M R u mBar z (eig.psi n) (eigStar.vHatStar n))) +
        (∑ n : Fin N,
          (partial3U R u mBar z (eigStar.uHatStar n) (eig.vHat n) +
            secondDir R (u, mBar, z) (eig.uHat n, 0, 0) (eigStar.uHatStar n, 0, 0) v +
            secondDir g (u, mBar, z) (eig.uHat n, 0, 0) (eigStar.uHatStar n, 0, 0) +
            secondDir R (u, mBar, z) (0, eig.psi n, 0) (eigStar.uHatStar n, 0, 0) v +
            secondDir g (u, mBar, z) (0, eig.psi n, 0) (eigStar.uHatStar n, 0, 0))) := by rfl

/-- Full 23-argument PDE- and eigenproblem-constrained Lagrangian `L_2` for the low-rank quadratic
Taylor cost functional `E(z)`. -/
def taylorLagrangian {Mf Nq Nf : ℕ} (q f : U × M × Z → ℝ) (P : Z → ℝ)
    (R : U × M × Z → StrongDual ℝ V) (Cinv : M →L[ℝ] StrongDual ℝ M)
    (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    (z : Z) (u : U) (vStar : V)
    (vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq)
    (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) : ℝ :=
  taylorCostApprox q f P R Cinv mBar mSamples β γ α u vF eigQ.lam eigF.lam eigF.psi z +
    R (u, mBar, z) vStar +
    eigenBlockPairing q R Cinv u mBar z vQ uQStar eigQ eigQStar +
    eigenBlockPairing f R Cinv u mBar z vF uFStar eigF eigFStar

/-- Definitional unfolding of `taylorLagrangian`. -/
theorem taylorLagrangian_def {Mf Nq Nf : ℕ} (q f : U × M × Z → ℝ) (P : Z → ℝ)
    (R : U × M × Z → StrongDual ℝ V) (Cinv : M →L[ℝ] StrongDual ℝ M)
    (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    (z : Z) (u : U) (vStar : V)
    (vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq)
    (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) :
    taylorLagrangian q f P R Cinv mBar mSamples β γ α z u vStar
        vQ uQStar eigQ eigQStar vF uFStar eigF eigFStar =
      taylorCostApprox q f P R Cinv mBar mSamples β γ α u vF eigQ.lam eigF.lam eigF.psi z +
        R (u, mBar, z) vStar +
        eigenBlockPairing q R Cinv u mBar z vQ uQStar eigQ eigQStar +
        eigenBlockPairing f R Cinv u mBar z vF uFStar eigF eigFStar := by rfl

/-- Term-by-term expansion of `taylorLagrangian` into the cost functional, state residual pairing,
five objective-block constraint terms, and five constraint-block terms. -/
theorem taylorLagrangian_expanded {Mf Nq Nf : ℕ} (q f : U × M × Z → ℝ) (P : Z → ℝ)
    (R : U × M × Z → StrongDual ℝ V) (Cinv : M →L[ℝ] StrongDual ℝ M)
    (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    (z : Z) (u : U) (vStar : V)
    (vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq)
    (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) :
    taylorLagrangian q f P R Cinv mBar mSamples β γ α z u vStar
        vQ uQStar eigQ eigQStar vF uFStar eigF eigFStar =
      taylorCostApprox q f P R Cinv mBar mSamples β γ α u vF eigQ.lam eigF.lam eigF.psi z +
        R (u, mBar, z) vStar +
        ((partial3U R u mBar z uQStar vQ + partial3U q u mBar z uQStar) +
          (∑ n : Fin Nq,
            (hessianAction3 q R u vQ mBar z (eigQ.uHat n) (eigQ.vHat n) (eigQ.psi n)
                (eigQStar.psiStar n) -
              eigQ.lam n * Cinv (eigQ.psi n) (eigQStar.psiStar n))) +
          (∑ n : Fin Nq, ∑ n' : Fin Nq,
            eigQStar.lamStar n n' *
              (Cinv (eigQ.psi n') (eigQ.psi n) - if n = n' then 1 else 0)) +
          (∑ n : Fin Nq,
            (partial3U R u mBar z (eigQ.uHat n) (eigQStar.vHatStar n) +
              partial3M R u mBar z (eigQ.psi n) (eigQStar.vHatStar n))) +
          (∑ n : Fin Nq,
            (partial3U R u mBar z (eigQStar.uHatStar n) (eigQ.vHat n) +
              secondDir R (u, mBar, z) (eigQ.uHat n, 0, 0) (eigQStar.uHatStar n, 0, 0) vQ +
              secondDir q (u, mBar, z) (eigQ.uHat n, 0, 0) (eigQStar.uHatStar n, 0, 0) +
              secondDir R (u, mBar, z) (0, eigQ.psi n, 0) (eigQStar.uHatStar n, 0, 0) vQ +
              secondDir q (u, mBar, z) (0, eigQ.psi n, 0) (eigQStar.uHatStar n, 0, 0)))) +
        ((partial3U R u mBar z uFStar vF + partial3U f u mBar z uFStar) +
          (∑ n : Fin Nf,
            (hessianAction3 f R u vF mBar z (eigF.uHat n) (eigF.vHat n) (eigF.psi n)
                (eigFStar.psiStar n) -
              eigF.lam n * Cinv (eigF.psi n) (eigFStar.psiStar n))) +
          (∑ n : Fin Nf, ∑ n' : Fin Nf,
            eigFStar.lamStar n n' *
              (Cinv (eigF.psi n') (eigF.psi n) - if n = n' then 1 else 0)) +
          (∑ n : Fin Nf,
            (partial3U R u mBar z (eigF.uHat n) (eigFStar.vHatStar n) +
              partial3M R u mBar z (eigF.psi n) (eigFStar.vHatStar n))) +
          (∑ n : Fin Nf,
            (partial3U R u mBar z (eigFStar.uHatStar n) (eigF.vHat n) +
              secondDir R (u, mBar, z) (eigF.uHat n, 0, 0) (eigFStar.uHatStar n, 0, 0) vF +
              secondDir f (u, mBar, z) (eigF.uHat n, 0, 0) (eigFStar.uHatStar n, 0, 0) +
              secondDir R (u, mBar, z) (0, eigF.psi n, 0) (eigFStar.uHatStar n, 0, 0) vF +
              secondDir f (u, mBar, z) (0, eigF.psi n, 0) (eigFStar.uHatStar n, 0, 0)))) := by
  rfl

/-- Bridge from `IsGenEigenpair` for an operator `Hg : M →L[ℝ] StrongDual ℝ M` representing the
reduced Hessian action along `ψ` to the weak generalized eigenpair identity in `hessianAction3`. -/
theorem hessianAction3_eq_of_isGenEigenpair {g : U × M × Z → ℝ}
    {R : U × M × Z → StrongDual ℝ V} {Cinv Hg : M →L[ℝ] StrongDual ℝ M}
    {u : U} {v : V} {mBar : M} {z : Z} {uHat : U} {vHat : V} {lam : ℝ} {ψ : M}
    (hrep : ∀ mTilde : M, Hg ψ mTilde = hessianAction3 g R u v mBar z uHat vHat ψ mTilde)
    (heig : IsGenEigenpair Hg Cinv lam ψ) (mTilde : M) :
    hessianAction3 g R u v mBar z uHat vHat ψ mTilde = lam * Cinv ψ mTilde := by
  rw [← hrep mTilde]
  rw [isGenEigenpair_iff] at heig
  simp [heig]

/-- Vanishing of `eigenBlockPairing` whenever the adjoint, generalized eigenvalue,
`C⁻¹`-orthonormality, incremental state, and incremental adjoint equations hold. -/
theorem eigenBlockPairing_eq_zero {N : ℕ} {g : U × M × Z → ℝ}
    {R : U × M × Z → StrongDual ℝ V} {Cinv : M →L[ℝ] StrongDual ℝ M}
    {u : U} {mBar : M} {z : Z} {v : V} (uStar : U)
    {eig : EigenBlockPrimal U V M N} (eigStar : EigenBlockDual U V M N)
    (hadj : ∀ uTilde : U, partial3U R u mBar z uTilde v = -partial3U g u mBar z uTilde)
    (heig : ∀ (n : Fin N) (mTilde : M),
      hessianAction3 g R u v mBar z (eig.uHat n) (eig.vHat n) (eig.psi n) mTilde =
        eig.lam n * Cinv (eig.psi n) mTilde)
    (horth : IsCInvOrthonormal Cinv eig.psi)
    (hincFwd : ∀ (n : Fin N) (vTilde : V),
      partial3U R u mBar z (eig.uHat n) vTilde = -partial3M R u mBar z (eig.psi n) vTilde)
    (hincAdj : ∀ (n : Fin N) (uTilde : U),
      partial3U R u mBar z uTilde (eig.vHat n) =
        -(secondDir R (u, mBar, z) (eig.uHat n, 0, 0) (uTilde, 0, 0) v +
          secondDir g (u, mBar, z) (eig.uHat n, 0, 0) (uTilde, 0, 0) +
          secondDir R (u, mBar, z) (0, eig.psi n, 0) (uTilde, 0, 0) v +
          secondDir g (u, mBar, z) (0, eig.psi n, 0) (uTilde, 0, 0))) :
    eigenBlockPairing g R Cinv u mBar z v uStar eig eigStar = 0 := by
  rw [eigenBlockPairing_def, isCInvOrthonormal_iff] at *
  have h1 : partial3U R u mBar z uStar v + partial3U g u mBar z uStar = 0 := by
    rw [hadj uStar, neg_add_cancel]
  have h2 : (∑ n : Fin N,
      (hessianAction3 g R u v mBar z (eig.uHat n) (eig.vHat n) (eig.psi n)
          (eigStar.psiStar n) -
        eig.lam n * Cinv (eig.psi n) (eigStar.psiStar n))) = 0 :=
    Finset.sum_eq_zero fun n _ ↦ by rw [heig n (eigStar.psiStar n), sub_self]
  have h3 : (∑ n : Fin N, ∑ n' : Fin N,
      eigStar.lamStar n n' * (Cinv (eig.psi n') (eig.psi n) - if n = n' then 1 else 0)) = 0 :=
    Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun n' _ ↦ by
      rw [horth n n', sub_self, mul_zero]
  have h4 : (∑ n : Fin N,
      (partial3U R u mBar z (eig.uHat n) (eigStar.vHatStar n) +
        partial3M R u mBar z (eig.psi n) (eigStar.vHatStar n))) = 0 :=
    Finset.sum_eq_zero fun n _ ↦ by rw [hincFwd n (eigStar.vHatStar n), neg_add_cancel]
  have h5 : (∑ n : Fin N,
      (partial3U R u mBar z (eigStar.uHatStar n) (eig.vHat n) +
        secondDir R (u, mBar, z) (eig.uHat n, 0, 0) (eigStar.uHatStar n, 0, 0) v +
        secondDir g (u, mBar, z) (eig.uHat n, 0, 0) (eigStar.uHatStar n, 0, 0) +
        secondDir R (u, mBar, z) (0, eig.psi n, 0) (eigStar.uHatStar n, 0, 0) v +
        secondDir g (u, mBar, z) (0, eig.psi n, 0) (eigStar.uHatStar n, 0, 0))) = 0 :=
    Finset.sum_eq_zero fun n _ ↦ by rw [hincAdj n (eigStar.uHatStar n)]; ring
  rw [h1, h2, h3, h4, h5]
  ring

/-- **Primal feasibility collapse of `taylorLagrangian`.**
Whenever the state equation `R (u, mBar, z) = 0`, both adjoint equations, both generalized
eigenproblems, both `C⁻¹`-orthonormality conditions, and all incremental forward and adjoint
equations hold, `taylorLagrangian` coincides with `taylorCostApprox` for all Lagrange
multipliers. -/
theorem taylorLagrangian_eq_taylorCostApprox {Mf Nq Nf : ℕ} (q f : U × M × Z → ℝ) (P : Z → ℝ)
    (R : U × M × Z → StrongDual ℝ V) (Cinv : M →L[ℝ] StrongDual ℝ M)
    (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    {z : Z} {u : U} (vStar : V)
    {vQ : V} (uQStar : U)
    {eigQ : EigenBlockPrimal U V M Nq} (eigQStar : EigenBlockDual U V M Nq)
    {vF : V} (uFStar : U)
    {eigF : EigenBlockPrimal U V M Nf} (eigFStar : EigenBlockDual U V M Nf)
    (hstate : R (u, mBar, z) = 0)
    (hadjQ : ∀ uTilde : U, partial3U R u mBar z uTilde vQ = -partial3U q u mBar z uTilde)
    (heigQ : ∀ (n : Fin Nq) (mTilde : M),
      hessianAction3 q R u vQ mBar z (eigQ.uHat n) (eigQ.vHat n) (eigQ.psi n) mTilde =
        eigQ.lam n * Cinv (eigQ.psi n) mTilde)
    (horthQ : IsCInvOrthonormal Cinv eigQ.psi)
    (hincFwdQ : ∀ (n : Fin Nq) (vTilde : V),
      partial3U R u mBar z (eigQ.uHat n) vTilde = -partial3M R u mBar z (eigQ.psi n) vTilde)
    (hincAdjQ : ∀ (n : Fin Nq) (uTilde : U),
      partial3U R u mBar z uTilde (eigQ.vHat n) =
        -(secondDir R (u, mBar, z) (eigQ.uHat n, 0, 0) (uTilde, 0, 0) vQ +
          secondDir q (u, mBar, z) (eigQ.uHat n, 0, 0) (uTilde, 0, 0) +
          secondDir R (u, mBar, z) (0, eigQ.psi n, 0) (uTilde, 0, 0) vQ +
          secondDir q (u, mBar, z) (0, eigQ.psi n, 0) (uTilde, 0, 0)))
    (hadjF : ∀ uTilde : U, partial3U R u mBar z uTilde vF = -partial3U f u mBar z uTilde)
    (heigF : ∀ (n : Fin Nf) (mTilde : M),
      hessianAction3 f R u vF mBar z (eigF.uHat n) (eigF.vHat n) (eigF.psi n) mTilde =
        eigF.lam n * Cinv (eigF.psi n) mTilde)
    (horthF : IsCInvOrthonormal Cinv eigF.psi)
    (hincFwdF : ∀ (n : Fin Nf) (vTilde : V),
      partial3U R u mBar z (eigF.uHat n) vTilde = -partial3M R u mBar z (eigF.psi n) vTilde)
    (hincAdjF : ∀ (n : Fin Nf) (uTilde : U),
      partial3U R u mBar z uTilde (eigF.vHat n) =
        -(secondDir R (u, mBar, z) (eigF.uHat n, 0, 0) (uTilde, 0, 0) vF +
          secondDir f (u, mBar, z) (eigF.uHat n, 0, 0) (uTilde, 0, 0) +
          secondDir R (u, mBar, z) (0, eigF.psi n, 0) (uTilde, 0, 0) vF +
          secondDir f (u, mBar, z) (0, eigF.psi n, 0) (uTilde, 0, 0))) :
    taylorLagrangian q f P R Cinv mBar mSamples β γ α z u vStar
        vQ uQStar eigQ eigQStar vF uFStar eigF eigFStar =
      taylorCostApprox q f P R Cinv mBar mSamples β γ α u vF eigQ.lam eigF.lam eigF.psi z := by
  rw [taylorLagrangian_def, hstate, zero_apply, add_zero,
    eigenBlockPairing_eq_zero uQStar eigQStar hadjQ heigQ horthQ hincFwdQ hincAdjQ, add_zero,
    eigenBlockPairing_eq_zero uFStar eigFStar hadjF heigF horthF hincFwdF hincAdjF, add_zero]

end FullLagrangian

/-! ### 3. Block Partial Derivatives and `q`-Block Multiplier Variations -/

section EigenBlockVariations

variable {U V M Z : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private lemma hasDerivAt_sum_update {N : ℕ} (F : Fin N → ℝ → ℝ) (v : Fin N → ℝ) (n : Fin N)
    {d : ℝ} (hFn : HasDerivAt (F n) d (v n)) :
    HasDerivAt (fun x' ↦ ∑ k : Fin N, F k (Function.update v n x' k)) d (v n) := by
  classical
  have hsplit : ∀ x' : ℝ,
      (∑ k : Fin N, F k (Function.update v n x' k)) =
        F n x' + ∑ k ∈ Finset.univ.erase n, F k (v k) := fun x' ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n), Function.update_self]
    exact congrArg (F n x' + ·) (Finset.sum_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])
  exact (hFn.add_const _).congr_of_eventuallyEq (Eventually.of_forall hsplit)

private lemma hasFDerivAt_sum_update {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Fin N → E → ℝ) (v : Fin N → E) (n : Fin N) {L : StrongDual ℝ E}
    (hFn : HasFDerivAt (F n) L (v n)) :
    HasFDerivAt (fun x' ↦ ∑ k : Fin N, F k (Function.update v n x' k)) L (v n) := by
  classical
  have hsplit : ∀ x' : E,
      (∑ k : Fin N, F k (Function.update v n x' k)) =
        F n x' + ∑ k ∈ Finset.univ.erase n, F k (v k) := fun x' ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n), Function.update_self]
    exact congrArg (F n x' + ·) (Finset.sum_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])
  exact (hFn.add_const _).congr_of_eventuallyEq (Eventually.of_forall hsplit)

/-- Partial derivative of `eigenBlockPairing` with respect to `eig.lam n`. -/
theorem hasDerivAt_eigenBlockPairing_lam {N : ℕ} (g : U × M × Z → ℝ)
    (R : U × M × Z → StrongDual ℝ V) (Cinv : M →L[ℝ] StrongDual ℝ M)
    (u : U) (mBar : M) (z : Z) (v : V) (uStar : U)
    (eig : EigenBlockPrimal U V M N) (eigStar : EigenBlockDual U V M N) (n : Fin N) :
    HasDerivAt
      (fun lam' ↦ eigenBlockPairing g R Cinv u mBar z v uStar
        { eig with lam := Function.update eig.lam n lam' } eigStar)
      (-Cinv (eig.psi n) (eigStar.psiStar n)) (eig.lam n) := by
  have hsum : HasDerivAt
      (fun lam' ↦ ∑ k : Fin N,
        (hessianAction3 g R u v mBar z (eig.uHat k) (eig.vHat k) (eig.psi k)
            (eigStar.psiStar k) -
          Function.update eig.lam n lam' k * Cinv (eig.psi k) (eigStar.psiStar k)))
      (-Cinv (eig.psi n) (eigStar.psiStar n)) (eig.lam n) :=
    hasDerivAt_sum_update
      (fun k lam' ↦ hessianAction3 g R u v mBar z (eig.uHat k) (eig.vHat k) (eig.psi k)
        (eigStar.psiStar k) - lam' * Cinv (eig.psi k) (eigStar.psiStar k))
      eig.lam n <| by
        have hm := ((hasDerivAt_id' (eig.lam n)).mul_const
          (Cinv (eig.psi n) (eigStar.psiStar n))).const_sub
          (hessianAction3 g R u v mBar z (eig.uHat n) (eig.vHat n) (eig.psi n)
            (eigStar.psiStar n))
        exact hm.congr_deriv (by ring)
  have hconst : HasDerivAt
      (fun _ : ℝ ↦ (partial3U R u mBar z uStar v + partial3U g u mBar z uStar) +
        (∑ k : Fin N, ∑ k' : Fin N,
          eigStar.lamStar k k' * (Cinv (eig.psi k') (eig.psi k) - if k = k' then 1 else 0)) +
        (∑ k : Fin N, (partial3U R u mBar z (eig.uHat k) (eigStar.vHatStar k) +
          partial3M R u mBar z (eig.psi k) (eigStar.vHatStar k))) +
        (∑ k : Fin N, (partial3U R u mBar z (eigStar.uHatStar k) (eig.vHat k) +
          secondDir R (u, mBar, z) (eig.uHat k, 0, 0) (eigStar.uHatStar k, 0, 0) v +
          secondDir g (u, mBar, z) (eig.uHat k, 0, 0) (eigStar.uHatStar k, 0, 0) +
          secondDir R (u, mBar, z) (0, eig.psi k, 0) (eigStar.uHatStar k, 0, 0) v +
          secondDir g (u, mBar, z) (0, eig.psi k, 0) (eigStar.uHatStar k, 0, 0))))
      0 (eig.lam n) := hasDerivAt_const _ _
  refine ((hsum.add hconst).congr_of_eventuallyEq ?_).congr_deriv (add_zero _)
  refine Eventually.of_forall fun lam' ↦ ?_
  simp only [Pi.add_apply, eigenBlockPairing_def]
  ring

/-- Partial Fréchet derivative of `eigenBlockPairing` with respect to `eig.vHat n`. -/
theorem hasFDerivAt_eigenBlockPairing_vHat {N : ℕ} (g : U × M × Z → ℝ)
    (R : U × M × Z → StrongDual ℝ V) (Cinv : M →L[ℝ] StrongDual ℝ M)
    (u : U) (mBar : M) (z : Z) (v : V) (uStar : U)
    (eig : EigenBlockPrimal U V M N) (eigStar : EigenBlockDual U V M N) (n : Fin N) :
    HasFDerivAt
      (fun vHat' ↦ eigenBlockPairing g R Cinv u mBar z v uStar
        { eig with vHat := Function.update eig.vHat n vHat' } eigStar)
      (partial3M R u mBar z (eigStar.psiStar n) + partial3U R u mBar z (eigStar.uHatStar n))
      (eig.vHat n) := by
  have hs1 := hasFDerivAt_sum_update
    (fun k vHat' ↦ hessianAction3 g R u v mBar z (eig.uHat k) vHat' (eig.psi k)
      (eigStar.psiStar k) - eig.lam k * Cinv (eig.psi k) (eigStar.psiStar k))
    eig.vHat n (L := partial3M R u mBar z (eigStar.psiStar n)) <| by
      refine ((partial3M R u mBar z (eigStar.psiStar n)).hasFDerivAt.add_const
        (secondDir R (u, mBar, z) (eig.uHat n, 0, 0) (0, eigStar.psiStar n, 0) v +
          secondDir g (u, mBar, z) (eig.uHat n, 0, 0) (0, eigStar.psiStar n, 0) +
          secondDir R (u, mBar, z) (0, eig.psi n, 0) (0, eigStar.psiStar n, 0) v +
          secondDir g (u, mBar, z) (0, eig.psi n, 0) (0, eigStar.psiStar n, 0) -
          eig.lam n * Cinv (eig.psi n) (eigStar.psiStar n))).congr_of_eventuallyEq
        (Eventually.of_forall fun vHat' ↦ ?_)
      dsimp only
      rw [hessianAction3_def]
      ring
  have hs2 := hasFDerivAt_sum_update
    (fun k vHat' ↦ partial3U R u mBar z (eigStar.uHatStar k) vHat' +
      secondDir R (u, mBar, z) (eig.uHat k, 0, 0) (eigStar.uHatStar k, 0, 0) v +
      secondDir g (u, mBar, z) (eig.uHat k, 0, 0) (eigStar.uHatStar k, 0, 0) +
      secondDir R (u, mBar, z) (0, eig.psi k, 0) (eigStar.uHatStar k, 0, 0) v +
      secondDir g (u, mBar, z) (0, eig.psi k, 0) (eigStar.uHatStar k, 0, 0))
    eig.vHat n (L := partial3U R u mBar z (eigStar.uHatStar n)) <| by
      refine ((partial3U R u mBar z (eigStar.uHatStar n)).hasFDerivAt.add_const
        (secondDir R (u, mBar, z) (eig.uHat n, 0, 0) (eigStar.uHatStar n, 0, 0) v +
          secondDir g (u, mBar, z) (eig.uHat n, 0, 0) (eigStar.uHatStar n, 0, 0) +
          secondDir R (u, mBar, z) (0, eig.psi n, 0) (eigStar.uHatStar n, 0, 0) v +
          secondDir g (u, mBar, z) (0, eig.psi n, 0)
            (eigStar.uHatStar n, 0, 0))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ ?_)
      dsimp only; ring
  have hconst : HasFDerivAt
      (fun _ : V ↦ (partial3U R u mBar z uStar v + partial3U g u mBar z uStar) +
        (∑ k : Fin N, ∑ k' : Fin N,
          eigStar.lamStar k k' * (Cinv (eig.psi k') (eig.psi k) - if k = k' then 1 else 0)) +
        (∑ k : Fin N, (partial3U R u mBar z (eig.uHat k) (eigStar.vHatStar k) +
          partial3M R u mBar z (eig.psi k) (eigStar.vHatStar k))))
      (0 : StrongDual ℝ V) (eig.vHat n) := hasFDerivAt_const _ _
  refine (((hs1.fun_add hs2).fun_add hconst).congr_of_eventuallyEq ?_).congr_fderiv (add_zero _)
  refine Eventually.of_forall fun vHat' ↦ ?_
  dsimp only
  rw [eigenBlockPairing_def]
  ring

/-- Gradient functional for the partial variation of `eigenBlockPairing` with respect to
`eig.uHat n`. -/
def eigenBlockUHatGrad (g : U × M × Z → ℝ) (R : U × M × Z → StrongDual ℝ V)
    (u : U) (v : V) (mBar : M) (z : Z) (psiStar : M) (uHatStar : U) (vHatStar : V) :
    StrongDual ℝ U :=
  (apply ℝ ℝ vHatStar).comp (partial3U R u mBar z) +
    (apply ℝ ℝ v).comp ((fderiv ℝ (fderiv ℝ R) (u, mBar, z) (uHatStar, 0, 0)).comp (inj3U U M Z)) +
    (fderiv ℝ (fderiv ℝ g) (u, mBar, z) (uHatStar, 0, 0)).comp (inj3U U M Z) +
    (apply ℝ ℝ v).comp ((fderiv ℝ (fderiv ℝ R) (u, mBar, z) (0, psiStar, 0)).comp (inj3U U M Z)) +
    (fderiv ℝ (fderiv ℝ g) (u, mBar, z) (0, psiStar, 0)).comp (inj3U U M Z)

@[simp]
theorem eigenBlockUHatGrad_apply (g : U × M × Z → ℝ) (R : U × M × Z → StrongDual ℝ V)
    (u : U) (v : V) (mBar : M) (z : Z) (psiStar : M) (uHatStar : U) (vHatStar : V) (uTilde : U) :
    eigenBlockUHatGrad g R u v mBar z psiStar uHatStar vHatStar uTilde =
      partial3U R u mBar z uTilde vHatStar +
        secondDir R (u, mBar, z) (uHatStar, 0, 0) (uTilde, 0, 0) v +
        secondDir g (u, mBar, z) (uHatStar, 0, 0) (uTilde, 0, 0) +
        secondDir R (u, mBar, z) (0, psiStar, 0) (uTilde, 0, 0) v +
        secondDir g (u, mBar, z) (0, psiStar, 0) (uTilde, 0, 0) := by
  simp [eigenBlockUHatGrad, secondDir_def]

/-- Partial Fréchet derivative of `eigenBlockPairing` with respect to `eig.uHat n` for `C²` maps
`g` and `R`. -/
theorem hasFDerivAt_eigenBlockPairing_uHat {N : ℕ} {g : U × M × Z → ℝ}
    {R : U × M × Z → StrongDual ℝ V} (Cinv : M →L[ℝ] StrongDual ℝ M)
    {u : U} {mBar : M} {z : Z} (v : V) (uStar : U)
    (eig : EigenBlockPrimal U V M N) (eigStar : EigenBlockDual U V M N) (n : Fin N)
    (hg : ContDiffAt ℝ 2 g (u, mBar, z)) (hR : ContDiffAt ℝ 2 R (u, mBar, z)) :
    HasFDerivAt
      (fun uHat' ↦ eigenBlockPairing g R Cinv u mBar z v uStar
        { eig with uHat := Function.update eig.uHat n uHat' } eigStar)
      (eigenBlockUHatGrad g R u v mBar z (eigStar.psiStar n) (eigStar.uHatStar n)
        (eigStar.vHatStar n))
      (eig.uHat n) := by
  let L1 : StrongDual ℝ U :=
    (apply ℝ ℝ v).comp
      ((fderiv ℝ (fderiv ℝ R) (u, mBar, z) (0, eigStar.psiStar n, 0)).comp (inj3U U M Z)) +
      (fderiv ℝ (fderiv ℝ g) (u, mBar, z) (0, eigStar.psiStar n, 0)).comp (inj3U U M Z)
  have hs1 := hasFDerivAt_sum_update
    (fun k uHat' ↦ hessianAction3 g R u v mBar z uHat' (eig.vHat k) (eig.psi k)
      (eigStar.psiStar k) - eig.lam k * Cinv (eig.psi k) (eigStar.psiStar k))
    eig.uHat n (L := L1) <| by
      refine (L1.hasFDerivAt.add_const
        (partial3M R u mBar z (eigStar.psiStar n) (eig.vHat n) +
          secondDir R (u, mBar, z) (0, eig.psi n, 0) (0, eigStar.psiStar n, 0) v +
          secondDir g (u, mBar, z) (0, eig.psi n, 0) (0, eigStar.psiStar n, 0) -
          eig.lam n * Cinv (eig.psi n) (eigStar.psiStar n))).congr_of_eventuallyEq
        (Eventually.of_forall fun uHat' ↦ ?_)
      dsimp only [L1]
      rw [hessianAction3_def, secondDir_symm hR (uHat', 0, 0) (0, eigStar.psiStar n, 0),
        secondDir_symm hg (uHat', 0, 0) (0, eigStar.psiStar n, 0)]
      simp only [add_apply, comp_apply, apply_apply, inj3U_apply, secondDir_def]
      ring
  let L2 : StrongDual ℝ U := (apply ℝ ℝ (eigStar.vHatStar n)).comp (partial3U R u mBar z)
  have hs2 := hasFDerivAt_sum_update
    (fun k uHat' ↦ partial3U R u mBar z uHat' (eigStar.vHatStar k) +
      partial3M R u mBar z (eig.psi k) (eigStar.vHatStar k))
    eig.uHat n (L := L2) (L2.hasFDerivAt.add_const _)
  let L3 : StrongDual ℝ U :=
    (apply ℝ ℝ v).comp
      ((fderiv ℝ (fderiv ℝ R) (u, mBar, z) (eigStar.uHatStar n, 0, 0)).comp (inj3U U M Z)) +
      (fderiv ℝ (fderiv ℝ g) (u, mBar, z) (eigStar.uHatStar n, 0, 0)).comp (inj3U U M Z)
  have hs3 := hasFDerivAt_sum_update
    (fun k uHat' ↦ partial3U R u mBar z (eigStar.uHatStar k) (eig.vHat k) +
      secondDir R (u, mBar, z) (uHat', 0, 0) (eigStar.uHatStar k, 0, 0) v +
      secondDir g (u, mBar, z) (uHat', 0, 0) (eigStar.uHatStar k, 0, 0) +
      secondDir R (u, mBar, z) (0, eig.psi k, 0) (eigStar.uHatStar k, 0, 0) v +
      secondDir g (u, mBar, z) (0, eig.psi k, 0) (eigStar.uHatStar k, 0, 0))
    eig.uHat n (L := L3) <| by
      refine (L3.hasFDerivAt.add_const
        (partial3U R u mBar z (eigStar.uHatStar n) (eig.vHat n) +
          secondDir R (u, mBar, z) (0, eig.psi n, 0) (eigStar.uHatStar n, 0, 0) v +
          secondDir g (u, mBar, z) (0, eig.psi n, 0)
            (eigStar.uHatStar n, 0, 0))).congr_of_eventuallyEq
        (Eventually.of_forall fun uHat' ↦ ?_)
      dsimp only [L3]
      rw [secondDir_symm hR (uHat', 0, 0) (eigStar.uHatStar n, 0, 0),
        secondDir_symm hg (uHat', 0, 0) (eigStar.uHatStar n, 0, 0)]
      simp only [add_apply, comp_apply, apply_apply, inj3U_apply, secondDir_def]
      ring
  have hconst : HasFDerivAt
      (fun _ : U ↦ (partial3U R u mBar z uStar v + partial3U g u mBar z uStar) +
        ∑ k : Fin N, ∑ k' : Fin N,
          eigStar.lamStar k k' * (Cinv (eig.psi k') (eig.psi k) - if k = k' then 1 else 0))
      (0 : StrongDual ℝ U) (eig.uHat n) := hasFDerivAt_const _ _
  refine ((((hs1.fun_add hs2).fun_add hs3).fun_add hconst).congr_of_eventuallyEq ?_).congr_fderiv ?_
  · refine Eventually.of_forall fun uHat' ↦ ?_
    dsimp only
    rw [eigenBlockPairing_def]
    ring
  · ext uTilde
    dsimp only [L1, L2, L3]
    rw [eigenBlockUHatGrad_apply]
    simp only [add_apply, comp_apply, apply_apply, inj3U_apply, zero_apply, secondDir_def]
    ring

/-- Gradient functional for the partial variation of `eigenBlockPairing` with respect to
`eig.psi n`. -/
def eigenBlockPsiGrad {N : ℕ} (g : U × M × Z → ℝ) (R : U × M × Z → StrongDual ℝ V)
    (Cinv : M →L[ℝ] StrongDual ℝ M) (u : U) (v : V) (mBar : M) (z : Z)
    (eig : EigenBlockPrimal U V M N) (eigStar : EigenBlockDual U V M N) (n : Fin N) :
    StrongDual ℝ M :=
  (apply ℝ ℝ (eigStar.vHatStar n)).comp (partial3M R u mBar z) +
    (apply ℝ ℝ v).comp
      ((fderiv ℝ (fderiv ℝ R) (u, mBar, z) (eigStar.uHatStar n, 0, 0)).comp (inj3M U M Z)) +
    (fderiv ℝ (fderiv ℝ g) (u, mBar, z) (eigStar.uHatStar n, 0, 0)).comp (inj3M U M Z) +
    (apply ℝ ℝ v).comp
      ((fderiv ℝ (fderiv ℝ R) (u, mBar, z) (0, eigStar.psiStar n, 0)).comp (inj3M U M Z)) +
    (fderiv ℝ (fderiv ℝ g) (u, mBar, z) (0, eigStar.psiStar n, 0)).comp (inj3M U M Z) -
    eig.lam n • ((apply ℝ ℝ (eigStar.psiStar n)).comp Cinv) +
    ∑ k : Fin N,
      (eigStar.lamStar k n • ((apply ℝ ℝ (eig.psi k)).comp Cinv) +
        eigStar.lamStar n k • Cinv (eig.psi k))

@[simp]
theorem eigenBlockPsiGrad_apply {N : ℕ} (g : U × M × Z → ℝ) (R : U × M × Z → StrongDual ℝ V)
    (Cinv : M →L[ℝ] StrongDual ℝ M) (u : U) (v : V) (mBar : M) (z : Z)
    (eig : EigenBlockPrimal U V M N) (eigStar : EigenBlockDual U V M N)
    (n : Fin N) (psiTilde : M) :
    eigenBlockPsiGrad g R Cinv u v mBar z eig eigStar n psiTilde =
      partial3M R u mBar z psiTilde (eigStar.vHatStar n) +
        secondDir R (u, mBar, z) (eigStar.uHatStar n, 0, 0) (0, psiTilde, 0) v +
        secondDir g (u, mBar, z) (eigStar.uHatStar n, 0, 0) (0, psiTilde, 0) +
        secondDir R (u, mBar, z) (0, eigStar.psiStar n, 0) (0, psiTilde, 0) v +
        secondDir g (u, mBar, z) (0, eigStar.psiStar n, 0) (0, psiTilde, 0) -
        eig.lam n * Cinv psiTilde (eigStar.psiStar n) +
        ∑ k : Fin N,
          (eigStar.lamStar k n * Cinv psiTilde (eig.psi k) +
            eigStar.lamStar n k * Cinv (eig.psi k) psiTilde) := by
  simp [eigenBlockPsiGrad, secondDir_def, smul_eq_mul]

private lemma hasFDerivAt_update_psi_pair {N : ℕ} (Cinv : M →L[ℝ] StrongDual ℝ M)
    (psi : Fin N → M) (n k k' : Fin N) :
    HasFDerivAt
      (fun psi' : M ↦ Cinv (Function.update psi n psi' k') (Function.update psi n psi' k) -
        if k = k' then 1 else 0)
      ((if k' = n then (apply ℝ ℝ (psi k)).comp Cinv else 0) +
        (if k = n then Cinv (psi k') else 0)) (psi n) := by
  classical
  have hk' : HasFDerivAt (fun psi' : M ↦ Function.update psi n psi' k')
      (if k' = n then ContinuousLinearMap.id ℝ M else 0) (psi n) := by
    by_cases h : k' = n
    · subst h
      simp only [ite_true]
      exact (hasFDerivAt_id (psi k')).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ Function.update_self ..)
    · simp only [h, ite_false]
      have hev : (fun psi' : M ↦ Function.update psi n psi' k') = fun _ ↦ psi k' :=
        funext fun _ ↦ Function.update_of_ne h _ _
      rw [hev]; exact hasFDerivAt_const (psi k') (psi n)
  have hk : HasFDerivAt (fun psi' : M ↦ Function.update psi n psi' k)
      (if k = n then ContinuousLinearMap.id ℝ M else 0) (psi n) := by
    by_cases h : k = n
    · subst h
      simp only [ite_true]
      exact (hasFDerivAt_id (psi k)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ Function.update_self ..)
    · simp only [h, ite_false]
      have hev : (fun psi' : M ↦ Function.update psi n psi' k) = fun _ ↦ psi k :=
        funext fun _ ↦ Function.update_of_ne h _ _
      rw [hev]; exact hasFDerivAt_const (psi k) (psi n)
  have happ := ((Cinv.hasFDerivAt.comp (psi n) hk').clm_apply hk).sub_const
    (if k = k' then (1 : ℝ) else 0)
  refine happ.congr_fderiv ?_
  ext psiTilde
  simp only [Function.update_eq_self, add_apply, comp_apply]
  by_cases h1 : k' = n <;> by_cases h2 : k = n <;> simp [h1, h2, add_comm]

/-- Partial Fréchet derivative of `eigenBlockPairing` with respect to `eig.psi n` for `C²` maps
`g` and `R`. -/
theorem hasFDerivAt_eigenBlockPairing_psi {N : ℕ} {g : U × M × Z → ℝ}
    {R : U × M × Z → StrongDual ℝ V} (Cinv : M →L[ℝ] StrongDual ℝ M)
    {u : U} {mBar : M} {z : Z} (v : V) (uStar : U)
    (eig : EigenBlockPrimal U V M N) (eigStar : EigenBlockDual U V M N) (n : Fin N)
    (hg : ContDiffAt ℝ 2 g (u, mBar, z)) (hR : ContDiffAt ℝ 2 R (u, mBar, z)) :
    HasFDerivAt
      (fun psi' ↦ eigenBlockPairing g R Cinv u mBar z v uStar
        { eig with psi := Function.update eig.psi n psi' } eigStar)
      (eigenBlockPsiGrad g R Cinv u v mBar z eig eigStar n)
      (eig.psi n) := by
  let L1 : StrongDual ℝ M :=
    (apply ℝ ℝ v).comp
      ((fderiv ℝ (fderiv ℝ R) (u, mBar, z) (0, eigStar.psiStar n, 0)).comp (inj3M U M Z)) +
      (fderiv ℝ (fderiv ℝ g) (u, mBar, z) (0, eigStar.psiStar n, 0)).comp (inj3M U M Z) -
      eig.lam n • ((apply ℝ ℝ (eigStar.psiStar n)).comp Cinv)
  have hs1 := hasFDerivAt_sum_update
    (fun k psi' ↦ hessianAction3 g R u v mBar z (eig.uHat k) (eig.vHat k) psi'
      (eigStar.psiStar k) - eig.lam k * Cinv psi' (eigStar.psiStar k))
    eig.psi n (L := L1) <| by
      refine (L1.hasFDerivAt.add_const
        (partial3M R u mBar z (eigStar.psiStar n) (eig.vHat n) +
          secondDir R (u, mBar, z) (eig.uHat n, 0, 0) (0, eigStar.psiStar n, 0) v +
          secondDir g (u, mBar, z) (eig.uHat n, 0, 0)
            (0, eigStar.psiStar n, 0))).congr_of_eventuallyEq
        (Eventually.of_forall fun psi' ↦ ?_)
      dsimp only [L1]
      rw [hessianAction3_def, secondDir_symm hR (0, psi', 0) (0, eigStar.psiStar n, 0),
        secondDir_symm hg (0, psi', 0) (0, eigStar.psiStar n, 0)]
      simp only [add_apply, sub_apply, smul_apply, comp_apply, apply_apply, inj3M_apply,
        smul_eq_mul, secondDir_def]
      ring
  let L2 : StrongDual ℝ M := (apply ℝ ℝ (eigStar.vHatStar n)).comp (partial3M R u mBar z)
  have hs2 := hasFDerivAt_sum_update
    (fun k psi' ↦ partial3U R u mBar z (eig.uHat k) (eigStar.vHatStar k) +
      partial3M R u mBar z psi' (eigStar.vHatStar k))
    eig.psi n (L := L2) <| by
      refine (L2.hasFDerivAt.add_const
        (partial3U R u mBar z (eig.uHat n) (eigStar.vHatStar n))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ ?_)
      dsimp only [L2]; simp only [comp_apply, apply_apply]; ring
  let L3 : StrongDual ℝ M :=
    (apply ℝ ℝ v).comp
      ((fderiv ℝ (fderiv ℝ R) (u, mBar, z) (eigStar.uHatStar n, 0, 0)).comp (inj3M U M Z)) +
      (fderiv ℝ (fderiv ℝ g) (u, mBar, z) (eigStar.uHatStar n, 0, 0)).comp (inj3M U M Z)
  have hs3 := hasFDerivAt_sum_update
    (fun k psi' ↦ partial3U R u mBar z (eigStar.uHatStar k) (eig.vHat k) +
      secondDir R (u, mBar, z) (eig.uHat k, 0, 0) (eigStar.uHatStar k, 0, 0) v +
      secondDir g (u, mBar, z) (eig.uHat k, 0, 0) (eigStar.uHatStar k, 0, 0) +
      secondDir R (u, mBar, z) (0, psi', 0) (eigStar.uHatStar k, 0, 0) v +
      secondDir g (u, mBar, z) (0, psi', 0) (eigStar.uHatStar k, 0, 0))
    eig.psi n (L := L3) <| by
      refine (L3.hasFDerivAt.add_const
        (partial3U R u mBar z (eigStar.uHatStar n) (eig.vHat n) +
          secondDir R (u, mBar, z) (eig.uHat n, 0, 0) (eigStar.uHatStar n, 0, 0) v +
          secondDir g (u, mBar, z) (eig.uHat n, 0, 0)
            (eigStar.uHatStar n, 0, 0))).congr_of_eventuallyEq
        (Eventually.of_forall fun psi' ↦ ?_)
      dsimp only [L3]
      rw [secondDir_symm hR (0, psi', 0) (eigStar.uHatStar n, 0, 0),
        secondDir_symm hg (0, psi', 0) (eigStar.uHatStar n, 0, 0)]
      simp only [add_apply, comp_apply, apply_apply, inj3M_apply, secondDir_def]
      ring
  have horth : HasFDerivAt
      (fun psi' : M ↦ ∑ k : Fin N, ∑ k' : Fin N,
        eigStar.lamStar k k' *
          (Cinv (Function.update eig.psi n psi' k') (Function.update eig.psi n psi' k) -
            if k = k' then 1 else 0))
      (∑ k : Fin N, ∑ k' : Fin N,
        eigStar.lamStar k k' •
          ((if k' = n then (apply ℝ ℝ (eig.psi k)).comp Cinv else 0) +
            (if k = n then Cinv (eig.psi k') else 0))) (eig.psi n) :=
    HasFDerivAt.fun_sum fun k _ ↦ HasFDerivAt.fun_sum fun k' _ ↦
      (hasFDerivAt_update_psi_pair Cinv eig.psi n k k').const_mul (eigStar.lamStar k k')
  have hconst : HasFDerivAt
      (fun _ : M ↦ partial3U R u mBar z uStar v + partial3U g u mBar z uStar)
      (0 : StrongDual ℝ M) (eig.psi n) := hasFDerivAt_const _ _
  refine (((((hs1.fun_add hs2).fun_add hs3).fun_add horth).fun_add hconst).congr_of_eventuallyEq
    ?_).congr_fderiv ?_
  · refine Eventually.of_forall fun psi' ↦ ?_
    dsimp only
    rw [eigenBlockPairing_def]
    ring
  · ext psiTilde
    rw [eigenBlockPsiGrad_apply]
    dsimp only [L1, L2, L3]
    simp only [add_apply, sub_apply, smul_apply, sum_apply, comp_apply, apply_apply, inj3M_apply,
      zero_apply, smul_eq_mul, secondDir_def]
    have hs1_orth :
        (∑ k : Fin N, ∑ k' : Fin N,
          eigStar.lamStar k k' *
            ((if k' = n then (apply ℝ ℝ (eig.psi k)).comp Cinv else 0) psiTilde +
              (if k = n then Cinv (eig.psi k') else 0) psiTilde)) =
        ∑ k : Fin N,
          (eigStar.lamStar k n * Cinv psiTilde (eig.psi k) +
            eigStar.lamStar n k * Cinv (eig.psi k) psiTilde) := by
      have hsp :
          (∑ k : Fin N, ∑ k' : Fin N,
            eigStar.lamStar k k' *
              ((if k' = n then (apply ℝ ℝ (eig.psi k)).comp Cinv else 0) psiTilde +
                (if k = n then Cinv (eig.psi k') else 0) psiTilde)) =
          (∑ k : Fin N, ∑ k' : Fin N,
            if k' = n then eigStar.lamStar k k' * Cinv psiTilde (eig.psi k) else 0) +
          (∑ k : Fin N, ∑ k' : Fin N,
            if k = n then eigStar.lamStar k k' * Cinv (eig.psi k') psiTilde else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k' _ ↦ ?_
        by_cases h1 : k' = n <;> by_cases h2 : k = n <;> simp [h1, h2, mul_add]
      rw [hsp]
      have ha : (∑ k : Fin N, ∑ k' : Fin N,
          if k' = n then eigStar.lamStar k k' * Cinv psiTilde (eig.psi k) else 0) =
          ∑ k : Fin N, eigStar.lamStar k n * Cinv psiTilde (eig.psi k) :=
        Finset.sum_congr rfl fun k _ ↦ by simp
      have hb : (∑ k : Fin N, ∑ k' : Fin N,
          if k = n then eigStar.lamStar k k' * Cinv (eig.psi k') psiTilde else 0) =
          ∑ k : Fin N, eigStar.lamStar n k * Cinv (eig.psi k) psiTilde := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
      rw [ha, hb, Finset.sum_add_distrib]
    rw [hs1_orth]
    ring

/-- When `(eig.lam n, eig.psi n)` solves the generalized eigenproblem, `Cinv` is symmetric,
`(eigStar.psiStar n, eigStar.uHatStar n, eigStar.vHatStar n)` equals
`c • (eig.psi n, eig.uHat n, eig.vHat n)`, and `eigStar.lamStar = 0`, `eigenBlockPsiGrad` vanishes
identically. -/
theorem eigenBlockPsiGrad_eq_zero_of_scaled {N : ℕ} {g : U × M × Z → ℝ}
    {R : U × M × Z → StrongDual ℝ V} {Cinv : M →L[ℝ] StrongDual ℝ M}
    {u : U} {v : V} {mBar : M} {z : Z}
    {eig : EigenBlockPrimal U V M N} {eigStar : EigenBlockDual U V M N} {n : Fin N} {c : ℝ}
    (hCinv : ∀ m₁ m₂ : M, Cinv m₁ m₂ = Cinv m₂ m₁)
    (heig : ∀ mTilde : M,
      hessianAction3 g R u v mBar z (eig.uHat n) (eig.vHat n) (eig.psi n) mTilde =
        eig.lam n * Cinv (eig.psi n) mTilde)
    (hpsi : eigStar.psiStar n = c • eig.psi n)
    (huHat : eigStar.uHatStar n = c • eig.uHat n)
    (hvHat : eigStar.vHatStar n = c • eig.vHat n)
    (hlamStar : eigStar.lamStar = 0) :
    eigenBlockPsiGrad g R Cinv u v mBar z eig eigStar n = 0 := by
  ext psiTilde
  rw [eigenBlockPsiGrad_apply, hpsi, huHat, hvHat, hlamStar]
  simp only [Pi.zero_apply, zero_mul, add_zero, Finset.sum_const_zero, map_smul, smul_eq_mul]
  have hu0 : ((c • eig.uHat n : U), (0 : M), (0 : Z)) = c • (eig.uHat n, 0, 0) := by
    ext <;> simp
  have hp0 : ((0 : U), (c • eig.psi n : M), (0 : Z)) = c • (0, eig.psi n, 0) := by
    ext <;> simp
  rw [hu0, hp0]
  simp only [secondDir_smul_left, smul_apply, smul_eq_mul, zero_apply]
  rw [hCinv psiTilde (eig.psi n)]
  have he := heig psiTilde
  rw [hessianAction3_def] at he
  linear_combination c * he

/-- Gradient functional for the partial variation of `eigenBlockPairing` with respect to the
adjoint variable `v`. -/
def eigenBlockVGrad {N : ℕ} (R : U × M × Z → StrongDual ℝ V)
    (u : U) (mBar : M) (z : Z) (uStar : U)
    (eig : EigenBlockPrimal U V M N) (eigStar : EigenBlockDual U V M N) :
    StrongDual ℝ V :=
  partial3U R u mBar z uStar +
    (∑ n : Fin N,
      (secondDir R (u, mBar, z) (eig.uHat n, 0, 0) (0, eigStar.psiStar n, 0) +
        secondDir R (u, mBar, z) (0, eig.psi n, 0) (0, eigStar.psiStar n, 0))) +
    (∑ n : Fin N,
      (secondDir R (u, mBar, z) (eig.uHat n, 0, 0) (eigStar.uHatStar n, 0, 0) +
        secondDir R (u, mBar, z) (0, eig.psi n, 0) (eigStar.uHatStar n, 0, 0)))

@[simp]
theorem eigenBlockVGrad_apply {N : ℕ} (R : U × M × Z → StrongDual ℝ V)
    (u : U) (mBar : M) (z : Z) (uStar : U)
    (eig : EigenBlockPrimal U V M N) (eigStar : EigenBlockDual U V M N) (vTilde : V) :
    eigenBlockVGrad R u mBar z uStar eig eigStar vTilde =
      partial3U R u mBar z uStar vTilde +
        (∑ n : Fin N,
          (secondDir R (u, mBar, z) (eig.uHat n, 0, 0) (0, eigStar.psiStar n, 0) vTilde +
            secondDir R (u, mBar, z) (0, eig.psi n, 0) (0, eigStar.psiStar n, 0) vTilde)) +
        (∑ n : Fin N,
          (secondDir R (u, mBar, z) (eig.uHat n, 0, 0) (eigStar.uHatStar n, 0, 0) vTilde +
            secondDir R (u, mBar, z) (0, eig.psi n, 0) (eigStar.uHatStar n, 0, 0) vTilde)) := by
  simp [eigenBlockVGrad]

/-- Partial Fréchet derivative of `eigenBlockPairing` with respect to `v`. -/
theorem hasFDerivAt_eigenBlockPairing_v {N : ℕ} (g : U × M × Z → ℝ)
    (R : U × M × Z → StrongDual ℝ V) (Cinv : M →L[ℝ] StrongDual ℝ M)
    (u : U) (mBar : M) (z : Z) (v : V) (uStar : U)
    (eig : EigenBlockPrimal U V M N) (eigStar : EigenBlockDual U V M N) :
    HasFDerivAt (fun v' ↦ eigenBlockPairing g R Cinv u mBar z v' uStar eig eigStar)
      (eigenBlockVGrad R u mBar z uStar eig eigStar) v := by
  let L := eigenBlockVGrad R u mBar z uStar eig eigStar
  let rest : ℝ := eigenBlockPairing g R Cinv u mBar z 0 uStar eig eigStar
  have hsplit : ∀ v' : V,
      eigenBlockPairing g R Cinv u mBar z v' uStar eig eigStar = L v' + rest := by
    intro v'
    dsimp only [L, rest]
    rw [eigenBlockVGrad_apply, eigenBlockPairing_def, eigenBlockPairing_def]
    simp only [hessianAction3_def, map_zero, add_zero, zero_add, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    ring
  exact (L.hasFDerivAt.add_const rest).congr_of_eventuallyEq (Eventually.of_forall hsplit)

end EigenBlockVariations

section QBlockVariations

variable {U V M Z : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Partial derivative of `taylorLagrangian` with respect to `eigQ.lam n`, equal to
`1 / 2 - Cinv (eigQ.psi n) (eigQStar.psiStar n)`. -/
theorem hasDerivAt_taylorLagrangian_lamQ {Mf Nq Nf : ℕ} (q f : U × M × Z → ℝ) (P : Z → ℝ)
    (R : U × M × Z → StrongDual ℝ V) (Cinv : M →L[ℝ] StrongDual ℝ M)
    (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    (z : Z) (u : U) (vStar : V) (vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq)
    (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) (n : Fin Nq) :
    HasDerivAt
      (fun lam' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z u vStar
        vQ uQStar { eigQ with lam := Function.update eigQ.lam n lam' } eigQStar
        vF uFStar eigF eigFStar)
      (1 / 2 - Cinv (eigQ.psi n) (eigQStar.psiStar n)) (eigQ.lam n) := by
  have hsum : HasDerivAt (fun lam' ↦ ∑ k : Fin Nq, Function.update eigQ.lam n lam' k)
      1 (eigQ.lam n) :=
    hasDerivAt_sum_update (fun _ x ↦ x) eigQ.lam n (hasDerivAt_id' (eigQ.lam n))
  have hcost : HasDerivAt
      (fun lam' ↦ taylorCostApprox q f P R Cinv mBar mSamples β γ α u vF
        (Function.update eigQ.lam n lam') eigF.lam eigF.psi z)
      (1 / 2 : ℝ) (eigQ.lam n) := by
    refine (((hsum.const_mul (1 / 2 : ℝ)).add_const
      (q (u, mBar, z) + P z + quadPenalty γ
        (taylorSmoothChanceGap f R Cinv mBar mSamples β α u vF eigF.lam
          eigF.psi z))).congr_of_eventuallyEq
      (Eventually.of_forall fun lam' ↦ ?_)).congr_deriv (by ring)
    dsimp only; rw [taylorCostApprox_def]; ring
  have hblock := hasDerivAt_eigenBlockPairing_lam q R Cinv u mBar z vQ uQStar eigQ eigQStar n
  have hconst : HasDerivAt
      (fun _ : ℝ ↦ R (u, mBar, z) vStar +
        eigenBlockPairing f R Cinv u mBar z vF uFStar eigF eigFStar)
      0 (eigQ.lam n) := hasDerivAt_const _ _
  refine (((hcost.add hblock).add hconst).congr_of_eventuallyEq ?_).congr_deriv (by ring)
  refine Eventually.of_forall fun lam' ↦ ?_
  simp only [Pi.add_apply, taylorLagrangian_def]; ring

/-- Closed-form multiplier condition `(ψ_n^q)^* = (1 / 2) • ψ_n^q`: when `Cinv (ψ_n^q) (ψ_n^q) = 1`,
the `lamQ n` derivative of `taylorLagrangian` vanishes. -/
theorem deriv_taylorLagrangian_lamQ_eq_zero_of_half {Mf Nq Nf : ℕ}
    (q f : U × M × Z → ℝ) (P : Z → ℝ)
    (R : U × M × Z → StrongDual ℝ V) (Cinv : M →L[ℝ] StrongDual ℝ M)
    (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    (z : Z) (u : U) (vStar : V) (vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq)
    (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) (n : Fin Nq)
    (hnorm : Cinv (eigQ.psi n) (eigQ.psi n) = 1)
    (hpsiStar : eigQStar.psiStar n = (1 / 2 : ℝ) • eigQ.psi n) :
    deriv (fun lam' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z u vStar
      vQ uQStar { eigQ with lam := Function.update eigQ.lam n lam' } eigQStar
      vF uFStar eigF eigFStar) (eigQ.lam n) = 0 := by
  rw [(hasDerivAt_taylorLagrangian_lamQ q f P R Cinv mBar mSamples β γ α z u vStar
    vQ uQStar eigQ eigQStar vF uFStar eigF eigFStar n).deriv, hpsiStar, map_smul, smul_eq_mul,
    hnorm, mul_one, sub_self]

/-- Partial Fréchet derivative of `taylorLagrangian` with respect to `eigQ.vHat n`. -/
theorem hasFDerivAt_taylorLagrangian_vHatQ {Mf Nq Nf : ℕ} (q f : U × M × Z → ℝ) (P : Z → ℝ)
    (R : U × M × Z → StrongDual ℝ V) (Cinv : M →L[ℝ] StrongDual ℝ M)
    (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    (z : Z) (u : U) (vStar : V) (vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq)
    (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) (n : Fin Nq) :
    HasFDerivAt
      (fun vHat' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z u vStar
        vQ uQStar { eigQ with vHat := Function.update eigQ.vHat n vHat' } eigQStar
        vF uFStar eigF eigFStar)
      (partial3M R u mBar z (eigQStar.psiStar n) + partial3U R u mBar z (eigQStar.uHatStar n))
      (eigQ.vHat n) := by
  have hblock := hasFDerivAt_eigenBlockPairing_vHat q R Cinv u mBar z vQ uQStar eigQ eigQStar n
  have hconst : HasFDerivAt
      (fun _ : V ↦ taylorCostApprox q f P R Cinv mBar mSamples β γ α u vF eigQ.lam eigF.lam
        eigF.psi z + R (u, mBar, z) vStar +
        eigenBlockPairing f R Cinv u mBar z vF uFStar eigF eigFStar)
      (0 : StrongDual ℝ V) (eigQ.vHat n) := hasFDerivAt_const _ _
  refine ((hconst.fun_add hblock).congr_of_eventuallyEq ?_).congr_fderiv (zero_add _)
  refine Eventually.of_forall fun vHat' ↦ ?_
  dsimp only; rw [taylorLagrangian_def]; ring

/-- Stationarity of `taylorLagrangian` with respect to `eigQ.vHat n` is equivalent to the
incremental forward multiplier equation
`∀ vTilde, ∂_u R(u, mBar, z) (û_n^q)^* vTilde = - ∂_m R(u, mBar, z) (ψ_n^q)^* vTilde`. -/
theorem fderiv_taylorLagrangian_vHatQ_eq_zero_iff {Mf Nq Nf : ℕ}
    (q f : U × M × Z → ℝ) (P : Z → ℝ)
    (R : U × M × Z → StrongDual ℝ V) (Cinv : M →L[ℝ] StrongDual ℝ M)
    (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    (z : Z) (u : U) (vStar : V) (vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq)
    (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) (n : Fin Nq) :
    fderiv ℝ (fun vHat' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z u vStar
        vQ uQStar { eigQ with vHat := Function.update eigQ.vHat n vHat' } eigQStar
        vF uFStar eigF eigFStar) (eigQ.vHat n) = 0 ↔
      ∀ vTilde : V,
        partial3U R u mBar z (eigQStar.uHatStar n) vTilde =
          -partial3M R u mBar z (eigQStar.psiStar n) vTilde := by
  rw [(hasFDerivAt_taylorLagrangian_vHatQ q f P R Cinv mBar mSamples β γ α z u vStar
    vQ uQStar eigQ eigQStar vF uFStar eigF eigFStar n).fderiv]
  constructor
  · intro h vTilde
    have hv := congrArg (fun L : StrongDual ℝ V ↦ L vTilde) h
    simp only [add_apply, zero_apply] at hv
    linarith
  · intro h
    ext vTilde
    simp only [add_apply, zero_apply, h vTilde, add_neg_cancel]

/-- Closed-form multiplier condition `(û_n^q)^* = (1 / 2) • û_n^q`: when
`(ψ_n^q)^* = (1 / 2) • ψ_n^q` and `û_n^q` solves the incremental state equation, the `vHatQ n`
variation vanishes. -/
theorem fderiv_taylorLagrangian_vHatQ_eq_zero_of_half {Mf Nq Nf : ℕ}
    (q f : U × M × Z → ℝ) (P : Z → ℝ)
    (R : U × M × Z → StrongDual ℝ V) (Cinv : M →L[ℝ] StrongDual ℝ M)
    (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    (z : Z) (u : U) (vStar : V) (vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq)
    (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) (n : Fin Nq)
    (hincFwd : ∀ vTilde : V,
      partial3U R u mBar z (eigQ.uHat n) vTilde = -partial3M R u mBar z (eigQ.psi n) vTilde)
    (hpsiStar : eigQStar.psiStar n = (1 / 2 : ℝ) • eigQ.psi n)
    (huHatStar : eigQStar.uHatStar n = (1 / 2 : ℝ) • eigQ.uHat n) :
    fderiv ℝ (fun vHat' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z u vStar
      vQ uQStar { eigQ with vHat := Function.update eigQ.vHat n vHat' } eigQStar
      vF uFStar eigF eigFStar) (eigQ.vHat n) = 0 := by
  rw [fderiv_taylorLagrangian_vHatQ_eq_zero_iff]
  intro vTilde
  rw [hpsiStar, huHatStar, map_smul, map_smul, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    hincFwd vTilde]
  ring

/-- Partial Fréchet derivative of `taylorLagrangian` with respect to `eigQ.uHat n` for `C²` maps
`q` and `R`. -/
theorem hasFDerivAt_taylorLagrangian_uHatQ {Mf Nq Nf : ℕ} {q : U × M × Z → ℝ}
    (f : U × M × Z → ℝ) (P : Z → ℝ) {R : U × M × Z → StrongDual ℝ V}
    (Cinv : M →L[ℝ] StrongDual ℝ M) (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    {z : Z} {u : U} (vStar : V) (vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq)
    (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) (n : Fin Nq)
    (hq : ContDiffAt ℝ 2 q (u, mBar, z)) (hR : ContDiffAt ℝ 2 R (u, mBar, z)) :
    HasFDerivAt
      (fun uHat' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z u vStar
        vQ uQStar { eigQ with uHat := Function.update eigQ.uHat n uHat' } eigQStar
        vF uFStar eigF eigFStar)
      (eigenBlockUHatGrad q R u vQ mBar z (eigQStar.psiStar n) (eigQStar.uHatStar n)
        (eigQStar.vHatStar n))
      (eigQ.uHat n) := by
  have hblock := hasFDerivAt_eigenBlockPairing_uHat Cinv vQ uQStar eigQ eigQStar n hq hR
  have hconst : HasFDerivAt
      (fun _ : U ↦ taylorCostApprox q f P R Cinv mBar mSamples β γ α u vF eigQ.lam eigF.lam
        eigF.psi z + R (u, mBar, z) vStar +
        eigenBlockPairing f R Cinv u mBar z vF uFStar eigF eigFStar)
      (0 : StrongDual ℝ U) (eigQ.uHat n) := hasFDerivAt_const _ _
  refine ((hconst.fun_add hblock).congr_of_eventuallyEq ?_).congr_fderiv (zero_add _)
  refine Eventually.of_forall fun uHat' ↦ ?_
  dsimp only; rw [taylorLagrangian_def]; ring

/-- Stationarity of `taylorLagrangian` with respect to `eigQ.uHat n` is equivalent to the
incremental adjoint multiplier equation for `(v̂_n^q)^*`. -/
theorem fderiv_taylorLagrangian_uHatQ_eq_zero_iff {Mf Nq Nf : ℕ} {q : U × M × Z → ℝ}
    (f : U × M × Z → ℝ) (P : Z → ℝ) {R : U × M × Z → StrongDual ℝ V}
    (Cinv : M →L[ℝ] StrongDual ℝ M) (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    {z : Z} {u : U} (vStar : V) (vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq)
    (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) (n : Fin Nq)
    (hq : ContDiffAt ℝ 2 q (u, mBar, z)) (hR : ContDiffAt ℝ 2 R (u, mBar, z)) :
    fderiv ℝ (fun uHat' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z u vStar
        vQ uQStar { eigQ with uHat := Function.update eigQ.uHat n uHat' } eigQStar
        vF uFStar eigF eigFStar) (eigQ.uHat n) = 0 ↔
      ∀ uTilde : U,
        partial3U R u mBar z uTilde (eigQStar.vHatStar n) =
          -(secondDir R (u, mBar, z) (eigQStar.uHatStar n, 0, 0) (uTilde, 0, 0) vQ +
            secondDir q (u, mBar, z) (eigQStar.uHatStar n, 0, 0) (uTilde, 0, 0) +
            secondDir R (u, mBar, z) (0, eigQStar.psiStar n, 0) (uTilde, 0, 0) vQ +
            secondDir q (u, mBar, z) (0, eigQStar.psiStar n, 0) (uTilde, 0, 0)) := by
  rw [(hasFDerivAt_taylorLagrangian_uHatQ f P Cinv mBar mSamples β γ α vStar
    vQ uQStar eigQ eigQStar vF uFStar eigF eigFStar n hq hR).fderiv]
  constructor
  · intro h uTilde
    have hu := congrArg (fun L : StrongDual ℝ U ↦ L uTilde) h
    rw [eigenBlockUHatGrad_apply, zero_apply] at hu
    linarith
  · intro h
    ext uTilde
    rw [eigenBlockUHatGrad_apply, zero_apply, h uTilde]
    ring

/-- Closed-form multiplier condition `(v̂_n^q)^* = (1 / 2) • v̂_n^q`: when
`(ψ_n^q)^* = (1 / 2) • ψ_n^q`, `(û_n^q)^* = (1 / 2) • û_n^q`, and `v̂_n^q` solves the incremental
adjoint equation, the `uHatQ n` variation vanishes. -/
theorem fderiv_taylorLagrangian_uHatQ_eq_zero_of_half {Mf Nq Nf : ℕ} {q : U × M × Z → ℝ}
    (f : U × M × Z → ℝ) (P : Z → ℝ) {R : U × M × Z → StrongDual ℝ V}
    (Cinv : M →L[ℝ] StrongDual ℝ M) (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    {z : Z} {u : U} (vStar : V) (vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq)
    (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) (n : Fin Nq)
    (hq : ContDiffAt ℝ 2 q (u, mBar, z)) (hR : ContDiffAt ℝ 2 R (u, mBar, z))
    (hincAdj : ∀ uTilde : U,
      partial3U R u mBar z uTilde (eigQ.vHat n) =
        -(secondDir R (u, mBar, z) (eigQ.uHat n, 0, 0) (uTilde, 0, 0) vQ +
          secondDir q (u, mBar, z) (eigQ.uHat n, 0, 0) (uTilde, 0, 0) +
          secondDir R (u, mBar, z) (0, eigQ.psi n, 0) (uTilde, 0, 0) vQ +
          secondDir q (u, mBar, z) (0, eigQ.psi n, 0) (uTilde, 0, 0)))
    (hpsiStar : eigQStar.psiStar n = (1 / 2 : ℝ) • eigQ.psi n)
    (huHatStar : eigQStar.uHatStar n = (1 / 2 : ℝ) • eigQ.uHat n)
    (hvHatStar : eigQStar.vHatStar n = (1 / 2 : ℝ) • eigQ.vHat n) :
    fderiv ℝ (fun uHat' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z u vStar
      vQ uQStar { eigQ with uHat := Function.update eigQ.uHat n uHat' } eigQStar
      vF uFStar eigF eigFStar) (eigQ.uHat n) = 0 := by
  rw [fderiv_taylorLagrangian_uHatQ_eq_zero_iff f P Cinv mBar mSamples β γ α vStar
    vQ uQStar eigQ eigQStar vF uFStar eigF eigFStar n hq hR]
  intro uTilde
  rw [hpsiStar, huHatStar, hvHatStar, map_smul, smul_eq_mul]
  have hu0 : (((1 / 2 : ℝ) • eigQ.uHat n : U), (0 : M), (0 : Z)) =
      (1 / 2 : ℝ) • (eigQ.uHat n, 0, 0) := by ext <;> simp
  have hp0 : ((0 : U), ((1 / 2 : ℝ) • eigQ.psi n : M), (0 : Z)) =
      (1 / 2 : ℝ) • (0, eigQ.psi n, 0) := by ext <;> simp
  rw [hu0, hp0]
  simp only [secondDir_smul_left, smul_apply, smul_eq_mul, hincAdj uTilde]
  ring

/-- Partial Fréchet derivative of `taylorLagrangian` with respect to `eigQ.psi n` for `C²` maps
`q` and `R`: because `taylorCostApprox` does not depend on `eigQ.psi`, the derivative reduces
purely to `eigenBlockPsiGrad` on the `q`-block. -/
theorem hasFDerivAt_taylorLagrangian_psiQ {Mf Nq Nf : ℕ} {q : U × M × Z → ℝ}
    (f : U × M × Z → ℝ) (P : Z → ℝ) {R : U × M × Z → StrongDual ℝ V}
    (Cinv : M →L[ℝ] StrongDual ℝ M) (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    {z : Z} {u : U} (vStar : V) (vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq)
    (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) (n : Fin Nq)
    (hq : ContDiffAt ℝ 2 q (u, mBar, z)) (hR : ContDiffAt ℝ 2 R (u, mBar, z)) :
    HasFDerivAt
      (fun psi' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z u vStar
        vQ uQStar { eigQ with psi := Function.update eigQ.psi n psi' } eigQStar
        vF uFStar eigF eigFStar)
      (eigenBlockPsiGrad q R Cinv u vQ mBar z eigQ eigQStar n)
      (eigQ.psi n) := by
  have hblock := hasFDerivAt_eigenBlockPairing_psi Cinv vQ uQStar eigQ eigQStar n hq hR
  have hconst : HasFDerivAt
      (fun _ : M ↦ taylorCostApprox q f P R Cinv mBar mSamples β γ α u vF eigQ.lam eigF.lam
        eigF.psi z + R (u, mBar, z) vStar +
        eigenBlockPairing f R Cinv u mBar z vF uFStar eigF eigFStar)
      (0 : StrongDual ℝ M) (eigQ.psi n) := hasFDerivAt_const _ _
  refine ((hconst.fun_add hblock).congr_of_eventuallyEq ?_).congr_fderiv (zero_add _)
  refine Eventually.of_forall fun psi' ↦ ?_
  dsimp only; rw [taylorLagrangian_def]; ring

/-- **Automatic vanishing of the `psiQ` variation.**
When `(eigQ.lam n, eigQ.psi n)` solves the `q`-generalized eigenproblem, `Cinv` is symmetric,
`eigQStar` uses the closed-form multipliers `(1 / 2) • (eigQ.psi n, eigQ.uHat n, eigQ.vHat n)`, and
`eigQStar.lamStar = 0`, the Fréchet derivative of `taylorLagrangian` with respect to `eigQ.psi n`
vanishes identically. -/
theorem fderiv_taylorLagrangian_psiQ_eq_zero {Mf Nq Nf : ℕ} {q : U × M × Z → ℝ}
    (f : U × M × Z → ℝ) (P : Z → ℝ) {R : U × M × Z → StrongDual ℝ V}
    {Cinv : M →L[ℝ] StrongDual ℝ M} (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    {z : Z} {u : U} (vStar : V) (vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq)
    (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) (n : Fin Nq)
    (hq : ContDiffAt ℝ 2 q (u, mBar, z)) (hR : ContDiffAt ℝ 2 R (u, mBar, z))
    (hCinv : ∀ m₁ m₂ : M, Cinv m₁ m₂ = Cinv m₂ m₁)
    (heigQ : ∀ mTilde : M,
      hessianAction3 q R u vQ mBar z (eigQ.uHat n) (eigQ.vHat n) (eigQ.psi n) mTilde =
        eigQ.lam n * Cinv (eigQ.psi n) mTilde)
    (hpsiStar : eigQStar.psiStar n = (1 / 2 : ℝ) • eigQ.psi n)
    (huHatStar : eigQStar.uHatStar n = (1 / 2 : ℝ) • eigQ.uHat n)
    (hvHatStar : eigQStar.vHatStar n = (1 / 2 : ℝ) • eigQ.vHat n)
    (hlamStar : eigQStar.lamStar = 0) :
    fderiv ℝ (fun psi' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z u vStar
      vQ uQStar { eigQ with psi := Function.update eigQ.psi n psi' } eigQStar
      vF uFStar eigF eigFStar) (eigQ.psi n) = 0 := by
  rw [(hasFDerivAt_taylorLagrangian_psiQ f P Cinv mBar mSamples β γ α vStar
    vQ uQStar eigQ eigQStar vF uFStar eigF eigFStar n hq hR).fderiv]
  exact eigenBlockPsiGrad_eq_zero_of_scaled hCinv heigQ hpsiStar huHatStar hvHatStar hlamStar

/-- Partial Fréchet derivative of `taylorLagrangian` with respect to the objective adjoint `vQ`. -/
theorem hasFDerivAt_taylorLagrangian_vQ {Mf Nq Nf : ℕ} (q f : U × M × Z → ℝ) (P : Z → ℝ)
    (R : U × M × Z → StrongDual ℝ V) (Cinv : M →L[ℝ] StrongDual ℝ M)
    (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    (z : Z) (u : U) (vStar : V) (vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq)
    (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) :
    HasFDerivAt
      (fun vQ' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z u vStar
        vQ' uQStar eigQ eigQStar vF uFStar eigF eigFStar)
      (eigenBlockVGrad R u mBar z uQStar eigQ eigQStar) vQ := by
  have hblock := hasFDerivAt_eigenBlockPairing_v q R Cinv u mBar z vQ uQStar eigQ eigQStar
  have hconst : HasFDerivAt
      (fun _ : V ↦ taylorCostApprox q f P R Cinv mBar mSamples β γ α u vF eigQ.lam eigF.lam
        eigF.psi z + R (u, mBar, z) vStar +
        eigenBlockPairing f R Cinv u mBar z vF uFStar eigF eigFStar)
      (0 : StrongDual ℝ V) vQ := hasFDerivAt_const _ _
  refine ((hconst.fun_add hblock).congr_of_eventuallyEq ?_).congr_fderiv (zero_add _)
  refine Eventually.of_forall fun vQ' ↦ ?_
  dsimp only; rw [taylorLagrangian_def]; ring

/-- Stationarity of `taylorLagrangian` with respect to `vQ` recovers the linearized state-like
equation for `(u^q)^*`. -/
theorem fderiv_taylorLagrangian_vQ_eq_zero_iff {Mf Nq Nf : ℕ} (q f : U × M × Z → ℝ) (P : Z → ℝ)
    (R : U × M × Z → StrongDual ℝ V) (Cinv : M →L[ℝ] StrongDual ℝ M)
    (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    (z : Z) (u : U) (vStar : V) (vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq)
    (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) :
    fderiv ℝ (fun vQ' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z u vStar
        vQ' uQStar eigQ eigQStar vF uFStar eigF eigFStar) vQ = 0 ↔
      ∀ vTilde : V,
        partial3U R u mBar z uQStar vTilde =
          -(∑ n : Fin Nq,
              (secondDir R (u, mBar, z) (eigQ.uHat n, 0, 0) (0, eigQStar.psiStar n, 0) vTilde +
                secondDir R (u, mBar, z) (0, eigQ.psi n, 0) (0, eigQStar.psiStar n, 0) vTilde)) -
            (∑ n : Fin Nq,
              (secondDir R (u, mBar, z) (eigQ.uHat n, 0, 0) (eigQStar.uHatStar n, 0, 0) vTilde +
                secondDir R (u, mBar, z) (0, eigQ.psi n, 0)
                  (eigQStar.uHatStar n, 0, 0) vTilde)) := by
  rw [(hasFDerivAt_taylorLagrangian_vQ q f P R Cinv mBar mSamples β γ α z u vStar
    vQ uQStar eigQ eigQStar vF uFStar eigF eigFStar).fderiv]
  constructor
  · intro h vTilde
    have hv := congrArg (fun L : StrongDual ℝ V ↦ L vTilde) h
    rw [eigenBlockVGrad_apply, zero_apply] at hv
    linarith
  · intro h
    ext vTilde
    rw [eigenBlockVGrad_apply, zero_apply, h vTilde]
    ring

end QBlockVariations

end Papers.arxiv_2011_09985

end
