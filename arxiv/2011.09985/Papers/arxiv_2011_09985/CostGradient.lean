module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peng Chen and Omar Ghattas, "Taylor approximation for chance constrained optimization problems
governed by partial differential equations with high-dimensional random parameters",
arXiv:2011.09985 (v1), https://arxiv.org/abs/2011.09985v1. Original paper copyright (c) 2020 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2011_09985.SmoothingPenalty
public import Papers.arxiv_2011_09985.Defs
public import Papers.arxiv_2011_09985.AdjointDerivatives
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Higher-Order Triple-Product Calculus and SAA Cost Gradient

This module formalizes higher-order Fréchet calculus on triple products `U × M × Z` and the
Sample Average Approximation (SAA) cost functional and gradient from Section 4.4.1 of Chen and
Ghattas (`arXiv:2011.09985v1`):

1. **Higher-order Fréchet calculus on `U × M × Z`**: partial derivatives `partial3U`, `partial3M`,
   `partial3Z`, second and third directional derivatives `secondDir`, `thirdDir`, `S₃`-symmetry of
   the third derivative (`thirdDir_swap_12`, `thirdDir_swap_23`, `thirdDir_swap_13`), continuous
   linear post-composition commutation, and slice identifications with `AdjointDerivatives`.
2. **Sample Average Approximation (SAA) cost functional and gradient** (Section 4.4.1):
   `saaCostApprox`, the Lagrangian `saaLagrangian`, state/adjoint stationarity equivalences, and
   the exact gradient theorem `saaCostApprox_gradient_eq`.

## Main declarations

- `Papers.arxiv_2011_09985.inj3U`, `Papers.arxiv_2011_09985.inj3M`,
  `Papers.arxiv_2011_09985.inj3Z`, `Papers.arxiv_2011_09985.partial3U`,
  `Papers.arxiv_2011_09985.partial3M`, `Papers.arxiv_2011_09985.partial3Z`,
  `Papers.arxiv_2011_09985.secondDir`, `Papers.arxiv_2011_09985.thirdDir`,
  `Papers.arxiv_2011_09985.thirdDir_swap_12`, `Papers.arxiv_2011_09985.thirdDir_swap_23`.
- `Papers.arxiv_2011_09985.hasFDerivAt_partial3_u`,
  `Papers.arxiv_2011_09985.hasFDerivAt_partial3_z`,
  `Papers.arxiv_2011_09985.hasFDerivAt_secondDir_u`,
  `Papers.arxiv_2011_09985.hasFDerivAt_secondDir_z`,
  `Papers.arxiv_2011_09985.sliceZ_partialU`, `Papers.arxiv_2011_09985.sliceZ_partialM`,
  `Papers.arxiv_2011_09985.sliceZ_secondDir`.
- `Papers.arxiv_2011_09985.saaSmoothChanceGap`, `Papers.arxiv_2011_09985.saaCostApprox`,
  `Papers.arxiv_2011_09985.saaLagrangian`, `Papers.arxiv_2011_09985.saaLagrangianGradZ`,
  `Papers.arxiv_2011_09985.hasFDerivAt_saaLagrangian_z`,
  `Papers.arxiv_2011_09985.saaCostApprox_gradient_eq`.

## Source correspondence

- `arXiv:2011.09985v1` (`article.tex`):
  - Section 4.4.1 (, , lines 655–697):
    `saaSmoothChanceGap`, `saaCostApprox`, `saaLagrangian`, `saaLagrangian_eq_saaCostApprox`,
    `fderiv_saaLagrangian_uq_eq_zero_iff`, `fderiv_saaLagrangian_uf_eq_zero_iff`,
    `hasFDerivAt_saaLagrangian_z`, `saaCostApprox_gradient_eq`.

## Formalization Notes

None (Errata 4 and 5 in Section 4.4.2 are formalized in `TaylorLagrangian.lean` and
`TaylorGradient.lean`).
-/

public section

noncomputable section

open Filter Topology ContinuousLinearMap

namespace Papers.arxiv_2011_09985

/-! ### 1. Triple-Product Partial and Symmetric Third-Order Fréchet Calculus -/

section TripleProductCalculus

/-- Canonical inclusion `u ↦ (u, 0, 0)` into the triple product `U × M × Z`. -/
def inj3U (U M Z : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : U →L[ℝ] U × M × Z :=
  inl ℝ U (M × Z)

/-- Canonical inclusion `m ↦ (0, m, 0)` into the triple product `U × M × Z`. -/
def inj3M (U M Z : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : M →L[ℝ] U × M × Z :=
  (inr ℝ U (M × Z)).comp (inl ℝ M Z)

/-- Canonical inclusion `z ↦ (0, 0, z)` into the triple product `U × M × Z`. -/
def inj3Z (U M Z : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : Z →L[ℝ] U × M × Z :=
  (inr ℝ U (M × Z)).comp (inr ℝ M Z)

variable {U M Z F G : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

@[simp]
theorem inj3U_apply (u : U) : inj3U U M Z u = (u, (0 : M), (0 : Z)) := by rfl

@[simp]
theorem inj3M_apply (m : M) : inj3M U M Z m = ((0 : U), m, (0 : Z)) := by rfl

@[simp]
theorem inj3Z_apply (z : Z) : inj3Z U M Z z = ((0 : U), (0 : M), z) := by rfl

/-- Partial Fréchet derivative `∂_u g(u, m, z) : U →L[ℝ] F` of `g : U × M × Z → F`. -/
def partial3U (g : U × M × Z → F) (u : U) (m : M) (z : Z) : U →L[ℝ] F :=
  (fderiv ℝ g (u, m, z)).comp (inj3U U M Z)

/-- Partial Fréchet derivative `∂_m g(u, m, z) : M →L[ℝ] F` of `g : U × M × Z → F`. -/
def partial3M (g : U × M × Z → F) (u : U) (m : M) (z : Z) : M →L[ℝ] F :=
  (fderiv ℝ g (u, m, z)).comp (inj3M U M Z)

/-- Partial Fréchet derivative `∂_z g(u, m, z) : Z →L[ℝ] F` of `g : U × M × Z → F`. -/
def partial3Z (g : U × M × Z → F) (u : U) (m : M) (z : Z) : Z →L[ℝ] F :=
  (fderiv ℝ g (u, m, z)).comp (inj3Z U M Z)

theorem partial3U_def (g : U × M × Z → F) (u : U) (m : M) (z : Z) :
    partial3U g u m z = (fderiv ℝ g (u, m, z)).comp (inj3U U M Z) := by rfl

theorem partial3M_def (g : U × M × Z → F) (u : U) (m : M) (z : Z) :
    partial3M g u m z = (fderiv ℝ g (u, m, z)).comp (inj3M U M Z) := by rfl

theorem partial3Z_def (g : U × M × Z → F) (u : U) (m : M) (z : Z) :
    partial3Z g u m z = (fderiv ℝ g (u, m, z)).comp (inj3Z U M Z) := by rfl

@[simp]
theorem partial3U_apply (g : U × M × Z → F) (u : U) (m : M) (z : Z) (uTilde : U) :
    partial3U g u m z uTilde = fderiv ℝ g (u, m, z) (uTilde, 0, 0) := by rfl

@[simp]
theorem partial3M_apply (g : U × M × Z → F) (u : U) (m : M) (z : Z) (mTilde : M) :
    partial3M g u m z mTilde = fderiv ℝ g (u, m, z) (0, mTilde, 0) := by rfl

@[simp]
theorem partial3Z_apply (g : U × M × Z → F) (u : U) (m : M) (z : Z) (zTilde : Z) :
    partial3Z g u m z zTilde = fderiv ℝ g (u, m, z) (0, 0, zTilde) := by rfl

/-- Fréchet derivative of the first-factor slice `u' ↦ (u', m, z)` into `U × M × Z`. -/
theorem hasFDerivAt_prodMk3_u (u : U) (m : M) (z : Z) :
    HasFDerivAt (fun u' : U ↦ (u', m, z)) (inj3U U M Z) u :=
  (hasFDerivAt_id u).prodMk (hasFDerivAt_const (m, z) u)

/-- Fréchet derivative of the second-factor slice `m' ↦ (u, m', z)` into `U × M × Z`. -/
theorem hasFDerivAt_prodMk3_m (u : U) (m : M) (z : Z) :
    HasFDerivAt (fun m' : M ↦ (u, m', z)) (inj3M U M Z) m := by
  have h := (hasFDerivAt_const u m).prodMk
    ((hasFDerivAt_id (𝕜 := ℝ) m).prodMk (hasFDerivAt_const z m))
  refine h.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ ?_)
  simp [inj3M]

/-- Fréchet derivative of the third-factor slice `z' ↦ (u, m, z')` into `U × M × Z`. -/
theorem hasFDerivAt_prodMk3_z (u : U) (m : M) (z : Z) :
    HasFDerivAt (fun z' : Z ↦ (u, m, z')) (inj3Z U M Z) z := by
  have h := (hasFDerivAt_const u z).prodMk
    ((hasFDerivAt_const m z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z))
  refine h.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ ?_)
  simp [inj3Z]

end TripleProductCalculus

section DirectionalDerivatives

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Second directional Fréchet derivative `D² g(x)(d₁, d₂)` of `g : E → F`. -/
def secondDir (g : E → F) (x d₁ d₂ : E) : F :=
  fderiv ℝ (fderiv ℝ g) x d₁ d₂

/-- Third directional Fréchet derivative `D³ g(x)(d₁, d₂, d₃)` of `g : E → F`. -/
def thirdDir (g : E → F) (x d₁ d₂ d₃ : E) : F :=
  fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x d₁ d₂ d₃

theorem secondDir_def (g : E → F) (x d₁ d₂ : E) :
    secondDir g x d₁ d₂ = fderiv ℝ (fderiv ℝ g) x d₁ d₂ := by rfl

theorem thirdDir_def (g : E → F) (x d₁ d₂ d₃ : E) :
    thirdDir g x d₁ d₂ d₃ = fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x d₁ d₂ d₃ := by rfl

/-- Linearity of `secondDir g x d₁ d₂` in its first direction `d₁`. -/
theorem secondDir_add_left (g : E → F) (x d₁ d₁' d₂ : E) :
    secondDir g x (d₁ + d₁') d₂ = secondDir g x d₁ d₂ + secondDir g x d₁' d₂ := by
  simp [secondDir_def]

/-- Linearity of `secondDir g x d₁ d₂` in its second direction `d₂`. -/
theorem secondDir_add_right (g : E → F) (x d₁ d₂ d₂' : E) :
    secondDir g x d₁ (d₂ + d₂') = secondDir g x d₁ d₂ + secondDir g x d₁ d₂' := by
  simp [secondDir_def]

/-- Scalar homogeneity of `secondDir g x d₁ d₂` in its first direction `d₁`. -/
theorem secondDir_smul_left (g : E → F) (x : E) (c : ℝ) (d₁ d₂ : E) :
    secondDir g x (c • d₁) d₂ = c • secondDir g x d₁ d₂ := by
  simp [secondDir_def]

/-- Scalar homogeneity of `secondDir g x d₁ d₂` in its second direction `d₂`. -/
theorem secondDir_smul_right (g : E → F) (x : E) (c : ℝ) (d₁ d₂ : E) :
    secondDir g x d₁ (c • d₂) = c • secondDir g x d₁ d₂ := by
  simp [secondDir_def]

/-- Symmetry of the second directional derivative for `C²` maps. -/
theorem secondDir_symm {g : E → F} {x : E} (hg : ContDiffAt ℝ 2 g x) (d₁ d₂ : E) :
    secondDir g x d₁ d₂ = secondDir g x d₂ d₁ :=
  (hg.isSymmSndFDerivAt (by simp)).eq d₁ d₂

/-- Symmetry of the third directional derivative in its last two directions for `C³` maps. -/
theorem thirdDir_swap_23 {g : E → F} {x : E} (hg : ContDiffAt ℝ 3 g x) (d₁ d₂ d₃ : E) :
    thirdDir g x d₁ d₂ d₃ = thirdDir g x d₁ d₃ d₂ :=
  TauCeti.fderiv_fderiv_fderiv_apply_comm hg (by simp) d₁ d₂ d₃

/-- Symmetry of the third directional derivative in its first two directions for `C³` maps. -/
theorem thirdDir_swap_12 {g : E → F} {x : E} (hg : ContDiffAt ℝ 3 g x) (d₁ d₂ d₃ : E) :
    thirdDir g x d₁ d₂ d₃ = thirdDir g x d₂ d₁ d₃ := by
  have hd3 : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ g y d₃) x :=
    (hg.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  simp only [thirdDir_def]
  rw [← TauCeti.fderiv_fderiv_fderiv_apply hg d₃ d₁ d₂,
    ← TauCeti.fderiv_fderiv_fderiv_apply hg d₃ d₂ d₁]
  exact (hd3.isSymmSndFDerivAt (by simp)).eq d₁ d₂

/-- Symmetry of the third directional derivative in its first and third directions for `C³` maps. -/
theorem thirdDir_swap_13 {g : E → F} {x : E} (hg : ContDiffAt ℝ 3 g x) (d₁ d₂ d₃ : E) :
    thirdDir g x d₁ d₂ d₃ = thirdDir g x d₃ d₂ d₁ := by
  rw [thirdDir_swap_12 hg, thirdDir_swap_23 hg, thirdDir_swap_12 hg]

/-- First-order derivative of `fderiv ℝ (fderiv ℝ g)` for a `C³` map `g : E → F`. -/
theorem hasFDerivAt_fderiv_fderiv {g : E → F} {x : E} (hg : ContDiffAt ℝ 3 g x) :
    HasFDerivAt (fderiv ℝ (fderiv ℝ g)) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x) x :=
  (hg.fderiv_right (m := 2) (by norm_num)).hasFDerivAt_fderiv le_rfl

/-- Exact Fréchet derivative of `y ↦ fderiv ℝ g y d` for a `C²` map `g : E → F`. -/
theorem hasFDerivAt_fderiv_apply {g : E → F} {x : E} (hg : ContDiffAt ℝ 2 g x) (d : E) :
    HasFDerivAt (fun y ↦ fderiv ℝ g y d)
      ((apply ℝ F d).comp (fderiv ℝ (fderiv ℝ g) x)) x :=
  (apply ℝ F d).hasFDerivAt.comp x (hg.hasFDerivAt_fderiv le_rfl)

/-- Exact Fréchet derivative of `y ↦ secondDir g y d₁ d₂` for a `C³` map `g : E → F`. -/
theorem hasFDerivAt_secondDir {g : E → F} {x : E} (hg : ContDiffAt ℝ 3 g x) (d₁ d₂ : E) :
    HasFDerivAt (fun y ↦ secondDir g y d₁ d₂)
      ((apply ℝ F d₂).comp ((fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x).flip d₁)) x := by
  have h1 := ((apply ℝ (E →L[ℝ] F) d₁).hasFDerivAt.comp x (hasFDerivAt_fderiv_fderiv hg))
  have h2 := (apply ℝ F d₂).hasFDerivAt.comp x h1
  refine h2.congr_fderiv ?_
  ext
  rfl

private lemma fderiv_clm_comp {g : E → F} {x : E} (L : F →L[ℝ] G)
    (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y ↦ L (g y)) x = L.comp (fderiv ℝ g x) :=
  (L.hasFDerivAt.comp x hg.hasFDerivAt).fderiv

/-- Post-composition with a continuous linear map commutes with `secondDir` for `C²` maps. -/
theorem secondDir_clm_comp {g : E → F} {x : E} (L : F →L[ℝ] G)
    (hg : ContDiffAt ℝ 2 g x) (d₁ d₂ : E) :
    secondDir (fun y ↦ L (g y)) x d₁ d₂ = L (secondDir g x d₁ d₂) := by
  have hev : fderiv ℝ (fun y ↦ L (g y)) =ᶠ[𝓝 x] fun y ↦ (compL ℝ E F G L) (fderiv ℝ g y) := by
    have hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
      ((hg.of_le one_le_two).eventually (by simp)).mono fun _ hy ↦
        hy.differentiableAt one_ne_zero
    filter_upwards [hdiff] with y hy
    exact fderiv_clm_comp L hy
  have hDf : DifferentiableAt ℝ (fderiv ℝ g) x := (hg.hasFDerivAt_fderiv le_rfl).differentiableAt
  rw [secondDir_def, hev.fderiv_eq, fderiv_clm_comp (compL ℝ E F G L) hDf]
  rfl

/-- Post-composition with a continuous linear map commutes with `thirdDir` for `C³` maps. -/
theorem thirdDir_clm_comp {g : E → F} {x : E} (L : F →L[ℝ] G)
    (hg : ContDiffAt ℝ 3 g x) (d₁ d₂ d₃ : E) :
    thirdDir (fun y ↦ L (g y)) x d₁ d₂ d₃ = L (thirdDir g x d₁ d₂ d₃) := by
  have hev : fderiv ℝ (fderiv ℝ (fun y ↦ L (g y))) =ᶠ[𝓝 x]
      fun y ↦ (compL ℝ E (E →L[ℝ] F) (E →L[ℝ] G) (compL ℝ E F G L))
        (fderiv ℝ (fderiv ℝ g) y) := by
    have h2 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 g y :=
      (hg.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).eventually (by simp)
    filter_upwards [h2] with y hy
    ext d₁' d₂'
    exact secondDir_clm_comp L hy d₁' d₂'
  have hD2f : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ g)) x :=
    (hasFDerivAt_fderiv_fderiv hg).differentiableAt
  rw [thirdDir_def, hev.fderiv_eq,
    fderiv_clm_comp (compL ℝ E (E →L[ℝ] F) (E →L[ℝ] G) (compL ℝ E F G L)) hD2f]
  rfl

end DirectionalDerivatives

section SliceBridge

/-- Canonical inclusion `(u, m) ↦ (u, m, 0)` into `U × M × Z`. -/
def umEmb (U M Z : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : U × M →L[ℝ] U × M × Z :=
  (inj3U U M Z).coprod (inj3M U M Z)

variable {U M Z F : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

@[simp]
theorem umEmb_apply (w : U × M) : umEmb U M Z w = (w.1, w.2, (0 : Z)) := by
  simp only [umEmb, coprod_apply, inj3U_apply, inj3M_apply, Prod.mk_add_mk, add_zero, zero_add]

/-- Fréchet derivative of the `(u, m)`-slice `(u', m') ↦ (u', m', z)` at fixed `z`. -/
theorem hasFDerivAt_umSlice (u : U) (m : M) (z : Z) :
    HasFDerivAt (fun p : U × M ↦ (p.1, p.2, z)) (umEmb U M Z) (u, m) := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := (u, m))).prodMk
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := (u, m))).prodMk (hasFDerivAt_const z (u, m)))
  refine h.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ ?_)
  simp [umEmb_apply]

/-- Identification of `partialFDerivU` of the `z`-slice with `partial3U`. -/
theorem sliceZ_partialU {g : U × M × Z → F} {u : U} {m : M} {z : Z}
    (hg : DifferentiableAt ℝ g (u, m, z)) (uTilde : U) :
    partialFDerivU (fun p : U × M ↦ g (p.1, p.2, z)) (u, m) uTilde =
      partial3U g u m z uTilde := by
  have hcomp : HasFDerivAt (fun p : U × M ↦ g (p.1, p.2, z))
      ((fderiv ℝ g (u, m, z)).comp (umEmb U M Z)) (u, m) :=
    hg.hasFDerivAt.comp (u, m) (hasFDerivAt_umSlice u m z)
  rw [partialFDerivU_apply, hcomp.fderiv]
  simp

/-- Identification of `partialFDerivM` of the `z`-slice with `partial3M`. -/
theorem sliceZ_partialM {g : U × M × Z → F} {u : U} {m : M} {z : Z}
    (hg : DifferentiableAt ℝ g (u, m, z)) (mTilde : M) :
    partialFDerivM (fun p : U × M ↦ g (p.1, p.2, z)) (u, m) mTilde =
      partial3M g u m z mTilde := by
  have hcomp : HasFDerivAt (fun p : U × M ↦ g (p.1, p.2, z))
      ((fderiv ℝ g (u, m, z)).comp (umEmb U M Z)) (u, m) :=
    hg.hasFDerivAt.comp (u, m) (hasFDerivAt_umSlice u m z)
  rw [partialFDerivM_apply, hcomp.fderiv]
  simp

/-- Identification of the second Fréchet derivative of the `z`-slice with `secondDir`. -/
theorem sliceZ_secondDir {g : U × M × Z → F} {u : U} {m : M} {z : Z}
    (hg : ContDiffAt ℝ 2 g (u, m, z)) (w₁ w₂ : U × M) :
    fderiv ℝ (fderiv ℝ (fun p : U × M ↦ g (p.1, p.2, z))) (u, m) w₁ w₂ =
      secondDir g (u, m, z) (w₁.1, w₁.2, 0) (w₂.1, w₂.2, 0) := by
  let φ : U × M → U × M × Z := fun p ↦ (p.1, p.2, z)
  have hφ : ContDiffAt ℝ 2 φ (u, m) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const)
  have hDφ : fderiv ℝ φ (u, m) = umEmb U M Z := (hasFDerivAt_umSlice u m z).fderiv
  have hD2φ : fderiv ℝ (fderiv ℝ φ) (u, m) = 0 := by
    have hev : fderiv ℝ φ = fun _ ↦ umEmb U M Z :=
      funext fun p ↦ (hasFDerivAt_umSlice p.1 p.2 z).fderiv
    rw [hev]
    exact fderiv_const_apply _
  have hc := TauCeti.fderiv_fderiv_comp_apply (φ := φ) hg hφ w₁ w₂
  rw [hDφ, hD2φ] at hc
  dsimp only [φ, Function.comp_def] at hc
  simpa [secondDir_def, umEmb_apply] using hc

/-- Variation with respect to `u` of `u' ↦ fderiv ℝ g (u', m, z) d` for a `C²` map `g`. -/
theorem hasFDerivAt_partial3_u {g : U × M × Z → F} {u : U} {m : M} {z : Z}
    (hg : ContDiffAt ℝ 2 g (u, m, z)) (d : U × M × Z) :
    HasFDerivAt (fun u' ↦ fderiv ℝ g (u', m, z) d)
      (((apply ℝ F d).comp (fderiv ℝ (fderiv ℝ g) (u, m, z))).comp (inj3U U M Z)) u := by
  exact (hasFDerivAt_fderiv_apply hg d).comp u (hasFDerivAt_prodMk3_u u m z)

/-- Variation with respect to `z` of `z' ↦ fderiv ℝ g (u, m, z') d` for a `C²` map `g`. -/
theorem hasFDerivAt_partial3_z {g : U × M × Z → F} {u : U} {m : M} {z : Z}
    (hg : ContDiffAt ℝ 2 g (u, m, z)) (d : U × M × Z) :
    HasFDerivAt (fun z' ↦ fderiv ℝ g (u, m, z') d)
      (((apply ℝ F d).comp (fderiv ℝ (fderiv ℝ g) (u, m, z))).comp (inj3Z U M Z)) z := by
  exact (hasFDerivAt_fderiv_apply hg d).comp z (hasFDerivAt_prodMk3_z u m z)

/-- Variation with respect to `u` of `u' ↦ secondDir g (u', m, z) d₁ d₂` for a `C³` map `g`. -/
theorem hasFDerivAt_secondDir_u {g : U × M × Z → F} {u : U} {m : M} {z : Z}
    (hg : ContDiffAt ℝ 3 g (u, m, z)) (d₁ d₂ : U × M × Z) :
    HasFDerivAt (fun u' ↦ secondDir g (u', m, z) d₁ d₂)
      (((apply ℝ F d₂).comp ((fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (u, m, z)).flip d₁)).comp
        (inj3U U M Z)) u := by
  exact (hasFDerivAt_secondDir hg d₁ d₂).comp u (hasFDerivAt_prodMk3_u u m z)

/-- Variation with respect to `z` of `z' ↦ secondDir g (u, m, z') d₁ d₂` for a `C³` map `g`. -/
theorem hasFDerivAt_secondDir_z {g : U × M × Z → F} {u : U} {m : M} {z : Z}
    (hg : ContDiffAt ℝ 3 g (u, m, z)) (d₁ d₂ : U × M × Z) :
    HasFDerivAt (fun z' ↦ secondDir g (u, m, z') d₁ d₂)
      (((apply ℝ F d₂).comp ((fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (u, m, z)).flip d₁)).comp
        (inj3Z U M Z)) z := by
  exact (hasFDerivAt_secondDir hg d₁ d₂).comp z (hasFDerivAt_prodMk3_z u m z)

end SliceBridge

/-! ### 2. Sample Average Approximation Cost Functional and Gradient -/

section SAADefs

variable {U V M Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Smoothed sample-averaged constraint gap `(M_f⁻¹ ∑ i, ℓ_β(f(u_i^f, m_i^f, z))) - α`. -/
def saaSmoothChanceGap {Mf : ℕ} (f : U × M × Z → ℝ) (mF : Fin Mf → M)
    (β α : ℝ) (uF : Fin Mf → U) (z : Z) : ℝ :=
  saaMean id (fun i ↦ logisticSmooth β (f (uF i, mF i, z))) - α

/-- Definitional unfolding of `saaSmoothChanceGap`. -/
theorem saaSmoothChanceGap_def {Mf : ℕ} (f : U × M × Z → ℝ) (mF : Fin Mf → M)
    (β α : ℝ) (uF : Fin Mf → U) (z : Z) :
    saaSmoothChanceGap f mF β α uF z =
      saaMean id (fun i ↦ logisticSmooth β (f (uF i, mF i, z))) - α := by rfl

/-- Sample average approximation `E(z)` of the exterior-penalized cost functional. -/
def saaCostApprox {Mq Mf : ℕ} (q f : U × M × Z → ℝ) (P : Z → ℝ)
    (mQ : Fin Mq → M) (mF : Fin Mf → M) (β γ α : ℝ)
    (uQ : Fin Mq → U) (uF : Fin Mf → U) (z : Z) : ℝ :=
  saaMean id (fun i ↦ q (uQ i, mQ i, z)) + P z +
    quadPenalty γ (saaSmoothChanceGap f mF β α uF z)

/-- Definitional unfolding of `saaCostApprox`. -/
theorem saaCostApprox_def {Mq Mf : ℕ} (q f : U × M × Z → ℝ) (P : Z → ℝ)
    (mQ : Fin Mq → M) (mF : Fin Mf → M) (β γ α : ℝ)
    (uQ : Fin Mq → U) (uF : Fin Mf → U) (z : Z) :
    saaCostApprox q f P mQ mF β γ α uQ uF z =
      saaMean id (fun i ↦ q (uQ i, mQ i, z)) + P z +
        quadPenalty γ (saaSmoothChanceGap f mF β α uF z) := by rfl

/-- When the sampled states come from a parameter-to-state map `uSol : M → Z → U`, the SAA
constraint gap coincides with `saaMean mF`. -/
theorem saaSmoothChanceGap_comp_state {Mf : ℕ} (f : U × M × Z → ℝ) (uSol : M → Z → U)
    (mF : Fin Mf → M) (β α : ℝ) (z : Z) :
    saaSmoothChanceGap f mF β α (fun i ↦ uSol (mF i) z) z =
      saaMean mF (fun m ↦ logisticSmooth β (f (uSol m z, m, z))) - α := by
  simp only [saaSmoothChanceGap_def, saaMean_def, id_eq]

/-- Sample average approximation Lagrangian `L_SAA(z, {u_i^q}, {u_i^f}, {v_i^q}, {v_i^f})`. -/
def saaLagrangian {Mq Mf : ℕ} (q f : U × M × Z → ℝ) (P : Z → ℝ)
    (R : U × M × Z → StrongDual ℝ V) (mQ : Fin Mq → M) (mF : Fin Mf → M)
    (β γ α : ℝ) (z : Z) (uQ : Fin Mq → U) (uF : Fin Mf → U)
    (vQ : Fin Mq → V) (vF : Fin Mf → V) : ℝ :=
  saaCostApprox q f P mQ mF β γ α uQ uF z +
    (∑ i : Fin Mq, R (uQ i, mQ i, z) (vQ i)) +
    (∑ i : Fin Mf, R (uF i, mF i, z) (vF i))

/-- Definitional unfolding of `saaLagrangian`. -/
theorem saaLagrangian_def {Mq Mf : ℕ} (q f : U × M × Z → ℝ) (P : Z → ℝ)
    (R : U × M × Z → StrongDual ℝ V) (mQ : Fin Mq → M) (mF : Fin Mf → M)
    (β γ α : ℝ) (z : Z) (uQ : Fin Mq → U) (uF : Fin Mf → U)
    (vQ : Fin Mq → V) (vF : Fin Mf → V) :
    saaLagrangian q f P R mQ mF β γ α z uQ uF vQ vF =
      saaCostApprox q f P mQ mF β γ α uQ uF z +
        (∑ i : Fin Mq, R (uQ i, mQ i, z) (vQ i)) +
        (∑ i : Fin Mf, R (uF i, mF i, z) (vF i)) := by rfl

/-- When all sampled states solve `R(u_i, m_i, z) = 0`, `saaLagrangian` equals `saaCostApprox`. -/
theorem saaLagrangian_eq_saaCostApprox {Mq Mf : ℕ} (q f : U × M × Z → ℝ) (P : Z → ℝ)
    (R : U × M × Z → StrongDual ℝ V) (mQ : Fin Mq → M) (mF : Fin Mf → M)
    (β γ α : ℝ) {z : Z} {uQ : Fin Mq → U} {uF : Fin Mf → U}
    (vQ : Fin Mq → V) (vF : Fin Mf → V)
    (hQ : ∀ i : Fin Mq, R (uQ i, mQ i, z) = 0)
    (hF : ∀ i : Fin Mf, R (uF i, mF i, z) = 0) :
    saaLagrangian q f P R mQ mF β γ α z uQ uF vQ vF =
      saaCostApprox q f P mQ mF β γ α uQ uF z := by
  simp [saaLagrangian, hQ, hF]

end SAADefs

section SAACostGradient

variable {U V M Z : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Explicit `z`-gradient functional `⟨z̃, ∂_z L_SAA⟩` of the SAA Lagrangian. -/
def saaLagrangianGradZ {Mq Mf : ℕ} (q f : U × M × Z → ℝ) (P : Z → ℝ)
    (R : U × M × Z → StrongDual ℝ V) (mQ : Fin Mq → M) (mF : Fin Mf → M)
    (β γ α : ℝ) (z : Z) (uQ : Fin Mq → U) (uF : Fin Mf → U)
    (vQ : Fin Mq → V) (vF : Fin Mf → V) : StrongDual ℝ Z :=
  (Mq : ℝ)⁻¹ • (∑ i : Fin Mq, partial3Z q (uQ i) (mQ i) z) +
    fderiv ℝ P z +
    (quadPenaltyDeriv γ (saaSmoothChanceGap f mF β α uF z) * (Mf : ℝ)⁻¹) •
      (∑ i : Fin Mf,
        logisticSmoothDeriv β (f (uF i, mF i, z)) • partial3Z f (uF i) (mF i) z) +
    (∑ i : Fin Mq, (apply ℝ ℝ (vQ i)).comp (partial3Z R (uQ i) (mQ i) z)) +
    (∑ i : Fin Mf, (apply ℝ ℝ (vF i)).comp (partial3Z R (uF i) (mF i) z))

/-- Evaluation of `saaLagrangianGradZ` on a direction `zTilde : Z`. -/
@[simp]
theorem saaLagrangianGradZ_apply {Mq Mf : ℕ} (q f : U × M × Z → ℝ) (P : Z → ℝ)
    (R : U × M × Z → StrongDual ℝ V) (mQ : Fin Mq → M) (mF : Fin Mf → M)
    (β γ α : ℝ) (z : Z) (uQ : Fin Mq → U) (uF : Fin Mf → U)
    (vQ : Fin Mq → V) (vF : Fin Mf → V) (zTilde : Z) :
    saaLagrangianGradZ q f P R mQ mF β γ α z uQ uF vQ vF zTilde =
      (Mq : ℝ)⁻¹ * (∑ i : Fin Mq, partial3Z q (uQ i) (mQ i) z zTilde) +
        fderiv ℝ P z zTilde +
        (Mf : ℝ)⁻¹ * ∑ i : Fin Mf,
          quadPenaltyDeriv γ (saaSmoothChanceGap f mF β α uF z) *
            logisticSmoothDeriv β (f (uF i, mF i, z)) *
            partial3Z f (uF i) (mF i) z zTilde +
        (∑ i : Fin Mq, partial3Z R (uQ i) (mQ i) z zTilde (vQ i)) +
        (∑ i : Fin Mf, partial3Z R (uF i) (mF i) z zTilde (vF i)) := by
  simp only [saaLagrangianGradZ, add_apply, smul_apply, sum_apply, comp_apply, apply_apply,
    smul_eq_mul]
  have hmid :
      quadPenaltyDeriv γ (saaSmoothChanceGap f mF β α uF z) * (Mf : ℝ)⁻¹ *
          ∑ i : Fin Mf, logisticSmoothDeriv β (f (uF i, mF i, z)) *
            partial3Z f (uF i) (mF i) z zTilde =
        (Mf : ℝ)⁻¹ * ∑ i : Fin Mf,
          quadPenaltyDeriv γ (saaSmoothChanceGap f mF β α uF z) *
            logisticSmoothDeriv β (f (uF i, mF i, z)) * partial3Z f (uF i) (mF i) z zTilde := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hmid]

private lemma hasFDerivAt_saaMean_sum_const {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (phi : Fin n → E → ℝ) (phi' : Fin n → StrongDual ℝ E) {x : E}
    (hphi : ∀ i : Fin n, HasFDerivAt (phi i) (phi' i) x) :
    HasFDerivAt (fun y ↦ saaMean id (fun i ↦ phi i y))
      ((n : ℝ)⁻¹ • ∑ i : Fin n, phi' i) x := by
  have hfun : (fun y ↦ saaMean id (fun i ↦ phi i y)) =
      (n : ℝ)⁻¹ • fun y ↦ ∑ i : Fin n, phi i y :=
    funext fun y ↦ by simp [saaMean_def, smul_eq_mul]
  rw [hfun]
  exact (HasFDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) ↦ hphi i)).const_smul ((n : ℝ)⁻¹)

private lemma hasFDerivAt_path3_u {W : Type*}
    (uPath : Z → U) {Du : Z →L[ℝ] U} (m₀ : M) (z : Z) (hu : HasFDerivAt uPath Du z)
    {g : U × M × Z → W} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hg : DifferentiableAt ℝ g (uPath z, m₀, z)) :
    HasFDerivAt (fun z' ↦ g (uPath z', m₀, z'))
      ((fderiv ℝ g (uPath z, m₀, z)).comp
        (Du.prod ((0 : Z →L[ℝ] M).prod (ContinuousLinearMap.id ℝ Z)))) z :=
  hg.hasFDerivAt.comp z (hu.prodMk ((hasFDerivAt_const m₀ z).prodMk (hasFDerivAt_id z)))

/-- Partial variation of `saaLagrangian` with respect to the `i`-th objective state `u_i^q`. -/
theorem hasFDerivAt_saaLagrangian_uq {Mq Mf : ℕ} {q : U × M × Z → ℝ} (f : U × M × Z → ℝ)
    (P : Z → ℝ) {R : U × M × Z → StrongDual ℝ V} (mQ : Fin Mq → M) (mF : Fin Mf → M)
    (β γ α : ℝ) (z : Z) (uQ : Fin Mq → U) (uF : Fin Mf → U) (vQ : Fin Mq → V) (vF : Fin Mf → V)
    (i : Fin Mq)
    (hq : DifferentiableAt ℝ q (uQ i, mQ i, z))
    (hR : DifferentiableAt ℝ R (uQ i, mQ i, z)) :
    HasFDerivAt
      (fun u' ↦ saaLagrangian q f P R mQ mF β γ α z (Function.update uQ i u') uF vQ vF)
      ((Mq : ℝ)⁻¹ • partial3U q (uQ i) (mQ i) z +
        (apply ℝ ℝ (vQ i)).comp (partial3U R (uQ i) (mQ i) z)) (uQ i) := by
  classical
  have hq_term : HasFDerivAt (fun u' ↦ saaMean id (fun j ↦ q (Function.update uQ i u' j, mQ j, z)))
      ((Mq : ℝ)⁻¹ • partial3U q (uQ i) (mQ i) z) (uQ i) := by
    have hsplit : ∀ u' : U,
        saaMean id (fun j ↦ q (Function.update uQ i u' j, mQ j, z)) =
          (Mq : ℝ)⁻¹ * (q (u', mQ i, z) +
            ∑ j ∈ Finset.univ.erase i, q (uQ j, mQ j, z)) := by
      intro u'
      simp only [saaMean_def, id_eq]
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ q (Function.update uQ i u' j, mQ j, z))
        (Finset.mem_univ i), Function.update_self]
      congr 2
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hq_u : HasFDerivAt (fun u' ↦ q (u', mQ i, z))
        (partial3U q (uQ i) (mQ i) z) (uQ i) :=
      hq.hasFDerivAt.comp (uQ i) (hasFDerivAt_prodMk3_u (uQ i) (mQ i) z)
    have hconst := (hq_u.add_const (∑ j ∈ Finset.univ.erase i, q (uQ j, mQ j, z))).const_mul
      ((Mq : ℝ)⁻¹)
    exact hconst.congr_of_eventuallyEq (Eventually.of_forall hsplit)
  have hR_term : HasFDerivAt (fun u' ↦ ∑ j : Fin Mq, R (Function.update uQ i u' j, mQ j, z) (vQ j))
      ((apply ℝ ℝ (vQ i)).comp (partial3U R (uQ i) (mQ i) z)) (uQ i) := by
    have hsplit : ∀ u' : U,
        (∑ j : Fin Mq, R (Function.update uQ i u' j, mQ j, z) (vQ j)) =
          R (u', mQ i, z) (vQ i) +
            ∑ j ∈ Finset.univ.erase i, R (uQ j, mQ j, z) (vQ j) := by
      intro u'
      rw [← Finset.add_sum_erase Finset.univ
        (fun j ↦ R (Function.update uQ i u' j, mQ j, z) (vQ j)) (Finset.mem_univ i)]
      simp only [Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hRu : HasFDerivAt (fun u' ↦ R (u', mQ i, z) (vQ i))
        ((apply ℝ ℝ (vQ i)).comp (partial3U R (uQ i) (mQ i) z)) (uQ i) :=
      ((apply ℝ ℝ (vQ i)).hasFDerivAt.comp (uQ i)
        (hR.hasFDerivAt.comp (uQ i) (hasFDerivAt_prodMk3_u (uQ i) (mQ i) z)))
    exact (hRu.add_const _).congr_of_eventuallyEq (Eventually.of_forall hsplit)
  have hpen_const : HasFDerivAt
      (fun _ : U ↦ P z + quadPenalty γ (saaSmoothChanceGap f mF β α uF z) +
        ∑ j : Fin Mf, R (uF j, mF j, z) (vF j)) (0 : StrongDual ℝ U) (uQ i) :=
    hasFDerivAt_const _ (uQ i)
  refine ((hq_term.fun_add hR_term).fun_add hpen_const |>.congr_of_eventuallyEq ?_).congr_fderiv
    ?_
  · refine Eventually.of_forall fun u' ↦ ?_
    simp only [saaLagrangian_def, saaCostApprox_def]
    ring
  · ext uTilde
    simp

/-- Setting the `u_i^q`-variation of `saaLagrangian` to zero recovers the `i`-th SAA objective
adjoint equation. -/
theorem fderiv_saaLagrangian_uq_eq_zero_iff {Mq Mf : ℕ} {q : U × M × Z → ℝ} (f : U × M × Z → ℝ)
    (P : Z → ℝ) {R : U × M × Z → StrongDual ℝ V} (mQ : Fin Mq → M) (mF : Fin Mf → M)
    (β γ α : ℝ) (z : Z) (uQ : Fin Mq → U) (uF : Fin Mf → U) (vQ : Fin Mq → V) (vF : Fin Mf → V)
    (i : Fin Mq)
    (hq : DifferentiableAt ℝ q (uQ i, mQ i, z))
    (hR : DifferentiableAt ℝ R (uQ i, mQ i, z)) :
    fderiv ℝ (fun u' ↦ saaLagrangian q f P R mQ mF β γ α z (Function.update uQ i u') uF vQ vF)
        (uQ i) = 0 ↔
      ∀ uTilde : U,
        partial3U R (uQ i) (mQ i) z uTilde (vQ i) =
          -(Mq : ℝ)⁻¹ * partial3U q (uQ i) (mQ i) z uTilde := by
  rw [(hasFDerivAt_saaLagrangian_uq f P mQ mF β γ α z uQ uF vQ vF i hq hR).fderiv]
  constructor
  · intro h uTilde
    have hu := congrArg (fun L : StrongDual ℝ U ↦ L uTilde) h
    simp only [add_apply, smul_apply, comp_apply, apply_apply, smul_eq_mul, zero_apply] at hu
    linarith
  · intro h
    ext uTilde
    simp only [add_apply, smul_apply, comp_apply, apply_apply, smul_eq_mul, zero_apply, h uTilde]
    ring

/-- Partial variation of `saaLagrangian` with respect to the `i`-th constraint state `u_i^f`. -/
theorem hasFDerivAt_saaLagrangian_uf {Mq Mf : ℕ} (q : U × M × Z → ℝ) {f : U × M × Z → ℝ}
    (P : Z → ℝ) {R : U × M × Z → StrongDual ℝ V} (mQ : Fin Mq → M) (mF : Fin Mf → M)
    (β γ α : ℝ) (z : Z) (uQ : Fin Mq → U) (uF : Fin Mf → U) (vQ : Fin Mq → V) (vF : Fin Mf → V)
    (i : Fin Mf)
    (hf : DifferentiableAt ℝ f (uF i, mF i, z))
    (hR : DifferentiableAt ℝ R (uF i, mF i, z)) :
    HasFDerivAt
      (fun u' ↦ saaLagrangian q f P R mQ mF β γ α z uQ (Function.update uF i u') vQ vF)
      (((Mf : ℝ)⁻¹ * quadPenaltyDeriv γ (saaSmoothChanceGap f mF β α uF z) *
          logisticSmoothDeriv β (f (uF i, mF i, z))) •
          partial3U f (uF i) (mF i) z +
        (apply ℝ ℝ (vF i)).comp (partial3U R (uF i) (mF i) z)) (uF i) := by
  classical
  have hgap : HasFDerivAt
      (fun u' ↦ saaSmoothChanceGap f mF β α (Function.update uF i u') z)
      (((Mf : ℝ)⁻¹ * logisticSmoothDeriv β (f (uF i, mF i, z))) •
        partial3U f (uF i) (mF i) z) (uF i) := by
    let tailSum : ℝ := ∑ j ∈ Finset.univ.erase i, logisticSmooth β (f (uF j, mF j, z))
    have hsplit : ∀ u' : U,
        saaSmoothChanceGap f mF β α (Function.update uF i u') z =
          (Mf : ℝ)⁻¹ * (logisticSmooth β (f (u', mF i, z)) + tailSum) - α := by
      intro u'
      simp only [saaSmoothChanceGap_def, saaMean_def, id_eq]
      rw [← Finset.add_sum_erase Finset.univ
        (fun j ↦ logisticSmooth β (f (Function.update uF i u' j, mF j, z))) (Finset.mem_univ i),
        Function.update_self]
      congr 3
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hf_u : HasFDerivAt (fun u' ↦ f (u', mF i, z))
        (partial3U f (uF i) (mF i) z) (uF i) :=
      hf.hasFDerivAt.comp (uF i) (hasFDerivAt_prodMk3_u (uF i) (mF i) z)
    have hlog := (hasDerivAt_logisticSmooth β (f (uF i, mF i, z))).comp_hasFDerivAt (uF i) hf_u
    have hscaled := ((hlog.add_const tailSum).const_mul ((Mf : ℝ)⁻¹)).sub_const α
    refine hscaled.congr_of_eventuallyEq (Eventually.of_forall hsplit) |>.congr_fderiv ?_
    ext uTilde
    simp [smul_smul]
  have hgap' : HasFDerivAt
      (fun u' ↦ saaSmoothChanceGap f mF β α (Function.update uF i u') z)
      (((Mf : ℝ)⁻¹ * logisticSmoothDeriv β (f (uF i, mF i, z))) •
        partial3U f (uF i) (mF i) z) (uF i) := hgap
  have hq_pen : HasDerivAt (quadPenalty γ)
      (quadPenaltyDeriv γ (saaSmoothChanceGap f mF β α (Function.update uF i (uF i)) z))
      (saaSmoothChanceGap f mF β α (Function.update uF i (uF i)) z) :=
    hasDerivAt_quadPenalty γ _
  have hpen := hq_pen.comp_hasFDerivAt (uF i) hgap'
  rw [Function.update_eq_self] at hpen
  have hR_term : HasFDerivAt (fun u' ↦ ∑ j : Fin Mf, R (Function.update uF i u' j, mF j, z) (vF j))
      ((apply ℝ ℝ (vF i)).comp (partial3U R (uF i) (mF i) z)) (uF i) := by
    have hsplit : ∀ u' : U,
        (∑ j : Fin Mf, R (Function.update uF i u' j, mF j, z) (vF j)) =
          R (u', mF i, z) (vF i) +
            ∑ j ∈ Finset.univ.erase i, R (uF j, mF j, z) (vF j) := by
      intro u'
      rw [← Finset.add_sum_erase Finset.univ
        (fun j ↦ R (Function.update uF i u' j, mF j, z) (vF j)) (Finset.mem_univ i)]
      simp only [Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hRu : HasFDerivAt (fun u' ↦ R (u', mF i, z) (vF i))
        ((apply ℝ ℝ (vF i)).comp (partial3U R (uF i) (mF i) z)) (uF i) :=
      ((apply ℝ ℝ (vF i)).hasFDerivAt.comp (uF i)
        (hR.hasFDerivAt.comp (uF i) (hasFDerivAt_prodMk3_u (uF i) (mF i) z)))
    exact (hRu.add_const _).congr_of_eventuallyEq (Eventually.of_forall hsplit)
  have hq_const : HasFDerivAt
      (fun _ : U ↦ saaMean id (fun j ↦ q (uQ j, mQ j, z)) + P z +
        ∑ j : Fin Mq, R (uQ j, mQ j, z) (vQ j)) (0 : StrongDual ℝ U) (uF i) :=
    hasFDerivAt_const _ (uF i)
  refine ((hpen.fun_add hR_term).fun_add hq_const |>.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · refine Eventually.of_forall fun u' ↦ ?_
    simp only [saaLagrangian_def, saaCostApprox_def, Function.comp_def]
    ring
  · ext uTilde
    simp [smul_smul, mul_assoc, mul_left_comm]

/-- Setting the `u_i^f`-variation of `saaLagrangian` to zero recovers the `i`-th SAA constraint
adjoint equation. -/
theorem fderiv_saaLagrangian_uf_eq_zero_iff {Mq Mf : ℕ} (q : U × M × Z → ℝ) {f : U × M × Z → ℝ}
    (P : Z → ℝ) {R : U × M × Z → StrongDual ℝ V} (mQ : Fin Mq → M) (mF : Fin Mf → M)
    (β γ α : ℝ) (z : Z) (uQ : Fin Mq → U) (uF : Fin Mf → U) (vQ : Fin Mq → V) (vF : Fin Mf → V)
    (i : Fin Mf)
    (hf : DifferentiableAt ℝ f (uF i, mF i, z))
    (hR : DifferentiableAt ℝ R (uF i, mF i, z)) :
    fderiv ℝ (fun u' ↦ saaLagrangian q f P R mQ mF β γ α z uQ (Function.update uF i u') vQ vF)
        (uF i) = 0 ↔
      ∀ uTilde : U,
        partial3U R (uF i) (mF i) z uTilde (vF i) =
          -((Mf : ℝ)⁻¹ * quadPenaltyDeriv γ (saaSmoothChanceGap f mF β α uF z) *
            logisticSmoothDeriv β (f (uF i, mF i, z)) * partial3U f (uF i) (mF i) z uTilde) := by
  rw [(hasFDerivAt_saaLagrangian_uf q P mQ mF β γ α z uQ uF vQ vF i hf hR).fderiv]
  constructor
  · intro h uTilde
    have hu := congrArg (fun L : StrongDual ℝ U ↦ L uTilde) h
    simp only [add_apply, smul_apply, comp_apply, apply_apply, smul_eq_mul, zero_apply] at hu
    linarith
  · intro h
    ext uTilde
    simp only [add_apply, smul_apply, comp_apply, apply_apply, smul_eq_mul, zero_apply, h uTilde]
    ring

/-- Partial Fréchet derivative of `z' ↦ saaLagrangian ... z' uQ uF vQ vF` at `z`. -/
theorem hasFDerivAt_saaLagrangian_z {Mq Mf : ℕ} {q f : U × M × Z → ℝ} {P : Z → ℝ}
    {R : U × M × Z → StrongDual ℝ V} (mQ : Fin Mq → M) (mF : Fin Mf → M)
    (β γ α : ℝ) (z : Z) (uQ : Fin Mq → U) (uF : Fin Mf → U) (vQ : Fin Mq → V) (vF : Fin Mf → V)
    (hq : ∀ i : Fin Mq, DifferentiableAt ℝ q (uQ i, mQ i, z))
    (hf : ∀ i : Fin Mf, DifferentiableAt ℝ f (uF i, mF i, z))
    (hP : DifferentiableAt ℝ P z)
    (hRQ : ∀ i : Fin Mq, DifferentiableAt ℝ R (uQ i, mQ i, z))
    (hRF : ∀ i : Fin Mf, DifferentiableAt ℝ R (uF i, mF i, z)) :
    HasFDerivAt (fun z' ↦ saaLagrangian q f P R mQ mF β γ α z' uQ uF vQ vF)
      (saaLagrangianGradZ q f P R mQ mF β γ α z uQ uF vQ vF) z := by
  have hQ_mean : HasFDerivAt (fun z' ↦ saaMean id (fun i ↦ q (uQ i, mQ i, z')))
      ((Mq : ℝ)⁻¹ • ∑ i : Fin Mq, partial3Z q (uQ i) (mQ i) z) z := by
    have hq_i : ∀ i : Fin Mq, HasFDerivAt (fun z' ↦ q (uQ i, mQ i, z'))
        (partial3Z q (uQ i) (mQ i) z) z := fun i ↦
      (hq i).hasFDerivAt.comp z (hasFDerivAt_prodMk3_z (uQ i) (mQ i) z)
    exact hasFDerivAt_saaMean_sum_const _ _ hq_i
  have hF_gap : HasFDerivAt (fun z' ↦ saaSmoothChanceGap f mF β α uF z')
      ((Mf : ℝ)⁻¹ • ∑ i : Fin Mf,
        logisticSmoothDeriv β (f (uF i, mF i, z)) • partial3Z f (uF i) (mF i) z) z := by
    have hlog_i : ∀ i : Fin Mf, HasFDerivAt (fun z' ↦ logisticSmooth β (f (uF i, mF i, z')))
        (logisticSmoothDeriv β (f (uF i, mF i, z)) • partial3Z f (uF i) (mF i) z) z := by
      intro i
      have hf_i : HasFDerivAt (fun z' ↦ f (uF i, mF i, z'))
          (partial3Z f (uF i) (mF i) z) z :=
        (hf i).hasFDerivAt.comp z (hasFDerivAt_prodMk3_z (uF i) (mF i) z)
      exact (hasDerivAt_logisticSmooth β (f (uF i, mF i, z))).comp_hasFDerivAt z hf_i
    exact (hasFDerivAt_saaMean_sum_const _ _ hlog_i).sub_const α
  have hpen := (hasDerivAt_quadPenalty γ (saaSmoothChanceGap f mF β α uF z)).comp_hasFDerivAt
    z hF_gap
  have hRQ_sum : HasFDerivAt (fun z' ↦ ∑ i : Fin Mq, R (uQ i, mQ i, z') (vQ i))
      (∑ i : Fin Mq, (apply ℝ ℝ (vQ i)).comp (partial3Z R (uQ i) (mQ i) z)) z :=
    HasFDerivAt.fun_sum fun i _ ↦ (apply ℝ ℝ (vQ i)).hasFDerivAt.comp z
      ((hRQ i).hasFDerivAt.comp z (hasFDerivAt_prodMk3_z (uQ i) (mQ i) z))
  have hRF_sum : HasFDerivAt (fun z' ↦ ∑ i : Fin Mf, R (uF i, mF i, z') (vF i))
      (∑ i : Fin Mf, (apply ℝ ℝ (vF i)).comp (partial3Z R (uF i) (mF i) z)) z :=
    HasFDerivAt.fun_sum fun i _ ↦ (apply ℝ ℝ (vF i)).hasFDerivAt.comp z
      ((hRF i).hasFDerivAt.comp z (hasFDerivAt_prodMk3_z (uF i) (mF i) z))
  have htot := (((hQ_mean.fun_add hP.hasFDerivAt).fun_add hpen).fun_add hRQ_sum).fun_add hRF_sum
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun z' ↦ by
    simp only [saaLagrangian_def, saaCostApprox_def, Function.comp_def])).congr_fderiv ?_
  ext zTilde
  rw [saaLagrangianGradZ_apply]
  simp only [add_apply, smul_apply, sum_apply, comp_apply, apply_apply, smul_eq_mul]
  have hmid :
      quadPenaltyDeriv γ (saaSmoothChanceGap f mF β α uF z) *
          ((Mf : ℝ)⁻¹ * ∑ i : Fin Mf, logisticSmoothDeriv β (f (uF i, mF i, z)) *
            partial3Z f (uF i) (mF i) z zTilde) =
        (Mf : ℝ)⁻¹ * ∑ i : Fin Mf,
          quadPenaltyDeriv γ (saaSmoothChanceGap f mF β α uF z) *
            logisticSmoothDeriv β (f (uF i, mF i, z)) * partial3Z f (uF i) (mF i) z zTilde := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hmid]

/-- **SAA approximate cost gradient theorem.**
If the sampled state trajectories `z' ↦ u_i^q(z')` and `z' ↦ u_i^f(z')` are differentiable at `z`
and solve `R(u, m, z') = 0` near `z`, and `v_i^q, v_i^f` solve the SAA adjoint equations at `z`,
then `z' ↦ saaCostApprox ... (uQ · z') (uF · z') z'` has Fréchet derivative at `z` given by
`saaLagrangianGradZ`. -/
theorem saaCostApprox_gradient_eq {Mq Mf : ℕ} {q f : U × M × Z → ℝ} {P : Z → ℝ}
    {R : U × M × Z → StrongDual ℝ V} (mQ : Fin Mq → M) (mF : Fin Mf → M)
    (β γ α : ℝ) {z : Z} {uQ : Fin Mq → Z → U} {uF : Fin Mf → Z → U}
    {DuQ : Fin Mq → Z →L[ℝ] U} {DuF : Fin Mf → Z →L[ℝ] U}
    (vQ : Fin Mq → V) (vF : Fin Mf → V)
    (hq : ∀ i : Fin Mq, DifferentiableAt ℝ q (uQ i z, mQ i, z))
    (hf : ∀ i : Fin Mf, DifferentiableAt ℝ f (uF i z, mF i, z))
    (hP : DifferentiableAt ℝ P z)
    (hRQ : ∀ i : Fin Mq, DifferentiableAt ℝ R (uQ i z, mQ i, z))
    (hRF : ∀ i : Fin Mf, DifferentiableAt ℝ R (uF i z, mF i, z))
    (huQ : ∀ i : Fin Mq, HasFDerivAt (uQ i) (DuQ i) z)
    (huF : ∀ i : Fin Mf, HasFDerivAt (uF i) (DuF i) z)
    (hstateQ : ∀ i : Fin Mq, ∀ᶠ z' in 𝓝 z, R (uQ i z', mQ i, z') = 0)
    (hstateF : ∀ i : Fin Mf, ∀ᶠ z' in 𝓝 z, R (uF i z', mF i, z') = 0)
    (hadjQ : ∀ (i : Fin Mq) (uTilde : U),
      partial3U R (uQ i z) (mQ i) z uTilde (vQ i) =
        -(Mq : ℝ)⁻¹ * partial3U q (uQ i z) (mQ i) z uTilde)
    (hadjF : ∀ (i : Fin Mf) (uTilde : U),
      partial3U R (uF i z) (mF i) z uTilde (vF i) =
        -((Mf : ℝ)⁻¹ * quadPenaltyDeriv γ (saaSmoothChanceGap f mF β α (fun j ↦ uF j z) z) *
          logisticSmoothDeriv β (f (uF i z, mF i, z)) * partial3U f (uF i z) (mF i) z uTilde)) :
    HasFDerivAt (fun z' ↦ saaCostApprox q f P mQ mF β γ α (fun i ↦ uQ i z') (fun i ↦ uF i z') z')
      (saaLagrangianGradZ q f P R mQ mF β γ α z (fun i ↦ uQ i z) (fun i ↦ uF i z) vQ vF) z := by
  have hEvQ : ∀ᶠ z' in 𝓝 z, ∀ i : Fin Mq, R (uQ i z', mQ i, z') = 0 :=
    Filter.eventually_all.mpr hstateQ
  have hEvF : ∀ᶠ z' in 𝓝 z, ∀ i : Fin Mf, R (uF i z', mF i, z') = 0 :=
    Filter.eventually_all.mpr hstateF
  have hev :
      (fun z' ↦ saaCostApprox q f P mQ mF β γ α (fun i ↦ uQ i z') (fun i ↦ uF i z') z') =ᶠ[𝓝 z]
      fun z' ↦ saaLagrangian q f P R mQ mF β γ α z' (fun i ↦ uQ i z') (fun i ↦ uF i z') vQ vF := by
    filter_upwards [hEvQ, hEvF] with z' hq' hf'
    exact (saaLagrangian_eq_saaCostApprox q f P R mQ mF β γ α vQ vF hq' hf').symm
  have hq_comp := fun i : Fin Mq ↦ hasFDerivAt_path3_u (uQ i) (mQ i) z (huQ i) (hq i)
  have hf_comp := fun i : Fin Mf ↦ hasFDerivAt_path3_u (uF i) (mF i) z (huF i) (hf i)
  have hRQ_comp := fun i : Fin Mq ↦
    (apply ℝ ℝ (vQ i)).hasFDerivAt.comp z (hasFDerivAt_path3_u (uQ i) (mQ i) z (huQ i) (hRQ i))
  have hRF_comp := fun i : Fin Mf ↦
    (apply ℝ ℝ (vF i)).hasFDerivAt.comp z (hasFDerivAt_path3_u (uF i) (mF i) z (huF i) (hRF i))
  have hQ_mean := hasFDerivAt_saaMean_sum_const _ _ hq_comp
  have hF_gap : HasFDerivAt (fun z' ↦ saaSmoothChanceGap f mF β α (fun i ↦ uF i z') z')
      ((Mf : ℝ)⁻¹ • ∑ i : Fin Mf,
        logisticSmoothDeriv β (f (uF i z, mF i, z)) •
          ((fderiv ℝ f (uF i z, mF i, z)).comp
            ((DuF i).prod ((0 : Z →L[ℝ] M).prod (ContinuousLinearMap.id ℝ Z))))) z := by
    have hlog : ∀ i : Fin Mf,
        HasFDerivAt (fun z' ↦ logisticSmooth β (f (uF i z', mF i, z')))
          (logisticSmoothDeriv β (f (uF i z, mF i, z)) •
            ((fderiv ℝ f (uF i z, mF i, z)).comp
              ((DuF i).prod ((0 : Z →L[ℝ] M).prod (ContinuousLinearMap.id ℝ Z))))) z := fun i ↦
      (hasDerivAt_logisticSmooth β (f (uF i z, mF i, z))).comp_hasFDerivAt z (hf_comp i)
    exact (hasFDerivAt_saaMean_sum_const _ _ hlog).sub_const α
  have hpen : HasFDerivAt
      (fun z' ↦ quadPenalty γ (saaSmoothChanceGap f mF β α (fun i ↦ uF i z') z')) _ z :=
    HasDerivAt.comp_hasFDerivAt z
      (hasDerivAt_quadPenalty γ (saaSmoothChanceGap f mF β α (fun i ↦ uF i z) z)) hF_gap
  have hL := (((hQ_mean.fun_add hP.hasFDerivAt).fun_add hpen).fun_add
    (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hRQ_comp i)).fun_add
    (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hRF_comp i)
  have hL_eq : (fun z' ↦ saaLagrangian q f P R mQ mF β γ α z'
        (fun i ↦ uQ i z') (fun i ↦ uF i z') vQ vF) =
      fun z' ↦ (saaMean id fun i ↦ q (uQ i z', mQ i, z')) + P z' +
        quadPenalty γ (saaSmoothChanceGap f mF β α (fun i ↦ uF i z') z') +
        ∑ i, (apply ℝ ℝ (vQ i) ∘ fun z' ↦ R (uQ i z', mQ i, z')) z' +
        ∑ i, (apply ℝ ℝ (vF i) ∘ fun z' ↦ R (uF i z', mF i, z')) z' :=
    funext fun z' ↦ by
      simp only [saaLagrangian_def, saaCostApprox_def, Function.comp_def, apply_apply]
  rw [← hL_eq] at hL
  refine (hL.congr_of_eventuallyEq hev).congr_fderiv ?_
  ext zTilde
  have hsplitQ (i : Fin Mq) : (DuQ i zTilde, (0 : M), zTilde) =
      (DuQ i zTilde, (0 : M), (0 : Z)) + ((0 : U), (0 : M), zTilde) := by
    ext <;> simp
  have hsplitF (i : Fin Mf) : (DuF i zTilde, (0 : M), zTilde) =
      (DuF i zTilde, (0 : M), (0 : Z)) + ((0 : U), (0 : M), zTilde) := by
    ext <;> simp
  simp only [add_apply, smul_apply, sum_apply, comp_apply, apply_apply,
    ContinuousLinearMap.prod_apply, zero_apply, id_apply, smul_eq_mul]
  have hQ_term (i : Fin Mq) :
      (Mq : ℝ)⁻¹ * fderiv ℝ q (uQ i z, mQ i, z) (DuQ i zTilde, 0, zTilde) +
        fderiv ℝ R (uQ i z, mQ i, z) (DuQ i zTilde, 0, zTilde) (vQ i) =
      (Mq : ℝ)⁻¹ * partial3Z q (uQ i z) (mQ i) z zTilde +
        partial3Z R (uQ i z) (mQ i) z zTilde (vQ i) := by
    rw [hsplitQ i, map_add, map_add, add_apply]
    have ha := hadjQ i (DuQ i zTilde)
    simp only [partial3U_apply, partial3Z_apply] at ha ⊢
    linarith
  have hF_term (i : Fin Mf) :
      (Mf : ℝ)⁻¹ * (quadPenaltyDeriv γ
          (saaSmoothChanceGap f mF β α (fun j ↦ uF j z) z) *
          (logisticSmoothDeriv β (f (uF i z, mF i, z)) *
            fderiv ℝ f (uF i z, mF i, z) (DuF i zTilde, 0, zTilde))) +
        fderiv ℝ R (uF i z, mF i, z) (DuF i zTilde, 0, zTilde) (vF i) =
      (Mf : ℝ)⁻¹ * (quadPenaltyDeriv γ
          (saaSmoothChanceGap f mF β α (fun j ↦ uF j z) z) *
          (logisticSmoothDeriv β (f (uF i z, mF i, z)) *
            partial3Z f (uF i z) (mF i) z zTilde)) +
        partial3Z R (uF i z) (mF i) z zTilde (vF i) := by
    rw [hsplitF i, map_add, map_add, add_apply]
    have ha := hadjF i (DuF i zTilde)
    simp only [partial3U_apply, partial3Z_apply] at ha ⊢
    linarith
  have hRQ_split :
      (Mq : ℝ)⁻¹ * ∑ i : Fin Mq, fderiv ℝ q (uQ i z, mQ i, z) (DuQ i zTilde, 0, zTilde) +
        ∑ i : Fin Mq, fderiv ℝ R (uQ i z, mQ i, z) (DuQ i zTilde, 0, zTilde) (vQ i) =
      (Mq : ℝ)⁻¹ * ∑ i : Fin Mq, partial3Z q (uQ i z) (mQ i) z zTilde +
        ∑ i : Fin Mq, partial3Z R (uQ i z) (mQ i) z zTilde (vQ i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hQ_term i
  have hRF_split :
      quadPenaltyDeriv γ (saaSmoothChanceGap f mF β α (fun j ↦ uF j z) z) *
          ((Mf : ℝ)⁻¹ * ∑ i : Fin Mf, logisticSmoothDeriv β (f (uF i z, mF i, z)) *
            fderiv ℝ f (uF i z, mF i, z) (DuF i zTilde, 0, zTilde)) +
        ∑ i : Fin Mf, fderiv ℝ R (uF i z, mF i, z) (DuF i zTilde, 0, zTilde) (vF i) =
      (Mf : ℝ)⁻¹ * ∑ i : Fin Mf,
          quadPenaltyDeriv γ (saaSmoothChanceGap f mF β α (fun j ↦ uF j z) z) *
            logisticSmoothDeriv β (f (uF i z, mF i, z)) *
            partial3Z f (uF i z) (mF i) z zTilde +
        ∑ i : Fin Mf, partial3Z R (uF i z) (mF i) z zTilde (vF i) := by
    calc quadPenaltyDeriv γ (saaSmoothChanceGap f mF β α (fun j ↦ uF j z) z) *
            ((Mf : ℝ)⁻¹ * ∑ i : Fin Mf, logisticSmoothDeriv β (f (uF i z, mF i, z)) *
              fderiv ℝ f (uF i z, mF i, z) (DuF i zTilde, 0, zTilde)) +
          ∑ i : Fin Mf, fderiv ℝ R (uF i z, mF i, z) (DuF i zTilde, 0, zTilde) (vF i)
        = ∑ i : Fin Mf, ((Mf : ℝ)⁻¹ * (quadPenaltyDeriv γ
              (saaSmoothChanceGap f mF β α (fun j ↦ uF j z) z) *
              (logisticSmoothDeriv β (f (uF i z, mF i, z)) *
                fderiv ℝ f (uF i z, mF i, z) (DuF i zTilde, 0, zTilde))) +
            fderiv ℝ R (uF i z, mF i, z) (DuF i zTilde, 0, zTilde) (vF i)) := by
          simp only [Finset.mul_sum, Finset.sum_add_distrib]
          ring_nf
      _ = ∑ i : Fin Mf, ((Mf : ℝ)⁻¹ * (quadPenaltyDeriv γ
              (saaSmoothChanceGap f mF β α (fun j ↦ uF j z) z) *
              (logisticSmoothDeriv β (f (uF i z, mF i, z)) *
                partial3Z f (uF i z) (mF i) z zTilde)) +
            partial3Z R (uF i z) (mF i) z zTilde (vF i)) :=
          Finset.sum_congr rfl fun i _ ↦ hF_term i
      _ = _ := by
          simp only [Finset.mul_sum, Finset.sum_add_distrib]
          ring_nf
  rw [saaLagrangianGradZ_apply]
  linarith [hRQ_split, hRF_split]

end SAACostGradient

end Papers.arxiv_2011_09985

end
