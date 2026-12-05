module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ranadip Gangopadhyay, Anjali Shriwastawa,
   Bankteshwar Tiwari, "On equivalence of two non-Riemannian curvatures in warped product
   Finsler metrics", arXiv:2011.12045, https://arxiv.org/abs/2011.12045. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_12045.MetricAndSpray

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Fundamental Metric Tensor, Determinant, and Warped Vertical Hessians

Vertical first and second derivatives of general warped functions `ᾱ f(s)` (`\eqref{eqn18.4}`,
`\eqref{eqn18.0}`), exact block entries of the fundamental metric tensor `g_{ij}` of
`F = ᾱ √(w(r, s))` (Section 2, lines 86–94), and its determinant in both `w`-form and `φ`-form
(`\eqref{eqn18.5}`).

## Main declarations

- **General warped vertical Hessian**: `fderiv_baseAlpha_mul_comp_warpedRatio`,
  `fderiv2_baseAlpha_mul_comp_warpedRatio`,
  `fderiv2_baseAlpha_mul_comp_warpedRatio_zero_zero`,
  `fderiv2_baseAlpha_mul_comp_warpedRatio_zero_succ`,
  `fderiv2_baseAlpha_mul_comp_warpedRatio_succ_zero`,
  `fderiv2_baseAlpha_mul_comp_warpedRatio_succ_succ`.
- **Fundamental metric tensor & determinant**: `fundamentalMatrix_warpedFinslerOfW_zero_zero`,
  `fundamentalMatrix_warpedFinslerOfW_zero_succ`, `fundamentalMatrix_warpedFinslerOfW_succ_zero`,
  `fundamentalMatrix_warpedFinslerOfW_succ_succ`, `det_fundamentalMatrix_warpedFinslerOfW`,
  `det_fundamentalMatrix_warpedFinslerOfPhi`.

## Source correspondence

- `main.tex` (`arXiv:2011.12045`):
  - Section 2 fundamental tensor matrix (lines 86–94):
    `fundamentalMatrix_warpedFinslerOfW_zero_zero`, `fundamentalMatrix_warpedFinslerOfW_zero_succ`,
    `fundamentalMatrix_warpedFinslerOfW_succ_zero`, `fundamentalMatrix_warpedFinslerOfW_succ_succ`.
  - Section 2 determinant formula and `\eqref{eqn18.5}` (lines 95–99):
    `det_fundamentalMatrix_warpedFinslerOfW`, `det_fundamentalMatrix_warpedFinslerOfPhi`.
  - Section 3 vertical derivatives `\eqref{eqn18.4}`–`\eqref{eqn18.0}` (lines 237–256):
    `fderiv_baseAlpha_mul_comp_warpedRatio`, `fderiv2_baseAlpha_mul_comp_warpedRatio_*`.

## Formalization notes

- In Section 2, line 95 of `main.tex`, `det(g_{ij})` in terms of `w` is printed with prefactor
  `2^{-(n-1)}`; in dimension `n = m + 1`, each entry of the `n × n` matrix `g_{ij}` carries a
  factor `1 / 2`, so the exact determinant is `2^{-n} χ^{n-2} Λ det(Ā)` (which matches
  `\eqref{eqn18.5}`, `det(g_{ij}) = φ^{n+1} φ_{ss} (φ - s φ_s)^{n-2} det(Ā)`).
  See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Set Matrix FinslerGeometry
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Operator

namespace Papers.arxiv_2011_12045

/-! ### 1. Vertical Derivatives of General Warped Functions `ᾱ f(s)` -/

section WarpedHessian

variable {m : ℕ}

private lemma contDiffOn_baseAlpha_vel {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
    ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ riemannianNorm A (tailVec z))
      {z : EuclideanSpace ℝ (Fin (m + 1)) | tailVec z ≠ 0} := by
  let q : EuclideanSpace ℝ (Fin m) → ℝ := fun v ↦ v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)
  let B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦
          LinearMap.toContinuousLinearMap
            { toFun := fun v ↦ u.ofLp ⬝ᵥ (A *ᵥ v.ofLp)
              map_add' := fun v₁ v₂ ↦ by rw [WithLp.ofLp_add, mulVec_add, dotProduct_add]
              map_smul' := fun c v ↦ by
                rw [WithLp.ofLp_smul, mulVec_smul, dotProduct_smul, RingHom.id_apply] }
        map_add' := fun u₁ u₂ ↦ by
          ext v; rw [WithLp.ofLp_add]; exact add_dotProduct u₁.ofLp u₂.ofLp (A *ᵥ v.ofLp)
        map_smul' := fun c u ↦ by
          ext v; rw [WithLp.ofLp_smul]; exact smul_dotProduct c u.ofLp (A *ᵥ v.ofLp) }
  have hq : ContDiff ℝ ∞ q := B.isBoundedBilinearMap.contDiff.comp (contDiff_id.prodMk contDiff_id)
  have hcd : ContDiffOn ℝ ∞ (riemannianNorm A) ({(0 : EuclideanSpace ℝ (Fin m))}ᶜ) := by
    have hsq : riemannianNorm A = fun v ↦ Real.sqrt (q v) := funext fun v ↦ by
      rw [riemannianNorm_apply]
    rw [hsq]
    refine hq.contDiffOn.sqrt fun v hv ↦ ?_
    change v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) ≠ 0
    rw [← sq_riemannianNorm hA.posSemidef v]
    exact pow_ne_zero 2 (riemannianNorm_pos hA hv).ne'
  exact hcd.comp tailVecCLM.contDiff.contDiffOn fun _ hz ↦ hz

private lemma contDiffOn_warpedRatio_vel
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hA : (Abar (tailVec x)).PosDef) :
    ContDiffOn ℝ ∞ (fun z ↦ warpedRatio Abar x z)
      {z : EuclideanSpace ℝ (Fin (m + 1)) | tailVec z ≠ 0} := by
  have h0 : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ z 0)
      {z : EuclideanSpace ℝ (Fin (m + 1)) | tailVec z ≠ 0} :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).contDiff.contDiffOn
  refine h0.div (contDiffOn_baseAlpha_vel hA) fun z hz ↦ ?_
  exact (riemannianNorm_pos hA hz).ne'

private lemma fderiv2_warpedRatio_symm
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hA : (Abar (tailVec x)).PosDef)
    (hy : tailVec y ≠ 0) (u v : EuclideanSpace ℝ (Fin (m + 1))) :
    fderiv ℝ (fderiv ℝ (fun z ↦ warpedRatio Abar x z)) y u v =
      fderiv ℝ (fderiv ℝ (fun z ↦ warpedRatio Abar x z)) y v u := by
  let S : Set (EuclideanSpace ℝ (Fin (m + 1))) := {z | tailVec z ≠ 0}
  have hS : IsOpen S := tailVecCLM.continuous.isOpen_preimage _ isOpen_compl_singleton
  have hcd : ContDiffAt ℝ 2 (fun z ↦ warpedRatio Abar x z) y :=
    ((contDiffOn_warpedRatio_vel hA).contDiffAt (hS.mem_nhds hy)).of_le (by simp)
  exact (hcd.isSymmSndFDerivAt (n := 2) (by simp)).eq u v

/-- First vertical derivative of `y ↦ ᾱ(x̄, ȳ) f(s)` at `tailVec y ≠ 0`. -/
theorem fderiv_baseAlpha_mul_comp_warpedRatio
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hA : (Abar (tailVec x)).PosDef)
    (hy : tailVec y ≠ 0) {f fs : ℝ → ℝ}
    (hf : HasDerivAt f (fs (warpedRatio Abar x y)) (warpedRatio Abar x y))
    (u : EuclideanSpace ℝ (Fin (m + 1))) :
    fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec x) (tailVec z) * f (warpedRatio Abar x z)) y u =
      f (warpedRatio Abar x y) *
        fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec x) (tailVec z)) y u +
      baseAlpha Abar (tailVec x) (tailVec y) * fs (warpedRatio Abar x y) *
        fderiv ℝ (fun z ↦ warpedRatio Abar x z) y u := by
  let S : Set (EuclideanSpace ℝ (Fin (m + 1))) := {z | tailVec z ≠ 0}
  have hS : IsOpen S := tailVecCLM.continuous.isOpen_preimage _ isOpen_compl_singleton
  have hdα : DifferentiableAt ℝ (fun z ↦ baseAlpha Abar (tailVec x) (tailVec z)) y :=
    ((contDiffOn_baseAlpha_vel hA).contDiffAt (hS.mem_nhds hy)).differentiableAt (by simp)
  have hds : DifferentiableAt ℝ (fun z ↦ warpedRatio Abar x z) y :=
    ((contDiffOn_warpedRatio_vel hA).contDiffAt (hS.mem_nhds hy)).differentiableAt (by simp)
  have hcomp : HasFDerivAt (fun z ↦ f (warpedRatio Abar x z))
      (fs (warpedRatio Abar x y) • fderiv ℝ (fun z ↦ warpedRatio Abar x z) y) y :=
    hf.comp_hasFDerivAt y hds.hasFDerivAt
  have hmul := hdα.hasFDerivAt.mul hcomp
  change fderiv ℝ ((fun z ↦ baseAlpha Abar (tailVec x) (tailVec z)) *
    fun z ↦ f (warpedRatio Abar x z)) y u = _
  rw [hmul.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Second vertical derivative of `y ↦ ᾱ(x̄, ȳ) f(s)` in general directions `u, v`. -/
theorem fderiv2_baseAlpha_mul_comp_warpedRatio
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hA : (Abar (tailVec x)).PosDef)
    (hy : tailVec y ≠ 0) {f fs fss : ℝ → ℝ}
    (hfs : ∀ s', HasDerivAt f (fs s') s')
    (hfss : HasDerivAt fs (fss (warpedRatio Abar x y)) (warpedRatio Abar x y))
    (u v : EuclideanSpace ℝ (Fin (m + 1))) :
    fderiv ℝ (fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec x) (tailVec z) * f (warpedRatio Abar x z)))
      y u v =
      f (warpedRatio Abar x y) *
        fderiv ℝ (fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec x) (tailVec z))) y u v +
      fs (warpedRatio Abar x y) *
        (fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec x) (tailVec z)) y u *
           fderiv ℝ (fun z ↦ warpedRatio Abar x z) y v +
         fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec x) (tailVec z)) y v *
           fderiv ℝ (fun z ↦ warpedRatio Abar x z) y u) +
      baseAlpha Abar (tailVec x) (tailVec y) * fss (warpedRatio Abar x y) *
        fderiv ℝ (fun z ↦ warpedRatio Abar x z) y u *
        fderiv ℝ (fun z ↦ warpedRatio Abar x z) y v +
      baseAlpha Abar (tailVec x) (tailVec y) * fs (warpedRatio Abar x y) *
        fderiv ℝ (fderiv ℝ (fun z ↦ warpedRatio Abar x z)) y u v := by
  let S : Set (EuclideanSpace ℝ (Fin (m + 1))) := {z | tailVec z ≠ 0}
  have hS : IsOpen S := tailVecCLM.continuous.isOpen_preimage _ isOpen_compl_singleton
  let α : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦ baseAlpha Abar (tailVec x) (tailVec z)
  let sr : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦ warpedRatio Abar x z
  have hα_cd : ContDiffAt ℝ 2 α y :=
    ((contDiffOn_baseAlpha_vel hA).contDiffAt (hS.mem_nhds hy)).of_le (by simp)
  have hs_cd : ContDiffAt ℝ 2 sr y :=
    ((contDiffOn_warpedRatio_vel hA).contDiffAt (hS.mem_nhds hy)).of_le (by simp)
  have hα_d1 : DifferentiableAt ℝ α y := hα_cd.differentiableAt (by simp)
  have hs_d1 : DifferentiableAt ℝ sr y := hs_cd.differentiableAt (by simp)
  have hα_d2 : DifferentiableAt ℝ (fderiv ℝ α) y :=
    (hα_cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hs_d2 : DifferentiableAt ℝ (fderiv ℝ sr) y :=
    (hs_cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hfs_d : DifferentiableAt ℝ (fun z ↦ fs (sr z)) y :=
    hfss.differentiableAt.comp y hs_d1
  have hf_d : DifferentiableAt ℝ (fun z ↦ f (sr z)) y :=
    (hfs (sr y)).differentiableAt.comp y hs_d1
  have heq : fderiv ℝ (fun z ↦ α z * f (sr z)) =ᶠ[𝓝 y]
      fun z ↦ f (sr z) • fderiv ℝ α z + (α z * fs (sr z)) • fderiv ℝ sr z := by
    filter_upwards [hS.mem_nhds hy] with z hz
    ext w
    rw [fderiv_baseAlpha_mul_comp_warpedRatio hA hz (hfs (sr z)) w]
    simp only [add_apply, smul_apply, smul_eq_mul, α, sr]
  have hd1 := hf_d.hasFDerivAt.smul hα_d2.hasFDerivAt
  have hd2 := (hα_d1.hasFDerivAt.mul hfs_d.hasFDerivAt).smul hs_d2.hasFDerivAt
  have hsum := hd1.add hd2
  rw [heq.fderiv_eq]
  change fderiv ℝ ((fun z ↦ f (sr z)) • fderiv ℝ α + (α * fun z ↦ fs (sr z)) • fderiv ℝ sr)
    y u v = _
  rw [hsum.fderiv]
  have hfs_fd : fderiv ℝ (fun z ↦ fs (sr z)) y = fss (sr y) • fderiv ℝ sr y :=
    (hfss.comp_hasFDerivAt y hs_d1.hasFDerivAt).fderiv
  have hf_fd : fderiv ℝ (fun z ↦ f (sr z)) y = fs (sr y) • fderiv ℝ sr y :=
    ((hfs (sr y)).comp_hasFDerivAt y hs_d1.hasFDerivAt).fderiv
  simp only [add_apply, smul_apply, Pi.mul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, hfs_fd, hf_fd, α, sr]
  ring

/-- Radial second vertical derivative `∂²(ᾱ f(s))/(∂v¹)² = f''(s) / ᾱ`. -/
theorem fderiv2_baseAlpha_mul_comp_warpedRatio_zero_zero
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hA : (Abar (tailVec x)).PosDef)
    (hy : tailVec y ≠ 0) {f fs fss : ℝ → ℝ}
    (hfs : ∀ s', HasDerivAt f (fs s') s')
    (hfss : HasDerivAt fs (fss (warpedRatio Abar x y)) (warpedRatio Abar x y)) :
    fderiv ℝ (fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec x) (tailVec z) * f (warpedRatio Abar x z)))
      y (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) =
      fss (warpedRatio Abar x y) / baseAlpha Abar (tailVec x) (tailVec y) := by
  have hα_pos : 0 < baseAlpha Abar (tailVec x) (tailVec y) := riemannianNorm_pos hA hy
  rw [fderiv2_baseAlpha_mul_comp_warpedRatio hA hy hfs hfss,
    fderiv2_baseAlpha_single_zero hA hy, fderiv_baseAlpha_single_zero,
    fderiv_warpedRatio_single_zero hA hy, fderiv2_warpedRatio_single_zero_zero hA hy]
  field_simp [hα_pos.ne']; ring

/-- Mixed second vertical derivative `∂²(ᾱ f(s))/(∂v¹∂v^{j+1}) = -s f''(s) v_{j+1} / ᾱ²`. -/
theorem fderiv2_baseAlpha_mul_comp_warpedRatio_zero_succ
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hA : (Abar (tailVec x)).PosDef)
    (hy : tailVec y ≠ 0) {f fs fss : ℝ → ℝ}
    (hfs : ∀ s', HasDerivAt f (fs s') s')
    (hfss : HasDerivAt fs (fss (warpedRatio Abar x y)) (warpedRatio Abar x y)) (j : Fin m) :
    fderiv ℝ (fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec x) (tailVec z) * f (warpedRatio Abar x z)))
      y (EuclideanSpace.single 0 1) (EuclideanSpace.single j.succ 1) =
      -(warpedRatio Abar x y * fss (warpedRatio Abar x y) *
          (Abar (tailVec x) *ᵥ (tailVec y).ofLp) j) /
        (baseAlpha Abar (tailVec x) (tailVec y)) ^ 2 := by
  have hα_pos : 0 < baseAlpha Abar (tailVec x) (tailVec y) := riemannianNorm_pos hA hy
  rw [fderiv2_baseAlpha_mul_comp_warpedRatio hA hy hfs hfss,
    fderiv2_baseAlpha_single_zero hA hy, fderiv_baseAlpha_single_zero,
    fderiv_baseAlpha_single_succ hA hy j, fderiv_warpedRatio_single_zero hA hy,
    fderiv_warpedRatio_single_succ hA hy j, fderiv2_warpedRatio_single_zero_succ hA hy j]
  field_simp [hα_pos.ne']; ring

/-- Symmetric mixed second vertical derivative `∂²(ᾱ f(s))/(∂v^{j+1}∂v¹)`. -/
theorem fderiv2_baseAlpha_mul_comp_warpedRatio_succ_zero
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hA : (Abar (tailVec x)).PosDef)
    (hy : tailVec y ≠ 0) {f fs fss : ℝ → ℝ}
    (hfs : ∀ s', HasDerivAt f (fs s') s')
    (hfss : HasDerivAt fs (fss (warpedRatio Abar x y)) (warpedRatio Abar x y)) (j : Fin m) :
    fderiv ℝ (fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec x) (tailVec z) * f (warpedRatio Abar x z)))
      y (EuclideanSpace.single j.succ 1) (EuclideanSpace.single 0 1) =
      -(warpedRatio Abar x y * fss (warpedRatio Abar x y) *
          (Abar (tailVec x) *ᵥ (tailVec y).ofLp) j) /
        (baseAlpha Abar (tailVec x) (tailVec y)) ^ 2 := by
  let S : Set (EuclideanSpace ℝ (Fin (m + 1))) := {z | tailVec z ≠ 0}
  have hS : IsOpen S := tailVecCLM.continuous.isOpen_preimage _ isOpen_compl_singleton
  have hα_cd : ContDiffAt ℝ 2 (fun z ↦ baseAlpha Abar (tailVec x) (tailVec z)) y :=
    ((contDiffOn_baseAlpha_vel hA).contDiffAt (hS.mem_nhds hy)).of_le (by simp)
  have hsymm_α : fderiv ℝ (fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec x) (tailVec z))) y
      (EuclideanSpace.single j.succ 1) (EuclideanSpace.single 0 1) =
      fderiv ℝ (fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec x) (tailVec z))) y
        (EuclideanSpace.single 0 1) (EuclideanSpace.single j.succ 1) :=
    (hα_cd.isSymmSndFDerivAt (n := 2) (by simp)).eq _ _
  have hα_pos : 0 < baseAlpha Abar (tailVec x) (tailVec y) := riemannianNorm_pos hA hy
  rw [fderiv2_baseAlpha_mul_comp_warpedRatio hA hy hfs hfss, hsymm_α,
    fderiv2_baseAlpha_single_zero hA hy, fderiv_baseAlpha_single_zero,
    fderiv_baseAlpha_single_succ hA hy j, fderiv_warpedRatio_single_zero hA hy,
    fderiv_warpedRatio_single_succ hA hy j, fderiv2_warpedRatio_symm hA hy,
    fderiv2_warpedRatio_single_zero_succ hA hy j]
  field_simp [hα_pos.ne']; ring

/-- Fiber second vertical derivative `∂²(ᾱ f(s))/(∂v^{i+1}∂v^{j+1})`. -/
theorem fderiv2_baseAlpha_mul_comp_warpedRatio_succ_succ
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hA : (Abar (tailVec x)).PosDef)
    (hy : tailVec y ≠ 0) {f fs fss : ℝ → ℝ}
    (hfs : ∀ s', HasDerivAt f (fs s') s')
    (hfss : HasDerivAt fs (fss (warpedRatio Abar x y)) (warpedRatio Abar x y)) (i j : Fin m) :
    fderiv ℝ (fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec x) (tailVec z) * f (warpedRatio Abar x z)))
      y (EuclideanSpace.single i.succ 1) (EuclideanSpace.single j.succ 1) =
      ((f (warpedRatio Abar x y) - warpedRatio Abar x y * fs (warpedRatio Abar x y)) *
          (baseAlpha Abar (tailVec x) (tailVec y)) ^ 2 * Abar (tailVec x) i j +
        ((warpedRatio Abar x y) ^ 2 * fss (warpedRatio Abar x y) +
          warpedRatio Abar x y * fs (warpedRatio Abar x y) - f (warpedRatio Abar x y)) *
          (Abar (tailVec x) *ᵥ (tailVec y).ofLp) i *
          (Abar (tailVec x) *ᵥ (tailVec y).ofLp) j) /
        (baseAlpha Abar (tailVec x) (tailVec y)) ^ 3 := by
  have hα_pos : 0 < baseAlpha Abar (tailVec x) (tailVec y) := riemannianNorm_pos hA hy
  rw [fderiv2_baseAlpha_mul_comp_warpedRatio hA hy hfs hfss,
    fderiv2_baseAlpha_single_succ_succ hA hy i j, fderiv_baseAlpha_single_succ hA hy i,
    fderiv_baseAlpha_single_succ hA hy j, fderiv_warpedRatio_single_succ hA hy i,
    fderiv_warpedRatio_single_succ hA hy j, fderiv2_warpedRatio_single_succ_succ hA hy i j]
  field_simp [hα_pos.ne']; ring

end WarpedHessian

/-! ### 2. Fundamental Metric Tensor `g_{ij}` and Determinant of Warped Product Metrics -/

section FundamentalTensorWarped

variable {m : ℕ}

private noncomputable def baseAlphaSq (A : Matrix (Fin m) (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  (tailVec z).ofLp ⬝ᵥ (A *ᵥ (tailVec z).ofLp)

private noncomputable def fiberQuadBilin (A : Matrix (Fin m) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦
        LinearMap.toContinuousLinearMap
          { toFun := fun v ↦ (tailVec u).ofLp ⬝ᵥ (A *ᵥ (tailVec v).ofLp)
            map_add' := fun v₁ v₂ ↦ by simp [mulVec_add, dotProduct_add]
            map_smul' := fun c v ↦ by simp [mulVec_smul, dotProduct_smul] }
      map_add' := fun u₁ u₂ ↦ by
        ext v; simp [add_dotProduct]
      map_smul' := fun c u ↦ by
        ext v; simp [smul_dotProduct] }

private lemma baseAlphaSq_eq_fiberQuadBilin (A : Matrix (Fin m) (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin (m + 1))) :
    baseAlphaSq A z = fiberQuadBilin A z z := rfl

private lemma fiberQuadBilin_symm {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    (u v : EuclideanSpace ℝ (Fin (m + 1))) :
    fiberQuadBilin A u v = fiberQuadBilin A v u := by
  have hT : Aᵀ = A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  change (tailVec u).ofLp ⬝ᵥ (A *ᵥ (tailVec v).ofLp) =
    (tailVec v).ofLp ⬝ᵥ (A *ᵥ (tailVec u).ofLp)
  rw [dotProduct_mulVec, ← vecMul_transpose, hT, dotProduct_comm]

private lemma contDiff_baseAlphaSq (A : Matrix (Fin m) (Fin m) ℝ) :
    ContDiff ℝ ∞ (baseAlphaSq A) := by
  rw [funext (baseAlphaSq_eq_fiberQuadBilin A)]
  exact (fiberQuadBilin A).isBoundedBilinearMap.contDiff.comp (contDiff_id.prodMk contDiff_id)

private lemma fderiv_baseAlphaSq {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    (y u : EuclideanSpace ℝ (Fin (m + 1))) :
    fderiv ℝ (baseAlphaSq A) y u = 2 * ((tailVec u).ofLp ⬝ᵥ (A *ᵥ (tailVec y).ofLp)) := by
  rw [funext (baseAlphaSq_eq_fiberQuadBilin A)]
  have h1 := (fiberQuadBilin A).isBoundedBilinearMap.hasFDerivAt (y, y)
  have h2 := HasFDerivAt.comp
    (g := fun p : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)) ↦
      fiberQuadBilin A p.1 p.2)
    (f := fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ (z, z))
    y h1 ((hasFDerivAt_id y).prodMk (hasFDerivAt_id y))
  have h3 := DFunLike.congr_fun h2.fderiv u
  simp only [IsBoundedBilinearMap.deriv_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    fiberQuadBilin_symm hA y u] at h3
  exact h3.trans (by
    change fiberQuadBilin A u y + fiberQuadBilin A u y =
      2 * ((tailVec u).ofLp ⬝ᵥ (A *ᵥ (tailVec y).ofLp))
    dsimp [fiberQuadBilin]; ring)

private lemma fderiv2_baseAlphaSq {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    (y u v : EuclideanSpace ℝ (Fin (m + 1))) :
    fderiv ℝ (fderiv ℝ (baseAlphaSq A)) y u v =
      2 * ((tailVec u).ofLp ⬝ᵥ (A *ᵥ (tailVec v).ofLp)) := by
  have heq : fderiv ℝ (baseAlphaSq A) = (2 : ℝ) • ⇑(fiberQuadBilin A) := by
    ext z w
    rw [fderiv_baseAlphaSq hA z w]
    change 2 * ((tailVec w).ofLp ⬝ᵥ (A *ᵥ (tailVec z).ofLp)) = 2 * fiberQuadBilin A z w
    congr 1
    exact fiberQuadBilin_symm hA w z
  rw [heq]
  change fderiv ℝ ((2 : ℝ) • ⇑(fiberQuadBilin A)) y u v = _
  rw [(((fiberQuadBilin A).hasFDerivAt (x := y)).const_smul (2 : ℝ)).fderiv]
  simp only [smul_apply, smul_eq_mul]
  rfl

private lemma fderiv2_halfSq_warpedFinslerOfW
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {w ws wss : ℝ → ℝ → ℝ} {x y : EuclideanSpace ℝ (Fin (m + 1))}
    (hA : (Abar (tailVec x)).PosDef) (hy : tailVec y ≠ 0)
    (hw_nonneg : ∀ᶠ s' in 𝓝 (warpedRatio Abar x y), 0 ≤ w (x 0) s')
    (hws : ∀ᶠ s' in 𝓝 (warpedRatio Abar x y), HasDerivAt (w (x 0)) (ws (x 0) s') s')
    (hwss : HasDerivAt (ws (x 0)) (wss (x 0) (warpedRatio Abar x y)) (warpedRatio Abar x y))
    (u v : EuclideanSpace ℝ (Fin (m + 1))) :
    fundamentalTensor (warpedFinslerOfW Abar w x) y u v =
      (1 / 2 : ℝ) * (w (x 0) (warpedRatio Abar x y) *
        fderiv ℝ (fderiv ℝ (baseAlphaSq (Abar (tailVec x)))) y u v +
      ws (x 0) (warpedRatio Abar x y) *
        (fderiv ℝ (baseAlphaSq (Abar (tailVec x))) y u *
           fderiv ℝ (fun z ↦ warpedRatio Abar x z) y v +
         fderiv ℝ (baseAlphaSq (Abar (tailVec x))) y v *
           fderiv ℝ (fun z ↦ warpedRatio Abar x z) y u) +
      baseAlphaSq (Abar (tailVec x)) y * wss (x 0) (warpedRatio Abar x y) *
        fderiv ℝ (fun z ↦ warpedRatio Abar x z) y u *
        fderiv ℝ (fun z ↦ warpedRatio Abar x z) y v +
      baseAlphaSq (Abar (tailVec x)) y * ws (x 0) (warpedRatio Abar x y) *
        fderiv ℝ (fderiv ℝ (fun z ↦ warpedRatio Abar x z)) y u v) := by
  let S : Set (EuclideanSpace ℝ (Fin (m + 1))) := {z | tailVec z ≠ 0}
  have hS : IsOpen S := tailVecCLM.continuous.isOpen_preimage _ isOpen_compl_singleton
  let q : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := baseAlphaSq (Abar (tailVec x))
  let sr : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦ warpedRatio Abar x z
  have hq_cd : ContDiffAt ℝ 2 q y := ((contDiff_baseAlphaSq _).contDiffAt).of_le (by simp)
  have hs_cd : ContDiffAt ℝ 2 sr y :=
    ((contDiffOn_warpedRatio_vel hA).contDiffAt (hS.mem_nhds hy)).of_le (by simp)
  have hq_d1 : DifferentiableAt ℝ q y := hq_cd.differentiableAt (by simp)
  have hs_d1 : DifferentiableAt ℝ sr y := hs_cd.differentiableAt (by simp)
  have hq_d2 : DifferentiableAt ℝ (fderiv ℝ q) y :=
    (hq_cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hs_d2 : DifferentiableAt ℝ (fderiv ℝ sr) y :=
    (hs_cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hws_y : HasDerivAt (w (x 0)) (ws (x 0) (sr y)) (sr y) := hws.self_of_nhds
  have hws_d : DifferentiableAt ℝ (fun z ↦ ws (x 0) (sr z)) y :=
    hwss.differentiableAt.comp y hs_d1
  have hw_d : DifferentiableAt ℝ (fun z ↦ w (x 0) (sr z)) y :=
    hws_y.differentiableAt.comp y hs_d1
  have hhalf : halfSq (warpedFinslerOfW Abar w x) =ᶠ[𝓝 y]
      fun z ↦ ((1 / 2 : ℝ) * q z) * w (x 0) (sr z) := by
    filter_upwards [hS.mem_nhds hy, hs_d1.continuousAt.eventually hw_nonneg] with z hz_tail hwz
    rw [halfSq_warpedFinslerOfW hz_tail hwz, baseAlpha_apply,
      sq_riemannianNorm hA.posSemidef (tailVec z)]
    change (1 / 2 : ℝ) * q z * w (x 0) (sr z) = _
    ring
  have heq : fderiv ℝ (halfSq (warpedFinslerOfW Abar w x)) =ᶠ[𝓝 y]
      fun z ↦ ((1 / 2 : ℝ) * w (x 0) (sr z)) • fderiv ℝ q z +
        ((1 / 2 : ℝ) * (q z * ws (x 0) (sr z))) • fderiv ℝ sr z := by
    filter_upwards [hS.mem_nhds hy, (hs_d1.continuousAt.eventually hw_nonneg).eventually_nhds,
      hs_d1.continuousAt.eventually hws] with z hz hwz_nhds hwsz
    have hsz : DifferentiableAt ℝ sr z :=
      ((contDiffOn_warpedRatio_vel hA).contDiffAt (hS.mem_nhds hz)).differentiableAt (by simp)
    have hqz : DifferentiableAt ℝ q z :=
      ((contDiff_baseAlphaSq _).differentiable (by simp)) z
    have hcomp := hwsz.comp_hasFDerivAt z hsz.hasFDerivAt
    have hhalfz : halfSq (warpedFinslerOfW Abar w x) =ᶠ[𝓝 z]
        fun z' ↦ ((1 / 2 : ℝ) * q z') * w (x 0) (sr z') := by
      filter_upwards [hS.mem_nhds hz, hwz_nhds] with z' hz' hwz'
      rw [halfSq_warpedFinslerOfW hz' hwz', baseAlpha_apply,
        sq_riemannianNorm hA.posSemidef (tailVec z')]
      change (1 / 2 : ℝ) * q z' * w (x 0) (sr z') = _
      ring
    ext a
    have h1 := DFunLike.congr_fun ((hqz.hasFDerivAt.const_mul (1 / 2 : ℝ)).mul hcomp).fderiv a
    rw [hhalfz.fderiv_eq]
    change fderiv ℝ ((fun z' ↦ (1 / 2 : ℝ) * q z') * (w (x 0) ∘ sr)) z a = _
    rw [h1]
    simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply]
    ring
  have hd1 := (hw_d.hasFDerivAt.const_mul (1 / 2 : ℝ)).smul hq_d2.hasFDerivAt
  have hd2 := ((hq_d1.hasFDerivAt.mul hws_d.hasFDerivAt).const_mul (1 / 2 : ℝ)).smul
    hs_d2.hasFDerivAt
  have hsum := hd1.add hd2
  have hws_fd : fderiv ℝ (fun z ↦ ws (x 0) (sr z)) y = wss (x 0) (sr y) • fderiv ℝ sr y :=
    (hwss.comp_hasFDerivAt y hs_d1.hasFDerivAt).fderiv
  have hw_fd : fderiv ℝ (fun z ↦ w (x 0) (sr z)) y = ws (x 0) (sr y) • fderiv ℝ sr y :=
    (hws_y.comp_hasFDerivAt y hs_d1.hasFDerivAt).fderiv
  rw [fundamentalTensor_apply, heq.fderiv_eq]
  change fderiv ℝ (((fun z ↦ (1 / 2 : ℝ) * w (x 0) (sr z)) • fderiv ℝ q) +
    ((fun z ↦ (1 / 2 : ℝ) * (q * fun z' ↦ ws (x 0) (sr z')) z) • fderiv ℝ sr)) y u v = _
  rw [hsum.fderiv]
  simp only [add_apply, smul_apply, Pi.mul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, hws_fd, hw_fd, q, sr]
  ring

/-- Radial entry `g_{11} = (1 / 2) w_{ss}` of the fundamental metric tensor (Section 2). -/
theorem fundamentalMatrix_warpedFinslerOfW_zero_zero
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {w ws wss : ℝ → ℝ → ℝ} {x y : EuclideanSpace ℝ (Fin (m + 1))}
    (hA : (Abar (tailVec x)).PosDef) (hy : tailVec y ≠ 0)
    (hw_nonneg : ∀ᶠ s' in 𝓝 (warpedRatio Abar x y), 0 ≤ w (x 0) s')
    (hws : ∀ᶠ s' in 𝓝 (warpedRatio Abar x y), HasDerivAt (w (x 0)) (ws (x 0) s') s')
    (hwss : HasDerivAt (ws (x 0)) (wss (x 0) (warpedRatio Abar x y)) (warpedRatio Abar x y)) :
    fundamentalMatrix (warpedFinslerOfW Abar w x) y 0 0 =
      (1 / 2 : ℝ) * wss (x 0) (warpedRatio Abar x y) := by
  have hα_pos : 0 < baseAlpha Abar (tailVec x) (tailVec y) := riemannianNorm_pos hA hy
  rw [fundamentalMatrix_apply, fderiv2_halfSq_warpedFinslerOfW hA hy hw_nonneg hws hwss,
    fderiv_baseAlphaSq hA, fderiv2_baseAlphaSq hA, fderiv_warpedRatio_single_zero hA hy,
    fderiv2_warpedRatio_single_zero_zero hA hy]
  have hq : baseAlphaSq (Abar (tailVec x)) y = (baseAlpha Abar (tailVec x) (tailVec y)) ^ 2 := by
    rw [baseAlpha_apply, sq_riemannianNorm hA.posSemidef (tailVec y)]; rfl
  rw [hq]
  simp only [EuclideanSpace.single, tailVec_single_zero, WithLp.ofLp_zero, zero_dotProduct,
    mul_zero, zero_mul, add_zero]
  field_simp [hα_pos.ne']; ring

/-- Mixed radial-fiber entry `g_{1, j+1} = (1 / 2) χ_s (v_{j+1} / ᾱ)` (Section 2). -/
theorem fundamentalMatrix_warpedFinslerOfW_zero_succ
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {w ws wss : ℝ → ℝ → ℝ} {x y : EuclideanSpace ℝ (Fin (m + 1))}
    (hA : (Abar (tailVec x)).PosDef) (hy : tailVec y ≠ 0)
    (hw_nonneg : ∀ᶠ s' in 𝓝 (warpedRatio Abar x y), 0 ≤ w (x 0) s')
    (hws : ∀ᶠ s' in 𝓝 (warpedRatio Abar x y), HasDerivAt (w (x 0)) (ws (x 0) s') s')
    (hwss : HasDerivAt (ws (x 0)) (wss (x 0) (warpedRatio Abar x y)) (warpedRatio Abar x y))
    (j : Fin m) :
    fundamentalMatrix (warpedFinslerOfW Abar w x) y 0 j.succ =
      (1 / 2 : ℝ) * warpedChiS ws wss (x 0) (warpedRatio Abar x y) *
        ((Abar (tailVec x) *ᵥ (tailVec y).ofLp) j / baseAlpha Abar (tailVec x) (tailVec y)) := by
  have hα_pos : 0 < baseAlpha Abar (tailVec x) (tailVec y) := riemannianNorm_pos hA hy
  rw [fundamentalMatrix_apply, fderiv2_halfSq_warpedFinslerOfW hA hy hw_nonneg hws hwss,
    fderiv_baseAlphaSq hA, fderiv_baseAlphaSq hA, fderiv2_baseAlphaSq hA,
    fderiv_warpedRatio_single_zero hA hy, fderiv_warpedRatio_single_succ hA hy j,
    fderiv2_warpedRatio_single_zero_succ hA hy j]
  have hq : baseAlphaSq (Abar (tailVec x)) y = (baseAlpha Abar (tailVec x) (tailVec y)) ^ 2 := by
    rw [baseAlpha_apply, sq_riemannianNorm hA.posSemidef (tailVec y)]; rfl
  rw [hq, warpedChiS_def]
  simp [EuclideanSpace.single, dotProduct]
  field_simp [hα_pos.ne']; ring

/-- Mixed fiber-radial entry `g_{i+1, 1} = (1 / 2) χ_s (v_{i+1} / ᾱ)` (Section 2). -/
theorem fundamentalMatrix_warpedFinslerOfW_succ_zero
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {w ws wss : ℝ → ℝ → ℝ} {x y : EuclideanSpace ℝ (Fin (m + 1))}
    (hA : (Abar (tailVec x)).PosDef) (hy : tailVec y ≠ 0)
    (hw_nonneg : ∀ᶠ s' in 𝓝 (warpedRatio Abar x y), 0 ≤ w (x 0) s')
    (hws : ∀ᶠ s' in 𝓝 (warpedRatio Abar x y), HasDerivAt (w (x 0)) (ws (x 0) s') s')
    (hwss : HasDerivAt (ws (x 0)) (wss (x 0) (warpedRatio Abar x y)) (warpedRatio Abar x y))
    (i : Fin m) :
    fundamentalMatrix (warpedFinslerOfW Abar w x) y i.succ 0 =
      (1 / 2 : ℝ) * warpedChiS ws wss (x 0) (warpedRatio Abar x y) *
        ((Abar (tailVec x) *ᵥ (tailVec y).ofLp) i / baseAlpha Abar (tailVec x) (tailVec y)) := by
  have hα_pos : 0 < baseAlpha Abar (tailVec x) (tailVec y) := riemannianNorm_pos hA hy
  rw [fundamentalMatrix_apply, fderiv2_halfSq_warpedFinslerOfW hA hy hw_nonneg hws hwss,
    fderiv_baseAlphaSq hA, fderiv_baseAlphaSq hA, fderiv2_baseAlphaSq hA,
    fderiv_warpedRatio_single_zero hA hy, fderiv_warpedRatio_single_succ hA hy i,
    fderiv2_warpedRatio_symm hA hy, fderiv2_warpedRatio_single_zero_succ hA hy i]
  have hq : baseAlphaSq (Abar (tailVec x)) y = (baseAlpha Abar (tailVec x) (tailVec y)) ^ 2 := by
    rw [baseAlpha_apply, sq_riemannianNorm hA.posSemidef (tailVec y)]; rfl
  rw [hq, warpedChiS_def]
  simp [EuclideanSpace.single, dotProduct]
  field_simp [hα_pos.ne']; ring

/-- Fiber block entry `g_{i+1, j+1} = (1 / 2) χ Ā_{ij} - (1 / 2) s χ_s (v_{i+1} v_{j+1} / ᾱ²)`
(Section 2). -/
theorem fundamentalMatrix_warpedFinslerOfW_succ_succ
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {w ws wss : ℝ → ℝ → ℝ} {x y : EuclideanSpace ℝ (Fin (m + 1))}
    (hA : (Abar (tailVec x)).PosDef) (hy : tailVec y ≠ 0)
    (hw_nonneg : ∀ᶠ s' in 𝓝 (warpedRatio Abar x y), 0 ≤ w (x 0) s')
    (hws : ∀ᶠ s' in 𝓝 (warpedRatio Abar x y), HasDerivAt (w (x 0)) (ws (x 0) s') s')
    (hwss : HasDerivAt (ws (x 0)) (wss (x 0) (warpedRatio Abar x y)) (warpedRatio Abar x y))
    (i j : Fin m) :
    fundamentalMatrix (warpedFinslerOfW Abar w x) y i.succ j.succ =
      (1 / 2 : ℝ) * warpedChi w ws (x 0) (warpedRatio Abar x y) * Abar (tailVec x) i j -
        (1 / 2 : ℝ) * warpedRatio Abar x y * warpedChiS ws wss (x 0) (warpedRatio Abar x y) *
          (((Abar (tailVec x) *ᵥ (tailVec y).ofLp) i / baseAlpha Abar (tailVec x) (tailVec y)) *
           ((Abar (tailVec x) *ᵥ (tailVec y).ofLp) j /
             baseAlpha Abar (tailVec x) (tailVec y))) := by
  have hα_pos : 0 < baseAlpha Abar (tailVec x) (tailVec y) := riemannianNorm_pos hA hy
  rw [fundamentalMatrix_apply, fderiv2_halfSq_warpedFinslerOfW hA hy hw_nonneg hws hwss,
    fderiv_baseAlphaSq hA, fderiv_baseAlphaSq hA, fderiv2_baseAlphaSq hA,
    fderiv_warpedRatio_single_succ hA hy i, fderiv_warpedRatio_single_succ hA hy j,
    fderiv2_warpedRatio_single_succ_succ hA hy i j]
  have hq : baseAlphaSq (Abar (tailVec x)) y = (baseAlpha Abar (tailVec x) (tailVec y)) ^ 2 := by
    rw [baseAlpha_apply, sq_riemannianNorm hA.posSemidef (tailVec y)]; rfl
  rw [hq, warpedChi_def, warpedChiS_def]
  set α := baseAlpha Abar (tailVec x) (tailVec y)
  simp [EuclideanSpace.single, dotProduct, mulVec]
  field_simp [hα_pos.ne']; ring

end FundamentalTensorWarped

/-! ### 3. Determinant of the Fundamental Metric Tensor (`\eqref{eqn18.5}`) -/

section FundamentalDet

variable {m : ℕ}

private def finOneSumEquiv (m : ℕ) : Fin 1 ⊕ Fin m ≃ Fin (m + 1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (Sum.inl 0) Sum.inr
  left_inv x := by cases x with | inl i => fin_cases i; rfl | inr j => rfl
  right_inv i := by refine Fin.cases ?_ ?_ i <;> simp

private lemma det_warped_block_template {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    {ybar : Fin m → ℝ} (hybar : ybar ≠ 0) (s w ws wss : ℝ) :
    let α : ℝ := Real.sqrt (ybar ⬝ᵥ (A *ᵥ ybar))
    let u : Fin m → ℝ := fun i ↦ (A *ᵥ ybar) i / α
    let χ : ℝ := 2 * w - s * ws
    let χs : ℝ := ws - s * wss
    let Λ : ℝ := 2 * w * wss - ws ^ 2
    (Matrix.fromBlocks
      (Matrix.of fun (_ _ : Fin 1) ↦ wss)
      (Matrix.of fun (_ : Fin 1) (j : Fin m) ↦ χs * u j)
      (Matrix.of fun (i : Fin m) (_ : Fin 1) ↦ χs * u i)
      (Matrix.of fun (i j : Fin m) ↦ χ * A i j - s * χs * (u i * u j))).det =
      χ ^ (m - 1) * Λ * A.det := by
  intro α u χ χs Λ
  have hquad_pos : 0 < ybar ⬝ᵥ (A *ᵥ ybar) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_pos hybar
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hquad_pos
  have hα_sq : α ^ 2 = ybar ⬝ᵥ (A *ᵥ ybar) := Real.sq_sqrt hquad_pos.le
  have hu_dot : ∑ j : Fin m, ybar j * u j = α := by
    have h1 : ∑ j : Fin m, ybar j * ((A *ᵥ ybar) j / α) =
        (ybar ⬝ᵥ (A *ᵥ ybar)) / α := by
      simp only [dotProduct, Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    change ∑ j : Fin m, ybar j * ((A *ᵥ ybar) j / α) = α
    rw [h1, ← hα_sq, sq, mul_div_cancel_right₀ _ hα_pos.ne']
  have hAT : Aᵀ = A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  let M0 := Matrix.fromBlocks
    (Matrix.of fun (_ _ : Fin 1) ↦ wss)
    (Matrix.of fun (_ : Fin 1) (j : Fin m) ↦ χs * u j)
    (Matrix.of fun (i : Fin m) (_ : Fin 1) ↦ χs * u i)
    (Matrix.of fun (i j : Fin m) ↦ χ * A i j - s * χs * (u i * u j))
  let R : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ :=
    Matrix.fromBlocks 1 (Matrix.of fun (_ : Fin 1) (j : Fin m) ↦ s * u j) 0 1
  have hR_det : R.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
  let M1 := Matrix.fromBlocks
    (Matrix.of fun (_ _ : Fin 1) ↦ wss)
    (Matrix.of fun (_ : Fin 1) (j : Fin m) ↦ ws * u j)
    (Matrix.of fun (i : Fin m) (_ : Fin 1) ↦ χs * u i)
    (χ • A)
  have hM0R : M0 * R = M1 := by
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · ext i j; simp
    · ext i j; simp [Matrix.mul_apply, χs]; ring
    · ext i j; simp
    · ext i j; simp [Matrix.mul_apply]; ring
  have hM0_det : M0.det = M1.det := by
    calc M0.det = M0.det * R.det := by rw [hR_det, mul_one]
      _ = (M0 * R).det := (Matrix.det_mul M0 R).symm
      _ = M1.det := by rw [hM0R]
  rw [hM0_det]
  by_cases hχ : χ = 0
  · have hm_ne : m ≠ 0 := fun hm0 ↦ hybar (funext fun i ↦ Fin.elim0 (hm0 ▸ i))
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hm_ne)) with rfl | hm2
    · -- `m = 1`
      have hM1_eq : M1 = Matrix.reindex (finSumFinEquiv (m := 1) (n := 1)).symm
          (finSumFinEquiv (m := 1) (n := 1)).symm
          (Matrix.of ![![wss, ws * u 0], ![χs * u 0, 0]]) := by
        ext a b
        rcases a with a | a <;> rcases b with b | b <;>
          fin_cases a <;> fin_cases b <;> simp [M1, hχ, finSumFinEquiv]
      rw [hM1_eq, Matrix.det_reindex_self, Matrix.det_fin_two, hχ]
      have hu0_sq : u 0 ^ 2 = A 0 0 := by
        have hq0 : ybar ⬝ᵥ (A *ᵥ ybar) = ybar 0 * (A 0 0 * ybar 0) := by
          simp [dotProduct, mulVec]
        have hy0 : ybar 0 ≠ 0 := fun h0 ↦ hybar (funext fun i ↦ by fin_cases i; exact h0)
        have hA0 : A 0 0 ≠ 0 := fun h0 ↦ by
          rw [h0, zero_mul, mul_zero] at hq0; linarith
        change ((A *ᵥ ybar) 0 / α) ^ 2 = A 0 0
        rw [div_pow, hα_sq, hq0]
        simp only [mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
          Finset.sum_singleton]
        field_simp [hy0, hA0]
      have hw_rel : 2 * w = s * ws := sub_eq_zero.mp hχ
      have hΛ_eq : Λ = -(ws * χs) := by
        dsimp [Λ, χs]
        linear_combination wss * hw_rel
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
        Matrix.cons_val_one, Nat.sub_self, pow_zero, one_mul, mul_zero, zero_sub]
      calc -(ws * u 0 * (χs * u 0)) = -(ws * χs) * u 0 ^ 2 := by ring
        _ = Λ * A 0 0 := by rw [hΛ_eq, hu0_sq]
        _ = Λ * (Matrix.of ![![A 0 0]]).det := by simp
        _ = Λ * A.det := by congr 1
    · -- `m ≥ 2`, `χ = 0`
      have hm1 : 1 ≤ m - 1 := by omega
      rw [hχ, zero_pow (by omega), zero_mul, zero_mul]
      by_cases hu0 : ∀ j : Fin m, u j = 0
      · refine Matrix.det_eq_zero_of_column_eq_zero (Sum.inr ⟨0, by omega⟩) fun a ↦ ?_
        rcases a with a | a <;> simp [M1, hχ, hu0]
      · push Not at hu0
        obtain ⟨j₁, hj₁⟩ := hu0
        let j₂ : Fin m := ⟨if j₁.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
        have hj12 : (Sum.inr j₂ : Fin 1 ⊕ Fin m) ≠ Sum.inr j₁ := by
          intro h
          have hval := congrArg Fin.val (Sum.inr.inj h)
          dsimp [j₂] at hval
          split_ifs at hval with h0 <;> omega
        let c := -(u j₂ / u j₁)
        rw [← Matrix.det_updateCol_add_smul_self M1 hj12 c]
        refine Matrix.det_eq_zero_of_column_eq_zero (Sum.inr j₂) fun a ↦ ?_
        rcases a with a | a
        · simp only [Matrix.updateCol_self, smul_eq_mul, M1, Matrix.fromBlocks_apply₁₂,
            Matrix.of_apply, c]
          field_simp [hj₁]; ring
        · simp [M1, hχ]
  · -- `χ ≠ 0`
    let z : Fin m → ℝ := fun j ↦ ybar j / α
    let L : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ :=
      Matrix.fromBlocks 1 (Matrix.of fun (_ : Fin 1) (j : Fin m) ↦ -(ws / χ) * z j) 0 1
    have hL_det : L.det = 1 := by
      rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
    have h_dot1 : ∑ k : Fin m, -(ws / χ) * z k * (χs * u k) = -(ws * χs / χ) := by
      have hterm : ∀ k : Fin m, -(ws / χ) * z k * (χs * u k) =
          -(ws * χs / χ) * (ybar k * u k) / α := fun k ↦ by dsimp [z]; ring
      simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum, hu_dot]
      field_simp [hχ, hα_pos.ne']
    have h_dot2 : ∀ j : Fin m, ∑ k : Fin m, -(ws / χ) * z k * (χ * A k j) = -(ws * u j) := by
      intro j
      have hterm : ∀ k : Fin m, -(ws / χ) * z k * (χ * A k j) =
          -(ws / α) * (ybar k * A j k) := fun k ↦ by
        have hAkj : A k j = A j k := congrFun (congrFun hAT j) k
        dsimp [z]; rw [hAkj]; field_simp [hχ, hα_pos.ne']
      simp_rw [hterm, ← Finset.mul_sum]
      have hmulv : ∑ k : Fin m, ybar k * A j k = (A *ᵥ ybar) j := by
        simp [mulVec, dotProduct, mul_comm]
      rw [hmulv]
      dsimp [u]
      field_simp [hα_pos.ne']
    let M2 := Matrix.fromBlocks
      (Matrix.of fun (_ _ : Fin 1) ↦ Λ / χ)
      (0 : Matrix (Fin 1) (Fin m) ℝ)
      (Matrix.of fun (i : Fin m) (_ : Fin 1) ↦ χs * u i)
      (χ • A)
    have hLM1 : L * M1 = M2 := by
      rw [Matrix.fromBlocks_multiply]
      congr 1
      · ext i j
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_mul, Matrix.of_apply]
        rw [h_dot1]
        have hχ' : 2 * w - ws * s ≠ 0 := by rwa [mul_comm ws s]
        dsimp [Λ, χ, χs]
        field_simp [hχ']
        ring
      · ext i j
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_mul, Matrix.smul_apply,
          smul_eq_mul, Matrix.of_apply, Matrix.zero_apply]
        rw [h_dot2 j]
        ring
      · ext i j; simp
      · ext i j; simp
    have hM1_det : M1.det = M2.det := by
      calc M1.det = L.det * M1.det := by rw [hL_det, one_mul]
        _ = (L * M1).det := (Matrix.det_mul L M1).symm
        _ = M2.det := by rw [hLM1]
    rw [hM1_det]
    dsimp [M2]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Fintype.card_fin]
    have h1x1 : (Matrix.of fun (_ _ : Fin 1) ↦ Λ / χ).det = Λ / χ := by
      simp [Matrix.det_unique]
    rw [h1x1]
    have hm_ne : m ≠ 0 := fun hm0 ↦ hybar (funext fun i ↦ Fin.elim0 (hm0 ▸ i))
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ']
    field_simp [hχ]

/-- Determinant of the fundamental metric tensor `det(g_{ij})` of `F = ᾱ √(w(r, s))`
(Section 2, line 95, with exact `2^{-(m+1)}` prefactor). -/
theorem det_fundamentalMatrix_warpedFinslerOfW
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {w ws wss : ℝ → ℝ → ℝ} {x y : EuclideanSpace ℝ (Fin (m + 1))}
    (hA : (Abar (tailVec x)).PosDef) (hy : tailVec y ≠ 0)
    (hw_nonneg : ∀ᶠ s' in 𝓝 (warpedRatio Abar x y), 0 ≤ w (x 0) s')
    (hws : ∀ᶠ s' in 𝓝 (warpedRatio Abar x y), HasDerivAt (w (x 0)) (ws (x 0) s') s')
    (hwss : HasDerivAt (ws (x 0)) (wss (x 0) (warpedRatio Abar x y)) (warpedRatio Abar x y)) :
    (fundamentalMatrix (warpedFinslerOfW Abar w x) y).det =
      (1 / 2 ^ (m + 1) : ℝ) *
        (warpedChi w ws (x 0) (warpedRatio Abar x y)) ^ (m - 1) *
        warpedLambda w ws wss (x 0) (warpedRatio Abar x y) *
        (Abar (tailVec x)).det := by
  have hybar : (tailVec y).ofLp ≠ 0 := fun h0 ↦ hy (WithLp.ofLp_injective 2 h0)
  let s := warpedRatio Abar x y
  let χ := warpedChi w ws (x 0) s
  let χs := warpedChiS ws wss (x 0) s
  let Λ := warpedLambda w ws wss (x 0) s
  let α := Real.sqrt ((tailVec y).ofLp ⬝ᵥ (Abar (tailVec x) *ᵥ (tailVec y).ofLp))
  let u : Fin m → ℝ := fun i ↦ (Abar (tailVec x) *ᵥ (tailVec y).ofLp) i / α
  have hα_eq : baseAlpha Abar (tailVec x) (tailVec y) = α := by
    rw [baseAlpha_apply, riemannianNorm_apply]
  have hreidx : Matrix.reindex (finOneSumEquiv m).symm (finOneSumEquiv m).symm
      (fundamentalMatrix (warpedFinslerOfW Abar w x) y) =
      (1 / 2 : ℝ) • Matrix.fromBlocks
        (Matrix.of fun (_ _ : Fin 1) ↦ wss (x 0) s)
        (Matrix.of fun (_ : Fin 1) (j : Fin m) ↦ χs * u j)
        (Matrix.of fun (i : Fin m) (_ : Fin 1) ↦ χs * u i)
        (Matrix.of fun (i j : Fin m) ↦ χ * Abar (tailVec x) i j - s * χs * (u i * u j)) := by
    ext a b
    rcases a with a | a <;> rcases b with b | b
    · fin_cases a; fin_cases b
      change fundamentalMatrix (warpedFinslerOfW Abar w x) y 0 0 = (1 / 2 : ℝ) * wss (x 0) s
      exact fundamentalMatrix_warpedFinslerOfW_zero_zero hA hy hw_nonneg hws hwss
    · fin_cases a
      change fundamentalMatrix (warpedFinslerOfW Abar w x) y 0 b.succ = (1 / 2 : ℝ) * (χs * u b)
      rw [fundamentalMatrix_warpedFinslerOfW_zero_succ hA hy hw_nonneg hws hwss b, hα_eq]
      dsimp [χs, s, u]; ring
    · fin_cases b
      change fundamentalMatrix (warpedFinslerOfW Abar w x) y a.succ 0 = (1 / 2 : ℝ) * (χs * u a)
      rw [fundamentalMatrix_warpedFinslerOfW_succ_zero hA hy hw_nonneg hws hwss a, hα_eq]
      dsimp [χs, s, u]; ring
    · change fundamentalMatrix (warpedFinslerOfW Abar w x) y a.succ b.succ =
        (1 / 2 : ℝ) * (χ * Abar (tailVec x) a b - s * χs * (u a * u b))
      rw [fundamentalMatrix_warpedFinslerOfW_succ_succ hA hy hw_nonneg hws hwss a b, hα_eq]
      dsimp [χ, χs, s, u]; ring
  rw [← Matrix.det_reindex_self (finOneSumEquiv m).symm
      (fundamentalMatrix (warpedFinslerOfW Abar w x) y),
    hreidx, Matrix.det_smul, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    Nat.add_comm 1 m]
  dsimp [u, α, χ, χs, s]
  simp only [warpedChi_def, warpedChiS_def]
  rw [det_warped_block_template hA hybar (warpedRatio Abar x y)
    (w (x 0) (warpedRatio Abar x y)) (ws (x 0) (warpedRatio Abar x y))
    (wss (x 0) (warpedRatio Abar x y))]
  simp [warpedLambda_def]
  ring

/-- Determinant of the fundamental metric tensor in `φ`-form (`\eqref{eqn18.5}`):
`det(g_{ij}) = φ^{m + 2} φ_{ss} (φ - s φ_s)^{m - 1} det(Ā)` (`n = m + 1`). -/
theorem det_fundamentalMatrix_warpedFinslerOfPhi
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {phi phis phiss : ℝ → ℝ → ℝ} {x y : EuclideanSpace ℝ (Fin (m + 1))}
    (hA : (Abar (tailVec x)).PosDef) (hy : tailVec y ≠ 0)
    (hphi_nonneg : ∀ s', 0 ≤ phi (x 0) s')
    (hphis : ∀ᶠ s' in 𝓝 (warpedRatio Abar x y), HasDerivAt (phi (x 0)) (phis (x 0) s') s')
    (hphiss : HasDerivAt (phis (x 0)) (phiss (x 0) (warpedRatio Abar x y))
      (warpedRatio Abar x y)) :
    (fundamentalMatrix (warpedFinslerOfPhi Abar phi x) y).det =
      (phi (x 0) (warpedRatio Abar x y)) ^ (m + 2) *
        phiss (x 0) (warpedRatio Abar x y) *
        (phi (x 0) (warpedRatio Abar x y) -
          warpedRatio Abar x y * phis (x 0) (warpedRatio Abar x y)) ^ (m - 1) *
        (Abar (tailVec x)).det := by
  have hm_ne : m ≠ 0 := fun hm0 ↦ hy (WithLp.ofLp_injective 2 (funext fun i ↦ Fin.elim0 (hm0 ▸ i)))
  have hm : 1 ≤ m := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hm_ne)
  let w : ℝ → ℝ → ℝ := fun r' s' ↦ (phi r' s') ^ 2
  let ws : ℝ → ℝ → ℝ := fun r' s' ↦ 2 * phi r' s' * phis r' s'
  let wss : ℝ → ℝ → ℝ := fun r' s' ↦ 2 * (phis r' s') ^ 2 + 2 * phi r' s' * phiss r' s'
  have hF_eq : warpedFinslerOfPhi Abar phi x = warpedFinslerOfW Abar w x := by
    ext z
    simp only [warpedFinslerOfW_eq_warpedFinslerOfPhi, warpedFinslerOfPhi_def]
    dsimp [w]
    simp_rw [Real.sqrt_sq (hphi_nonneg _)]
  have hws_deriv : ∀ᶠ s' in 𝓝 (warpedRatio Abar x y), HasDerivAt (w (x 0)) (ws (x 0) s') s' := by
    filter_upwards [hphis] with s' hs'
    have h1 := hs'.pow 2
    refine h1.congr_deriv ?_
    dsimp [ws]; ring
  have hwss_deriv : HasDerivAt (ws (x 0)) (wss (x 0) (warpedRatio Abar x y))
      (warpedRatio Abar x y) := by
    have h1 := (hphis.self_of_nhds.const_mul 2).mul hphiss
    refine h1.congr_deriv ?_
    dsimp [wss]; ring
  rw [hF_eq, det_fundamentalMatrix_warpedFinslerOfW hA hy
    (Filter.Eventually.of_forall fun s' ↦ sq_nonneg _) hws_deriv hwss_deriv]
  dsimp [w, ws, wss]
  congr 1
  exact det_prefactor_sq hm phi phis phiss (x 0) (warpedRatio Abar x y)

end FundamentalDet

end Papers.arxiv_2011_12045
