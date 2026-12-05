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

public import Papers.arxiv_2011_12045.SprayCoefficients
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Spray Divergence, Mean Berwald Curvature, and Isotropic $E$-Curvature PDE

Coordinate divergence `sprayDiv` of the geodesic spray (`\eqref{eqn15}`), the block components
`E_{11}`, `E_{1j} = E_{j1}`, and `E_{ij}` of the mean Berwald curvature tensor
(Proposition 3.2, `\eqref{eqn13}`–`\eqref{eqn14}`), the vertical Hessian of `F = ᾱ φ(r, s)`
(`\eqref{eqn19}`–`(256)`), and the PDE characterization of isotropic $E$-curvature
(Theorem 3.1, `\eqref{eqn18.1}`).

## Main declarations

- **Spray divergence**: `warpedSprayDivProfile`, `warpedSprayDivProfile_def`,
  `warpedSprayDivProfileS`, `warpedSprayDivProfileS_def`, `warpedSprayDivProfileSS`,
  `warpedSprayDivProfileSS_def`, `warpedSprayDivProfile_sub_mul_S`,
  `hasDerivAt_warpedSprayDivProfile`, `hasDerivAt_warpedSprayDivProfileS`,
  `sprayDiv_warpedFinslerOfW`.
- **Mean Berwald curvature (Proposition 3.2)**:
  `meanBerwaldCurvature_warpedFinslerOfW_zero_zero`,
  `meanBerwaldCurvature_warpedFinslerOfW_zero_succ`,
  `meanBerwaldCurvature_warpedFinslerOfW_succ_zero`,
  `meanBerwaldCurvature_warpedFinslerOfW_succ_succ`.
- **Vertical Hessian & isotropic $E$-curvature (Theorem 3.1)**:
  `fderiv2_warpedFinslerOfPhi_zero_zero`, `fderiv2_warpedFinslerOfPhi_zero_succ`,
  `fderiv2_warpedFinslerOfPhi_succ_zero`, `fderiv2_warpedFinslerOfPhi_succ_succ`,
  `warpedIsotropicECurvaturePDE`, `warpedIsotropicECurvaturePDE_def`,
  `isIsotropicECurvatureOn_warpedFinslerOfPhi_of_pde`,
  `warpedIsotropicECurvaturePDE_of_isIsotropicECurvatureOn`,
  `isIsotropicECurvatureOn_warpedFinslerOfPhi_iff`.

## Source correspondence

- `main.tex` (`arXiv:2011.12045`):
  - Equations `\eqref{eqn14.0}`–`\eqref{eqn15}` (lines 188–201): `warpedSprayDivProfile`,
    `sprayDiv_warpedFinslerOfW`.
  - Proposition 3.2, `\eqref{eqn13}`–`\eqref{eqn14}` (lines 174–184):
    `meanBerwaldCurvature_warpedFinslerOfW_zero_zero`,
    `meanBerwaldCurvature_warpedFinslerOfW_zero_succ`,
    `meanBerwaldCurvature_warpedFinslerOfW_succ_zero`,
    `meanBerwaldCurvature_warpedFinslerOfW_succ_succ`.
  - Equations `\eqref{eqn19}`–`(256)` (lines 245–256):
    `fderiv2_warpedFinslerOfPhi_zero_zero`, `fderiv2_warpedFinslerOfPhi_zero_succ`,
    `fderiv2_warpedFinslerOfPhi_succ_zero`, `fderiv2_warpedFinslerOfPhi_succ_succ`.
  - Theorem 3.1, `\eqref{eqn18.1}` (lines 229–235): `warpedIsotropicECurvaturePDE`,
    `isIsotropicECurvatureOn_warpedFinslerOfPhi_of_pde`,
    `warpedIsotropicECurvaturePDE_of_isIsotropicECurvatureOn`,
    `isIsotropicECurvatureOn_warpedFinslerOfPhi_iff`.

## Formalization notes

- In `\eqref{eqn15}` (line 200 of `main.tex`), `∑ ∂G^m/∂v^m` is stated as `ᾱ [Φ_s + n Ψ]`;
  because `∑_{j=2}^n s_{v^j} v^j = -s` rather than `0`, the exact spray divergence adds
  `sprayDiv(F̄)` and has profile `Q = Φ_s + (m + 1) Ψ - s Ψ_s` (`n = m + 1`).
- In Proposition 3.2 (`\eqref{eqn13}`–`\eqref{eqn14}`, lines 178–182), `E_{1j}` omits the factor
  `1 / 2` and has denominator `ᾱ` instead of `ᾱ²`, `E_{ij}` omits `1 / 2` and prints `φ_s`
  for `Φ_s`, and `Q = Φ_s + (m + 1) Ψ - s Ψ_s` replaces `Φ_s + n Ψ`.
- In Theorem 3.1 (`\eqref{eqn18.1}`, lines 232–234), the exact isotropic $E$-curvature PDE is
  `Q - s Q_s = κ (φ - s φ_s)` with `κ = ((m + 2) / 2) c(x)` (including `κ = 0`, where both
  curvatures vanish).
  See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Set Matrix FinslerGeometry
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Operator

namespace Papers.arxiv_2011_12045

/-! ### 1. Spray Divergence Profile and Formula (`\eqref{eqn14.0}`–`\eqref{eqn15}`) -/

section SprayDivWarped

variable {m : ℕ}

private lemma contDiffOn_baseAlpha_vel' {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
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

private lemma contDiffOn_warpedRatio_vel'
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hA : (Abar (tailVec x)).PosDef) :
    ContDiffOn ℝ ∞ (fun z ↦ warpedRatio Abar x z)
      {z : EuclideanSpace ℝ (Fin (m + 1)) | tailVec z ≠ 0} := by
  have h0 : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ z 0)
      {z : EuclideanSpace ℝ (Fin (m + 1)) | tailVec z ≠ 0} :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).contDiff.contDiffOn
  refine h0.div (contDiffOn_baseAlpha_vel' hA) fun z hz ↦ ?_
  exact (riemannianNorm_pos hA hz).ne'

private lemma sprayDiv_eq_of_sprayCoeff_eventuallyEq
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {Ubar : Set (EuclideanSpace ℝ (Fin m))} (hUbar : IsOpen Ubar)
    (hA_cd : ContDiffOn ℝ ∞ Abar Ubar)
    {w ws wss wr wrs : ℝ → ℝ → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hF : IsSmoothFinslerMetricOn F U)
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ U)
    (hxbar : tailVec x ∈ Ubar) (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef) (hy : tailVec y ≠ 0)
    {Phis Psis : ℝ → ℝ → ℝ}
    (hPhis : HasDerivAt (warpedPhi w ws wss wr wrs (x 0))
      (Phis (x 0) (warpedRatio Abar x y)) (warpedRatio Abar x y))
    (hPsis : HasDerivAt (warpedPsi w ws wss wr wrs (x 0))
      (Psis (x 0) (warpedRatio Abar x y)) (warpedRatio Abar x y))
    (h0_eq : (fun z ↦ sprayCoeff F x z 0) =ᶠ[𝓝 y]
      fun z ↦ warpedPhi w ws wss wr wrs (x 0) (warpedRatio Abar x z) *
        (baseAlpha Abar (tailVec x) (tailVec z)) ^ 2)
    (hk_eq : ∀ k : Fin m, (fun z ↦ sprayCoeff F x z k.succ) =ᶠ[𝓝 y]
      fun z ↦ sprayCoeff (fun xbar ybar ↦ baseAlpha Abar xbar ybar) (tailVec x) (tailVec z) k +
        (warpedPsi w ws wss wr wrs (x 0) (warpedRatio Abar x z) *
          baseAlpha Abar (tailVec x) (tailVec z)) * z k.succ) :
    sprayDiv F x y =
      sprayDiv (fun xbar ybar ↦ baseAlpha Abar xbar ybar) (tailVec x) (tailVec y) +
        baseAlpha Abar (tailVec x) (tailVec y) *
          warpedSprayDivProfile m Phis (warpedPsi w ws wss wr wrs) Psis
            (x 0) (warpedRatio Abar x y) := by
  let Fbar : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ :=
    fun xbar ybar ↦ baseAlpha Abar xbar ybar
  let Ψ := warpedPsi w ws wss wr wrs
  let α : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦ baseAlpha Abar (tailVec x) (tailVec z)
  let sr : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦ warpedRatio Abar x z
  have hAx : (Abar (tailVec x)).PosDef := hA _ hxbar
  have hα_pos : 0 < α y := riemannianNorm_pos hAx hy
  have hy_ne : y ≠ 0 := fun h0 ↦ hy (by
    have h0' : tailVecCLM y = 0 := by rw [h0, map_zero]
    exact h0')
  let S : Set (EuclideanSpace ℝ (Fin (m + 1))) := {z | tailVec z ≠ 0}
  have hS : IsOpen S := tailVecCLM.continuous.isOpen_preimage _ isOpen_compl_singleton
  have hα_d : DifferentiableAt ℝ α y :=
    ((contDiffOn_baseAlpha_vel' hAx).contDiffAt (hS.mem_nhds hy)).differentiableAt (by simp)
  have hsr_d : DifferentiableAt ℝ sr y :=
    ((contDiffOn_warpedRatio_vel' hAx).contDiffAt (hS.mem_nhds hy)).differentiableAt (by simp)
  have hG_diff : DifferentiableAt ℝ (sprayCoeff F x) y :=
    ((hF.contDiffOn_sprayCoeff hU hx).contDiffAt
      (isOpen_compl_singleton.mem_nhds hy_ne)).differentiableAt (by simp)
  have hFbar_smooth : IsSmoothFinslerMetricOn Fbar Ubar :=
    isSmoothFinslerMetricOn_riemannianMetric hA_cd hA
  have hGbar_diff : DifferentiableAt ℝ (sprayCoeff Fbar (tailVec x)) (tailVec y) :=
    ((hFbar_smooth.contDiffOn_sprayCoeff hUbar hxbar).contDiffAt
      (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)
  have hcoord_fd : ∀ (i : Fin (m + 1)) (v : EuclideanSpace ℝ (Fin (m + 1))),
      nonlinearConn F x y v i = fderiv ℝ (fun z ↦ sprayCoeff F x z i) y v := fun i v ↦ by
    have hc := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y hG_diff.hasFDerivAt).fderiv
    change fderiv ℝ (fun z ↦ (sprayCoeff F x z).ofLp i) y = _ at hc
    rw [nonlinearConn_apply, DFunLike.congr_fun hc v]; rfl
  have h0_term : nonlinearConn F x y (EuclideanSpace.single 0 1) 0 = α y * Phis (x 0) (sr y) := by
    rw [hcoord_fd, h0_eq.fderiv_eq]
    have hcomp := (hPhis.comp_hasFDerivAt y hsr_d.hasFDerivAt).mul (hα_d.hasFDerivAt.pow 2)
    have hval := DFunLike.congr_fun hcomp.fderiv (EuclideanSpace.single 0 1)
    change fderiv ℝ (fun z ↦ warpedPhi w ws wss wr wrs (x 0) (sr z) * (α z) ^ 2) y
      (EuclideanSpace.single 0 1) = _ at hval
    rw [hval]
    simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one, fderiv_warpedRatio_single_zero hAx hy,
      fderiv_baseAlpha_single_zero, mul_zero, Function.comp_apply, α, sr]
    field_simp [hα_pos.ne']; ring
  have hk_term : ∀ k : Fin m,
      nonlinearConn F x y (EuclideanSpace.single k.succ 1) k.succ =
      nonlinearConn Fbar (tailVec x) (tailVec y) (EuclideanSpace.single k 1) k +
        (Psis (x 0) (sr y) * fderiv ℝ sr y (EuclideanSpace.single k.succ 1) * α y +
          Ψ (x 0) (sr y) * fderiv ℝ α y (EuclideanSpace.single k.succ 1)) * y k.succ +
        Ψ (x 0) (sr y) * α y := fun k ↦ by
    rw [hcoord_fd, (hk_eq k).fderiv_eq]
    have hbar_comp := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp (tailVec y)
      hGbar_diff.hasFDerivAt).comp y tailVecCLM.hasFDerivAt
    have hpsi_comp := (hPsis.comp_hasFDerivAt y hsr_d.hasFDerivAt).mul hα_d.hasFDerivAt
    have hprod := hpsi_comp.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) k.succ).hasFDerivAt (x := y))
    have hval := DFunLike.congr_fun (hbar_comp.add hprod).fderiv (EuclideanSpace.single k.succ 1)
    change fderiv ℝ (fun z ↦ sprayCoeff Fbar (tailVec x) (tailVec z) k +
      (Ψ (x 0) (sr z) * α z) * z k.succ) y (EuclideanSpace.single k.succ 1) = _ at hval
    rw [hval]
    simp only [add_apply, smul_apply, Pi.mul_apply, ContinuousLinearMap.comp_apply,
      tailVecCLM_apply, tailVec_single_succ, PiLp.proj_apply, EuclideanSpace.single,
      PiLp.single_apply, ↓reduceIte, mul_one, smul_eq_mul, Function.comp_apply,
      nonlinearConn_apply]
    dsimp [Ψ, sr]; ring
  rw [sprayDiv_apply, Fin.sum_univ_succ, h0_term, Finset.sum_congr rfl fun k _ ↦ hk_term k]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hsum_s : ∑ k : Fin m,
      (Psis (x 0) (sr y) * fderiv ℝ sr y (EuclideanSpace.single k.succ 1) * α y +
        Ψ (x 0) (sr y) * fderiv ℝ α y (EuclideanSpace.single k.succ 1)) * y k.succ =
      Psis (x 0) (sr y) * α y * (-sr y) + Ψ (x 0) (sr y) * α y := by
    have hsplit : ∀ k : Fin m,
        (Psis (x 0) (sr y) * fderiv ℝ sr y (EuclideanSpace.single k.succ 1) * α y +
          Ψ (x 0) (sr y) * fderiv ℝ α y (EuclideanSpace.single k.succ 1)) * y k.succ =
        (Psis (x 0) (sr y) * α y) *
          (fderiv ℝ sr y (EuclideanSpace.single k.succ 1) * y k.succ) +
        (Ψ (x 0) (sr y) / α y) *
          ((Abar (tailVec x) *ᵥ (tailVec y).ofLp) k * (tailVec y) k) := fun k ↦ by
      rw [fderiv_baseAlpha_single_succ hAx hy k]
      dsimp [α]; field_simp [hα_pos.ne']
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := sum_succ_fderiv_warpedRatio_mul_coord hAx hy
    have h2 : ∑ k : Fin m, (Abar (tailVec x) *ᵥ (tailVec y).ofLp) k * (tailVec y) k =
        (α y) ^ 2 := by
      change (Abar (tailVec x) *ᵥ (tailVec y).ofLp) ⬝ᵥ (tailVec y).ofLp = (α y) ^ 2
      rw [dotProduct_comm, ← sq_riemannianNorm hAx.posSemidef (tailVec y)]; rfl
    rw [h1, h2]; dsimp [sr]; field_simp [hα_pos.ne']
  rw [hsum_s, ← sprayDiv_apply, warpedSprayDivProfile_def]; ring

/-- **Spray Divergence of a Warped Product Metric (`\eqref{eqn15}`).**
For `F = ᾱ √(w(r, s))` on `M = I × M̄` (`n = m + 1`),
`sprayDiv F x y = sprayDiv F̄ x̄ ȳ + ᾱ(x̄, ȳ) (Φ_s(x₀, s) + (m + 1) Ψ(x₀, s) - s Ψ_s(x₀, s))`. -/
theorem sprayDiv_warpedFinslerOfW
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {Ubar : Set (EuclideanSpace ℝ (Fin m))} (hUbar : IsOpen Ubar)
    (hA_cd : ContDiffOn ℝ ∞ Abar Ubar)
    {w ws wss wr wrs : ℝ → ℝ → ℝ} {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) Wdom)
    (hw_nonneg : ∀ p ∈ Wdom, 0 ≤ w p.1 p.2)
    (hws : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    (hwss : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ ws p.1 s') (wss p.1 p.2) p.2)
    (hwr : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ w r' p.2) (wr p.1 p.2) p.1)
    (hwrs : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ ws r' p.2) (wrs p.1 p.2) p.1)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn (warpedFinslerOfW Abar w) U)
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ U)
    (hxbar : tailVec x ∈ Ubar) (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef) (hy : tailVec y ≠ 0)
    (hxW : (x 0, warpedRatio Abar x y) ∈ Wdom)
    (hΛ : ∀ p ∈ Wdom, warpedLambda w ws wss p.1 p.2 ≠ 0)
    {Phis Psis : ℝ → ℝ → ℝ}
    (hPhis : HasDerivAt (warpedPhi w ws wss wr wrs (x 0))
      (Phis (x 0) (warpedRatio Abar x y)) (warpedRatio Abar x y))
    (hPsis : HasDerivAt (warpedPsi w ws wss wr wrs (x 0))
      (Psis (x 0) (warpedRatio Abar x y)) (warpedRatio Abar x y)) :
    sprayDiv (warpedFinslerOfW Abar w) x y =
      sprayDiv (fun xbar ybar ↦ baseAlpha Abar xbar ybar) (tailVec x) (tailVec y) +
        baseAlpha Abar (tailVec x) (tailVec y) *
          warpedSprayDivProfile m Phis (warpedPsi w ws wss wr wrs) Psis
            (x 0) (warpedRatio Abar x y) := by
  let S : Set (EuclideanSpace ℝ (Fin (m + 1))) := {z | tailVec z ≠ 0}
  have hS : IsOpen S := tailVecCLM.continuous.isOpen_preimage _ isOpen_compl_singleton
  have hsr_d : DifferentiableAt ℝ (fun z ↦ warpedRatio Abar x z) y :=
    ((contDiffOn_warpedRatio_vel' (hA _ hxbar)).contDiffAt
      (hS.mem_nhds hy)).differentiableAt (by simp)
  have hW_nhds : ∀ᶠ z in 𝓝 y, (x 0, warpedRatio Abar x z) ∈ Wdom :=
    (continuousAt_const.prodMk hsr_d.continuousAt).preimage_mem_nhds (hWdom.mem_nhds hxW)
  refine sprayDiv_eq_of_sprayCoeff_eventuallyEq hUbar hA_cd hU hF hx hxbar hA hy hPhis hPsis ?_ ?_
  · filter_upwards [hS.mem_nhds hy, hW_nhds] with z hz hzW
    exact sprayCoeff_warpedFinslerOfW_zero hUbar (hA_cd.of_le (by simp)) hWdom hw_cd hw_nonneg
      hws hwss hwr hwrs hxbar hA hz hzW (hF.2 x hx) (hΛ _ hzW)
  · intro k
    filter_upwards [hS.mem_nhds hy, hW_nhds] with z hz hzW
    exact sprayCoeff_warpedFinslerOfW_succ hUbar (hA_cd.of_le (by simp)) hWdom hw_cd hw_nonneg
      hws hwss hwr hwrs hxbar hA hz hzW (hF.2 x hx) (hΛ _ hzW) k

/-- **Spray Divergence of `F = ᾱ φ(r, s)` off the vertical axis (`tailVec y ≠ 0`).** -/
theorem sprayDiv_warpedFinslerOfPhi
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {Ubar : Set (EuclideanSpace ℝ (Fin m))} (hUbar : IsOpen Ubar)
    (hA_cd : ContDiffOn ℝ ∞ Abar Ubar)
    {phi : ℝ → ℝ → ℝ}
    {w ws wss wr wrs : ℝ → ℝ → ℝ} {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) Wdom)
    (hphi_pos : ∀ p ∈ Wdom, 0 < phi p.1 p.2)
    (hw_eq : ∀ p ∈ Wdom, w p.1 p.2 = (phi p.1 p.2) ^ 2)
    (hws : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    (hwss : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ ws p.1 s') (wss p.1 p.2) p.2)
    (hwr : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ w r' p.2) (wr p.1 p.2) p.1)
    (hwrs : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ ws r' p.2) (wrs p.1 p.2) p.1)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn (warpedFinslerOfPhi Abar phi) U)
    (hxW_all : ∀ x ∈ U, ∀ y : EuclideanSpace ℝ (Fin (m + 1)),
      tailVec y ≠ 0 → (x 0, warpedRatio Abar x y) ∈ Wdom)
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ U)
    (hxbar : tailVec x ∈ Ubar) (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef) (hy : tailVec y ≠ 0)
    (hΛ : ∀ p ∈ Wdom, warpedLambda w ws wss p.1 p.2 ≠ 0)
    {Phis Psis : ℝ → ℝ → ℝ}
    (hPhis : HasDerivAt (warpedPhi w ws wss wr wrs (x 0))
      (Phis (x 0) (warpedRatio Abar x y)) (warpedRatio Abar x y))
    (hPsis : HasDerivAt (warpedPsi w ws wss wr wrs (x 0))
      (Psis (x 0) (warpedRatio Abar x y)) (warpedRatio Abar x y)) :
    sprayDiv (warpedFinslerOfPhi Abar phi) x y =
      sprayDiv (fun xbar ybar ↦ baseAlpha Abar xbar ybar) (tailVec x) (tailVec y) +
        baseAlpha Abar (tailVec x) (tailVec y) *
          warpedSprayDivProfile m Phis (warpedPsi w ws wss wr wrs) Psis
            (x 0) (warpedRatio Abar x y) := by
  let S : Set (EuclideanSpace ℝ (Fin (m + 1))) := {z | tailVec z ≠ 0}
  have hS : IsOpen S := tailVecCLM.continuous.isOpen_preimage _ isOpen_compl_singleton
  refine sprayDiv_eq_of_sprayCoeff_eventuallyEq hUbar hA_cd hU hF hx hxbar hA hy hPhis hPsis ?_ ?_
  · filter_upwards [hS.mem_nhds hy] with z hz
    have hzW := hxW_all x hx z hz
    rw [sprayCoeff_warpedFinslerOfPhi_eq hUbar (hA_cd.of_le (by simp)) hWdom hw_cd hphi_pos
      hw_eq hws hwss hwr hwrs hU hF hxW_all hx hxbar hA hz (hΛ _ hzW), joinVec_apply_zero]
  · intro k
    filter_upwards [hS.mem_nhds hy] with z hz
    have hzW := hxW_all x hx z hz
    rw [sprayCoeff_warpedFinslerOfPhi_eq hUbar (hA_cd.of_le (by simp)) hWdom hw_cd hphi_pos
      hw_eq hws hwss hwr hwrs hU hF hxW_all hx hxbar hA hz (hΛ _ hzW),
      joinVec_apply_succ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tailVec_apply]

end SprayDivWarped

/-! ### 2. Mean Berwald Curvature Components (Proposition 3.2, `\eqref{eqn13}`–`\eqref{eqn14}`) -/

section MeanBerwaldWarped

variable {m : ℕ}

private lemma fderiv2_sprayDiv_eq_of_eventuallyEq
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {w ws wss wr wrs : ℝ → ℝ → ℝ} {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hF : IsSmoothFinslerMetricOn F U)
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ U)
    (hAx : (Abar (tailVec x)).PosDef) (hy : tailVec y ≠ 0)
    (hxW : (x 0, warpedRatio Abar x y) ∈ Wdom)
    {Phis Phiss Psis Psiss : ℝ → ℝ → ℝ}
    (hPhiss : ∀ p ∈ Wdom, HasDerivAt (Phis p.1) (Phiss p.1 p.2) p.2)
    (hPsis : ∀ p ∈ Wdom, HasDerivAt (warpedPsi w ws wss wr wrs p.1) (Psis p.1 p.2) p.2)
    (hPsiss : ∀ p ∈ Wdom, HasDerivAt (Psis p.1) (Psiss p.1 p.2) p.2)
    (heq : sprayDiv F x =ᶠ[𝓝 y] fun z ↦
      (fderiv ℝ (fun zbar ↦ Real.log (Real.sqrt (Abar zbar).det)) (tailVec x)).comp tailVecCLM z +
        baseAlpha Abar (tailVec x) (tailVec z) *
          warpedSprayDivProfile m Phis (warpedPsi w ws wss wr wrs) Psis
            (x 0) (warpedRatio Abar x z))
    (u v : EuclideanSpace ℝ (Fin (m + 1))) :
    let Q := warpedSprayDivProfile m Phis (warpedPsi w ws wss wr wrs) Psis
    meanBerwaldCurvature F x y u v =
      (1 / 2 : ℝ) *
        fderiv ℝ (fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec x) (tailVec z) *
          Q (x 0) (warpedRatio Abar x z))) y u v := by
  intro Q
  have hy_ne : y ≠ 0 := fun h0 ↦ hy (by
    have h0' : tailVecCLM y = 0 := by rw [h0, map_zero]
    exact h0')
  let S : Set (EuclideanSpace ℝ (Fin (m + 1))) := {z | tailVec z ≠ 0}
  have hS : IsOpen S := tailVecCLM.continuous.isOpen_preimage _ isOpen_compl_singleton
  have hsr_d : DifferentiableAt ℝ (fun z ↦ warpedRatio Abar x z) y :=
    ((contDiffOn_warpedRatio_vel' hAx).contDiffAt (hS.mem_nhds hy)).differentiableAt (by simp)
  have hW_nhds : ∀ᶠ z in 𝓝 y, (x 0, warpedRatio Abar x z) ∈ Wdom :=
    (continuousAt_const.prodMk hsr_d.continuousAt).preimage_mem_nhds (hWdom.mem_nhds hxW)
  let L : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
    (fderiv ℝ (fun zbar ↦ Real.log (Real.sqrt (Abar zbar).det)) (tailVec x)).comp tailVecCLM
  let g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun z ↦ baseAlpha Abar (tailVec x) (tailVec z) * Q (x 0) (warpedRatio Abar x z)
  have heq1 : fderiv ℝ (sprayDiv F x) =ᶠ[𝓝 y] fun z ↦ L + fderiv ℝ g z := by
    filter_upwards [heq.eventuallyEq_nhds, hS.mem_nhds hy, hW_nhds] with z hz hsz hzW
    have hαz : DifferentiableAt ℝ (fun w' ↦ baseAlpha Abar (tailVec x) (tailVec w')) z :=
      ((contDiffOn_baseAlpha_vel' hAx).contDiffAt (hS.mem_nhds hsz)).differentiableAt (by simp)
    have hsrz : DifferentiableAt ℝ (fun w' ↦ warpedRatio Abar x w') z :=
      ((contDiffOn_warpedRatio_vel' hAx).contDiffAt (hS.mem_nhds hsz)).differentiableAt (by simp)
    have hQz : HasDerivAt (Q (x 0))
        (warpedSprayDivProfileS m Phiss Psis Psiss (x 0) (warpedRatio Abar x z))
        (warpedRatio Abar x z) :=
      hasDerivAt_warpedSprayDivProfile m (hPhiss (x 0, _) hzW) (hPsis (x 0, _) hzW)
        (hPsiss (x 0, _) hzW)
    have hgd : DifferentiableAt ℝ g z := hαz.mul (hQz.differentiableAt.comp z hsrz)
    rw [hz.fderiv_eq]
    exact (L.hasFDerivAt.add hgd.hasFDerivAt).fderiv
  have hfd2 : fderiv ℝ (fderiv ℝ (sprayDiv F x)) y = fderiv ℝ (fderiv ℝ g) y := by
    rw [heq1.fderiv_eq]
    by_cases hg2 : DifferentiableAt ℝ (fderiv ℝ g) y
    · exact ((hasFDerivAt_const L y).add hg2.hasFDerivAt).fderiv.trans (zero_add _)
    · have hnd2 : ¬ DifferentiableAt ℝ (fun z ↦ L + fderiv ℝ g z) y := fun hsum ↦
        hg2 (by simpa using hsum.sub (differentiableAt_const L))
      rw [fderiv_zero_of_not_differentiableAt hnd2, fderiv_zero_of_not_differentiableAt hg2]
  rw [meanBerwaldCurvature_eq_half_fderiv2_sprayDiv hU hF hx hy_ne u v, hfd2]

private lemma fderiv2_sprayDiv_warpedFinslerOfW_eq
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {Ubar : Set (EuclideanSpace ℝ (Fin m))} (hUbar : IsOpen Ubar)
    (hA_cd : ContDiffOn ℝ ∞ Abar Ubar)
    {w ws wss wr wrs : ℝ → ℝ → ℝ} {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) Wdom)
    (hw_nonneg : ∀ p ∈ Wdom, 0 ≤ w p.1 p.2)
    (hws : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    (hwss : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ ws p.1 s') (wss p.1 p.2) p.2)
    (hwr : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ w r' p.2) (wr p.1 p.2) p.1)
    (hwrs : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ ws r' p.2) (wrs p.1 p.2) p.1)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn (warpedFinslerOfW Abar w) U)
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ U)
    (hxbar : tailVec x ∈ Ubar) (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef) (hy : tailVec y ≠ 0)
    (hxW : (x 0, warpedRatio Abar x y) ∈ Wdom)
    (hΛ : ∀ p ∈ Wdom, warpedLambda w ws wss p.1 p.2 ≠ 0)
    {Phis Phiss Psis Psiss : ℝ → ℝ → ℝ}
    (hPhis : ∀ p ∈ Wdom, HasDerivAt (warpedPhi w ws wss wr wrs p.1) (Phis p.1 p.2) p.2)
    (hPsis : ∀ p ∈ Wdom, HasDerivAt (warpedPsi w ws wss wr wrs p.1) (Psis p.1 p.2) p.2)
    (hPhiss : ∀ p ∈ Wdom, HasDerivAt (Phis p.1) (Phiss p.1 p.2) p.2)
    (hPsiss : ∀ p ∈ Wdom, HasDerivAt (Psis p.1) (Psiss p.1 p.2) p.2)
    (u v : EuclideanSpace ℝ (Fin (m + 1))) :
    let Q := warpedSprayDivProfile m Phis (warpedPsi w ws wss wr wrs) Psis
    meanBerwaldCurvature (warpedFinslerOfW Abar w) x y u v =
      (1 / 2 : ℝ) *
        fderiv ℝ (fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec x) (tailVec z) *
          Q (x 0) (warpedRatio Abar x z))) y u v := by
  have hAx : (Abar (tailVec x)).PosDef := hA _ hxbar
  let S : Set (EuclideanSpace ℝ (Fin (m + 1))) := {z | tailVec z ≠ 0}
  have hS : IsOpen S := tailVecCLM.continuous.isOpen_preimage _ isOpen_compl_singleton
  have hsr_d : DifferentiableAt ℝ (fun z ↦ warpedRatio Abar x z) y :=
    ((contDiffOn_warpedRatio_vel' hAx).contDiffAt (hS.mem_nhds hy)).differentiableAt (by simp)
  have hW_nhds : ∀ᶠ z in 𝓝 y, (x 0, warpedRatio Abar x z) ∈ Wdom :=
    (continuousAt_const.prodMk hsr_d.continuousAt).preimage_mem_nhds (hWdom.mem_nhds hxW)
  refine fderiv2_sprayDiv_eq_of_eventuallyEq hWdom hU hF hx hAx hy hxW hPhiss hPsis hPsiss ?_ u v
  filter_upwards [hS.mem_nhds hy, hW_nhds] with z hz hzW
  have hsd_bar : sprayDiv (fun xbar ybar ↦ baseAlpha Abar xbar ybar) (tailVec x) (tailVec z) =
      fderiv ℝ (fun zbar ↦ Real.log √(Abar zbar).det) (tailVec x) (tailVec z) :=
    sprayDiv_riemannianMetric hUbar hA_cd hA hxbar hz
  rw [sprayDiv_warpedFinslerOfW hUbar hA_cd hWdom hw_cd hw_nonneg hws hwss hwr hwrs hU hF
    hx hxbar hA hz hzW hΛ (hPhis _ hzW) (hPsis _ hzW), hsd_bar]; rfl

private lemma fderiv2_sprayDiv_warpedFinslerOfPhi_eq
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {Ubar : Set (EuclideanSpace ℝ (Fin m))} (hUbar : IsOpen Ubar)
    (hA_cd : ContDiffOn ℝ ∞ Abar Ubar)
    {phi : ℝ → ℝ → ℝ}
    {w ws wss wr wrs : ℝ → ℝ → ℝ} {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) Wdom)
    (hphi_pos : ∀ p ∈ Wdom, 0 < phi p.1 p.2)
    (hw_eq : ∀ p ∈ Wdom, w p.1 p.2 = (phi p.1 p.2) ^ 2)
    (hws : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    (hwss : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ ws p.1 s') (wss p.1 p.2) p.2)
    (hwr : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ w r' p.2) (wr p.1 p.2) p.1)
    (hwrs : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ ws r' p.2) (wrs p.1 p.2) p.1)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn (warpedFinslerOfPhi Abar phi) U)
    (hxW_all : ∀ x ∈ U, ∀ y : EuclideanSpace ℝ (Fin (m + 1)),
      tailVec y ≠ 0 → (x 0, warpedRatio Abar x y) ∈ Wdom)
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ U)
    (hxbar : tailVec x ∈ Ubar) (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef) (hy : tailVec y ≠ 0)
    (hΛ : ∀ p ∈ Wdom, warpedLambda w ws wss p.1 p.2 ≠ 0)
    {Phis Phiss Psis Psiss : ℝ → ℝ → ℝ}
    (hPhis : ∀ p ∈ Wdom, HasDerivAt (warpedPhi w ws wss wr wrs p.1) (Phis p.1 p.2) p.2)
    (hPsis : ∀ p ∈ Wdom, HasDerivAt (warpedPsi w ws wss wr wrs p.1) (Psis p.1 p.2) p.2)
    (hPhiss : ∀ p ∈ Wdom, HasDerivAt (Phis p.1) (Phiss p.1 p.2) p.2)
    (hPsiss : ∀ p ∈ Wdom, HasDerivAt (Psis p.1) (Psiss p.1 p.2) p.2)
    (u v : EuclideanSpace ℝ (Fin (m + 1))) :
    let Q := warpedSprayDivProfile m Phis (warpedPsi w ws wss wr wrs) Psis
    meanBerwaldCurvature (warpedFinslerOfPhi Abar phi) x y u v =
      (1 / 2 : ℝ) *
        fderiv ℝ (fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec x) (tailVec z) *
          Q (x 0) (warpedRatio Abar x z))) y u v := by
  have hAx : (Abar (tailVec x)).PosDef := hA _ hxbar
  let S : Set (EuclideanSpace ℝ (Fin (m + 1))) := {z | tailVec z ≠ 0}
  have hS : IsOpen S := tailVecCLM.continuous.isOpen_preimage _ isOpen_compl_singleton
  refine fderiv2_sprayDiv_eq_of_eventuallyEq hWdom hU hF hx hAx hy (hxW_all x hx y hy)
    hPhiss hPsis hPsiss ?_ u v
  filter_upwards [hS.mem_nhds hy] with z hz
  have hzW := hxW_all x hx z hz
  have hsd_bar : sprayDiv (fun xbar ybar ↦ baseAlpha Abar xbar ybar) (tailVec x) (tailVec z) =
      fderiv ℝ (fun zbar ↦ Real.log √(Abar zbar).det) (tailVec x) (tailVec z) :=
    sprayDiv_riemannianMetric hUbar hA_cd hA hxbar hz
  rw [sprayDiv_warpedFinslerOfPhi hUbar hA_cd hWdom hw_cd hphi_pos hw_eq hws hwss hwr hwrs
    hU hF hxW_all hx hxbar hA hz hΛ (hPhis _ hzW) (hPsis _ hzW), hsd_bar]; rfl

private lemma fderiv2_baseAlpha_mul_comp_warpedRatio_on
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hA : (Abar (tailVec x)).PosDef)
    (hy : tailVec y ≠ 0) {Ws : Set ℝ} (hWs : IsOpen Ws)
    (hs₀ : warpedRatio Abar x y ∈ Ws) {f fs fss : ℝ → ℝ}
    (hfs : ∀ s' ∈ Ws, HasDerivAt f (fs s') s')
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
    ((contDiffOn_baseAlpha_vel' hA).contDiffAt (hS.mem_nhds hy)).of_le (by simp)
  have hs_cd : ContDiffAt ℝ 2 sr y :=
    ((contDiffOn_warpedRatio_vel' hA).contDiffAt (hS.mem_nhds hy)).of_le (by simp)
  have hα_d1 : DifferentiableAt ℝ α y := hα_cd.differentiableAt (by simp)
  have hs_d1 : DifferentiableAt ℝ sr y := hs_cd.differentiableAt (by simp)
  have hα_d2 : DifferentiableAt ℝ (fderiv ℝ α) y :=
    (hα_cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hs_d2 : DifferentiableAt ℝ (fderiv ℝ sr) y :=
    (hs_cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hfs_d : DifferentiableAt ℝ (fun z ↦ fs (sr z)) y :=
    hfss.differentiableAt.comp y hs_d1
  have hf_d : DifferentiableAt ℝ (fun z ↦ f (sr z)) y :=
    (hfs (sr y) hs₀).differentiableAt.comp y hs_d1
  have hWs_nhds : ∀ᶠ z in 𝓝 y, sr z ∈ Ws :=
    hs_d1.continuousAt.preimage_mem_nhds (hWs.mem_nhds hs₀)
  have heq : fderiv ℝ (fun z ↦ α z * f (sr z)) =ᶠ[𝓝 y]
      fun z ↦ f (sr z) • fderiv ℝ α z + (α z * fs (sr z)) • fderiv ℝ sr z := by
    filter_upwards [hS.mem_nhds hy, hWs_nhds] with z hz hzW
    ext w
    rw [fderiv_baseAlpha_mul_comp_warpedRatio hA hz (hfs (sr z) hzW) w]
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
    ((hfs (sr y) hs₀).comp_hasFDerivAt y hs_d1.hasFDerivAt).fderiv
  simp only [add_apply, smul_apply, Pi.mul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, hfs_fd, hf_fd, α, sr]
  ring

private lemma fderiv2_warpedRatio_symm'
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hA : (Abar (tailVec x)).PosDef)
    (hy : tailVec y ≠ 0) (u v : EuclideanSpace ℝ (Fin (m + 1))) :
    fderiv ℝ (fderiv ℝ (fun z ↦ warpedRatio Abar x z)) y u v =
      fderiv ℝ (fderiv ℝ (fun z ↦ warpedRatio Abar x z)) y v u := by
  let S : Set (EuclideanSpace ℝ (Fin (m + 1))) := {z | tailVec z ≠ 0}
  have hS : IsOpen S := tailVecCLM.continuous.isOpen_preimage _ isOpen_compl_singleton
  have hcd : ContDiffAt ℝ 2 (fun z ↦ warpedRatio Abar x z) y :=
    ((contDiffOn_warpedRatio_vel' hA).contDiffAt (hS.mem_nhds hy)).of_le (by simp)
  exact (hcd.isSymmSndFDerivAt (n := 2) (by simp)).eq u v

private lemma fderiv2_baseAlpha_mul_comp_warpedRatio_on_zero_zero
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hA : (Abar (tailVec x)).PosDef)
    (hy : tailVec y ≠ 0) {Ws : Set ℝ} (hWs : IsOpen Ws)
    (hs₀ : warpedRatio Abar x y ∈ Ws) {f fs fss : ℝ → ℝ}
    (hfs : ∀ s' ∈ Ws, HasDerivAt f (fs s') s')
    (hfss : HasDerivAt fs (fss (warpedRatio Abar x y)) (warpedRatio Abar x y)) :
    fderiv ℝ (fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec x) (tailVec z) * f (warpedRatio Abar x z)))
      y (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) =
      fss (warpedRatio Abar x y) / baseAlpha Abar (tailVec x) (tailVec y) := by
  have hα_pos : 0 < baseAlpha Abar (tailVec x) (tailVec y) := riemannianNorm_pos hA hy
  rw [fderiv2_baseAlpha_mul_comp_warpedRatio_on hA hy hWs hs₀ hfs hfss,
    fderiv2_baseAlpha_single_zero hA hy, fderiv_baseAlpha_single_zero,
    fderiv_warpedRatio_single_zero hA hy, fderiv2_warpedRatio_single_zero_zero hA hy]
  field_simp [hα_pos.ne']; ring

private lemma fderiv2_baseAlpha_mul_comp_warpedRatio_on_zero_succ
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hA : (Abar (tailVec x)).PosDef)
    (hy : tailVec y ≠ 0) {Ws : Set ℝ} (hWs : IsOpen Ws)
    (hs₀ : warpedRatio Abar x y ∈ Ws) {f fs fss : ℝ → ℝ}
    (hfs : ∀ s' ∈ Ws, HasDerivAt f (fs s') s')
    (hfss : HasDerivAt fs (fss (warpedRatio Abar x y)) (warpedRatio Abar x y)) (j : Fin m) :
    fderiv ℝ (fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec x) (tailVec z) * f (warpedRatio Abar x z)))
      y (EuclideanSpace.single 0 1) (EuclideanSpace.single j.succ 1) =
      -(warpedRatio Abar x y * fss (warpedRatio Abar x y) *
          (Abar (tailVec x) *ᵥ (tailVec y).ofLp) j) /
        (baseAlpha Abar (tailVec x) (tailVec y)) ^ 2 := by
  have hα_pos : 0 < baseAlpha Abar (tailVec x) (tailVec y) := riemannianNorm_pos hA hy
  rw [fderiv2_baseAlpha_mul_comp_warpedRatio_on hA hy hWs hs₀ hfs hfss,
    fderiv2_baseAlpha_single_zero hA hy, fderiv_baseAlpha_single_zero,
    fderiv_baseAlpha_single_succ hA hy j, fderiv_warpedRatio_single_zero hA hy,
    fderiv_warpedRatio_single_succ hA hy j, fderiv2_warpedRatio_single_zero_succ hA hy j]
  field_simp [hα_pos.ne']; ring

private lemma fderiv2_baseAlpha_mul_comp_warpedRatio_on_succ_zero
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hA : (Abar (tailVec x)).PosDef)
    (hy : tailVec y ≠ 0) {Ws : Set ℝ} (hWs : IsOpen Ws)
    (hs₀ : warpedRatio Abar x y ∈ Ws) {f fs fss : ℝ → ℝ}
    (hfs : ∀ s' ∈ Ws, HasDerivAt f (fs s') s')
    (hfss : HasDerivAt fs (fss (warpedRatio Abar x y)) (warpedRatio Abar x y)) (j : Fin m) :
    fderiv ℝ (fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec x) (tailVec z) * f (warpedRatio Abar x z)))
      y (EuclideanSpace.single j.succ 1) (EuclideanSpace.single 0 1) =
      -(warpedRatio Abar x y * fss (warpedRatio Abar x y) *
          (Abar (tailVec x) *ᵥ (tailVec y).ofLp) j) /
        (baseAlpha Abar (tailVec x) (tailVec y)) ^ 2 := by
  let S : Set (EuclideanSpace ℝ (Fin (m + 1))) := {z | tailVec z ≠ 0}
  have hS : IsOpen S := tailVecCLM.continuous.isOpen_preimage _ isOpen_compl_singleton
  have hα_cd : ContDiffAt ℝ 2 (fun z ↦ baseAlpha Abar (tailVec x) (tailVec z)) y :=
    ((contDiffOn_baseAlpha_vel' hA).contDiffAt (hS.mem_nhds hy)).of_le (by simp)
  have hsymm_α : fderiv ℝ (fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec x) (tailVec z))) y
      (EuclideanSpace.single j.succ 1) (EuclideanSpace.single 0 1) =
      fderiv ℝ (fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec x) (tailVec z))) y
        (EuclideanSpace.single 0 1) (EuclideanSpace.single j.succ 1) :=
    (hα_cd.isSymmSndFDerivAt (n := 2) (by simp)).eq _ _
  have hα_pos : 0 < baseAlpha Abar (tailVec x) (tailVec y) := riemannianNorm_pos hA hy
  rw [fderiv2_baseAlpha_mul_comp_warpedRatio_on hA hy hWs hs₀ hfs hfss, hsymm_α,
    fderiv2_baseAlpha_single_zero hA hy, fderiv_baseAlpha_single_zero,
    fderiv_baseAlpha_single_succ hA hy j, fderiv_warpedRatio_single_zero hA hy,
    fderiv_warpedRatio_single_succ hA hy j, fderiv2_warpedRatio_symm' hA hy,
    fderiv2_warpedRatio_single_zero_succ hA hy j]
  field_simp [hα_pos.ne']; ring

private lemma fderiv2_baseAlpha_mul_comp_warpedRatio_on_succ_succ
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hA : (Abar (tailVec x)).PosDef)
    (hy : tailVec y ≠ 0) {Ws : Set ℝ} (hWs : IsOpen Ws)
    (hs₀ : warpedRatio Abar x y ∈ Ws) {f fs fss : ℝ → ℝ}
    (hfs : ∀ s' ∈ Ws, HasDerivAt f (fs s') s')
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
  rw [fderiv2_baseAlpha_mul_comp_warpedRatio_on hA hy hWs hs₀ hfs hfss,
    fderiv2_baseAlpha_single_succ_succ hA hy i j, fderiv_baseAlpha_single_succ hA hy i,
    fderiv_baseAlpha_single_succ hA hy j, fderiv_warpedRatio_single_succ hA hy i,
    fderiv_warpedRatio_single_succ hA hy j, fderiv2_warpedRatio_single_succ_succ hA hy i j]
  field_simp [hα_pos.ne']; ring

private lemma isOpen_and_hasDerivAt_warpedSprayDivProfile_slice
    {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    {w ws wss wr wrs Phis Phiss Psis Psiss : ℝ → ℝ → ℝ}
    (hPsis : ∀ p ∈ Wdom, HasDerivAt (warpedPsi w ws wss wr wrs p.1) (Psis p.1 p.2) p.2)
    (hPhiss : ∀ p ∈ Wdom, HasDerivAt (Phis p.1) (Phiss p.1 p.2) p.2)
    (hPsiss : ∀ p ∈ Wdom, HasDerivAt (Psis p.1) (Psiss p.1 p.2) p.2) (r : ℝ) :
    IsOpen {s' | (r, s') ∈ Wdom} ∧
      ∀ s' ∈ {s' | (r, s') ∈ Wdom},
        HasDerivAt (warpedSprayDivProfile m Phis (warpedPsi w ws wss wr wrs) Psis r)
          (warpedSprayDivProfileS m Phiss Psis Psiss r s') s' :=
  ⟨(continuous_const.prodMk continuous_id).isOpen_preimage Wdom hWdom,
   fun s' hs' ↦ hasDerivAt_warpedSprayDivProfile m (hPhiss (r, s') hs')
     (hPsis (r, s') hs') (hPsiss (r, s') hs')⟩

/-- **Proposition 3.2 (radial component `E_{11}`).**
For `F = ᾱ √(w(r, s))` on `M = I × M̄` (`n = m + 1`),
`E_{11}(x, y) = Q_{ss}(x₀, s) / (2 ᾱ(x̄, ȳ))` where `Q = Φ_s + (m + 1) Ψ - s Ψ_s`. -/
theorem meanBerwaldCurvature_warpedFinslerOfW_zero_zero
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {Ubar : Set (EuclideanSpace ℝ (Fin m))} (hUbar : IsOpen Ubar)
    (hA_cd : ContDiffOn ℝ ∞ Abar Ubar)
    {w ws wss wr wrs : ℝ → ℝ → ℝ} {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) Wdom)
    (hw_nonneg : ∀ p ∈ Wdom, 0 ≤ w p.1 p.2)
    (hws : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    (hwss : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ ws p.1 s') (wss p.1 p.2) p.2)
    (hwr : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ w r' p.2) (wr p.1 p.2) p.1)
    (hwrs : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ ws r' p.2) (wrs p.1 p.2) p.1)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn (warpedFinslerOfW Abar w) U)
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ U)
    (hxbar : tailVec x ∈ Ubar) (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef) (hy : tailVec y ≠ 0)
    (hxW : (x 0, warpedRatio Abar x y) ∈ Wdom)
    (hΛ : ∀ p ∈ Wdom, warpedLambda w ws wss p.1 p.2 ≠ 0)
    {Phis Phiss Phisss Psis Psiss Psisss : ℝ → ℝ → ℝ}
    (hPhis : ∀ p ∈ Wdom, HasDerivAt (warpedPhi w ws wss wr wrs p.1) (Phis p.1 p.2) p.2)
    (hPsis : ∀ p ∈ Wdom, HasDerivAt (warpedPsi w ws wss wr wrs p.1) (Psis p.1 p.2) p.2)
    (hPhiss : ∀ p ∈ Wdom, HasDerivAt (Phis p.1) (Phiss p.1 p.2) p.2)
    (hPsiss : ∀ p ∈ Wdom, HasDerivAt (Psis p.1) (Psiss p.1 p.2) p.2)
    (hPhisss : HasDerivAt (Phiss (x 0)) (Phisss (x 0) (warpedRatio Abar x y))
      (warpedRatio Abar x y))
    (hPsisss : HasDerivAt (Psiss (x 0)) (Psisss (x 0) (warpedRatio Abar x y))
      (warpedRatio Abar x y)) :
    meanBerwaldCurvature (warpedFinslerOfW Abar w) x y
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) =
      warpedSprayDivProfileSS m Phisss Psiss Psisss (x 0) (warpedRatio Abar x y) /
        (2 * baseAlpha Abar (tailVec x) (tailVec y)) := by
  obtain ⟨hWs, hQ⟩ := isOpen_and_hasDerivAt_warpedSprayDivProfile_slice
    hWdom hPsis hPhiss hPsiss (x 0)
  rw [fderiv2_sprayDiv_warpedFinslerOfW_eq hUbar hA_cd hWdom hw_cd hw_nonneg hws hwss hwr hwrs
      hU hF hx hxbar hA hy hxW hΛ hPhis hPsis hPhiss hPsiss,
    fderiv2_baseAlpha_mul_comp_warpedRatio_on_zero_zero (hA _ hxbar) hy hWs hxW hQ
      (hasDerivAt_warpedSprayDivProfileS m hPhisss (hPsiss (x 0, _) hxW) hPsisss)]
  ring

/-- **Proposition 3.2 (mixed component `E_{1, j+1}`).** -/
theorem meanBerwaldCurvature_warpedFinslerOfW_zero_succ
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {Ubar : Set (EuclideanSpace ℝ (Fin m))} (hUbar : IsOpen Ubar)
    (hA_cd : ContDiffOn ℝ ∞ Abar Ubar)
    {w ws wss wr wrs : ℝ → ℝ → ℝ} {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) Wdom)
    (hw_nonneg : ∀ p ∈ Wdom, 0 ≤ w p.1 p.2)
    (hws : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    (hwss : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ ws p.1 s') (wss p.1 p.2) p.2)
    (hwr : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ w r' p.2) (wr p.1 p.2) p.1)
    (hwrs : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ ws r' p.2) (wrs p.1 p.2) p.1)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn (warpedFinslerOfW Abar w) U)
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ U)
    (hxbar : tailVec x ∈ Ubar) (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef) (hy : tailVec y ≠ 0)
    (hxW : (x 0, warpedRatio Abar x y) ∈ Wdom)
    (hΛ : ∀ p ∈ Wdom, warpedLambda w ws wss p.1 p.2 ≠ 0)
    {Phis Phiss Phisss Psis Psiss Psisss : ℝ → ℝ → ℝ}
    (hPhis : ∀ p ∈ Wdom, HasDerivAt (warpedPhi w ws wss wr wrs p.1) (Phis p.1 p.2) p.2)
    (hPsis : ∀ p ∈ Wdom, HasDerivAt (warpedPsi w ws wss wr wrs p.1) (Psis p.1 p.2) p.2)
    (hPhiss : ∀ p ∈ Wdom, HasDerivAt (Phis p.1) (Phiss p.1 p.2) p.2)
    (hPsiss : ∀ p ∈ Wdom, HasDerivAt (Psis p.1) (Psiss p.1 p.2) p.2)
    (hPhisss : HasDerivAt (Phiss (x 0)) (Phisss (x 0) (warpedRatio Abar x y))
      (warpedRatio Abar x y))
    (hPsisss : HasDerivAt (Psiss (x 0)) (Psisss (x 0) (warpedRatio Abar x y))
      (warpedRatio Abar x y)) (j : Fin m) :
    meanBerwaldCurvature (warpedFinslerOfW Abar w) x y
        (EuclideanSpace.single 0 1) (EuclideanSpace.single j.succ 1) =
      -(warpedRatio Abar x y *
          warpedSprayDivProfileSS m Phisss Psiss Psisss (x 0) (warpedRatio Abar x y) *
          (Abar (tailVec x) *ᵥ (tailVec y).ofLp) j) /
        (2 * (baseAlpha Abar (tailVec x) (tailVec y)) ^ 2) := by
  obtain ⟨hWs, hQ⟩ := isOpen_and_hasDerivAt_warpedSprayDivProfile_slice
    hWdom hPsis hPhiss hPsiss (x 0)
  rw [fderiv2_sprayDiv_warpedFinslerOfW_eq hUbar hA_cd hWdom hw_cd hw_nonneg hws hwss hwr hwrs
      hU hF hx hxbar hA hy hxW hΛ hPhis hPsis hPhiss hPsiss,
    fderiv2_baseAlpha_mul_comp_warpedRatio_on_zero_succ (hA _ hxbar) hy hWs hxW hQ
      (hasDerivAt_warpedSprayDivProfileS m hPhisss (hPsiss (x 0, _) hxW) hPsisss) j]
  ring

/-- **Proposition 3.2 (symmetric mixed component `E_{j+1, 1}`).** -/
theorem meanBerwaldCurvature_warpedFinslerOfW_succ_zero
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {Ubar : Set (EuclideanSpace ℝ (Fin m))} (hUbar : IsOpen Ubar)
    (hA_cd : ContDiffOn ℝ ∞ Abar Ubar)
    {w ws wss wr wrs : ℝ → ℝ → ℝ} {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) Wdom)
    (hw_nonneg : ∀ p ∈ Wdom, 0 ≤ w p.1 p.2)
    (hws : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    (hwss : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ ws p.1 s') (wss p.1 p.2) p.2)
    (hwr : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ w r' p.2) (wr p.1 p.2) p.1)
    (hwrs : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ ws r' p.2) (wrs p.1 p.2) p.1)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn (warpedFinslerOfW Abar w) U)
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ U)
    (hxbar : tailVec x ∈ Ubar) (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef) (hy : tailVec y ≠ 0)
    (hxW : (x 0, warpedRatio Abar x y) ∈ Wdom)
    (hΛ : ∀ p ∈ Wdom, warpedLambda w ws wss p.1 p.2 ≠ 0)
    {Phis Phiss Phisss Psis Psiss Psisss : ℝ → ℝ → ℝ}
    (hPhis : ∀ p ∈ Wdom, HasDerivAt (warpedPhi w ws wss wr wrs p.1) (Phis p.1 p.2) p.2)
    (hPsis : ∀ p ∈ Wdom, HasDerivAt (warpedPsi w ws wss wr wrs p.1) (Psis p.1 p.2) p.2)
    (hPhiss : ∀ p ∈ Wdom, HasDerivAt (Phis p.1) (Phiss p.1 p.2) p.2)
    (hPsiss : ∀ p ∈ Wdom, HasDerivAt (Psis p.1) (Psiss p.1 p.2) p.2)
    (hPhisss : HasDerivAt (Phiss (x 0)) (Phisss (x 0) (warpedRatio Abar x y))
      (warpedRatio Abar x y))
    (hPsisss : HasDerivAt (Psiss (x 0)) (Psisss (x 0) (warpedRatio Abar x y))
      (warpedRatio Abar x y)) (j : Fin m) :
    meanBerwaldCurvature (warpedFinslerOfW Abar w) x y
        (EuclideanSpace.single j.succ 1) (EuclideanSpace.single 0 1) =
      -(warpedRatio Abar x y *
          warpedSprayDivProfileSS m Phisss Psiss Psisss (x 0) (warpedRatio Abar x y) *
          (Abar (tailVec x) *ᵥ (tailVec y).ofLp) j) /
        (2 * (baseAlpha Abar (tailVec x) (tailVec y)) ^ 2) := by
  obtain ⟨hWs, hQ⟩ := isOpen_and_hasDerivAt_warpedSprayDivProfile_slice
    hWdom hPsis hPhiss hPsiss (x 0)
  rw [fderiv2_sprayDiv_warpedFinslerOfW_eq hUbar hA_cd hWdom hw_cd hw_nonneg hws hwss hwr hwrs
      hU hF hx hxbar hA hy hxW hΛ hPhis hPsis hPhiss hPsiss,
    fderiv2_baseAlpha_mul_comp_warpedRatio_on_succ_zero (hA _ hxbar) hy hWs hxW hQ
      (hasDerivAt_warpedSprayDivProfileS m hPhisss (hPsiss (x 0, _) hxW) hPsisss) j]
  ring

/-- **Proposition 3.2 (fiber component `E_{i+1, j+1}`).** -/
theorem meanBerwaldCurvature_warpedFinslerOfW_succ_succ
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {Ubar : Set (EuclideanSpace ℝ (Fin m))} (hUbar : IsOpen Ubar)
    (hA_cd : ContDiffOn ℝ ∞ Abar Ubar)
    {w ws wss wr wrs : ℝ → ℝ → ℝ} {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) Wdom)
    (hw_nonneg : ∀ p ∈ Wdom, 0 ≤ w p.1 p.2)
    (hws : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    (hwss : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ ws p.1 s') (wss p.1 p.2) p.2)
    (hwr : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ w r' p.2) (wr p.1 p.2) p.1)
    (hwrs : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ ws r' p.2) (wrs p.1 p.2) p.1)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn (warpedFinslerOfW Abar w) U)
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ U)
    (hxbar : tailVec x ∈ Ubar) (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef) (hy : tailVec y ≠ 0)
    (hxW : (x 0, warpedRatio Abar x y) ∈ Wdom)
    (hΛ : ∀ p ∈ Wdom, warpedLambda w ws wss p.1 p.2 ≠ 0)
    {Phis Phiss Phisss Psis Psiss Psisss : ℝ → ℝ → ℝ}
    (hPhis : ∀ p ∈ Wdom, HasDerivAt (warpedPhi w ws wss wr wrs p.1) (Phis p.1 p.2) p.2)
    (hPsis : ∀ p ∈ Wdom, HasDerivAt (warpedPsi w ws wss wr wrs p.1) (Psis p.1 p.2) p.2)
    (hPhiss : ∀ p ∈ Wdom, HasDerivAt (Phis p.1) (Phiss p.1 p.2) p.2)
    (hPsiss : ∀ p ∈ Wdom, HasDerivAt (Psis p.1) (Psiss p.1 p.2) p.2)
    (hPhisss : HasDerivAt (Phiss (x 0)) (Phisss (x 0) (warpedRatio Abar x y))
      (warpedRatio Abar x y))
    (hPsisss : HasDerivAt (Psiss (x 0)) (Psisss (x 0) (warpedRatio Abar x y))
      (warpedRatio Abar x y)) (i j : Fin m) :
    let Q := warpedSprayDivProfile m Phis (warpedPsi w ws wss wr wrs) Psis (x 0)
      (warpedRatio Abar x y)
    let Qs := warpedSprayDivProfileS m Phiss Psis Psiss (x 0) (warpedRatio Abar x y)
    let Qss := warpedSprayDivProfileSS m Phisss Psiss Psisss (x 0) (warpedRatio Abar x y)
    meanBerwaldCurvature (warpedFinslerOfW Abar w) x y
        (EuclideanSpace.single i.succ 1) (EuclideanSpace.single j.succ 1) =
      ((Q - warpedRatio Abar x y * Qs) *
          (baseAlpha Abar (tailVec x) (tailVec y)) ^ 2 * Abar (tailVec x) i j +
        ((warpedRatio Abar x y) ^ 2 * Qss + warpedRatio Abar x y * Qs - Q) *
          (Abar (tailVec x) *ᵥ (tailVec y).ofLp) i *
          (Abar (tailVec x) *ᵥ (tailVec y).ofLp) j) /
        (2 * (baseAlpha Abar (tailVec x) (tailVec y)) ^ 3) := by
  intro Q Qs Qss
  obtain ⟨hWs, hQ⟩ := isOpen_and_hasDerivAt_warpedSprayDivProfile_slice
    hWdom hPsis hPhiss hPsiss (x 0)
  rw [fderiv2_sprayDiv_warpedFinslerOfW_eq hUbar hA_cd hWdom hw_cd hw_nonneg hws hwss hwr hwrs
      hU hF hx hxbar hA hy hxW hΛ hPhis hPsis hPhiss hPsiss,
    fderiv2_baseAlpha_mul_comp_warpedRatio_on_succ_succ (hA _ hxbar) hy hWs hxW hQ
      (hasDerivAt_warpedSprayDivProfileS m hPhisss (hPsiss (x 0, _) hxW) hPsisss) i j]
  ring

end MeanBerwaldWarped

/-! ### 3. Vertical Hessian of `F` and Isotropic $E$-Curvature PDE (Theorem 3.1) -/

section IsotropicECurvatureWarped

variable {m : ℕ}

private lemma fderiv2_warpedFinslerOfPhi_eq_raw
    (Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (phi : ℝ → ℝ → ℝ) (x y : EuclideanSpace ℝ (Fin (m + 1))) (hy : tailVec y ≠ 0) :
    fderiv ℝ (fderiv ℝ (warpedFinslerOfPhi Abar phi x)) y =
      fderiv ℝ (fderiv ℝ fun z ↦
        baseAlpha Abar (tailVec x) (tailVec z) * phi (x 0) (warpedRatio Abar x z)) y := by
  have hev : warpedFinslerOfPhi Abar phi x =ᶠ[𝓝 y]
      fun z ↦ baseAlpha Abar (tailVec x) (tailVec z) * phi (x 0) (warpedRatio Abar x z) := by
    filter_upwards [(isOpen_ne.preimage tailVecCLM.continuous).mem_nhds hy] with z hz
    exact warpedFinslerOfPhi_of_tailVec_ne_zero hz
  exact (Filter.EventuallyEq.fderiv hev).fderiv_eq

/-- Radial second vertical derivative `F_{v¹ v¹} = φ_{ss} / ᾱ` (`\eqref{eqn19}`). -/
theorem fderiv2_warpedFinslerOfPhi_zero_zero
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {phi phis phiss : ℝ → ℝ → ℝ}
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hA : (Abar (tailVec x)).PosDef)
    (hy : tailVec y ≠ 0) {Ws : Set ℝ} (hWs : IsOpen Ws)
    (hs₀ : warpedRatio Abar x y ∈ Ws)
    (hphis : ∀ s' ∈ Ws, HasDerivAt (phi (x 0)) (phis (x 0) s') s')
    (hphiss : HasDerivAt (phis (x 0)) (phiss (x 0) (warpedRatio Abar x y))
      (warpedRatio Abar x y)) :
    fderiv ℝ (fderiv ℝ (warpedFinslerOfPhi Abar phi x)) y
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) =
      phiss (x 0) (warpedRatio Abar x y) / baseAlpha Abar (tailVec x) (tailVec y) := by
  rw [fderiv2_warpedFinslerOfPhi_eq_raw Abar phi x y hy]
  exact fderiv2_baseAlpha_mul_comp_warpedRatio_on_zero_zero hA hy hWs hs₀ hphis hphiss

/-- Mixed second vertical derivative `F_{v¹ v^{j+1}} = -s φ_{ss} y_{j+1} / ᾱ²`. -/
theorem fderiv2_warpedFinslerOfPhi_zero_succ
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {phi phis phiss : ℝ → ℝ → ℝ}
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hA : (Abar (tailVec x)).PosDef)
    (hy : tailVec y ≠ 0) {Ws : Set ℝ} (hWs : IsOpen Ws)
    (hs₀ : warpedRatio Abar x y ∈ Ws)
    (hphis : ∀ s' ∈ Ws, HasDerivAt (phi (x 0)) (phis (x 0) s') s')
    (hphiss : HasDerivAt (phis (x 0)) (phiss (x 0) (warpedRatio Abar x y))
      (warpedRatio Abar x y)) (j : Fin m) :
    fderiv ℝ (fderiv ℝ (warpedFinslerOfPhi Abar phi x)) y
        (EuclideanSpace.single 0 1) (EuclideanSpace.single j.succ 1) =
      -(warpedRatio Abar x y * phiss (x 0) (warpedRatio Abar x y) *
          (Abar (tailVec x) *ᵥ (tailVec y).ofLp) j) /
        (baseAlpha Abar (tailVec x) (tailVec y)) ^ 2 := by
  rw [fderiv2_warpedFinslerOfPhi_eq_raw Abar phi x y hy]
  exact fderiv2_baseAlpha_mul_comp_warpedRatio_on_zero_succ hA hy hWs hs₀ hphis hphiss j

/-- Symmetric mixed second vertical derivative `F_{v^{j+1} v¹} = -s φ_{ss} y_{j+1} / ᾱ²`. -/
theorem fderiv2_warpedFinslerOfPhi_succ_zero
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {phi phis phiss : ℝ → ℝ → ℝ}
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hA : (Abar (tailVec x)).PosDef)
    (hy : tailVec y ≠ 0) {Ws : Set ℝ} (hWs : IsOpen Ws)
    (hs₀ : warpedRatio Abar x y ∈ Ws)
    (hphis : ∀ s' ∈ Ws, HasDerivAt (phi (x 0)) (phis (x 0) s') s')
    (hphiss : HasDerivAt (phis (x 0)) (phiss (x 0) (warpedRatio Abar x y))
      (warpedRatio Abar x y)) (j : Fin m) :
    fderiv ℝ (fderiv ℝ (warpedFinslerOfPhi Abar phi x)) y
        (EuclideanSpace.single j.succ 1) (EuclideanSpace.single 0 1) =
      -(warpedRatio Abar x y * phiss (x 0) (warpedRatio Abar x y) *
          (Abar (tailVec x) *ᵥ (tailVec y).ofLp) j) /
        (baseAlpha Abar (tailVec x) (tailVec y)) ^ 2 := by
  rw [fderiv2_warpedFinslerOfPhi_eq_raw Abar phi x y hy]
  exact fderiv2_baseAlpha_mul_comp_warpedRatio_on_succ_zero hA hy hWs hs₀ hphis hphiss j

/-- Fiber second vertical derivative `F_{v^{i+1} v^{j+1}}` (`(256)`). -/
theorem fderiv2_warpedFinslerOfPhi_succ_succ
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {phi phis phiss : ℝ → ℝ → ℝ}
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hA : (Abar (tailVec x)).PosDef)
    (hy : tailVec y ≠ 0) {Ws : Set ℝ} (hWs : IsOpen Ws)
    (hs₀ : warpedRatio Abar x y ∈ Ws)
    (hphis : ∀ s' ∈ Ws, HasDerivAt (phi (x 0)) (phis (x 0) s') s')
    (hphiss : HasDerivAt (phis (x 0)) (phiss (x 0) (warpedRatio Abar x y))
      (warpedRatio Abar x y)) (i j : Fin m) :
    fderiv ℝ (fderiv ℝ (warpedFinslerOfPhi Abar phi x)) y
        (EuclideanSpace.single i.succ 1) (EuclideanSpace.single j.succ 1) =
      ((phi (x 0) (warpedRatio Abar x y) -
            warpedRatio Abar x y * phis (x 0) (warpedRatio Abar x y)) *
          (baseAlpha Abar (tailVec x) (tailVec y)) ^ 2 * Abar (tailVec x) i j +
        ((warpedRatio Abar x y) ^ 2 * phiss (x 0) (warpedRatio Abar x y) +
          warpedRatio Abar x y * phis (x 0) (warpedRatio Abar x y) -
          phi (x 0) (warpedRatio Abar x y)) *
          (Abar (tailVec x) *ᵥ (tailVec y).ofLp) i *
          (Abar (tailVec x) *ᵥ (tailVec y).ofLp) j) /
        (baseAlpha Abar (tailVec x) (tailVec y)) ^ 3 := by
  rw [fderiv2_warpedFinslerOfPhi_eq_raw Abar phi x y hy]
  exact fderiv2_baseAlpha_mul_comp_warpedRatio_on_succ_succ hA hy hWs hs₀ hphis hphiss i j

/-- The isotropic $E$-curvature PDE (`\eqref{eqn18.1}`, Theorem 3.1) for a warped product
Finsler metric `F = ᾱ φ(r, s)` in dimension `n = m + 1`:
`Q(x₀, s) - s Q_s(x₀, s) = (m + 2) c(x) (φ(x₀, s) - s φ_s(x₀, s))`. -/
def warpedIsotropicECurvaturePDE (m : ℕ) (phi phis Q Qs : ℝ → ℝ → ℝ)
    (c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) (s : ℝ) : Prop :=
  Q (x 0) s - s * Qs (x 0) s =
    (m + 2 : ℝ) * c x * (phi (x 0) s - s * phis (x 0) s)

/-- Definitional formula for `warpedIsotropicECurvaturePDE`. -/
theorem warpedIsotropicECurvaturePDE_def (m : ℕ) (phi phis Q Qs : ℝ → ℝ → ℝ)
    (c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) (s : ℝ) :
    warpedIsotropicECurvaturePDE m phi phis Q Qs c x s =
      (Q (x 0) s - s * Qs (x 0) s =
        (m + 2 : ℝ) * c x * (phi (x 0) s - s * phis (x 0) s)) := rfl

private lemma dense_tailVec_ne_zero (hm : 1 ≤ m) :
    Dense ({y : EuclideanSpace ℝ (Fin (m + 1)) | tailVec y ≠ 0}) := by
  let S : Set (EuclideanSpace ℝ (Fin (m + 1))) := {y | tailVec y ≠ 0}
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro y
  by_cases hy : tailVec y ≠ 0
  · exact subset_closure hy
  · push Not at hy
    rw [mem_closure_iff_seq_limit]
    let i₀ : Fin m := ⟨0, by omega⟩
    let u : ℕ → EuclideanSpace ℝ (Fin (m + 1)) :=
      fun k ↦ y + ((1 / ((k : ℝ) + 1)) • EuclideanSpace.single i₀.succ 1)
    refine ⟨u, fun k h0 ↦ ?_, ?_⟩
    · have hyi₀ : y i₀.succ = 0 := congrFun (congrArg WithLp.ofLp hy) i₀
      have hcoord := congrFun (congrArg WithLp.ofLp h0) i₀
      have hval : (tailVec (u k)).ofLp i₀ = 1 / ((k : ℝ) + 1) := by
        rw [tailVec_apply]
        simp [u, EuclideanSpace.single, hyi₀]
      rw [hval] at hcoord
      exact one_div_ne_zero (by positivity) hcoord
    · have hlim : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) •
          (EuclideanSpace.single i₀.succ (1 : ℝ))) atTop (𝓝 0) := by
        have h0 : (0 : ℝ) • (EuclideanSpace.single i₀.succ (1 : ℝ)) = 0 := zero_smul _ _
        rw [← h0]
        exact tendsto_one_div_add_atTop_nhds_zero_nat.smul_const _
      simpa [u] using tendsto_const_nhds.add hlim

private lemma bilinear_eq_of_basis
    (B₁ B₂ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
    (h00 : B₁ (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) =
      B₂ (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1))
    (h0j : ∀ j : Fin m, B₁ (EuclideanSpace.single 0 1) (EuclideanSpace.single j.succ 1) =
      B₂ (EuclideanSpace.single 0 1) (EuclideanSpace.single j.succ 1))
    (hj0 : ∀ j : Fin m, B₁ (EuclideanSpace.single j.succ 1) (EuclideanSpace.single 0 1) =
      B₂ (EuclideanSpace.single j.succ 1) (EuclideanSpace.single 0 1))
    (hij : ∀ i j : Fin m, B₁ (EuclideanSpace.single i.succ 1) (EuclideanSpace.single j.succ 1) =
      B₂ (EuclideanSpace.single i.succ 1) (EuclideanSpace.single j.succ 1)) :
    B₁ = B₂ := by
  have hbasis : ∀ a b : Fin (m + 1),
      B₁ (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) =
        B₂ (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    refine Fin.cases ?_ (fun i ↦ ?_) a
    · refine Fin.cases h00 (fun j ↦ h0j j) b
    · refine Fin.cases (hj0 i) (fun j ↦ hij i j) b
  have hdecomp : ∀ w : EuclideanSpace ℝ (Fin (m + 1)),
      w = ∑ a : Fin (m + 1), w a • EuclideanSpace.single a 1 := fun w ↦ by
    ext c
    simp [EuclideanSpace.single, Finset.sum_apply, Pi.single_apply]
  ext u v
  rw [hdecomp u, hdecomp v]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hbasis]

private lemma deriv_eq_of_sub_mul_deriv_eq
    {Ws : Set ℝ} (hWs : IsOpen Ws) {g gs gss h hs hss : ℝ → ℝ} {κ : ℝ}
    (hgs : ∀ s ∈ Ws, HasDerivAt g (gs s) s)
    (hgss : ∀ s ∈ Ws, HasDerivAt gs (gss s) s)
    (hhs : ∀ s ∈ Ws, HasDerivAt h (hs s) s)
    (hhss : ∀ s ∈ Ws, HasDerivAt hs (hss s) s)
    (hgss_cont : ContinuousOn gss Ws) (hhss_cont : ContinuousOn hss Ws)
    (hpde : ∀ s ∈ Ws, g s - s * gs s = κ * (h s - s * hs s)) :
    ∀ s ∈ Ws, gss s = κ * hss s := by
  have hd_diff : ∀ s ∈ Ws, HasDerivAt (fun t ↦ g t - t * gs t - κ * (h t - t * hs t))
      (-s * (gss s - κ * hss s)) s := fun s hsW ↦ by
    have h1 := (hgs s hsW).sub ((hasDerivAt_id' s).mul (hgss s hsW))
    have h2 := ((hhs s hsW).sub ((hasDerivAt_id' s).mul (hhss s hsW))).const_mul κ
    refine (h1.sub h2).congr_deriv ?_
    simp only [one_mul]; ring
  have hzero_on_ne : ∀ s ∈ Ws, s ≠ 0 → gss s = κ * hss s := fun s hsW hs0 ↦ by
    have heq : (fun t ↦ g t - t * gs t - κ * (h t - t * hs t)) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hWs.mem_nhds hsW] with t ht
      linarith [hpde t ht]
    have h0 := (hd_diff s hsW).congr_of_eventuallyEq heq.symm
    have hval := h0.unique (hasDerivAt_const s (0 : ℝ))
    have hmul0 : s * (gss s - κ * hss s) = 0 := by linarith
    rcases mul_eq_zero.mp hmul0 with rfl | hsub
    · exact absurd rfl hs0
    · linarith
  intro s hsW
  by_cases hs0 : s = 0
  · subst hs0
    have hdense : Dense ({t : ℝ | t ≠ 0}) := dense_compl_singleton 0
    have hlim_seq : ∃ u : ℕ → ℝ, (∀ k, u k ∈ Ws ∧ u k ≠ 0) ∧ Tendsto u atTop (𝓝 0) := by
      have hne : (Ws ∩ ({(0 : ℝ)}ᶜ)).Nonempty :=
        hdense.inter_open_nonempty Ws hWs ⟨0, hsW⟩
      rcases Metric.isOpen_iff.mp hWs 0 hsW with ⟨ε, hε, hball⟩
      refine ⟨fun k ↦ min (ε / 2) (1 / ((k : ℝ) + 1)), fun k ↦ ⟨hball ?_, ?_⟩, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos]
        · exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
        · exact lt_min (half_pos hε) (by positivity)
      · exact (lt_min (half_pos hε) (by positivity)).ne'
      · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          tendsto_one_div_add_atTop_nhds_zero_nat (fun k ↦ ?_) (fun _ ↦ min_le_right _ _)
        exact (lt_min (half_pos hε) (by positivity)).le
    rcases hlim_seq with ⟨u, hu, hut⟩
    have hc1 : Tendsto (fun k ↦ gss (u k)) atTop (𝓝 (gss 0)) :=
      (hgss_cont 0 hsW).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hut
          (Eventually.of_forall fun k ↦ (hu k).1))
    have hc2 : Tendsto (fun k ↦ κ * hss (u k)) atTop (𝓝 (κ * hss 0)) :=
      (tendsto_const_nhds.mul ((hhss_cont 0 hsW).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hut
          (Eventually.of_forall fun k ↦ (hu k).1))))
    have heq_seq : (fun k ↦ gss (u k)) = fun k ↦ κ * hss (u k) :=
      funext fun k ↦ hzero_on_ne (u k) (hu k).1 (hu k).2
    rw [heq_seq] at hc1
    exact tendsto_nhds_unique hc1 hc2
  · exact hzero_on_ne s hsW hs0

private lemma fderiv2_on_fiber_orth
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hA : (Abar (tailVec x)).PosDef)
    (hy : tailVec y ≠ 0) {Ws : Set ℝ} (hWs : IsOpen Ws)
    (hs₀ : warpedRatio Abar x y ∈ Ws) {f fs fss : ℝ → ℝ}
    (hfs : ∀ s' ∈ Ws, HasDerivAt f (fs s') s')
    (hfss : HasDerivAt fs (fss (warpedRatio Abar x y)) (warpedRatio Abar x y))
    (wbar : EuclideanSpace ℝ (Fin m))
    (horth : (tailVec y).ofLp ⬝ᵥ (Abar (tailVec x) *ᵥ wbar.ofLp) = 0) :
    fderiv ℝ (fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec x) (tailVec z) * f (warpedRatio Abar x z)))
      y (joinVec 0 wbar) (joinVec 0 wbar) =
      (f (warpedRatio Abar x y) - warpedRatio Abar x y * fs (warpedRatio Abar x y)) *
        (wbar.ofLp ⬝ᵥ (Abar (tailVec x) *ᵥ wbar.ofLp)) /
        baseAlpha Abar (tailVec x) (tailVec y) := by
  have hw_decomp : joinVec 0 wbar = ∑ i : Fin m, wbar i • EuclideanSpace.single i.succ 1 := by
    ext c
    refine Fin.cases ?_ (fun k ↦ ?_) c
    · simp [EuclideanSpace.single, Finset.sum_apply]
    · simp [EuclideanSpace.single, Finset.sum_apply, Pi.single_apply]
  have hα_pos : 0 < baseAlpha Abar (tailVec x) (tailVec y) := riemannianNorm_pos hA hy
  rw [hw_decomp]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    fderiv2_baseAlpha_mul_comp_warpedRatio_on_succ_succ hA hy hWs hs₀ hfs hfss]
  have horth_sum : ∑ i : Fin m, wbar i * (Abar (tailVec x) *ᵥ (tailVec y).ofLp) i = 0 := by
    have hsym := hA.1.eq
    calc ∑ i : Fin m, wbar i * (Abar (tailVec x) *ᵥ (tailVec y).ofLp) i
        = ∑ i : Fin m, (tailVec y).ofLp i * (Abar (tailVec x) *ᵥ wbar.ofLp) i := by
            simp only [mulVec, dotProduct, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            have hij : Abar (tailVec x) j i = Abar (tailVec x) i j := by
              simpa using (congrFun (congrFun hsym j) i).symm
            rw [hij]; ring
      _ = (tailVec y).ofLp ⬝ᵥ (Abar (tailVec x) *ᵥ wbar.ofLp) := rfl
      _ = 0 := horth
  have hquad : ∑ i : Fin m, wbar i * ∑ j : Fin m, wbar j * Abar (tailVec x) i j =
      wbar.ofLp ⬝ᵥ (Abar (tailVec x) *ᵥ wbar.ofLp) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  trans ∑ i : Fin m, ∑ j : Fin m,
      (((f (warpedRatio Abar x y) - warpedRatio Abar x y * fs (warpedRatio Abar x y)) *
          (baseAlpha Abar (tailVec x) (tailVec y)) ^ 2 /
          (baseAlpha Abar (tailVec x) (tailVec y)) ^ 3) *
          (wbar i * (wbar j * Abar (tailVec x) i j)) +
        (((warpedRatio Abar x y) ^ 2 * fss (warpedRatio Abar x y) +
            warpedRatio Abar x y * fs (warpedRatio Abar x y) - f (warpedRatio Abar x y)) /
          (baseAlpha Abar (tailVec x) (tailVec y)) ^ 3) *
          (wbar i * (Abar (tailVec x) *ᵥ (tailVec y).ofLp) i) *
          (wbar j * (Abar (tailVec x) *ᵥ (tailVec y).ofLp) j))
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : Abar (tailVec x) j i = Abar (tailVec x) i j := by
      simpa using (congrFun (congrFun hA.1.eq j) i).symm
    rw [hij]; ring
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hzero_term : ∑ i : Fin m,
      ((warpedRatio Abar x y) ^ 2 * fss (warpedRatio Abar x y) +
          warpedRatio Abar x y * fs (warpedRatio Abar x y) - f (warpedRatio Abar x y)) /
        (baseAlpha Abar (tailVec x) (tailVec y)) ^ 3 *
      (wbar i * (Abar (tailVec x) *ᵥ (tailVec y).ofLp) i) *
      ∑ j : Fin m, wbar j * (Abar (tailVec x) *ᵥ (tailVec y).ofLp) j = 0 := by
    rw [horth_sum]; simp
  rw [hquad, hzero_term, add_zero]
  field_simp [hα_pos.ne']

/-- **Theorem 3.1 (sufficiency of the isotropic $E$-curvature PDE).**
If `Q - s Q_s = (m + 2) c(x) (φ - s φ_s)` holds on `Wdom`, then `F = ᾱ φ(r, s)` has isotropic
$E$-curvature with scalar factor `c(x)` on `U`. -/
theorem isIsotropicECurvatureOn_warpedFinslerOfPhi_of_pde
    (hm : 1 ≤ m)
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {Ubar : Set (EuclideanSpace ℝ (Fin m))} (hUbar : IsOpen Ubar)
    (hA_cd : ContDiffOn ℝ ∞ Abar Ubar)
    {phi phis phiss : ℝ → ℝ → ℝ}
    {w ws wss wr wrs : ℝ → ℝ → ℝ} {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) Wdom)
    (hphi_pos : ∀ p ∈ Wdom, 0 < phi p.1 p.2)
    (hw_eq : ∀ p ∈ Wdom, w p.1 p.2 = (phi p.1 p.2) ^ 2)
    (hphis : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ phi p.1 s') (phis p.1 p.2) p.2)
    (hphiss : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ phis p.1 s') (phiss p.1 p.2) p.2)
    (hphiss_cont : ∀ r, ContinuousOn (phiss r) {s' | (r, s') ∈ Wdom})
    (hws : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    (hwss : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ ws p.1 s') (wss p.1 p.2) p.2)
    (hwr : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ w r' p.2) (wr p.1 p.2) p.1)
    (hwrs : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ ws r' p.2) (wrs p.1 p.2) p.1)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn (warpedFinslerOfPhi Abar phi) U)
    (hxbar_mem : ∀ x ∈ U, tailVec x ∈ Ubar)
    (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef)
    (hxW_all : ∀ x ∈ U, ∀ y : EuclideanSpace ℝ (Fin (m + 1)),
      tailVec y ≠ 0 → (x 0, warpedRatio Abar x y) ∈ Wdom)
    (hΛ : ∀ p ∈ Wdom, warpedLambda w ws wss p.1 p.2 ≠ 0)
    {Phis Phiss Phisss Psis Psiss Psisss : ℝ → ℝ → ℝ}
    (hPhis : ∀ p ∈ Wdom, HasDerivAt (warpedPhi w ws wss wr wrs p.1) (Phis p.1 p.2) p.2)
    (hPsis : ∀ p ∈ Wdom, HasDerivAt (warpedPsi w ws wss wr wrs p.1) (Psis p.1 p.2) p.2)
    (hPhiss : ∀ p ∈ Wdom, HasDerivAt (Phis p.1) (Phiss p.1 p.2) p.2)
    (hPsiss : ∀ p ∈ Wdom, HasDerivAt (Psis p.1) (Psiss p.1 p.2) p.2)
    (hPhisss : ∀ p ∈ Wdom, HasDerivAt (Phiss p.1) (Phisss p.1 p.2) p.2)
    (hPsisss : ∀ p ∈ Wdom, HasDerivAt (Psiss p.1) (Psisss p.1 p.2) p.2)
    (hPhisss_cont : ∀ r, ContinuousOn (Phisss r) {s' | (r, s') ∈ Wdom})
    (hPsiss_cont : ∀ r, ContinuousOn (Psiss r) {s' | (r, s') ∈ Wdom})
    (hPsisss_cont : ∀ r, ContinuousOn (Psisss r) {s' | (r, s') ∈ Wdom})
    {c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hpde : ∀ x ∈ U, ∀ s, (x 0, s) ∈ Wdom →
      warpedIsotropicECurvaturePDE m phi phis
        (warpedSprayDivProfile m Phis (warpedPsi w ws wss wr wrs) Psis)
        (warpedSprayDivProfileS m Phiss Psis Psiss) c x s) :
    IsIsotropicECurvatureOn (warpedFinslerOfPhi Abar phi) U c := by
  intro x hx
  have hxbar : tailVec x ∈ Ubar := hxbar_mem x hx
  have hAx : (Abar (tailVec x)).PosDef := hA _ hxbar
  let Ws : Set ℝ := {s' | (x 0, s') ∈ Wdom}
  have hWs : IsOpen Ws := (continuous_const.prodMk continuous_id).isOpen_preimage Wdom hWdom
  let Q := warpedSprayDivProfile m Phis (warpedPsi w ws wss wr wrs) Psis
  let Qs := warpedSprayDivProfileS m Phiss Psis Psiss
  let Qss := warpedSprayDivProfileSS m Phisss Psiss Psisss
  have hQss_cont : ContinuousOn (Qss (x 0)) Ws := by
    have h1 : ContinuousOn (fun s' ↦ Phisss (x 0) s') Ws := hPhisss_cont (x 0)
    have h2 : ContinuousOn (fun s' ↦ (m - 1 : ℝ) * Psiss (x 0) s') Ws :=
      (continuousOn_const (c := (m - 1 : ℝ))).mul (hPsiss_cont (x 0))
    have h3 : ContinuousOn (fun s' ↦ s' * Psisss (x 0) s') Ws :=
      continuousOn_id.mul (hPsisss_cont (x 0))
    exact (h1.add h2).sub h3
  have hQss_eq : ∀ s' ∈ Ws, Qss (x 0) s' = ((m + 2 : ℝ) * c x) * phiss (x 0) s' :=
    deriv_eq_of_sub_mul_deriv_eq hWs
      (fun s' hs' ↦ hasDerivAt_warpedSprayDivProfile m (hPhiss (x 0, s') hs')
        (hPsis (x 0, s') hs') (hPsiss (x 0, s') hs'))
      (fun s' hs' ↦ hasDerivAt_warpedSprayDivProfileS m (hPhisss (x 0, s') hs')
        (hPsiss (x 0, s') hs') (hPsisss (x 0, s') hs'))
      (fun s' hs' ↦ hphis (x 0, s') hs')
      (fun s' hs' ↦ hphiss (x 0, s') hs')
      hQss_cont (hphiss_cont (x 0))
      (fun s' hs' ↦ hpde x hx s' hs')
  have heq_on_tail : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), tailVec y ≠ 0 →
      meanBerwaldCurvature (warpedFinslerOfPhi Abar phi) x y =
        (((m + 1 : ℕ) + 1 : ℝ) / 2 * c x) •
          fderiv ℝ (fderiv ℝ (warpedFinslerOfPhi Abar phi x)) y := by
    intro y hy
    have hxW : (x 0, warpedRatio Abar x y) ∈ Wdom := hxW_all x hx y hy
    have hα_pos : 0 < baseAlpha Abar (tailVec x) (tailVec y) := riemannianNorm_pos hAx hy
    have hQ_rel := hpde x hx (warpedRatio Abar x y) hxW
    have hQss_rel := hQss_eq (warpedRatio Abar x y) hxW
    have hQ_deriv : ∀ s' ∈ Ws, HasDerivAt (Q (x 0)) (Qs (x 0) s') s' := fun s' hs' ↦
      hasDerivAt_warpedSprayDivProfile m (hPhiss (x 0, s') hs') (hPsis (x 0, s') hs')
        (hPsiss (x 0, s') hs')
    have hQs_deriv : HasDerivAt (Qs (x 0)) (Qss (x 0) (warpedRatio Abar x y))
        (warpedRatio Abar x y) :=
      hasDerivAt_warpedSprayDivProfileS m (hPhisss _ hxW) (hPsiss _ hxW) (hPsisss _ hxW)
    refine bilinear_eq_of_basis _ _ ?_ ?_ ?_ ?_
    · rw [fderiv2_sprayDiv_warpedFinslerOfPhi_eq hUbar hA_cd hWdom hw_cd hphi_pos hw_eq
          hws hwss hwr hwrs hU hF hxW_all hx hxbar hA hy hΛ hPhis hPsis hPhiss hPsiss,
        fderiv2_baseAlpha_mul_comp_warpedRatio_on_zero_zero hAx hy hWs hxW hQ_deriv hQs_deriv,
        smul_apply, smul_apply, smul_eq_mul,
        fderiv2_warpedFinslerOfPhi_zero_zero hAx hy hWs hxW
          (fun s' hs' ↦ hphis (x 0, s') hs') (hphiss _ hxW)]
      rw [hQss_rel]; push_cast; field_simp [hα_pos.ne']; ring
    · intro j
      rw [fderiv2_sprayDiv_warpedFinslerOfPhi_eq hUbar hA_cd hWdom hw_cd hphi_pos hw_eq
          hws hwss hwr hwrs hU hF hxW_all hx hxbar hA hy hΛ hPhis hPsis hPhiss hPsiss,
        fderiv2_baseAlpha_mul_comp_warpedRatio_on_zero_succ hAx hy hWs hxW hQ_deriv hQs_deriv j,
        smul_apply, smul_apply, smul_eq_mul,
        fderiv2_warpedFinslerOfPhi_zero_succ hAx hy hWs hxW
          (fun s' hs' ↦ hphis (x 0, s') hs') (hphiss _ hxW) j]
      rw [hQss_rel]; push_cast; field_simp [hα_pos.ne']; ring
    · intro j
      rw [fderiv2_sprayDiv_warpedFinslerOfPhi_eq hUbar hA_cd hWdom hw_cd hphi_pos hw_eq
          hws hwss hwr hwrs hU hF hxW_all hx hxbar hA hy hΛ hPhis hPsis hPhiss hPsiss,
        fderiv2_baseAlpha_mul_comp_warpedRatio_on_succ_zero hAx hy hWs hxW hQ_deriv hQs_deriv j,
        smul_apply, smul_apply, smul_eq_mul,
        fderiv2_warpedFinslerOfPhi_succ_zero hAx hy hWs hxW
          (fun s' hs' ↦ hphis (x 0, s') hs') (hphiss _ hxW) j]
      rw [hQss_rel]; push_cast; field_simp [hα_pos.ne']; ring
    · intro i j
      rw [fderiv2_sprayDiv_warpedFinslerOfPhi_eq hUbar hA_cd hWdom hw_cd hphi_pos hw_eq
          hws hwss hwr hwrs hU hF hxW_all hx hxbar hA hy hΛ hPhis hPsis hPhiss hPsiss,
        fderiv2_baseAlpha_mul_comp_warpedRatio_on_succ_succ hAx hy hWs hxW hQ_deriv hQs_deriv i j,
        smul_apply, smul_apply, smul_eq_mul,
        fderiv2_warpedFinslerOfPhi_succ_succ hAx hy hWs hxW
          (fun s' hs' ↦ hphis (x 0, s') hs') (hphiss _ hxW) i j]
      dsimp only
      change (1 / 2 : ℝ) * (((Q (x 0) (warpedRatio Abar x y) -
              warpedRatio Abar x y * Qs (x 0) (warpedRatio Abar x y)) *
            (baseAlpha Abar (tailVec x) (tailVec y)) ^ 2 * Abar (tailVec x) i j +
          ((warpedRatio Abar x y) ^ 2 * Qss (x 0) (warpedRatio Abar x y) +
            warpedRatio Abar x y * Qs (x 0) (warpedRatio Abar x y) -
            Q (x 0) (warpedRatio Abar x y)) *
            (Abar (tailVec x) *ᵥ (tailVec y).ofLp) i *
            (Abar (tailVec x) *ᵥ (tailVec y).ofLp) j) /
          (baseAlpha Abar (tailVec x) (tailVec y)) ^ 3) = _
      have hQ_eq : Q (x 0) (warpedRatio Abar x y) =
          warpedRatio Abar x y * Qs (x 0) (warpedRatio Abar x y) +
          (m + 2 : ℝ) * c x *
            (phi (x 0) (warpedRatio Abar x y) -
              warpedRatio Abar x y * phis (x 0) (warpedRatio Abar x y)) := by
        have hQ_sub : Q (x 0) (warpedRatio Abar x y) -
            warpedRatio Abar x y * Qs (x 0) (warpedRatio Abar x y) =
            (m + 2 : ℝ) * c x *
              (phi (x 0) (warpedRatio Abar x y) -
                warpedRatio Abar x y * phis (x 0) (warpedRatio Abar x y)) := hQ_rel
        linarith
      rw [hQ_eq, hQss_rel]
      push_cast
      field_simp [hα_pos.ne']
      ring
  have hcont_lhs : ContinuousOn (meanBerwaldCurvature (warpedFinslerOfPhi Abar phi) x)
      ({(0 : EuclideanSpace ℝ (Fin (m + 1)))}ᶜ) := by
    have hcd2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ (sprayDiv (warpedFinslerOfPhi Abar phi) x)))
        ({(0 : EuclideanSpace ℝ (Fin (m + 1)))}ᶜ) :=
      ((hF.contDiffOn_sprayDiv hU hx).fderiv_of_isOpen isOpen_compl_singleton (m := ∞)
        (by simp)).fderiv_of_isOpen isOpen_compl_singleton (m := ∞) (by simp)
    have hconst_lhs : ContinuousOn
        (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦ (1 / 2 : ℝ))
        ({(0 : EuclideanSpace ℝ (Fin (m + 1)))}ᶜ) := continuousOn_const
    refine (hconst_lhs.smul hcd2.continuousOn).congr fun y hy ↦ ?_
    ext v w
    exact meanBerwaldCurvature_eq_half_fderiv2_sprayDiv hU hF hx hy v w
  have hcont_rhs : ContinuousOn
      (fun y ↦ (((m + 1 : ℕ) + 1 : ℝ) / 2 * c x) •
        fderiv ℝ (fderiv ℝ (warpedFinslerOfPhi Abar phi x)) y)
      ({(0 : EuclideanSpace ℝ (Fin (m + 1)))}ᶜ) := by
    have hcd2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ (warpedFinslerOfPhi Abar phi x)))
        ({(0 : EuclideanSpace ℝ (Fin (m + 1)))}ᶜ) :=
      ((hF.2 x hx).contDiffOn.fderiv_of_isOpen isOpen_compl_singleton (m := ∞)
        (by simp)).fderiv_of_isOpen isOpen_compl_singleton (m := ∞) (by simp)
    have hconst : ContinuousOn
        (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦ (((m + 1 : ℕ) + 1 : ℝ) / 2 * c x))
        ({(0 : EuclideanSpace ℝ (Fin (m + 1)))}ᶜ) := continuousOn_const
    exact hconst.smul hcd2.continuousOn
  intro y hy
  rcases mem_closure_iff_seq_limit.mp ((dense_tailVec_ne_zero hm) y) with ⟨u, hu_mem, hu_lim⟩
  have h_ev : ∀ᶠ k in Filter.atTop, u k ∈ ({(0 : EuclideanSpace ℝ (Fin (m + 1)))}ᶜ : Set _) :=
    hu_lim.eventually (isOpen_compl_singleton.mem_nhds hy)
  have h_lim_lhs :
      Filter.Tendsto (fun k ↦ meanBerwaldCurvature (warpedFinslerOfPhi Abar phi) x (u k))
        Filter.atTop (𝓝 (meanBerwaldCurvature (warpedFinslerOfPhi Abar phi) x y)) :=
    (hcont_lhs y hy).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim h_ev)
  have h_lim_rhs :
      Filter.Tendsto
        (fun k ↦ (((m + 1 : ℕ) + 1 : ℝ) / 2 * c x) •
          fderiv ℝ (fderiv ℝ (warpedFinslerOfPhi Abar phi x)) (u k))
        Filter.atTop
        (𝓝 ((((m + 1 : ℕ) + 1 : ℝ) / 2 * c x) •
          fderiv ℝ (fderiv ℝ (warpedFinslerOfPhi Abar phi x)) y)) :=
    (hcont_rhs y hy).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim h_ev)
  have h_eq_seq :
      (fun k ↦ meanBerwaldCurvature (warpedFinslerOfPhi Abar phi) x (u k)) =
      (fun k ↦ (((m + 1 : ℕ) + 1 : ℝ) / 2 * c x) •
        fderiv ℝ (fderiv ℝ (warpedFinslerOfPhi Abar phi x)) (u k)) :=
    funext fun k ↦ heq_on_tail (u k) (hu_mem k)
  rw [h_eq_seq] at h_lim_lhs
  exact tendsto_nhds_unique h_lim_lhs h_lim_rhs

/-- **Theorem 3.1 (necessity of the isotropic $E$-curvature PDE for `n = m + 1 ≥ 3`).**
If `F = ᾱ φ(r, s)` has isotropic $E$-curvature with scalar factor `c(x)` on `U` and `2 ≤ m`
(`n ≥ 3`), then `Q - s Q_s = (m + 2) c(x) (φ - s φ_s)` holds at every `(x, s)` with `x ∈ U` and
`(x 0, s) ∈ Wdom`. -/
theorem warpedIsotropicECurvaturePDE_of_isIsotropicECurvatureOn
    (hm : 2 ≤ m)
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {Ubar : Set (EuclideanSpace ℝ (Fin m))} (hUbar : IsOpen Ubar)
    (hA_cd : ContDiffOn ℝ ∞ Abar Ubar)
    {phi phis phiss : ℝ → ℝ → ℝ}
    {w ws wss wr wrs : ℝ → ℝ → ℝ} {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) Wdom)
    (hphi_pos : ∀ p ∈ Wdom, 0 < phi p.1 p.2)
    (hw_eq : ∀ p ∈ Wdom, w p.1 p.2 = (phi p.1 p.2) ^ 2)
    (hphis : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ phi p.1 s') (phis p.1 p.2) p.2)
    (hphiss : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ phis p.1 s') (phiss p.1 p.2) p.2)
    (hws : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    (hwss : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ ws p.1 s') (wss p.1 p.2) p.2)
    (hwr : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ w r' p.2) (wr p.1 p.2) p.1)
    (hwrs : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ ws r' p.2) (wrs p.1 p.2) p.1)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn (warpedFinslerOfPhi Abar phi) U)
    (hxbar_mem : ∀ x ∈ U, tailVec x ∈ Ubar)
    (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef)
    (hxW_all : ∀ x ∈ U, ∀ y : EuclideanSpace ℝ (Fin (m + 1)),
      tailVec y ≠ 0 → (x 0, warpedRatio Abar x y) ∈ Wdom)
    (hΛ : ∀ p ∈ Wdom, warpedLambda w ws wss p.1 p.2 ≠ 0)
    {Phis Phiss Phisss Psis Psiss Psisss : ℝ → ℝ → ℝ}
    (hPhis : ∀ p ∈ Wdom, HasDerivAt (warpedPhi w ws wss wr wrs p.1) (Phis p.1 p.2) p.2)
    (hPsis : ∀ p ∈ Wdom, HasDerivAt (warpedPsi w ws wss wr wrs p.1) (Psis p.1 p.2) p.2)
    (hPhiss : ∀ p ∈ Wdom, HasDerivAt (Phis p.1) (Phiss p.1 p.2) p.2)
    (hPsiss : ∀ p ∈ Wdom, HasDerivAt (Psis p.1) (Psiss p.1 p.2) p.2)
    (hPhisss : ∀ p ∈ Wdom, HasDerivAt (Phiss p.1) (Phisss p.1 p.2) p.2)
    (hPsisss : ∀ p ∈ Wdom, HasDerivAt (Psiss p.1) (Psisss p.1 p.2) p.2)
    {c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hiso : IsIsotropicECurvatureOn (warpedFinslerOfPhi Abar phi) U c)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ U) {s : ℝ} (hsW : (x 0, s) ∈ Wdom) :
    warpedIsotropicECurvaturePDE m phi phis
      (warpedSprayDivProfile m Phis (warpedPsi w ws wss wr wrs) Psis)
      (warpedSprayDivProfileS m Phiss Psis Psiss) c x s := by
  have hxbar : tailVec x ∈ Ubar := hxbar_mem x hx
  have hAx : (Abar (tailVec x)).PosDef := hA _ hxbar
  rcases exists_isUnit_transpose_mul_self_eq hAx with ⟨P, hP_unit, hP_eq⟩
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁]
  let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i₀ 1
  let e₁ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i₁ 1
  let Qmat : Matrix (Fin m) (Fin m) ℝ := hP_unit.unit⁻¹.val
  have hPQ : P * Qmat = 1 := hP_unit.mul_val_inv
  let ybar : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Qmat *ᵥ e₀.ofLp)
  let wbar : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Qmat *ᵥ e₁.ofLp)
  have hquad_pair : ∀ a b : EuclideanSpace ℝ (Fin m),
      (WithLp.toLp 2 (Qmat *ᵥ a.ofLp) : EuclideanSpace ℝ (Fin m)).ofLp ⬝ᵥ
        (Abar (tailVec x) *ᵥ (WithLp.toLp 2 (Qmat *ᵥ b.ofLp) : EuclideanSpace ℝ (Fin m)).ofLp) =
      a.ofLp ⬝ᵥ b.ofLp := fun a b ↦ by
    change (Qmat *ᵥ a.ofLp) ⬝ᵥ (Abar (tailVec x) *ᵥ (Qmat *ᵥ b.ofLp)) = a.ofLp ⬝ᵥ b.ofLp
    have hPq : ∀ v : Fin m → ℝ, P *ᵥ (Qmat *ᵥ v) = v := fun v ↦ by
      rw [mulVec_mulVec v P Qmat, hPQ, one_mulVec]
    calc (Qmat *ᵥ a.ofLp) ⬝ᵥ (Abar (tailVec x) *ᵥ (Qmat *ᵥ b.ofLp))
        = (Qmat *ᵥ a.ofLp) ⬝ᵥ ((Pᵀ * P) *ᵥ (Qmat *ᵥ b.ofLp)) := by rw [← hP_eq]
      _ = (Qmat *ᵥ a.ofLp) ⬝ᵥ (Pᵀ *ᵥ (P *ᵥ (Qmat *ᵥ b.ofLp))) := by
          rw [← mulVec_mulVec (Qmat *ᵥ b.ofLp) Pᵀ P]
      _ = ((Qmat *ᵥ a.ofLp) ᵥ* Pᵀ) ⬝ᵥ (P *ᵥ (Qmat *ᵥ b.ofLp)) := dotProduct_mulVec _ _ _
      _ = (P *ᵥ (Qmat *ᵥ a.ofLp)) ⬝ᵥ (P *ᵥ (Qmat *ᵥ b.ofLp)) := by rw [vecMul_transpose]
      _ = a.ofLp ⬝ᵥ b.ofLp := by rw [hPq, hPq]
  have hybar_quad : ybar.ofLp ⬝ᵥ (Abar (tailVec x) *ᵥ ybar.ofLp) = 1 := by
    rw [hquad_pair]; simp [e₀, EuclideanSpace.single]
  have hwbar_quad : wbar.ofLp ⬝ᵥ (Abar (tailVec x) *ᵥ wbar.ofLp) = 1 := by
    rw [hquad_pair]; simp [e₁, EuclideanSpace.single]
  have horth : ybar.ofLp ⬝ᵥ (Abar (tailVec x) *ᵥ wbar.ofLp) = 0 := by
    rw [hquad_pair]; simp [e₀, e₁, EuclideanSpace.single, hi₀₁]
  have hα_ybar : baseAlpha Abar (tailVec x) ybar = 1 := by
    rw [baseAlpha_apply, riemannianNorm_apply, hybar_quad, Real.sqrt_one]
  have hybar_ne : ybar ≠ 0 := fun h0 ↦ by
    rw [h0, baseAlpha_apply, riemannianNorm_zero] at hα_ybar
    norm_num at hα_ybar
  let y : EuclideanSpace ℝ (Fin (m + 1)) := joinVec s ybar
  have hty : tailVec y = ybar := tailVec_joinVec s ybar
  have hy_ne : y ≠ 0 := fun h0 ↦ hybar_ne (by
    have h0' : tailVecCLM y = 0 := by rw [h0, map_zero]
    rw [← hty]; exact h0')
  have hsr_y : warpedRatio Abar x y = s := by
    rw [warpedRatio_def, joinVec_apply_zero, hty, hα_ybar, div_one]
  let Ws : Set ℝ := {s' | (x 0, s') ∈ Wdom}
  have hWs : IsOpen Ws := (continuous_const.prodMk continuous_id).isOpen_preimage Wdom hWdom
  let Q := warpedSprayDivProfile m Phis (warpedPsi w ws wss wr wrs) Psis
  let Qs := warpedSprayDivProfileS m Phiss Psis Psiss
  have h1 := DFunLike.congr_fun (DFunLike.congr_fun (hiso x hx y hy_ne) (joinVec 0 wbar))
    (joinVec 0 wbar)
  have hmb : meanBerwaldCurvature (warpedFinslerOfPhi Abar phi) x y (joinVec 0 wbar)
      (joinVec 0 wbar) =
      (1 / 2 : ℝ) * (Q (x 0) s - s * Qs (x 0) s) := by
    rw [fderiv2_sprayDiv_warpedFinslerOfPhi_eq hUbar hA_cd hWdom hw_cd hphi_pos hw_eq
        hws hwss hwr hwrs hU hF hxW_all hx hxbar hA (hty ▸ hybar_ne) hΛ hPhis hPsis hPhiss hPsiss,
      fderiv2_on_fiber_orth hAx (hty ▸ hybar_ne) hWs (hsr_y.symm ▸ hsW)
        (fun s' hs' ↦ hasDerivAt_warpedSprayDivProfile m (hPhiss (x 0, s') hs')
          (hPsis (x 0, s') hs') (hPsiss (x 0, s') hs'))
        (hasDerivAt_warpedSprayDivProfileS m (hPhisss _ (hsr_y.symm ▸ hsW))
          (hPsiss _ (hsr_y.symm ▸ hsW)) (hPsisss _ (hsr_y.symm ▸ hsW)))
        wbar (hty ▸ horth)]
    rw [hty, hα_ybar, hsr_y, hwbar_quad]
    dsimp only [Q, Qs]; ring
  have hhess : fderiv ℝ (fderiv ℝ (warpedFinslerOfPhi Abar phi x)) y
      (joinVec 0 wbar) (joinVec 0 wbar) =
      phi (x 0) s - s * phis (x 0) s := by
    rw [fderiv2_warpedFinslerOfPhi_eq_raw Abar phi x y (hty ▸ hybar_ne),
      fderiv2_on_fiber_orth hAx (hty ▸ hybar_ne) hWs (hsr_y.symm ▸ hsW)
      (fun s' hs' ↦ hphis (x 0, s') hs') (hphiss _ (hsr_y.symm ▸ hsW)) wbar (hty ▸ horth),
      hty, hα_ybar, hsr_y, hwbar_quad]
    ring
  simp only [smul_apply, smul_eq_mul] at h1
  rw [hmb, hhess] at h1
  rw [warpedIsotropicECurvaturePDE_def]
  push_cast at h1
  linarith

/-- **Theorem 3.1 (full equivalence in dimension `n = m + 1 ≥ 3`).**
For a smooth warped product Finsler metric `F = ᾱ φ(r, s)` on `M = I × M̄` (`2 ≤ m`), `F` has
isotropic $E$-curvature with scalar factor `c(x)` if and only if
`Q(x₀, s) - s Q_s(x₀, s) = (m + 2) c(x) (φ(x₀, s) - s φ_s(x₀, s))`. -/
theorem isIsotropicECurvatureOn_warpedFinslerOfPhi_iff
    (hm : 2 ≤ m)
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {Ubar : Set (EuclideanSpace ℝ (Fin m))} (hUbar : IsOpen Ubar)
    (hA_cd : ContDiffOn ℝ ∞ Abar Ubar)
    {phi phis phiss : ℝ → ℝ → ℝ}
    {w ws wss wr wrs : ℝ → ℝ → ℝ} {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) Wdom)
    (hphi_pos : ∀ p ∈ Wdom, 0 < phi p.1 p.2)
    (hw_eq : ∀ p ∈ Wdom, w p.1 p.2 = (phi p.1 p.2) ^ 2)
    (hphis : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ phi p.1 s') (phis p.1 p.2) p.2)
    (hphiss : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ phis p.1 s') (phiss p.1 p.2) p.2)
    (hphiss_cont : ∀ r, ContinuousOn (phiss r) {s' | (r, s') ∈ Wdom})
    (hws : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    (hwss : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ ws p.1 s') (wss p.1 p.2) p.2)
    (hwr : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ w r' p.2) (wr p.1 p.2) p.1)
    (hwrs : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ ws r' p.2) (wrs p.1 p.2) p.1)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn (warpedFinslerOfPhi Abar phi) U)
    (hxbar_mem : ∀ x ∈ U, tailVec x ∈ Ubar)
    (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef)
    (hxW_all : ∀ x ∈ U, ∀ y : EuclideanSpace ℝ (Fin (m + 1)),
      tailVec y ≠ 0 → (x 0, warpedRatio Abar x y) ∈ Wdom)
    (hΛ : ∀ p ∈ Wdom, warpedLambda w ws wss p.1 p.2 ≠ 0)
    {Phis Phiss Phisss Psis Psiss Psisss : ℝ → ℝ → ℝ}
    (hPhis : ∀ p ∈ Wdom, HasDerivAt (warpedPhi w ws wss wr wrs p.1) (Phis p.1 p.2) p.2)
    (hPsis : ∀ p ∈ Wdom, HasDerivAt (warpedPsi w ws wss wr wrs p.1) (Psis p.1 p.2) p.2)
    (hPhiss : ∀ p ∈ Wdom, HasDerivAt (Phis p.1) (Phiss p.1 p.2) p.2)
    (hPsiss : ∀ p ∈ Wdom, HasDerivAt (Psis p.1) (Psiss p.1 p.2) p.2)
    (hPhisss : ∀ p ∈ Wdom, HasDerivAt (Phiss p.1) (Phisss p.1 p.2) p.2)
    (hPsisss : ∀ p ∈ Wdom, HasDerivAt (Psiss p.1) (Psisss p.1 p.2) p.2)
    (hPhisss_cont : ∀ r, ContinuousOn (Phisss r) {s' | (r, s') ∈ Wdom})
    (hPsiss_cont : ∀ r, ContinuousOn (Psiss r) {s' | (r, s') ∈ Wdom})
    (hPsisss_cont : ∀ r, ContinuousOn (Psisss r) {s' | (r, s') ∈ Wdom})
    (c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :
    IsIsotropicECurvatureOn (warpedFinslerOfPhi Abar phi) U c ↔
      ∀ x ∈ U, ∀ s, (x 0, s) ∈ Wdom →
        warpedIsotropicECurvaturePDE m phi phis
          (warpedSprayDivProfile m Phis (warpedPsi w ws wss wr wrs) Psis)
          (warpedSprayDivProfileS m Phiss Psis Psiss) c x s :=
  ⟨fun hiso x hx s hsW ↦
      warpedIsotropicECurvaturePDE_of_isIsotropicECurvatureOn hm hUbar hA_cd hWdom hw_cd
        hphi_pos hw_eq hphis hphiss hws hwss hwr hwrs hU hF hxbar_mem hA hxW_all hΛ
        hPhis hPsis hPhiss hPsiss hPhisss hPsisss hiso hx hsW,
   fun hpde ↦
      isIsotropicECurvatureOn_warpedFinslerOfPhi_of_pde (by omega) hUbar hA_cd hWdom hw_cd
        hphi_pos hw_eq hphis hphiss hphiss_cont hws hwss hwr hwrs hU hF hxbar_mem hA hxW_all hΛ
        hPhis hPsis hPhiss hPsiss hPhisss hPsisss hPhisss_cont hPsiss_cont hPsisss_cont hpde⟩

end IsotropicECurvatureWarped

end Papers.arxiv_2011_12045

