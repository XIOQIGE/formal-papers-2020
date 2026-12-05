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

public import Papers.arxiv_2011_12045.VolumeForms

import PaperLib.Geometry.Finsler.Duality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Isotropic $S$-Curvature, Equivalence with Isotropic $E$-Curvature, and Witnesses

Characterization of isotropic $S$-curvature of warped product Finsler metrics via the radial ODE
`Φ_s(x₀, s) + (m + 1) Ψ(x₀, s) - s Ψ_s(x₀, s) + g(x₀) s = (m + 2) c(x) φ(x₀, s)` (Theorem 3.2),
the main equivalence between isotropic $S$-curvature and isotropic $E$-curvature (Theorem 1.1),
intended-domain non-vacuity witnesses, and compiling counterexamples documenting source
discrepancies.

## Main declarations

- **Isotropic $S$-curvature ODE (Theorem 3.2 / `\label{eqn23}`)**:
  `warpedIsotropicSCurvatureODE`, `sCurvatureWith_warpedDensity`,
  `isIsotropicSCurvatureOn_warpedDensity_iff`, `isIsotropicSCurvatureOn_busemannHausdorff_iff`,
  `isIsotropicSCurvatureOn_holmesThompson_iff`.
- **Main equivalence (Theorem 1.1 / `\label{th01}`)**:
  `isIsotropicSCurvatureOn_implies_isIsotropicECurvatureOn_warped`,
  `isIsotropicECurvatureOn_implies_exists_warpedDensity_isotropicSCurvature`,
  `isIsotropicECurvatureOn_iff_isIsotropicSCurvatureOn_warpedDensity`.
- **Intended-domain witnesses & source-discrepancy counterexamples**:
  `nonRiemannian_warped_nonvacuity_witness`, `errata_det_prefactor_counterexample`,
  `errata_X_formula_counterexample`, `errata_sum_svj_counterexample`,
  `errata_bh_fraction_counterexample`, `errata_g_factor_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2011.12045`):
  - Theorem 3.2 (`\eqref{eqn23}`, lines 325--358): `warpedIsotropicSCurvatureODE`,
    `sCurvatureWith_warpedDensity`, `isIsotropicSCurvatureOn_warpedDensity_iff`,
    `isIsotropicSCurvatureOn_busemannHausdorff_iff`, `isIsotropicSCurvatureOn_holmesThompson_iff`.
  - Theorem 1.1 (`\label{th01}`, lines 62--64 and 360--381):
    `isIsotropicSCurvatureOn_implies_isIsotropicECurvatureOn_warped`,
    `isIsotropicECurvatureOn_implies_exists_warpedDensity_isotropicSCurvature`,
    `isIsotropicECurvatureOn_iff_isIsotropicSCurvatureOn_warpedDensity`.

## Formalization notes

- In Theorem 3.2 (`\eqref{eqn23}`, lines 325--358), because `\sum_{j=2}^n s_{v^j} v^j = -s` rather
  than `0`, the spray-divergence profile is `Q = Φ_s + (m + 1) Ψ - s Ψ_s` rather than `Φ_s + n Ψ`.
- In Theorem 3.2 (lines 330, 355) and Theorem 1.1 (line 380), `g(r)` is printed as
  `-r k'(r) / k(r)`; the exact logarithmic derivative of `k(r) \sigma_{\bar{\alpha}}` along `v`
  gives `g(r) = -k'(r) / k(r)` without the extra factor of `r`, and Theorem 1.1's converse holds
  for the warped density `k(r) \sigma_{\bar{\alpha}}` associated with the integration constant
  `g(r) = -k'(r) / k(r)`.
- In Theorem 1.1's converse (line 373), `\frac{\partial}{\partial s}(\frac{\phi_s}{s})` is a
  typographical misprint for `\frac{\partial}{\partial s}(\frac{\phi}{s})`.
  See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Set Matrix MeasureTheory intervalIntegral FinslerGeometry
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Operator

namespace Papers.arxiv_2011_12045

/-! ### 1. Isotropic $S$-Curvature Radial ODE (Theorem 3.2) -/

section IsotropicSCurvature

variable {m : ℕ}

/-- The isotropic $S$-curvature radial ODE (`\eqref{eqn23}` in Theorem 3.2):
`Φ_s(x₀, s) + (m + 1) Ψ(x₀, s) - s Ψ_s(x₀, s) + g(x₀) s = (m + 2) c(x) φ(x₀, s)`,
where `n = m + 1` and `g(r) = -k'(r) / k(r)`. -/
def warpedIsotropicSCurvatureODE (m : ℕ) (phi : ℝ → ℝ → ℝ)
    (Phis Psi Psis : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) (s : ℝ) : Prop :=
  Phis (x 0) s + (m + 1 : ℝ) * Psi (x 0) s - s * Psis (x 0) s + g (x 0) * s =
    (m + 2 : ℝ) * c x * phi (x 0) s

/-- Definitional formula for `warpedIsotropicSCurvatureODE`. -/
theorem warpedIsotropicSCurvatureODE_def (m : ℕ) (phi : ℝ → ℝ → ℝ)
    (Phis Psi Psis : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) (s : ℝ) :
    warpedIsotropicSCurvatureODE m phi Phis Psi Psis g c x s =
      (Phis (x 0) s + (m + 1 : ℝ) * Psi (x 0) s - s * Psis (x 0) s + g (x 0) * s =
        (m + 2 : ℝ) * c x * phi (x 0) s) := rfl

/-- Characterization of `warpedIsotropicSCurvatureODE`. -/
@[simp, grind =]
theorem warpedIsotropicSCurvatureODE_iff (m : ℕ) (phi : ℝ → ℝ → ℝ)
    (Phis Psi Psis : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) (s : ℝ) :
    warpedIsotropicSCurvatureODE m phi Phis Psi Psis g c x s ↔
      Phis (x 0) s + (m + 1 : ℝ) * Psi (x 0) s - s * Psis (x 0) s + g (x 0) * s =
        (m + 2 : ℝ) * c x * phi (x 0) s := Iff.rfl

private lemma contDiffOn_sqrt_det_tailVec
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {Ubar : Set (EuclideanSpace ℝ (Fin m))}
    (hA_cd : ContDiffOn ℝ ∞ Abar Ubar)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hxbar_mem : ∀ x ∈ U, tailVec x ∈ Ubar)
    (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef) :
    ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
      Real.sqrt (Abar (tailVec z)).det) U := by
  have hA_comp : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ Abar (tailVec z)) U :=
    hA_cd.comp tailVecCLM.contDiff.contDiffOn hxbar_mem
  exact (((Matrix.contDiff_det (𝕜 := ℝ) (n := Fin m) (r := ∞)).comp_contDiffOn hA_comp).of_le
    (by simp)).sqrt fun z hz ↦ (hA _ (hxbar_mem z hz)).det_pos.ne'

/-- **$S$-curvature formula for a warped product Finsler metric
(`\eqref{eqn24}`--`\eqref{eqn25}`).**
For `F = ᾱ φ(r, s)` and any positive `C^1` warped volume density `σ(x) = k(x₀) √det(Abar(x̄))`,
`S_σ(x, y) = ᾱ(x̄, ȳ) (Φ_s(x₀, s) + (m + 1) Ψ(x₀, s) - s Ψ_s(x₀, s) - (k'(x₀)/k(x₀)) s)`
whenever `ȳ ≠ 0`. -/
theorem sCurvatureWith_warpedDensity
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
    {I : Set ℝ} {k k' : ℝ → ℝ}
    (hk_cd : ContDiffOn ℝ 1 k I) (hk_pos : ∀ r ∈ I, 0 < k r)
    (hk_deriv : ∀ r ∈ I, HasDerivAt k (k' r) r)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn (warpedFinslerOfPhi Abar phi) U)
    (hxI_mem : ∀ x ∈ U, x 0 ∈ I)
    (hxbar_mem : ∀ x ∈ U, tailVec x ∈ Ubar)
    (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef)
    (hxW_all : ∀ x ∈ U, ∀ y : EuclideanSpace ℝ (Fin (m + 1)),
      tailVec y ≠ 0 → (x 0, warpedRatio Abar x y) ∈ Wdom)
    (hΛ : ∀ p ∈ Wdom, warpedLambda w ws wss p.1 p.2 ≠ 0)
    {Phis Psis : ℝ → ℝ → ℝ}
    (hPhis : ∀ p ∈ Wdom, HasDerivAt (warpedPhi w ws wss wr wrs p.1) (Phis p.1 p.2) p.2)
    (hPsis : ∀ p ∈ Wdom, HasDerivAt (warpedPsi w ws wss wr wrs p.1) (Psis p.1 p.2) p.2)
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ U) (hy : tailVec y ≠ 0) :
    sCurvatureWith (fun z ↦ k (z 0) * Real.sqrt (Abar (tailVec z)).det)
      (warpedFinslerOfPhi Abar phi) x y =
      baseAlpha Abar (tailVec x) (tailVec y) *
        (Phis (x 0) (warpedRatio Abar x y) +
          (m + 1 : ℝ) * warpedPsi w ws wss wr wrs (x 0) (warpedRatio Abar x y) -
          warpedRatio Abar x y * Psis (x 0) (warpedRatio Abar x y) -
          (k' (x 0) / k (x 0)) * warpedRatio Abar x y) := by
  have hxI : x 0 ∈ I := hxI_mem x hx
  have hxbar : tailVec x ∈ Ubar := hxbar_mem x hx
  have hAx : (Abar (tailVec x)).PosDef := hA _ hxbar
  have hxW : (x 0, warpedRatio Abar x y) ∈ Wdom := hxW_all x hx y hy
  have hy_ne : y ≠ 0 := fun h0 ↦ hy (by
    have h0' : tailVecCLM y = 0 := by rw [h0, map_zero]
    exact h0')
  have hw_nonneg : ∀ p ∈ Wdom, 0 ≤ w p.1 p.2 := fun p hp ↦ by
    rw [hw_eq p hp]; exact sq_nonneg _
  have hF_congr : ∀ z ∈ U, warpedFinslerOfPhi Abar phi z = warpedFinslerOfW Abar w z := by
    intro z hz
    have hAz : (Abar (tailVec z)).PosDef := hA _ (hxbar_mem z hz)
    have hα_pos : 0 < baseAlpha Abar (tailVec z) (tailVec y) :=
      riemannianNorm_pos hAz hy
    have hW_all_s : ∀ s : ℝ, (z 0, s) ∈ Wdom := fun s ↦ by
      have hmem := hxW_all z hz (joinVec (s * baseAlpha Abar (tailVec z) (tailVec y)) (tailVec y))
        (by rwa [tailVec_joinVec])
      have hsr : warpedRatio Abar z
          (joinVec (s * baseAlpha Abar (tailVec z) (tailVec y)) (tailVec y)) = s := by
        rw [warpedRatio_def, joinVec_apply_zero, tailVec_joinVec,
          mul_div_cancel_right₀ _ hα_pos.ne']
      rwa [hsr] at hmem
    ext v
    by_cases hyv : tailVec v = 0
    · simp only [warpedFinslerOfPhi_def, warpedFinslerOfW_def, hyv, ↓reduceIte]
      have hfn : (fun s ↦ Real.sqrt (w (z 0) s) / s) = fun s ↦ phi (z 0) s / s := by
        ext s; rw [hw_eq _ (hW_all_s s), Real.sqrt_sq (hphi_pos _ (hW_all_s s)).le]
      have hfn_neg : (fun s ↦ Real.sqrt (w (z 0) s) / (-s)) = fun s ↦ phi (z 0) s / (-s) := by
        ext s; rw [hw_eq _ (hW_all_s s), Real.sqrt_sq (hphi_pos _ (hW_all_s s)).le]
      rw [hfn, hfn_neg]
    · have hp := hxW_all z hz v hyv
      rw [warpedFinslerOfW_eq_warpedFinslerOfPhi, warpedFinslerOfPhi_of_tailVec_ne_zero hyv,
        warpedFinslerOfPhi_of_tailVec_ne_zero hyv, hw_eq _ hp, Real.sqrt_sq (hphi_pos _ hp).le]
  have hFw : IsSmoothFinslerMetricOn (warpedFinslerOfW Abar w) U :=
    ⟨hF.1.congr fun p hp ↦ (congrFun (hF_congr p.1 hp.1) p.2).symm,
     fun z hz ↦ (hF_congr z hz) ▸ hF.2 z hz⟩
  have hsd : sprayDiv (warpedFinslerOfPhi Abar phi) x = sprayDiv (warpedFinslerOfW Abar w) x := by
    have hG : sprayCoeff (warpedFinslerOfPhi Abar phi) x =
        sprayCoeff (warpedFinslerOfW Abar w) x := by
      ext v
      have hpos : posDerivHalfSq (warpedFinslerOfPhi Abar phi) x v =
          posDerivHalfSq (warpedFinslerOfW Abar w) x v := by
        have hev : (fun z ↦ halfSq (warpedFinslerOfPhi Abar phi z) v) =ᶠ[𝓝 x]
            fun z ↦ halfSq (warpedFinslerOfW Abar w z) v := by
          filter_upwards [hU.mem_nhds hx] with z hz
          rw [halfSq_apply, halfSq_apply, hF_congr z hz]
        rw [posDerivHalfSq_def, posDerivHalfSq_def, hev.fderiv_eq]
      have hvel_ev : (fun z ↦ velDerivHalfSq (warpedFinslerOfPhi Abar phi) z v) =ᶠ[𝓝 x]
          fun z ↦ velDerivHalfSq (warpedFinslerOfW Abar w) z v := by
        filter_upwards [hU.mem_nhds hx] with z hz
        rw [velDerivHalfSq_def, velDerivHalfSq_def, halfSq_def, halfSq_def, hF_congr z hz]
      have hmat : fundamentalMatrix (warpedFinslerOfPhi Abar phi x) v =
          fundamentalMatrix (warpedFinslerOfW Abar w x) v := by
        rw [fundamentalMatrix_def, fundamentalMatrix_def, fundamentalTensor_def,
          fundamentalTensor_def, halfSq_def, halfSq_def, hF_congr x hx]
      rw [sprayCoeff_apply, sprayCoeff_apply, hmat, sprayRHS_def, sprayRHS_def, hpos,
        hvel_ev.fderiv_eq]
    ext y'
    rw [sprayDiv_apply, sprayDiv_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [nonlinearConn_apply, nonlinearConn_apply, hG]
  let σ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦ k (z 0) * Real.sqrt (Abar (tailVec z)).det
  have hdet_cd := contDiffOn_sqrt_det_tailVec hA_cd hxbar_mem hA
  have hproj0 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).contDiff.of_le le_top
  have hk_comp : ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ k (z 0)) U :=
    hk_cd.comp hproj0.contDiffOn hxI_mem
  have hσ_cd : ContDiffOn ℝ 1 σ U := hk_comp.mul hdet_cd
  have hσ_pos : ∀ z ∈ U, 0 < σ z := fun z hz ↦
    mul_pos (hk_pos _ (hxI_mem z hz)) (Real.sqrt_pos.mpr (hA _ (hxbar_mem z hz)).det_pos)
  have hlog_eq : (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ Real.log (σ z)) =ᶠ[𝓝 x]
      fun z ↦ Real.log (k (z 0)) + Real.log (Real.sqrt (Abar (tailVec z)).det) := by
    filter_upwards [hU.mem_nhds hx] with z hz
    rw [Real.log_mul (hk_pos _ (hxI_mem z hz)).ne'
      (Real.sqrt_pos.mpr (hA _ (hxbar_mem z hz)).det_pos).ne']
  let proj0 : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin (m + 1))
  have hk_log_d : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ Real.log (k (z 0)))
      (((k' (x 0) / k (x 0))) • proj0) x := by
    have h1 : HasDerivAt (fun r ↦ Real.log (k r)) (k' (x 0) / k (x 0)) (x 0) := by
      convert (hk_deriv (x 0) hxI).log (hk_pos (x 0) hxI).ne' using 1
    exact h1.comp_hasFDerivAt x proj0.hasFDerivAt
  have hdet_log_d : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
      Real.log (Real.sqrt (Abar (tailVec z)).det))
      ((fderiv ℝ (fun zbar ↦ Real.log (Real.sqrt (Abar zbar).det)) (tailVec x)).comp
        tailVecCLM) x := by
    have h1 : DifferentiableAt ℝ (fun zbar ↦ Real.log (Real.sqrt (Abar zbar).det)) (tailVec x) := by
      have hcd_base : ContDiffOn ℝ 1 (fun zbar ↦ Real.sqrt (Abar zbar).det) Ubar :=
        (((Matrix.contDiff_det (𝕜 := ℝ) (n := Fin m) (r := ∞)).comp_contDiffOn hA_cd).of_le
          (by simp)).sqrt fun zbar hzbar ↦ (hA _ hzbar).det_pos.ne'
      exact ((hcd_base.log fun zbar hzbar ↦
        (Real.sqrt_pos.mpr (hA _ hzbar).det_pos).ne').contDiffAt
        (hUbar.mem_nhds hxbar)).differentiableAt one_ne_zero
    exact h1.hasFDerivAt.comp x tailVecCLM.hasFDerivAt
  rw [sCurvatureWith_eq_sprayDiv_sub hU hF hσ_cd hσ_pos hx hy_ne, congrFun hsd y,
    sprayDiv_warpedFinslerOfW hUbar hA_cd hWdom hw_cd hw_nonneg hws hwss hwr hwrs hU hFw
      hx hxbar hA hy hxW hΛ (hPhis _ hxW) (hPsis _ hxW),
    hlog_eq.fderiv_eq, fderiv_fun_add hk_log_d.differentiableAt hdet_log_d.differentiableAt,
    hk_log_d.fderiv, hdet_log_d.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, tailVecCLM_apply]
  change sprayDiv (fun xbar ybar ↦ baseAlpha Abar xbar ybar) (tailVec x) (tailVec y) +
      baseAlpha Abar (tailVec x) (tailVec y) *
        warpedSprayDivProfile m Phis (warpedPsi w ws wss wr wrs) Psis
          (x 0) (warpedRatio Abar x y) -
      (k' (x 0) / k (x 0) * y 0 +
        fderiv ℝ (fun zbar ↦ Real.log (Real.sqrt (Abar zbar).det)) (tailVec x) (tailVec y)) = _
  rw [← sprayDiv_riemannianMetric hUbar hA_cd hA hxbar hy, warpedSprayDivProfile_def]
  have hy0 : y 0 = baseAlpha Abar (tailVec x) (tailVec y) * warpedRatio Abar x y := by
    have hα_pos : 0 < baseAlpha Abar (tailVec x) (tailVec y) := riemannianNorm_pos hAx hy
    rw [warpedRatio_def, mul_div_cancel₀ _ hα_pos.ne']
  rw [hy0]
  simp only [baseAlpha_apply]
  ring

/-- **Theorem 3.2 (`\eqref{eqn23}`, general warped volume density).**
For a smooth warped product Finsler metric `F = ᾱ φ(r, s)` in dimension `n = m + 1` (`1 ≤ m`)
and a positive `C^1` warped volume density `σ(x) = k(x₀) √det(Abar(x̄))`, `F` has isotropic
$S$-curvature with scalar factor `c(x)` on `U` if and only if
`Φ_s(x₀, s) + (m + 1) Ψ(x₀, s) - s Ψ_s(x₀, s) + g(x₀) s = (m + 2) c(x) φ(x₀, s)` with
`g(r) = -k'(r) / k(r)`. -/
theorem isIsotropicSCurvatureOn_warpedDensity_iff
    (hm : 1 ≤ m)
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
    {I : Set ℝ} {k k' : ℝ → ℝ}
    (hk_cd : ContDiffOn ℝ 1 k I) (hk_pos : ∀ r ∈ I, 0 < k r)
    (hk_deriv : ∀ r ∈ I, HasDerivAt k (k' r) r)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn (warpedFinslerOfPhi Abar phi) U)
    (hxI_mem : ∀ x ∈ U, x 0 ∈ I)
    (hxbar_mem : ∀ x ∈ U, tailVec x ∈ Ubar)
    (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef)
    (hxW_all : ∀ x ∈ U, ∀ y : EuclideanSpace ℝ (Fin (m + 1)),
      tailVec y ≠ 0 → (x 0, warpedRatio Abar x y) ∈ Wdom)
    (hΛ : ∀ p ∈ Wdom, warpedLambda w ws wss p.1 p.2 ≠ 0)
    {Phis Psis : ℝ → ℝ → ℝ}
    (hPhis : ∀ p ∈ Wdom, HasDerivAt (warpedPhi w ws wss wr wrs p.1) (Phis p.1 p.2) p.2)
    (hPsis : ∀ p ∈ Wdom, HasDerivAt (warpedPsi w ws wss wr wrs p.1) (Psis p.1 p.2) p.2)
    (c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :
    IsIsotropicSCurvatureOn (fun z ↦ k (z 0) * Real.sqrt (Abar (tailVec z)).det)
      (warpedFinslerOfPhi Abar phi) U c ↔
      ∀ x ∈ U, ∀ s, (x 0, s) ∈ Wdom →
        warpedIsotropicSCurvatureODE m phi Phis (warpedPsi w ws wss wr wrs) Psis
          (fun r ↦ -(k' r / k r)) c x s := by
  let σ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦ k (z 0) * Real.sqrt (Abar (tailVec z)).det
  have hdet_cd := contDiffOn_sqrt_det_tailVec hA_cd hxbar_mem hA
  have hproj0 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).contDiff.of_le le_top
  have hk_comp : ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ k (z 0)) U :=
    hk_cd.comp hproj0.contDiffOn hxI_mem
  have hσ_cd : ContDiffOn ℝ 1 σ U := hk_comp.mul hdet_cd
  have hσ_pos : ∀ z ∈ U, 0 < σ z := fun z hz ↦
    mul_pos (hk_pos _ (hxI_mem z hz)) (Real.sqrt_pos.mpr (hA _ (hxbar_mem z hz)).det_pos)
  constructor
  · intro hiso x hx s hsW
    have hxbar : tailVec x ∈ Ubar := hxbar_mem x hx
    have hAx : (Abar (tailVec x)).PosDef := hA _ hxbar
    rcases exists_isUnit_transpose_mul_self_eq hAx with ⟨P, hP_unit, hP_eq⟩
    let Qmat : Matrix (Fin m) (Fin m) ℝ := hP_unit.unit⁻¹.val
    have hPQ : P * Qmat = 1 := hP_unit.mul_val_inv
    let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, by omega⟩ 1
    let ybar : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Qmat *ᵥ e₀.ofLp)
    have hα_ybar : baseAlpha Abar (tailVec x) ybar = 1 := by
      rw [baseAlpha_apply, riemannianNorm_apply]
      have hPq : P *ᵥ (Qmat *ᵥ e₀.ofLp) = e₀.ofLp := by
        rw [mulVec_mulVec _ P Qmat, hPQ, one_mulVec]
      have hquad : ybar.ofLp ⬝ᵥ (Abar (tailVec x) *ᵥ ybar.ofLp) = 1 := by
        change (Qmat *ᵥ e₀.ofLp) ⬝ᵥ (Abar (tailVec x) *ᵥ (Qmat *ᵥ e₀.ofLp)) = 1
        calc (Qmat *ᵥ e₀.ofLp) ⬝ᵥ (Abar (tailVec x) *ᵥ (Qmat *ᵥ e₀.ofLp))
            = (Qmat *ᵥ e₀.ofLp) ⬝ᵥ ((Pᵀ * P) *ᵥ (Qmat *ᵥ e₀.ofLp)) := by rw [← hP_eq]
          _ = (Qmat *ᵥ e₀.ofLp) ⬝ᵥ (Pᵀ *ᵥ (P *ᵥ (Qmat *ᵥ e₀.ofLp))) := by
                rw [← mulVec_mulVec _ Pᵀ P]
          _ = ((Qmat *ᵥ e₀.ofLp) ᵥ* Pᵀ) ⬝ᵥ (P *ᵥ (Qmat *ᵥ e₀.ofLp)) := dotProduct_mulVec _ _ _
          _ = (P *ᵥ (Qmat *ᵥ e₀.ofLp)) ⬝ᵥ (P *ᵥ (Qmat *ᵥ e₀.ofLp)) := by rw [vecMul_transpose]
          _ = e₀.ofLp ⬝ᵥ e₀.ofLp := by rw [hPq]
          _ = 1 := by simp [e₀, EuclideanSpace.single]
      rw [hquad, Real.sqrt_one]
    have hybar_ne : ybar ≠ 0 := fun h0 ↦ by
      rw [h0, baseAlpha_apply, riemannianNorm_zero] at hα_ybar
      norm_num at hα_ybar
    let y : EuclideanSpace ℝ (Fin (m + 1)) := joinVec s ybar
    have hty : tailVec y = ybar := tailVec_joinVec s ybar
    have hy_ne : y ≠ 0 := fun h0 ↦ hybar_ne (by
      have h0' : tailVecCLM y = 0 := by rw [h0, map_zero]
      rw [← hty]; exact h0')
    have hsr : warpedRatio Abar x y = s := by
      rw [warpedRatio_def, joinVec_apply_zero, hty, hα_ybar, div_one]
    have hS := hiso x hx y hy_ne
    rw [sCurvatureWith_warpedDensity hUbar hA_cd hWdom hw_cd hphi_pos hw_eq hws hwss hwr hwrs
          hk_cd hk_pos hk_deriv hU hF hxI_mem hxbar_mem hA hxW_all hΛ hPhis hPsis hx
          (hty ▸ hybar_ne),
        warpedFinslerOfPhi_of_tailVec_ne_zero (hty ▸ hybar_ne)] at hS
    simp only [hty, hα_ybar, hsr, one_mul] at hS
    rw [warpedIsotropicSCurvatureODE_def]
    push_cast at hS ⊢
    linarith
  · intro hode x hx
    have hxbar : tailVec x ∈ Ubar := hxbar_mem x hx
    have hAx : (Abar (tailVec x)).PosDef := hA _ hxbar
    have heq_on_tail : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), tailVec y ≠ 0 →
        sCurvatureWith σ (warpedFinslerOfPhi Abar phi) x y =
          ((m + 1 : ℕ) + 1 : ℝ) * c x * warpedFinslerOfPhi Abar phi x y := by
      intro y hy
      have hxW : (x 0, warpedRatio Abar x y) ∈ Wdom := hxW_all x hx y hy
      rw [sCurvatureWith_warpedDensity hUbar hA_cd hWdom hw_cd hphi_pos hw_eq hws hwss hwr hwrs
            hk_cd hk_pos hk_deriv hU hF hxI_mem hxbar_mem hA hxW_all hΛ hPhis hPsis hx hy,
          warpedFinslerOfPhi_of_tailVec_ne_zero hy]
      have h1 := hode x hx (warpedRatio Abar x y) hxW
      rw [warpedIsotropicSCurvatureODE_def] at h1
      push_cast
      calc baseAlpha Abar (tailVec x) (tailVec y) *
            (Phis (x 0) (warpedRatio Abar x y) +
              (m + 1 : ℝ) * warpedPsi w ws wss wr wrs (x 0) (warpedRatio Abar x y) -
              warpedRatio Abar x y * Psis (x 0) (warpedRatio Abar x y) -
              k' (x 0) / k (x 0) * warpedRatio Abar x y)
          = baseAlpha Abar (tailVec x) (tailVec y) *
              (Phis (x 0) (warpedRatio Abar x y) +
                (m + 1 : ℝ) * warpedPsi w ws wss wr wrs (x 0) (warpedRatio Abar x y) -
                warpedRatio Abar x y * Psis (x 0) (warpedRatio Abar x y) +
                -(k' (x 0) / k (x 0)) * warpedRatio Abar x y) := by ring
        _ = baseAlpha Abar (tailVec x) (tailVec y) *
              ((m + 2 : ℝ) * c x * phi (x 0) (warpedRatio Abar x y)) := by rw [h1]
        _ = ((m : ℝ) + 1 + 1) * c x *
              (baseAlpha Abar (tailVec x) (tailVec y) * phi (x 0) (warpedRatio Abar x y)) := by ring
    have hcont_lhs : ContinuousOn (sCurvatureWith σ (warpedFinslerOfPhi Abar phi) x)
        ({(0 : EuclideanSpace ℝ (Fin (m + 1)))}ᶜ) := by
      let L : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
        fderiv ℝ (fun z ↦ Real.log (σ z)) x
      refine (((hF.contDiffOn_sprayDiv hU hx).continuousOn.sub L.continuous.continuousOn)).congr
        fun y hy ↦ ?_
      exact sCurvatureWith_eq_sprayDiv_sub hU hF hσ_cd hσ_pos hx hy
    have hcont_rhs : ContinuousOn
        (fun y ↦ ((m + 1 : ℕ) + 1 : ℝ) * c x * warpedFinslerOfPhi Abar phi x y)
        ({(0 : EuclideanSpace ℝ (Fin (m + 1)))}ᶜ) :=
      (continuousOn_const (c := ((m + 1 : ℕ) + 1 : ℝ) * c x)).mul
        (hF.2 x hx).continuous.continuousOn
    intro y hy
    have hex_seq : ∃ u : ℕ → EuclideanSpace ℝ (Fin (m + 1)),
        (∀ k, tailVec (u k) ≠ 0) ∧ Tendsto u atTop (𝓝 y) := by
      by_cases hty : tailVec y = 0
      · let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, by omega⟩ 1
        have he₀ : e₀ ≠ 0 := fun h0 ↦ by
          have h := congrFun (congrArg WithLp.ofLp h0) ⟨0, by omega⟩
          simp [e₀, EuclideanSpace.single] at h
        refine ⟨fun k ↦ joinVec (y 0) ((1 / ((k : ℝ) + 1)) • e₀), fun k ↦ ?_, ?_⟩
        · rw [tailVec_joinVec]
          exact smul_ne_zero (one_div_ne_zero (by positivity)) he₀
        · rw [← tendsto_sub_nhds_zero_iff]
          have hsub : (fun k : ℕ ↦ joinVec (y 0) ((1 / ((k : ℝ) + 1)) • e₀) - y) =
              fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) • joinVec (0 : ℝ) e₀ := by
            ext k i
            refine Fin.cases ?_ (fun j ↦ ?_) i
            · simp
            · have hj : tailVec y j = 0 := congrFun (congrArg WithLp.ofLp hty) j
              rw [tailVec_apply] at hj
              simp [hj]
          rw [hsub]
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const
            (joinVec (0 : ℝ) e₀)
      · exact ⟨fun _ ↦ y, fun _ ↦ hty, tendsto_const_nhds⟩
    rcases hex_seq with ⟨u, hu_mem, hu_lim⟩
    have h_ev : ∀ᶠ k in atTop, u k ∈ ({(0 : EuclideanSpace ℝ (Fin (m + 1)))}ᶜ : Set _) :=
      hu_lim.eventually (isOpen_compl_singleton.mem_nhds hy)
    have h_lim_lhs :
        Tendsto (fun k ↦ sCurvatureWith σ (warpedFinslerOfPhi Abar phi) x (u k))
          atTop (𝓝 (sCurvatureWith σ (warpedFinslerOfPhi Abar phi) x y)) :=
      (hcont_lhs y hy).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim h_ev)
    have h_lim_rhs :
        Tendsto (fun k ↦ ((m + 1 : ℕ) + 1 : ℝ) * c x * warpedFinslerOfPhi Abar phi x (u k))
          atTop (𝓝 (((m + 1 : ℕ) + 1 : ℝ) * c x * warpedFinslerOfPhi Abar phi x y)) :=
      (hcont_rhs y hy).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim h_ev)
    have h_eq_seq :
        (fun k ↦ sCurvatureWith σ (warpedFinslerOfPhi Abar phi) x (u k)) =
        (fun k ↦ ((m + 1 : ℕ) + 1 : ℝ) * c x * warpedFinslerOfPhi Abar phi x (u k)) :=
      funext fun k ↦ heq_on_tail (u k) (hu_mem k)
    rw [h_eq_seq] at h_lim_lhs
    exact tendsto_nhds_unique h_lim_lhs h_lim_rhs

private lemma sCurvatureWith_congr_sigma {n : ℕ}
    {σ₁ σ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hσ : ∀ z ∈ U, σ₁ z = σ₂ z)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    sCurvatureWith σ₁ F x y = sCurvatureWith σ₂ F x y := by
  have heq : Function.uncurry (distortionWith σ₁ F) =ᶠ[𝓝 (x, y)]
      Function.uncurry (distortionWith σ₂ F) := by
    filter_upwards [(hU.prod isOpen_univ).mem_nhds
      (show (x, y) ∈ U ×ˢ univ from ⟨hx, mem_univ y⟩)] with p hp
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, distortionWith_def,
      distortionWith_def, hσ p.1 hp.1]
  rw [sCurvatureWith_def, sCurvatureWith_def, heq.fderiv_eq]

/-- **Theorem 3.2 (Busemann--Hausdorff volume form `dV_{BH}`).**
For a smooth warped product Finsler metric `F = ᾱ φ(r, s)` with `C^1` radial Busemann--Hausdorff
factor `k_{BH}(r) = warpedBHFactor m phi r`, `F` has isotropic $S$-curvature with respect to
`dV_{BH}` with scalar factor `c(x)` if and only if
`Φ_s + (m + 1) Ψ - s Ψ_s + g_{BH}(r) s = (m + 2) c(x) φ` where
`g_{BH}(r) = -k_{BH}'(r) / k_{BH}(r)`. -/
theorem isIsotropicSCurvatureOn_busemannHausdorff_iff
    (hm : 1 ≤ m)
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
    {I : Set ℝ} {kBH' : ℝ → ℝ}
    (hk_cd : ContDiffOn ℝ 1 (warpedBHFactor m phi) I)
    (hk_pos : ∀ r ∈ I, 0 < warpedBHFactor m phi r)
    (hk_deriv : ∀ r ∈ I, HasDerivAt (warpedBHFactor m phi) (kBH' r) r)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn (warpedFinslerOfPhi Abar phi) U)
    (hxI_mem : ∀ x ∈ U, x 0 ∈ I)
    (hxbar_mem : ∀ x ∈ U, tailVec x ∈ Ubar)
    (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef)
    (hxW_all : ∀ x ∈ U, ∀ y : EuclideanSpace ℝ (Fin (m + 1)),
      tailVec y ≠ 0 → (x 0, warpedRatio Abar x y) ∈ Wdom)
    (hphi_all_cont : ∀ x ∈ U, Continuous (phi (x 0)))
    (hphi_all_pos : ∀ x ∈ U, ∀ s : ℝ, 0 < phi (x 0) s)
    (hΛ : ∀ p ∈ Wdom, warpedLambda w ws wss p.1 p.2 ≠ 0)
    {Phis Psis : ℝ → ℝ → ℝ}
    (hPhis : ∀ p ∈ Wdom, HasDerivAt (warpedPhi w ws wss wr wrs p.1) (Phis p.1 p.2) p.2)
    (hPsis : ∀ p ∈ Wdom, HasDerivAt (warpedPsi w ws wss wr wrs p.1) (Psis p.1 p.2) p.2)
    (c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :
    IsIsotropicSCurvatureOn (fun z ↦ busemannHausdorffSigma (warpedFinslerOfPhi Abar phi z))
      (warpedFinslerOfPhi Abar phi) U c ↔
      ∀ x ∈ U, ∀ s, (x 0, s) ∈ Wdom →
        warpedIsotropicSCurvatureODE m phi Phis (warpedPsi w ws wss wr wrs) Psis
          (fun r ↦ -(kBH' r / warpedBHFactor m phi r)) c x s := by
  have hsigma_eq : ∀ z ∈ U, busemannHausdorffSigma (warpedFinslerOfPhi Abar phi z) =
      warpedBHFactor m phi (z 0) * Real.sqrt (Abar (tailVec z)).det := fun z hz ↦
    busemannHausdorffSigma_warpedFinslerOfPhi hm (hA _ (hxbar_mem z hz)) (hF.2 z hz)
      (hphi_all_cont z hz) (hphi_all_pos z hz)
  have hcongr : IsIsotropicSCurvatureOn
      (fun z ↦ busemannHausdorffSigma (warpedFinslerOfPhi Abar phi z))
      (warpedFinslerOfPhi Abar phi) U c ↔
      IsIsotropicSCurvatureOn
        (fun z ↦ warpedBHFactor m phi (z 0) * Real.sqrt (Abar (tailVec z)).det)
        (warpedFinslerOfPhi Abar phi) U c :=
    ⟨fun h x hx y hy ↦ by rw [← sCurvatureWith_congr_sigma hU hsigma_eq hx]; exact h x hx y hy,
     fun h x hx y hy ↦ by rw [sCurvatureWith_congr_sigma hU hsigma_eq hx]; exact h x hx y hy⟩
  exact hcongr.trans (isIsotropicSCurvatureOn_warpedDensity_iff hm hUbar hA_cd hWdom hw_cd
    hphi_pos hw_eq hws hwss hwr hwrs hk_cd hk_pos hk_deriv hU hF hxI_mem hxbar_mem hA
    hxW_all hΛ hPhis hPsis c)

/-- **Theorem 3.2 (Holmes--Thompson volume form `dV_{HT}`).**
For a smooth warped product Finsler metric `F = ᾱ φ(r, s)` with `C^1` radial Holmes--Thompson
factor `k_{HT}(r) = warpedHTFactor m phi phis phiss r`, `F` has isotropic $S$-curvature with
respect to `dV_{HT}` with scalar factor `c(x)` if and only if
`Φ_s + (m + 1) Ψ - s Ψ_s + g_{HT}(r) s = (m + 2) c(x) φ` where
`g_{HT}(r) = -k_{HT}'(r) / k_{HT}(r)`. -/
theorem isIsotropicSCurvatureOn_holmesThompson_iff
    (hm : 1 ≤ m)
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {Ubar : Set (EuclideanSpace ℝ (Fin m))} (hUbar : IsOpen Ubar)
    (hA_cd : ContDiffOn ℝ ∞ Abar Ubar)
    {phi phis phiss : ℝ → ℝ → ℝ}
    {w ws wss wr wrs : ℝ → ℝ → ℝ} {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) Wdom)
    (hphi_pos : ∀ p ∈ Wdom, 0 < phi p.1 p.2)
    (hw_eq : ∀ p ∈ Wdom, w p.1 p.2 = (phi p.1 p.2) ^ 2)
    (hws : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    (hwss : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ ws p.1 s') (wss p.1 p.2) p.2)
    (hwr : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ w r' p.2) (wr p.1 p.2) p.1)
    (hwrs : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ ws r' p.2) (wrs p.1 p.2) p.1)
    {I : Set ℝ} {kHT' : ℝ → ℝ}
    (hk_cd : ContDiffOn ℝ 1 (warpedHTFactor m phi phis phiss) I)
    (hk_pos : ∀ r ∈ I, 0 < warpedHTFactor m phi phis phiss r)
    (hk_deriv : ∀ r ∈ I, HasDerivAt (warpedHTFactor m phi phis phiss) (kHT' r) r)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn (warpedFinslerOfPhi Abar phi) U)
    (hxI_mem : ∀ x ∈ U, x 0 ∈ I)
    (hxbar_mem : ∀ x ∈ U, tailVec x ∈ Ubar)
    (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef)
    (hxW_all : ∀ x ∈ U, ∀ y : EuclideanSpace ℝ (Fin (m + 1)),
      tailVec y ≠ 0 → (x 0, warpedRatio Abar x y) ∈ Wdom)
    (hphi_all_pos : ∀ x ∈ U, ∀ s : ℝ, 0 < phi (x 0) s)
    (hphis_all : ∀ x ∈ U, ∀ s : ℝ, HasDerivAt (phi (x 0)) (phis (x 0) s) s)
    (hphiss_all : ∀ x ∈ U, ∀ s : ℝ, HasDerivAt (phis (x 0)) (phiss (x 0) s) s)
    (hphiss_all_meas : ∀ x ∈ U, Measurable (phiss (x 0)))
    (hΛ : ∀ p ∈ Wdom, warpedLambda w ws wss p.1 p.2 ≠ 0)
    {Phis Psis : ℝ → ℝ → ℝ}
    (hPhis : ∀ p ∈ Wdom, HasDerivAt (warpedPhi w ws wss wr wrs p.1) (Phis p.1 p.2) p.2)
    (hPsis : ∀ p ∈ Wdom, HasDerivAt (warpedPsi w ws wss wr wrs p.1) (Psis p.1 p.2) p.2)
    (c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :
    IsIsotropicSCurvatureOn (fun z ↦ holmesThompsonSigma (warpedFinslerOfPhi Abar phi z))
      (warpedFinslerOfPhi Abar phi) U c ↔
      ∀ x ∈ U, ∀ s, (x 0, s) ∈ Wdom →
        warpedIsotropicSCurvatureODE m phi Phis (warpedPsi w ws wss wr wrs) Psis
          (fun r ↦ -(kHT' r / warpedHTFactor m phi phis phiss r)) c x s := by
  have hsigma_eq : ∀ z ∈ U, holmesThompsonSigma (warpedFinslerOfPhi Abar phi z) =
      warpedHTFactor m phi phis phiss (z 0) * Real.sqrt (Abar (tailVec z)).det := fun z hz ↦
    holmesThompsonSigma_warpedFinslerOfPhi hm (hA _ (hxbar_mem z hz)) (hF.2 z hz)
      (hphi_all_pos z hz) (hphis_all z hz) (hphiss_all z hz) (hphiss_all_meas z hz)
  have hcongr : IsIsotropicSCurvatureOn
      (fun z ↦ holmesThompsonSigma (warpedFinslerOfPhi Abar phi z))
      (warpedFinslerOfPhi Abar phi) U c ↔
      IsIsotropicSCurvatureOn
        (fun z ↦ warpedHTFactor m phi phis phiss (z 0) * Real.sqrt (Abar (tailVec z)).det)
        (warpedFinslerOfPhi Abar phi) U c :=
    ⟨fun h x hx y hy ↦ by rw [← sCurvatureWith_congr_sigma hU hsigma_eq hx]; exact h x hx y hy,
     fun h x hx y hy ↦ by rw [sCurvatureWith_congr_sigma hU hsigma_eq hx]; exact h x hx y hy⟩
  exact hcongr.trans (isIsotropicSCurvatureOn_warpedDensity_iff hm hUbar hA_cd hWdom hw_cd
    hphi_pos hw_eq hws hwss hwr hwrs hk_cd hk_pos hk_deriv hU hF hxI_mem hxbar_mem hA
    hxW_all hΛ hPhis hPsis c)

end IsotropicSCurvature

/-! ### 2. Equivalence of Isotropic $S$-Curvature and Isotropic $E$-Curvature (Theorem 1.1) -/

section MainEquivalence

variable {m : ℕ}

/-- **Theorem 1.1 (forward direction).**
If a smooth warped product Finsler metric `F = ᾱ φ(r, s)` has isotropic $S$-curvature on `U`
relative to a positive `C^1` volume density `σ` (such as a warped volume form
`k(r) √det(Abar)`), then `F` has isotropic $E$-curvature on `U` with the same scalar factor `c`. -/
theorem isIsotropicSCurvatureOn_implies_isIsotropicECurvatureOn_warped
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {phi : ℝ → ℝ → ℝ}
    {σ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn (warpedFinslerOfPhi Abar phi) U)
    (hσ_cd : ContDiffOn ℝ 1 σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z)
    {c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hisoS : IsIsotropicSCurvatureOn σ (warpedFinslerOfPhi Abar phi) U c) :
    IsIsotropicECurvatureOn (warpedFinslerOfPhi Abar phi) U c :=
  hisoS.isIsotropicECurvatureOn hU hF hσ_cd hσ_pos

private lemma linear_of_sub_mul_deriv_eq_zero {H Hs : ℝ → ℝ}
    (hHs : ∀ s : ℝ, HasDerivAt H (Hs s) s)
    (hode : ∀ s : ℝ, H s - s * Hs s = 0) (s : ℝ) :
    H s = Hs 0 * s := by
  have hH0 : H 0 = 0 := by
    have h0 := hode 0
    linarith
  have hquot_deriv_pos : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (H / id) 0 t := fun t ht ↦ by
    have ht0 : t ≠ 0 := ne_of_gt ht
    convert (hHs t).div (hasDerivAt_id t) ht0 using 1
    have h1 := hode t
    have hnum : Hs t * id t - H t * 1 = 0 := by
      simp only [id_eq]
      linarith [mul_comm t (Hs t)]
    rw [hnum, zero_div]
  have hquot_deriv_neg : ∀ t ∈ Iio (0 : ℝ),
      HasDerivAt (H / id) 0 t := fun t ht ↦ by
    have ht0 : t ≠ 0 := ne_of_lt ht
    convert (hHs t).div (hasDerivAt_id t) ht0 using 1
    have h1 := hode t
    have hnum : Hs t * id t - H t * 1 = 0 := by
      simp only [id_eq]
      linarith [mul_comm t (Hs t)]
    rw [hnum, zero_div]
  have hlim0 : Tendsto (fun u ↦ H u / u) (𝓝[≠] 0) (𝓝 (Hs 0)) := by
    have h1 := (hHs 0).tendsto_slope_zero
    simpa [slope, hH0, div_eq_inv_mul] using h1
  rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
  · have hconst : ∀ t ∈ Iio (0 : ℝ), H t / t = H s / s := fun t ht ↦
      isOpen_Iio.is_const_of_fderiv_eq_zero isPreconnected_Iio
        (fun u hu ↦ ((hHs u).differentiableAt.div differentiableAt_id
          (ne_of_lt hu)).differentiableWithinAt)
        (fun u hu ↦ by rw [(hquot_deriv_neg u hu).hasFDerivAt.fderiv]; simp) ht hs_neg
    have hlim_neg : Tendsto (fun u ↦ H u / u) (𝓝[<] 0) (𝓝 (H s / s)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact (hconst u hu).symm)
    have hlim_neg' : Tendsto (fun u ↦ H u / u) (𝓝[<] 0) (𝓝 (Hs 0)) :=
      hlim0.mono_left (nhdsWithin_mono (0 : ℝ) fun _ h ↦ ne_of_lt h)
    have heq_div : H s / s = Hs 0 := tendsto_nhds_unique hlim_neg hlim_neg'
    exact (div_eq_iff (ne_of_lt hs_neg)).mp heq_div
  · simp [hH0]
  · have hconst : ∀ t ∈ Ioi (0 : ℝ), H t / t = H s / s := fun t ht ↦
      isOpen_Ioi.is_const_of_fderiv_eq_zero isPreconnected_Ioi
        (fun u hu ↦ ((hHs u).differentiableAt.div differentiableAt_id
          (ne_of_gt hu)).differentiableWithinAt)
        (fun u hu ↦ by rw [(hquot_deriv_pos u hu).hasFDerivAt.fderiv]; simp) ht hs_pos
    have hlim_pos : Tendsto (fun u ↦ H u / u) (𝓝[>] 0) (𝓝 (H s / s)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact (hconst u hu).symm)
    have hlim_pos' : Tendsto (fun u ↦ H u / u) (𝓝[>] 0) (𝓝 (Hs 0)) :=
      hlim0.mono_left (nhdsWithin_mono (0 : ℝ) fun _ h ↦ ne_of_gt h)
    have heq_div : H s / s = Hs 0 := tendsto_nhds_unique hlim_pos hlim_pos'
    exact (div_eq_iff (ne_of_gt hs_pos)).mp heq_div

/-- **Theorem 1.1 (converse direction in dimension `n = m + 1 ≥ 3`).**
If a smooth warped product Finsler metric `F = ᾱ φ(r, s)` on `I × Ubar` has isotropic
$E$-curvature with scalar factor `c(x)`, then `c(x)` depends only on `r = x 0` and there exists a
positive `C^1` warped volume density `σ(x) = k(x₀) √det(Abar(x̄))` on `U` with respect to which
`F` has isotropic $S$-curvature with the exact same scalar factor `c(x)`. -/
theorem isIsotropicECurvatureOn_implies_exists_warpedDensity_isotropicSCurvature
    (hm : 2 ≤ m)
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {Ubar : Set (EuclideanSpace ℝ (Fin m))} (hUbar : IsOpen Ubar)
    (hA_cd : ContDiffOn ℝ ∞ Abar Ubar)
    {phi phis phiss : ℝ → ℝ → ℝ}
    {w ws wss wr wrs : ℝ → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    {r₀ : ℝ} (hr₀ : r₀ ∈ I) (hI_conv : Convex ℝ I)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) (I ×ˢ univ))
    (hphi_pos : ∀ p ∈ (I ×ˢ (univ : Set ℝ)), 0 < phi p.1 p.2)
    (hw_eq : ∀ p ∈ (I ×ˢ (univ : Set ℝ)), w p.1 p.2 = (phi p.1 p.2) ^ 2)
    (hphis : ∀ p ∈ (I ×ˢ (univ : Set ℝ)), HasDerivAt (fun s' ↦ phi p.1 s') (phis p.1 p.2) p.2)
    (hphiss : ∀ p ∈ (I ×ˢ (univ : Set ℝ)), HasDerivAt (fun s' ↦ phis p.1 s') (phiss p.1 p.2) p.2)
    (hws : ∀ p ∈ (I ×ˢ (univ : Set ℝ)), HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    (hwss : ∀ p ∈ (I ×ˢ (univ : Set ℝ)), HasDerivAt (fun s' ↦ ws p.1 s') (wss p.1 p.2) p.2)
    (hwr : ∀ p ∈ (I ×ˢ (univ : Set ℝ)), HasDerivAt (fun r' ↦ w r' p.2) (wr p.1 p.2) p.1)
    (hwrs : ∀ p ∈ (I ×ˢ (univ : Set ℝ)), HasDerivAt (fun r' ↦ ws r' p.2) (wrs p.1 p.2) p.1)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn (warpedFinslerOfPhi Abar phi) U)
    (hxI_mem : ∀ x ∈ U, x 0 ∈ I)
    (hxbar_mem : ∀ x ∈ U, tailVec x ∈ Ubar)
    (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef)
    (hΛ : ∀ p ∈ (I ×ˢ (univ : Set ℝ)), warpedLambda w ws wss p.1 p.2 ≠ 0)
    {Phis Phiss Phisss Psis Psiss Psisss : ℝ → ℝ → ℝ}
    (hPhis : ∀ p ∈ (I ×ˢ (univ : Set ℝ)),
      HasDerivAt (warpedPhi w ws wss wr wrs p.1) (Phis p.1 p.2) p.2)
    (hPsis : ∀ p ∈ (I ×ˢ (univ : Set ℝ)),
      HasDerivAt (warpedPsi w ws wss wr wrs p.1) (Psis p.1 p.2) p.2)
    (hPhiss : ∀ p ∈ (I ×ˢ (univ : Set ℝ)), HasDerivAt (Phis p.1) (Phiss p.1 p.2) p.2)
    (hPsiss : ∀ p ∈ (I ×ˢ (univ : Set ℝ)), HasDerivAt (Psis p.1) (Psiss p.1 p.2) p.2)
    (hPhisss : ∀ p ∈ (I ×ˢ (univ : Set ℝ)), HasDerivAt (Phiss p.1) (Phisss p.1 p.2) p.2)
    (hPsisss : ∀ p ∈ (I ×ˢ (univ : Set ℝ)), HasDerivAt (Psiss p.1) (Psisss p.1 p.2) p.2)
    (hg_cont : ContinuousOn (fun r ↦ -(Phiss r 0 + (m : ℝ) * Psis r 0 -
      ((Phis r 0 + (m + 1 : ℝ) * warpedPsi w ws wss wr wrs r 0) / phi r 0) * phis r 0)) I)
    {c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hisoE : IsIsotropicECurvatureOn (warpedFinslerOfPhi Abar phi) U c) :
    ∃ k : ℝ → ℝ, ContDiffOn ℝ 1 k I ∧ (∀ r ∈ I, 0 < k r) ∧
      IsIsotropicSCurvatureOn (fun z ↦ k (z 0) * Real.sqrt (Abar (tailVec z)).det)
        (warpedFinslerOfPhi Abar phi) U c := by
  let Wdom : Set (ℝ × ℝ) := I ×ˢ univ
  have hWdom : IsOpen Wdom := hI.prod isOpen_univ
  have hxW_all : ∀ x ∈ U, ∀ y : EuclideanSpace ℝ (Fin (m + 1)),
      tailVec y ≠ 0 → (x 0, warpedRatio Abar x y) ∈ Wdom := fun x hx _ _ ↦
    ⟨hxI_mem x hx, mem_univ _⟩
  have hpde : ∀ {x : EuclideanSpace ℝ (Fin (m + 1))}, x ∈ U → ∀ {s : ℝ}, (x 0, s) ∈ Wdom →
      warpedIsotropicECurvaturePDE m phi phis
        (warpedSprayDivProfile m Phis (warpedPsi w ws wss wr wrs) Psis)
        (warpedSprayDivProfileS m Phiss Psis Psiss) c x s :=
    fun {x} hx {s} hsW ↦ warpedIsotropicECurvaturePDE_of_isIsotropicECurvatureOn hm
      hUbar hA_cd hWdom hw_cd hphi_pos hw_eq hphis hphiss hws hwss hwr hwrs hU hF hxbar_mem hA
      hxW_all hΛ hPhis hPsis hPhiss hPsiss hPhisss hPsisss hisoE hx hsW
  let Q : ℝ → ℝ → ℝ := warpedSprayDivProfile m Phis (warpedPsi w ws wss wr wrs) Psis
  let Qs : ℝ → ℝ → ℝ := warpedSprayDivProfileS m Phiss Psis Psiss
  let c0 : ℝ → ℝ := fun r ↦ Q r 0 / ((m + 2 : ℝ) * phi r 0)
  let g : ℝ → ℝ := fun r ↦ -(Phiss r 0 + (m : ℝ) * Psis r 0 -
    ((Phis r 0 + (m + 1 : ℝ) * warpedPsi w ws wss wr wrs r 0) / phi r 0) * phis r 0)
  have hc_eq : ∀ x ∈ U, c x = c0 (x 0) := fun x hx ↦ by
    have h0 := hpde hx ⟨hxI_mem x hx, mem_univ 0⟩
    rw [warpedIsotropicECurvaturePDE_def] at h0
    simp only [zero_mul, sub_zero] at h0
    have hphi0_ne : phi (x 0) 0 ≠ 0 := (hphi_pos (x 0, 0) ⟨hxI_mem x hx, mem_univ 0⟩).ne'
    have hm2_ne : (m + 2 : ℝ) ≠ 0 := by positivity
    dsimp only [c0, Q]
    field_simp [hphi0_ne, hm2_ne]
    linarith
  have hode_x : ∀ x ∈ U, ∀ s : ℝ,
      warpedIsotropicSCurvatureODE m phi Phis (warpedPsi w ws wss wr wrs) Psis g c x s := by
    intro x hx s
    have hxI : x 0 ∈ I := hxI_mem x hx
    let H : ℝ → ℝ := fun s' ↦ Q (x 0) s' - (m + 2 : ℝ) * c x * phi (x 0) s'
    let Hs : ℝ → ℝ := fun s' ↦ Qs (x 0) s' - (m + 2 : ℝ) * c x * phis (x 0) s'
    have hHs : ∀ s' : ℝ, HasDerivAt H (Hs s') s' := fun s' ↦
      (hasDerivAt_warpedSprayDivProfile m (hPhiss (x 0, s') ⟨hxI, mem_univ s'⟩)
        (hPsis (x 0, s') ⟨hxI, mem_univ s'⟩)
        (hPsiss (x 0, s') ⟨hxI, mem_univ s'⟩)).sub
        ((hphis (x 0, s') ⟨hxI, mem_univ s'⟩).const_mul ((m + 2 : ℝ) * c x))
    have hode_H : ∀ s' : ℝ, H s' - s' * Hs s' = 0 := fun s' ↦ by
      have h1 := hpde hx ⟨hxI, mem_univ s'⟩
      rw [warpedIsotropicECurvaturePDE_def] at h1
      dsimp only [H, Hs]
      linarith
    have hlin := linear_of_sub_mul_deriv_eq_zero hHs hode_H s
    have hHs0 : Hs 0 = -g (x 0) := by
      dsimp only [Hs, Qs, g]
      rw [warpedSprayDivProfileS_def, hc_eq x hx]
      dsimp only [c0, Q]
      rw [warpedSprayDivProfile_def]
      have hm2_ne : (m + 2 : ℝ) ≠ 0 := by positivity
      field_simp [hm2_ne]
      ring
    rw [hHs0] at hlin
    dsimp only [H, Q] at hlin
    rw [warpedSprayDivProfile_def] at hlin
    rw [warpedIsotropicSCurvatureODE_def]
    linarith
  let k : ℝ → ℝ := fun r ↦ Real.exp (- ∫ τ in r₀..r, g τ)
  have hk_pos : ∀ r ∈ I, 0 < k r := fun _ _ ↦ Real.exp_pos _
  have hk_deriv : ∀ r ∈ I, HasDerivAt k (-g r * k r) r := fun r hr ↦ by
    have hint_g : IntervalIntegrable g volume r₀ r :=
      (hg_cont.mono (hI_conv.ordConnected.uIcc_subset hr₀ hr)).intervalIntegrable
    have hsm : StronglyMeasurableAtFilter g (𝓝 r) volume :=
      ContinuousOn.stronglyMeasurableAtFilter hI hg_cont r hr
    have hftc := integral_hasDerivAt_right hint_g hsm (hg_cont.continuousAt (hI.mem_nhds hr))
    convert hftc.neg.exp using 1
    simp only [k, Pi.neg_apply]
    ring
  have hk_cd : ContDiffOn ℝ 1 k I := by
    have hk_cont : ContinuousOn k I := fun r hr ↦ (hk_deriv r hr).continuousAt.continuousWithinAt
    have hprod : ContinuousOn (fun r ↦ (-g r * k r) • ContinuousLinearMap.id ℝ ℝ) I :=
      (hg_cont.neg.mul hk_cont).smul continuousOn_const
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hI]
    refine ⟨fun r hr ↦ (hk_deriv r hr).differentiableAt.differentiableWithinAt, ?_⟩
    rw [contDiffOn_zero]
    refine ⟨fun h ↦ absurd h (by simp), hprod.congr fun r hr ↦ ?_⟩
    rw [(hk_deriv r hr).hasFDerivAt.fderiv]
    exact ContinuousLinearMap.ext fun u ↦ by simp [smul_eq_mul, mul_comm]
  refine ⟨k, hk_cd, hk_pos, ?_⟩
  rw [isIsotropicSCurvatureOn_warpedDensity_iff (by omega) hUbar hA_cd hWdom hw_cd hphi_pos
    hw_eq hws hwss hwr hwrs hk_cd hk_pos hk_deriv hU hF hxI_mem hxbar_mem hA hxW_all hΛ
    hPhis hPsis c]
  intro x hx s _
  have hg_rel : -( (-g (x 0) * k (x 0)) / k (x 0)) = g (x 0) := by
    field_simp [(hk_pos (x 0) (hxI_mem x hx)).ne']
  rw [warpedIsotropicSCurvatureODE_def, hg_rel]
  exact hode_x x hx s

/-- **Theorem 1.1 (`\label{th01}`, full bidirectional equivalence in dimension `n = m + 1 ≥ 3`).**
A smooth warped product Finsler metric `F = ᾱ φ(r, s)` on `I × Ubar` has isotropic $E$-curvature
with scalar factor `c(x)` if and only if there exists a positive `C^1` warped volume density
`σ(x) = k(x₀) √det(Abar(x̄))` with respect to which `F` has isotropic $S$-curvature with the same
scalar factor `c(x)`. -/
theorem isIsotropicECurvatureOn_iff_isIsotropicSCurvatureOn_warpedDensity
    (hm : 2 ≤ m)
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {Ubar : Set (EuclideanSpace ℝ (Fin m))} (hUbar : IsOpen Ubar)
    (hA_cd : ContDiffOn ℝ ∞ Abar Ubar)
    {phi phis phiss : ℝ → ℝ → ℝ}
    {w ws wss wr wrs : ℝ → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    {r₀ : ℝ} (hr₀ : r₀ ∈ I) (hI_conv : Convex ℝ I)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) (I ×ˢ univ))
    (hphi_pos : ∀ p ∈ (I ×ˢ (univ : Set ℝ)), 0 < phi p.1 p.2)
    (hw_eq : ∀ p ∈ (I ×ˢ (univ : Set ℝ)), w p.1 p.2 = (phi p.1 p.2) ^ 2)
    (hphis : ∀ p ∈ (I ×ˢ (univ : Set ℝ)), HasDerivAt (fun s' ↦ phi p.1 s') (phis p.1 p.2) p.2)
    (hphiss : ∀ p ∈ (I ×ˢ (univ : Set ℝ)), HasDerivAt (fun s' ↦ phis p.1 s') (phiss p.1 p.2) p.2)
    (hws : ∀ p ∈ (I ×ˢ (univ : Set ℝ)), HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    (hwss : ∀ p ∈ (I ×ˢ (univ : Set ℝ)), HasDerivAt (fun s' ↦ ws p.1 s') (wss p.1 p.2) p.2)
    (hwr : ∀ p ∈ (I ×ˢ (univ : Set ℝ)), HasDerivAt (fun r' ↦ w r' p.2) (wr p.1 p.2) p.1)
    (hwrs : ∀ p ∈ (I ×ˢ (univ : Set ℝ)), HasDerivAt (fun r' ↦ ws r' p.2) (wrs p.1 p.2) p.1)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn (warpedFinslerOfPhi Abar phi) U)
    (hxI_mem : ∀ x ∈ U, x 0 ∈ I)
    (hxbar_mem : ∀ x ∈ U, tailVec x ∈ Ubar)
    (hA : ∀ xbar ∈ Ubar, (Abar xbar).PosDef)
    (hΛ : ∀ p ∈ (I ×ˢ (univ : Set ℝ)), warpedLambda w ws wss p.1 p.2 ≠ 0)
    {Phis Phiss Phisss Psis Psiss Psisss : ℝ → ℝ → ℝ}
    (hPhis : ∀ p ∈ (I ×ˢ (univ : Set ℝ)),
      HasDerivAt (warpedPhi w ws wss wr wrs p.1) (Phis p.1 p.2) p.2)
    (hPsis : ∀ p ∈ (I ×ˢ (univ : Set ℝ)),
      HasDerivAt (warpedPsi w ws wss wr wrs p.1) (Psis p.1 p.2) p.2)
    (hPhiss : ∀ p ∈ (I ×ˢ (univ : Set ℝ)), HasDerivAt (Phis p.1) (Phiss p.1 p.2) p.2)
    (hPsiss : ∀ p ∈ (I ×ˢ (univ : Set ℝ)), HasDerivAt (Psis p.1) (Psiss p.1 p.2) p.2)
    (hPhisss : ∀ p ∈ (I ×ˢ (univ : Set ℝ)), HasDerivAt (Phiss p.1) (Phisss p.1 p.2) p.2)
    (hPsisss : ∀ p ∈ (I ×ˢ (univ : Set ℝ)), HasDerivAt (Psiss p.1) (Psisss p.1 p.2) p.2)
    (hg_cont : ContinuousOn (fun r ↦ -(Phiss r 0 + (m : ℝ) * Psis r 0 -
      ((Phis r 0 + (m + 1 : ℝ) * warpedPsi w ws wss wr wrs r 0) / phi r 0) * phis r 0)) I)
    (c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :
    IsIsotropicECurvatureOn (warpedFinslerOfPhi Abar phi) U c ↔
      ∃ k : ℝ → ℝ, ContDiffOn ℝ 1 k I ∧ (∀ r ∈ I, 0 < k r) ∧
        IsIsotropicSCurvatureOn (fun z ↦ k (z 0) * Real.sqrt (Abar (tailVec z)).det)
          (warpedFinslerOfPhi Abar phi) U c := by
  refine ⟨fun hisoE ↦ isIsotropicECurvatureOn_implies_exists_warpedDensity_isotropicSCurvature
      hm hUbar hA_cd hI hr₀ hI_conv hw_cd hphi_pos hw_eq hphis hphiss hws hwss hwr hwrs hU hF
      hxI_mem hxbar_mem hA hΛ hPhis hPsis hPhiss hPsiss hPhisss hPsisss hg_cont hisoE, ?_⟩
  rintro ⟨k, hk_cd, hk_pos, hisoS⟩
  have hdet_cd := contDiffOn_sqrt_det_tailVec hA_cd hxbar_mem hA
  let proj0 : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin (m + 1))
  have hk_comp : ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ k (z 0)) U :=
    hk_cd.comp proj0.contDiff.contDiffOn hxI_mem
  exact isIsotropicSCurvatureOn_implies_isIsotropicECurvatureOn_warped hU hF
    (hk_comp.mul hdet_cd)
    (fun z hz ↦ mul_pos (hk_pos _ (hxI_mem z hz))
      (Real.sqrt_pos.mpr (hA _ (hxbar_mem z hz)).det_pos))
    hisoS

end MainEquivalence

/-! ### 3. Intended-Domain Non-Vacuity Witnesses and Source-Discrepancy Counterexamples -/

section WitnessesAndErrata

/-- **Intended-domain non-vacuity witness (`n = 3`, `m = 2`, genuinely non-Riemannian Randers
warped product metric).**
For `φ(r, s) = √(1 + s^2) + (1 / 2) s` and `Abar = I₂` on `U = ℝ³`:
1. `F = ᾱ φ(r, s)` is a genuine smooth Finsler metric (`IsSmoothFinslerMetricOn F univ`),
2. `F` is strictly non-reversible (`F(0, -y) ≠ F(0, y)`),
3. the non-degeneracy characteristic `Λ(r, s) ≠ 0` holds everywhere on `ℝ²`,
4. `F` has isotropic `E`-curvature with `c(x) = 0`, and
5. `F` has isotropic `S`-curvature with `c(x) = 0` w.r.t. the warped volume density
   `σ(x) = 1 · √det(Abar(x̄))` — jointly inhabiting every hypothesis of `Theorem 1.1`. -/
theorem nonRiemannian_warped_nonvacuity_witness :
    let Abar : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let phi : ℝ → ℝ → ℝ := fun _ s ↦ Real.sqrt (1 + s ^ 2) + (1 / 2 : ℝ) * s
    let phis : ℝ → ℝ → ℝ := fun _ s ↦ s / Real.sqrt (1 + s ^ 2) + 1 / 2
    let phiss : ℝ → ℝ → ℝ := fun _ s ↦ 1 / ((1 + s ^ 2) * Real.sqrt (1 + s ^ 2))
    let w : ℝ → ℝ → ℝ := fun r s ↦ (phi r s) ^ 2
    let ws : ℝ → ℝ → ℝ := fun r s ↦ 2 * phi r s * phis r s
    let wss : ℝ → ℝ → ℝ := fun r s ↦ 2 * (phis r s) ^ 2 + 2 * phi r s * phiss r s
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
    IsSmoothFinslerMetricOn (warpedFinslerOfPhi Abar phi) Set.univ ∧
      warpedFinslerOfPhi Abar phi 0 y ≠ warpedFinslerOfPhi Abar phi 0 (-y) ∧
      (∀ p : ℝ × ℝ, warpedLambda w ws wss p.1 p.2 ≠ 0) ∧
      IsIsotropicECurvatureOn (warpedFinslerOfPhi Abar phi) Set.univ (fun _ ↦ 0) ∧
      IsIsotropicSCurvatureOn (fun z ↦ (1 : ℝ) * Real.sqrt (Abar (tailVec z)).det)
        (warpedFinslerOfPhi Abar phi) Set.univ (fun _ ↦ 0) := by
  dsimp only
  let Abar : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let phi : ℝ → ℝ → ℝ := fun _ s ↦ Real.sqrt (1 + s ^ 2) + (1 / 2 : ℝ) * s
  let phis : ℝ → ℝ → ℝ := fun _ s ↦ s / Real.sqrt (1 + s ^ 2) + 1 / 2
  let phiss : ℝ → ℝ → ℝ := fun _ s ↦ 1 / ((1 + s ^ 2) * Real.sqrt (1 + s ^ 2))
  let F0 : EuclideanSpace ℝ (Fin 3) → ℝ :=
    alphaBetaNorm (1 : Matrix (Fin 3) (Fin 3) ℝ)
      (EuclideanSpace.single (0 : Fin 3) (1 / 2 : ℝ)) (fun s ↦ 1 + s)
  have hF0_formula : ∀ v : EuclideanSpace ℝ (Fin 3), F0 v = ‖v‖ + (1 / 2 : ℝ) * v 0 := by
    intro v
    by_cases hv : v = 0
    · subst hv; simp [F0]
    · have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have hinner : ⟪EuclideanSpace.single (0 : Fin 3) (1 / 2 : ℝ), v⟫ = (1 / 2 : ℝ) * v 0 := by
        rw [EuclideanSpace.inner_single_left]; simp
      dsimp only [F0]
      simp only [alphaBetaNorm_apply, hv, ↓reduceIte, riemannianNorm_one, hinner]
      field_simp [hvn]
  have hlim_top : ∀ r : ℝ,
      Filter.Tendsto (fun s ↦ phi r s / s) Filter.atTop (𝓝 (3 / 2 : ℝ)) := by
    intro r
    have ht1 : Filter.Tendsto (fun s : ℝ ↦ Real.sqrt (s⁻¹ ^ 2 + 1) + 1 / 2)
        Filter.atTop (𝓝 (3 / 2 : ℝ)) := by
      have hsq : Filter.Tendsto (fun s : ℝ ↦ s⁻¹ ^ 2 + 1) Filter.atTop (𝓝 (0 ^ 2 + 1)) :=
        (tendsto_inv_atTop_zero.pow 2).add tendsto_const_nhds
      convert (hsq.sqrt.add (tendsto_const_nhds (x := (1 / 2 : ℝ)))) using 2
      norm_num
    refine ht1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
    dsimp only [phi]
    have hs_sq : 0 ≤ 1 + s ^ 2 := by positivity
    have hinv_sq : s⁻¹ ^ 2 + 1 = (1 + s ^ 2) / s ^ 2 := by field_simp [hs.ne']
    rw [hinv_sq, Real.sqrt_div hs_sq, Real.sqrt_sq hs.le]
    field_simp [hs.ne']
  have hlim_bot : ∀ r : ℝ,
      Filter.Tendsto (fun s ↦ phi r s / (-s)) Filter.atBot (𝓝 (1 / 2 : ℝ)) := by
    intro r
    have ht1 : Filter.Tendsto (fun s : ℝ ↦ Real.sqrt ((-s)⁻¹ ^ 2 + 1) - 1 / 2)
        Filter.atBot (𝓝 (1 / 2 : ℝ)) := by
      have hneg : Filter.Tendsto (fun s : ℝ ↦ -s) Filter.atBot Filter.atTop :=
        Filter.tendsto_neg_atBot_atTop
      have hsq : Filter.Tendsto (fun s : ℝ ↦ (-s)⁻¹ ^ 2 + 1) Filter.atBot (𝓝 (0 ^ 2 + 1)) :=
        ((tendsto_inv_atTop_zero.comp hneg).pow 2).add tendsto_const_nhds
      convert (hsq.sqrt.sub (tendsto_const_nhds (x := (1 / 2 : ℝ)))) using 2
      norm_num
    refine ht1.congr' ?_
    filter_upwards [Filter.eventually_lt_atBot (0 : ℝ)] with s hs
    have hns : 0 < -s := neg_pos.mpr hs
    dsimp only [phi]
    have hs_sq : 0 ≤ 1 + s ^ 2 := by positivity
    have hinv_sq : (-s)⁻¹ ^ 2 + 1 = (1 + s ^ 2) / (-s) ^ 2 := by field_simp [hs.ne]
    rw [hinv_sq, Real.sqrt_div hs_sq, Real.sqrt_sq hns.le]
    field_simp [hs.ne]
    ring
  have hF_eq : warpedFinslerOfPhi Abar phi = fun _ v ↦ F0 v := by
    ext x v
    rw [hF0_formula]
    by_cases htv : tailVec v = 0
    · have hnorm_sq : ‖v‖ ^ 2 = (v 0) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        have hv1 : v 1 = 0 := by
          have := congrFun (congrArg WithLp.ofLp htv) 0; simpa [tailVec_apply] using this
        have hv2 : v 2 = 0 := by
          have := congrFun (congrArg WithLp.ofLp htv) 1; simpa [tailVec_apply] using this
        simp [hv1, hv2]
      by_cases hv0 : 0 ≤ v 0
      · have hnorm : ‖v‖ = v 0 := by nlinarith [norm_nonneg v]
        simp only [warpedFinslerOfPhi_def, htv, hv0, ↓reduceIte, (hlim_top (x 0)).limUnder_eq,
          hnorm]
        ring
      · have hnv0 : ¬ 0 ≤ v 0 := hv0
        push Not at hv0
        have hnorm : ‖v‖ = -v 0 := by nlinarith [norm_nonneg v]
        simp only [warpedFinslerOfPhi_def, htv, hnv0, ↓reduceIte, (hlim_bot (x 0)).limUnder_eq,
          hnorm]
        ring
    · have hα : baseAlpha Abar (tailVec x) (tailVec v) = ‖tailVec v‖ := by
        rw [baseAlpha_apply, riemannianNorm_apply, one_mulVec,
          show (tailVec v).ofLp ⬝ᵥ (tailVec v).ofLp = ‖tailVec v‖ ^ 2 by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, dotProduct, Fin.sum_univ_two]
            ring,
          Real.sqrt_sq (norm_nonneg _)]
      have htn : 0 < ‖tailVec v‖ := norm_pos_iff.mpr htv
      have hsq : (‖tailVec v‖ * Real.sqrt (1 + (v 0 / ‖tailVec v‖) ^ 2)) ^ 2 = ‖v‖ ^ 2 := by
        have htail_sq : ∑ i : Fin 2, v i.succ ^ 2 = ‖tailVec v‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]; rfl
        rw [mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq (x := v),
          Fin.sum_univ_succ, htail_sq]
        field_simp [htn.ne']; ring
      have h1 : ‖tailVec v‖ * Real.sqrt (1 + (v 0 / ‖tailVec v‖) ^ 2) = ‖v‖ := by
        have hnn : 0 ≤ ‖tailVec v‖ * Real.sqrt (1 + (v 0 / ‖tailVec v‖) ^ 2) :=
          mul_nonneg htn.le (Real.sqrt_nonneg _)
        nlinarith [norm_nonneg v]
      rw [warpedFinslerOfPhi_of_tailVec_ne_zero htv, warpedRatio_def, hα]
      dsimp only [phi]
      calc ‖tailVec v‖ *
              (Real.sqrt (1 + (v 0 / ‖tailVec v‖) ^ 2) + (1 / 2 : ℝ) * (v 0 / ‖tailVec v‖))
          = ‖tailVec v‖ * Real.sqrt (1 + (v 0 / ‖tailVec v‖) ^ 2) + (1 / 2 : ℝ) * v 0 := by
              field_simp [htn.ne']
        _ = ‖v‖ + (1 / 2 : ℝ) * v 0 := by rw [h1]
  have hF0_mink : IsMinkowskiNorm F0 := by
    have hq : ‖EuclideanSpace.single (0 : Fin 3) (1 / 2 : ℝ)‖ ^ 2 = 1 / 4 := by
      simp [PiLp.norm_single]; norm_num
    have hreg := FinslerGeometry.isRegularGenAlphaBetaProfile_randers (q := 1 / 4)
      (by norm_num) (by norm_num)
    exact FinslerGeometry.isMinkowskiNorm_alphaBetaNorm_one_of_isRegularGenAlphaBetaProfile
      (hq ▸ hreg)
  have hF_smooth : IsSmoothFinslerMetricOn (warpedFinslerOfPhi Abar phi) Set.univ := by
    rw [hF_eq]; exact isSmoothFinslerMetric_const.mpr hF0_mink
  have hG_zero : ∀ x v : EuclideanSpace ℝ (Fin 3),
      sprayCoeff (warpedFinslerOfPhi Abar phi) x v = 0 := by
    intro x v
    ext i
    rw [sprayCoeff_apply, sprayRHS_def, hF_eq]
    simp [velDerivHalfSq_def, fderiv_const_apply]
  have hsd_zero : ∀ x v : EuclideanSpace ℝ (Fin 3),
      sprayDiv (warpedFinslerOfPhi Abar phi) x v = 0 := by
    intro x v
    rw [sprayDiv_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [nonlinearConn_apply,
      show sprayCoeff (warpedFinslerOfPhi Abar phi) x = fun _ ↦ (0 : EuclideanSpace ℝ (Fin 3)) from
        funext (hG_zero x)]
    simp [fderiv_const_apply]
  refine ⟨hF_smooth, ?_, ?_, ?_, ?_⟩
  · intro heq
    rw [hF_eq] at heq
    dsimp only at heq
    rw [hF0_formula, hF0_formula] at heq
    have hnorm_eq : ‖-(WithLp.toLp 2 (![1, 1, 0] : Fin 3 → ℝ))‖ =
        ‖(WithLp.toLp 2 (![1, 1, 0] : Fin 3 → ℝ))‖ := norm_neg _
    simp only [PiLp.neg_apply, Matrix.cons_val_zero] at heq
    linarith
  · rintro ⟨r, s⟩
    rw [warpedLambda_sq]
    have hphi_pos : 0 < phi r s := by
      dsimp only [phi]
      have h1 : |s| < Real.sqrt (1 + s ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith)
      have h2 : -Real.sqrt (1 + s ^ 2) < s := (abs_lt.mp h1).1
      linarith [abs_nonneg s]
    have hphiss_pos : 0 < phiss r s := by
      dsimp only [phiss]; positivity
    exact (mul_pos (mul_pos (by norm_num) (pow_pos hphi_pos 3)) hphiss_pos).ne'
  · intro x _ v _
    ext u w'
    rw [meanBerwaldCurvature_eq_half_fderiv2_sprayDiv isOpen_univ hF_smooth (Set.mem_univ x)
      (by assumption) u w',
      show sprayDiv (warpedFinslerOfPhi Abar phi) x = fun _ ↦ (0 : ℝ) from funext (hsd_zero x)]
    simp
  · intro x _ v hv
    have hσ_eq : (fun z : EuclideanSpace ℝ (Fin 3) ↦
        (1 : ℝ) * Real.sqrt (Abar (tailVec z)).det) = fun _ ↦ 1 := by
      ext z; simp [Abar]
    rw [sCurvatureWith_eq_sprayDiv_sub isOpen_univ hF_smooth
        (by simpa [hσ_eq] using
          (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) Set.univ))
        (by simp) (Set.mem_univ x) hv,
      hsd_zero x v]
    simp

/-- **README.md#formalization-notes Item 1 counterexample (`Section 2`, line 95).**
For `m = 2` (`n = 3`), `w(r, s) = 1 + s^2`, and `Abar = I₂`, the true fundamental determinant is
`2^{-n} χ^{n-2} Λ det(Abar) = 1`, whereas the paper's printed `2^{-(n-1)} χ^{n-2} Λ` equals `2`. -/
theorem errata_det_prefactor_counterexample :
    let w : ℝ → ℝ → ℝ := fun _ s ↦ 1 + s ^ 2
    let ws : ℝ → ℝ → ℝ := fun _ s ↦ 2 * s
    let wss : ℝ → ℝ → ℝ := fun _ _ ↦ 2
    (2 : ℝ) ^ (-(3 : ℝ)) * (warpedChi w ws 0 0) ^ (1 : ℕ) *
        warpedLambda w ws wss 0 0 * (1 : Matrix (Fin 2) (Fin 2) ℝ).det = 1 ∧
      (2 : ℝ) ^ (-(2 : ℝ)) * (warpedChi w ws 0 0) ^ (1 : ℕ) *
        warpedLambda w ws wss 0 0 * (1 : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 1 := by
  dsimp only
  rw [warpedChi_def, warpedLambda_def]
  simp only [Matrix.det_one]
  norm_num

/-- **README.md#formalization-notes Item 2 witness (`Section 2`, line 116).**
For `w(r, s) = 1 + s^2` at `(r, s) = (0, 1)`, `warpedX = 2 (w_{ss} - 1) / Λ = 1 / 2`, whereas the
Schur-complement inverse fiber block coefficient `2 w_s χ_s / (χ Λ)` equals `0` (and
`warpedW + warpedX = 2 / χ + 2 w_s χ_s / (χ Λ) = 2 w_{ss} / Λ`). -/
theorem errata_X_formula_counterexample :
    let w : ℝ → ℝ → ℝ := fun _ s ↦ 1 + s ^ 2
    let ws : ℝ → ℝ → ℝ := fun _ s ↦ 2 * s
    let wss : ℝ → ℝ → ℝ := fun _ _ ↦ 2
    warpedX w ws wss 0 1 = 1 / 2 ∧
      2 * ws 0 1 * warpedChiS ws wss 0 1 /
        (warpedChi w ws 0 1 * warpedLambda w ws wss 0 1) = 0 := by
  dsimp only
  rw [warpedX_def, warpedChi_def, warpedChiS_def, warpedLambda_def]
  norm_num

/-- **README.md#formalization-notes Item 3 counterexample (`\eqref{eqn11.0}`, line 169).**
For `m = 2`, `Abar = I₂`, and `y = (3, 4, 0)`, the fiber radial sum `∑_{j=2}^n s_{v^j} v^j`
equals `-s = -3 / 4`, refuting the paper's stated `s_{v^j} v^j = 0`. -/
theorem errata_sum_svj_counterexample :
    let Abar : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3, 4, 0]
    (∑ j : Fin 2,
      (-(warpedRatio Abar 0 y * (Abar (tailVec 0) *ᵥ (tailVec y).ofLp) j) /
        (baseAlpha Abar (tailVec 0) (tailVec y)) ^ 2) * y j.succ) = -(3 / 4 : ℝ) := by
  dsimp only
  have hα : baseAlpha (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (tailVec 0) (tailVec (WithLp.toLp 2 (![3, 4, 0] : Fin 3 → ℝ))) = 4 := by
    rw [baseAlpha_apply, riemannianNorm_apply]
    have hq : (tailVec (WithLp.toLp 2 (![3, 4, 0] : Fin 3 → ℝ))).ofLp ⬝ᵥ
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
          (tailVec (WithLp.toLp 2 (![3, 4, 0] : Fin 3 → ℝ))).ofLp) = 16 := by
      simp [tailVec_apply, dotProduct, mulVec, Fin.sum_univ_two]
      norm_num
    rw [hq, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Fin.sum_univ_two, warpedRatio_def, hα]
  simp [tailVec_apply, mulVec]
  norm_num

/-- **README.md#formalization-notes Item 4 counterexample (`Lemma 3.1`, line 275 vs line 310).**
For the scaled Euclidean metric `φ(r, s) = 2 √(1 + s^2)` in dimension `n = 3` (`m = 2`),
`σ_{BH} = k_{BH}(r) = 2^3 = 8`, whereas the inverted formula in line 275 gives `1 / 8`. -/
theorem errata_bh_fraction_counterexample :
    let Abar : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let phi : ℝ → ℝ → ℝ := fun _ s ↦ 2 * Real.sqrt (1 + s ^ 2)
    busemannHausdorffSigma (warpedFinslerOfPhi Abar phi 0) = 8 ∧
      (busemannHausdorffSigma (warpedFinslerOfPhi Abar phi 0))⁻¹ ≠ 8 := by
  dsimp only
  let F₁ : EuclideanSpace ℝ (Fin 3) → ℝ :=
    warpedFinslerOfPhi (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ s ↦ 2 * Real.sqrt (1 + s ^ 2)) 0
  let F₂ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦
    ‖WithLp.toLp 2 (((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ y.ofLp)‖
  have hF_ae : F₁ =ᵐ[volume] F₂ := by
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      LinearMap.ker (EuclideanSpace.proj (1 : Fin 3)).toLinearMap
    have hK_ne : K ≠ ⊤ := fun htop ↦ by
      have hmem : (WithLp.toLp 2 (![0, 1, 0] : Fin 3 → ℝ)) ∈ K := by
        rw [htop]; exact Submodule.mem_top
      change (WithLp.toLp 2 (![0, 1, 0] : Fin 3 → ℝ)) 1 = 0 at hmem
      simp at hmem
    have hK_zero : (volume : Measure (EuclideanSpace ℝ (Fin 3))) K = 0 :=
      Measure.addHaar_submodule volume K hK_ne
    filter_upwards [compl_mem_ae_iff.mpr hK_zero] with y hyK
    have hty : tailVec y ≠ 0 := fun h0 ↦ hyK (by
      change y 1 = 0
      have hi : tailVec y 0 = 0 := congrFun (congrArg WithLp.ofLp h0) 0
      rw [tailVec_apply] at hi
      exact hi)
    have hα : baseAlpha (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (tailVec 0) (tailVec y) = ‖tailVec y‖ := by
      rw [baseAlpha_apply, riemannianNorm_apply, one_mulVec,
        show (tailVec y).ofLp ⬝ᵥ (tailVec y).ofLp = ‖tailVec y‖ ^ 2 by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, dotProduct, Fin.sum_univ_two]; ring,
        Real.sqrt_sq (norm_nonneg _)]
    have htn : 0 < ‖tailVec y‖ := norm_pos_iff.mpr hty
    have hnorm : ‖tailVec y‖ * (2 * Real.sqrt (1 + (y 0 / ‖tailVec y‖) ^ 2)) = 2 * ‖y‖ := by
      have hsq1 : (‖tailVec y‖ * Real.sqrt (1 + (y 0 / ‖tailVec y‖) ^ 2)) ^ 2 = ‖y‖ ^ 2 := by
        have htail_sq : ∑ i : Fin 2, y i.succ ^ 2 = ‖tailVec y‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]; rfl
        rw [mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq (x := y),
          Fin.sum_univ_succ, htail_sq]
        field_simp [htn.ne']
        ring
      have h1 : ‖tailVec y‖ * Real.sqrt (1 + (y 0 / ‖tailVec y‖) ^ 2) = ‖y‖ := by
        have hnonneg : 0 ≤ ‖tailVec y‖ * Real.sqrt (1 + (y 0 / ‖tailVec y‖) ^ 2) :=
          mul_nonneg htn.le (Real.sqrt_nonneg _)
        nlinarith [norm_nonneg y]
      linarith
    change warpedFinslerOfPhi _ _ 0 y = F₂ y
    rw [warpedFinslerOfPhi_of_tailVec_ne_zero hty]
    simp only [F₂, warpedRatio_def, hα, smul_mulVec, one_mulVec]
    change ‖tailVec y‖ * (2 * Real.sqrt (1 + (y 0 / ‖tailVec y‖) ^ 2)) = ‖(2 : ℝ) • y‖
    rw [hnorm, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hbh_eq : busemannHausdorffSigma F₁ = busemannHausdorffSigma F₂ := by
    rw [busemannHausdorffSigma_def, busemannHausdorffSigma_def]
    congr 1
    exact measureReal_congr (hF_ae.mono fun y hy ↦ by simp only [mem_indicatrixBall]; rw [hy])
  have hbh : busemannHausdorffSigma F₁ = 8 := by
    rw [hbh_eq, busemannHausdorffSigma_comp_mulVec (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖)
      (by simp), busemannHausdorffSigma_norm]
    norm_num
  exact ⟨hbh, by rw [hbh]; norm_num⟩

/-- **README.md#formalization-notes Item 5 counterexample (`Theorem 3.2` and `Theorem 1.1`, lines
330, 355, 380).**
For `k(r) = exp(r)`, the exact logarithmic derivative coefficient is `g(r) = -k'(r) / k(r) = -1`,
whereas the paper's printed `-r k'(r) / k(r)` evaluates to `-r` (`0 ≠ -1` at `r = 0`). -/
theorem errata_g_factor_counterexample :
    let k : ℝ → ℝ := Real.exp
    let k' : ℝ → ℝ := Real.exp
    (-(k' 0 / k 0) = -1) ∧ (-(0 * (k' 0 / k 0)) ≠ -1) := by
  dsimp only
  simp

end WitnessesAndErrata

end Papers.arxiv_2011_12045
