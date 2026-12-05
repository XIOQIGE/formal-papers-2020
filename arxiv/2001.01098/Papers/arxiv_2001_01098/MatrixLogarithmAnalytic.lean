module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Kamm, Stefano Pagliarani, Andrea
   Pascucci, "On the Stochastic Magnus Expansion and Its Application to SPDEs",
   arXiv:2001.01098v5 (2022-05-19), https://arxiv.org/abs/2001.01098, DOI:
   https://doi.org/10.1007/s10915-021-01633-6. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2001_01098.MatrixLogarithm

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Logarithm.Naturality

/-!
# Analyticity, $C^2$ Regularity, and Resolvent Derivatives of the Matrix Logarithm

This module establishes the real-entry preservation, real and complex analyticity, $C^2$ smoothness
for Itô's formula, real-to-complex Fréchet derivative compatibility, and holomorphic
resolvent-integral derivative formulas for `NormedSpace.log` on the open spectral unit ball
$\{M : \|M - I_d\| < 1\}$, corresponding to Section 2.3 of Kamm, Pagliarani, and Pascucci,
*On the Stochastic Magnus Expansion and Its Application to SPDEs* (`arXiv:2001.01098v5`).

## Main declarations

* `Papers.arxiv_2001_01098.opNorm_map_ofReal`,
  `Papers.arxiv_2001_01098.map_ofReal_log_matrix`: spectral-norm isometry of entrywise
  complexification and preservation of real entries by `NormedSpace.log` on $\|M - I_d\| < 1$.
* `Papers.arxiv_2001_01098.analyticOnNhd_log_matrix_ball`,
  `Papers.arxiv_2001_01098.differentiableAt_log_matrix_ball`,
  `Papers.arxiv_2001_01098.differentiableOn_log_matrix_ball`,
  `Papers.arxiv_2001_01098.contDiffOn_log_matrix_real`,
  `Papers.arxiv_2001_01098.map_ofReal_fderiv_log_matrix`: analyticity, Fréchet differentiability,
  real $C^2$ regularity for Itô's formula, and complexification compatibility of `fderiv ℝ` with
  `fderiv ℂ` on $\{M : \|M - I_d\| < 1\}$.
* `Papers.arxiv_2001_01098.analyticOnNhd_complex_log_comp`,
  `Papers.arxiv_2001_01098.differentiableOn_complex_log_comp`,
  `Papers.arxiv_2001_01098.integrableOn_resolvent_log_deriv`,
  `Papers.arxiv_2001_01098.fderiv_complex_log_matrix_apply`,
  `Papers.arxiv_2001_01098.hasDerivAt_complex_log_comp`,
  `Papers.arxiv_2001_01098.deriv_log_ne_add_resolvent_integral_fin_one`: holomorphicity of
  composed matrix families $z \mapsto \log X(z)$, differentiated resolvent-integral formula, and
  scalar sign witness.

## Source correspondence

* `magnus_final.tex` (`arXiv:2001.01098v5`):
  - `\label{eq:Omega_eps_delta}` and proof of `\label{th:convergence}` Parts (i)–(ii)
    (lines 1848–1905):
    `Papers.arxiv_2001_01098.map_ofReal_log_matrix`,
    `Papers.arxiv_2001_01098.analyticOnNhd_log_matrix_ball`,
    `Papers.arxiv_2001_01098.contDiffOn_log_matrix_real`,
    `Papers.arxiv_2001_01098.map_ofReal_fderiv_log_matrix`,
    `Papers.arxiv_2001_01098.analyticOnNhd_complex_log_comp`,
    `Papers.arxiv_2001_01098.differentiableOn_complex_log_comp`,
    `Papers.arxiv_2001_01098.fderiv_complex_log_matrix_apply`,
    `Papers.arxiv_2001_01098.hasDerivAt_complex_log_comp`.

## Formalization notes

* Sign note on the inline resolvent-derivative display in the proof of `\label{th:convergence}`
  Part (ii) (`magnus_final.tex`, lines 1868–1871): differentiating $(\mu I_d + X)^{-1}$ introduces
  a minus sign, so the second integral term carries a minus sign rather than a plus sign
  (`Papers.arxiv_2001_01098.fderiv_complex_log_matrix_apply`,
  `Papers.arxiv_2001_01098.hasDerivAt_complex_log_comp`, and
  `Papers.arxiv_2001_01098.deriv_log_ne_add_resolvent_integral_fin_one`); this sign does not
  affect the holomorphicity conclusion on lines 1865–1866.
-/

public section

noncomputable section

namespace Papers.arxiv_2001_01098

open Filter Matrix MeasureTheory NormedSpace Set
open scoped ContDiff Matrix Matrix.Norms.L2Operator Topology

/-! ### 1. Realness Preservation, Analyticity, and $C^2$ Regularity -/

/-- Entrywise complexification `A ↦ A.map Complex.ofRealHom` preserves the Euclidean spectral
norm `Matrix.Norms.L2Operator`. -/
theorem opNorm_map_ofReal {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖A.map Complex.ofRealHom‖ = ‖A‖ := by
  let AC : Matrix (Fin d) (Fin d) ℂ := A.map Complex.ofRealHom
  refine le_antisymm ?_ ?_
  · rw [← l2_opNorm_toEuclideanCLM]
    refine (toEuclideanCLM (n := Fin d) (𝕜 := ℂ) AC).opNorm_le_bound (norm_nonneg A) fun z ↦ ?_
    let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ (z.ofLp i).re)
    let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ (z.ofLp i).im)
    have hz_norm : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [x, y, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Real.norm_eq_abs, sq_abs]
      ring
    have hAz_norm : ‖toEuclideanCLM (n := Fin d) (𝕜 := ℂ) AC z‖ ^ 2 =
        ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A x‖ ^ 2 +
          ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [ofLp_toEuclideanCLM, mulVec, dotProduct, AC, map_apply, Complex.ofRealHom_eq_coe,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.re_sum, Complex.im_sum,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul, Real.norm_eq_abs, sq_abs, x, y]
      ring
    have hx_le : ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A x‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖x‖ ^ 2 := by
      have h := (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A).le_opNorm x
      rw [l2_opNorm_toEuclideanCLM] at h
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2
    have hy_le : ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A y‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖y‖ ^ 2 := by
      have h := (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A).le_opNorm y
      rw [l2_opNorm_toEuclideanCLM] at h
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg z))).mp ?_
    rw [mul_pow, hAz_norm, hz_norm, mul_add]
    exact add_le_add hx_le hy_le
  · rw [← l2_opNorm_toEuclideanCLM (A := A)]
    refine (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A).opNorm_le_bound (norm_nonneg AC) fun x ↦ ?_
    let z : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun i ↦ (x.ofLp i : ℂ))
    have hz_eq : ‖z‖ = ‖x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [z]
    have hAz_eq : ‖toEuclideanCLM (n := Fin d) (𝕜 := ℂ) AC z‖ =
        ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hentry : (AC *ᵥ z.ofLp) i = ((A *ᵥ x.ofLp) i : ℂ) := by
        simp [AC, z, mulVec, dotProduct]
      simp [ofLp_toEuclideanCLM, hentry]
    have h := (toEuclideanCLM (n := Fin d) (𝕜 := ℂ) AC).le_opNorm z
    rwa [l2_opNorm_toEuclideanCLM, hz_eq, hAz_eq] at h

/-- Realness preservation of the matrix logarithm (`\label{eq:Omega_eps_delta}`): for
`M : Matrix (Fin d) (Fin d) ℝ` with `‖M - 1‖ < 1`, complexifying `NormedSpace.log M` agrees with
the complex matrix logarithm `NormedSpace.log (M.map Complex.ofRealHom)`. -/
theorem map_ofReal_log_matrix {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : ‖M - 1‖ < 1) :
    (NormedSpace.log M).map Complex.ofRealHom = NormedSpace.log (M.map Complex.ofRealHom) := by
  let : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℝ) := TauCeti.normedAlgebraRatOfReal
  let f : Matrix (Fin d) (Fin d) ℝ →+* Matrix (Fin d) (Fin d) ℂ := Complex.ofRealHom.mapMatrix
  have hf_cont : Continuous f :=
    continuous_matrix fun i j ↦ Complex.continuous_ofReal.comp (continuous_id.matrix_elem i j)
  have hball : M ∈ Metric.ball (1 : Matrix (Fin d) (Fin d) ℝ) 1 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hM
  exact NormedSpace.map_log_of_mem_ball f hf_cont hball

/-- `NormedSpace.log` is `𝕜`-analytic on the open spectral unit ball `{M | ‖M - 1‖ < 1}` over
both `ℝ` and `ℂ` (`[RCLike 𝕜]`). -/
theorem analyticOnNhd_log_matrix_ball {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} :
    AnalyticOnNhd 𝕜 (NormedSpace.log : Matrix (Fin d) (Fin d) 𝕜 → Matrix (Fin d) (Fin d) 𝕜)
      {M | ‖M - 1‖ < 1} := by
  intro M hM
  have hM' : M ∈ Metric.eball (1 : Matrix (Fin d) (Fin d) 𝕜) 1 := by
    simpa only [Metric.mem_eball, edist_dist, dist_eq_norm, Set.mem_ofPred_eq] using
      ENNReal.ofReal_lt_one.mpr hM
  exact (NormedSpace.log_hasFPowerSeriesOnBall 𝕜 (Matrix (Fin d) (Fin d) 𝕜)).analyticAt_of_mem hM'

/-- `NormedSpace.log` is `𝕜`-differentiable at every `M : Matrix (Fin d) (Fin d) 𝕜` satisfying
`‖M - 1‖ < 1`. -/
theorem differentiableAt_log_matrix_ball {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {M : Matrix (Fin d) (Fin d) 𝕜} (hM : ‖M - 1‖ < 1) :
    DifferentiableAt 𝕜
      (NormedSpace.log : Matrix (Fin d) (Fin d) 𝕜 → Matrix (Fin d) (Fin d) 𝕜) M :=
  (analyticOnNhd_log_matrix_ball M hM).differentiableAt

/-- `NormedSpace.log` is `𝕜`-differentiable on the open spectral unit ball `{M | ‖M - 1‖ < 1}`. -/
theorem differentiableOn_log_matrix_ball {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} :
    DifferentiableOn 𝕜
      (NormedSpace.log : Matrix (Fin d) (Fin d) 𝕜 → Matrix (Fin d) (Fin d) 𝕜)
      {M | ‖M - 1‖ < 1} :=
  analyticOnNhd_log_matrix_ball.differentiableOn

/-- Real $C^2$ smoothness of `NormedSpace.log` on `{M : Matrix (Fin d) (Fin d) ℝ | ‖M - 1‖ < 1}`
for Itô's formula. -/
theorem contDiffOn_log_matrix_real {d : ℕ} :
    ContDiffOn ℝ 2 (NormedSpace.log : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
      {M | ‖M - 1‖ < 1} :=
  (analyticOnNhd_log_matrix_ball (𝕜 := ℝ) (d := d)).contDiffOn_of_completeSpace

/-- Complexifying the real Fréchet derivative of `NormedSpace.log` at `M : Matrix (Fin d) (Fin d) ℝ`
(`‖M - 1‖ < 1`) in direction `H` agrees with the complex Fréchet derivative at
`M.map Complex.ofRealHom` in direction `H.map Complex.ofRealHom`. -/
theorem map_ofReal_fderiv_log_matrix {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : ‖M - 1‖ < 1) (H : Matrix (Fin d) (Fin d) ℝ) :
    (fderiv ℝ (NormedSpace.log : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) M H).map
      Complex.ofRealHom =
    fderiv ℂ (NormedSpace.log : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ)
      (M.map Complex.ofRealHom) (H.map Complex.ofRealHom) := by
  let : NormedSpace ℝ (Matrix (Fin d) (Fin d) ℂ) := Matrix.l2OpNormedAlgebraReal.toNormedSpace
  let ι : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℂ :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ A.map Complex.ofRealHom
        map_add' := fun A B ↦ by ext i j; simp
        map_smul' := fun r A ↦ by ext i j; simp [Complex.real_smul] }
      1 fun A ↦ by
        change ‖A.map Complex.ofRealHom‖ ≤ 1 * ‖A‖
        rw [one_mul, opNorm_map_ofReal]
  have hMC : ‖M.map Complex.ofRealHom - 1‖ < 1 := by
    have hsub : M.map Complex.ofRealHom - 1 = (M - 1).map Complex.ofRealHom := by
      change Complex.ofRealHom.mapMatrix M - 1 = Complex.ofRealHom.mapMatrix (M - 1)
      rw [map_sub, map_one]
    rwa [hsub, opNorm_map_ofReal]
  have hlineR : HasDerivAt (fun t : ℝ ↦ M + t • H) H 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id (0 : ℝ)).smul_const H).const_add M
  have hd_left : HasDerivAt (fun t : ℝ ↦ ι (NormedSpace.log (M + t • H)))
      (ι (fderiv ℝ NormedSpace.log M H)) 0 := by
    have hlogR := (differentiableAt_log_matrix_ball hM).hasFDerivAt
    have hc : HasDerivAt (fun t : ℝ ↦ NormedSpace.log (M + t • H))
        (fderiv ℝ NormedSpace.log M H) 0 := by
      simpa using! hlogR.comp_hasDerivAt_of_eq 0 hlineR (by simp)
    exact ι.hasFDerivAt.comp_hasDerivAt 0 hc
  have hlineC : HasDerivAt
      (fun w : ℂ ↦ M.map Complex.ofRealHom + w • H.map Complex.ofRealHom)
      (H.map Complex.ofRealHom) 0 := by
    simpa only [one_smul] using!
      ((hasDerivAt_id (0 : ℂ)).smul_const (H.map Complex.ofRealHom)).const_add
        (M.map Complex.ofRealHom)
  have hd_C : HasDerivAt
      (fun w : ℂ ↦ NormedSpace.log (M.map Complex.ofRealHom + w • H.map Complex.ofRealHom))
      (fderiv ℂ NormedSpace.log (M.map Complex.ofRealHom) (H.map Complex.ofRealHom)) 0 := by
    have hlogC := (differentiableAt_log_matrix_ball hMC).hasFDerivAt
    simpa using! hlogC.comp_hasDerivAt_of_eq 0 hlineC (by simp)
  have hd_right : HasDerivAt
      (fun t : ℝ ↦ NormedSpace.log (M.map Complex.ofRealHom + (t : ℂ) • H.map Complex.ofRealHom))
      (fderiv ℂ NormedSpace.log (M.map Complex.ofRealHom) (H.map Complex.ofRealHom)) 0 := by
    have hc := (hd_C.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0
      Complex.ofRealCLM.hasFDerivAt.hasDerivAt rfl
    simpa [one_smul] using! hc
  have hopen : IsOpen {A : Matrix (Fin d) (Fin d) ℝ | ‖A - 1‖ < 1} :=
    isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
  have hev : (fun t : ℝ ↦ ι (NormedSpace.log (M + t • H))) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦
        NormedSpace.log (M.map Complex.ofRealHom + (t : ℂ) • H.map Complex.ofRealHom) := by
    have hcont : Continuous (fun t : ℝ ↦ M + t • H) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hmem : {t : ℝ | ‖(M + t • H) - 1‖ < 1} ∈ 𝓝 (0 : ℝ) :=
      (hopen.preimage hcont).mem_nhds (by simpa using hM)
    filter_upwards [hmem] with t ht
    change (NormedSpace.log (M + t • H)).map Complex.ofRealHom = _
    rw [map_ofReal_log_matrix ht]
    congr 1; ext i j; simp
  exact hd_left.unique (hd_right.congr_of_eventuallyEq hev)

/-! ### 2. Holomorphic Parameter Dependence and Differentiated Resolvent Integral -/

/-- Complex analyticity (holomorphicity) of a composed family `z ↦ NormedSpace.log (X z)` on any
domain `U` in a complex normed space `E` (such as `ℂ` or `ℂ × ℂ`) whenever `X` is analytic on `U`
and takes values in `{M | ‖M - 1‖ < 1}`. -/
theorem analyticOnNhd_complex_log_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {d : ℕ} {X : E → Matrix (Fin d) (Fin d) ℂ} {U : Set E}
    (hX : AnalyticOnNhd ℂ X U) (hball : ∀ z ∈ U, ‖X z - 1‖ < 1) :
    AnalyticOnNhd ℂ (fun z ↦ NormedSpace.log (X z)) U :=
  fun z hz ↦ (analyticOnNhd_log_matrix_ball (X z) (hball z hz)).comp (hX z hz)

/-- Complex differentiability (holomorphicity) of `z ↦ NormedSpace.log (X z)` on `U` whenever `X`
is complex-differentiable on `U` and `∀ z ∈ U, ‖X z - 1‖ < 1`. -/
theorem differentiableOn_complex_log_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {d : ℕ} {X : E → Matrix (Fin d) (Fin d) ℂ} {U : Set E}
    (hX : DifferentiableOn ℂ X U) (hball : ∀ z ∈ U, ‖X z - 1‖ < 1) :
    DifferentiableOn ℂ (fun z ↦ NormedSpace.log (X z)) U :=
  analyticOnNhd_log_matrix_ball.differentiableOn.comp hX hball

private lemma norm_resolvent_deriv_le {d : ℕ} {A H : Matrix (Fin d) (Fin d) ℂ}
    {μ r : ℝ} (hμ : 0 ≤ μ) (hr : r < 1) (hAr : ‖A - 1‖ ≤ r) :
    ‖(((1 + μ)⁻¹ : ℝ) : ℂ) •
      (((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + A)⁻¹ * H *
        ((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + A)⁻¹)‖ ≤
      (‖H‖ * ((1 - r) ^ 2)⁻¹) * ((1 + μ) ^ 3)⁻¹ := by
  have hpos : (0 : ℝ) < 1 + μ := by linarith
  have h1r : 0 < 1 - r := sub_pos.mpr hr
  have hres : ‖((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + A)⁻¹‖ ≤ ((1 + μ) * (1 - r))⁻¹ :=
    (opNorm_inv_smul_one_add_le (hAr.trans_lt hr) hμ).2.trans <|
      inv_anti₀ (mul_pos hpos h1r) (mul_le_mul_of_nonneg_left (sub_le_sub_left hAr 1) hpos.le)
  rw [norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  have hprod : ‖((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + A)⁻¹ * H *
      ((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + A)⁻¹‖ ≤
      ((1 + μ) * (1 - r))⁻¹ * ‖H‖ * ((1 + μ) * (1 - r))⁻¹ :=
    ((l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _)
      (norm_nonneg _))).trans (mul_le_mul (mul_le_mul_of_nonneg_right hres (norm_nonneg _))
        hres (norm_nonneg _) (by positivity))
  calc
    (1 + μ)⁻¹ * ‖((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + A)⁻¹ * H *
        ((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + A)⁻¹‖
        ≤ (1 + μ)⁻¹ * (((1 + μ) * (1 - r))⁻¹ * ‖H‖ * ((1 + μ) * (1 - r))⁻¹) :=
          mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hpos.le)
    _ = (‖H‖ * ((1 - r) ^ 2)⁻¹) * ((1 + μ) ^ 3)⁻¹ := by
          have h1r_ne : 1 - r ≠ 0 := h1r.ne'
          have h1μ_ne : 1 + μ ≠ 0 := hpos.ne'
          field_simp

/-- Bochner integrability of the differentiated resolvent integrand
`μ ↦ ((1 + μ)⁻¹ : ℂ) • (((μ : ℂ) • 1 + M)⁻¹ * H * ((μ : ℂ) • 1 + M)⁻¹)` on `[0, ∞)` for
`‖M - 1‖ < 1` and any direction `H : Matrix (Fin d) (Fin d) ℂ`. -/
theorem integrableOn_resolvent_log_deriv {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : ‖M - 1‖ < 1) (H : Matrix (Fin d) (Fin d) ℂ) :
    IntegrableOn
      (fun μ : ℝ ↦ (((1 + μ)⁻¹ : ℝ) : ℂ) •
        (((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + M)⁻¹ * H *
          ((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + M)⁻¹))
      (Ici 0) volume := by
  let : NormedSpace ℝ (Matrix (Fin d) (Fin d) ℂ) := Matrix.l2OpNormedAlgebraReal.toNormedSpace
  have hmeas : Measurable (fun μ : ℝ ↦ (((1 + μ)⁻¹ : ℝ) : ℂ) •
      (((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + M)⁻¹ * H *
        ((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + M)⁻¹)) := by fun_prop
  have hdom : IntegrableOn
      (fun μ : ℝ ↦ (‖H‖ * ((1 - ‖M - 1‖) ^ 2)⁻¹) * ((1 + μ) ^ 3)⁻¹) (Ici 0) volume :=
    (integrableOn_and_integral_inv_one_add_pow 1).1.const_mul _
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with μ hμ
  exact norm_resolvent_deriv_le hμ hM le_rfl

/-- Exact complex Fréchet derivative of `NormedSpace.log` on `{M | ‖M - 1‖ < 1}` expressed via the
resolvent integral, carrying the minus sign from differentiating $(\mu I_d + M)^{-1}$. -/
theorem fderiv_complex_log_matrix_apply {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : ‖M - 1‖ < 1) (H : Matrix (Fin d) (Fin d) ℂ) :
    fderiv ℂ (NormedSpace.log : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) M H =
      H * (∫ μ in Ici (0 : ℝ),
        (((1 + μ)⁻¹ : ℝ) : ℂ) • ((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + M)⁻¹) -
      (M - 1) * ∫ μ in Ici (0 : ℝ), (((1 + μ)⁻¹ : ℝ) : ℂ) •
        (((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + M)⁻¹ * H *
          ((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + M)⁻¹) := by
  let : NormedSpace ℝ (Matrix (Fin d) (Fin d) ℂ) := Matrix.l2OpNormedAlgebraReal.toNormedSpace
  have h1r : 0 < 1 - ‖M - 1‖ := sub_pos.mpr hM
  let ε : ℝ := (1 - ‖M - 1‖) / (2 * (‖H‖ + 1))
  have hε_pos : 0 < ε := div_pos h1r (by positivity)
  let r : ℝ := (1 + ‖M - 1‖) / 2
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hball_bound : ∀ s ∈ Metric.ball (0 : ℂ) ε, ‖(M + s • H) - 1‖ ≤ r := by
    intro s hs
    have hs_lt : ‖s‖ < ε := by simpa only [Metric.mem_ball, dist_zero_right] using hs
    have hsH : ‖s • H‖ ≤ (1 - ‖M - 1‖) / 2 := by
      rw [norm_smul]
      have h1 : ‖s‖ * ‖H‖ ≤ ε * (‖H‖ + 1) :=
        mul_le_mul hs_lt.le (by linarith) (norm_nonneg _) hε_pos.le
      have h2 : ε * (‖H‖ + 1) = (1 - ‖M - 1‖) / 2 := by
        dsimp [ε]
        have hne : ‖H‖ + 1 ≠ 0 := by positivity
        field_simp
      exact h1.trans_eq h2
    calc
      ‖(M + s • H) - 1‖ = ‖(M - 1) + s • H‖ := by rw [add_sub_right_comm]
      _ ≤ ‖M - 1‖ + ‖s • H‖ := norm_add_le _ _
      _ ≤ ‖M - 1‖ + (1 - ‖M - 1‖) / 2 := add_le_add_right hsH _
      _ = r := by dsimp [r]; ring
  let F : ℂ → ℝ → Matrix (Fin d) (Fin d) ℂ := fun s μ ↦
    (((1 + μ)⁻¹ : ℝ) : ℂ) • ((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (M + s • H))⁻¹
  let F' : ℂ → ℝ → Matrix (Fin d) (Fin d) ℂ := fun s μ ↦
    -((((1 + μ)⁻¹ : ℝ) : ℂ) •
      (((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (M + s • H))⁻¹ * H *
        ((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (M + s • H))⁻¹))
  let ν : Measure ℝ := volume.restrict (Ici (0 : ℝ))
  have hF_meas : ∀ᶠ s in 𝓝 (0 : ℂ), AEStronglyMeasurable (F s) ν :=
    Filter.Eventually.of_forall fun s ↦ (by fun_prop : Measurable (F s)).aestronglyMeasurable
  have hF_int : Integrable (F 0) ν := by
    simpa only [F, zero_smul, add_zero] using (integrableOn_resolvent_log hM).integrable
  have hF'_meas : AEStronglyMeasurable (F' 0) ν :=
    (by fun_prop : Measurable (F' 0)).aestronglyMeasurable
  let bound : ℝ → ℝ := fun μ ↦ (‖H‖ * ((1 - r) ^ 2)⁻¹) * ((1 + μ) ^ 3)⁻¹
  have hbound_int : Integrable bound ν :=
    (integrableOn_and_integral_inv_one_add_pow 1).1.const_mul _
  have h_bound : ∀ᵐ μ ∂ν, ∀ s ∈ Metric.ball (0 : ℂ) ε, ‖F' s μ‖ ≤ bound μ := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with μ hμ s hs
    simpa only [F', norm_neg] using norm_resolvent_deriv_le hμ hr_lt (hball_bound s hs)
  have h_diff : ∀ᵐ μ ∂ν, ∀ s ∈ Metric.ball (0 : ℂ) ε, HasDerivAt (F · μ) (F' s μ) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with μ hμ s hs
    have hMs_lt : ‖(M + s • H) - 1‖ < 1 := (hball_bound s hs).trans_lt hr_lt
    obtain ⟨u, hu⟩ := isUnit_smul_one_add_of_opNorm_sub_one_lt_one hMs_lt hμ
    have hlin : HasDerivAt (fun w : ℂ ↦ (μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (M + w • H))
        H s := by
      simpa only [one_smul] using! (((hasDerivAt_id s).smul_const H).const_add M).const_add
        ((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    have hinv_d : HasDerivAt
        (fun w : ℂ ↦ ((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (M + w • H))⁻¹)
        (-(((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (M + s • H))⁻¹ * H *
          ((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (M + s • H))⁻¹)) s := by
      have hi := (hasFDerivAt_ringInverse (𝕜 := ℂ) u).comp_hasDerivAt_of_eq s hlin hu
      simpa [Matrix.nonsing_inv_eq_ringInverse, hu,
        ContinuousLinearMap.mulLeftRight_apply] using! hi
    simpa only [F, F', smul_neg] using! hinv_d.const_smul (((1 + μ)⁻¹ : ℝ) : ℂ)
  have hint_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℂ) hε_pos) hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  have hsub_d : HasDerivAt (fun s : ℂ ↦ (M + s • H) - 1) H 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id (0 : ℂ)).smul_const H).const_add M).sub_const 1
  have hprod_d := hsub_d.mul hint_deriv
  have hev_eq : (fun s : ℂ ↦ NormedSpace.log (M + s • H)) =ᶠ[𝓝 (0 : ℂ)]
      fun s : ℂ ↦ ((M + s • H) - 1) * ∫ μ, F s μ ∂ν := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε_pos] with s hs
    exact log_eq_mul_resolvent_integral ((hball_bound s hs).trans_lt hr_lt)
  have hlog_fderiv : HasFDerivAt
      (NormedSpace.log : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ)
      (fderiv ℂ NormedSpace.log M) M :=
    (analyticOnNhd_log_matrix_ball M hM).differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun s : ℂ ↦ M + s • H) H 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id (0 : ℂ)).smul_const H).const_add M
  have hlog_d : HasDerivAt (fun s : ℂ ↦ NormedSpace.log (M + s • H))
      (fderiv ℂ NormedSpace.log M H) 0 := by
    simpa using! hlog_fderiv.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hlog_d' := hprod_d.congr_of_eventuallyEq hev_eq
  have heq := hlog_d.unique hlog_d'
  rw [heq]
  simp only [F, F', zero_smul, add_zero, ν, integral_neg, mul_neg, ← sub_eq_add_neg]

/-- Resolvent-integral derivative formula along a holomorphic curve
`X : ℂ → Matrix (Fin d) (Fin d) ℂ`: if `HasDerivAt X X' z` and `‖X z - 1‖ < 1`, then
`w ↦ NormedSpace.log (X w)` has complex derivative
`X' * ∫_0^∞ (1 + μ)⁻¹ (μ I + X z)⁻¹ dμ - (X z - 1) * ∫_0^∞ (1 + μ)⁻¹ (μ I + X z)⁻¹ X'
(μ I + X z)⁻¹ dμ` at `z`. -/
theorem hasDerivAt_complex_log_comp {d : ℕ} {X : ℂ → Matrix (Fin d) (Fin d) ℂ}
    {X' : Matrix (Fin d) (Fin d) ℂ} {z : ℂ}
    (hX : HasDerivAt X X' z) (hball : ‖X z - 1‖ < 1) :
    HasDerivAt (fun w : ℂ ↦ NormedSpace.log (X w))
      (X' * (∫ μ in Ici (0 : ℝ),
          (((1 + μ)⁻¹ : ℝ) : ℂ) • ((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + X z)⁻¹) -
        (X z - 1) * ∫ μ in Ici (0 : ℝ), (((1 + μ)⁻¹ : ℝ) : ℂ) •
          (((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + X z)⁻¹ * X' *
            ((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + X z)⁻¹)) z := by
  have hfderiv : HasFDerivAt
      (NormedSpace.log : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ)
      (fderiv ℂ NormedSpace.log (X z)) (X z) :=
    (analyticOnNhd_log_matrix_ball (X z) hball).differentiableAt.hasFDerivAt
  simpa only [Function.comp_def, fderiv_complex_log_matrix_apply hball X'] using!
    hfderiv.comp_hasDerivAt z hX

/-- Scalar (`d = 1`) witness confirming the minus sign in the second resolvent-derivative term:
at `M = (3 / 2 : ℂ) • 1` (`‖M - 1‖ = 1 / 2 < 1 - e^{-π} < 1`) and `H = 1`, the derivative of
`s ↦ NormedSpace.log (M + s • H)` at `0` does not equal the `+`-sign expression. -/
theorem deriv_log_ne_add_resolvent_integral_fin_one :
    let M : Matrix (Fin 1) (Fin 1) ℂ := (3 / 2 : ℂ) • 1
    let H : Matrix (Fin 1) (Fin 1) ℂ := 1
    ‖M - 1‖ < 1 - Real.exp (-Real.pi) ∧
      fderiv ℂ (NormedSpace.log : Matrix (Fin 1) (Fin 1) ℂ → Matrix (Fin 1) (Fin 1) ℂ) M H ≠
        H * (∫ μ in Ici (0 : ℝ),
            (((1 + μ)⁻¹ : ℝ) : ℂ) • ((μ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) + M)⁻¹) +
          (M - 1) * ∫ μ in Ici (0 : ℝ), (((1 + μ)⁻¹ : ℝ) : ℂ) •
            (((μ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) + M)⁻¹ * H *
              ((μ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) + M)⁻¹) := by
  intro M H
  have hM_norm : ‖M - 1‖ = 1 / 2 := by
    have hsub : M - 1 = (1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j; fin_cases i; fin_cases j; simp [M]; norm_num
    rw [hsub, l2_opNorm_smul_one]; norm_num
  have hexp_lt : Real.exp (-Real.pi) < 1 / 2 := by
    have h1 : Real.exp (-Real.pi) < Real.exp (-1) :=
      Real.exp_lt_exp.mpr (by linarith [Real.two_le_pi])
    have h2 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by positivity)]
      linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
    exact h1.trans h2
  have hM_thresh : ‖M - 1‖ < 1 - Real.exp (-Real.pi) := by linarith
  have hM1 : ‖M - 1‖ < 1 := by linarith [Real.exp_pos (-Real.pi)]
  refine ⟨hM_thresh, ?_⟩
  rw [fderiv_complex_log_matrix_apply hM1 H]
  intro heq
  let A₀ : Matrix (Fin 1) (Fin 1) ℂ :=
    H * ∫ μ in Ici (0 : ℝ), (((1 + μ)⁻¹ : ℝ) : ℂ) • ((μ : ℂ) • 1 + M)⁻¹
  let B : Matrix (Fin 1) (Fin 1) ℂ :=
    (M - 1) * ∫ μ in Ici (0 : ℝ), (((1 + μ)⁻¹ : ℝ) : ℂ) •
      (((μ : ℂ) • 1 + M)⁻¹ * H * ((μ : ℂ) • 1 + M)⁻¹)
  have heq' : A₀ - B = A₀ + B := heq
  have hB0 : B = 0 := by
    have h2B : (2 : ℂ) • B = 0 := by
      rw [two_smul]
      exact (by abel : B + B = (A₀ + B) - (A₀ - B)).trans (sub_eq_zero.mpr heq'.symm)
    exact (smul_eq_zero.mp h2B).resolve_left (by norm_num)
  let : NormedSpace ℝ (Matrix (Fin 1) (Fin 1) ℂ) := Matrix.l2OpNormedAlgebraReal.toNormedSpace
  let ev00 : Matrix (Fin 1) (Fin 1) ℂ →L[ℝ] ℝ :=
    Complex.reCLM.comp
      { toLinearMap := Matrix.entryLinearMap ℝ ℂ 0 0, cont := continuous_id.matrix_elem 0 0 }
  have hint := integrableOn_resolvent_log_deriv hM1 H
  have hfun_eq : ∀ μ ∈ Ici (0 : ℝ),
      ev00 ((((1 + μ)⁻¹ : ℝ) : ℂ) • (((μ : ℂ) • 1 + M)⁻¹ * H * ((μ : ℂ) • 1 + M)⁻¹)) =
        (1 + μ)⁻¹ * ((μ + 3 / 2) ^ 2)⁻¹ := fun μ hμ ↦ by
    have hpos : (0 : ℝ) < μ + 3 / 2 := by linarith [mem_Ici.mp hμ]
    have hinv_mat : ((μ : ℂ) • 1 + M)⁻¹ = (((μ + 3 / 2)⁻¹ : ℝ) : ℂ) • 1 := by
      refine inv_eq_right_inv ?_
      ext i j
      rcases Subsingleton.elim i 0 with rfl; rcases Subsingleton.elim j 0 with rfl
      simp only [M, Matrix.mul_apply, Fin.sum_univ_one, Matrix.add_apply, Matrix.smul_apply,
        one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_inv]
      rw [show (μ : ℂ) + 3 / 2 = ((μ + 3 / 2 : ℝ) : ℂ) by push_cast; ring]
      exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne')
    change (((((1 + μ)⁻¹ : ℝ) : ℂ) •
      (((μ : ℂ) • 1 + M)⁻¹ * H * ((μ : ℂ) • 1 + M)⁻¹)) 0 0).re = _
    rw [hinv_mat]
    simp only [H, mul_one, smul_mul_assoc, one_mul, smul_smul, Matrix.smul_apply, one_apply_eq,
      smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re, sq, ← mul_inv]
  have hB_entry : ev00 B = (1 / 2 : ℝ) *
      ∫ μ in Ici (0 : ℝ), (1 + μ)⁻¹ * ((μ + 3 / 2) ^ 2)⁻¹ := by
    have hMsub : M - 1 = (1 / 2 : ℝ) • 1 := by
      ext i j; fin_cases i; fin_cases j; simp [M]; norm_num
    change ev00 ((M - 1) * ∫ μ in Ici (0 : ℝ), _) = _
    rw [hMsub, smul_mul_assoc, one_mul, map_smul, smul_eq_mul,
      ← ev00.integral_comp_comm hint.integrable]
    exact congrArg ((1 / 2 : ℝ) * ·) (setIntegral_congr_fun measurableSet_Ici hfun_eq)
  have hscalar_int : IntegrableOn (fun μ : ℝ ↦ (1 + μ)⁻¹ * ((μ + 3 / 2) ^ 2)⁻¹) (Ici 0) volume := by
    have h : IntegrableOn (fun μ : ℝ ↦ ev00 ((((1 + μ)⁻¹ : ℝ) : ℂ) •
        (((μ : ℂ) • 1 + M)⁻¹ * H * ((μ : ℂ) • 1 + M)⁻¹))) (Ici 0) volume :=
      ev00.integrable_comp hint.integrable
    exact h.congr_fun hfun_eq measurableSet_Ici
  have hge_Icc : (∫ μ in Icc (0 : ℝ) 1, (1 + μ)⁻¹ * ((μ + 3 / 2) ^ 2)⁻¹) ≤
      ∫ μ in Ici (0 : ℝ), (1 + μ)⁻¹ * ((μ + 3 / 2) ^ 2)⁻¹ :=
    setIntegral_mono_set hscalar_int
      (by filter_upwards [ae_restrict_mem measurableSet_Ici] with μ hμ
          have : 0 ≤ μ := hμ; positivity)
      (Eventually.of_forall Icc_subset_Ici_self)
  have hlow_Icc : (∫ μ in Icc (0 : ℝ) 1, (1 / 2 : ℝ) * (4 / 25 : ℝ)) ≤
      ∫ μ in Icc (0 : ℝ) 1, (1 + μ)⁻¹ * ((μ + 3 / 2) ^ 2)⁻¹ := by
    refine setIntegral_mono_on (integrableOn_const (by simp))
      (hscalar_int.mono_set Icc_subset_Ici_self) measurableSet_Icc fun μ ⟨h0, h1⟩ ↦ ?_
    have ha : (1 / 2 : ℝ) ≤ (1 + μ)⁻¹ := one_div (2 : ℝ) ▸ inv_anti₀ (by positivity) (by linarith)
    have hb : (4 / 25 : ℝ) ≤ ((μ + 3 / 2) ^ 2)⁻¹ := by
      have hinv := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2 :
        (μ + 3 / 2) ^ 2 ≤ (5 / 2) ^ 2)
      norm_num at hinv ⊢; exact hinv
    exact mul_le_mul ha hb (by positivity) (by positivity)
  have hconst : (∫ μ in Icc (0 : ℝ) 1, (1 / 2 : ℝ) * (4 / 25 : ℝ)) = 2 / 25 := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one]; norm_num
  have hev0 : ev00 B = 0 := by rw [hB0, map_zero]
  linarith [hlow_Icc.trans hge_Icc]

end Papers.arxiv_2001_01098
