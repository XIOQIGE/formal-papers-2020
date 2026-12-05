/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swapnil Yadav, Kazi Alam, K. A. Muttalib,
   Dong Wang, "Nonmonotonic confining potential and eigenvalue density transition for
   generalized random matrix model", arXiv:2010.08856 (v1), https://arxiv.org/abs/2010.08856v1,
   DOI: https://doi.org/10.1103/PhysRevE.103.042137. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2010_08856.Defs
public import Papers.arxiv_2010_08856.JoukowskyContours
public import Papers.arxiv_2010_08856.LaguerreEquilibrium
public import Papers.arxiv_2010_08856.PhenomenologicalModel
public import Papers.arxiv_2010_08856.RiemannHilbertIntegralEq
public import TauCeti.Probability.Distributions.MarchenkoPastur.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion

/-!
# Hard-Edge Diagram Synthesis, Transform Analyticity, and Conductance Distribution

Synthesizes remaining mathematical content from `betaensembles_version3.tex` (`arXiv:2010.08856v1`)
and schematic Figs. 1 and 13 (`figures/mapping_sch.pdf`, `figures/mapping_soft_sch.pdf`):
* Critical point `S_b = 1 / θ` and boundary-ray limits `(5)`/`(6)` bounding `ℍ_θ` on Fig. 1
  (`hardEdgeJoukowsky`) and Fig. 13 (`softEdgeJoukowsky`), plus endpoint limits `ν₁(0⁺) = 1 / θ`
  and `ν₁(π⁻) = -1`.
* Analyticity, conjugation symmetry, and Stieltjes--Perron inversion for `stieltjesTransform`
  and `thetaStieltjesTransform` on `ℍ_θ \ [a, b]` (Eq. (2.5)).
* Unscaled Eq. (A1)/(A5) Euler--Lagrange variational theorem for
  `TauCeti.Probability.marchenkoPastur 1` (`V(x) = ((1 + γ)/2) x`).
* Section 6 conductance distribution `P(g)` (Eq. (6.1)), density-measure conductance equality
  (Eq. (1.2)), and intended-domain non-vacuity witnesses + Case-1 Eq. (B3) counterexample
  with `0 < c₁ < c₀` and `1 < θ`.

## Source correspondence (`betaensembles_version3.tex`, `arXiv:2010.08856v1`)

*  (Eq. (1.1)): `gammaEnsembleJPD_pos_witness`.
*  (Eq. (1.2)): `one_add_sinh_sq_inv_eq_conductanceKernel`,
  `sum_one_add_sinh_sq_inv_eq_totalConductance`,
  `channelConductance_withDensity_eq_channelConductanceDensity`,
  `channelConductance_laguerreMeasure_bounds`.
*  (Fig. 1, `figures/mapping_sch.pdf`):
  `hasDerivAt_hardEdgeJoukowsky`, `deriv_hardEdgeJoukowsky_eq_zero_iff`,
  `tendsto_hardEdgeContourUpperPoint_zero`, `tendsto_hardEdgeJoukowsky_contourUpperPoint_zero`,
  `tendsto_hardEdgeContourUpperPoint_pi`, `tendsto_hardEdgeJoukowsky_contourUpperPoint_pi`,
  `tendsto_hardEdgeJoukowsky_branchCut_upper`, `tendsto_hardEdgeJoukowsky_branchCut_lower`.
*  (Fig. 13, `figures/mapping_soft_sch.pdf`):
  `differentiableOn_softEdgeJoukowsky`, `softEdgeCritical_roots_pos`,
  `softEdgeContourQuadratic_eventually_roots_pos`, `tendsto_softEdgeJoukowsky_branchCut_upper`,
  `tendsto_softEdgeJoukowsky_branchCut_lower`.
*  (Eq. (2.5)): `analyticOn_stieltjesTransform`,
  `stieltjesTransform_conj`, `tendsto_intervalIntegral_im_stieltjesTransform`,
  `thetaStieltjesTransform_conj`, `differentiableOn_thetaStieltjesTransform`.
* Section 6 (Eq. (6.1)): `isProbabilityMeasure_conductanceDistribution`,
  `conductanceDistribution_support_Icc`, `integral_conductanceDistribution_apply`,
  `integral_conductanceDistribution`.
* Appendix A:
  `marchenkoPastur_one_eq_laguerreMeasure_four`, `marchenkoPastur_one_satisfiesGammaELStrict`.
* Appendix B (Eq. (B3), `0 < c₁ < c₀`, `1 < θ`):
  `refute_softEdgeContourQuadraticPrinted_intendedDomain`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Set
open scoped ComplexConjugate Topology

namespace Papers.arxiv_2010_08856

/-! ### 1. Fig. 1 Critical Point `S_b = 1/θ`, Endpoint Limits, and Branch-Cut Rays -/

/-- Exact complex derivative of `hardEdgeJoukowsky c θ` off `[-1, 0]`. -/
theorem hasDerivAt_hardEdgeJoukowsky {c θ : ℝ} (hθ : θ ≠ 0) {s : ℂ}
    (hs : s ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 0) :
    HasDerivAt (hardEdgeJoukowsky c θ)
      ((c : ℂ) * ((s + 1) / s) ^ ((1 : ℂ) / (θ : ℂ)) *
        (((θ : ℂ) * s - 1) / ((θ : ℂ) * s))) s := by
  have hs0 : s ≠ 0 := fun h ↦ hs ⟨0, ⟨by norm_num, le_rfl⟩, h.symm⟩
  have hs1 : s + 1 ≠ 0 := fun h ↦
    hs ⟨-1, ⟨le_rfl, by norm_num⟩, by rw [add_eq_zero_iff_eq_neg.mp h]; norm_num⟩
  have hθc : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
  have hdiv0 : (s + 1) / s ≠ 0 := div_ne_zero hs1 hs0
  have hlin : HasDerivAt (fun w : ℂ ↦ (c : ℂ) * (w + 1)) (c : ℂ) s := by
    simpa using ((hasDerivAt_id s).add_const (1 : ℂ)).const_mul (c : ℂ)
  have hq : HasDerivAt (fun w : ℂ ↦ (w + 1) / w) (-1 / s ^ 2) s := by
    refine (((hasDerivAt_id s).add_const (1 : ℂ)).div (hasDerivAt_id s) hs0).congr_deriv ?_
    dsimp only [id_eq]; ring
  have hpow : HasDerivAt (fun w : ℂ ↦ ((w + 1) / w) ^ ((1 : ℂ) / (θ : ℂ)))
      (((1 : ℂ) / (θ : ℂ)) * ((s + 1) / s) ^ ((1 : ℂ) / (θ : ℂ) - 1) * (-1 / s ^ 2)) s :=
    hq.cpow_const (div_add_one_mem_slitPlane_iff.mpr hs)
  rw [show hardEdgeJoukowsky c θ = fun w ↦
      ((c : ℂ) * (w + 1)) * ((w + 1) / w) ^ ((1 : ℂ) / (θ : ℂ)) from
    funext (hardEdgeJoukowsky_def c θ)]
  refine (hlin.mul hpow).congr_deriv ?_
  have hcp : ((s + 1) / s) ^ ((1 : ℂ) / (θ : ℂ) - 1) =
      ((s + 1) / s) ^ ((1 : ℂ) / (θ : ℂ)) / ((s + 1) / s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hdiv0, Complex.cpow_neg_one, ← div_eq_mul_inv]
  rw [hcp]; field_simp [hθc, hs0, hs1]; ring

/-- On `ℂ \ [-1, 0]` (`c ≠ 0, θ ≠ 0`), `S_b = 1/θ` is the unique critical point of `J_c`. -/
theorem deriv_hardEdgeJoukowsky_eq_zero_iff {c θ : ℝ} (hc : c ≠ 0) (hθ : θ ≠ 0) {s : ℂ}
    (hs : s ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 0) :
    deriv (hardEdgeJoukowsky c θ) s = 0 ↔ s = ((1 / θ : ℝ) : ℂ) := by
  have hs0 : s ≠ 0 := fun h ↦ hs ⟨0, ⟨by norm_num, le_rfl⟩, h.symm⟩
  have hs1 : s + 1 ≠ 0 := fun h ↦
    hs ⟨-1, ⟨le_rfl, by norm_num⟩, by rw [add_eq_zero_iff_eq_neg.mp h]; norm_num⟩
  have hθc : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
  have hpow : ((s + 1) / s) ^ ((1 : ℂ) / (θ : ℂ)) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero hs1 hs0))
  rw [(hasDerivAt_hardEdgeJoukowsky hθ hs).deriv, mul_eq_zero,
    or_iff_right (mul_ne_zero (Complex.ofReal_ne_zero.mpr hc) hpow),
    div_eq_zero_iff, or_iff_left (mul_ne_zero hθc hs0), sub_eq_zero]
  constructor <;> intro h
  · rw [Complex.ofReal_div, Complex.ofReal_one, eq_div_iff hθc]; linear_combination h
  · rw [h, Complex.ofReal_div, Complex.ofReal_one, mul_div_cancel₀ 1 hθc]

/-- Along `ν₁` as `φ → 0⁺`, `hardEdgeContourUpperPoint θ φ` converges to `S_b = 1 / θ`. -/
theorem tendsto_hardEdgeContourUpperPoint_zero {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (hardEdgeContourUpperPoint θ) (𝓝[>] 0) (𝓝 ((1 / θ : ℝ) : ℂ)) := by
  rw [show hardEdgeContourUpperPoint θ = fun φ ↦
      (hardEdgeContourRadius θ φ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) from
    funext (hardEdgeContourUpperPoint_def θ)]
  have hrad :=
    (Complex.continuous_ofReal.tendsto (1 / θ)).comp (hardEdgeContourRadius_tendsto_zero hθ)
  have hexp : Tendsto (fun φ : ℝ ↦ Complex.exp (Complex.I * (φ : ℂ))) (𝓝[>] 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun φ : ℝ ↦ Complex.exp (Complex.I * (φ : ℂ))) 0 :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousAt
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  simpa using hrad.mul hexp

/-- Along `ν₁` as `φ → 0⁺`, `J_c(r(φ) e^{iφ})` converges to `b = hardEdgeEndpoint c θ`. -/
theorem tendsto_hardEdgeJoukowsky_contourUpperPoint_zero (c : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun φ ↦ hardEdgeJoukowsky c θ (hardEdgeContourUpperPoint θ φ))
      (𝓝[>] 0) (𝓝 (hardEdgeEndpoint c θ : ℂ)) := by
  have hmem : ((1 / θ : ℝ) : ℂ) ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 0 := by
    rintro ⟨t, ht, heq⟩
    have := Complex.ofReal_inj.mp heq
    linarith [ht.2, one_div_pos.mpr hθ]
  have hcont := ((differentiableOn_hardEdgeJoukowsky c θ).continuousOn.continuousAt
    ((isCompact_Icc.image Complex.continuous_ofReal).isClosed.isOpen_compl.mem_nhds hmem)).tendsto
  rw [Complex.ofReal_div, Complex.ofReal_one,
    hardEdgeJoukowsky_inv_theta_eq_hardEdgeEndpoint c hθ] at hcont
  exact hcont.comp (by simpa using tendsto_hardEdgeContourUpperPoint_zero hθ)

/-- Along `ν₁` as `φ → π⁻`, `hardEdgeContourUpperPoint θ φ` converges to `-1`. -/
theorem tendsto_hardEdgeContourUpperPoint_pi {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (hardEdgeContourUpperPoint θ) (𝓝[<] Real.pi) (𝓝 (-1 : ℂ)) := by
  rw [show hardEdgeContourUpperPoint θ = fun φ ↦
      (hardEdgeContourRadius θ φ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) from
    funext (hardEdgeContourUpperPoint_def θ)]
  have hrad := (Complex.continuous_ofReal.tendsto 1).comp (hardEdgeContourRadius_tendsto_pi hθ)
  have hexp : Tendsto (fun φ : ℝ ↦ Complex.exp (Complex.I * (φ : ℂ))) (𝓝[<] Real.pi) (𝓝 (-1)) := by
    have hcont : ContinuousAt (fun φ : ℝ ↦ Complex.exp (Complex.I * (φ : ℂ))) Real.pi :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousAt
    simpa [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  simpa using hrad.mul hexp

/-- Along `ν₁` as `φ → π⁻`, `J_c(r(φ) e^{iφ})` converges to the hard edge `0`. -/
theorem tendsto_hardEdgeJoukowsky_contourUpperPoint_pi (c : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun φ ↦ hardEdgeJoukowsky c θ (hardEdgeContourUpperPoint θ φ))
      (𝓝[<] Real.pi) (𝓝 0) := by
  have hlim : Tendsto (fun φ ↦
      ((c : ℂ) * (hardEdgeContourUpperPoint θ φ + 1)) *
        ((hardEdgeContourUpperPoint θ φ + 1) / hardEdgeContourUpperPoint θ φ) ^
          ((1 : ℂ) / (θ : ℂ)))
      (𝓝[<] Real.pi) (𝓝 0) := by
    have hpt := tendsto_hardEdgeContourUpperPoint_pi hθ
    have hmul : Tendsto (fun φ ↦ (c : ℂ) * (hardEdgeContourUpperPoint θ φ + 1))
        (𝓝[<] Real.pi) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (c : ℂ))).mul
        (hpt.add (tendsto_const_nhds (x := (1 : ℂ))))
    have hdiv : Tendsto (fun φ ↦
        ((hardEdgeContourUpperPoint θ φ + 1) / hardEdgeContourUpperPoint θ φ) ^
          ((1 : ℂ) / (θ : ℂ)))
        (𝓝[<] Real.pi) (𝓝 0) := by
      have hn : Tendsto (fun φ ↦
          ‖(hardEdgeContourUpperPoint θ φ + 1) / hardEdgeContourUpperPoint θ φ‖)
          (𝓝[<] Real.pi) (𝓝 0) := by
        simpa using ((hpt.add (tendsto_const_nhds (x := (1 : ℂ)))).div hpt (by norm_num)).norm
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
        (hn.rpow_const_nhds_zero (one_div_pos.mpr hθ)).congr fun φ ↦ ?_
      rw [show (1 : ℂ) / (θ : ℂ) = ((1 / θ : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real]
    simpa using hmul.mul hdiv
  exact hlim.congr fun φ ↦ by rw [hardEdgeJoukowsky_def]

private lemma tendsto_cpow_neg_real_of_im_neg {r : ℝ} (hr : 0 < r) (θ : ℝ)
    {w : ℝ → ℂ} (hw : Tendsto w (𝓝[>] 0) (𝓝 (-(r : ℂ))))
    (him : ∀ᶠ ε in 𝓝[>] 0, (w ε).im < 0) :
    Tendsto (fun ε ↦ (w ε) ^ ((1 : ℂ) / (θ : ℂ))) (𝓝[>] 0)
      (𝓝 (((r ^ (1 / θ) : ℝ) : ℂ) * Complex.exp (-Complex.I * ((Real.pi / θ : ℝ) : ℂ)))) := by
  have hnorm : Tendsto (fun ε ↦ ‖w ε‖) (𝓝[>] 0) (𝓝 r) := by
    simpa [Real.norm_of_nonneg hr.le] using hw.norm
  have hlog_norm : Tendsto (fun ε ↦ (Real.log ‖w ε‖ : ℂ)) (𝓝[>] 0) (𝓝 (Real.log r : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((Real.continuousAt_log hr.ne').tendsto.comp hnorm)
  have hneg_slit : (r : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hr)
  have harg_neg : Tendsto (fun ε ↦ (-w ε).arg) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def, Complex.arg_ofReal_of_nonneg hr.le] using
      (Complex.continuousAt_arg hneg_slit).tendsto.comp (by simpa [neg_neg] using hw.neg)
  have harg : Tendsto (fun ε ↦ (w ε).arg) (𝓝[>] 0) (𝓝 (-Real.pi)) := by
    have hev : (fun ε ↦ (w ε).arg) =ᶠ[𝓝[>] 0] fun ε ↦ (-w ε).arg - Real.pi :=
      him.mono fun ε hε ↦ by
        have hp : 0 < (-w ε).im := by simpa using hε
        simpa [neg_neg] using Complex.arg_neg_eq_arg_sub_pi_of_im_pos hp
    simpa using (harg_neg.sub tendsto_const_nhds).congr' hev.symm
  have hlog : Tendsto (fun ε ↦ Complex.log (w ε)) (𝓝[>] 0)
      (𝓝 ((Real.log r : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I)) := by
    have hev : (fun ε ↦ Complex.log (w ε)) =ᶠ[𝓝[>] 0]
        fun ε ↦ (Real.log ‖w ε‖ : ℂ) + ((w ε).arg : ℂ) * Complex.I :=
      Eventually.of_forall fun ε ↦ by simp [Complex.log]
    exact (hlog_norm.add (((Complex.continuous_ofReal.tendsto _).comp harg).mul
      tendsto_const_nhds)).congr' hev.symm
  have hcpow : Tendsto (fun ε ↦ Complex.exp (Complex.log (w ε) * ((1 : ℂ) / (θ : ℂ))))
      (𝓝[>] 0) (𝓝 (((r ^ (1 / θ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.pi / θ : ℝ) : ℂ)))) := by
    rw [show ((r ^ (1 / θ) : ℝ) : ℂ) * Complex.exp (-Complex.I * ((Real.pi / θ : ℝ) : ℂ)) =
        Complex.exp (((Real.log r : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I) *
          ((1 : ℂ) / (θ : ℂ))) by
      rw [add_mul, Complex.exp_add, Real.rpow_def_of_pos hr, Complex.ofReal_exp]
      congr 2 <;> push_cast <;> ring]
    exact Complex.continuous_exp.continuousAt.tendsto.comp (hlog.mul tendsto_const_nhds)
  have hw0 : ∀ᶠ ε in 𝓝[>] 0, w ε ≠ 0 := him.mono fun ε hε h0 ↦ by simp [h0] at hε
  exact hcpow.congr' (hw0.mono fun ε hε ↦ (Complex.cpow_def_of_ne_zero hε _).symm)

private lemma tendsto_cpow_neg_real_of_im_pos {r : ℝ} (hr : 0 < r) (θ : ℝ)
    {w : ℝ → ℂ} (hw : Tendsto w (𝓝[>] 0) (𝓝 (-(r : ℂ))))
    (him : ∀ᶠ ε in 𝓝[>] 0, 0 < (w ε).im) :
    Tendsto (fun ε ↦ (w ε) ^ ((1 : ℂ) / (θ : ℂ))) (𝓝[>] 0)
      (𝓝 (((r ^ (1 / θ) : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi / θ : ℝ) : ℂ)))) := by
  have hnorm : Tendsto (fun ε ↦ ‖w ε‖) (𝓝[>] 0) (𝓝 r) := by
    simpa [Real.norm_of_nonneg hr.le] using hw.norm
  have hlog_norm : Tendsto (fun ε ↦ (Real.log ‖w ε‖ : ℂ)) (𝓝[>] 0) (𝓝 (Real.log r : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((Real.continuousAt_log hr.ne').tendsto.comp hnorm)
  have hneg_slit : (r : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hr)
  have harg_neg : Tendsto (fun ε ↦ (-w ε).arg) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def, Complex.arg_ofReal_of_nonneg hr.le] using
      (Complex.continuousAt_arg hneg_slit).tendsto.comp (by simpa [neg_neg] using hw.neg)
  have harg : Tendsto (fun ε ↦ (w ε).arg) (𝓝[>] 0) (𝓝 Real.pi) := by
    have hev : (fun ε ↦ (w ε).arg) =ᶠ[𝓝[>] 0] fun ε ↦ (-w ε).arg + Real.pi :=
      him.mono fun ε hε ↦ by
        have hn : (-w ε).im < 0 := by simpa using hε
        simpa [neg_neg] using Complex.arg_neg_eq_arg_add_pi_of_im_neg hn
    simpa using (harg_neg.add tendsto_const_nhds).congr' hev.symm
  have hlog : Tendsto (fun ε ↦ Complex.log (w ε)) (𝓝[>] 0)
      (𝓝 ((Real.log r : ℂ) + (Real.pi : ℂ) * Complex.I)) := by
    have hev : (fun ε ↦ Complex.log (w ε)) =ᶠ[𝓝[>] 0]
        fun ε ↦ (Real.log ‖w ε‖ : ℂ) + ((w ε).arg : ℂ) * Complex.I :=
      Eventually.of_forall fun ε ↦ by simp [Complex.log]
    exact (hlog_norm.add (((Complex.continuous_ofReal.tendsto _).comp harg).mul
      tendsto_const_nhds)).congr' hev.symm
  have hcpow : Tendsto (fun ε ↦ Complex.exp (Complex.log (w ε) * ((1 : ℂ) / (θ : ℂ))))
      (𝓝[>] 0) (𝓝 (((r ^ (1 / θ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi / θ : ℝ) : ℂ)))) := by
    rw [show ((r ^ (1 / θ) : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi / θ : ℝ) : ℂ)) =
        Complex.exp (((Real.log r : ℂ) + (Real.pi : ℂ) * Complex.I) *
          ((1 : ℂ) / (θ : ℂ))) by
      rw [add_mul, Complex.exp_add, Real.rpow_def_of_pos hr, Complex.ofReal_exp]
      congr 2 <;> push_cast <;> ring]
    exact Complex.continuous_exp.continuousAt.tendsto.comp (hlog.mul tendsto_const_nhds)
  have hw0 : ∀ᶠ ε in 𝓝[>] 0, w ε ≠ 0 := him.mono fun ε hε h0 ↦ by simp [h0] at hε
  exact hcpow.congr' (hw0.mono fun ε hε ↦ (Complex.cpow_def_of_ne_zero hε _).symm)

private lemma tendsto_branchCut_ratio_upper {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    Tendsto (fun ε : ℝ ↦ ((-u : ℂ) + (ε : ℂ) * Complex.I + 1) /
        ((-u : ℂ) + (ε : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (-(((1 - u) / u : ℝ) : ℂ))) ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0,
        ((((-u : ℂ) + (ε : ℂ) * Complex.I + 1) / ((-u : ℂ) + (ε : ℂ) * Complex.I))).im < 0 := by
  have hw : Tendsto (fun ε : ℝ ↦ ((-u : ℂ) + (ε : ℂ) * Complex.I + 1) /
      ((-u : ℂ) + (ε : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (-(((1 - u) / u : ℝ) : ℂ))) := by
    have hs : Tendsto (fun ε : ℝ ↦ (-u : ℂ) + (ε : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (-u : ℂ)) := by
      have hc : ContinuousAt (fun ε : ℝ ↦ (-u : ℂ) + (ε : ℂ) * Complex.I) 0 :=
        continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hlim := (hs.add (tendsto_const_nhds (x := (1 : ℂ)))).div hs (by simpa using hu.1.ne')
    have heq : ((-u : ℂ) + 1) / (-u : ℂ) = -(((1 - u) / u : ℝ) : ℂ) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hu.1.ne']; ring
    simpa [Pi.div_def, heq] using hlim
  have him : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ((((-u : ℂ) + (ε : ℂ) * Complex.I + 1) / ((-u : ℂ) + (ε : ℂ) * Complex.I))).im < 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hs0 : (-u : ℂ) + (ε : ℂ) * Complex.I ≠ 0 := fun h ↦
      (Set.mem_Ioi.mp hε).ne' (by simpa using congr_arg Complex.im h)
    have hid : ((-u : ℂ) + (ε : ℂ) * Complex.I + 1) / ((-u : ℂ) + (ε : ℂ) * Complex.I) =
        1 + ((-u : ℂ) + (ε : ℂ) * Complex.I)⁻¹ := by field_simp [hs0]
    rw [hid, Complex.add_im, Complex.one_im, zero_add, Complex.inv_im]
    exact div_neg_of_neg_of_pos (by simpa using Set.mem_Ioi.mp hε) (Complex.normSq_pos.mpr hs0)
  exact ⟨hw, him⟩

private lemma tendsto_branchCut_ratio_lower {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    Tendsto (fun ε : ℝ ↦ ((-u : ℂ) - (ε : ℂ) * Complex.I + 1) /
        ((-u : ℂ) - (ε : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (-(((1 - u) / u : ℝ) : ℂ))) ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0,
        0 < (((-u : ℂ) - (ε : ℂ) * Complex.I + 1) / ((-u : ℂ) - (ε : ℂ) * Complex.I)).im := by
  have hw : Tendsto (fun ε : ℝ ↦ ((-u : ℂ) - (ε : ℂ) * Complex.I + 1) /
      ((-u : ℂ) - (ε : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (-(((1 - u) / u : ℝ) : ℂ))) := by
    have hs : Tendsto (fun ε : ℝ ↦ (-u : ℂ) - (ε : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (-u : ℂ)) := by
      have hc : ContinuousAt (fun ε : ℝ ↦ (-u : ℂ) - (ε : ℂ) * Complex.I) 0 :=
        continuousAt_const.sub (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hlim := (hs.add (tendsto_const_nhds (x := (1 : ℂ)))).div hs (by simpa using hu.1.ne')
    have heq : ((-u : ℂ) + 1) / (-u : ℂ) = -(((1 - u) / u : ℝ) : ℂ) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hu.1.ne']; ring
    simpa [Pi.div_def, heq] using hlim
  have him : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 < (((-u : ℂ) - (ε : ℂ) * Complex.I + 1) / ((-u : ℂ) - (ε : ℂ) * Complex.I)).im := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hs0 : (-u : ℂ) - (ε : ℂ) * Complex.I ≠ 0 := fun h ↦
      (Set.mem_Ioi.mp hε).ne' (by simpa using congr_arg Complex.im h)
    have hid : ((-u : ℂ) - (ε : ℂ) * Complex.I + 1) / ((-u : ℂ) - (ε : ℂ) * Complex.I) =
        1 + ((-u : ℂ) - (ε : ℂ) * Complex.I)⁻¹ := by field_simp [hs0]
    rw [hid, Complex.add_im, Complex.one_im, zero_add, Complex.inv_im]
    exact div_pos (by simpa using Set.mem_Ioi.mp hε) (Complex.normSq_pos.mpr hs0)
  exact ⟨hw, him⟩

/-- Fig. 1 ray `(5)`: approaching the branch cut `(-1, 0)` from the upper half-plane
`s = -u + i ε` (`ε → 0⁺`) maps `J_c(s)` onto the ray of argument `-π / θ`. -/
theorem tendsto_hardEdgeJoukowsky_branchCut_upper (c θ : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    Tendsto (fun ε : ℝ ↦ hardEdgeJoukowsky c θ ((-u : ℂ) + (ε : ℂ) * Complex.I)) (𝓝[>] 0)
      (𝓝 (((c * (1 - u) * ((1 - u) / u) ^ (1 / θ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.pi / θ : ℝ) : ℂ)))) := by
  have hur : 0 < (1 - u) / u := div_pos (sub_pos.mpr hu.2) hu.1
  obtain ⟨hw, him⟩ := tendsto_branchCut_ratio_upper hu
  have hpre : Tendsto (fun ε : ℝ ↦ (c : ℂ) * ((-u : ℂ) + (ε : ℂ) * Complex.I + 1))
      (𝓝[>] 0) (𝓝 (((c * (1 - u) : ℝ) : ℂ))) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ (c : ℂ) * ((-u : ℂ) + (ε : ℂ) * Complex.I + 1)) 0 :=
      continuousAt_const.mul ((continuousAt_const.add
        (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).add continuousAt_const)
    simpa [sub_eq_add_neg, add_comm] using hc.tendsto.mono_left nhdsWithin_le_nhds
  simpa [hardEdgeJoukowsky_def, mul_assoc] using
    hpre.mul (tendsto_cpow_neg_real_of_im_neg hur θ hw him)

/-- Fig. 1 ray `(6)`: approaching the branch cut `(-1, 0)` from the lower half-plane
`s = -u - i ε` (`ε → 0⁺`) maps `J_c(s)` onto the ray of argument `+π / θ`. -/
theorem tendsto_hardEdgeJoukowsky_branchCut_lower (c θ : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    Tendsto (fun ε : ℝ ↦ hardEdgeJoukowsky c θ ((-u : ℂ) - (ε : ℂ) * Complex.I)) (𝓝[>] 0)
      (𝓝 (((c * (1 - u) * ((1 - u) / u) ^ (1 / θ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi / θ : ℝ) : ℂ)))) := by
  have hur : 0 < (1 - u) / u := div_pos (sub_pos.mpr hu.2) hu.1
  obtain ⟨hw, him⟩ := tendsto_branchCut_ratio_lower hu
  have hpre : Tendsto (fun ε : ℝ ↦ (c : ℂ) * ((-u : ℂ) - (ε : ℂ) * Complex.I + 1))
      (𝓝[>] 0) (𝓝 (((c * (1 - u) : ℝ) : ℂ))) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ (c : ℂ) * ((-u : ℂ) - (ε : ℂ) * Complex.I + 1)) 0 :=
      continuousAt_const.mul ((continuousAt_const.sub
        (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).add continuousAt_const)
    simpa [sub_eq_add_neg, add_comm] using hc.tendsto.mono_left nhdsWithin_le_nhds
  simpa [hardEdgeJoukowsky_def, mul_assoc] using
    hpre.mul (tendsto_cpow_neg_real_of_im_pos hur θ hw him)

/-- Fig. 13 ray `(5)`: approaching the branch cut `(-1, 0)` from the upper half-plane
`s = -u + i ε` (`ε → 0⁺`) maps `J_{c₁, c₀}(s)` onto the ray of argument `-π / θ`
(with positive prefactor `(c₀ - c₁ * u) > 0` for `0 ≤ c₁ < c₀`). -/
theorem tendsto_softEdgeJoukowsky_branchCut_upper (c₁ c₀ θ : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    Tendsto (fun ε : ℝ ↦ softEdgeJoukowsky c₁ c₀ θ ((-u : ℂ) + (ε : ℂ) * Complex.I)) (𝓝[>] 0)
      (𝓝 (((((c₀ - c₁ * u) * ((1 - u) / u) ^ (1 / θ)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.pi / θ : ℝ) : ℂ)))) := by
  have hur : 0 < (1 - u) / u := div_pos (sub_pos.mpr hu.2) hu.1
  obtain ⟨hw, him⟩ := tendsto_branchCut_ratio_upper hu
  have hpre : Tendsto (fun ε : ℝ ↦ (c₁ : ℂ) * ((-u : ℂ) + (ε : ℂ) * Complex.I) + (c₀ : ℂ))
      (𝓝[>] 0) (𝓝 (((c₀ - c₁ * u : ℝ) : ℂ))) := by
    have hc : ContinuousAt
        (fun ε : ℝ ↦ (c₁ : ℂ) * ((-u : ℂ) + (ε : ℂ) * Complex.I) + (c₀ : ℂ)) 0 :=
      (continuousAt_const.mul (continuousAt_const.add
        (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))).add continuousAt_const
    simpa [sub_eq_add_neg, add_comm, mul_neg] using hc.tendsto.mono_left nhdsWithin_le_nhds
  simpa [softEdgeJoukowsky_def, mul_assoc] using
    hpre.mul (tendsto_cpow_neg_real_of_im_neg hur θ hw him)

/-- Fig. 13 ray `(6)`: approaching the branch cut `(-1, 0)` from the lower half-plane
`s = -u - i ε` (`ε → 0⁺`) maps `J_{c₁, c₀}(s)` onto the ray of argument `+π / θ`
(with positive prefactor `(c₀ - c₁ * u) > 0` for `0 ≤ c₁ < c₀`). -/
theorem tendsto_softEdgeJoukowsky_branchCut_lower (c₁ c₀ θ : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    Tendsto (fun ε : ℝ ↦ softEdgeJoukowsky c₁ c₀ θ ((-u : ℂ) - (ε : ℂ) * Complex.I)) (𝓝[>] 0)
      (𝓝 (((((c₀ - c₁ * u) * ((1 - u) / u) ^ (1 / θ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi / θ : ℝ) : ℂ)))) := by
  have hur : 0 < (1 - u) / u := div_pos (sub_pos.mpr hu.2) hu.1
  obtain ⟨hw, him⟩ := tendsto_branchCut_ratio_lower hu
  have hpre : Tendsto (fun ε : ℝ ↦ (c₁ : ℂ) * ((-u : ℂ) - (ε : ℂ) * Complex.I) + (c₀ : ℂ))
      (𝓝[>] 0) (𝓝 (((c₀ - c₁ * u : ℝ) : ℂ))) := by
    have hc : ContinuousAt
        (fun ε : ℝ ↦ (c₁ : ℂ) * ((-u : ℂ) - (ε : ℂ) * Complex.I) + (c₀ : ℂ)) 0 :=
      (continuousAt_const.mul (continuousAt_const.sub
        (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))).add continuousAt_const
    simpa [sub_eq_add_neg, add_comm, mul_neg] using hc.tendsto.mono_left nhdsWithin_le_nhds
  simpa [softEdgeJoukowsky_def, mul_assoc] using
    hpre.mul (tendsto_cpow_neg_real_of_im_pos hur θ hw him)

/-! ### 2. Analyticity, Conjugation Symmetry, and Inversion of Complex Transforms (Eq. (2.5)) -/

/-- Complex analyticity of `stieltjesTransform μ` off `μ.support` (Eq. (2.5)). -/
theorem analyticOn_stieltjesTransform (μ : Measure ℝ) [IsFiniteMeasure μ] :
    AnalyticOn ℂ (stieltjesTransform μ) (Complex.ofReal '' μ.support)ᶜ := by
  have heq : stieltjesTransform μ = fun z ↦ -MeasureTheory.resolventTransform μ z :=
    funext (stieltjesTransform_eq_neg_resolventTransform μ)
  rw [heq]
  exact (MeasureTheory.analyticOn_resolventTransform (μ := μ)).neg

/-- Complex differentiability of `stieltjesTransform μ` off `(-∞, b]` when supported in
`[a, b]`. -/
theorem differentiableOn_stieltjesTransform_compl_Icc {a b : ℝ} (μ : Measure ℝ)
    [IsFiniteMeasure μ] (hsupp : μ (Set.Icc a b)ᶜ = 0) :
    DifferentiableOn ℂ (stieltjesTransform μ) (Complex.ofReal '' Set.Icc a b)ᶜ := by
  have hsub : (Complex.ofReal '' Set.Icc a b)ᶜ ⊆ (Complex.ofReal '' μ.support)ᶜ := by
    intro z hz hmem
    rcases hmem with ⟨x, hx, rfl⟩
    have hsm : μ.support ⊆ Set.Icc a b := Measure.support_subset_of_isClosed isClosed_Icc hsupp
    exact hz ⟨x, hsm hx, rfl⟩
  exact (analyticOn_stieltjesTransform μ).differentiableOn.mono hsub

/-- Schwarz reflection symmetry `G(conj z) = conj (G z)` of `stieltjesTransform`. -/
theorem stieltjesTransform_conj (μ : Measure ℝ) (z : ℂ) :
    stieltjesTransform μ (starRingEnd ℂ z) = starRingEnd ℂ (stieltjesTransform μ z) := by
  rw [stieltjesTransform_eq_neg_resolventTransform, stieltjesTransform_eq_neg_resolventTransform,
    MeasureTheory.Measure.resolventTransform_conj, map_neg]

/-- Stieltjes--Perron inversion formula for `stieltjesTransform μ` via
`TauCeti.tendsto_intervalIntegral_im_resolventTransform`. -/
theorem tendsto_intervalIntegral_im_stieltjesTransform (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a < b) :
    Tendsto (fun η : ℝ ↦
        -Real.pi⁻¹ * ∫ x in a..b, (stieltjesTransform μ (x + η * Complex.I)).im)
      (𝓝[>] 0) (𝓝 (μ.real (Set.Ioo a b) + (μ.real {a} + μ.real {b}) / 2)) := by
  simpa [stieltjesTransform_eq_neg_resolventTransform, intervalIntegral.integral_neg, mul_neg]
    using MeasureTheory.tendsto_intervalIntegral_im_resolventTransform (μ := μ) hab

/-- Schwarz reflection symmetry `G̃(conj z) = conj (G̃ z)` of `thetaStieltjesTransform` for
`z ∈ slitPlane`, `0 ≤ a`, and `μ` supported in `[a, b]`. -/
theorem thetaStieltjesTransform_conj {θ a b : ℝ} (ha : 0 ≤ a)
    {μ : Measure ℝ} (hsupp : μ (Set.Icc a b)ᶜ = 0) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    thetaStieltjesTransform θ μ (starRingEnd ℂ z) =
      starRingEnd ℂ (thetaStieltjesTransform θ μ z) := by
  have hzarg := Complex.slitPlane_arg_ne_pi hz
  rw [thetaStieltjesTransform_def, thetaStieltjesTransform_def, ← integral_conj]
  refine integral_congr_ae ((ae_iff.mpr hsupp).mono fun x hx ↦ ?_)
  have hx0 : 0 ≤ x := ha.trans hx.1
  have hpow1 : (starRingEnd ℂ z) ^ ((θ : ℂ) - 1) = starRingEnd ℂ (z ^ ((θ : ℂ) - 1)) := by
    rw [Complex.conj_cpow _ _ hzarg]; simp
  have hpow : (starRingEnd ℂ z) ^ (θ : ℂ) = starRingEnd ℂ (z ^ (θ : ℂ)) := by
    rw [Complex.conj_cpow _ _ hzarg]; simp
  have hxpow : starRingEnd ℂ ((x : ℂ) ^ (θ : ℂ)) = (x : ℂ) ^ (θ : ℂ) := by
    rw [← Complex.ofReal_cpow hx0 θ, Complex.conj_ofReal]
  dsimp only
  rw [hpow1, hpow, map_div₀, map_mul, map_sub, Complex.conj_ofReal, hxpow]

private lemma cpow_ofReal_theta_ne_of_sector {θ a b : ℝ} (hθ : 1 ≤ θ) (ha : 0 ≤ a)
    {z : ℂ} (hz0 : z ≠ 0) (hzarg : |z.arg| < Real.pi / θ)
    (hznot : z ∉ Complex.ofReal '' Set.Icc a b) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    z ^ (θ : ℂ) ≠ ((x ^ θ : ℝ) : ℂ) := by
  have hθ0 : 0 < θ := zero_lt_one.trans_le hθ
  rcases eq_or_lt_of_le (ha.trans hx.1) with rfl | hxpos
  · rw [Real.zero_rpow hθ0.ne', Complex.ofReal_zero]
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl hz0)
  · have hz_eq : z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (z.arg : ℂ)) := by
      simp [mul_comm Complex.I]
    have hpow_z : z ^ (θ : ℂ) =
        ((‖z‖ ^ θ : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ * z.arg : ℝ) : ℂ)) := by
      have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hlog : Complex.log z = (Real.log ‖z‖ : ℂ) + (z.arg : ℂ) * Complex.I := by
        rw [Complex.log]
      rw [Complex.cpow_def_of_ne_zero hz0, hlog, add_mul, Complex.exp_add,
        Real.rpow_def_of_pos hn, Complex.ofReal_exp]
      congr 2 <;> push_cast <;> ring
    intro hEq
    have hnorm : ‖z‖ ^ θ = x ^ θ := by
      have hn := congr_arg norm hEq
      rw [hpow_z, norm_mul, Complex.norm_real, Complex.norm_real, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, mul_one,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) θ),
        Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le θ)] at hn
      exact hn
    have hnx : ‖z‖ = x := by
      have hr : (‖z‖ ^ θ) ^ (1 / θ) = (x ^ θ) ^ (1 / θ) := by rw [hnorm]
      simpa [← Real.rpow_mul (norm_nonneg z), ← Real.rpow_mul hxpos.le, hθ0.ne'] using hr
    rw [hpow_z, hnx] at hEq
    have hExp : Complex.exp (Complex.I * ((θ * z.arg : ℝ) : ℂ)) = 1 :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hxpos θ).ne')
        (by simpa [mul_one] using hEq)
    have hmul_lt : |θ * z.arg| < Real.pi := by
      rw [abs_mul, abs_of_pos hθ0]; exact (lt_div_iff₀' hθ0).mp hzarg
    rw [mul_comm Complex.I, Complex.exp_eq_one_iff] at hExp
    rcases hExp with ⟨k, hk⟩
    have harg_eq : θ * z.arg = k * (2 * Real.pi) := by
      rw [show (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
          (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring] at hk
      simpa using congr_arg Complex.im hk
    have hk0 : k = 0 := by
      by_contra hkn
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkn
      have hge : 2 * Real.pi ≤ |θ * z.arg| := by
        rw [harg_eq, abs_mul, abs_of_pos Real.two_pi_pos]
        exact le_mul_of_one_le_left Real.two_pi_pos.le h1
      linarith [Real.pi_pos]
    have hza : z.arg = 0 := by
      rw [hk0, Int.cast_zero, zero_mul] at harg_eq
      exact (mul_eq_zero.mp harg_eq).resolve_left hθ0.ne'
    have hzr : z = (x : ℂ) := by rw [hz_eq, hnx, hza]; simp
    exact hznot ⟨x, hx, hzr.symm⟩

/-- Complex differentiability of `thetaStieltjesTransform θ μ` on `ℍ_θ \ [a, b]` (Eq. (2.5))
for `1 ≤ θ`, `0 ≤ a ≤ b`, and finite `μ` supported in `[a, b]`. -/
theorem differentiableOn_thetaStieltjesTransform {θ a b : ℝ} (hθ : 1 ≤ θ) (ha : 0 ≤ a)
    (hab : a ≤ b) {μ : Measure ℝ} [IsFiniteMeasure μ] (hsupp : μ (Set.Icc a b)ᶜ = 0) :
    DifferentiableOn ℂ (thetaStieltjesTransform θ μ)
      ({z : ℂ | z ≠ 0 ∧ |z.arg| < Real.pi / θ} \ (Complex.ofReal '' Set.Icc a b)) := by
  have hθ0 : 0 < θ := zero_lt_one.trans_le hθ
  set U : Set ℂ :=
    {z : ℂ | z ≠ 0 ∧ |z.arg| < Real.pi / θ} \ (Complex.ofReal '' Set.Icc a b)
  have hU_slit : ∀ z ∈ U, z ∈ Complex.slitPlane := fun z hz ↦
    Complex.mem_slitPlane_iff_arg.mpr
      ⟨ne_of_lt ((abs_lt.mp hz.1.2).2.trans_le (div_le_self Real.pi_pos.le hθ)), hz.1.1⟩
  have hU_open : IsOpen U := by
    have h1 : IsOpen {z : ℂ | z ≠ 0 ∧ |z.arg| < Real.pi / θ} := by
      have heq : {z : ℂ | z ≠ 0 ∧ |z.arg| < Real.pi / θ} =
          Complex.slitPlane ∩ Complex.arg ⁻¹' Set.Ioo (-(Real.pi / θ)) (Real.pi / θ) := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo,
          ← abs_lt, Complex.mem_slitPlane_iff_arg]
        exact ⟨fun ⟨h0, hlt⟩ ↦ ⟨⟨ne_of_lt ((abs_lt.mp hlt).2.trans_le
          (div_le_self Real.pi_pos.le hθ)), h0⟩, hlt⟩, fun ⟨⟨_, h0⟩, hlt⟩ ↦ ⟨h0, hlt⟩⟩
      rw [heq]
      exact Complex.continuousOn_arg.isOpen_inter_preimage Complex.isOpen_slitPlane isOpen_Ioo
    exact h1.sdiff (isCompact_Icc.image Complex.continuous_ofReal).isClosed
  intro z₀ hz₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open z₀ hz₀
  have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀.1.1
  set δ : ℝ := min (r / 2) (‖z₀‖ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (half_pos hz₀_pos)
  have hcb_sub : Metric.closedBall z₀ δ ⊆ U := fun z hz ↦ hr_sub <| by
    rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hz
    exact hz.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos))
  set K : Set (ℂ × ℝ) := Metric.closedBall z₀ δ ×ˢ Set.Icc a b
  set D : ℂ × ℝ → ℝ := fun p ↦ ‖p.1 ^ (θ : ℂ) - ((p.2 ^ θ : ℝ) : ℂ)‖
  have hD_cont : ContinuousOn D K := by
    refine ContinuousOn.norm (ContinuousOn.sub ?_ ?_)
    · exact continuousOn_fst.cpow_const fun p hp ↦ hU_slit p.1 (hcb_sub hp.1)
    · exact (Complex.continuous_ofReal.comp ((Real.continuous_rpow_const hθ0.le).comp
        continuous_snd)).continuousOn
  have hK_comp : IsCompact K := (isCompact_closedBall z₀ δ).prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(z₀, a), Metric.mem_closedBall_self hδ_pos.le, left_mem_Icc.mpr hab⟩
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hK_comp.exists_isMinOn hK_ne hD_cont
  set ε₀ : ℝ := D p₀
  have hε₀_pos : 0 < ε₀ := norm_pos_iff.mpr <| sub_ne_zero.mpr <| by
    have hp₀U := hcb_sub hp₀_mem.1
    exact cpow_ofReal_theta_ne_of_sector hθ ha hp₀U.1.1 hp₀U.1.2 hp₀U.2 hp₀_mem.2
  have hD_ge : ∀ z ∈ Metric.closedBall z₀ δ, ∀ x ∈ Set.Icc a b,
      ε₀ ≤ ‖z ^ (θ : ℂ) - (x : ℂ) ^ (θ : ℂ)‖ := fun z hz x hx ↦ by
    rw [← Complex.ofReal_cpow (ha.trans hx.1) θ]
    exact hp₀_min (show (z, x) ∈ K from ⟨hz, hx⟩)
  set r₁ : ℝ := ‖z₀‖ / 2
  set r₂ : ℝ := ‖z₀‖ + δ
  have hr₁_pos : 0 < r₁ := half_pos hz₀_pos
  have hball_norm : ∀ z ∈ Metric.ball z₀ δ, r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂ := fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hδ_le : δ ≤ ‖z₀‖ / 2 := min_le_right _ _
    dsimp only [r₁, r₂]
    constructor
    · have htr := norm_sub_norm_le z₀ z
      rw [norm_sub_rev] at htr
      linarith
    · have htr := norm_add_le z₀ (z - z₀)
      rw [show z₀ + (z - z₀) = z by ring] at htr
      linarith
  let F : ℂ → ℝ → ℂ := fun z x ↦
    ((θ : ℂ) * z ^ ((θ : ℂ) - 1)) / (z ^ (θ : ℂ) - (x : ℂ) ^ (θ : ℂ))
  let F' : ℂ → ℝ → ℂ := fun z x ↦
    (((θ : ℂ) * (((θ : ℂ) - 1) * z ^ ((θ : ℂ) - 1 - 1))) * (z ^ (θ : ℂ) - (x : ℂ) ^ (θ : ℂ)) -
      ((θ : ℂ) * z ^ ((θ : ℂ) - 1)) * ((θ : ℂ) * z ^ ((θ : ℂ) - 1))) /
      (z ^ (θ : ℂ) - (x : ℂ) ^ (θ : ℂ)) ^ 2
  set M₂ : ℝ := max (r₁ ^ (θ - 2)) (r₂ ^ (θ - 2))
  set C : ℝ :=
    ((θ * (θ - 1) * M₂) * (r₂ ^ θ + b ^ θ) + (θ * r₂ ^ (θ - 1)) ^ 2) / ε₀ ^ 2
  have hM₂_nn : 0 ≤ M₂ := le_max_of_le_left (Real.rpow_nonneg hr₁_pos.le _)
  have hθ1_nn : 0 ≤ θ - 1 := sub_nonneg.mpr hθ
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) μ := fun z ↦ by
    have hm : Measurable (fun x : ℝ ↦
        ((θ : ℂ) * z ^ ((θ : ℂ) - 1)) / (z ^ (θ : ℂ) - ((x ^ θ : ℝ) : ℂ))) :=
      measurable_const.div (measurable_const.sub (Complex.continuous_ofReal.measurable.comp
        (Real.continuous_rpow_const hθ0.le).measurable))
    refine hm.aestronglyMeasurable.congr ((ae_iff.mpr hsupp).mono fun x hx ↦ ?_)
    dsimp only [F]; rw [Complex.ofReal_cpow (ha.trans hx.1) θ]
  have hF'_meas : AEStronglyMeasurable (F' z₀) μ := by
    have hm : Measurable (fun x : ℝ ↦
        (((θ : ℂ) * (((θ : ℂ) - 1) * z₀ ^ ((θ : ℂ) - 1 - 1))) *
            (z₀ ^ (θ : ℂ) - ((x ^ θ : ℝ) : ℂ)) -
          ((θ : ℂ) * z₀ ^ ((θ : ℂ) - 1)) * ((θ : ℂ) * z₀ ^ ((θ : ℂ) - 1))) /
          (z₀ ^ (θ : ℂ) - ((x ^ θ : ℝ) : ℂ)) ^ 2) :=
      ((measurable_const.mul (measurable_const.sub (Complex.continuous_ofReal.measurable.comp
        (Real.continuous_rpow_const hθ0.le).measurable))).sub measurable_const).div
        ((measurable_const.sub (Complex.continuous_ofReal.measurable.comp
          (Real.continuous_rpow_const hθ0.le).measurable)).pow_const 2)
    refine hm.aestronglyMeasurable.congr ((ae_iff.mpr hsupp).mono fun x hx ↦ ?_)
    dsimp only [F']; rw [Complex.ofReal_cpow (ha.trans hx.1) θ]
  have hF_int : Integrable (F z₀) μ := by
    refine Integrable.of_bound (hF_meas z₀) (‖(θ : ℂ) * z₀ ^ ((θ : ℂ) - 1)‖ / ε₀) ?_
    filter_upwards [ae_iff.mpr hsupp] with x hx
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hε₀_pos
      (hD_ge z₀ (Metric.mem_closedBall_self hδ_pos.le) x hx)
  have h_bound : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball z₀ δ, ‖F' z x‖ ≤ C := by
    filter_upwards [ae_iff.mpr hsupp] with x hx z hz
    have hzc : z ∈ Metric.closedBall z₀ δ := Metric.ball_subset_closedBall hz
    obtain ⟨hn1, hn2⟩ := hball_norm z hz
    have hden_ge := hD_ge z hzc x hx
    have hpow_θ : ‖z ^ (θ : ℂ)‖ ≤ r₂ ^ θ := by
      rw [Complex.norm_cpow_real]; exact Real.rpow_le_rpow (norm_nonneg z) hn2 hθ0.le
    have hpow_x : ‖(x : ℂ) ^ (θ : ℂ)‖ ≤ b ^ θ := by
      rw [← Complex.ofReal_cpow (ha.trans hx.1) θ, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (ha.trans hx.1) θ)]
      exact Real.rpow_le_rpow (ha.trans hx.1) hx.2 hθ0.le
    have hden_le : ‖z ^ (θ : ℂ) - (x : ℂ) ^ (θ : ℂ)‖ ≤ r₂ ^ θ + b ^ θ :=
      (norm_sub_le _ _).trans (add_le_add hpow_θ hpow_x)
    have hpow_θ1 : ‖z ^ ((θ : ℂ) - 1)‖ ≤ r₂ ^ (θ - 1) := by
      rw [show (θ : ℂ) - 1 = ((θ - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real]
      exact Real.rpow_le_rpow (norm_nonneg z) hn2 hθ1_nn
    have hpow_θ2 : ‖z ^ ((θ : ℂ) - 1 - 1)‖ ≤ M₂ := by
      rw [show (θ : ℂ) - 1 - 1 = ((θ - 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real]
      rcases le_or_gt 0 (θ - 2) with h2 | h2
      · exact (Real.rpow_le_rpow (norm_nonneg z) hn2 h2).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hr₁_pos hn1 h2.le).trans (le_max_left _ _)
    have hnum_le : ‖((θ : ℂ) * (((θ : ℂ) - 1) * z ^ ((θ : ℂ) - 1 - 1))) *
          (z ^ (θ : ℂ) - (x : ℂ) ^ (θ : ℂ)) -
        ((θ : ℂ) * z ^ ((θ : ℂ) - 1)) * ((θ : ℂ) * z ^ ((θ : ℂ) - 1))‖ ≤
        (θ * (θ - 1) * M₂) * (r₂ ^ θ + b ^ θ) + (θ * r₂ ^ (θ - 1)) ^ 2 := by
      have hθn : ‖(θ : ℂ)‖ = θ := by rw [Complex.norm_real, Real.norm_of_nonneg hθ0.le]
      have hθ1n : ‖(θ : ℂ) - 1‖ = θ - 1 := by
        rw [show (θ : ℂ) - 1 = ((θ - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_of_nonneg hθ1_nn]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul, norm_mul, hθn, hθ1n]
        have hm1 : θ * ((θ - 1) * ‖z ^ ((θ : ℂ) - 1 - 1)‖) ≤ θ * (θ - 1) * M₂ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_θ2 hθ1_nn) hθ0.le
        exact mul_le_mul hm1 hden_le (norm_nonneg _)
          (mul_nonneg (mul_nonneg hθ0.le hθ1_nn) hM₂_nn)
      · rw [norm_mul, norm_mul, hθn, ← sq]
        exact pow_le_pow_left₀ (mul_nonneg hθ0.le (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hpow_θ1 hθ0.le) 2
    have hC_nn : 0 ≤ (θ * (θ - 1) * M₂) * (r₂ ^ θ + b ^ θ) + (θ * r₂ ^ (θ - 1)) ^ 2 :=
      add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hθ0.le hθ1_nn) hM₂_nn)
        (add_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (ha.trans hab) _)))
        (sq_nonneg _)
    rw [show F' z x = (((θ : ℂ) * (((θ : ℂ) - 1) * z ^ ((θ : ℂ) - 1 - 1))) *
          (z ^ (θ : ℂ) - (x : ℂ) ^ (θ : ℂ)) -
        ((θ : ℂ) * z ^ ((θ : ℂ) - 1)) * ((θ : ℂ) * z ^ ((θ : ℂ) - 1))) /
        (z ^ (θ : ℂ) - (x : ℂ) ^ (θ : ℂ)) ^ 2 from rfl, norm_div, norm_pow]
    exact div_le_div₀ hC_nn hnum_le (sq_pos_of_pos hε₀_pos)
      (pow_le_pow_left₀ hε₀_pos.le hden_ge 2)
  have h_diff : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball z₀ δ, HasDerivAt (fun w ↦ F w x) (F' z x) z := by
    filter_upwards [ae_iff.mpr hsupp] with x hx z hz
    have hzU := hcb_sub (Metric.ball_subset_closedBall hz)
    have hslit := hU_slit z hzU
    have hnum : HasDerivAt (fun w : ℂ ↦ (θ : ℂ) * w ^ ((θ : ℂ) - 1))
        ((θ : ℂ) * (((θ : ℂ) - 1) * z ^ ((θ : ℂ) - 1 - 1))) z := by
      simpa only [id_eq, mul_one] using (((hasDerivAt_id z).cpow_const hslit).const_mul (θ : ℂ))
    have hden : HasDerivAt (fun w : ℂ ↦ w ^ (θ : ℂ) - (x : ℂ) ^ (θ : ℂ))
        ((θ : ℂ) * z ^ ((θ : ℂ) - 1)) z := by
      simpa only [id_eq, mul_one] using (((hasDerivAt_id z).cpow_const hslit).sub_const _)
    have hden0 : z ^ (θ : ℂ) - (x : ℂ) ^ (θ : ℂ) ≠ 0 :=
      norm_pos_iff.mp (hε₀_pos.trans_le (hD_ge z (Metric.ball_subset_closedBall hz) x hx))
    exact hnum.div hden hden0
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hδ_pos)
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound (integrable_const C) h_diff).2
  have heq : thetaStieltjesTransform θ μ = fun z ↦ ∫ x, F z x ∂μ :=
    funext (thetaStieltjesTransform_def θ μ)
  rw [heq]; exact hder.differentiableAt.differentiableWithinAt

/-! ### 3. Unscaled Eq. (A1)/(A5) Euler--Lagrange Synthesis for `marchenkoPastur 1` -/

/-- The unscaled Marchenko--Pastur law `marchenkoPastur 1` equals `laguerreMeasure 4`
(Eq. (A2) at `β = 4`, corresponding to `c = 1`, `b = 4`, and `V(x) = ((1 + γ)/2) x`). -/
theorem marchenkoPastur_one_eq_laguerreMeasure_four :
    TauCeti.Probability.marchenkoPastur 1 = laguerreMeasure 4 := by
  have h := laguerreMeasure_eq_map_marchenkoPastur_one (by norm_num : (0 : ℝ) < 4)
  simpa [div_self (by norm_num : (4 : ℝ) ≠ 0)] using h.symm

/-- Unscaled Appendix A.1/A.2 Euler--Lagrange variational theorem: for every `γ > 0`,
`TauCeti.Probability.marchenkoPastur 1` satisfies `SatisfiesGammaELStrict` on `[0, ∞)` for
the Laguerre potential `V(x) = ((1 + γ)/2) x` with Lagrange multiplier `-(1 + γ)`. -/
theorem marchenkoPastur_one_satisfiesGammaELStrict {γ : ℝ} (hγ : 0 < γ) :
    SatisfiesGammaELStrict (fun x ↦ ((1 + γ) / 2) * x) 1 γ (-(1 + γ))
      (TauCeti.Probability.marchenkoPastur 1) (Set.Ici (0 : ℝ)) := by
  have h1γ : 0 < 1 + γ := by linarith
  rw [marchenkoPastur_one_eq_laguerreMeasure_four, satisfiesGammaELStrict_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [support_laguerreMeasure (by norm_num : (0 : ℝ) < 4)] at hx
    rw [gammaELPotential_theta_one,
      integral_log_abs_sub_laguerreMeasure_of_mem_Icc (by norm_num : (0 : ℝ) < 4) hx]
    norm_num [div_self (by norm_num : (4 : ℝ) ≠ 0)]
    ring
  · rw [Set.mem_sdiff, Set.mem_Ici, support_laguerreMeasure (by norm_num : (0 : ℝ) < 4),
      Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rw [gammaELPotential_theta_one]
    have hlt := mul_lt_mul_of_pos_left
      (integral_log_abs_sub_laguerreMeasure_of_gt (by norm_num : (0 : ℝ) < 4)
        (hx.2.resolve_left (not_lt.mpr hx.1))) h1γ
    have heq : (1 + γ) * (2 * x / 4 + Real.log (4 / 4) - 1) - ((1 + γ) / 2) * x = -(1 + γ) := by
      norm_num; ring
    linarith

/-! ### 4. Eq. (6.1) Conductance Distribution, Eq. (1.2) Density Bridge, and Non-Vacuity -/

/-- Exact equivalence between the transmission-variable conductance kernel `(1 + sinh² √x)⁻¹`
(`\bibitem{note}`) and `conductanceKernel x = (cosh √x)⁻¹ ^ 2`. -/
theorem one_add_sinh_sq_inv_eq_conductanceKernel (x : ℝ) :
    (1 + Real.sinh (Real.sqrt x) ^ 2)⁻¹ = conductanceKernel x := by
  rw [conductanceKernel_def, inv_pow,
    show (1 + Real.sinh (Real.sqrt x) ^ 2 : ℝ) = Real.cosh (Real.sqrt x) ^ 2 by
      linarith [Real.cosh_sq_sub_sinh_sq (Real.sqrt x)]]

/-- Total conductance agrees with the transmission-eigenvalue sum `∑ a, (1 + sinh² √(x a))⁻¹`. -/
theorem sum_one_add_sinh_sq_inv_eq_totalConductance {N : ℕ} (x : Fin N → ℝ) :
    ∑ a : Fin N, (1 + Real.sinh (Real.sqrt (x a)) ^ 2)⁻¹ = totalConductance x := by
  rw [totalConductance_def]
  exact Finset.sum_congr rfl fun a _ ↦ one_add_sinh_sq_inv_eq_conductanceKernel (x a)

private lemma measurable_totalConductance {N : ℕ} :
    Measurable (totalConductance (N := N)) := by
  have hterm : ∀ a : Fin N, Measurable fun x : Fin N → ℝ ↦ conductanceKernel (x a) := fun a ↦ by
    have heq : (fun x : Fin N → ℝ ↦ conductanceKernel (x a)) =
        fun x ↦ (Real.cosh (Real.sqrt (x a)))⁻¹ ^ 2 := by
      ext x; rw [conductanceKernel_def]
    rw [heq]
    exact (((Real.continuous_cosh.comp (Real.continuous_sqrt.comp (continuous_apply a))).inv₀
      fun _ ↦ (Real.cosh_pos _).ne').pow 2).measurable
  have hsum : ∀ s : Finset (Fin N),
      Measurable (fun x : Fin N → ℝ ↦ ∑ a ∈ s, conductanceKernel (x a)) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      have heq : (fun x : Fin N → ℝ ↦ ∑ b ∈ insert a s, conductanceKernel (x b)) =
          (fun x ↦ conductanceKernel (x a)) + (fun x ↦ ∑ b ∈ s, conductanceKernel (x b)) := by
        ext x; simp [Finset.sum_insert ha]
      rw [heq]; exact (hterm a).add ih
  have heq : totalConductance (N := N) = fun x ↦ ∑ a : Fin N, conductanceKernel (x a) :=
    funext totalConductance_def
  rw [heq]; exact hsum Finset.univ

/-- Eq. (6.1): pushforward conductance distribution `conductanceDistribution μN` is a probability
measure whenever `μN` is a probability measure. -/
theorem isProbabilityMeasure_conductanceDistribution {N : ℕ} (μN : Measure (Fin N → ℝ))
    [IsProbabilityMeasure μN] :
    IsProbabilityMeasure (conductanceDistribution μN) := by
  rw [conductanceDistribution_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_totalConductance.aemeasurable).mpr
    inferInstance

/-- Every conductance distribution `conductanceDistribution μN` is supported in `[0, N]`. -/
theorem conductanceDistribution_support_Icc {N : ℕ} (μN : Measure (Fin N → ℝ)) :
    conductanceDistribution μN (Set.Icc 0 (N : ℝ))ᶜ = 0 := by
  have hpre : totalConductance (N := N) ⁻¹' (Set.Icc 0 (N : ℝ))ᶜ = ∅ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false,
      iff_false, not_not, totalConductance_def]
    refine ⟨Finset.sum_nonneg fun a _ ↦ conductanceKernel_nonneg _, ?_⟩
    exact (Finset.sum_le_sum fun a _ ↦ conductanceKernel_le_one (x a)).trans_eq (by simp)
  rw [conductanceDistribution_def,
    Measure.map_apply measurable_totalConductance measurableSet_Icc.compl, hpre, measure_empty]

/-- Expectation of any measurable test function under `conductanceDistribution μN` (Eq. (6.1)). -/
theorem integral_conductanceDistribution_apply {N : ℕ} (μN : Measure (Fin N → ℝ))
    {g : ℝ → ℝ} (hg : AEStronglyMeasurable g (conductanceDistribution μN)) :
    ∫ u, g u ∂conductanceDistribution μN = ∫ x, g (totalConductance x) ∂μN := by
  rw [conductanceDistribution_def] at hg ⊢
  exact integral_map measurable_totalConductance.aemeasurable hg

/-- Mean conductance under `conductanceDistribution μN` equals `∫ x, totalConductance x ∂μN`. -/
theorem integral_conductanceDistribution {N : ℕ} (μN : Measure (Fin N → ℝ)) :
    ∫ u, u ∂conductanceDistribution μN = ∫ x, totalConductance x ∂μN :=
  integral_conductanceDistribution_apply μN aestronglyMeasurable_id

/-- Bridge between measure-based `channelConductance` and density-based `channelConductanceDensity`
(Eq. (1.2)). -/
theorem channelConductance_withDensity_eq_channelConductanceDensity {σ : ℝ → ℝ}
    (hσm : Measurable σ) (hσnn : ∀ x, 0 ≤ σ x) :
    channelConductance (volume.withDensity fun x ↦ ENNReal.ofReal (σ x)) =
      channelConductanceDensity σ := by
  have hm : Measurable fun x ↦ ENNReal.ofReal (σ x) := ENNReal.measurable_ofReal.comp hσm
  rw [channelConductance_def, channelConductanceDensity_def,
    restrict_withDensity measurableSet_Ioi,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hσnn x)]

/-- Non-degenerate conductance bounds `0 < channelConductance (laguerreMeasure β) < 1` for every
`β > 0`. -/
theorem channelConductance_laguerreMeasure_bounds {β : ℝ} (hβ : 0 < β) :
    0 < channelConductance (laguerreMeasure β) ∧ channelConductance (laguerreMeasure β) < 1 := by
  have : IsProbabilityMeasure (laguerreMeasure β) := isProbabilityMeasure_laguerreMeasure hβ
  have hlow : 0 < channelConductance (laguerreMeasure β) := by
    have hge := channelConductance_ge_of_mass_Ioo (laguerreMeasure β) (half_pos hβ)
    have hmem : β / 4 ∈ (laguerreMeasure β).support := by
      rw [support_laguerreMeasure hβ]; exact ⟨by linarith, by linarith⟩
    have hm_pos : 0 < laguerreMeasure β (Set.Ioo 0 (β / 2)) :=
      (Measure.mem_support_iff_forall (β / 4)).mp hmem _
        (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
    have hr_pos : 0 < (laguerreMeasure β (Set.Ioo 0 (β / 2))).toReal :=
      ENNReal.toReal_pos hm_pos.ne' (measure_ne_top _ _)
    have hk_pos : 0 < (Real.cosh (Real.sqrt (β / 2)))⁻¹ ^ 2 := by positivity
    exact (mul_pos hr_pos hk_pos).trans_le hge
  refine ⟨hlow, ?_⟩
  set s : Set ℝ := Set.Ioo (β / 2) β
  have hmem : 3 * β / 4 ∈ (laguerreMeasure β).support := by
    rw [support_laguerreMeasure hβ]; exact ⟨by linarith, by linarith⟩
  have hms_pos : 0 < laguerreMeasure β s :=
    (Measure.mem_support_iff_forall (3 * β / 4)).mp hmem _
      (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  have hrs_pos : 0 < (laguerreMeasure β).real s := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hms_pos.ne' (measure_ne_top _ _)
  set c : ℝ := 1 - conductanceKernel (β / 2)
  have hc_pos : 0 < c := sub_pos.mpr (conductanceKernel_lt_one (half_pos hβ))
  have hint_ker : IntegrableOn conductanceKernel (Set.Ioi 0) (laguerreMeasure β) := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (conductanceKernel_nonneg x)]; exact conductanceKernel_le_one x)
    have heq : conductanceKernel = fun x : ℝ ↦ (Real.cosh (Real.sqrt x))⁻¹ ^ 2 :=
      funext conductanceKernel_def
    rw [heq]
    exact (((Real.continuous_cosh.comp Real.continuous_sqrt).inv₀
      fun _ ↦ (Real.cosh_pos _).ne').pow 2).aestronglyMeasurable
  have hint_ind : IntegrableOn (s.indicator fun _ ↦ c) (Set.Ioi 0) (laguerreMeasure β) :=
    ((integrable_const c).indicator measurableSet_Ioo).integrableOn
  have hle_pt : ∀ x ∈ Set.Ioi (0 : ℝ),
      conductanceKernel x ≤ (1 : ℝ) - s.indicator (fun _ ↦ c) x := fun x hx0 ↦ by
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]; dsimp only [c]
      have hx_mem : x ∈ Set.Ici (0 : ℝ) := (Set.mem_Ioi.mp hx0).le
      linarith [conductanceKernel_antitoneOn (half_pos hβ).le hx_mem hx.1.le]
    · rw [Set.indicator_of_notMem hx, sub_zero]; exact conductanceKernel_le_one x
  have h_int_le : channelConductance (laguerreMeasure β) ≤
      ∫ x in Set.Ioi (0 : ℝ), ((1 : ℝ) - s.indicator (fun _ ↦ c) x) ∂laguerreMeasure β := by
    rw [channelConductance_def]
    exact setIntegral_mono_on hint_ker ((integrableOn_const (by simp)).sub hint_ind)
      measurableSet_Ioi hle_pt
  have hs_sub : s ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦ (half_pos hβ).trans hx.1
  have h_sub_eq :
      (∫ x in Set.Ioi (0 : ℝ), ((1 : ℝ) - s.indicator (fun _ ↦ c) x) ∂laguerreMeasure β) =
        (laguerreMeasure β).real (Set.Ioi 0) - c * (laguerreMeasure β).real s := by
    rw [integral_sub (integrableOn_const (by simp)) hint_ind, setIntegral_const, smul_eq_mul,
      mul_one, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hs_sub,
      setIntegral_const, smul_eq_mul, mul_comm]
  have h_meas_le : (laguerreMeasure β).real (Set.Ioi 0) ≤ 1 := by
    simpa [measureReal_def] using
      ENNReal.toReal_mono (measure_ne_top (laguerreMeasure β) _)
        (measure_mono (Set.subset_univ (Set.Ioi (0 : ℝ))))
  linarith [mul_pos hc_pos hrs_pos]

/-- Non-vacuity witness for Eq. (1.1): `gammaEnsembleJPD` is strictly positive on an actual
`N = 2` ensemble configuration with `1 < θ` and `0 < γ`. -/
theorem gammaEnsembleJPD_pos_witness :
    0 < gammaEnsembleJPD 2 (fun x ↦ 2 * x) (3 / 2) (1 / 2) ![1, 4] := by
  have h01 : (Finset.Ioi (0 : Fin 2)) = {1} := by decide
  have h11 : (Finset.Ioi (1 : Fin 2)) = ∅ := by decide
  rw [gammaEnsembleJPD_def, Fin.prod_univ_two, Fin.prod_univ_two, h01, h11,
    Finset.prod_singleton, Finset.prod_empty, mul_one]
  simp only [gammaEnsembleWeight_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hpow : (1 : ℝ) ^ (3 / 2 : ℝ) < (4 : ℝ) ^ (3 / 2 : ℝ) :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  have habs1 : 0 < |(1 : ℝ) - 4| := by norm_num
  have habs2 : 0 < |(1 : ℝ) ^ (3 / 2 : ℝ) - (4 : ℝ) ^ (3 / 2 : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr hpow.ne)
  positivity

/-- Case-1 counterexample to Appendix B Eq. (B3) on the exact intended parameter domain
`0 < c₁ < c₀`, `1 < θ`, `φ ∈ (0, π)`, `0 < r`: `(c₁, c₀, θ, φ, r) = (1, 2, 3, π/2, (√3 + 1)/2)`
solves the literal printed Eq. (B3), yet `Im J_{1,2}((r e^{i π/2} - 1)⁻¹) ≠ 0`. -/
theorem refute_softEdgeContourQuadraticPrinted_intendedDomain :
    let c₁ : ℝ := 1
    let c₀ : ℝ := 2
    let θ : ℝ := 3
    let φ : ℝ := Real.pi / 2
    let r : ℝ := (Real.sqrt 3 + 1) / 2
    0 < c₁ ∧ c₁ < c₀ ∧ 1 < θ ∧ φ ∈ Set.Ioo 0 Real.pi ∧ 0 < r ∧
      softEdgeContourQuadraticPrinted c₁ c₀ θ φ r = 0 ∧
      (softEdgeJoukowsky c₁ c₀ θ
        (((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - 1)⁻¹)).im ≠ 0 := by
  intro c₁ c₀ θ φ r
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hφ_mem : φ ∈ Set.Ioo (-Real.pi) Real.pi := by
    dsimp only [φ]; exact ⟨by linarith [Real.pi_pos], half_lt_self Real.pi_pos⟩
  have hsin : Real.sin (φ / θ) ≠ 0 := by
    rw [show φ / θ = Real.pi / 6 by dsimp [φ, θ]; ring, Real.sin_pi_div_six]; norm_num
  have htan : Real.tan (φ / θ) = 1 / Real.sqrt 3 := by
    rw [show φ / θ = Real.pi / 6 by dsimp [φ, θ]; ring, Real.tan_pi_div_six]
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hprinted : softEdgeContourQuadraticPrinted c₁ c₀ θ φ r = 0 := by
    rw [softEdgeContourQuadraticPrinted_def]
    dsimp only [c₁, c₀, θ, φ, r]
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two, htan]
    have hdiv : (1 : ℝ) / (1 / Real.sqrt 3) = Real.sqrt 3 := by simp
    rw [hdiv]; ring_nf; nlinarith [h3sq]
  refine ⟨by norm_num, by norm_num, by norm_num, ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩,
    hr_pos, hprinted, ?_⟩
  rw [ne_eq, softEdgeJoukowsky_contour_im_eq_zero_iff (by norm_num) hr_pos hφ_mem
    (half_pos Real.pi_pos).ne' hsin, softEdgeContourQuadratic_def]
  dsimp only [c₁, c₀, θ, φ, r] at hprinted ⊢
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two, htan]
  have hdiv : (1 : ℝ) / (1 / Real.sqrt 3) = Real.sqrt 3 := by simp
  rw [hdiv]
  have hr_sq : ((Real.sqrt 3 + 1) / 2) ^ 2 - Real.sqrt 3 * ((Real.sqrt 3 + 1) / 2) + 1 / 2 = 0 := by
    ring_nf; nlinarith [h3sq]
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith

end Papers.arxiv_2010_08856
