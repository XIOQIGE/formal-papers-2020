module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Yang, Yong Zeng, Shi Jin, Chao-Kai Wen,
   Pingping Xu, "Communication and Localization with Extremely Large Lens Antenna Array",
   arXiv:2012.11161 (v1), https://arxiv.org/abs/2012.11161. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11161.Geometry

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Partial Derivatives and Fréchet Differentiability of the ExLens Array Response

This module formalizes Appendix D (`\label{FIM}`, `\eqref{sv_simple}`–`\eqref{dwp}`) and the
first- and second-order partial derivatives of the discrete array response vector used in
Section IV-B3 (`\eqref{newton2}`–`\eqref{newton3}`) of `arXiv:2012.11161v1`, under standard Lean
axioms, together with universal Fréchet differentiability of `jaIntegral`, `arrayResponseEntry`,
and `arrayResponseVec` across both the `α ≠ 0` and `α = 0` regimes.

## Main declarations

* `hasDerivAt_realComplexSqrt`, `hasDerivAt_amplitudeFactor`, `hasDerivAt_alphaParamOfSin_d`,
  `hasDerivAt_alphaParamOfSin_phi`, `hasDerivAt_betaParamOfSin_phi`,
  `hasFDerivAt_alphaParamOfSin`, `hasFDerivAt_betaParamOfSin`: derivatives of `α`, `β`, and `√α`.
* `dAmplitudeFactor_dd_val`, `paperDamdFormula`, `dAmplitudeFactor_dphi_val`,
  `hasDerivAt_amplitudeFactor_d`, `paperDamdFormula_ne_deriv`, `hasDerivAt_amplitudeFactor_phi`,
  `dPhaseFactor_dd_val`, `dPhaseFactor_dphi_val`, `hasDerivAt_phaseFactor_d`,
  `hasDerivAt_phaseFactor_phi`, `zeta1Param`, `zeta2Param`, `dWindowTerm_dd_val`,
  `dWindowTerm_dphi_val`, `hasDerivAt_windowTerm_d`, `hasDerivAt_windowTerm_phi`: closed-form
  partial derivatives (`\eqref{damd}`–`\eqref{dwp}`) and the Erratum 6 counterexample.
* `dArrayResponseEntry_dd_val`, `dArrayResponseEntry_dphi_val`, `hasDerivAt_arrayResponseEntry_d`,
  `hasDerivAt_arrayResponseEntry_phi`, `dArrayResponseVec_dd_val`, `dArrayResponseVec_dphi_val`,
  `hasDerivAt_arrayResponseVec_d`, `hasDerivAt_arrayResponseVec_phi`: product-rule derivatives
  (`\eqref{dad}`) on `α ≠ 0`.
* `arrayResponseFirstDerivEntryD`, `arrayResponseFirstDerivEntryPhi`,
  `arrayResponseFirstDerivVecD`, `arrayResponseFirstDerivVecPhi`,
  `hasDerivAt_arrayResponseEntry_d_all`, `hasDerivAt_arrayResponseEntry_phi_all`,
  `hasDerivAt_arrayResponseVec_d_all`, `hasDerivAt_arrayResponseVec_phi_all`,
  `arrayResponseFirstDerivEntryD_eq_closed`, `arrayResponseFirstDerivEntryPhi_eq_closed`,
  `arrayResponseFirstDerivVecD_eq_closed`, `arrayResponseFirstDerivVecPhi_eq_closed`,
  `hasFDerivAt_jaIntegral`, `hasFDerivAt_arrayResponseEntry`, `hasFDerivAt_arrayResponseVec`:
  universal first partial and Fréchet derivatives valid for all `lam ≠ 0`, `d ≠ 0`.
* `arrayResponseSecondDerivEntryDD`, `arrayResponseSecondDerivEntryDPhi`,
  `arrayResponseSecondDerivEntryPhiD`, `arrayResponseSecondDerivEntryPhiPhi`,
  `arrayResponseSecondDerivVecDD`, `arrayResponseSecondDerivVecDPhi`,
  `arrayResponseSecondDerivVecPhiD`, `arrayResponseSecondDerivVecPhiPhi`,
  `hasDerivAt_arrayResponseFirstDerivEntryD_d`, `hasDerivAt_arrayResponseFirstDerivEntryD_phi`,
  `hasDerivAt_arrayResponseFirstDerivEntryPhi_d`, `hasDerivAt_arrayResponseFirstDerivEntryPhi_phi`,
  `hasDerivAt_arrayResponseFirstDerivVecD_d`, `hasDerivAt_arrayResponseFirstDerivVecD_phi`,
  `hasDerivAt_arrayResponseFirstDerivVecPhi_d`, `hasDerivAt_arrayResponseFirstDerivVecPhi_phi`,
  `arrayResponseSecondDerivEntryDPhi_eq_PhiD`, `arrayResponseSecondDerivVecDPhi_eq_PhiD`:
  universal second-order partial derivatives and mixed-partial symmetry.

## Source correspondence

* `paper.tex` (`arXiv:2012.11161v1`), Appendix D (`\label{FIM}`),
  `\eqref{sv_simple}`–`\eqref{dwp}`, and Section IV-B3 (`\eqref{newton2}`–`\eqref{newton3}`).

## Formalization notes

* Erratum 6 (`paper.tex` `arXiv:2012.11161v1`, `\eqref{damd}`,
  line 1475): the printed formula for `∂am_n / ∂d_l` omits the leading minus sign (the true
  derivative is `-π √π cos²φ_l / (4 λ d_l² α √α)`). See `hasDerivAt_amplitudeFactor_d` and
  `paperDamdFormula_ne_deriv`.
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2012_11161

private lemma hasFDerivAt_comp_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → ℂ} {f' : ℂ} {g : E → ℂ} {g' : E →L[ℝ] ℂ} {x : E}
    (hf : HasDerivAt f f' (g x)) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ f (g y)) (f' • g') x :=
  ((hf.hasFDerivAt.restrictScalars ℝ).comp x hg).congr_fderiv (by ext v; simp [mul_comm])

private lemma hasDerivAt_euclideanSpace_of_coord {N : ℕ}
    {f : ℝ → EuclideanSpace ℂ (Fin N)} {f' : EuclideanSpace ℂ (Fin N)} {x₀ : ℝ}
    (hcoord : ∀ k : Fin N, HasDerivAt (fun x ↦ f x k) (f' k) x₀) : HasDerivAt f f' x₀ := by
  have hpi : HasDerivAt (fun x : ℝ ↦ fun k : Fin N ↦ f x k) (fun k ↦ f' k) x₀ := by
    simpa using (hasFDerivAt_pi.mpr fun k ↦ (hcoord k).hasFDerivAt).hasDerivAt
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℂ)
  rw [show f = fun x ↦ e.symm (fun k ↦ f x k) from funext fun _ ↦ by ext; rfl]
  exact e.symm.hasFDerivAt.comp_hasDerivAt x₀ hpi

private lemma hasDerivAt_I_mul_ofReal {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun x' ↦ Complex.I * (f x' : ℂ)) (Complex.I * (f' : ℂ)) x :=
  (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf).const_mul Complex.I

/-! ### 1. Derivatives of Fresnel Parameters and Principal Square Root -/

/-- Derivative `(d/dα) realComplexSqrt α = 1 / (2 * realComplexSqrt α)` for `α ≠ 0`. -/
theorem hasDerivAt_realComplexSqrt {α : ℝ} (hα : α ≠ 0) :
    HasDerivAt realComplexSqrt (1 / (2 * realComplexSqrt α)) α := by
  rcases hα.lt_or_gt with hneg | hpos
  · have hev : realComplexSqrt =ᶠ[𝓝 α] fun t : ℝ ↦ (Real.sqrt (-t) : ℂ) * Complex.I := by
      filter_upwards [Iio_mem_nhds hneg] with t (ht : t < 0); exact realComplexSqrt_of_neg ht
    have hmul : HasDerivAt (fun t : ℝ ↦ (Real.sqrt (-t) : ℂ) * Complex.I)
        (((-1 / (2 * Real.sqrt (-α)) : ℝ) : ℂ) * Complex.I) α :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt α
        ((hasDerivAt_neg α).sqrt (neg_ne_zero.mpr hneg.ne))).mul_const Complex.I
    refine (hmul.congr_of_eventuallyEq hev).congr_deriv ?_; rw [realComplexSqrt_of_neg hneg]
    have hsr : (Real.sqrt (-α) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hneg)).ne'
    push_cast; have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    field_simp [hsr, Complex.I_ne_zero]; linear_combination -hI2
  · have hev : realComplexSqrt =ᶠ[𝓝 α] fun t : ℝ ↦ (Real.sqrt t : ℂ) := by
      filter_upwards [Ioi_mem_nhds hpos] with t (ht : 0 < t); exact realComplexSqrt_of_nonneg ht.le
    refine ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt α
      (Real.hasDerivAt_sqrt hpos.ne')).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [realComplexSqrt_of_nonneg hpos.le]; simp only [Complex.ofRealCLM_apply]; push_cast; rfl

/-- Derivative `(d/dα) (√π / (2 √α)) = -√π / (4 α √α)` of `amplitudeFactor` for `α ≠ 0`. -/
theorem hasDerivAt_amplitudeFactor {α : ℝ} (hα : α ≠ 0) :
    HasDerivAt amplitudeFactor
      (-(Real.sqrt Real.pi : ℂ) / (4 * (α : ℂ) * realComplexSqrt α)) α := by
  have hs_ne : realComplexSqrt α ≠ 0 := realComplexSqrt_ne_zero hα
  rw [show amplitudeFactor = fun t : ℝ ↦ ((Real.sqrt Real.pi : ℂ) / 2) * (realComplexSqrt t)⁻¹ from
    funext fun _ ↦ by rw [amplitudeFactor_def, div_eq_mul_inv, mul_inv]; ring]
  refine (((hasDerivAt_realComplexSqrt hα).inv hs_ne).const_mul _).congr_deriv ?_
  rw [realComplexSqrt_sq α]; field_simp [hs_ne, Complex.ofReal_ne_zero.mpr hα]; norm_num

/-- Partial derivative `∂α / ∂d = π cos²φ / (λ d²)` of `alphaParamOfSin`. -/
theorem hasDerivAt_alphaParamOfSin_d (design : LensDesign) {lam : ℝ} (hlam : lam ≠ 0)
    (F v : ℝ) {d : ℝ} (hd : d ≠ 0) (φ : ℝ) :
    HasDerivAt (fun d' : ℝ ↦ alphaParamOfSin design lam F v d' φ)
      (Real.pi * Real.cos φ ^ 2 / (lam * d ^ 2)) d := by
  rw [show (fun d' : ℝ ↦ alphaParamOfSin design lam F v d' φ) =
    fun d' : ℝ ↦ (Real.pi * v ^ 2 / (lam * F) + Real.pi * lensCurvatureParam design / lam) -
      (Real.pi * Real.cos φ ^ 2 / lam) * d'⁻¹ from funext fun _ ↦ by rw [alphaParamOfSin_def]; ring]
  refine (((hasDerivAt_inv hd).const_mul _).const_sub _).congr_deriv ?_; field_simp [hlam, hd]

/-- Partial derivative `∂α / ∂φ = π sin(2φ) / (λ d)` of `alphaParamOfSin`. -/
theorem hasDerivAt_alphaParamOfSin_phi (design : LensDesign) (lam F v d φ : ℝ) :
    HasDerivAt (fun φ' : ℝ ↦ alphaParamOfSin design lam F v d φ')
      (Real.pi * Real.sin (2 * φ) / (lam * d)) φ := by
  rw [show (fun φ' : ℝ ↦ alphaParamOfSin design lam F v d φ') =
    fun φ' : ℝ ↦ (Real.pi * v ^ 2 / (lam * F) + Real.pi * lensCurvatureParam design / lam) -
      (Real.pi / (lam * d)) * Real.cos φ' ^ 2 from funext fun _ ↦ by rw [alphaParamOfSin_def]; ring]
  refine ((((Real.hasDerivAt_cos φ).pow 2).const_mul _).const_sub _).congr_deriv ?_
  rw [Real.sin_two_mul]; ring

/-- Partial derivative `∂β / ∂φ = -cos φ / λ` of `betaParamOfSin`. -/
theorem hasDerivAt_betaParamOfSin_phi (lam v φ : ℝ) :
    HasDerivAt (fun φ' : ℝ ↦ betaParamOfSin lam v φ') (-Real.cos φ / lam) φ := by
  rw [show (fun φ' : ℝ ↦ betaParamOfSin lam v φ') = fun φ' : ℝ ↦ v / lam - (1 / lam) * Real.sin φ'
    from funext fun _ ↦ by rw [betaParamOfSin_def]; ring]
  exact (((Real.hasDerivAt_sin φ).const_mul (1 / lam)).const_sub (v / lam)).congr_deriv (by ring)

/-- Joint Fréchet derivative of `(d, φ) ↦ alphaParamOfSin design lam F v d φ` at `(d₀, φ₀)`. -/
theorem hasFDerivAt_alphaParamOfSin (design : LensDesign) {lam : ℝ} (hlam : lam ≠ 0)
    (F v : ℝ) {d₀ : ℝ} (hd₀ : d₀ ≠ 0) (φ₀ : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ alphaParamOfSin design lam F v p.1 p.2)
      ((Real.pi * Real.cos φ₀ ^ 2 / (lam * d₀ ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Real.pi * Real.sin (2 * φ₀) / (lam * d₀)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (d₀, φ₀) := by
  have h1 := (hasDerivAt_inv hd₀).hasFDerivAt.comp (d₀, φ₀)
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have h2 := ((Real.hasDerivAt_cos φ₀).pow 2).hasFDerivAt.comp (d₀, φ₀)
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  rw [show (fun p : ℝ × ℝ ↦ alphaParamOfSin design lam F v p.1 p.2) =
    fun p : ℝ × ℝ ↦ (Real.pi * v ^ 2 / (lam * F) + Real.pi * lensCurvatureParam design / lam) -
      (Real.pi / lam) * ((p.1⁻¹) * (Real.cos p.2 ^ 2)) from
        funext fun _ ↦ by rw [alphaParamOfSin_def]; ring]
  refine (((h1.mul h2).const_mul (Real.pi / lam)).const_sub _).congr_fderiv
    (ContinuousLinearMap.ext_iff.mpr fun ⟨_, _⟩ ↦ ?_)
  simp only [neg_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Function.comp_apply, Pi.pow_apply, smul_eq_mul]
  rw [Real.sin_two_mul]; field_simp [hlam, hd₀]; ring

/-- Joint Fréchet derivative of `(d, φ) ↦ betaParamOfSin lam v p.2` at `(d₀, φ₀)`. -/
theorem hasFDerivAt_betaParamOfSin (lam v d₀ φ₀ : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ betaParamOfSin lam v p.2)
      ((-Real.cos φ₀ / lam) • ContinuousLinearMap.snd ℝ ℝ ℝ) (d₀, φ₀) := by
  refine ((hasDerivAt_betaParamOfSin_phi lam v φ₀).hasFDerivAt.comp (d₀, φ₀)
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext_iff.mpr fun ⟨_, _⟩ ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.coe_snd', smul_apply, smul_eq_mul]; ring

/-! ### 2. Closed-Form Partial Derivatives of Amplitude, Phase, and Window Factors (`α ≠ 0`) -/

/-- Exact formula `-π √π cos²φ / (4 λ d² α √α)` for `∂am_n / ∂d` when `α ≠ 0`. -/
def dAmplitudeFactor_dd_val (design : LensDesign) (lam F v d φ : ℝ) : ℂ :=
  -((Real.pi * Real.sqrt Real.pi * Real.cos φ ^ 2 : ℝ) : ℂ) / (4 * (lam : ℂ) * (d : ℂ) ^ 2 *
    (alphaParamOfSin design lam F v d φ : ℂ) * realComplexSqrt (alphaParamOfSin design lam F v d φ))

/-- Defining formula for `dAmplitudeFactor_dd_val`. -/
theorem dAmplitudeFactor_dd_val_def (design : LensDesign) (lam F v d φ : ℝ) :
    dAmplitudeFactor_dd_val design lam F v d φ = -((Real.pi * Real.sqrt Real.pi * Real.cos φ ^ 2 :
      ℝ) : ℂ) / (4 * (lam : ℂ) * (d : ℂ) ^ 2 * (alphaParamOfSin design lam F v d φ : ℂ) *
        realComplexSqrt (alphaParamOfSin design lam F v d φ)) := by rfl

/-- Unsigned formula `+π √π cos²φ / (4 λ d² α √α)` omitting the leading minus sign. -/
def paperDamdFormula (design : LensDesign) (lam F v d φ : ℝ) : ℂ :=
  ((Real.pi * Real.sqrt Real.pi * Real.cos φ ^ 2 : ℝ) : ℂ) / (4 * (lam : ℂ) * (d : ℂ) ^ 2 *
    (alphaParamOfSin design lam F v d φ : ℂ) * realComplexSqrt (alphaParamOfSin design lam F v d φ))

/-- Defining formula for `paperDamdFormula`. -/
theorem paperDamdFormula_def (design : LensDesign) (lam F v d φ : ℝ) :
    paperDamdFormula design lam F v d φ = ((Real.pi * Real.sqrt Real.pi * Real.cos φ ^ 2 : ℝ) :
      ℂ) / (4 * (lam : ℂ) * (d : ℂ) ^ 2 * (alphaParamOfSin design lam F v d φ : ℂ) *
        realComplexSqrt (alphaParamOfSin design lam F v d φ)) := by rfl

/-- Exact formula `-π √π sin(2φ) / (4 λ d α √α)` for `∂am_n / ∂φ` when `α ≠ 0`. -/
def dAmplitudeFactor_dphi_val (design : LensDesign) (lam F v d φ : ℝ) : ℂ :=
  -((Real.pi * Real.sqrt Real.pi * Real.sin (2 * φ) : ℝ) : ℂ) / (4 * (lam : ℂ) * (d : ℂ) *
    (alphaParamOfSin design lam F v d φ : ℂ) * realComplexSqrt (alphaParamOfSin design lam F v d φ))

/-- Defining formula for `dAmplitudeFactor_dphi_val`. -/
theorem dAmplitudeFactor_dphi_val_def (design : LensDesign) (lam F v d φ : ℝ) :
    dAmplitudeFactor_dphi_val design lam F v d φ = -((Real.pi * Real.sqrt Real.pi *
      Real.sin (2 * φ) : ℝ) : ℂ) / (4 * (lam : ℂ) * (d : ℂ) *
        (alphaParamOfSin design lam F v d φ : ℂ) *
          realComplexSqrt (alphaParamOfSin design lam F v d φ)) := by rfl

/-- Exact partial derivative `∂am_n / ∂d` for `α ≠ 0`. -/
theorem hasDerivAt_amplitudeFactor_d (design : LensDesign) {lam : ℝ} (hlam : lam ≠ 0)
    (F v : ℝ) {d : ℝ} (hd : d ≠ 0) (φ : ℝ) (hα : alphaParamOfSin design lam F v d φ ≠ 0) :
    HasDerivAt (fun d' : ℝ ↦ amplitudeFactor (alphaParamOfSin design lam F v d' φ))
      (dAmplitudeFactor_dd_val design lam F v d φ) d := by
  refine ((hasDerivAt_amplitudeFactor hα).scomp d
    (hasDerivAt_alphaParamOfSin_d design hlam F v hd φ)).congr_deriv ?_
  rw [dAmplitudeFactor_dd_val_def, Complex.real_smul]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hα, Complex.ofReal_ne_zero.mpr hlam,
    Complex.ofReal_ne_zero.mpr hd, realComplexSqrt_ne_zero hα]

/-- Concrete sign-discrepancy counterexample at physical lens parameters (`design = .design1`,
`λ = 1/100`, `F = 5`, `v = 1`, `d = 10`, `φ = 0`): here `α = 10π > 0` and `paperDamdFormula`
differs from the true derivative `∂am_n / ∂d`. -/
theorem paperDamdFormula_ne_deriv :
    let design : LensDesign := .design1; let lam : ℝ := 1 / 100; let F : ℝ := 5
    let v : ℝ := 1; let d : ℝ := 10; let φ : ℝ := 0
    paperDamdFormula design lam F v d φ ≠
      deriv (fun d' : ℝ ↦ amplitudeFactor (alphaParamOfSin design lam F v d' φ)) d := by
  intro design lam F v d φ
  have hα_pos : 0 < alphaParamOfSin design lam F v d φ := by
    have hval : alphaParamOfSin design lam F v d φ = 10 * Real.pi := by
      dsimp only [design, lam, F, v, d, φ]
      rw [alphaParamOfSin_def, lensCurvatureParam_design1]; simp; ring
    rw [hval]; positivity
  rw [(hasDerivAt_amplitudeFactor_d design (by norm_num [lam]) F v
      (by norm_num [d]) φ hα_pos.ne').deriv, dAmplitudeFactor_dd_val_def, neg_div]
  have hne : paperDamdFormula design lam F v d φ ≠ 0 := by
    rw [paperDamdFormula_def]; refine div_ne_zero (Complex.ofReal_ne_zero.mpr ?_) ?_
    · dsimp only [φ]; rw [Real.cos_zero, one_pow, mul_one]; positivity
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (by norm_num [lam])) (by norm_num [d])) (Complex.ofReal_ne_zero.mpr hα_pos.ne'))
        (realComplexSqrt_ne_zero hα_pos.ne')
  exact fun heq ↦ mul_ne_zero two_ne_zero hne
    (by rw [← paperDamdFormula_def] at heq; linear_combination heq)

/-- Exact partial derivative `∂am_n / ∂φ` for `α ≠ 0`. -/
theorem hasDerivAt_amplitudeFactor_phi (design : LensDesign) {lam : ℝ} (hlam : lam ≠ 0)
    (F v : ℝ) {d : ℝ} (hd : d ≠ 0) (φ : ℝ) (hα : alphaParamOfSin design lam F v d φ ≠ 0) :
    HasDerivAt (fun φ' : ℝ ↦ amplitudeFactor (alphaParamOfSin design lam F v d φ'))
      (dAmplitudeFactor_dphi_val design lam F v d φ) φ := by
  refine ((hasDerivAt_amplitudeFactor hα).scomp φ
    (hasDerivAt_alphaParamOfSin_phi design lam F v d φ)).congr_deriv ?_
  rw [dAmplitudeFactor_dphi_val_def, Complex.real_smul]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hα, Complex.ofReal_ne_zero.mpr hlam,
    Complex.ofReal_ne_zero.mpr hd, realComplexSqrt_ne_zero hα]

/-- Exact closed-form expression for `∂ph_n / ∂d` when `α ≠ 0`. -/
def dPhaseFactor_dd_val (design : LensDesign) (lam F v d φ : ℝ) : ℂ :=
  phaseFactor (alphaParamOfSin design lam F v d φ) (betaParamOfSin lam v φ) *
    (Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) * ((Real.pi ^ 3 *
      betaParamOfSin lam v φ ^ 2 * Real.cos φ ^ 2 : ℝ) : ℂ) /
        ((lam : ℂ) * (d : ℂ) ^ 2 * (alphaParamOfSin design lam F v d φ : ℂ) ^ 2))

/-- Defining formula for `dPhaseFactor_dd_val`. -/
theorem dPhaseFactor_dd_val_def (design : LensDesign) (lam F v d φ : ℝ) :
    dPhaseFactor_dd_val design lam F v d φ =
      phaseFactor (alphaParamOfSin design lam F v d φ) (betaParamOfSin lam v φ) *
        (Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) * ((Real.pi ^ 3 *
          betaParamOfSin lam v φ ^ 2 * Real.cos φ ^ 2 : ℝ) : ℂ) /
            ((lam : ℂ) * (d : ℂ) ^ 2 * (alphaParamOfSin design lam F v d φ : ℂ) ^ 2)) := by rfl

/-- Exact closed-form expression for `∂ph_n / ∂φ` when `α ≠ 0`. -/
def dPhaseFactor_dphi_val (design : LensDesign) (lam F v d φ : ℝ) : ℂ :=
  phaseFactor (alphaParamOfSin design lam F v d φ) (betaParamOfSin lam v φ) *
    (2 * (Real.pi : ℂ) ^ 2 * Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) *
        (betaParamOfSin lam v φ : ℂ) * (Real.cos φ : ℂ) /
          ((lam : ℂ) * (alphaParamOfSin design lam F v d φ : ℂ)) +
      (Real.pi : ℂ) ^ 3 * Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) *
        (betaParamOfSin lam v φ : ℂ) ^ 2 * (Real.sin (2 * φ) : ℂ) /
          ((lam : ℂ) * (d : ℂ) * (alphaParamOfSin design lam F v d φ : ℂ) ^ 2))

/-- Defining formula for `dPhaseFactor_dphi_val`. -/
theorem dPhaseFactor_dphi_val_def (design : LensDesign) (lam F v d φ : ℝ) :
    dPhaseFactor_dphi_val design lam F v d φ =
      phaseFactor (alphaParamOfSin design lam F v d φ) (betaParamOfSin lam v φ) *
        (2 * (Real.pi : ℂ) ^ 2 * Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) *
            (betaParamOfSin lam v φ : ℂ) * (Real.cos φ : ℂ) /
              ((lam : ℂ) * (alphaParamOfSin design lam F v d φ : ℂ)) +
          (Real.pi : ℂ) ^ 3 * Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) *
            (betaParamOfSin lam v φ : ℂ) ^ 2 * (Real.sin (2 * φ) : ℂ) /
              ((lam : ℂ) * (d : ℂ) * (alphaParamOfSin design lam F v d φ : ℂ) ^ 2)) := by rfl

private lemma exp_pi_div_two_mul_I :
    Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]; simp

/-- Exact partial derivative `∂ph_n / ∂d` for `α ≠ 0`. -/
theorem hasDerivAt_phaseFactor_d (design : LensDesign) {lam : ℝ} (hlam : lam ≠ 0)
    (F v : ℝ) {d : ℝ} (hd : d ≠ 0) (φ : ℝ) (hα : alphaParamOfSin design lam F v d φ ≠ 0) :
    HasDerivAt (fun d' : ℝ ↦ phaseFactor (alphaParamOfSin design lam F v d' φ)
        (betaParamOfSin lam v φ)) (dPhaseFactor_dd_val design lam F v d φ) d := by
  let α₀ := alphaParamOfSin design lam F v d φ; let β₀ := betaParamOfSin lam v φ
  have harg := (((hasDerivAt_alphaParamOfSin_d design hlam F v hd φ).inv hα).const_mul
    (Real.pi ^ 2 * β₀ ^ 2)).sub_const (5 * Real.pi / 4)
  have hcarg : HasDerivAt (fun d' : ℝ ↦ -Complex.I *
      ((Real.pi ^ 2 * β₀ ^ 2 / alphaParamOfSin design lam F v d' φ - 5 * Real.pi / 4 : ℝ) : ℂ))
      (-Complex.I * (((Real.pi ^ 2 * β₀ ^ 2) *
        (-(Real.pi * Real.cos φ ^ 2 / (lam * d ^ 2)) / α₀ ^ 2) : ℝ) : ℂ)) d :=
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt d harg).const_mul
      (-Complex.I)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
        simp only [Function.comp_apply, Complex.ofRealCLM_apply, div_eq_mul_inv, Pi.inv_apply])
  rw [funext fun d' ↦ phaseFactor_def (alphaParamOfSin design lam F v d' φ) β₀]
  refine hcarg.cexp.congr_deriv ?_
  rw [dPhaseFactor_dd_val_def, phaseFactor_def, exp_pi_div_two_mul_I]; dsimp only [α₀, β₀]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hα, Complex.ofReal_ne_zero.mpr hlam,
    Complex.ofReal_ne_zero.mpr hd]

/-- Exact partial derivative `∂ph_n / ∂φ` for `α ≠ 0`. -/
theorem hasDerivAt_phaseFactor_phi (design : LensDesign) {lam : ℝ} (hlam : lam ≠ 0)
    (F v : ℝ) {d : ℝ} (hd : d ≠ 0) (φ : ℝ) (hα : alphaParamOfSin design lam F v d φ ≠ 0) :
    HasDerivAt (fun φ' : ℝ ↦ phaseFactor (alphaParamOfSin design lam F v d φ')
        (betaParamOfSin lam v φ')) (dPhaseFactor_dphi_val design lam F v d φ) φ := by
  let α₀ := alphaParamOfSin design lam F v d φ; let β₀ := betaParamOfSin lam v φ
  have hβ2 : HasDerivAt (fun φ' : ℝ ↦ Real.pi ^ 2 * betaParamOfSin lam v φ' ^ 2)
      (Real.pi ^ 2 * (2 * β₀ * (-Real.cos φ / lam))) φ := by
    convert ((hasDerivAt_betaParamOfSin_phi lam v φ).pow 2).const_mul (Real.pi ^ 2) using 1; ring
  have harg := (hβ2.div (hasDerivAt_alphaParamOfSin_phi design lam F v d φ) hα).sub_const
    (5 * Real.pi / 4)
  have hcarg : HasDerivAt (fun φ' : ℝ ↦ -Complex.I * ((Real.pi ^ 2 * betaParamOfSin lam v φ' ^ 2 /
      alphaParamOfSin design lam F v d φ' - 5 * Real.pi / 4 : ℝ) : ℂ))
      (-Complex.I * (((Real.pi ^ 2 * (2 * β₀ * (-Real.cos φ / lam)) * α₀ -
        Real.pi ^ 2 * β₀ ^ 2 * (Real.pi * Real.sin (2 * φ) / (lam * d))) / α₀ ^ 2 : ℝ) : ℂ)) φ :=
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt φ harg).const_mul
      (-Complex.I)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
        simp only [Function.comp_apply, Complex.ofRealCLM_apply, Pi.div_apply])
  rw [funext fun φ' ↦ phaseFactor_def (alphaParamOfSin design lam F v d φ')
    (betaParamOfSin lam v φ')]
  refine hcarg.cexp.congr_deriv ?_
  rw [dPhaseFactor_dphi_val_def, phaseFactor_def, exp_pi_div_two_mul_I]; dsimp only [α₀, β₀]
  congr 1; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hα, Complex.ofReal_ne_zero.mpr hlam,
    Complex.ofReal_ne_zero.mpr hd]; ring

/-- Scaled complex error-function argument `ζ₁ = (α D_y + 2π β) / (2 √α)`. -/
def zeta1Param (α β Dy : ℝ) : ℂ := ((α * Dy + 2 * Real.pi * β : ℝ) : ℂ) / (2 * realComplexSqrt α)

/-- Defining formula for `zeta1Param`. -/
theorem zeta1Param_def (α β Dy : ℝ) :
    zeta1Param α β Dy = ((α * Dy + 2 * Real.pi * β : ℝ) : ℂ) / (2 * realComplexSqrt α) := by rfl

/-- Scaled complex error-function argument `ζ₂ = (α D_y - 2π β) / (2 √α)`. -/
def zeta2Param (α β Dy : ℝ) : ℂ := ((α * Dy - 2 * Real.pi * β : ℝ) : ℂ) / (2 * realComplexSqrt α)

/-- Defining formula for `zeta2Param`. -/
theorem zeta2Param_def (α β Dy : ℝ) :
    zeta2Param α β Dy = ((α * Dy - 2 * Real.pi * β : ℝ) : ℂ) / (2 * realComplexSqrt α) := by rfl

private lemma exp_three_pi_div_four_mul_I_sq :
    Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) ^ 2 = -Complex.I := by
  rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) =
    ((Real.pi + Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_add, Real.sin_add]; simp

private lemma neg_windowArg1_sq (α β Dy : ℝ) :
    -windowArg1 α β Dy ^ 2 = Complex.I * zeta1Param α β Dy ^ 2 := by
  rw [windowArg1_def, zeta1Param_def, mul_pow, exp_three_pi_div_four_mul_I_sq]; ring

private lemma neg_windowArg2_sq (α β Dy : ℝ) :
    -windowArg2 α β Dy ^ 2 = Complex.I * zeta2Param α β Dy ^ 2 := by
  rw [windowArg2_def, zeta2Param_def, mul_pow, exp_three_pi_div_four_mul_I_sq]; ring

/-- Exact closed-form expression for `∂w_n / ∂d` when `α ≠ 0`. -/
def dWindowTerm_dd_val (design : LensDesign) (lam F Dy v d φ : ℝ) : ℂ :=
  (let α := alphaParamOfSin design lam F v d φ; let β := betaParamOfSin lam v φ
   let z1 := zeta1Param α β Dy; let z2 := zeta2Param α β Dy
   ((Real.sqrt Real.pi : ℂ) * Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) *
       ((Real.cos φ ^ 2 : ℝ) : ℂ) / ((lam : ℂ) * (d : ℂ) ^ 2 * (α : ℂ))) *
     (z1 * Complex.exp (Complex.I * z2 ^ 2) + z2 * Complex.exp (Complex.I * z1 ^ 2)))

/-- Defining formula for `dWindowTerm_dd_val`. -/
theorem dWindowTerm_dd_val_def (design : LensDesign) (lam F Dy v d φ : ℝ) :
    dWindowTerm_dd_val design lam F Dy v d φ =
      (let α := alphaParamOfSin design lam F v d φ; let β := betaParamOfSin lam v φ
       let z1 := zeta1Param α β Dy; let z2 := zeta2Param α β Dy
       ((Real.sqrt Real.pi : ℂ) * Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) *
           ((Real.cos φ ^ 2 : ℝ) : ℂ) / ((lam : ℂ) * (d : ℂ) ^ 2 * (α : ℂ))) *
         (z1 * Complex.exp (Complex.I * z2 ^ 2) + z2 * Complex.exp (Complex.I * z1 ^ 2))) := by rfl

/-- Exact closed-form expression for `∂w_n / ∂φ` when `α ≠ 0`. -/
def dWindowTerm_dphi_val (design : LensDesign) (lam F Dy v d φ : ℝ) : ℂ :=
  (let α := alphaParamOfSin design lam F v d φ; let β := betaParamOfSin lam v φ
   let z1 := zeta1Param α β Dy; let z2 := zeta2Param α β Dy
   let e34 := Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ))
   ((Real.sqrt Real.pi : ℂ) * e34 * ((Real.sin (2 * φ) : ℝ) : ℂ) /
       ((lam : ℂ) * (d : ℂ) * (α : ℂ))) *
     (z1 * Complex.exp (Complex.I * z2 ^ 2) + z2 * Complex.exp (Complex.I * z1 ^ 2)) +
   (2 * (Real.sqrt Real.pi : ℂ) * e34 * ((Real.cos φ : ℝ) : ℂ) / ((lam : ℂ) * realComplexSqrt α)) *
     (Complex.exp (Complex.I * z2 ^ 2) - Complex.exp (Complex.I * z1 ^ 2)))

/-- Defining formula for `dWindowTerm_dphi_val`. -/
theorem dWindowTerm_dphi_val_def (design : LensDesign) (lam F Dy v d φ : ℝ) :
    dWindowTerm_dphi_val design lam F Dy v d φ =
      (let α := alphaParamOfSin design lam F v d φ; let β := betaParamOfSin lam v φ
       let z1 := zeta1Param α β Dy; let z2 := zeta2Param α β Dy
       let e34 := Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ))
       ((Real.sqrt Real.pi : ℂ) * e34 * ((Real.sin (2 * φ) : ℝ) : ℂ) /
           ((lam : ℂ) * (d : ℂ) * (α : ℂ))) *
         (z1 * Complex.exp (Complex.I * z2 ^ 2) + z2 * Complex.exp (Complex.I * z1 ^ 2)) +
       (2 * (Real.sqrt Real.pi : ℂ) * e34 * ((Real.cos φ : ℝ) : ℂ) /
         ((lam : ℂ) * realComplexSqrt α)) *
         (Complex.exp (Complex.I * z2 ^ 2) - Complex.exp (Complex.I * z1 ^ 2))) := by rfl

private lemma sqrt_pi_ofReal_ne_zero : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'

private lemma sqrt_pi_ofReal_sq : (Real.sqrt Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]

private lemma windowTerm_deriv_chain {x₀ α' β' Dy : ℝ} {αf βf : ℝ → ℝ}
    (hα : αf x₀ ≠ 0) (hα_der : HasDerivAt αf α' x₀) (hβ_der : HasDerivAt βf β' x₀) :
    HasDerivAt (fun x ↦ windowTerm (αf x) (βf x) Dy)
      (let e34 := Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ))
       let z1 := zeta1Param (αf x₀) (βf x₀) Dy; let z2 := zeta2Param (αf x₀) (βf x₀) Dy
       ((e34 / (Real.sqrt Real.pi : ℂ)) * ((α' : ℂ) / (αf x₀ : ℂ))) *
         (z2 * Complex.exp (Complex.I * z1 ^ 2) + z1 * Complex.exp (Complex.I * z2 ^ 2)) +
       ((2 * (Real.sqrt Real.pi : ℂ) * e34 * (β' : ℂ)) / realComplexSqrt (αf x₀)) *
         (Complex.exp (Complex.I * z1 ^ 2) - Complex.exp (Complex.I * z2 ^ 2))) x₀ := by
  let e34 := Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ))
  have hs_ne : realComplexSqrt (αf x₀) ≠ 0 := realComplexSqrt_ne_zero hα
  have hden := (((hasDerivAt_realComplexSqrt hα).scomp x₀ hα_der).congr_deriv
    (by rw [Complex.real_smul])).const_mul (2 : ℂ)
  have harg (s : ℝ) : HasDerivAt
      (fun x ↦ ((αf x * Dy + s * (2 * Real.pi * βf x) : ℝ) : ℂ) /
        (2 * realComplexSqrt (αf x)) * e34)
      ((((α' * Dy + s * (2 * Real.pi * β') : ℝ) : ℂ) * (2 * realComplexSqrt (αf x₀)) -
          ((αf x₀ * Dy + s * (2 * Real.pi * βf x₀) : ℝ) : ℂ) *
            (2 * ((α' : ℂ) * (1 / (2 * realComplexSqrt (αf x₀)))))) /
        (2 * realComplexSqrt (αf x₀)) ^ 2 * e34) x₀ :=
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x₀
      ((hα_der.mul_const Dy).add ((hβ_der.const_mul (2 * Real.pi)).const_mul s))).div
        hden (mul_ne_zero two_ne_zero hs_ne)).mul_const e34
  have harg1 := harg 1
  rw [← show (fun x ↦ windowArg1 (αf x) (βf x) Dy) = fun x ↦
    ((αf x * Dy + 1 * (2 * Real.pi * βf x) : ℝ) : ℂ) / (2 * realComplexSqrt (αf x)) * e34 from
      funext fun _ ↦ by rw [windowArg1_def]; dsimp only [e34]; simp] at harg1
  have harg2 := harg (-1)
  rw [← show (fun x ↦ windowArg2 (αf x) (βf x) Dy) = fun x ↦
    ((αf x * Dy + (-1) * (2 * Real.pi * βf x) : ℝ) : ℂ) / (2 * realComplexSqrt (αf x)) * e34 from
      funext fun _ ↦ by rw [windowArg2_def, sub_eq_add_neg]; dsimp only [e34]; simp] at harg2
  rw [show (fun x ↦ windowTerm (αf x) (βf x) Dy) =
    (Complex.erf ∘ fun x ↦ windowArg1 (αf x) (βf x) Dy) +
      (Complex.erf ∘ fun x ↦ windowArg2 (αf x) (βf x) Dy) from funext fun _ ↦ windowTerm_def _ _ _]
  refine (((Complex.hasDerivAt_erf _).comp x₀ harg1).add
    ((Complex.hasDerivAt_erf _).comp x₀ harg2)).congr_deriv ?_
  rw [neg_windowArg1_sq, neg_windowArg2_sq, zeta1Param_def, zeta2Param_def]; dsimp only [e34]
  push_cast; field_simp [hs_ne, Complex.ofReal_ne_zero.mpr hα, sqrt_pi_ofReal_ne_zero]
  rw [realComplexSqrt_sq, sqrt_pi_ofReal_sq]; ring

/-- Exact partial derivative `∂w_n / ∂d` for `α ≠ 0`. -/
theorem hasDerivAt_windowTerm_d (design : LensDesign) {lam : ℝ} (hlam : lam ≠ 0)
    (F Dy v : ℝ) {d : ℝ} (hd : d ≠ 0) (φ : ℝ) (hα : alphaParamOfSin design lam F v d φ ≠ 0) :
    HasDerivAt (fun d' : ℝ ↦ windowTerm (alphaParamOfSin design lam F v d' φ)
        (betaParamOfSin lam v φ) Dy) (dWindowTerm_dd_val design lam F Dy v d φ) d := by
  refine (windowTerm_deriv_chain (αf := fun d' ↦ alphaParamOfSin design lam F v d' φ)
    (βf := fun _ ↦ betaParamOfSin lam v φ) hα (hasDerivAt_alphaParamOfSin_d design hlam F v hd φ)
    (hasDerivAt_const d (betaParamOfSin lam v φ)) (Dy := Dy)).congr_deriv ?_
  rw [dWindowTerm_dd_val_def]; dsimp only
  rw [Complex.ofReal_zero, mul_zero, zero_div, zero_mul, add_zero]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hα, Complex.ofReal_ne_zero.mpr hlam,
    Complex.ofReal_ne_zero.mpr hd, sqrt_pi_ofReal_ne_zero]; rw [sqrt_pi_ofReal_sq]; ring

/-- Exact partial derivative `∂w_n / ∂φ` for `α ≠ 0`. -/
theorem hasDerivAt_windowTerm_phi (design : LensDesign) {lam : ℝ} (hlam : lam ≠ 0)
    (F Dy v : ℝ) {d : ℝ} (hd : d ≠ 0) (φ : ℝ) (hα : alphaParamOfSin design lam F v d φ ≠ 0) :
    HasDerivAt (fun φ' : ℝ ↦ windowTerm (alphaParamOfSin design lam F v d φ')
        (betaParamOfSin lam v φ') Dy) (dWindowTerm_dphi_val design lam F Dy v d φ) φ := by
  refine (windowTerm_deriv_chain (αf := fun φ' ↦ alphaParamOfSin design lam F v d φ')
    (βf := fun φ' ↦ betaParamOfSin lam v φ') hα (hasDerivAt_alphaParamOfSin_phi design lam F v d φ)
    (hasDerivAt_betaParamOfSin_phi lam v φ) (Dy := Dy)).congr_deriv ?_
  rw [dWindowTerm_dphi_val_def]; dsimp only; push_cast
  field_simp [realComplexSqrt_ne_zero hα, Complex.ofReal_ne_zero.mpr hα,
    Complex.ofReal_ne_zero.mpr hlam, Complex.ofReal_ne_zero.mpr hd, sqrt_pi_ofReal_ne_zero]
  rw [sqrt_pi_ofReal_sq]; ring

/-! ### 3. Closed-Form Array Response Partial Derivatives (`α ≠ 0`) -/

/-- Closed-form derivative `∂a_n(d, φ) / ∂d` via the three-factor product rule (`α ≠ 0`). -/
def dArrayResponseEntry_dd_val (design : LensDesign) (lam F Dy d φ : ℝ) (n : ℤ) : ℂ :=
  (let v := discreteSinTheta Dy lam n
   let α := alphaParamOfSin design lam F v d φ; let β := betaParamOfSin lam v φ
   dAmplitudeFactor_dd_val design lam F v d φ * phaseFactor α β * windowTerm α β Dy +
     amplitudeFactor α * dPhaseFactor_dd_val design lam F v d φ * windowTerm α β Dy +
     amplitudeFactor α * phaseFactor α β * dWindowTerm_dd_val design lam F Dy v d φ)

/-- Defining formula for `dArrayResponseEntry_dd_val`. -/
theorem dArrayResponseEntry_dd_val_def (design : LensDesign) (lam F Dy d φ : ℝ) (n : ℤ) :
    dArrayResponseEntry_dd_val design lam F Dy d φ n = (let v := discreteSinTheta Dy lam n
      let α := alphaParamOfSin design lam F v d φ; let β := betaParamOfSin lam v φ
      dAmplitudeFactor_dd_val design lam F v d φ * phaseFactor α β * windowTerm α β Dy +
        amplitudeFactor α * dPhaseFactor_dd_val design lam F v d φ * windowTerm α β Dy +
        amplitudeFactor α * phaseFactor α β * dWindowTerm_dd_val design lam F Dy v d φ) := by rfl

/-- Closed-form derivative `∂a_n(d, φ) / ∂φ` via the three-factor product rule (`α ≠ 0`). -/
def dArrayResponseEntry_dphi_val (design : LensDesign) (lam F Dy d φ : ℝ) (n : ℤ) : ℂ :=
  (let v := discreteSinTheta Dy lam n
   let α := alphaParamOfSin design lam F v d φ; let β := betaParamOfSin lam v φ
   dAmplitudeFactor_dphi_val design lam F v d φ * phaseFactor α β * windowTerm α β Dy +
     amplitudeFactor α * dPhaseFactor_dphi_val design lam F v d φ * windowTerm α β Dy +
     amplitudeFactor α * phaseFactor α β * dWindowTerm_dphi_val design lam F Dy v d φ)

/-- Defining formula for `dArrayResponseEntry_dphi_val`. -/
theorem dArrayResponseEntry_dphi_val_def (design : LensDesign) (lam F Dy d φ : ℝ) (n : ℤ) :
    dArrayResponseEntry_dphi_val design lam F Dy d φ n = (let v := discreteSinTheta Dy lam n
      let α := alphaParamOfSin design lam F v d φ; let β := betaParamOfSin lam v φ
      dAmplitudeFactor_dphi_val design lam F v d φ * phaseFactor α β * windowTerm α β Dy +
        amplitudeFactor α * dPhaseFactor_dphi_val design lam F v d φ * windowTerm α β Dy +
        amplitudeFactor α * phaseFactor α β * dWindowTerm_dphi_val design lam F Dy v d φ) := by rfl

/-- Product-rule formula for `∂a_n(d, φ) / ∂d` when `α ≠ 0`. -/
theorem hasDerivAt_arrayResponseEntry_d (design : LensDesign) {lam : ℝ} (hlam : lam ≠ 0)
    (F Dy : ℝ) {d : ℝ} (hd : d ≠ 0) (φ : ℝ) (n : ℤ)
    (hα : alphaParamOfSin design lam F (discreteSinTheta Dy lam n) d φ ≠ 0) :
    HasDerivAt (fun d' : ℝ ↦ arrayResponseEntry design lam F Dy d' φ n)
      (dArrayResponseEntry_dd_val design lam F Dy d φ n) d := by
  let v := discreteSinTheta Dy lam n
  have hcont := (hasDerivAt_alphaParamOfSin_d design hlam F v hd φ).continuousAt
  have hev : (fun d' : ℝ ↦ arrayResponseEntry design lam F Dy d' φ n) =ᶠ[𝓝 d]
      (((fun d' : ℝ ↦ amplitudeFactor (alphaParamOfSin design lam F v d' φ)) *
        fun d' ↦ phaseFactor (alphaParamOfSin design lam F v d' φ) (betaParamOfSin lam v φ)) *
        fun d' ↦ windowTerm (alphaParamOfSin design lam F v d' φ) (betaParamOfSin lam v φ) Dy) := by
    filter_upwards [hcont.preimage_mem_nhds (isOpen_ne.mem_nhds hα)] with d' hd'
    rw [arrayResponseEntry_def, arrayResponseClosedOfSin_def, jaClosed_of_ne_zero hd']; rfl
  refine ((((hasDerivAt_amplitudeFactor_d design hlam F v hd φ hα).mul
    (hasDerivAt_phaseFactor_d design hlam F v hd φ hα)).mul
    (hasDerivAt_windowTerm_d design hlam F Dy v hd φ hα)).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [dArrayResponseEntry_dd_val_def]; dsimp only [v, Pi.mul_apply]; ring

/-- Product-rule formula for `∂a_n(d, φ) / ∂φ` when `α ≠ 0`. -/
theorem hasDerivAt_arrayResponseEntry_phi (design : LensDesign) {lam : ℝ} (hlam : lam ≠ 0)
    (F Dy : ℝ) {d : ℝ} (hd : d ≠ 0) (φ : ℝ) (n : ℤ)
    (hα : alphaParamOfSin design lam F (discreteSinTheta Dy lam n) d φ ≠ 0) :
    HasDerivAt (fun φ' : ℝ ↦ arrayResponseEntry design lam F Dy d φ' n)
      (dArrayResponseEntry_dphi_val design lam F Dy d φ n) φ := by
  let v := discreteSinTheta Dy lam n
  have hcont := (hasDerivAt_alphaParamOfSin_phi design lam F v d φ).continuousAt
  have hev : (fun φ' : ℝ ↦ arrayResponseEntry design lam F Dy d φ' n) =ᶠ[𝓝 φ]
      (((fun φ' : ℝ ↦ amplitudeFactor (alphaParamOfSin design lam F v d φ')) *
        fun φ' ↦ phaseFactor (alphaParamOfSin design lam F v d φ') (betaParamOfSin lam v φ')) *
        fun φ' ↦ windowTerm (alphaParamOfSin design lam F v d φ')
          (betaParamOfSin lam v φ') Dy) := by
    filter_upwards [hcont.preimage_mem_nhds (isOpen_ne.mem_nhds hα)] with φ' hφ'
    rw [arrayResponseEntry_def, arrayResponseClosedOfSin_def, jaClosed_of_ne_zero hφ']; rfl
  refine ((((hasDerivAt_amplitudeFactor_phi design hlam F v hd φ hα).mul
    (hasDerivAt_phaseFactor_phi design hlam F v hd φ hα)).mul
    (hasDerivAt_windowTerm_phi design hlam F Dy v hd φ hα)).congr_of_eventuallyEq hev).congr_deriv
    ?_
  rw [dArrayResponseEntry_dphi_val_def]; dsimp only [v, Pi.mul_apply]; ring

/-- Closed-form partial derivative vector `∂a(d, φ) / ∂d ∈ ℂ^{N_a}` for `α ≠ 0`. -/
def dArrayResponseVec_dd_val (design : LensDesign) (lam F Dy d φ : ℝ) :
    EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)) := WithLp.toLp 2 fun k ↦
  dArrayResponseEntry_dd_val design lam F Dy d φ (centeredAntennaIndex Dy lam k)

/-- Defining formula for `dArrayResponseVec_dd_val`. -/
theorem dArrayResponseVec_dd_val_def (design : LensDesign) (lam F Dy d φ : ℝ) :
    dArrayResponseVec_dd_val design lam F Dy d φ = WithLp.toLp 2 fun k ↦
      dArrayResponseEntry_dd_val design lam F Dy d φ (centeredAntennaIndex Dy lam k) := by rfl

/-- Entrywise evaluation of `dArrayResponseVec_dd_val`. -/
@[simp, grind =] theorem dArrayResponseVec_dd_val_apply (design : LensDesign) (lam F Dy d φ : ℝ)
    (k : Fin (discreteNumAntennas Dy lam)) : dArrayResponseVec_dd_val design lam F Dy d φ k =
      dArrayResponseEntry_dd_val design lam F Dy d φ (centeredAntennaIndex Dy lam k) := by rfl

/-- Closed-form partial derivative vector `∂a(d, φ) / ∂φ ∈ ℂ^{N_a}` for `α ≠ 0`. -/
def dArrayResponseVec_dphi_val (design : LensDesign) (lam F Dy d φ : ℝ) :
    EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)) := WithLp.toLp 2 fun k ↦
  dArrayResponseEntry_dphi_val design lam F Dy d φ (centeredAntennaIndex Dy lam k)

/-- Defining formula for `dArrayResponseVec_dphi_val`. -/
theorem dArrayResponseVec_dphi_val_def (design : LensDesign) (lam F Dy d φ : ℝ) :
    dArrayResponseVec_dphi_val design lam F Dy d φ = WithLp.toLp 2 fun k ↦
      dArrayResponseEntry_dphi_val design lam F Dy d φ (centeredAntennaIndex Dy lam k) := by rfl

/-- Entrywise evaluation of `dArrayResponseVec_dphi_val`. -/
@[simp, grind =] theorem dArrayResponseVec_dphi_val_apply (design : LensDesign) (lam F Dy d φ : ℝ)
    (k : Fin (discreteNumAntennas Dy lam)) : dArrayResponseVec_dphi_val design lam F Dy d φ k =
      dArrayResponseEntry_dphi_val design lam F Dy d φ (centeredAntennaIndex Dy lam k) := by rfl

/-- Partial derivative `∂a(d, φ) / ∂d` of `arrayResponseVec` when `α ≠ 0` at every element. -/
theorem hasDerivAt_arrayResponseVec_d (design : LensDesign) {lam : ℝ} (hlam : lam ≠ 0)
    (F Dy : ℝ) {d : ℝ} (hd : d ≠ 0) (φ : ℝ) (hα : ∀ k : Fin (discreteNumAntennas Dy lam),
      alphaParamOfSin design lam F (discreteSinTheta Dy lam (centeredAntennaIndex Dy lam k))
        d φ ≠ 0) :
    HasDerivAt (fun d' : ℝ ↦ arrayResponseVec design lam F Dy d' φ)
      (dArrayResponseVec_dd_val design lam F Dy d φ) d :=
  hasDerivAt_euclideanSpace_of_coord fun k ↦ by
    simpa only [arrayResponseVec_apply, dArrayResponseVec_dd_val_apply] using
      hasDerivAt_arrayResponseEntry_d design hlam F Dy hd φ (centeredAntennaIndex Dy lam k) (hα k)

/-- Partial derivative `∂a(d, φ) / ∂φ` of `arrayResponseVec` when `α ≠ 0` at every element. -/
theorem hasDerivAt_arrayResponseVec_phi (design : LensDesign) {lam : ℝ} (hlam : lam ≠ 0)
    (F Dy : ℝ) {d : ℝ} (hd : d ≠ 0) (φ : ℝ) (hα : ∀ k : Fin (discreteNumAntennas Dy lam),
      alphaParamOfSin design lam F (discreteSinTheta Dy lam (centeredAntennaIndex Dy lam k))
        d φ ≠ 0) :
    HasDerivAt (fun φ' : ℝ ↦ arrayResponseVec design lam F Dy d φ')
      (dArrayResponseVec_dphi_val design lam F Dy d φ) φ :=
  hasDerivAt_euclideanSpace_of_coord fun k ↦ by
    simpa only [arrayResponseVec_apply, dArrayResponseVec_dphi_val_apply] using
      hasDerivAt_arrayResponseEntry_phi design hlam F Dy hd φ (centeredAntennaIndex Dy lam k) (hα k)

/-! ### 4. Universal Integral-Form First- and Second-Order Partial Derivatives -/

private lemma ne_zero_of_mem_closedBall_half_abs {d d' : ℝ} (hd : d ≠ 0)
    (hd' : d' ∈ Metric.closedBall d (|d| / 2)) : d' ≠ 0 := by
  intro h0; rw [Metric.mem_closedBall, h0, dist_zero_left, Real.norm_eq_abs] at hd'
  linarith [abs_pos.mpr hd]

private lemma continuousOn_div_lam_pow {lam d : ℝ} (hlam : lam ≠ 0) (hd : d ≠ 0) (c : ℝ) (m : ℕ) :
    ContinuousOn (fun x : ℝ ↦ c / (lam * x ^ m)) (Metric.closedBall d (|d| / 2)) :=
  continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow m))
    fun _ hx ↦ mul_ne_zero hlam (pow_ne_zero m (ne_zero_of_mem_closedBall_half_abs hd hx))

private lemma hasDerivAt_div_lam_pow {lam x : ℝ} (hx : x ≠ 0) (c : ℝ) (m : ℕ) :
    HasDerivAt (fun x' : ℝ ↦ c / (lam * x' ^ m)) (-((m : ℝ) * c) / (lam * x ^ (m + 1))) x := by
  rw [show (fun x' : ℝ ↦ c / (lam * x' ^ m)) = fun x' : ℝ ↦ (c / lam) * (x' ^ m)⁻¹ from
    funext fun _ ↦ by ring]
  refine (((hasDerivAt_pow m x).inv (pow_ne_zero m hx)).const_mul (c / lam)).congr_deriv ?_
  cases m with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    rw [show (x ^ (k + 1)) ^ 2 = x ^ (k + 2) * x ^ k by rw [← pow_mul, ← pow_add]; congr 1; omega,
      neg_div, mul_div_mul_right _ _ (pow_ne_zero k hx), ← neg_div, div_mul_div_comm]
    push_cast; ring

private lemma hasDerivAt_exp_phase_integral (Dy x₀ δ : ℝ) (hδ : 0 < δ)
    (A A' : ℝ → ℝ → ℂ) (α α' β β' : ℝ → ℝ)
    (hA_c : ContinuousOn (fun p : ℝ × ℝ ↦ A p.1 p.2)
      (Metric.closedBall x₀ δ ×ˢ Set.uIcc (-Dy / 2) (Dy / 2)))
    (hA'_c : ContinuousOn (fun p : ℝ × ℝ ↦ A' p.1 p.2)
      (Metric.closedBall x₀ δ ×ˢ Set.uIcc (-Dy / 2) (Dy / 2)))
    (hα' : ContinuousOn α' (Metric.closedBall x₀ δ))
    (hβ' : ContinuousOn β' (Metric.closedBall x₀ δ))
    (hA : ∀ y, ∀ x ∈ Metric.closedBall x₀ δ, HasDerivAt (fun x' ↦ A x' y) (A' x y) x)
    (hα : ∀ x ∈ Metric.closedBall x₀ δ, HasDerivAt α (α' x) x)
    (hβ : ∀ x ∈ Metric.closedBall x₀ δ, HasDerivAt β (β' x) x) :
    HasDerivAt (fun x : ℝ ↦ ∫ y in (-Dy / 2)..(Dy / 2),
      A x y * Complex.exp (Complex.I * ((α x * y ^ 2 - 2 * Real.pi * β x * y : ℝ) : ℂ)))
      (∫ y in (-Dy / 2)..(Dy / 2),
        (A' x₀ y + Complex.I * ((α' x₀ * y ^ 2 - 2 * Real.pi * β' x₀ * y : ℝ) : ℂ) * A x₀ y) *
          Complex.exp (Complex.I * ((α x₀ * y ^ 2 - 2 * Real.pi * β x₀ * y : ℝ) : ℂ))) x₀ := by
  let B : Set ℝ := Metric.closedBall x₀ δ; let S : Set (ℝ × ℝ) := B ×ˢ Set.uIcc (-Dy / 2) (Dy / 2)
  have lift : ∀ {g : ℝ → ℝ}, ContinuousOn g B → ContinuousOn (fun p : ℝ × ℝ ↦ g p.1) S :=
    fun hg ↦ hg.comp continuousOn_fst fun _ hp ↦ hp.1
  let Φ : ℝ → ℝ → ℝ := fun x y ↦ α x * y ^ 2 - 2 * Real.pi * β x * y
  let Φ' : ℝ → ℝ → ℝ := fun x y ↦ α' x * y ^ 2 - 2 * Real.pi * β' x * y
  let F : ℝ → ℝ → ℂ := fun x y ↦ A x y * Complex.exp (Complex.I * (Φ x y : ℂ))
  let F' : ℝ → ℝ → ℂ := fun x y ↦
    (A' x y + Complex.I * (Φ' x y : ℂ) * A x y) * Complex.exp (Complex.I * (Φ x y : ℂ))
  have hΦ_c : ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 p.2) S :=
    ((lift fun x hx ↦ (hα x hx).continuousAt.continuousWithinAt).mul
      (continuous_snd.pow 2).continuousOn).sub ((continuousOn_const.mul
        (lift fun x hx ↦ (hβ x hx).continuousAt.continuousWithinAt)).mul
          continuous_snd.continuousOn)
  have hΦ'_c : ContinuousOn (fun p : ℝ × ℝ ↦ Φ' p.1 p.2) S :=
    ((lift hα').mul (continuous_snd.pow 2).continuousOn).sub
      ((continuousOn_const.mul (lift hβ')).mul continuous_snd.continuousOn)
  have hexp_c : ContinuousOn (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (Φ p.1 p.2 : ℂ))) S :=
    Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hΦ_c))
  have hF_c : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) S := hA_c.mul hexp_c
  have hF'_c : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2) S :=
    (hA'_c.add ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hΦ'_c)).mul
      hA_c)).mul hexp_c
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x₀ δ).prod isCompact_uIcc).exists_bound_of_continuousOn
    hF'_c
  have hmem : B ∈ 𝓝 x₀ := Metric.closedBall_mem_nhds x₀ hδ
  have hF_meas : ∀ᶠ x in 𝓝 x₀,
      AEStronglyMeasurable (F x) (volume.restrict (Ι (-Dy / 2) (Dy / 2))) := by
    filter_upwards [hmem] with x hx
    exact ((hF_c.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hy ↦ ⟨hx, hy⟩)).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have hF_int : IntervalIntegrable (F x₀) volume (-Dy / 2) (Dy / 2) :=
    (hF_c.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hy ↦ ⟨Metric.mem_closedBall_self hδ.le, hy⟩)).intervalIntegrable
  have hF'_meas : AEStronglyMeasurable (F' x₀) (volume.restrict (Ι (-Dy / 2) (Dy / 2))) :=
    ((hF'_c.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hy ↦ ⟨Metric.mem_closedBall_self hδ.le, hy⟩)).mono
        Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have hbound : ∀ᵐ y ∂volume, y ∈ Ι (-Dy / 2) (Dy / 2) → ∀ x ∈ B, ‖F' x y‖ ≤ C :=
    ae_of_all _ fun y hy x hx ↦ hC (x, y) ⟨hx, Set.uIoc_subset_uIcc hy⟩
  have hdiff : ∀ᵐ y ∂volume, y ∈ Ι (-Dy / 2) (Dy / 2) → ∀ x ∈ B,
      HasDerivAt (fun x' ↦ F x' y) (F' x y) x := by
    refine ae_of_all _ fun y _ x hx ↦ ?_
    have hΦd : HasDerivAt (fun x' ↦ Φ x' y) (Φ' x y) x :=
      ((hα x hx).mul_const (y ^ 2)).sub (((hβ x hx).const_mul (2 * Real.pi)).mul_const y)
    exact ((hA y x hx).mul (hasDerivAt_I_mul_ofReal hΦd).cexp).congr_deriv
      (by dsimp only [F']; ring)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hmem
    hF_meas hF_int hF'_meas hbound intervalIntegrable_const hdiff).2

private lemma hasDerivAt_entry_integral_d (design : LensDesign) {lam : ℝ} (hlam : lam ≠ 0)
    (F Dy : ℝ) {d : ℝ} (hd : d ≠ 0) (φ : ℝ) (n : ℤ) (A A' : ℝ → ℝ → ℂ)
    (hA_c : ContinuousOn (fun p : ℝ × ℝ ↦ A p.1 p.2)
      (Metric.closedBall d (|d| / 2) ×ˢ Set.uIcc (-Dy / 2) (Dy / 2)))
    (hA'_c : ContinuousOn (fun p : ℝ × ℝ ↦ A' p.1 p.2)
      (Metric.closedBall d (|d| / 2) ×ˢ Set.uIcc (-Dy / 2) (Dy / 2)))
    (hA : ∀ y, ∀ x ∈ Metric.closedBall d (|d| / 2), HasDerivAt (fun x' ↦ A x' y) (A' x y) x) :
    HasDerivAt (fun d' : ℝ ↦ ∫ y in (-Dy / 2)..(Dy / 2), A d' y * Complex.exp (Complex.I *
      ((alphaParamOfSin design lam F (discreteSinTheta Dy lam n) d' φ * y ^ 2 -
        2 * Real.pi * betaParamOfSin lam (discreteSinTheta Dy lam n) φ * y : ℝ) : ℂ)))
      (∫ y in (-Dy / 2)..(Dy / 2), (A' d y + Complex.I *
        ((Real.pi * Real.cos φ ^ 2 / (lam * d ^ 2) * y ^ 2 : ℝ) : ℂ) * A d y) * Complex.exp
          (Complex.I * ((alphaParamOfSin design lam F (discreteSinTheta Dy lam n) d φ * y ^ 2 -
            2 * Real.pi * betaParamOfSin lam (discreteSinTheta Dy lam n) φ * y : ℝ) : ℂ))) d := by
  let v := discreteSinTheta Dy lam n
  refine (hasDerivAt_exp_phase_integral Dy d (|d| / 2) (half_pos (abs_pos.mpr hd)) A A'
    (fun d' ↦ alphaParamOfSin design lam F v d' φ)
    (fun d' ↦ Real.pi * Real.cos φ ^ 2 / (lam * d' ^ 2)) (fun _ ↦ betaParamOfSin lam v φ)
    (fun _ ↦ 0) hA_c hA'_c (continuousOn_div_lam_pow hlam hd (Real.pi * Real.cos φ ^ 2) 2)
    continuousOn_const hA (fun x hx ↦ hasDerivAt_alphaParamOfSin_d design hlam F v
      (ne_zero_of_mem_closedBall_half_abs hd hx) φ)
    (fun x _ ↦ hasDerivAt_const x _)).congr_deriv ?_
  refine intervalIntegral.integral_congr fun _ _ ↦ ?_; dsimp only [v]; push_cast; ring

private lemma hasDerivAt_entry_integral_phi (design : LensDesign) (lam F Dy d φ : ℝ) (n : ℤ)
    (A A' : ℝ → ℝ → ℂ) (hA_c : Continuous (fun p : ℝ × ℝ ↦ A p.1 p.2))
    (hA'_c : Continuous (fun p : ℝ × ℝ ↦ A' p.1 p.2))
    (hA : ∀ y x, HasDerivAt (fun x' ↦ A x' y) (A' x y) x) :
    HasDerivAt (fun φ' : ℝ ↦ ∫ y in (-Dy / 2)..(Dy / 2), A φ' y * Complex.exp (Complex.I *
      ((alphaParamOfSin design lam F (discreteSinTheta Dy lam n) d φ' * y ^ 2 -
        2 * Real.pi * betaParamOfSin lam (discreteSinTheta Dy lam n) φ' * y : ℝ) : ℂ)))
      (∫ y in (-Dy / 2)..(Dy / 2), (A' φ y + Complex.I * ((Real.pi * Real.sin (2 * φ) / (lam * d) *
        y ^ 2 + 2 * Real.pi * Real.cos φ / lam * y : ℝ) : ℂ) * A φ y) * Complex.exp (Complex.I *
          ((alphaParamOfSin design lam F (discreteSinTheta Dy lam n) d φ * y ^ 2 -
            2 * Real.pi * betaParamOfSin lam (discreteSinTheta Dy lam n) φ * y : ℝ) : ℂ))) φ := by
  let v := discreteSinTheta Dy lam n
  refine (hasDerivAt_exp_phase_integral Dy φ 1 zero_lt_one A A'
    (fun φ' ↦ alphaParamOfSin design lam F v d φ')
    (fun φ' ↦ Real.pi * Real.sin (2 * φ') / (lam * d))
    (fun φ' ↦ betaParamOfSin lam v φ') (fun φ' ↦ -Real.cos φ' / lam)
    hA_c.continuousOn hA'_c.continuousOn
    (by fun_prop : Continuous (fun φ' ↦ Real.pi * Real.sin (2 * φ') / (lam * d))).continuousOn
    (by fun_prop : Continuous (fun φ' ↦ -Real.cos φ' / lam)).continuousOn
    (fun y x _ ↦ hA y x) (fun x _ ↦ hasDerivAt_alphaParamOfSin_phi design lam F v d x)
    (fun x _ ↦ hasDerivAt_betaParamOfSin_phi lam v x)).congr_deriv ?_
  refine intervalIntegral.integral_congr fun _ _ ↦ ?_; dsimp only [v]; push_cast; ring

/-- Universal integral-form first partial derivative `∂a_n(d, φ) / ∂d`. -/
def arrayResponseFirstDerivEntryD (design : LensDesign) (lam F Dy d φ : ℝ) (n : ℤ) : ℂ :=
  ∫ y in (-Dy / 2)..(Dy / 2), Complex.I * ((Real.pi * Real.cos φ ^ 2 / (lam * d ^ 2) * y ^ 2 : ℝ) :
    ℂ) * Complex.exp (Complex.I * ((alphaParamOfSin design lam F (discreteSinTheta Dy lam n) d φ *
      y ^ 2 - 2 * Real.pi * betaParamOfSin lam (discreteSinTheta Dy lam n) φ * y : ℝ) : ℂ))

/-- Defining formula for `arrayResponseFirstDerivEntryD`. -/
theorem arrayResponseFirstDerivEntryD_def (design : LensDesign) (lam F Dy d φ : ℝ) (n : ℤ) :
    arrayResponseFirstDerivEntryD design lam F Dy d φ n = ∫ y in (-Dy / 2)..(Dy / 2),
      Complex.I * ((Real.pi * Real.cos φ ^ 2 / (lam * d ^ 2) * y ^ 2 : ℝ) : ℂ) * Complex.exp
        (Complex.I * ((alphaParamOfSin design lam F (discreteSinTheta Dy lam n) d φ * y ^ 2 -
          2 * Real.pi * betaParamOfSin lam (discreteSinTheta Dy lam n) φ * y : ℝ) : ℂ)) := by rfl

/-- Universal integral-form first partial derivative `∂a_n(d, φ) / ∂φ`. -/
def arrayResponseFirstDerivEntryPhi (design : LensDesign) (lam F Dy d φ : ℝ) (n : ℤ) : ℂ :=
  ∫ y in (-Dy / 2)..(Dy / 2), Complex.I * ((Real.pi * Real.sin (2 * φ) / (lam * d) * y ^ 2 +
    2 * Real.pi * Real.cos φ / lam * y : ℝ) : ℂ) * Complex.exp (Complex.I *
      ((alphaParamOfSin design lam F (discreteSinTheta Dy lam n) d φ * y ^ 2 -
        2 * Real.pi * betaParamOfSin lam (discreteSinTheta Dy lam n) φ * y : ℝ) : ℂ))

/-- Defining formula for `arrayResponseFirstDerivEntryPhi`. -/
theorem arrayResponseFirstDerivEntryPhi_def (design : LensDesign) (lam F Dy d φ : ℝ) (n : ℤ) :
    arrayResponseFirstDerivEntryPhi design lam F Dy d φ n = ∫ y in (-Dy / 2)..(Dy / 2),
      Complex.I * ((Real.pi * Real.sin (2 * φ) / (lam * d) * y ^ 2 +
        2 * Real.pi * Real.cos φ / lam * y : ℝ) : ℂ) * Complex.exp
          (Complex.I * ((alphaParamOfSin design lam F (discreteSinTheta Dy lam n) d φ * y ^ 2 -
            2 * Real.pi * betaParamOfSin lam (discreteSinTheta Dy lam n) φ * y : ℝ) : ℂ)) := by rfl

/-- Universal integral-form first partial derivative vector `∂a(d, φ) / ∂d ∈ ℂ^{N_a}`. -/
def arrayResponseFirstDerivVecD (design : LensDesign) (lam F Dy d φ : ℝ) :
    EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)) := WithLp.toLp 2 fun k ↦
  arrayResponseFirstDerivEntryD design lam F Dy d φ (centeredAntennaIndex Dy lam k)

/-- Defining formula for `arrayResponseFirstDerivVecD`. -/
theorem arrayResponseFirstDerivVecD_def (design : LensDesign) (lam F Dy d φ : ℝ) :
    arrayResponseFirstDerivVecD design lam F Dy d φ = WithLp.toLp 2 fun k ↦
      arrayResponseFirstDerivEntryD design lam F Dy d φ (centeredAntennaIndex Dy lam k) := by rfl

/-- Entrywise evaluation of `arrayResponseFirstDerivVecD`. -/
@[simp, grind =] theorem arrayResponseFirstDerivVecD_apply (design : LensDesign) (lam F Dy d φ : ℝ)
    (k : Fin (discreteNumAntennas Dy lam)) : arrayResponseFirstDerivVecD design lam F Dy d φ k =
      arrayResponseFirstDerivEntryD design lam F Dy d φ (centeredAntennaIndex Dy lam k) := by rfl

/-- Universal integral-form first partial derivative vector `∂a(d, φ) / ∂φ ∈ ℂ^{N_a}`. -/
def arrayResponseFirstDerivVecPhi (design : LensDesign) (lam F Dy d φ : ℝ) :
    EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)) := WithLp.toLp 2 fun k ↦
  arrayResponseFirstDerivEntryPhi design lam F Dy d φ (centeredAntennaIndex Dy lam k)

/-- Defining formula for `arrayResponseFirstDerivVecPhi`. -/
theorem arrayResponseFirstDerivVecPhi_def (design : LensDesign) (lam F Dy d φ : ℝ) :
    arrayResponseFirstDerivVecPhi design lam F Dy d φ = WithLp.toLp 2 fun k ↦
      arrayResponseFirstDerivEntryPhi design lam F Dy d φ (centeredAntennaIndex Dy lam k) := by rfl

/-- Entrywise evaluation of `arrayResponseFirstDerivVecPhi`. -/
@[simp, grind =] theorem arrayResponseFirstDerivVecPhi_apply (design : LensDesign)
    (lam F Dy d φ : ℝ) (k : Fin (discreteNumAntennas Dy lam)) :
    arrayResponseFirstDerivVecPhi design lam F Dy d φ k =
      arrayResponseFirstDerivEntryPhi design lam F Dy d φ (centeredAntennaIndex Dy lam k) := by rfl

/-- Universal integral-form second partial derivative `∂²a_n(d, φ) / ∂d²`. -/
def arrayResponseSecondDerivEntryDD (design : LensDesign) (lam F Dy d φ : ℝ) (n : ℤ) : ℂ :=
  ∫ y in (-Dy / 2)..(Dy / 2), (Complex.I * ((-2 * Real.pi * Real.cos φ ^ 2 / (lam * d ^ 3) *
    y ^ 2 : ℝ) : ℂ) - (((Real.pi * Real.cos φ ^ 2 / (lam * d ^ 2) * y ^ 2) ^ 2 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((alphaParamOfSin design lam F (discreteSinTheta Dy lam n) d φ *
        y ^ 2 - 2 * Real.pi * betaParamOfSin lam (discreteSinTheta Dy lam n) φ * y : ℝ) : ℂ))

/-- Defining formula for `arrayResponseSecondDerivEntryDD`. -/
theorem arrayResponseSecondDerivEntryDD_def (design : LensDesign) (lam F Dy d φ : ℝ) (n : ℤ) :
    arrayResponseSecondDerivEntryDD design lam F Dy d φ n = ∫ y in (-Dy / 2)..(Dy / 2),
      (Complex.I * ((-2 * Real.pi * Real.cos φ ^ 2 / (lam * d ^ 3) * y ^ 2 : ℝ) : ℂ) -
        (((Real.pi * Real.cos φ ^ 2 / (lam * d ^ 2) * y ^ 2) ^ 2 : ℝ) : ℂ)) * Complex.exp
          (Complex.I * ((alphaParamOfSin design lam F (discreteSinTheta Dy lam n) d φ * y ^ 2 -
            2 * Real.pi * betaParamOfSin lam (discreteSinTheta Dy lam n) φ * y : ℝ) : ℂ)) := by rfl

/-- Universal integral-form mixed second partial derivative `∂²a_n(d, φ) / (∂φ ∂d)`. -/
def arrayResponseSecondDerivEntryDPhi (design : LensDesign) (lam F Dy d φ : ℝ) (n : ℤ) : ℂ :=
  ∫ y in (-Dy / 2)..(Dy / 2), (Complex.I * ((-Real.pi * Real.sin (2 * φ) / (lam * d ^ 2) * y ^ 2 :
    ℝ) : ℂ) - (((Real.pi * Real.cos φ ^ 2 / (lam * d ^ 2) * y ^ 2) * (Real.pi * Real.sin (2 * φ) /
      (lam * d) * y ^ 2 + 2 * Real.pi * Real.cos φ / lam * y) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((alphaParamOfSin design lam F (discreteSinTheta Dy lam n) d φ *
        y ^ 2 - 2 * Real.pi * betaParamOfSin lam (discreteSinTheta Dy lam n) φ * y : ℝ) : ℂ))

/-- Defining formula for `arrayResponseSecondDerivEntryDPhi`. -/
theorem arrayResponseSecondDerivEntryDPhi_def (design : LensDesign) (lam F Dy d φ : ℝ) (n : ℤ) :
    arrayResponseSecondDerivEntryDPhi design lam F Dy d φ n = ∫ y in (-Dy / 2)..(Dy / 2),
      (Complex.I * ((-Real.pi * Real.sin (2 * φ) / (lam * d ^ 2) * y ^ 2 : ℝ) : ℂ) -
        (((Real.pi * Real.cos φ ^ 2 / (lam * d ^ 2) * y ^ 2) * (Real.pi * Real.sin (2 * φ) /
          (lam * d) * y ^ 2 + 2 * Real.pi * Real.cos φ / lam * y) : ℝ) : ℂ)) * Complex.exp
            (Complex.I * ((alphaParamOfSin design lam F (discreteSinTheta Dy lam n) d φ * y ^ 2 -
              2 * Real.pi * betaParamOfSin lam (discreteSinTheta Dy lam n) φ * y : ℝ) : ℂ)) := by
  rfl

/-- Universal integral-form mixed second partial derivative `∂²a_n(d, φ) / (∂d ∂φ)`. -/
def arrayResponseSecondDerivEntryPhiD (design : LensDesign) (lam F Dy d φ : ℝ) (n : ℤ) : ℂ :=
  ∫ y in (-Dy / 2)..(Dy / 2), (Complex.I * ((-Real.pi * Real.sin (2 * φ) / (lam * d ^ 2) * y ^ 2 :
    ℝ) : ℂ) - (((Real.pi * Real.sin (2 * φ) / (lam * d) * y ^ 2 + 2 * Real.pi * Real.cos φ / lam *
      y) * (Real.pi * Real.cos φ ^ 2 / (lam * d ^ 2) * y ^ 2) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((alphaParamOfSin design lam F (discreteSinTheta Dy lam n) d φ *
        y ^ 2 - 2 * Real.pi * betaParamOfSin lam (discreteSinTheta Dy lam n) φ * y : ℝ) : ℂ))

/-- Defining formula for `arrayResponseSecondDerivEntryPhiD`. -/
theorem arrayResponseSecondDerivEntryPhiD_def (design : LensDesign) (lam F Dy d φ : ℝ) (n : ℤ) :
    arrayResponseSecondDerivEntryPhiD design lam F Dy d φ n = ∫ y in (-Dy / 2)..(Dy / 2),
      (Complex.I * ((-Real.pi * Real.sin (2 * φ) / (lam * d ^ 2) * y ^ 2 : ℝ) : ℂ) -
        (((Real.pi * Real.sin (2 * φ) / (lam * d) * y ^ 2 + 2 * Real.pi * Real.cos φ / lam * y) *
          (Real.pi * Real.cos φ ^ 2 / (lam * d ^ 2) * y ^ 2) : ℝ) : ℂ)) * Complex.exp
            (Complex.I * ((alphaParamOfSin design lam F (discreteSinTheta Dy lam n) d φ * y ^ 2 -
              2 * Real.pi * betaParamOfSin lam (discreteSinTheta Dy lam n) φ * y : ℝ) : ℂ)) := by
  rfl

/-- Universal integral-form second partial derivative `∂²a_n(d, φ) / ∂φ²`. -/
def arrayResponseSecondDerivEntryPhiPhi (design : LensDesign) (lam F Dy d φ : ℝ) (n : ℤ) : ℂ :=
  ∫ y in (-Dy / 2)..(Dy / 2), (Complex.I * ((2 * Real.pi * Real.cos (2 * φ) / (lam * d) * y ^ 2 -
    2 * Real.pi * Real.sin φ / lam * y : ℝ) : ℂ) - (((Real.pi * Real.sin (2 * φ) / (lam * d) *
      y ^ 2 + 2 * Real.pi * Real.cos φ / lam * y) ^ 2 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((alphaParamOfSin design lam F (discreteSinTheta Dy lam n) d φ *
        y ^ 2 - 2 * Real.pi * betaParamOfSin lam (discreteSinTheta Dy lam n) φ * y : ℝ) : ℂ))

/-- Defining formula for `arrayResponseSecondDerivEntryPhiPhi`. -/
theorem arrayResponseSecondDerivEntryPhiPhi_def (design : LensDesign) (lam F Dy d φ : ℝ) (n : ℤ) :
    arrayResponseSecondDerivEntryPhiPhi design lam F Dy d φ n = ∫ y in (-Dy / 2)..(Dy / 2),
      (Complex.I * ((2 * Real.pi * Real.cos (2 * φ) / (lam * d) * y ^ 2 -
        2 * Real.pi * Real.sin φ / lam * y : ℝ) : ℂ) - (((Real.pi * Real.sin (2 * φ) / (lam * d) *
          y ^ 2 + 2 * Real.pi * Real.cos φ / lam * y) ^ 2 : ℝ) : ℂ)) * Complex.exp
            (Complex.I * ((alphaParamOfSin design lam F (discreteSinTheta Dy lam n) d φ * y ^ 2 -
              2 * Real.pi * betaParamOfSin lam (discreteSinTheta Dy lam n) φ * y : ℝ) : ℂ)) := by
  rfl

/-- Universal integral-form second partial derivative vector `∂²a(d, φ) / ∂d² ∈ ℂ^{N_a}`. -/
def arrayResponseSecondDerivVecDD (design : LensDesign) (lam F Dy d φ : ℝ) :
    EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)) := WithLp.toLp 2 fun k ↦
  arrayResponseSecondDerivEntryDD design lam F Dy d φ (centeredAntennaIndex Dy lam k)

/-- Defining formula for `arrayResponseSecondDerivVecDD`. -/
theorem arrayResponseSecondDerivVecDD_def (design : LensDesign) (lam F Dy d φ : ℝ) :
    arrayResponseSecondDerivVecDD design lam F Dy d φ = WithLp.toLp 2 fun k ↦
      arrayResponseSecondDerivEntryDD design lam F Dy d φ (centeredAntennaIndex Dy lam k) := by rfl

/-- Entrywise evaluation of `arrayResponseSecondDerivVecDD`. -/
@[simp, grind =] theorem arrayResponseSecondDerivVecDD_apply (design : LensDesign)
    (lam F Dy d φ : ℝ) (k : Fin (discreteNumAntennas Dy lam)) :
    arrayResponseSecondDerivVecDD design lam F Dy d φ k =
      arrayResponseSecondDerivEntryDD design lam F Dy d φ (centeredAntennaIndex Dy lam k) := by rfl

/-- Universal integral-form mixed second partial derivative vector `∂²a(d, φ) / (∂φ ∂d)`. -/
def arrayResponseSecondDerivVecDPhi (design : LensDesign) (lam F Dy d φ : ℝ) :
    EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)) := WithLp.toLp 2 fun k ↦
  arrayResponseSecondDerivEntryDPhi design lam F Dy d φ (centeredAntennaIndex Dy lam k)

/-- Defining formula for `arrayResponseSecondDerivVecDPhi`. -/
theorem arrayResponseSecondDerivVecDPhi_def (design : LensDesign) (lam F Dy d φ : ℝ) :
    arrayResponseSecondDerivVecDPhi design lam F Dy d φ = WithLp.toLp 2 fun k ↦
      arrayResponseSecondDerivEntryDPhi design lam F Dy d φ
        (centeredAntennaIndex Dy lam k) := by rfl

/-- Entrywise evaluation of `arrayResponseSecondDerivVecDPhi`. -/
@[simp, grind =] theorem arrayResponseSecondDerivVecDPhi_apply (design : LensDesign)
    (lam F Dy d φ : ℝ) (k : Fin (discreteNumAntennas Dy lam)) :
    arrayResponseSecondDerivVecDPhi design lam F Dy d φ k =
      arrayResponseSecondDerivEntryDPhi design lam F Dy d φ
        (centeredAntennaIndex Dy lam k) := by rfl

/-- Universal integral-form mixed second partial derivative vector `∂²a(d, φ) / (∂d ∂φ)`. -/
def arrayResponseSecondDerivVecPhiD (design : LensDesign) (lam F Dy d φ : ℝ) :
    EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)) := WithLp.toLp 2 fun k ↦
  arrayResponseSecondDerivEntryPhiD design lam F Dy d φ (centeredAntennaIndex Dy lam k)

/-- Defining formula for `arrayResponseSecondDerivVecPhiD`. -/
theorem arrayResponseSecondDerivVecPhiD_def (design : LensDesign) (lam F Dy d φ : ℝ) :
    arrayResponseSecondDerivVecPhiD design lam F Dy d φ = WithLp.toLp 2 fun k ↦
      arrayResponseSecondDerivEntryPhiD design lam F Dy d φ
        (centeredAntennaIndex Dy lam k) := by rfl

/-- Entrywise evaluation of `arrayResponseSecondDerivVecPhiD`. -/
@[simp, grind =] theorem arrayResponseSecondDerivVecPhiD_apply (design : LensDesign)
    (lam F Dy d φ : ℝ) (k : Fin (discreteNumAntennas Dy lam)) :
    arrayResponseSecondDerivVecPhiD design lam F Dy d φ k =
      arrayResponseSecondDerivEntryPhiD design lam F Dy d φ
        (centeredAntennaIndex Dy lam k) := by rfl

/-- Universal integral-form second partial derivative vector `∂²a(d, φ) / ∂φ² ∈ ℂ^{N_a}`. -/
def arrayResponseSecondDerivVecPhiPhi (design : LensDesign) (lam F Dy d φ : ℝ) :
    EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)) := WithLp.toLp 2 fun k ↦
  arrayResponseSecondDerivEntryPhiPhi design lam F Dy d φ (centeredAntennaIndex Dy lam k)

/-- Defining formula for `arrayResponseSecondDerivVecPhiPhi`. -/
theorem arrayResponseSecondDerivVecPhiPhi_def (design : LensDesign) (lam F Dy d φ : ℝ) :
    arrayResponseSecondDerivVecPhiPhi design lam F Dy d φ = WithLp.toLp 2 fun k ↦
      arrayResponseSecondDerivEntryPhiPhi design lam F Dy d φ
        (centeredAntennaIndex Dy lam k) := by rfl

/-- Entrywise evaluation of `arrayResponseSecondDerivVecPhiPhi`. -/
@[simp, grind =] theorem arrayResponseSecondDerivVecPhiPhi_apply (design : LensDesign)
    (lam F Dy d φ : ℝ) (k : Fin (discreteNumAntennas Dy lam)) :
    arrayResponseSecondDerivVecPhiPhi design lam F Dy d φ k =
      arrayResponseSecondDerivEntryPhiPhi design lam F Dy d φ
        (centeredAntennaIndex Dy lam k) := by rfl

/-- Universal `d`-partial derivative of `arrayResponseEntry` for all `lam ≠ 0`, `d ≠ 0`. -/
theorem hasDerivAt_arrayResponseEntry_d_all (design : LensDesign) {lam : ℝ} (hlam : lam ≠ 0)
    (F Dy : ℝ) {d : ℝ} (hd : d ≠ 0) (φ : ℝ) (n : ℤ) :
    HasDerivAt (fun d' : ℝ ↦ arrayResponseEntry design lam F Dy d' φ n)
      (arrayResponseFirstDerivEntryD design lam F Dy d φ n) d := by
  have h := hasDerivAt_entry_integral_d design hlam F Dy hd φ n (fun _ _ ↦ 1) (fun _ _ ↦ 0)
    continuousOn_const continuousOn_const fun _ x _ ↦ hasDerivAt_const x 1
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ ?_)).congr_deriv
    (by rw [arrayResponseFirstDerivEntryD_def]; simp)
  rw [arrayResponseEntry_def, arrayResponseClosedOfSin_def, ← jaIntegral_eq_jaClosed_all,
    jaIntegral_def]; simp

/-- Universal `φ`-partial derivative of `arrayResponseEntry` for all `lam`, `d`. -/
theorem hasDerivAt_arrayResponseEntry_phi_all (design : LensDesign) (lam F Dy d φ : ℝ) (n : ℤ) :
    HasDerivAt (fun φ' : ℝ ↦ arrayResponseEntry design lam F Dy d φ' n)
      (arrayResponseFirstDerivEntryPhi design lam F Dy d φ n) φ := by
  have h := hasDerivAt_entry_integral_phi design lam F Dy d φ n (fun _ _ ↦ 1) (fun _ _ ↦ 0)
    continuous_const continuous_const fun _ x ↦ hasDerivAt_const x 1
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ ?_)).congr_deriv
    (by rw [arrayResponseFirstDerivEntryPhi_def]; simp)
  rw [arrayResponseEntry_def, arrayResponseClosedOfSin_def, ← jaIntegral_eq_jaClosed_all,
    jaIntegral_def]; simp

/-- Universal `d`-partial derivative of `arrayResponseVec` for all `lam ≠ 0`, `d ≠ 0`. -/
theorem hasDerivAt_arrayResponseVec_d_all (design : LensDesign) {lam : ℝ} (hlam : lam ≠ 0)
    (F Dy : ℝ) {d : ℝ} (hd : d ≠ 0) (φ : ℝ) :
    HasDerivAt (fun d' : ℝ ↦ arrayResponseVec design lam F Dy d' φ)
      (arrayResponseFirstDerivVecD design lam F Dy d φ) d :=
  hasDerivAt_euclideanSpace_of_coord fun k ↦ by
    simpa only [arrayResponseVec_apply, arrayResponseFirstDerivVecD_apply] using
      hasDerivAt_arrayResponseEntry_d_all design hlam F Dy hd φ (centeredAntennaIndex Dy lam k)

/-- Universal `φ`-partial derivative of `arrayResponseVec` for all `lam`, `d`. -/
theorem hasDerivAt_arrayResponseVec_phi_all (design : LensDesign) (lam F Dy d φ : ℝ) :
    HasDerivAt (fun φ' : ℝ ↦ arrayResponseVec design lam F Dy d φ')
      (arrayResponseFirstDerivVecPhi design lam F Dy d φ) φ :=
  hasDerivAt_euclideanSpace_of_coord fun k ↦ by
    simpa only [arrayResponseVec_apply, arrayResponseFirstDerivVecPhi_apply] using
      hasDerivAt_arrayResponseEntry_phi_all design lam F Dy d φ (centeredAntennaIndex Dy lam k)

/-- Agreement between `arrayResponseFirstDerivEntryD` and `dArrayResponseEntry_dd_val` (`α ≠ 0`). -/
theorem arrayResponseFirstDerivEntryD_eq_closed (design : LensDesign) {lam : ℝ} (hlam : lam ≠ 0)
    (F Dy : ℝ) {d : ℝ} (hd : d ≠ 0) (φ : ℝ) (n : ℤ)
    (hα : alphaParamOfSin design lam F (discreteSinTheta Dy lam n) d φ ≠ 0) :
    arrayResponseFirstDerivEntryD design lam F Dy d φ n =
      dArrayResponseEntry_dd_val design lam F Dy d φ n :=
  (hasDerivAt_arrayResponseEntry_d_all design hlam F Dy hd φ n).unique
    (hasDerivAt_arrayResponseEntry_d design hlam F Dy hd φ n hα)

/-- Agreement between `arrayResponseFirstDerivEntryPhi` and `dArrayResponseEntry_dphi_val`. -/
theorem arrayResponseFirstDerivEntryPhi_eq_closed (design : LensDesign) {lam : ℝ} (hlam : lam ≠ 0)
    (F Dy : ℝ) {d : ℝ} (hd : d ≠ 0) (φ : ℝ) (n : ℤ)
    (hα : alphaParamOfSin design lam F (discreteSinTheta Dy lam n) d φ ≠ 0) :
    arrayResponseFirstDerivEntryPhi design lam F Dy d φ n =
      dArrayResponseEntry_dphi_val design lam F Dy d φ n :=
  (hasDerivAt_arrayResponseEntry_phi_all design lam F Dy d φ n).unique
    (hasDerivAt_arrayResponseEntry_phi design hlam F Dy hd φ n hα)

/-- Vector agreement between `arrayResponseFirstDerivVecD` and `dArrayResponseVec_dd_val`. -/
theorem arrayResponseFirstDerivVecD_eq_closed (design : LensDesign) {lam : ℝ} (hlam : lam ≠ 0)
    (F Dy : ℝ) {d : ℝ} (hd : d ≠ 0) (φ : ℝ) (hα : ∀ k : Fin (discreteNumAntennas Dy lam),
      alphaParamOfSin design lam F (discreteSinTheta Dy lam (centeredAntennaIndex Dy lam k))
        d φ ≠ 0) :
    arrayResponseFirstDerivVecD design lam F Dy d φ =
      dArrayResponseVec_dd_val design lam F Dy d φ :=
  (hasDerivAt_arrayResponseVec_d_all design hlam F Dy hd φ).unique
    (hasDerivAt_arrayResponseVec_d design hlam F Dy hd φ hα)

/-- Vector agreement between `arrayResponseFirstDerivVecPhi` and `dArrayResponseVec_dphi_val`. -/
theorem arrayResponseFirstDerivVecPhi_eq_closed (design : LensDesign) {lam : ℝ} (hlam : lam ≠ 0)
    (F Dy : ℝ) {d : ℝ} (hd : d ≠ 0) (φ : ℝ) (hα : ∀ k : Fin (discreteNumAntennas Dy lam),
      alphaParamOfSin design lam F (discreteSinTheta Dy lam (centeredAntennaIndex Dy lam k))
        d φ ≠ 0) :
    arrayResponseFirstDerivVecPhi design lam F Dy d φ =
      dArrayResponseVec_dphi_val design lam F Dy d φ :=
  (hasDerivAt_arrayResponseVec_phi_all design lam F Dy d φ).unique
    (hasDerivAt_arrayResponseVec_phi design hlam F Dy hd φ hα)

/-! ### 5. Second-Order Partial Derivatives and Symmetry of Mixed Partials -/

private lemma continuousOn_I_mul_div_y2 {lam d : ℝ} (hlam : lam ≠ 0) (hd : d ≠ 0)
    (Dy c1 : ℝ) (m : ℕ) (c2 : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦
        Complex.I * ((c1 / (lam * p.1 ^ m) * p.2 ^ 2 + c2 * p.2 : ℝ) : ℂ))
      (Metric.closedBall d (|d| / 2) ×ˢ Set.uIcc (-Dy / 2) (Dy / 2)) := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ c1 / (lam * p.1 ^ m))
      (Metric.closedBall d (|d| / 2) ×ˢ Set.uIcc (-Dy / 2) (Dy / 2)) :=
    (continuousOn_div_lam_pow hlam hd c1 m).comp continuousOn_fst fun _ hp ↦ hp.1
  exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
    ((h1.mul (continuous_snd.pow 2).continuousOn).add
      (continuousOn_const.mul continuous_snd.continuousOn)))

/-- Universal second partial derivative `∂²a_n(d, φ) / ∂d²` for all `lam ≠ 0`, `d ≠ 0`. -/
theorem hasDerivAt_arrayResponseFirstDerivEntryD_d (design : LensDesign)
    {lam : ℝ} (hlam : lam ≠ 0) (F Dy : ℝ) {d : ℝ} (hd : d ≠ 0) (φ : ℝ) (n : ℤ) :
    HasDerivAt (fun d' : ℝ ↦ arrayResponseFirstDerivEntryD design lam F Dy d' φ n)
      (arrayResponseSecondDerivEntryDD design lam F Dy d φ n) d := by
  have h := hasDerivAt_entry_integral_d design hlam F Dy hd φ n
    (fun d' y ↦ Complex.I * ((Real.pi * Real.cos φ ^ 2 / (lam * d' ^ 2) * y ^ 2 + 0 * y : ℝ) : ℂ))
    (fun d' y ↦ Complex.I *
      ((-2 * Real.pi * Real.cos φ ^ 2 / (lam * d' ^ 3) * y ^ 2 + 0 * y : ℝ) : ℂ))
    (continuousOn_I_mul_div_y2 hlam hd Dy (Real.pi * Real.cos φ ^ 2) 2 0)
    (continuousOn_I_mul_div_y2 hlam hd Dy (-2 * Real.pi * Real.cos φ ^ 2) 3 0)
    fun y x hx ↦ hasDerivAt_I_mul_ofReal ((((hasDerivAt_div_lam_pow
      (ne_zero_of_mem_closedBall_half_abs hd hx) (Real.pi * Real.cos φ ^ 2) 2).mul_const
        (y ^ 2)).add_const (0 * y)).congr_deriv (by push_cast; ring))
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      rw [arrayResponseFirstDerivEntryD_def]; simp)).congr_deriv ?_
  rw [arrayResponseSecondDerivEntryDD_def]; refine intervalIntegral.integral_congr fun y _ ↦ ?_
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I; push_cast
  linear_combination (((Real.pi : ℂ) * Complex.cos φ ^ 2 / (lam * d ^ 2) * y ^ 2) ^ 2 *
    Complex.exp (Complex.I * ((alphaParamOfSin design lam F (discreteSinTheta Dy lam n) d φ :
      ℂ) * y ^ 2 - 2 * Real.pi * betaParamOfSin lam (discreteSinTheta Dy lam n) φ * y))) * hI2

/-- Universal mixed second partial derivative `∂²a_n(d, φ) / (∂φ ∂d)` for all `lam`, `d`. -/
theorem hasDerivAt_arrayResponseFirstDerivEntryD_phi (design : LensDesign)
    (lam F Dy d φ : ℝ) (n : ℤ) :
    HasDerivAt (fun φ' : ℝ ↦ arrayResponseFirstDerivEntryD design lam F Dy d φ' n)
      (arrayResponseSecondDerivEntryDPhi design lam F Dy d φ n) φ := by
  have h := hasDerivAt_entry_integral_phi design lam F Dy d φ n
    (fun φ' y ↦ Complex.I * ((Real.pi * Real.cos φ' ^ 2 / (lam * d ^ 2) * y ^ 2 : ℝ) : ℂ))
    (fun φ' y ↦ Complex.I * ((-Real.pi * Real.sin (2 * φ') / (lam * d ^ 2) * y ^ 2 : ℝ) : ℂ))
    (by fun_prop) (by fun_prop) fun y x ↦ hasDerivAt_I_mul_ofReal (by
      have hcos2 : HasDerivAt (fun x' : ℝ ↦ Real.cos x' ^ 2) (-Real.sin (2 * x)) x := by
        convert (Real.hasDerivAt_cos x).pow 2 using 1; rw [Real.sin_two_mul]; ring
      rw [show (fun x' : ℝ ↦ Real.pi * Real.cos x' ^ 2 / (lam * d ^ 2) * y ^ 2) =
        fun x' ↦ (Real.pi * y ^ 2 / (lam * d ^ 2)) * Real.cos x' ^ 2 from funext fun _ ↦ by ring]
      exact (hcos2.const_mul _).congr_deriv (by ring))
  rw [funext fun φ' ↦ arrayResponseFirstDerivEntryD_def design lam F Dy d φ' n]
  refine h.congr_deriv ?_; rw [arrayResponseSecondDerivEntryDPhi_def]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I; push_cast
  linear_combination (((Real.pi : ℂ) * Complex.cos φ ^ 2 / (lam * d ^ 2) * y ^ 2) *
    (Real.pi * Complex.sin (2 * φ) / (lam * d) * y ^ 2 + 2 * Real.pi * Complex.cos φ / lam * y) *
    Complex.exp (Complex.I * ((alphaParamOfSin design lam F (discreteSinTheta Dy lam n) d φ :
      ℂ) * y ^ 2 - 2 * Real.pi * betaParamOfSin lam (discreteSinTheta Dy lam n) φ * y))) * hI2

/-- Universal mixed second partial derivative `∂²a_n(d, φ) / (∂d ∂φ)` for all `lam ≠ 0`, `d ≠ 0`. -/
theorem hasDerivAt_arrayResponseFirstDerivEntryPhi_d (design : LensDesign)
    {lam : ℝ} (hlam : lam ≠ 0) (F Dy : ℝ) {d : ℝ} (hd : d ≠ 0) (φ : ℝ) (n : ℤ) :
    HasDerivAt (fun d' : ℝ ↦ arrayResponseFirstDerivEntryPhi design lam F Dy d' φ n)
      (arrayResponseSecondDerivEntryPhiD design lam F Dy d φ n) d := by
  have h := hasDerivAt_entry_integral_d design hlam F Dy hd φ n
    (fun d' y ↦ Complex.I * ((Real.pi * Real.sin (2 * φ) / (lam * d' ^ 1) * y ^ 2 +
      (2 * Real.pi * Real.cos φ / lam) * y : ℝ) : ℂ))
    (fun d' y ↦ Complex.I * ((-Real.pi * Real.sin (2 * φ) / (lam * d' ^ 2) * y ^ 2 +
      0 * y : ℝ) : ℂ))
    (continuousOn_I_mul_div_y2 hlam hd Dy (Real.pi * Real.sin (2 * φ)) 1
      (2 * Real.pi * Real.cos φ / lam))
    (continuousOn_I_mul_div_y2 hlam hd Dy (-Real.pi * Real.sin (2 * φ)) 2 0)
    fun y x hx ↦ hasDerivAt_I_mul_ofReal ((((hasDerivAt_div_lam_pow
      (ne_zero_of_mem_closedBall_half_abs hd hx) (Real.pi * Real.sin (2 * φ)) 1).mul_const
        (y ^ 2)).add_const _).congr_deriv (by push_cast; ring))
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      rw [arrayResponseFirstDerivEntryPhi_def]; simp [pow_one, mul_div_right_comm])).congr_deriv ?_
  rw [arrayResponseSecondDerivEntryPhiD_def]; refine intervalIntegral.integral_congr fun y _ ↦ ?_
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I; push_cast
  linear_combination (((Real.pi : ℂ) * Complex.sin (2 * φ) / (lam * d) * y ^ 2 +
      2 * Real.pi * Complex.cos φ / lam * y) *
    (Real.pi * Complex.cos φ ^ 2 / (lam * d ^ 2) * y ^ 2) *
    Complex.exp (Complex.I * ((alphaParamOfSin design lam F (discreteSinTheta Dy lam n) d φ :
      ℂ) * y ^ 2 - 2 * Real.pi * betaParamOfSin lam (discreteSinTheta Dy lam n) φ * y))) * hI2

/-- Universal second partial derivative `∂²a_n(d, φ) / ∂φ²` for all `lam`, `d`. -/
theorem hasDerivAt_arrayResponseFirstDerivEntryPhi_phi (design : LensDesign)
    (lam F Dy d φ : ℝ) (n : ℤ) :
    HasDerivAt (fun φ' : ℝ ↦ arrayResponseFirstDerivEntryPhi design lam F Dy d φ' n)
      (arrayResponseSecondDerivEntryPhiPhi design lam F Dy d φ n) φ := by
  have h := hasDerivAt_entry_integral_phi design lam F Dy d φ n
    (fun φ' y ↦ Complex.I * ((Real.pi * Real.sin (2 * φ') / (lam * d) * y ^ 2 +
      2 * Real.pi * Real.cos φ' / lam * y : ℝ) : ℂ))
    (fun φ' y ↦ Complex.I * ((2 * Real.pi * Real.cos (2 * φ') / (lam * d) * y ^ 2 -
      2 * Real.pi * Real.sin φ' / lam * y : ℝ) : ℂ))
    (by fun_prop) (by fun_prop) fun y x ↦ hasDerivAt_I_mul_ofReal (by
      have h2x : HasDerivAt (fun x' : ℝ ↦ 2 * x') 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      have h1 := ((Real.hasDerivAt_sin (2 * x)).comp x h2x).const_mul (Real.pi * y ^ 2 / (lam * d))
      have h2 := (Real.hasDerivAt_cos x).const_mul (2 * Real.pi * y / lam)
      rw [show (fun x' : ℝ ↦ Real.pi * Real.sin (2 * x') / (lam * d) * y ^ 2 +
          2 * Real.pi * Real.cos x' / lam * y) =
        fun x' ↦ (Real.pi * y ^ 2 / (lam * d)) * Real.sin (2 * x') +
          (2 * Real.pi * y / lam) * Real.cos x' from funext fun _ ↦ by ring]
      exact (h1.add h2).congr_deriv (by ring))
  rw [funext fun φ' ↦ arrayResponseFirstDerivEntryPhi_def design lam F Dy d φ' n]
  refine h.congr_deriv ?_; rw [arrayResponseSecondDerivEntryPhiPhi_def]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I; push_cast
  linear_combination (((Real.pi : ℂ) * Complex.sin (2 * φ) / (lam * d) * y ^ 2 +
      2 * Real.pi * Complex.cos φ / lam * y) ^ 2 *
    Complex.exp (Complex.I * ((alphaParamOfSin design lam F (discreteSinTheta Dy lam n) d φ :
      ℂ) * y ^ 2 - 2 * Real.pi * betaParamOfSin lam (discreteSinTheta Dy lam n) φ * y))) * hI2

/-- Universal second partial derivative `∂²a(d, φ) / ∂d²` for all `lam ≠ 0`, `d ≠ 0`. -/
theorem hasDerivAt_arrayResponseFirstDerivVecD_d (design : LensDesign)
    {lam : ℝ} (hlam : lam ≠ 0) (F Dy : ℝ) {d : ℝ} (hd : d ≠ 0) (φ : ℝ) :
    HasDerivAt (fun d' : ℝ ↦ arrayResponseFirstDerivVecD design lam F Dy d' φ)
      (arrayResponseSecondDerivVecDD design lam F Dy d φ) d :=
  hasDerivAt_euclideanSpace_of_coord fun k ↦ by
    simpa only [arrayResponseFirstDerivVecD_apply, arrayResponseSecondDerivVecDD_apply] using
      hasDerivAt_arrayResponseFirstDerivEntryD_d design hlam F Dy hd φ
        (centeredAntennaIndex Dy lam k)

/-- Universal mixed second partial derivative `∂²a(d, φ) / (∂φ ∂d)` for all `lam`, `d`. -/
theorem hasDerivAt_arrayResponseFirstDerivVecD_phi (design : LensDesign) (lam F Dy d φ : ℝ) :
    HasDerivAt (fun φ' : ℝ ↦ arrayResponseFirstDerivVecD design lam F Dy d φ')
      (arrayResponseSecondDerivVecDPhi design lam F Dy d φ) φ :=
  hasDerivAt_euclideanSpace_of_coord fun k ↦ by
    simpa only [arrayResponseFirstDerivVecD_apply, arrayResponseSecondDerivVecDPhi_apply] using
      hasDerivAt_arrayResponseFirstDerivEntryD_phi design lam F Dy d φ
        (centeredAntennaIndex Dy lam k)

/-- Universal mixed second partial derivative `∂²a(d, φ) / (∂d ∂φ)` for all `lam ≠ 0`, `d ≠ 0`. -/
theorem hasDerivAt_arrayResponseFirstDerivVecPhi_d (design : LensDesign)
    {lam : ℝ} (hlam : lam ≠ 0) (F Dy : ℝ) {d : ℝ} (hd : d ≠ 0) (φ : ℝ) :
    HasDerivAt (fun d' : ℝ ↦ arrayResponseFirstDerivVecPhi design lam F Dy d' φ)
      (arrayResponseSecondDerivVecPhiD design lam F Dy d φ) d :=
  hasDerivAt_euclideanSpace_of_coord fun k ↦ by
    simpa only [arrayResponseFirstDerivVecPhi_apply, arrayResponseSecondDerivVecPhiD_apply] using
      hasDerivAt_arrayResponseFirstDerivEntryPhi_d design hlam F Dy hd φ
        (centeredAntennaIndex Dy lam k)

/-- Universal second partial derivative `∂²a(d, φ) / ∂φ²` for all `lam`, `d`. -/
theorem hasDerivAt_arrayResponseFirstDerivVecPhi_phi (design : LensDesign) (lam F Dy d φ : ℝ) :
    HasDerivAt (fun φ' : ℝ ↦ arrayResponseFirstDerivVecPhi design lam F Dy d φ')
      (arrayResponseSecondDerivVecPhiPhi design lam F Dy d φ) φ :=
  hasDerivAt_euclideanSpace_of_coord fun k ↦ by
    simpa only [arrayResponseFirstDerivVecPhi_apply, arrayResponseSecondDerivVecPhiPhi_apply] using
      hasDerivAt_arrayResponseFirstDerivEntryPhi_phi design lam F Dy d φ
        (centeredAntennaIndex Dy lam k)

/-- Entrywise symmetry of mixed second partial derivatives `∂²a_n / (∂φ ∂d) = ∂²a_n / (∂d ∂φ)`. -/
theorem arrayResponseSecondDerivEntryDPhi_eq_PhiD (design : LensDesign) (lam F Dy d φ : ℝ)
    (n : ℤ) : arrayResponseSecondDerivEntryDPhi design lam F Dy d φ n =
      arrayResponseSecondDerivEntryPhiD design lam F Dy d φ n := by
  rw [arrayResponseSecondDerivEntryDPhi_def, arrayResponseSecondDerivEntryPhiD_def]
  refine intervalIntegral.integral_congr fun _ _ ↦ ?_; push_cast; ring

/-- Symmetry of mixed second partial derivatives `∂²a / (∂φ ∂d) = ∂²a / (∂d ∂φ)`. -/
theorem arrayResponseSecondDerivVecDPhi_eq_PhiD (design : LensDesign) (lam F Dy d φ : ℝ) :
    arrayResponseSecondDerivVecDPhi design lam F Dy d φ =
      arrayResponseSecondDerivVecPhiD design lam F Dy d φ := by
  ext k; rw [arrayResponseSecondDerivVecDPhi_apply, arrayResponseSecondDerivVecPhiD_apply,
    arrayResponseSecondDerivEntryDPhi_eq_PhiD]

/-! ### 6. Universal Joint Fréchet Differentiability -/

/-- Universal Fréchet differentiability of `(α, β) ↦ jaIntegral α β Dy` on all of `ℝ × ℝ`. -/
theorem hasFDerivAt_jaIntegral (Dy : ℝ) (p₀ : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ jaIntegral p.1 p.2 Dy)
      (∫ y in (-Dy / 2)..(Dy / 2),
        (Complex.exp (Complex.I * ((p₀.1 * y ^ 2 - 2 * Real.pi * p₀.2 * y : ℝ) : ℂ)) *
          Complex.I) • ((y ^ 2 : ℂ) • Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) -
            (2 * Real.pi * y : ℂ) • Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)))
      p₀ := by
  let L0 : ℝ → ((ℝ × ℝ) →L[ℝ] ℂ) := fun y ↦
    (y ^ 2 : ℂ) • Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) -
      (2 * Real.pi * y : ℂ) • Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let F : (ℝ × ℝ) → ℝ → ℂ := fun p y ↦
    Complex.exp (Complex.I * ((p.1 * y ^ 2 - 2 * Real.pi * p.2 * y : ℝ) : ℂ))
  let F' : (ℝ × ℝ) → ℝ → ((ℝ × ℝ) →L[ℝ] ℂ) := fun p y ↦ (F p y * Complex.I) • L0 y
  let bound : ℝ → ℝ := fun y ↦ y ^ 2 + 2 * Real.pi * |y|
  have hF_meas : ∀ᶠ p in 𝓝 p₀,
      AEStronglyMeasurable (F p) (volume.restrict (Ι (-Dy / 2) (Dy / 2))) :=
    Eventually.of_forall fun _ ↦ (by dsimp only [F]; fun_prop : Continuous _).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F p₀) volume (-Dy / 2) (Dy / 2) :=
    (by dsimp only [F]; fun_prop : Continuous _).intervalIntegrable _ _
  have hF'_meas : AEStronglyMeasurable (F' p₀) (volume.restrict (Ι (-Dy / 2) (Dy / 2))) :=
    (by dsimp only [F', F, L0]; fun_prop : Continuous _).aestronglyMeasurable
  have hbound_int : IntervalIntegrable bound volume (-Dy / 2) (Dy / 2) :=
    (by dsimp only [bound]; fun_prop : Continuous _).intervalIntegrable _ _
  have hbound : ∀ᵐ y ∂volume, y ∈ Ι (-Dy / 2) (Dy / 2) → ∀ p ∈ (Set.univ : Set (ℝ × ℝ)),
      ‖F' p y‖ ≤ bound y := by
    refine ae_of_all _ fun y _ p _ ↦
      ContinuousLinearMap.opNorm_le_bound _ (by dsimp only [bound]; positivity) fun v ↦ ?_
    have hexp_norm : ‖F p y‖ = 1 := by
      dsimp only [F]
      rw [show Complex.I * ((p.1 * y ^ 2 - 2 * Real.pi * p.2 * y : ℝ) : ℂ) =
        ((p.1 * y ^ 2 - 2 * Real.pi * p.2 * y : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I]
    dsimp only [F', L0]
    rw [smul_apply, norm_smul, norm_mul, hexp_norm, Complex.norm_I, mul_one, one_mul]
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [show (y ^ 2 : ℂ) * (v.1 : ℂ) - (2 * Real.pi * y : ℂ) * (v.2 : ℂ) =
        ((v.1 * y ^ 2 - 2 * Real.pi * v.2 * y : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
    have hv1 : |v.1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_fst_le v
    have hv2 : |v.2| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_snd_le v
    calc |v.1 * y ^ 2 - 2 * Real.pi * v.2 * y|
        ≤ |v.1 * y ^ 2| + |2 * Real.pi * v.2 * y| := abs_sub _ _
      _ = |v.1| * y ^ 2 + 2 * Real.pi * |v.2| * |y| := by
          rw [abs_mul, abs_sq, abs_mul, abs_mul, abs_of_pos Real.two_pi_pos]
      _ ≤ ‖v‖ * y ^ 2 + 2 * Real.pi * ‖v‖ * |y| := by gcongr
      _ = bound y * ‖v‖ := by dsimp only [bound]; ring
  have hdiff : ∀ᵐ y ∂volume, y ∈ Ι (-Dy / 2) (Dy / 2) → ∀ p ∈ (Set.univ : Set (ℝ × ℝ)),
      HasFDerivAt (fun q : ℝ × ℝ ↦ F q y) (F' p y) p := by
    refine ae_of_all _ fun y _ p _ ↦ ?_
    have hlin : HasFDerivAt (fun q : ℝ × ℝ ↦
        Complex.I * ((q.1 * y ^ 2 - 2 * Real.pi * q.2 * y : ℝ) : ℂ)) (Complex.I • L0 y) p := by
      rw [show (fun q : ℝ × ℝ ↦ Complex.I * ((q.1 * y ^ 2 - 2 * Real.pi * q.2 * y : ℝ) : ℂ)) =
        ⇑(Complex.I • L0 y) from funext fun _ ↦ by
          dsimp only [L0]; simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
            Complex.ofRealCLM_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
            smul_eq_mul]; push_cast; ring]
      exact (Complex.I • L0 y).hasFDerivAt
    refine (hasFDerivAt_comp_complex (Complex.hasDerivAt_exp _) hlin).congr_fderiv
      (ContinuousLinearMap.ext_iff.mpr fun _ ↦ ?_)
    dsimp only [F', F]; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  rw [funext fun p : ℝ × ℝ ↦ jaIntegral_def p.1 p.2 Dy]
  exact intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le univ_mem
    hF_meas hF_int hF'_meas hbound hbound_int hdiff

private lemma hasFDerivAt_prod_of_partials {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {D : (ℝ × ℝ) →L[ℝ] E} {d₀ φ₀ : ℝ} {fd fφ : E}
    (hf : HasFDerivAt f D (d₀, φ₀)) (hd : HasDerivAt (fun d' ↦ f (d', φ₀)) fd d₀)
    (hφ : HasDerivAt (fun φ' ↦ f (d₀, φ')) fφ φ₀) :
    HasFDerivAt f ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight fd +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight fφ) (d₀, φ₀) := by
  have hd_eq : D (1, 0) = fd := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply] using (HasFDerivAt.comp d₀ hf
      ((hasFDerivAt_id d₀).prodMk (hasFDerivAt_const φ₀ d₀))).hasDerivAt.unique hd
  have hφ_eq : D (0, 1) = fφ := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply] using (HasFDerivAt.comp φ₀ hf
      ((hasFDerivAt_const d₀ φ₀).prodMk (hasFDerivAt_id φ₀))).hasDerivAt.unique hφ
  refine hf.congr_fderiv (ContinuousLinearMap.ext_iff.mpr fun ⟨u, w⟩ ↦ ?_)
  conv_lhs => rw [show (u, w) = u • ((1 : ℝ), (0 : ℝ)) + w • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
  rw [map_add, map_smul, map_smul, hd_eq, hφ_eq]; rfl

/-- Explicit joint Fréchet derivative of `(d, φ) ↦ arrayResponseEntry design lam F Dy d φ n`
at `(d₀, φ₀)` for `d₀ ≠ 0`, `lam ≠ 0` (covering both `α ≠ 0` and `α = 0`). -/
theorem hasFDerivAt_arrayResponseEntry (design : LensDesign) {lam : ℝ} (hlam : lam ≠ 0)
    (F Dy : ℝ) {d₀ : ℝ} (hd₀ : d₀ ≠ 0) (φ₀ : ℝ) (n : ℤ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ arrayResponseEntry design lam F Dy p.1 p.2 n)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (arrayResponseFirstDerivEntryD design lam F Dy d₀ φ₀ n) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (arrayResponseFirstDerivEntryPhi design lam F Dy d₀ φ₀ n)) (d₀, φ₀) := by
  let v := discreteSinTheta Dy lam n
  have hcomp0 := (hasFDerivAt_jaIntegral Dy (alphaParamOfSin design lam F v d₀ φ₀,
    betaParamOfSin lam v φ₀)).comp (d₀, φ₀)
      ((hasFDerivAt_alphaParamOfSin design hlam F v hd₀ φ₀).prodMk
        (hasFDerivAt_betaParamOfSin lam v d₀ φ₀))
  refine hasFDerivAt_prod_of_partials (hcomp0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦
      by dsimp only [Function.comp_apply]
         rw [arrayResponseEntry_def, arrayResponseClosedOfSin_def, ← jaIntegral_eq_jaClosed_all]))
    (hasDerivAt_arrayResponseEntry_d_all design hlam F Dy hd₀ φ₀ n)
    (hasDerivAt_arrayResponseEntry_phi_all design lam F Dy d₀ φ₀ n)

/-- Explicit joint Fréchet derivative of `(d, φ) ↦ arrayResponseVec design lam F Dy d φ` at
`(d₀, φ₀)` for `d₀ ≠ 0`, `lam ≠ 0` (covering both `α ≠ 0` and `α = 0`). -/
theorem hasFDerivAt_arrayResponseVec (design : LensDesign) {lam : ℝ} (hlam : lam ≠ 0)
    (F Dy : ℝ) {d₀ : ℝ} (hd₀ : d₀ ≠ 0) (φ₀ : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ arrayResponseVec design lam F Dy p.1 p.2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (arrayResponseFirstDerivVecD design lam F Dy d₀ φ₀) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (arrayResponseFirstDerivVecPhi design lam F Dy d₀ φ₀)) (d₀, φ₀) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (discreteNumAntennas Dy lam) ↦ ℂ)
  have hpi := hasFDerivAt_pi.mpr fun k : Fin (discreteNumAntennas Dy lam) ↦
    hasFDerivAt_arrayResponseEntry design hlam F Dy hd₀ φ₀ (centeredAntennaIndex Dy lam k)
  rw [show (fun p : ℝ × ℝ ↦ arrayResponseVec design lam F Dy p.1 p.2) = fun p : ℝ × ℝ ↦
    e.symm (fun k ↦ arrayResponseEntry design lam F Dy p.1 p.2 (centeredAntennaIndex Dy lam k)) from
      funext fun p ↦ by ext k; exact arrayResponseVec_apply design lam F Dy p.1 p.2 k]
  refine (e.symm.hasFDerivAt.comp (d₀, φ₀) hpi).congr_fderiv
    (ContinuousLinearMap.ext_iff.mpr fun ⟨_, _⟩ ↦ ?_)
  ext k; simp [arrayResponseFirstDerivVecD_apply, arrayResponseFirstDerivVecPhi_apply]; rfl

end Papers.arxiv_2012_11161

end
