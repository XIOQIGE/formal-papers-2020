module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahil Gehlawat, Kaushal Verma, "On
   Grauert’s examples of complete Kähler metrics", arXiv:2007.09491,
   https://arxiv.org/abs/2007.09491, DOI: https://doi.org/10.1090/proc/15795. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.BoundedSymmetricDomain.KahlerSubmanifold
public import TauCeti.Analysis.Complex.LeviForm
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Wirtinger.LeviForm

/-!
# Gaussian Curvature, Holomorphic Sectional Curvature, and Wu's Characterization

This module develops the 1D conformal Gaussian curvature calculus, pullback densities along
holomorphic disks, holomorphic sectional curvature `K_g` with its extremal bounds `K^+_g` and
`K^-_g`, Wu's supremum characterization via holomorphic disks, and invariance under complex
linear isometries for Kähler potential metrics.

All results are proved under standard Lean axioms.

## Main declarations

* `conformalGaussianCurvature`, `conformalGaussianCurvature_eq_neg_two_mul_leviForm_log`,
  `conformalGaussianCurvature_eq_kahlerBisectionalCurvature`,
  `conformalGaussianCurvature_of_re_comp`, `conformalGaussianCurvature_radial`
* `pullbackDensity`, `IsHolomorphicDiskAt`
* `holomorphicSectionalCurvature`, `holomorphicSectionalCurvature_smul`,
  `maxHolomorphicSectionalCurvature`, `minHolomorphicSectionalCurvature`
* `continuousOn_holomorphicSectionalCurvature`, `bddAbove_holomorphicSectionalCurvature`,
  `bddBelow_holomorphicSectionalCurvature`, `holomorphicSectionalCurvature_le_max`,
  `min_le_holomorphicSectionalCurvature`
* `conformalGaussianCurvature_pullback_le`, `exists_holomorphicDiskAt_attaining_curvature`,
  `holomorphicSectionalCurvature_eq_sSup_disks`, `conformalGaussianCurvature_pullback_le_max`
* `holomorphicSectionalCurvature_linearIsometryEquiv`,
  `maxHolomorphicSectionalCurvature_linearIsometryEquiv`,
  `minHolomorphicSectionalCurvature_linearIsometryEquiv`
-/

@[expose] public section

open Filter Function Metric Set
open scoped Topology ComplexConjugate

namespace Papers.arxiv_2007_09491

/-! ### 1D Conformal Gaussian Curvature -/

/-- Gaussian curvature of a 1D conformal metric `h(T) |dT|^2` at `T ∈ ℂ`, given by
`-2 h(T)⁻³ (h(T) ∂∂̄ h(T) - |∂ h(T)|²)`. -/
noncomputable def conformalGaussianCurvature (h : ℂ → ℝ) (T : ℂ) : ℝ :=
  -2 * (h T)⁻¹ ^ 3 *
    (h T * (TauCeti.leviForm h T 1 1).re -
      ‖TauCeti.wirtingerDeriv (fun w ↦ (h w : ℂ)) T 1‖ ^ 2)

/-- Definitional expansion of `conformalGaussianCurvature`. -/
theorem conformalGaussianCurvature_def (h : ℂ → ℝ) (T : ℂ) :
    conformalGaussianCurvature h T =
      -2 * (h T)⁻¹ ^ 3 *
        (h T * (TauCeti.leviForm h T 1 1).re -
          ‖TauCeti.wirtingerDeriv (fun w ↦ (h w : ℂ)) T 1‖ ^ 2) := by
  rfl

/-- Local congruence of `conformalGaussianCurvature` under eventual equality near `T`. -/
theorem conformalGaussianCurvature_congr_of_eventuallyEq {h₁ h₂ : ℂ → ℝ} {T : ℂ}
    (h : h₁ =ᶠ[𝓝 T] h₂) :
    conformalGaussianCurvature h₁ T = conformalGaussianCurvature h₂ T := by
  have hcoe : (fun w ↦ (h₁ w : ℂ)) =ᶠ[𝓝 T] fun w ↦ (h₂ w : ℂ) :=
    h.mono fun _ hw ↦ congrArg Complex.ofReal hw
  rw [conformalGaussianCurvature_def, conformalGaussianCurvature_def, h.eq_of_nhds,
    TauCeti.leviForm_congr_of_eventuallyEq h, hcoe.wirtingerDeriv_eq]

private lemma fderiv_ofReal_comp_apply {h : ℂ → ℝ} {T : ℂ} (hh : DifferentiableAt ℝ h T)
    (v : ℂ) : fderiv ℝ (fun w ↦ (h w : ℂ)) T v = (fderiv ℝ h T v : ℂ) := by
  have hc := Complex.ofRealCLM.hasFDerivAt.comp T hh.hasFDerivAt
  exact congr($(hc.fderiv) v)

private lemma wirtingerDeriv_ofReal_apply_one {h : ℂ → ℝ} {T : ℂ}
    (hh : DifferentiableAt ℝ h T) :
    TauCeti.wirtingerDeriv (fun w ↦ (h w : ℂ)) T 1 =
      (2 : ℂ)⁻¹ * ((fderiv ℝ h T 1 : ℂ) - Complex.I * (fderiv ℝ h T Complex.I : ℂ)) := by
  rw [TauCeti.wirtingerDeriv_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one,
    fderiv_ofReal_comp_apply hh 1, fderiv_ofReal_comp_apply hh Complex.I]

private lemma norm_sq_wirtingerDeriv_ofReal_apply_one {h : ℂ → ℝ} {T : ℂ}
    (hh : DifferentiableAt ℝ h T) :
    ‖TauCeti.wirtingerDeriv (fun w ↦ (h w : ℂ)) T 1‖ ^ 2 =
      ((fderiv ℝ h T 1) ^ 2 + (fderiv ℝ h T Complex.I) ^ 2) / 4 := by
  rw [wirtingerDeriv_ofReal_apply_one hh, norm_mul, mul_pow, norm_inv, Complex.norm_ofNat,
    ← Complex.normSq_eq_norm_sq]
  have hns : Complex.normSq ((fderiv ℝ h T 1 : ℂ) - Complex.I * (fderiv ℝ h T Complex.I : ℂ)) =
      (fderiv ℝ h T 1) ^ 2 + (fderiv ℝ h T Complex.I) ^ 2 := by
    rw [Complex.normSq_apply]
    simp [sq]
  rw [hns]
  ring

private lemma re_extendRCLike_conj_mul_self (L : StrongDual ℝ ℂ) :
    ((4 : ℂ)⁻¹ * (conj (StrongDual.extendRCLike (𝕜 := ℂ) L 1) *
      StrongDual.extendRCLike (𝕜 := ℂ) L 1)).re =
      ((L 1) ^ 2 + (L Complex.I) ^ 2) / 4 := by
  simp [StrongDual.extendRCLike_apply]
  ring

/-- Logarithmic form of 1D conformal Gaussian curvature:
`K = -2 h(T)⁻¹ ∂∂̄ (log h)(T)` for positive `C²` densities `h`. -/
theorem conformalGaussianCurvature_eq_neg_two_mul_leviForm_log {h : ℂ → ℝ} {T : ℂ}
    (hh : ContDiffAt ℝ 2 h T) (hpos : 0 < h T) :
    conformalGaussianCurvature h T =
      -2 * (h T)⁻¹ * (TauCeti.leviForm (fun w ↦ Real.log (h w)) T 1 1).re := by
  have hne : h T ≠ 0 := hpos.ne'
  have hlog : ContDiffAt ℝ 2 Real.log (h T) := Real.contDiffAt_log.mpr hne
  have hlev := TauCeti.leviForm_scalar_comp_apply (f := h) hlog hh 1 1
  have hd2 : iteratedDeriv 2 Real.log (h T) = -((h T) ^ 2)⁻¹ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv Real.log =ᶠ[𝓝 (h T)] fun x ↦ x⁻¹ :=
      Eventually.of_forall Real.deriv_log
    rw [hev.deriv_eq, (hasDerivAt_inv hne).deriv]
  have hre : (TauCeti.leviForm (fun w ↦ Real.log (h w)) T 1 1).re =
      (h T)⁻¹ * (TauCeti.leviForm h T 1 1).re -
        ((h T) ^ 2)⁻¹ * ‖TauCeti.wirtingerDeriv (fun w ↦ (h w : ℂ)) T 1‖ ^ 2 := by
    change (TauCeti.leviForm (Real.log ∘ h) T 1 1).re = _
    rw [hlev, Real.deriv_log, hd2, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      re_extendRCLike_conj_mul_self,
      ← norm_sq_wirtingerDeriv_ofReal_apply_one (hh.differentiableAt (by norm_num))]
    ring
  rw [conformalGaussianCurvature_def, hre]
  field_simp [hne]

/-- For a 1D Kähler potential metric `g₁` on `U₁ ⊆ ℂ` with density `h ζ = Re (g₁ ζ 1 1)`,
the conformal Gaussian curvature equals `2 * R_{g₁}(T; 1, 1) / h(T)²`. -/
theorem conformalGaussianCurvature_eq_kahlerBisectionalCurvature {Φ₁ : ℂ → ℝ}
    {g₁ : ℂ → ℂ →ₗ⋆[ℂ] ℂ →ₗ[ℂ] ℂ} {U₁ : Set ℂ} {h : ℂ → ℝ} {T : ℂ}
    (hg₁ : Complex.IsKahlerPotentialMetricOn Φ₁ g₁ U₁) (hT : T ∈ U₁)
    (hh : ∀ ζ ∈ U₁, h ζ = (g₁ ζ 1 1).re) :
    conformalGaussianCurvature h T =
      2 * Complex.kahlerBisectionalCurvature g₁ T 1 1 / (h T) ^ 2 := by
  obtain ⟨hU₁_open, hΦ₁_c4, hg₁_eq, hg₁_pos⟩ := Complex.isKahlerPotentialMetricOn_iff.mp hg₁
  have hev_h : h =ᶠ[𝓝 T] fun ζ ↦ (g₁ ζ 1 1).re :=
    eventually_of_mem (hU₁_open.mem_nhds hT) hh
  have hΦ₂ (ζ) (hζ : ζ ∈ U₁) : ContDiffAt ℝ 2 Φ₁ ζ :=
    (hΦ₁_c4.contDiffAt (hU₁_open.mem_nhds hζ)).of_le (by norm_num)
  have hcoe_g (ζ) (hζ : ζ ∈ U₁) : ((g₁ ζ 1 1).re : ℂ) = g₁ ζ 1 1 := by
    rw [hg₁_eq ζ hζ, TauCeti.leviForm_apply_self (hΦ₂ ζ hζ) 1, Complex.ofReal_re]
  have hev_coe : (fun ζ ↦ (h ζ : ℂ)) =ᶠ[𝓝 T] fun ζ ↦ g₁ ζ 1 1 :=
    eventually_of_mem (hU₁_open.mem_nhds hT) fun ζ hζ ↦ by
      dsimp only
      rw [hh ζ hζ, hcoe_g ζ hζ]
  have hpos : 0 < h T := by
    rw [hh T hT]
    exact hg₁_pos T hT 1 one_ne_zero
  have hne : h T ≠ 0 := hpos.ne'
  have hdiff (w : ℂ) : DifferentiableAt ℝ (fun ζ ↦ g₁ ζ w 1) T := by
    have hD2 : ContDiffAt ℝ 2 (fun ζ ↦ fderiv ℝ (fderiv ℝ Φ₁) ζ) T :=
      ((hΦ₁_c4.contDiffAt (hU₁_open.mem_nhds hT)).fderiv_right (m := 3)
        (by norm_num)).fderiv_right le_rfl
    have hc (a b : ℂ) : ContDiffAt ℝ 2 (fun ζ ↦ (fderiv ℝ (fderiv ℝ Φ₁) ζ a b : ℂ)) T :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp T
        ((hD2.clm_apply contDiffAt_const).clm_apply contDiffAt_const)
    have hev : (fun ζ ↦ g₁ ζ w 1) =ᶠ[𝓝 T] fun ζ ↦
        (4 : ℂ)⁻¹ * (((fderiv ℝ (fderiv ℝ Φ₁) ζ w 1 : ℂ) +
          (fderiv ℝ (fderiv ℝ Φ₁) ζ (Complex.I • w) (Complex.I • 1) : ℂ)) +
          Complex.I * ((fderiv ℝ (fderiv ℝ Φ₁) ζ (Complex.I • w) 1 : ℂ) -
            (fderiv ℝ (fderiv ℝ Φ₁) ζ w (Complex.I • 1) : ℂ))) :=
      eventually_of_mem (hU₁_open.mem_nhds hT) fun ζ hζ ↦ by
        dsimp only
        rw [hg₁_eq ζ hζ, TauCeti.leviForm_def, LinearMap.BilinForm.leviForm_apply]
        simp
    have hcd := (contDiffAt_const.mul
      (((hc w 1).add (hc (Complex.I • w) (Complex.I • 1))).add
        (contDiffAt_const.mul
          ((hc (Complex.I • w) 1).sub (hc w (Complex.I • 1)))))).congr_of_eventuallyEq hev
    exact hcd.differentiableAt (by norm_num)
  let Γ : ℂ := Complex.kahlerChristoffel g₁ T 1 1
  have hΓ_spec : g₁ T 1 Γ = TauCeti.wirtingerDeriv (fun ζ ↦ (h ζ : ℂ)) T 1 := by
    have h1 := Complex.kahlerChristoffel_spec
      (Complex.metricOp_injective_of_re_pos (hg₁_pos T hT)) hdiff 1 1
    rw [Complex.wirtingerDeriv_apply, ← TauCeti.wirtingerDeriv_apply] at h1
    rw [hev_coe.wirtingerDeriv_eq]
    exact h1
  have hΓ_mul : Γ * (h T : ℂ) = TauCeti.wirtingerDeriv (fun ζ ↦ (h ζ : ℂ)) T 1 := by
    have hm : g₁ T 1 Γ = Γ * g₁ T 1 1 := by
      simpa [smul_eq_mul] using (g₁ T 1).map_smul Γ 1
    rw [← hΓ_spec, hm, hh T hT, hcoe_g T hT]
  have hnorm_Γ : ‖Γ‖ * h T = ‖TauCeti.wirtingerDeriv (fun ζ ↦ (h ζ : ℂ)) T 1‖ := by
    have := congrArg norm hΓ_mul
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le] at this
    exact this
  have hgΓΓ : (g₁ T Γ Γ).re =
      ‖TauCeti.wirtingerDeriv (fun ζ ↦ (h ζ : ℂ)) T 1‖ ^ 2 / h T := by
    have hm : g₁ T Γ Γ = conj Γ * Γ * g₁ T 1 1 := by
      have h1 : g₁ T Γ Γ = conj Γ * g₁ T 1 Γ := by
        simpa [smul_eq_mul] using congr($(map_smulₛₗ (g₁ T) Γ 1) Γ)
      have h2 : g₁ T 1 Γ = Γ * g₁ T 1 1 := by
        simpa [smul_eq_mul] using (g₁ T 1).map_smul Γ 1
      rw [h1, h2, mul_assoc]
    rw [hm, ← hcoe_g T hT, ← hh T hT, mul_comm (conj Γ) Γ, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    have hre : (((‖Γ‖ ^ 2 : ℝ) : ℂ) * (h T : ℂ)).re = ‖Γ‖ ^ 2 * h T := by
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre]
    have hsq : ‖Γ‖ ^ 2 * (h T) ^ 2 =
        ‖TauCeti.wirtingerDeriv (fun ζ ↦ (h ζ : ℂ)) T 1‖ ^ 2 := by
      rw [← mul_pow, hnorm_Γ]
    field_simp [hne]
    linarith
  rw [conformalGaussianCurvature_def, Complex.kahlerBisectionalCurvature_def,
    TauCeti.leviForm_congr_of_eventuallyEq hev_h, hgΓΓ]
  field_simp [hne]
  ring

/-- The `(1, 0)` Wirtinger derivative of `w ↦ F (2 * w.re)` at `0` equals `deriv F 0`. -/
theorem wirtingerDeriv_of_re_comp {F : ℝ → ℝ} (hF : DifferentiableAt ℝ F (0 : ℝ)) :
    TauCeti.wirtingerDeriv (fun w : ℂ ↦ (F (2 * w.re) : ℂ)) (0 : ℂ) 1 =
      ((deriv F (0 : ℝ) : ℝ) : ℂ) := by
  let ℓ : ℂ →L[ℝ] ℝ := (2 : ℝ) • Complex.reCLM
  have hℓ : (fun w : ℂ ↦ F (2 * w.re)) = F ∘ ℓ := by
    ext w; simp [ℓ]
  have hcomp : HasFDerivAt (fun w : ℂ ↦ F (2 * w.re)) (deriv F (0 : ℝ) • ℓ) (0 : ℂ) := by
    rw [hℓ]
    have h0 : ℓ 0 = (0 : ℝ) := map_zero ℓ
    exact (by simpa [h0] using hF.hasDerivAt : HasDerivAt F (deriv F 0) (ℓ 0)).comp_hasFDerivAt
      (0 : ℂ) ℓ.hasFDerivAt
  rw [wirtingerDeriv_ofReal_apply_one hcomp.differentiableAt, hcomp.fderiv]
  simp only [smul_apply, ℓ, Complex.reCLM_apply, Complex.one_re,
    Complex.I_re, mul_one, mul_zero, smul_eq_mul, Complex.ofReal_zero, sub_zero,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- The Levi form of `w ↦ F (2 * w.re)` at `0` in direction `1` has real part `F''(0)`. -/
theorem re_leviForm_of_re_comp {F : ℝ → ℝ} (hF : ContDiffAt ℝ 2 F (0 : ℝ)) :
    (TauCeti.leviForm (fun w : ℂ ↦ F (2 * w.re)) (0 : ℂ) 1 1).re =
      deriv (deriv F) (0 : ℝ) := by
  let ℓ : ℂ →L[ℝ] ℝ := (2 : ℝ) • Complex.reCLM
  have hℓ_eq : (fun w : ℂ ↦ F (2 * w.re)) = F ∘ ℓ := by ext w; simp [ℓ]
  have hℓ_lev : TauCeti.leviForm (ℓ : ℂ → ℝ) (0 : ℂ) = 0 := by
    ext
    rw [TauCeti.leviForm_def, LinearMap.BilinForm.leviForm_apply]
    have hf2 : fderiv ℝ (fderiv ℝ (ℓ : ℂ → ℝ)) (0 : ℂ) = 0 := by
      rw [show fderiv ℝ (ℓ : ℂ → ℝ) = fun _ ↦ ℓ from funext fun _ ↦ ℓ.fderiv]
      exact fderiv_const_apply ℓ
    simp [hf2]
  have h0 : ℓ (0 : ℂ) = (0 : ℝ) := map_zero ℓ
  rw [hℓ_eq, TauCeti.leviForm_scalar_comp_apply (f := (ℓ : ℂ → ℝ)) (by simpa [h0] using hF)
    ℓ.contDiff.contDiffAt 1 1, hℓ_lev, h0]
  rw [LinearMap.zero_apply, LinearMap.zero_apply, mul_zero, zero_add, Complex.re_ofReal_mul,
    re_extendRCLike_conj_mul_self, ℓ.fderiv, iteratedDeriv_succ, iteratedDeriv_one]
  simp [ℓ]
  ring

/-- Conformal Gaussian curvature at `0` of a density `h(T) = F (2 * T.re)`. -/
theorem conformalGaussianCurvature_of_re_comp {F : ℝ → ℝ} (hF : ContDiffAt ℝ 2 F (0 : ℝ)) :
    conformalGaussianCurvature (fun w : ℂ ↦ F (2 * w.re)) (0 : ℂ) =
      -2 * (F (0 : ℝ) * deriv (deriv F) (0 : ℝ) - (deriv F (0 : ℝ)) ^ 2) / (F (0 : ℝ)) ^ 3 := by
  rw [conformalGaussianCurvature_def, re_leviForm_of_re_comp hF,
    wirtingerDeriv_of_re_comp (hF.differentiableAt (by norm_num))]
  simp only [Complex.zero_re, mul_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [inv_pow, div_eq_mul_inv]
  ring

private lemma fderiv_norm_sq_complex_apply (z v : ℂ) :
    fderiv ℝ (fun w : ℂ ↦ ‖w‖ ^ 2) z v = 2 * (z.re * v.re + z.im * v.im) := by
  rw [fderiv_norm_sq]
  simp only [Pi.smul_apply, smul_apply, innerSL_apply_apply, Complex.inner,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Squared norm of the `(1, 0)` Wirtinger derivative of a radial function `w ↦ F (‖w‖²)`. -/
theorem norm_sq_wirtingerDeriv_radial {F : ℝ → ℝ} {z : ℂ}
    (hF : DifferentiableAt ℝ F (‖z‖ ^ 2)) :
    ‖TauCeti.wirtingerDeriv (fun w : ℂ ↦ (F (‖w‖ ^ 2) : ℂ)) z 1‖ ^ 2 =
      ‖z‖ ^ 2 * (deriv F (‖z‖ ^ 2)) ^ 2 := by
  have hq : DifferentiableAt ℝ (fun w : ℂ ↦ ‖w‖ ^ 2) z :=
    (contDiff_norm_sq ℝ (n := 2)).contDiffAt.differentiableAt (by norm_num)
  have hcomp : HasFDerivAt (fun w : ℂ ↦ F (‖w‖ ^ 2))
      (deriv F (‖z‖ ^ 2) • fderiv ℝ (fun w : ℂ ↦ ‖w‖ ^ 2) z) z :=
    hF.hasDerivAt.comp_hasFDerivAt z hq.hasFDerivAt
  rw [norm_sq_wirtingerDeriv_ofReal_apply_one hcomp.differentiableAt, hcomp.fderiv]
  simp only [smul_apply, smul_eq_mul, fderiv_norm_sq_complex_apply,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero,
    zero_add]
  have hns : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hns]
  ring

/-- The Levi form of a radial function `w ↦ F (‖w‖²)` at `z` in direction `1` has real part
`F'(‖z‖²) + ‖z‖² F''(‖z‖²)`. -/
theorem re_leviForm_radial {F : ℝ → ℝ} {z : ℂ} (hF : ContDiffAt ℝ 2 F (‖z‖ ^ 2)) :
    (TauCeti.leviForm (fun w : ℂ ↦ F (‖w‖ ^ 2)) z 1 1).re =
      deriv F (‖z‖ ^ 2) + ‖z‖ ^ 2 * deriv (deriv F) (‖z‖ ^ 2) := by
  have hq : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ 2) z := (contDiff_norm_sq ℝ).contDiffAt
  have hlev := TauCeti.leviForm_scalar_comp_apply (f := fun w : ℂ ↦ ‖w‖ ^ 2) hF hq 1 1
  have hqlev : TauCeti.leviForm (fun w : ℂ ↦ ‖w‖ ^ 2) z 1 1 = 1 := by
    rw [Complex.leviForm_norm_sq z]
    simp
  change (TauCeti.leviForm (F ∘ fun w : ℂ ↦ ‖w‖ ^ 2) z 1 1).re = _
  rw [hlev, hqlev, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    re_extendRCLike_conj_mul_self, iteratedDeriv_succ, iteratedDeriv_one]
  simp only [Complex.one_re, mul_one, fderiv_norm_sq_complex_apply, Complex.one_im,
    Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add]
  have hns : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hns]
  ring

/-- Conformal Gaussian curvature of a radial density `h(z) = F (‖z‖²)`. -/
theorem conformalGaussianCurvature_radial {F : ℝ → ℝ} {z : ℂ}
    (hF : ContDiffAt ℝ 2 F (‖z‖ ^ 2)) :
    conformalGaussianCurvature (fun w : ℂ ↦ F (‖w‖ ^ 2)) z =
      -2 * (F (‖z‖ ^ 2) * (deriv F (‖z‖ ^ 2) + ‖z‖ ^ 2 * deriv (deriv F) (‖z‖ ^ 2)) -
        ‖z‖ ^ 2 * (deriv F (‖z‖ ^ 2)) ^ 2) / (F (‖z‖ ^ 2)) ^ 3 := by
  rw [conformalGaussianCurvature_def, re_leviForm_radial hF,
    norm_sq_wirtingerDeriv_radial (hF.differentiableAt (by norm_num)), inv_pow, div_eq_mul_inv]
  ring

/-! ### Pullback Density and Holomorphic Disks -/

section PullbackDensity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Pullback conformal density `T ↦ Re (g (φ T) (φ'(T)) (φ'(T)))` of a Hermitian metric `g`
along a holomorphic disk `φ : ℂ → E`. -/
noncomputable def pullbackDensity (g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (φ : ℂ → E) (T : ℂ) : ℝ :=
  (g (φ T) (deriv φ T) (deriv φ T)).re

/-- Definitional expansion of `pullbackDensity`. -/
theorem pullbackDensity_def (g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (φ : ℂ → E) (T : ℂ) :
    pullbackDensity g φ T = (g (φ T) (deriv φ T) (deriv φ T)).re := by
  rfl

/-- `φ : ℂ → E` is a holomorphic disk in `U` centered at `z` with tangent vector `X` at `0`. -/
def IsHolomorphicDiskAt (U : Set E) (z X : E) (φ : ℂ → E) : Prop :=
  ∃ U₁ : Set ℂ, IsOpen U₁ ∧ (0 : ℂ) ∈ U₁ ∧ MapsTo φ U₁ U ∧ DifferentiableOn ℂ φ U₁ ∧
    φ 0 = z ∧ deriv φ 0 = X

/-- Definitional equality for `IsHolomorphicDiskAt`. -/
theorem isHolomorphicDiskAt_def (U : Set E) (z X : E) (φ : ℂ → E) :
    IsHolomorphicDiskAt U z X φ =
      (∃ U₁ : Set ℂ, IsOpen U₁ ∧ (0 : ℂ) ∈ U₁ ∧ MapsTo φ U₁ U ∧ DifferentiableOn ℂ φ U₁ ∧
        φ 0 = z ∧ deriv φ 0 = X) := by
  rfl

/-- Characterization of `IsHolomorphicDiskAt`. -/
@[simp] theorem isHolomorphicDiskAt_iff {U : Set E} {z X : E} {φ : ℂ → E} :
    IsHolomorphicDiskAt U z X φ ↔
      ∃ U₁ : Set ℂ, IsOpen U₁ ∧ (0 : ℂ) ∈ U₁ ∧ MapsTo φ U₁ U ∧ DifferentiableOn ℂ φ U₁ ∧
        φ 0 = z ∧ deriv φ 0 = X :=
  Iff.rfl

private noncomputable def pullbackMetric (g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (φ : ℂ → E) (T : ℂ) :
    ℂ →ₗ⋆[ℂ] ℂ →ₗ[ℂ] ℂ where
  toFun u :=
    { toFun := fun v ↦ g (φ T) (u • deriv φ T) (v • deriv φ T)
      map_add' := fun v₁ v₂ ↦ by rw [add_smul, map_add]
      map_smul' := fun c v ↦ by simp [mul_assoc] }
  map_add' u₁ u₂ := by
    ext
    simp [add_smul]
  map_smul' c u := by
    ext
    simp [map_smulₛₗ, mul_assoc]

private lemma pullbackMetric_apply (g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (φ : ℂ → E) (T u v : ℂ) :
    pullbackMetric g φ T u v = g (φ T) (u • deriv φ T) (v • deriv φ T) :=
  rfl

private lemma fderiv_apply_one_eq_deriv (φ : ℂ → E) (T : ℂ) :
    fderiv ℂ φ T 1 = deriv φ T :=
  rfl

private lemma fderiv_complex_apply_eq_smul_deriv {φ : ℂ → E} {T : ℂ} (u : ℂ) :
    fderiv ℂ φ T u = u • deriv φ T := by
  rw [← fderiv_apply_one_eq_deriv, ← map_smul, smul_eq_mul, mul_one]

end PullbackDensity

/-! ### Holomorphic Sectional Curvature, Extremal Bounds, and Wu's Theorem -/

section HolomorphicSectionalCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

private lemma pullbackMetric_isKahlerPotentialMetricOn_and_isometry {Φ : E → ℝ}
    {g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ} {U : Set E} {z X : E} {φ : ℂ → E}
    (hg : Complex.IsKahlerPotentialMetricOn Φ g U) (hX : X ≠ 0)
    (hφ : IsHolomorphicDiskAt U z X φ) :
    ∃ U₀ : Set ℂ, (0 : ℂ) ∈ U₀ ∧
      Complex.IsKahlerPotentialMetricOn (Φ ∘ φ) (pullbackMetric g φ) U₀ ∧
      Complex.IsHolomorphicIsometryOn (pullbackMetric g φ) g U₀ U φ := by
  obtain ⟨hU_open, hΦ_c4, hg_eq, hg_pos⟩ := Complex.isKahlerPotentialMetricOn_iff.mp hg
  obtain ⟨U₁, hU₁_open, h0U₁, hmaps₁, hdiff₁, hφ0, hdφ0⟩ := hφ
  have hφ_cinf : ContDiffOn ℂ ⊤ φ U₁ := hdiff₁.contDiffOn_of_finiteDimensional hU₁_open
  have hdφ_cont : ContinuousOn (deriv φ) U₁ := by
    have hfd : ContinuousOn (fderiv ℂ φ) U₁ :=
      (hφ_cinf.fderiv_of_isOpen hU₁_open (m := 1) le_top).continuousOn
    exact (hfd.clm_apply continuousOn_const).congr fun T _ ↦
      (fderiv_apply_one_eq_deriv φ T).symm
  let U₀ : Set ℂ := U₁ ∩ {T : ℂ | deriv φ T ≠ 0}
  have hU₀_open : IsOpen U₀ :=
    hdφ_cont.isOpen_inter_preimage hU₁_open isOpen_compl_singleton
  have h0U₀ : (0 : ℂ) ∈ U₀ := ⟨h0U₁, by simp [hdφ0, hX]⟩
  have hU₀_sub : U₀ ⊆ U₁ := inter_subset_left
  have hmaps₀ : MapsTo φ U₀ U := hmaps₁.mono_left hU₀_sub
  have hdiff₀ : DifferentiableOn ℂ φ U₀ := hdiff₁.mono hU₀_sub
  have hφ_c4 : ContDiffOn ℂ 4 φ U₀ := (hφ_cinf.mono hU₀_sub).of_le le_top
  refine ⟨U₀, h0U₀, Complex.isKahlerPotentialMetricOn_iff.mpr
      ⟨hU₀_open, hΦ_c4.comp (hφ_c4.restrict_scalars ℝ) hmaps₀, ?_, ?_⟩,
    Complex.isHolomorphicIsometryOn_iff.mpr ⟨hmaps₀, hdiff₀, ?_⟩⟩
  · intro T hT
    ext
    have hΦ2 : ContDiffAt ℝ 2 Φ (φ T) :=
      (hΦ_c4.contDiffAt (hU_open.mem_nhds (hmaps₀ hT))).of_le (by norm_num)
    have hφ2 : ContDiffAt ℂ 2 φ T := (hφ_c4.contDiffAt (hU₀_open.mem_nhds hT)).of_le (by norm_num)
    rw [TauCeti.leviForm_comp_apply hΦ2 hφ2 1 1, fderiv_complex_apply_eq_smul_deriv,
      ← hg_eq (φ T) (hmaps₀ hT), pullbackMetric_apply]
  · intro T hT v hv
    rw [pullbackMetric_apply]
    exact hg_pos (φ T) (hmaps₀ hT) (v • deriv φ T) (smul_ne_zero hv hT.2)
  · intro T _ u v
    rw [fderiv_complex_apply_eq_smul_deriv, fderiv_complex_apply_eq_smul_deriv,
      pullbackMetric_apply]

/-- Holomorphic sectional curvature `K_g(z, X) = 2 R_g(z; X, X) / (Re g_z(X, X))²` of a Kähler
metric `g` at `z` in tangent direction `X`. -/
noncomputable def holomorphicSectionalCurvature (g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (z X : E) : ℝ :=
  2 * Complex.kahlerBisectionalCurvature g z X X / ((g z X X).re) ^ 2

/-- Definitional expansion of `holomorphicSectionalCurvature`. -/
theorem holomorphicSectionalCurvature_def (g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (z X : E) :
    holomorphicSectionalCurvature g z X =
      2 * Complex.kahlerBisectionalCurvature g z X X / ((g z X X).re) ^ 2 := by
  rfl

omit [FiniteDimensional ℂ E] in
private lemma sesquilinear_smul_self_re (B : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (c : ℂ) (X : E) :
    (B (c • X) (c • X)).re = ‖c‖ ^ 2 * (B X X).re := by
  have h1 : B (c • X) (c • X) = ((‖c‖ ^ 2 : ℝ) : ℂ) * B X X := by
    simp only [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1, Complex.re_ofReal_mul]

/-- Scale invariance of `holomorphicSectionalCurvature` in the tangent vector `X`. -/
theorem holomorphicSectionalCurvature_smul (g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (z X : E)
    {c : ℂ} (hc : c ≠ 0) :
    holomorphicSectionalCurvature g z (c • X) = holomorphicSectionalCurvature g z X := by
  have hfn : (fun w ↦ (g w (c • X) (c • X)).re) = (‖c‖ ^ 2 : ℝ) • fun w ↦ (g w X X).re :=
    funext fun w ↦ sesquilinear_smul_self_re (g w) c X
  have hlev : (TauCeti.leviForm (fun w ↦ (g w (c • X) (c • X)).re) z (c • X) (c • X)).re =
      ‖c‖ ^ 4 * (TauCeti.leviForm (fun w ↦ (g w X X).re) z X X).re := by
    rw [hfn, TauCeti.leviForm_smul]
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [Complex.re_ofReal_mul, sesquilinear_smul_self_re]
    ring
  have hchr : (g z (Complex.kahlerChristoffel g z (c • X) (c • X))
      (Complex.kahlerChristoffel g z (c • X) (c • X))).re =
      ‖c‖ ^ 4 * (g z (Complex.kahlerChristoffel g z X X)
        (Complex.kahlerChristoffel g z X X)).re := by
    rw [Complex.kahlerChristoffel_smul_left, Complex.kahlerChristoffel_smul_right, smul_smul,
      sesquilinear_smul_self_re, norm_mul]
    ring
  have hbis : Complex.kahlerBisectionalCurvature g z (c • X) (c • X) =
      ‖c‖ ^ 4 * Complex.kahlerBisectionalCurvature g z X X := by
    rw [Complex.kahlerBisectionalCurvature_def, Complex.kahlerBisectionalCurvature_def,
      hlev, hchr]
    ring
  have hden : ((g z (c • X) (c • X)).re) ^ 2 = ‖c‖ ^ 4 * ((g z X X).re) ^ 2 := by
    rw [sesquilinear_smul_self_re]
    ring
  have hc4 : ‖c‖ ^ 4 ≠ 0 := pow_ne_zero 4 (norm_ne_zero_iff.mpr hc)
  rw [holomorphicSectionalCurvature_def, holomorphicSectionalCurvature_def, hbis, hden,
    ← mul_assoc, mul_comm (2 : ℝ) (‖c‖ ^ 4), mul_assoc, mul_div_mul_left _ _ hc4]

/-- Supremum `K^+_g(z)` of holomorphic sectional curvatures of `g` at `z` over nonzero vectors. -/
noncomputable def maxHolomorphicSectionalCurvature (g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (z : E) : ℝ :=
  sSup ((fun X ↦ holomorphicSectionalCurvature g z X) '' {X : E | X ≠ 0})

/-- Definitional expansion of `maxHolomorphicSectionalCurvature`. -/
theorem maxHolomorphicSectionalCurvature_def (g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (z : E) :
    maxHolomorphicSectionalCurvature g z =
      sSup ((fun X ↦ holomorphicSectionalCurvature g z X) '' {X : E | X ≠ 0}) := by
  rfl

/-- Infimum `K^-_g(z)` of holomorphic sectional curvatures of `g` at `z` over nonzero vectors. -/
noncomputable def minHolomorphicSectionalCurvature (g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (z : E) : ℝ :=
  sInf ((fun X ↦ holomorphicSectionalCurvature g z X) '' {X : E | X ≠ 0})

/-- Definitional expansion of `minHolomorphicSectionalCurvature`. -/
theorem minHolomorphicSectionalCurvature_def (g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (z : E) :
    minHolomorphicSectionalCurvature g z =
      sInf ((fun X ↦ holomorphicSectionalCurvature g z X) '' {X : E | X ≠ 0}) := by
  rfl

private lemma continuous_sum_finset {ι X M : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sesquilinear_basis_expand (B : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (x y : E) :
    B x y = ∑ i, ∑ j,
      conj (inner ℂ (stdOrthonormalBasis ℂ E i) x) *
        (inner ℂ (stdOrthonormalBasis ℂ E j) y *
          B (stdOrthonormalBasis ℂ E i) (stdOrthonormalBasis ℂ E j)) := by
  let b := stdOrthonormalBasis ℂ E
  have hx : B x y = ∑ i, conj (inner ℂ (b i) x) * B (b i) y := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [b.repr_apply_apply, map_sum, LinearMap.sum_apply, map_smulₛₗ,
      LinearMap.smul_apply, smul_eq_mul]
  rw [hx]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => arg 2; rw [← b.sum_repr y]
  simp only [b.repr_apply_apply, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  rfl

private lemma continuous_sesquilinear_pair (B : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) :
    Continuous (fun p : E × E ↦ B p.1 p.2) := by
  let b := stdOrthonormalBasis ℂ E
  rw [show (fun p : E × E ↦ B p.1 p.2) = fun p ↦ ∑ i, ∑ j,
      conj (inner ℂ (b i) p.1) * (inner ℂ (b j) p.2 * B (b i) (b j)) from
    funext fun p ↦ sesquilinear_basis_expand B p.1 p.2]
  refine continuous_sum_finset Finset.univ fun i _ ↦ continuous_sum_finset Finset.univ fun j _ ↦ ?_
  have h1 : Continuous (fun p : E × E ↦ conj (inner ℂ (b i) p.1)) :=
    Complex.continuous_conj.comp ((innerSL ℂ (b i)).continuous.comp continuous_fst)
  have h2 : Continuous (fun p : E × E ↦ inner ℂ (b j) p.2) :=
    (innerSL ℂ (b j)).continuous.comp continuous_snd
  exact h1.mul (h2.mul continuous_const)

omit [FiniteDimensional ℂ E] in
private lemma contDiffAt_metric_apply {Φ : E → ℝ} {g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ} {U : Set E}
    (hg : Complex.IsKahlerPotentialMetricOn Φ g U) {z : E} (hz : z ∈ U) (u v : E) :
    ContDiffAt ℝ 2 (fun w ↦ g w u v) z := by
  obtain ⟨hU_open, hΦ_c4, hg_eq, _⟩ := Complex.isKahlerPotentialMetricOn_iff.mp hg
  have hD2 : ContDiffAt ℝ 2 (fun w ↦ fderiv ℝ (fderiv ℝ Φ) w) z :=
    ((hΦ_c4.contDiffAt (hU_open.mem_nhds hz)).fderiv_right (m := 3)
      (by norm_num)).fderiv_right le_rfl
  have hc (a b : E) : ContDiffAt ℝ 2 (fun w ↦ (fderiv ℝ (fderiv ℝ Φ) w a b : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z
      ((hD2.clm_apply contDiffAt_const).clm_apply contDiffAt_const)
  have hev : (fun w ↦ g w u v) =ᶠ[𝓝 z] fun w ↦
      (4 : ℂ)⁻¹ * (((fderiv ℝ (fderiv ℝ Φ) w u v : ℂ) +
        (fderiv ℝ (fderiv ℝ Φ) w (Complex.I • u) (Complex.I • v) : ℂ)) +
        Complex.I * ((fderiv ℝ (fderiv ℝ Φ) w (Complex.I • u) v : ℂ) -
          (fderiv ℝ (fderiv ℝ Φ) w u (Complex.I • v) : ℂ))) :=
    eventually_of_mem (hU_open.mem_nhds hz) fun w hw ↦ by
      dsimp only
      rw [hg_eq w hw, TauCeti.leviForm_def, LinearMap.BilinForm.leviForm_apply]
      simp
  exact (contDiffAt_const.mul
    (((hc u v).add (hc (Complex.I • u) (Complex.I • v))).add
      (contDiffAt_const.mul
        ((hc (Complex.I • u) v).sub (hc u (Complex.I • v)))))).congr_of_eventuallyEq hev

/-- Continuity of `X ↦ holomorphicSectionalCurvature g z X` on nonzero tangent vectors. -/
theorem continuousOn_holomorphicSectionalCurvature {Φ : E → ℝ} {g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ}
    {U : Set E} (hg : Complex.IsKahlerPotentialMetricOn Φ g U) {z : E} (hz : z ∈ U) :
    ContinuousOn (fun X ↦ holomorphicSectionalCurvature g z X) {X : E | X ≠ 0} := by
  obtain ⟨_, _, _, hg_pos⟩ := Complex.isKahlerPotentialMetricOn_iff.mp hg
  let b := stdOrthonormalBasis ℂ E
  have hdiff (w v : E) : DifferentiableAt ℝ (fun y ↦ g y w v) z :=
    (contDiffAt_metric_apply hg hz w v).differentiableAt (by norm_num)
  have hchr_sum (u v : E) : Complex.kahlerChristoffel g z u v =
      ∑ i, ∑ j, (inner ℂ (b i) u * inner ℂ (b j) v) •
        Complex.kahlerChristoffel g z (b i) (b j) := by
    have hsum_left {ι : Type} (s : Finset ι) (c : ι → ℂ) (x : ι → E) (y : E) :
        Complex.kahlerChristoffel g z (∑ i ∈ s, c i • x i) y =
          ∑ i ∈ s, c i • Complex.kahlerChristoffel g z (x i) y := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.kahlerChristoffel_add_left,
          Complex.kahlerChristoffel_smul_left, ih]
    have hsum_right {ι : Type} (s : Finset ι) (c : ι → ℂ) (x : ι → E) (y : E) :
        Complex.kahlerChristoffel g z y (∑ j ∈ s, c j • x j) =
          ∑ j ∈ s, c j • Complex.kahlerChristoffel g z y (x j) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          Complex.kahlerChristoffel_add_right (fun w ↦ hdiff w _) (fun w ↦ hdiff w _),
          Complex.kahlerChristoffel_smul_right, ih]
    conv_lhs => rw [← b.sum_repr u]
    rw [hsum_left Finset.univ (fun i ↦ (b.repr u).ofLp i) (fun i ↦ b i) v]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [← b.sum_repr v]
    rw [hsum_right Finset.univ (fun j ↦ (b.repr v).ofLp j) (fun j ↦ b j) (b i), Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [b.repr_apply_apply, smul_smul]
  have hchr_cont : Continuous (fun X ↦ Complex.kahlerChristoffel g z X X) := by
    rw [show (fun X ↦ Complex.kahlerChristoffel g z X X) = fun X ↦
        ∑ i, ∑ j, (inner ℂ (b i) X * inner ℂ (b j) X) •
          Complex.kahlerChristoffel g z (b i) (b j) from funext fun X ↦ hchr_sum X X]
    exact continuous_sum_finset Finset.univ fun i _ ↦ continuous_sum_finset Finset.univ fun j _ ↦
      (((innerSL ℂ (b i)).continuous).mul ((innerSL ℂ (b j)).continuous)).smul continuous_const
  have hgΓ_cont : Continuous (fun X ↦
      (g z (Complex.kahlerChristoffel g z X X) (Complex.kahlerChristoffel g z X X)).re) :=
    Complex.continuous_re.comp
      ((continuous_sesquilinear_pair (g z)).comp (hchr_cont.prodMk hchr_cont))
  have hcd_re (i j) : ContDiffAt ℝ 2 (fun w ↦ (g w (b i) (b j)).re) z :=
    Complex.reCLM.contDiff.contDiffAt.comp z (contDiffAt_metric_apply hg hz (b i) (b j))
  have hcd_im (i j) : ContDiffAt ℝ 2 (fun w ↦ (g w (b i) (b j)).im) z :=
    Complex.imCLM.contDiff.contDiffAt.comp z (contDiffAt_metric_apply hg hz (b i) (b j))
  let cr (i j) (X : E) : ℝ := (conj (inner ℂ (b i) X) * inner ℂ (b j) X).re
  let ci (i j) (X : E) : ℝ := (conj (inner ℂ (b i) X) * inner ℂ (b j) X).im
  have hlev_expand (X : E) :
      TauCeti.leviForm (fun w ↦ (g w X X).re) z X X =
        ∑ i, ∑ j, ((cr i j X : ℂ) * TauCeti.leviForm (fun w ↦ (g w (b i) (b j)).re) z X X -
          (ci i j X : ℂ) * TauCeti.leviForm (fun w ↦ (g w (b i) (b j)).im) z X X) := by
    let term (i j) : E → ℝ := fun w ↦
      cr i j X * (g w (b i) (b j)).re + (-(ci i j X)) * (g w (b i) (b j)).im
    have hfn : (fun w ↦ (g w X X).re) = ∑ i, ∑ j, term i j := by
      ext w
      rw [sesquilinear_basis_expand (g w) X X]
      simp only [Finset.sum_apply, Complex.re_sum, neg_mul, ← sub_eq_add_neg, term, cr, ci]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, Complex.mul_re]
    have hterm_cd (i j) : ContDiffAt ℝ 2 (term i j) z :=
      (contDiffAt_const.mul (hcd_re i j)).add (contDiffAt_const.mul (hcd_im i j))
    have hrow_cd (i) : ContDiffAt ℝ 2 (∑ j, term i j) z := by
      simpa only [Finset.sum_fn] using ContDiffAt.sum fun j _ ↦ hterm_cd i j
    rw [hfn, TauCeti.leviForm_sum Finset.univ (fun i _ ↦ hrow_cd i)]
    simp only [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TauCeti.leviForm_sum Finset.univ (fun j _ ↦ hterm_cd i j)]
    simp only [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm_eq : term i j =
        (cr i j X • fun w ↦ (g w (b i) (b j)).re) +
          (-(ci i j X) • fun w ↦ (g w (b i) (b j)).im) :=
      funext fun w ↦ rfl
    have hsmul_re : ContDiffAt ℝ 2 (cr i j X • fun w ↦ (g w (b i) (b j)).re) z :=
      (hcd_re i j).const_smul (cr i j X)
    have hsmul_im : ContDiffAt ℝ 2 (-(ci i j X) • fun w ↦ (g w (b i) (b j)).im) z :=
      (hcd_im i j).const_smul (-(ci i j X))
    rw [hterm_eq, TauCeti.leviForm_add hsmul_re hsmul_im, TauCeti.leviForm_smul,
      TauCeti.leviForm_smul]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Complex.ofReal_neg,
      neg_mul, ← sub_eq_add_neg]
  have hlev_cont : Continuous (fun X ↦ (TauCeti.leviForm (fun w ↦ (g w X X).re) z X X).re) := by
    rw [show (fun X ↦ (TauCeti.leviForm (fun w ↦ (g w X X).re) z X X).re) = fun X ↦
        (∑ i, ∑ j, ((cr i j X : ℂ) * TauCeti.leviForm (fun w ↦ (g w (b i) (b j)).re) z X X -
          (ci i j X : ℂ) * TauCeti.leviForm (fun w ↦ (g w (b i) (b j)).im) z X X)).re from
      funext fun X ↦ congrArg Complex.re (hlev_expand X)]
    refine Complex.continuous_re.comp (continuous_sum_finset Finset.univ fun i _ ↦
      continuous_sum_finset Finset.univ fun j _ ↦ ?_)
    have hprod_cont : Continuous (fun X ↦ conj (inner ℂ (b i) X) * inner ℂ (b j) X) :=
      (Complex.continuous_conj.comp (innerSL ℂ (b i)).continuous).mul (innerSL ℂ (b j)).continuous
    have hcr_cont : Continuous (fun X ↦ (cr i j X : ℂ)) :=
      Complex.continuous_ofReal.comp (Complex.continuous_re.comp hprod_cont)
    have hci_cont : Continuous (fun X ↦ (ci i j X : ℂ)) :=
      Complex.continuous_ofReal.comp (Complex.continuous_im.comp hprod_cont)
    have hLr_cont : Continuous (fun X ↦
        TauCeti.leviForm (fun w ↦ (g w (b i) (b j)).re) z X X) :=
      (continuous_sesquilinear_pair _).comp (continuous_id.prodMk continuous_id)
    have hLi_cont : Continuous (fun X ↦
        TauCeti.leviForm (fun w ↦ (g w (b i) (b j)).im) z X X) :=
      (continuous_sesquilinear_pair _).comp (continuous_id.prodMk continuous_id)
    exact (hcr_cont.mul hLr_cont).sub (hci_cont.mul hLi_cont)
  have hnum_cont : Continuous (fun X ↦ 2 * Complex.kahlerBisectionalCurvature g z X X) := by
    rw [show (fun X ↦ 2 * Complex.kahlerBisectionalCurvature g z X X) = fun X ↦
        2 * (-(TauCeti.leviForm (fun w ↦ (g w X X).re) z X X).re +
          (g z (Complex.kahlerChristoffel g z X X) (Complex.kahlerChristoffel g z X X)).re) from
      funext fun X ↦ by rw [Complex.kahlerBisectionalCurvature_def]]
    exact continuous_const.mul (hlev_cont.neg.add hgΓ_cont)
  have hden_cont : Continuous (fun X ↦ ((g z X X).re) ^ 2) :=
    (Complex.continuous_re.comp
      ((continuous_sesquilinear_pair (g z)).comp (continuous_id.prodMk continuous_id))).pow 2
  rw [show (fun X ↦ holomorphicSectionalCurvature g z X) = fun X ↦
      2 * Complex.kahlerBisectionalCurvature g z X X / ((g z X X).re) ^ 2 from
    funext fun X ↦ holomorphicSectionalCurvature_def g z X]
  refine hnum_cont.continuousOn.div hden_cont.continuousOn fun X hX ↦ ?_
  exact pow_ne_zero 2 (hg_pos z hz X hX).ne'

private lemma image_holomorphicSectionalCurvature_eq_sphere (g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (z : E) :
    (fun X ↦ holomorphicSectionalCurvature g z X) '' {X : E | X ≠ 0} =
      (fun X ↦ holomorphicSectionalCurvature g z X) '' sphere (0 : E) 1 := by
  ext y
  constructor
  · rintro ⟨X, hX, rfl⟩
    let c : ℂ := ((‖X‖⁻¹ : ℝ) : ℂ)
    have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hX))
    refine ⟨c • X, ?_, holomorphicSectionalCurvature_smul g z X hc⟩
    rw [mem_sphere_zero_iff_norm, norm_smul]
    simp only [c, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg X)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hX)]
  · rintro ⟨X, hX, rfl⟩
    refine ⟨X, ?_, rfl⟩
    intro h0
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hX
    exact zero_ne_one hX

/-- The set of holomorphic sectional curvatures of `g` at `z` is bounded above. -/
theorem bddAbove_holomorphicSectionalCurvature {Φ : E → ℝ} {g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ}
    {U : Set E} (hg : Complex.IsKahlerPotentialMetricOn Φ g U) {z : E} (hz : z ∈ U) :
    BddAbove ((fun X ↦ holomorphicSectionalCurvature g z X) '' {X : E | X ≠ 0}) := by
  rw [image_holomorphicSectionalCurvature_eq_sphere]
  have hsub : sphere (0 : E) 1 ⊆ {X : E | X ≠ 0} := fun X hX h0 ↦ by
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hX
    exact zero_ne_one hX
  exact ((isCompact_sphere (0 : E) 1).image_of_continuousOn
    ((continuousOn_holomorphicSectionalCurvature hg hz).mono hsub)).bddAbove

/-- The set of holomorphic sectional curvatures of `g` at `z` is bounded below. -/
theorem bddBelow_holomorphicSectionalCurvature {Φ : E → ℝ} {g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ}
    {U : Set E} (hg : Complex.IsKahlerPotentialMetricOn Φ g U) {z : E} (hz : z ∈ U) :
    BddBelow ((fun X ↦ holomorphicSectionalCurvature g z X) '' {X : E | X ≠ 0}) := by
  rw [image_holomorphicSectionalCurvature_eq_sphere]
  have hsub : sphere (0 : E) 1 ⊆ {X : E | X ≠ 0} := fun X hX h0 ↦ by
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hX
    exact zero_ne_one hX
  exact ((isCompact_sphere (0 : E) 1).image_of_continuousOn
    ((continuousOn_holomorphicSectionalCurvature hg hz).mono hsub)).bddBelow

/-- Every holomorphic sectional curvature `K_g(z, X)` is at most `K^+_g(z)`. -/
theorem holomorphicSectionalCurvature_le_max {Φ : E → ℝ} {g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ}
    {U : Set E} (hg : Complex.IsKahlerPotentialMetricOn Φ g U) {z : E} (hz : z ∈ U)
    {X : E} (hX : X ≠ 0) :
    holomorphicSectionalCurvature g z X ≤ maxHolomorphicSectionalCurvature g z :=
  le_csSup (bddAbove_holomorphicSectionalCurvature hg hz) ⟨X, hX, rfl⟩

/-- `K^-_g(z)` is at most every holomorphic sectional curvature `K_g(z, X)`. -/
theorem min_le_holomorphicSectionalCurvature {Φ : E → ℝ} {g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ}
    {U : Set E} (hg : Complex.IsKahlerPotentialMetricOn Φ g U) {z : E} (hz : z ∈ U)
    {X : E} (hX : X ≠ 0) :
    minHolomorphicSectionalCurvature g z ≤ holomorphicSectionalCurvature g z X :=
  csInf_le (bddBelow_holomorphicSectionalCurvature hg hz) ⟨X, hX, rfl⟩

/-- **Curvature-decreasing property for holomorphic disks**: the Gaussian curvature at `0` of
the pullback metric along any nonsingular holomorphic disk through `z` tangent to `X` is at most
`K_g(z, X)`. -/
theorem conformalGaussianCurvature_pullback_le {Φ : E → ℝ} {g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ}
    {U : Set E} (hg : Complex.IsKahlerPotentialMetricOn Φ g U) {z X : E}
    (hX : X ≠ 0) {φ : ℂ → E} (hφ : IsHolomorphicDiskAt U z X φ) :
    conformalGaussianCurvature (pullbackDensity g φ) 0 ≤
      holomorphicSectionalCurvature g z X := by
  obtain ⟨U₀, h0U₀, hg₀, hiso⟩ := pullbackMetric_isKahlerPotentialMetricOn_and_isometry hg hX hφ
  obtain ⟨_, _, _, _, _, hφ0, hdφ0⟩ := hφ
  have hh : ∀ ζ ∈ U₀, pullbackDensity g φ ζ = (pullbackMetric g φ ζ 1 1).re := fun ζ _ ↦ by
    rw [pullbackDensity_def, pullbackMetric_apply, one_smul]
  rw [conformalGaussianCurvature_eq_kahlerBisectionalCurvature hg₀ h0U₀ hh,
    holomorphicSectionalCurvature_def, pullbackDensity_def, hφ0, hdφ0]
  have hle := hiso.kahlerBisectionalCurvature_le hg₀ hg h0U₀ 1 1
  rw [hφ0, fderiv_complex_apply_eq_smul_deriv, one_smul, hdφ0] at hle
  have hden : 0 ≤ ((g z X X).re) ^ 2 := sq_nonneg _
  exact div_le_div_of_nonneg_right (by linarith) hden

/-- **Attainment of holomorphic sectional curvature by a quadratic osculating disk**:
the explicit quadratic disk `φ(T) = z + T • X - (2⁻¹ * T²) • Γ_z(X, X)` is a holomorphic disk
at `(z, X)` whose pullback Gaussian curvature at `0` equals `K_g(z, X)`. -/
theorem exists_holomorphicDiskAt_attaining_curvature {Φ : E → ℝ} {g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ}
    {U : Set E} (hg : Complex.IsKahlerPotentialMetricOn Φ g U) {z X : E}
    (hz : z ∈ U) (hX : X ≠ 0) :
    let φ : ℂ → E := fun T ↦
      z + T • X - ((2 : ℂ)⁻¹ * T ^ 2) • Complex.kahlerChristoffel g z X X
    IsHolomorphicDiskAt U z X φ ∧
      conformalGaussianCurvature (pullbackDensity g φ) 0 =
        holomorphicSectionalCurvature g z X := by
  intro φ
  obtain ⟨hU_open, _, _, _⟩ := Complex.isKahlerPotentialMetricOn_iff.mp hg
  let Γ : E := Complex.kahlerChristoffel g z X X
  have hdφ_has (T : ℂ) : HasDerivAt φ (X - T • Γ) T := by
    have h1 : HasDerivAt (fun w : ℂ ↦ z + w • X) X T := by
      simpa using (hasDerivAt_const T z).fun_add ((hasDerivAt_id T).smul_const X)
    have h2 : HasDerivAt (fun w : ℂ ↦ ((2 : ℂ)⁻¹ * w ^ 2) • Γ) (T • Γ) T := by
      have hpow : HasDerivAt (fun w : ℂ ↦ (2 : ℂ)⁻¹ * w ^ 2) T T := by
        have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * T) T := by
          simpa using hasDerivAt_pow 2 T
        convert hsq.const_mul (2 : ℂ)⁻¹ using 1
        ring
      exact hpow.smul_const Γ
    exact h1.fun_sub h2
  have hφ_diff : Differentiable ℂ φ := fun T ↦ (hdφ_has T).differentiableAt
  have hdφ_eq : deriv φ = fun T ↦ X - T • Γ := funext fun T ↦ (hdφ_has T).deriv
  have hφ0 : φ 0 = z := by simp [φ]
  have hdφ0 : deriv φ 0 = X := by simp [hdφ_eq]
  have hdisk : IsHolomorphicDiskAt U z X φ := by
    refine ⟨φ ⁻¹' U, hU_open.preimage hφ_diff.continuous, ?_, mapsTo_preimage φ U,
      hφ_diff.differentiableOn, hφ0, hdφ0⟩
    simp [hφ0, hz]
  refine ⟨hdisk, ?_⟩
  obtain ⟨U₀, h0U₀, hg₀, hiso⟩ :=
    pullbackMetric_isKahlerPotentialMetricOn_and_isometry hg hX hdisk
  have hh : ∀ ζ ∈ U₀, pullbackDensity g φ ζ = (pullbackMetric g φ ζ 1 1).re := fun ζ _ ↦ by
    rw [pullbackDensity_def, pullbackMetric_apply, one_smul]
  rw [conformalGaussianCurvature_eq_kahlerBisectionalCurvature hg₀ h0U₀ hh,
    holomorphicSectionalCurvature_def, pullbackDensity_def, hφ0, hdφ0]
  have hgauss := hiso.re_holomorphicSecondFundForm_self_eq hg₀ hg h0U₀ 1 1
  rw [hφ0, fderiv_complex_apply_eq_smul_deriv, one_smul, hdφ0] at hgauss
  have hd2_apply : fderiv ℂ (fderiv ℂ φ) 0 1 1 = -Γ := by
    have hfd_eq : (fun T ↦ fderiv ℂ φ T 1) = fun T ↦ X - T • Γ :=
      funext fun T ↦ by rw [fderiv_apply_one_eq_deriv, hdφ_eq]
    have hlin : HasDerivAt (fun T : ℂ ↦ X - T • Γ) (-Γ) 0 := by
      simpa using (hasDerivAt_const (0 : ℂ) X).fun_sub ((hasDerivAt_id (0 : ℂ)).smul_const Γ)
    have hφ_c2 : ContDiffAt ℂ 2 φ 0 :=
      (hφ_diff.differentiableOn.contDiffOn_of_finiteDimensional isOpen_univ).contDiffAt
        Filter.univ_mem |>.of_le le_top
    have hfderiv_apply := (hφ_c2.hasFDerivAt_fderiv_apply le_rfl (1 : ℂ)).fderiv
    have h1 := congr($hfderiv_apply (1 : ℂ))
    rw [hfd_eq, fderiv_apply_one_eq_deriv, hlin.deriv] at h1
    exact h1.symm
  let Γ₁ : ℂ := Complex.kahlerChristoffel (pullbackMetric g φ) 0 1 1
  have hσ_eq : Complex.holomorphicSecondFundForm (pullbackMetric g φ) g φ 0 1 1 =
      fderiv ℂ φ 0 (-Γ₁) := by
    rw [Complex.holomorphicSecondFundForm_def, hd2_apply, hφ0,
      fderiv_complex_apply_eq_smul_deriv, one_smul, hdφ0, map_neg]
    simp only [Γ, Γ₁, neg_add_cancel, zero_sub]
  have hσ_zero : (g z (Complex.holomorphicSecondFundForm (pullbackMetric g φ) g φ 0 1 1)
      (Complex.holomorphicSecondFundForm (pullbackMetric g φ) g φ 0 1 1)).re = 0 := by
    have horth := hiso.holomorphicSecondFundForm_orthog_left hg₀ hg h0U₀ (-Γ₁) 1 1
    rw [hφ0, ← hσ_eq] at horth
    rw [horth, Complex.zero_re]
  have hbis_eq : Complex.kahlerBisectionalCurvature (pullbackMetric g φ) 0 1 1 =
      Complex.kahlerBisectionalCurvature g z X X := by
    linarith
  rw [hbis_eq]

/-- **Wu's characterization of holomorphic sectional curvature**: `K_g(z, X)` equals the
supremum of Gaussian curvatures at `0` of pullbacks along holomorphic disks through `z`
tangent to `X`. -/
theorem holomorphicSectionalCurvature_eq_sSup_disks {Φ : E → ℝ} {g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ}
    {U : Set E} (hg : Complex.IsKahlerPotentialMetricOn Φ g U) {z X : E}
    (hz : z ∈ U) (hX : X ≠ 0) :
    holomorphicSectionalCurvature g z X =
      sSup {c : ℝ | ∃ φ, IsHolomorphicDiskAt U z X φ ∧
        c = conformalGaussianCurvature (pullbackDensity g φ) 0} := by
  obtain ⟨hmem_disk, hmem_eq⟩ := exists_holomorphicDiskAt_attaining_curvature hg hz hX
  have hgr : IsGreatest
      {c : ℝ | ∃ φ, IsHolomorphicDiskAt U z X φ ∧
        c = conformalGaussianCurvature (pullbackDensity g φ) 0}
      (holomorphicSectionalCurvature g z X) := by
    refine ⟨⟨_, hmem_disk, hmem_eq.symm⟩, ?_⟩
    rintro c ⟨φ, hφ, rfl⟩
    exact conformalGaussianCurvature_pullback_le hg hX hφ
  exact hgr.csSup_eq.symm

/-- The pullback Gaussian curvature at `0` along any holomorphic disk through `z` with nonzero
velocity is bounded above by `K^+_g(z)`. -/
theorem conformalGaussianCurvature_pullback_le_max {Φ : E → ℝ} {g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ}
    {U : Set E} (hg : Complex.IsKahlerPotentialMetricOn Φ g U) {z X : E}
    (hz : z ∈ U) (hX : X ≠ 0) {φ : ℂ → E} (hφ : IsHolomorphicDiskAt U z X φ) :
    conformalGaussianCurvature (pullbackDensity g φ) 0 ≤
      maxHolomorphicSectionalCurvature g z :=
  (conformalGaussianCurvature_pullback_le hg hX hφ).trans
    (holomorphicSectionalCurvature_le_max hg hz hX)

/-! ### Unitary / Complex Linear Isometry Invariance -/

/-- Invariance of holomorphic sectional curvature under complex linear isometries preserving
the domain `U` and the Kähler metric `g`. -/
theorem holomorphicSectionalCurvature_linearIsometryEquiv {Φ : E → ℝ}
    {g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ} {U : Set E}
    (hg : Complex.IsKahlerPotentialMetricOn Φ g U) {z : E} (hz : z ∈ U) (X : E)
    (L : E ≃ₗᵢ[ℂ] E) (hLU : MapsTo L U U) (hLsymmU : MapsTo L.symm U U)
    (hLg : ∀ w ∈ U, ∀ u v : E, g (L w) (L u) (L v) = g w u v) :
    holomorphicSectionalCurvature g (L z) (L X) = holomorphicSectionalCurvature g z X := by
  have hLfd (w : E) : fderiv ℂ (L : E → E) w = L.toContinuousLinearEquiv.toContinuousLinearMap :=
    L.toContinuousLinearEquiv.toContinuousLinearMap.fderiv
  have hbihol : Complex.IsBiholomorphicOn (L : E → E) U U :=
    Complex.IsBiholomorphicOn.of_inv
      L.toContinuousLinearEquiv.toContinuousLinearMap.differentiable.differentiableOn
      L.symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiable.differentiableOn
      hLU hLsymmU (fun w _ ↦ L.symm_apply_apply w) (fun w _ ↦ L.apply_symm_apply w)
  have hiso : Complex.IsHolomorphicIsometryOn g g U U L :=
    Complex.isHolomorphicIsometryOn_iff.mpr
      ⟨hLU, L.toContinuousLinearEquiv.toContinuousLinearMap.differentiable.differentiableOn,
        fun w hw u v ↦ by rw [hLfd w]; exact hLg w hw u v⟩
  have hbis := hbihol.kahlerBisectionalCurvature_eq hg hg hiso hz X X
  rw [hLfd z] at hbis
  change Complex.kahlerBisectionalCurvature g (L z) (L X) (L X) =
    Complex.kahlerBisectionalCurvature g z X X at hbis
  rw [holomorphicSectionalCurvature_def, holomorphicSectionalCurvature_def, hbis, hLg z hz X X]

/-- Invariance of `K^+_g` under complex linear isometries preserving `U` and `g`. -/
theorem maxHolomorphicSectionalCurvature_linearIsometryEquiv {Φ : E → ℝ}
    {g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ} {U : Set E}
    (hg : Complex.IsKahlerPotentialMetricOn Φ g U) {z : E} (hz : z ∈ U)
    (L : E ≃ₗᵢ[ℂ] E) (hLU : MapsTo L U U) (hLsymmU : MapsTo L.symm U U)
    (hLg : ∀ w ∈ U, ∀ u v : E, g (L w) (L u) (L v) = g w u v) :
    maxHolomorphicSectionalCurvature g (L z) = maxHolomorphicSectionalCurvature g z := by
  rw [maxHolomorphicSectionalCurvature_def, maxHolomorphicSectionalCurvature_def]
  congr 1
  ext y
  constructor
  · rintro ⟨Y, hY, rfl⟩
    refine ⟨L.symm Y, fun h0 ↦ hY (by simpa using congrArg L h0), ?_⟩
    dsimp only
    rw [← holomorphicSectionalCurvature_linearIsometryEquiv hg hz (L.symm Y) L hLU hLsymmU hLg,
      L.apply_symm_apply]
  · rintro ⟨X, hX, rfl⟩
    refine ⟨L X, fun h0 ↦ hX (L.injective (by simpa using h0)), ?_⟩
    exact holomorphicSectionalCurvature_linearIsometryEquiv hg hz X L hLU hLsymmU hLg

/-- Invariance of `K^-_g` under complex linear isometries preserving `U` and `g`. -/
theorem minHolomorphicSectionalCurvature_linearIsometryEquiv {Φ : E → ℝ}
    {g : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ} {U : Set E}
    (hg : Complex.IsKahlerPotentialMetricOn Φ g U) {z : E} (hz : z ∈ U)
    (L : E ≃ₗᵢ[ℂ] E) (hLU : MapsTo L U U) (hLsymmU : MapsTo L.symm U U)
    (hLg : ∀ w ∈ U, ∀ u v : E, g (L w) (L u) (L v) = g w u v) :
    minHolomorphicSectionalCurvature g (L z) = minHolomorphicSectionalCurvature g z := by
  rw [minHolomorphicSectionalCurvature_def, minHolomorphicSectionalCurvature_def]
  congr 1
  ext y
  constructor
  · rintro ⟨Y, hY, rfl⟩
    refine ⟨L.symm Y, fun h0 ↦ hY (by simpa using congrArg L h0), ?_⟩
    dsimp only
    rw [← holomorphicSectionalCurvature_linearIsometryEquiv hg hz (L.symm Y) L hLU hLsymmU hLg,
      L.apply_symm_apply]
  · rintro ⟨X, hX, rfl⟩
    refine ⟨L X, fun h0 ↦ hX (L.injective (by simpa using h0)), ?_⟩
    exact holomorphicSectionalCurvature_linearIsometryEquiv hg hz X L hLU hLsymmU hLg

end HolomorphicSectionalCurvature

end Papers.arxiv_2007_09491
