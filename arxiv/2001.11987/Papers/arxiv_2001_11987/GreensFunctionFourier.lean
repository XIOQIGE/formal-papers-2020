module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. Grzesik, "How $Not$ to Compute a
   Fourier Transform", arXiv:2001.11987 (v1), https://arxiv.org/abs/2001.11987. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Papers.arxiv_2001_11987.Defs
public import Papers.arxiv_2001_11987.GreensFunction

import PaperLib.Analysis.CylinderFunction.Hankel
import PaperLib.Analysis.Fourier.HankelTransform
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Prod
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic

/-!
# Section 4 (Part 2): 1D Fourier Transform `G̃(w, y)` and Reduced 1D PDE (Eqs. (21)–(22))

Formalization of Part 2 of Section 4 (Equations (21)–(22)) of *How Not to Compute a Fourier
Transform* (`arXiv:2001.11987v1`), establishing:

1. **Integrability, Uniform Boundedness, and Continuity (Eq. (21))**:
   for `Im k < 0` and `StripDomain k w`, `helmholtzGreen1DFourier k w` admits a uniform
   in-`y` integrable `ℝ`-majorant, hence is continuous and bounded on `ℝ` and induces a tempered
   distribution `helmholtzGreen1DFourierTempered hk hw : 𝓢'(ℝ, ℂ)`.
2. **Reduced 1D PDE (Eq. (22))**: testing `helmholtzGreen2DTempered_pde` against Gaussian-damped
   2D Schwartz functions `(x, y) ↦ exp (i w x - ε x^2) ψ(y)` and letting `ε ↓ 0+` gives
   `Δ (helmholtzGreen1DFourierTempered hk hw) + (k ^ 2 - w ^ 2) • ... = δ₀`.

Parts 3–4 of Section 4 (Equations (23)–(24)) are proved in
`Papers.arxiv_2001_11987.GreensFunctionSolution`.

## Source correspondence

* `arXiv:2001.11987v1`, Section 4, Equations (21)–(22).
-/

public section

noncomputable section

open Complex Filter Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace LineDeriv Real RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2001_11987

/-! ### Part 2: Uniform Majorant, Continuity, and Tempered Distribution for `G̃(w, y)` (Eq. (21)) -/

private lemma integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ Real.exp (-a * |x|)) := by
  have hIoi : IntegrableOn (fun x : ℝ ↦ Real.exp (-a * x)) (Ioi 0) := by
    have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ ((1 : ℝ) - 1)) (Ioi 0) :=
      Real.GammaIntegral_convergent zero_lt_one
    simp only [sub_self, Real.rpow_zero, mul_one] at h1
    have h2 := (integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ Real.exp (-u)) 0 ha).2
      (by simpa [mul_zero] using h1)
    exact h2.congr_fun (fun x _ ↦ by ring_nf) measurableSet_Ioi
  have hpos : IntegrableOn (fun x : ℝ ↦ Real.exp (-a * |x|)) (Ioi 0) :=
    hIoi.congr_fun (fun x (hx : 0 < x) ↦ by rw [abs_of_pos hx]) measurableSet_Ioi
  have hneg : IntegrableOn (fun x : ℝ ↦ Real.exp (-a * |x|)) (Iio 0) := by
    have hcomp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Ioi (0 : ℝ))
      (f := fun x : ℝ ↦ Real.exp (-a * |x|)) |>.mpr hpos
    have hpre : ((fun x : ℝ ↦ -x) ⁻¹' Ioi (0 : ℝ)) = Iio (0 : ℝ) := by ext x; simp
    rw [hpre] at hcomp
    exact hcomp.congr_fun (fun x _ ↦ by simp) measurableSet_Iio
  have hzero : IntegrableOn (fun x : ℝ ↦ Real.exp (-a * |x|)) ({(0 : ℝ)} : Set ℝ) := by
    rw [IntegrableOn, Measure.restrict_singleton, measure_singleton, zero_smul]
    exact integrable_zero_measure
  have hIic : IntegrableOn (fun x : ℝ ↦ Real.exp (-a * |x|)) (Ioi (0 : ℝ))ᶜ := by
    have hc : (Ioi (0 : ℝ))ᶜ = Iio 0 ∪ {0} := by
      ext x; simp [le_iff_eq_or_lt]
    rw [hc]
    exact hneg.union hzero
  rw [← integrableOn_univ, ← Set.union_compl_self (Ioi (0 : ℝ))]
  exact hpos.union hIic

private lemma integrable_indicator_abs_log_mul {c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    Integrable ((Icc (-R) R).indicator (fun x : ℝ ↦ 1 + |Real.log (c * |x|)|)) := by
  have hint_pos : IntegrableOn (fun x : ℝ ↦ 1 + |Real.log (c * x)|) (Ioc 0 R) := by
    have hint_log : IntegrableOn (fun x : ℝ ↦ |Real.log x|) (Ioc 0 R) := by
      have hint_half : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) (Ioc 0 1) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ)))
      have hint_big : IntegrableOn (fun x : ℝ ↦ x) (Ioc 0 R) :=
        continuous_id.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hint_half_R : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) (Ioc 0 R) := by
        rcases le_or_gt R 1 with h1 | h1
        · exact hint_half.mono_set (Ioc_subset_Ioc_right h1)
        · have h1R : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) (Ioc 1 R) := by
            refine ContinuousOn.integrableOn_Icc (by
              intro x hx
              exact (Real.continuousAt_rpow_const x _ (Or.inl (by linarith [hx.1] : x ≠ 0)))
                |>.continuousWithinAt) |>.mono_set Ioc_subset_Icc_self
          have heq : Ioc (0 : ℝ) R = Ioc 0 1 ∪ Ioc 1 R :=
            (Set.Ioc_union_Ioc_eq_Ioc zero_le_one h1.le).symm
          exact heq ▸ hint_half.union h1R
      refine ((hint_half_R.const_mul 2).add hint_big).mono'
        (by fun_prop : Measurable _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x ⟨hx0, _⟩
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
      rcases le_or_gt x 1 with hx1 | hx1
      · rw [abs_of_nonpos (Real.log_nonpos hx0.le hx1)]
        have h1 : -Real.log x = 2 * Real.log (x ^ (-(1 / 2 : ℝ))) := by
          rw [Real.log_rpow hx0]; ring
        have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (-(1 / 2 : ℝ)))
        linarith [show 0 ≤ x by linarith]
      · rw [abs_of_nonneg (Real.log_nonneg hx1.le)]
        linarith [Real.log_le_sub_one_of_pos hx0, Real.rpow_nonneg hx0.le (-(1 / 2 : ℝ))]
    have hint_c : IntegrableOn (fun _ : ℝ ↦ 1 + |Real.log c|) (Ioc 0 R) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    refine (hint_c.add hint_log).mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x ⟨hx0, _⟩
    change ‖1 + |Real.log (c * x)|‖ ≤ (1 + |Real.log c|) + |Real.log x|
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.log_mul hc.ne' hx0.ne']
    have htri := abs_add_le (Real.log c) (Real.log x)
    linarith
  have hint_pos' : IntegrableOn (fun x : ℝ ↦ 1 + |Real.log (c * |x|)|) (Ioc 0 R) :=
    hint_pos.congr_fun (fun x hx ↦ by rw [abs_of_pos hx.1]) measurableSet_Ioc
  have hint_neg' : IntegrableOn (fun x : ℝ ↦ 1 + |Real.log (c * |x|)|) (Ico (-R) 0) := by
    have hcomp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Ioc (0 : ℝ) R)
      (f := fun x : ℝ ↦ 1 + |Real.log (c * |x|)|) |>.mpr hint_pos'
    have hpre : ((fun x : ℝ ↦ -x) ⁻¹' Ioc (0 : ℝ) R) = Ico (-R) 0 := by
      ext x; simp only [mem_preimage, mem_Ioc, mem_Ico]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hpre] at hcomp
    exact hcomp.congr_fun (fun x _ ↦ by simp) measurableSet_Ico
  have hint_Icc : IntegrableOn (fun x : ℝ ↦ 1 + |Real.log (c * |x|)|) (Icc (-R) R) := by
    have h0 : IntegrableOn (fun x : ℝ ↦ 1 + |Real.log (c * |x|)|) ({(0 : ℝ)} : Set ℝ) := by
      rw [IntegrableOn, Measure.restrict_singleton, measure_singleton, zero_smul]
      exact integrable_zero_measure
    have hsub : Icc (-R) R = (Ico (-R) 0 ∪ Ioc 0 R) ∪ {0} := by
      ext x; simp only [mem_Icc, mem_union, mem_Ico, mem_Ioc, mem_singleton_iff]
      constructor
      · intro ⟨h1, h2⟩
        rcases lt_trichotomy x 0 with hx | rfl | hx
        · exact Or.inl (Or.inl ⟨h1, hx⟩)
        · exact Or.inr rfl
        · exact Or.inl (Or.inr ⟨hx, h2⟩)
      · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | rfl) <;> constructor <;> linarith
    rw [hsub]
    exact (hint_neg'.union hint_pos').union h0
  exact (integrable_indicator_iff measurableSet_Icc).mpr hint_Icc

private lemma exists_uniform_helmholtzGreen1DFourier_majorant {k w : ℂ} (hk : k.im < 0)
    (hw : StripDomain k w) :
    ∃ g : ℝ → ℝ, Integrable g ∧ (∀ x, 0 ≤ g x) ∧
      ∀ y : ℝ, ∀ x : ℝ, x ≠ 0 →
        ‖Complex.exp (Complex.I * w * (x : ℂ)) *
            helmholtzGreen2D k (WithLp.toLp 2 ![x, y])‖ ≤ g x := by
  obtain ⟨C₀, hC₀, hsmall⟩ := exists_norm_hankelH2_zero_le_one_add_log
  have hk_ne : k ≠ 0 := fun h ↦ by simp [h] at hk
  have hkn : 0 < ‖k‖ := norm_pos_iff.mpr hk_ne
  rw [stripDomain_def, abs_of_neg hk] at hw
  have ha : 0 < -k.im - |w.im| := by linarith
  let C_small : ℝ := (1 / 4 : ℝ) * Real.exp (|w.im| * ‖k‖⁻¹) * C₀
  let C_large : ℝ := (1 / (2 * Real.pi)) * Real.sqrt (2 * ‖k‖ / (-k.im))
  let g : ℝ → ℝ := fun x ↦
    C_large * Real.exp (-(-k.im - |w.im|) * |x|) +
      (Icc (-‖k‖⁻¹) (‖k‖⁻¹)).indicator (fun t ↦ C_small * (1 + |Real.log (‖k‖ * |t|)|)) x
  refine ⟨g, ?_, fun x ↦ ?_, fun y x hx0 ↦ ?_⟩
  · have hg1 : Integrable (fun x : ℝ ↦ C_large * Real.exp (-(-k.im - |w.im|) * |x|)) :=
      (integrable_exp_neg_mul_abs ha).const_mul C_large
    have hg2 : Integrable ((Icc (-‖k‖⁻¹) (‖k‖⁻¹)).indicator
        (fun t ↦ C_small * (1 + |Real.log (‖k‖ * |t|)|))) := by
      have h := (integrable_indicator_abs_log_mul hkn (inv_pos.mpr hkn)).const_mul C_small
      exact h.congr (.of_forall fun t ↦ by by_cases ht : t ∈ Icc (-‖k‖⁻¹) (‖k‖⁻¹) <;> simp [ht])
    exact hg1.add hg2
  · have h1 : 0 ≤ C_large * Real.exp (-(-k.im - |w.im|) * |x|) := by dsimp [C_large]; positivity
    have h2 : 0 ≤ (Icc (-‖k‖⁻¹) (‖k‖⁻¹)).indicator
        (fun t ↦ C_small * (1 + |Real.log (‖k‖ * |t|)|)) x :=
      indicator_nonneg (fun t _ ↦ by dsimp only [C_small]; positivity) x
    exact add_nonneg h1 h2
  · let r : ℝ := ‖WithLp.toLp 2 ![x, y]‖
    have hr_ge : |x| ≤ r := by
      have h0 : |x| = ‖(WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2)) 0‖ := by simp
      rw [h0]
      exact PiLp.norm_apply_le _ 0
    have hr_pos : 0 < r := lt_of_lt_of_le (abs_pos.mpr hx0) hr_ge
    have hexp_w : ‖Complex.exp (Complex.I * w * (x : ℂ))‖ ≤ Real.exp (|w.im| * |x|) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hre : (Complex.I * w * (x : ℂ)).re = -(w.im * x) := by simp
      rw [hre]
      exact (neg_le_abs _).trans (by rw [abs_mul])
    rw [norm_mul, helmholtzGreen2D_def, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat]
    by_cases hkr : ‖k‖ * r ≤ 1
    · have hkr_ne : k * (r : ℂ) ≠ 0 := mul_ne_zero hk_ne (ofReal_ne_zero.mpr hr_pos.ne')
      have hkr1 : ‖k * (r : ℂ)‖ ≤ 1 := by
        simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] using hkr
      have hH := hsmall (k * (r : ℂ)) hkr_ne hkr1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at hH
      have hkx_pos : 0 < ‖k‖ * |x| := mul_pos hkn (abs_pos.mpr hx0)
      have hkx_le : ‖k‖ * |x| ≤ ‖k‖ * r := mul_le_mul_of_nonneg_left hr_ge hkn.le
      have hkx1 : ‖k‖ * |x| ≤ 1 := hkx_le.trans hkr
      have hlog : |Real.log (‖k‖ * r)| ≤ |Real.log (‖k‖ * |x|)| := by
        rw [abs_of_nonpos (Real.log_nonpos (mul_pos hkn hr_pos).le hkr),
          abs_of_nonpos (Real.log_nonpos hkx_pos.le hkx1)]
        exact neg_le_neg (Real.log_le_log hkx_pos hkx_le)
      have hx_mem : x ∈ Icc (-‖k‖⁻¹) (‖k‖⁻¹) := by
        have hx_le : |x| ≤ ‖k‖⁻¹ := by rw [inv_eq_one_div, le_div_iff₀' hkn]; exact hkx1
        exact abs_le.mp hx_le
      have hexp_le : Real.exp (|w.im| * |x|) ≤ Real.exp (|w.im| * ‖k‖⁻¹) := by
        apply Real.exp_le_exp.mpr
        gcongr
        rw [inv_eq_one_div, le_div_iff₀' hkn]
        exact hkx1
      have hterm1 : 0 ≤ C_large * Real.exp (-(-k.im - |w.im|) * |x|) := by
        dsimp [C_large]; positivity
      have hterm2 :
          Real.exp (|w.im| * |x|) * ((1 / 4 : ℝ) * ‖hankelH2 0 (k * (r : ℂ))‖) ≤
            (Icc (-‖k‖⁻¹) (‖k‖⁻¹)).indicator
              (fun t ↦ C_small * (1 + |Real.log (‖k‖ * |t|)|)) x := by
        rw [indicator_of_mem hx_mem]
        calc Real.exp (|w.im| * |x|) * ((1 / 4 : ℝ) * ‖hankelH2 0 (k * (r : ℂ))‖)
            ≤ Real.exp (|w.im| * ‖k‖⁻¹) *
                ((1 / 4 : ℝ) * (C₀ * (1 + |Real.log (‖k‖ * r)|))) := by gcongr
          _ ≤ Real.exp (|w.im| * ‖k‖⁻¹) *
                ((1 / 4 : ℝ) * (C₀ * (1 + |Real.log (‖k‖ * |x|)|))) := by gcongr
          _ = C_small * (1 + |Real.log (‖k‖ * |x|)|) := by dsimp [C_small]; ring
      calc ‖Complex.exp (Complex.I * w * (x : ℂ))‖ *
            ((1 / 4 : ℝ) * ‖hankelH2 0 (k * (r : ℂ))‖)
          ≤ Real.exp (|w.im| * |x|) * ((1 / 4 : ℝ) * ‖hankelH2 0 (k * (r : ℂ))‖) := by gcongr
        _ ≤ C_large * Real.exp (-(-k.im - |w.im|) * |x|) +
              (Icc (-‖k‖⁻¹) (‖k‖⁻¹)).indicator
                (fun t ↦ C_small * (1 + |Real.log (‖k‖ * |t|)|)) x :=
            le_add_of_nonneg_of_le hterm1 hterm2
    · have hkr_gt : 1 ≤ ‖k‖ * r := le_of_not_ge hkr
      have hr_inv : ‖k‖⁻¹ ≤ r := by rw [inv_eq_one_div, div_le_iff₀' hkn]; exact hkr_gt
      have hkim : (k * (r : ℂ)).im < 0 := by
        simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
        exact mul_neg_of_neg_of_pos hk hr_pos
      have hH := norm_hankelH2_zero_le hkim
      rw [show (k * (r : ℂ)).im = k.im * r by simp,
        show -(k.im * r) = (-k.im) * r by ring] at hH
      have hsqrt : Real.sqrt (2 / ((-k.im) * r)) ≤ Real.sqrt (2 * ‖k‖ / (-k.im)) := by
        apply Real.sqrt_le_sqrt
        rw [show 2 * ‖k‖ / (-k.im) = 2 / ((-k.im) * ‖k‖⁻¹) by field_simp [hkn.ne']]
        exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (neg_pos.mpr hk) (inv_pos.mpr hkn))
          (mul_le_mul_of_nonneg_left hr_inv (neg_pos.mpr hk).le)
      have hexp_r : Real.exp (k.im * r) ≤ Real.exp (k.im * |x|) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hr_ge hk.le)
      have hterm2 : 0 ≤ (Icc (-‖k‖⁻¹) (‖k‖⁻¹)).indicator
          (fun t ↦ C_small * (1 + |Real.log (‖k‖ * |t|)|)) x :=
        indicator_nonneg (fun t _ ↦ by dsimp only [C_small]; positivity) x
      have hterm1 : Real.exp (|w.im| * |x|) * ((1 / 4 : ℝ) * ‖hankelH2 0 (k * (r : ℂ))‖) ≤
          C_large * Real.exp (-(-k.im - |w.im|) * |x|) := by
        calc Real.exp (|w.im| * |x|) * ((1 / 4 : ℝ) * ‖hankelH2 0 (k * (r : ℂ))‖)
            ≤ Real.exp (|w.im| * |x|) *
                ((1 / 4 : ℝ) * ((2 / Real.pi) * Real.sqrt (2 / ((-k.im) * r)) *
                  Real.exp (k.im * r))) := by gcongr
          _ ≤ Real.exp (|w.im| * |x|) *
                ((1 / 4 : ℝ) * ((2 / Real.pi) * Real.sqrt (2 * ‖k‖ / (-k.im)) *
                  Real.exp (k.im * |x|))) := by gcongr
          _ = C_large * (Real.exp (|w.im| * |x|) * Real.exp (k.im * |x|)) := by
              dsimp [C_large]; ring
          _ = C_large * Real.exp (-(-k.im - |w.im|) * |x|) := by
              rw [← Real.exp_add, show |w.im| * |x| + k.im * |x| = -(-k.im - |w.im|) * |x| by ring]
      calc ‖Complex.exp (Complex.I * w * (x : ℂ))‖ *
            ((1 / 4 : ℝ) * ‖hankelH2 0 (k * (r : ℂ))‖)
          ≤ Real.exp (|w.im| * |x|) * ((1 / 4 : ℝ) * ‖hankelH2 0 (k * (r : ℂ))‖) := by gcongr
        _ ≤ C_large * Real.exp (-(-k.im - |w.im|) * |x|) +
              (Icc (-‖k‖⁻¹) (‖k‖⁻¹)).indicator
                (fun t ↦ C_small * (1 + |Real.log (‖k‖ * |t|)|)) x :=
            le_add_of_le_of_nonneg hterm1 hterm2

private lemma continuousOn_helmholtzGreen2D_slice {k : ℂ} (hk : k.im < 0) (y : ℝ) :
    ContinuousOn (fun x : ℝ ↦ helmholtzGreen2D k (WithLp.toLp 2 ![x, y])) ({(0 : ℝ)}ᶜ) := by
  have hmap : Continuous (fun x : ℝ ↦ (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2))) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
  have hc : ContinuousOn (fun x : ℝ ↦ (Complex.I / 4) *
      hankelH2 0 (k * (‖(WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2))‖ : ℂ)))
      ({(0 : ℝ)}ᶜ) := by
    refine continuousOn_const.mul ((analyticOnNhd_hankelH2 0).continuousOn.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_norm.comp hmap))).continuousOn
      fun x hx ↦ sub_mem_slitPlane_of_im_neg ?_)
    have hx0 : x ≠ 0 := mem_compl_singleton_iff.mp hx
    have hn : 0 < ‖(WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2))‖ := by
      refine norm_pos_iff.mpr fun h0 ↦ hx0 ?_
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
    exact mul_neg_of_neg_of_pos hk hn
  exact hc.congr fun x _ ↦ (helmholtzGreen2D_def k _).symm

private lemma ae_ne_zero_real : ∀ᵐ x : ℝ ∂volume, x ≠ 0 :=
  ae_iff.mpr (by simp)

/-- Integrability of the 1D Fourier transform integrand `x ↦ exp (i w x) G(x, y)` (Eq. (21))
when `Im k < 0` and `|Im w| < |Im k|`. -/
theorem integrable_helmholtzGreen1DFourier_integrand {k w : ℂ} (hk : k.im < 0)
    (hw : StripDomain k w) (y : ℝ) :
    Integrable (fun x : ℝ ↦
      Complex.exp (Complex.I * w * (x : ℂ)) * helmholtzGreen2D k (WithLp.toLp 2 ![x, y])) := by
  obtain ⟨g, hg_int, _, hbd⟩ := exists_uniform_helmholtzGreen1DFourier_majorant hk hw
  have hcont_exp : Continuous (fun x : ℝ ↦ Complex.exp (Complex.I * w * (x : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hmeas : Measurable (fun x : ℝ ↦
      Complex.exp (Complex.I * w * (x : ℂ)) * helmholtzGreen2D k (WithLp.toLp 2 ![x, y])) :=
    hcont_exp.measurable.mul
      (measurable_of_continuousOn_compl_singleton (0 : ℝ)
        (continuousOn_helmholtzGreen2D_slice hk y))
  refine hg_int.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_ne_zero_real] with x hx0
  exact hbd y x hx0

/-- Uniform boundedness of `y ↦ helmholtzGreen1DFourier k w y` on `ℝ` when `Im k < 0` and
`|Im w| < |Im k|`. -/
theorem exists_norm_helmholtzGreen1DFourier_le {k w : ℂ} (hk : k.im < 0)
    (hw : StripDomain k w) :
    ∃ C ≥ 0, ∀ y : ℝ, ‖helmholtzGreen1DFourier k w y‖ ≤ C := by
  obtain ⟨g, hg_int, hg0, hbd⟩ := exists_uniform_helmholtzGreen1DFourier_majorant hk hw
  refine ⟨∫ x : ℝ, g x, integral_nonneg hg0, fun y ↦ ?_⟩
  rw [helmholtzGreen1DFourier_def]
  calc ‖∫ x : ℝ, Complex.exp (Complex.I * w * (x : ℂ)) *
          helmholtzGreen2D k (WithLp.toLp 2 ![x, y])‖
      ≤ ∫ x : ℝ, ‖Complex.exp (Complex.I * w * (x : ℂ)) *
          helmholtzGreen2D k (WithLp.toLp 2 ![x, y])‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, g x := by
        refine integral_mono_ae (integrable_helmholtzGreen1DFourier_integrand hk hw y).norm
          hg_int ?_
        filter_upwards [ae_ne_zero_real] with x hx0
        exact hbd y x hx0

/-- Continuity of `y ↦ helmholtzGreen1DFourier k w y` on `ℝ` when `Im k < 0` and
`|Im w| < |Im k|`. -/
theorem continuous_helmholtzGreen1DFourier {k w : ℂ} (hk : k.im < 0)
    (hw : StripDomain k w) : Continuous (helmholtzGreen1DFourier k w) := by
  obtain ⟨g, hg_int, _, hbd⟩ := exists_uniform_helmholtzGreen1DFourier_majorant hk hw
  rw [show helmholtzGreen1DFourier k w = fun y : ℝ ↦
      ∫ x : ℝ, Complex.exp (Complex.I * w * (x : ℂ)) *
        helmholtzGreen2D k (WithLp.toLp 2 ![x, y]) from funext (helmholtzGreen1DFourier_def k w)]
  refine continuous_of_dominated
    (fun y ↦ (integrable_helmholtzGreen1DFourier_integrand hk hw y).aestronglyMeasurable)
    (fun y ↦ by
      filter_upwards [ae_ne_zero_real] with x hx0
      exact hbd y x hx0)
    hg_int ?_
  filter_upwards [ae_ne_zero_real] with x (hx0 : x ≠ 0)
  have hmap : Continuous (fun y : ℝ ↦ (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2))) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
  have hc : Continuous (fun y : ℝ ↦ (Complex.I / 4) *
      hankelH2 0 (k * (‖(WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2))‖ : ℂ))) := by
    refine continuous_const.mul ((analyticOnNhd_hankelH2 0).continuousOn.comp_continuous
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_norm.comp hmap)))
      fun y ↦ sub_mem_slitPlane_of_im_neg ?_)
    have hn : 0 < ‖(WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2))‖ := by
      refine norm_pos_iff.mpr fun h0 ↦ hx0 ?_
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
    exact mul_neg_of_neg_of_pos hk hn
  exact continuous_const.mul (hc.congr fun y ↦ (helmholtzGreen2D_def k _).symm)

private def boundedContinuousToTempered (f : ℝ → ℂ) (hf_cont : Continuous f) (C : ℝ) (hC0 : 0 ≤ C)
    (hf_bd : ∀ y : ℝ, ‖f y‖ ≤ C) : 𝓢'(ℝ, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) _ ℂ <|
    SchwartzMap.mkCLMtoNormedSpace
      (fun ψ : 𝓢(ℝ, ℂ) ↦ ∫ y : ℝ, ψ y * f y)
      (fun φ ψ ↦ by
        have hint : ∀ u : 𝓢(ℝ, ℂ), Integrable (fun y : ℝ ↦ u y * f y) := fun u ↦
          ((u.integrable (μ := volume)).norm.const_mul C).mono'
            (u.continuous.mul hf_cont).aestronglyMeasurable
            (.of_forall fun y ↦ by
              rw [norm_mul, mul_comm C]
              exact mul_le_mul_of_nonneg_left (hf_bd y) (norm_nonneg _))
        simp_rw [add_apply, add_mul]
        exact integral_add (hint φ) (hint ψ))
      (fun c ψ ↦ by
        simp_rw [smul_apply, smul_eq_mul, mul_assoc]
        exact integral_const_mul c _)
      ⟨{(0, 0), (2, 0)}, 4 * C * ∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ),
        mul_nonneg (mul_nonneg (by norm_num) hC0) (integral_nonneg fun _ ↦ by positivity),
        fun ψ ↦ by
          let S : ℝ := (({(0, 0), (2, 0)} : Finset (ℕ × ℕ)).sup
            (schwartzSeminormFamily ℂ ℝ ℂ)) ψ
          have hS0 : ∀ y : ℝ, ‖ψ y‖ ≤ S := fun y ↦ by
            have h := SchwartzMap.le_seminorm ℂ 0 0 ψ y
            rw [norm_iteratedFDeriv_zero, pow_zero, one_mul] at h
            exact h.trans (Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ ℝ ℂ)
              (Finset.mem_insert_self (0, 0) {(2, 0)})) ψ)
          have hS2 : ∀ y : ℝ, ‖y‖ ^ 2 * ‖ψ y‖ ≤ S := fun y ↦ by
            have h := SchwartzMap.le_seminorm ℂ 2 0 ψ y
            rw [norm_iteratedFDeriv_zero] at h
            exact h.trans (Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ ℝ ℂ)
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self (2, 0)))) ψ)
          have hint_pow : Integrable (fun y : ℝ ↦ (1 + ‖y‖) ^ (-2 : ℝ)) :=
            integrable_one_add_norm (E := ℝ) (by rw [Module.finrank_self]; norm_num)
          have hint_lhs : Integrable (fun y : ℝ ↦ ψ y * f y) :=
            ((ψ.integrable (μ := volume)).norm.const_mul C).mono'
              (ψ.continuous.mul hf_cont).aestronglyMeasurable
              (.of_forall fun y ↦ by
                rw [norm_mul, mul_comm C]
                exact mul_le_mul_of_nonneg_left (hf_bd y) (norm_nonneg _))
          have hpt : ∀ y : ℝ, ‖ψ y * f y‖ ≤ (4 * C * S) * (1 + ‖y‖) ^ (-2 : ℝ) := fun y ↦ by
            have h1 : (1 + ‖y‖) ^ 2 * ‖ψ y‖ ≤ 4 * S := by
              have hy : (1 + ‖y‖) ^ 2 ≤ 2 * (1 + ‖y‖ ^ 2) := by nlinarith [sq_nonneg (‖y‖ - 1)]
              calc (1 + ‖y‖) ^ 2 * ‖ψ y‖ ≤ 2 * (1 + ‖y‖ ^ 2) * ‖ψ y‖ := by gcongr
                _ = 2 * (‖ψ y‖ + ‖y‖ ^ 2 * ‖ψ y‖) := by ring
                _ ≤ 2 * (S + S) := by
                    gcongr
                    · exact hS0 y
                    · exact hS2 y
                _ = 4 * S := by ring
            have hypos : (0 : ℝ) < (1 + ‖y‖) ^ 2 := by positivity
            have hψ_le : ‖ψ y‖ ≤ (4 * S) * (1 + ‖y‖) ^ (-2 : ℝ) := by
              rw [Real.rpow_neg (by positivity), Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ hypos]
              linarith
            rw [norm_mul]
            calc ‖ψ y‖ * ‖f y‖
                ≤ ((4 * S) * (1 + ‖y‖) ^ (-2 : ℝ)) * C :=
                  mul_le_mul hψ_le (hf_bd y) (norm_nonneg _) (by positivity)
              _ = (4 * C * S) * (1 + ‖y‖) ^ (-2 : ℝ) := by ring
          calc ‖∫ y : ℝ, ψ y * f y‖
              ≤ ∫ y : ℝ, ‖ψ y * f y‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ y : ℝ, (4 * C * S) * (1 + ‖y‖) ^ (-2 : ℝ) :=
                integral_mono hint_lhs.norm (hint_pow.const_mul _) hpt
            _ = (4 * C * ∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ)) * S := by
                rw [integral_const_mul]; ring⟩

/-- The 1D Fourier transform `helmholtzGreen1DFourier k w` as a tempered distribution in
`𝓢'(ℝ, ℂ)` when `Im k < 0` and `|Im w| < |Im k|`. -/
def helmholtzGreen1DFourierTempered {k w : ℂ} (hk : k.im < 0) (hw : StripDomain k w) :
    𝓢'(ℝ, ℂ) :=
  boundedContinuousToTempered (helmholtzGreen1DFourier k w)
    (continuous_helmholtzGreen1DFourier hk hw)
    (exists_norm_helmholtzGreen1DFourier_le hk hw).choose
    (exists_norm_helmholtzGreen1DFourier_le hk hw).choose_spec.1
    (exists_norm_helmholtzGreen1DFourier_le hk hw).choose_spec.2

/-- Evaluation of `helmholtzGreen1DFourierTempered hk hw` on a 1D Schwartz test function. -/
@[simp, grind =]
theorem helmholtzGreen1DFourierTempered_apply {k w : ℂ} (hk : k.im < 0)
    (hw : StripDomain k w) (ψ : 𝓢(ℝ, ℂ)) :
    helmholtzGreen1DFourierTempered hk hw ψ =
      ∫ y : ℝ, ψ y * helmholtzGreen1DFourier k w y := by
  rfl

/-! ### Part 2B: Gaussian-Damped Plane Waves and the Reduced 1D PDE (Eq. (22)) -/

private def expPlaneWaveGaussian (w : ℂ) {ε : ℝ} (hε : 0 < ε) : 𝓢(ℝ, ℂ) where
  toFun x := Complex.exp (Complex.I * w * (x : ℂ) - (ε : ℂ) * (x : ℂ) ^ 2)
  smooth' := by
    refine contDiff_exp.comp ?_
    have h1 : ContDiff ℝ ∞ (fun x : ℝ ↦ Complex.I * w * (x : ℂ)) :=
      contDiff_const.mul Complex.ofRealCLM.contDiff
    have h2 : ContDiff ℝ ∞ (fun x : ℝ ↦ (ε : ℂ) * (x : ℂ) ^ 2) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.pow 2)
    exact h1.sub h2
  decay' k n := by
    let f : ℝ → ℂ := fun x ↦ Complex.I * w * (x : ℂ) - (ε : ℂ) * (x : ℂ) ^ 2
    have hf : f.HasTemperateGrowth := by
      have hof : (fun x : ℝ ↦ (x : ℂ)).HasTemperateGrowth := Complex.hasTemperateGrowth_ofReal
      exact ((Function.HasTemperateGrowth.const (Complex.I * w)).mul hof).sub
        ((Function.HasTemperateGrowth.const (ε : ℂ)).mul (hof.pow 2))
    obtain ⟨k₁, C₁, hC₁, h₁⟩ := hf.norm_iteratedFDeriv_le_uniform n
    let m : ℕ := k + k₁ * n
    refine ⟨Real.exp (w.im ^ 2 / (2 * ε)) *
        ((n.factorial : ℝ) * (1 + C₁) ^ n *
          ((m.factorial : ℝ) / ((ε / 2) / 2) ^ m * Real.exp (ε / 2))), fun x ↦ ?_⟩
    have hre : (f x).re ≤ -(ε / 2) * ‖x‖ ^ 2 + w.im ^ 2 / (2 * ε) := by
      have hsq_re : ((ε : ℂ) * (x : ℂ) ^ 2).re = ε * x ^ 2 := by simp [sq]
      have hfx : (f x).re = -w.im * x - ε * x ^ 2 := by
        dsimp only [f]
        rw [sub_re, hsq_re]
        simp
      have hsq : 0 ≤ (ε * x + w.im) ^ 2 / (2 * ε) := div_nonneg (sq_nonneg _) (by positivity)
      have hid : -(ε / 2) * ‖x‖ ^ 2 + w.im ^ 2 / (2 * ε) - (-w.im * x - ε * x ^ 2) =
          (ε * x + w.im) ^ 2 / (2 * ε) := by
        rw [Real.norm_eq_abs, sq_abs]
        field_simp [hε.ne']
        ring
      linarith
    have hfx : ‖Complex.exp (f x)‖ ≤
        Real.exp (w.im ^ 2 / (2 * ε)) * Real.exp (-(ε / 2) * ‖x‖ ^ 2) := by
      rw [Complex.norm_exp, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hD : ∀ i, 1 ≤ i → i ≤ n →
        ‖iteratedFDeriv ℝ i f x‖ ≤ ((1 + C₁) * (1 + ‖x‖) ^ k₁) ^ i := fun i hi hin ↦ by
      calc ‖iteratedFDeriv ℝ i f x‖ ≤ C₁ * (1 + ‖x‖) ^ k₁ := h₁ i hin x
        _ ≤ (1 + C₁) * (1 + ‖x‖) ^ k₁ := by gcongr; simp
        _ ≤ _ := le_self_pow₀
            (one_le_mul_of_one_le_of_one_le (by simp [hC₁]) (one_le_pow₀ (by simp))) (by omega)
    have hcomp := norm_iteratedFDeriv_comp_le contDiff_exp hf.1 (mod_cast le_top) x
      (fun i _ ↦ (TauCeti.norm_iteratedFDeriv_real_cexp i (f x)).le) hD
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y ↦ Complex.exp (f y)) x‖
        ≤ (1 + ‖x‖) ^ k *
            ((n.factorial : ℝ) * ‖Complex.exp (f x)‖ * ((1 + C₁) * (1 + ‖x‖) ^ k₁) ^ n) := by
          gcongr
          · simp
          · exact hcomp
      _ ≤ (1 + ‖x‖) ^ k *
            ((n.factorial : ℝ) *
              (Real.exp (w.im ^ 2 / (2 * ε)) * Real.exp (-(ε / 2) * ‖x‖ ^ 2)) *
              ((1 + C₁) * (1 + ‖x‖) ^ k₁) ^ n) := by gcongr
      _ = Real.exp (w.im ^ 2 / (2 * ε)) * ((n.factorial : ℝ) * (1 + C₁) ^ n *
            ((1 + ‖x‖) ^ m * Real.exp (-(ε / 2) * ‖x‖ ^ 2))) := by
          simp only [m, mul_pow, ← pow_mul, pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (TauCeti.one_add_pow_mul_exp_neg_mul_sq_le (half_pos hε) m)
            (by positivity))
          (Real.exp_pos _).le

@[simp]
private lemma expPlaneWaveGaussian_apply (w : ℂ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    expPlaneWaveGaussian w hε x =
      Complex.exp (Complex.I * w * (x : ℂ) - (ε : ℂ) * (x : ℂ) ^ 2) :=
  rfl

private lemma hasDerivAt_expPlaneWaveGaussian (w : ℂ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (expPlaneWaveGaussian w hε)
      ((Complex.I * w - 2 * (ε : ℂ) * (x : ℂ)) * expPlaneWaveGaussian w hε x) x := by
  have harg : HasDerivAt (fun t : ℝ ↦ Complex.I * w * (t : ℂ) - (ε : ℂ) * (t : ℂ) ^ 2)
      (Complex.I * w - 2 * (ε : ℂ) * (x : ℂ)) x := by
    have h1 := ((hasDerivAt_id' x).ofReal_comp).const_mul (Complex.I * w)
    have h2 := (((hasDerivAt_id' x).ofReal_comp).pow 2).const_mul (ε : ℂ)
    exact (h1.fun_sub h2).congr_deriv (by simp; ring)
  exact (harg.cexp).congr_deriv (by simp [expPlaneWaveGaussian_apply, mul_comm])

private lemma laplacian_expPlaneWaveGaussian (w : ℂ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    Δ (expPlaneWaveGaussian w hε : 𝓢(ℝ, ℂ)) x =
      (-w ^ 2 - 4 * Complex.I * w * (ε : ℂ) * (x : ℂ) +
        4 * (ε : ℂ) ^ 2 * (x : ℂ) ^ 2 - 2 * (ε : ℂ)) * expPlaneWaveGaussian w hε x := by
  rw [SchwartzMap.laplacian_apply, InnerProductSpace.laplacian_eq_iteratedDeriv_real,
    iteratedDeriv_succ', iteratedDeriv_one]
  have hd1 : deriv (expPlaneWaveGaussian w hε : ℝ → ℂ) =
      fun t : ℝ ↦ (Complex.I * w - 2 * (ε : ℂ) * (t : ℂ)) * expPlaneWaveGaussian w hε t :=
    funext fun t ↦ (hasDerivAt_expPlaneWaveGaussian w hε t).deriv
  rw [hd1]
  have hf1 : HasDerivAt (fun t : ℝ ↦ Complex.I * w - 2 * (ε : ℂ) * (t : ℂ))
      (-(2 * (ε : ℂ))) x := by
    simpa using ((hasDerivAt_id' x).ofReal_comp.const_mul (2 * (ε : ℂ))).const_sub (Complex.I * w)
  have hd2 := hf1.fun_mul (hasDerivAt_expPlaneWaveGaussian w hε x)
  refine hd2.deriv.trans ?_
  calc -(2 * (ε : ℂ)) * expPlaneWaveGaussian w hε x +
        (Complex.I * w - 2 * (ε : ℂ) * (x : ℂ)) *
          ((Complex.I * w - 2 * (ε : ℂ) * (x : ℂ)) * expPlaneWaveGaussian w hε x)
      = ((Complex.I * Complex.I) * w ^ 2 - 4 * Complex.I * w * (ε : ℂ) * (x : ℂ) +
          4 * (ε : ℂ) ^ 2 * (x : ℂ) ^ 2 - 2 * (ε : ℂ)) * expPlaneWaveGaussian w hε x := by ring
    _ = (-w ^ 2 - 4 * Complex.I * w * (ε : ℂ) * (x : ℂ) +
          4 * (ε : ℂ) ^ 2 * (x : ℂ) ^ 2 - 2 * (ε : ℂ)) * expPlaneWaveGaussian w hε x := by
        rw [Complex.I_mul_I]; ring

private lemma norm_expPlaneWaveGaussian_le (w : ℂ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ‖expPlaneWaveGaussian w hε x‖ ≤ Real.exp (|w.im| * |x|) := by
  rw [expPlaneWaveGaussian_apply, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hsq_re : ((ε : ℂ) * (x : ℂ) ^ 2).re = ε * x ^ 2 := by simp [sq]
  have hre : (Complex.I * w * (x : ℂ) - (ε : ℂ) * (x : ℂ) ^ 2).re = -(w.im * x) - ε * x ^ 2 := by
    rw [sub_re, hsq_re]; simp
  rw [hre]
  have h1 : -(w.im * x) ≤ |w.im| * |x| := (neg_le_abs _).trans (by rw [abs_mul])
  linarith [show 0 ≤ ε * x ^ 2 by positivity]

private lemma norm_laplacian_add_sq_expPlaneWaveGaussian_le (w : ℂ) {ε : ℝ} (hε : 0 < ε)
    (_hε1 : ε ≤ 1) (x : ℝ) :
    ‖Δ (expPlaneWaveGaussian w hε : 𝓢(ℝ, ℂ)) x +
        w ^ 2 * expPlaneWaveGaussian w hε x‖ ≤
      (4 * ‖w‖ * Real.sqrt ε + 6 * ε) * Real.exp (|w.im| * |x|) := by
  rw [laplacian_expPlaneWaveGaussian w hε x,
    show (-w ^ 2 - 4 * Complex.I * w * (ε : ℂ) * (x : ℂ) +
        4 * (ε : ℂ) ^ 2 * (x : ℂ) ^ 2 - 2 * (ε : ℂ)) * expPlaneWaveGaussian w hε x +
        w ^ 2 * expPlaneWaveGaussian w hε x =
      (-4 * Complex.I * w * (ε : ℂ) * (x : ℂ) + 4 * (ε : ℂ) ^ 2 * (x : ℂ) ^ 2 - 2 * (ε : ℂ)) *
        expPlaneWaveGaussian w hε x by ring,
    norm_mul, expPlaneWaveGaussian_apply, Complex.norm_exp]
  have hsq_re : ((ε : ℂ) * (x : ℂ) ^ 2).re = ε * x ^ 2 := by simp [sq]
  have hre : (Complex.I * w * (x : ℂ) - (ε : ℂ) * (x : ℂ) ^ 2).re = -(w.im * x) - ε * x ^ 2 := by
    rw [sub_re, hsq_re]; simp
  rw [hre, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
  have hw_exp : Real.exp (-(w.im * x)) ≤ Real.exp (|w.im| * |x|) :=
    Real.exp_le_exp.mpr ((neg_le_abs _).trans (by rw [abs_mul]))
  let u : ℝ := Real.sqrt ε * |x|
  have hu2 : u ^ 2 = ε * x ^ 2 := by
    dsimp [u]
    rw [mul_pow, Real.sq_sqrt hε.le, sq_abs]
  have hexp_u1 : u * Real.exp (-(ε * x ^ 2)) ≤ 1 := by
    rw [← hu2, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    have h1 : u ^ 2 + 1 ≤ Real.exp (u ^ 2) := Real.add_one_le_exp _
    nlinarith [sq_nonneg (u - 1)]
  have hexp_u2 : u ^ 2 * Real.exp (-(ε * x ^ 2)) ≤ 1 := by
    rw [← hu2, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (u ^ 2)]
  have hexp_u0 : Real.exp (-(ε * x ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hε.le (sq_nonneg x)))
  have hpoly : ‖-4 * Complex.I * w * (ε : ℂ) * (x : ℂ) +
      4 * (ε : ℂ) ^ 2 * (x : ℂ) ^ 2 - 2 * (ε : ℂ)‖ ≤
      4 * ‖w‖ * ε * |x| + 4 * ε ^ 2 * x ^ 2 + 2 * ε := by
    have h1 : ‖-4 * Complex.I * w * (ε : ℂ) * (x : ℂ)‖ = 4 * ‖w‖ * ε * |x| := by
      simp [abs_of_pos hε]
    have h2 : ‖4 * (ε : ℂ) ^ 2 * (x : ℂ) ^ 2‖ = 4 * ε ^ 2 * x ^ 2 := by
      simp [abs_of_pos hε]
    have h3 : ‖2 * (ε : ℂ)‖ = 2 * ε := by simp [abs_of_pos hε]
    calc ‖-4 * Complex.I * w * (ε : ℂ) * (x : ℂ) +
          4 * (ε : ℂ) ^ 2 * (x : ℂ) ^ 2 - 2 * (ε : ℂ)‖
        ≤ ‖-4 * Complex.I * w * (ε : ℂ) * (x : ℂ) + 4 * (ε : ℂ) ^ 2 * (x : ℂ) ^ 2‖ +
            ‖2 * (ε : ℂ)‖ := norm_sub_le _ _
      _ ≤ (‖-4 * Complex.I * w * (ε : ℂ) * (x : ℂ)‖ + ‖4 * (ε : ℂ) ^ 2 * (x : ℂ) ^ 2‖) +
            ‖2 * (ε : ℂ)‖ := by gcongr; exact norm_add_le _ _
      _ = 4 * ‖w‖ * ε * |x| + 4 * ε ^ 2 * x ^ 2 + 2 * ε := by rw [h1, h2, h3]
  have hgauss : (4 * ‖w‖ * ε * |x| + 4 * ε ^ 2 * x ^ 2 + 2 * ε) * Real.exp (-(ε * x ^ 2)) ≤
      4 * ‖w‖ * Real.sqrt ε + 6 * ε := by
    have ht1 : (4 * ‖w‖ * ε * |x|) * Real.exp (-(ε * x ^ 2)) ≤ 4 * ‖w‖ * Real.sqrt ε := by
      have heq : 4 * ‖w‖ * ε * |x| = (4 * ‖w‖ * Real.sqrt ε) * u := by
        calc 4 * ‖w‖ * ε * |x| = 4 * ‖w‖ * (Real.sqrt ε * Real.sqrt ε) * |x| := by
              rw [Real.mul_self_sqrt hε.le]
          _ = (4 * ‖w‖ * Real.sqrt ε) * u := by dsimp [u]; ring
      rw [heq, mul_assoc (4 * ‖w‖ * Real.sqrt ε)]
      exact mul_le_of_le_one_right (by positivity) hexp_u1
    have ht2 : (4 * ε ^ 2 * x ^ 2) * Real.exp (-(ε * x ^ 2)) ≤ 4 * ε := by
      have heq : 4 * ε ^ 2 * x ^ 2 = (4 * ε) * u ^ 2 := by rw [hu2]; ring
      rw [heq, mul_assoc (4 * ε)]
      exact mul_le_of_le_one_right (by positivity) hexp_u2
    have ht3 : (2 * ε) * Real.exp (-(ε * x ^ 2)) ≤ 2 * ε :=
      mul_le_of_le_one_right (by positivity) hexp_u0
    linarith [show (4 * ‖w‖ * ε * |x| + 4 * ε ^ 2 * x ^ 2 + 2 * ε) * Real.exp (-(ε * x ^ 2)) =
        (4 * ‖w‖ * ε * |x|) * Real.exp (-(ε * x ^ 2)) +
          (4 * ε ^ 2 * x ^ 2) * Real.exp (-(ε * x ^ 2)) +
          (2 * ε) * Real.exp (-(ε * x ^ 2)) by ring]
  calc ‖-4 * Complex.I * w * (ε : ℂ) * (x : ℂ) +
          4 * (ε : ℂ) ^ 2 * (x : ℂ) ^ 2 - 2 * (ε : ℂ)‖ *
        (Real.exp (-(w.im * x)) * Real.exp (-(ε * x ^ 2)))
      ≤ (4 * ‖w‖ * ε * |x| + 4 * ε ^ 2 * x ^ 2 + 2 * ε) *
          (Real.exp (|w.im| * |x|) * Real.exp (-(ε * x ^ 2))) := by gcongr
    _ = ((4 * ‖w‖ * ε * |x| + 4 * ε ^ 2 * x ^ 2 + 2 * ε) * Real.exp (-(ε * x ^ 2))) *
          Real.exp (|w.im| * |x|) := by ring
    _ ≤ (4 * ‖w‖ * Real.sqrt ε + 6 * ε) * Real.exp (|w.im| * |x|) := by gcongr

private def cleProd2D : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ where
  toFun v := (v 0, v 1)
  invFun p := WithLp.toLp 2 ![p.1, p.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)

private def measEquivProd2D : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma volume_preserving_measEquivProd2D :
    MeasurePreserving measEquivProd2D volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private def prodMul2D (φ ψ : 𝓢(ℝ, ℂ)) : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ cleProd2D
    (SchwartzMap.prodSMul (φ.postcompCLM Complex.reCLM) ψ +
      Complex.I • SchwartzMap.prodSMul (φ.postcompCLM Complex.imCLM) ψ)

@[simp]
private lemma prodMul2D_apply (φ ψ : 𝓢(ℝ, ℂ)) (v : EuclideanSpace ℝ (Fin 2)) :
    prodMul2D φ ψ v = φ (v 0) * ψ (v 1) := by
  simp only [prodMul2D, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, cleProd2D, LinearEquiv.coe_mk, ContinuousLinearEquiv.coe_mk,
    add_apply, smul_apply, SchwartzMap.prodSMul_apply,
    SchwartzMap.postcompCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.real_smul, smul_eq_mul]
  calc ((φ (v 0)).re : ℂ) * ψ (v 1) + Complex.I * (((φ (v 0)).im : ℂ) * ψ (v 1))
      = (((φ (v 0)).re : ℂ) + ((φ (v 0)).im : ℂ) * Complex.I) * ψ (v 1) := by ring
    _ = φ (v 0) * ψ (v 1) := by rw [Complex.re_add_im]

private lemma lineDerivOp_prodMul2D_zero (φ ψ : 𝓢(ℝ, ℂ)) :
    ∂_{EuclideanSpace.basisFun (Fin 2) ℝ 0} (prodMul2D φ ψ) =
      prodMul2D (SchwartzMap.derivCLM ℂ ℂ φ) ψ := by
  ext v
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he₀ : e₀ = WithLp.toLp 2 ![1, 0] := by
    ext i; fin_cases i <;> simp [e₀, EuclideanSpace.basisFun_apply]
  have hγ : HasDerivAt (fun t : ℝ ↦ v + t • e₀) e₀ 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e₀).const_add v
  have hcomp : HasDerivAt (fun t : ℝ ↦ prodMul2D φ ψ (v + t • e₀))
      (fderiv ℝ (prodMul2D φ ψ) v e₀) 0 := by
    simpa only [Function.comp_def, zero_smul, add_zero] using
      (prodMul2D φ ψ).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hγ
  have hval : ∀ t : ℝ, prodMul2D φ ψ (v + t • e₀) = φ (v 0 + t) * ψ (v 1) := fun t ↦ by
    simp [prodMul2D_apply, he₀]
  have hrhs : HasDerivAt (fun t : ℝ ↦ φ (v 0 + t) * ψ (v 1))
      (deriv φ (v 0) * ψ (v 1)) 0 := by
    have hadd : HasDerivAt (fun t : ℝ ↦ v 0 + t) 1 0 :=
      (hasDerivAt_id' (0 : ℝ)).const_add (v 0)
    have hφ : HasDerivAt φ (deriv φ (v 0)) (v 0 + 0) := by
      rw [add_zero]; exact φ.hasDerivAt (v 0)
    simpa using (hφ.scomp 0 hadd).mul_const (ψ (v 1))
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, prodMul2D_apply, SchwartzMap.derivCLM_apply]
  exact (hcomp.congr_of_eventuallyEq (.of_forall fun t ↦ (hval t).symm)).unique hrhs

private lemma lineDerivOp_prodMul2D_one (φ ψ : 𝓢(ℝ, ℂ)) :
    ∂_{EuclideanSpace.basisFun (Fin 2) ℝ 1} (prodMul2D φ ψ) =
      prodMul2D φ (SchwartzMap.derivCLM ℂ ℂ ψ) := by
  ext v
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 1
  have he₁ : e₁ = WithLp.toLp 2 ![0, 1] := by
    ext i; fin_cases i <;> simp [e₁, EuclideanSpace.basisFun_apply]
  have hγ : HasDerivAt (fun t : ℝ ↦ v + t • e₁) e₁ 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e₁).const_add v
  have hcomp : HasDerivAt (fun t : ℝ ↦ prodMul2D φ ψ (v + t • e₁))
      (fderiv ℝ (prodMul2D φ ψ) v e₁) 0 := by
    simpa only [Function.comp_def, zero_smul, add_zero] using
      (prodMul2D φ ψ).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hγ
  have hval : ∀ t : ℝ, prodMul2D φ ψ (v + t • e₁) = φ (v 0) * ψ (v 1 + t) := fun t ↦ by
    simp [prodMul2D_apply, he₁]
  have hrhs : HasDerivAt (fun t : ℝ ↦ φ (v 0) * ψ (v 1 + t))
      (φ (v 0) * deriv ψ (v 1)) 0 := by
    have hadd : HasDerivAt (fun t : ℝ ↦ v 1 + t) 1 0 :=
      (hasDerivAt_id' (0 : ℝ)).const_add (v 1)
    have hψ : HasDerivAt ψ (deriv ψ (v 1)) (v 1 + 0) := by
      rw [add_zero]; exact ψ.hasDerivAt (v 1)
    simpa using (hψ.scomp 0 hadd).const_mul (φ (v 0))
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, prodMul2D_apply, SchwartzMap.derivCLM_apply]
  exact (hcomp.congr_of_eventuallyEq (.of_forall fun t ↦ (hval t).symm)).unique hrhs

private lemma laplacian_prodMul2D (φ ψ : 𝓢(ℝ, ℂ)) (v : EuclideanSpace ℝ (Fin 2)) :
    Δ (prodMul2D φ ψ) v = Δ φ (v 0) * ψ (v 1) + φ (v 0) * Δ ψ (v 1) := by
  rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 2) ℝ) (prodMul2D φ ψ),
    Fin.sum_univ_two, add_apply, lineDerivOp_prodMul2D_zero,
    lineDerivOp_prodMul2D_zero, lineDerivOp_prodMul2D_one, lineDerivOp_prodMul2D_one]
  have hcoe : ∀ u : 𝓢(ℝ, ℂ), (SchwartzMap.derivCLM ℂ ℂ u : ℝ → ℂ) = deriv u :=
    fun _ ↦ funext fun _ ↦ rfl
  simp only [prodMul2D_apply, hcoe, SchwartzMap.laplacian_apply,
    InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ', iteratedDeriv_zero]

private lemma integrable_exp_abs_im_mul_helmholtzGreen2D {k w : ℂ} (hk : k.im < 0)
    (hw : StripDomain k w) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (|w.im| * |v 0|) * ‖helmholtzGreen2D k v‖) := by
  rw [integrable_polar_euclideanFinTwo_iff]
  obtain ⟨C₀, hC₀, hsmall⟩ := exists_norm_hankelH2_zero_le_one_add_log
  have hk_ne : k ≠ 0 := fun h ↦ by simp [h] at hk
  have hkn : 0 < ‖k‖ := norm_pos_iff.mpr hk_ne
  rw [stripDomain_def, abs_of_neg hk] at hw
  let a : ℝ := -k.im - |w.im|
  have ha : 0 < a := by dsimp [a]; linarith
  let C_small : ℝ := C₀ * (3 * ‖k‖⁻¹) * Real.exp (|w.im| * ‖k‖⁻¹ + (a / 2) * ‖k‖⁻¹)
  let C_large : ℝ := (2 / Real.pi) * Real.sqrt (2 / (-k.im)) * (1 + 2 / a)
  have hrad : ∀ r : ℝ, 0 < r →
      r * Real.exp (|w.im| * r) * ‖hankelH2 0 (k * (r : ℂ))‖ ≤
        max C_small C_large * Real.exp (-(a / 2) * r) := fun r hr ↦ by
    by_cases hkr : ‖k‖ * r ≤ 1
    · have hkr1 : ‖k * (r : ℂ)‖ ≤ 1 := by
        simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] using hkr
      have hbd := hsmall (k * (r : ℂ)) (mul_ne_zero hk_ne (ofReal_ne_zero.mpr hr.ne')) hkr1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] at hbd
      have hr_le : r ≤ ‖k‖⁻¹ := by rw [inv_eq_one_div, le_div_iff₀' hkn]; exact hkr
      have hml : (‖k‖ * r) * |Real.log (‖k‖ * r)| ≤ 2 := by
        rw [abs_of_nonpos (Real.log_nonpos (mul_pos hkn hr).le hkr)]
        have h1 : -Real.log (‖k‖ * r) = 2 * Real.log ((‖k‖ * r) ^ (-(1 / 2 : ℝ))) := by
          rw [Real.log_rpow (mul_pos hkn hr)]; ring
        have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (mul_pos hkn hr) (-(1 / 2 : ℝ)))
        have h3 : (‖k‖ * r) * (2 * (‖k‖ * r) ^ (-(1 / 2 : ℝ))) =
            2 * (‖k‖ * r) ^ (1 / 2 : ℝ) := by
          rw [mul_left_comm, ← Real.rpow_one_add' (mul_pos hkn hr).le (by norm_num)]
          norm_num
        have h4 : (‖k‖ * r) ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one (by positivity) hkr (by norm_num)
        nlinarith [mul_pos hkn hr]
      have hmul_le : r * (1 + |Real.log (‖k‖ * r)|) ≤ 3 * ‖k‖⁻¹ := by
        have h1 : r * |Real.log (‖k‖ * r)| = ‖k‖⁻¹ * ((‖k‖ * r) * |Real.log (‖k‖ * r)|) := by
          field_simp [hkn.ne']
        calc r * (1 + |Real.log (‖k‖ * r)|) = r + r * |Real.log (‖k‖ * r)| := by ring
          _ ≤ ‖k‖⁻¹ + ‖k‖⁻¹ * 2 := add_le_add hr_le (by
              rw [h1]
              exact mul_le_mul_of_nonneg_left hml (inv_nonneg.mpr hkn.le))
          _ = 3 * ‖k‖⁻¹ := by ring
      have hexp_le : Real.exp (|w.im| * r + (a / 2) * r) ≤
          Real.exp (|w.im| * ‖k‖⁻¹ + (a / 2) * ‖k‖⁻¹) := by
        apply Real.exp_le_exp.mpr
        gcongr
      calc r * Real.exp (|w.im| * r) * ‖hankelH2 0 (k * (r : ℂ))‖
          ≤ Real.exp (|w.im| * r) * (C₀ * (r * (1 + |Real.log (‖k‖ * r)|))) := by
            calc r * Real.exp (|w.im| * r) * ‖hankelH2 0 (k * (r : ℂ))‖
                = Real.exp (|w.im| * r) * (r * ‖hankelH2 0 (k * (r : ℂ))‖) := by ring
              _ ≤ Real.exp (|w.im| * r) * (r * (C₀ * (1 + |Real.log (‖k‖ * r)|))) := by gcongr
              _ = Real.exp (|w.im| * r) * (C₀ * (r * (1 + |Real.log (‖k‖ * r)|))) := by ring
        _ ≤ Real.exp (|w.im| * r) * (C₀ * (3 * ‖k‖⁻¹)) := by gcongr
        _ = C₀ * (3 * ‖k‖⁻¹) * Real.exp (|w.im| * r + (a / 2) * r) *
              Real.exp (-(a / 2) * r) := by
            rw [Real.exp_add, mul_assoc (C₀ * (3 * ‖k‖⁻¹)), mul_assoc (Real.exp (|w.im| * r)),
              ← Real.exp_add, show (a / 2) * r + -(a / 2) * r = 0 by ring,
              Real.exp_zero, mul_one]
            ring
        _ ≤ C_small * Real.exp (-(a / 2) * r) := by dsimp [C_small]; gcongr
        _ ≤ max C_small C_large * Real.exp (-(a / 2) * r) := by gcongr; exact le_max_left _ _
    · have him : (k * (r : ℂ)).im < 0 := by
        simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
        exact mul_neg_of_neg_of_pos hk hr
      have hbd := norm_hankelH2_zero_le him
      rw [show (k * (r : ℂ)).im = k.im * r by simp,
        show -(k.im * r) = (-k.im) * r by ring] at hbd
      have hsqrt : Real.sqrt (2 / ((-k.im) * r)) = Real.sqrt (2 / (-k.im)) / Real.sqrt r := by
        rw [show 2 / ((-k.im) * r) = (2 / (-k.im)) / r by ring,
          Real.sqrt_div (div_nonneg (by norm_num) (neg_pos.mpr hk).le)]
      have hsq : r / Real.sqrt r = Real.sqrt r := by
        rw [div_eq_iff (Real.sqrt_pos.mpr hr).ne', Real.mul_self_sqrt hr.le]
      have hexp_r : Real.sqrt r * Real.exp (-(a / 2) * r) ≤ 1 + 2 / a := by
        have h1 : Real.sqrt r ≤ 1 + r := by nlinarith [Real.sqrt_nonneg r, Real.sq_sqrt hr.le]
        have h2 : a / 2 * r + 1 ≤ Real.exp (a / 2 * r) := Real.add_one_le_exp _
        have hr_exp : r * Real.exp (-(a / 2) * r) ≤ 2 / a := by
          rw [show -(a / 2) * r = -(a / 2 * r) by ring, Real.exp_neg, ← div_eq_mul_inv,
            div_le_iff₀ (Real.exp_pos _)]
          calc r = (2 / a) * (a / 2 * r) := by field_simp [ha.ne']
            _ ≤ (2 / a) * Real.exp (a / 2 * r) := by gcongr; linarith
        have h_exp1 : Real.exp (-(a / 2) * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        calc Real.sqrt r * Real.exp (-(a / 2) * r)
            ≤ (1 + r) * Real.exp (-(a / 2) * r) := by gcongr
          _ = Real.exp (-(a / 2) * r) + r * Real.exp (-(a / 2) * r) := by ring
          _ ≤ 1 + 2 / a := add_le_add h_exp1 hr_exp
      have hexp_eq : Real.exp (|w.im| * r) * Real.exp (k.im * r) =
          Real.exp (-(a / 2) * r) * Real.exp (-(a / 2) * r) := by
        rw [← Real.exp_add, ← Real.exp_add, show |w.im| * r + k.im * r =
          -(a / 2) * r + -(a / 2) * r by dsimp [a]; ring]
      calc r * Real.exp (|w.im| * r) * ‖hankelH2 0 (k * (r : ℂ))‖
          ≤ r * Real.exp (|w.im| * r) *
              ((2 / Real.pi) * Real.sqrt (2 / ((-k.im) * r)) * Real.exp (k.im * r)) := by gcongr
        _ = (2 / Real.pi) * Real.sqrt (2 / (-k.im)) * (r / Real.sqrt r) *
              (Real.exp (|w.im| * r) * Real.exp (k.im * r)) := by rw [hsqrt]; ring
        _ = (2 / Real.pi) * Real.sqrt (2 / (-k.im)) *
              (Real.sqrt r * Real.exp (-(a / 2) * r)) * Real.exp (-(a / 2) * r) := by
            rw [hsq, hexp_eq]; ring
        _ ≤ C_large * Real.exp (-(a / 2) * r) := by dsimp [C_large]; gcongr
        _ ≤ max C_small C_large * Real.exp (-(a / 2) * r) := by gcongr; exact le_max_right _ _
  have ha2 : 0 < a / 2 := half_pos ha
  have hexp_int : IntegrableOn (fun r : ℝ ↦ (max C_small C_large / 4) * Real.exp (-(a / 2) * r))
      (Ioi 0) volume := by
    have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Ioi 0) volume := by
      simpa using Real.GammaIntegral_convergent (s := 1) zero_lt_one
    have h2 : IntegrableOn (fun x : ℝ ↦ (max C_small C_large / 4) * Real.exp (-(a / 2 * x)))
        (Ioi 0) volume :=
      ((integrableOn_Ioi_comp_mul_left_iff (fun u ↦ Real.exp (-u)) 0 ha2).2
        (by simpa [mul_zero] using h1)).const_mul (max C_small C_large / 4)
    exact h2.congr_fun (fun r _ ↦ by ring_nf) measurableSet_Ioi
  have hdom : IntegrableOn (fun p : ℝ × ℝ ↦ (max C_small C_large / 4) * Real.exp (-(a / 2) * p.1))
      (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) volume := by
    have hmul := hexp_int.mul_prod (integrableOn_const (μ := volume) (s := Ioo (-π) π)
      (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne))
    change Integrable _ _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hmul.congr (.of_forall fun p ↦ by simp)
  have hmeas_G : Measurable (helmholtzGreen2D k) := by
    refine measurable_of_continuousOn_compl_singleton (0 : EuclideanSpace ℝ (Fin 2)) ?_
    refine ContinuousOn.congr ?_ fun x _ ↦ (helmholtzGreen2D_def k x).symm
    refine continuousOn_const.mul ((analyticOnNhd_hankelH2 0).continuousOn.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_norm)).continuousOn
      fun x hx ↦ sub_mem_slitPlane_of_im_neg ?_)
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr (mem_compl_singleton_iff.mp hx)
    simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
    exact mul_neg_of_neg_of_pos hk hn
  have hm : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦
        p.1 • (Real.exp (|w.im| * |(polarVec2D p.1 p.2) 0|) *
          ‖helmholtzGreen2D k (polarVec2D p.1 p.2)‖))
      (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (-π) π)) :=
    (continuous_fst.measurable.smul
      (((Real.continuous_exp.comp (continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp
        continuous_polarVec2D |>.abs))).measurable).mul
          (hmeas_G.comp measurable_polarVec2D).norm))
      |>.aestronglyMeasurable
  refine hdom.mono' hm ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p ⟨hp1, _⟩
  rw [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_of_pos hp1,
    abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)), helmholtzGreen2D_def,
    norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat, norm_polarVec2D_of_nonneg hp1.le]
  have hp0 : |(polarVec2D p.1 p.2) 0| ≤ p.1 := by
    rw [polarVec2D_apply_zero, abs_mul, abs_of_pos hp1]
    exact mul_le_of_le_one_right hp1.le (Real.abs_cos_le_one _)
  have hexp_p : Real.exp (|w.im| * |(polarVec2D p.1 p.2) 0|) ≤ Real.exp (|w.im| * p.1) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp0 (abs_nonneg _))
  calc p.1 * (Real.exp (|w.im| * |(polarVec2D p.1 p.2) 0|) *
        ((1 / 4 : ℝ) * ‖hankelH2 0 (k * (p.1 : ℂ))‖))
      ≤ p.1 * (Real.exp (|w.im| * p.1) * ((1 / 4 : ℝ) * ‖hankelH2 0 (k * (p.1 : ℂ))‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_p (by positivity)) hp1.le
    _ = (1 / 4 : ℝ) * (p.1 * Real.exp (|w.im| * p.1) * ‖hankelH2 0 (k * (p.1 : ℂ))‖) := by ring
    _ ≤ (1 / 4 : ℝ) * (max C_small C_large * Real.exp (-(a / 2) * p.1)) :=
        mul_le_mul_of_nonneg_left (hrad p.1 hp1) (by positivity)
    _ = (max C_small C_large / 4) * Real.exp (-(a / 2) * p.1) := by ring

/-- **Equation (22)**: For `Im k < 0` and `StripDomain k w`, the 1D Fourier transform
`G̃(w, y) = helmholtzGreen1DFourier k w y` satisfies the reduced Helmholtz ODE
`Δ G̃ + (k ^ 2 - w ^ 2) • G̃ = δ₀` in `𝓢'(ℝ, ℂ)`. -/
theorem helmholtzGreen1DFourierTempered_pde {k w : ℂ} (hk : k.im < 0)
    (hw : StripDomain k w) :
    Δ (helmholtzGreen1DFourierTempered hk hw) +
        (k ^ 2 - w ^ 2) • helmholtzGreen1DFourierTempered hk hw =
      TemperedDistribution.delta 0 := by
  ext ψ
  simp only [add_apply, smul_apply, smul_eq_mul,
    TemperedDistribution.laplacian_apply_apply, helmholtzGreen1DFourierTempered_apply,
    TemperedDistribution.delta_apply]
  let Ψ : 𝓢(ℝ, ℂ) := Δ ψ + (k ^ 2 - w ^ 2) • ψ
  have hΨ_coe : ∀ y : ℝ, Ψ y = Δ (ψ : ℝ → ℂ) y + (k ^ 2 - w ^ 2) * ψ y := fun y ↦ by
    simp [Ψ, SchwartzMap.laplacian_apply, smul_eq_mul]
  let M : ℝ := ∫ v : EuclideanSpace ℝ (Fin 2), Real.exp (|w.im| * |v 0|) * ‖helmholtzGreen2D k v‖
  have hM_int : Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (|w.im| * |v 0|) * ‖helmholtzGreen2D k v‖) :=
    integrable_exp_abs_im_mul_helmholtzGreen2D hk hw
  let Cψ : ℝ := SchwartzMap.seminorm ℂ 0 0 ψ
  let CΨ : ℝ := SchwartzMap.seminorm ℂ 0 0 Ψ
  let I₁ : ℝ → ℂ := fun ε ↦ if hε : 0 < ε then
    ∫ v : EuclideanSpace ℝ (Fin 2),
      ((Δ (expPlaneWaveGaussian w hε) (v 0) + w ^ 2 * expPlaneWaveGaussian w hε (v 0)) * ψ (v 1)) *
        helmholtzGreen2D k v else 0
  let I₂ : ℝ → ℂ := fun ε ↦ if hε : 0 < ε then
    ∫ v : EuclideanSpace ℝ (Fin 2),
      (expPlaneWaveGaussian w hε (v 0) * Ψ (v 1)) * helmholtzGreen2D k v else 0
  have hsplit : ∀ ε : ℝ, (hε : 0 < ε) → I₁ ε + I₂ ε = ψ 0 := fun ε hε ↦ by
    let Φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := prodMul2D (expPlaneWaveGaussian w hε) ψ
    have hpde := congrArg (fun u : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ) ↦ u Φ)
      (helmholtzGreen2DTempered_pde hk)
    simp only [add_apply, smul_apply, smul_eq_mul,
      TemperedDistribution.laplacian_apply_apply, helmholtzGreen2DTempered_apply,
      TemperedDistribution.delta_apply] at hpde
    have hΦ0 : Φ 0 = ψ 0 := by
      simp [Φ, prodMul2D_apply, expPlaneWaveGaussian_apply]
    rw [hΦ0] at hpde
    have hint1 : Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦
        (Δ (Φ : EuclideanSpace ℝ (Fin 2) → ℂ) v) * helmholtzGreen2D k v) := by
      simpa [SchwartzMap.laplacian_apply] using integrable_schwartz_mul_helmholtzGreen2D hk (Δ Φ)
    have hint2 : Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦
        (k ^ 2 * Φ v) * helmholtzGreen2D k v) := by
      have h := integrable_schwartz_mul_helmholtzGreen2D hk ((k ^ 2) • Φ)
      simpa [smul_eq_mul] using h
    have hsum_int :
        ∫ v : EuclideanSpace ℝ (Fin 2),
          (Δ (Φ : EuclideanSpace ℝ (Fin 2) → ℂ) v * helmholtzGreen2D k v +
            (k ^ 2 * Φ v) * helmholtzGreen2D k v) = ψ 0 := by
      rw [integral_add hint1 hint2]
      have hmul : ∫ v : EuclideanSpace ℝ (Fin 2), (k ^ 2 * Φ v) * helmholtzGreen2D k v =
          k ^ 2 * ∫ v : EuclideanSpace ℝ (Fin 2), Φ v * helmholtzGreen2D k v := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun v ↦ by ring)
      have hlap : (fun v ↦ Δ (Φ : EuclideanSpace ℝ (Fin 2) → ℂ) v * helmholtzGreen2D k v) =
          (fun v ↦ (Δ Φ) v * helmholtzGreen2D k v) := by
        ext v; simp [SchwartzMap.laplacian_apply]
      rw [hlap, hmul]
      exact hpde
    have h_eq1 : Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦
        ((Δ (expPlaneWaveGaussian w hε) (v 0) +
          w ^ 2 * expPlaneWaveGaussian w hε (v 0)) * ψ (v 1)) * helmholtzGreen2D k v) := by
      let φ₁ : 𝓢(ℝ, ℂ) := Δ (expPlaneWaveGaussian w hε) + w ^ 2 • expPlaneWaveGaussian w hε
      have h := integrable_schwartz_mul_helmholtzGreen2D hk (prodMul2D φ₁ ψ)
      refine h.congr (.of_forall fun v ↦ ?_)
      simp [φ₁, prodMul2D_apply, smul_eq_mul]
    have h_eq2 : Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦
        (expPlaneWaveGaussian w hε (v 0) * Ψ (v 1)) * helmholtzGreen2D k v) := by
      have h := integrable_schwartz_mul_helmholtzGreen2D hk
        (prodMul2D (expPlaneWaveGaussian w hε) Ψ)
      refine h.congr (.of_forall fun v ↦ ?_)
      simp [prodMul2D_apply]
    have hsplit_fn : ∀ v : EuclideanSpace ℝ (Fin 2),
        Δ (Φ : EuclideanSpace ℝ (Fin 2) → ℂ) v * helmholtzGreen2D k v +
          (k ^ 2 * Φ v) * helmholtzGreen2D k v =
        ((Δ (expPlaneWaveGaussian w hε) (v 0) + w ^ 2 * expPlaneWaveGaussian w hε (v 0)) *
            ψ (v 1)) * helmholtzGreen2D k v +
          (expPlaneWaveGaussian w hε (v 0) * Ψ (v 1)) * helmholtzGreen2D k v := fun v ↦ by
      rw [← SchwartzMap.laplacian_apply Φ v,
        show Φ = prodMul2D (expPlaneWaveGaussian w hε) ψ from rfl,
        laplacian_prodMul2D, prodMul2D_apply, hΨ_coe]
      simp only [SchwartzMap.laplacian_apply]
      ring
    dsimp only [I₁, I₂]
    rw [dite_eq_left hε, dite_eq_left hε, ← integral_add h_eq1 h_eq2]
    exact (integral_congr_ae (.of_forall fun v ↦ (hsplit_fn v).symm)).trans hsum_int
  have hI₁_lim : Tendsto I₁ (𝓝[>] 0) (𝓝 0) := by
    have hbound : Tendsto (fun ε : ℝ ↦ (4 * ‖w‖ * Real.sqrt ε + 6 * ε) * Cψ * M)
        (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ ↦ (4 * ‖w‖ * Real.sqrt ε + 6 * ε) * Cψ * M) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε
      (hε : 0 < ε) ⟨_, hε1⟩
    dsimp only [I₁]
    rw [dite_eq_left hε]
    have hint_ε : Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦
        ((Δ (expPlaneWaveGaussian w hε) (v 0) + w ^ 2 * expPlaneWaveGaussian w hε (v 0)) *
          ψ (v 1)) * helmholtzGreen2D k v) := by
      let φ₁ : 𝓢(ℝ, ℂ) := Δ (expPlaneWaveGaussian w hε) + w ^ 2 • expPlaneWaveGaussian w hε
      exact (integrable_schwartz_mul_helmholtzGreen2D hk (prodMul2D φ₁ ψ)).congr
        (.of_forall fun v ↦ by simp [φ₁, prodMul2D_apply, smul_eq_mul])
    calc ‖∫ v : EuclideanSpace ℝ (Fin 2),
          ((Δ (expPlaneWaveGaussian w hε) (v 0) + w ^ 2 * expPlaneWaveGaussian w hε (v 0)) *
            ψ (v 1)) * helmholtzGreen2D k v‖
        ≤ ∫ v : EuclideanSpace ℝ (Fin 2),
            ‖((Δ (expPlaneWaveGaussian w hε) (v 0) + w ^ 2 * expPlaneWaveGaussian w hε (v 0)) *
              ψ (v 1)) * helmholtzGreen2D k v‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ v : EuclideanSpace ℝ (Fin 2),
            ((4 * ‖w‖ * Real.sqrt ε + 6 * ε) * Cψ) *
              (Real.exp (|w.im| * |v 0|) * ‖helmholtzGreen2D k v‖) := by
          refine integral_mono hint_ε.norm (hM_int.const_mul _) fun v ↦ ?_
          rw [norm_mul, norm_mul]
          have h1 := norm_laplacian_add_sq_expPlaneWaveGaussian_le w hε hε1 (v 0)
          have h2 : ‖ψ (v 1)‖ ≤ Cψ := by
            simpa [Cψ, norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 ψ (v 1)
          calc ‖Δ (expPlaneWaveGaussian w hε) (v 0) + w ^ 2 * expPlaneWaveGaussian w hε (v 0)‖ *
                ‖ψ (v 1)‖ * ‖helmholtzGreen2D k v‖
              ≤ ((4 * ‖w‖ * Real.sqrt ε + 6 * ε) * Real.exp (|w.im| * |v 0|)) * Cψ *
                  ‖helmholtzGreen2D k v‖ := by gcongr
            _ = ((4 * ‖w‖ * Real.sqrt ε + 6 * ε) * Cψ) *
                  (Real.exp (|w.im| * |v 0|) * ‖helmholtzGreen2D k v‖) := by ring
      _ = (4 * ‖w‖ * Real.sqrt ε + 6 * ε) * Cψ * M := by rw [integral_const_mul]
  let F_lim : EuclideanSpace ℝ (Fin 2) → ℂ := fun v ↦
    (Complex.exp (Complex.I * w * (v 0 : ℂ)) * Ψ (v 1)) * helmholtzGreen2D k v
  have hF_lim_int : Integrable F_lim := by
    have hmeas : AEStronglyMeasurable F_lim volume := by
      have hmeas_G : Measurable (helmholtzGreen2D k) := by
        refine measurable_of_continuousOn_compl_singleton (0 : EuclideanSpace ℝ (Fin 2)) ?_
        refine ContinuousOn.congr ?_ fun x _ ↦ (helmholtzGreen2D_def k x).symm
        refine continuousOn_const.mul ((analyticOnNhd_hankelH2 0).continuousOn.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp continuous_norm)).continuousOn
          fun x hx ↦ sub_mem_slitPlane_of_im_neg ?_)
        have hn : 0 < ‖x‖ := norm_pos_iff.mpr (mem_compl_singleton_iff.mp hx)
        simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
        exact mul_neg_of_neg_of_pos hk hn
      have hc : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦
          Complex.exp (Complex.I * w * (v 0 : ℂ)) * Ψ (v 1)) := by
        refine (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (PiLp.continuous_apply 2 _ 0)))).mul (Ψ.continuous.comp (PiLp.continuous_apply 2 _ 1))
      exact (hc.measurable.mul hmeas_G).aestronglyMeasurable
    refine (hM_int.const_mul CΨ).mono' hmeas (.of_forall fun v ↦ ?_)
    dsimp only [F_lim]
    rw [norm_mul, norm_mul]
    have hre : (Complex.I * w * (v 0 : ℂ)).re = -(w.im * v 0) := by simp
    have h1 : Real.exp (Complex.I * w * (v 0 : ℂ)).re ≤ Real.exp (|w.im| * |v 0|) :=
      Real.exp_le_exp.mpr (hre ▸ (neg_le_abs _).trans (by rw [abs_mul]))
    have h2 : ‖Ψ (v 1)‖ ≤ CΨ := by
      simpa [CΨ, norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 Ψ (v 1)
    calc ‖Complex.exp (Complex.I * w * (v 0 : ℂ))‖ * ‖Ψ (v 1)‖ * ‖helmholtzGreen2D k v‖
        ≤ Real.exp (|w.im| * |v 0|) * CΨ * ‖helmholtzGreen2D k v‖ := by
          rw [Complex.norm_exp]; gcongr
      _ = CΨ * (Real.exp (|w.im| * |v 0|) * ‖helmholtzGreen2D k v‖) := by ring
  let G₂ : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ := fun ε v ↦
    (Complex.exp (Complex.I * w * (v 0 : ℂ) - (ε : ℂ) * (v 0 : ℂ) ^ 2) * Ψ (v 1)) *
      helmholtzGreen2D k v
  have hG₂_lim : Tendsto (fun ε : ℝ ↦ ∫ v : EuclideanSpace ℝ (Fin 2), G₂ ε v) (𝓝[>] 0)
      (𝓝 (∫ v : EuclideanSpace ℝ (Fin 2), F_lim v)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun v ↦ CΨ * (Real.exp (|w.im| * |v 0|) * ‖helmholtzGreen2D k v‖)) ?_ ?_
      (hM_int.const_mul CΨ) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine (integrable_schwartz_mul_helmholtzGreen2D hk
        (prodMul2D (expPlaneWaveGaussian w hε) Ψ)).aestronglyMeasurable.congr ?_
      exact .of_forall fun v ↦ by simp [G₂, prodMul2D_apply, expPlaneWaveGaussian_apply]
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards with v
      change ‖(expPlaneWaveGaussian w hε (v 0) * Ψ (v 1)) * helmholtzGreen2D k v‖ ≤ _
      rw [norm_mul, norm_mul]
      have h1 := norm_expPlaneWaveGaussian_le w hε (v 0)
      have h2 : ‖Ψ (v 1)‖ ≤ CΨ := by
        simpa [CΨ, norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 Ψ (v 1)
      calc ‖expPlaneWaveGaussian w hε (v 0)‖ * ‖Ψ (v 1)‖ * ‖helmholtzGreen2D k v‖
          ≤ Real.exp (|w.im| * |v 0|) * CΨ * ‖helmholtzGreen2D k v‖ := by gcongr
        _ = CΨ * (Real.exp (|w.im| * |v 0|) * ‖helmholtzGreen2D k v‖) := by ring
    · filter_upwards with v
      have hc : Continuous (fun ε : ℝ ↦
          (Complex.exp (Complex.I * w * (v 0 : ℂ) - (ε : ℂ) * (v 0 : ℂ) ^ 2) * Ψ (v 1)) *
            helmholtzGreen2D k v) := by fun_prop
      simpa [G₂, F_lim] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hI₂_lim : Tendsto I₂ (𝓝[>] 0) (𝓝 (∫ v : EuclideanSpace ℝ (Fin 2), F_lim v)) := by
    refine hG₂_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    dsimp only [I₂, G₂]
    rw [dite_eq_left hε]
    simp only [expPlaneWaveGaussian_apply]
  have hF_fubini : ∫ v : EuclideanSpace ℝ (Fin 2), F_lim v =
      ∫ y : ℝ, (Δ (ψ : ℝ → ℂ) y + (k ^ 2 - w ^ 2) * ψ y) * helmholtzGreen1DFourier k w y := by
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦ F_lim (measEquivProd2D.symm p)) volume :=
      (volume_preserving_measEquivProd2D.symm.integrable_comp_emb
        measEquivProd2D.symm.measurableEmbedding).mpr hF_lim_int
    have hchg : ∫ v : EuclideanSpace ℝ (Fin 2), F_lim v =
        ∫ p : ℝ × ℝ, F_lim (measEquivProd2D.symm p) :=
      (volume_preserving_measEquivProd2D.symm.integral_comp
        measEquivProd2D.symm.measurableEmbedding F_lim).symm
    rw [hchg]
    rw [Measure.volume_eq_prod] at hprod_int ⊢
    rw [integral_prod_symm _ hprod_int]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [← hΨ_coe y, helmholtzGreen1DFourier_def, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [F_lim]
    have hpt : measEquivProd2D.symm (x, y) = WithLp.toLp 2 ![x, y] := by
      ext i; fin_cases i <;> rfl
    rw [hpt]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hlim_sum := hI₁_lim.add hI₂_lim
  rw [zero_add] at hlim_sum
  have hev_const : (fun ε : ℝ ↦ I₁ ε + I₂ ε) =ᶠ[𝓝[>] 0] fun _ ↦ ψ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact hsplit ε hε
  have hconst_lim := tendsto_nhds_unique (hlim_sum.congr' hev_const) tendsto_const_nhds
  rw [hF_fubini] at hconst_lim
  obtain ⟨C, _, hbd⟩ := exists_norm_helmholtzGreen1DFourier_le hk hw
  have hint_fn : ∀ u : 𝓢(ℝ, ℂ), Integrable (fun y : ℝ ↦ u y * helmholtzGreen1DFourier k w y) :=
    fun u ↦ ((u.integrable (μ := volume)).norm.const_mul C).mono'
      (u.continuous.mul (continuous_helmholtzGreen1DFourier hk hw)).aestronglyMeasurable
      (.of_forall fun y ↦ by
        rw [norm_mul, mul_comm C]
        exact mul_le_mul_of_nonneg_left (hbd y) (norm_nonneg _))
  have h1 := hint_fn (Δ ψ)
  have h2 := hint_fn ψ
  rw [← hconst_lim, ← integral_const_mul (k ^ 2 - w ^ 2), ← integral_add h1 (h2.const_mul _)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [SchwartzMap.laplacian_apply]
  ring

end Papers.arxiv_2001_11987

end
