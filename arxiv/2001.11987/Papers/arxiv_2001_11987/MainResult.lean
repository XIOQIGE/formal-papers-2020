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

public import Papers.arxiv_2001_11987.Defs
public import Papers.arxiv_2001_11987.DifferentialEquation
public import Papers.arxiv_2001_11987.LaplaceAuxiliary
public import Papers.arxiv_2001_11987.AsymptoticConstants
public import Papers.arxiv_2001_11987.Remarks

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Main Results: Equation (1), Slit-Plane Continuation, Boundary Limits, and Conjugate Theorem

Final synthesis of *How Not to Compute a Fourier Transform* (`arXiv:2001.11987v1`), establishing:

1. **Unconditional closed form for `F(ζ)` and Eq. (19)**:
   `scaledTransform_eq_I_div_sqrt` (`F(ζ) = i / √(1 - ζ^2)` on `{ζ | ζ.im < 0}`) and
   `tendsto_mul_hankelCosTransform_atTop` (`w L(k, w) → i` as `w → +∞`).
2. **Branch-matching on positive reals `w > 0`**:
   `branchSqrtSubSq_div_atTop` and `hankelCosTransform_ofReal_pos`, using explicit lower-half-plane
   argument convergence `arg → -π` at negative reals.
3. **Equation (1) on the strip `|Im w| < |Im k|`**:
   `hankelCosTransform_eq` and `hankelCosTransform_eq_of_waveNumberDomain` by analytic
   continuation along the convex strip `StripDomain k`.
4. **Slit-plane analytic continuation (Footnote 3)**:
   `hankelCosTransformExt`, `analyticOnNhd_hankelCosTransformExt`,
   `hankelCosTransformExt_eq_on_strip`, and `unique_analyticContinuation_slitDomain`.
5. **Non-dissipative boundary limits `Im k ↑ 0` (Footnote 1)**:
   both sub-critical (`|w| < k₀`) and super-critical (`k₀ < |w|`) limits of `L(k₀ - i ε, w)`
   as `ε ↓ 0+`.
6. **Conjugate `H_0^{(1)}` theorem, slit continuation, boundary limits, and `(C, D)` (Section 5)**:
   `hankelH1CosTransform_eq`, `unique_hankelH1_analyticContinuation_slitDomain`,
   `tendsto_hankelH1CosTransform_{subcritical,supercritical}`, and
   `solveCD_unconditional_selfConsistent`.

## Source correspondence

* `arXiv:2001.11987v1`, Sections 1–3 and 5, Equations (1), (7), (19), (30)–(32), Footnotes 1 and 3.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2001_11987

/-! ### Unconditional Closed Form for `F(ζ)` and Large-`w` Asymptotics (Eq. (19)) -/

/-- Closed-form evaluation of the scaled transform on `{ζ : ℂ | ζ.im < 0}` (Eq. (7) with
`A = i` and `B = 0`): `F(ζ) = i / √(1 - ζ^2)`. -/
theorem scaledTransform_eq_I_div_sqrt {ζ : ℂ} (hζ : ζ.im < 0) :
    scaledTransform ζ = Complex.I / (1 - ζ ^ 2) ^ (1 / 2 : ℂ) := by
  obtain ⟨A, B, hAB⟩ := exists_scaledTransform_eq_generalSolution
  obtain ⟨rfl, rfl⟩ := constants_eq_zero_and_I hAB
  rw [hAB ζ hζ, zero_div, zero_mul, add_zero]

/-- Unconditional large-`w` limit `w * L(k, w) → i` as `w → +∞` (Eq. (19)) for `k` in
`WaveNumberDomain`. -/
theorem tendsto_mul_hankelCosTransform_atTop {k : ℂ} (hk : WaveNumberDomain k) :
    Tendsto (fun w : ℝ ↦ (w : ℂ) * hankelCosTransform k (w : ℂ)) atTop (𝓝 Complex.I) :=
  tendsto_mul_hankelCosTransform_atTop_of_generalSolution hk
    exists_scaledTransform_eq_generalSolution

/-! ### Lower-Half-Plane Square-Root Branch Limits and Positive-Real Matching -/

private lemma tendsto_div_ofReal_atTop (k : ℂ) :
    Tendsto (fun w : ℝ ↦ k / (w : ℂ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun w : ℝ ↦ k * ((w⁻¹ : ℝ) : ℂ)) atTop (𝓝 (k * ((0 : ℝ) : ℂ))) :=
    tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero)
  rw [ofReal_zero, mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w _
  rw [ofReal_inv, div_eq_mul_inv]

private lemma tendsto_cpow_half_of_pos {α : Type*} {l : Filter α} {f : α → ℂ} {r : ℝ}
    (hr : 0 < r) (hf : Tendsto f l (𝓝 (r : ℂ))) :
    Tendsto (fun a ↦ f a ^ (1 / 2 : ℂ)) l (𝓝 (Real.sqrt r : ℂ)) := by
  have hslit : (r : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (by simpa using hr))
  have hcont : ContinuousAt (fun z : ℂ ↦ z ^ (1 / 2 : ℂ)) (r : ℂ) :=
    (differentiableAt_id.cpow_const hslit).continuousAt
  have heq : (r : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt r : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hr.le]
    norm_num
  exact heq ▸ hcont.tendsto.comp hf

private lemma tendsto_cpow_half_of_im_neg {α : Type*} {l : Filter α} {f : α → ℂ} {r : ℝ}
    (hr : r < 0) (hf : Tendsto f l (𝓝 (r : ℂ))) (hf_im : ∀ᶠ a in l, (f a).im < 0) :
    Tendsto (fun a ↦ f a ^ (1 / 2 : ℂ)) l (𝓝 (-Complex.I * (Real.sqrt (-r) : ℂ))) := by
  have hr_pos : 0 < -r := neg_pos.mpr hr
  have hre_lim : Tendsto (fun a ↦ (f a).re) l (𝓝 r) := by
    simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp hf
  have hf_re : ∀ᶠ a in l, (f a).re < 0 := hre_lim.eventually (Iio_mem_nhds hr)
  have hf_ne : ∀ᶠ a in l, f a ≠ 0 := hf_im.mono fun a ha h0 ↦ by simp [h0] at ha
  have hnorm : Tendsto (fun a ↦ ‖f a‖) l (𝓝 (-r)) := by
    have h := continuous_norm.continuousAt.tendsto.comp hf
    simpa [Function.comp_def, Complex.norm_real, Real.norm_of_nonpos hr.le] using h
  have him_neg_lim : Tendsto (fun a ↦ (-f a).im) l (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_im.continuousAt.tendsto.comp hf.neg
  have harg : Tendsto (fun a ↦ (f a).arg) l (𝓝 (-Real.pi)) := by
    have hdiv : Tendsto (fun a ↦ (-f a).im / ‖f a‖) l (𝓝 (0 / (-r))) :=
      him_neg_lim.div hnorm hr_pos.ne'
    rw [zero_div] at hdiv
    have harcsin : Tendsto (fun a ↦ Real.arcsin ((-f a).im / ‖f a‖) - Real.pi) l
        (𝓝 (Real.arcsin 0 - Real.pi)) :=
      (Real.continuous_arcsin.continuousAt.tendsto.comp hdiv).sub tendsto_const_nhds
    rw [Real.arcsin_zero, zero_sub] at harcsin
    refine harcsin.congr' ?_
    filter_upwards [hf_re, hf_im] with a ha_re ha_im
    exact (Complex.arg_of_re_neg_of_im_neg ha_re ha_im).symm
  have hlog_norm : Tendsto (fun a ↦ Real.log ‖f a‖) l (𝓝 (Real.log (-r))) :=
    (Real.continuousAt_log hr_pos.ne').tendsto.comp hnorm
  have hlog_c : Tendsto
      (fun a ↦ ((Real.log ‖f a‖ : ℂ) + ((f a).arg : ℂ) * Complex.I) * (1 / 2 : ℂ))
      l (𝓝 (((Real.log (-r) : ℂ) + (-Real.pi : ℂ) * Complex.I) * (1 / 2 : ℂ))) := by
    have hlog1 : Tendsto (fun a ↦ (Real.log ‖f a‖ : ℂ)) l (𝓝 (Real.log (-r) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hlog_norm
    have harg1 : Tendsto (fun a ↦ ((f a).arg : ℂ)) l (𝓝 (-Real.pi : ℂ)) := by
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp harg
    exact (hlog1.add (harg1.mul (tendsto_const_nhds (x := Complex.I)))).mul
      (tendsto_const_nhds (x := (1 / 2 : ℂ)))
  have hexp := Complex.continuous_exp.continuousAt.tendsto.comp hlog_c
  have hlim_eq : Complex.exp (((Real.log (-r) : ℂ) + (-Real.pi : ℂ) * Complex.I) * (1 / 2 : ℂ)) =
      -Complex.I * (Real.sqrt (-r) : ℂ) := by
    rw [show ((Real.log (-r) : ℂ) + (-Real.pi : ℂ) * Complex.I) * (1 / 2 : ℂ) =
        ((Real.log (-r) * (1 / 2) : ℝ) : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    rw [Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hr_pos, ← Real.sqrt_eq_rpow,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg,
      Real.sin_pi_div_two]
    push_cast
    ring
  rw [hlim_eq] at hexp
  refine hexp.congr' ?_
  filter_upwards [hf_ne] with a ha
  rw [cpow_def_of_ne_zero ha]
  congr 2

private lemma ofReal_mul_cpow_half {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) :
    ((r : ℂ) * z) ^ (1 / 2 : ℂ) = (r : ℂ) ^ (1 / 2 : ℂ) * z ^ (1 / 2 : ℂ) := by
  have hr_c : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hr_c hz), cpow_def_of_ne_zero hr_c,
    cpow_def_of_ne_zero hz, Complex.log_ofReal_mul hr hz, Complex.ofReal_log hr.le, add_mul,
    Complex.exp_add]

private lemma tendsto_mul_hankelCosTransform_atTop_of_im_neg {k : ℂ} (hk : k.im < 0) :
    Tendsto (fun w : ℝ ↦ (w : ℂ) * hankelCosTransform k (w : ℂ)) atTop (𝓝 Complex.I) := by
  have hbase : Tendsto (fun w : ℝ ↦ 1 - (k / (w : ℂ)) ^ 2) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℂ))).sub ((tendsto_div_ofReal_atTop k).pow 2)
    simpa using h
  have h1 : (1 : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl zero_lt_one)
  have hsqrt : Tendsto (fun w : ℝ ↦ (1 - (k / (w : ℂ)) ^ 2) ^ (1 / 2 : ℂ)) atTop (𝓝 1) := by
    have hcont : ContinuousAt (fun z : ℂ ↦ z ^ (1 / 2 : ℂ)) 1 :=
      (differentiableAt_id.cpow_const h1).continuousAt
    simpa [Function.comp_def] using hcont.tendsto.comp hbase
  have hlim : Tendsto (fun w : ℝ ↦ Complex.I / (1 - (k / (w : ℂ)) ^ 2) ^ (1 / 2 : ℂ))
      atTop (𝓝 Complex.I) := by
    have h := (tendsto_const_nhds (x := Complex.I)).div hsqrt one_ne_zero
    rw [div_one] at h
    exact h
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  have hw_c : (w : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw.ne'
  have hζ : (k / (w : ℂ)).im < 0 := by
    rw [div_ofReal_im]
    exact div_neg_of_neg_of_pos hk hw
  rw [hankelCosTransform_eq_div_mul_scaledTransform k hw, ← mul_assoc, mul_inv_cancel₀ hw_c,
    one_mul, scaledTransform_eq_I_div_sqrt hζ]

/-- Large-`w` limit of the canonical square-root branch for `Im k < 0`:
`(branchSqrtSubSq k w)⁻¹ * w → i` as `w → +∞`. -/
theorem branchSqrtSubSq_div_atTop {k : ℂ} (hk : k.im < 0) :
    Tendsto (fun w : ℝ ↦ (branchSqrtSubSq k (w : ℂ))⁻¹ * (w : ℂ)) atTop (𝓝 Complex.I) := by
  let p : ℝ → ℂ := fun w ↦ (k / (w : ℂ) - 1) ^ (1 / 2 : ℂ) * (k / (w : ℂ) + 1) ^ (1 / 2 : ℂ)
  have hp_sub : Tendsto (fun w : ℝ ↦ (k / (w : ℂ) - 1) ^ (1 / 2 : ℂ)) atTop
      (𝓝 (-Complex.I)) := by
    have hbase : Tendsto (fun w : ℝ ↦ k / (w : ℂ) - 1) atTop (𝓝 ((-1 : ℝ) : ℂ)) := by
      have h := (tendsto_div_ofReal_atTop k).sub (tendsto_const_nhds (x := (1 : ℂ)))
      simpa using h
    have him : ∀ᶠ w : ℝ in atTop, (k / (w : ℂ) - 1).im < 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
      rw [sub_im, one_im, sub_zero, div_ofReal_im]
      exact div_neg_of_neg_of_pos hk hw
    have hlim := tendsto_cpow_half_of_im_neg (by norm_num : (-1 : ℝ) < 0) hbase him
    simpa using hlim
  have hp_add : Tendsto (fun w : ℝ ↦ (k / (w : ℂ) + 1) ^ (1 / 2 : ℂ)) atTop (𝓝 1) := by
    have hbase : Tendsto (fun w : ℝ ↦ k / (w : ℂ) + 1) atTop (𝓝 ((1 : ℝ) : ℂ)) := by
      have h := (tendsto_div_ofReal_atTop k).add (tendsto_const_nhds (x := (1 : ℂ)))
      simpa using h
    have hlim := tendsto_cpow_half_of_pos zero_lt_one hbase
    simpa using hlim
  have hp : Tendsto p atTop (𝓝 (-Complex.I)) := by
    have h := hp_sub.mul hp_add
    simpa [p] using h
  have hinv : Tendsto (fun w : ℝ ↦ (p w)⁻¹) atTop (𝓝 Complex.I) := by
    have h := hp.inv₀ (neg_ne_zero.mpr Complex.I_ne_zero)
    simpa using h
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  have hw_c : (w : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw.ne'
  have hsub_ne : k / (w : ℂ) - 1 ≠ 0 := by
    intro h0
    have him := congr_arg Complex.im h0
    rw [sub_im, one_im, sub_zero, zero_im, div_ofReal_im] at him
    exact (div_neg_of_neg_of_pos hk hw).ne him
  have hadd_ne : k / (w : ℂ) + 1 ≠ 0 := by
    intro h0
    have him := congr_arg Complex.im h0
    rw [add_im, one_im, add_zero, zero_im, div_ofReal_im] at him
    exact (div_neg_of_neg_of_pos hk hw).ne him
  have hksub : k - (w : ℂ) = (w : ℂ) * (k / (w : ℂ) - 1) := by
    field_simp [hw_c]
  have hkadd : k + (w : ℂ) = (w : ℂ) * (k / (w : ℂ) + 1) := by
    field_simp [hw_c]
  have hbranch : branchSqrtSubSq k (w : ℂ) = (w : ℂ) * p w := by
    rw [branchSqrtSubSq_def, hksub, hkadd, ofReal_mul_cpow_half hw hsub_ne,
      ofReal_mul_cpow_half hw hadd_ne]
    have hw_sq : (w : ℂ) ^ (1 / 2 : ℂ) * (w : ℂ) ^ (1 / 2 : ℂ) = (w : ℂ) := by
      rw [← cpow_add _ _ hw_c]
      norm_num
    calc ((w : ℂ) ^ (1 / 2 : ℂ) * (k / (w : ℂ) - 1) ^ (1 / 2 : ℂ)) *
          ((w : ℂ) ^ (1 / 2 : ℂ) * (k / (w : ℂ) + 1) ^ (1 / 2 : ℂ))
        = ((w : ℂ) ^ (1 / 2 : ℂ) * (w : ℂ) ^ (1 / 2 : ℂ)) * p w := by dsimp only [p]; ring
      _ = (w : ℂ) * p w := by rw [hw_sq]
  rw [hbranch, mul_inv ((w : ℂ)) (p w), mul_comm ((w : ℂ)⁻¹), mul_assoc, inv_mul_cancel₀ hw_c,
    mul_one]

/-- Branch matching on positive reals: `L(k, w) = (branchSqrtSubSq k w)⁻¹` for `Im k < 0`
and real `w > 0`. -/
theorem hankelCosTransform_ofReal_pos {k : ℂ} (hk : k.im < 0) {w : ℝ} (hw : 0 < w) :
    hankelCosTransform k (w : ℂ) = (branchSqrtSubSq k (w : ℂ))⁻¹ := by
  let q : ℝ → ℂ := fun x ↦ hankelCosTransform k (x : ℂ) * branchSqrtSubSq k (x : ℂ)
  have hstrip_real : ∀ x : ℝ, StripDomain k (x : ℂ) := fun x ↦ by
    rw [stripDomain_def, ofReal_im, abs_zero, abs_of_neg hk]
    exact neg_pos.mpr hk
  have hq_cont : Continuous q := by
    have hL_cont : Continuous (fun x : ℝ ↦ hankelCosTransform k (x : ℂ)) :=
      continuousOn_univ.mp <|
        (analyticOnNhd_hankelCosTransform_right hk).continuousOn.comp
          Complex.continuous_ofReal.continuousOn fun x _ ↦ hstrip_real x
    have hB_cont : Continuous (fun x : ℝ ↦ branchSqrtSubSq k (x : ℂ)) :=
      continuousOn_univ.mp <|
        (analyticOnNhd_branchSqrtSubSq k).continuousOn.comp
          Complex.continuous_ofReal.continuousOn fun x _ ↦
            stripDomain_sub_slitDomain hk (hstrip_real x)
    exact hL_cont.mul hB_cont
  have hq_sq : ∀ x ∈ Ioi (0 : ℝ), q x ^ 2 = 1 := fun x hx ↦ by
    have hx_c : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    have hζ : (k / (x : ℂ)).im < 0 := by
      rw [div_ofReal_im]
      exact div_neg_of_neg_of_pos hk hx
    have h1m_ne : 1 - (k / (x : ℂ)) ^ 2 ≠ 0 :=
      slitPlane_ne_zero (one_sub_sq_mem_slitPlane_of_im_neg hζ)
    have hsq_zeta : ((1 - (k / (x : ℂ)) ^ 2) ^ (1 / 2 : ℂ)) ^ 2 = 1 - (k / (x : ℂ)) ^ 2 := by
      rw [sq, ← cpow_add _ _ h1m_ne]
      norm_num
    have hkx_ne : -k ^ 2 + (x : ℂ) ^ 2 ≠ 0 := by
      have h := pow_ne_zero 2 (branchSqrtSubSq_ne_zero_of_stripDomain hk (hstrip_real x))
      rw [branchSqrtSubSq_sq] at h
      exact fun h0 ↦ h (by linear_combination -h0)
    dsimp only [q]
    rw [hankelCosTransform_eq_div_mul_scaledTransform k hx, scaledTransform_eq_I_div_sqrt hζ,
      mul_pow, mul_pow, inv_pow, div_pow, hsq_zeta, branchSqrtSubSq_sq, Complex.I_sq]
    field_simp [hx_c, h1m_ne]
    rw [show (x : ℂ) ^ 2 - k ^ 2 = -(k ^ 2 - (x : ℂ) ^ 2) by ring, div_neg, neg_neg,
      div_self (fun h ↦ hkx_ne (by linear_combination -h))]
  have hq_pm : ∀ x ∈ Ioi (0 : ℝ), q x = 1 ∨ q x = -1 := fun x hx ↦
    sq_eq_one_iff.mp (hq_sq x hx)
  let U : Set ℝ := q ⁻¹' {z : ℂ | 0 < z.re}
  let V : Set ℝ := q ⁻¹' {z : ℂ | z.re < 0}
  have hU_open : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).preimage hq_cont
  have hV_open : IsOpen V := (isOpen_lt Complex.continuous_re continuous_const).preimage hq_cont
  have hUV : Disjoint U V := Set.disjoint_iff.mpr fun x ⟨hxU, hxV⟩ ↦ by
    change 0 < (q x).re at hxU
    change (q x).re < 0 at hxV
    linarith
  have hsub : Ioi (0 : ℝ) ⊆ U ∪ V := fun x hx ↦ by
    rcases hq_pm x hx with h1 | h1
    · exact Or.inl (by change 0 < (q x).re; rw [h1, one_re]; exact zero_lt_one)
    · exact Or.inr (by change (q x).re < 0; rw [h1, neg_re, one_re]; norm_num)
  have hq_lim : Tendsto q atTop (𝓝 1) := by
    have hB_inv : Tendsto (fun x : ℝ ↦ ((branchSqrtSubSq k (x : ℂ))⁻¹ * (x : ℂ))⁻¹)
        atTop (𝓝 (-Complex.I)) := by
      have h := (branchSqrtSubSq_div_atTop hk).inv₀ Complex.I_ne_zero
      simpa using h
    have hprod := (tendsto_mul_hankelCosTransform_atTop_of_im_neg hk).mul hB_inv
    rw [show Complex.I * (-Complex.I) = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg]] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx_c : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    have hB_ne : branchSqrtSubSq k (x : ℂ) ≠ 0 :=
      branchSqrtSubSq_ne_zero_of_stripDomain hk (hstrip_real x)
    dsimp only [q]
    rw [mul_inv, inv_inv]
    field_simp [hx_c, hB_ne]
  have hne : (Ioi (0 : ℝ) ∩ U).Nonempty := by
    have hre_lim : Tendsto (fun x : ℝ ↦ (q x).re) atTop (𝓝 1) := by
      simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp hq_lim
    have hev_pos : ∀ᶠ x : ℝ in atTop, 0 < (q x).re := hre_lim.eventually (Ioi_mem_nhds zero_lt_one)
    obtain ⟨x, hx0, hxU⟩ := (eventually_gt_atTop (0 : ℝ) |>.and hev_pos).exists
    exact ⟨x, hx0, hxU⟩
  have hIoi_sub : Ioi (0 : ℝ) ⊆ U :=
    (convex_Ioi (0 : ℝ)).isPreconnected.subset_left_of_subset_union hU_open hV_open hUV hsub hne
  have hwU : 0 < (q w).re := hIoi_sub hw
  have hqw : q w = 1 := by
    rcases hq_pm w hw with h1 | h1
    · exact h1
    · exfalso
      rw [h1, neg_re, one_re] at hwU
      linarith
  have hB_ne : branchSqrtSubSq k (w : ℂ) ≠ 0 :=
    branchSqrtSubSq_ne_zero_of_stripDomain hk (hstrip_real w)
  exact eq_inv_of_mul_eq_one_left hqw

/-! ### Main Theorem: Equation (1) on the Strip `StripDomain k` -/

/-- **Equation (1)** (`arXiv:2001.11987v1`): for every `k : ℂ` with `Im k < 0` and every `w : ℂ`
in the convergence strip `|Im w| < |Im k|`,
`∫₀^∞ H_0^{(2)}(k x) cos(w x) dx = (branchSqrtSubSq k w)⁻¹`. -/
theorem hankelCosTransform_eq {k w : ℂ} (hk : k.im < 0) (hw : StripDomain k w) :
    hankelCosTransform k w = (branchSqrtSubSq k w)⁻¹ := by
  let U : Set ℂ := {z : ℂ | StripDomain k z}
  have hf : AnalyticOnNhd ℂ (hankelCosTransform k) U :=
    analyticOnNhd_hankelCosTransform_right hk
  have hg : AnalyticOnNhd ℂ (fun z : ℂ ↦ (branchSqrtSubSq k z)⁻¹) U :=
    ((analyticOnNhd_branchSqrtSubSq k).mono fun z hz ↦ stripDomain_sub_slitDomain hk hz).inv
      fun z hz ↦ branchSqrtSubSq_ne_zero_of_stripDomain hk hz
  have h0 : (1 : ℂ) ∈ U := by
    change StripDomain k 1
    rw [stripDomain_def, one_im, abs_zero, abs_of_neg hk]
    exact neg_pos.mpr hk
  let φ : ℝ → ℂ := fun r ↦ ((1 + r : ℝ) : ℂ)
  have hφ_tend : Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous φ :=
        Complex.continuous_ofReal.comp (continuous_const.add continuous_id)
      have h1 : φ 0 = 1 := by simp [φ]
      exact h1 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      intro heq
      have hre := congr_arg Complex.re heq
      simp only [φ, ofReal_re, one_re] at hre
      linarith
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hfreq_r : ∃ᶠ r : ℝ in 𝓝[>] 0,
      hankelCosTransform k (φ r) = (branchSqrtSubSq k (φ r))⁻¹ := by
    refine Filter.Eventually.frequently ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact hankelCosTransform_ofReal_pos hk (by linarith : 0 < 1 + r)
  have hfreq : ∃ᶠ z : ℂ in 𝓝[≠] 1, hankelCosTransform k z = (branchSqrtSubSq k z)⁻¹ :=
    hφ_tend.frequently hfreq_r
  exact hf.eqOn_of_preconnected_of_frequently_eq hg (convex_stripDomain k).isPreconnected
    h0 hfreq hw

/-- **Equation (1)** (`arXiv:2001.11987v1`) specialized to `WaveNumberDomain k`. -/
theorem hankelCosTransform_eq_of_waveNumberDomain {k w : ℂ} (hk : WaveNumberDomain k)
    (hw : StripDomain k w) : hankelCosTransform k w = (branchSqrtSubSq k w)⁻¹ :=
  hankelCosTransform_eq ((waveNumberDomain_def k).mp hk).2 hw

/-! ### Analytic Continuation to the Slit `w`-Plane (Footnote 3) -/

/-- Analytic continuation of `L(k, w)` to the slit `w`-plane `{w : ℂ | SlitDomain k w}`
(Section 1, Footnote 3 of `arXiv:2001.11987v1`). -/
@[expose] def hankelCosTransformExt (k w : ℂ) : ℂ :=
  (branchSqrtSubSq k w)⁻¹

/-- Function-level unfolding of `hankelCosTransformExt`. -/
theorem hankelCosTransformExt_def (k : ℂ) :
    hankelCosTransformExt k = fun w : ℂ ↦ (branchSqrtSubSq k w)⁻¹ :=
  rfl

/-- Pointwise evaluation formula for `hankelCosTransformExt`. -/
@[simp, grind =]
theorem hankelCosTransformExt_apply (k w : ℂ) :
    hankelCosTransformExt k w = (branchSqrtSubSq k w)⁻¹ :=
  rfl

/-- Holomorphicity of `hankelCosTransformExt k` on the slit plane `{w : ℂ | SlitDomain k w}`
(Footnote 3 of `arXiv:2001.11987v1`). -/
theorem analyticOnNhd_hankelCosTransformExt {k : ℂ} :
    AnalyticOnNhd ℂ (hankelCosTransformExt k) {w : ℂ | SlitDomain k w} := by
  rw [hankelCosTransformExt_def]
  exact (analyticOnNhd_branchSqrtSubSq k).inv fun w hw ↦
    branchSqrtSubSq_ne_zero_of_slitDomain hw

/-- On `StripDomain k w` with `Im k < 0`, `hankelCosTransformExt k w` agrees with `L(k, w)`. -/
theorem hankelCosTransformExt_eq_on_strip {k w : ℂ} (hk : k.im < 0) (hw : StripDomain k w) :
    hankelCosTransformExt k w = hankelCosTransform k w := by
  rw [hankelCosTransformExt_apply, hankelCosTransform_eq hk hw]

/-- Uniqueness of the analytic continuation of `L(k, ·)` from the strip `StripDomain k` to the
slit `w`-plane `SlitDomain k` (Footnote 3 of `arXiv:2001.11987v1`). -/
theorem unique_analyticContinuation_slitDomain {k : ℂ} (hk : k.im < 0) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g {w : ℂ | SlitDomain k w})
    (hagree : ∀ w : ℂ, StripDomain k w → g w = hankelCosTransform k w)
    {w : ℂ} (hw : SlitDomain k w) :
    g w = hankelCosTransformExt k w := by
  have h0_strip : StripDomain k 0 := by
    rw [stripDomain_def, zero_im, abs_zero, abs_of_neg hk]
    exact neg_pos.mpr hk
  have h0_slit : (0 : ℂ) ∈ {z : ℂ | SlitDomain k z} := stripDomain_sub_slitDomain hk h0_strip
  have hev : g =ᶠ[𝓝 (0 : ℂ)] hankelCosTransformExt k := by
    filter_upwards [(isOpen_stripDomain k).mem_nhds h0_strip] with z hz
    rw [hagree z hz, hankelCosTransformExt_eq_on_strip hk hz]
  exact hg.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_hankelCosTransformExt
    (isPathConnected_slitDomain hk).isConnected.isPreconnected h0_slit hev hw

/-! ### Non-Dissipative Boundary Limits `Im k ↑ 0` (Footnote 1) -/

private lemma hankelCosTransform_sub_I_mul_eq (k₀ w : ℝ) {ε : ℝ} (hε : 0 < ε) :
    hankelCosTransform ((k₀ : ℂ) - Complex.I * (ε : ℂ)) (w : ℂ) =
      (branchSqrtSubSq ((k₀ : ℂ) - Complex.I * (ε : ℂ)) (w : ℂ))⁻¹ := by
  have him : ((k₀ : ℂ) - Complex.I * (ε : ℂ)).im < 0 := by simp [hε]
  have hw_strip : StripDomain ((k₀ : ℂ) - Complex.I * (ε : ℂ)) (w : ℂ) := by
    rw [stripDomain_def, ofReal_im, abs_zero, abs_of_neg him]
    exact neg_pos.mpr him
  exact hankelCosTransform_eq him hw_strip

/-- Sub-critical non-dissipative boundary limit (`|w| < k₀`, Footnote 1 of `arXiv:2001.11987v1`):
`L(k₀ - i ε, w) → (√(k₀^2 - w^2))⁻¹` as `ε ↓ 0+`. -/
theorem tendsto_hankelCosTransform_subcritical {k₀ w : ℝ} (_hk₀ : 0 < k₀) (hw : |w| < k₀) :
    Tendsto (fun ε : ℝ ↦ hankelCosTransform ((k₀ : ℂ) - Complex.I * (ε : ℂ)) (w : ℂ))
      (𝓝[>] 0) (𝓝 (((Real.sqrt (k₀ ^ 2 - w ^ 2) : ℝ) : ℂ)⁻¹)) := by
  have hsub_pos : 0 < k₀ - w := by linarith [(abs_lt.mp hw).2]
  have hadd_pos : 0 < k₀ + w := by linarith [(abs_lt.mp hw).1]
  have hsq_pos : 0 < k₀ ^ 2 - w ^ 2 := by nlinarith [abs_lt.mp hw]
  have hsub_lim : Tendsto
      (fun ε : ℝ ↦ ((k₀ : ℂ) - Complex.I * (ε : ℂ) - (w : ℂ)) ^ (1 / 2 : ℂ))
      (𝓝[>] 0) (𝓝 (Real.sqrt (k₀ - w) : ℂ)) := by
    refine tendsto_cpow_half_of_pos hsub_pos ?_
    have hcont : Continuous (fun ε : ℝ ↦ (k₀ : ℂ) - Complex.I * (ε : ℂ) - (w : ℂ)) := by fun_prop
    have h0 : (k₀ : ℂ) - Complex.I * ((0 : ℝ) : ℂ) - (w : ℂ) = ((k₀ - w : ℝ) : ℂ) := by
      push_cast; ring
    exact h0 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hadd_lim : Tendsto
      (fun ε : ℝ ↦ ((k₀ : ℂ) - Complex.I * (ε : ℂ) + (w : ℂ)) ^ (1 / 2 : ℂ))
      (𝓝[>] 0) (𝓝 (Real.sqrt (k₀ + w) : ℂ)) := by
    refine tendsto_cpow_half_of_pos hadd_pos ?_
    have hcont : Continuous (fun ε : ℝ ↦ (k₀ : ℂ) - Complex.I * (ε : ℂ) + (w : ℂ)) := by fun_prop
    have h0 : (k₀ : ℂ) - Complex.I * ((0 : ℝ) : ℂ) + (w : ℂ) = ((k₀ + w : ℝ) : ℂ) := by
      push_cast; ring
    exact h0 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto
      (fun ε : ℝ ↦ branchSqrtSubSq ((k₀ : ℂ) - Complex.I * (ε : ℂ)) (w : ℂ))
      (𝓝[>] 0) (𝓝 (Real.sqrt (k₀ ^ 2 - w ^ 2) : ℂ)) := by
    have heq_lim : (Real.sqrt (k₀ - w) : ℂ) * (Real.sqrt (k₀ + w) : ℂ) =
        (Real.sqrt (k₀ ^ 2 - w ^ 2) : ℂ) := by
      rw [← ofReal_mul, ← Real.sqrt_mul hsub_pos.le]
      congr 2
      ring
    have hm := heq_lim ▸ hsub_lim.mul hadd_lim
    refine hm.congr fun ε ↦ ?_
    rw [branchSqrtSubSq_def]
  have hne : (Real.sqrt (k₀ ^ 2 - w ^ 2) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hsq_pos).ne'
  refine (hprod.inv₀ hne).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (hankelCosTransform_sub_I_mul_eq k₀ w hε).symm

/-- Super-critical non-dissipative boundary limit (`k₀ < |w|`, Footnote 1 of `arXiv:2001.11987v1`):
`L(k₀ - i ε, w) → i / √(w^2 - k₀^2)` as `ε ↓ 0+`. -/
theorem tendsto_hankelCosTransform_supercritical {k₀ w : ℝ} (_hk₀ : 0 < k₀) (hw : k₀ < |w|) :
    Tendsto (fun ε : ℝ ↦ hankelCosTransform ((k₀ : ℂ) - Complex.I * (ε : ℂ)) (w : ℂ))
      (𝓝[>] 0) (𝓝 (Complex.I / (Real.sqrt (w ^ 2 - k₀ ^ 2) : ℂ))) := by
  have hsq_pos : 0 < w ^ 2 - k₀ ^ 2 := by
    rcases le_or_gt 0 w with hw0 | hw0
    · rw [abs_of_nonneg hw0] at hw
      nlinarith
    · rw [abs_of_neg hw0] at hw
      nlinarith
  have hprod : Tendsto
      (fun ε : ℝ ↦ branchSqrtSubSq ((k₀ : ℂ) - Complex.I * (ε : ℂ)) (w : ℂ))
      (𝓝[>] 0) (𝓝 (-Complex.I * (Real.sqrt (w ^ 2 - k₀ ^ 2) : ℂ))) := by
    rcases le_or_gt 0 w with hw0 | hw0
    · rw [abs_of_nonneg hw0] at hw
      have hsub_neg : k₀ - w < 0 := by linarith
      have hadd_pos : 0 < k₀ + w := by linarith
      have hsub_lim : Tendsto
          (fun ε : ℝ ↦ ((k₀ : ℂ) - Complex.I * (ε : ℂ) - (w : ℂ)) ^ (1 / 2 : ℂ))
          (𝓝[>] 0) (𝓝 (-Complex.I * (Real.sqrt (-(k₀ - w)) : ℂ))) := by
        refine tendsto_cpow_half_of_im_neg hsub_neg ?_ ?_
        · have hcont : Continuous (fun ε : ℝ ↦ (k₀ : ℂ) - Complex.I * (ε : ℂ) - (w : ℂ)) := by
            fun_prop
          have h0 : (k₀ : ℂ) - Complex.I * ((0 : ℝ) : ℂ) - (w : ℂ) = ((k₀ - w : ℝ) : ℂ) := by
            push_cast; ring
          exact h0 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          simp [hε]
      have hadd_lim : Tendsto
          (fun ε : ℝ ↦ ((k₀ : ℂ) - Complex.I * (ε : ℂ) + (w : ℂ)) ^ (1 / 2 : ℂ))
          (𝓝[>] 0) (𝓝 (Real.sqrt (k₀ + w) : ℂ)) := by
        refine tendsto_cpow_half_of_pos hadd_pos ?_
        have hcont : Continuous (fun ε : ℝ ↦ (k₀ : ℂ) - Complex.I * (ε : ℂ) + (w : ℂ)) := by
          fun_prop
        have h0 : (k₀ : ℂ) - Complex.I * ((0 : ℝ) : ℂ) + (w : ℂ) = ((k₀ + w : ℝ) : ℂ) := by
          push_cast; ring
        exact h0 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have heq_lim : (-Complex.I * (Real.sqrt (-(k₀ - w)) : ℂ)) * (Real.sqrt (k₀ + w) : ℂ) =
          -Complex.I * (Real.sqrt (w ^ 2 - k₀ ^ 2) : ℂ) := by
        rw [mul_assoc, ← ofReal_mul, ← Real.sqrt_mul (by linarith)]
        congr 3
        ring
      have hm := heq_lim ▸ hsub_lim.mul hadd_lim
      refine hm.congr fun ε ↦ ?_
      rw [branchSqrtSubSq_def]
    · rw [abs_of_neg hw0] at hw
      have hsub_pos : 0 < k₀ - w := by linarith
      have hadd_neg : k₀ + w < 0 := by linarith
      have hsub_lim : Tendsto
          (fun ε : ℝ ↦ ((k₀ : ℂ) - Complex.I * (ε : ℂ) - (w : ℂ)) ^ (1 / 2 : ℂ))
          (𝓝[>] 0) (𝓝 (Real.sqrt (k₀ - w) : ℂ)) := by
        refine tendsto_cpow_half_of_pos hsub_pos ?_
        have hcont : Continuous (fun ε : ℝ ↦ (k₀ : ℂ) - Complex.I * (ε : ℂ) - (w : ℂ)) := by
          fun_prop
        have h0 : (k₀ : ℂ) - Complex.I * ((0 : ℝ) : ℂ) - (w : ℂ) = ((k₀ - w : ℝ) : ℂ) := by
          push_cast; ring
        exact h0 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hadd_lim : Tendsto
          (fun ε : ℝ ↦ ((k₀ : ℂ) - Complex.I * (ε : ℂ) + (w : ℂ)) ^ (1 / 2 : ℂ))
          (𝓝[>] 0) (𝓝 (-Complex.I * (Real.sqrt (-(k₀ + w)) : ℂ))) := by
        refine tendsto_cpow_half_of_im_neg hadd_neg ?_ ?_
        · have hcont : Continuous (fun ε : ℝ ↦ (k₀ : ℂ) - Complex.I * (ε : ℂ) + (w : ℂ)) := by
            fun_prop
          have h0 : (k₀ : ℂ) - Complex.I * ((0 : ℝ) : ℂ) + (w : ℂ) = ((k₀ + w : ℝ) : ℂ) := by
            push_cast; ring
          exact h0 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          simp [hε]
      have heq_lim : (Real.sqrt (k₀ - w) : ℂ) * (-Complex.I * (Real.sqrt (-(k₀ + w)) : ℂ)) =
          -Complex.I * (Real.sqrt (w ^ 2 - k₀ ^ 2) : ℂ) := by
        rw [mul_left_comm, ← ofReal_mul, ← Real.sqrt_mul hsub_pos.le]
        congr 3
        ring
      have hm := heq_lim ▸ hsub_lim.mul hadd_lim
      refine hm.congr fun ε ↦ ?_
      rw [branchSqrtSubSq_def]
  have hr_ne : (Real.sqrt (w ^ 2 - k₀ ^ 2) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hsq_pos).ne'
  have hne : -Complex.I * (Real.sqrt (w ^ 2 - k₀ ^ 2) : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hr_ne
  have hinv_eq : (-Complex.I * (Real.sqrt (w ^ 2 - k₀ ^ 2) : ℂ))⁻¹ =
      Complex.I / (Real.sqrt (w ^ 2 - k₀ ^ 2) : ℂ) := by
    field_simp [hr_ne]
    rw [Complex.I_sq]
  have hinv := hinv_eq ▸ hprod.inv₀ hne
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (hankelCosTransform_sub_I_mul_eq k₀ w hε).symm

/-! ### Conjugate `H_0^{(1)}` Theorem and Unconditional `(C, D)` Self-Consistency (Section 5) -/

/-- **Section 5 conjugate theorem** (`arXiv:2001.11987v1`): for `0 < Im k` and `|Im w| < Im k`,
`∫₀^∞ H_0^{(1)}(k x) cos(w x) dx = (branchSqrtSubSq k w)⁻¹`. -/
theorem hankelH1CosTransform_eq {k w : ℂ} (hk : 0 < k.im) (hw : StripDomain k w) :
    ∫ x in Ioi (0 : ℝ), hankelH1 0 (k * (x : ℂ)) * Complex.cos (w * (x : ℂ)) =
      (branchSqrtSubSq k w)⁻¹ := by
  refine integral_hankelH1_zero_mul_cos_eq_of hk hw ?_
  have hk_star : (star k).im < 0 := by simpa using neg_lt_zero.mpr hk
  exact hankelCosTransform_eq hk_star ((stripDomain_star_iff k w).mpr hw)

/-- Path-connectedness of the slit `w`-plane `{w : ℂ | SlitDomain k w}` when `0 < Im k`. -/
theorem isPathConnected_slitDomain_of_im_pos {k : ℂ} (hk : 0 < k.im) :
    IsPathConnected {w : ℂ | SlitDomain k w} := by
  have hkim : (star k).im < 0 := by simpa using neg_lt_zero.mpr hk
  have himg : Complex.conjCLE '' {w : ℂ | SlitDomain (star k) w} =
      {w : ℂ | SlitDomain k w} := by
    ext w
    refine ⟨?_, fun hw ↦ ⟨star w, (slitDomain_star_iff k w).mpr hw, by simp⟩⟩
    rintro ⟨z, hz, rfl⟩
    change SlitDomain (star k) z at hz
    have hzk : SlitDomain (star k) (star (Complex.conjCLE z)) := by
      simpa [Complex.star_def] using hz
    exact (slitDomain_star_iff k (Complex.conjCLE z)).mp hzk
  rw [← himg]
  exact (isPathConnected_slitDomain hkim).image Complex.conjCLE.continuous

/-- Uniqueness of the analytic continuation of the `H_0^{(1)}` cosine transform from the upper-
half-plane convergence strip `|Im w| < Im k` to the slit `w`-plane `SlitDomain k` (Section 5). -/
theorem unique_hankelH1_analyticContinuation_slitDomain {k : ℂ} (hk : 0 < k.im) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g {w : ℂ | SlitDomain k w})
    (hagree : ∀ w : ℂ, StripDomain k w →
      g w = ∫ x in Ioi (0 : ℝ), hankelH1 0 (k * (x : ℂ)) * Complex.cos (w * (x : ℂ)))
    {w : ℂ} (hw : SlitDomain k w) :
    g w = hankelCosTransformExt k w := by
  have hkim : (star k).im < 0 := by simpa using neg_lt_zero.mpr hk
  have h0_strip : StripDomain k 0 := by
    rw [stripDomain_def, zero_im, abs_zero, abs_of_pos hk]
    exact hk
  have h0_slit : (0 : ℂ) ∈ {z : ℂ | SlitDomain k z} := by
    change SlitDomain k 0
    rw [← slitDomain_star_iff]
    simpa using stripDomain_sub_slitDomain hkim ((stripDomain_star_iff k 0).mpr h0_strip)
  have hev : g =ᶠ[𝓝 (0 : ℂ)] hankelCosTransformExt k := by
    filter_upwards [(isOpen_stripDomain k).mem_nhds h0_strip] with z hz
    rw [hagree z hz, hankelH1CosTransform_eq hk hz, hankelCosTransformExt_apply]
  exact hg.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_hankelCosTransformExt
    (isPathConnected_slitDomain_of_im_pos hk).isConnected.isPreconnected h0_slit hev hw

private lemma hankelH1CosTransform_add_I_mul_eq (k₀ w : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∫ x in Ioi (0 : ℝ),
        hankelH1 0 (((k₀ : ℂ) + Complex.I * (ε : ℂ)) * (x : ℂ)) * Complex.cos ((w : ℂ) * (x : ℂ))) =
      star (hankelCosTransform ((k₀ : ℂ) - Complex.I * (ε : ℂ)) (w : ℂ)) := by
  have him : 0 < ((k₀ : ℂ) + Complex.I * (ε : ℂ)).im := by simp [hε]
  have hw_strip : StripDomain ((k₀ : ℂ) + Complex.I * (ε : ℂ)) (w : ℂ) := by
    rw [stripDomain_def, ofReal_im, abs_zero, abs_of_pos him]
    exact him
  have hstar_k : star ((k₀ : ℂ) + Complex.I * (ε : ℂ)) =
      (k₀ : ℂ) - Complex.I * (ε : ℂ) := by
    rw [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  have hstar_w : star (w : ℂ) = (w : ℂ) := by simp
  rw [integral_hankelH1_zero_mul_cos_eq_star him hw_strip, hstar_k, hstar_w]

/-- Sub-critical non-dissipative boundary limit for `H_0^{(1)}` (`|w| < k₀`, Section 5):
`∫₀^∞ H_0^{(1)}((k₀ + i ε) x) cos(w x) dx → (√(k₀^2 - w^2))⁻¹` as `ε ↓ 0+`. -/
theorem tendsto_hankelH1CosTransform_subcritical {k₀ w : ℝ} (hk₀ : 0 < k₀) (hw : |w| < k₀) :
    Tendsto (fun ε : ℝ ↦
        ∫ x in Ioi (0 : ℝ),
          hankelH1 0 (((k₀ : ℂ) + Complex.I * (ε : ℂ)) * (x : ℂ)) *
            Complex.cos ((w : ℂ) * (x : ℂ)))
      (𝓝[>] 0) (𝓝 (((Real.sqrt (k₀ ^ 2 - w ^ 2) : ℝ) : ℂ)⁻¹)) := by
  have hconj := (Complex.conjCLE.continuousAt.tendsto.comp
    (tendsto_hankelCosTransform_subcritical hk₀ hw))
  have hlim_eq : Complex.conjCLE (((Real.sqrt (k₀ ^ 2 - w ^ 2) : ℝ) : ℂ)⁻¹) =
      (((Real.sqrt (k₀ ^ 2 - w ^ 2) : ℝ) : ℂ)⁻¹) := by
    simp
  rw [hlim_eq] at hconj
  refine hconj.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (hankelH1CosTransform_add_I_mul_eq k₀ w hε).symm

/-- Super-critical non-dissipative boundary limit for `H_0^{(1)}` (`k₀ < |w|`, Section 5):
`∫₀^∞ H_0^{(1)}((k₀ + i ε) x) cos(w x) dx → -i / √(w^2 - k₀^2)` as `ε ↓ 0+`. -/
theorem tendsto_hankelH1CosTransform_supercritical {k₀ w : ℝ} (hk₀ : 0 < k₀) (hw : k₀ < |w|) :
    Tendsto (fun ε : ℝ ↦
        ∫ x in Ioi (0 : ℝ),
          hankelH1 0 (((k₀ : ℂ) + Complex.I * (ε : ℂ)) * (x : ℂ)) *
            Complex.cos ((w : ℂ) * (x : ℂ)))
      (𝓝[>] 0) (𝓝 (-Complex.I / (Real.sqrt (w ^ 2 - k₀ ^ 2) : ℂ))) := by
  have hconj := (Complex.conjCLE.continuousAt.tendsto.comp
    (tendsto_hankelCosTransform_supercritical hk₀ hw))
  have hlim_eq : Complex.conjCLE (Complex.I / (Real.sqrt (w ^ 2 - k₀ ^ 2) : ℂ)) =
      -Complex.I / (Real.sqrt (w ^ 2 - k₀ ^ 2) : ℂ) := by
    simp [map_div₀]
  rw [hlim_eq] at hconj
  refine hconj.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (hankelH1CosTransform_add_I_mul_eq k₀ w hε).symm

/-- Unconditional self-consistency of the `(C, D)` linear system (Section 5, Eqs. (30)–(32)):
any two distinct positive node pairs `(μ, ν)` and `(μ', ν')` produce the same `(C, D)` vector. -/
theorem solveCD_unconditional_selfConsistent {μ ν μ' ν' : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) (hμν : μ ≠ ν)
    (hμ' : 0 < μ') (hν' : 0 < ν') (hμ'ν' : μ' ≠ ν') :
    solveCD μ ν = solveCD μ' ν' := by
  obtain ⟨C₀, D₀, hN⟩ := exists_constants_laplaceSinLogSlice_eq
  refine solveCD_selfConsistent (C₀ := C₀) (D₀ := D₀) hμ hν hμν hμ' hν' hμ'ν' fun η hη ↦ ?_
  rw [hN hη, div_eq_inv_mul]

end Papers.arxiv_2001_11987

end
