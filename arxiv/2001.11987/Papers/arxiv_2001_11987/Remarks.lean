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

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2001_11987.Defs

import PaperLib.Analysis.CylinderFunction.OrderAsymptotics
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.SpecialFunctions.Integrals.CosinePower
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Section 5 Remarks: Conjugate Symmetry, Divergence Warnings, Higher Powers, and `(C, D)` System

Formalization of Section 5 (Equations (25)–(32) and the conjugate `H_0^{(1)}` remark) of
*How Not to Compute a Fourier Transform* (`arXiv:2001.11987v1`).

## Main declarations

* **Conjugate symmetry `H_0^{(2)} → H_0^{(1)}`**:
  `Papers.arxiv_2001_11987.star_besselJ_zero`,
  `Papers.arxiv_2001_11987.star_besselY_zero`,
  `Papers.arxiv_2001_11987.star_hankelH2_zero`,
  `Papers.arxiv_2001_11987.hankelH1_zero_eq_star_hankelH2`,
  `Papers.arxiv_2001_11987.star_branchSqrtSubSq`,
  `Papers.arxiv_2001_11987.integrableOn_hankelH1_zero_mul_cos`,
  `Papers.arxiv_2001_11987.integral_hankelH1_zero_mul_cos_eq_star`.
* **Elementary Laplace integrals and divergence remarks (Eqs. (25)–(27))**:
  `Papers.arxiv_2001_11987.integrableOn_exp_neg_mul_sin`,
  `Papers.arxiv_2001_11987.integral_exp_neg_mul_sin`,
  `Papers.arxiv_2001_11987.tendsto_integral_exp_neg_mul_sin`,
  `Papers.arxiv_2001_11987.not_tendsto_intervalIntegral_sin`,
  `Papers.arxiv_2001_11987.not_tendsto_intervalIntegral_cos`,
  `Papers.arxiv_2001_11987.not_integrableOn_sin_Ioi`,
  `Papers.arxiv_2001_11987.not_integrableOn_cos_Ioi`,
  `Papers.arxiv_2001_11987.not_tendsto_intervalIntegral_sin_mul_log`,
  `Papers.arxiv_2001_11987.not_tendsto_intervalIntegral_cos_mul_log`,
  `Papers.arxiv_2001_11987.not_integrableOn_sin_mul_log_Ioi`,
  `Papers.arxiv_2001_11987.not_integrableOn_cos_mul_log_Ioi`.
* **Higher-order Abel limits `x^{2r} cos(x)` and vanishing of `Δ` (Eqs. (28)–(29))**:
  `Papers.arxiv_2001_11987.integrableOn_exp_neg_mul_pow_mul_cos`,
  `Papers.arxiv_2001_11987.iteratedDeriv_div_one_add_sq_eq`,
  `Papers.arxiv_2001_11987.tendsto_integral_exp_neg_mul_pow_two_mul_cos`,
  `Papers.arxiv_2001_11987.deltaLogRemainder`,
  `Papers.arxiv_2001_11987.deltaLogRemainder_eq_zero`.
* **Linear system for `(C, D)` and self-consistency (Eqs. (30)–(32))**:
  `Papers.arxiv_2001_11987.cdMatrix`, `Papers.arxiv_2001_11987.cdInvMatrix`,
  `Papers.arxiv_2001_11987.cdRhsEntry`, `Papers.arxiv_2001_11987.cdRhs`,
  `Papers.arxiv_2001_11987.solveCD`, `Papers.arxiv_2001_11987.det_cdMatrix`,
  `Papers.arxiv_2001_11987.cdMatrix_inv`, `Papers.arxiv_2001_11987.cdMatrix_mulVec_solveCD`,
  `Papers.arxiv_2001_11987.solveCD_eq_of_formula`,
  `Papers.arxiv_2001_11987.solveCD_selfConsistent`.

## Source correspondence

* `arXiv:2001.11987v1`, Section 5, Equations (25)–(32), and Equations (10), (17).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped ContDiff Matrix Real Topology

namespace Papers.arxiv_2001_11987

/-! ### Conjugate Symmetry `H_0^{(2)} → H_0^{(1)}` -/

private lemma slitPlane_star {z : ℂ} (hz : z ∈ slitPlane) : star z ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hz ⊢
  rcases hz with hre | him
  · exact Or.inl (by simpa using hre)
  · exact Or.inr (by simpa using neg_ne_zero.mpr him)

private lemma arg_ne_pi_of_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) : z.arg ≠ Real.pi := by
  intro hpi
  obtain ⟨hre, him⟩ := Complex.arg_eq_pi_iff.mp hpi
  rcases mem_slitPlane_iff.mp hz with hpos | hne
  · linarith
  · exact hne him

/-- Conjugation symmetry `star (J_n(z)) = J_n(star z)` for natural integer orders `n : ℕ`. -/
theorem star_besselJ_natCast (n : ℕ) (z : ℂ) :
    star (besselJ (n : ℂ) z) = besselJ (n : ℂ) (star z) := by
  have hs := (Complex.hasSum_besselJ_natCast n z).map (starRingEnd ℂ) Complex.conjCLE.continuous
  refine hs.unique ((Complex.hasSum_besselJ_natCast n (star z)).congr_fun fun j ↦ ?_)
  simp [map_div₀, map_mul, map_pow, map_neg, map_one, map_ofNat]

/-- Conjugation symmetry `star (J_0(z)) = J_0(star z)` for every `z : ℂ`. -/
theorem star_besselJ_zero (z : ℂ) : star (besselJ 0 z) = besselJ 0 (star z) := by
  simpa using star_besselJ_natCast 0 z

/-- Conjugation symmetry `star (Y_0(z)) = Y_0(star z)` on `Complex.slitPlane`. -/
theorem star_besselY_zero {z : ℂ} (hz : z ∈ slitPlane) :
    star (besselY 0 z) = besselY 0 (star z) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hz_star : star z ∈ slitPlane := slitPlane_star hz
  have hz_star0 : star z ≠ 0 := slitPlane_ne_zero hz_star
  have hz2 : z / 2 ∈ slitPlane := by
    rw [mem_slitPlane_iff] at hz ⊢
    rcases hz with hre | him
    · exact Or.inl (by simpa using half_pos hre)
    · exact Or.inr (by simpa using div_ne_zero him two_ne_zero)
  have hlog : Complex.log (star (z / 2)) = star (Complex.log (z / 2)) :=
    Complex.log_conj (z / 2) (arg_ne_pi_of_mem_slitPlane hz2)
  have hderiv :
      star (deriv (fun κ : ℂ ↦ besselJ κ z) 0) =
        deriv (fun κ : ℂ ↦ besselJ κ (star z)) 0 := by
    have hs := (Complex.hasSum_deriv_order_besselJ_natCast hz0 0).map (starRingEnd ℂ)
      Complex.conjCLE.continuous
    have heq := hs.unique
      ((Complex.hasSum_deriv_order_besselJ_natCast hz_star0 0).congr_fun fun j ↦ ?_)
    · simpa [Complex.star_def] using heq
    · have hlog_eq : Complex.log (star z / 2) = starRingEnd ℂ (Complex.log (z / 2)) := by
        calc Complex.log (star z / 2)
            = Complex.log (starRingEnd ℂ (z / 2)) := by simp [map_div₀, map_ofNat]
          _ = starRingEnd ℂ (Complex.log (z / 2)) := hlog
      dsimp only [Function.comp_apply]
      simp only [map_mul, map_div₀, map_add, map_sub, map_pow, map_neg,
        map_one, map_ofNat, map_natCast, Complex.conj_ofReal, map_ratCast,
        ← hlog_eq, ← Complex.star_def]
  have hY1 : besselY 0 z = (2 / (Real.pi : ℂ)) * deriv (fun κ : ℂ ↦ besselJ κ z) 0 := by
    have hb := Complex.besselY_intCast 0 hz0
    simp only [Int.cast_zero, zpow_zero, neg_zero] at hb
    rw [hb]; ring
  have hY2 : besselY 0 (star z) =
      (2 / (Real.pi : ℂ)) * deriv (fun κ : ℂ ↦ besselJ κ (star z)) 0 := by
    have hb := Complex.besselY_intCast 0 hz_star0
    simp only [Int.cast_zero, zpow_zero, neg_zero] at hb
    rw [hb]; ring
  rw [hY1, hY2, Complex.star_def, map_mul, map_div₀, map_ofNat, Complex.conj_ofReal,
    ← Complex.star_def, hderiv]

/-- Conjugation symmetry `star (H_0^{(2)}(z)) = H_0^{(1)}(star z)` on `Complex.slitPlane`. -/
theorem star_hankelH2_zero {z : ℂ} (hz : z ∈ slitPlane) :
    star (hankelH2 0 z) = hankelH1 0 (star z) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hz_star0 : star z ≠ 0 := slitPlane_ne_zero (slitPlane_star hz)
  rw [Complex.hankelH2_eq 0 hz0, Complex.hankelH1_eq 0 hz_star0,
    Complex.star_def, map_sub, map_mul, Complex.conj_I, ← Complex.star_def,
    star_besselJ_zero z, star_besselY_zero hz]
  ring

/-- Conjugation symmetry `H_0^{(1)}(z) = star (H_0^{(2)}(star z))` on `Complex.slitPlane`. -/
theorem hankelH1_zero_eq_star_hankelH2 {z : ℂ} (hz : z ∈ slitPlane) :
    hankelH1 0 z = star (hankelH2 0 (star z)) := by
  rw [star_hankelH2_zero (slitPlane_star hz), star_star]

/-- Conjugation symmetry `star (H_0^{(1)}(z)) = H_0^{(2)}(star z)` on `Complex.slitPlane`. -/
theorem star_hankelH1_zero {z : ℂ} (hz : z ∈ slitPlane) :
    star (hankelH1 0 z) = hankelH2 0 (star z) := by
  rw [hankelH1_zero_eq_star_hankelH2 hz, star_star]

/-- Strip domain invariance under complex conjugation. -/
theorem stripDomain_star_iff (k w : ℂ) : StripDomain (star k) (star w) ↔ StripDomain k w := by
  simp [stripDomain_def]

/-- Slit domain invariance under complex conjugation. -/
theorem slitDomain_star_iff (k w : ℂ) : SlitDomain (star k) (star w) ↔ SlitDomain k w := by
  simp only [slitDomain_def]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun t ht h ↦ ?_, fun t ht h ↦ ?_⟩
  · refine h1 t ht ?_
    have := congrArg star h
    simpa [star_add] using this
  · refine h2 t ht ?_
    have := congrArg star h
    simpa [star_sub, star_neg] using this
  · refine h1 t ht ?_
    have := congrArg star h
    simpa [star_add] using this
  · refine h2 t ht ?_
    have := congrArg star h
    simpa [star_sub, star_neg] using this

/-- Conjugation equivalence for the dissipative wave-number quadrant:
`WaveNumberDomain (star k) ↔ 0 < k.re ∧ 0 < k.im`. -/
theorem waveNumberDomain_star_iff (k : ℂ) :
    WaveNumberDomain (star k) ↔ 0 < k.re ∧ 0 < k.im := by
  simp [waveNumberDomain_def]

private lemma cpow_half_star {z : ℂ} (hz : z ∈ slitPlane) :
    star (z ^ (1 / 2 : ℂ)) = (star z) ^ (1 / 2 : ℂ) := by
  have hstar := slitPlane_star hz
  have hcp := Complex.cpow_conj (star z) (1 / 2 : ℂ) (arg_ne_pi_of_mem_slitPlane hstar)
  have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    simp [map_ofNat]
  rw [hhalf] at hcp
  simpa [Complex.star_def] using hcp.symm

/-- Conjugation symmetry of the canonical square-root branch on `SlitDomain k w`:
`star (branchSqrtSubSq k w) = branchSqrtSubSq (star k) (star w)`. -/
theorem star_branchSqrtSubSq {k w : ℂ} (hw : SlitDomain k w) :
    star (branchSqrtSubSq k w) = branchSqrtSubSq (star k) (star w) := by
  have hsub : k - w ∈ slitPlane := sub_mem_slitPlane_of_slitDomain hw
  have hadd : k + w ∈ slitPlane := add_mem_slitPlane_of_slitDomain hw
  rw [branchSqrtSubSq_def, branchSqrtSubSq_def, star_mul, cpow_half_star hsub,
    cpow_half_star hadd, star_sub, star_add, mul_comm]

/-- Conjugate form of `branchSqrtSubSq` on `SlitDomain k w`:
`star (branchSqrtSubSq (star k) (star w)) = branchSqrtSubSq k w`. -/
theorem star_branchSqrtSubSq_star {k w : ℂ} (hw : SlitDomain k w) :
    star (branchSqrtSubSq (star k) (star w)) = branchSqrtSubSq k w := by
  rw [star_branchSqrtSubSq ((slitDomain_star_iff k w).mpr hw), star_star, star_star]

/-- Positivity of `(branchSqrtSubSq k w).im` on the conjugate strip `0 < Im k`, `|Im w| < Im k`. -/
theorem branchSqrtSubSq_im_pos_of_stripDomain {k w : ℂ} (hk : 0 < k.im)
    (hw : StripDomain k w) : 0 < (branchSqrtSubSq k w).im := by
  have hkim : (star k).im < 0 := by simpa using neg_lt_zero.mpr hk
  have hw' : StripDomain (star k) (star w) := (stripDomain_star_iff k w).mpr hw
  have him_neg := branchSqrtSubSq_im_neg_of_stripDomain hkim hw'
  have hslit : SlitDomain k w := by
    rw [stripDomain_def, abs_of_pos hk] at hw
    rw [slitDomain_def]
    refine ⟨fun t _ h ↦ ?_, fun t _ h ↦ ?_⟩
    · have := congrArg Complex.im h; simp only [add_im, ofReal_im, add_zero] at this
      linarith [(abs_lt.mp hw).2]
    · have := congrArg Complex.im h; simp only [sub_im, neg_im, ofReal_im, sub_zero] at this
      linarith [(abs_lt.mp hw).1]
  rw [← star_branchSqrtSubSq_star hslit]
  simpa using neg_pos.mpr him_neg

/-- Integrability of the conjugate Hankel cosine integrand `H_0^{(1)}(k x) cos(w x)` on
`(0, ∞)` in the upper-half-plane strip `0 < Im k`, `|Im w| < Im k`. -/
theorem integrableOn_hankelH1_zero_mul_cos {k w : ℂ} (hk : 0 < k.im)
    (hw : StripDomain k w) :
    IntegrableOn (fun x : ℝ ↦ hankelH1 0 (k * (x : ℂ)) * Complex.cos (w * (x : ℂ))) (Ioi 0) := by
  have hkim : (star k).im < 0 := by simpa using neg_lt_zero.mpr hk
  have hw' : StripDomain (star k) (star w) := (stripDomain_star_iff k w).mpr hw
  have hint := integrableOn_hankelH2_zero_mul_cos hkim hw'
  have hconj_int : IntegrableOn
      (fun x : ℝ ↦ Complex.conjCLE (hankelH2 0 (star k * (x : ℂ)) *
        Complex.cos (star w * (x : ℂ)))) (Ioi 0) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hint
  refine hconj_int.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  have hkx : k * (x : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr (by
    simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
    exact (mul_pos hk hx).ne'))
  have harg : star k * (x : ℂ) = star (k * (x : ℂ)) := by
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, mul_comm]
  have hcos : star (Complex.cos (star w * (x : ℂ))) = Complex.cos (w * (x : ℂ)) := by
    rw [Complex.star_def, ← Complex.cos_conj, map_mul, Complex.conj_ofReal,
      ← Complex.star_def, star_star]
  change star (hankelH2 0 (star k * (x : ℂ)) * Complex.cos (star w * (x : ℂ))) = _
  rw [star_mul, hcos, harg, ← hankelH1_zero_eq_star_hankelH2 hkx, mul_comm]

/-- Conjugate symmetry of the Hankel cosine transform for `0 < Im k` and `|Im w| < Im k`:
`∫₀^∞ H_0^{(1)}(k x) cos(w x) dx = star (L (star k) (star w))`. -/
theorem integral_hankelH1_zero_mul_cos_eq_star {k w : ℂ} (hk : 0 < k.im)
    (hw : StripDomain k w) :
    ∫ x in Ioi (0 : ℝ), hankelH1 0 (k * (x : ℂ)) * Complex.cos (w * (x : ℂ)) =
      star (hankelCosTransform (star k) (star w)) := by
  have hkim : (star k).im < 0 := by simpa using neg_lt_zero.mpr hk
  have hw' : StripDomain (star k) (star w) := (stripDomain_star_iff k w).mpr hw
  have hint := integrableOn_hankelH2_zero_mul_cos hkim hw'
  have hcomm := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint
  rw [hankelCosTransform_def]
  change _ = Complex.conjCLE.toContinuousLinearMap (∫ x in Ioi (0 : ℝ),
    hankelH2 0 (star k * (x : ℂ)) * Complex.cos (star w * (x : ℂ)))
  rw [← hcomm]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  have hkx : k * (x : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr (by
    simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
    exact (mul_pos hk hx).ne'))
  have harg : star k * (x : ℂ) = star (k * (x : ℂ)) := by
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, mul_comm]
  have hcos : star (Complex.cos (star w * (x : ℂ))) = Complex.cos (w * (x : ℂ)) := by
    rw [Complex.star_def, ← Complex.cos_conj, map_mul, Complex.conj_ofReal,
      ← Complex.star_def, star_star]
  change hankelH1 0 (k * (x : ℂ)) * Complex.cos (w * (x : ℂ)) =
    star (hankelH2 0 (star k * (x : ℂ)) * Complex.cos (star w * (x : ℂ)))
  rw [star_mul, hcos, harg, ← hankelH1_zero_eq_star_hankelH2 hkx, mul_comm]

/-- Deduction of the `H_0^{(1)}` transform formula from the `H_0^{(2)}` transform evaluation at
`(star k, star w)`. -/
theorem integral_hankelH1_zero_mul_cos_eq_of {k w : ℂ} (hk : 0 < k.im)
    (hw : StripDomain k w)
    (hL : hankelCosTransform (star k) (star w) = (branchSqrtSubSq (star k) (star w))⁻¹) :
    ∫ x in Ioi (0 : ℝ), hankelH1 0 (k * (x : ℂ)) * Complex.cos (w * (x : ℂ)) =
      (branchSqrtSubSq k w)⁻¹ := by
  have hslit : SlitDomain k w := by
    rw [stripDomain_def, abs_of_pos hk] at hw
    rw [slitDomain_def]
    refine ⟨fun t _ h ↦ ?_, fun t _ h ↦ ?_⟩
    · have := congrArg Complex.im h; simp only [add_im, ofReal_im, add_zero] at this
      linarith [(abs_lt.mp hw).2]
    · have := congrArg Complex.im h; simp only [sub_im, neg_im, ofReal_im, sub_zero] at this
      linarith [(abs_lt.mp hw).1]
  rw [integral_hankelH1_zero_mul_cos_eq_star hk hw, hL, star_inv₀,
    star_branchSqrtSubSq_star hslit]

/-! ### Elementary Laplace Integrals and Non-Integrability Warnings (Eqs. (25)–(27)) -/

/-- Integrability of `x ↦ exp (-β * x) * sin x` on `(0, ∞)` for `0 < β`. -/
theorem integrableOn_exp_neg_mul_sin {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-β * x) * Real.sin x) (Ioi 0) := by
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-β * x)) (Ioi 0) := by
    have h1 := integrableOn_exp_neg_Ioi (0 : ℝ)
    have h2 := (integrableOn_Ioi_comp_mul_left_iff (fun v : ℝ ↦ Real.exp (-v)) 0 hβ).2
      (by simpa [mul_zero] using h1)
    exact h2.congr_fun (fun x _ ↦ by ring_nf) measurableSet_Ioi
  refine hint.mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one x)

/-- Elementary Laplace sine integral (Eq. (25)):
`∫₀^∞ e^{-β x} sin(x) dx = 1 / (1 + β^2)` for `0 < β`. -/
theorem integral_exp_neg_mul_sin {β : ℝ} (hβ : 0 < β) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * Real.sin x = 1 / (1 + β ^ 2) := by
  have h := TauCeti.integral_Ioi_exp_neg_mul_mul_sin hβ
  refine (setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_).trans h
  ring_nf

/-- Abel limit of the Laplace sine integral as `β ↓ 0+` equals `1`. -/
theorem tendsto_integral_exp_neg_mul_sin :
    Tendsto (fun β : ℝ ↦ ∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * Real.sin x) (𝓝[>] 0) (𝓝 1) := by
  have ht : Tendsto (fun β : ℝ ↦ 1 / (1 + β ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hc : ContinuousAt (fun β : ℝ ↦ 1 / (1 + β ^ 2)) 0 := by fun_prop (disch := norm_num)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
  exact (integral_exp_neg_mul_sin hβ).symm

/-- Non-convergence of the improper integral `∫₀^R sin(x) dx` as `R → +∞` (Eq. (26)). -/
theorem not_tendsto_intervalIntegral_sin :
    ¬ ∃ L : ℝ, Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Real.sin x) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hseq1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 * Real.pi)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have hseq2 : Tendsto (fun n : ℕ ↦ Real.pi + (n : ℝ) * (2 * Real.pi)) atTop atTop :=
    tendsto_const_nhds.add_atTop hseq1
  have hL1 : Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..((n : ℝ) * (2 * Real.pi)), Real.sin x)
      atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ ∫ x in (0 : ℝ)..((n : ℝ) * (2 * Real.pi)), Real.sin x) =
        fun _ ↦ (0 : ℝ) := by
      ext n
      rw [integral_sin, Real.cos_zero]
      have hcos : Real.cos ((n : ℝ) * (2 * Real.pi)) = 1 := by simp
      linarith
    rw [heq]; exact tendsto_const_nhds
  have hL2 : Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..(Real.pi + (n : ℝ) * (2 * Real.pi)), Real.sin x)
      atTop (𝓝 2) := by
    have heq : (fun n : ℕ ↦ ∫ x in (0 : ℝ)..(Real.pi + (n : ℝ) * (2 * Real.pi)), Real.sin x) =
        fun _ ↦ (2 : ℝ) := by
      ext n
      rw [integral_sin, Real.cos_zero, Real.cos_add_nat_mul_two_pi, Real.cos_pi]
      norm_num
    rw [heq]; exact tendsto_const_nhds
  have h0 : L = 0 := tendsto_nhds_unique (hL.comp hseq1) hL1
  have h2 : L = 2 := tendsto_nhds_unique (hL.comp hseq2) hL2
  linarith

/-- Non-convergence of the improper integral `∫₀^R cos(x) dx` as `R → +∞` (Eq. (26)). -/
theorem not_tendsto_intervalIntegral_cos :
    ¬ ∃ L : ℝ, Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Real.cos x) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hseq1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 * Real.pi)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have hseq2 : Tendsto (fun n : ℕ ↦ Real.pi / 2 + (n : ℝ) * (2 * Real.pi)) atTop atTop :=
    tendsto_const_nhds.add_atTop hseq1
  have hL1 : Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..((n : ℝ) * (2 * Real.pi)), Real.cos x)
      atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ ∫ x in (0 : ℝ)..((n : ℝ) * (2 * Real.pi)), Real.cos x) =
        fun _ ↦ (0 : ℝ) := by
      ext n
      rw [integral_cos, Real.sin_zero, sub_zero]
      simpa using Real.sin_add_nat_mul_two_pi 0 n
    rw [heq]; exact tendsto_const_nhds
  have hL2 : Tendsto
      (fun n : ℕ ↦ ∫ x in (0 : ℝ)..(Real.pi / 2 + (n : ℝ) * (2 * Real.pi)), Real.cos x)
      atTop (𝓝 1) := by
    have heq :
        (fun n : ℕ ↦ ∫ x in (0 : ℝ)..(Real.pi / 2 + (n : ℝ) * (2 * Real.pi)), Real.cos x) =
        fun _ ↦ (1 : ℝ) := by
      ext n
      rw [integral_cos, Real.sin_zero, sub_zero, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    rw [heq]; exact tendsto_const_nhds
  have h0 : L = 0 := tendsto_nhds_unique (hL.comp hseq1) hL1
  have h1 : L = 1 := tendsto_nhds_unique (hL.comp hseq2) hL2
  linarith

/-- `Real.sin` is not Lebesgue integrable on `(0, ∞)` (Eq. (26)). -/
theorem not_integrableOn_sin_Ioi : ¬ IntegrableOn Real.sin (Ioi 0) := fun h ↦
  not_tendsto_intervalIntegral_sin
    ⟨∫ x in Ioi (0 : ℝ), Real.sin x, intervalIntegral_tendsto_integral_Ioi 0 h tendsto_id⟩

/-- `Real.cos` is not Lebesgue integrable on `(0, ∞)` (Eq. (26)). -/
theorem not_integrableOn_cos_Ioi : ¬ IntegrableOn Real.cos (Ioi 0) := fun h ↦
  not_tendsto_intervalIntegral_cos
    ⟨∫ x in Ioi (0 : ℝ), Real.cos x, intervalIntegral_tendsto_integral_Ioi 0 h tendsto_id⟩

private lemma intervalIntegrable_sin_mul_log (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ Real.sin x * Real.log x) volume a b := by
  simpa only [mul_comm] using
    (intervalIntegral.intervalIntegrable_log' (a := a) (b := b)).continuousOn_mul
      Real.continuous_sin.continuousOn

private lemma intervalIntegrable_cos_mul_log (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ Real.cos x * Real.log x) volume a b := by
  simpa only [mul_comm] using
    (intervalIntegral.intervalIntegrable_log' (a := a) (b := b)).continuousOn_mul
      Real.continuous_cos.continuousOn

/-- Non-convergence of the improper integral `∫₀^R sin(x) log(x) dx` as `R → +∞` (Eq. (27)). -/
theorem not_tendsto_intervalIntegral_sin_mul_log :
    ¬ ∃ L : ℝ, Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Real.sin x * Real.log x) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  let a : ℕ → ℝ := fun n ↦ Real.pi / 4 + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi)
  let b : ℕ → ℝ := fun n ↦ 3 * Real.pi / 4 + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi)
  have ha_tend : Tendsto a atTop atTop :=
    tendsto_const_nhds.add_atTop
      ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const
        (by positivity))
  have hb_tend : Tendsto b atTop atTop :=
    tendsto_const_nhds.add_atTop
      ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const
        (by positivity))
  have hdiff : Tendsto (fun n : ℕ ↦
      (∫ x in (0 : ℝ)..b n, Real.sin x * Real.log x) -
        (∫ x in (0 : ℝ)..a n, Real.sin x * Real.log x)) atTop (𝓝 (L - L)) :=
    (hL.comp hb_tend).sub (hL.comp ha_tend)
  rw [sub_self] at hdiff
  have hlower : ∀ n : ℕ, (Real.pi * Real.sqrt 2 / 4) * Real.log (2 * Real.pi) ≤
      (∫ x in (0 : ℝ)..b n, Real.sin x * Real.log x) -
        (∫ x in (0 : ℝ)..a n, Real.sin x * Real.log x) := fun n ↦ by
    rw [intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_sin_mul_log 0 (b n)) (intervalIntegrable_sin_mul_log 0 (a n))]
    have hab : a n ≤ b n := by dsimp [a, b]; linarith [Real.pi_pos]
    have ha_gt : 2 * Real.pi ≤ a n := by
      dsimp [a]
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith [Real.pi_pos]
    have h2pi_gt1 : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hlog_pos : 0 ≤ Real.log (2 * Real.pi) := (Real.log_pos h2pi_gt1).le
    have hconst : ∫ _x in a n..b n, (Real.sqrt 2 / 2) * Real.log (2 * Real.pi) =
        (Real.pi * Real.sqrt 2 / 4) * Real.log (2 * Real.pi) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hlen : b n - a n = Real.pi / 2 := by dsimp [a, b]; ring
      rw [hlen]; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
      (intervalIntegrable_sin_mul_log (a n) (b n)) fun x hx ↦ ?_
    have hsin : Real.sqrt 2 / 2 ≤ Real.sin x := by
      let t : ℝ := x - ((n + 1 : ℕ) : ℝ) * (2 * Real.pi)
      have hx_eq : x = t + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by dsimp [t]; ring
      rw [hx_eq, Real.sin_add_nat_mul_two_pi]
      have ht_lo : Real.pi / 4 ≤ t := by dsimp [t, a] at hx ⊢; linarith [hx.1]
      have ht_hi : t ≤ 3 * Real.pi / 4 := by dsimp [t, b] at hx ⊢; linarith [hx.2]
      rcases le_or_gt t (Real.pi / 2) with ht1 | ht1
      · rw [← Real.sin_pi_div_four]
        exact Real.strictMonoOn_sin.monotoneOn
          (by constructor <;> linarith [Real.pi_pos])
          (by constructor <;> linarith [Real.pi_pos]) ht_lo
      · rw [← Real.sin_pi_sub t, ← Real.sin_pi_div_four]
        exact Real.strictMonoOn_sin.monotoneOn
          (by constructor <;> linarith [Real.pi_pos])
          (by constructor <;> linarith [Real.pi_pos]) (by linarith)
    have hlog : Real.log (2 * Real.pi) ≤ Real.log x :=
      Real.log_le_log (by positivity) (ha_gt.trans hx.1)
    exact mul_le_mul hsin hlog hlog_pos ((by positivity : (0 : ℝ) ≤ Real.sqrt 2 / 2).trans hsin)
  have hpos_lim : (Real.pi * Real.sqrt 2 / 4) * Real.log (2 * Real.pi) ≤ 0 :=
    ge_of_tendsto hdiff (Filter.Eventually.of_forall hlower)
  have h2pi_gt1 : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hstrict : 0 < (Real.pi * Real.sqrt 2 / 4) * Real.log (2 * Real.pi) :=
    mul_pos (by positivity) (Real.log_pos h2pi_gt1)
  linarith

/-- Non-convergence of the improper integral `∫₀^R cos(x) log(x) dx` as `R → +∞` (Eq. (27)). -/
theorem not_tendsto_intervalIntegral_cos_mul_log :
    ¬ ∃ L : ℝ, Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Real.cos x * Real.log x) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  let a : ℕ → ℝ := fun n ↦ -(Real.pi / 4) + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi)
  let b : ℕ → ℝ := fun n ↦ Real.pi / 4 + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi)
  have ha_tend : Tendsto a atTop atTop :=
    tendsto_const_nhds.add_atTop
      ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const
        (by positivity))
  have hb_tend : Tendsto b atTop atTop :=
    tendsto_const_nhds.add_atTop
      ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const
        (by positivity))
  have hdiff : Tendsto (fun n : ℕ ↦
      (∫ x in (0 : ℝ)..b n, Real.cos x * Real.log x) -
        (∫ x in (0 : ℝ)..a n, Real.cos x * Real.log x)) atTop (𝓝 (L - L)) :=
    (hL.comp hb_tend).sub (hL.comp ha_tend)
  rw [sub_self] at hdiff
  have hlower : ∀ n : ℕ, (Real.pi * Real.sqrt 2 / 4) * Real.log Real.pi ≤
      (∫ x in (0 : ℝ)..b n, Real.cos x * Real.log x) -
        (∫ x in (0 : ℝ)..a n, Real.cos x * Real.log x) := fun n ↦ by
    rw [intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_cos_mul_log 0 (b n)) (intervalIntegrable_cos_mul_log 0 (a n))]
    have hab : a n ≤ b n := by dsimp [a, b]; linarith [Real.pi_pos]
    have ha_gt : Real.pi ≤ a n := by
      dsimp [a]
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith [Real.pi_pos]
    have hpi_gt1 : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    have hlog_pos : 0 ≤ Real.log Real.pi := (Real.log_pos hpi_gt1).le
    have hconst : ∫ _x in a n..b n, (Real.sqrt 2 / 2) * Real.log Real.pi =
        (Real.pi * Real.sqrt 2 / 4) * Real.log Real.pi := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hlen : b n - a n = Real.pi / 2 := by dsimp [a, b]; ring
      rw [hlen]; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
      (intervalIntegrable_cos_mul_log (a n) (b n)) fun x hx ↦ ?_
    have hcos : Real.sqrt 2 / 2 ≤ Real.cos x := by
      let t : ℝ := x - ((n + 1 : ℕ) : ℝ) * (2 * Real.pi)
      have hx_eq : x = t + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by dsimp [t]; ring
      rw [hx_eq, Real.cos_add_nat_mul_two_pi]
      have ht_lo : -(Real.pi / 4) ≤ t := by dsimp [t, a] at hx ⊢; linarith [hx.1]
      have ht_hi : t ≤ Real.pi / 4 := by dsimp [t, b] at hx ⊢; linarith [hx.2]
      rw [← Real.cos_pi_div_four, ← Real.cos_abs t]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨ht_lo, ht_hi⟩)
    have hlog : Real.log Real.pi ≤ Real.log x :=
      Real.log_le_log Real.pi_pos (ha_gt.trans hx.1)
    exact mul_le_mul hcos hlog hlog_pos ((by positivity : (0 : ℝ) ≤ Real.sqrt 2 / 2).trans hcos)
  have hpos_lim : (Real.pi * Real.sqrt 2 / 4) * Real.log Real.pi ≤ 0 :=
    ge_of_tendsto hdiff (Filter.Eventually.of_forall hlower)
  have hpi_gt1 : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hstrict : 0 < (Real.pi * Real.sqrt 2 / 4) * Real.log Real.pi :=
    mul_pos (by positivity) (Real.log_pos hpi_gt1)
  linarith

/-- `x ↦ Real.sin x * Real.log x` is not Lebesgue integrable on `(0, ∞)` (Eq. (27)). -/
theorem not_integrableOn_sin_mul_log_Ioi :
    ¬ IntegrableOn (fun x : ℝ ↦ Real.sin x * Real.log x) (Ioi 0) := fun h ↦
  not_tendsto_intervalIntegral_sin_mul_log
    ⟨∫ x in Ioi (0 : ℝ), Real.sin x * Real.log x,
      intervalIntegral_tendsto_integral_Ioi 0 h tendsto_id⟩

/-- `x ↦ Real.cos x * Real.log x` is not Lebesgue integrable on `(0, ∞)` (Eq. (27)). -/
theorem not_integrableOn_cos_mul_log_Ioi :
    ¬ IntegrableOn (fun x : ℝ ↦ Real.cos x * Real.log x) (Ioi 0) := fun h ↦
  not_tendsto_intervalIntegral_cos_mul_log
    ⟨∫ x in Ioi (0 : ℝ), Real.cos x * Real.log x,
      intervalIntegral_tendsto_integral_Ioi 0 h tendsto_id⟩

/-! ### Higher-Order Abel Limits `x^{2r} cos(x)` and Vanishing of `Δ` (Eqs. (28)–(29)) -/

/-- Integrability of `x ↦ exp (-β * x) * x ^ m` on `(0, ∞)` for `0 < β` and `m : ℕ`. -/
theorem integrableOn_exp_neg_mul_pow {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-β * x) * x ^ m) (Ioi 0) := by
  have h1 := Real.GammaIntegral_convergent (s := (m : ℝ) + 1) (by positivity)
  have h2 := (integrableOn_Ioi_comp_mul_left_iff
    (fun v : ℝ ↦ Real.exp (-v) * v ^ (((m : ℝ) + 1) - 1)) 0 hβ).2
    (by simpa [mul_zero] using h1)
  have h3 : IntegrableOn
      (fun x : ℝ ↦ β⁻¹ ^ m * (Real.exp (-(β * x)) * (β * x) ^ (((m : ℝ) + 1) - 1))) (Ioi 0) :=
    h2.const_mul (β⁻¹ ^ m)
  refine h3.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  dsimp only
  have hrpow : (β * x) ^ (((m : ℝ) + 1) - 1) = (β * x) ^ m := by
    rw [add_sub_cancel_right, Real.rpow_natCast]
  rw [hrpow, mul_pow, inv_pow]
  have hβ0 : β ≠ 0 := hβ.ne'
  field_simp [hβ0]

/-- Integrability of `x ↦ exp (-β * x) * x ^ m * cos x` on `(0, ∞)` for `0 < β` and `m : ℕ`. -/
theorem integrableOn_exp_neg_mul_pow_mul_cos {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-β * x) * x ^ m * Real.cos x) (Ioi 0) := by
  refine (integrableOn_exp_neg_mul_pow hβ m).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (pow_pos hx m)]
  exact mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le (pow_nonneg hx.le m))
    (Real.abs_cos_le_one x)

/-- Differentiation under the integral sign with respect to `β`:
`d/dβ ∫₀^∞ e^{-β x} x^m cos(x) dx = -∫₀^∞ e^{-β x} x^{m + 1} cos(x) dx` for `0 < β`. -/
theorem hasDerivAt_integral_exp_neg_mul_pow_mul_cos {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ x in Ioi (0 : ℝ), Real.exp (-t * x) * x ^ m * Real.cos x)
      (-∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * x ^ (m + 1) * Real.cos x) β := by
  let s : Set ℝ := Ioi (β / 2)
  have hs : s ∈ 𝓝 β := isOpen_Ioi.mem_nhds (show β / 2 < β by linarith)
  let F : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (-t * x) * x ^ m * Real.cos x
  let F' : ℝ → ℝ → ℝ := fun t x ↦ -(Real.exp (-t * x) * x ^ (m + 1) * Real.cos x)
  let bound : ℝ → ℝ := fun x ↦ Real.exp (-(β / 2) * x) * x ^ (m + 1)
  have hF_meas : ∀ᶠ t in 𝓝 β, AEStronglyMeasurable (F t) (volume.restrict (Ioi 0)) :=
    Filter.Eventually.of_forall fun t ↦ (by fun_prop : Continuous _).aestronglyMeasurable
  have hF_int : Integrable (F β) (volume.restrict (Ioi 0)) :=
    integrableOn_exp_neg_mul_pow_mul_cos hβ m
  have hF'_meas : AEStronglyMeasurable (F' β) (volume.restrict (Ioi 0)) :=
    (by fun_prop : Continuous _).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂(volume.restrict (Ioi 0)), ∀ t ∈ s, ‖F' t x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) t (ht : β / 2 < t)
    dsimp [F', bound]
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (pow_pos hx (m + 1))]
    calc Real.exp (-t * x) * x ^ (m + 1) * |Real.cos x|
        ≤ Real.exp (-(β / 2) * x) * x ^ (m + 1) * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx.le _))
            (Real.abs_cos_le_one x) (abs_nonneg _) (by positivity)
          exact Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp (-(β / 2) * x) * x ^ (m + 1) := mul_one _
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) :=
    integrableOn_exp_neg_mul_pow (half_pos hβ) (m + 1)
  have h_diff : ∀ᵐ x ∂(volume.restrict (Ioi 0)), ∀ t ∈ s,
      HasDerivAt (fun u ↦ F u x) (F' t x) t := by
    filter_upwards with x t _
    have h1 : HasDerivAt (fun u : ℝ ↦ -u * x) (-x) t := by
      simpa using ((hasDerivAt_id t).neg.mul_const x)
    have h2 := ((Real.hasDerivAt_exp _).comp t h1).mul_const (x ^ m * Real.cos x)
    exact (h2.congr_deriv (by dsimp [F']; rw [pow_succ]; ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by dsimp [F]; ring)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound hbound_int h_diff).2
  simpa [F, F', integral_neg] using hres

/-- Iterated derivative formula for `t ↦ t / (1 + t^2)` on `t > 0`:
`iteratedDeriv m (fun t ↦ t / (1 + t^2)) β = (-1)^m * ∫₀^∞ e^{-β x} x^m cos(x) dx`. -/
theorem iteratedDeriv_div_one_add_sq_eq {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    iteratedDeriv m (fun t : ℝ ↦ t / (1 + t ^ 2)) β =
      (-1 : ℝ) ^ m * ∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * x ^ m * Real.cos x := by
  induction m generalizing β with
  | zero =>
    rw [iteratedDeriv_zero, pow_zero, one_mul,
      show β / (1 + β ^ 2) = β / (β ^ 2 + 1 ^ 2) by ring,
      ← TauCeti.integral_Ioi_exp_neg_mul_mul_cos hβ 1]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [one_mul, pow_zero, mul_one, neg_mul, mul_comm x β]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hev : (fun t : ℝ ↦ iteratedDeriv m (fun u : ℝ ↦ u / (1 + u ^ 2)) t) =ᶠ[𝓝 β]
        (fun t : ℝ ↦ (-1 : ℝ) ^ m *
          ∫ x in Ioi (0 : ℝ), Real.exp (-t * x) * x ^ m * Real.cos x) := by
      filter_upwards [isOpen_Ioi.mem_nhds hβ] with t ht
      exact ih ht
    have hder : HasDerivAt
        (fun t : ℝ ↦ (-1 : ℝ) ^ m *
          ∫ x in Ioi (0 : ℝ), Real.exp (-t * x) * x ^ m * Real.cos x)
        ((-1 : ℝ) ^ m *
          (-∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * x ^ (m + 1) * Real.cos x)) β :=
      (hasDerivAt_integral_exp_neg_mul_pow_mul_cos hβ m).const_mul ((-1 : ℝ) ^ m)
    rw [hev.deriv_eq, hder.deriv, pow_succ]
    ring

/-- Representation of the moment Laplace cosine integral via `iteratedDeriv` for `0 < β`:
`∫₀^∞ e^{-β x} x^m cos(x) dx = (-1)^m * iteratedDeriv m (fun t ↦ t / (1 + t^2)) β`. -/
theorem integral_exp_neg_mul_pow_mul_cos_eq_iteratedDeriv {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * x ^ m * Real.cos x =
      (-1 : ℝ) ^ m * iteratedDeriv m (fun t : ℝ ↦ t / (1 + t ^ 2)) β := by
  rw [iteratedDeriv_div_one_add_sq_eq hβ m, ← mul_assoc, ← pow_add, ← two_mul,
    pow_mul, neg_one_sq, one_pow, one_mul]

/-- Every even-order derivative of `t ↦ t / (1 + t^2)` vanishes at `t = 0`. -/
theorem iteratedDeriv_two_mul_div_one_add_sq_zero (r : ℕ) :
    iteratedDeriv (2 * r) (fun t : ℝ ↦ t / (1 + t ^ 2)) 0 = 0 := by
  let g : ℝ → ℝ := fun t ↦ t / (1 + t ^ 2)
  have hodd : (fun t : ℝ ↦ g (-t)) = -g := by
    ext t; dsimp [g]; ring
  have h1 := iteratedDeriv_comp_neg (2 * r) g 0
  rw [hodd, iteratedDeriv_neg, neg_zero] at h1
  have heven : (-1 : ℝ) ^ (2 * r) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
  rw [heven, one_smul] at h1
  linarith

/-- Higher-order Abel limit (Eq. (29)): for every `r : ℕ`,
`lim_{β ↓ 0+} ∫₀^∞ e^{-β x} x^{2r} cos(x) dx = 0`. -/
theorem tendsto_integral_exp_neg_mul_pow_two_mul_cos (r : ℕ) :
    Tendsto
      (fun β : ℝ ↦ ∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * x ^ (2 * r) * Real.cos x)
      (𝓝[>] 0) (𝓝 0) := by
  let g : ℝ → ℝ := fun t ↦ t / (1 + t ^ 2)
  have hsmooth : ContDiff ℝ ∞ g :=
    contDiff_id.div (contDiff_const.add (contDiff_id.pow 2)) fun x ↦ by positivity
  have hcont : Continuous (iteratedDeriv (2 * r) g) :=
    hsmooth.continuous_iteratedDeriv (2 * r) (WithTop.coe_le_coe.mpr le_top)
  have hlim : Tendsto (iteratedDeriv (2 * r) g) (𝓝[>] 0) (𝓝 0) := by
    have h0 := (hcont.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [iteratedDeriv_two_mul_div_one_add_sq_zero r] at h0
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
  rw [integral_exp_neg_mul_pow_mul_cos_eq_iteratedDeriv hβ (2 * r),
    pow_mul, neg_one_sq, one_pow, one_mul]

/-- Geometric power series representation of `β / (1 + β^2)` for `|β| < 1` (Eq. (29)). -/
theorem hasSum_odd_pow_eq_div_one_add_sq {β : ℝ} (hβ : |β| < 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * β ^ (2 * n + 1)) (β / (1 + β ^ 2)) := by
  have hnorm : ‖-(β ^ 2)‖ < 1 := by
    rw [norm_neg, Real.norm_eq_abs, abs_pow, sq_abs]
    nlinarith [sq_abs β, abs_nonneg β]
  have hg := (hasSum_geometric_of_norm_lt_one hnorm).mul_left β
  refine (hg.congr_fun fun n ↦ ?_).trans_eq ?_
  · rw [show -(β ^ 2) = (-1 : ℝ) * β ^ 2 by ring, mul_pow, ← pow_mul, pow_succ]
    ring
  · rw [sub_neg_eq_add]; ring

/-- Formal logarithmic remainder `Δ` from Eq. (28):
`- (2 i / (π w)) log(k / (2 w)) ∑_{r=1}^∞ (-1)^r (k^r / (2^r w^r r!))^2 lim_{β ↓ 0+} ∫_0^∞ ...`. -/
@[expose] def deltaLogRemainder (k w : ℂ) : ℂ :=
  -(2 * Complex.I / ((Real.pi : ℂ) * w)) * Complex.log (k / (2 * w)) *
    ∑' r : ℕ+, (-1 : ℂ) ^ (r : ℕ) *
      (k ^ (r : ℕ) / ((2 : ℂ) ^ (r : ℕ) * w ^ (r : ℕ) * ((r : ℕ).factorial : ℂ))) ^ 2 *
      ((Filter.limUnder (𝓝[>] (0 : ℝ))
        (fun β : ℝ ↦ ∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * x ^ (2 * (r : ℕ)) * Real.cos x) :
          ℝ) : ℂ)

/-- Unfolding formula for `deltaLogRemainder`. -/
theorem deltaLogRemainder_def (k w : ℂ) :
    deltaLogRemainder k w =
      -(2 * Complex.I / ((Real.pi : ℂ) * w)) * Complex.log (k / (2 * w)) *
        ∑' r : ℕ+, (-1 : ℂ) ^ (r : ℕ) *
          (k ^ (r : ℕ) / ((2 : ℂ) ^ (r : ℕ) * w ^ (r : ℕ) * ((r : ℕ).factorial : ℂ))) ^ 2 *
          ((Filter.limUnder (𝓝[>] (0 : ℝ))
            (fun β : ℝ ↦ ∫ x in Ioi (0 : ℝ),
              Real.exp (-β * x) * x ^ (2 * (r : ℕ)) * Real.cos x) : ℝ) : ℂ) :=
  rfl

/-- Vanishing of the logarithmic remainder `Δ = 0` (Eq. (28)), since each Abel limit factor
is `0`. -/
theorem deltaLogRemainder_eq_zero (k w : ℂ) : deltaLogRemainder k w = 0 := by
  rw [deltaLogRemainder_def]
  have hterm : ∀ r : ℕ+,
      (-1 : ℂ) ^ (r : ℕ) *
        (k ^ (r : ℕ) / ((2 : ℂ) ^ (r : ℕ) * w ^ (r : ℕ) * ((r : ℕ).factorial : ℂ))) ^ 2 *
        ((Filter.limUnder (𝓝[>] (0 : ℝ))
          (fun β : ℝ ↦ ∫ x in Ioi (0 : ℝ),
            Real.exp (-β * x) * x ^ (2 * (r : ℕ)) * Real.cos x) : ℝ) : ℂ) = 0 := fun r ↦ by
    rw [(tendsto_integral_exp_neg_mul_pow_two_mul_cos (r : ℕ)).limUnder_eq,
      Complex.ofReal_zero, mul_zero]
  simp only [hterm, tsum_zero, mul_zero]

/-! ### Linear System for `(C, D)` and Self-Consistency (Eqs. (30)–(32)) -/

/-- The `2 × 2` coefficient matrix `!![1, μ; 1, ν]` of Eq. (31). -/
@[expose] def cdMatrix (μ ν : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, μ; 1, ν]

/-- Unfolding formula for `cdMatrix`. -/
theorem cdMatrix_def (μ ν : ℝ) : cdMatrix μ ν = !![1, μ; 1, ν] := rfl

@[simp]
theorem cdMatrix_apply_zero_zero (μ ν : ℝ) : cdMatrix μ ν 0 0 = 1 := rfl

@[simp]
theorem cdMatrix_apply_zero_one (μ ν : ℝ) : cdMatrix μ ν 0 1 = μ := rfl

@[simp]
theorem cdMatrix_apply_one_zero (μ ν : ℝ) : cdMatrix μ ν 1 0 = 1 := rfl

@[simp]
theorem cdMatrix_apply_one_one (μ ν : ℝ) : cdMatrix μ ν 1 1 = ν := rfl

/-- Explicit inverse matrix `(ν - μ)⁻¹ • !![ν, -μ; -1, 1]` from Eq. (32). -/
@[expose] def cdInvMatrix (μ ν : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (ν - μ)⁻¹ • !![ν, -μ; -1, 1]

/-- Unfolding formula for `cdInvMatrix`. -/
theorem cdInvMatrix_def (μ ν : ℝ) :
    cdInvMatrix μ ν = (ν - μ)⁻¹ • !![ν, -μ; -1, 1] := rfl

/-- Single right-hand side entry `(1 + η^2) N(η) + (1/2) log(1 + η^2) + η arctan(η)` of Eq. (31),
using `laplaceSinLogSlice` (`N(η)` from Eq. (30)). -/
@[expose] def cdRhsEntry (η : ℝ) : ℝ :=
  (1 + η ^ 2) * laplaceSinLogSlice η + (1 / 2) * Real.log (1 + η ^ 2) + η * Real.arctan η

/-- Unfolding formula for `cdRhsEntry`. -/
theorem cdRhsEntry_def (η : ℝ) :
    cdRhsEntry η =
      (1 + η ^ 2) * laplaceSinLogSlice η + (1 / 2) * Real.log (1 + η ^ 2) + η * Real.arctan η :=
  rfl

/-- Right-hand side vector `![cdRhsEntry μ, cdRhsEntry ν]` of Eq. (31). -/
@[expose] def cdRhs (μ ν : ℝ) : Fin 2 → ℝ :=
  ![cdRhsEntry μ, cdRhsEntry ν]

/-- Unfolding formula for `cdRhs`. -/
theorem cdRhs_def (μ ν : ℝ) : cdRhs μ ν = ![cdRhsEntry μ, cdRhsEntry ν] := rfl

@[simp]
theorem cdRhs_zero (μ ν : ℝ) : cdRhs μ ν 0 = cdRhsEntry μ := rfl

@[simp]
theorem cdRhs_one (μ ν : ℝ) : cdRhs μ ν 1 = cdRhsEntry ν := rfl

/-- Explicit solution vector `(C, D)` obtained by inverting Eq. (31) via Eq. (32). -/
@[expose] def solveCD (μ ν : ℝ) : Fin 2 → ℝ :=
  cdInvMatrix μ ν *ᵥ cdRhs μ ν

/-- Unfolding formula for `solveCD`. -/
theorem solveCD_def (μ ν : ℝ) : solveCD μ ν = cdInvMatrix μ ν *ᵥ cdRhs μ ν := rfl

/-- Determinant of the `2 × 2` matrix in Eq. (31) equals `ν - μ`. -/
theorem det_cdMatrix (μ ν : ℝ) : (cdMatrix μ ν).det = ν - μ := by
  rw [cdMatrix_def, Matrix.det_fin_two]
  simp

/-- Left-inverse identity for `cdInvMatrix` and `cdMatrix` when `μ ≠ ν`. -/
theorem cdInvMatrix_mul_cdMatrix {μ ν : ℝ} (hμν : μ ≠ ν) :
    cdInvMatrix μ ν * cdMatrix μ ν = 1 := by
  have hsub : ν - μ ≠ 0 := sub_ne_zero.mpr hμν.symm
  rw [cdInvMatrix_def, cdMatrix_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hsub] <;> ring

/-- Explicit matrix inversion formula (Eq. (32)):
`!![1, μ; 1, ν]⁻¹ = (ν - μ)⁻¹ • !![ν, -μ; -1, 1]` for `μ ≠ ν`. -/
theorem cdMatrix_inv {μ ν : ℝ} (hμν : μ ≠ ν) :
    (cdMatrix μ ν)⁻¹ = cdInvMatrix μ ν :=
  Matrix.inv_eq_left_inv (cdInvMatrix_mul_cdMatrix hμν)

/-- Verification that `solveCD μ ν` solves the linear system (31) for `μ ≠ ν`. -/
theorem cdMatrix_mulVec_solveCD {μ ν : ℝ} (hμν : μ ≠ ν) :
    cdMatrix μ ν *ᵥ solveCD μ ν = cdRhs μ ν := by
  have hsub : ν - μ ≠ 0 := sub_ne_zero.mpr hμν.symm
  rw [solveCD_def, cdMatrix_def, cdInvMatrix_def]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    field_simp [hsub] <;> ring

/-- Uniqueness of the solution `(C, D)` to Eq. (31) when `μ ≠ ν`. -/
theorem eq_solveCD_of_cdMatrix_mulVec {μ ν C D : ℝ} (hμν : μ ≠ ν)
    (hsys : cdMatrix μ ν *ᵥ ![C, D] = cdRhs μ ν) :
    ![C, D] = solveCD μ ν := by
  rw [solveCD_def, ← hsys, Matrix.mulVec_mulVec, cdInvMatrix_mul_cdMatrix hμν, Matrix.one_mulVec]

/-- Closed-form expression for `C = solveCD μ ν 0` from Eqs. (31)–(32). -/
theorem solveCD_zero {μ ν : ℝ} (hμν : μ ≠ ν) :
    solveCD μ ν 0 = (ν * cdRhsEntry μ - μ * cdRhsEntry ν) / (ν - μ) := by
  rw [solveCD_def, cdInvMatrix_def, cdRhs_def]
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
    Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have hsub : ν - μ ≠ 0 := sub_ne_zero.mpr hμν.symm
  field_simp [hsub]
  ring

/-- Closed-form expression for `D = solveCD μ ν 1` from Eqs. (31)–(32). -/
theorem solveCD_one {μ ν : ℝ} (hμν : μ ≠ ν) :
    solveCD μ ν 1 = (cdRhsEntry ν - cdRhsEntry μ) / (ν - μ) := by
  rw [solveCD_def, cdInvMatrix_def, cdRhs_def]
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
    Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have hsub : ν - μ ≠ 0 := sub_ne_zero.mpr hμν.symm
  field_simp [hsub]
  ring

/-- Solving Eq. (31) at any distinct positive nodes `μ, ν` recovers `![C₀, D₀]` whenever
`laplaceSinLogSlice` satisfies Eq. (17) with constants `C₀, D₀`. -/
theorem solveCD_eq_of_formula {C₀ D₀ μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (hμν : μ ≠ ν)
    (hN : ∀ η : ℝ, 0 < η →
      laplaceSinLogSlice η = (1 + η ^ 2)⁻¹ *
        (C₀ + D₀ * η - (1 / 2) * Real.log (1 + η ^ 2) - η * Real.arctan η)) :
    solveCD μ ν = ![C₀, D₀] := by
  refine (eq_solveCD_of_cdMatrix_mulVec hμν ?_).symm
  have hη : ∀ η : ℝ, 0 < η → cdRhsEntry η = C₀ + D₀ * η := fun η hη ↦ by
    rw [cdRhsEntry_def, hN η hη]
    have hpos : 1 + η ^ 2 ≠ 0 := by positivity
    field_simp [hpos]
    ring
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hη μ hμ, mul_comm]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hη ν hν, mul_comm]

/-- Analytical self-consistency of Eqs. (30)–(32): assuming Eq. (17), any two distinct positive
pairs `(μ, ν)` and `(μ', ν')` yield the identical solution `solveCD μ ν = solveCD μ' ν'`. -/
theorem solveCD_selfConsistent {C₀ D₀ μ ν μ' ν' : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) (hμν : μ ≠ ν)
    (hμ' : 0 < μ') (hν' : 0 < ν') (hμ'ν' : μ' ≠ ν')
    (hN : ∀ η : ℝ, 0 < η →
      laplaceSinLogSlice η = (1 + η ^ 2)⁻¹ *
        (C₀ + D₀ * η - (1 / 2) * Real.log (1 + η ^ 2) - η * Real.arctan η)) :
    solveCD μ ν = solveCD μ' ν' :=
  (solveCD_eq_of_formula hμ hν hμν hN).trans (solveCD_eq_of_formula hμ' hν' hμ'ν' hN).symm

end Papers.arxiv_2001_11987

end
