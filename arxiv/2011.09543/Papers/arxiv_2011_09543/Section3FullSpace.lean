module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgueni Dinvay, "Travelling waves in the
   Boussinesq type systems", arXiv:2011.09543, https://arxiv.org/abs/2011.09543, DOI:
   https://doi.org/10.1016/j.matpur.2022.04.006. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09543.Operators

import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.MeasureTheory.Function.Lp.Multiplication

/-!
# Section 3 Estimates on the Full Sobolev Space `H^s(ℝ)`

This module formalizes the Section 3 Selberg–Tesfahun trilinear pairing and full-space
`H^s(ℝ) = BesselPotentialSpace ℝ ℂ s 2` operator estimates of Evgueni Dinvay,
*Travelling waves in the Boussinesq type systems*
(`arXiv:2011.09543`, `draft_01.tex`), prior to the restriction to
the even real subspace `H_e^s(ℝ)` in Lemma 4 (`\label{Stefanov_Wright_lemma_2}`).

## Main declarations

- `Papers.«arxiv-2011.09543».selberg_tesfahun_trilinear_bound` and
  `Papers.«arxiv-2011.09543».selberg_tesfahun_nonneg_L1_bound`:
  repaired trilinear pairing bound on the full regularity cone `a + b + c > 1 / 2`,
  `a + b, a + c, b + c ≥ 0` and literal `L¹` bound for `a, b, c ≥ 0`
  (`\label{Selberg_Tesfahun_lemma}`, `\eqref{Selberg_Tesfahun}`).
- `Papers.«arxiv-2011.09543».selberg_tesfahun_literal_L1_false_evenReal`:
  real-valued even Schwartz counterexample at `(a, b, c) = (1, 1, -1)` disproving the literal
  `L¹` bound when negative Sobolev regularity is allowed.
- `Papers.«arxiv-2011.09543».fullPhysMultiplier`,
  `Papers.«arxiv-2011.09543».fullPhysMultOp`:
  physical-frequency Fourier multiplier operators on the full complex Sobolev space `H^s(ℝ)`.
- `Papers.«arxiv-2011.09543».physBesselFullConjMul` and
  `Papers.«arxiv-2011.09543».norm_physBesselFullConjMul_le`:
  full-space `H^s(ℝ)` Corollary 1 (`\label{Selberg_Tesfahun_corollary_1}`).
- `Papers.«arxiv-2011.09543».fullBilinearGHEps` and
  `Papers.«arxiv-2011.09543».exists_norm_fullBilinearGHEps_le`:
  full-space `H^s(ℝ)` Corollary 2 (`\label{Selberg_Tesfahun_corollary_2}`).
- `Papers.«arxiv-2011.09543».exists_norm_physBesselFull_inv_two_sub_const_sq_le` and
  `Papers.«arxiv-2011.09543».exists_norm_physBesselFull_inv_two_sub_const_le`:
  full-space `H^s(ℝ)` Lemma 2 (`\label{main_lemma}`) without global boundedness assumptions on `φ`
  and on an open interval `(-ξ₁, ξ₁)`.
- `Papers.«arxiv-2011.09543».fullInvSumOpEps`,
  `Papers.«arxiv-2011.09543».exists_norm_physBesselFull_inv_two_invSumOp_sub_le`,
  `Papers.«arxiv-2011.09543».fullInvDiffScaledOpEps`, and
  `Papers.«arxiv-2011.09543».exists_norm_fullInvDiffScaledOp_sub_le`:
  full-space `H^s(ℝ)` Corollary 3 (`\label{main_corollary}`) and Eq. `(3.3)`
  (`\label{Stefanov_Wright_inverse}`).

## Source correspondence

- `\label{Selberg_Tesfahun_lemma}`, `\eqref{Selberg_Tesfahun}`:
  `Papers.«arxiv-2011.09543».selberg_tesfahun_trilinear_bound`,
  `Papers.«arxiv-2011.09543».selberg_tesfahun_nonneg_L1_bound`,
  `Papers.«arxiv-2011.09543».selberg_tesfahun_literal_L1_false_evenReal`
- `\label{Selberg_Tesfahun_corollary_1}`:
  `Papers.«arxiv-2011.09543».physBesselFullConjMul`,
  `Papers.«arxiv-2011.09543».norm_physBesselFullConjMul_le`
- `\label{Selberg_Tesfahun_corollary_2}`:
  `Papers.«arxiv-2011.09543».fullBilinearGHEps`,
  `Papers.«arxiv-2011.09543».exists_norm_fullBilinearGHEps_le`
- `\label{main_lemma}`:
  `Papers.«arxiv-2011.09543».exists_norm_physBesselFull_inv_two_sub_const_sq_le`,
  `Papers.«arxiv-2011.09543».exists_norm_physBesselFull_inv_two_sub_const_le`
- `\label{main_corollary}`:
  `Papers.«arxiv-2011.09543».exists_norm_physBesselFull_inv_two_invSumOp_sub_le`
- `\label{Stefanov_Wright_inverse}`:
  `Papers.«arxiv-2011.09543».exists_norm_fullInvDiffScaledOp_sub_le`

## Formalization notes

See `README.md#formalization-notes` (Section 3): Lemma 1 (`\label{Selberg_Tesfahun_lemma}`)
states `‖f g h‖_{L^1} ≲ ‖f‖_{H^a} ‖g‖_{H^b} ‖h‖_{H^c}` on the full cone `a + b + c > 1 / 2`,
`a + b, a + c, b + c ≥ 0`. When `min(a, b, c) < 0` (such as `(1, 1, -1)`), the signed trilinear
integral `|∫ f g h|` holds (`selberg_tesfahun_trilinear_bound`) and the `L¹` bound holds for
`a, b, c ≥ 0` (`selberg_tesfahun_nonneg_L1_bound`), whereas the literal `L¹` bound fails even on
real-valued even Schwartz functions (`selberg_tesfahun_literal_L1_false_evenReal`).
-/

public section

noncomputable section

open BesselPotentialSpace MeasureTheory Filter Set Topology TemperedDistribution
open scoped ENNReal BesselPotentialSpace FourierTransform Real SchwartzMap

namespace Papers.arxiv_2011_09543

/-! ### Lemma 1 (`\label{Selberg_Tesfahun_lemma}`): Trilinear bound & counterexample -/

section SelbergTesfahunLemma

/-- **Lemma 1 (`\label{Selberg_Tesfahun_lemma}`, signed trilinear pairing)**:
for `a, b, c ∈ ℝ` with `a + b + c > 1 / 2` and `a + b, a + c, b + c ≥ 0`, the continuous
trilinear extension of `(f, g, h) ↦ ∫ f g h` to `H^{a}(ℝ) × H^{b}(ℝ) × H^{c}(ℝ)` satisfies
`‖selbergTesfahunTrilinear ... f g h‖ ≤ C * ‖f‖_{H^a} * ‖g‖_{H^b} * ‖h‖_{H^c}`. -/
theorem selberg_tesfahun_trilinear_bound {a b c : ℝ}
    (habc : (1 / 2 : ℝ) < a + b + c) (hab : 0 ≤ a + b) (hac : 0 ≤ a + c) (hbc : 0 ≤ b + c) :
    ∃ C ≥ 0, ∀ (f : H^{a}(ℝ)) (g : H^{b}(ℝ)) (h : H^{c}(ℝ)),
      ‖selbergTesfahunTrilinear habc hab hac hbc f g h‖ ≤ C * ‖f‖ * ‖g‖ * ‖h‖ :=
  ⟨selbergTesfahunConst a b c, selbergTesfahunConst_nonneg a b c,
    norm_selbergTesfahunTrilinear_le habc hab hac hbc⟩

/-- **Lemma 1 (`\label{Selberg_Tesfahun_lemma}`, literal `L¹` bound for `a, b, c ≥ 0`)**:
when `0 ≤ a`, `0 ≤ b`, `0 ≤ c` with `1 / 2 < a + b + c`, the product of the `L²` representatives
of `f ∈ H^{a}(ℝ)`, `g ∈ H^{b}(ℝ)`, `h ∈ H^{c}(ℝ)` is integrable and satisfies
`‖f g h‖_{L^1} ≤ C * ‖f‖_{H^a} * ‖g‖_{H^b} * ‖h‖_{H^c}`. -/
theorem selberg_tesfahun_nonneg_L1_bound {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : (1 / 2 : ℝ) < a + b + c) :
    ∃ C > 0, ∀ (f : H^{a}(ℝ)) (g : H^{b}(ℝ)) (h : H^{c}(ℝ)),
      Integrable (fun x ↦ (inclusion ha f).toLp x * (inclusion hb g).toLp x *
        (inclusion hc h).toLp x) volume ∧
      (∫ x, ‖(inclusion ha f).toLp x * (inclusion hb g).toLp x * (inclusion hc h).toLp x‖) ≤
        C * ‖f‖ * ‖g‖ * ‖h‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_mul_mul_L1_le ha hb hc habc
  exact ⟨C, hC, fun f g h ↦ ⟨(hbound f g h).1, (hbound f g h).2.1⟩⟩

/-- **Real-valued even Schwartz counterexample to the literal `L¹` bound of Lemma 1 at
`(a, b, c) = (1, 1, -1)`**:
even though `(1, 1, -1)` satisfies `1 + 1 + (-1) = 1 > 1 / 2`, `1 + 1 ≥ 0`, and `1 + (-1) ≥ 0`,
no constant `C` bounds `∫ |φ(x) ψ(x) χ(x)| dx ≤ C ‖φ‖_{H^1} ‖ψ‖_{H^1} ‖χ‖_{H^{-1}}` even when
restricted to real-valued even Schwartz functions `φ, ψ, χ : 𝓢(ℝ, ℝ)`. -/
theorem selberg_tesfahun_literal_L1_false_evenReal :
    ¬ ∃ C : ℝ, ∀ (φ ψ χ : 𝓢(ℝ, ℝ))
      (hφ : ∀ x, φ (-x) = φ x) (hψ : ∀ x, ψ (-x) = ψ x) (hχ : ∀ x, χ (-x) = χ x),
      (∫ x, |φ x * ψ x * χ x|) ≤
        C * ‖ofEvenRealSchwartz 1 φ hφ‖ * ‖ofEvenRealSchwartz 1 ψ hψ‖ *
          ‖ofEvenRealSchwartz (-1) χ hχ‖ := by
  rintro ⟨C, hC⟩
  have hpi_re : 0 < ((π : ℝ) : ℂ).re := by simp [Real.pi_pos]
  let gC : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) hpi_re
  have hgC_apply (x : ℝ) : gC x = Complex.exp (-(π : ℂ) * (x : ℂ) ^ 2) := by
    simp only [gC, SchwartzMap.gaussian_apply, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
  have hfgC (ξ : ℝ) : 𝓕 gC ξ = Complex.exp (-(π : ℂ) * (ξ : ℂ) ^ 2) := by
    have hinv := SchwartzMap.fourierInv_gaussian (V := ℝ) hpi_re (-ξ)
    rw [SchwartzMap.fourierInv_apply_eq_fourier_neg, neg_neg, Module.finrank_self] at hinv
    rw [hinv, div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), Complex.one_cpow, one_mul]
    congr 1
    have hnsq : ((‖-ξ‖ : ℂ) ^ 2) = (ξ : ℂ) ^ 2 := by
      rw [norm_neg, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
    rw [hnsq]; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  let gR : 𝓢(ℝ, ℝ) := gC.postcompCLM Complex.reCLM
  have hgR_apply (x : ℝ) : gR x = Real.exp (-π * x ^ 2) := by
    change (gC x).re = Real.exp (-π * x ^ 2)
    rw [hgC_apply]
    have hre : (-(π : ℂ) * (x : ℂ) ^ 2).re = -π * x ^ 2 := by simp [sq, Complex.mul_re]
    have him : (-(π : ℂ) * (x : ℂ) ^ 2).im = 0 := by simp [sq, Complex.mul_im]
    rw [Complex.exp_re, hre, him, Real.cos_zero, mul_one]
  have hgR_even : ∀ x, gR (-x) = gR x := fun x ↦ by simp [hgR_apply]
  let χPos (n : ℕ) : 𝓢(ℝ, ℂ) := gC.cutoffExponential 1 (2 * π * (n : ℝ)) (1 : ℂ)
  let χNeg (n : ℕ) : 𝓢(ℝ, ℂ) := gC.cutoffExponential 1 (-(2 * π * (n : ℝ))) (1 : ℂ)
  let χC (n : ℕ) : 𝓢(ℝ, ℂ) := (1 / 2 : ℂ) • (χPos n + χNeg n)
  let χR (n : ℕ) : 𝓢(ℝ, ℝ) := (χC n).postcompCLM Complex.reCLM
  have hχPos_apply (n : ℕ) (x : ℝ) :
      χPos n x = Complex.exp (((x * (2 * π * (n : ℝ)) : ℝ) : ℂ) * Complex.I) * gC x := by
    have h1 := SchwartzMap.cutoffExponential_apply gC one_ne_zero (2 * π * (n : ℝ)) (1 : ℂ) x
    simp only [χPos, smul_eq_mul, mul_one, RCLike.inner_apply, conj_trivial] at h1 ⊢
    rw [h1, one_mul, mul_comm (2 * π * (n : ℝ)) x]
  have hχNeg_apply (n : ℕ) (x : ℝ) :
      χNeg n x = Complex.exp (((-(x * (2 * π * (n : ℝ))) : ℝ) : ℂ) * Complex.I) * gC x := by
    have h1 := SchwartzMap.cutoffExponential_apply gC one_ne_zero (-(2 * π * (n : ℝ))) (1 : ℂ) x
    simp only [χNeg, smul_eq_mul, mul_one, RCLike.inner_apply, conj_trivial] at h1 ⊢
    rw [h1, one_mul]
    congr 2; push_cast; ring
  have hχC_apply (n : ℕ) (x : ℝ) :
      χC n x = ((Real.cos (2 * π * (n : ℝ) * x) * Real.exp (-π * x ^ 2) : ℝ) : ℂ) := by
    change (1 / 2 : ℂ) * (χPos n x + χNeg n x) = _
    rw [hχPos_apply n x, hχNeg_apply n x, hgC_apply x]
    have hre : (-(π : ℂ) * (x : ℂ) ^ 2).re = -π * x ^ 2 := by simp [sq, Complex.mul_re]
    have him : (-(π : ℂ) * (x : ℂ) ^ 2).im = 0 := by simp [sq, Complex.mul_im]
    have hg_eq : Complex.exp (-(π : ℂ) * (x : ℂ) ^ 2) = (Real.exp (-π * x ^ 2) : ℂ) := by
      apply Complex.ext
      · rw [Complex.exp_re, hre, him, Real.cos_zero, mul_one, Complex.ofReal_re]
      · rw [Complex.exp_im, hre, him, Real.sin_zero, mul_zero, Complex.ofReal_im]
    rw [hg_eq, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
      show -(x * (2 * π * (n : ℝ))) = -(x * (2 * π * (n : ℝ))) from rfl,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
      show x * (2 * π * (n : ℝ)) = 2 * π * (n : ℝ) * x by ring,
      Complex.ofReal_mul]
    ring
  have hχR_apply (n : ℕ) (x : ℝ) :
      χR n x = Real.cos (2 * π * (n : ℝ) * x) * Real.exp (-π * x ^ 2) := by
    change (χC n x).re = _
    rw [hχC_apply n x, Complex.ofReal_re]
  have hχR_even (n : ℕ) : ∀ x, χR n (-x) = χR n x := fun x ↦ by
    simp [hχR_apply n, mul_neg, Real.cos_neg]
  have hχR_post (n : ℕ) : (χR n).postcompCLM Complex.ofRealCLM = χC n := by
    ext x
    change ((χR n x : ℝ) : ℂ) = χC n x
    rw [hχR_apply n x, hχC_apply n x]
  have hfχPos (n : ℕ) (ξ : ℝ) :
      𝓕 (χPos n) ξ = Complex.exp (-(π : ℂ) * ((ξ - (n : ℝ) : ℝ) : ℂ) ^ 2) := by
    have h1 := SchwartzMap.fourier_cutoffExponential gC one_ne_zero (2 * π * (n : ℝ)) (1 : ℂ) ξ
    simp only [χPos, one_pow, abs_one, inv_one, one_smul, smul_eq_mul, mul_one] at h1 ⊢
    rw [h1, hfgC]; congr 2
    rw [one_mul, show (2 * π)⁻¹ * (2 * π * (n : ℝ)) = (n : ℝ) by field_simp [Real.pi_ne_zero]]
  have hfχNeg (n : ℕ) (ξ : ℝ) :
      𝓕 (χNeg n) ξ = Complex.exp (-(π : ℂ) * ((ξ + (n : ℝ) : ℝ) : ℂ) ^ 2) := by
    have h1 :=
      SchwartzMap.fourier_cutoffExponential gC one_ne_zero (-(2 * π * (n : ℝ))) (1 : ℂ) ξ
    simp only [χNeg, one_pow, abs_one, inv_one, one_smul, smul_eq_mul, mul_one] at h1 ⊢
    rw [h1, hfgC]; congr 2
    rw [one_mul,
      show ξ - (2 * π)⁻¹ * -(2 * π * (n : ℝ)) = ξ + (n : ℝ) by
        field_simp [Real.pi_ne_zero]; ring]
  have hLHS_ge (n : ℕ) : (1 / 2 : ℝ) * √(1 / 3 : ℝ) ≤ ∫ x, |gR x * gR x * χR n x| := by
    have hintegrand (x : ℝ) :
        |gR x * gR x * χR n x| =
          |Real.cos (2 * π * (n : ℝ) * x)| * Real.exp (-(3 * π) * x ^ 2) := by
      rw [hgR_apply, hχR_apply n]
      have hprod :
          Real.exp (-π * x ^ 2) * Real.exp (-π * x ^ 2) *
              (Real.cos (2 * π * (n : ℝ) * x) * Real.exp (-π * x ^ 2)) =
            Real.cos (2 * π * (n : ℝ) * x) * Real.exp (-(3 * π) * x ^ 2) := by
        calc Real.exp (-π * x ^ 2) * Real.exp (-π * x ^ 2) *
                (Real.cos (2 * π * (n : ℝ) * x) * Real.exp (-π * x ^ 2))
            = Real.cos (2 * π * (n : ℝ) * x) *
                (Real.exp (-π * x ^ 2) * Real.exp (-π * x ^ 2) * Real.exp (-π * x ^ 2)) := by ring
          _ = Real.cos (2 * π * (n : ℝ) * x) * Real.exp (-(3 * π) * x ^ 2) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
      rw [hprod, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hint_g3 : Integrable (fun x : ℝ ↦ Real.exp (-(3 * π) * x ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by positivity)
    have hint_abs :
        Integrable (fun x : ℝ ↦ |Real.cos (2 * π * (n : ℝ) * x)| * Real.exp (-(3 * π) * x ^ 2))
          volume := by
      refine hint_g3.mono'
        (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).abs.mul
          (by fun_prop)).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
    have hint_sq :
        Integrable (fun x : ℝ ↦ Real.cos (2 * π * (n : ℝ) * x) ^ 2 * Real.exp (-(3 * π) * x ^ 2))
          volume := by
      refine hint_g3.mono'
        ((((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).mul
          (by fun_prop)).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have hsq : Real.cos (2 * π * (n : ℝ) * x) ^ 2 ≤ 1 := by
        have h1 := Real.abs_cos_le_one (2 * π * (n : ℝ) * x)
        nlinarith [sq_abs (Real.cos (2 * π * (n : ℝ) * x)),
          abs_nonneg (Real.cos (2 * π * (n : ℝ) * x))]
      exact mul_le_of_le_one_left (Real.exp_pos _).le hsq
    have hcos_sq_le_abs (x : ℝ) :
        Real.cos (2 * π * (n : ℝ) * x) ^ 2 * Real.exp (-(3 * π) * x ^ 2) ≤
          |Real.cos (2 * π * (n : ℝ) * x)| * Real.exp (-(3 * π) * x ^ 2) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have h1 := Real.abs_cos_le_one (2 * π * (n : ℝ) * x)
      rw [← sq_abs]
      nlinarith [abs_nonneg (Real.cos (2 * π * (n : ℝ) * x))]
    have hcos_id (x : ℝ) :
        Real.cos (2 * π * (n : ℝ) * x) ^ 2 * Real.exp (-(3 * π) * x ^ 2) =
          (1 / 2 : ℝ) * Real.exp (-(3 * π) * x ^ 2) +
            (1 / 2 : ℝ) * (Real.cos (2 * π * (2 * (n : ℝ)) * x) * Real.exp (-(3 * π) * x ^ 2)) := by
      have hdouble :
          Real.cos (2 * π * (n : ℝ) * x) ^ 2 =
            (1 + Real.cos (2 * π * (2 * (n : ℝ)) * x)) / 2 := by
        have hc := Real.cos_two_mul (2 * π * (n : ℝ) * x)
        have harg : 2 * (2 * π * (n : ℝ) * x) = 2 * π * (2 * (n : ℝ)) * x := by ring
        rw [harg] at hc
        linarith
      rw [hdouble]; ring
    have hint_cos2n :
        Integrable (fun x : ℝ ↦ Real.cos (2 * π * (2 * (n : ℝ)) * x) * Real.exp (-(3 * π) * x ^ 2))
          volume := by
      refine hint_g3.mono'
        (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
          (by fun_prop)).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
    have hcos2n_nonneg :
        0 ≤ ∫ x : ℝ, Real.cos (2 * π * (2 * (n : ℝ)) * x) * Real.exp (-(3 * π) * x ^ 2) := by
      have hb3 : 0 < ((3 * π : ℝ) : ℂ).re := by simp [Real.pi_pos]
      let g3 : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) hb3
      have hg3_apply (x : ℝ) : g3 x = ((Real.exp (-(3 * π) * x ^ 2) : ℝ) : ℂ) := by
        simp only [g3, SchwartzMap.gaussian_apply, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs,
          Complex.ofReal_exp]
        congr 1; push_cast; ring
      have hfg3 :
          𝓕 g3 (2 * (n : ℝ)) =
            (((1 / 3 : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ) *
              Complex.exp (-((π : ℂ) ^ 2 * ((2 * (n : ℝ) : ℝ) : ℂ) ^ 2) / ((3 * π : ℝ) : ℂ))) := by
        have hinv := SchwartzMap.fourierInv_gaussian (V := ℝ) hb3 (-(2 * (n : ℝ)))
        rw [SchwartzMap.fourierInv_apply_eq_fourier_neg, neg_neg, Module.finrank_self] at hinv
        rw [hinv]
        have hdiv : (π : ℂ) / ((3 * π : ℝ) : ℂ) = ((1 / 3 : ℝ) : ℂ) := by
          push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
        have hnsq : ((‖-(2 * (n : ℝ))‖ : ℂ) ^ 2) = ((2 * (n : ℝ) : ℝ) : ℂ) ^ 2 := by
          rw [norm_neg, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
        rw [hdiv, hnsq]
        congr 1
        · norm_num
        · congr 1; ring
      have hchar_eq (v : ℝ) :
          𝐞 (-inner ℝ v (2 * (n : ℝ))) • g3 v =
            Complex.exp (((-(2 * Real.pi * (v * (2 * (n : ℝ)))) : ℝ) : ℂ) * Complex.I) * g3 v := by
        rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
        simp only [RCLike.inner_apply, conj_trivial]
        congr 2; push_cast; ring
      have hint_char :
          Integrable (fun v : ℝ ↦ 𝐞 (-inner ℝ v (2 * (n : ℝ))) • g3 v) volume := by
        simp_rw [hchar_eq]
        refine (g3.integrable (μ := volume)).norm.mono'
          (((Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp
              (continuous_const.mul (continuous_id.mul continuous_const)).neg).mul
              continuous_const)).mul g3.continuous).aestronglyMeasurable)
          (.of_forall fun v ↦ ?_)
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      have hfourier_eq :
          (∫ x : ℝ, Real.cos (2 * π * (2 * (n : ℝ)) * x) * Real.exp (-(3 * π) * x ^ 2)) =
            (𝓕 g3 (2 * (n : ℝ))).re := by
        rw [SchwartzMap.fourier_coe, Real.fourier_eq, ← RCLike.re_eq_complex_re,
          ← integral_re hint_char]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [hchar_eq x, hg3_apply x, Complex.exp_ofReal_mul_I]
        simp only [RCLike.re_eq_complex_re, Complex.mul_re,
          Complex.add_re, Complex.ofReal_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
        have hcos : Real.cos (-(2 * Real.pi * (x * (2 * (n : ℝ))))) =
            Real.cos (2 * π * (2 * (n : ℝ)) * x) := by
          rw [Real.cos_neg]; congr 1; ring
        rw [hcos]
      rw [hfourier_eq, hfg3]
      have hcpow :
          ((1 / 3 : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ) = (((1 / 3 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) :=
        (Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 1 / 3) (1 / 2 : ℝ)).symm
      have hexp_eq :
          Complex.exp (-((π : ℂ) ^ 2 * ((2 * (n : ℝ) : ℝ) : ℂ) ^ 2) / ((3 * π : ℝ) : ℂ)) =
            ((Real.exp (-((π ^ 2 * (2 * (n : ℝ)) ^ 2) / (3 * π))) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]
        congr 1; push_cast; ring
      rw [hcpow, hexp_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
      positivity
    simp_rw [hintegrand]
    calc (1 / 2 : ℝ) * √(1 / 3 : ℝ)
        = (1 / 2 : ℝ) * (∫ x : ℝ, Real.exp (-(3 * π) * x ^ 2)) := by
            rw [integral_gaussian (3 * π)]
            congr 2; field_simp [Real.pi_ne_zero]
      _ ≤ (1 / 2 : ℝ) * (∫ x : ℝ, Real.exp (-(3 * π) * x ^ 2)) +
            (1 / 2 : ℝ) * (∫ x : ℝ, Real.cos (2 * π * (2 * (n : ℝ)) * x) *
              Real.exp (-(3 * π) * x ^ 2)) := by
            linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hcos2n_nonneg]
      _ = ∫ x : ℝ, ((1 / 2 : ℝ) * Real.exp (-(3 * π) * x ^ 2) +
            (1 / 2 : ℝ) * (Real.cos (2 * π * (2 * (n : ℝ)) * x) *
              Real.exp (-(3 * π) * x ^ 2))) := by
            rw [← integral_const_mul, ← integral_const_mul,
              ← integral_add (hint_g3.const_mul _) (hint_cos2n.const_mul _)]
      _ = ∫ x : ℝ, Real.cos (2 * π * (n : ℝ) * x) ^ 2 * Real.exp (-(3 * π) * x ^ 2) := by
            simp_rw [← hcos_id]
      _ ≤ ∫ x : ℝ, |Real.cos (2 * π * (n : ℝ) * x)| * Real.exp (-(3 * π) * x ^ 2) :=
            integral_mono hint_sq hint_abs hcos_sq_le_abs
  have hshift_tendsto {s0 : ℝ} (hs0 : s0 ≠ 0) :
      Tendsto (fun n : ℕ ↦
        ∫ ξ : ℝ, (1 + ξ ^ 2) ^ (-1 : ℝ) * Real.exp (-(2 * π) * (ξ + s0 * (n : ℝ)) ^ 2))
        atTop (𝓝 0) := by
    have hshift (n : ℕ) :
        (∫ ξ : ℝ, (1 + ξ ^ 2) ^ (-1 : ℝ) * Real.exp (-(2 * π) * (ξ + s0 * (n : ℝ)) ^ 2)) =
          ∫ η : ℝ, (1 + (η - s0 * (n : ℝ)) ^ 2) ^ (-1 : ℝ) * Real.exp (-(2 * π) * η ^ 2) := by
      have h := (integral_add_right_eq_self (μ := (volume : Measure ℝ))
        (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-1 : ℝ) * Real.exp (-(2 * π) * (ξ + s0 * (n : ℝ)) ^ 2))
        (-s0 * (n : ℝ))).symm
      convert h using 2
      ext η; congr 2 <;> ring
    simp_rw [hshift]; rw [← integral_zero ℝ ℝ]
    refine tendsto_integral_of_dominated_convergence (fun η : ℝ ↦ Real.exp (-(2 * π) * η ^ 2))
      (fun n ↦ (((continuous_const.add ((continuous_id.sub continuous_const).pow 2)).rpow_const
        fun _ ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne').mul
        (by fun_prop)).aestronglyMeasurable)
      (integrable_exp_neg_mul_sq (by positivity))
      (fun n ↦ .of_forall fun η ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (Real.exp_pos _).le
          (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg (η - s0 * (n : ℝ))])
            (by norm_num)))
      (.of_forall fun η ↦ ?_)
    have habs_s0 : 0 < |s0| := abs_pos.mpr hs0
    have hlim_abs : Tendsto (fun n : ℕ ↦ |η - s0 * (n : ℝ)|) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun B ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ((B + |η|) / |s0|)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hn' : (B + |η|) / |s0| < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
      have hmul : B + |η| < (n : ℝ) * |s0| := (div_lt_iff₀ habs_s0).mp hn'
      have htri : |s0 * (n : ℝ)| ≤ |η - s0 * (n : ℝ)| + |η| := by
        have := abs_add_le (s0 * (n : ℝ) - η) η
        rw [sub_add_cancel, abs_sub_comm] at this
        exact this
      have habs_mul : |s0 * (n : ℝ)| = |s0| * (n : ℝ) := by
        rw [abs_mul, abs_of_nonneg (a := (n : ℝ)) (Nat.cast_nonneg n)]
      rw [habs_mul] at htri
      have hB_lt : B < |η - s0 * (n : ℝ)| := by linarith
      exact hB_lt.le
    have hsq : Tendsto (fun n : ℕ ↦ 1 + (η - s0 * (n : ℝ)) ^ 2) atTop atTop := by
      have hsq' : Tendsto (fun n : ℕ ↦ |η - s0 * (n : ℝ)| ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlim_abs
      simp_rw [sq_abs] at hsq'
      exact tendsto_atTop_add_const_left atTop 1 hsq'
    have hinv : Tendsto (fun n : ℕ ↦ (1 + (η - s0 * (n : ℝ)) ^ 2) ^ (-1 : ℝ)) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp hsq :
        Tendsto (fun n : ℕ ↦ (1 + (η - s0 * (n : ℝ)) ^ 2)⁻¹) atTop (𝓝 0)).congr
        fun _ ↦ (Real.rpow_neg_one _).symm
    have hmul := hinv.mul_const (Real.exp (-(2 * π) * η ^ 2))
    rwa [zero_mul] at hmul
  have hnorm_sq_eq (ψ : 𝓢(ℝ, ℂ)) :
      ‖SchwartzMap.toBesselPotentialSpaceCLM (-1) 2 ψ‖ ^ 2 =
        ∫ ξ : ℝ, (1 + ξ ^ 2) ^ (-1 : ℝ) * ‖𝓕 ψ ξ‖ ^ 2 := by
    rw [SchwartzMap.norm_toBesselPotentialSpaceCLM]
    set f : ℝ → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) / 2) : ℝ) : ℂ) • 𝓕 ψ ξ
    have hf_mem := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier (-1) ψ 2
    have hf_sq : (eLpNorm f 2 volume).toReal ^ 2 = ∫ ξ : ℝ, ‖f ξ‖ ^ 2 := by
      rw [MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top hf_mem,
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat, ← Real.rpow_two,
        ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
      simp only [show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, Real.rpow_one]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp [f]
    rw [hf_sq]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp only [f, norm_smul, Complex.norm_real, mul_pow]
    rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), Real.norm_eq_abs, sq_abs]
    congr 2; norm_num
  have hPos_tendsto :
      Tendsto (fun n : ℕ ↦ ‖SchwartzMap.toBesselPotentialSpaceCLM (-1) 2 (χPos n)‖)
        atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ ↦ ‖SchwartzMap.toBesselPotentialSpaceCLM (-1) 2 (χPos n)‖ ^ 2)
        atTop (𝓝 0) := by
      refine (hshift_tendsto (by norm_num : (-1 : ℝ) ≠ 0)).congr fun n ↦ ?_
      rw [hnorm_sq_eq]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [hfχPos n ξ, Complex.norm_exp]
      have hre : (-(π : ℂ) * ((ξ - (n : ℝ) : ℝ) : ℂ) ^ 2).re = -π * (ξ - (n : ℝ)) ^ 2 := by
        simp [sq, Complex.mul_re]
      rw [hre, ← Real.exp_nat_mul]
      congr 1; congr 1; ring
    exact ((Real.continuous_sqrt.tendsto 0).comp hsq).congr
      (fun n ↦ Real.sqrt_sq (norm_nonneg _)) |>.trans (by rw [Real.sqrt_zero])
  have hNeg_tendsto :
      Tendsto (fun n : ℕ ↦ ‖SchwartzMap.toBesselPotentialSpaceCLM (-1) 2 (χNeg n)‖)
        atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ ↦ ‖SchwartzMap.toBesselPotentialSpaceCLM (-1) 2 (χNeg n)‖ ^ 2)
        atTop (𝓝 0) := by
      refine (hshift_tendsto one_ne_zero).congr fun n ↦ ?_
      rw [hnorm_sq_eq]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [hfχNeg n ξ, Complex.norm_exp]
      have hre : (-(π : ℂ) * ((ξ + (n : ℝ) : ℝ) : ℂ) ^ 2).re = -π * (ξ + (n : ℝ)) ^ 2 := by
        simp [sq, Complex.mul_re]
      rw [hre, ← Real.exp_nat_mul]
      congr 1; congr 1; ring
    exact ((Real.continuous_sqrt.tendsto 0).comp hsq).congr
      (fun n ↦ Real.sqrt_sq (norm_nonneg _)) |>.trans (by rw [Real.sqrt_zero])
  have hχR_bound (n : ℕ) :
      ‖ofEvenRealSchwartz (-1) (χR n) (hχR_even n)‖ ≤
        (1 / 2 : ℝ) * (‖SchwartzMap.toBesselPotentialSpaceCLM (-1) 2 (χPos n)‖ +
          ‖SchwartzMap.toBesselPotentialSpaceCLM (-1) 2 (χNeg n)‖) := by
    rw [← Submodule.norm_coe, coe_ofEvenRealSchwartz, hχR_post]
    dsimp only [χC]
    rw [map_smul, map_add, norm_smul, norm_div, norm_one, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
  have hχR_tendsto :
      Tendsto (fun n : ℕ ↦ ‖ofEvenRealSchwartz (-1) (χR n) (hχR_even n)‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ ↦ norm_nonneg _) hχR_bound
    simpa using (hPos_tendsto.add hNeg_tendsto).const_mul (1 / 2 : ℝ)
  have hrhs_tendsto :
      Tendsto (fun n : ℕ ↦
        C * ‖ofEvenRealSchwartz 1 gR hgR_even‖ * ‖ofEvenRealSchwartz 1 gR hgR_even‖ *
          ‖ofEvenRealSchwartz (-1) (χR n) (hχR_even n)‖) atTop (𝓝 0) := by
    simpa [mul_zero] using hχR_tendsto.const_mul
      (C * ‖ofEvenRealSchwartz 1 gR hgR_even‖ * ‖ofEvenRealSchwartz 1 gR hgR_even‖)
  have hle0 : (1 / 2 : ℝ) * √(1 / 3 : ℝ) ≤ 0 :=
    ge_of_tendsto hrhs_tendsto (.of_forall fun n ↦
      (hLHS_ge n).trans (hC gR gR (χR n) hgR_even hgR_even (hχR_even n)))
  have hpos : 0 < (1 / 2 : ℝ) * √(1 / 3 : ℝ) := by
    have : 0 < √(1 / 3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    positivity
  linarith

end SelbergTesfahunLemma

/-! ### Full-space `H^s(ℝ)` physical Fourier multipliers and Section 3 operator bounds -/

section FullSpaceMultipliers

private theorem full_memLp_ofReal_top {a : ℝ → ℝ} (ha : MemLp a ∞ volume) :
    MemLp (fun ξ : ℝ ↦ (a ξ : ℂ)) ∞ volume :=
  Complex.ofRealCLM.comp_memLp' ha

private def fullL2MulReal {a : ℝ → ℝ} (ha : MemLp a ∞ volume) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.multiplicationOperator ((full_memLp_ofReal_top ha).toLp _)

private theorem coeFn_fullL2MulReal {a : ℝ → ℝ} (ha : MemLp a ∞ volume)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    fullL2MulReal ha f =ᵐ[volume] fun ξ ↦ (a ξ : ℂ) * f ξ := by
  filter_upwards [Lp.multiplicationOperator_ae ((full_memLp_ofReal_top ha).toLp _) f,
    (full_memLp_ofReal_top ha).coeFn_toLp] with ξ h1 h2
  rw [fullL2MulReal, h1, h2, smul_eq_mul]

private theorem norm_fullL2MulReal_le {a : ℝ → ℝ} (ha : MemLp a ∞ volume) :
    ‖fullL2MulReal ha‖ ≤ (eLpNorm a ∞ volume).toReal := by
  refine (Lp.norm_multiplicationOperator_le _).trans ?_
  rw [Lp.norm_def, eLpNorm_congr_ae (full_memLp_ofReal_top ha).coeFn_toLp]
  refine ENNReal.toReal_mono ha.eLpNorm_ne_top ?_
  have hnorm : ∀ᵐ ξ ∂volume, ‖(a ξ : ℂ)‖ = ‖a ξ‖ := .of_forall fun ξ ↦ by simp
  exact (eLpNorm_congr_norm_ae (full_memLp_ofReal_top ha).aestronglyMeasurable
    ha.aestronglyMeasurable hnorm).le

private theorem full_ae_bound_two_pi (r : ℝ) {φ : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ k : ℝ, |φ k| ≤ C * (1 + k ^ 2) ^ (r / 2)) : ∀ᵐ ξ ∂volume,
    |φ (2 * Real.pi * ξ)| ≤ C * (2 * Real.pi) ^ max r 0 * (1 + ξ ^ 2) ^ (r / 2) :=
  .of_forall fun ξ ↦ by
    have h1 : (1 + (2 * Real.pi * ξ) ^ 2) ^ (r / 2) = (physBesselSymbol ξ) ^ r := by
      rw [physBesselSymbol_def, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      exact congrArg₂ Real.rpow (by ring) (by ring)
    calc |φ (2 * Real.pi * ξ)| ≤ C * (physBesselSymbol ξ) ^ r := by
          rw [← h1]; exact hbound (2 * Real.pi * ξ)
      _ ≤ C * ((2 * Real.pi) ^ max r 0 * (1 + ξ ^ 2) ^ (r / 2)) :=
          mul_le_mul_of_nonneg_left (physBesselSymbol_rpow_le r ξ) hC
      _ = C * (2 * Real.pi) ^ max r 0 * (1 + ξ ^ 2) ^ (r / 2) := by ring

/-- Physical-frequency Fourier multiplier `φ(D) : H^s(ℝ) →L[ℂ] H^{s - r}(ℝ)` on the full
complex Bessel-potential space `H^s(ℝ)` for `|φ(k)| ≤ C (1 + k^2)^{r/2}`. -/
def fullPhysMultiplier (s r : ℝ) {φ : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable φ volume)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k : ℝ, |φ k| ≤ C * (1 + k ^ 2) ^ (r / 2)) :
    H^{s}(ℝ) →L[ℂ] H^{s - r}(ℝ) :=
  let hm := memLp_top_besselWeight_mul_two_pi r hmeas hC (.of_forall hbound)
  (((weightedFourierEquiv (s - r)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (fullL2MulReal hm)).comp
    (weightedFourierEquiv s).toContinuousLinearEquiv.toContinuousLinearMap

theorem weightedFourierEquiv_fullPhysMultiplier (s r : ℝ) {φ : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable φ volume)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k : ℝ, |φ k| ≤ C * (1 + k ^ 2) ^ (r / 2))
    (u : H^{s}(ℝ)) :
    𝓕 (fullPhysMultiplier s r hmeas hC hbound u).toLp =ᵐ[volume]
      fun ξ : ℝ ↦ (((1 + ξ ^ 2) ^ (-r / 2) * φ (2 * Real.pi * ξ) : ℝ) : ℂ) *
        𝓕 u.toLp ξ := by
  let hm := memLp_top_besselWeight_mul_two_pi r hmeas hC (.of_forall hbound)
  have h : 𝓕 (fullPhysMultiplier s r hmeas hC hbound u).toLp =
      fullL2MulReal hm (𝓕 u.toLp) := by
    rw [← weightedFourierEquiv_apply, ← weightedFourierEquiv_apply]
    exact (weightedFourierEquiv (s - r)).apply_symm_apply _
  rw [h]; exact coeFn_fullL2MulReal hm (𝓕 u.toLp)

theorem norm_fullPhysMultiplier_le (s r : ℝ) {φ : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable φ volume)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k : ℝ, |φ k| ≤ C * (1 + k ^ 2) ^ (r / 2)) :
    ‖fullPhysMultiplier s r hmeas hC hbound‖ ≤ C * (2 * Real.pi) ^ max r 0 := by
  let hm := memLp_top_besselWeight_mul_two_pi r hmeas hC (.of_forall hbound)
  set C' : ℝ := C * (2 * Real.pi) ^ max r 0
  have hC' : 0 ≤ C' := mul_nonneg hC (Real.rpow_nonneg (by positivity) _)
  refine ContinuousLinearMap.opNorm_le_bound _ hC' fun u ↦ ?_
  have hnorm : ‖fullPhysMultiplier s r hmeas hC hbound u‖ =
      ‖fullL2MulReal hm (weightedFourierEquiv s u)‖ := by
    rw [← (weightedFourierEquiv (s - r)).norm_map]
    exact congrArg norm ((weightedFourierEquiv (s - r)).apply_symm_apply _)
  have hle : eLpNorm (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-r / 2) * φ (2 * Real.pi * ξ)) ∞ volume ≤
      ENNReal.ofReal C' := by
    rw [eLpNorm_exponent_top hm.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound ((full_ae_bound_two_pi r hC hbound).mono fun ξ hξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 + ξ ^ 2) ^ (-r / 2))]
    calc (1 + ξ ^ 2) ^ (-r / 2) * |φ (2 * Real.pi * ξ)|
        ≤ (1 + ξ ^ 2) ^ (-r / 2) * (C' * (1 + ξ ^ 2) ^ (r / 2)) :=
          mul_le_mul_of_nonneg_left hξ (by positivity)
      _ = C' * ((1 + ξ ^ 2) ^ (-r / 2) * (1 + ξ ^ 2) ^ (r / 2)) := by ring
      _ = C' := by
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ξ ^ 2),
            show -r / 2 + r / 2 = 0 by ring, Real.rpow_zero, mul_one]
  rw [hnorm]
  calc ‖fullL2MulReal hm (weightedFourierEquiv s u)‖
      ≤ ‖fullL2MulReal hm‖ * ‖weightedFourierEquiv s u‖ := (fullL2MulReal hm).le_opNorm _
    _ ≤ (eLpNorm (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-r / 2) * φ (2 * Real.pi * ξ)) ∞ volume).toReal *
          ‖u‖ := by
        rw [(weightedFourierEquiv s).norm_map]
        exact mul_le_mul_of_nonneg_right (norm_fullL2MulReal_le hm) (norm_nonneg u)
    _ ≤ C' * ‖u‖ :=
        mul_le_mul_of_nonneg_right
          ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hC'))
          (norm_nonneg u)

/-- Isometric identification `H^{s₁}(ℝ) ≃ₗᵢ[ℂ] H^{s₂}(ℝ)` for equal orders `s₁ = s₂`. -/
def fullBesselCopy {s₁ s₂ : ℝ} (_h : s₁ = s₂) : H^{s₁}(ℝ) ≃ₗᵢ[ℂ] H^{s₂}(ℝ) :=
  (weightedFourierEquiv s₁).trans (weightedFourierEquiv s₂).symm

theorem weightedFourierEquiv_fullBesselCopy {s₁ s₂ : ℝ} (h : s₁ = s₂) (u : H^{s₁}(ℝ)) :
    weightedFourierEquiv s₂ (fullBesselCopy h u) = weightedFourierEquiv s₁ u :=
  (weightedFourierEquiv s₂).apply_symm_apply _

@[simp]
theorem fourier_toLp_fullBesselCopy {s₁ s₂ : ℝ} (h : s₁ = s₂) (u : H^{s₁}(ℝ)) :
    𝓕 (fullBesselCopy h u).toLp = 𝓕 u.toLp := by
  rw [← weightedFourierEquiv_apply, ← weightedFourierEquiv_apply]
  exact weightedFourierEquiv_fullBesselCopy h u

/-- Bounded physical-frequency Fourier multiplier `φ(D) : H^s(ℝ) →L[ℂ] H^s(ℝ)` on the full
complex Bessel-potential space `H^s(ℝ)` for `|φ(k)| ≤ C`. -/
def fullPhysMultOp (s : ℝ) {φ : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable φ volume)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k : ℝ, |φ k| ≤ C) :
    H^{s}(ℝ) →L[ℂ] H^{s}(ℝ) :=
  (fullBesselCopy (sub_zero s)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (fullPhysMultiplier s 0 hmeas hC (fun k ↦ by simpa using hbound k))

theorem weightedFourierEquiv_fullPhysMultOp (s : ℝ) {φ : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable φ volume)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k : ℝ, |φ k| ≤ C) (u : H^{s}(ℝ)) :
    𝓕 (fullPhysMultOp s hmeas hC hbound u).toLp =ᵐ[volume]
      fun ξ : ℝ ↦ ((φ (2 * Real.pi * ξ) : ℝ) : ℂ) * 𝓕 u.toLp ξ := by
  have hcopy : 𝓕 (fullPhysMultOp s hmeas hC hbound u).toLp =
      𝓕 (fullPhysMultiplier s 0 hmeas hC (fun k ↦ by simpa using hbound k) u).toLp := by
    rw [← weightedFourierEquiv_apply, ← weightedFourierEquiv_apply]
    exact weightedFourierEquiv_fullBesselCopy (sub_zero s) _
  rw [hcopy]
  filter_upwards [weightedFourierEquiv_fullPhysMultiplier s 0 hmeas hC
    (fun k ↦ by simpa using hbound k) u] with ξ hξ
  simpa using hξ

theorem norm_fullPhysMultOp_le (s : ℝ) {φ : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable φ volume)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k : ℝ, |φ k| ≤ C) :
    ‖fullPhysMultOp s hmeas hC hbound‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u ↦ ?_
  change ‖fullBesselCopy (sub_zero s)
    (fullPhysMultiplier s 0 hmeas hC (fun k ↦ by simpa using hbound k) u)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  have hle := norm_fullPhysMultiplier_le s 0 hmeas hC (fun k ↦ by simpa using hbound k)
  simp only [max_self, Real.rpow_zero, mul_one] at hle
  exact (fullPhysMultiplier s 0 hmeas hC _).le_of_opNorm_le hle u

theorem opNorm_le_of_fullWeightedFourier_mul (s : ℝ)
    (T : H^{s}(ℝ) →L[ℂ] H^{s}(ℝ)) {ψ : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable ψ volume)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ k : ℝ, |ψ k| ≤ B)
    (hT : ∀ u : H^{s}(ℝ), 𝓕 (T u).toLp =ᵐ[volume]
      fun ξ : ℝ ↦ ((ψ (2 * Real.pi * ξ) : ℝ) : ℂ) * 𝓕 u.toLp ξ) : ‖T‖ ≤ B := by
  have hEq : T = fullPhysMultOp s hmeas hB hbound := by
    ext1 u; apply (weightedFourierEquiv s).injective; refine Lp.ext ?_
    filter_upwards [hT u, weightedFourierEquiv_fullPhysMultOp s hmeas hB hbound u] with ξ h1 h2
    simp only [weightedFourierEquiv_apply] at h1 h2 ⊢; rw [h1, h2]
  rw [hEq]; exact norm_fullPhysMultOp_le s hmeas hB hbound

private lemma physBesselSymbol_rpow_aestronglyMeasurable (r : ℝ) :
    AEStronglyMeasurable (fun k : ℝ ↦ (1 + k ^ 2) ^ (r / 2)) volume :=
  ((continuous_const.add (continuous_id.pow 2)).rpow_const fun ξ ↦
    Or.inl (by positivity : (0 : ℝ) < 1 + ξ ^ 2).ne').aestronglyMeasurable

private lemma physBesselSymbol_rpow_bound (r k : ℝ) :
    |(1 + k ^ 2) ^ (r / 2)| ≤ 1 * (1 + k ^ 2) ^ (r / 2) := by
  rw [one_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 + k ^ 2) ^ (r / 2))]

/-- Norm bound `‖J_{\mathrm{phys}}^r‖ ≤ (2π)^{\max(r, 0)}` on full `H^s(ℝ)`. -/
theorem norm_physBesselFullEquiv_le (s r : ℝ) :
    ‖(physBesselFullEquiv s r : H^{s}(ℝ) →L[ℂ] H^{s - r}(ℝ))‖ ≤ (2 * Real.pi) ^ max r 0 := by
  have hEq : (physBesselFullEquiv s r : H^{s}(ℝ) →L[ℂ] H^{s - r}(ℝ)) =
      fullPhysMultiplier s r (physBesselSymbol_rpow_aestronglyMeasurable r)
        zero_le_one (physBesselSymbol_rpow_bound r) := by
    ext1 u; apply (weightedFourierEquiv (s - r)).injective; refine Lp.ext ?_
    filter_upwards [weightedFourierEquiv_physBesselFullEquiv s r u,
      weightedFourierEquiv_fullPhysMultiplier s r
        (physBesselSymbol_rpow_aestronglyMeasurable r)
        zero_le_one (physBesselSymbol_rpow_bound r) u] with ξ h1 h2
    rw [weightedFourierEquiv_apply, weightedFourierEquiv_apply]
    dsimp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rw [h1, h2]
    congr 1; congr 1; congr 1
    rw [physBesselSymbol_def, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    exact congrArg₂ Real.rpow (by ring) (by ring)
  rw [hEq]
  simpa using norm_fullPhysMultiplier_le s r (physBesselSymbol_rpow_aestronglyMeasurable r)
    zero_le_one (physBesselSymbol_rpow_bound r)

/-- Norm bound `‖J_{\mathrm{phys}}^{-r}‖ ≤ (2π)^{\max(-r, 0)}` on full `H^{s - r}(ℝ)`. -/
theorem norm_physBesselFullEquiv_symm_le (s r : ℝ) :
    ‖((physBesselFullEquiv s r).symm : H^{s - r}(ℝ) →L[ℂ] H^{s}(ℝ))‖ ≤
      (2 * Real.pi) ^ max (-r) 0 := by
  let cpy :=
    (fullBesselCopy (by ring : (s - r) - (-r) = s)).toContinuousLinearEquiv.toContinuousLinearMap
  have hsymm :
      ((physBesselFullEquiv s r).symm : H^{s - r}(ℝ) →L[ℂ] H^{s}(ℝ)) =
        cpy.comp (physBesselFullEquiv (s - r) (-r) : H^{s - r}(ℝ) →L[ℂ] H^{(s - r) - (-r)}(ℝ)) := by
    ext1 u; apply (weightedFourierEquiv s).injective; refine Lp.ext ?_
    have hinv : weightedFourierEquiv (s - r)
        (physBesselFullEquiv s r ((physBesselFullEquiv s r).symm u)) =
        weightedFourierEquiv (s - r) u :=
      congrArg (weightedFourierEquiv (s - r)) ((physBesselFullEquiv s r).apply_symm_apply u)
    filter_upwards [weightedFourierEquiv_physBesselFullEquiv s r ((physBesselFullEquiv s r).symm u),
      weightedFourierEquiv_physBesselFullEquiv (s - r) (-r) u,
      Filter.EventuallyEq.of_eq
        (congrArg (fun g : Lp ℂ 2 (volume : Measure ℝ) ↦ (g : ℝ → ℂ)) hinv)] with ξ h1 h2 hζ
    have hcopy : 𝓕 (cpy (physBesselFullEquiv (s - r) (-r) u)).toLp =
        𝓕 (physBesselFullEquiv (s - r) (-r) u).toLp := by
      rw [← weightedFourierEquiv_apply, ← weightedFourierEquiv_apply]
      exact weightedFourierEquiv_fullBesselCopy (by ring : (s - r) - (-r) = s) _
    have hcopy_apply : 𝓕 (cpy (physBesselFullEquiv (s - r) (-r) u)).toLp ξ =
        𝓕 (physBesselFullEquiv (s - r) (-r) u).toLp ξ :=
      congrFun (congrArg (fun g : Lp ℂ 2 (volume : Measure ℝ) ↦ (g : ℝ → ℂ)) hcopy) ξ
    rw [weightedFourierEquiv_apply, weightedFourierEquiv_apply]
    dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    change 𝓕 ((physBesselFullEquiv s r).symm u).toLp ξ =
      𝓕 (cpy (physBesselFullEquiv (s - r) (-r) u)).toLp ξ
    rw [hcopy_apply, h2]
    rw [weightedFourierEquiv_apply, weightedFourierEquiv_apply] at hζ
    have h1' : (1 + ξ ^ 2) ^ (-r / 2) * (1 + ξ ^ 2) ^ (- -r / 2) = 1 := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ξ ^ 2),
        show -r / 2 + - -r / 2 = 0 by ring, Real.rpow_zero]
    have h2' : (physBesselSymbol ξ) ^ r * (physBesselSymbol ξ) ^ (-r) = 1 := by
      rw [← Real.rpow_add (physBesselSymbol_pos ξ), add_neg_cancel, Real.rpow_zero]
    have hprod : (((1 + ξ ^ 2) ^ (- -r / 2) * (physBesselSymbol ξ) ^ (-r) : ℝ) : ℂ) *
        (((1 + ξ ^ 2) ^ (-r / 2) * (physBesselSymbol ξ) ^ r : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]
      exact_mod_cast (show (1 + ξ ^ 2) ^ (- -r / 2) * (physBesselSymbol ξ) ^ (-r) *
        ((1 + ξ ^ 2) ^ (-r / 2) * (physBesselSymbol ξ) ^ r) = 1 by
        linear_combination ((physBesselSymbol ξ) ^ (-r) * (physBesselSymbol ξ) ^ r) * h1' + h2')
    calc 𝓕 ((physBesselFullEquiv s r).symm u).toLp ξ
        = 1 * 𝓕 ((physBesselFullEquiv s r).symm u).toLp ξ := (one_mul _).symm
      _ = (((1 + ξ ^ 2) ^ (- -r / 2) * (physBesselSymbol ξ) ^ (-r) : ℝ) : ℂ) *
            ((((1 + ξ ^ 2) ^ (-r / 2) * (physBesselSymbol ξ) ^ r : ℝ) : ℂ) *
              𝓕 ((physBesselFullEquiv s r).symm u).toLp ξ) := by rw [← hprod, mul_assoc]
      _ = (((1 + ξ ^ 2) ^ (- -r / 2) * (physBesselSymbol ξ) ^ (-r) : ℝ) : ℂ) * 𝓕 u.toLp ξ := by
            rw [← h1, hζ]
  rw [hsymm]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg (by positivity) _) fun u ↦ ?_
  dsimp only [cpy]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map]
  exact (physBesselFullEquiv (s - r) (-r) :
    H^{s - r}(ℝ) →L[ℂ] H^{(s - r) - (-r)}(ℝ)).le_of_opNorm_le
      (norm_physBesselFullEquiv_le (s - r) (-r)) u

/-- **Corollary 1 (`\label{Selberg_Tesfahun_corollary_1}` on full `H^s(ℝ)`)**:
for `1 ≤ s` and `f ∈ H^s(ℝ)`, `A_f = J_{\mathrm{phys}}^{-2} (f · J_{\mathrm{phys}}^2 ·)` is a
bounded `ℂ`-linear operator on `H^s(ℝ)` with `‖A_f‖ ≤ (2π)^2 K_{s, s - 2, 2 - s} ‖f‖_{H^s}`. -/
def physBesselFullConjMul {s : ℝ} (hs : 1 ≤ s) (f : H^{s}(ℝ)) : H^{s}(ℝ) →L[ℂ] H^{s}(ℝ) :=
  (physBesselFullEquiv s 2).symm.toContinuousLinearMap.comp
    ((selbergTesfahunMul (a := s) (b := s - 2) (r := s - 2)
      (by linarith) le_rfl (by linarith) (by linarith) f).comp
      (physBesselFullEquiv s 2).toContinuousLinearMap)

theorem norm_physBesselFullConjMul_le {s : ℝ} (hs : 1 ≤ s) (f : H^{s}(ℝ)) :
    ‖physBesselFullConjMul hs f‖ ≤
      (2 * Real.pi) ^ (2 : ℝ) * selbergTesfahunConst s (s - 2) (2 - s) * ‖f‖ := by
  have hinv :
      ‖((physBesselFullEquiv s 2).symm : H^{s - 2}(ℝ) →L[ℂ] H^{s}(ℝ))‖ ≤ 1 := by
    have h := norm_physBesselFullEquiv_symm_le s 2
    rwa [show max (-(2 : ℝ)) 0 = 0 by norm_num, Real.rpow_zero] at h
  have hfwd :
      ‖(physBesselFullEquiv s 2 : H^{s}(ℝ) →L[ℂ] H^{s - 2}(ℝ))‖ ≤ (2 * Real.pi) ^ (2 : ℝ) := by
    have h := norm_physBesselFullEquiv_le s 2
    rwa [show max (2 : ℝ) 0 = 2 by norm_num] at h
  have hmul :
      ‖selbergTesfahunMul (a := s) (b := s - 2) (r := s - 2)
        (by linarith) le_rfl (by linarith) (by linarith) f‖ ≤
        selbergTesfahunConst s (s - 2) (2 - s) * ‖f‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (selbergTesfahunConst_nonneg _ _ _) (norm_nonneg f)) fun u ↦ ?_
    simpa only [show -(s - 2) = 2 - s by ring] using
      norm_selbergTesfahunMul_le (by linarith : s - 2 ≤ s) le_rfl
        (by linarith : 0 ≤ s + (s - 2))
        (by linarith : (1 / 2 : ℝ) < s + (s - 2) - (s - 2)) f u
  have h1 := ContinuousLinearMap.opNorm_comp_le
    ((physBesselFullEquiv s 2).symm.toContinuousLinearMap)
    ((selbergTesfahunMul (a := s) (b := s - 2) (r := s - 2)
      (by linarith) le_rfl (by linarith) (by linarith) f).comp
      (physBesselFullEquiv s 2).toContinuousLinearMap)
  have h2 := ContinuousLinearMap.opNorm_comp_le
    (selbergTesfahunMul (a := s) (b := s - 2) (r := s - 2)
      (by linarith) le_rfl (by linarith) (by linarith) f)
    (physBesselFullEquiv s 2).toContinuousLinearMap
  calc ‖physBesselFullConjMul hs f‖
      ≤ 1 * (selbergTesfahunConst s (s - 2) (2 - s) * ‖f‖ * (2 * Real.pi) ^ (2 : ℝ)) := by
          refine h1.trans ?_
          have h2' := h2.trans (mul_le_mul hmul hfwd (norm_nonneg _)
            (mul_nonneg (selbergTesfahunConst_nonneg _ _ _) (norm_nonneg f)))
          exact mul_le_mul hinv h2' (norm_nonneg _) zero_le_one
    _ = (2 * Real.pi) ^ (2 : ℝ) * selbergTesfahunConst s (s - 2) (2 - s) * ‖f‖ := by ring

section FullSpaceQuadruple

variable {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}

private theorem abs_G_rescale_le_bessel_full (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ)
    {C_GH : ℝ} (hC : 0 ≤ C_GH)
    (hGH : ∀ k, |G k| ≤ C_GH * (1 + k ^ 2) ^ (-sₕ / 2) ∧ |H k| ≤ C_GH * (1 + k ^ 2) ^ (sₕ / 2))
    {ε : ℝ} (hε0 : ε ≠ 0) (hε1 : |ε| ≤ 1) (k : ℝ) :
    |rescaleSymbol G ε k| ≤ (C_GH * |ε| ^ (-sₕ)) * (1 + k ^ 2) ^ (-sₕ / 2) := by
  have habs : 0 < |ε| := abs_pos.mpr hε0
  have hrpow : (Real.sqrt (1 + k ^ 2) / Real.sqrt (1 + (ε * k) ^ 2)) ^ sₕ ≤ (1 / |ε|) ^ sₕ :=
    Real.rpow_le_rpow (by positivity) (bessel_div_scale_le_inv_abs hε0 hε1 k) hA.sh_nonneg
  have hrew : (1 + (ε * k) ^ 2) ^ (-sₕ / 2) =
      (Real.sqrt (1 + k ^ 2) / Real.sqrt (1 + (ε * k) ^ 2)) ^ sₕ * (1 + k ^ 2) ^ (-sₕ / 2) := by
    rw [Real.div_rpow (by positivity) (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    have h1 : (1 + (ε * k) ^ 2) ^ (-sₕ / 2) = ((1 + (ε * k) ^ 2) ^ (sₕ / 2))⁻¹ := by
      rw [show -sₕ / 2 = -(sₕ / 2) by ring, Real.rpow_neg (by positivity)]
    have h2 : (1 + k ^ 2) ^ (-sₕ / 2) = ((1 + k ^ 2) ^ (sₕ / 2))⁻¹ := by
      rw [show -sₕ / 2 = -(sₕ / 2) by ring, Real.rpow_neg (by positivity)]
    have hhalf1 : (1 / 2 : ℝ) * sₕ = sₕ / 2 := by ring
    rw [h1, h2, hhalf1]
    field_simp
  rw [rescaleSymbol_def]
  calc |G (ε * k)| ≤ C_GH * (1 + (ε * k) ^ 2) ^ (-sₕ / 2) := (hGH (ε * k)).1
    _ = C_GH * ((Real.sqrt (1 + k ^ 2) / Real.sqrt (1 + (ε * k) ^ 2)) ^ sₕ *
          (1 + k ^ 2) ^ (-sₕ / 2)) := by rw [hrew]
    _ ≤ C_GH * ((1 / |ε|) ^ sₕ * (1 + k ^ 2) ^ (-sₕ / 2)) := by gcongr
    _ = (C_GH * |ε| ^ (-sₕ)) * (1 + k ^ 2) ^ (-sₕ / 2) := by
        rw [one_div, Real.inv_rpow habs.le, ← Real.rpow_neg habs.le]; ring

private theorem abs_H_rescale_le_bessel_full (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ)
    {C_GH : ℝ} (hC : 0 ≤ C_GH)
    (hGH : ∀ k, |G k| ≤ C_GH * (1 + k ^ 2) ^ (-sₕ / 2) ∧ |H k| ≤ C_GH * (1 + k ^ 2) ^ (sₕ / 2))
    {ε : ℝ} (hε1 : |ε| ≤ 1) (k : ℝ) :
    |rescaleSymbol H ε k| ≤ C_GH * (1 + k ^ 2) ^ (sₕ / 2) := by
  have hrpow : (Real.sqrt (1 + (ε * k) ^ 2) / Real.sqrt (1 + k ^ 2)) ^ sₕ ≤ 1 ^ sₕ :=
    Real.rpow_le_rpow (by positivity) (bessel_scale_div_le_one hε1 k) hA.sh_nonneg
  have hrew : (1 + (ε * k) ^ 2) ^ (sₕ / 2) =
      (Real.sqrt (1 + (ε * k) ^ 2) / Real.sqrt (1 + k ^ 2)) ^ sₕ * (1 + k ^ 2) ^ (sₕ / 2) := by
    rw [Real.div_rpow (by positivity) (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    have hhalf : (1 / 2 : ℝ) * sₕ = sₕ / 2 := by ring
    rw [hhalf, div_mul_cancel₀ _ (by positivity : (1 + k ^ 2) ^ (sₕ / 2) ≠ 0)]
  rw [rescaleSymbol_def]
  calc |H (ε * k)| ≤ C_GH * (1 + (ε * k) ^ 2) ^ (sₕ / 2) := (hGH (ε * k)).2
    _ = C_GH * ((Real.sqrt (1 + (ε * k) ^ 2) / Real.sqrt (1 + k ^ 2)) ^ sₕ *
          (1 + k ^ 2) ^ (sₕ / 2)) := by rw [hrew]
    _ ≤ C_GH * (1 ^ sₕ * (1 + k ^ 2) ^ (sₕ / 2)) := by gcongr
    _ = C_GH * (1 + k ^ 2) ^ (sₕ / 2) := by rw [Real.one_rpow, one_mul]

/-- Rescaled order-`(-sₕ)` multiplier `G_ε(D) : H^{s - sₕ}(ℝ) →L[ℂ] H^s(ℝ)` on full `H^s(ℝ)`. -/
def fullOpGEps (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ)
    {ε : ℝ} (hε0 : ε ≠ 0) (hε1 : |ε| ≤ 1) : H^{s - sₕ}(ℝ) →L[ℂ] H^{s}(ℝ) :=
  (fullBesselCopy
      (by ring : (s - sₕ) - (-sₕ) = s)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (fullPhysMultiplier (s - sₕ) (-sₕ)
      (continuous_rescaleSymbol hA.differentiable_G.continuous ε).aestronglyMeasurable
      (mul_nonneg hA.exists_smoothing_bound_GH.choose_spec.1 (Real.rpow_nonneg (abs_nonneg ε) _))
      (abs_G_rescale_le_bessel_full hA hA.exists_smoothing_bound_GH.choose_spec.1
        hA.exists_smoothing_bound_GH.choose_spec.2 hε0 hε1))

/-- Rescaled order-`sₕ` multiplier `H_ε(D) : H^s(ℝ) →L[ℂ] H^{s - sₕ}(ℝ)` on full `H^s(ℝ)`. -/
def fullOpHEps (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ)
    {ε : ℝ} (hε1 : |ε| ≤ 1) : H^{s}(ℝ) →L[ℂ] H^{s - sₕ}(ℝ) :=
  fullPhysMultiplier s sₕ
    (continuous_rescaleSymbol hA.differentiable_H.continuous ε).aestronglyMeasurable
    hA.exists_smoothing_bound_GH.choose_spec.1
    (abs_H_rescale_le_bessel_full hA hA.exists_smoothing_bound_GH.choose_spec.1
      hA.exists_smoothing_bound_GH.choose_spec.2 hε1)

/-- Full-space rescaled bilinear operator `(v, w) ↦ G_ε(v · H_ε w)` on `H^s(ℝ)`. -/
def fullBilinearGHEps (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ}
    (hs : (1 / 2 : ℝ) < s) (hs_sh : sₕ / 2 ≤ s) {ε : ℝ} (hε0 : ε ≠ 0) (hε1 : |ε| ≤ 1) :
    H^{s}(ℝ) →L[ℂ] H^{s}(ℝ) →L[ℂ] H^{s}(ℝ) :=
  let Mmul := selbergTesfahunMul (by linarith [hA.sh_nonneg] : s - sₕ ≤ s) le_rfl
    (by linarith : 0 ≤ s + (s - sₕ)) (by linarith : (1 / 2 : ℝ) < s + (s - sₕ) - (s - sₕ))
  let post := (ContinuousLinearMap.compL ℂ H^{s}(ℝ) H^{s - sₕ}(ℝ) H^{s}(ℝ)
      (fullOpGEps hA s hε0 hε1)).comp
      ((ContinuousLinearMap.compL ℂ H^{s}(ℝ) H^{s - sₕ}(ℝ) H^{s - sₕ}(ℝ)).flip
        (fullOpHEps hA s hε1))
  post.comp Mmul

@[simp]
theorem fullBilinearGHEps_apply (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ}
    (hs : (1 / 2 : ℝ) < s) (hs_sh : sₕ / 2 ≤ s)
    {ε : ℝ} (hε0 : ε ≠ 0) (hε1 : |ε| ≤ 1) (v w : H^{s}(ℝ)) :
    fullBilinearGHEps hA hs hs_sh hε0 hε1 v w =
      fullOpGEps hA s hε0 hε1 (selbergTesfahunMul (by linarith [hA.sh_nonneg] : s - sₕ ≤ s) le_rfl
        (by linarith : 0 ≤ s + (s - sₕ)) (by linarith : (1 / 2 : ℝ) < s + (s - sₕ) - (s - sₕ))
        v (fullOpHEps hA s hε1 w)) := by rfl

/-- **Corollary 2 (`\label{Selberg_Tesfahun_corollary_2}` on full `H^s(ℝ)`)**:
for `s > 1 / 2`, `s ≥ sₕ / 2`, and `0 < |ε| ≤ 1`,
`‖G_ε(v · H_ε w)‖_{H^s} ≤ C |ε|^{-sₕ} ‖v‖_{H^s} ‖w‖_{H^s}` for all `v, w ∈ H^s(ℝ)`. -/
theorem exists_norm_fullBilinearGHEps_le (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ}
    (hs : (1 / 2 : ℝ) < s) (hs_sh : sₕ / 2 ≤ s) :
    ∃ C ≥ 0, ∀ ε : ℝ, (hε0 : ε ≠ 0) → (hε1 : |ε| ≤ 1) → ∀ v w : H^{s}(ℝ),
      ‖fullBilinearGHEps hA hs hs_sh hε0 hε1 v w‖ ≤ C * |ε| ^ (-sₕ) * ‖v‖ * ‖w‖ := by
  set C_GH := hA.exists_smoothing_bound_GH.choose
  have hC_GH : 0 ≤ C_GH := hA.exists_smoothing_bound_GH.choose_spec.1
  set C_G : ℝ := C_GH * (2 * Real.pi) ^ max (-sₕ) 0
  set C_H : ℝ := C_GH * (2 * Real.pi) ^ max sₕ 0
  set K : ℝ := selbergTesfahunConst s (s - sₕ) (-(s - sₕ))
  have hC_G : 0 ≤ C_G := mul_nonneg hC_GH (Real.rpow_nonneg (by positivity) _)
  have hC_H : 0 ≤ C_H := mul_nonneg hC_GH (Real.rpow_nonneg (by positivity) _)
  have hK : 0 ≤ K := selbergTesfahunConst_nonneg _ _ _
  refine ⟨C_G * K * C_H, by positivity, fun ε hε0 hε1 v w ↦ ?_⟩
  rw [fullBilinearGHEps_apply]
  have hG_op : ‖fullOpGEps hA s hε0 hε1‖ ≤ C_G * |ε| ^ (-sₕ) := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hC_G (Real.rpow_nonneg (abs_nonneg ε) _)) fun z ↦ ?_
    dsimp only [fullOpGEps]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map]
    have hle := norm_fullPhysMultiplier_le (s - sₕ) (-sₕ)
      (continuous_rescaleSymbol hA.differentiable_G.continuous ε).aestronglyMeasurable
      (mul_nonneg hC_GH (Real.rpow_nonneg (abs_nonneg ε) _))
      (abs_G_rescale_le_bessel_full hA hC_GH hA.exists_smoothing_bound_GH.choose_spec.2 hε0 hε1)
    calc ‖fullPhysMultiplier (s - sₕ) (-sₕ) _ _ _ z‖
        ≤ C_GH * |ε| ^ (-sₕ) * (2 * Real.pi) ^ max (-sₕ) 0 * ‖z‖ :=
            (fullPhysMultiplier (s - sₕ) (-sₕ) _ _ _).le_of_opNorm_le hle z
      _ = C_G * |ε| ^ (-sₕ) * ‖z‖ := by dsimp [C_G]; ring
  have hH_op : ‖fullOpHEps hA s hε1‖ ≤ C_H :=
    norm_fullPhysMultiplier_le s sₕ
      (continuous_rescaleSymbol hA.differentiable_H.continuous ε).aestronglyMeasurable
      hC_GH (abs_H_rescale_le_bessel_full hA hC_GH hA.exists_smoothing_bound_GH.choose_spec.2 hε1)
  have h1 := (fullOpGEps hA s hε0 hε1).le_of_opNorm_le hG_op
    (selbergTesfahunMul (by linarith [hA.sh_nonneg] : s - sₕ ≤ s) le_rfl
      (by linarith : 0 ≤ s + (s - sₕ)) (by linarith : (1 / 2 : ℝ) < s + (s - sₕ) - (s - sₕ))
      v (fullOpHEps hA s hε1 w))
  have h2 := norm_selbergTesfahunMul_le (by linarith [hA.sh_nonneg] : s - sₕ ≤ s) le_rfl
    (by linarith : 0 ≤ s + (s - sₕ)) (by linarith : (1 / 2 : ℝ) < s + (s - sₕ) - (s - sₕ))
    v (fullOpHEps hA s hε1 w)
  have h3 := (fullOpHEps hA s hε1).le_of_opNorm_le hH_op w
  calc ‖fullOpGEps hA s hε0 hε1 (selbergTesfahunMul _ _ _ _ v (fullOpHEps hA s hε1 w))‖
      ≤ (C_G * |ε| ^ (-sₕ)) * ‖selbergTesfahunMul _ _ _ _ v (fullOpHEps hA s hε1 w)‖ := h1
    _ ≤ (C_G * |ε| ^ (-sₕ)) * (K * ‖v‖ * ‖fullOpHEps hA s hε1 w‖) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hC_G (Real.rpow_nonneg (abs_nonneg ε) _))
    _ ≤ (C_G * |ε| ^ (-sₕ)) * (K * ‖v‖ * (C_H * ‖w‖)) := by gcongr
    _ = (C_G * K * C_H) * |ε| ^ (-sₕ) * ‖v‖ * ‖w‖ := by ring

end FullSpaceQuadruple

/-! ### Full-space `H^s(ℝ)` Lemma 2 (`\label{main_lemma}`), Corollary 3, and Eq. `(3.3)` -/

section FullSpaceLemma2

private theorem continuous_inv_one_add_sq_full : Continuous (fun k : ℝ ↦ (1 + k ^ 2)⁻¹) :=
  (continuous_const.add (continuous_id.pow 2)).inv₀
    (fun k ↦ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg k)).ne')

private theorem fourier_toLp_inclusion_full {r s : ℝ} (h : r ≤ s) (u : H^{s}(ℝ)) :
    𝓕 (inclusion h u).toLp =ᵐ[volume]
      fun ξ : ℝ ↦ (((1 + ξ ^ 2) ^ ((r - s) / 2) : ℝ) : ℂ) * 𝓕 u.toLp ξ := by
  set w : ℝ → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2) : ℝ) : ℂ)
  have hw : w.HasTemperateGrowth := by fun_prop
  have hw_le (ξ : ℝ) : ‖w ξ‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖ξ‖])
      (div_nonpos_of_nonpos_of_nonneg (by linarith) zero_le_two)
  have hmem : MemLp (fun ξ ↦ w ξ • 𝓕 u.toLp ξ) 2 (volume : Measure ℝ) :=
    (Lp.memLp (𝓕 u.toLp)).of_le ((hw.1.continuous.aestronglyMeasurable).smul
      (Lp.aestronglyMeasurable (𝓕 u.toLp))) (.of_forall fun ξ ↦ by
        rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (hw_le ξ))
  have hG : 𝓕 (inclusion h u).toLp = hmem.toLp := by
    refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure ℝ)) (p := 2)) ?_
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
    rw [← Lp.fourier_toTemperedDistribution_eq, ← (inclusion h u).bessel_toDistr_eq_toLp,
      toDistr_inclusion, fourier_besselPotential_eq_smulLeftCLM_fourier_apply]
    have hweight : (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)) =
        (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) * w := by
      ext ξ; simp only [w, Pi.mul_apply, ← Complex.ofReal_mul,
        ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2)]
      congr 2; ring
    have hG₀ : TemperedDistribution.smulLeftCLM ℂ
        (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕 u.toDistr) =
        ((𝓕 u.toLp : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) := by
      rw [← fourier_besselPotential_eq_smulLeftCLM_fourier_apply, u.bessel_toDistr_eq_toLp,
        Lp.fourier_toTemperedDistribution_eq]
    rw [hweight, ← TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
      (g₁ := fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (by fun_prop) hw, hG₀]
    ext φ
    rw [Lp.smulLeftCLM_toTemperedDistribution_apply hw, Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hmem.coeFn_toLp.mono fun ξ hξ ↦ by simp only [hξ])
  rw [hG]; filter_upwards [hmem.coeFn_toLp] with ξ hξ
  rw [hξ]; simp only [w, Real.norm_eq_abs, sq_abs, smul_eq_mul]

private theorem wf_physBesselFull_symm_two (s : ℝ) (z : H^{s - 2}(ℝ)) :
    𝓕 ((physBesselFullEquiv s 2).symm z).toLp =ᵐ[volume] fun ξ : ℝ ↦
      (((1 + ξ ^ 2) ^ (- -(2 : ℝ) / 2) * (physBesselSymbol ξ) ^ (-(2 : ℝ)) : ℝ) : ℂ) *
        𝓕 z.toLp ξ := by
  have hsymm :
      (physBesselFullEquiv s 2).symm z =
        fullBesselCopy (by ring : (s - 2) - (-2) = s) (physBesselFullEquiv (s - 2) (-2) z) := by
    apply (physBesselFullEquiv s 2).injective; apply (weightedFourierEquiv (s - 2)).injective
    rw [(physBesselFullEquiv s 2).apply_symm_apply z]
    refine Lp.ext ?_
    have hcopy : 𝓕 (fullBesselCopy (by ring : (s - 2) - (-2) = s)
        (physBesselFullEquiv (s - 2) (-2) z)).toLp =
        𝓕 (physBesselFullEquiv (s - 2) (-2) z).toLp := by
      rw [← weightedFourierEquiv_apply, ← weightedFourierEquiv_apply]
      exact weightedFourierEquiv_fullBesselCopy _ _
    filter_upwards [weightedFourierEquiv_physBesselFullEquiv s 2
        (fullBesselCopy (by ring : (s - 2) - (-2) = s) (physBesselFullEquiv (s - 2) (-2) z)),
      weightedFourierEquiv_physBesselFullEquiv (s - 2) (-2) z] with ξ h1 h2
    have hcopy_apply : 𝓕 (fullBesselCopy (by ring : (s - 2) - (-2) = s)
        (physBesselFullEquiv (s - 2) (-2) z)).toLp ξ =
        𝓕 (physBesselFullEquiv (s - 2) (-2) z).toLp ξ :=
      congrFun (congrArg (fun g : Lp ℂ 2 (volume : Measure ℝ) ↦ (g : ℝ → ℂ)) hcopy) ξ
    rw [weightedFourierEquiv_apply, weightedFourierEquiv_apply, h1, hcopy_apply, h2, ← mul_assoc]
    have h1' : (1 + ξ ^ 2) ^ (-(2 : ℝ) / 2) * (1 + ξ ^ 2) ^ (- -(2 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ξ ^ 2),
        show -(2 : ℝ) / 2 + - -(2 : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    have h2' : (physBesselSymbol ξ) ^ (2 : ℝ) * (physBesselSymbol ξ) ^ (-(2 : ℝ)) = 1 := by
      rw [← Real.rpow_add (physBesselSymbol_pos ξ), add_neg_cancel, Real.rpow_zero]
    have hprod : (((1 + ξ ^ 2) ^ (-(2 : ℝ) / 2) * (physBesselSymbol ξ) ^ (2 : ℝ) : ℝ) : ℂ) *
        (((1 + ξ ^ 2) ^ (- -(2 : ℝ) / 2) * (physBesselSymbol ξ) ^ (-(2 : ℝ)) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]
      exact_mod_cast (show (1 + ξ ^ 2) ^ (-(2 : ℝ) / 2) * (physBesselSymbol ξ) ^ (2 : ℝ) *
        ((1 + ξ ^ 2) ^ (- -(2 : ℝ) / 2) * (physBesselSymbol ξ) ^ (-(2 : ℝ))) = 1 by
        linear_combination ((physBesselSymbol ξ) ^ (2 : ℝ) * (physBesselSymbol ξ) ^ (-(2 : ℝ))) *
          h1' + h2')
    rw [hprod, one_mul]
  have hcopy : 𝓕 ((physBesselFullEquiv s 2).symm z).toLp =
      𝓕 (physBesselFullEquiv (s - 2) (-2) z).toLp := by
    rw [hsymm, ← weightedFourierEquiv_apply, ← weightedFourierEquiv_apply]
    exact weightedFourierEquiv_fullBesselCopy _ _
  rw [hcopy]
  exact weightedFourierEquiv_physBesselFullEquiv (s - 2) (-2) z

private theorem weightedFourierEquiv_physBesselFull_inv_two (s : ℝ) (u : H^{s}(ℝ)) :
    𝓕 ((physBesselFullEquiv s 2).symm (inclusion (by linarith : s - 2 ≤ s) u)).toLp =ᵐ[volume]
      fun ξ : ℝ ↦ (((1 + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ) * 𝓕 u.toLp ξ := by
  filter_upwards [wf_physBesselFull_symm_two s (inclusion (by linarith : s - 2 ≤ s) u),
    fourier_toLp_inclusion_full (by linarith : s - 2 ≤ s) u] with ξ h1 h2
  rw [h1, h2, ← mul_assoc]; congr 1; rw [← Complex.ofReal_mul]; congr 1
  rw [physBesselSymbol_rpow_neg_two]
  linear_combination (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ * rpow_two_sub_cancel s ξ

private theorem wf_full_sub (s : ℝ) (u v : H^{s}(ℝ)) :
    𝓕 (u - v).toLp = 𝓕 u.toLp - 𝓕 v.toLp := by
  rw [← weightedFourierEquiv_apply, ← weightedFourierEquiv_apply, ← weightedFourierEquiv_apply,
    map_sub]

private theorem wf_full_smul (s : ℝ) (c : ℂ) (u : H^{s}(ℝ)) :
    𝓕 (c • u).toLp = c • 𝓕 u.toLp := by
  rw [← weightedFourierEquiv_apply, ← weightedFourierEquiv_apply, map_smul]

/-- Quadratic growth bound `|φ(ε k)| ≤ (|φ(0)| + C ε^2) (1 + k^2)^{2/2}` derived from
`(1 + k^2)^{-1} |φ(ε k) - φ(0)| ≤ C ε^2`. -/
theorem rescaleSymbol_quad_growth {φ : ℝ → ℝ} {C : ℝ}
    (hsym : ∀ ε k : ℝ, (1 + k ^ 2) ^ (-1 : ℝ) * |φ (ε * k) - φ 0| ≤ C * ε ^ 2)
    (ε k : ℝ) :
    |rescaleSymbol φ ε k| ≤ (|φ 0| + C * ε ^ 2) * (1 + k ^ 2) ^ ((2 : ℝ) / 2) := by
  have h1k : 1 ≤ 1 + k ^ 2 := by linarith [sq_nonneg k]
  have h1k_pos : 0 < 1 + k ^ 2 := by positivity
  have hdiff : |φ (ε * k) - φ 0| ≤ C * ε ^ 2 * (1 + k ^ 2) := by
    have h := hsym ε k
    rw [Real.rpow_neg_one, inv_mul_le_iff₀ h1k_pos] at h
    linarith
  have htri : |φ (ε * k)| ≤ |φ 0| + |φ (ε * k) - φ 0| := by
    have := abs_add_le (φ 0) (φ (ε * k) - φ 0)
    simpa [add_sub_cancel] using this
  rw [rescaleSymbol_def, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  calc |φ (ε * k)| ≤ |φ 0| + C * ε ^ 2 * (1 + k ^ 2) := by linarith
    _ ≤ |φ 0| * (1 + k ^ 2) + C * ε ^ 2 * (1 + k ^ 2) := by
        gcongr
        exact le_mul_of_one_le_right (abs_nonneg _) h1k
    _ = (|φ 0| + C * ε ^ 2) * (1 + k ^ 2) := by ring

/-- **Sharp quadratic full-space operator form of Lemma 2 (`\label{main_lemma}`)**:
for an even differentiable `φ : ℝ → ℝ` (not assumed globally bounded) with
`|φ'(ξ)| ≤ C₁ (1 + ξ^2)^{β/2}` (`β < 1`) and `|φ''(ξ)| ≤ C₂` on `(-ξ₁, ξ₁)` (`ξ₁ > 0`),
`‖J_{\mathrm{phys}}^{-2} (φ(ε D) - φ(0))‖_{H^s → H^s} ≤ C * ε^2` for all `ε : ℝ`. -/
theorem exists_norm_physBesselFull_inv_two_sub_const_sq_le
    (s : ℝ) {φ : ℝ → ℝ} {ξ₁ β C₁ C₂ : ℝ}
    (hEven : Function.Even φ) (hξ₁ : 0 < ξ₁) (hβ : β < 1)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hdiff : Differentiable ℝ φ)
    (hderiv : ∀ ξ, |deriv φ ξ| ≤ C₁ * (1 + ξ ^ 2) ^ (β / 2))
    (hdiff2 : ∀ ξ ∈ Ioo (-ξ₁) ξ₁, DifferentiableAt ℝ (deriv φ) ξ)
    (hderiv2 : ∀ ξ ∈ Ioo (-ξ₁) ξ₁, |iteratedDeriv 2 φ ξ| ≤ C₂) :
    ∃ C ≥ 0, ∀ ε : ℝ,
      ‖(physBesselFullEquiv s 2).symm.toContinuousLinearMap.comp
          (fullPhysMultiplier s 2 (continuous_rescaleSymbol hdiff.continuous ε).aestronglyMeasurable
              (add_nonneg (abs_nonneg _)
                (mul_nonneg (symbol_diff_bessel_bound_sq hEven hξ₁ hβ hC₁ hC₂ hdiff hderiv hdiff2
                  hderiv2).choose_spec.1 (sq_nonneg ε)))
              (rescaleSymbol_quad_growth
                (symbol_diff_bessel_bound_sq hEven hξ₁ hβ hC₁ hC₂ hdiff hderiv hdiff2
                  hderiv2).choose_spec.2 ε) -
            ((φ 0 : ℝ) : ℂ) • BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s))‖ ≤
        C * ε ^ 2 := by
  obtain ⟨C, hC, hsym⟩ :=
    symbol_diff_bessel_bound_sq hEven hξ₁ hβ hC₁ hC₂ hdiff hderiv hdiff2 hderiv2
  refine ⟨C, hC, fun ε ↦ ?_⟩
  set B : ℝ := C * ε ^ 2
  have hB : 0 ≤ B := mul_nonneg hC (sq_nonneg ε)
  set ψ : ℝ → ℝ := fun k ↦ (1 + k ^ 2)⁻¹ * (rescaleSymbol φ ε k - φ 0)
  have hψ_cont : Continuous ψ := continuous_inv_one_add_sq_full.mul
    ((continuous_rescaleSymbol hdiff.continuous ε).sub continuous_const)
  have hψ_bound : ∀ k : ℝ, |ψ k| ≤ B := fun k ↦ by
    dsimp [ψ]; rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 1 + k ^ 2)),
      ← Real.rpow_neg_one, rescaleSymbol_def]; exact hsym ε k
  refine opNorm_le_of_fullWeightedFourier_mul s _ hψ_cont.aestronglyMeasurable hB hψ_bound
    fun u ↦ ?_
  set OpPhi := fullPhysMultiplier s 2
    (continuous_rescaleSymbol hdiff.continuous ε).aestronglyMeasurable
    (add_nonneg (abs_nonneg _)
      (mul_nonneg (symbol_diff_bessel_bound_sq hEven hξ₁ hβ hC₁ hC₂ hdiff hderiv hdiff2
        hderiv2).choose_spec.1 (sq_nonneg ε)))
    (rescaleSymbol_quad_growth
      (symbol_diff_bessel_bound_sq hEven hξ₁ hβ hC₁ hC₂ hdiff hderiv hdiff2
        hderiv2).choose_spec.2 ε)
  set z : H^{s - 2}(ℝ) :=
    OpPhi u - ((φ 0 : ℝ) : ℂ) • BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s) u
  have hz_eq : 𝓕 z.toLp =
      𝓕 (OpPhi u).toLp -
        ((φ 0 : ℝ) : ℂ) • 𝓕 (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s) u).toLp := by
    rw [wf_full_sub, wf_full_smul]
  filter_upwards [wf_physBesselFull_symm_two s z,
    Lp.coeFn_sub (𝓕 (OpPhi u).toLp)
      (((φ 0 : ℝ) : ℂ) • 𝓕 (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s) u).toLp),
    Lp.coeFn_smul ((φ 0 : ℝ) : ℂ)
      (𝓕 (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s) u).toLp),
    weightedFourierEquiv_fullPhysMultiplier s 2 _ _ _ u,
    fourier_toLp_inclusion_full (by linarith : s - 2 ≤ s) u] with ξ h1 h2 h3 h4 h5
  change 𝓕 ((physBesselFullEquiv s 2).symm z).toLp ξ = _
  rw [h1, hz_eq, h2, Pi.sub_apply, h3, Pi.smul_apply, smul_eq_mul, h4, h5]
  set p : ℝ := (1 + (2 * Real.pi * ξ) ^ 2)⁻¹
  have hreal : ((1 + ξ ^ 2) ^ (- -(2 : ℝ) / 2) * p) *
        ((1 + ξ ^ 2) ^ (-(2 : ℝ) / 2) * rescaleSymbol φ ε (2 * Real.pi * ξ) -
          φ 0 * (1 + ξ ^ 2) ^ ((s - 2 - s) / 2)) =
        p * (rescaleSymbol φ ε (2 * Real.pi * ξ) - φ 0) := by
    have hpow1 : (1 + ξ ^ 2) ^ (- -(2 : ℝ) / 2) * (1 + ξ ^ 2) ^ (-(2 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ξ ^ 2),
        show - -(2 : ℝ) / 2 + -(2 : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    linear_combination p * rescaleSymbol φ ε (2 * Real.pi * ξ) * hpow1 -
      p * φ 0 * rpow_two_sub_cancel s ξ
  have hC' := congrArg Complex.ofReal hreal
  dsimp [ψ]; rw [physBesselSymbol_rpow_neg_two]
  change _ = ((p * (rescaleSymbol φ ε (2 * Real.pi * ξ) - φ 0) : ℝ) : ℂ) * _
  rw [← hC']; simp only [Complex.ofReal_mul, Complex.ofReal_sub]; ring

/-- **Full-space operator form of Lemma 2 (`\label{main_lemma}`)**:
for an even differentiable `φ : ℝ → ℝ` (not assumed globally bounded) with
`|φ'(ξ)| ≤ C₁ (1 + ξ^2)^{β/2}` (`β < 1`) and `|φ''(ξ)| ≤ C₂` on `(-ξ₁, ξ₁)` (`ξ₁ > 0`),
`‖J_{\mathrm{phys}}^{-2} (φ(ε D) - φ(0))‖_{H^s → H^s} ≤ C * |ε|^{(3 - 2β)/(2 - β)}`
for `|ε| ≤ 1`. -/
theorem exists_norm_physBesselFull_inv_two_sub_const_le
    (s : ℝ) {φ : ℝ → ℝ} {ξ₁ β C₁ C₂ : ℝ}
    (hEven : Function.Even φ) (hξ₁ : 0 < ξ₁) (hβ : β < 1)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hdiff : Differentiable ℝ φ)
    (hderiv : ∀ ξ, |deriv φ ξ| ≤ C₁ * (1 + ξ ^ 2) ^ (β / 2))
    (hdiff2 : ∀ ξ ∈ Ioo (-ξ₁) ξ₁, DifferentiableAt ℝ (deriv φ) ξ)
    (hderiv2 : ∀ ξ ∈ Ioo (-ξ₁) ξ₁, |iteratedDeriv 2 φ ξ| ≤ C₂) :
    ∃ C ≥ 0, ∀ ε : ℝ, |ε| ≤ 1 →
      ‖(physBesselFullEquiv s 2).symm.toContinuousLinearMap.comp
          (fullPhysMultiplier s 2 (continuous_rescaleSymbol hdiff.continuous ε).aestronglyMeasurable
              (add_nonneg (abs_nonneg _)
                (mul_nonneg (symbol_diff_bessel_bound_sq hEven hξ₁ hβ hC₁ hC₂ hdiff hderiv hdiff2
                  hderiv2).choose_spec.1 (sq_nonneg ε)))
              (rescaleSymbol_quad_growth
                (symbol_diff_bessel_bound_sq hEven hξ₁ hβ hC₁ hC₂ hdiff hderiv hdiff2
                  hderiv2).choose_spec.2 ε) -
            ((φ 0 : ℝ) : ℂ) • BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s))‖ ≤
        C * |ε| ^ ((3 - 2 * β) / (2 - β)) := by
  obtain ⟨C, hC, hsq⟩ :=
    exists_norm_physBesselFull_inv_two_sub_const_sq_le s hEven hξ₁ hβ hC₁ hC₂ hdiff hderiv hdiff2
      hderiv2
  refine ⟨C, hC, fun ε hε ↦ (hsq ε).trans ?_⟩
  gcongr
  have hden : 0 < 2 - β := by linarith
  have hexp_pos : 0 < (3 - 2 * β) / (2 - β) := div_pos (by linarith) hden
  have hexp_le : (3 - 2 * β) / (2 - β) ≤ 2 := by rw [div_le_iff₀ hden]; linarith
  by_cases hε0 : ε = 0
  · subst hε0; simp [Real.zero_rpow hexp_pos.ne']
  · calc ε ^ 2 = |ε| ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
      _ ≤ |ε| ^ ((3 - 2 * β) / (2 - β)) :=
          Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hε0) hε hexp_le

section FullSpaceCor3AndEq33

variable {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}

/-- Full-space inverse-sum multiplier `(ω_ε + M_ε(D))⁻¹ : H^s(ℝ) →L[ℂ] H^s(ℝ)`. -/
def fullInvSumOpEps (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s ε : ℝ) :
    H^{s}(ℝ) →L[ℂ] H^{s}(ℝ) :=
  fullPhysMultOp s
    ((continuous_const.add (continuous_rescaleSymbol hA.differentiable_M.continuous ε)).inv₀
      (fun k ↦ by
        rw [Pi.add_apply, rescaleSymbol_def]
        exact (lt_of_lt_of_le hA.exists_pos_le_waveSpeed_add_M.choose_spec.1
          (hA.exists_pos_le_waveSpeed_add_M.choose_spec.2 ε k)).ne')).aestronglyMeasurable
    (inv_nonneg.mpr hA.exists_pos_le_waveSpeed_add_M.choose_spec.1.le)
    (fun k ↦ by
      have hm₃ := hA.exists_pos_le_waveSpeed_add_M.choose_spec.1
      have hge := hA.exists_pos_le_waveSpeed_add_M.choose_spec.2 ε k
      change |(waveSpeed M ε + rescaleSymbol M ε k)⁻¹| ≤ _
      rw [rescaleSymbol_def, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hm₃ hge))]
      exact inv_anti₀ hm₃ hge)

private theorem weightedFourierEquiv_fullInvSumOpEps
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s ε : ℝ) (u : H^{s}(ℝ)) :
    𝓕 (fullInvSumOpEps hA s ε u).toLp =ᵐ[volume]
      fun ξ : ℝ ↦ (((waveSpeed M ε + rescaleSymbol M ε (2 * Real.pi * ξ))⁻¹ : ℝ) : ℂ) *
        𝓕 u.toLp ξ :=
  weightedFourierEquiv_fullPhysMultOp s _ _ _ u

/-- **Full-space operator form of Corollary 3 (`\label{main_corollary}`)**:
`‖J_{\mathrm{phys}}^{-2} ((ω_ε + M_ε)⁻¹ - (2 M(0))⁻¹)‖_{H^s → H^s} ≤ C |ε|^{(3 - 2β)/(2 - β)}`. -/
theorem exists_norm_physBesselFull_inv_two_invSumOp_sub_le
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ) :
    ∃ C ≥ 0, ∀ ε : ℝ, |ε| ≤ 1 →
      ‖((physBesselFullEquiv s 2).symm.toContinuousLinearMap.comp
          (inclusion (by linarith : s - 2 ≤ s))).comp
        (fullInvSumOpEps hA s ε -
          (((2 * M 0)⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H^{s}(ℝ))‖ ≤
        C * |ε| ^ ((3 - 2 * β) / (2 - β)) := by
  obtain ⟨C, hC, hsym⟩ := inv_waveSpeed_add_symbol_bessel_bound hA
  refine ⟨C, hC, fun ε hε ↦ ?_⟩
  set B : ℝ := C * |ε| ^ ((3 - 2 * β) / (2 - β))
  have hB : 0 ≤ B := mul_nonneg hC (Real.rpow_nonneg (abs_nonneg ε) _)
  set ψ : ℝ → ℝ := fun k ↦ (1 + k ^ 2)⁻¹ * ((waveSpeed M ε + rescaleSymbol M ε k)⁻¹ - (2 * M 0)⁻¹)
  have hψ_cont : Continuous ψ := continuous_inv_one_add_sq_full.mul
    (((continuous_const.add (continuous_rescaleSymbol hA.differentiable_M.continuous ε)).inv₀
      (fun k ↦ by
        rw [Pi.add_apply, rescaleSymbol_def]
        exact (lt_of_lt_of_le hA.exists_pos_le_waveSpeed_add_M.choose_spec.1
          (hA.exists_pos_le_waveSpeed_add_M.choose_spec.2 ε k)).ne')).sub continuous_const)
  have hψ_bound : ∀ k : ℝ, |ψ k| ≤ B := fun k ↦ by
    dsimp [ψ]; rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 1 + k ^ 2)),
      ← Real.rpow_neg_one, rescaleSymbol_def]; exact hsym ε hε k
  refine opNorm_le_of_fullWeightedFourier_mul s _ hψ_cont.aestronglyMeasurable hB hψ_bound
    fun u ↦ ?_
  set z : H^{s}(ℝ) :=
    fullInvSumOpEps hA s ε u - (((2 * M 0)⁻¹ : ℝ) : ℂ) • u
  have hz_eq : 𝓕 z.toLp =
      𝓕 (fullInvSumOpEps hA s ε u).toLp - (((2 * M 0)⁻¹ : ℝ) : ℂ) • 𝓕 u.toLp := by
    rw [wf_full_sub, wf_full_smul]
  filter_upwards [weightedFourierEquiv_physBesselFull_inv_two s z,
    Lp.coeFn_sub (𝓕 (fullInvSumOpEps hA s ε u).toLp) ((((2 * M 0)⁻¹ : ℝ) : ℂ) • 𝓕 u.toLp),
    Lp.coeFn_smul (((2 * M 0)⁻¹ : ℝ) : ℂ) (𝓕 u.toLp),
    weightedFourierEquiv_fullInvSumOpEps hA s ε u] with ξ h1 h2 h3 h4
  change 𝓕 ((physBesselFullEquiv s 2).symm (inclusion (by linarith : s - 2 ≤ s) z)).toLp ξ = _
  rw [h1, hz_eq, h2, Pi.sub_apply, h3, Pi.smul_apply, smul_eq_mul, h4]
  dsimp [ψ]; push_cast; ring

private theorem fullInvDiffScaled_bound (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ)
    {ε : ℝ} (hε : ε ≠ 0) :
    ∃ C ≥ 0, ∀ k : ℝ, |ε ^ 2 / (waveSpeed M ε - rescaleSymbol M ε k)| ≤ C := by
  obtain ⟨C₀, hC₀, hsw⟩ := stefanov_wright_resolvent_bound hA
  have h2neg := hA.iteratedDeriv_two_M_zero_neg
  have hneg_pos : 0 < -iteratedDeriv 2 M 0 := by linarith
  refine ⟨C₀ * ε ^ 2 + 2 / (-iteratedDeriv 2 M 0), by positivity, fun k ↦ ?_⟩
  rw [rescaleSymbol_def]
  set a : ℝ := ε ^ 2 / (waveSpeed M ε - M (ε * k))
  set b : ℝ := 2 / (iteratedDeriv 2 M 0 * (1 + k ^ 2))
  have htri : |a| ≤ |a + b| + |b| := by simpa using abs_add_le (a + b) (-b)
  have h2 : |b| ≤ 2 / (-iteratedDeriv 2 M 0) := by
    dsimp [b]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul,
      abs_of_neg h2neg, abs_of_pos (by positivity : (0 : ℝ) < 1 + k ^ 2)]
    exact div_le_div_of_nonneg_left (by norm_num) hneg_pos
      (le_mul_of_one_le_right hneg_pos.le (by linarith [sq_nonneg k]))
  exact htri.trans (add_le_add (hsw ε hε k) h2)

/-- Full-space scaled resolvent multiplier `ε^2 (ω_ε - M_ε(D))⁻¹ : H^s(ℝ) →L[ℂ] H^s(ℝ)`. -/
def fullInvDiffScaledOpEps (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ)
    {ε : ℝ} (hε : ε ≠ 0) : H^{s}(ℝ) →L[ℂ] H^{s}(ℝ) :=
  fullPhysMultOp s (continuous_const.div (continuous_const.sub
      (continuous_rescaleSymbol hA.differentiable_M.continuous ε))
      (fun k ↦ by
        rw [Pi.sub_apply, rescaleSymbol_def]
        exact (hA.waveSpeed_sub_M_pos hε k).ne')).aestronglyMeasurable
    (fullInvDiffScaled_bound hA hε).choose_spec.1 (fullInvDiffScaled_bound hA hε).choose_spec.2

private theorem weightedFourierEquiv_fullInvDiffScaledOpEps
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ)
    {ε : ℝ} (hε : ε ≠ 0) (u : H^{s}(ℝ)) :
    𝓕 (fullInvDiffScaledOpEps hA s hε u).toLp =ᵐ[volume]
      fun ξ : ℝ ↦ ((ε ^ 2 / (waveSpeed M ε - rescaleSymbol M ε (2 * Real.pi * ξ)) : ℝ) : ℂ) *
        𝓕 u.toLp ξ :=
  weightedFourierEquiv_fullPhysMultOp s _ _ _ u

/-- **Full-space operator form of Eq. `(3.3)` (`\label{Stefanov_Wright_inverse}`)**:
for every `ε ≠ 0`,
`‖ε^2 (ω_ε - M_ε)⁻¹ - (-2 / M''(0)) J_{\mathrm{phys}}^{-2}‖_{H^s → H^s} ≤ C * ε^2`. -/
theorem exists_norm_fullInvDiffScaledOp_sub_le
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ) :
    ∃ C > 0, ∀ ε : ℝ, (hε : ε ≠ 0) →
      ‖fullInvDiffScaledOpEps hA s hε -
        ((-2 / iteratedDeriv 2 M 0 : ℝ) : ℂ) •
          ((physBesselFullEquiv s 2).symm.toContinuousLinearMap.comp
            (inclusion (by linarith : s - 2 ≤ s)))‖ ≤
        C * ε ^ 2 := by
  obtain ⟨C, hC, hsw⟩ := stefanov_wright_resolvent_bound hA
  refine ⟨C, hC, fun ε hε ↦ ?_⟩
  set ψ : ℝ → ℝ := fun k ↦
    ε ^ 2 / (waveSpeed M ε - rescaleSymbol M ε k) - (-2 / iteratedDeriv 2 M 0) * (1 + k ^ 2)⁻¹
  have hψ_cont : Continuous ψ :=
    (continuous_const.div
      (continuous_const.sub (continuous_rescaleSymbol hA.differentiable_M.continuous ε))
      (fun k ↦ by
        rw [Pi.sub_apply, rescaleSymbol_def]
        exact (hA.waveSpeed_sub_M_pos hε k).ne')).sub
      (continuous_const.mul continuous_inv_one_add_sq_full)
  have hB : 0 ≤ C * ε ^ 2 := mul_nonneg hC.le (sq_nonneg ε)
  have hψ_bound : ∀ k : ℝ, |ψ k| ≤ C * ε ^ 2 := fun k ↦ by
    have hrew : ψ k = ε ^ 2 / (waveSpeed M ε - M (ε * k)) +
        2 / (iteratedDeriv 2 M 0 * (1 + k ^ 2)) := by
      dsimp [ψ]; rw [rescaleSymbol_def]
      have h1 : iteratedDeriv 2 M 0 ≠ 0 := hA.iteratedDeriv_two_M_zero_neg.ne
      have h2 : (1 + k ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp [h1, h2]; ring
    rw [hrew]; exact hsw ε hε k
  refine opNorm_le_of_fullWeightedFourier_mul s _ hψ_cont.aestronglyMeasurable hB hψ_bound
    fun u ↦ ?_
  set c : ℝ := -2 / iteratedDeriv 2 M 0
  set Jinv := (physBesselFullEquiv s 2).symm.toContinuousLinearMap.comp
    (inclusion (by linarith : s - 2 ≤ s))
  have hsub_eq : 𝓕 (fullInvDiffScaledOpEps hA s hε u - (c : ℂ) • Jinv u).toLp =
      𝓕 (fullInvDiffScaledOpEps hA s hε u).toLp - (c : ℂ) • 𝓕 (Jinv u).toLp := by
    rw [wf_full_sub, wf_full_smul]
  filter_upwards
    [Lp.coeFn_sub (𝓕 (fullInvDiffScaledOpEps hA s hε u).toLp) ((c : ℂ) • 𝓕 (Jinv u).toLp),
      Lp.coeFn_smul (c : ℂ) (𝓕 (Jinv u).toLp),
      weightedFourierEquiv_fullInvDiffScaledOpEps hA s hε u,
      weightedFourierEquiv_physBesselFull_inv_two s u] with ξ h1 h2 h3 h4
  change 𝓕 (fullInvDiffScaledOpEps hA s hε u - (c : ℂ) • Jinv u).toLp ξ = _
  rw [hsub_eq, h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3]
  change ((ε ^ 2 / (waveSpeed M ε - rescaleSymbol M ε (2 * Real.pi * ξ)) : ℝ) : ℂ) * 𝓕 u.toLp ξ -
      (c : ℂ) *
        𝓕 ((physBesselFullEquiv s 2).symm (inclusion (by linarith : s - 2 ≤ s) u)).toLp ξ = _
  rw [h4]; dsimp [ψ, c]; push_cast; ring

end FullSpaceCor3AndEq33

end FullSpaceLemma2

end FullSpaceMultipliers

end Papers.arxiv_2011_09543
end
