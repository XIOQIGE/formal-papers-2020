module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goutam Haldar, "Uniqueness of a meromorphic
   function and its linear difference polynomial sharing two sets with finite weight",
   arXiv:2009.12854, https://arxiv.org/abs/2009.12854. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Nevanlinna.Counting
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Papers.arxiv_2009_12854.Defs

import PaperLib.Analysis.MeromorphicDifference.Valiron
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Algebraic Counterexample Witness for Lemma 2.8

Defines the counterexample constants, entire transcendental witnesses `lem28Fn` and `lem28Shift`,
parameter admissibility under both `IsPolyParamsCorrected` and `IsPolyParams`, and the algebraic
involution identity for `Lemma 2.8` (`main.tex`,
`arXiv:2009.12854v1`), under standard Lean axioms.
-/

public section

open Filter Function MeromorphicOn Metric Polynomial Real Set Topology ValueDistribution

namespace Papers.arxiv_2009_12854


/-! ### Algebraic Counterexample Constants -/

/-- Real algebraic root `s = (3 + \sqrt{105}) / 8` of `4 s^2 - 3 s - 6 = 0`. -/
noncomputable def lem28RootS : ℝ := (3 + Real.sqrt 105) / 8

/-- Definitional formula for `lem28RootS`. -/
theorem lem28RootS_def : lem28RootS = (3 + Real.sqrt 105) / 8 := by unfold lem28RootS; rfl

/-- Leading coefficient `a = -11/18 - 5 \sqrt{105} / 54` for the counterexample polynomial. -/
noncomputable def lem28ParamA : ℝ := -(11 / 18) - 5 * Real.sqrt 105 / 54

/-- Definitional formula for `lem28ParamA`. -/
theorem lem28ParamA_def : lem28ParamA = -(11 / 18) - 5 * Real.sqrt 105 / 54 := by
  unfold lem28ParamA; rfl

/-- Involution radius `A = (75 + 9 \sqrt{105}) / 32 > 0`. -/
noncomputable def lem28ShiftA : ℝ := (75 + 9 * Real.sqrt 105) / 32

/-- Definitional formula for `lem28ShiftA`. -/
theorem lem28ShiftA_def : lem28ShiftA = (75 + 9 * Real.sqrt 105) / 32 := by
  unfold lem28ShiftA; rfl

/-- Positive square root `\alpha = \sqrt{A}` used as the exponential amplitude. -/
noncomputable def lem28Alpha : ℝ := Real.sqrt lem28ShiftA

/-- Definitional formula for `lem28Alpha`. -/
theorem lem28Alpha_def : lem28Alpha = Real.sqrt lem28ShiftA := by unfold lem28Alpha; rfl

/-- Positive scaling constant `K = (583875 + 57105 \sqrt{105}) / 8192` in the involution
identity. -/
noncomputable def lem28ScaleK : ℝ := (583875 + 57105 * Real.sqrt 105) / 8192

/-- Definitional formula for `lem28ScaleK`. -/
theorem lem28ScaleK_def : lem28ScaleK = (583875 + 57105 * Real.sqrt 105) / 8192 := by
  unfold lem28ScaleK; rfl

private lemma ten_lt_sqrt105 : (10 : ℝ) < Real.sqrt 105 := Real.lt_sqrt_of_sq_lt (by norm_num)

theorem lem28RootS_pos : 0 < lem28RootS := by rw [lem28RootS_def]; linarith [ten_lt_sqrt105]
theorem lem28RootS_ne_zero : lem28RootS ≠ 0 := lem28RootS_pos.ne'
theorem lem28ParamA_lt_neg_one : lem28ParamA < -1 := by
  rw [lem28ParamA_def]; linarith [ten_lt_sqrt105]
theorem lem28ParamA_ne_zero : lem28ParamA ≠ 0 := by linarith [lem28ParamA_lt_neg_one]
theorem lem28ShiftA_pos : 0 < lem28ShiftA := by rw [lem28ShiftA_def]; linarith [ten_lt_sqrt105]
theorem lem28ShiftA_ne_zero : lem28ShiftA ≠ 0 := lem28ShiftA_pos.ne'
theorem lem28Alpha_pos : 0 < lem28Alpha := by
  rw [lem28Alpha_def]; exact Real.sqrt_pos.mpr lem28ShiftA_pos
theorem lem28Alpha_ne_zero : lem28Alpha ≠ 0 := lem28Alpha_pos.ne'
theorem lem28Alpha_sq : lem28Alpha ^ 2 = lem28ShiftA := by
  rw [lem28Alpha_def]; exact Real.sq_sqrt lem28ShiftA_pos.le
theorem lem28ScaleK_pos : 0 < lem28ScaleK := by rw [lem28ScaleK_def]; linarith [ten_lt_sqrt105]
theorem lem28ScaleK_ne_zero : lem28ScaleK ≠ 0 := lem28ScaleK_pos.ne'

private lemma sqrt105_sq_complex : ((Real.sqrt 105 : ℝ) : ℂ) ^ 2 = 105 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-! ### Parameter Admissibility and Algebraic Involution Identity -/

theorem lem28_omegaRoot_eq_neg_one {ω : ℂ} (hω : IsOmegaRoot 5 2 5 1 ω) : ω = -1 := by
  rw [isOmegaRoot_def] at hω
  have hcalc : (2 : ℂ) * (5 : ℕ) * 2 / (5 * ((5 : ℕ) - (1 : ℕ))) = 1 := by norm_num
  rw [pow_one, hcalc] at hω
  exact eq_neg_of_add_eq_zero_left hω

/-- The counterexample parameters satisfy `IsPolyParamsCorrected`. -/
theorem isPolyParamsCorrected_lem28 :
    IsPolyParamsCorrected (lem28ParamA : ℂ) (10 / 3) 5 2 5 1 := by
  rw [isPolyParamsCorrected_def]
  refine ⟨by norm_num, by norm_num, by decide,
    Complex.ofReal_ne_zero.mpr lem28ParamA_ne_zero, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, fun ω hω ↦ ?_⟩
  have hω' := lem28_omegaRoot_eq_neg_one hω; subst hω'
  rw [gammaValCorrected_def]
  have hg : -((2 * (10 / 3 : ℂ) * (1 : ℕ) * (-1 : ℂ) ^ (2 * 1) +
      5 * (1 : ℕ) * (-1 : ℂ) ^ 1) / ((5 : ℕ) * (-1 : ℂ) ^ 5)) = ((1 / 3 : ℝ) : ℂ) := by norm_num
  rw [hg]; intro h; have := Complex.ofReal_injective h; linarith [lem28ParamA_lt_neg_one]

/-- The counterexample parameters also satisfy `IsPolyParams`. -/
theorem isPolyParams_lem28 : IsPolyParams (lem28ParamA : ℂ) (10 / 3) 5 2 5 1 := by
  rw [isPolyParams_def]
  refine ⟨by norm_num, by norm_num, by decide,
    Complex.ofReal_ne_zero.mpr lem28ParamA_ne_zero, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, fun ω hω ↦ ?_⟩
  have hω' := lem28_omegaRoot_eq_neg_one hω; subst hω'
  rw [gammaVal_def]
  have hg : -((2 * (10 / 3 : ℂ) * (1 : ℕ) * (-1 : ℂ) ^ (2 * 1) +
      5 * (1 : ℕ) * (-1 : ℂ) ^ 1) / (5 : ℕ)) = ((-(1 / 3) : ℝ) : ℂ) := by norm_num
  rw [hg]; intro h; have := Complex.ofReal_injective h; linarith [lem28ParamA_lt_neg_one]

/-- Key algebraic involution identity: for all `w \ne 0`,
`P(s + A / w) = (K / w^6) P(s + w)`. -/
theorem lem28_polyP_involution_eq {w : ℂ} (hw : w ≠ 0) :
    (polyP (lem28ParamA : ℂ) (10 / 3) 5 2 5 1).eval ((lem28RootS : ℂ) + (lem28ShiftA : ℂ) / w) =
      (lem28ScaleK : ℂ) / w ^ 6 *
        (polyP (lem28ParamA : ℂ) (10 / 3) 5 2 5 1).eval ((lem28RootS : ℂ) + w) := by
  set r : ℂ := ((Real.sqrt 105 : ℝ) : ℂ)
  have hr2 : r ^ 2 = 105 := sqrt105_sq_complex
  set s : ℂ := (lem28RootS : ℂ); set a : ℂ := (lem28ParamA : ℂ)
  set A : ℂ := (lem28ShiftA : ℂ); set K : ℂ := (lem28ScaleK : ℂ)
  have hs : s = (3 + r) / 8 := by dsimp [s]; rw [lem28RootS_def]; push_cast; rfl
  have ha : a = -(11 / 18) - 5 * r / 54 := by dsimp [a]; rw [lem28ParamA_def]; push_cast; rfl
  have hA : A = (75 + 9 * r) / 32 := by dsimp [A]; rw [lem28ShiftA_def]; push_cast; rfl
  have hK : K = (583875 + 57105 * r) / 8192 := by dsimp [K]; rw [lem28ScaleK_def]; push_cast; rfl
  have hs2 : s ^ 2 = 57 / 32 + 3 / 32 * r := by rw [hs]; linear_combination hr2 / 64
  have hs3 : s ^ 3 = 243 / 128 + 33 / 128 * r := by
    rw [pow_succ, hs2, hs]; linear_combination 3 / 256 * hr2
  have hs4 : s ^ 4 = 2097 / 512 + 171 / 512 * r := by
    rw [pow_succ, hs3, hs]; linear_combination 33 / 1024 * hr2
  have hs5 : s ^ 5 = 12123 / 2048 + 1305 / 2048 * r := by
    rw [pow_succ, hs4, hs]; linear_combination 171 / 4096 * hr2
  have hc0 : a * s ^ 5 + 10 / 3 * s ^ 2 + 5 * s + 2 = 0 := by
    rw [ha, hs5, hs2, hs]; linear_combination -6525 / 110592 * hr2
  have hc1 : 5 * a * s ^ 4 + 20 / 3 * s + 5 = -85 / 4 - 25 / 12 * r := by
    rw [ha, hs4, hs]; linear_combination -4275 / 27648 * hr2
  have hc2 : 10 * a * s ^ 3 + 10 / 3 = -100 / 3 - 10 / 3 * r := by
    rw [ha, hs3]; linear_combination -1650 / 6912 * hr2
  have hc3 : 10 * a * s ^ 2 = -20 - 20 / 9 * r := by
    rw [ha, hs2]; linear_combination -150 / 1728 * hr2
  have hc4 : 5 * a * s = -65 / 9 - 5 / 9 * r := by
    rw [ha, hs]; linear_combination -25 / 432 * hr2
  have hP_expand : ∀ u : ℂ, (polyP a (10 / 3) 5 2 5 1).eval (s + u) =
      (-85 / 4 - 25 / 12 * r) * u + (-100 / 3 - 10 / 3 * r) * u ^ 2 +
        (-20 - 20 / 9 * r) * u ^ 3 + (-65 / 9 - 5 / 9 * r) * u ^ 4 + a * u ^ 5 := fun u ↦ by
    rw [polyP_eval]
    linear_combination hc0 + u * hc1 + u ^ 2 * hc2 + u ^ 3 * hc3 + u ^ 4 * hc4
  have hA2 : A ^ 2 = 7065 / 512 + 675 / 512 * r := by rw [hA]; linear_combination 81 / 1024 * hr2
  have hA3 : A ^ 3 = K := by rw [pow_succ, hA2, hA, hK]; linear_combination 6075 / 16384 * hr2
  have hA4 : A ^ 4 = 48877425 / 131072 + 4768875 / 131072 * r := by
    rw [pow_succ, hA3, hK, hA]; linear_combination 513945 / 262144 * hr2
  have hA5 : A ^ 5 = 4086196875 / 2097152 + 398781225 / 2097152 * r := by
    rw [pow_succ, hA4, hA]; linear_combination 42919875 / 4194304 * hr2
  have hm1 : (-85 / 4 - 25 / 12 * r) * A = K * a := by
    rw [hA, hK, ha]; linear_combination (285525 / 442368 - 225 / 384) * hr2
  have hm2 : (-100 / 3 - 10 / 3 * r) * A ^ 2 = K * (-65 / 9 - 5 / 9 * r) := by
    rw [hA2, hK]; linear_combination (285525 / 73728 - 6750 / 1536) * hr2
  have hm4 : (-65 / 9 - 5 / 9 * r) * A ^ 4 = K * (-100 / 3 - 10 / 3 * r) := by
    rw [hA4, hK]; linear_combination (571050 / 24576 - 23844375 / 1179648) * hr2
  have hm5 : a * A ^ 5 = K * (-85 / 4 - 25 / 12 * r) := by
    rw [ha, hA5, hK]; linear_combination (1427625 / 98304 - 1993906125 / 113246208) * hr2
  rw [hP_expand (A / w), hP_expand w,
    show K / w ^ 6 * ((-85 / 4 - 25 / 12 * r) * w + (-100 / 3 - 10 / 3 * r) * w ^ 2 +
        (-20 - 20 / 9 * r) * w ^ 3 + (-65 / 9 - 5 / 9 * r) * w ^ 4 + a * w ^ 5) =
      K * ((-85 / 4 - 25 / 12 * r) * w + (-100 / 3 - 10 / 3 * r) * w ^ 2 +
        (-20 - 20 / 9 * r) * w ^ 3 + (-65 / 9 - 5 / 9 * r) * w ^ 4 + a * w ^ 5) / w ^ 6
      from div_mul_eq_mul_div _ _ _,
    eq_div_iff (pow_ne_zero 6 hw)]
  have hw1 : A / w * w ^ 6 = A * w ^ 5 := by field_simp [hw]
  have hw2 : (A / w) ^ 2 * w ^ 6 = A ^ 2 * w ^ 4 := by field_simp [hw]
  have hw3 : (A / w) ^ 3 * w ^ 6 = A ^ 3 * w ^ 3 := by field_simp [hw]
  have hw4 : (A / w) ^ 4 * w ^ 6 = A ^ 4 * w ^ 2 := by field_simp [hw]
  have hw5 : (A / w) ^ 5 * w ^ 6 = A ^ 5 * w := by field_simp [hw]
  simp only [add_mul, mul_assoc, hw1, hw2, hw3, hw4, hw5]
  simp only [← mul_assoc, hm1, hm2, hA3, hm4, hm5]
  ring

/-! ### Entire Transcendental Counterexample Functions -/

/-- Counterexample entire function `f(z) = s + \alpha e^{e^z}`. -/
noncomputable def lem28Fn (z : ℂ) : ℂ :=
  (lem28RootS : ℂ) + (lem28Alpha : ℂ) * Complex.exp (Complex.exp z)

/-- Definitional formula for `lem28Fn`. -/
theorem lem28Fn_def (z : ℂ) :
    lem28Fn z = (lem28RootS : ℂ) + (lem28Alpha : ℂ) * Complex.exp (Complex.exp z) := by
  unfold lem28Fn; rfl

/-- Shifted counterexample entire function `L(z, f) = f(z + \pi i) = s + \alpha e^{-e^z}`. -/
noncomputable def lem28Shift (z : ℂ) : ℂ :=
  (lem28RootS : ℂ) + (lem28Alpha : ℂ) * Complex.exp (-Complex.exp z)

/-- Definitional formula for `lem28Shift`. -/
theorem lem28Shift_def (z : ℂ) :
    lem28Shift z = (lem28RootS : ℂ) + (lem28Alpha : ℂ) * Complex.exp (-Complex.exp z) := by
  unfold lem28Shift; rfl

theorem differentiable_lem28Fn : Differentiable ℂ lem28Fn := by
  rw [show lem28Fn = fun z ↦ (lem28RootS : ℂ) + (lem28Alpha : ℂ) * Complex.exp (Complex.exp z) from
    funext lem28Fn_def]; fun_prop

theorem differentiable_lem28Shift : Differentiable ℂ lem28Shift := by
  rw [show lem28Shift = fun z ↦ (lem28RootS : ℂ) + (lem28Alpha : ℂ) * Complex.exp (-Complex.exp z)
    from funext lem28Shift_def]; fun_prop

theorem lem28Shift_eq (z : ℂ) : lem28Fn (z + ↑Real.pi * Complex.I) = lem28Shift z := by
  rw [lem28Fn_def, lem28Shift_def, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

theorem meromorphic_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Meromorphic f := fun z ↦ (hf.analyticAt z).meromorphicAt

private lemma isTranscendental_of_cexp_cexp_affine {s α : ℂ} (hα : α ≠ 0) (g : ℂ → ℂ)
    (hg_diff : Differentiable ℂ g)
    (hg_lb : ∀ r : ℝ, 8 ≤ r → ∃ w : ℂ, ‖w‖ ≤ r ∧ Real.exp (Real.exp (r - 4)) ≤ ‖g w - s‖ / ‖α‖) :
    IsTranscendental g := by
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  have hg_big : ∀ᶠ r : ℝ in atTop,
      Real.exp (r / 2 - 4) - Real.posLog ‖s‖ - Real.log 2 - |Real.log ‖α‖| ≤
        3 * characteristic g ⊤ r := by
    filter_upwards [eventually_ge_atTop (16 : ℝ)] with r hr
    obtain ⟨w, hw_norm, hw_lb⟩ := hg_lb (r / 2) (by linarith)
    have hpoi := posLog_norm_le_characteristic_of_differentiable hg_diff (R := r) w (by linarith)
    have hfac : (r + ‖w‖) / (r - ‖w‖) ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hpoi3 := hpoi.trans (mul_le_mul_of_nonneg_right hfac (characteristic_nonneg (by linarith)))
    have hgw_pos : 0 < ‖g w - s‖ :=
      (div_pos_iff_of_pos_right hα_pos).mp (lt_of_lt_of_le (Real.exp_pos _) hw_lb)
    have hpos_ge : Real.exp (r / 2 - 4) ≤ Real.log (‖g w - s‖ / ‖α‖) := by
      rw [← Real.log_exp (Real.exp (r / 2 - 4))]; exact Real.log_le_log (Real.exp_pos _) hw_lb
    have hlog_div : Real.log (‖g w - s‖ / ‖α‖) ≤ Real.posLog ‖g w - s‖ + |Real.log ‖α‖| := by
      rw [Real.log_div hgw_pos.ne' hα_pos.ne', Real.posLog_def]
      simp only [Pi.sup_apply, Pi.zero_apply]
      linarith [le_sup_right (a := (0 : ℝ)) (b := Real.log ‖g w - s‖), neg_le_abs (Real.log ‖α‖)]
    have h1 := Real.posLog_le_posLog (by linarith [norm_nonneg (g w - s)]) (norm_sub_le (g w) s)
    have h2 : Real.posLog (‖g w‖ + ‖s‖) ≤ Real.log 2 + Real.posLog ‖g w‖ + Real.posLog ‖s‖ :=
      Real.posLog_add
    linarith
  have hshift : Tendsto (fun r : ℝ ↦ r / 2 - 4) atTop atTop :=
    (Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) tendsto_id).atTop_add
      tendsto_const_nhds
  rw [isTranscendental_def]
  refine ⟨meromorphic_of_differentiable hg_diff, ?_, ?_⟩
  · filter_upwards [hg_big, (Real.tendsto_exp_atTop.comp hshift).eventually_ge_atTop
      (Real.posLog ‖s‖ + Real.log 2 + |Real.log ‖α‖| + 1)] with r h1 h2
    dsimp only [Function.comp_apply] at h2; linarith
  · have hbound : ∀ᶠ r : ℝ in atTop, 0 ≤ Real.log r / characteristic g ⊤ r ∧
        Real.log r / characteristic g ⊤ r ≤ 6 * r / Real.exp (r / 2 - 4) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ), hg_big,
        (Real.tendsto_exp_atTop.comp hshift).eventually_ge_atTop
          (2 * (Real.posLog ‖s‖ + Real.log 2 + |Real.log ‖α‖|))] with r hr1 h1 h2
      dsimp only [Function.comp_apply] at h2
      have hchar_ge : Real.exp (r / 2 - 4) / 6 ≤ characteristic g ⊤ r := by linarith
      have hchar_pos : 0 < characteristic g ⊤ r := lt_of_lt_of_le (by positivity) hchar_ge
      have hlog_le : Real.log r ≤ r :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      refine ⟨div_nonneg (Real.log_nonneg hr1) hchar_pos.le, ?_⟩
      exact (div_le_div₀ (by linarith) hlog_le (by positivity) hchar_ge).trans_eq (by ring)
    have hlim : Tendsto (fun r : ℝ ↦ 6 * r / Real.exp (r / 2 - 4)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun u : ℝ ↦ u / Real.exp u) atTop (𝓝 0) := by
        simpa [pow_one, Real.exp_neg, div_eq_mul_inv] using
          Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h2 := (h0.comp (Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2)
        tendsto_id)).const_mul (12 * Real.exp 4)
      simp only [mul_zero] at h2
      exact h2.congr fun r ↦ by
        dsimp only [Function.comp_apply, id_eq]
        rw [Real.exp_sub]; field_simp [(Real.exp_pos (r / 2)).ne', (Real.exp_pos 4).ne']; ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

theorem isTranscendental_lem28Fn : IsTranscendental lem28Fn := by
  refine isTranscendental_of_cexp_cexp_affine (s := (lem28RootS : ℂ))
    (Complex.ofReal_ne_zero.mpr lem28Alpha_ne_zero)
    lem28Fn differentiable_lem28Fn fun r hr ↦ ⟨((r - 4 : ℝ) : ℂ), ?_, ?_⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  · rw [lem28Fn_def, add_sub_cancel_left, norm_mul,
      mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr lem28Alpha_ne_zero)),
      ← Complex.ofReal_exp, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]

theorem isTranscendental_lem28Shift : IsTranscendental lem28Shift := by
  refine isTranscendental_of_cexp_cexp_affine (s := (lem28RootS : ℂ))
    (Complex.ofReal_ne_zero.mpr lem28Alpha_ne_zero)
    lem28Shift differentiable_lem28Shift fun r hr ↦ ⟨((r - 4 : ℝ) : ℂ) +
      ↑Real.pi * Complex.I, ?_, ?_⟩
  · calc ‖((r - 4 : ℝ) : ℂ) + ↑Real.pi * Complex.I‖
        ≤ ‖((r - 4 : ℝ) : ℂ)‖ + ‖(↑Real.pi : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = (r - 4) + Real.pi := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul, Complex.norm_real,
          Complex.norm_I, mul_one, Real.norm_of_nonneg Real.pi_pos.le]
      _ ≤ r := by linarith [Real.pi_le_four]
  · rw [lem28Shift_def, add_sub_cancel_left, norm_mul,
      mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr lem28Alpha_ne_zero)),
      Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, neg_neg,
      ← Complex.ofReal_exp, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]

/-! ### Multiplicity, Sharing, and Non-Vanishing of `H` -/

private lemma zeroMultiplicity_eq_meromorphicOrderAt_toNat {g : ℂ → ℂ} {z₀ : ℂ}
    (hg : Meromorphic g) (hnn : 0 ≤ meromorphicOrderAt g z₀)
    (hne : meromorphicOrderAt g z₀ ≠ ⊤) :
    (zeroMultiplicity g z₀ : WithTop ℤ) = meromorphicOrderAt g z₀ := by
  rw [zeroMultiplicity_def, divisor_apply hg.meromorphicOn (mem_univ z₀)]
  cases ho : meromorphicOrderAt g z₀ with
  | top => exact absurd ho hne
  | coe n =>
    rw [WithTop.untop₀_coe]; exact_mod_cast Int.toNat_of_nonneg (WithTop.coe_le_coe.mp (ho ▸ hnn))

theorem zeroMultiplicity_mul_nonzero_left {u g : ℂ → ℂ} {z₀ : ℂ}
    (hum : Meromorphic u) (hgm : Meromorphic g) (hu : AnalyticAt ℂ u z₀) (hu0 : u z₀ ≠ 0)
    (hg : AnalyticAt ℂ g z₀) (hgne : meromorphicOrderAt g z₀ ≠ ⊤) :
    zeroMultiplicity (fun w ↦ u w * g w) z₀ = zeroMultiplicity g z₀ := by
  have hord : meromorphicOrderAt (fun w ↦ u w * g w) z₀ = meromorphicOrderAt g z₀ := by
    rw [show (fun w ↦ u w * g w) = u * g from rfl,
      meromorphicOrderAt_mul hu.meromorphicAt hg.meromorphicAt,
      hu.meromorphicOrderAt_eq, hu.analyticOrderAt_eq_zero.mpr hu0]
    simp
  have hcast : (zeroMultiplicity (fun w ↦ u w * g w) z₀ : WithTop ℤ) =
      (zeroMultiplicity g z₀ : WithTop ℤ) := by
    rw [zeroMultiplicity_eq_meromorphicOrderAt_toNat (hum.fun_mul hgm)
        (hu.mul hg).meromorphicOrderAt_nonneg (hord ▸ hgne),
      zeroMultiplicity_eq_meromorphicOrderAt_toNat hgm hg.meromorphicOrderAt_nonneg hgne, hord]
  exact_mod_cast hcast

theorem zeroMultiplicity_eq_zero_of_analyticAt_ne {g : ℂ → ℂ} {z₀ : ℂ}
    (hm : Meromorphic g) (hg : AnalyticAt ℂ g z₀) (hne : g z₀ ≠ 0) :
    zeroMultiplicity g z₀ = 0 := by
  have hord : meromorphicOrderAt g z₀ = 0 := by
    rw [hg.meromorphicOrderAt_eq, hg.analyticOrderAt_eq_zero.mpr hne]; simp
  rw [zeroMultiplicity_def, divisor_apply hm.meromorphicOn (mem_univ z₀), hord]; simp

theorem lem28_exists_zero_point :
    ∃ z₀ : ℂ, lem28Fn z₀ = 0 ∧ lem28Shift z₀ = -(3 / 2 : ℂ) ∧
      deriv lem28Fn z₀ ≠ 0 ∧ deriv lem28Shift z₀ ≠ 0 := by
  set r : ℝ := lem28RootS / lem28Alpha
  have hr_pos : 0 < r := div_pos lem28RootS_pos lem28Alpha_pos
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  set w₀ : ℂ := Complex.log (-(r : ℂ))
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by
    have hexp : Complex.exp w₀ = 1 := by rw [h0, Complex.exp_zero]
    rw [Complex.exp_log (neg_ne_zero.mpr hr_ne)] at hexp
    have hreal : ((-r : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by simpa [Complex.ofReal_neg] using hexp
    linarith [Complex.ofReal_injective hreal]
  set z₀ : ℂ := Complex.log w₀
  have hexp_z₀ : Complex.exp z₀ = w₀ := Complex.exp_log hw₀_ne
  have hexp_exp : Complex.exp (Complex.exp z₀) = -(r : ℂ) := by
    rw [hexp_z₀, Complex.exp_log (neg_ne_zero.mpr hr_ne)]
  have hα : (lem28Alpha : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr lem28Alpha_ne_zero
  have hs : (lem28RootS : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr lem28RootS_ne_zero
  refine ⟨z₀, ?_, ?_, ?_, ?_⟩
  · rw [lem28Fn_def, hexp_exp]; dsimp [r]; push_cast; field_simp [hα]; ring
  · rw [lem28Shift_def, Complex.exp_neg, hexp_exp, inv_neg]
    have hα2 : (lem28Alpha : ℂ) ^ 2 = (lem28ShiftA : ℂ) := by
      rw [← Complex.ofReal_pow, lem28Alpha_sq]
    have hstep : (lem28RootS : ℂ) + (lem28Alpha : ℂ) * -((r : ℂ)⁻¹) =
        (lem28RootS : ℂ) - (lem28ShiftA : ℂ) / (lem28RootS : ℂ) := by
      dsimp [r]; push_cast; rw [← hα2]; field_simp [hs, hα]; ring
    have hquad : (lem28RootS : ℂ) ^ 2 - (lem28ShiftA : ℂ) + 3 / 2 * (lem28RootS : ℂ) = 0 := by
      rw [lem28RootS_def, lem28ShiftA_def]; push_cast; linear_combination sqrt105_sq_complex / 64
    rw [hstep]; apply mul_right_cancel₀ hs
    linear_combination hquad - div_mul_cancel₀ (lem28ShiftA : ℂ) hs
  · have hd : HasDerivAt lem28Fn
        ((lem28Alpha : ℂ) * (Complex.exp (Complex.exp z₀) * Complex.exp z₀)) z₀ := by
      rw [show lem28Fn = fun z ↦ (lem28RootS : ℂ) + (lem28Alpha : ℂ) * Complex.exp (Complex.exp z)
        from funext lem28Fn_def]
      exact (((Complex.hasDerivAt_exp (Complex.exp z₀)).comp z₀
        (Complex.hasDerivAt_exp z₀)).const_mul (lem28Alpha : ℂ)).const_add (lem28RootS : ℂ)
    rw [hd.deriv, hexp_z₀]; exact mul_ne_zero hα (mul_ne_zero (Complex.exp_ne_zero _) hw₀_ne)
  · have hd : HasDerivAt lem28Shift
        ((lem28Alpha : ℂ) * (Complex.exp (-Complex.exp z₀) * (-Complex.exp z₀))) z₀ := by
      rw [show lem28Shift =
        fun z ↦ (lem28RootS : ℂ) + (lem28Alpha : ℂ) * Complex.exp (-Complex.exp z)
        from funext lem28Shift_def]
      exact (((Complex.hasDerivAt_exp (-Complex.exp z₀)).comp z₀
        (Complex.hasDerivAt_exp z₀).neg).const_mul (lem28Alpha : ℂ)).const_add (lem28RootS : ℂ)
    rw [hd.deriv, hexp_z₀]
    exact mul_ne_zero hα (mul_ne_zero (Complex.exp_ne_zero _) (neg_ne_zero.mpr hw₀_ne))

theorem lem28_polyP_eval_shift_eq (z : ℂ) :
    (polyP (lem28ParamA : ℂ) (10 / 3) 5 2 5 1).eval (lem28Shift z) =
      (lem28ScaleK : ℂ) / ((lem28Alpha : ℂ) * Complex.exp (Complex.exp z)) ^ 6 *
        (polyP (lem28ParamA : ℂ) (10 / 3) 5 2 5 1).eval (lem28Fn z) := by
  set w : ℂ := (lem28Alpha : ℂ) * Complex.exp (Complex.exp z)
  have hα : (lem28Alpha : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr lem28Alpha_ne_zero
  have hw : w ≠ 0 := mul_ne_zero hα (Complex.exp_ne_zero _)
  have hsh : lem28Shift z = (lem28RootS : ℂ) + (lem28ShiftA : ℂ) / w := by
    rw [lem28Shift_def, ← show (lem28Alpha : ℂ) ^ 2 = (lem28ShiftA : ℂ) by
      rw [← Complex.ofReal_pow, lem28Alpha_sq], Complex.exp_neg]
    dsimp [w]; field_simp [hα, Complex.exp_ne_zero _]
  rw [hsh, lem28Fn_def]
  exact lem28_polyP_involution_eq hw

private lemma lem28_polyP_ne_zero : polyP (lem28ParamA : ℂ) (10 / 3) 5 2 5 1 ≠ 0 := fun h0 ↦ by
  have hev := congrArg (Polynomial.eval 0) h0; simp [polyP_eval] at hev

private lemma lem28_denPoly_ne_zero :
    (Polynomial.C (10 / 3 : ℂ) * Polynomial.X ^ 2 + Polynomial.C 5 * Polynomial.X +
      Polynomial.C 2) ≠ 0 := fun h0 ↦ by
  have hev := congrArg (Polynomial.eval 0) h0; simp at hev

theorem valueMultiplicity_ratW_one_eq_zeroMultiplicity_polyP {g : ℂ → ℂ}
    (hg_diff : Differentiable ℂ g) (hg_tr : IsTranscendental g) (z₀ : ℂ) :
    valueMultiplicity (fun z ↦ ratW (lem28ParamA : ℂ) (10 / 3) 5 2 5 1 (g z)) 1 z₀ =
      zeroMultiplicity (fun z ↦ (polyP (lem28ParamA : ℂ) (10 / 3) 5 2 5 1).eval (g z)) z₀ := by
  set a : ℂ := (lem28ParamA : ℂ); set P : ℂ[X] := polyP a (10 / 3) 5 2 5 1
  set D : ℂ[X] := Polynomial.C (10 / 3 : ℂ) * Polynomial.X ^ 2 + Polynomial.C 5 * Polynomial.X +
    Polynomial.C 2
  set F : ℂ → ℂ := fun z ↦ ratW a (10 / 3) 5 2 5 1 (g z)
  have ha0 : a ≠ 0 := Complex.ofReal_ne_zero.mpr lem28ParamA_ne_zero
  have hgm : Meromorphic g := meromorphic_of_differentiable hg_diff
  have hFm : Meromorphic F := by
    rw [show F = fun z ↦ (-(Polynomial.C a * Polynomial.X ^ 5)).eval (g z) / D.eval (g z) from
      funext fun z ↦ by dsimp [F, D]; rw [ratW_def]; simp]
    exact meromorphic_polynomial_div_comp _ D hgm
  have hPm : Meromorphic (fun z ↦ P.eval (g z)) := meromorphic_polynomial_comp P hgm
  have hPne := meromorphicOrderAt_polynomial_comp_ne_top lem28_polyP_ne_zero hgm
    hg_tr.not_eventuallyEq_codiscrete_const z₀
  have hD_an : AnalyticAt ℂ (fun z ↦ D.eval (g z)) z₀ := (hg_diff.analyticAt z₀).aeval_polynomial D
  by_cases hDz₀ : D.eval (g z₀) = 0
  · have hgz₀_ne : g z₀ ≠ 0 := fun hg0 ↦ by rw [hg0] at hDz₀; simp [D] at hDz₀
    have hPz₀ : P.eval (g z₀) ≠ 0 := by
      have hPD : P.eval (g z₀) = a * g z₀ ^ 5 + D.eval (g z₀) := by
        dsimp [P, D]; rw [polyP_eval]; simp; ring
      rw [hPD, hDz₀, add_zero]; exact mul_ne_zero ha0 (pow_ne_zero 5 hgz₀_ne)
    have hD_ntop := meromorphicOrderAt_polynomial_comp_ne_top lem28_denPoly_ne_zero hgm
      hg_tr.not_eventuallyEq_codiscrete_const z₀
    have hD_pos : 0 < meromorphicOrderAt (fun z ↦ D.eval (g z)) z₀ := by
      refine lt_of_le_of_ne hD_an.meromorphicOrderAt_nonneg fun h0 ↦ ?_
      have h := hD_an.meromorphicOrderAt_eq; rw [← h0] at h
      exact (hD_an.analyticOrderAt_eq_zero.mp (ENat.map_natCast_eq_zero.mp h.symm)) hDz₀
    have hnum_an : AnalyticAt ℂ (fun z ↦ -(a * g z ^ 5)) z₀ := by
      have hgan := hg_diff.analyticAt z₀; fun_prop
    have hF_neg : meromorphicOrderAt F z₀ < 0 := by
      have hnum_ord : meromorphicOrderAt (fun z ↦ -(a * g z ^ 5)) z₀ = 0 := by
        rw [hnum_an.meromorphicOrderAt_eq, hnum_an.analyticOrderAt_eq_zero.mpr
          (neg_ne_zero.mpr (mul_ne_zero ha0 (pow_ne_zero 5 hgz₀_ne)))]; simp
      rw [show F = (fun z ↦ -(a * g z ^ 5)) / fun z ↦ D.eval (g z) from
          funext fun z ↦ by simp [F, ratW_def, D, pow_one, mul_one],
        meromorphicOrderAt_div hnum_an.meromorphicAt hD_an.meromorphicAt, hnum_ord, zero_sub]
      cases ho : meromorphicOrderAt (fun z ↦ D.eval (g z)) z₀ with
      | top => exact absurd ho hD_ntop
      | coe k =>
        have hk : 0 < k := WithTop.coe_lt_coe.mp (ho ▸ hD_pos)
        exact WithTop.coe_lt_coe.mpr (neg_lt_zero.mpr hk)
    have hpole : 0 < valueMultiplicity F ⊤ z₀ := by
      rw [valueMultiplicity_top_eq_poleMultiplicity, poleMultiplicity_def,
        divisor_apply hFm.meromorphicOn (mem_univ z₀)]
      cases ho : meromorphicOrderAt F z₀ with
      | top => rw [ho] at hF_neg; exact absurd hF_neg (not_lt_of_ge le_top)
      | coe k => rw [WithTop.untop₀_coe]; have := WithTop.coe_lt_coe.mp (ho ▸ hF_neg); omega
    rw [valueMultiplicity_eq_zero_of_ne_of_pos hFm (b := (1 : WithTop ℂ)) WithTop.top_ne_one hpole,
      zeroMultiplicity_eq_zero_of_analyticAt_ne hPm
        ((hg_diff.analyticAt z₀).aeval_polynomial P) hPz₀]
  · set u : ℂ → ℂ := fun z ↦ -(1 : ℂ) / D.eval (g z)
    have hev_eq : (fun z ↦ F z - 1) =ᶠ[𝓝[≠] z₀] u * fun z ↦ P.eval (g z) := by
      filter_upwards [nhdsWithin_le_nhds (hD_an.continuousAt.eventually_ne hDz₀)] with z hz
      rw [show F z - 1 = ratW a (10 / 3) 5 2 5 1 (g z) - 1 from rfl,
        ratW_sub_one_eq _ _ _ _ _ _ (by simpa [D] using hz)]
      dsimp only [Pi.mul_apply, u, P, D]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, pow_one] at hz ⊢
      field_simp [hz]; ring
    have hP_an : AnalyticAt ℂ (fun z ↦ P.eval (g z)) z₀ := by
      simpa using (hg_diff.analyticAt z₀).aeval_polynomial P
    have hu_an : AnalyticAt ℂ u z₀ := analyticAt_const.div hD_an hDz₀
    have hu_ne : u z₀ ≠ 0 := div_ne_zero (by norm_num) hDz₀
    have hord_eq : meromorphicOrderAt (fun z ↦ F z - 1) z₀ =
        meromorphicOrderAt (fun z ↦ P.eval (g z)) z₀ := by
      rw [meromorphicOrderAt_congr hev_eq, meromorphicOrderAt_mul hu_an.meromorphicAt
        hP_an.meromorphicAt, hu_an.meromorphicOrderAt_eq, hu_an.analyticOrderAt_eq_zero.mpr hu_ne]
      simp
    have hcast : (valueMultiplicity F ((1 : ℂ) : WithTop ℂ) z₀ : WithTop ℤ) =
        (zeroMultiplicity (fun z ↦ P.eval (g z)) z₀ : WithTop ℤ) := by
      rw [valueMultiplicity_coe_eq_zeroMultiplicity,
        zeroMultiplicity_eq_meromorphicOrderAt_toNat (hFm.fun_sub (Meromorphic.const 1))
          (hord_eq ▸ hP_an.meromorphicOrderAt_nonneg) (hord_eq ▸ hPne),
        zeroMultiplicity_eq_meromorphicOrderAt_toNat hPm hP_an.meromorphicOrderAt_nonneg hPne,
        hord_eq]
    exact_mod_cast hcast

theorem lem28_polyP_zeroMultiplicity_eq (z : ℂ) :
    zeroMultiplicity (fun w ↦ (polyP (lem28ParamA : ℂ) (10 / 3) 5 2 5 1).eval (lem28Shift w)) z =
      zeroMultiplicity (fun w ↦ (polyP (lem28ParamA : ℂ) (10 / 3) 5 2 5 1).eval (lem28Fn w)) z := by
  set P : ℂ[X] := polyP (lem28ParamA : ℂ) (10 / 3) 5 2 5 1
  set u : ℂ → ℂ :=
    fun w ↦ (lem28ScaleK : ℂ) / ((lem28Alpha : ℂ) * Complex.exp (Complex.exp w)) ^ 6
  rw [show (fun w ↦ P.eval (lem28Shift w)) = fun w ↦ u w * P.eval (lem28Fn w) from
    funext lem28_polyP_eval_shift_eq]
  have hu_diff : Differentiable ℂ (fun w ↦ ((lem28Alpha : ℂ) * Complex.exp (Complex.exp w)) ^ 6) :=
    by fun_prop
  have hu_den_ne : ∀ w : ℂ, ((lem28Alpha : ℂ) * Complex.exp (Complex.exp w)) ^ 6 ≠ 0 := fun w ↦
    pow_ne_zero 6 (mul_ne_zero (Complex.ofReal_ne_zero.mpr lem28Alpha_ne_zero)
      (Complex.exp_ne_zero _))
  have hfm := meromorphic_of_differentiable differentiable_lem28Fn
  exact zeroMultiplicity_mul_nonzero_left
    ((Meromorphic.const _).fun_div (meromorphic_of_differentiable hu_diff))
    (meromorphic_polynomial_comp P hfm) (analyticAt_const.div (hu_diff.analyticAt z) (hu_den_ne z))
    (div_ne_zero (Complex.ofReal_ne_zero.mpr lem28ScaleK_ne_zero) (hu_den_ne z))
    ((differentiable_lem28Fn.analyticAt z).aeval_polynomial P)
    (meromorphicOrderAt_polynomial_comp_ne_top lem28_polyP_ne_zero hfm
      isTranscendental_lem28Fn.not_eventuallyEq_codiscrete_const z)

theorem lem28_polyP_simple_zero {z : ℂ}
    (hz : (polyP (lem28ParamA : ℂ) (10 / 3) 5 2 5 1).eval z = 0) :
    (polyP (lem28ParamA : ℂ) (10 / 3) 5 2 5 1).derivative.eval z ≠ 0 ∧
      (polyP (lem28ParamA : ℂ) (10 / 3) 5 2 5 1).rootMultiplicity z = 1 := by
  set a : ℂ := (lem28ParamA : ℂ); set P : ℂ[X] := polyP a (10 / 3) 5 2 5 1
  have hderiv : P.derivative.eval z ≠ 0 := fun hdz ↦ by
    have hP : a * z ^ 5 + (10 / 3 : ℂ) * z ^ 2 + 5 * z + 2 = 0 := by simpa [P, polyP_eval] using hz
    have hd : 5 * a * z ^ 4 + (20 / 3 : ℂ) * z + 5 = 0 := by
      dsimp [P] at hdz; rw [polyP_def] at hdz
      simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul,
        Polynomial.derivative_X_pow,
        Polynomial.derivative_C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, add_zero] at hdz
      norm_num at hdz; linear_combination hdz
    have hsq : 10 * (z + 1) ^ 2 = 0 := by linear_combination 5 * hP - z * hd
    have hz1 : z = -1 := eq_neg_of_add_eq_zero_left
      (sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left (by norm_num)))
    rw [hz1] at hd
    have ha_eq : (lem28ParamA : ℂ) = ((1 / 3 : ℝ) : ℂ) := by
      dsimp only [a] at hd; push_cast; linear_combination hd / 5
    linarith [Complex.ofReal_injective ha_eq, lem28ParamA_lt_neg_one]
  refine ⟨hderiv, ?_⟩
  have hpos : 0 < P.rootMultiplicity z :=
    (Polynomial.rootMultiplicity_pos lem28_polyP_ne_zero).mpr hz
  have hle : P.rootMultiplicity z ≤ 1 := by
    rw [Polynomial.rootMultiplicity_le_iff lem28_polyP_ne_zero z 1]; rintro ⟨Q, hQ⟩
    rw [show (1 + 1 : ℕ) = 2 by rfl, pow_two, mul_assoc] at hQ
    have hd := congrArg (fun p : ℂ[X] ↦ p.derivative.eval z) hQ
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hd
    exact hderiv hd
  exact le_antisymm hle hpos

end Papers.arxiv_2009_12854
