module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Chesneau, Marko Kostic, Branko
   Malesevic, Bojan Banjac, Yogesh J. Bagul, "New Refinements of Cusa-Huygens inequality",
   arXiv:2009.01688v1, https://arxiv.org/abs/2009.01688, DOI:
   https://doi.org/10.1007/s00025-021-01392-8. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_01688.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Mixed Trigonometric Polynomial Alternative Proofs of Cusa–Huygens Refinements

Formalization of Section 4.3 (*Alternative proofs of main results*) of Christophe Chesneau,
Marko Kostić, Branko Malešević, Bojan Banjac, and Yogesh J. Bagul, *New refinements of
Cusa-Huygens inequality* (`arXiv:2009.01688v1`, `Refinements_Cusa-Huygens__1_.TeX`,
lines 329–562).

Using the Malešević–Makragić / Banjac Mixed Trigonometric Polynomial (MTP) method, the four
refinement bounds of `sin x / x` around `(2 + cos x) / 3` on `(0, π / 2)` are reduced to polynomial
sign problems via alternating Maclaurin approximations of `sin` and `cos` near `0` and `π / 2`,
providing standalone MTP proofs of all four main inequalities together with point counterexamples
documenting the three formula discrepancies in Section 4.3.

## Main declarations

* **Normalized double-sided reformulation and `× x` discrepancy counterexamples**:
  `Papers.arxiv_2009_01688.mtpScale`, `Papers.arxiv_2009_01688.mtpScale_def`,
  `Papers.arxiv_2009_01688.mtpScale_eq_div`, `Papers.arxiv_2009_01688.mtpScale_pos`,
  `Papers.arxiv_2009_01688.cusaHuygensBound_double_iff_mtpScale`,
  `Papers.arxiv_2009_01688.not_literal_mul_self_double_ineq_half`,
  `Papers.arxiv_2009_01688.not_literal_mul_self_upper_ineq_three_halves`.
* **Mixed trigonometric polynomials `f₁, f₂, f₃, f₄` and refinement equivalences**:
  `Papers.arxiv_2009_01688.mtpF1`, `Papers.arxiv_2009_01688.mtpF1_def`,
  `Papers.arxiv_2009_01688.mtpF2`, `Papers.arxiv_2009_01688.mtpF2_def`,
  `Papers.arxiv_2009_01688.mtpF3`, `Papers.arxiv_2009_01688.mtpF3_def`,
  `Papers.arxiv_2009_01688.mtpF3Literal`, `Papers.arxiv_2009_01688.mtpF3Literal_def`,
  `Papers.arxiv_2009_01688.mtpF4`, `Papers.arxiv_2009_01688.mtpF4_def`,
  `Papers.arxiv_2009_01688.mtpF1_pos_iff`, `Papers.arxiv_2009_01688.mtpF2_neg_iff`,
  `Papers.arxiv_2009_01688.mtpF3_pos_iff`, `Papers.arxiv_2009_01688.mtpF4_neg_iff`,
  `Papers.arxiv_2009_01688.mtpF3Literal_three_halves_neg`.
* **Alternating Maclaurin bounds and Case 1 MTP polynomial chain**:
  `Papers.arxiv_2009_01688.mtpP1`, `Papers.arxiv_2009_01688.mtpP1_def`,
  `Papers.arxiv_2009_01688.mtpP2`, `Papers.arxiv_2009_01688.mtpP2_def`,
  `Papers.arxiv_2009_01688.mtpP3`, `Papers.arxiv_2009_01688.mtpP3_def`,
  `Papers.arxiv_2009_01688.taylorSin1`, `Papers.arxiv_2009_01688.taylorSin1_def`,
  `Papers.arxiv_2009_01688.taylorSin7`, `Papers.arxiv_2009_01688.taylorSin7_def`,
  `Papers.arxiv_2009_01688.taylorCos2`, `Papers.arxiv_2009_01688.taylorCos2_def`,
  `Papers.arxiv_2009_01688.taylorCos4`, `Papers.arxiv_2009_01688.taylorCos4_def`,
  `Papers.arxiv_2009_01688.sin_lt_taylorSin1`, `Papers.arxiv_2009_01688.taylorCos2_lt_cos`,
  `Papers.arxiv_2009_01688.cos_lt_taylorCos4`, `Papers.arxiv_2009_01688.taylorSin7_lt_sin`,
  `Papers.arxiv_2009_01688.mtpCase1ZeroPoly`, `Papers.arxiv_2009_01688.mtpCase1ZeroPoly_def`,
  `Papers.arxiv_2009_01688.mtpCase1ZeroPolyLiteral`,
  `Papers.arxiv_2009_01688.mtpCase1ZeroPolyLiteral_def`,
  `Papers.arxiv_2009_01688.mtpCase1ZeroRatPoly`,
  `Papers.arxiv_2009_01688.mtpCase1ZeroRatPoly_def`,
  `Papers.arxiv_2009_01688.mtpCase1_taylor_zero_eq`,
  `Papers.arxiv_2009_01688.mtpCase1ZeroPolyLiteral_one_neg`,
  `Papers.arxiv_2009_01688.mtpF1_gt_mtpCase1ZeroPoly`,
  `Papers.arxiv_2009_01688.mtpCase1ZeroRatPoly_lt_mtpCase1ZeroPoly`,
  `Papers.arxiv_2009_01688.mtpCase1ZeroRatPoly_pos`,
  `Papers.arxiv_2009_01688.mtpCase1HalfPiPoly`,
  `Papers.arxiv_2009_01688.mtpCase1HalfPiPoly_def`,
  `Papers.arxiv_2009_01688.mtpCase1HalfPiRatPoly`,
  `Papers.arxiv_2009_01688.mtpCase1HalfPiRatPoly_def`,
  `Papers.arxiv_2009_01688.mtpCase1_taylor_halfPi_eq`,
  `Papers.arxiv_2009_01688.mtpF1_pi_div_two_sub_gt_mtpCase1HalfPiPoly`,
  `Papers.arxiv_2009_01688.mtpCase1HalfPiRatPoly_lt_mtpCase1HalfPiPoly`,
  `Papers.arxiv_2009_01688.mtpCase1HalfPiRatPoly_pos`,
  `Papers.arxiv_2009_01688.mtpF1_pos`,
  `Papers.arxiv_2009_01688.sin_div_gt_phi1_via_mtp`.
* **Standalone MTP proofs of Cases 2, 3, and 4**:
  `Papers.arxiv_2009_01688.mtpF2_neg`, `Papers.arxiv_2009_01688.sin_div_lt_phi2_via_mtp`,
  `Papers.arxiv_2009_01688.mtpF3_pos`, `Papers.arxiv_2009_01688.sin_div_gt_psi1_via_mtp`,
  `Papers.arxiv_2009_01688.mtpF4_neg`, `Papers.arxiv_2009_01688.sin_div_lt_psi2_via_mtp`.

## Source correspondence

In `Refinements_Cusa-Huygens__1_.TeX` (`arXiv:2009.01688v1`, Section 4.3, lines 329–562,
pp. 11–14):
* Lines 340–355 (normalized double-sided reformulation with `a = 2 / 3 - 2 / π`):
  `Papers.arxiv_2009_01688.mtpScale`, `Papers.arxiv_2009_01688.mtpScale_eq_div`,
  `Papers.arxiv_2009_01688.mtpScale_pos`,
  `Papers.arxiv_2009_01688.cusaHuygensBound_double_iff_mtpScale`,
  `Papers.arxiv_2009_01688.not_literal_mul_self_double_ineq_half`,
  `Papers.arxiv_2009_01688.not_literal_mul_self_upper_ineq_three_halves`.
* Lines 356–476 (Case 1 MTP `f₁(x)` and Taylor polynomial lower bounds on `(0, 1.35)` and
  `(0, 0.36)`): `Papers.arxiv_2009_01688.mtpF1`, `Papers.arxiv_2009_01688.mtpF1_pos_iff`,
  `Papers.arxiv_2009_01688.mtpP1`, `Papers.arxiv_2009_01688.mtpP2`,
  `Papers.arxiv_2009_01688.mtpP3`, `Papers.arxiv_2009_01688.mtpCase1ZeroPoly`,
  `Papers.arxiv_2009_01688.mtpCase1ZeroPolyLiteral`,
  `Papers.arxiv_2009_01688.mtpCase1ZeroRatPoly`,
  `Papers.arxiv_2009_01688.mtpCase1_taylor_zero_eq`,
  `Papers.arxiv_2009_01688.mtpCase1ZeroPolyLiteral_one_neg`,
  `Papers.arxiv_2009_01688.mtpF1_gt_mtpCase1ZeroPoly`,
  `Papers.arxiv_2009_01688.mtpCase1ZeroRatPoly_lt_mtpCase1ZeroPoly`,
  `Papers.arxiv_2009_01688.mtpCase1ZeroRatPoly_pos`,
  `Papers.arxiv_2009_01688.mtpCase1HalfPiPoly`,
  `Papers.arxiv_2009_01688.mtpCase1HalfPiRatPoly`,
  `Papers.arxiv_2009_01688.mtpCase1_taylor_halfPi_eq`,
  `Papers.arxiv_2009_01688.mtpF1_pi_div_two_sub_gt_mtpCase1HalfPiPoly`,
  `Papers.arxiv_2009_01688.mtpCase1HalfPiRatPoly_lt_mtpCase1HalfPiPoly`,
  `Papers.arxiv_2009_01688.mtpCase1HalfPiRatPoly_pos`,
  `Papers.arxiv_2009_01688.mtpF1_pos`, `Papers.arxiv_2009_01688.sin_div_gt_phi1_via_mtp`.
* Lines 478–508 (Case 2 MTP `f₂(x)`): `Papers.arxiv_2009_01688.mtpF2`,
  `Papers.arxiv_2009_01688.mtpF2_neg_iff`, `Papers.arxiv_2009_01688.mtpF2_neg`,
  `Papers.arxiv_2009_01688.sin_div_lt_phi2_via_mtp`.
* Lines 510–532 (Case 3 MTP `f₃(x)`): `Papers.arxiv_2009_01688.mtpF3`,
  `Papers.arxiv_2009_01688.mtpF3Literal`, `Papers.arxiv_2009_01688.mtpF3_pos_iff`,
  `Papers.arxiv_2009_01688.mtpF3Literal_three_halves_neg`, `Papers.arxiv_2009_01688.mtpF3_pos`,
  `Papers.arxiv_2009_01688.sin_div_gt_psi1_via_mtp`.
* Lines 534–560 (Case 4 MTP `f₄(x)`): `Papers.arxiv_2009_01688.mtpF4`,
  `Papers.arxiv_2009_01688.mtpF4_neg_iff`, `Papers.arxiv_2009_01688.mtpF4_neg`,
  `Papers.arxiv_2009_01688.sin_div_lt_psi2_via_mtp`.

## Formalization notes

* Lines 344, 351, 359, 361, 481, 483, 513, 515, 537, and 539 (pp. 11–14) print `(sin x / x) * x`
  in place of `sin x / x`. This typographical discrepancy is witnessed at
  `x = 1 / 2 ∈ (0, π / 2)` for the lower bound by
  `Papers.arxiv_2009_01688.not_literal_mul_self_double_ineq_half` and at
  `x = 3 / 2 ∈ (0, π / 2)` for the upper bound by
  `Papers.arxiv_2009_01688.not_literal_mul_self_upper_ineq_three_halves`, and amended in
  `Papers.arxiv_2009_01688.cusaHuygensBound_double_iff_mtpScale` and
  `Papers.arxiv_2009_01688.mtpF1_pos_iff` through `Papers.arxiv_2009_01688.mtpF4_neg_iff`.
* Lines 397–405 (p. 13) print the symbolic expansion of
  `P₁(x) T_7^{sin,0}(x) + P₂(x) T_4^{cos,0}(x) + P₃(x)` with constants `1 / 480`, `1 / 840`, and
  `1 / 100` in the `x^8`, `x^7`, and `x^6` coefficients instead of `1 / 420`, `π / 840`, and
  `1 / 10` (while the numerical decimal and rational lower bounds on lines 407–436 correspond to
  the true expansion). At `x = 1 ∈ (0, 27 / 20)` the literal polynomial is strictly negative and
  disagrees with the Taylor combination
  (`Papers.arxiv_2009_01688.mtpCase1ZeroPolyLiteral_one_neg`); the amended polynomial is formalized
  as `Papers.arxiv_2009_01688.mtpCase1ZeroPoly`.
* Line 523 (p. 14) prints `f₃(x)` with coefficient `2(π - 3) + 3π` on `sin x`, omitting the factor
  `x` in `2(π - 3) x + 3π`. At `x = 3 / 2 ∈ (0, π / 2)` the literal expression is strictly negative
  (`Papers.arxiv_2009_01688.mtpF3Literal_three_halves_neg`); the amended MTP is formalized as
  `Papers.arxiv_2009_01688.mtpF3`.
-/

@[expose] public section

namespace Papers.arxiv_2009_01688

/-! ### Normalized Double-Sided Reformulation and `× x` Discrepancy Counterexamples -/

/-- Endpoint-matching weight `a = 2 / 3 - 2 / π` used to normalize Cusa–Huygens refinements into
mixed trigonometric polynomial inequalities. -/
noncomputable def mtpScale : ℝ :=
  2 / 3 - 2 / Real.pi

/-- Definitional unfolding of `mtpScale`. -/
theorem mtpScale_def : mtpScale = 2 / 3 - 2 / Real.pi :=
  rfl

/-- Rationalized fraction form `mtpScale = (2 * π - 6) / (3 * π)`. -/
theorem mtpScale_eq_div : mtpScale = (2 * Real.pi - 6) / (3 * Real.pi) := by
  rw [mtpScale_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Strict positivity of `mtpScale`. -/
theorem mtpScale_pos : 0 < mtpScale :=
  two_div_three_sub_two_div_pi_pos

/-- Equivalence between a two-sided `cusaHuygensBound` inequality for `sin x / x` and the
normalized double-sided inequality `-phi x < (sin x / x - (2 + cos x) / 3) / mtpScale < -psi x`. -/
theorem cusaHuygensBound_double_iff_mtpScale {phi psi : ℝ → ℝ} {x : ℝ} :
    (cusaHuygensBound phi x < Real.sin x / x ∧ Real.sin x / x < cusaHuygensBound psi x) ↔
      (-phi x < (Real.sin x / x - (2 + Real.cos x) / 3) / mtpScale ∧
        (Real.sin x / x - (2 + Real.cos x) / 3) / mtpScale < -psi x) := by
  rw [cusaHuygensBound_def, cusaHuygensBound_def, ← mtpScale_def, lt_div_iff₀ mtpScale_pos,
    div_lt_iff₀ mtpScale_pos]
  constructor <;> intro h <;> constructor <;> linarith

/-- Counterexample at `x = 1 / 2 ∈ (0, π / 2)` showing that replacing `sin x / x` by
`(sin x / x) * x` falsifies the `phi1` lower inequality. -/
theorem not_literal_mul_self_double_ineq_half :
    (1 / 2 : ℝ) ∈ Set.Ioo 0 (Real.pi / 2) ∧
      ¬ ((2 + Real.cos (1 / 2)) / 3 - mtpScale * phi1 (1 / 2) <
          (Real.sin (1 / 2) / (1 / 2)) * (1 / 2)) := by
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
  refine ⟨hmem, ?_⟩
  have hcos_lt : Real.cos (Real.pi / 3) < Real.cos (1 / 2) :=
    Real.strictAntiOn_cos
      ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2), (by linarith [Real.pi_gt_three] : (1 / 2 : ℝ) ≤ Real.pi)⟩
      ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_gt_three])
  rw [Real.cos_pi_div_three] at hcos_lt
  have hphi_lt : phi1 (1 / 2) < 1 := phi1_lt_one hmem
  have hscale_lt : mtpScale < 1 / 6 := by
    rw [mtpScale_def]
    have hpi_inv : 2 / 4 < 2 / Real.pi :=
      div_lt_div_of_pos_left (by norm_num) Real.pi_pos Real.pi_lt_four
    linarith
  have hprod_lt : mtpScale * phi1 (1 / 2) < 1 / 6 := by
    nlinarith [mtpScale_pos, phi1_pos hmem]
  have hsin_lt : Real.sin (1 / 2) < 1 / 2 := Real.sin_lt (by norm_num)
  have hsimp : (Real.sin (1 / 2) / (1 / 2)) * (1 / 2) = Real.sin (1 / 2) := by ring
  linarith

/-- Counterexample at `x = 3 / 2 ∈ (0, π / 2)` showing that replacing `sin x / x` by
`(sin x / x) * x` falsifies the `phi2` upper inequality. -/
theorem not_literal_mul_self_upper_ineq_three_halves :
    (3 / 2 : ℝ) ∈ Set.Ioo 0 (Real.pi / 2) ∧
      ¬ ((Real.sin (3 / 2) / (3 / 2)) * (3 / 2) <
          (2 + Real.cos (3 / 2)) / 3 - mtpScale * phi2 (3 / 2)) := by
  have hmem : (3 / 2 : ℝ) ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
  refine ⟨hmem, ?_⟩
  have hcos : Real.cos (3 / 2) < Real.cos (Real.pi / 3) :=
    Real.strictAntiOn_cos ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ (by linarith [Real.pi_lt_four])
  rw [Real.cos_pi_div_three] at hcos
  have hsin_gt : 5 / 6 < Real.sin (3 / 2) := by
    have hgt : Real.sin (Real.pi / 3) < Real.sin (3 / 2) :=
      Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], hmem.2.le⟩
        (by linarith [Real.pi_lt_four])
    rw [Real.sin_pi_div_three] at hgt
    have hsq : (5 / 3 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    have hsqrt : 5 / 3 < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
    linarith
  have hprod_pos : 0 < mtpScale * phi2 (3 / 2) := mul_pos mtpScale_pos (phi2_pos hmem)
  have hsimp : (Real.sin (3 / 2) / (3 / 2)) * (3 / 2) = Real.sin (3 / 2) := by ring
  linarith

/-! ### Alternating Maclaurin Bounds for `sin` and `cos` -/

private lemma pos_of_hasDerivAt_pos (g g' : ℝ → ℝ) (h0 : g 0 = 0)
    (hd : ∀ t : ℝ, HasDerivAt g (g' t) t) (hpos : ∀ t : ℝ, 0 < t → 0 < g' t) {x : ℝ}
    (hx : 0 < x) : 0 < g x := by
  have hmono : StrictMonoOn g (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) fun t ht ↦ by
      rw [interior_Ici] at ht
      rw [(hd t).deriv]
      exact hpos t ht
  rw [← h0]
  exact hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx.le hx

/-- Degree-1 Maclaurin polynomial `T_1^{sin,0}(x) = x` of `sin` at `0`. -/
def taylorSin1 (x : ℝ) : ℝ :=
  x

/-- Definitional unfolding of `taylorSin1`. -/
theorem taylorSin1_def (x : ℝ) : taylorSin1 x = x :=
  rfl

/-- Degree-7 Maclaurin polynomial `T_7^{sin,0}(x) = x - x^3 / 6 + x^5 / 120 - x^7 / 5040`
of `sin` at `0`. -/
noncomputable def taylorSin7 (x : ℝ) : ℝ :=
  x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040

/-- Definitional unfolding of `taylorSin7`. -/
theorem taylorSin7_def (x : ℝ) :
    taylorSin7 x = x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 :=
  rfl

/-- Degree-2 Maclaurin polynomial `T_2^{cos,0}(x) = 1 - x^2 / 2` of `cos` at `0`. -/
noncomputable def taylorCos2 (x : ℝ) : ℝ :=
  1 - x ^ 2 / 2

/-- Definitional unfolding of `taylorCos2`. -/
theorem taylorCos2_def (x : ℝ) : taylorCos2 x = 1 - x ^ 2 / 2 :=
  rfl

/-- Degree-4 Maclaurin polynomial `T_4^{cos,0}(x) = 1 - x^2 / 2 + x^4 / 24` of `cos` at `0`. -/
noncomputable def taylorCos4 (x : ℝ) : ℝ :=
  1 - x ^ 2 / 2 + x ^ 4 / 24

/-- Definitional unfolding of `taylorCos4`. -/
theorem taylorCos4_def (x : ℝ) : taylorCos4 x = 1 - x ^ 2 / 2 + x ^ 4 / 24 :=
  rfl

/-- Strict Maclaurin upper bound `sin x < taylorSin1 x` for `0 < x`. -/
theorem sin_lt_taylorSin1 {x : ℝ} (hx : 0 < x) : Real.sin x < taylorSin1 x := by
  rw [taylorSin1_def]
  exact Real.sin_lt hx

/-- Strict Maclaurin lower bound `taylorCos2 x < cos x` for `0 < x`. -/
theorem taylorCos2_lt_cos {x : ℝ} (hx : 0 < x) : taylorCos2 x < Real.cos x := by
  suffices h : 0 < Real.cos x - taylorCos2 x by linarith
  refine pos_of_hasDerivAt_pos (fun s ↦ Real.cos s - taylorCos2 s) (fun s ↦ s - Real.sin s)
    (by norm_num [taylorCos2_def]) (fun t ↦ ?_) (fun t ht ↦ sub_pos.mpr (Real.sin_lt ht)) hx
  have hp2 : HasDerivAt taylorCos2 (-t) t := by
    unfold taylorCos2
    exact ((hasDerivAt_const t 1).sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv
      (by push_cast; ring)
  exact ((Real.hasDerivAt_cos t).sub hp2).congr_deriv (by ring)

private lemma taylorSin3_lt_sin {x : ℝ} (hx : 0 < x) : x - x ^ 3 / 6 < Real.sin x := by
  suffices h : 0 < Real.sin x - (x - x ^ 3 / 6) by linarith
  refine pos_of_hasDerivAt_pos (fun s ↦ Real.sin s - (s - s ^ 3 / 6))
    (fun s ↦ Real.cos s - taylorCos2 s) (by norm_num) (fun t ↦ ?_)
    (fun t ht ↦ sub_pos.mpr (taylorCos2_lt_cos ht)) hx
  have hp3 : HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 6) (taylorCos2 t) t :=
    ((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).congr_deriv
      (by rw [taylorCos2_def]; push_cast; ring)
  exact (Real.hasDerivAt_sin t).sub hp3

/-- Strict Maclaurin upper bound `cos x < taylorCos4 x` for `0 < x`. -/
theorem cos_lt_taylorCos4 {x : ℝ} (hx : 0 < x) : Real.cos x < taylorCos4 x := by
  suffices h : 0 < taylorCos4 x - Real.cos x by linarith
  refine pos_of_hasDerivAt_pos (fun s ↦ taylorCos4 s - Real.cos s)
    (fun s ↦ Real.sin s - (s - s ^ 3 / 6)) (by norm_num [taylorCos4_def]) (fun t ↦ ?_)
    (fun t ht ↦ sub_pos.mpr (taylorSin3_lt_sin ht)) hx
  have hp4 : HasDerivAt taylorCos4 (-(t - t ^ 3 / 6)) t := by
    unfold taylorCos4
    exact (((hasDerivAt_const t 1).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 4 t).div_const 24)).congr_deriv (by push_cast; ring)
  exact (hp4.sub (Real.hasDerivAt_cos t)).congr_deriv (by ring)

private lemma sin_lt_taylorSin5 {x : ℝ} (hx : 0 < x) :
    Real.sin x < x - x ^ 3 / 6 + x ^ 5 / 120 := by
  suffices h : 0 < (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x by linarith
  refine pos_of_hasDerivAt_pos (fun s ↦ (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s)
    (fun s ↦ taylorCos4 s - Real.cos s) (by norm_num) (fun t ↦ ?_)
    (fun t ht ↦ sub_pos.mpr (cos_lt_taylorCos4 ht)) hx
  have hp5 : HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 6 + s ^ 5 / 120) (taylorCos4 t) t :=
    (((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
      ((hasDerivAt_pow 5 t).div_const 120)).congr_deriv
      (by rw [taylorCos4_def]; push_cast; ring)
  exact hp5.sub (Real.hasDerivAt_sin t)

private lemma taylorCos6_lt_cos {x : ℝ} (hx : 0 < x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 < Real.cos x := by
  suffices h : 0 < Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) by linarith
  refine pos_of_hasDerivAt_pos (fun s ↦ Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720))
    (fun s ↦ (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s) (by norm_num) (fun t ↦ ?_)
    (fun t ht ↦ sub_pos.mpr (sin_lt_taylorSin5 ht)) hx
  have hp6 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)
      (-(t - t ^ 3 / 6 + t ^ 5 / 120)) t :=
    ((((hasDerivAt_const t 1).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 4 t).div_const 24)).sub
      ((hasDerivAt_pow 6 t).div_const 720)).congr_deriv (by push_cast; ring)
  exact ((Real.hasDerivAt_cos t).sub hp6).congr_deriv (by ring)

/-- Strict Maclaurin lower bound `taylorSin7 x < sin x` for `0 < x`. -/
theorem taylorSin7_lt_sin {x : ℝ} (hx : 0 < x) : taylorSin7 x < Real.sin x := by
  suffices h : 0 < Real.sin x - taylorSin7 x by linarith
  refine pos_of_hasDerivAt_pos (fun s ↦ Real.sin s - taylorSin7 s)
    (fun s ↦ Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720))
    (by norm_num [taylorSin7_def]) (fun t ↦ ?_)
    (fun t ht ↦ sub_pos.mpr (taylorCos6_lt_cos ht)) hx
  have hp7 : HasDerivAt taylorSin7 (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) t := by
    unfold taylorSin7
    exact ((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
      ((hasDerivAt_pow 5 t).div_const 120)).sub
      ((hasDerivAt_pow 7 t).div_const 5040)).congr_deriv (by push_cast; ring)
  exact (Real.hasDerivAt_sin t).sub hp7

/-! ### Mixed Trigonometric Polynomials `f₁, f₂, f₃, f₄` and Exact Equivalences -/

/-- Case 1 mixed trigonometric polynomial `f₁(x)` associated with the lower refinement `phi1`. -/
noncomputable def mtpF1 (x : ℝ) : ℝ :=
  ((-4 * Real.pi + 12) * x + 3 * Real.pi ^ 2 - 6 * Real.pi) * Real.sin x -
    Real.pi * (Real.pi - 2) * x * Real.cos x +
    x * ((4 * Real.pi - 12) * x - 2 * Real.pi ^ 2 + 4 * Real.pi)

/-- Definitional unfolding of `mtpF1`. -/
theorem mtpF1_def (x : ℝ) :
    mtpF1 x =
      ((-4 * Real.pi + 12) * x + 3 * Real.pi ^ 2 - 6 * Real.pi) * Real.sin x -
        Real.pi * (Real.pi - 2) * x * Real.cos x +
        x * ((4 * Real.pi - 12) * x - 2 * Real.pi ^ 2 + 4 * Real.pi) :=
  rfl

/-- Case 2 mixed trigonometric polynomial `f₂(x)` associated with the upper refinement `phi2`. -/
noncomputable def mtpF2 (x : ℝ) : ℝ :=
  -8 * x * (Real.pi - 3) * Real.cos x ^ 2 -
    Real.pi * x * (Real.pi - 2) ^ 2 * Real.cos x +
    ((-16 * Real.pi + 48) * x ^ 2 + 3 * Real.pi * (Real.pi - 2) ^ 2) * Real.sin x -
    2 * Real.pi ^ 3 * x + 8 * Real.pi * x ^ 3 + 8 * Real.pi ^ 2 * x - 24 * x ^ 3 - 24 * x

/-- Definitional unfolding of `mtpF2`. -/
theorem mtpF2_def (x : ℝ) :
    mtpF2 x =
      -8 * x * (Real.pi - 3) * Real.cos x ^ 2 -
        Real.pi * x * (Real.pi - 2) ^ 2 * Real.cos x +
        ((-16 * Real.pi + 48) * x ^ 2 + 3 * Real.pi * (Real.pi - 2) ^ 2) * Real.sin x -
        2 * Real.pi ^ 3 * x + 8 * Real.pi * x ^ 3 + 8 * Real.pi ^ 2 * x - 24 * x ^ 3 - 24 * x :=
  rfl

/-- Case 3 mixed trigonometric polynomial `f₃(x)` associated with the lower refinement `psi1`,
incorporating the repaired `2 * (π - 3) * x + 3 * π` coefficient of `sin x`. -/
noncomputable def mtpF3 (x : ℝ) : ℝ :=
  (2 * (Real.pi - 3) * x + 3 * Real.pi) * Real.sin x +
    x * (-2 * (Real.pi - 3) * x - Real.pi) * Real.cos x - 2 * Real.pi * x

/-- Definitional unfolding of `mtpF3`. -/
theorem mtpF3_def (x : ℝ) :
    mtpF3 x =
      (2 * (Real.pi - 3) * x + 3 * Real.pi) * Real.sin x +
        x * (-2 * (Real.pi - 3) * x - Real.pi) * Real.cos x - 2 * Real.pi * x :=
  rfl

/-- Unrepaired Case 3 expression printed with `2 * (π - 3) + 3 * π` as the coefficient of `sin x`
in place of `2 * (π - 3) * x + 3 * π`. -/
noncomputable def mtpF3Literal (x : ℝ) : ℝ :=
  (2 * (Real.pi - 3) + 3 * Real.pi) * Real.sin x +
    x * (-2 * (Real.pi - 3) * x - Real.pi) * Real.cos x - 2 * Real.pi * x

/-- Definitional unfolding of `mtpF3Literal`. -/
theorem mtpF3Literal_def (x : ℝ) :
    mtpF3Literal x =
      (2 * (Real.pi - 3) + 3 * Real.pi) * Real.sin x +
        x * (-2 * (Real.pi - 3) * x - Real.pi) * Real.cos x - 2 * Real.pi * x :=
  rfl

/-- Case 4 mixed trigonometric polynomial `f₄(x)` associated with the upper refinement `psi2`. -/
noncomputable def mtpF4 (x : ℝ) : ℝ :=
  -4 * x ^ 2 * (Real.pi - 3) * Real.sin x * Real.cos x + 3 * Real.pi * Real.sin x +
    2 * x * (x ^ 2 - 1) * (Real.pi - 3) * Real.cos x ^ 2 - Real.pi * x * Real.cos x - 6 * x

/-- Definitional unfolding of `mtpF4`. -/
theorem mtpF4_def (x : ℝ) :
    mtpF4 x =
      -4 * x ^ 2 * (Real.pi - 3) * Real.sin x * Real.cos x + 3 * Real.pi * Real.sin x +
        2 * x * (x ^ 2 - 1) * (Real.pi - 3) * Real.cos x ^ 2 -
        Real.pi * x * Real.cos x - 6 * x :=
  rfl

private lemma mul_neg_iff_of_pos {a b : ℝ} (ha : 0 < a) : a * b < 0 ↔ b < 0 :=
  ⟨fun hab ↦ by contrapose! hab; exact mul_nonneg ha.le hab, mul_neg_of_pos_of_neg ha⟩

/-- On `(0, π / 2)`, `0 < mtpF1 x` is equivalent to the `phi1` lower refinement of `sin x / x`. -/
theorem mtpF1_pos_iff {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < mtpF1 x ↔
      (2 + Real.cos x) / 3 - (2 / 3 - 2 / Real.pi) * phi1 x < Real.sin x / x := by
  have hx_ne : x ≠ 0 := hx.1.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hp2_pos : 0 < Real.pi - 2 := by linarith [Real.pi_gt_three]
  have hp2_ne : Real.pi / 2 - 1 ≠ 0 := by linarith [Real.pi_gt_three]
  have hfac_pos : 0 < 3 * x * Real.pi * (Real.pi - 2) := by positivity [hx.1, Real.pi_pos]
  have hid : mtpF1 x =
      3 * x * Real.pi * (Real.pi - 2) *
        (Real.sin x / x - ((2 + Real.cos x) / 3 - (2 / 3 - 2 / Real.pi) * phi1 x)) := by
    rw [mtpF1_def, phi1_def]
    field_simp [hx_ne, hpi_ne, hp2_ne]
    ring
  rw [hid, mul_pos_iff_of_pos_left hfac_pos, sub_pos]

/-- On `(0, π / 2)`, `mtpF2 x < 0` is equivalent to the `phi2` upper refinement of `sin x / x`. -/
theorem mtpF2_neg_iff {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    mtpF2 x < 0 ↔
      Real.sin x / x < (2 + Real.cos x) / 3 - (2 / 3 - 2 / Real.pi) * phi2 x := by
  have hx_ne : x ≠ 0 := hx.1.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hp2_pos : 0 < Real.pi - 2 := by linarith [Real.pi_gt_three]
  have hp2_ne : Real.pi / 2 - 1 ≠ 0 := by linarith [Real.pi_gt_three]
  have hfac_pos : 0 < 3 * x * Real.pi * (Real.pi - 2) ^ 2 := by positivity [hx.1, Real.pi_pos]
  have hcos_sq : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
  have hid : mtpF2 x =
      3 * x * Real.pi * (Real.pi - 2) ^ 2 *
        (Real.sin x / x - ((2 + Real.cos x) / 3 - (2 / 3 - 2 / Real.pi) * phi2 x)) := by
    rw [mtpF2_def, phi2_def, hcos_sq]
    field_simp [hx_ne, hpi_ne, hp2_ne]
    ring
  rw [hid, mul_neg_iff_of_pos hfac_pos, sub_neg]

/-- On `(0, π / 2)`, `0 < mtpF3 x` is equivalent to the `psi1` lower refinement of `sin x / x`. -/
theorem mtpF3_pos_iff {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < mtpF3 x ↔
      (2 + Real.cos x) / 3 - (2 / 3 - 2 / Real.pi) * psi1 x < Real.sin x / x := by
  have hx_ne : x ≠ 0 := hx.1.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hfac_pos : 0 < 3 * x * Real.pi := by positivity [hx.1, Real.pi_pos]
  have hid : mtpF3 x =
      3 * x * Real.pi *
        (Real.sin x / x - ((2 + Real.cos x) / 3 - (2 / 3 - 2 / Real.pi) * psi1 x)) := by
    rw [mtpF3_def, psi1_def]
    field_simp [hx_ne, hpi_ne]
    ring
  rw [hid, mul_pos_iff_of_pos_left hfac_pos, sub_pos]

/-- On `(0, π / 2)`, `mtpF4 x < 0` is equivalent to the `psi2` upper refinement of `sin x / x`. -/
theorem mtpF4_neg_iff {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    mtpF4 x < 0 ↔
      Real.sin x / x < (2 + Real.cos x) / 3 - (2 / 3 - 2 / Real.pi) * psi2 x := by
  have hx_ne : x ≠ 0 := hx.1.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hfac_pos : 0 < 3 * x * Real.pi := by positivity [hx.1, Real.pi_pos]
  have hcos_sq : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
  have hid : mtpF4 x =
      3 * x * Real.pi *
        (Real.sin x / x - ((2 + Real.cos x) / 3 - (2 / 3 - 2 / Real.pi) * psi2 x)) := by
    rw [mtpF4_def, psi2_def]
    field_simp [hx_ne, hpi_ne]
    rw [sub_sq, mul_pow, hcos_sq]
    ring
  rw [hid, mul_neg_iff_of_pos hfac_pos, sub_neg]

/-- Counterexample at `x = 3 / 2 ∈ (0, π / 2)` showing that `mtpF3Literal` is strictly negative
when the factor `x` in `2 * (π - 3) * x` is omitted. -/
theorem mtpF3Literal_three_halves_neg :
    (3 / 2 : ℝ) ∈ Set.Ioo 0 (Real.pi / 2) ∧ mtpF3Literal (3 / 2) < 0 := by
  have hmem : (3 / 2 : ℝ) ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
  refine ⟨hmem, ?_⟩
  rw [mtpF3Literal_def]
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  let u : ℝ := Real.pi / 2 - 3 / 2
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have hu_lo : (7079 / 100000 : ℝ) < u := by dsimp only [u]; linarith
  have hu_hi : u < (708 / 10000 : ℝ) := by dsimp only [u]; linarith
  have hu3_hi : u ^ 3 < (708 / 10000 : ℝ) ^ 3 := pow_lt_pow_left₀ hu_hi hu_pos.le (by norm_num)
  have hcos_eq : Real.cos (3 / 2) = Real.sin u := by
    dsimp only [u]
    rw [← Real.cos_pi_div_two_sub]
    ring_nf
  have hsin_u : u - u ^ 3 / 6 < Real.sin u := taylorSin3_lt_sin hu_pos
  have hcos_lb : (707 / 10000 : ℝ) < Real.cos (3 / 2) := by
    rw [hcos_eq]
    linarith only [hu_lo, hu3_hi, hsin_u]
  have hsin_ub : Real.sin (3 / 2) ≤ 1 := Real.sin_le_one (3 / 2)
  nlinarith only [hpi_lo, hpi_hi, hcos_lb, hsin_ub]

/-! ### Standalone Taylor-Polynomial Proof of Case 1 (`mtpF1_pos`) -/

/-- Coefficient polynomial `P₁(x) = (-4 * π + 12) * x + 3 * π^2 - 6 * π` of `sin x` in `mtpF1`. -/
noncomputable def mtpP1 (x : ℝ) : ℝ :=
  (-4 * Real.pi + 12) * x + 3 * Real.pi ^ 2 - 6 * Real.pi

/-- Definitional unfolding of `mtpP1`. -/
theorem mtpP1_def (x : ℝ) :
    mtpP1 x = (-4 * Real.pi + 12) * x + 3 * Real.pi ^ 2 - 6 * Real.pi :=
  rfl

/-- Coefficient polynomial `P₂(x) = -π * (π - 2) * x` of `cos x` in `mtpF1`. -/
noncomputable def mtpP2 (x : ℝ) : ℝ :=
  -Real.pi * (Real.pi - 2) * x

/-- Definitional unfolding of `mtpP2`. -/
theorem mtpP2_def (x : ℝ) : mtpP2 x = -Real.pi * (Real.pi - 2) * x :=
  rfl

/-- Algebraic polynomial part `P₃(x) = x * ((4 * π - 12) * x - 2 * π^2 + 4 * π)` of `mtpF1`. -/
noncomputable def mtpP3 (x : ℝ) : ℝ :=
  x * ((4 * Real.pi - 12) * x - 2 * Real.pi ^ 2 + 4 * Real.pi)

/-- Definitional unfolding of `mtpP3`. -/
theorem mtpP3_def (x : ℝ) :
    mtpP3 x = x * ((4 * Real.pi - 12) * x - 2 * Real.pi ^ 2 + 4 * Real.pi) :=
  rfl

private lemma mtpF1_eq_mtpP (x : ℝ) :
    mtpF1 x = mtpP1 x * Real.sin x + mtpP2 x * Real.cos x + mtpP3 x := by
  rw [mtpF1_def, mtpP1_def, mtpP2_def, mtpP3_def]
  ring

private lemma mtpP1_pos_of_le_pi_div_two {x : ℝ} (hx : x ≤ Real.pi / 2) : 0 < mtpP1 x := by
  rw [mtpP1_def]
  nlinarith [Real.pi_gt_three]

private lemma mtpP2_neg_of_pos {x : ℝ} (hx : 0 < x) : mtpP2 x < 0 := by
  rw [mtpP2_def]
  have hp2 : 0 < Real.pi - 2 := by linarith [Real.pi_gt_three]
  linarith [mul_pos (mul_pos Real.pi_pos hp2) hx]

/-- Repaired degree-8 symbolic polynomial equal to
`mtpP1 x * taylorSin7 x + mtpP2 x * taylorCos4 x + mtpP3 x`. -/
noncomputable def mtpCase1ZeroPoly (x : ℝ) : ℝ :=
  (Real.pi / 1260 - 1 / 420) * x ^ 8 +
    (-Real.pi ^ 2 / 1680 + Real.pi / 840) * x ^ 7 +
    (-Real.pi / 30 + 1 / 10) * x ^ 6 +
    (-Real.pi ^ 2 / 60 + Real.pi / 30) * x ^ 5 +
    (2 * Real.pi / 3 - 2) * x ^ 4

/-- Definitional unfolding of `mtpCase1ZeroPoly`. -/
theorem mtpCase1ZeroPoly_def (x : ℝ) :
    mtpCase1ZeroPoly x =
      (Real.pi / 1260 - 1 / 420) * x ^ 8 +
        (-Real.pi ^ 2 / 1680 + Real.pi / 840) * x ^ 7 +
        (-Real.pi / 30 + 1 / 10) * x ^ 6 +
        (-Real.pi ^ 2 / 60 + Real.pi / 30) * x ^ 5 +
        (2 * Real.pi / 3 - 2) * x ^ 4 :=
  rfl

/-- Unrepaired degree-8 polynomial printed with constants `1 / 480`, `1 / 840`, and `1 / 100`
in place of `1 / 420`, `π / 840`, and `1 / 10`. -/
noncomputable def mtpCase1ZeroPolyLiteral (x : ℝ) : ℝ :=
  (Real.pi / 1260 - 1 / 480) * x ^ 8 +
    (-Real.pi ^ 2 / 1680 + 1 / 840) * x ^ 7 +
    (-Real.pi / 30 + 1 / 100) * x ^ 6 +
    (-Real.pi ^ 2 / 60 + Real.pi / 30) * x ^ 5 +
    (2 * Real.pi / 3 - 2) * x ^ 4

/-- Definitional unfolding of `mtpCase1ZeroPolyLiteral`. -/
theorem mtpCase1ZeroPolyLiteral_def (x : ℝ) :
    mtpCase1ZeroPolyLiteral x =
      (Real.pi / 1260 - 1 / 480) * x ^ 8 +
        (-Real.pi ^ 2 / 1680 + 1 / 840) * x ^ 7 +
        (-Real.pi / 30 + 1 / 100) * x ^ 6 +
        (-Real.pi ^ 2 / 60 + Real.pi / 30) * x ^ 5 +
        (2 * Real.pi / 3 - 2) * x ^ 4 :=
  rfl

/-- Rational-coefficient degree-8 polynomial lower bound for `mtpCase1ZeroPoly`
on `(0, 27 / 20)`. -/
noncomputable def mtpCase1ZeroRatPoly (x : ℝ) : ℝ :=
  (7 / 62500) * x ^ 8 - (107 / 50000) * x ^ 7 - (59 / 12500) * x ^ 6 -
    (299 / 5000) * x ^ 5 + (943 / 10000) * x ^ 4

/-- Definitional unfolding of `mtpCase1ZeroRatPoly`. -/
theorem mtpCase1ZeroRatPoly_def (x : ℝ) :
    mtpCase1ZeroRatPoly x =
      (7 / 62500) * x ^ 8 - (107 / 50000) * x ^ 7 - (59 / 12500) * x ^ 6 -
        (299 / 5000) * x ^ 5 + (943 / 10000) * x ^ 4 :=
  rfl

/-- Exact polynomial identity expanding
`mtpP1 x * taylorSin7 x + mtpP2 x * taylorCos4 x + mtpP3 x` into `mtpCase1ZeroPoly x`. -/
theorem mtpCase1_taylor_zero_eq (x : ℝ) :
    mtpP1 x * taylorSin7 x + mtpP2 x * taylorCos4 x + mtpP3 x = mtpCase1ZeroPoly x := by
  rw [mtpP1_def, mtpP2_def, mtpP3_def, taylorSin7_def, taylorCos4_def, mtpCase1ZeroPoly_def]
  ring

/-- Counterexample at `x = 1 ∈ (0, 27 / 20)` showing that `mtpCase1ZeroPolyLiteral 1 < 0` and
that `mtpCase1ZeroPolyLiteral` does not equal the Taylor combination
`mtpP1 1 * taylorSin7 1 + mtpP2 1 * taylorCos4 1 + mtpP3 1`. -/
theorem mtpCase1ZeroPolyLiteral_one_neg :
    (1 : ℝ) ∈ Set.Ioo 0 (27 / 20) ∧
      mtpCase1ZeroPolyLiteral 1 < 0 ∧
      mtpP1 1 * taylorSin7 1 + mtpP2 1 * taylorCos4 1 + mtpP3 1 ≠ mtpCase1ZeroPolyLiteral 1 := by
  have hmem : (1 : ℝ) ∈ Set.Ioo 0 (27 / 20) := by constructor <;> norm_num
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hlit : mtpCase1ZeroPolyLiteral 1 < 0 := by
    rw [mtpCase1ZeroPolyLiteral_def]
    nlinarith only [hpi_lo, hpi_hi]
  have hrep : 0 < mtpCase1ZeroPoly 1 := by
    rw [mtpCase1ZeroPoly_def]
    nlinarith only [hpi_lo, hpi_hi]
  refine ⟨hmem, hlit, ?_⟩
  rw [mtpCase1_taylor_zero_eq]
  linarith

/-- On `(0, π / 2)`, `mtpF1 x` strictly exceeds `mtpCase1ZeroPoly x`. -/
theorem mtpF1_gt_mtpCase1ZeroPoly {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    mtpCase1ZeroPoly x < mtpF1 x := by
  rw [← mtpCase1_taylor_zero_eq, mtpF1_eq_mtpP]
  have ht1 : mtpP1 x * taylorSin7 x < mtpP1 x * Real.sin x :=
    mul_lt_mul_of_pos_left (taylorSin7_lt_sin hx.1) (mtpP1_pos_of_le_pi_div_two hx.2.le)
  have ht2 : mtpP2 x * taylorCos4 x < mtpP2 x * Real.cos x :=
    mul_lt_mul_of_neg_left (cos_lt_taylorCos4 hx.1) (mtpP2_neg_of_pos hx.1)
  linarith

/-- Coefficientwise rational lower bound `mtpCase1ZeroRatPoly x < mtpCase1ZeroPoly x`
for all `0 < x`. -/
theorem mtpCase1ZeroRatPoly_lt_mtpCase1ZeroPoly {x : ℝ} (hx : 0 < x) :
    mtpCase1ZeroRatPoly x < mtpCase1ZeroPoly x := by
  rw [mtpCase1ZeroRatPoly_def, mtpCase1ZeroPoly_def]
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hp2_hi : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by norm_num)
  have hc8 : (7 / 62500 : ℝ) < Real.pi / 1260 - 1 / 420 := by linarith only [hpi_lo]
  have hc7 : (-107 / 50000 : ℝ) < -Real.pi ^ 2 / 1680 + Real.pi / 840 := by
    linarith only [hpi_lo, hp2_hi]
  have hc6 : (-59 / 12500 : ℝ) < -Real.pi / 30 + 1 / 10 := by linarith only [hpi_hi]
  have hc5 : (-299 / 5000 : ℝ) < -Real.pi ^ 2 / 60 + Real.pi / 30 := by
    linarith only [hpi_lo, hp2_hi]
  have hc4 : (943 / 10000 : ℝ) < 2 * Real.pi / 3 - 2 := by linarith only [hpi_lo]
  linarith [mul_lt_mul_of_pos_right hc8 (pow_pos hx 8),
    mul_lt_mul_of_pos_right hc7 (pow_pos hx 7), mul_lt_mul_of_pos_right hc6 (pow_pos hx 6),
    mul_lt_mul_of_pos_right hc5 (pow_pos hx 5), mul_lt_mul_of_pos_right hc4 (pow_pos hx 4)]

/-- Strict positivity of `mtpCase1ZeroRatPoly x` throughout `(0, 27 / 20)`. -/
theorem mtpCase1ZeroRatPoly_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 (27 / 20)) :
    0 < mtpCase1ZeroRatPoly x := by
  have hx0 : 0 < x := hx.1
  have hfac : mtpCase1ZeroRatPoly x =
      x ^ 4 * ((7 / 62500) * x ^ 4 - (107 / 50000) * x ^ 3 -
        (59 / 12500) * x ^ 2 - (299 / 5000) * x + 943 / 10000) := by
    rw [mtpCase1ZeroRatPoly_def]
    ring
  rw [hfac]
  refine mul_pos (pow_pos hx0 4) ?_
  rcases le_or_gt x (13 / 10) with hle | hgt
  · have h4 : 0 ≤ x ^ 4 := by positivity
    have h2 : x ^ 2 ≤ (13 / 10) ^ 2 := pow_le_pow_left₀ hx0.le hle 2
    have h3 : x ^ 3 ≤ (13 / 10) ^ 3 := pow_le_pow_left₀ hx0.le hle 3
    linarith only [hle, h4, h2, h3]
  · have hx_hi : x < 27 / 20 := hx.2
    have h4_lo : (13 / 10 : ℝ) ^ 4 < x ^ 4 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    have h2_hi : x ^ 2 < (27 / 20) ^ 2 := pow_lt_pow_left₀ hx_hi hx0.le (by norm_num)
    have h3_hi : x ^ 3 < (27 / 20) ^ 3 := pow_lt_pow_left₀ hx_hi hx0.le (by norm_num)
    linarith only [hx_hi, h4_lo, h2_hi, h3_hi]

/-- Degree-3 symbolic polynomial equal to
`mtpP1 (π / 2 - x) * taylorCos2 x + mtpP2 (π / 2 - x) * taylorSin1 x + mtpP3 (π / 2 - x)`. -/
noncomputable def mtpCase1HalfPiPoly (x : ℝ) : ℝ :=
  (-2 * Real.pi + 6) * x ^ 3 +
    (Real.pi ^ 2 / 2 + 2 * Real.pi - 12) * x ^ 2 +
    (-Real.pi ^ 3 / 2 - Real.pi ^ 2 + 12 * Real.pi - 12) * x

/-- Definitional unfolding of `mtpCase1HalfPiPoly`. -/
theorem mtpCase1HalfPiPoly_def (x : ℝ) :
    mtpCase1HalfPiPoly x =
      (-2 * Real.pi + 6) * x ^ 3 +
        (Real.pi ^ 2 / 2 + 2 * Real.pi - 12) * x ^ 2 +
        (-Real.pi ^ 3 / 2 - Real.pi ^ 2 + 12 * Real.pi - 12) * x :=
  rfl

/-- Rational-coefficient cubic lower bound for `mtpCase1HalfPiPoly` on `(0, 9 / 25)`. -/
noncomputable def mtpCase1HalfPiRatPoly (x : ℝ) : ℝ :=
  -(71 / 250) * x ^ 3 - (783 / 1000) * x ^ 2 + (163 / 500) * x

/-- Definitional unfolding of `mtpCase1HalfPiRatPoly`. -/
theorem mtpCase1HalfPiRatPoly_def (x : ℝ) :
    mtpCase1HalfPiRatPoly x =
      -(71 / 250) * x ^ 3 - (783 / 1000) * x ^ 2 + (163 / 500) * x :=
  rfl

/-- Exact polynomial identity expanding the shifted Case 1 Taylor combination around `π / 2` into
`mtpCase1HalfPiPoly x`. -/
theorem mtpCase1_taylor_halfPi_eq (x : ℝ) :
    mtpP1 (Real.pi / 2 - x) * taylorCos2 x + mtpP2 (Real.pi / 2 - x) * taylorSin1 x +
      mtpP3 (Real.pi / 2 - x) = mtpCase1HalfPiPoly x := by
  rw [mtpP1_def, mtpP2_def, mtpP3_def, taylorCos2_def, taylorSin1_def, mtpCase1HalfPiPoly_def]
  ring

/-- For `x ∈ (0, π / 2)`, `mtpF1 (π / 2 - x)` strictly exceeds `mtpCase1HalfPiPoly x`. -/
theorem mtpF1_pi_div_two_sub_gt_mtpCase1HalfPiPoly {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    mtpCase1HalfPiPoly x < mtpF1 (Real.pi / 2 - x) := by
  rw [← mtpCase1_taylor_halfPi_eq, mtpF1_eq_mtpP, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  have hp1 : 0 < mtpP1 (Real.pi / 2 - x) := mtpP1_pos_of_le_pi_div_two (by linarith [hx.1])
  have hp2 : mtpP2 (Real.pi / 2 - x) < 0 := mtpP2_neg_of_pos (by linarith [hx.2])
  have ht1 : mtpP1 (Real.pi / 2 - x) * taylorCos2 x < mtpP1 (Real.pi / 2 - x) * Real.cos x :=
    mul_lt_mul_of_pos_left (taylorCos2_lt_cos hx.1) hp1
  have ht2 : mtpP2 (Real.pi / 2 - x) * taylorSin1 x < mtpP2 (Real.pi / 2 - x) * Real.sin x :=
    mul_lt_mul_of_neg_left (sin_lt_taylorSin1 hx.1) hp2
  linarith

/-- Coefficientwise rational lower bound `mtpCase1HalfPiRatPoly x < mtpCase1HalfPiPoly x`
for all `0 < x`. -/
theorem mtpCase1HalfPiRatPoly_lt_mtpCase1HalfPiPoly {x : ℝ} (hx : 0 < x) :
    mtpCase1HalfPiRatPoly x < mtpCase1HalfPiPoly x := by
  rw [mtpCase1HalfPiRatPoly_def, mtpCase1HalfPiPoly_def]
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hp2_lo : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 :=
    pow_lt_pow_left₀ hpi_lo (by norm_num) (by norm_num)
  have hp2_hi : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by norm_num)
  have hp3_hi : Real.pi ^ 3 < (3.141593 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by norm_num)
  have hd3 : (-71 / 250 : ℝ) < -2 * Real.pi + 6 := by linarith only [hpi_hi]
  have hd2 : (-783 / 1000 : ℝ) < Real.pi ^ 2 / 2 + 2 * Real.pi - 12 := by
    linarith only [hpi_lo, hp2_lo]
  have hd1 : (163 / 500 : ℝ) < -Real.pi ^ 3 / 2 - Real.pi ^ 2 + 12 * Real.pi - 12 := by
    linarith only [hpi_lo, hp2_hi, hp3_hi]
  linarith [mul_lt_mul_of_pos_right hd3 (pow_pos hx 3),
    mul_lt_mul_of_pos_right hd2 (sq_pos_of_pos hx), mul_lt_mul_of_pos_right hd1 hx]

/-- Strict positivity of `mtpCase1HalfPiRatPoly x` throughout `(0, 9 / 25)`. -/
theorem mtpCase1HalfPiRatPoly_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 (9 / 25)) :
    0 < mtpCase1HalfPiRatPoly x := by
  have hx0 : 0 < x := hx.1
  have hfac : mtpCase1HalfPiRatPoly x =
      x * (-(71 / 250) * x ^ 2 - (783 / 1000) * x + 163 / 500) := by
    rw [mtpCase1HalfPiRatPoly_def]
    ring
  rw [hfac]
  have h2_hi : x ^ 2 < (9 / 25) ^ 2 := pow_lt_pow_left₀ hx.2 hx0.le (by norm_num)
  exact mul_pos hx0 (by linarith only [hx.2, h2_hi])

/-- Strict positivity `0 < mtpF1 x` on `(0, π / 2)` established standalone by pasting the near-`0`
MTP polynomial bound on `(0, 27 / 20)` with the near-`π / 2` MTP polynomial bound on
`(0, 9 / 25)`. -/
theorem mtpF1_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < mtpF1 x := by
  rcases lt_or_ge x (27 / 20) with hlt | hge
  · exact (mtpCase1ZeroRatPoly_pos ⟨hx.1, hlt⟩).trans
      ((mtpCase1ZeroRatPoly_lt_mtpCase1ZeroPoly hx.1).trans (mtpF1_gt_mtpCase1ZeroPoly hx))
  · let u : ℝ := Real.pi / 2 - x
    have hu_pos : 0 < u := by dsimp only [u]; linarith [hx.2]
    have hu_lt_pi : u < Real.pi / 2 := by dsimp only [u]; linarith [hx.1]
    have hu_lt : u < 9 / 25 := by dsimp only [u]; linarith [Real.pi_lt_d6]
    have hpos : 0 < mtpF1 (Real.pi / 2 - u) :=
      (mtpCase1HalfPiRatPoly_pos ⟨hu_pos, hu_lt⟩).trans
        ((mtpCase1HalfPiRatPoly_lt_mtpCase1HalfPiPoly hu_pos).trans
          (mtpF1_pi_div_two_sub_gt_mtpCase1HalfPiPoly ⟨hu_pos, hu_lt_pi⟩))
    have hsub : Real.pi / 2 - u = x := by dsimp only [u]; ring
    rwa [hsub] at hpos

/-- Standalone MTP proof of the `phi1` lower refinement of `sin x / x` on `(0, π / 2)`. -/
theorem sin_div_gt_phi1_via_mtp {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    (2 + Real.cos x) / 3 - (2 / 3 - 2 / Real.pi) * phi1 x < Real.sin x / x :=
  (mtpF1_pos_iff hx).mp (mtpF1_pos hx)

/-! ### Standalone MTP Proofs of Cases 2, 3, and 4 (`mtpF2_neg`, `mtpF3_pos`, `mtpF4_neg`) -/

private lemma pi_pow_bounds :
    (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 ∧ Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 ∧
      (3.141592 : ℝ) ^ 3 < Real.pi ^ 3 ∧ Real.pi ^ 3 < (3.141593 : ℝ) ^ 3 ∧
      (3.141592 : ℝ) ^ 4 < Real.pi ^ 4 ∧ Real.pi ^ 4 < (3.141593 : ℝ) ^ 4 :=
  ⟨pow_lt_pow_left₀ Real.pi_gt_d6 (by norm_num) (by norm_num),
    pow_lt_pow_left₀ Real.pi_lt_d6 Real.pi_pos.le (by norm_num),
    pow_lt_pow_left₀ Real.pi_gt_d6 (by norm_num) (by norm_num),
    pow_lt_pow_left₀ Real.pi_lt_d6 Real.pi_pos.le (by norm_num),
    pow_lt_pow_left₀ Real.pi_gt_d6 (by norm_num) (by norm_num),
    pow_lt_pow_left₀ Real.pi_lt_d6 Real.pi_pos.le (by norm_num)⟩

private lemma mtpF2_neg_near_zero {x : ℝ} (hx : x ∈ Set.Ioo 0 (27 / 20)) : mtpF2 x < 0 := by
  have hx0 : 0 < x := hx.1
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  obtain ⟨hp2_lo, hp2_hi, hp3_lo, hp3_hi, -, -⟩ := pi_pow_bounds
  have hx2_hi : x ^ 2 < (27 / 20) ^ 2 := pow_lt_pow_left₀ hx.2 hx0.le (by norm_num)
  have hc1 : -4 * x * (Real.pi - 3) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (by linarith only [hpi_lo])
  have hc2 : -Real.pi * x * (Real.pi - 2) ^ 2 < 0 := by
    have hp2 : 0 < (Real.pi - 2) ^ 2 := sq_pos_of_pos (by linarith only [hpi_lo])
    linarith [mul_pos (mul_pos Real.pi_pos hx0) hp2]
  have hc3 : 0 < (-16 * Real.pi + 48) * x ^ 2 + 3 * Real.pi * (Real.pi - 2) ^ 2 := by
    have hmul : (-16 * Real.pi + 48) * (27 / 20) ^ 2 < (-16 * Real.pi + 48) * x ^ 2 :=
      mul_lt_mul_of_neg_left hx2_hi (by linarith only [hpi_lo])
    linarith only [hpi_lo, hpi_hi, hp2_hi, hp3_lo, hmul]
  have ht1 : -8 * x * (Real.pi - 3) * Real.cos x ^ 2 <
      -4 * x * (Real.pi - 3) *
        (1 + (1 - (2 * x) ^ 2 / 2 + (2 * x) ^ 4 / 24 - (2 * x) ^ 6 / 720)) := by
    have htc := taylorCos6_lt_cos (show 0 < 2 * x by linarith)
    rw [show -8 * x * (Real.pi - 3) * Real.cos x ^ 2 =
      -4 * x * (Real.pi - 3) * (1 + Real.cos (2 * x)) by rw [Real.cos_two_mul]; ring]
    exact mul_lt_mul_of_neg_left (by linarith) hc1
  have ht2 : -Real.pi * x * (Real.pi - 2) ^ 2 * Real.cos x <
      -Real.pi * x * (Real.pi - 2) ^ 2 * (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) :=
    mul_lt_mul_of_neg_left (taylorCos6_lt_cos hx0) hc2
  have ht3 : ((-16 * Real.pi + 48) * x ^ 2 + 3 * Real.pi * (Real.pi - 2) ^ 2) * Real.sin x <
      ((-16 * Real.pi + 48) * x ^ 2 + 3 * Real.pi * (Real.pi - 2) ^ 2) *
        (x - x ^ 3 / 6 + x ^ 5 / 120) :=
    mul_lt_mul_of_pos_left (sin_lt_taylorSin5 hx0) hc3
  have hub : mtpF2 x <
      x ^ 5 * (-Real.pi * (Real.pi - 2) ^ 2 / 60 +
        (Real.pi ^ 3 / 720 - Real.pi ^ 2 / 180 + 41 * Real.pi / 180 - 2 / 3) * x ^ 2) := by
    have hid : -4 * x * (Real.pi - 3) *
          (1 + (1 - (2 * x) ^ 2 / 2 + (2 * x) ^ 4 / 24 - (2 * x) ^ 6 / 720)) +
        -Real.pi * x * (Real.pi - 2) ^ 2 * (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) +
        ((-16 * Real.pi + 48) * x ^ 2 + 3 * Real.pi * (Real.pi - 2) ^ 2) *
          (x - x ^ 3 / 6 + x ^ 5 / 120) -
        2 * Real.pi ^ 3 * x + 8 * Real.pi * x ^ 3 + 8 * Real.pi ^ 2 * x - 24 * x ^ 3 - 24 * x =
      x ^ 5 * (-Real.pi * (Real.pi - 2) ^ 2 / 60 +
        (Real.pi ^ 3 / 720 - Real.pi ^ 2 / 180 + 41 * Real.pi / 180 - 2 / 3) * x ^ 2) := by ring
    rw [mtpF2_def]
    linarith only [ht1, ht2, ht3, hid]
  have hquad_neg : -Real.pi * (Real.pi - 2) ^ 2 / 60 +
      (Real.pi ^ 3 / 720 - Real.pi ^ 2 / 180 + 41 * Real.pi / 180 - 2 / 3) * x ^ 2 < 0 := by
    have ha7_pos : 0 < Real.pi ^ 3 / 720 - Real.pi ^ 2 / 180 + 41 * Real.pi / 180 - 2 / 3 := by
      linarith only [hpi_lo, hp2_hi, hp3_lo]
    have hmul := mul_lt_mul_of_pos_left hx2_hi ha7_pos
    linarith only [hpi_lo, hpi_hi, hp2_lo, hp2_hi, hp3_lo, hp3_hi, hmul]
  exact hub.trans (mul_neg_of_pos_of_neg (pow_pos hx0 5) hquad_neg)

private lemma mtpF2_neg_near_halfPi {u : ℝ} (hu : u ∈ Set.Ioo 0 (9 / 25)) :
    mtpF2 (Real.pi / 2 - u) < 0 := by
  have hu0 : 0 < u := hu.1
  have hu_hi : u < 9 / 25 := hu.2
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  obtain ⟨hp2_lo, hp2_hi, hp3_lo, hp3_hi, hp4_lo, hp4_hi⟩ := pi_pow_bounds
  let x : ℝ := Real.pi / 2 - u
  have hx0 : 0 < x := by dsimp only [x]; linarith only [hu_hi, hpi_lo]
  have hx_hi : x < Real.pi / 2 := by dsimp only [x]; linarith only [hu0]
  have hc1 : -4 * x * (Real.pi - 3) < 0 :=
    mul_neg_of_neg_of_pos (by linarith only [hx0]) (by linarith only [hpi_lo])
  have hc2 : -Real.pi * x * (Real.pi - 2) ^ 2 < 0 := by
    have hp2 : 0 < (Real.pi - 2) ^ 2 := sq_pos_of_pos (by linarith only [hpi_lo])
    linarith [mul_pos (mul_pos Real.pi_pos hx0) hp2]
  have hc3 : 0 < (-16 * Real.pi + 48) * x ^ 2 + 3 * Real.pi * (Real.pi - 2) ^ 2 := by
    have hx2_lt : x ^ 2 < (Real.pi / 2) ^ 2 := pow_lt_pow_left₀ hx_hi hx0.le (by norm_num)
    have hmul : (-16 * Real.pi + 48) * (Real.pi / 2) ^ 2 < (-16 * Real.pi + 48) * x ^ 2 :=
      mul_lt_mul_of_neg_left hx2_lt (by linarith only [hpi_lo])
    linarith only [hpi_lo, hp2_hi, hp3_lo, hp3_hi, hmul]
  have ht1 : -8 * x * (Real.pi - 3) * Real.cos x ^ 2 <
      -4 * x * (Real.pi - 3) * (1 - taylorCos4 (2 * u)) := by
    have htc := cos_lt_taylorCos4 (show 0 < 2 * u by linarith only [hu0])
    have heq : -8 * x * (Real.pi - 3) * Real.cos x ^ 2 =
        -4 * x * (Real.pi - 3) * (1 - Real.cos (2 * u)) := by
      rw [show Real.cos x = Real.sin u from Real.cos_pi_div_two_sub u, Real.cos_two_mul,
        show Real.cos u ^ 2 = 1 - Real.sin u ^ 2 by linarith [Real.sin_sq_add_cos_sq u]]
      ring
    rw [heq]
    exact mul_lt_mul_of_neg_left (by linarith only [htc]) hc1
  have ht2 : -Real.pi * x * (Real.pi - 2) ^ 2 * Real.cos x <
      -Real.pi * x * (Real.pi - 2) ^ 2 * (u - u ^ 3 / 6) := by
    rw [show Real.cos x = Real.sin u from Real.cos_pi_div_two_sub u]
    exact mul_lt_mul_of_neg_left (taylorSin3_lt_sin hu0) hc2
  have ht3 : ((-16 * Real.pi + 48) * x ^ 2 + 3 * Real.pi * (Real.pi - 2) ^ 2) * Real.sin x <
      ((-16 * Real.pi + 48) * x ^ 2 + 3 * Real.pi * (Real.pi - 2) ^ 2) * taylorCos4 u := by
    rw [show Real.sin x = Real.cos u from Real.sin_pi_div_two_sub u]
    exact mul_lt_mul_of_pos_left (cos_lt_taylorCos4 hu0) hc3
  let q : ℝ :=
    (24 - 48 * Real.pi + 24 * Real.pi ^ 2 - 2 * Real.pi ^ 3 - Real.pi ^ 4 / 2) +
      (48 - 42 * Real.pi + 4 * Real.pi ^ 2 + 3 * Real.pi ^ 3 / 2) * u +
      (24 * Real.pi - 23 * Real.pi ^ 2 / 3 - Real.pi ^ 3 / 3 + Real.pi ^ 4 / 12) * u ^ 2 +
      (-24 + 23 * Real.pi / 6 + 2 * Real.pi ^ 2 - 5 * Real.pi ^ 3 / 24) * u ^ 3 +
      (8 - 14 * Real.pi / 3 + 2 * Real.pi ^ 2 / 3) * u ^ 4 +
      (2 - 2 * Real.pi / 3) * u ^ 5
  have hub : mtpF2 x < u * q := by
    have hid : -4 * x * (Real.pi - 3) * (1 - taylorCos4 (2 * u)) +
        -Real.pi * x * (Real.pi - 2) ^ 2 * (u - u ^ 3 / 6) +
        ((-16 * Real.pi + 48) * x ^ 2 + 3 * Real.pi * (Real.pi - 2) ^ 2) * taylorCos4 u -
        2 * Real.pi ^ 3 * x + 8 * Real.pi * x ^ 3 + 8 * Real.pi ^ 2 * x -
        24 * x ^ 3 - 24 * x = u * q := by
      dsimp only [x, q]
      rw [taylorCos4_def, taylorCos4_def]
      ring
    have hdef := mtpF2_def x
    linarith only [hdef, ht1, ht2, ht3, hid]
  have hb1 : 24 - 48 * Real.pi + 24 * Real.pi ^ 2 - 2 * Real.pi ^ 3 - Real.pi ^ 4 / 2 <
      -16 / 25 := by linarith only [hpi_lo, hp2_hi, hp3_lo, hp4_lo]
  have hb2 : 48 - 42 * Real.pi + 4 * Real.pi ^ 2 + 3 * Real.pi ^ 3 / 2 < 41 / 20 := by
    linarith only [hpi_lo, hp2_hi, hp3_hi]
  have hb3 : 24 * Real.pi - 23 * Real.pi ^ 2 / 3 - Real.pi ^ 3 / 3 + Real.pi ^ 4 / 12 <
      -62 / 25 := by linarith only [hpi_hi, hp2_lo, hp3_lo, hp4_hi]
  have hb4 : -24 + 23 * Real.pi / 6 + 2 * Real.pi ^ 2 - 5 * Real.pi ^ 3 / 24 < 133 / 100 := by
    linarith only [hpi_hi, hp2_hi, hp3_lo]
  have hb5 : 8 - 14 * Real.pi / 3 + 2 * Real.pi ^ 2 / 3 < 0 := by linarith only [hpi_lo, hp2_hi]
  have hb6 : 2 - 2 * Real.pi / 3 < 0 := by linarith only [hpi_lo]
  have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu0
  have hrat : q < -16 / 25 + (41 / 20) * u - (62 / 25) * u ^ 2 + (133 / 100) * u ^ 3 := by
    dsimp only [q]
    linarith [hb1, mul_lt_mul_of_pos_right hb2 hu0, mul_lt_mul_of_pos_right hb3 hu2,
      mul_lt_mul_of_pos_right hb4 (pow_pos hu0 3), mul_neg_of_neg_of_pos hb5 (pow_pos hu0 4),
      mul_neg_of_neg_of_pos hb6 (pow_pos hu0 5)]
  have hu3_le : (133 / 100) * u ^ 3 < (12 / 25) * u ^ 2 := by
    have hmul : u ^ 3 < (9 / 25) * u ^ 2 := by
      simpa only [pow_succ'] using mul_lt_mul_of_pos_right hu_hi hu2
    linarith only [hmul, hu2]
  have hq_neg : q < 0 := by
    have hsq : 0 ≤ (u - 41 / 80) ^ 2 := sq_nonneg (u - 41 / 80)
    nlinarith only [hrat, hu3_le, hsq]
  exact hub.trans (mul_neg_of_pos_of_neg hu0 hq_neg)

/-- Strict negativity `mtpF2 x < 0` on `(0, π / 2)` established standalone via Maclaurin
polynomial upper bounds near `0` and `π / 2`. -/
theorem mtpF2_neg {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) : mtpF2 x < 0 := by
  rcases lt_or_ge x (27 / 20) with hlt | hge
  · exact mtpF2_neg_near_zero ⟨hx.1, hlt⟩
  · let u : ℝ := Real.pi / 2 - x
    have hu_pos : 0 < u := by dsimp only [u]; linarith [hx.2]
    have hu_lt : u < 9 / 25 := by dsimp only [u]; linarith [Real.pi_lt_d6]
    have hneg := mtpF2_neg_near_halfPi ⟨hu_pos, hu_lt⟩
    have hsub : Real.pi / 2 - u = x := by dsimp only [u]; ring
    rwa [hsub] at hneg

/-- Standalone MTP proof of the `phi2` upper refinement of `sin x / x` on `(0, π / 2)`. -/
theorem sin_div_lt_phi2_via_mtp {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.sin x / x < (2 + Real.cos x) / 3 - (2 / 3 - 2 / Real.pi) * phi2 x :=
  (mtpF2_neg_iff hx).mp (mtpF2_neg hx)

private lemma mtpF3_pos_near_zero {x : ℝ} (hx : x ∈ Set.Ioo 0 (27 / 20)) : 0 < mtpF3 x := by
  have hx0 : 0 < x := hx.1
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hp3 : 0 < Real.pi - 3 := by linarith only [hpi_lo]
  have hc1 : 0 < 2 * (Real.pi - 3) * x + 3 * Real.pi := by positivity [hx0, Real.pi_pos]
  have hc2 : x * (-2 * (Real.pi - 3) * x - Real.pi) < 0 :=
    mul_neg_of_pos_of_neg hx0 (by linarith [mul_pos hp3 hx0, Real.pi_pos])
  have ht1 : (2 * (Real.pi - 3) * x + 3 * Real.pi) * taylorSin7 x <
      (2 * (Real.pi - 3) * x + 3 * Real.pi) * Real.sin x :=
    mul_lt_mul_of_pos_left (taylorSin7_lt_sin hx0) hc1
  have ht2 : x * (-2 * (Real.pi - 3) * x - Real.pi) * taylorCos4 x <
      x * (-2 * (Real.pi - 3) * x - Real.pi) * Real.cos x :=
    mul_lt_mul_of_neg_left (cos_lt_taylorCos4 hx0) hc2
  have hlb : x ^ 4 * (-(Real.pi - 3) / 2520 * x ^ 4 - Real.pi / 1680 * x ^ 3 -
        (Real.pi - 3) / 15 * x ^ 2 - Real.pi / 60 * x + 2 * (Real.pi - 3) / 3) < mtpF3 x := by
    have hid : (2 * (Real.pi - 3) * x + 3 * Real.pi) * taylorSin7 x +
        x * (-2 * (Real.pi - 3) * x - Real.pi) * taylorCos4 x - 2 * Real.pi * x =
      x ^ 4 * (-(Real.pi - 3) / 2520 * x ^ 4 - Real.pi / 1680 * x ^ 3 -
        (Real.pi - 3) / 15 * x ^ 2 - Real.pi / 60 * x + 2 * (Real.pi - 3) / 3) := by
      rw [taylorSin7_def, taylorCos4_def]
      ring
    rw [mtpF3_def]
    linarith only [ht1, ht2, hid]
  have hpoly_pos : 0 < -(Real.pi - 3) / 2520 * x ^ 4 - Real.pi / 1680 * x ^ 3 -
      (Real.pi - 3) / 15 * x ^ 2 - Real.pi / 60 * x + 2 * (Real.pi - 3) / 3 := by
    have hx_hi : x < 27 / 20 := hx.2
    have hx2_hi : x ^ 2 < (27 / 20) ^ 2 := pow_lt_pow_left₀ hx_hi hx0.le (by norm_num)
    have hx3_hi : x ^ 3 < (27 / 20) ^ 3 := pow_lt_pow_left₀ hx_hi hx0.le (by norm_num)
    have hx4_hi : x ^ 4 < (27 / 20) ^ 4 := pow_lt_pow_left₀ hx_hi hx0.le (by norm_num)
    have hm4 := mul_lt_mul_of_neg_left hx4_hi
      (show -(Real.pi - 3) / 2520 < 0 by linarith only [hp3])
    have hm3 := mul_lt_mul_of_neg_left hx3_hi (show -Real.pi / 1680 < 0 by linarith only [hpi_lo])
    have hm2 := mul_lt_mul_of_neg_left hx2_hi (show -(Real.pi - 3) / 15 < 0 by linarith only [hp3])
    have hm1 := mul_lt_mul_of_neg_left hx_hi (show -Real.pi / 60 < 0 by linarith only [hpi_lo])
    linarith only [hpi_lo, hpi_hi, hm4, hm3, hm2, hm1]
  exact (mul_pos (pow_pos hx0 4) hpoly_pos).trans hlb

private lemma mtpF3_pos_near_halfPi {u : ℝ} (hu : u ∈ Set.Ioo 0 (9 / 25)) :
    0 < mtpF3 (Real.pi / 2 - u) := by
  have hu0 : 0 < u := hu.1
  have hu_hi : u < 9 / 25 := hu.2
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  obtain ⟨hp2_lo, -, -, hp3_hi, -, -⟩ := pi_pow_bounds
  let x : ℝ := Real.pi / 2 - u
  have hx0 : 0 < x := by dsimp only [x]; linarith only [hu_hi, hpi_lo]
  have hp3 : 0 < Real.pi - 3 := by linarith only [hpi_lo]
  have hc1 : 0 < 2 * (Real.pi - 3) * x + 3 * Real.pi := by positivity [hx0, Real.pi_pos]
  have hc2 : x * (-2 * (Real.pi - 3) * x - Real.pi) < 0 :=
    mul_neg_of_pos_of_neg hx0 (by linarith [mul_pos hp3 hx0, Real.pi_pos])
  have ht1 : (2 * (Real.pi - 3) * x + 3 * Real.pi) * taylorCos2 u <
      (2 * (Real.pi - 3) * x + 3 * Real.pi) * Real.sin x := by
    rw [show Real.sin x = Real.cos u from Real.sin_pi_div_two_sub u]
    exact mul_lt_mul_of_pos_left (taylorCos2_lt_cos hu0) hc1
  have ht2 : x * (-2 * (Real.pi - 3) * x - Real.pi) * taylorSin1 u <
      x * (-2 * (Real.pi - 3) * x - Real.pi) * Real.cos x := by
    rw [show Real.cos x = Real.sin u from Real.cos_pi_div_two_sub u]
    exact mul_lt_mul_of_neg_left (sin_lt_taylorSin1 hu0) hc2
  have hlb : u * ((-Real.pi + 3) * u ^ 2 + (3 * Real.pi ^ 2 / 2 - 5 * Real.pi) * u +
        (-Real.pi ^ 3 / 2 + Real.pi ^ 2 + 6)) < mtpF3 x := by
    have hid : (2 * (Real.pi - 3) * x + 3 * Real.pi) * taylorCos2 u +
        x * (-2 * (Real.pi - 3) * x - Real.pi) * taylorSin1 u - 2 * Real.pi * x =
      u * ((-Real.pi + 3) * u ^ 2 + (3 * Real.pi ^ 2 / 2 - 5 * Real.pi) * u +
        (-Real.pi ^ 3 / 2 + Real.pi ^ 2 + 6)) := by
      dsimp only [x]
      rw [taylorCos2_def, taylorSin1_def]
      ring
    have hdef := mtpF3_def x
    linarith only [hdef, ht1, ht2, hid]
  have hpoly_pos : 0 < (-Real.pi + 3) * u ^ 2 + (3 * Real.pi ^ 2 / 2 - 5 * Real.pi) * u +
      (-Real.pi ^ 3 / 2 + Real.pi ^ 2 + 6) := by
    have hu2_hi : u ^ 2 < (9 / 25) ^ 2 := pow_lt_pow_left₀ hu_hi hu0.le (by norm_num)
    have hd2_neg : 3 * Real.pi ^ 2 / 2 - 5 * Real.pi < 0 := by
      have hp2_hi := pi_pow_bounds.2.1
      linarith only [hpi_lo, hp2_hi]
    have hm2 := mul_lt_mul_of_neg_left hu2_hi (show -Real.pi + 3 < 0 by linarith only [hpi_lo])
    have hm1 := mul_lt_mul_of_neg_left hu_hi hd2_neg
    linarith only [hpi_hi, hp2_lo, hp3_hi, hm2, hm1]
  exact (mul_pos hu0 hpoly_pos).trans hlb

/-- Strict positivity `0 < mtpF3 x` on `(0, π / 2)` established standalone via Maclaurin
polynomial lower bounds on `(0, 27 / 20)` and `(0, 9 / 25)` near `π / 2`. -/
theorem mtpF3_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < mtpF3 x := by
  rcases lt_or_ge x (27 / 20) with hlt | hge
  · exact mtpF3_pos_near_zero ⟨hx.1, hlt⟩
  · let u : ℝ := Real.pi / 2 - x
    have hu_pos : 0 < u := by dsimp only [u]; linarith [hx.2]
    have hu_lt : u < 9 / 25 := by dsimp only [u]; linarith [Real.pi_lt_d6]
    have hpos := mtpF3_pos_near_halfPi ⟨hu_pos, hu_lt⟩
    have hsub : Real.pi / 2 - u = x := by dsimp only [u]; ring
    rwa [hsub] at hpos

/-- Standalone MTP proof of the `psi1` lower refinement of `sin x / x` on `(0, π / 2)`. -/
theorem sin_div_gt_psi1_via_mtp {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    (2 + Real.cos x) / 3 - (2 / 3 - 2 / Real.pi) * psi1 x < Real.sin x / x :=
  (mtpF3_pos_iff hx).mp (mtpF3_pos hx)

private lemma mtpF4_neg_le_one {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : mtpF4 x < 0 := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have h2x : 0 < 2 * x := by linarith only [hx0]
  have hdbl : mtpF4 x =
      -2 * x ^ 2 * (Real.pi - 3) * Real.sin (2 * x) +
        x * (x ^ 2 - 1) * (Real.pi - 3) * (1 + Real.cos (2 * x)) +
        3 * Real.pi * Real.sin x - Real.pi * x * Real.cos x - 6 * x := by
    rw [mtpF4_def, Real.sin_two_mul, Real.cos_two_mul]
    ring
  have hc1 : -2 * x ^ 2 * (Real.pi - 3) < 0 :=
    mul_neg_of_neg_of_pos (by linarith [sq_pos_of_pos hx0]) (by linarith only [hpi_lo])
  have hc2 : x * (x ^ 2 - 1) * (Real.pi - 3) ≤ 0 := by
    have hx2_le : x ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hx0.le hx1 2
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hx0.le (by linarith only [hx2_le]))
      (by linarith only [hpi_lo])
  have ht1 : -2 * x ^ 2 * (Real.pi - 3) * Real.sin (2 * x) <
      -2 * x ^ 2 * (Real.pi - 3) * taylorSin7 (2 * x) :=
    mul_lt_mul_of_neg_left (taylorSin7_lt_sin h2x) hc1
  have ht2 : x * (x ^ 2 - 1) * (Real.pi - 3) * (1 + Real.cos (2 * x)) ≤
      x * (x ^ 2 - 1) * (Real.pi - 3) *
        (1 + (1 - (2 * x) ^ 2 / 2 + (2 * x) ^ 4 / 24 - (2 * x) ^ 6 / 720)) :=
    mul_le_mul_of_nonpos_left (by linarith [taylorCos6_lt_cos h2x]) hc2
  have ht3 : 3 * Real.pi * Real.sin x < 3 * Real.pi * (x - x ^ 3 / 6 + x ^ 5 / 120) :=
    mul_lt_mul_of_pos_left (sin_lt_taylorSin5 hx0) (by positivity [Real.pi_pos])
  have ht4 : -Real.pi * x * Real.cos x <
      -Real.pi * x * (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) :=
    mul_lt_mul_of_neg_left (taylorCos6_lt_cos hx0) (by linarith [mul_pos Real.pi_pos hx0])
  have hub : mtpF4 x <
      x ^ 5 * (-Real.pi / 60 + (161 * Real.pi / 720 - 2 / 3) * x ^ 2 -
        4 * (Real.pi - 3) / 105 * x ^ 4) := by
    have hid : -2 * x ^ 2 * (Real.pi - 3) * taylorSin7 (2 * x) +
        x * (x ^ 2 - 1) * (Real.pi - 3) *
          (1 + (1 - (2 * x) ^ 2 / 2 + (2 * x) ^ 4 / 24 - (2 * x) ^ 6 / 720)) +
        3 * Real.pi * (x - x ^ 3 / 6 + x ^ 5 / 120) -
        Real.pi * x * (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) - 6 * x =
      x ^ 5 * (-Real.pi / 60 + (161 * Real.pi / 720 - 2 / 3) * x ^ 2 -
        4 * (Real.pi - 3) / 105 * x ^ 4) := by
      rw [taylorSin7_def]
      ring
    rw [hdbl]
    linarith only [ht1, ht2, ht3, ht4, hid]
  have hpoly_neg : -Real.pi / 60 + (161 * Real.pi / 720 - 2 / 3) * x ^ 2 -
      4 * (Real.pi - 3) / 105 * x ^ 4 < 0 := by
    have hx2_le : x ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hx0.le hx1 2
    have hm2 : (161 * Real.pi / 720 - 2 / 3) * x ^ 2 ≤ (161 * Real.pi / 720 - 2 / 3) * 1 ^ 2 :=
      mul_le_mul_of_nonneg_left hx2_le (by linarith only [hpi_lo])
    have hm4 : 0 ≤ 4 * (Real.pi - 3) / 105 * x ^ 4 :=
      mul_nonneg (by linarith only [hpi_lo]) (by positivity)
    linarith only [hpi_hi, hm2, hm4]
  exact hub.trans (mul_neg_of_pos_of_neg (pow_pos hx0 5) hpoly_neg)

private lemma mtpF4_neg_gt_one {x : ℝ} (hx1 : 1 < x) (hx_pi : x < Real.pi / 2) : mtpF4 x < 0 := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  obtain ⟨-, hp2_hi, hp3_lo, -, -, hp4_hi⟩ := pi_pow_bounds
  let u : ℝ := Real.pi / 2 - x
  have hu0 : 0 < u := by dsimp only [u]; linarith only [hx_pi]
  have hu_hi : u < 29 / 50 := by dsimp only [u]; linarith only [hx1, hpi_hi]
  have h2u : 0 < 2 * u := by linarith only [hu0]
  have hx_eq : x = Real.pi / 2 - u := by dsimp only [u]; ring
  have hdbl : mtpF4 x =
      -2 * x ^ 2 * (Real.pi - 3) * Real.sin (2 * u) +
        x * (x ^ 2 - 1) * (Real.pi - 3) * (1 - Real.cos (2 * u)) +
        3 * Real.pi * Real.cos u - Real.pi * x * Real.sin u - 6 * x := by
    have hsin_x : Real.sin x = Real.cos u := by rw [hx_eq, Real.sin_pi_div_two_sub]
    have hcos_x : Real.cos x = Real.sin u := by rw [hx_eq, Real.cos_pi_div_two_sub]
    rw [mtpF4_def, hsin_x, hcos_x, Real.sin_two_mul, Real.cos_two_mul,
      show Real.cos u ^ 2 = 1 - Real.sin u ^ 2 by linarith [Real.sin_sq_add_cos_sq u]]
    ring
  have hx0 : 0 < x := by linarith only [hx1]
  have hc1 : -2 * x ^ 2 * (Real.pi - 3) < 0 :=
    mul_neg_of_neg_of_pos (by linarith [sq_pos_of_pos hx0]) (by linarith only [hpi_lo])
  have hc2 : 0 < x * (x ^ 2 - 1) * (Real.pi - 3) := by
    have hx2_gt : 1 ^ 2 < x ^ 2 := pow_lt_pow_left₀ hx1 (by norm_num) (by norm_num)
    exact mul_pos (mul_pos hx0 (by linarith only [hx2_gt])) (by linarith only [hpi_lo])
  have ht1 : -2 * x ^ 2 * (Real.pi - 3) * Real.sin (2 * u) <
      -2 * x ^ 2 * (Real.pi - 3) * (2 * u - (2 * u) ^ 3 / 6) :=
    mul_lt_mul_of_neg_left (taylorSin3_lt_sin h2u) hc1
  have ht2 : x * (x ^ 2 - 1) * (Real.pi - 3) * (1 - Real.cos (2 * u)) <
      x * (x ^ 2 - 1) * (Real.pi - 3) * (2 * u ^ 2) := by
    have htc := taylorCos2_lt_cos h2u
    rw [taylorCos2_def] at htc
    exact mul_lt_mul_of_pos_left (by linarith only [htc]) hc2
  have ht3 : 3 * Real.pi * Real.cos u < 3 * Real.pi * taylorCos4 u :=
    mul_lt_mul_of_pos_left (cos_lt_taylorCos4 hu0) (by positivity [Real.pi_pos])
  have ht4 : -Real.pi * x * Real.sin u < -Real.pi * x * (u - u ^ 3 / 6) :=
    mul_lt_mul_of_neg_left (taylorSin3_lt_sin hu0) (by linarith [mul_pos Real.pi_pos hx0])
  let r : ℝ :=
    (6 + 5 * Real.pi ^ 2 / 2 - Real.pi ^ 3) +
      (-19 * Real.pi / 2 + 3 * Real.pi ^ 2 - 3 * Real.pi ^ 3 / 4 + Real.pi ^ 4 / 4) * u +
      (6 - 2 * Real.pi + 31 * Real.pi ^ 2 / 12 - 5 * Real.pi ^ 3 / 6) * u ^ 2 +
      (-25 * Real.pi / 24 + Real.pi ^ 2 / 3) * u ^ 3 +
      (-2 + 2 * Real.pi / 3) * u ^ 4
  have hub : mtpF4 x < u * r := by
    have hid : -2 * x ^ 2 * (Real.pi - 3) * (2 * u - (2 * u) ^ 3 / 6) +
        x * (x ^ 2 - 1) * (Real.pi - 3) * (2 * u ^ 2) +
        3 * Real.pi * taylorCos4 u - Real.pi * x * (u - u ^ 3 / 6) - 6 * x = u * r := by
      dsimp only [r]
      rw [hx_eq, taylorCos4_def]
      ring
    linarith only [hdbl, ht1, ht2, ht3, ht4, hid]
  have he1 : 6 + 5 * Real.pi ^ 2 / 2 - Real.pi ^ 3 < -332 / 1000 := by
    linarith only [hp2_hi, hp3_lo]
  have he2 : -19 * Real.pi / 2 + 3 * Real.pi ^ 2 - 3 * Real.pi ^ 3 / 4 + Real.pi ^ 4 / 4 <
      862 / 1000 := by linarith only [hpi_lo, hp2_hi, hp3_lo, hp4_hi]
  have he3 : 6 - 2 * Real.pi + 31 * Real.pi ^ 2 / 12 - 5 * Real.pi ^ 3 / 6 < -625 / 1000 := by
    linarith only [hpi_lo, hp2_hi, hp3_lo]
  have he4 : -25 * Real.pi / 24 + Real.pi ^ 2 / 3 < 18 / 1000 := by linarith only [hpi_lo, hp2_hi]
  have he5 : -2 + 2 * Real.pi / 3 < 95 / 1000 := by linarith only [hpi_hi]
  have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu0
  have hrat : r < -332 / 1000 + (862 / 1000) * u - (625 / 1000) * u ^ 2 +
      (18 / 1000) * u ^ 3 + (95 / 1000) * u ^ 4 := by
    dsimp only [r]
    linarith [he1, mul_lt_mul_of_pos_right he2 hu0, mul_lt_mul_of_pos_right he3 hu2,
      mul_lt_mul_of_pos_right he4 (pow_pos hu0 3), mul_lt_mul_of_pos_right he5 (pow_pos hu0 4)]
  have htail : (18 / 1000) * u ^ 3 + (95 / 1000) * u ^ 4 < (43 / 1000) * u ^ 2 := by
    have hu_mul : u ^ 3 < (29 / 50) * u ^ 2 := by
      simpa only [pow_succ'] using mul_lt_mul_of_pos_right hu_hi hu2
    have hu2_hi : u ^ 2 < (29 / 50) ^ 2 := pow_lt_pow_left₀ hu_hi hu0.le (by norm_num)
    have hu2_mul : u ^ 4 < (29 / 50) ^ 2 * u ^ 2 := by
      simpa only [show u ^ 2 * u ^ 2 = u ^ 4 by ring] using mul_lt_mul_of_pos_right hu2_hi hu2
    linarith only [hu_mul, hu2_mul, hu2]
  have hr_neg : r < 0 := by
    have hsq : 0 ≤ (u - 431 / 582) ^ 2 := sq_nonneg (u - 431 / 582)
    nlinarith only [hrat, htail, hsq]
  exact hub.trans (mul_neg_of_pos_of_neg hu0 hr_neg)

/-- Strict negativity `mtpF4 x < 0` on `(0, π / 2)` established standalone via Maclaurin
polynomial upper bounds on `(0, 1]` and `(1, π / 2)`. -/
theorem mtpF4_neg {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) : mtpF4 x < 0 := by
  rcases le_or_gt x 1 with hle | hgt
  · exact mtpF4_neg_le_one hx.1 hle
  · exact mtpF4_neg_gt_one hgt hx.2

/-- Standalone MTP proof of the `psi2` upper refinement of `sin x / x` on `(0, π / 2)`. -/
theorem sin_div_lt_psi2_via_mtp {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.sin x / x < (2 + Real.cos x) / 3 - (2 / 3 - 2 / Real.pi) * psi2 x :=
  (mtpF4_neg_iff hx).mp (mtpF4_neg hx)

end Papers.arxiv_2009_01688
