module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning-An Lai, Chun Liu, Andrei Tarfulea,
   "Positivity of temperature for some non-isothermal fluid models", arXiv:2011.07192,
   https://arxiv.org/abs/2011.07192, DOI: https://doi.org/10.1016/j.jde.2022.08.025. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# ODE Multiplier Analysis for the Non-Isothermal Porous Media System

Formalization of the ODE branches `pmPsiPos`, `pmPsiNeg`, smooth weight functions `pmWeightPos`,
`pmWeightNeg`, small- and large-density bounds, reduced dissipation factor `pmGTildeRatio` and its
asymptotic signs, and the counterexample to the unscaled low-density bound for `0 < κ₁ < 1` in
`arXiv:2011.07192`.

## Source correspondence & errata

- `main.tex:868-907` (quadratic ODE, `Ψ_±`, `Δ`), `909-924` (`f_±` bounds), `930-993` (`G̃_±`).
- `main.tex:919, 922`: large-density logarithmic derivative of `f_-` has coefficient `-a / κ₂`
  (profile `exp(-(1 / κ₂) * r ^ a)`), not `-a² / (κ₂ (a + 1))`.
- `main.tex:953-966`: intermediate `G̃_+` asymptotic expansions carry miscomputed exponents and
  coefficients; the true signs `pmGTildeRatio > 0` (`r → ∞`) and `< 0` (`r → 0⁺`) hold.
-/

public section

namespace Papers.arxiv_2011_07192

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### Power and integral helpers -/

private lemma rpow_add_one {r : ℝ} (hr : 0 < r) (p : ℝ) : r ^ (p + 1) = r ^ p * r := by
  rw [Real.rpow_add hr, Real.rpow_one]
private lemma rpow_add_two {r : ℝ} (hr : 0 < r) (p : ℝ) : r ^ (p + 2) = r ^ (p + 1) * r := by
  rw [show p + 2 = (p + 1) + 1 by ring, rpow_add_one hr]
private lemma rpow_two_a_one {r : ℝ} (hr : 0 < r) (a : ℝ) :
    r ^ (2 * a + 1) = r ^ (a + 1) * r ^ a := by
  rw [show 2 * a + 1 = (a + 1) + a by ring, Real.rpow_add hr]
private lemma rpow_inv_cancel {b p : ℝ} (hb : 0 ≤ b) (hp : p ≠ 0) : (b ^ (1 / p)) ^ p = b := by
  rw [← Real.rpow_mul hb, one_div_mul_cancel hp, Real.rpow_one]
private lemma abs_lt_sqrt_of_sq_lt {x y : ℝ} (h : x ^ 2 < y) : |x| < Real.sqrt y :=
  (Real.sqrt_sq_eq_abs x).symm ▸ Real.sqrt_lt_sqrt (sq_nonneg x) h
private lemma le_mul_rpow_of_div_rpow_le {c x r p : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hp : 0 < p)
    (h : (x / c) ^ (1 / p) ≤ r) : x ≤ c * r ^ p := by
  have h1 := Real.rpow_le_rpow (by positivity) h hp.le
  rw [rpow_inv_cancel (by positivity) hp.ne'] at h1
  exact (mul_le_mul_of_nonneg_left h1 hc.le).trans_eq' (by field_simp [hc.ne'])
private lemma mul_rpow_le_of_le_div_rpow {c x r p : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hp : 0 < p)
    (h : r ≤ (x / c) ^ (1 / p)) (hr : 0 ≤ r) : c * r ^ p ≤ x := by
  have h1 := Real.rpow_le_rpow hr h hp.le; rw [rpow_inv_cancel (by positivity) hp.ne'] at h1
  exact (mul_le_mul_of_nonneg_left h1 hc.le).trans_eq (by field_simp [hc.ne'])
private lemma mem_uIcc_pos {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : s ∈ uIcc a b) : 0 < s :=
  lt_of_lt_of_le (lt_min ha hb) ((mem_uIcc.mp hs).elim
    (fun h ↦ (min_le_left _ _).trans h.1) fun h ↦ (min_le_right _ _).trans h.1)
private lemma contOn_div_Ioi (c : ℝ) : ContinuousOn (fun s : ℝ ↦ c / s) (Ioi 0) :=
  continuousOn_const.div continuousOn_id fun _ (hx : 0 < _) ↦ hx.ne'
private lemma contOn_rpow_Ioi (p : ℝ) : ContinuousOn (fun s : ℝ ↦ s ^ p) (Ioi 0) :=
  continuousOn_id.rpow continuousOn_const fun _ (hx : 0 < _) ↦ Or.inl hx.ne'
private lemma intervalIntegrable_Ioi {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable g volume a b :=
  (hg.mono fun _ hx ↦ mem_uIcc_pos ha hb hx).intervalIntegrable
private lemma intervalIntegrable_div_Ioi (c : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun s : ℝ ↦ c / s) volume a b :=
  intervalIntegrable_Ioi (contOn_div_Ioi c) ha hb
private lemma intervalIntegrable_rpow_Ioi (p : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun s : ℝ ↦ s ^ p) volume a b :=
  intervalIntegrable_Ioi (contOn_rpow_Ioi p) ha hb
private lemma integral_const_div_Ioi (c : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ s in a..b, c / s = c * (Real.log b - Real.log a) := by
  have hinv := (integral_inv fun h0 ↦ (mem_uIcc_pos ha hb h0).false).trans
    (Real.log_div hb.ne' ha.ne')
  simpa [div_eq_mul_inv, intervalIntegral.integral_const_mul] using congrArg (c * ·) hinv
private lemma continuousOn_bddAbove_Icc {g : ℝ → ℝ} {u v : ℝ} (hg : ContinuousOn g (Ioi 0))
    (hu : 0 < u) : ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc u v, g s ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image (hg.mono fun _ hx ↦ lt_of_lt_of_le hu hx.1)
  exact ⟨max B 0, le_max_right _ _, fun s hs ↦ (hB ⟨s, hs, rfl⟩).trans (le_max_left _ _)⟩
private lemma integral_rpow_Ici_le {p r : ℝ} (hp : p < -1) (hr1 : 1 ≤ r) :
    ∫ s in (1 : ℝ)..r, s ^ p ≤ 1 / (-p - 1) := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  rw [integral_rpow (Or.inr ⟨by linarith, fun h0 ↦ (mem_uIcc_pos zero_lt_one hr0 h0).false⟩),
    Real.one_rpow, ← neg_div_neg_eq, neg_sub, show -(p + 1) = -p - 1 by ring]
  exact div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg hr0.le (p + 1)]) (by linarith)
private lemma integral_const_mul_rpow_add_le {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0))
    {r c p B : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hp : -1 < p) (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hpt : ∀ s ∈ Ioc (0 : ℝ) 1, g s ≤ c * s ^ p + B) : ∫ s in r..1, g s ≤ c / (p + 1) + B := by
  have hi1 := (intervalIntegrable_rpow_Ioi p hr0 zero_lt_one).const_mul c
  have hle := (intervalIntegral.integral_mono_on hr1 (intervalIntegrable_Ioi hg hr0 zero_lt_one)
    (hi1.add intervalIntegrable_const) fun s hs ↦ hpt s ⟨lt_of_lt_of_le hr0 hs.1, hs.2⟩).trans_eq
    (by rw [intervalIntegral.integral_add hi1 intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      integral_rpow (Or.inl hp), Real.one_rpow])
  have h1 : c * ((1 - r ^ (p + 1)) / (p + 1)) ≤ c / (p + 1) :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (by linarith [Real.rpow_nonneg hr0.le (p + 1)] : 1 - r ^ (p + 1) ≤ 1)
      (by linarith : 0 ≤ p + 1)) hc).trans_eq (by ring)
  linarith [mul_le_mul_of_nonneg_left (by linarith : 1 - r ≤ 1) hB]

/-! ### Discriminant, ODE branches `Ψ_±`, and compatibility coefficient `λ̃` -/

/-- Discriminant `Δ(r)` of the quadratic ODE for the porous media weight multipliers. -/
noncomputable def pmDiscrim (κ₂ a D r : ℝ) : ℝ :=
  (D + r ^ (a + 1) * (a * r ^ a - κ₂ * (a + 1))) ^ 2 +
    4 * κ₂ * a * (a + 1) * r ^ (3 * a + 2)
lemma pmDiscrim_def (κ₂ a D r : ℝ) : pmDiscrim κ₂ a D r =
    (D + r ^ (a + 1) * (a * r ^ a - κ₂ * (a + 1))) ^ 2 +
      4 * κ₂ * a * (a + 1) * r ^ (3 * a + 2) := by rfl
@[simp] lemma pmDiscrim_apply (κ₂ a D r : ℝ) : pmDiscrim κ₂ a D r =
    (D + r ^ (a + 1) * (a * r ^ a - κ₂ * (a + 1))) ^ 2 +
      4 * κ₂ * a * (a + 1) * r ^ (3 * a + 2) := by rfl

/-- Positive branch `Ψ_+(r)` of the porous media multiplier ODE `f' = f * Ψ_+(r)`. -/
noncomputable def pmPsiPos (κ₂ a D r : ℝ) : ℝ :=
  (-(a * r ^ a + κ₂ * (1 - a)) * r ^ (a + 1) - D + Real.sqrt (pmDiscrim κ₂ a D r)) /
    (2 * κ₂ * r ^ (a + 2))
lemma pmPsiPos_def (κ₂ a D : ℝ) : pmPsiPos κ₂ a D = fun r ↦
    (-(a * r ^ a + κ₂ * (1 - a)) * r ^ (a + 1) - D + Real.sqrt (pmDiscrim κ₂ a D r)) /
      (2 * κ₂ * r ^ (a + 2)) := by rfl
@[simp] lemma pmPsiPos_apply (κ₂ a D r : ℝ) : pmPsiPos κ₂ a D r =
    (-(a * r ^ a + κ₂ * (1 - a)) * r ^ (a + 1) - D + Real.sqrt (pmDiscrim κ₂ a D r)) /
      (2 * κ₂ * r ^ (a + 2)) := by rfl

/-- Negative branch `Ψ_-(r)` of the porous media multiplier ODE `f' = f * Ψ_-(r)`. -/
noncomputable def pmPsiNeg (κ₂ a D r : ℝ) : ℝ :=
  (-(a * r ^ a + κ₂ * (1 - a)) * r ^ (a + 1) - D - Real.sqrt (pmDiscrim κ₂ a D r)) /
    (2 * κ₂ * r ^ (a + 2))
lemma pmPsiNeg_def (κ₂ a D : ℝ) : pmPsiNeg κ₂ a D = fun r ↦
    (-(a * r ^ a + κ₂ * (1 - a)) * r ^ (a + 1) - D - Real.sqrt (pmDiscrim κ₂ a D r)) /
      (2 * κ₂ * r ^ (a + 2)) := by rfl
@[simp] lemma pmPsiNeg_apply (κ₂ a D r : ℝ) : pmPsiNeg κ₂ a D r =
    (-(a * r ^ a + κ₂ * (1 - a)) * r ^ (a + 1) - D - Real.sqrt (pmDiscrim κ₂ a D r)) /
      (2 * κ₂ * r ^ (a + 2)) := by rfl

/-- Reduced parabolic diffusion prefactor `λ̃` associated with logarithmic derivative `Ψ`. -/
noncomputable def pmLambdaTilde (κ₂ a D : ℝ) (Ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  κ₂ * r ^ (a + 2) * Ψ r + (κ₂ + a * r ^ a) * r ^ (a + 1) + D
lemma pmLambdaTilde_def (κ₂ a D : ℝ) (Ψ : ℝ → ℝ) : pmLambdaTilde κ₂ a D Ψ =
    fun r ↦ κ₂ * r ^ (a + 2) * Ψ r + (κ₂ + a * r ^ a) * r ^ (a + 1) + D := by rfl
@[simp] lemma pmLambdaTilde_apply (κ₂ a D : ℝ) (Ψ : ℝ → ℝ) (r : ℝ) : pmLambdaTilde κ₂ a D Ψ r =
    κ₂ * r ^ (a + 2) * Ψ r + (κ₂ + a * r ^ a) * r ^ (a + 1) + D := by rfl

private noncomputable def pmPsiBranch (κ₂ a D s r : ℝ) : ℝ :=
  (-(a * r ^ a + κ₂ * (1 - a)) * r ^ (a + 1) - D + s * Real.sqrt (pmDiscrim κ₂ a D r)) /
    (2 * κ₂ * r ^ (a + 2))
private lemma pmPsiPos_eq_branch (κ₂ a D : ℝ) : pmPsiPos κ₂ a D = pmPsiBranch κ₂ a D 1 := by
  funext r; simp [pmPsiBranch]
private lemma pmPsiNeg_eq_branch (κ₂ a D : ℝ) : pmPsiNeg κ₂ a D = pmPsiBranch κ₂ a D (-1) := by
  funext r; simp [pmPsiBranch, sub_eq_add_neg, neg_mul]
private lemma pmDiscrim_eq_AB (κ₂ a D : ℝ) {r : ℝ} (hr : 0 < r) :
    pmDiscrim κ₂ a D r = (D + a * r ^ (2 * a + 1) - κ₂ * (a + 1) * r ^ (a + 1)) ^ 2 +
      4 * (a * r ^ (2 * a + 1)) * (κ₂ * (a + 1) * r ^ (a + 1)) := by
  have hp : r ^ (3 * a + 2) = r ^ (2 * a + 1) * r ^ (a + 1) := by
    rw [show 3 * a + 2 = (2 * a + 1) + (a + 1) by ring, Real.rpow_add hr]
  simp only [pmDiscrim_apply, hp, rpow_two_a_one hr a]; ring

/-- The discriminant `pmDiscrim` is strictly positive on `(0, ∞)`. -/
theorem pmDiscrim_pos {κ₂ a D r : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) (hr : 0 < r) :
    0 < pmDiscrim κ₂ a D r := by rw [pmDiscrim_apply]; positivity

/-- Strict upper bound `pmDiscrim < (D + a * r^(2a+1) + κ₂(a+1) r^(a+1))^2`. -/
theorem pmDiscrim_lt_sq {κ₂ a D r : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) (hD : 0 < D) (hr : 0 < r) :
    pmDiscrim κ₂ a D r < (D + a * r ^ (2 * a + 1) + κ₂ * (a + 1) * r ^ (a + 1)) ^ 2 := by
  rw [pmDiscrim_eq_AB κ₂ a D hr]
  linarith [(by positivity : 0 < 4 * D * κ₂ * (a + 1) * r ^ (a + 1))]

private lemma sq_sqrt_pmDiscrim {κ₂ a D r : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) (hr : 0 < r) :
    Real.sqrt (pmDiscrim κ₂ a D r) ^ 2 =
      (D + a * r ^ (2 * a + 1) - κ₂ * (a + 1) * r ^ (a + 1)) ^ 2 +
        4 * (a * r ^ (2 * a + 1)) * (κ₂ * (a + 1) * r ^ (a + 1)) :=
  (Real.sq_sqrt (pmDiscrim_pos hκ₂ ha hr).le).trans (pmDiscrim_eq_AB κ₂ a D hr)
private lemma pmS_pos {κ₂ a D r : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) (hr : 0 < r) :
    0 < (D + a * r ^ (2 * a + 1) - κ₂ * (a + 1) * r ^ (a + 1) +
      Real.sqrt (pmDiscrim κ₂ a D r)) / 2 := by
  have hlt : (D + a * r ^ (2 * a + 1) - κ₂ * (a + 1) * r ^ (a + 1)) ^ 2 < pmDiscrim κ₂ a D r := by
    rw [pmDiscrim_eq_AB κ₂ a D hr]
    linarith [(by positivity : 0 < 4 * (a * r ^ (2 * a + 1)) * (κ₂ * (a + 1) * r ^ (a + 1)))]
  linarith [neg_le_abs (D + a * r ^ (2 * a + 1) - κ₂ * (a + 1) * r ^ (a + 1)),
    abs_lt_sqrt_of_sq_lt hlt]
private lemma pmPsiBranch_implicit {κ₂ a D r s : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) (hr : 0 < r)
    (hs : s ^ 2 = 1) :
    κ₂ * r ^ (a + 3) * (pmPsiBranch κ₂ a D s r) ^ 2 +
        ((a * r ^ a + κ₂ * (1 - a)) * r ^ (a + 2) + D * r) * pmPsiBranch κ₂ a D s r +
        (D - a * (κ₂ + a * r ^ a) * r ^ (a + 1)) = 0 := by
  have hsq := sq_sqrt_pmDiscrim (D := D) hκ₂ ha hr
  have h3 : r ^ (a + 3) = r ^ (a + 2) * r := by
    rw [show a + 3 = (a + 2) + 1 by ring, rpow_add_one hr]
  simp only [pmPsiBranch]; field_simp [hκ₂.ne', (Real.rpow_pos_of_pos hr (a + 2)).ne']
  rw [h3, rpow_add_two hr a]; rw [rpow_two_a_one hr a] at hsq
  linear_combination (r ^ 2 * r ^ (a + 1) * Real.sqrt (pmDiscrim κ₂ a D r) ^ 2) * hs +
    (r ^ 2 * r ^ (a + 1)) * hsq

/-- `pmPsiPos` satisfies the implicit quadratic ODE relation on `(0, ∞)`. -/
theorem pmPsiPos_implicit {κ₂ a D r : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) (hr : 0 < r) :
    κ₂ * r ^ (a + 3) * (pmPsiPos κ₂ a D r) ^ 2 +
        ((a * r ^ a + κ₂ * (1 - a)) * r ^ (a + 2) + D * r) * pmPsiPos κ₂ a D r +
        (D - a * (κ₂ + a * r ^ a) * r ^ (a + 1)) = 0 :=
  pmPsiPos_eq_branch κ₂ a D ▸ pmPsiBranch_implicit hκ₂ ha hr (by norm_num)

/-- `pmPsiNeg` satisfies the implicit quadratic ODE relation on `(0, ∞)`. -/
theorem pmPsiNeg_implicit {κ₂ a D r : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) (hr : 0 < r) :
    κ₂ * r ^ (a + 3) * (pmPsiNeg κ₂ a D r) ^ 2 +
        ((a * r ^ a + κ₂ * (1 - a)) * r ^ (a + 2) + D * r) * pmPsiNeg κ₂ a D r +
        (D - a * (κ₂ + a * r ^ a) * r ^ (a + 1)) = 0 :=
  pmPsiNeg_eq_branch κ₂ a D ▸ pmPsiBranch_implicit hκ₂ ha hr (by norm_num)

/-- Rationalized alternate form of `pmPsiPos`. -/
theorem pmPsiPos_eq_alt {κ₂ a D r : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) (hr : 0 < r) :
    pmPsiPos κ₂ a D r = 2 * (a ^ 2 * r ^ (2 * a + 1) + κ₂ * a * r ^ (a + 1) - D) /
      (r * (D + a * r ^ (2 * a + 1) + κ₂ * (1 - a) * r ^ (a + 1) +
        Real.sqrt (pmDiscrim κ₂ a D r))) := by
  have hden : 0 < D + a * r ^ (2 * a + 1) + κ₂ * (1 - a) * r ^ (a + 1) +
      Real.sqrt (pmDiscrim κ₂ a D r) := by
    linarith [pmS_pos (D := D) hκ₂ ha hr, (by positivity : 0 < 2 * κ₂ * r ^ (a + 1))]
  have hsq := sq_sqrt_pmDiscrim (D := D) hκ₂ ha hr
  rw [pmPsiPos_apply, div_eq_div_iff (by positivity) (mul_ne_zero hr.ne' hden.ne'),
    rpow_add_two hr a, rpow_two_a_one hr a]; rw [rpow_two_a_one hr a] at hsq; nlinarith

/-- Exact singularity-canceling formula for `pmPsiPos κ₂ a D r * r + 1`. -/
theorem pmPsiPos_mul_add_one_eq {κ₂ a D r : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) (hr : 0 < r) :
    pmPsiPos κ₂ a D r * r + 1 = a * (a + 1) * r ^ (2 * a + 1) /
      ((D + a * r ^ (2 * a + 1) - κ₂ * (a + 1) * r ^ (a + 1) +
        Real.sqrt (pmDiscrim κ₂ a D r)) / 2) := by
  have hsq := sq_sqrt_pmDiscrim (D := D) hκ₂ ha hr
  rw [pmPsiPos_apply, div_mul_eq_mul_div, div_add_one (by positivity),
    div_eq_div_iff (by positivity) (pmS_pos (D := D) hκ₂ ha hr).ne', rpow_add_two hr a,
    rpow_two_a_one hr a]; rw [rpow_two_a_one hr a] at hsq; nlinarith

/-- `pmPsiPos κ₂ a D r * r + 1` is strictly positive on `(0, ∞)`. -/
theorem pmPsiPos_mul_add_one_pos {κ₂ a D r : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) (hr : 0 < r) :
    0 < pmPsiPos κ₂ a D r * r + 1 :=
  (pmPsiPos_mul_add_one_eq hκ₂ ha hr).symm ▸ div_pos (by positivity) (pmS_pos hκ₂ ha hr)

/-- Exact formula for `pmPsiNeg κ₂ a D r * r + 1` in terms of `S`. -/
theorem pmPsiNeg_mul_add_one_eq {κ₂ a D r : ℝ} (hκ₂ : 0 < κ₂) (hr : 0 < r) :
    pmPsiNeg κ₂ a D r * r + 1 = -((D + a * r ^ (2 * a + 1) - κ₂ * (a + 1) * r ^ (a + 1) +
      Real.sqrt (pmDiscrim κ₂ a D r)) / 2) / (κ₂ * r ^ (a + 1)) := by
  rw [pmPsiNeg_apply, div_mul_eq_mul_div, div_add_one (by positivity),
    div_eq_div_iff (by positivity) (by positivity), rpow_add_two hr a, rpow_two_a_one hr a]; ring

/-- `pmPsiNeg κ₂ a D r * r + 1` is strictly negative on `(0, ∞)`. -/
theorem pmPsiNeg_mul_add_one_neg {κ₂ a D r : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) (hr : 0 < r) :
    pmPsiNeg κ₂ a D r * r + 1 < 0 :=
  (pmPsiNeg_mul_add_one_eq hκ₂ hr).symm ▸
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (pmS_pos hκ₂ ha hr)) (by positivity)

/-- `pmPsiNeg κ₂ a D r` is strictly negative for all `r > 0`. -/
theorem pmPsiNeg_neg {κ₂ a D r : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) (hr : 0 < r) :
    pmPsiNeg κ₂ a D r < 0 := by nlinarith [pmPsiNeg_mul_add_one_neg (D := D) hκ₂ ha hr]

private lemma pmLambdaTilde_pmPsiBranch {κ₂ a D r s : ℝ} (hκ₂ : 0 < κ₂) (hr : 0 < r) :
    pmLambdaTilde κ₂ a D (pmPsiBranch κ₂ a D s) r =
      (κ₂ * (a + 1) * r ^ (a + 1) + a * r ^ (2 * a + 1) + D +
        s * Real.sqrt (pmDiscrim κ₂ a D r)) / 2 := by
  simp only [pmLambdaTilde_apply, pmPsiBranch]; rw [rpow_two_a_one hr a]
  field_simp [hκ₂.ne', (Real.rpow_pos_of_pos hr (a + 2)).ne']; ring

/-- Closed form of `pmLambdaTilde` along the positive branch `pmPsiPos`. -/
theorem pmLambdaTilde_pmPsiPos {κ₂ a D r : ℝ} (hκ₂ : 0 < κ₂) (hr : 0 < r) :
    pmLambdaTilde κ₂ a D (pmPsiPos κ₂ a D) r = (κ₂ * (a + 1) * r ^ (a + 1) + a * r ^ (2 * a + 1) +
      D + Real.sqrt (pmDiscrim κ₂ a D r)) / 2 := by
  rw [pmPsiPos_eq_branch, pmLambdaTilde_pmPsiBranch hκ₂ hr, one_mul]

/-- Closed form of `pmLambdaTilde` along the negative branch `pmPsiNeg`. -/
theorem pmLambdaTilde_pmPsiNeg {κ₂ a D r : ℝ} (hκ₂ : 0 < κ₂) (hr : 0 < r) :
    pmLambdaTilde κ₂ a D (pmPsiNeg κ₂ a D) r = (κ₂ * (a + 1) * r ^ (a + 1) + a * r ^ (2 * a + 1) +
      D - Real.sqrt (pmDiscrim κ₂ a D r)) / 2 := by
  rw [pmPsiNeg_eq_branch, pmLambdaTilde_pmPsiBranch hκ₂ hr]; ring

/-- `pmLambdaTilde` is strictly positive along `pmPsiPos` on `(0, ∞)`. -/
theorem pmLambdaTilde_pmPsiPos_pos {κ₂ a D r : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) (hD : 0 < D)
    (hr : 0 < r) : 0 < pmLambdaTilde κ₂ a D (pmPsiPos κ₂ a D) r := by
  rw [pmLambdaTilde_pmPsiPos hκ₂ hr]; linarith [Real.sqrt_nonneg (pmDiscrim κ₂ a D r),
    (by positivity : 0 < κ₂ * (a + 1) * r ^ (a + 1) + a * r ^ (2 * a + 1) + D)]

/-- `pmLambdaTilde` is strictly positive along `pmPsiNeg` on `(0, ∞)`. -/
theorem pmLambdaTilde_pmPsiNeg_pos {κ₂ a D r : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) (hD : 0 < D)
    (hr : 0 < r) : 0 < pmLambdaTilde κ₂ a D (pmPsiNeg κ₂ a D) r := by
  rw [pmLambdaTilde_pmPsiNeg hκ₂ hr]
  linarith [(Real.sqrt_lt' (by positivity)).mpr (pmDiscrim_lt_sq hκ₂ ha hD hr)]

private lemma pmLambdaTilde_compat_of_implicit {κ₂ a D r : ℝ} (hr : 0 < r) {Ψ : ℝ → ℝ}
    (himp : κ₂ * r ^ (a + 3) * (Ψ r) ^ 2 + ((a * r ^ a + κ₂ * (1 - a)) * r ^ (a + 2) + D * r) *
        Ψ r + (D - a * (κ₂ + a * r ^ a) * r ^ (a + 1)) = 0) :
    pmLambdaTilde κ₂ a D Ψ r * (Ψ r * r + 1) =
      (a + 1) * (κ₂ * r ^ (a + 2) * Ψ r + (κ₂ + a * r ^ a) * r ^ (a + 1)) := by
  rw [show r ^ (a + 3) = r ^ (a + 2) * r by
    rw [show a + 3 = (a + 2) + 1 by ring, rpow_add_one hr], rpow_add_two hr a] at himp
  simp only [pmLambdaTilde_apply, rpow_add_two hr a]; linear_combination himp

/-- Compatibility identity equating the `Δθ` and `Δρ` coefficients along `pmPsiPos`. -/
theorem pmLambdaTilde_pmPsiPos_compat {κ₂ a D r : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) (hr : 0 < r) :
    pmLambdaTilde κ₂ a D (pmPsiPos κ₂ a D) r * (pmPsiPos κ₂ a D r * r + 1) =
      (a + 1) * (κ₂ * r ^ (a + 2) * pmPsiPos κ₂ a D r + (κ₂ + a * r ^ a) * r ^ (a + 1)) :=
  pmLambdaTilde_compat_of_implicit hr (pmPsiPos_implicit hκ₂ ha hr)

/-- Compatibility identity equating the `Δθ` and `Δρ` coefficients along `pmPsiNeg`. -/
theorem pmLambdaTilde_pmPsiNeg_compat {κ₂ a D r : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) (hr : 0 < r) :
    pmLambdaTilde κ₂ a D (pmPsiNeg κ₂ a D) r * (pmPsiNeg κ₂ a D r * r + 1) =
      (a + 1) * (κ₂ * r ^ (a + 2) * pmPsiNeg κ₂ a D r + (κ₂ + a * r ^ a) * r ^ (a + 1)) :=
  pmLambdaTilde_compat_of_implicit hr (pmPsiNeg_implicit hκ₂ ha hr)

private lemma contDiffOn_pmPsiBranch {κ₂ a D : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) (s : ℝ) :
    ContDiffOn ℝ ∞ (pmPsiBranch κ₂ a D s) (Ioi 0) := by
  have hrp (p : ℝ) : ContDiffOn ℝ ∞ (fun r : ℝ ↦ r ^ p) (Ioi 0) :=
    contDiffOn_id.rpow contDiffOn_const fun _ hr ↦ ne_of_gt hr
  have hsqrt : ContDiffOn ℝ ∞ (fun r : ℝ ↦ Real.sqrt (pmDiscrim κ₂ a D r)) (Ioi 0) :=
    (((contDiffOn_const.add ((hrp (a + 1)).mul
      ((contDiffOn_const.mul (hrp a)).sub contDiffOn_const))).pow 2).add
      (contDiffOn_const.mul (hrp (3 * a + 2)))).sqrt fun r hr ↦ (pmDiscrim_pos hκ₂ ha hr).ne'
  refine (((((contDiffOn_const.mul (hrp a)).add contDiffOn_const).neg.mul
    (hrp (a + 1))).sub contDiffOn_const).add (contDiffOn_const.mul hsqrt)).div
    (contDiffOn_const.mul (hrp (a + 2))) fun r (hr : 0 < r) ↦ by positivity

/-- `pmPsiPos κ₂ a D` is `C^∞` on `(0, ∞)`. -/
theorem contDiffOn_pmPsiPos {κ₂ a D : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) :
    ContDiffOn ℝ ∞ (pmPsiPos κ₂ a D) (Ioi 0) :=
  pmPsiPos_eq_branch κ₂ a D ▸ contDiffOn_pmPsiBranch (D := D) hκ₂ ha 1

/-- `pmPsiNeg κ₂ a D` is `C^∞` on `(0, ∞)`. -/
theorem contDiffOn_pmPsiNeg {κ₂ a D : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) :
    ContDiffOn ℝ ∞ (pmPsiNeg κ₂ a D) (Ioi 0) :=
  pmPsiNeg_eq_branch κ₂ a D ▸ contDiffOn_pmPsiBranch (D := D) hκ₂ ha (-1)

/-! ### Weight functions `f_+` and `f_-` -/

/-- Positive-branch multiplier `f_+(r) = exp (∫ s in 1..r, Ψ_+(s))`. -/
noncomputable def pmWeightPos (κ₂ a D r : ℝ) : ℝ :=
  Real.exp (∫ s in (1 : ℝ)..r, pmPsiPos κ₂ a D s)
lemma pmWeightPos_def (κ₂ a D : ℝ) :
    pmWeightPos κ₂ a D = fun r ↦ Real.exp (∫ s in (1 : ℝ)..r, pmPsiPos κ₂ a D s) := by rfl
@[simp] lemma pmWeightPos_apply (κ₂ a D r : ℝ) :
    pmWeightPos κ₂ a D r = Real.exp (∫ s in (1 : ℝ)..r, pmPsiPos κ₂ a D s) := by rfl

/-- Negative-branch multiplier `f_-(r) = exp (∫ s in 1..r, Ψ_-(s))`. -/
noncomputable def pmWeightNeg (κ₂ a D r : ℝ) : ℝ :=
  Real.exp (∫ s in (1 : ℝ)..r, pmPsiNeg κ₂ a D s)
lemma pmWeightNeg_def (κ₂ a D : ℝ) :
    pmWeightNeg κ₂ a D = fun r ↦ Real.exp (∫ s in (1 : ℝ)..r, pmPsiNeg κ₂ a D s) := by rfl
@[simp] lemma pmWeightNeg_apply (κ₂ a D r : ℝ) :
    pmWeightNeg κ₂ a D r = Real.exp (∫ s in (1 : ℝ)..r, pmPsiNeg κ₂ a D s) := by rfl

/-- `pmWeightPos` is strictly positive everywhere. -/
theorem pmWeightPos_pos (κ₂ a D r : ℝ) : 0 < pmWeightPos κ₂ a D r := Real.exp_pos _

/-- `pmWeightNeg` is strictly positive everywhere. -/
theorem pmWeightNeg_pos (κ₂ a D r : ℝ) : 0 < pmWeightNeg κ₂ a D r := Real.exp_pos _

/-- Normalization `pmWeightPos κ₂ a D 1 = 1`. -/
theorem pmWeightPos_one (κ₂ a D : ℝ) : pmWeightPos κ₂ a D 1 = 1 := by simp

/-- Normalization `pmWeightNeg κ₂ a D 1 = 1`. -/
theorem pmWeightNeg_one (κ₂ a D : ℝ) : pmWeightNeg κ₂ a D 1 = 1 := by simp

private lemma hasDerivAt_integral_Ioi {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0)) {r : ℝ}
    (hr : 0 < r) : HasDerivAt (fun x ↦ ∫ s in (1 : ℝ)..x, g s) (g r) r :=
  intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_Ioi hg zero_lt_one hr)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hg r hr)
    (hg.continuousAt (Ioi_mem_nhds hr))
private lemma contDiffOn_exp_integral_Ioi {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Ioi 0)) :
    ContDiffOn ℝ ∞ (fun r ↦ Real.exp (∫ s in (1 : ℝ)..r, g s)) (Ioi 0) := by
  have hd : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (fun x ↦ ∫ s in (1 : ℝ)..x, g s) (g r) r :=
    fun _ hr ↦ hasDerivAt_integral_Ioi hg.continuousOn hr
  refine ContDiffOn.exp ?_
  rw [← show ((∞ : ℕ∞ω) + 1 : ℕ∞ω) = ∞ by simp, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨fun r hr ↦ (hd r hr).differentiableAt.differentiableWithinAt,
    fun h0 ↦ by simp at h0, hg.congr fun r hr ↦ (hd r hr).deriv⟩

/-- `pmWeightPos κ₂ a D` is `C^∞` on `(0, ∞)`. -/
theorem contDiffOn_pmWeightPos {κ₂ a D : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) :
    ContDiffOn ℝ ∞ (pmWeightPos κ₂ a D) (Ioi 0) :=
  pmWeightPos_def κ₂ a D ▸ contDiffOn_exp_integral_Ioi (contDiffOn_pmPsiPos (D := D) hκ₂ ha)

/-- `pmWeightNeg κ₂ a D` is `C^∞` on `(0, ∞)`. -/
theorem contDiffOn_pmWeightNeg {κ₂ a D : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) :
    ContDiffOn ℝ ∞ (pmWeightNeg κ₂ a D) (Ioi 0) :=
  pmWeightNeg_def κ₂ a D ▸ contDiffOn_exp_integral_Ioi (contDiffOn_pmPsiNeg (D := D) hκ₂ ha)

/-- Derivative relation `HasDerivAt pmWeightPos (pmWeightPos r * pmPsiPos r) r` on `(0, ∞)`. -/
theorem hasDerivAt_pmWeightPos {κ₂ a D r : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) (hr : 0 < r) :
    HasDerivAt (pmWeightPos κ₂ a D) (pmWeightPos κ₂ a D r * pmPsiPos κ₂ a D r) r := by
  simpa [pmWeightPos_def] using
    (hasDerivAt_integral_Ioi (contDiffOn_pmPsiPos (D := D) hκ₂ ha).continuousOn hr).exp

/-- Derivative relation `HasDerivAt pmWeightNeg (pmWeightNeg r * pmPsiNeg r) r` on `(0, ∞)`. -/
theorem hasDerivAt_pmWeightNeg {κ₂ a D r : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) (hr : 0 < r) :
    HasDerivAt (pmWeightNeg κ₂ a D) (pmWeightNeg κ₂ a D r * pmPsiNeg κ₂ a D r) r := by
  simpa [pmWeightNeg_def] using
    (hasDerivAt_integral_Ioi (contDiffOn_pmPsiNeg (D := D) hκ₂ ha).continuousOn hr).exp

/-- `pmWeightNeg κ₂ a D` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_pmWeightNeg {κ₂ a D : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) :
    StrictAntiOn (pmWeightNeg κ₂ a D) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
    (contDiffOn_pmWeightNeg (D := D) hκ₂ ha).continuousOn fun r hr ↦ ?_
  rw [interior_Ioi] at hr; rw [(hasDerivAt_pmWeightNeg (D := D) hκ₂ ha hr).deriv]
  exact mul_neg_of_pos_of_neg (pmWeightNeg_pos κ₂ a D r) (pmPsiNeg_neg hκ₂ ha hr)

/-! ### Asymptotics of `pmWeightPos` and `pmWeightNeg` -/

private lemma pmExp_integral_mul_r {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0)) {r : ℝ}
    (hr : 0 < r) : Real.exp (∫ s in (1 : ℝ)..r, g s) * r =
      Real.exp (∫ s in (1 : ℝ)..r, (g s + 1 / s)) := by
  rw [intervalIntegral.integral_add (intervalIntegrable_Ioi hg zero_lt_one hr)
      (intervalIntegrable_div_Ioi 1 zero_lt_one hr), integral_const_div_Ioi 1 zero_lt_one hr,
    Real.log_one, sub_zero, one_mul, Real.exp_add, Real.exp_log hr]

/-- Large-density two-sided bounds `c r ^ a ≤ pmWeightPos r ≤ C r ^ a` for `r ≥ 1`. -/
theorem exists_pmWeightPos_bounds_large {κ₂ a D : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) (hD : 0 < D) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r ≥ 1,
      c * r ^ a ≤ pmWeightPos κ₂ a D r ∧ pmWeightPos κ₂ a D r ≤ C * r ^ a := by
  let M : ℝ := 2 * D * (a + 1) / (a * (2 * a + 1))
  refine ⟨Real.exp (-M), 1, Real.exp_pos _, zero_lt_one, fun r hr1 ↦ ?_⟩
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hcp := (contDiffOn_pmPsiPos (D := D) hκ₂ ha).continuousOn
  have hpt : ∀ s : ℝ, 0 < s → -(2 * D * (a + 1) / a) * s ^ (-2 * a - 2) ≤
      pmPsiPos κ₂ a D s - a / s ∧ pmPsiPos κ₂ a D s - a / s ≤ 0 := by
    intro s hs; set sq := Real.sqrt (pmDiscrim κ₂ a D s)
    have hsq := sq_sqrt_pmDiscrim (D := D) hκ₂ ha hs
    have heq : pmPsiPos κ₂ a D s - a / s = -(2 * D * (a + 1)) /
        (s * (sq + D + a * s ^ (2 * a + 1) + κ₂ * (a + 1) * s ^ (a + 1))) := by
      rw [pmPsiPos_apply, rpow_add_two hs a, div_sub_div _ _ (by positivity) hs.ne',
        div_eq_div_iff (by positivity) (by positivity)]
      rw [rpow_two_a_one hs a] at hsq ⊢; linear_combination s ^ 2 * hsq
    refine ⟨?_, heq ▸ div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)⟩
    rw [heq, show (-2 * a - 2 : ℝ) = -(2 * a + 2) by ring, Real.rpow_neg hs.le,
      show 2 * a + 2 = (2 * a + 1) + 1 by ring, rpow_add_one hs,
      show -(2 * D * (a + 1) / a) * (s ^ (2 * a + 1) * s)⁻¹ =
        -(2 * D * (a + 1)) / (s * (a * s ^ (2 * a + 1))) by
          field_simp [hs.ne', ha.ne', (Real.rpow_pos_of_pos hs (2 * a + 1)).ne'],
      neg_div, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (by
        linarith [(by positivity : 0 ≤ sq + D + κ₂ * (a + 1) * s ^ (a + 1))]) hs.le))
  have hii := (intervalIntegrable_Ioi hcp zero_lt_one hrpos).sub
    (intervalIntegrable_div_Ioi a zero_lt_one hrpos)
  have hint_np : ∫ s in (1 : ℝ)..r, (pmPsiPos κ₂ a D s - a / s) ≤ 0 := by
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hr1 fun s hs ↦
      neg_nonneg.mpr (hpt s (lt_of_lt_of_le zero_lt_one hs.1)).2
  have hint_ge : -M ≤ ∫ s in (1 : ℝ)..r, (pmPsiPos κ₂ a D s - a / s) := by
    have hle := (intervalIntegral.integral_mono_on hr1 ((intervalIntegrable_rpow_Ioi
      (-2 * a - 2) zero_lt_one hrpos).const_mul _) hii fun s hs ↦
      (hpt s (lt_of_lt_of_le zero_lt_one hs.1)).1).trans_eq'
      (by rw [intervalIntegral.integral_const_mul])
    have hi := integral_rpow_Ici_le (p := -2 * a - 2) (by linarith) hr1
    rw [show -(-2 * a - 2) - 1 = 2 * a + 1 by ring] at hi
    exact (show -M = -(2 * D * (a + 1) / a) * (1 / (2 * a + 1)) by
      dsimp [M]; field_simp [ha.ne', (by positivity : 2 * a + 1 ≠ 0)]) ▸
      (mul_le_mul_of_nonpos_left hi (neg_nonpos.mpr (by positivity))).trans hle
  have hmul : pmWeightPos κ₂ a D r =
      Real.exp (∫ s in (1 : ℝ)..r, (pmPsiPos κ₂ a D s - a / s)) * r ^ a := by
    rw [pmWeightPos_apply, Real.rpow_def_of_pos hrpos, mul_comm (Real.log r) a, ← Real.exp_add,
      ← show ∫ s in (1 : ℝ)..r, a / s = a * Real.log r by
        rw [integral_const_div_Ioi a zero_lt_one hrpos, Real.log_one, sub_zero],
      ← intervalIntegral.integral_add hii (intervalIntegrable_div_Ioi a zero_lt_one hrpos)]
    simp only [sub_add_cancel]
  rw [hmul]
  exact ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hint_ge) (by positivity),
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hint_np) (by positivity)).trans_eq (by simp)⟩

/-- Small-density two-sided bounds `c r⁻¹ ≤ pmWeightPos r ≤ C r⁻¹` on `(0, 1]`. -/
theorem exists_pmWeightPos_bounds_small {κ₂ a D : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) (hD : 0 < D) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r ∈ Ioc 0 1,
      c * r⁻¹ ≤ pmWeightPos κ₂ a D r ∧ pmWeightPos κ₂ a D r ≤ C * r⁻¹ := by
  let r₀ : ℝ := min 1 ((D / 2 / (κ₂ * (a + 1))) ^ (1 / (a + 1)))
  have hr₀_pos : 0 < r₀ := lt_min zero_lt_one (by positivity)
  have hr₀_pow : κ₂ * (a + 1) * r₀ ^ (a + 1) ≤ D / 2 := mul_rpow_le_of_le_div_rpow
    (by positivity) (by positivity) (by positivity) (min_le_right _ _) hr₀_pos.le
  have hcp := (contDiffOn_pmPsiPos (D := D) hκ₂ ha).continuousOn
  have hcs : ContinuousOn (fun s ↦ pmPsiPos κ₂ a D s + 1 / s) (Ioi 0) :=
    hcp.add (contOn_div_Ioi 1)
  obtain ⟨C₂, hC₂, hCIcc⟩ := continuousOn_bddAbove_Icc hcs hr₀_pos (v := 1)
  let C₁ : ℝ := 2 * a * (a + 1) / D
  refine ⟨Real.exp (-(C₁ / (2 * a + 1) + C₂)), 1, Real.exp_pos _, zero_lt_one,
    fun r ⟨hrpos, hr1⟩ ↦ ?_⟩
  have hprod : pmWeightPos κ₂ a D r * r =
      Real.exp (-(∫ s in r..1, (pmPsiPos κ₂ a D s + 1 / s))) := by
    rw [pmWeightPos_apply, pmExp_integral_mul_r hcp hrpos, intervalIntegral.integral_symm r 1]
  have hupper_s : ∀ s ∈ Ioc (0 : ℝ) 1, pmPsiPos κ₂ a D s + 1 / s ≤ C₁ * s ^ (2 * a) + C₂ := by
    intro s ⟨hs0, hs1⟩; by_cases hs_r₀ : s ≤ r₀
    · have hp : κ₂ * (a + 1) * s ^ (a + 1) ≤ κ₂ * (a + 1) * r₀ ^ (a + 1) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs0.le hs_r₀ (by positivity)) (by positivity)
      have hX : D / 2 ≤ D + a * s ^ (2 * a + 1) - κ₂ * (a + 1) * s ^ (a + 1) := by
        linarith [(by positivity : 0 ≤ a * s ^ (2 * a + 1))]
      have hsq_ge : D / 2 ≤ Real.sqrt (pmDiscrim κ₂ a D s) := by
        rw [pmDiscrim_eq_AB κ₂ a D hs0]
        exact Real.le_sqrt_of_sq_le (by linarith [pow_le_pow_left₀ (by positivity) hX 2,
          (by positivity : 0 ≤ 4 * (a * s ^ (2 * a + 1)) * (κ₂ * (a + 1) * s ^ (a + 1)))])
      have hbd1 : pmPsiPos κ₂ a D s * s + 1 ≤ a * (a + 1) * s ^ (2 * a + 1) / (D / 2) := by
        rw [pmPsiPos_mul_add_one_eq (D := D) hκ₂ ha hs0]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have hbd : pmPsiPos κ₂ a D s + 1 / s ≤ C₁ * s ^ (2 * a) := by
        rw [show pmPsiPos κ₂ a D s + 1 / s = (pmPsiPos κ₂ a D s * s + 1) / s by
          field_simp [hs0.ne']]
        refine (div_le_div_of_nonneg_right hbd1 hs0.le).trans_eq ?_
        rw [rpow_add_one hs0 (2 * a)]; dsimp [C₁]; field_simp [hs0.ne', hD.ne']
      linarith
    · linarith [hCIcc s ⟨le_of_not_ge hs_r₀, hs1⟩, (by positivity : 0 ≤ C₁ * s ^ (2 * a))]
  have hint_le := integral_const_mul_rpow_add_le hcs hrpos hr1 (by linarith)
    (by positivity) hC₂ hupper_s
  have hint_nn : 0 ≤ ∫ s in r..1, (pmPsiPos κ₂ a D s + 1 / s) :=
    intervalIntegral.integral_nonneg hr1 fun s hs ↦ by
      have hs0 : 0 < s := lt_of_lt_of_le hrpos hs.1
      rw [show pmPsiPos κ₂ a D s + 1 / s = (pmPsiPos κ₂ a D s * s + 1) / s by field_simp [hs0.ne']]
      exact div_nonneg (pmPsiPos_mul_add_one_pos (D := D) hκ₂ ha hs0).le hs0.le
  have hl : Real.exp (-(C₁ / (2 * a + 1) + C₂)) ≤ pmWeightPos κ₂ a D r * r :=
    hprod ▸ Real.exp_le_exp.mpr (by linarith)
  have hu : pmWeightPos κ₂ a D r * r ≤ 1 :=
    hprod ▸ (Real.exp_le_exp.mpr (by linarith)).trans_eq Real.exp_zero
  exact ⟨(mul_le_mul_of_nonneg_right hl (by positivity)).trans_eq (by field_simp [hrpos.ne']),
    (by field_simp [hrpos.ne'] : pmWeightPos κ₂ a D r = (pmWeightPos κ₂ a D r * r) * r⁻¹) ▸
      mul_le_mul_of_nonneg_right hu (by positivity)⟩

/-- Large-density upper bound `pmWeightNeg r * r ≤ C * exp(-(1 / κ₂) * r ^ a)` for `r ≥ 1`. -/
theorem exists_pmWeightNeg_upper_large {κ₂ a D : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ≥ 1,
      pmWeightNeg κ₂ a D r * r ≤ C * Real.exp (-((1 / κ₂) * r ^ a)) := by
  refine ⟨Real.exp (1 / κ₂), Real.exp_pos _, fun r hr1 ↦ ?_⟩
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hcp := (contDiffOn_pmPsiNeg (D := D) hκ₂ ha).continuousOn
  have hprod : pmWeightNeg κ₂ a D r * r =
      Real.exp (∫ s in (1 : ℝ)..r, (pmPsiNeg κ₂ a D s + 1 / s)) :=
    pmWeightNeg_apply κ₂ a D r ▸ pmExp_integral_mul_r hcp hrpos
  have hint_le : ∫ s in (1 : ℝ)..r, (pmPsiNeg κ₂ a D s + 1 / s) ≤ 1 / κ₂ - (1 / κ₂) * r ^ a := by
    refine (intervalIntegral.integral_mono_on hr1 ((intervalIntegrable_Ioi hcp zero_lt_one
      hrpos).add (intervalIntegrable_div_Ioi 1 zero_lt_one hrpos)) ((intervalIntegrable_rpow_Ioi
      (a - 1) zero_lt_one hrpos).const_mul (-(a / κ₂))) fun s hs ↦ ?_).trans_eq (by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
          Real.one_rpow, show (a - 1 + 1 : ℝ) = a by ring]; field_simp [hκ₂.ne', ha.ne']; ring)
    have hsp : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
    have hlt : (a * s ^ (2 * a + 1) + κ₂ * (a + 1) * s ^ (a + 1) - D) ^ 2 <
        pmDiscrim κ₂ a D s := by
      rw [pmDiscrim_eq_AB κ₂ a D hsp]; linarith [(by positivity : 0 < 4 * a * D * s ^ (2 * a + 1))]
    have hsqrt := (le_abs_self _).trans_lt (abs_lt_sqrt_of_sq_lt hlt)
    rw [show pmPsiNeg κ₂ a D s + 1 / s = (pmPsiNeg κ₂ a D s * s + 1) / s by field_simp [hsp.ne'],
      pmPsiNeg_mul_add_one_eq hκ₂ hsp,
      show -(a / κ₂) * s ^ (a - 1) = (-(a * s ^ (2 * a + 1)) / (κ₂ * s ^ (a + 1))) / s by
        rw [rpow_two_a_one hsp a, show s ^ a = s ^ (a - 1) * s by
            rw [← rpow_add_one hsp, sub_add_cancel]]
        field_simp [hκ₂.ne', hsp.ne', (Real.rpow_pos_of_pos hsp (a + 1)).ne']]
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) (by positivity)) hsp.le
  exact hprod ▸ (Real.exp_le_exp.mpr hint_le).trans_eq (by rw [sub_eq_add_neg, Real.exp_add])

private lemma contOn_div_mul_rpow {κ₂ D p : ℝ} (hκ₂ : 0 < κ₂) :
    ContinuousOn (fun s : ℝ ↦ D / (κ₂ * s ^ p)) (Ioi 0) :=
  continuousOn_const.div (continuousOn_const.mul (contOn_rpow_Ioi p))
    fun _ (hx : 0 < _) ↦ mul_ne_zero hκ₂.ne' (Real.rpow_pos_of_pos hx _).ne'
private lemma pmWeightNeg_small_decomp {κ₂ a D r : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) (hr : 0 < r) :
    pmWeightNeg κ₂ a D r * r =
      Real.exp (-(∫ s in r..1, (pmPsiNeg κ₂ a D s - a / s + D / (κ₂ * s ^ (a + 2)))) -
          D / (κ₂ * (a + 1))) *
        r ^ (a + 1) * Real.exp (D / (κ₂ * (a + 1)) * r ^ (-a - 1)) := by
  have hcp := (contDiffOn_pmPsiNeg (D := D) hκ₂ ha).continuousOn
  have hD_able := intervalIntegrable_Ioi (contOn_div_mul_rpow (D := D) (p := a + 2) hκ₂)
    hr zero_lt_one
  have hD_int : ∫ s in r..1, D / (κ₂ * s ^ (a + 2)) =
      D / (κ₂ * (a + 1)) * (r ^ (-a - 1) - 1) := by
    rw [intervalIntegral.integral_congr (g := fun s ↦ (D / κ₂) * s ^ (-a - 2)) fun s hs ↦ by
        dsimp; rw [show (-a - 2 : ℝ) = -(a + 2) by ring,
          Real.rpow_neg (mem_uIcc_pos hr zero_lt_one hs).le]; ring,
      intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by linarith, fun h0 ↦ (mem_uIcc_pos hr zero_lt_one h0).false⟩),
      Real.one_rpow, show (-a - 2 + 1 : ℝ) = -a - 1 by ring]
    field_simp [hκ₂.ne', (by positivity : a + 1 ≠ 0), (by linarith : (-a - 1 : ℝ) ≠ 0)]; ring
  have hint1 := ((intervalIntegrable_Ioi hcp hr zero_lt_one).sub
    (intervalIntegrable_div_Ioi a hr zero_lt_one)).add hD_able
  have ha1 := intervalIntegrable_div_Ioi (a + 1) hr zero_lt_one
  have hsum : ∫ s in r..1, (pmPsiNeg κ₂ a D s + 1 / s) =
      (∫ s in r..1, (pmPsiNeg κ₂ a D s - a / s + D / (κ₂ * s ^ (a + 2)))) +
        (∫ s in r..1, (a + 1) / s) - (∫ s in r..1, D / (κ₂ * s ^ (a + 2))) := by
    rw [← intervalIntegral.integral_add hint1 ha1,
      ← intervalIntegral.integral_sub (hint1.add ha1) hD_able]; congr 1; funext s; ring
  rw [pmWeightNeg_apply, pmExp_integral_mul_r hcp hr, intervalIntegral.integral_symm r 1, hsum,
    integral_const_div_Ioi (a + 1) hr zero_lt_one, Real.log_one, zero_sub, hD_int,
    show -((∫ s in r..1, (pmPsiNeg κ₂ a D s - a / s + D / (κ₂ * s ^ (a + 2)))) +
      (a + 1) * -Real.log r - D / (κ₂ * (a + 1)) * (r ^ (-a - 1) - 1)) =
      -(∫ s in r..1, (pmPsiNeg κ₂ a D s - a / s + D / (κ₂ * s ^ (a + 2)))) -
        D / (κ₂ * (a + 1)) + (a + 1) * Real.log r + D / (κ₂ * (a + 1)) * r ^ (-a - 1) by ring]
  simp only [Real.exp_add]; rw [mul_comm (a + 1) (Real.log r), ← Real.rpow_def_of_pos hr]
private lemma pmPsiNeg_small_profile_eq {κ₂ a D s : ℝ} (hκ₂ : 0 < κ₂) (hs : 0 < s) :
    pmPsiNeg κ₂ a D s - a / s + D / (κ₂ * s ^ (a + 2)) =
      (D - a * s ^ (2 * a + 1) - κ₂ * (a + 1) * s ^ (a + 1) -
        Real.sqrt (pmDiscrim κ₂ a D s)) / (2 * κ₂ * s ^ (a + 2)) := by
  rw [pmPsiNeg_apply, rpow_add_two hs a, rpow_two_a_one hs a]
  field_simp [hκ₂.ne', hs.ne', (Real.rpow_pos_of_pos hs (a + 1)).ne']; ring

/-- Small-density lower bound for `pmWeightNeg r * r` on `(0, 1]`. -/
theorem exists_pmWeightNeg_lower_small {κ₂ a D : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) (hD : 0 < D) :
    ∃ c : ℝ, 0 < c ∧ ∀ r ∈ Ioc 0 1,
      c * r ^ (a + 1) * Real.exp (D / (κ₂ * (a + 1)) * r ^ (-a - 1)) ≤
        pmWeightNeg κ₂ a D r * r := by
  refine ⟨Real.exp (-(D / (κ₂ * (a + 1)))), Real.exp_pos _, fun r ⟨hrpos, hr1⟩ ↦ ?_⟩
  rw [pmWeightNeg_small_decomp hκ₂ ha hrpos, mul_assoc _ (r ^ (a + 1)), mul_assoc _ (r ^ (a + 1))]
  have hint_nn : 0 ≤ -(∫ s in r..1, (pmPsiNeg κ₂ a D s - a / s + D / (κ₂ * s ^ (a + 2)))) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hr1 fun s hs ↦ neg_nonneg.mpr ?_
    have hsp : 0 < s := lt_of_lt_of_le hrpos hs.1
    have hlt : (D - a * s ^ (2 * a + 1) - κ₂ * (a + 1) * s ^ (a + 1)) ^ 2 <
        pmDiscrim κ₂ a D s := by
      rw [pmDiscrim_eq_AB κ₂ a D hsp]
      linarith [(by positivity : 0 < 4 * a * D * s ^ (2 * a + 1))]
    have hsqrt := (le_abs_self _).trans_lt (abs_lt_sqrt_of_sq_lt hlt)
    rw [pmPsiNeg_small_profile_eq hκ₂ hsp]
    exact (div_neg_of_neg_of_pos (by linarith) (by positivity)).le
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)

/-- Small-density upper bound for `pmWeightNeg r * r` on `(0, 1]`. -/
theorem exists_pmWeightNeg_upper_small {κ₂ a D : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Ioc 0 1,
      pmWeightNeg κ₂ a D r * r ≤
        C * r ^ (a + 1) * Real.exp (D / (κ₂ * (a + 1)) * r ^ (-a - 1)) := by
  let r₀ : ℝ := min 1 (min ((D / 4 / a) ^ (1 / (2 * a + 1)))
    ((D / 4 / (κ₂ * (a + 1))) ^ (1 / (a + 1))))
  have hr₀_pos : 0 < r₀ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hr₀_u : a * r₀ ^ (2 * a + 1) ≤ D / 4 := mul_rpow_le_of_le_div_rpow ha (by positivity)
    (by positivity) ((min_le_right _ _).trans (min_le_left _ _)) hr₀_pos.le
  have hr₀_v : κ₂ * (a + 1) * r₀ ^ (a + 1) ≤ D / 4 := mul_rpow_le_of_le_div_rpow (by positivity)
    (by positivity) (by positivity) ((min_le_right _ _).trans (min_le_right _ _)) hr₀_pos.le
  have hce : ContinuousOn
      (fun s ↦ -(pmPsiNeg κ₂ a D s - a / s + D / (κ₂ * s ^ (a + 2)))) (Ioi 0) :=
    (((contDiffOn_pmPsiNeg (D := D) hκ₂ ha).continuousOn.sub (contOn_div_Ioi a)).add
      (contOn_div_mul_rpow (D := D) (p := a + 2) hκ₂)).neg
  obtain ⟨B, hB, hBIcc⟩ := continuousOn_bddAbove_Icc hce hr₀_pos (v := 1)
  refine ⟨Real.exp (4 / κ₂ + B - D / (κ₂ * (a + 1))), Real.exp_pos _, fun r ⟨hrpos, hr1⟩ ↦ ?_⟩
  rw [pmWeightNeg_small_decomp hκ₂ ha hrpos, mul_assoc _ (r ^ (a + 1)), mul_assoc _ (r ^ (a + 1))]
  have hpoint : ∀ s ∈ Ioc (0 : ℝ) 1,
      -(pmPsiNeg κ₂ a D s - a / s + D / (κ₂ * s ^ (a + 2))) ≤ (4 * a / κ₂) * s ^ (a - 1) + B := by
    intro s ⟨hs0, hs1⟩; by_cases hsr₀ : s ≤ r₀
    · have hu_le : a * s ^ (2 * a + 1) ≤ D / 4 := (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hs0.le hsr₀ (by positivity)) ha.le).trans hr₀_u
      have hv_le : κ₂ * (a + 1) * s ^ (a + 1) ≤ D / 4 := (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hs0.le hsr₀ (by positivity)) (by positivity)).trans hr₀_v
      set T := D - a * s ^ (2 * a + 1) - κ₂ * (a + 1) * s ^ (a + 1)
      set sq := Real.sqrt (pmDiscrim κ₂ a D s)
      have hsum_ge : D / 2 ≤ sq + T := by linarith [Real.sqrt_nonneg (pmDiscrim κ₂ a D s)]
      have hnum_le : sq - T ≤ 8 * a * s ^ (2 * a + 1) := by
        rw [show sq - T = 4 * a * D * s ^ (2 * a + 1) / (sq + T) by
          rw [eq_div_iff (by linarith)]; nlinarith [sq_sqrt_pmDiscrim (D := D) hκ₂ ha hs0]]
        exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hsum_ge).trans_eq
          (by field_simp [hD.ne']; ring)
      have hbd : (sq - T) / (2 * κ₂ * s ^ (a + 2)) ≤ (4 * a / κ₂) * s ^ (a - 1) := by
        refine (div_le_div_of_nonneg_right hnum_le (by positivity)).trans_eq ?_
        rw [show s ^ (2 * a + 1) = s ^ (a + 2) * s ^ (a - 1) by
          rw [← Real.rpow_add hs0]; congr 1; ring]
        field_simp [hκ₂.ne', (Real.rpow_pos_of_pos hs0 (a + 2)).ne']; ring
      rw [pmPsiNeg_small_profile_eq hκ₂ hs0, ← neg_div, neg_sub]; linarith
    · linarith [hBIcc s ⟨le_of_not_ge hsr₀, hs1⟩,
        (by positivity : 0 ≤ (4 * a / κ₂) * s ^ (a - 1))]
  have hint_neg_le : -(∫ s in r..1, (pmPsiNeg κ₂ a D s - a / s + D / (κ₂ * s ^ (a + 2)))) ≤
      4 / κ₂ + B := by
    rw [← intervalIntegral.integral_neg]
    exact (integral_const_mul_rpow_add_le hce hrpos hr1 (by linarith) (by positivity) hB
      hpoint).trans_eq (by rw [show a - 1 + 1 = a by ring]; field_simp [ha.ne', hκ₂.ne'])
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)

/-- Counterexample showing the unscaled low-density multiplier bound fails when `0 < κ₁ < 1`. -/
theorem not_exists_unscaled_pmWeightNeg_bound {κ₁ κ₂ a D : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₁_lt : κ₁ < 1) (hκ₂ : 0 < κ₂) (ha : 0 < a) (hD : 0 < D) :
    ¬ ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      pmWeightNeg κ₂ a (κ₁ ^ (1 / a) * D) (κ₁ ^ (1 / a) * r) * (κ₁ ^ (1 / a) * r) ≤
        C * r * Real.exp (D / (κ₂ * (a + 1)) * r ^ (-a - 1)) := by
  rintro ⟨C, hC⟩; let s : ℝ := κ₁ ^ (1 / a)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hκ₁ _
  have hs_lt1 : s < 1 := Real.rpow_lt_one hκ₁.le hκ₁_lt (one_div_pos.mpr ha)
  obtain ⟨c, hc, hlow⟩ := exists_pmWeightNeg_lower_small hκ₂ ha (mul_pos hs_pos hD)
  have hs_a1 : s ^ (-a - 1) = κ₁⁻¹ * s⁻¹ := by
    rw [show (-a - 1 : ℝ) = -(a + 1) by ring, Real.rpow_neg hs_pos.le, Real.rpow_add hs_pos,
      Real.rpow_one, rpow_inv_cancel hκ₁.le ha.ne']; ring
  let β : ℝ := (κ₁⁻¹ - 1) * D / (κ₂ * (a + 1))
  have hβ : 0 < β :=
    div_pos (mul_pos (sub_pos.mpr ((one_lt_inv₀ hκ₁).mpr hκ₁_lt)) hD) (by positivity)
  let M₀ : ℝ := max C 1; have hM₀ : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let r : ℝ := min (1 / 2) (c * s ^ (a + 1) * β / (2 * M₀))
  have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
  have hr1 : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have h1 := (hlow (s * r)
    ⟨mul_pos hs_pos hr0, (mul_le_of_le_one_left hr0.le hs_lt1.le).trans hr1.le⟩).trans
    (hC r ⟨hr0, hr1⟩)
  have hexp : s * D / (κ₂ * (a + 1)) * (s * r) ^ (-a - 1) =
      D / (κ₂ * (a + 1)) * r ^ (-a - 1) + β * r ^ (-a - 1) := by
    rw [Real.mul_rpow hs_pos.le hr0.le, hs_a1]
    dsimp only [β]; field_simp [hs_pos.ne', hκ₁.ne', hκ₂.ne', (by positivity : a + 1 ≠ 0)]; ring
  have hmul : c * s ^ (a + 1) * r ^ (a + 1) * Real.exp (β * r ^ (-a - 1)) ≤ M₀ * r := by
    refine (le_of_mul_le_mul_right (le_trans (le_of_eq ?_) h1) (Real.exp_pos _)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hr0.le)
    rw [Real.mul_rpow hs_pos.le hr0.le, hexp, Real.exp_add]; ring
  have hle := (mul_le_mul_of_nonneg_left
    (by linarith [Real.add_one_le_exp (β * r ^ (-a - 1))] :
      β * r ^ (-a - 1) ≤ Real.exp (β * r ^ (-a - 1)))
    (by positivity : 0 ≤ c * s ^ (a + 1) * r ^ (a + 1))).trans hmul
  rw [show c * s ^ (a + 1) * r ^ (a + 1) * (β * r ^ (-a - 1)) =
      c * s ^ (a + 1) * β * (r ^ (a + 1) * r ^ (-a - 1)) by ring,
    show r ^ (a + 1) * r ^ (-a - 1) = 1 by rw [← Real.rpow_add hr0]; simp, mul_one] at hle
  have hM_mul : M₀ * r ≤ c * s ^ (a + 1) * β / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hM₀.le).trans_eq (by field_simp [hM₀.ne'])
  linarith [(by positivity : 0 < c * s ^ (a + 1) * β)]

/-! ### Reduced PDE dissipation factor `G̃_±` and asymptotic signs -/

/-- Expanded spatial-minimum time-derivative factor `G̃` for weight function `f`. -/
noncomputable def pmGTilde (κ₂ a D : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  -a * (κ₂ * r ^ a * ((deriv f r * r + f r) / f r) + a * r ^ (2 * a) + D / r) *
      ((deriv (deriv f) r * r + 2 * deriv f r) / (deriv f r * r + f r) ^ 2 *
        (f r) ^ 2 * r ^ 2 - 2 * f r * r) +
    2 * a ^ 3 * (a + 1) * r ^ (2 * a + 1) / (deriv f r * r + f r) ^ 2 * (f r) ^ 3 +
    (κ₂ * a * (a ^ 2 - 1) * r ^ (a + 1) - a ^ 2 * (4 * a + 3) * r ^ (2 * a + 1)) /
      (deriv f r * r + f r) * (f r) ^ 2 +
    (a ^ 2 * r ^ (2 * a + 1) - κ₂ * a * (2 * a + 1) * r ^ (a + 1) + a * D) * f r
lemma pmGTilde_def (κ₂ a D : ℝ) (f : ℝ → ℝ) : pmGTilde κ₂ a D f = fun r ↦
    -a * (κ₂ * r ^ a * ((deriv f r * r + f r) / f r) + a * r ^ (2 * a) + D / r) *
        ((deriv (deriv f) r * r + 2 * deriv f r) / (deriv f r * r + f r) ^ 2 *
          (f r) ^ 2 * r ^ 2 - 2 * f r * r) +
      2 * a ^ 3 * (a + 1) * r ^ (2 * a + 1) / (deriv f r * r + f r) ^ 2 * (f r) ^ 3 +
      (κ₂ * a * (a ^ 2 - 1) * r ^ (a + 1) - a ^ 2 * (4 * a + 3) * r ^ (2 * a + 1)) /
        (deriv f r * r + f r) * (f r) ^ 2 +
      (a ^ 2 * r ^ (2 * a + 1) - κ₂ * a * (2 * a + 1) * r ^ (a + 1) + a * D) * f r := by rfl
@[simp] lemma pmGTilde_apply (κ₂ a D : ℝ) (f : ℝ → ℝ) (r : ℝ) : pmGTilde κ₂ a D f r =
    -a * (κ₂ * r ^ a * ((deriv f r * r + f r) / f r) + a * r ^ (2 * a) + D / r) *
        ((deriv (deriv f) r * r + 2 * deriv f r) / (deriv f r * r + f r) ^ 2 *
          (f r) ^ 2 * r ^ 2 - 2 * f r * r) +
      2 * a ^ 3 * (a + 1) * r ^ (2 * a + 1) / (deriv f r * r + f r) ^ 2 * (f r) ^ 3 +
      (κ₂ * a * (a ^ 2 - 1) * r ^ (a + 1) - a ^ 2 * (4 * a + 3) * r ^ (2 * a + 1)) /
        (deriv f r * r + f r) * (f r) ^ 2 +
      (a ^ 2 * r ^ (2 * a + 1) - κ₂ * a * (2 * a + 1) * r ^ (a + 1) + a * D) * f r := by rfl

/-- Factored ratio `G̃ / f` expressed in terms of logarithmic derivative `Ψ = f'/f`. -/
noncomputable def pmGTildeRatio (κ₂ a D : ℝ) (Ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  -a * pmLambdaTilde κ₂ a D Ψ r *
      (Ψ r * r / (Ψ r * r + 1) + (deriv Ψ r * r + Ψ r) * r / (Ψ r * r + 1) ^ 2 - 2) +
    2 * a ^ 3 * (a + 1) * r ^ (2 * a + 1) / (Ψ r * r + 1) ^ 2 +
    (κ₂ * a * (a ^ 2 - 1) * r ^ (a + 1) - a ^ 2 * (4 * a + 3) * r ^ (2 * a + 1)) /
      (Ψ r * r + 1) +
    (a ^ 2 * r ^ (2 * a + 1) - κ₂ * a * (2 * a + 1) * r ^ (a + 1) + a * D)
lemma pmGTildeRatio_def (κ₂ a D : ℝ) (Ψ : ℝ → ℝ) : pmGTildeRatio κ₂ a D Ψ = fun r ↦
    -a * pmLambdaTilde κ₂ a D Ψ r *
        (Ψ r * r / (Ψ r * r + 1) + (deriv Ψ r * r + Ψ r) * r / (Ψ r * r + 1) ^ 2 - 2) +
      2 * a ^ 3 * (a + 1) * r ^ (2 * a + 1) / (Ψ r * r + 1) ^ 2 +
      (κ₂ * a * (a ^ 2 - 1) * r ^ (a + 1) - a ^ 2 * (4 * a + 3) * r ^ (2 * a + 1)) /
        (Ψ r * r + 1) +
      (a ^ 2 * r ^ (2 * a + 1) - κ₂ * a * (2 * a + 1) * r ^ (a + 1) + a * D) := by rfl
@[simp] lemma pmGTildeRatio_apply (κ₂ a D : ℝ) (Ψ : ℝ → ℝ) (r : ℝ) : pmGTildeRatio κ₂ a D Ψ r =
    -a * pmLambdaTilde κ₂ a D Ψ r *
        (Ψ r * r / (Ψ r * r + 1) + (deriv Ψ r * r + Ψ r) * r / (Ψ r * r + 1) ^ 2 - 2) +
      2 * a ^ 3 * (a + 1) * r ^ (2 * a + 1) / (Ψ r * r + 1) ^ 2 +
      (κ₂ * a * (a ^ 2 - 1) * r ^ (a + 1) - a ^ 2 * (4 * a + 3) * r ^ (2 * a + 1)) /
        (Ψ r * r + 1) +
      (a ^ 2 * r ^ (2 * a + 1) - κ₂ * a * (2 * a + 1) * r ^ (a + 1) + a * D) := by rfl

private lemma diffAt_pmPsiBranch {κ₂ a D s r : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) (hr : 0 < r) :
    DifferentiableAt ℝ (pmPsiBranch κ₂ a D s) r :=
  ((contDiffOn_pmPsiBranch (D := D) hκ₂ ha s).differentiableOn (by simp) r hr).differentiableAt
    (Ioi_mem_nhds hr)

/-- Factoring `f r` out of `pmGTilde` when `f' = f * Ψ` on `(0, ∞)`. -/
theorem pmGTilde_eq_mul_pmGTildeRatio {κ₂ a D r : ℝ} {f Ψ : ℝ → ℝ} (hr : 0 < r)
    (hf_nz : f r ≠ 0) (hw : Ψ r * r + 1 ≠ 0)
    (hf : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (f x * Ψ x) x) (hΨ : DifferentiableAt ℝ Ψ r) :
    pmGTilde κ₂ a D f r = f r * pmGTildeRatio κ₂ a D Ψ r := by
  have hd1 : deriv f r = f r * Ψ r := (hf r hr).deriv
  have hd2 : deriv (deriv f) r = (f r * Ψ r) * Ψ r + f r * deriv Ψ r := by
    rw [Filter.EventuallyEq.deriv_eq (by
      filter_upwards [Ioi_mem_nhds hr] with x hx; exact (hf x hx).deriv)]
    exact ((hf r hr).mul hΨ.hasDerivAt).deriv
  rw [pmGTilde_apply, pmGTildeRatio_apply, pmLambdaTilde_apply, hd2,
    show deriv f r * r + f r = f r * (Ψ r * r + 1) by rw [hd1]; ring, hd1,
    rpow_add_one hr (2 * a), show r ^ (2 * a) = (r ^ a) ^ 2 by
      rw [show 2 * a = a + a by ring, Real.rpow_add hr, sq],
    rpow_add_two hr a, rpow_add_one hr a]
  field_simp [hr.ne', hf_nz, hw]; ring

/-- Exact factorization `pmGTilde pmWeightPos = pmWeightPos * pmGTildeRatio pmPsiPos`. -/
theorem pmGTilde_pmWeightPos {κ₂ a D r : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) (hr : 0 < r) :
    pmGTilde κ₂ a D (pmWeightPos κ₂ a D) r =
      pmWeightPos κ₂ a D r * pmGTildeRatio κ₂ a D (pmPsiPos κ₂ a D) r :=
  pmGTilde_eq_mul_pmGTildeRatio hr (pmWeightPos_pos κ₂ a D r).ne'
    (pmPsiPos_mul_add_one_pos (D := D) hκ₂ ha hr).ne'
    (fun _ hx ↦ hasDerivAt_pmWeightPos hκ₂ ha hx) (pmPsiPos_eq_branch κ₂ a D ▸
      diffAt_pmPsiBranch hκ₂ ha hr)

/-- Exact factorization `pmGTilde pmWeightNeg = pmWeightNeg * pmGTildeRatio pmPsiNeg`. -/
theorem pmGTilde_pmWeightNeg {κ₂ a D r : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) (hr : 0 < r) :
    pmGTilde κ₂ a D (pmWeightNeg κ₂ a D) r =
      pmWeightNeg κ₂ a D r * pmGTildeRatio κ₂ a D (pmPsiNeg κ₂ a D) r :=
  pmGTilde_eq_mul_pmGTildeRatio hr (pmWeightNeg_pos κ₂ a D r).ne'
    (pmPsiNeg_mul_add_one_neg (D := D) hκ₂ ha hr).ne
    (fun _ hx ↦ hasDerivAt_pmWeightNeg hκ₂ ha hx) (pmPsiNeg_eq_branch κ₂ a D ▸
      diffAt_pmPsiBranch hκ₂ ha hr)

private noncomputable def pmInvW (κ₂ a D s x : ℝ) : ℝ :=
  (D + a * x ^ (2 * a + 1) - κ₂ * (a + 1) * x ^ (a + 1) +
    s * Real.sqrt (pmDiscrim κ₂ a D x)) / (2 * (a + 1) * (a * x ^ (2 * a + 1)))
private lemma pmPsiBranch_mul_pmInvW {κ₂ a D r s : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) (hr : 0 < r)
    (hs : s ^ 2 = 1) : (pmPsiBranch κ₂ a D s r * r + 1) * pmInvW κ₂ a D s r = 1 := by
  have hsq := sq_sqrt_pmDiscrim (D := D) hκ₂ ha hr
  simp only [pmInvW, pmPsiBranch]
  rw [rpow_add_two hr a, rpow_two_a_one hr a]; rw [rpow_two_a_one hr a] at hsq
  field_simp [hr.ne', hκ₂.ne', ha.ne', (by positivity : a + 1 ≠ 0),
    (Real.rpow_pos_of_pos hr (a + 1)).ne', (Real.rpow_pos_of_pos hr a).ne']
  linear_combination (Real.sqrt (pmDiscrim κ₂ a D r)) ^ 2 * hs + hsq
private noncomputable def pmInvWRDeriv (a A B D s sq : ℝ) : ℝ :=
  (-(2 * a + 1) * D + a * B +
    s * (-(2 * a + 1) * sq + (2 * (D + A - B) * ((2 * a + 1) * A - (a + 1) * B) +
      4 * (3 * a + 2) * A * B) / (2 * sq))) / (2 * (a + 1) * A)
private lemma hasDerivAt_rpow_div {r : ℝ} (hr : 0 < r) (p : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x ^ p) (p * r ^ p / r) r := by
  rw [show p * r ^ p / r = 1 * p * r ^ (p - 1) by
    rw [one_mul, div_eq_iff hr.ne', mul_assoc, ← rpow_add_one hr, sub_add_cancel]]
  exact (hasDerivAt_id r).rpow_const (Or.inl hr.ne')
private lemma hasDerivAt_pmInvW {κ₂ a D s r : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) (hr : 0 < r) :
    ∃ d : ℝ, HasDerivAt (pmInvW κ₂ a D s) d r ∧
      r * d = pmInvWRDeriv a (a * r ^ (2 * a + 1)) (κ₂ * (a + 1) * r ^ (a + 1)) D s
        (Real.sqrt (pmDiscrim κ₂ a D r)) := by
  have hrp := hasDerivAt_rpow_div hr
  have hdisc : HasDerivAt (pmDiscrim κ₂ a D)
      (2 * (D + r ^ (a + 1) * (a * r ^ a - κ₂ * (a + 1))) *
        ((a + 1) * r ^ (a + 1) / r * (a * r ^ a - κ₂ * (a + 1)) +
          r ^ (a + 1) * (a * (a * r ^ a / r))) +
        4 * κ₂ * a * (a + 1) * ((3 * a + 2) * r ^ (3 * a + 2) / r)) r := by
    have h0 :=
      ((((hrp (a + 1)).mul (((hrp a).const_mul a).sub_const (κ₂ * (a + 1)))).const_add D).pow
        2).add ((hrp (3 * a + 2)).const_mul (4 * κ₂ * a * (a + 1)))
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.add_apply, Pi.pow_apply, Pi.mul_apply,
      Pi.sub_apply] using h0.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [pmDiscrim_apply])
  have hnum := ((((hrp (2 * a + 1)).const_mul a).const_add D).sub
    ((hrp (a + 1)).const_mul (κ₂ * (a + 1)))).add
    ((hdisc.sqrt (pmDiscrim_pos hκ₂ ha hr).ne').const_mul s)
  have hden := ((hrp (2 * a + 1)).const_mul a).const_mul (2 * (a + 1))
  refine ⟨_, (hnum.div hden (by positivity)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp [pmInvW]), ?_⟩
  have h32 : r ^ (3 * a + 2) = r ^ (2 * a + 1) * r ^ (a + 1) := by
    rw [show 3 * a + 2 = (2 * a + 1) + (a + 1) by ring, Real.rpow_add hr]
  have hsq0 : Real.sqrt (pmDiscrim κ₂ a D r) ≠ 0 :=
    (Real.sqrt_pos.mpr (pmDiscrim_pos hκ₂ ha hr)).ne'
  simp only [pmInvWRDeriv, Pi.add_apply, Pi.sub_apply, h32, rpow_two_a_one hr a]
  field_simp [hr.ne', ha.ne', (by positivity : a + 1 ≠ 0), hsq0,
    (Real.rpow_pos_of_pos hr (2 * a + 1)).ne']; ring
private noncomputable def pmP₀ (A B D : ℝ) : ℝ :=
  A ^ 2 + 2 * A * B + A * D + B ^ 2 - 2 * B * D
private noncomputable def pmP₁ (a A B D : ℝ) : ℝ :=
  (A + B) ^ 3 + D * (2 * A ^ 2 - (3 * a + 1) / (a + 1) * A * B - 3 * B ^ 2) + D ^ 2 * (A + 2 * B)
private noncomputable def pmQ (a A B D : ℝ) : ℝ :=
  a * (a + 1) * (A + B) ^ 3 - 2 * (a + 1) * A ^ 2 * D - (6 * a ^ 2 + 9 * a + 4) * A * B * D -
    (3 * a ^ 2 + 7 * a + 4) * A * D ^ 2 - (5 * a ^ 2 + 7 * a + 2) * B ^ 2 * D +
    (7 * a ^ 2 + 12 * a + 5) * B * D ^ 2 - 2 * (a + 1) ^ 2 * D ^ 3
private lemma pmGTildeRatio_alg (a A B D s sq : ℝ) (ha : a ≠ 0) (ha1 : a + 1 ≠ 0)
    (hA : A ≠ 0) (hsq0 : sq ≠ 0) (hs : s ^ 2 = 1) (hsq : sq ^ 2 = (D + A - B) ^ 2 + 4 * A * B) :
    let iw := (D + A - B + s * sq) / (2 * (a + 1) * A)
    2 * (A / a) * sq * (-a * ((A + B + D + s * sq) / 2) *
        (1 - iw - pmInvWRDeriv a A B D s sq - 2) +
      2 * a ^ 3 * (a + 1) * (A / a) * iw ^ 2 +
      (a * (a - 1) * B - a ^ 2 * (4 * a + 3) * (A / a)) * iw +
      (a ^ 2 * (A / a) - a * (2 * a + 1) / (a + 1) * B + a * D)) =
      pmP₀ A B D * sq - s * pmP₁ a A B D := by
  intro iw; dsimp only [iw, pmInvWRDeriv]; simp only [pmP₀, pmP₁]
  field_simp [ha, ha1, hA, hsq0]; ring_nf; simp only [hs, hsq]; ring
private lemma pmGTildeRatio_pmPsiBranch_eq {κ₂ a D s r : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a)
    (hr : 0 < r) (hs : s ^ 2 = 1) :
    2 * r ^ (2 * a + 1) * Real.sqrt (pmDiscrim κ₂ a D r) *
        pmGTildeRatio κ₂ a D (pmPsiBranch κ₂ a D s) r =
      pmP₀ (a * r ^ (2 * a + 1)) (κ₂ * (a + 1) * r ^ (a + 1)) D *
          Real.sqrt (pmDiscrim κ₂ a D r) -
        s * pmP₁ a (a * r ^ (2 * a + 1)) (κ₂ * (a + 1) * r ^ (a + 1)) D := by
  set A := a * r ^ (2 * a + 1); set B := κ₂ * (a + 1) * r ^ (a + 1)
  set sq := Real.sqrt (pmDiscrim κ₂ a D r); let Ψ := pmPsiBranch κ₂ a D s
  have hw_iw : (Ψ r * r + 1) * pmInvW κ₂ a D s r = 1 := pmPsiBranch_mul_pmInvW hκ₂ ha hr hs
  have hinv_w : (Ψ r * r + 1)⁻¹ = pmInvW κ₂ a D s r := inv_eq_of_mul_eq_one_right hw_iw
  obtain ⟨diw, hdiw, hrdiw⟩ := hasDerivAt_pmInvW (s := s) hκ₂ ha hr
  have hprod_zero : (deriv Ψ r * r + Ψ r) * pmInvW κ₂ a D s r + (Ψ r * r + 1) * diw = 0 :=
    HasDerivAt.unique ((by simpa [one_mul] using ((diffAt_pmPsiBranch hκ₂ ha hr).hasDerivAt.mul
      (hasDerivAt_id r)).add_const 1 :
      HasDerivAt (fun x ↦ Ψ x * x + 1) (deriv Ψ r * r + Ψ r) r).mul hdiw)
      ((hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds hr] with x hx
        exact pmPsiBranch_mul_pmInvW hκ₂ ha hx hs))
  have hderiv_sub : (deriv Ψ r * r + Ψ r) * r / (Ψ r * r + 1) ^ 2 = -(r * diw) := by
    rw [div_eq_mul_inv, ← inv_pow, hinv_w]
    linear_combination r * pmInvW κ₂ a D s r * hprod_zero - (r * diw) * hw_iw
  rw [pmGTildeRatio_apply, hderiv_sub,
    show Ψ r * r / (Ψ r * r + 1) = 1 - pmInvW κ₂ a D s r by
      rw [div_eq_mul_inv, hinv_w]; linear_combination hw_iw,
    show pmLambdaTilde κ₂ a D Ψ r = (A + B + D + s * sq) / 2 by
      rw [pmLambdaTilde_pmPsiBranch hκ₂ hr]; dsimp [A, B, sq]; ring,
    div_eq_mul_inv _ ((Ψ r * r + 1) ^ 2), ← inv_pow, div_eq_mul_inv _ (Ψ r * r + 1), hinv_w,
    show κ₂ * a * (a ^ 2 - 1) * r ^ (a + 1) = a * (a - 1) * B by
      dsimp [B]; field_simp [hκ₂.ne', (by positivity : a + 1 ≠ 0)]; ring,
    show κ₂ * a * (2 * a + 1) * r ^ (a + 1) = a * (2 * a + 1) / (a + 1) * B by
      dsimp [B]; field_simp [hκ₂.ne', (by positivity : a + 1 ≠ 0)],
    show r ^ (2 * a + 1) = A / a by dsimp [A]; field_simp [ha.ne'],
    show pmInvW κ₂ a D s r = (D + A - B + s * sq) / (2 * (a + 1) * A) by rfl, hrdiw]
  exact pmGTildeRatio_alg a A B D s sq ha.ne' (by positivity) (by positivity)
    (Real.sqrt_pos.mpr (pmDiscrim_pos hκ₂ ha hr)).ne' hs (sq_sqrt_pmDiscrim hκ₂ ha hr)
private lemma pmP_prod_sq_diff (a A B D sq : ℝ) (ha1 : a + 1 ≠ 0)
    (hsq : sq ^ 2 = (D + A - B) ^ 2 + 4 * A * B) :
    (pmP₀ A B D * sq - pmP₁ a A B D) * (pmP₀ A B D * sq + pmP₁ a A B D) =
      4 * A * B * D * pmQ a A B D / (a + 1) ^ 2 := by
  calc _ = pmP₀ A B D ^ 2 * sq ^ 2 - pmP₁ a A B D ^ 2 := by ring
    _ = _ := by rw [hsq]; simp only [pmP₀, pmP₁, pmQ]; field_simp [ha1]; ring
private lemma pmLarge_P₀_P₁_pos {a A B D sq ε : ℝ} (ha : 0 < a) (hA : 0 < A) (hB : 0 < B)
    (hD : 0 < D) (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) (hε2 : ε ≤ a / (30 * (a + 1)))
    (hBε : B ≤ ε * A) (hDε : D ≤ ε * A) (hsq0 : 0 < sq)
    (hsq : sq ^ 2 = (D + A - B) ^ 2 + 4 * A * B) :
    0 < pmP₀ A B D * sq - pmP₁ a A B D ∧ 0 < pmP₀ A B D * sq + pmP₁ a A B D := by
  have hb4 : B ≤ A / 4 := hBε.trans (by nlinarith)
  have hd4 : D ≤ A / 4 := hDε.trans (by nlinarith)
  have hP₀ : 0 < pmP₀ A B D := by simp only [pmP₀]; nlinarith [sq_pos_of_pos hA, mul_pos hA hB]
  have hP₁ : 0 < pmP₁ a A B D := by
    have hm1 : (3 * a + 1) / (a + 1) * A * B ≤ 3 / 4 * A ^ 2 := by
      rw [mul_assoc]
      exact (mul_le_mul ((div_le_iff₀ (by positivity)).mpr (by linarith) :
          (3 * a + 1) / (a + 1) ≤ 3)
        (mul_le_mul_of_nonneg_left hb4 hA.le) (by positivity) (by norm_num)).trans_eq (by ring)
    have hm2 : 3 * B ^ 2 ≤ 3 / 16 * A ^ 2 := by nlinarith [pow_le_pow_left₀ hB.le hb4 2]
    simp only [pmP₁]; nlinarith [sq_pos_of_pos hA, (by positivity : 0 < (A + B) ^ 3),
      (by positivity : 0 ≤ D ^ 2 * (A + 2 * B))]
  have hQ : 0 < pmQ a A B D := by
    have hxy {x y : ℝ} (hx : 0 ≤ x) (hxA : x ≤ A) (hy : 0 ≤ y) (hyA : y ≤ A) :
        x * y * D ≤ ε * A ^ 3 :=
      (mul_le_mul (mul_le_mul hxA hyA hy hA.le) hDε hD.le (by positivity)).trans_eq (by ring)
    have h1 : A ^ 2 * D ≤ ε * A ^ 3 := by rw [pow_two]; exact hxy hA.le le_rfl hA.le le_rfl
    have h2 : A * B * D ≤ ε * A ^ 3 := hxy hA.le le_rfl hB.le (by linarith)
    have h3 : A * D ^ 2 ≤ ε * A ^ 3 := by
      rw [pow_two, ← mul_assoc]; exact hxy hA.le le_rfl hD.le (by linarith)
    have h4 : B ^ 2 * D ≤ ε * A ^ 3 := by
      rw [pow_two]; exact hxy hB.le (by linarith) hB.le (by linarith)
    have h5 : D ^ 3 ≤ ε * A ^ 3 := by
      rw [pow_three, ← mul_assoc]; exact hxy hD.le (by linarith) hD.le (by linarith)
    have h30 : ε * (30 * (a + 1)) ≤ a := (le_div_iff₀ (by positivity : 0 < 30 * (a + 1))).mp hε2
    have h19 : 19 * (a + 1) ^ 2 * (ε * A ^ 3) < a * (a + 1) * (A + B) ^ 3 :=
      ((mul_lt_mul_of_pos_right (by nlinarith : 19 * (a + 1) ^ 2 * ε < a * (a + 1))
          (by positivity : 0 < A ^ 3)).trans_le
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.le (by linarith) 3)
          (by positivity))).trans_eq' (by ring)
    simp only [pmQ]
    nlinarith [(by positivity : 0 ≤ (7 * a ^ 2 + 12 * a + 5) * B * D ^ 2),
      (by positivity : 0 ≤ ε * A ^ 3), (by positivity : 0 ≤ 2 * (a + 1)),
      (by positivity : 0 ≤ 6 * a ^ 2 + 9 * a + 4), (by positivity : 0 ≤ 3 * a ^ 2 + 7 * a + 4),
      (by positivity : 0 ≤ 5 * a ^ 2 + 7 * a + 2), (by positivity : 0 ≤ 2 * (a + 1) ^ 2)]
  have hsum : 0 < pmP₀ A B D * sq + pmP₁ a A B D := by linarith [mul_pos hP₀ hsq0]
  exact ⟨pos_of_mul_pos_left ((pmP_prod_sq_diff a A B D sq (by positivity) hsq) ▸
    (by positivity : 0 < 4 * A * B * D * pmQ a A B D / (a + 1) ^ 2)) hsum.le, hsum⟩
private lemma pmSmall_P₀_P₁_sign {a A B D sq : ℝ} (ha : 0 < a) (hA : 0 < A) (hB : 0 < B)
    (hD : 0 < D) (hAB : 20 * A ≤ B) (hBD : 20 * B ≤ D) (hsq0 : 0 < sq)
    (hsq : sq ^ 2 = (D + A - B) ^ 2 + 4 * A * B) :
    pmP₀ A B D * sq - pmP₁ a A B D < 0 ∧ 0 < pmP₀ A B D * sq + pmP₁ a A B D := by
  have hP₀ : pmP₀ A B D < 0 := by simp only [pmP₀]; nlinarith [mul_pos hB hD]
  have hP₁ : 0 < pmP₁ a A B D := by
    have hm1 : (3 * a + 1) / (a + 1) * A * B ≤ 3 * A * B := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right
        ((div_le_iff₀ (by positivity)).mpr (by linarith)) (by positivity)
    simp only [pmP₁]; nlinarith [mul_pos hD (mul_pos hA (sq_pos_of_pos hB)),
      (by positivity : 0 < (A + B) ^ 3), (by positivity : 0 ≤ D ^ 2 * A),
      mul_pos (sq_pos_of_pos hD) hB]
  have hQ : pmQ a A B D < 0 := by
    have hpos1 : a * (a + 1) * (A + B) ^ 3 ≤ (a + 1) ^ 2 * D ^ 3 / 1000 :=
      (mul_le_mul (by nlinarith : a * (a + 1) ≤ (a + 1) ^ 2)
        ((pow_le_pow_left₀ (by positivity) (by linarith : A + B ≤ D / 10) 3).trans_eq
          (by ring) : (A + B) ^ 3 ≤ D ^ 3 / 1000)
        (by positivity) (by positivity)).trans_eq (by ring)
    have hpos2 : (7 * a ^ 2 + 12 * a + 5) * B * D ^ 2 ≤ 7 * (a + 1) ^ 2 * D ^ 3 / 20 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul (by nlinarith : 7 * a ^ 2 + 12 * a + 5 ≤
        7 * (a + 1) ^ 2) (by linarith : B ≤ D / 20) hB.le (by positivity))
        (sq_nonneg D)).trans_eq (by ring)
    simp only [pmQ]; linarith [(by positivity : 0 < (a + 1) ^ 2 * D ^ 3),
      (by positivity : 0 ≤ 2 * (a + 1) * A ^ 2 * D),
      (by positivity : 0 ≤ (6 * a ^ 2 + 9 * a + 4) * A * B * D),
      (by positivity : 0 ≤ (3 * a ^ 2 + 7 * a + 4) * A * D ^ 2),
      (by positivity : 0 ≤ (5 * a ^ 2 + 7 * a + 2) * B ^ 2 * D)]
  have hQneg : 0 < (pmP₀ A B D * sq + pmP₁ a A B D) * (pmP₁ a A B D - pmP₀ A B D * sq) := by
    rw [show (pmP₀ A B D * sq + pmP₁ a A B D) * (pmP₁ a A B D - pmP₀ A B D * sq) =
      -(4 * A * B * D * pmQ a A B D / (a + 1) ^ 2) by
      linear_combination -(pmP_prod_sq_diff a A B D sq (by positivity) hsq)]
    exact neg_pos.mpr (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hQ)
      (by positivity))
  exact ⟨by linarith [mul_neg_of_neg_of_pos hP₀ hsq0],
    pos_of_mul_pos_left hQneg (by linarith [mul_neg_of_neg_of_pos hP₀ hsq0])⟩
private lemma pmGTildeRatio_branch_sign {κ₂ a D s r : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) (hr : 0 < r)
    (hs : s ^ 2 = 1) :
    let A := a * r ^ (2 * a + 1); let B := κ₂ * (a + 1) * r ^ (a + 1)
    let sq := Real.sqrt (pmDiscrim κ₂ a D r)
    (0 < pmP₀ A B D * sq - s * pmP₁ a A B D →
        0 < pmGTildeRatio κ₂ a D (pmPsiBranch κ₂ a D s) r) ∧
      (pmP₀ A B D * sq - s * pmP₁ a A B D < 0 →
        pmGTildeRatio κ₂ a D (pmPsiBranch κ₂ a D s) r < 0) := by
  have hd : 0 < 2 * r ^ (2 * a + 1) * Real.sqrt (pmDiscrim κ₂ a D r) :=
    mul_pos (by positivity) (Real.sqrt_pos.mpr (pmDiscrim_pos hκ₂ ha hr))
  refine ⟨fun h ↦ pos_of_mul_pos_right ?_ hd.le, fun h ↦ neg_of_mul_neg_right ?_ hd.le⟩
  all_goals rw [pmGTildeRatio_pmPsiBranch_eq hκ₂ ha hr hs]; exact h

/-- Both `pmGTildeRatio (pmPsiPos)` and `pmGTildeRatio (pmPsiNeg)` are positive for large `r`. -/
theorem exists_pmGTildeRatio_pos_large {κ₂ a D : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) (hD : 0 < D) :
    ∃ R : ℝ, 0 < R ∧ ∀ r > R,
      0 < pmGTildeRatio κ₂ a D (pmPsiPos κ₂ a D) r ∧
        0 < pmGTildeRatio κ₂ a D (pmPsiNeg κ₂ a D) r := by
  let ε : ℝ := min (1 / 4) (a / (30 * (a + 1)))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  let R : ℝ := max ((κ₂ * (a + 1) / (ε * a)) ^ (1 / a)) ((D / (ε * a)) ^ (1 / (2 * a + 1)))
  refine ⟨R, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun r hRr ↦ ?_⟩
  have hr : 0 < r := lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans hRr.le)
  set A := a * r ^ (2 * a + 1); set B := κ₂ * (a + 1) * r ^ (a + 1)
  have hBε : B ≤ ε * A := (mul_le_mul_of_nonneg_right (le_mul_rpow_of_div_rpow_le (by positivity)
    (by positivity) ha ((le_max_left _ _).trans hRr.le)) (by positivity)).trans_eq
    (by dsimp [A]; rw [rpow_two_a_one hr a]; ring)
  have hDε : D ≤ ε * A := (le_mul_rpow_of_div_rpow_le (by positivity) hD.le (by positivity)
    ((le_max_right _ _).trans hRr.le)).trans_eq (by dsimp [A]; ring)
  obtain ⟨hpos, hneg⟩ := pmLarge_P₀_P₁_pos ha (by positivity) (by positivity) hD hε
    (min_le_left _ _) (min_le_right _ _) hBε hDε (Real.sqrt_pos.mpr (pmDiscrim_pos hκ₂ ha hr))
    (sq_sqrt_pmDiscrim hκ₂ ha hr)
  rw [pmPsiPos_eq_branch, pmPsiNeg_eq_branch]
  exact ⟨(pmGTildeRatio_branch_sign hκ₂ ha hr (s := 1) (by norm_num)).1 (by simpa using hpos),
    (pmGTildeRatio_branch_sign hκ₂ ha hr (s := -1) (by norm_num)).1 (by simpa using hneg)⟩

/-- On `(0, r₀)`, `pmGTildeRatio (pmPsiPos) < 0` while `pmGTildeRatio (pmPsiNeg) > 0`. -/
theorem exists_pmGTildeRatio_pos_small_neg {κ₂ a D : ℝ} (hκ₂ : 0 < κ₂) (ha : 0 < a) (hD : 0 < D) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Ioo 0 r₀,
      pmGTildeRatio κ₂ a D (pmPsiPos κ₂ a D) r < 0 ∧
        0 < pmGTildeRatio κ₂ a D (pmPsiNeg κ₂ a D) r := by
  let r₀ : ℝ := min ((κ₂ * (a + 1) / (20 * a)) ^ (1 / a))
    ((D / (20 * κ₂ * (a + 1))) ^ (1 / (a + 1)))
  refine ⟨r₀, lt_min (by positivity) (by positivity), fun r ⟨hr, hrr₀⟩ ↦ ?_⟩
  set A := a * r ^ (2 * a + 1); set B := κ₂ * (a + 1) * r ^ (a + 1)
  have hAB : 20 * A ≤ B := (mul_le_mul_of_nonneg_right (mul_rpow_le_of_le_div_rpow (by positivity)
    (by positivity) ha (hrr₀.le.trans (min_le_left _ _)) hr.le) (by positivity)).trans_eq'
    (by dsimp [A]; rw [rpow_two_a_one hr a]; ring)
  have hBD : 20 * B ≤ D := (mul_rpow_le_of_le_div_rpow (by positivity) hD.le (by positivity)
    (hrr₀.le.trans (min_le_right _ _)) hr.le).trans_eq' (by dsimp [B]; ring)
  obtain ⟨hpos, hneg⟩ := pmSmall_P₀_P₁_sign ha (by positivity) (by positivity) hD hAB hBD
    (Real.sqrt_pos.mpr (pmDiscrim_pos hκ₂ ha hr)) (sq_sqrt_pmDiscrim hκ₂ ha hr)
  rw [pmPsiPos_eq_branch, pmPsiNeg_eq_branch]
  exact ⟨(pmGTildeRatio_branch_sign hκ₂ ha hr (s := 1) (by norm_num)).2 (by simpa using hpos),
    (pmGTildeRatio_branch_sign hκ₂ ha hr (s := -1) (by norm_num)).1 (by simpa using hneg)⟩

end Papers.arxiv_2011_07192
