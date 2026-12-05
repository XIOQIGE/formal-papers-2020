module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Miyakawa, Shingo Takeuchi,
   "Applications of a duality between generalized trigonometric and hyperbolic functions",
   arXiv:2011.06834 (arXiv:2011.06834v1), https://arxiv.org/abs/2011.06834v1, DOI:
   https://doi.org/10.1016/j.jmaa.2021.125241. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.GeneralizedTrig.EllipticDoubleAngle
public import Papers.arxiv_2011_06834.MultipleAngle
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Addition

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Elliptic-Parameter Double-Angle Formulas via Trigonometric–Hyperbolic Duality

Formalization of Section 3A of Miyakawa–Takeuchi (`arXiv:2011.06834v1`, JMAA 2021), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `twoSixModulus`, `twoSixPhi`, `twoSixPhiInv`, `arsinhPQ_two_six_eq_legendreF`,
  `sinhPQ_two_six_eq_jacobiCn`, `sinhPQ_two_six_two_mul`, `coshPQ_two_six_two_mul`,
  `sinhPQ_two_six_piPQFinite_quarter`: Jacobian elliptic representation and double-angle formulas
  for $\sinh_{2,6}$ and $\cosh_{2,6}$.
* `sinPQ_three_halves_six_two_mul`, `sinPQ_three_halves_six_piPQFinite_quarter`,
  `sinhPQ_two_four_two_mul`, `sinPQ_three_six_two_mul`, `sinPQ_three_six_piPQFinite_quarter`:
  duality derivations for $(3/2, 6)$, $(2, 4)$, and $(3, 6)$ with quarter-period evaluations.

## Source correspondence

* `main.tex` (`arXiv:2011.06834v1`): ,
  , , , , ,
  ,  (lines 535–700).

## Formalization Notes

None (minor proof-internal printings `\phi(x) \mapsto \phi(y)` and `3^{1/3} \mapsto 3^{1/4}` in the
proof of Lemma 3.1 do not affect any theorem statement).
-/

public section
noncomputable section
namespace Papers.arxiv_2011_06834
open GeneralizedTrig Real Filter Set MeasureTheory
open scoped Topology

private lemma coe_lt_piPQ_of_one_lt {p q x : ℝ} (hx : x < piPQFinite p q / 2) :
    (x : EReal) < piPQ p q / 2 := coe_lt_piPQ_div_two_iff.mpr fun _ ↦ hx
private lemma abs_lt_piPQ_of_Ico {p q x : ℝ} (hx : x ∈ Ico (0 : ℝ) (piPQFinite p q / 2)) :
    ((|x| : ℝ) : EReal) < piPQ p q / 2 :=
  coe_lt_piPQ_div_two_iff.mpr fun _ ↦ by rw [abs_of_nonneg hx.1]; exact hx.2
private lemma sinhPQ_nonneg_of_Ico {p q r x : ℝ} (hq : 0 < q) (hp : q / (q + 1) < p)
    (hr : dualParam p q = r) (hx : x ∈ Ico (0 : ℝ) (piPQFinite r q / 2)) : 0 ≤ sinhPQ p q x :=
  sinhPQ_nonneg_of_mem_halfPeriod hq hp hx.1 (hr ▸ coe_lt_piPQ_of_one_lt hx.2)
private lemma sinPQ_mem_of_Ico {p q x : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx : x ∈ Ico (0 : ℝ) (piPQFinite p q / 2)) : sinPQ p q x ∈ Ico (0 : ℝ) 1 :=
  sinPQ_mem_Ico_of_mem_halfPeriod hp hq hx.1 (coe_lt_piPQ_of_one_lt hx.2)
private lemma eq_of_pow_eq_of_nonneg {a b : ℝ} {n : ℕ} (hn : n ≠ 0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ n = b ^ n) : a = b :=
  (rpow_left_inj ha hb (Nat.cast_ne_zero.mpr hn)).mp (by simpa only [rpow_natCast] using h)
private lemma tendsto_two_mul_nhdsLT (a : ℝ) :
    Tendsto (fun x : ℝ ↦ 2 * x) (𝓝[<] a) (𝓝[<] (2 * a)) :=
  tendsto_nhdsWithin_iff.mpr ⟨((continuous_const_mul 2).tendsto a).mono_left nhdsWithin_le_nhds,
    by filter_upwards [self_mem_nhdsWithin] with x hx; exact mul_lt_mul_of_pos_left hx two_pos⟩
private lemma tendsto_sinPQ_two_mul_quarter (p q : ℝ) (hp : 1 < p) (hq : 0 < q) :
    Tendsto (fun x ↦ sinPQ p q (2 * x)) (𝓝[<] (piPQFinite p q / 4)) (𝓝 1) :=
  ((tendsto_sinPQ_one_of_one_lt hp hq).mono_left nhdsWithin_le_nhds).comp (by
    simpa only [show 2 * (piPQFinite p q / 4) = piPQFinite p q / 2 by ring] using
      tendsto_two_mul_nhdsLT (piPQFinite p q / 4))
private lemma dp_2_6 : dualParam 2 6 = 3 / 2 := by rw [dualParam_def]; norm_num
private lemma dp_32_6 : dualParam (3 / 2) 6 = 2 := by rw [dualParam_def]; norm_num
private lemma dp_2_4 : dualParam 2 4 = 4 / 3 := by rw [dualParam_def]; norm_num
private lemma dp_43_4 : dualParam (4 / 3) 4 = 2 := by rw [dualParam_def]; norm_num
private lemma sqrt_three_bounds : 1 < √3 ∧ √3 < 2 :=
  ⟨by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one (by norm_num),
    by rw [← sqrt_sq zero_le_two]; exact sqrt_lt_sqrt zero_le_three (by norm_num)⟩
private lemma three_rpow_quarter_sq : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = √3 := by
  rw [← rpow_natCast, ← rpow_mul zero_le_three, sqrt_eq_rpow]; norm_num
private lemma rpow_three_halves_sq {u : ℝ} (hu : 0 ≤ u) : (u ^ (3 / 2 : ℝ)) ^ 2 = u ^ 3 := by
  rw [← rpow_natCast, ← rpow_mul hu, ← rpow_natCast u 3]; norm_num
private lemma rpow_one_third_cube {u : ℝ} (hu : 0 ≤ u) : (u ^ (1 / 3 : ℝ)) ^ 3 = u := by
  rw [← rpow_natCast, ← rpow_mul hu, show (1 / 3 : ℝ) * ↑(3 : ℕ) = 1 by norm_num, rpow_one]
private lemma rpow_two_third_cube {u : ℝ} (hu : 0 ≤ u) : (u ^ (2 / 3 : ℝ)) ^ 3 = u ^ 2 := by
  rw [← rpow_natCast, ← rpow_mul hu, ← rpow_natCast u 2]; norm_num
private lemma two_five_thirds_cube : ((2 : ℝ) ^ (5 / 3 : ℝ)) ^ 3 = 32 := by
  rw [← rpow_natCast, ← rpow_mul zero_le_two]; norm_num
private lemma rpow_four_eq (x : ℝ) : x ^ (4 : ℝ) = x ^ 4 := by rw [← Nat.cast_ofNat, rpow_natCast]
private lemma rpow_six_eq (x : ℝ) : x ^ (6 : ℝ) = x ^ 6 := by rw [← Nat.cast_ofNat, rpow_natCast]
private lemma sqrt_pow_four {u : ℝ} (hu : 0 ≤ u) : (√u) ^ 4 = u ^ 2 := by
  rw [show (√u) ^ 4 = ((√u) ^ 2) ^ 2 by ring, sq_sqrt hu]
private lemma sqrt_pow_six {u : ℝ} (hu : 0 ≤ u) : (√u) ^ 6 = u ^ 3 := by
  rw [show (√u) ^ 6 = ((√u) ^ 2) ^ 3 by ring, sq_sqrt hu]
private lemma sqrt_mul_cube_div_sq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    √(a ^ 2 * b ^ 3 / (c ^ 2) ^ 2) = a * b ^ (3 / 2 : ℝ) / c ^ 2 := by
  rw [sqrt_div (by positivity), sqrt_sq (sq_nonneg c), sqrt_mul (sq_nonneg a), sqrt_sq ha,
    ← rpow_three_halves_sq hb.le, sqrt_sq (rpow_nonneg hb.le _)]
/-! ### `(2, 6)` hyperbolic double-angle formulas via Jacobian elliptic functions -/

/-- Elliptic modulus `√((2 + √3) / 4)` for the Jacobian representation of `sinhPQ 2 6`. -/
def twoSixModulus : ℝ := √((2 + √3) / 4)
/-- Möbius transformation `(1 - (√3 - 1) * y ^ 2) / (1 + (√3 + 1) * y ^ 2)` for `arsinhPQ 2 6`. -/
def twoSixPhi (y : ℝ) : ℝ := (1 - (√3 - 1) * y ^ 2) / (1 + (√3 + 1) * y ^ 2)
/-- Nonnegative inverse `√((1 - x) / ((√3 - 1) + (√3 + 1) * x))` of `twoSixPhi`. -/
def twoSixPhiInv (x : ℝ) : ℝ := √((1 - x) / ((√3 - 1) + (√3 + 1) * x))

/-- Definitional unfolding of `twoSixModulus`. -/
theorem twoSixModulus_def : twoSixModulus = √((2 + √3) / 4) := by rw [twoSixModulus]
/-- Definitional unfolding of `twoSixPhi`. -/
theorem twoSixPhi_def (y : ℝ) :
    twoSixPhi y = (1 - (√3 - 1) * y ^ 2) / (1 + (√3 + 1) * y ^ 2) := by rw [twoSixPhi]
/-- Definitional unfolding of `twoSixPhiInv`. -/
theorem twoSixPhiInv_def (x : ℝ) :
    twoSixPhiInv x = √((1 - x) / ((√3 - 1) + (√3 + 1) * x)) := by rw [twoSixPhiInv]
/-- Square `twoSixModulus ^ 2 = (2 + √3) / 4` and sub-unity bound `twoSixModulus ^ 2 < 1`. -/
theorem twoSixModulus_sq_lt_one : twoSixModulus ^ 2 = (2 + √3) / 4 ∧ twoSixModulus ^ 2 < 1 := by
  have hsq : twoSixModulus ^ 2 = (2 + √3) / 4 := by
    rw [twoSixModulus_def, sq_sqrt (by positivity)]
  exact ⟨hsq, by rw [hsq]; linarith [sqrt_three_bounds.2]⟩
private lemma twoSixDen_pos (y : ℝ) : 0 < 1 + (√3 + 1) * y ^ 2 := by positivity
private lemma twoSixPhi_mem_Icc (y : ℝ) : twoSixPhi y ∈ Icc (-1 : ℝ) 1 := by
  have hD := twoSixDen_pos y; rw [twoSixPhi_def]
  exact ⟨(le_div_iff₀ hD).mpr (by nlinarith [sqrt_nonneg 3, sq_nonneg y]),
    (div_le_iff₀ hD).mpr (by nlinarith [sqrt_nonneg 3, sq_nonneg y])⟩
private lemma twoSixPhi_mem_Ioo {y : ℝ} (hy : 0 < y) : twoSixPhi y ∈ Ioo (-1 : ℝ) 1 := by
  have hD := twoSixDen_pos y; have hy2 := sq_pos_of_pos hy; rw [twoSixPhi_def]
  exact ⟨(lt_div_iff₀ hD).mpr (by nlinarith [sqrt_three_bounds.1]),
    (div_lt_iff₀ hD).mpr (by nlinarith [sqrt_three_bounds.1])⟩

/-- Interval integrability of `1 / √(s * (1 + s ^ 3))` on `0..(y ^ 2)` via `s ^ (-1 / 2)`. -/
theorem intervalIntegrable_two_six_half_integrand (y : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ 1 / √(s * (1 + s ^ 3))) volume 0 (y ^ 2) := by
  refine (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)).mono_fun'
    (by measurability : Measurable fun s : ℝ ↦ 1 / √(s * (1 + s ^ 3))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
  rw [uIoc_of_le (sq_nonneg y)] at hs; have hs0 : 0 < s := hs.1
  rw [Real.norm_of_nonneg (by positivity), show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
    rpow_neg hs0.le, ← one_div, ← sqrt_eq_rpow]
  exact one_div_le_one_div_of_le (sqrt_pos.mpr hs0)
    (sqrt_le_sqrt (le_mul_of_one_le_right hs0.le (by linarith [pow_pos hs0 3])))

/-- Integral formula `arsinhPQ 2 6 y = (1 / 2) * ∫ s in 0..(y ^ 2), 1 / √(s * (1 + s ^ 3))`. -/
theorem arsinhPQ_two_six_eq_half_integral {y : ℝ} (hy : 0 ≤ y) :
    arsinhPQ 2 6 y = (1 / 2) * ∫ s in (0 : ℝ)..(y ^ 2), 1 / √(s * (1 + s ^ 3)) := by
  rcases eq_or_lt_of_le hy with rfl | hy0; · simp
  rw [arsinhPQ_eq_integral_nonneg 2 6 hy0.le]; simp only [intervalIntegral.integral_of_le hy0.le,
    intervalIntegral.integral_of_le (sq_nonneg y), integral_Ioc_eq_integral_Ioo]
  have himg : (fun t : ℝ ↦ t ^ 2) '' Ioo 0 y = Ioo 0 (y ^ 2) := by
    ext s; refine ⟨fun ⟨t, ht, hts⟩ ↦ hts ▸ ⟨sq_pos_of_pos ht.1,
      pow_lt_pow_left₀ ht.2 ht.1.le (by positivity)⟩, fun hs ↦ ⟨√s, ⟨sqrt_pos.mpr hs.1,
        by rw [← sqrt_sq hy0.le]; exact sqrt_lt_sqrt hs.1.le hs.2⟩, sq_sqrt hs.1.le⟩⟩
  rw [← himg, integral_image_eq_integral_abs_deriv_smul (f' := fun t : ℝ ↦ 2 * t)
    measurableSet_Ioo (fun t _ ↦ ((hasDerivAt_pow 2 t).congr_deriv (by ring)).hasDerivWithinAt)
    fun t₁ ht₁ t₂ ht₂ h ↦ by
      have hsq := congrArg Real.sqrt h; rwa [sqrt_sq ht₁.1.le, sqrt_sq ht₂.1.le] at hsq]
  have hcongr : EqOn (fun t : ℝ ↦ |2 * t| • (1 / √(t ^ 2 * (1 + (t ^ 2) ^ 3))))
      (fun t : ℝ ↦ 2 * (1 + t ^ (6 : ℝ)) ^ (-(1 / 2 : ℝ))) (Ioo 0 y) := fun t ht ↦ by
    dsimp only; have ht0 : 0 < t := ht.1; have h1t : 0 < 1 + t ^ 6 := by positivity
    rw [smul_eq_mul, abs_of_pos (by positivity), show (t ^ 2) ^ 3 = t ^ 6 by ring,
      sqrt_mul (sq_nonneg t), sqrt_sq ht0.le, rpow_six_eq, rpow_neg h1t.le, ← sqrt_eq_rpow]
    field_simp [ht0.ne', (sqrt_pos.mpr h1t).ne']
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul]; ring

/-- Rational identities for `1 - twoSixPhi X ^ 2`, `1 - k ^ 2 * (1 - twoSixPhi X ^ 2)`, and
`1 - k ^ 2 * (1 - twoSixPhi X ^ 2) ^ 2` with `k = twoSixModulus`. -/
theorem twoSixPhi_observations (X : ℝ) :
    1 - twoSixPhi X ^ 2 = 4 * √3 * X ^ 2 * (1 + X ^ 2) / (1 + (√3 + 1) * X ^ 2) ^ 2 ∧
      1 - twoSixModulus ^ 2 * (1 - twoSixPhi X ^ 2) =
        (1 - X ^ 2 + X ^ 4) / (1 + (√3 + 1) * X ^ 2) ^ 2 ∧
      1 - twoSixModulus ^ 2 * (1 - twoSixPhi X ^ 2) ^ 2 =
        (1 + 4 * (√3 + 1) * X ^ 2 - 8 * X ^ 6 + 4 * (√3 + 1) * X ^ 8) /
          (1 + (√3 + 1) * X ^ 2) ^ 4 := by
  have hD := twoSixDen_pos X; have hs3 : (√3 : ℝ) ^ 2 = 3 := sq_sqrt zero_le_three
  have h1 : 1 - twoSixPhi X ^ 2 = 4 * √3 * X ^ 2 * (1 + X ^ 2) / (1 + (√3 + 1) * X ^ 2) ^ 2 := by
    rw [twoSixPhi_def, div_pow, one_sub_div (pow_ne_zero 2 hD.ne')]; congr 1; ring
  have h2 : 1 - twoSixModulus ^ 2 * (1 - twoSixPhi X ^ 2) =
      (1 - X ^ 2 + X ^ 4) / (1 + (√3 + 1) * X ^ 2) ^ 2 := by
    rw [h1, twoSixModulus_sq_lt_one.1, mul_div_assoc', one_sub_div (pow_ne_zero 2 hD.ne')]
    congr 1; linear_combination (-X ^ 2) * hs3
  have hD4 : (1 + (√3 + 1) * X ^ 2) ^ 4 = 1 + 4 * (√3 + 1) * X ^ 2 + (24 + 12 * √3) * X ^ 4 +
      (40 + 24 * √3) * X ^ 6 + (28 + 16 * √3) * X ^ 8 := by
    rw [show (1 + (√3 + 1) * X ^ 2) ^ 4 = ((1 + (√3 + 1) * X ^ 2) ^ 2) ^ 2 by ring,
      show (1 + (√3 + 1) * X ^ 2) ^ 2 = 1 + (2 * √3 + 2) * X ^ 2 + (2 * √3 + 4) * X ^ 4 by
        linear_combination X ^ 4 * hs3]
    linear_combination (4 * X ^ 4 + 8 * X ^ 6 + 4 * X ^ 8) * hs3
  refine ⟨h1, h2, ?_⟩; rw [h1, twoSixModulus_sq_lt_one.1, div_pow,
    show ((1 + (√3 + 1) * X ^ 2) ^ 2) ^ 2 = (1 + (√3 + 1) * X ^ 2) ^ 4 by ring, mul_div_assoc',
    one_sub_div (pow_ne_zero 4 hD.ne'), hD4]
  congr 1; linear_combination (-4 * (2 + √3) * X ^ 4 * (1 + X ^ 2) ^ 2) * hs3

/-- Representation of `arsinhPQ 2 6 y` (`0 ≤ y`) via Legendre's incomplete elliptic integral. -/
theorem arsinhPQ_two_six_eq_legendreF {y : ℝ} (hy : 0 ≤ y) :
    arsinhPQ 2 6 y = 1 / (2 * (3 : ℝ) ^ (1 / 4 : ℝ)) *
      TauCeti.Real.legendreF (arccos (twoSixPhi y)) twoSixModulus := by
  have hk := twoSixModulus_sq_lt_one.2; let c : ℝ := 1 / (2 * (3 : ℝ) ^ (1 / 4 : ℝ))
  let F : ℝ → ℝ := fun t ↦
    c * TauCeti.Real.legendreF (arccos (twoSixPhi t)) twoSixModulus - arsinhPQ 2 6 t
  have hF0 : F 0 = 0 := by dsimp [F]; rw [twoSixPhi_def]; simp [TauCeti.Real.legendreF_zero]
  rcases eq_or_lt_of_le hy with rfl | hy0; · dsimp only [F, c] at hF0; linarith
  have hphi_d (t : ℝ) : HasDerivAt twoSixPhi (-4 * √3 * t / (1 + (√3 + 1) * t ^ 2) ^ 2) t := by
    rw [funext twoSixPhi_def]; exact (((((hasDerivAt_pow 2 t).const_mul (√3 - 1)).const_sub 1)).div
      (((hasDerivAt_pow 2 t).const_mul (√3 + 1)).const_add 1) (twoSixDen_pos t).ne').congr_deriv
      (by congr 1; ring)
  have hcont : ContinuousOn F (Icc 0 y) := ((continuous_const.mul
    ((TauCeti.Real.continuous_legendreF hk).comp (continuous_arccos.comp
      (continuous_iff_continuousAt.mpr fun t ↦ (hphi_d t).continuousAt)))).sub
        (continuous_arsinhPQ 2 (by norm_num))).continuousOn
  have hdiff : ∀ t ∈ Ioo 0 y, HasDerivAt F 0 t := fun t ht ↦ by
    have ht0 := ht.1; have hD := twoSixDen_pos t; have hphi_Ioo := twoSixPhi_mem_Ioo ht0
    obtain ⟨hobs1, hobs2, _⟩ := twoSixPhi_observations t
    refine ((((TauCeti.Real.hasDerivAt_legendreF hk (arccos (twoSixPhi t))).comp t
      ((hasDerivAt_arccos hphi_Ioo.1.ne' hphi_Ioo.2.ne).comp t (hphi_d t))).const_mul c).sub
        (hasDerivAt_arsinhPQ 2 (by norm_num : (0 : ℝ) < 6) t)).congr_deriv ?_
    have hc4_pos : 0 < (3 : ℝ) ^ (1 / 4 : ℝ) := rpow_pos_of_pos zero_lt_three _
    have ⟨h1t2_pos, h1t6_pos⟩ : 0 < 1 + t ^ 2 ∧ 0 < 1 + t ^ 6 := ⟨by positivity, by positivity⟩
    have h1t4_pos : 0 < 1 - t ^ 2 + t ^ 4 := by nlinarith [sq_nonneg (t ^ 2 - 1 / 2)]
    dsimp only [c]; rw [show (1 - twoSixModulus ^ 2 * sin (arccos (twoSixPhi t)) ^ 2) ^
        (-1 / 2 : ℝ) = (1 + (√3 + 1) * t ^ 2) / √(1 - t ^ 2 + t ^ 4) by
        rw [sin_arccos, sq_sqrt (sub_nonneg.mpr (by nlinarith [hphi_Ioo.1, hphi_Ioo.2])), hobs2,
          show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, rpow_neg (by positivity),
          div_rpow h1t4_pos.le (sq_nonneg _), ← sqrt_eq_rpow, ← sqrt_eq_rpow, sqrt_sq hD.le,
          inv_div],
      show √(1 - twoSixPhi t ^ 2) =
          2 * (3 : ℝ) ^ (1 / 4 : ℝ) * t * √(1 + t ^ 2) / (1 + (√3 + 1) * t ^ 2) by
        rw [hobs1, show 4 * √3 * t ^ 2 * (1 + t ^ 2) = (2 * (3 : ℝ) ^ (1 / 4 : ℝ) * t) ^ 2 *
            (1 + t ^ 2) by rw [mul_pow, mul_pow, three_rpow_quarter_sq]; ring,
          sqrt_div (by positivity), sqrt_mul (by positivity), sqrt_sq (by positivity),
          sqrt_sq hD.le],
      abs_of_pos ht0, rpow_six_eq, rpow_neg h1t6_pos.le, ← sqrt_eq_rpow, ← three_rpow_quarter_sq]
    field_simp [hc4_pos.ne', ht0.ne', hD.ne', (sqrt_pos.mpr h1t2_pos).ne',
      (sqrt_pos.mpr h1t4_pos).ne', (sqrt_pos.mpr h1t6_pos).ne']
    rw [mul_assoc (2 ^ 2), ← sqrt_mul h1t4_pos.le,
      show (1 - t ^ 2 + t ^ 4) * (1 + t ^ 2) = 1 + t ^ 6 by ring]; ring
  obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ 0) hy0 hcont hdiff
  have hFy := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hy0.ne')
  dsimp only [F, c] at hFy hF0; linarith
private lemma twoSixPhi_denom_eq (y : ℝ) :
    (√3 - 1) + (√3 + 1) * twoSixPhi y = 2 * √3 / (1 + (√3 + 1) * y ^ 2) := by
  have hD := twoSixDen_pos y
  rw [twoSixPhi_def, eq_div_iff hD.ne', add_mul, mul_assoc, div_mul_cancel₀ _ hD.ne']; ring
/-- Left-inverse identity `twoSixPhiInv (twoSixPhi y) = y` for `0 ≤ y`. -/
theorem twoSixPhiInv_twoSixPhi {y : ℝ} (hy : 0 ≤ y) : twoSixPhiInv (twoSixPhi y) = y := by
  have hD := twoSixDen_pos y
  rw [twoSixPhiInv_def, show 1 - twoSixPhi y = 2 * √3 * y ^ 2 / (1 + (√3 + 1) * y ^ 2) by
      rw [twoSixPhi_def, one_sub_div hD.ne']; congr 1; ring,
    twoSixPhi_denom_eq, div_div_div_cancel_right₀ hD.ne',
    mul_div_cancel_left₀ _ (by positivity : (2 * √3 : ℝ) ≠ 0), sqrt_sq hy]
private lemma jacobiCn_eq_twoSixPhi {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 6 / 2)) :
    TauCeti.Real.jacobiCn twoSixModulus (2 * (3 : ℝ) ^ (1 / 4 : ℝ) * x) =
      twoSixPhi (sinhPQ 2 6 x) := by
  have hleg := arsinhPQ_two_six_eq_legendreF
    (sinhPQ_nonneg_of_Ico (by norm_num) (by norm_num) dp_2_6 hx)
  rw [arsinhPQ_sinhPQ_of_abs_lt (p := 2) (q := 6) (by norm_num) (by norm_num)
    (dp_2_6 ▸ abs_lt_piPQ_of_Ico hx)] at hleg
  have hmul := congrArg (2 * (3 : ℝ) ^ (1 / 4 : ℝ) * ·) hleg
  field_simp [(by positivity : (2 * (3 : ℝ) ^ (1 / 4 : ℝ)) ≠ 0)] at hmul
  have hphi := twoSixPhi_mem_Icc (sinhPQ 2 6 x); rw [TauCeti.Real.jacobiCn_def, ← hmul.symm,
    TauCeti.Real.jacobiAm_legendreF twoSixModulus_sq_lt_one.2, cos_arccos hphi.1 hphi.2]
/-- Jacobian elliptic representation of `sinhPQ 2 6 x` on `[0, piPQFinite (3 / 2) 6 / 2)`. -/
theorem sinhPQ_two_six_eq_jacobiCn {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 6 / 2)) :
    sinhPQ 2 6 x =
      twoSixPhiInv (TauCeti.Real.jacobiCn twoSixModulus (2 * (3 : ℝ) ^ (1 / 4 : ℝ) * x)) := by
  rw [jacobiCn_eq_twoSixPhi hx,
    twoSixPhiInv_twoSixPhi (sinhPQ_nonneg_of_Ico (by norm_num) (by norm_num) dp_2_6 hx)]
private lemma sinhPQ_two_six_two_mul_and_pos {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 6 / 4)) :
    0 < 1 - 8 * sinhPQ 2 6 x ^ 6 ∧
      sinhPQ 2 6 (2 * x) = 2 * sinhPQ 2 6 x * coshPQ 2 6 x / √(1 - 8 * sinhPQ 2 6 x ^ 6) := by
  have hpi : 0 < piPQFinite (3 / 2) 6 := piPQFinite_pos (by norm_num) (by norm_num)
  have hk := twoSixModulus_sq_lt_one.2; have hs3 : (√3 : ℝ) ^ 2 = 3 := sq_sqrt zero_le_three
  have ⟨hx_mem, h2x_mem⟩ : x ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 6 / 2) ∧
      2 * x ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 6 / 2) :=
    ⟨⟨hx.1, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  set X : ℝ := sinhPQ 2 6 x; set tx : ℝ := 2 * (3 : ℝ) ^ (1 / 4 : ℝ) * x
  have hX0 : 0 ≤ X := sinhPQ_nonneg_of_Ico (by norm_num) (by norm_num) dp_2_6 hx_mem
  set sn := TauCeti.Real.jacobiSn twoSixModulus tx; set cn := TauCeti.Real.jacobiCn twoSixModulus tx
  set dn := TauCeti.Real.jacobiDn twoSixModulus tx
  have hcn_tx : cn = twoSixPhi X := jacobiCn_eq_twoSixPhi hx_mem
  have hsn_sq : sn ^ 2 = 1 - twoSixPhi X ^ 2 := by
    linarith [TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq twoSixModulus tx, congrArg (· ^ 2) hcn_tx]
  obtain ⟨hobs1, hobs2, hobs3⟩ := twoSixPhi_observations X
  set D : ℝ := 1 + (√3 + 1) * X ^ 2; have hD_pos : 0 < D := twoSixDen_pos X
  set N4 : ℝ := 1 - 4 * (√3 - 1) * X ^ 2 - 8 * X ^ 6 - 4 * (√3 - 1) * X ^ 8
  set D4 : ℝ := 1 + 4 * (√3 + 1) * X ^ 2 - 8 * X ^ 6 + 4 * (√3 + 1) * X ^ 8
  have hD4_pos : 0 < D4 := by
    have hpos : 0 < 1 - twoSixModulus ^ 2 * sn ^ 2 * sn ^ 2 :=
      TauCeti.Real.one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos hk tx tx
    rw [mul_assoc, ← sq (sn ^ 2), hsn_sq, hobs3] at hpos
    exact (div_pos_iff_of_pos_right (pow_pos hD_pos 4)).mp hpos
  have hcn_rat : TauCeti.Real.jacobiCn twoSixModulus (2 * (3 : ℝ) ^ (1 / 4 : ℝ) * (2 * x)) =
      N4 / D4 := by
    have hND : ((1 - (√3 - 1) * X ^ 2) * D) ^ 2 = 1 + 4 * X ^ 2 - 8 * X ^ 6 + 4 * X ^ 8 := by
      rw [show (1 - (√3 - 1) * X ^ 2) * D = 1 + 2 * X ^ 2 - 2 * X ^ 4 by
        dsimp only [D]; linear_combination (-X ^ 4) * hs3]; ring
    rw [show 2 * (3 : ℝ) ^ (1 / 4 : ℝ) * (2 * x) = tx + tx by dsimp only [tx]; ring,
      TauCeti.Real.jacobiCn_add hk]
    change (cn * cn - sn * dn * sn * dn) / (1 - twoSixModulus ^ 2 * sn ^ 2 * sn ^ 2) = _
    rw [show cn * cn = cn ^ 2 by ring, show sn * dn * sn * dn = sn ^ 2 * dn ^ 2 by ring,
      mul_assoc (twoSixModulus ^ 2), ← sq (sn ^ 2), TauCeti.Real.jacobiDn_sq hk.le, hcn_tx, hsn_sq,
      hobs3, hobs2, hobs1, twoSixPhi_def, div_pow, div_mul_div_comm,
      show D ^ 2 * D ^ 2 = D ^ 4 by ring, show (1 - (√3 - 1) * X ^ 2) ^ 2 / D ^ 2 =
        ((1 - (√3 - 1) * X ^ 2) * D) ^ 2 / D ^ 4 by field_simp [hD_pos.ne'],
      ← sub_div, hND, div_div_div_cancel_right₀ (pow_ne_zero 4 hD_pos.ne')]; congr 1; dsimp [N4]
    ring
  have hcomb_den : (√3 - 1) + (√3 + 1) * (N4 / D4) = 2 * √3 * (1 - 8 * X ^ 6) / D4 := by
    rw [eq_div_iff hD4_pos.ne', add_mul, mul_assoc, div_mul_cancel₀ _ hD4_pos.ne']; dsimp [N4, D4]
    ring
  have h18X_pos : 0 < 1 - 8 * X ^ 6 := by
    have hY : 0 < (√3 - 1) + (√3 + 1) * twoSixPhi (sinhPQ 2 6 (2 * x)) := by
      rw [twoSixPhi_denom_eq]; positivity [twoSixDen_pos (sinhPQ 2 6 (2 * x))]
    rw [← jacobiCn_eq_twoSixPhi h2x_mem, hcn_rat, hcomb_den] at hY
    exact (mul_pos_iff_of_pos_left (by positivity)).mp ((div_pos_iff_of_pos_right hD4_pos).mp hY)
  refine ⟨h18X_pos, ?_⟩; rw [sinhPQ_two_six_eq_jacobiCn h2x_mem, hcn_rat, twoSixPhiInv_def,
    show 1 - N4 / D4 = 8 * √3 * X ^ 2 * (1 + X ^ 6) / D4 by
      rw [one_sub_div hD4_pos.ne']; congr 1; dsimp only [N4, D4]; ring,
    hcomb_den, div_div_div_cancel_right₀ hD4_pos.ne',
    show 8 * √3 * X ^ 2 * (1 + X ^ 6) / (2 * √3 * (1 - 8 * X ^ 6)) =
      (2 * X) ^ 2 * (1 + X ^ 6) / (1 - 8 * X ^ 6) by
      field_simp [(by positivity : (√3 : ℝ) ≠ 0), h18X_pos.ne']; ring,
    sqrt_div (by positivity), sqrt_mul (by positivity), sqrt_sq (by positivity),
    coshPQ_eq_one_add_abs_sinhPQ_rpow (by norm_num) (by norm_num)
      (dp_2_6 ▸ abs_lt_piPQ_of_Ico hx_mem), abs_of_nonneg hX0, rpow_six_eq, ← sqrt_eq_rpow]
/-- Hyperbolic double-angle formula for `sinhPQ 2 6 (2 * x)` on `[0, piPQFinite (3 / 2) 6 / 4)`. -/
theorem sinhPQ_two_six_two_mul {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 6 / 4)) :
    sinhPQ 2 6 (2 * x) = 2 * sinhPQ 2 6 x * coshPQ 2 6 x / √(1 - 8 * sinhPQ 2 6 x ^ 6) :=
  (sinhPQ_two_six_two_mul_and_pos hx).2
/-- Hyperbolic double-angle formula for `coshPQ 2 6 (2 * x)` on `[0, piPQFinite (3 / 2) 6 / 4)`. -/
theorem coshPQ_two_six_two_mul {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 6 / 4)) :
    coshPQ 2 6 (2 * x) = (1 + 20 * sinhPQ 2 6 x ^ 6 - 8 * sinhPQ 2 6 x ^ 12) /
      (1 - 8 * sinhPQ 2 6 x ^ 6) ^ (3 / 2 : ℝ) := by
  have hpi : 0 < piPQFinite (3 / 2) 6 := piPQFinite_pos (by norm_num) (by norm_num)
  have hlt {t : ℝ} (ht : t < piPQFinite (3 / 2) 6 / 2) :
      (t : EReal) < piPQ (dualParam 2 6) 6 / 2 := dp_2_6 ▸ coe_lt_piPQ_of_one_lt ht
  obtain ⟨h18X_pos, hsinh2⟩ := sinhPQ_two_six_two_mul_and_pos hx; set X : ℝ := sinhPQ 2 6 x
  have hX0 : 0 ≤ X := sinhPQ_nonneg_of_mem_halfPeriod (by norm_num) (by norm_num) hx.1
    (hlt (by linarith [hx.2]))
  have hpoly_pos : 0 < 1 + 20 * X ^ 6 - 8 * X ^ 12 := by
    have := pow_nonneg hX0 6; nlinarith [show X ^ 12 = (X ^ 6) ^ 2 by ring]
  have hpyth_x := eq_p_sub_q (p := 2) (q := 6) (by norm_num) (by norm_num) hx.1
    (hlt (by linarith [hx.2]))
  have hpyth_2x := eq_p_sub_q (p := 2) (q := 6) (x := 2 * x) (by norm_num) (by norm_num)
    (by linarith [hx.1]) (hlt (by linarith [hx.2]))
  rw [rpow_two, rpow_six_eq] at hpyth_x hpyth_2x
  have hC2_pos := coshPQ_pos_of_abs_lt (p := 2) (q := 6) (x := 2 * x) (by norm_num) (by norm_num)
    (by rw [abs_of_nonneg (by linarith [hx.1])]; exact hlt (by linarith [hx.2]))
  refine eq_of_pow_eq_of_nonneg two_ne_zero hC2_pos.le
    (div_nonneg hpoly_pos.le (rpow_nonneg h18X_pos.le _)) ?_
  rw [show coshPQ 2 6 (2 * x) ^ 2 = 1 + sinhPQ 2 6 (2 * x) ^ 6 by linarith, hsinh2, div_pow,
    mul_pow, mul_pow, sqrt_pow_six h18X_pos.le, show coshPQ 2 6 x ^ 6 = (1 + X ^ 6) ^ 3 by
      rw [show coshPQ 2 6 x ^ 6 = (coshPQ 2 6 x ^ 2) ^ 3 by ring,
        show coshPQ 2 6 x ^ 2 = 1 + X ^ 6 by dsimp only [X]; linarith],
    one_add_div (pow_ne_zero 3 h18X_pos.ne'), div_pow, rpow_three_halves_sq h18X_pos.le]; congr 1
  ring

/-! ### Blow-up limit and quarter-period evaluation for `sinhPQ 2 6` -/

/-- Left-hand blow-up limit `sinhPQ 2 6 (2 * x) → ∞` as `x → (piPQFinite (3 / 2) 6 / 4)⁻`. -/
theorem tendsto_sinhPQ_two_six_two_mul_atTop :
    Tendsto (fun x ↦ sinhPQ 2 6 (2 * x)) (𝓝[<] (piPQFinite (3 / 2) 6 / 4)) atTop := by
  have h := tendsto_sinhPQ_atTop_of_lt (p := 2) (q := 6) (by norm_num) (by norm_num) (by norm_num)
  rw [dp_2_6] at h; exact h.comp (by
    simpa only [show 2 * (piPQFinite (3 / 2) 6 / 4) = piPQFinite (3 / 2) 6 / 2 by ring] using
      tendsto_two_mul_nhdsLT (piPQFinite (3 / 2) 6 / 4))

/-- Quarter-period evaluation `sinhPQ 2 6 (piPQFinite (3 / 2) 6 / 4) = 1 / √2`. -/
theorem sinhPQ_two_six_piPQFinite_quarter : sinhPQ 2 6 (piPQFinite (3 / 2) 6 / 4) = 1 / √2 := by
  have hpi : 0 < piPQFinite (3 / 2) 6 := piPQFinite_pos (by norm_num) (by norm_num)
  set q4 : ℝ := piPQFinite (3 / 2) 6 / 4; have hq4_pos : 0 < q4 := by dsimp only [q4]; linarith
  have hnhds : {t : ℝ | ((|t| : ℝ) : EReal) < piPQ (dualParam 2 6) 6 / 2} ∈ 𝓝 q4 :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds (⟨hq4_pos, by dsimp only [q4]; linarith⟩ :
      q4 ∈ Ioo 0 (piPQFinite (3 / 2) 6 / 2)))
      fun t ht ↦ dp_2_6 ▸ abs_lt_piPQ_of_Ico ⟨ht.1.le, ht.2⟩
  have hsin_c := (continuousOn_sinhPQ_abs_lt (by norm_num) (by norm_num)).continuousAt hnhds
  have hcos_c := (continuousOn_coshPQ_abs_lt (by norm_num) (by norm_num)).continuousAt hnhds
  have hsub_c : ContinuousAt (fun x ↦ 1 - 8 * sinhPQ 2 6 x ^ 6) q4 :=
    continuousAt_const.sub (continuousAt_const.mul (hsin_c.pow 6))
  have h_eq : ∀ᶠ x in 𝓝[<] q4, √(1 - 8 * sinhPQ 2 6 x ^ 6) =
      2 * sinhPQ 2 6 x * coshPQ 2 6 x * (sinhPQ 2 6 (2 * x))⁻¹ := by
    filter_upwards [Ioo_mem_nhdsLT hq4_pos] with x hx
    have hpos := (sinhPQ_two_six_two_mul_and_pos ⟨hx.1.le, hx.2⟩).1
    have hs2_pos := sinhPQ_pos_of_mem_halfPeriod (p := 2) (q := 6) (x := 2 * x) (by norm_num)
      (by norm_num) (by linarith [hx.1])
      (dp_2_6 ▸ coe_lt_piPQ_of_one_lt (by dsimp only [q4] at hx; linarith [hx.2]))
    have h2x := (eq_div_iff (sqrt_pos.mpr hpos).ne').mp (sinhPQ_two_six_two_mul ⟨hx.1.le, hx.2⟩)
    rw [← h2x, mul_comm (sinhPQ 2 6 (2 * x)), mul_inv_cancel_right₀ hs2_pos.ne']
  have hsq0 : √(1 - 8 * sinhPQ 2 6 q4 ^ 6) = 0 := by
    simpa using tendsto_nhds_unique (hsub_c.sqrt.tendsto.mono_left nhdsWithin_le_nhds)
      (((((hsin_c.const_mul 2).mul hcos_c).tendsto.mono_left nhdsWithin_le_nhds).mul
        (tendsto_inv_atTop_zero.comp tendsto_sinhPQ_two_six_two_mul_atTop)).congr'
          (EventuallyEq.symm h_eq))
  have h_eq0 : 1 - 8 * sinhPQ 2 6 q4 ^ 6 = 0 := (sqrt_eq_zero (ge_of_tendsto
    (hsub_c.tendsto.mono_left nhdsWithin_le_nhds) (by
      filter_upwards [Ioo_mem_nhdsLT hq4_pos] with x hx
      exact (sinhPQ_two_six_two_mul_and_pos ⟨hx.1.le, hx.2⟩).1.le))).mp hsq0
  exact eq_of_pow_eq_of_nonneg (Nat.succ_ne_zero 5) (sinhPQ_nonneg_of_Ico (by norm_num)
    (by norm_num) dp_2_6 ⟨hq4_pos.le, by dsimp only [q4]; linarith⟩) (by positivity)
    (by rw [one_div, inv_pow, sqrt_pow_six zero_le_two]; linarith)

/-! ### `(3 / 2, 6)` trigonometric double-angle formula via duality -/

private lemma sinPQ_32_6_step {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 6 / 4)) :
    0 < 1 + 18 * sinPQ (3 / 2) 6 x ^ 6 - 27 * sinPQ (3 / 2) 6 x ^ 12 ∧
      sinPQ (3 / 2) 6 (2 * x) = 2 * sinPQ (3 / 2) 6 x /
        (1 + 18 * sinPQ (3 / 2) 6 x ^ 6 - 27 * sinPQ (3 / 2) 6 x ^ 12) ^ (1 / 3 : ℝ) := by
  have hpi : 0 < piPQFinite (3 / 2) 6 := piPQFinite_pos (by norm_num) (by norm_num)
  have hx_mem : x ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 6 / 2) := ⟨hx.1, by linarith [hx.2]⟩
  have hsin2 := (lem_sintosinh (p := 3 / 2) (q := 6) (x := 2 * x) (by norm_num) (by norm_num)
    (by linarith [hx.1]) (coe_lt_piPQ_of_one_lt (by linarith [hx.2]))).1; rw [dp_32_6] at hsin2
  obtain ⟨hS_eq, hC_eq⟩ := lem_sinhtosin (p := 2) (q := 6) (x := x) (by norm_num) (by norm_num)
    hx.1 (dp_2_6 ▸ coe_lt_piPQ_of_one_lt hx_mem.2); rw [dp_2_6] at hS_eq hC_eq
  obtain ⟨h18s_pos, hsinh2⟩ := sinhPQ_two_six_two_mul_and_pos hx
  set S : ℝ := sinhPQ 2 6 x; set C : ℝ := coshPQ 2 6 x
  set s : ℝ := sinPQ (3 / 2) 6 x; set c : ℝ := cosPQ (3 / 2) 6 x
  have hS0 : 0 ≤ S := sinhPQ_nonneg_of_Ico (by norm_num) (by norm_num) dp_2_6 hx_mem
  have hpolyS_pos : 0 < 1 + 20 * S ^ 6 - 8 * S ^ 12 := by
    have := pow_nonneg hS0 6; nlinarith [show S ^ 12 = (S ^ 6) ^ 2 by ring]
  have hc_pos : 0 < c := cosPQ_pos_of_abs_lt (by norm_num) (by norm_num)
    (abs_lt_piPQ_of_Ico hx_mem)
  have hc32_sq : (c ^ (3 / 2 : ℝ)) ^ 2 = c ^ 3 := rpow_three_halves_sq hc_pos.le
  have hS6_eq : S ^ 6 = s ^ 6 / c ^ (3 / 2 : ℝ) := by
    rw [hS_eq, div_pow, ← rpow_natCast (c ^ (3 / 2 / 6 : ℝ)) 6, ← rpow_mul hc_pos.le,
      show (3 / 2 : ℝ) / 6 * ↑(6 : ℕ) = 3 / 2 by norm_num]
  have hpyth : c ^ (3 / 2 : ℝ) = 1 - s ^ 6 := by
    have h := eq_p_add_q (p := 3 / 2) (q := 6) (by norm_num) (by norm_num) hx.1
      (coe_lt_piPQ_of_one_lt hx_mem.2); rw [rpow_six_eq] at h; linarith
  have hpoly_eq : 1 + 20 * S ^ 6 - 8 * S ^ 12 = (1 + 18 * s ^ 6 - 27 * s ^ 12) / c ^ 3 := by
    rw [show S ^ 12 = (S ^ 6) ^ 2 by ring, hS6_eq, div_pow, hc32_sq,
      eq_div_iff (pow_ne_zero 3 hc_pos.ne'), sub_mul, add_mul, one_mul, mul_assoc 20,
      div_mul_eq_mul_div, mul_assoc 8, div_mul_cancel₀ _ (pow_ne_zero 3 hc_pos.ne'),
      mul_div_assoc, show c ^ 3 / c ^ (3 / 2 : ℝ) = c ^ (3 / 2 : ℝ) by
        rw [← hc32_sq, sq, mul_div_cancel_right₀ _ (rpow_pos_of_pos hc_pos _).ne'],
      ← hc32_sq, hpyth]; ring
  have hpoly_sin_pos : 0 < 1 + 18 * s ^ 6 - 27 * s ^ 12 :=
    (div_pos_iff_of_pos_right (pow_pos hc_pos 3)).mp (by rw [← hpoly_eq]; exact hpolyS_pos)
  refine ⟨hpoly_sin_pos, ?_⟩; rw [hsin2, hsinh2, show coshPQ 2 6 (2 * x) ^ (2 / 6 : ℝ) =
      (1 + 20 * S ^ 6 - 8 * S ^ 12) ^ (1 / 3 : ℝ) / √(1 - 8 * S ^ 6) by
      rw [coshPQ_two_six_two_mul hx, div_rpow hpolyS_pos.le (rpow_pos_of_pos h18s_pos _).le,
        ← rpow_mul h18s_pos.le, show (3 / 2 : ℝ) * (2 / 6) = 1 / 2 by norm_num,
        ← sqrt_eq_rpow, show (2 / 6 : ℝ) = 1 / 3 by norm_num],
    div_div_div_cancel_right₀ (sqrt_pos.mpr h18s_pos).ne', mul_assoc,
    show S * C = s / c by
      rw [hS_eq, hC_eq, div_mul_div_comm, mul_one, ← rpow_add hc_pos,
        show (3 / 2 : ℝ) / 6 + (3 / 2 : ℝ) / 2 = 1 by norm_num, rpow_one],
    hpoly_eq, div_rpow hpoly_sin_pos.le (pow_nonneg hc_pos.le 3), ← rpow_natCast c 3,
    ← rpow_mul hc_pos.le, show (↑(3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, rpow_one,
    mul_div_assoc', div_div_div_cancel_right₀ hc_pos.ne']

/-- Double-angle formula for `sinPQ (3 / 2) 6 (2 * x)` on `[0, piPQFinite (3 / 2) 6 / 4)`. -/
theorem sinPQ_three_halves_six_two_mul {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 6 / 4)) :
    sinPQ (3 / 2) 6 (2 * x) = 2 * sinPQ (3 / 2) 6 x /
      (1 + 18 * sinPQ (3 / 2) 6 x ^ 6 - 27 * sinPQ (3 / 2) 6 x ^ 12) ^ (1 / 3 : ℝ) :=
  (sinPQ_32_6_step hx).2

/-- Left-hand limit `sinPQ (3 / 2) 6 (2 * x) → 1` as `x → (piPQFinite (3 / 2) 6 / 4)⁻`. -/
theorem tendsto_sinPQ_three_halves_six_two_mul :
    Tendsto (fun x ↦ sinPQ (3 / 2) 6 (2 * x)) (𝓝[<] (piPQFinite (3 / 2) 6 / 4)) (𝓝 1) :=
  tendsto_sinPQ_two_mul_quarter (3 / 2) 6 (by norm_num) (by norm_num)

/-- Quarter-period evaluation `sinPQ (3 / 2) 6 (piPQFinite (3 / 2) 6 / 4) = 1 / 3 ^ (1 / 3)`. -/
theorem sinPQ_three_halves_six_piPQFinite_quarter :
    sinPQ (3 / 2) 6 (piPQFinite (3 / 2) 6 / 4) = 1 / (3 : ℝ) ^ (1 / 3 : ℝ) := by
  have hpi : 0 < piPQFinite (3 / 2) 6 := piPQFinite_pos (by norm_num) (by norm_num)
  set q4 : ℝ := piPQFinite (3 / 2) 6 / 4; have hq4_pos : 0 < q4 := by dsimp only [q4]; linarith
  set s : ℝ := sinPQ (3 / 2) 6 q4
  let P : ℝ → ℝ := fun t ↦ 1 + 18 * sinPQ (3 / 2) 6 t ^ 6 - 27 * sinPQ (3 / 2) 6 t ^ 12
  have hs_pos : 0 < s := sinPQ_pos_of_mem_halfPeriod (p := 3 / 2) (q := 6) (by norm_num)
    (by norm_num) hq4_pos (coe_lt_piPQ_of_one_lt (by dsimp only [q4]; linarith))
  have hsin_cont := continuous_sinPQ (p := 3 / 2) (q := 6) (by norm_num) (by norm_num)
  have heq : ∀ᶠ x in 𝓝[<] q4, sinPQ (3 / 2) 6 (2 * x) ^ 3 * P x = 8 * sinPQ (3 / 2) 6 x ^ 3 := by
    filter_upwards [Ioo_mem_nhdsLT hq4_pos] with x hx
    obtain ⟨hPx, h2x⟩ := sinPQ_32_6_step ⟨hx.1.le, hx.2⟩; have hc := congrArg (· ^ 3) h2x
    rw [div_pow, mul_pow, rpow_one_third_cube hPx.le, eq_div_iff hPx.ne'] at hc
    dsimp only [P]; linarith [show (2 : ℝ) ^ 3 = 8 by norm_num]
  have hcube : 1 ^ 3 * P q4 = 8 * s ^ 3 := tendsto_nhds_unique
    (((tendsto_sinPQ_three_halves_six_two_mul.pow 3).mul ((by dsimp only [P]; fun_prop :
      Continuous P).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr' heq)
    (((hsin_cont.pow 3).const_mul 8).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hfact : (1 - 3 * s ^ 3) ^ 3 * (1 + s ^ 3) = 0 := by
    dsimp only [P] at hcube; linarith [show (1 - 3 * s ^ 3) ^ 3 * (1 + s ^ 3) =
      (1 + 18 * s ^ 6 - 27 * s ^ 12) - 8 * s ^ 3 by ring]
  exact eq_of_pow_eq_of_nonneg (Nat.succ_ne_zero 2) hs_pos.le (by positivity) (by
    have := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hfact).resolve_right (by positivity))
    rw [div_pow, one_pow, rpow_one_third_cube zero_le_three]; linarith)

/-! ### Quartic and lemniscate duality remark -/

/-- Edmunds–Gurka–Lang `(4 / 3, 4)` double-angle formula on `[0, piPQFinite (4 / 3) 4 / 4)`. -/
theorem sinPQ_four_thirds_four_two_mul {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (piPQFinite (4 / 3) 4 / 4)) :
    sinPQ (4 / 3) 4 (2 * x) = 2 * sinPQ (4 / 3) 4 x * cosPQ (4 / 3) 4 x ^ (1 / 3 : ℝ) /
      √(1 + 4 * sinPQ (4 / 3) 4 x ^ 4 * cosPQ (4 / 3) 4 x ^ (4 / 3 : ℝ)) :=
  GeneralizedTrig.sinPQ_four_thirds_four_two_mul hx
/-- Quarter-period evaluation `sinPQ (4 / 3) 4 (piPQFinite (4 / 3) 4 / 4) = 1 / 2 ^ (1 / 4)`. -/
theorem sinPQ_four_thirds_four_piPQFinite_quarter :
    sinPQ (4 / 3) 4 (piPQFinite (4 / 3) 4 / 4) = 1 / (2 : ℝ) ^ (1 / 4 : ℝ) :=
  GeneralizedTrig.sinPQ_four_thirds_four_piPQFinite_quarter

/-- Quarter-period evaluation `sinhPQ 2 4 (piPQFinite (4 / 3) 4 / 4) = 1` via `lem_sinhtosin`. -/
theorem sinhPQ_two_four_piPQFinite_quarter : sinhPQ 2 4 (piPQFinite (4 / 3) 4 / 4) = 1 := by
  have hpi : 0 < piPQFinite (4 / 3) 4 := piPQFinite_pos (by norm_num) (by norm_num)
  set q4 : ℝ := piPQFinite (4 / 3) 4 / 4; have hmem : q4 ∈ Ico (0 : ℝ) (piPQFinite (4 / 3) 4 / 2) :=
    ⟨by dsimp only [q4]; linarith, by dsimp only [q4]; linarith⟩
  have hsinh := (lem_sinhtosin (p := 2) (q := 4) (x := q4) (by norm_num) (by norm_num) hmem.1
    (dp_2_4 ▸ coe_lt_piPQ_of_one_lt hmem.2)).1; rw [dp_2_4] at hsinh
  have hpyth := eq_p_add_q (p := 4 / 3) (q := 4) (x := q4) (by norm_num) (by norm_num) hmem.1
    (coe_lt_piPQ_of_one_lt hmem.2)
  have hc_pos := cosPQ_pos_of_abs_lt (by norm_num) (by norm_num) (abs_lt_piPQ_of_Ico hmem)
  have hs4 : sinPQ (4 / 3) 4 q4 ^ 4 = 1 / 2 := by
    rw [sinPQ_four_thirds_four_piPQFinite_quarter, div_pow, one_pow,
      ← rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)) 4, ← rpow_mul zero_le_two,
      show (1 / 4 : ℝ) * ↑(4 : ℕ) = 1 by norm_num, rpow_one]
  refine eq_of_pow_eq_of_nonneg (by decide : 4 ≠ 0)
    (sinhPQ_nonneg_of_Ico (by norm_num) (by norm_num) dp_2_4 hmem) zero_le_one ?_
  rw [hsinh, div_pow, ← rpow_natCast (cosPQ (4 / 3) 4 q4 ^ _) 4, ← rpow_mul hc_pos.le,
    show (4 / 3 : ℝ) / 4 * ↑(4 : ℕ) = 4 / 3 by norm_num,
    show cosPQ (4 / 3) 4 q4 ^ (4 / 3 : ℝ) = 1 - sinPQ (4 / 3) 4 q4 ^ 4 by
      rw [rpow_four_eq] at hpyth; linarith, hs4]; norm_num

/-- Hyperbolic `(2, 4)` double-angle formula on `[0, piPQFinite (4 / 3) 4 / 4)`, derived from
`sinPQ_four_thirds_four_two_mul` via `lem_sinhtosin` and `lem_sintosinh`. -/
theorem sinhPQ_two_four_two_mul {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (piPQFinite (4 / 3) 4 / 4)) :
    sinhPQ 2 4 (2 * x) = 2 * sinhPQ 2 4 x * coshPQ 2 4 x / (1 - sinhPQ 2 4 x ^ 4) := by
  have hpi : 0 < piPQFinite (4 / 3) 4 := piPQFinite_pos (by norm_num) (by norm_num)
  have ⟨hx_mem, h2x_mem⟩ : x ∈ Ico (0 : ℝ) (piPQFinite (4 / 3) 4 / 2) ∧
      2 * x ∈ Ico (0 : ℝ) (piPQFinite (4 / 3) 4 / 2) :=
    ⟨⟨hx.1, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  have hx_abs : ((|x| : ℝ) : EReal) < piPQ (dualParam 2 4) 4 / 2 :=
    dp_2_4 ▸ abs_lt_piPQ_of_Ico hx_mem
  have hsinh2 := (lem_sinhtosin (p := 2) (q := 4) (x := 2 * x) (by norm_num) (by norm_num)
    h2x_mem.1 (dp_2_4 ▸ coe_lt_piPQ_of_one_lt h2x_mem.2)).1; rw [dp_2_4] at hsinh2
  obtain ⟨hsin_eq, hcos_eq⟩ := lem_sintosinh (p := 4 / 3) (q := 4) (x := x)
    (by norm_num) (by norm_num) hx.1 (coe_lt_piPQ_of_one_lt hx_mem.2)
  rw [dp_43_4] at hsin_eq hcos_eq
  set S : ℝ := sinhPQ 2 4 x; set C : ℝ := coshPQ 2 4 x
  set s : ℝ := sinPQ (4 / 3) 4 x; set c : ℝ := cosPQ (4 / 3) 4 x
  have hS0 : 0 ≤ S := sinhPQ_nonneg_of_Ico (by norm_num) (by norm_num) dp_2_4 hx_mem
  have hS_lt1 : S < 1 := by
    have hmono := strictMonoOn_sinhPQ_halfPeriod (p := 2) (q := 4) (by norm_num) (by norm_num)
      hx_abs (by rw [dp_2_4]; exact abs_lt_piPQ_of_Ico ⟨by linarith, by linarith⟩) hx.2
    rwa [sinhPQ_two_four_piPQFinite_quarter] at hmono
  have h1S4_pos : 0 < 1 - S ^ 4 := by
    linarith [show S ^ 4 < 1 by simpa using pow_lt_pow_left₀ hS_lt1 hS0 (by positivity)]
  have hC_pos : 0 < C := coshPQ_pos_of_abs_lt (by norm_num) (by norm_num) hx_abs
  have hC2 : C ^ 2 = 1 + S ^ 4 := by
    have h := eq_p_sub_q (p := 2) (q := 4) (x := x) (by norm_num) (by norm_num) hx.1
      (dp_2_4 ▸ coe_lt_piPQ_of_one_lt hx_mem.2); rw [rpow_two, rpow_four_eq] at h; linarith
  have hc_pos : 0 < c := cosPQ_pos_of_abs_lt (by norm_num) (by norm_num)
    (abs_lt_piPQ_of_Ico hx_mem)
  have hs0 : 0 ≤ s := (sinPQ_mem_of_Ico (by norm_num) (by norm_num) hx_mem).1
  have hc2_pos := cosPQ_pos_of_abs_lt (p := 4 / 3) (q := 4) (x := 2 * x) (by norm_num)
    (by norm_num) (abs_lt_piPQ_of_Ico h2x_mem)
  have hpyth2 := eq_p_add_q (p := 4 / 3) (q := 4) (x := 2 * x) (by norm_num) (by norm_num)
    h2x_mem.1 (coe_lt_piPQ_of_one_lt h2x_mem.2)
  have hw : s ^ 4 * c ^ (4 / 3 : ℝ) = S ^ 4 / C ^ 4 := by
    rw [hsin_eq, hcos_eq, div_pow, ← rpow_natCast (C ^ (2 / 4 : ℝ)) 4, ← rpow_mul hC_pos.le,
      one_div, inv_rpow (rpow_nonneg hC_pos.le _), ← rpow_mul hC_pos.le,
      show (2 : ℝ) / 4 * ↑(4 : ℕ) = 2 by norm_num,
      show (2 : ℝ) / (4 / 3) * (4 / 3) = 2 by norm_num, rpow_two]; ring
  have hD_ne : C ^ 4 + 4 * S ^ 4 ≠ 0 := by have := pow_nonneg hS0 4; positivity
  have hs2_4 : sinPQ (4 / 3) 4 (2 * x) ^ 4 = 16 * S ^ 4 * C ^ 4 / (C ^ 4 + 4 * S ^ 4) ^ 2 := by
    have hM : 0 ≤ 1 + 4 * s ^ 4 * c ^ (4 / 3 : ℝ) := by
      have := pow_nonneg hs0 4; have := rpow_nonneg hc_pos.le (4 / 3 : ℝ); positivity
    rw [sinPQ_four_thirds_four_two_mul hx, div_pow, mul_pow, mul_pow, sqrt_pow_four hM,
      ← rpow_natCast (c ^ (1 / 3 : ℝ)) 4, ← rpow_mul hc_pos.le,
      show (1 / 3 : ℝ) * ↑(4 : ℕ) = 4 / 3 by norm_num, mul_assoc (2 ^ 4), mul_assoc 4, hw]
    field_simp [hC_pos.ne', hD_ne]; ring
  refine eq_of_pow_eq_of_nonneg (by decide : 4 ≠ 0)
    (sinhPQ_nonneg_of_Ico (by norm_num) (by norm_num) dp_2_4 h2x_mem)
    (div_nonneg (by positivity) h1S4_pos.le) ?_
  rw [hsinh2, div_pow, ← rpow_natCast (cosPQ (4 / 3) 4 (2 * x) ^ _) 4, ← rpow_mul hc2_pos.le,
    show (4 / 3 : ℝ) / 4 * ↑(4 : ℕ) = 4 / 3 by norm_num,
    show cosPQ (4 / 3) 4 (2 * x) ^ (4 / 3 : ℝ) = (1 - S ^ 4) ^ 4 / (C ^ 4 + 4 * S ^ 4) ^ 2 by
      rw [show cosPQ (4 / 3) 4 (2 * x) ^ (4 / 3 : ℝ) = 1 - sinPQ (4 / 3) 4 (2 * x) ^ 4 by
          rw [rpow_four_eq] at hpyth2; linarith,
        hs2_4, one_sub_div (pow_ne_zero 2 hD_ne)]
      congr 1; rw [show C ^ 4 = (C ^ 2) ^ 2 by ring, hC2]; ring,
    hs2_4, div_div_div_cancel_right₀ (pow_ne_zero 2 hD_ne), div_pow]; congr 1; ring

/-- Fagnano lemniscate double-angle formula for `sinPQ 2 4 (2 * x)` on `[0, piPQFinite 2 4 / 4)`. -/
theorem sinPQ_two_four_two_mul {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (piPQFinite 2 4 / 4)) :
    sinPQ 2 4 (2 * x) = 2 * sinPQ 2 4 x * cosPQ 2 4 x / (1 + sinPQ 2 4 x ^ 4) :=
  GeneralizedTrig.sinPQ_two_four_two_mul hx
/-- Quarter-period evaluation `sinPQ 2 4 (piPQFinite 2 4 / 4) = √(√2 - 1)`. -/
theorem sinPQ_two_four_piPQFinite_quarter : sinPQ 2 4 (piPQFinite 2 4 / 4) = √(√2 - 1) :=
  GeneralizedTrig.sinPQ_two_four_piPQFinite_quarter

/-! ### `(3, 6)` double-angle formula and quarter-period evaluation -/

/-- Identity `(1 - √(1 - b ^ 2 / a ^ 2)) / (b / a) = 2 * b / (√(a + b) + √(a - b)) ^ 2`. -/
theorem one_sub_sqrt_div_eq_two_div_sq {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    (1 - √(1 - b ^ 2 / a ^ 2)) / (b / a) = 2 * b / (√(a + b) + √(a - b)) ^ 2 := by
  have ha : 0 < a := hb.trans hab; have ha2b2 : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have ⟨hapb, hamb⟩ : 0 < a + b ∧ 0 < a - b := ⟨by linarith, by linarith⟩
  rw [one_sub_div (sq_pos_of_pos ha).ne', sqrt_div ha2b2.le, sqrt_sq ha.le, one_sub_div ha.ne',
    div_div_div_cancel_right₀ ha.ne',
    show (√(a + b) + √(a - b)) ^ 2 = 2 * (a + √(a ^ 2 - b ^ 2)) by
      rw [add_sq, sq_sqrt hapb.le, sq_sqrt hamb.le, mul_assoc 2, ← sqrt_mul hapb.le,
        show (a + b) * (a - b) = a ^ 2 - b ^ 2 by ring]; ring,
    div_eq_div_iff hb.ne' (by positivity)]; linear_combination -2 * sq_sqrt ha2b2.le

private lemma sinPQ_32_6_two_rpow_cube {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (piPQFinite 3 6 / 2)) :
    sinPQ (3 / 2) 6 ((2 : ℝ) ^ (1 / 3 : ℝ) * x) ^ 3 =
      2 * sinPQ 3 6 x ^ 3 / (1 + sinPQ 3 6 x ^ 6) := by
  have hmaf := sinPQ_two_mul_div_add_two_rpow_mul (q := 6) (by norm_num) hx.1
    (show (x : EReal) < piPQ (6 / 2) 6 / 2 by
      rw [show (6 / 2 : ℝ) = 3 by norm_num]; exact coe_lt_piPQ_of_one_lt hx.2)
  rw [show (2 * 6 / (6 + 2) : ℝ) = 3 / 2 by norm_num, show (6 / 2 : ℝ) = 3 by norm_num,
    show (2 / 6 : ℝ) = 1 / 3 by norm_num, rpow_six_eq] at hmaf
  have hc := congrArg (· ^ 3) hmaf; have hs0 := (sinPQ_mem_of_Ico (by norm_num) (by norm_num) hx).1
  rw [div_pow, mul_pow, rpow_one_third_cube zero_le_two,
    rpow_one_third_cube (by positivity)] at hc; exact hc
private lemma sinPQ_three_six_step_bounds {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (piPQFinite 3 6 / 4)) :
    (2 : ℝ) ^ (1 / 3 : ℝ) * x ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 6 / 4) ∧
      sinPQ (3 / 2) 6 ((2 : ℝ) ^ (1 / 3 : ℝ) * x) ^ 3 < 1 / 3 ∧
      0 < 1 - 6 * sinPQ 3 6 x ^ 3 + sinPQ 3 6 x ^ 6 ∧
      0 ≤ sinPQ (3 / 2) 6 ((2 : ℝ) ^ (1 / 3 : ℝ) * x) := by
  have hpi : 0 < piPQFinite 3 6 := piPQFinite_pos (by norm_num) (by norm_num)
  have hpi32 : 0 < piPQFinite (3 / 2) 6 := piPQFinite_pos (by norm_num) (by norm_num)
  have h2pow : (0 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ) := rpow_pos_of_pos two_pos _
  have hhalf : piPQFinite (3 / 2) 6 = (2 : ℝ) ^ (1 / 3 : ℝ) * piPQFinite 3 6 := by
    have h := piPQFinite_half_eq_of_two_lt (q := 6) (by norm_num); norm_num at h
    rw [h, mul_div_cancel₀ _ h2pow.ne']
  let tx : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ) * x
  have htx_lt : tx < piPQFinite (3 / 2) 6 / 4 := by
    dsimp only [tx]; rw [hhalf, mul_div_assoc]; exact mul_lt_mul_of_pos_left hx.2 h2pow
  have htx_mem : tx ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 6 / 4) := ⟨mul_nonneg h2pow.le hx.1, htx_lt⟩
  have hS0 := (sinPQ_mem_of_Ico (p := 3 / 2) (q := 6) (by norm_num) (by norm_num)
    ⟨htx_mem.1, by linarith [htx_lt]⟩).1
  have hmono := strictMonoOn_sinPQ_halfPeriod (p := 3 / 2) (q := 6) (by norm_num) (by norm_num)
    (abs_lt_piPQ_of_Ico ⟨htx_mem.1, by linarith [htx_lt]⟩)
    (abs_lt_piPQ_of_Ico ⟨by linarith, by linarith⟩) htx_lt
  rw [sinPQ_three_halves_six_piPQFinite_quarter] at hmono
  have hS3_lt : sinPQ (3 / 2) 6 tx ^ 3 < 1 / 3 := by
    have h3 := pow_lt_pow_left₀ hmono hS0 (by positivity : 3 ≠ 0)
    rwa [div_pow, one_pow, rpow_one_third_cube zero_le_three] at h3
  have hlt := hS3_lt; rw [sinPQ_32_6_two_rpow_cube ⟨hx.1, by linarith [hx.2]⟩,
    div_lt_div_iff₀ (by positivity : 0 < 1 + sinPQ 3 6 x ^ 6) (by norm_num)] at hlt
  exact ⟨htx_mem, hS3_lt, by linarith, hS0⟩
private def threeSixDen (s : ℝ) : ℝ :=
  (1 - s ^ 3) * (1 + 6 * s ^ 3 + s ^ 6) ^ (3 / 2 : ℝ) +
    (1 + s ^ 3) * (1 - 6 * s ^ 3 + s ^ 6) ^ (3 / 2 : ℝ)
private lemma threeSixDen_pos {s : ℝ} (hs0 : 0 ≤ s) (hs3 : s ^ 3 < 1)
    (hm : 0 ≤ 1 - 6 * s ^ 3 + s ^ 6) : 0 < threeSixDen s :=
  add_pos_of_pos_of_nonneg
    (mul_pos (by linarith) (rpow_pos_of_pos (by positivity [pow_nonneg hs0 3]) _))
    (mul_nonneg (by positivity [pow_nonneg hs0 3]) (rpow_nonneg hm _))

/-- Double-angle formula for `sinPQ 3 6 (2 * x)` on `[0, piPQFinite 3 6 / 4)`. -/
theorem sinPQ_three_six_two_mul {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (piPQFinite 3 6 / 4)) :
    sinPQ 3 6 (2 * x) = (2 : ℝ) ^ (5 / 3 : ℝ) * sinPQ 3 6 x * (1 + sinPQ 3 6 x ^ 6) /
      ((1 - sinPQ 3 6 x ^ 3) * (1 + 6 * sinPQ 3 6 x ^ 3 + sinPQ 3 6 x ^ 6) ^ (3 / 2 : ℝ) +
        (1 + sinPQ 3 6 x ^ 3) * (1 - 6 * sinPQ 3 6 x ^ 3 + sinPQ 3 6 x ^ 6) ^ (3 / 2 : ℝ)) ^
        (2 / 3 : ℝ) := by
  have hpi : 0 < piPQFinite 3 6 := piPQFinite_pos (by norm_num) (by norm_num)
  obtain ⟨htx_mem, hS3_lt, h6m_pos, hS0⟩ := sinPQ_three_six_step_bounds hx
  let tx : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ) * x
  set s : ℝ := sinPQ 3 6 x; set y : ℝ := sinPQ 3 6 (2 * x); set S : ℝ := sinPQ (3 / 2) 6 tx
  have hs_mem := sinPQ_mem_of_Ico (p := 3) (q := 6) (by norm_num) (by norm_num)
    ⟨hx.1, by linarith [hx.2]⟩
  have hs0 : 0 ≤ s := hs_mem.1; have h1s6_pos : 0 < 1 + s ^ 6 := by positivity
  have hs3_lt1 : s ^ 3 < 1 := by simpa using pow_lt_pow_left₀ hs_mem.2 hs0 (by positivity)
  have h2x_mem := sinPQ_mem_of_Ico (p := 3) (q := 6) (x := 2 * x) (by norm_num) (by norm_num)
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy3_lt : y ^ 3 < 1 := by simpa using pow_lt_pow_left₀ h2x_mem.2 h2x_mem.1 (by positivity)
  set A : ℝ := 1 + 18 * S ^ 6 - 27 * S ^ 12
  have hA_pos : 0 < A := (sinPQ_32_6_step htx_mem).1
  have hS_cube : S ^ 3 = 2 * s ^ 3 / (1 + s ^ 6) :=
    sinPQ_32_6_two_rpow_cube ⟨hx.1, by linarith [hx.2]⟩
  have hy_cube : 2 * y ^ 3 / (1 + y ^ 6) = 8 * S ^ 3 / A := by
    have h2 := sinPQ_32_6_two_rpow_cube (x := 2 * x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [show (2 : ℝ) ^ (1 / 3 : ℝ) * (2 * x) = 2 * tx by dsimp only [tx]; ring,
      sinPQ_three_halves_six_two_mul htx_mem, div_pow, mul_pow,
      rpow_one_third_cube hA_pos.le] at h2; rw [← h2]; ring
  have hA_plus : A + 8 * S ^ 3 = (1 - S ^ 3) * (1 + 3 * S ^ 3) ^ 3 := by dsimp only [A]; ring
  have hA_minus : A - 8 * S ^ 3 = (1 + S ^ 3) * (1 - 3 * S ^ 3) ^ 3 := by dsimp only [A]; ring
  have hA_sub_pos : 0 < A - 8 * S ^ 3 := by
    rw [hA_minus]; exact mul_pos (by linarith [pow_nonneg hS0 3]) (pow_pos (by linarith) 3)
  have hA2_gt : 0 < A ^ 2 - (8 * S ^ 3) ^ 2 := by nlinarith [pow_nonneg hS0 3]
  have hy3_eq : y ^ 3 = 16 * S ^ 3 / (√(A + 8 * S ^ 3) + √(A - 8 * S ^ 3)) ^ 2 := by
    rcases eq_or_lt_of_le (pow_nonneg hS0 3) with hS3_0 | hS3_pos
    · have hy3_0 : y ^ 3 = 0 := by
        rw [← hS3_0, mul_zero, zero_div, div_eq_zero_iff] at hy_cube
        rcases hy_cube with h | h <;> linarith [show (0 : ℝ) < 1 + y ^ 6 by positivity]
      rw [← hS3_0, hy3_0]; simp
    · set b : ℝ := 8 * S ^ 3; have hb_pos : 0 < b := by linarith
      have hquad := (div_eq_div_iff (by positivity : 1 + y ^ 6 ≠ 0) hA_pos.ne').mp hy_cube
      have hdisc : (b * y ^ 3 - A) ^ 2 = (√(A ^ 2 - b ^ 2)) ^ 2 := by
        rw [sq_sqrt hA2_gt.le]; dsimp only [b] at hquad ⊢; linear_combination -(8 * S ^ 3) * hquad
      have hroot : b * y ^ 3 = A - √(A ^ 2 - b ^ 2) := by
        have : b * y ^ 3 - A < 0 := by nlinarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdisc with h | h <;>
          linarith [sqrt_nonneg (A ^ 2 - b ^ 2)]
      rw [show y ^ 3 = (1 - √(1 - b ^ 2 / A ^ 2)) / (b / A) by
          rw [one_sub_div (sq_pos_of_pos hA_pos).ne', sqrt_div hA2_gt.le, sqrt_sq hA_pos.le,
            one_sub_div hA_pos.ne', div_div_div_cancel_right₀ hA_pos.ne', ← hroot,
            mul_div_cancel_left₀ _ hb_pos.ne'],
        one_sub_sqrt_div_eq_two_div_sq hb_pos (by linarith)]; dsimp only [b]; ring
  have hsqrt_plus : √(A + 8 * S ^ 3) =
      (1 - s ^ 3) * (1 + 6 * s ^ 3 + s ^ 6) ^ (3 / 2 : ℝ) / (1 + s ^ 6) ^ 2 := by
    rw [hA_plus, show 1 - S ^ 3 = (1 - s ^ 3) ^ 2 / (1 + s ^ 6) by
        rw [hS_cube, one_sub_div h1s6_pos.ne']; congr 1; ring,
      show 1 + 3 * S ^ 3 = (1 + 6 * s ^ 3 + s ^ 6) / (1 + s ^ 6) by
        rw [hS_cube, mul_div_assoc', one_add_div h1s6_pos.ne']; congr 1; ring,
      div_pow, div_mul_div_comm,
      show (1 + s ^ 6) * (1 + s ^ 6) ^ 3 = ((1 + s ^ 6) ^ 2) ^ 2 by ring]
    exact sqrt_mul_cube_div_sq (by linarith) (by positivity [pow_nonneg hs0 3])
  have hsqrt_minus : √(A - 8 * S ^ 3) =
      (1 + s ^ 3) * (1 - 6 * s ^ 3 + s ^ 6) ^ (3 / 2 : ℝ) / (1 + s ^ 6) ^ 2 := by
    rw [hA_minus, show 1 + S ^ 3 = (1 + s ^ 3) ^ 2 / (1 + s ^ 6) by
        rw [hS_cube, one_add_div h1s6_pos.ne']; congr 1; ring,
      show 1 - 3 * S ^ 3 = (1 - 6 * s ^ 3 + s ^ 6) / (1 + s ^ 6) by
        rw [hS_cube, mul_div_assoc', one_sub_div h1s6_pos.ne']; congr 1; ring,
      div_pow, div_mul_div_comm,
      show (1 + s ^ 6) * (1 + s ^ 6) ^ 3 = ((1 + s ^ 6) ^ 2) ^ 2 by ring]
    exact sqrt_mul_cube_div_sq (by positivity [pow_nonneg hs0 3]) h6m_pos
  have hD_pos := threeSixDen_pos hs0 hs3_lt1 h6m_pos.le
  change y = (2 : ℝ) ^ (5 / 3 : ℝ) * s * (1 + s ^ 6) / threeSixDen s ^ (2 / 3 : ℝ)
  exact eq_of_pow_eq_of_nonneg (Nat.succ_ne_zero 2) h2x_mem.1
    (div_nonneg (mul_nonneg (mul_nonneg (rpow_nonneg zero_le_two _) hs0) h1s6_pos.le)
      (rpow_nonneg hD_pos.le _)) (by
    rw [hy3_eq, hsqrt_plus, hsqrt_minus, hS_cube, ← add_div, div_pow, div_div_eq_mul_div,
      show 16 * (2 * s ^ 3 / (1 + s ^ 6)) * ((1 + s ^ 6) ^ 2) ^ 2 =
          32 * s ^ 3 * (1 + s ^ 6) ^ 3 by field_simp [h1s6_pos.ne']; ring,
      div_pow, mul_pow, mul_pow, two_five_thirds_cube, rpow_two_third_cube hD_pos.le]; rfl)
/-- Left-hand limit `sinPQ 3 6 (2 * x) → 1` as `x → (piPQFinite 3 6 / 4)⁻`. -/
theorem tendsto_sinPQ_three_six_two_mul :
    Tendsto (fun x ↦ sinPQ 3 6 (2 * x)) (𝓝[<] (piPQFinite 3 6 / 4)) (𝓝 1) :=
  tendsto_sinPQ_two_mul_quarter 3 6 (by norm_num) (by norm_num)
/-- Quarter-period evaluation `sinPQ 3 6 (piPQFinite 3 6 / 4) = (3 - 2 * √2) ^ (1 / 3 : ℝ)`. -/
theorem sinPQ_three_six_piPQFinite_quarter :
    sinPQ 3 6 (piPQFinite 3 6 / 4) = (3 - 2 * √2) ^ (1 / 3 : ℝ) := by
  have hpi : 0 < piPQFinite 3 6 := piPQFinite_pos (by norm_num) (by norm_num)
  set q4 : ℝ := piPQFinite 3 6 / 4; set s : ℝ := sinPQ 3 6 q4
  have hq4_pos : 0 < q4 := by dsimp only [q4]; linarith
  have hs_mem := sinPQ_mem_of_Ico (p := 3) (q := 6) (by norm_num) (by norm_num)
    ⟨hq4_pos.le, by dsimp only [q4]; linarith⟩
  have hs3_lt1 : s ^ 3 < 1 := by simpa using pow_lt_pow_left₀ hs_mem.2 hs_mem.1 (by positivity)
  have hsin_cont := continuous_sinPQ (p := 3) (q := 6) (by norm_num) (by norm_num)
  have h6m_nonneg : 0 ≤ 1 - 6 * s ^ 3 + s ^ 6 := ge_of_tendsto
    ((by fun_prop : Continuous fun x ↦ 1 - 6 * sinPQ 3 6 x ^ 3 +
      sinPQ 3 6 x ^ 6).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [Ioo_mem_nhdsLT hq4_pos] with x hx
        exact (sinPQ_three_six_step_bounds ⟨hx.1.le, hx.2⟩).2.2.1.le)
  have hD_c : Continuous (fun x ↦ threeSixDen (sinPQ 3 6 x)) := by
    dsimp only [threeSixDen]; have hr32 := continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)
    exact ((continuous_const.sub (hsin_cont.pow 3)).mul (hr32.comp (by fun_prop))).add
      ((continuous_const.add (hsin_cont.pow 3)).mul (hr32.comp (by fun_prop)))
  have heq : ∀ᶠ x in 𝓝[<] q4, sinPQ 3 6 (2 * x) ^ 3 * threeSixDen (sinPQ 3 6 x) ^ 2 =
      32 * sinPQ 3 6 x ^ 3 * (1 + sinPQ 3 6 x ^ 6) ^ 3 := by
    filter_upwards [Ioo_mem_nhdsLT hq4_pos] with x hx
    have hx_mem := sinPQ_mem_of_Ico (p := 3) (q := 6) (x := x) (by norm_num) (by norm_num)
      ⟨hx.1.le, by dsimp only [q4] at hx; linarith [hx.2]⟩
    have hDx_pos := threeSixDen_pos hx_mem.1
      (by simpa using pow_lt_pow_left₀ hx_mem.2 hx_mem.1 (by positivity))
      (sinPQ_three_six_step_bounds ⟨hx.1.le, hx.2⟩).2.2.1.le
    have hc := congrArg (· ^ 3) (sinPQ_three_six_two_mul ⟨hx.1.le, hx.2⟩)
    change sinPQ 3 6 (2 * x) ^ 3 = ((2 : ℝ) ^ (5 / 3 : ℝ) * sinPQ 3 6 x *
      (1 + sinPQ 3 6 x ^ 6) / threeSixDen (sinPQ 3 6 x) ^ (2 / 3 : ℝ)) ^ 3 at hc
    rw [div_pow, mul_pow, mul_pow, two_five_thirds_cube, rpow_two_third_cube hDx_pos.le,
      eq_div_iff (pow_ne_zero 2 hDx_pos.ne')] at hc; linarith
  have hcube : 1 ^ 3 * threeSixDen s ^ 2 = 32 * s ^ 3 * (1 + s ^ 6) ^ 3 :=
    tendsto_nhds_unique (((tendsto_sinPQ_three_six_two_mul.pow 3).mul
      ((hD_c.pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr' heq)
      (((by fun_prop : Continuous fun x ↦
        32 * sinPQ 3 6 x ^ 3 * (1 + sinPQ 3 6 x ^ 6) ^ 3).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds)
  set P : ℝ := (1 - s ^ 3) * (1 + 6 * s ^ 3 + s ^ 6) ^ (3 / 2 : ℝ)
  set Q : ℝ := (1 + s ^ 3) * (1 - 6 * s ^ 3 + s ^ 6) ^ (3 / 2 : ℝ)
  have hPQ_pos : 0 < P + Q := threeSixDen_pos hs_mem.1 hs3_lt1 h6m_nonneg
  change 1 ^ 3 * (P + Q) ^ 2 = _ at hcube
  have hP2_sub_Q2 : P ^ 2 - Q ^ 2 = 32 * s ^ 3 * (1 + s ^ 6) ^ 3 := by
    dsimp only [P, Q]; rw [mul_pow, mul_pow,
      rpow_three_halves_sq (by positivity [pow_nonneg hs_mem.1 3]),
      rpow_three_halves_sq h6m_nonneg]; ring
  have hQ0 : Q = 0 := by
    rcases mul_eq_zero.mp (show 2 * Q * (P + Q) = 0 by nlinarith [hcube, hP2_sub_Q2]) with h | h <;>
      linarith
  have h6m_eq0 : 1 - 6 * s ^ 3 + s ^ 6 = 0 := by
    have hsq0 := congrArg (· ^ 2)
      ((mul_eq_zero.mp hQ0).resolve_left (by positivity [pow_nonneg hs_mem.1 3]))
    rw [rpow_three_halves_sq h6m_nonneg, zero_pow (by positivity)] at hsq0
    exact eq_zero_of_pow_eq_zero hsq0
  have hs3_eq : s ^ 3 = 3 - 2 * √2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      (show (s ^ 3 - 3) ^ 2 = (2 * √2) ^ 2 by nlinarith [sq_sqrt zero_le_two]) with h | h <;>
      linarith [sqrt_nonneg 2]
  have h3_pos : 0 < 3 - 2 * √2 := by nlinarith [sq_sqrt zero_le_two, sqrt_nonneg 2]
  exact eq_of_pow_eq_of_nonneg (Nat.succ_ne_zero 2) hs_mem.1 (rpow_nonneg h3_pos.le _)
    (by rw [rpow_one_third_cube h3_pos.le, hs3_eq])
end Papers.arxiv_2011_06834
end
