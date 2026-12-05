module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Elboim, Ofir Gorodetsky, "Uniform
   estimates for almost primes over finite fields", arXiv:2008.05778,
   https://arxiv.org/abs/2008.05778, DOI: https://doi.org/10.1090/proc/15870. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Star
public import Papers.arxiv_2008_05778.Defs

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Contour.StarConvex

/-!
# Keyhole Contour Geometry, Cauchy Integral Formula, and Proposition 2.9

This module develops the keyhole contour $\gamma = \gamma_1 + \gamma_2$ of Elboim and Gorodetsky
(`arXiv:2008.05778`, Section 2.4 and Section 3):

* The slit ball `slitBall R₀` ($\{u \in \mathbb{C} : |u| < R_0, u \notin [1, \infty)\}$), shown to
  be open and star-convex about $0$.
* Geometric bounds for the outer radius $R = 1 + 1/\sqrt{n}$, the opening angle $\theta_1$, and all
  four segments of $\gamma = \gamma_1' + \gamma_1'' + \gamma_1''' + \gamma_2$.
* Linearity and arc-length bounds for `keyholeIntegral` and `keyholeArcIntegral`.
* The keyhole Cauchy integral formula (`keyholeIntegral_div_pow_eq_iteratedDeriv`) for functions
  holomorphic on `slitBall R₀`.
* Proposition 2.9 (`prop_I_integral`), bounding the double contour integral
  $\int_\beta \int_\gamma |(1 - u)^{-z}| |u - 1| |u|^{-(n+1)} |z|^{-(k+1)} |du| |dz|$.
-/

public section

namespace Papers.arxiv_2008_05778

open scoped Topology
open Complex MeasureTheory Set

/-! ### Slit ball domain and contour geometry -/

/-- The open disc of radius $R_0$ slit along $[1, \infty)$:
$\{u \in \mathbb{C} : |u| < R_0 \text{ and } u \notin [1, \infty)\}$. -/
def slitBall (R₀ : ℝ) : Set ℂ := {u : ℂ | ‖u‖ < R₀ ∧ ¬(1 ≤ u.re ∧ u.im = 0)}

/-- Membership characterization of `slitBall`. -/
@[simp] lemma mem_slitBall_iff {R₀ : ℝ} {u : ℂ} :
    u ∈ slitBall R₀ ↔ ‖u‖ < R₀ ∧ ¬(1 ≤ u.re ∧ u.im = 0) := Iff.rfl

/-- `1 - u ∈ Complex.slitPlane` if and only if $u \notin [1, \infty)$. -/
lemma one_sub_mem_slitPlane_iff {u : ℂ} :
    1 - u ∈ Complex.slitPlane ↔ ¬(1 ≤ u.re ∧ u.im = 0) := by
  rw [Complex.mem_slitPlane_iff]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
    neg_ne_zero, sub_pos, not_and_or, not_le]

/-- `slitBall R₀` is open in $\mathbb{C}$. -/
lemma isOpen_slitBall (R₀ : ℝ) : IsOpen (slitBall R₀) := by
  rw [show slitBall R₀ = Metric.ball (0 : ℂ) R₀ ∩ ((fun u : ℂ ↦ 1 - u) ⁻¹' Complex.slitPlane) by
    ext u; simp [mem_slitBall_iff, Metric.mem_ball, dist_zero_right, one_sub_mem_slitPlane_iff]]
  exact Metric.isOpen_ball.inter
    (Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id))

/-- `slitBall R₀` is star-convex about $0$ for every $R_0 > 0$. -/
lemma starConvex_slitBall {R₀ : ℝ} (hR₀ : 0 < R₀) : StarConvex ℝ (0 : ℂ) (slitBall R₀) := by
  intro u hu a b ha hb hab
  rw [smul_zero, zero_add, Complex.real_smul, mem_slitBall_iff]; rw [mem_slitBall_iff] at hu
  refine ⟨?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb]
    rcases eq_or_lt_of_le hb with rfl | hbpos
    · simpa using hR₀
    · exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hu.1 hbpos) (by nlinarith)
  · rintro ⟨hre, him⟩
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.mul_im, add_zero] at hre him
    have hbpos : 0 < b := lt_of_le_of_ne hb fun h0 ↦ by simp [← h0] at hre; linarith
    exact hu.2 ⟨by nlinarith, (mul_eq_zero.mp him).resolve_left hbpos.ne'⟩

/-- If $\delta \in (0, 1)$ and $n \ge 4(1 - \delta)/\delta^2$, then
$R = 1 + 1/\sqrt{n} \le (1 - \delta)^{-1/2}$. -/
lemma contourR_le_of_delta {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {n : ℕ}
    (hn : 4 * (1 - δ) / δ ^ 2 ≤ (n : ℝ)) : contourR n ≤ (1 - δ) ^ (-(1 / 2 : ℝ)) := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1; have hsp : 0 < Real.sqrt (1 - δ) := Real.sqrt_pos.mpr h1δ
  have hsn : 2 * Real.sqrt (1 - δ) / δ ≤ Real.sqrt n := by
    have hsq : (2 * Real.sqrt (1 - δ) / δ) ^ 2 ≤ (n : ℝ) := by
      rw [div_pow, mul_pow, Real.sq_sqrt h1δ.le]; linarith
    simpa [Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt (1 - δ) / δ)] using
      Real.sqrt_le_sqrt hsq
  have hinv : 1 / Real.sqrt n ≤ δ / (2 * Real.sqrt (1 - δ)) := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsn) (by positivity)]
    have h := mul_le_mul_of_nonneg_right hsn hδ0.le; rw [div_mul_cancel₀ _ hδ0.ne'] at h; linarith
  have hsq2 : Real.sqrt (1 - δ) ≤ 1 - δ / 2 := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 - δ / 2)]; exact Real.sqrt_le_sqrt (by nlinarith)
  rw [contourR_def, Real.rpow_neg h1δ.le, ← Real.sqrt_eq_rpow, ← one_div]
  calc 1 + 1 / Real.sqrt n ≤ 1 + δ / (2 * Real.sqrt (1 - δ)) := by linarith
    _ = (2 * Real.sqrt (1 - δ) + δ) / (2 * Real.sqrt (1 - δ)) := by field_simp [hsp.ne']
    _ ≤ 2 / (2 * Real.sqrt (1 - δ)) := by gcongr; linarith
    _ = 1 / Real.sqrt (1 - δ) := by field_simp [hsp.ne']

/-- For $n \ge 1$, $1 < R = 1 + 1/\sqrt{n}$. -/
lemma one_lt_contourR {n : ℕ} (hn : 1 ≤ n) : 1 < contourR n := by
  rw [contourR_def]; linarith [one_div_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))]

/-- For $n \ge 1$, $R = 1 + 1/\sqrt{n} \le 2$. -/
lemma contourR_le_two {n : ℕ} (hn : 1 ≤ n) : contourR n ≤ 2 := by
  rw [contourR_def]
  have hge : (1 : ℝ) ≤ Real.sqrt n := (Real.le_sqrt (by norm_num) (by positivity)).mpr
    (by norm_num; exact_mod_cast hn)
  linarith [div_le_one_of_le₀ hge (by positivity : (0 : ℝ) ≤ Real.sqrt n)]

/-- For $n \ge 2$, the opening angle satisfies $0 < \theta_1$. -/
lemma contourTheta1_pos {n : ℕ} (hn : 2 ≤ n) : 0 < contourTheta1 n := by
  rw [contourTheta1_def, Real.arcsin_pos]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hR : 0 < contourR n := lt_trans zero_lt_one (one_lt_contourR (by omega)); positivity

/-- For $n \ge 2$, the opening angle satisfies $\theta_1 < \pi / 2$. -/
lemma contourTheta1_lt_pi_div_two {n : ℕ} (hn : 2 ≤ n) : contourTheta1 n < Real.pi / 2 := by
  rw [contourTheta1_def, Real.arcsin_lt_pi_div_two]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have := one_lt_contourR (by omega : 1 ≤ n); exact (div_lt_one (by positivity)).mpr (by nlinarith)

/-- For $n \ge 2$, $R \sin(\theta_1) = 1 / n$. -/
lemma contourR_mul_sin_contourTheta1 {n : ℕ} (hn : 2 ≤ n) :
    contourR n * Real.sin (contourTheta1 n) = 1 / (n : ℝ) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hR := one_lt_contourR (by omega : 1 ≤ n)
  have hden : (0 : ℝ) < (n : ℝ) * contourR n := by positivity
  rw [contourTheta1_def, Real.sin_arcsin (by linarith [div_nonneg zero_le_one hden.le])
    ((div_le_one hden).mpr (by nlinarith))]
  field_simp [(lt_trans zero_lt_one hR).ne']

/-- For $n \ge 2$, $1 < R \cos(\theta_1)$. -/
lemma one_lt_contourR_mul_cos_contourTheta1 {n : ℕ} (hn : 2 ≤ n) :
    1 < contourR n * Real.cos (contourTheta1 n) := by
  have hR := one_lt_contourR (by omega : 1 ≤ n); have hsin := contourR_mul_sin_contourTheta1 hn
  have hcos : 0 < Real.cos (contourTheta1 n) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [contourTheta1_pos hn, Real.pi_pos], contourTheta1_lt_pi_div_two hn⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hsp : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have hRsq : (contourR n) ^ 2 = 1 + 2 / Real.sqrt n + 1 / (n : ℝ) := by
    rw [contourR_def]; have := Real.sq_sqrt (show (0 : ℝ) ≤ n by linarith)
    field_simp [hsp.ne']; nlinarith
  have hsq : (contourR n * Real.cos (contourTheta1 n)) ^ 2 =
      (contourR n) ^ 2 - (1 / (n : ℝ)) ^ 2 := by
    rw [mul_pow, Real.cos_sq']
    linear_combination -(contourR n * Real.sin (contourTheta1 n) + 1 / (n : ℝ)) * hsin
  have h1 : (1 / (n : ℝ)) ^ 2 < 1 / (n : ℝ) := by
    rw [div_pow, one_pow, div_lt_div_iff₀ (by positivity) (by linarith)]; nlinarith
  have hgt : 1 < (contourR n * Real.cos (contourTheta1 n)) ^ 2 := by
    rw [hsq, hRsq]; linarith [show (0 : ℝ) < 2 / Real.sqrt n by positivity]
  nlinarith [mul_pos (lt_trans zero_lt_one hR) hcos]

/-- For $n \ge 2$, $R \cos(\theta_1) \le R$. -/
lemma contourR_mul_cos_contourTheta1_le {n : ℕ} (hn : 2 ≤ n) :
    contourR n * Real.cos (contourTheta1 n) ≤ contourR n := by
  have : 0 < contourR n := lt_trans zero_lt_one (one_lt_contourR (by omega))
  nlinarith [Real.cos_le_one (contourTheta1 n)]

/-- The union of the four smooth segments of the keyhole contour $\gamma$. -/
noncomputable def keyholeSet (n : ℕ) : Set ℂ :=
  gamma1Seg1 n '' uIcc (-(contourR n * Real.cos (contourTheta1 n))) (-1) ∪
  gamma1Arc n '' uIcc (Real.pi / 2) (3 * Real.pi / 2) ∪
  gamma1Seg2 n '' uIcc 1 (contourR n * Real.cos (contourTheta1 n)) ∪
  gamma2Arc n '' uIcc (contourTheta1 n) (2 * Real.pi - contourTheta1 n)

/-- Definitional unfolding of `keyholeSet`. -/
lemma keyholeSet_def (n : ℕ) :
    keyholeSet n =
      gamma1Seg1 n '' uIcc (-(contourR n * Real.cos (contourTheta1 n))) (-1) ∪
      gamma1Arc n '' uIcc (Real.pi / 2) (3 * Real.pi / 2) ∪
      gamma1Seg2 n '' uIcc 1 (contourR n * Real.cos (contourTheta1 n)) ∪
      gamma2Arc n '' uIcc (contourTheta1 n) (2 * Real.pi - contourTheta1 n) := by rfl

private lemma exp_I_mul_ofReal_re (x : ℝ) : (Complex.exp (I * (x : ℂ))).re = Real.cos x := by
  rw [mul_comm, Complex.exp_ofReal_mul_I_re]
private lemma exp_I_mul_ofReal_im (x : ℝ) : (Complex.exp (I * (x : ℂ))).im = Real.sin x := by
  rw [mul_comm, Complex.exp_ofReal_mul_I_im]
private lemma norm_le_contourR_of_re_im {n : ℕ} (hn : 2 ≤ n) {u : ℂ}
    (hre1 : 0 ≤ u.re) (hre2 : u.re ≤ contourR n * Real.cos (contourTheta1 n))
    (him : u.im ^ 2 = (1 / (n : ℝ)) ^ 2) : ‖u‖ ≤ contourR n := by
  have hR0 : 0 ≤ contourR n := (lt_trans zero_lt_one (one_lt_contourR (by omega))).le
  have hsq : ‖u‖ ^ 2 ≤ (contourR n) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, him, ← contourR_mul_sin_contourTheta1 hn]
    have hsc : (contourR n * Real.cos (contourTheta1 n)) ^ 2 +
        (contourR n * Real.sin (contourTheta1 n)) ^ 2 = (contourR n) ^ 2 := by
      rw [show (contourR n * Real.cos (contourTheta1 n)) ^ 2 +
          (contourR n * Real.sin (contourTheta1 n)) ^ 2 = (contourR n) ^ 2 *
          (Real.cos (contourTheta1 n) ^ 2 + Real.sin (contourTheta1 n) ^ 2) by ring,
        Real.cos_sq_add_sin_sq, mul_one]
    nlinarith
  nlinarith [norm_nonneg u]

/-- Bounds on the lower horizontal segment $\gamma_1'$. -/
lemma gamma1Seg1_bounds {n : ℕ} (hn : 2 ≤ n) {t : ℝ}
    (ht : t ∈ Icc (-(contourR n * Real.cos (contourTheta1 n))) (-1)) :
    ‖gamma1Seg1 n t‖ ≤ contourR n ∧ 0 < (gamma1Seg1 n t).re ∧
      1 - gamma1Seg1 n t ∈ Complex.slitPlane := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hre : (gamma1Seg1 n t).re = -t := by rw [gamma1Seg1_def, ← Complex.ofReal_natCast]; simp
  have him : (gamma1Seg1 n t).im = -(1 / (n : ℝ)) := by
    rw [gamma1Seg1_def, ← Complex.ofReal_natCast]; simp
  refine ⟨norm_le_contourR_of_re_im hn (by linarith [ht.2]) (by linarith [ht.1])
      (by rw [him]; ring), by linarith [ht.2], ?_⟩
  rw [one_sub_mem_slitPlane_iff]; rintro ⟨_, h⟩; rw [him] at h; linarith [one_div_pos.mpr hn_pos]

/-- Bounds on the inner semicircle $\gamma_1''$. -/
lemma gamma1Arc_bounds {n : ℕ} (hn : 2 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Icc (Real.pi / 2) (3 * Real.pi / 2)) :
    ‖gamma1Arc n θ‖ ≤ contourR n ∧ 0 < (gamma1Arc n θ).re ∧
      1 - gamma1Arc n θ ∈ Complex.slitPlane := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hcos_np : Real.cos θ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2])
  have hre : (gamma1Arc n θ).re = 1 + Real.cos θ / (n : ℝ) := by
    rw [gamma1Arc_def, ← Complex.ofReal_natCast, Complex.add_re, Complex.one_re,
      Complex.div_ofReal_re, exp_I_mul_ofReal_re, Real.cos_two_pi_sub]
  have him : (gamma1Arc n θ).im = -Real.sin θ / (n : ℝ) := by
    rw [gamma1Arc_def, ← Complex.ofReal_natCast, Complex.add_im, Complex.one_im, zero_add,
      Complex.div_ofReal_im, exp_I_mul_ofReal_im, Real.sin_two_pi_sub]
  refine ⟨?_, ?_, ?_⟩
  · rw [gamma1Arc_def, contourR_def]
    have h1 : ‖(1 : ℂ) + exp (I * ((2 * Real.pi - θ : ℝ) : ℂ)) / (n : ℂ)‖ ≤ 1 + 1 / (n : ℝ) :=
      le_trans (norm_add_le _ _) (by
        rw [norm_one, norm_div, mul_comm I, Complex.norm_exp_ofReal_mul_I, Complex.norm_natCast])
    have hsq : Real.sqrt n ≤ (n : ℝ) := (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
    have hpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith); exact le_trans h1 (by gcongr)
  · rw [hre]
    have h1 : -(1 / (n : ℝ)) ≤ Real.cos θ / (n : ℝ) := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right (Real.neg_one_le_cos θ) (by linarith)
    linarith [(div_le_div_iff₀ (by linarith : (0 : ℝ) < n) (by norm_num)).mpr
      (show 1 * 2 ≤ 1 * (n : ℝ) by linarith)]
  · rw [one_sub_mem_slitPlane_iff]; rintro ⟨hre1, him0⟩; rw [hre] at hre1; rw [him] at him0
    have hcos0 : Real.cos θ = 0 := le_antisymm hcos_np <|
      (div_nonneg_iff.mp (show 0 ≤ Real.cos θ / (n : ℝ) by linarith)).elim And.left
        fun h ↦ by linarith [h.2]
    have hsin0 : Real.sin θ = 0 := by
      linarith [(div_eq_zero_iff.mp him0).resolve_right (by linarith : (n : ℝ) ≠ 0)]
    have h1 := Real.cos_sq_add_sin_sq θ; rw [hcos0, hsin0] at h1; norm_num at h1

/-- Bounds on the upper horizontal segment $\gamma_1'''$. -/
lemma gamma1Seg2_bounds {n : ℕ} (hn : 2 ≤ n) {t : ℝ}
    (ht : t ∈ Icc 1 (contourR n * Real.cos (contourTheta1 n))) :
    ‖gamma1Seg2 n t‖ ≤ contourR n ∧ 0 < (gamma1Seg2 n t).re ∧
      1 - gamma1Seg2 n t ∈ Complex.slitPlane := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hre : (gamma1Seg2 n t).re = t := by rw [gamma1Seg2_def, ← Complex.ofReal_natCast]; simp
  have him : (gamma1Seg2 n t).im = 1 / (n : ℝ) := by
    rw [gamma1Seg2_def, ← Complex.ofReal_natCast]; simp
  refine ⟨norm_le_contourR_of_re_im hn (by linarith [ht.1]) (by linarith [ht.2])
      (by rw [him]), by linarith [ht.1], ?_⟩
  rw [one_sub_mem_slitPlane_iff]; rintro ⟨_, h⟩; rw [him] at h; linarith [one_div_pos.mpr hn_pos]

/-- Bounds on the outer circular arc $\gamma_2$. -/
lemma gamma2Arc_bounds {n : ℕ} (hn : 2 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Icc (contourTheta1 n) (2 * Real.pi - contourTheta1 n)) :
    ‖gamma2Arc n θ‖ = contourR n ∧ gamma2Arc n θ ≠ 0 ∧
      1 - gamma2Arc n θ ∈ Complex.slitPlane := by
  have hR := one_lt_contourR (by omega : 1 ≤ n)
  have hnorm : ‖gamma2Arc n θ‖ = contourR n := by
    rw [gamma2Arc_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine ⟨hnorm, fun h0 ↦ by rw [h0, norm_zero] at hnorm; linarith, ?_⟩
  rw [one_sub_mem_slitPlane_iff]; rintro ⟨hre1, him0⟩
  have hθ0 : 0 < θ := lt_of_lt_of_le (contourTheta1_pos hn) hθ.1
  have hθ2 : θ < 2 * Real.pi := lt_of_le_of_lt hθ.2 (by linarith [contourTheta1_pos hn])
  rw [gamma2Arc_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    exp_I_mul_ofReal_im] at him0
  rw [gamma2Arc_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    exp_I_mul_ofReal_re] at hre1
  rcases Real.sin_eq_zero_iff.mp ((mul_eq_zero.mp him0).resolve_left (by linarith)) with ⟨m, hm⟩
  have hm1 : m = 1 := by
    have h0 : 0 < m := by
      by_contra h; have hle : (m : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt h
      linarith [mul_nonpos_of_nonpos_of_nonneg hle Real.pi_pos.le]
    have h2 : m < 2 := by
      by_contra h; have hge : (2 : ℝ) ≤ m := by exact_mod_cast le_of_not_gt h
      linarith [mul_le_mul_of_nonneg_right hge Real.pi_pos.le]
    omega
  rw [← hm, hm1] at hre1; simp [Real.cos_pi] at hre1; linarith

/-- Every point on `keyholeSet n` satisfies `‖u‖ ≤ contourR n`, `u ≠ 0`, and
`1 - u ∈ Complex.slitPlane`. -/
lemma keyholeSet_bounds {n : ℕ} (hn : 2 ≤ n) {u : ℂ} (hu : u ∈ keyholeSet n) :
    ‖u‖ ≤ contourR n ∧ u ≠ 0 ∧ 1 - u ∈ Complex.slitPlane := by
  have ha := one_lt_contourR_mul_cos_contourTheta1 hn; have hθpi := contourTheta1_lt_pi_div_two hn
  have ne0 : ∀ {z : ℂ}, 0 < z.re → z ≠ 0 := fun hz h0 ↦ by rw [h0, Complex.zero_re] at hz; linarith
  rw [keyholeSet_def] at hu
  rcases hu with ((⟨t, ht, rfl⟩ | ⟨θ, hθ, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨θ, hθ, rfl⟩
  · have hb := gamma1Seg1_bounds hn (by rwa [uIcc_of_le (by linarith)] at ht)
    exact ⟨hb.1, ne0 hb.2.1, hb.2.2⟩
  · have hb := gamma1Arc_bounds hn (by rwa [uIcc_of_le (by linarith [Real.pi_pos])] at hθ)
    exact ⟨hb.1, ne0 hb.2.1, hb.2.2⟩
  · have hb := gamma1Seg2_bounds hn (by rwa [uIcc_of_le ha.le] at ht)
    exact ⟨hb.1, ne0 hb.2.1, hb.2.2⟩
  · have hb := gamma2Arc_bounds hn (by rwa [uIcc_of_le (by linarith [Real.pi_pos])] at hθ)
    exact ⟨hb.1.le, hb.2.1, hb.2.2⟩

/-- For $n \ge 2$ and $R < R_0$, the keyhole contour lies inside `slitBall R₀`. -/
lemma keyholeSet_subset_slitBall {n : ℕ} (hn : 2 ≤ n) {R₀ : ℝ} (hR₀ : contourR n < R₀) :
    keyholeSet n ⊆ slitBall R₀ := fun _ hu ↦ by
  have hb := keyholeSet_bounds hn hu
  rw [mem_slitBall_iff, ← one_sub_mem_slitPlane_iff]; exact ⟨lt_of_le_of_lt hb.1 hR₀, hb.2.2⟩

/-! ### Linearity and arc-length bounds for `keyholeIntegral` -/

private lemma continuous_gamma1Seg1 (n : ℕ) : Continuous (gamma1Seg1 n) := by
  rw [show gamma1Seg1 n = fun t : ℝ ↦ -(I / (n : ℂ)) - (t : ℂ) from funext (gamma1Seg1_def n)]
  fun_prop
private lemma continuous_gamma1Arc (n : ℕ) : Continuous (gamma1Arc n) := by
  rw [show gamma1Arc n = fun θ : ℝ ↦ 1 + Complex.exp (I * ((2 * Real.pi - θ : ℝ) : ℂ)) / (n : ℂ)
    from funext (gamma1Arc_def n)]; fun_prop
private lemma continuous_gamma1Seg2 (n : ℕ) : Continuous (gamma1Seg2 n) := by
  rw [show gamma1Seg2 n = fun t : ℝ ↦ I / (n : ℂ) + (t : ℂ) from funext (gamma1Seg2_def n)]
  fun_prop
private lemma continuous_gamma2Arc (n : ℕ) : Continuous (gamma2Arc n) := by
  rw [show gamma2Arc n = fun θ : ℝ ↦ (contourR n : ℂ) * Complex.exp (I * (θ : ℂ)) from
    funext (gamma2Arc_def n)]; fun_prop
private lemma continuousOn_comp_seg1 {α : Type*} [TopologicalSpace α] {n : ℕ} {f : ℂ → α}
    (hf : ContinuousOn f (keyholeSet n)) :
    ContinuousOn (fun t ↦ f (gamma1Seg1 n t))
      (uIcc (-(contourR n * Real.cos (contourTheta1 n))) (-1)) :=
  hf.comp (continuous_gamma1Seg1 n).continuousOn fun _ ht ↦ Or.inl <| Or.inl <| Or.inl ⟨_, ht, rfl⟩
private lemma continuousOn_comp_arc1 {α : Type*} [TopologicalSpace α] {n : ℕ} {f : ℂ → α}
    (hf : ContinuousOn f (keyholeSet n)) :
    ContinuousOn (fun θ ↦ f (gamma1Arc n θ)) (uIcc (Real.pi / 2) (3 * Real.pi / 2)) :=
  hf.comp (continuous_gamma1Arc n).continuousOn fun _ hθ ↦ Or.inl <| Or.inl <| Or.inr ⟨_, hθ, rfl⟩
private lemma continuousOn_comp_seg2 {α : Type*} [TopologicalSpace α] {n : ℕ} {f : ℂ → α}
    (hf : ContinuousOn f (keyholeSet n)) :
    ContinuousOn (fun t ↦ f (gamma1Seg2 n t)) (uIcc 1 (contourR n * Real.cos (contourTheta1 n))) :=
  hf.comp (continuous_gamma1Seg2 n).continuousOn fun _ ht ↦ Or.inl <| Or.inr ⟨_, ht, rfl⟩
private lemma continuousOn_comp_arc2 {α : Type*} [TopologicalSpace α] {n : ℕ} {f : ℂ → α}
    (hf : ContinuousOn f (keyholeSet n)) :
    ContinuousOn (fun θ ↦ f (gamma2Arc n θ))
      (uIcc (contourTheta1 n) (2 * Real.pi - contourTheta1 n)) :=
  hf.comp (continuous_gamma2Arc n).continuousOn fun _ hθ ↦ Or.inr ⟨_, hθ, rfl⟩

/-- Subtraction linearity of `keyholeIntegral` for functions continuous on `keyholeSet n`. -/
lemma keyholeIntegral_sub {n : ℕ} {f₁ f₂ : ℂ → ℂ}
    (hf₁ : ContinuousOn f₁ (keyholeSet n)) (hf₂ : ContinuousOn f₂ (keyholeSet n)) :
    keyholeIntegral n (fun u ↦ f₁ u - f₂ u) = keyholeIntegral n f₁ - keyholeIntegral n f₂ := by
  have hw1 : Continuous (fun θ : ℝ ↦ -I * exp (I * ((2 * Real.pi - θ : ℝ) : ℂ)) / (n : ℂ)) := by
    fun_prop
  have hw2 : Continuous (fun θ : ℝ ↦ I * gamma2Arc n θ) :=
    continuous_const.mul (continuous_gamma2Arc n)
  have hsub : ∀ {a b : ℝ} {w g₁ g₂ : ℝ → ℂ}, ContinuousOn w (uIcc a b) →
      ContinuousOn g₁ (uIcc a b) → ContinuousOn g₂ (uIcc a b) →
      ∫ t in a..b, w t * (g₁ t - g₂ t) = (∫ t in a..b, w t * g₁ t) - ∫ t in a..b, w t * g₂ t := by
    intro a b w g₁ g₂ hw h1 h2; simp_rw [mul_sub]
    exact intervalIntegral.integral_sub
      (hw.mul h1).intervalIntegrable (hw.mul h2).intervalIntegrable
  simp only [keyholeIntegral_def, gamma1Integral_def, gamma2Integral_def]
  rw [hsub continuousOn_const (continuousOn_comp_seg1 hf₁) (continuousOn_comp_seg1 hf₂),
    hsub hw1.continuousOn (continuousOn_comp_arc1 hf₁) (continuousOn_comp_arc1 hf₂),
    intervalIntegral.integral_sub (continuousOn_comp_seg2 hf₁).intervalIntegrable
      (continuousOn_comp_seg2 hf₂).intervalIntegrable,
    hsub hw2.continuousOn (continuousOn_comp_arc2 hf₁) (continuousOn_comp_arc2 hf₂)]; ring

/-- Scalar multiplication linearity of `keyholeIntegral`. -/
lemma keyholeIntegral_const_mul (n : ℕ) (c : ℂ) (f : ℂ → ℂ) :
    keyholeIntegral n (fun u ↦ c * f u) = c * keyholeIntegral n f := by
  simp only [keyholeIntegral_def, gamma1Integral_def, gamma2Integral_def]
  simp_rw [mul_left_comm _ c, intervalIntegral.integral_const_mul]; ring

/-- Triangle inequality: `‖keyholeIntegral n f‖ ≤ keyholeArcIntegral n (fun u ↦ ‖f u‖)`. -/
lemma norm_keyholeIntegral_le_keyholeArcIntegral {n : ℕ} (hn : 2 ≤ n) (f : ℂ → ℂ) :
    ‖keyholeIntegral n f‖ ≤ keyholeArcIntegral n (fun u ↦ ‖f u‖) := by
  have ha := one_lt_contourR_mul_cos_contourTheta1 hn; have hθpi := contourTheta1_lt_pi_div_two hn
  have hR0 : 0 ≤ contourR n := (lt_trans zero_lt_one (one_lt_contourR (by omega))).le
  rw [keyholeIntegral_def, keyholeArcIntegral_def, gamma1Integral_def, gamma1ArcIntegral_def,
    gamma2Integral_def, gamma2ArcIntegral_def]
  refine le_trans (norm_add_le _ _) (add_le_add (le_trans (norm_add_le _ _)
    (add_le_add (le_trans (norm_add_le _ _) (add_le_add ?_ ?_)) ?_)) ?_)
  · exact le_trans (intervalIntegral.norm_integral_le_integral_norm (by linarith))
      (intervalIntegral.integral_congr fun _ _ ↦ by simp).le
  · refine le_trans (intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos]))
      (intervalIntegral.integral_congr fun θ _ ↦ ?_).le
    rw [norm_mul, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, mul_comm I,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_natCast]
  · exact intervalIntegral.norm_integral_le_integral_norm ha.le
  · refine le_trans (intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos]))
      (intervalIntegral.integral_congr fun θ _ ↦ ?_).le
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, gamma2Arc_def, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hR0, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Pointwise monotonicity of `keyholeArcIntegral`. -/
lemma keyholeArcIntegral_mono {n : ℕ} (hn : 2 ≤ n) {g₁ g₂ : ℂ → ℝ}
    (hg₁ : ContinuousOn g₁ (keyholeSet n)) (hg₂ : ContinuousOn g₂ (keyholeSet n))
    (hle : ∀ u ∈ keyholeSet n, g₁ u ≤ g₂ u) :
    keyholeArcIntegral n g₁ ≤ keyholeArcIntegral n g₂ := by
  have ha := one_lt_contourR_mul_cos_contourTheta1 hn; have hθpi := contourTheta1_lt_pi_div_two hn
  have hR0 : 0 ≤ contourR n := (lt_trans zero_lt_one (one_lt_contourR (by omega))).le
  simp only [keyholeArcIntegral_def, gamma1ArcIntegral_def, gamma2ArcIntegral_def]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · exact intervalIntegral.integral_mono_on (by linarith)
      (continuousOn_comp_seg1 hg₁).intervalIntegrable
      (continuousOn_comp_seg1 hg₂).intervalIntegrable fun t ht ↦
        hle _ (Or.inl <| Or.inl <| Or.inl ⟨t, by rwa [uIcc_of_le (by linarith)], rfl⟩)
  · exact intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (continuousOn_const.mul (continuousOn_comp_arc1 hg₁)).intervalIntegrable
      (continuousOn_const.mul (continuousOn_comp_arc1 hg₂)).intervalIntegrable fun θ hθ ↦
        mul_le_mul_of_nonneg_left (hle _ (Or.inl <| Or.inl <| Or.inr ⟨θ, by
          rwa [uIcc_of_le (by linarith [Real.pi_pos])], rfl⟩)) (by positivity)
  · exact intervalIntegral.integral_mono_on ha.le (continuousOn_comp_seg2 hg₁).intervalIntegrable
      (continuousOn_comp_seg2 hg₂).intervalIntegrable fun t ht ↦
        hle _ (Or.inl <| Or.inr ⟨t, by rwa [uIcc_of_le ha.le], rfl⟩)
  · exact intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (continuousOn_const.mul (continuousOn_comp_arc2 hg₁)).intervalIntegrable
      (continuousOn_const.mul (continuousOn_comp_arc2 hg₂)).intervalIntegrable fun θ hθ ↦
        mul_le_mul_of_nonneg_left (hle _ (Or.inr ⟨θ, by
          rwa [uIcc_of_le (by linarith [Real.pi_pos])], rfl⟩)) hR0

/-! ### Keyhole Cauchy integral formula -/

private noncomputable def keyholePiece1 (n : ℕ) (t : ℝ) : ℂ :=
  gamma1Seg1 n ((contourR n * Real.cos (contourTheta1 n) - 1) * t -
    contourR n * Real.cos (contourTheta1 n))
private noncomputable def keyholePiece2 (n : ℕ) (t : ℝ) : ℂ :=
  gamma1Arc n (Real.pi * t - Real.pi / 2)
private noncomputable def keyholePiece3 (n : ℕ) (t : ℝ) : ℂ :=
  gamma1Seg2 n ((contourR n * Real.cos (contourTheta1 n) - 1) * (t - 2) + 1)
private noncomputable def keyholePiece4 (n : ℕ) (t : ℝ) : ℂ :=
  gamma2Arc n ((2 * Real.pi - 2 * contourTheta1 n) * (t - 3) + contourTheta1 n)
private noncomputable def keyholeCurve (n : ℕ) (t : ℝ) : ℂ :=
  if t ≤ 1 then keyholePiece1 n t else if t ≤ 2 then keyholePiece2 n t
  else if t ≤ 3 then keyholePiece3 n t else keyholePiece4 n t

private lemma keyhole_join1 (n : ℕ) : gamma1Seg1 n (-1) = gamma1Arc n (Real.pi / 2) := by
  rw [gamma1Seg1_def, gamma1Arc_def]
  have hexp : Complex.exp (I * ((2 * Real.pi - Real.pi / 2 : ℝ) : ℂ)) = -I := by
    apply Complex.ext
    · rw [exp_I_mul_ofReal_re, Real.cos_two_pi_sub, Real.cos_pi_div_two]; simp
    · rw [exp_I_mul_ofReal_im, Real.sin_two_pi_sub, Real.sin_pi_div_two]; simp
  rw [hexp]; push_cast; ring
private lemma keyhole_join2 (n : ℕ) : gamma1Arc n (3 * Real.pi / 2) = gamma1Seg2 n 1 := by
  rw [gamma1Arc_def, gamma1Seg2_def]
  have hexp : Complex.exp (I * ((2 * Real.pi - 3 * Real.pi / 2 : ℝ) : ℂ)) = I := by
    rw [show (2 * Real.pi - 3 * Real.pi / 2 : ℝ) = Real.pi / 2 by ring]
    apply Complex.ext
    · rw [exp_I_mul_ofReal_re, Real.cos_pi_div_two]; simp
    · rw [exp_I_mul_ofReal_im, Real.sin_pi_div_two]; simp
  rw [hexp]; push_cast; ring
private lemma keyhole_join3 {n : ℕ} (hn : 2 ≤ n) :
    gamma1Seg2 n (contourR n * Real.cos (contourTheta1 n)) = gamma2Arc n (contourTheta1 n) := by
  rw [gamma1Seg2_def, gamma2Arc_def, ← Complex.ofReal_natCast]; apply Complex.ext
  · simp only [Complex.add_re, Complex.div_ofReal_re, Complex.I_re, zero_div, zero_add,
      Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, exp_I_mul_ofReal_re]
  · simp only [Complex.add_im, Complex.div_ofReal_im, Complex.I_im, Complex.ofReal_im, add_zero,
      Complex.mul_im, Complex.ofReal_re, zero_mul, exp_I_mul_ofReal_im,
      contourR_mul_sin_contourTheta1 hn]
private lemma keyhole_join4 {n : ℕ} (hn : 2 ≤ n) :
    gamma2Arc n (2 * Real.pi - contourTheta1 n) =
      gamma1Seg1 n (-(contourR n * Real.cos (contourTheta1 n))) := by
  rw [gamma2Arc_def, gamma1Seg1_def, ← Complex.ofReal_natCast]; apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      exp_I_mul_ofReal_re, Real.cos_two_pi_sub, Complex.sub_re, Complex.neg_re,
      Complex.div_ofReal_re, Complex.I_re, zero_div, neg_zero, zero_sub, neg_neg]
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      exp_I_mul_ofReal_im, Real.sin_two_pi_sub, Complex.sub_im, Complex.neg_im,
      Complex.div_ofReal_im, Complex.I_im, sub_zero, mul_neg, contourR_mul_sin_contourTheta1 hn]
private lemma keyholeCurve_closed {n : ℕ} (hn : 2 ≤ n) :
    keyholeCurve n 0 = keyholeCurve n 4 := by
  have h0 : keyholeCurve n 0 = gamma1Seg1 n (-(contourR n * Real.cos (contourTheta1 n))) := by
    simp [keyholeCurve, keyholePiece1]
  have h4 : keyholeCurve n 4 = gamma2Arc n (2 * Real.pi - contourTheta1 n) := by
    unfold keyholeCurve keyholePiece4; norm_num; congr 1; ring
  rw [h0, h4, keyhole_join4 hn]

private lemma isPiecewiseC1On_keyholeCurve {n : ℕ} (hn : 2 ≤ n) :
    TauCeti.IsPiecewiseC1On (keyholeCurve n) 0 4 := by
  have hof : ContDiff ℝ 1 (fun t : ℝ ↦ (t : ℂ)) := Complex.ofRealCLM.contDiff
  have hp1 : TauCeti.IsPiecewiseC1On (keyholePiece1 n) 0 1 := TauCeti.IsPiecewiseC1On.of_contDiffOn
    (by rw [show keyholePiece1 n = fun t : ℝ ↦ -(I / (n : ℂ)) -
      (((contourR n * Real.cos (contourTheta1 n) - 1) * t -
        contourR n * Real.cos (contourTheta1 n) : ℝ) : ℂ) from funext fun _ ↦ gamma1Seg1_def n _]
        exact (contDiff_const.sub (hof.comp
          ((contDiff_const.mul contDiff_id).sub contDiff_const))).contDiffOn)
  have hp2 : TauCeti.IsPiecewiseC1On (keyholePiece2 n) 1 2 := TauCeti.IsPiecewiseC1On.of_contDiffOn
    (by rw [show keyholePiece2 n = fun t : ℝ ↦ 1 + Complex.exp (I *
      ((2 * Real.pi - (Real.pi * t - Real.pi / 2) : ℝ) : ℂ)) / (n : ℂ) from
      funext fun _ ↦ gamma1Arc_def n _]
        exact (contDiff_const.add (((contDiff_const.mul (hof.comp (contDiff_const.sub
          ((contDiff_const.mul contDiff_id).sub contDiff_const)))).cexp).div_const _)).contDiffOn)
  have hp3 : TauCeti.IsPiecewiseC1On (keyholePiece3 n) 2 3 := TauCeti.IsPiecewiseC1On.of_contDiffOn
    (by rw [show keyholePiece3 n = fun t : ℝ ↦ I / (n : ℂ) +
      (((contourR n * Real.cos (contourTheta1 n) - 1) * (t - 2) + 1 : ℝ) : ℂ) from
      funext fun _ ↦ gamma1Seg2_def n _]
        exact (contDiff_const.add (hof.comp
          ((contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const))).contDiffOn)
  have hp4 : TauCeti.IsPiecewiseC1On (keyholePiece4 n) 3 4 := TauCeti.IsPiecewiseC1On.of_contDiffOn
    (by rw [show keyholePiece4 n = fun t : ℝ ↦ (contourR n : ℂ) * Complex.exp (I *
      (((2 * Real.pi - 2 * contourTheta1 n) * (t - 3) + contourTheta1 n : ℝ) : ℂ)) from
      funext fun _ ↦ gamma2Arc_def n _]
        exact (contDiff_const.mul ((contDiff_const.mul (hof.comp
          ((contDiff_const.mul (contDiff_id.sub contDiff_const)).add
            contDiff_const))).cexp)).contDiffOn)
  have h34 := hp3.if_le hp4 (by norm_num) (by norm_num)
    (by simp only [keyholePiece3, keyholePiece4]; norm_num; exact keyhole_join3 hn)
  have h24 := hp2.if_le h34 (by norm_num) (by norm_num) (by
    simp only [show (2 : ℝ) ≤ 3 by norm_num, ↓reduceIte, keyholePiece2, keyholePiece3]
    rw [show Real.pi * 2 - Real.pi / 2 = 3 * Real.pi / 2 by ring, sub_self, mul_zero, zero_add]
    exact keyhole_join2 n)
  exact hp1.if_le h24 (by norm_num) (by norm_num) (by
    simp only [show (1 : ℝ) ≤ 2 by norm_num, ↓reduceIte, keyholePiece1, keyholePiece2]
    rw [show (contourR n * Real.cos (contourTheta1 n) - 1) * 1 -
        contourR n * Real.cos (contourTheta1 n) = -1 by ring,
      show Real.pi * 1 - Real.pi / 2 = Real.pi / 2 by ring]; exact keyhole_join1 n)
private lemma keyholeCurve_mem_keyholeSet {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : t ∈ uIcc (0 : ℝ) 4) :
    keyholeCurve n t ∈ keyholeSet n := by
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)] at ht
  have ha := one_lt_contourR_mul_cos_contourTheta1 hn; have hθpi := contourTheta1_lt_pi_div_two hn
  unfold keyholeCurve
  by_cases h1 : t ≤ 1
  · simp only [h1, ↓reduceIte]; refine Or.inl <| Or.inl <| Or.inl ⟨_, ?_, rfl⟩
    rw [uIcc_of_le (by linarith)]; constructor <;> nlinarith [ht.1]
  · simp only [h1, ↓reduceIte]; by_cases h2 : t ≤ 2
    · simp only [h2, ↓reduceIte]; refine Or.inl <| Or.inl <| Or.inr ⟨_, ?_, rfl⟩
      rw [uIcc_of_le (by linarith [Real.pi_pos])]; constructor <;> nlinarith [Real.pi_pos]
    · simp only [h2, ↓reduceIte]; by_cases h3 : t ≤ 3
      · simp only [h3, ↓reduceIte]; refine Or.inl <| Or.inr ⟨_, ?_, rfl⟩
        rw [uIcc_of_le ha.le]; constructor <;> nlinarith
      · simp only [h3, ↓reduceIte]; refine Or.inr ⟨_, ?_, rfl⟩
        rw [uIcc_of_le (by linarith [Real.pi_pos])]; constructor <;> nlinarith [ht.2, Real.pi_pos]
private lemma piece_integral_eq {γ φ φ' : ℝ → ℂ} {f : ℂ → ℂ} {k c d : ℝ} (hc : c ≠ 0)
    (heq : ∀ t ∈ Ioo k (k + 1), γ =ᶠ[𝓝 t] fun s ↦ φ (c * s + d))
    (hd : ∀ t ∈ Ioo k (k + 1), HasDerivAt (fun s : ℝ ↦ φ (c * s + d))
      ((c : ℂ) * φ' (c * t + d)) t) :
    ∫ t in k..(k + 1), deriv γ t • f (γ t) =
      ∫ u in (c * k + d)..(c * (k + 1) + d), φ' u * f (φ u) := by
  have hcongr : ∫ t in k..(k + 1), deriv γ t • f (γ t) =
      ∫ t in k..(k + 1), (c : ℂ) * (φ' (c * t + d) * f (φ (c * t + d))) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (by simp : volume {t : ℝ | ¬t ≠ k + 1} = 0)] with t htk ht
    rw [uIoc_of_le (by linarith : k ≤ k + 1)] at ht
    have htoo : t ∈ Ioo k (k + 1) := ⟨ht.1, lt_of_le_of_ne ht.2 htk⟩
    rw [(heq t htoo).deriv_eq, (heq t htoo).eq_of_nhds, smul_eq_mul, (hd t htoo).deriv, mul_assoc]
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_add (f := fun u ↦ φ' u * f (φ u)) hc,
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hc,
    Complex.ofReal_one, one_mul]
private lemma hasDerivAt_gamma1Seg1 (n : ℕ) (t : ℝ) : HasDerivAt (gamma1Seg1 n) (-1 : ℂ) t := by
  rw [show gamma1Seg1 n = fun s : ℝ ↦ -(I / (n : ℂ)) - (s : ℂ) from funext (gamma1Seg1_def n)]
  have h : HasDerivAt (fun s : ℝ ↦ -(I / (n : ℂ)) - (s : ℂ)) (0 - 1) t :=
    (hasDerivAt_const t (-(I / (n : ℂ)))).sub (hasDerivAt_id t).ofReal_comp
  simpa using h
private lemma hasDerivAt_gamma1Arc (n : ℕ) (θ : ℝ) :
    HasDerivAt (gamma1Arc n) (-I * Complex.exp (I * ((2 * Real.pi - θ : ℝ) : ℂ)) / (n : ℂ)) θ := by
  rw [show gamma1Arc n = fun s : ℝ ↦ 1 + Complex.exp (I * ((2 * Real.pi - s : ℝ) : ℂ)) / (n : ℂ)
    from funext (gamma1Arc_def n)]
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi - s) (-1 : ℝ) θ := by
    have h : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi - s) (0 - 1) θ :=
      (hasDerivAt_const θ (2 * Real.pi)).sub (hasDerivAt_id θ)
    simpa using h
  have hdiv : HasDerivAt (fun s : ℝ ↦ 1 + Complex.exp (I * ((2 * Real.pi - s : ℝ) : ℂ)) / (n : ℂ))
      (0 + Complex.exp (I * ((2 * Real.pi - θ : ℝ) : ℂ)) * (I * ((-1 : ℝ) : ℂ)) / (n : ℂ)) θ :=
    (hasDerivAt_const θ (1 : ℂ)).add (((hlin.ofReal_comp.const_mul I).cexp).div_const (n : ℂ))
  exact hdiv.congr_deriv (by push_cast; ring)
private lemma hasDerivAt_gamma1Seg2 (n : ℕ) (t : ℝ) : HasDerivAt (gamma1Seg2 n) (1 : ℂ) t := by
  rw [show gamma1Seg2 n = fun s : ℝ ↦ I / (n : ℂ) + (s : ℂ) from funext (gamma1Seg2_def n)]
  have h : HasDerivAt (fun s : ℝ ↦ I / (n : ℂ) + (s : ℂ)) (0 + 1) t :=
    (hasDerivAt_const t (I / (n : ℂ))).add (hasDerivAt_id t).ofReal_comp
  simpa using h
private lemma hasDerivAt_gamma2Arc (n : ℕ) (θ : ℝ) :
    HasDerivAt (gamma2Arc n) (I * gamma2Arc n θ) θ := by
  rw [show gamma2Arc n = fun s : ℝ ↦ (contourR n : ℂ) * Complex.exp (I * (s : ℂ)) from
    funext (gamma2Arc_def n)]
  have h : HasDerivAt (fun s : ℝ ↦ (contourR n : ℂ) * Complex.exp (I * (s : ℂ)))
      ((contourR n : ℂ) * (Complex.exp (I * (θ : ℂ)) * (I * 1))) θ :=
    (((hasDerivAt_id θ).ofReal_comp.const_mul I).cexp).const_mul (contourR n : ℂ)
  exact h.congr_deriv (by dsimp only; ring)
private lemma hasDerivAt_comp_affine {φ : ℝ → ℂ} {φ' : ℂ} {c d t : ℝ}
    (hd : HasDerivAt φ φ' (c * t + d)) :
    HasDerivAt (fun s : ℝ ↦ φ (c * s + d)) ((c : ℂ) * φ') t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ c * s + d) c t := by
    have h : HasDerivAt (fun s : ℝ ↦ c * s + d) (c * 1 + 0) t :=
      ((hasDerivAt_id t).const_mul c).add (hasDerivAt_const t d)
    simpa using h
  simpa only [Function.comp_def, Complex.real_smul] using hd.scomp t hlin

private lemma intervalIntegral_keyholeCurve_eq_keyholeIntegral {n : ℕ} (hn : 2 ≤ n) {f : ℂ → ℂ}
    (hf : ContinuousOn f (keyholeSet n)) :
    ∫ t in (0 : ℝ)..4, deriv (keyholeCurve n) t • f (keyholeCurve n t) = keyholeIntegral n f := by
  have ha := one_lt_contourR_mul_cos_contourTheta1 hn; have hθpi := contourTheta1_lt_pi_div_two hn
  have hγ := isPiecewiseC1On_keyholeCurve hn
  have hint : ∀ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 4 →
      IntervalIntegrable (fun t ↦ deriv (keyholeCurve n) t • f (keyholeCurve n t)) volume a b := by
    intro a b ⟨ha0, hab, hb4⟩
    have hsub : uIcc a b ⊆ uIcc (0 : ℝ) 4 := by
      rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)]; exact Icc_subset_Icc ha0 hb4
    exact ((hγ.mono hsub).intervalIntegrable_deriv).mul_continuousOn
      (hf.comp (hγ.continuousOn.mono hsub) fun t ht ↦ keyholeCurve_mem_keyholeSet hn (hsub ht))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 3 (by norm_num))
        (hint 3 4 (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals (hint 0 2 (by norm_num))
        (hint 2 3 (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals (hint 0 1 (by norm_num))
        (hint 1 2 (by norm_num)),
    keyholeIntegral_def, gamma1Integral_def, gamma2Integral_def]
  set a := contourR n * Real.cos (contourTheta1 n); set θ₁ := contourTheta1 n
  set L := 2 * Real.pi - 2 * θ₁
  have hI1 := piece_integral_eq (γ := keyholeCurve n) (φ := gamma1Seg1 n) (φ' := fun _ ↦ -1)
    (f := f) (k := 0) (c := a - 1) (d := -a) (by linarith) (fun t ht ↦ by
      filter_upwards [Iio_mem_nhds ht.2] with s hs
      simp only [keyholeCurve, keyholePiece1, show s ≤ 1 by linarith [mem_Iio.mp hs], ↓reduceIte]
      congr 1) (fun _ _ ↦ hasDerivAt_comp_affine (hasDerivAt_gamma1Seg1 n _))
  rw [show (0 : ℝ) + 1 = 1 by norm_num, show (a - 1) * 0 + -a = -a by ring,
    show (a - 1) * 1 + -a = -1 by ring] at hI1
  have hI2 := piece_integral_eq (γ := keyholeCurve n) (φ := gamma1Arc n)
    (φ' := fun θ ↦ -I * Complex.exp (I * ((2 * Real.pi - θ : ℝ) : ℂ)) / (n : ℂ))
    (f := f) (k := 1) (c := Real.pi) (d := -(Real.pi / 2)) Real.pi_pos.ne' (fun t ht ↦ by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      simp only [keyholeCurve, keyholePiece2, not_le.mpr hs.1,
        show s ≤ 2 by linarith [hs.2], ↓reduceIte]; congr 1)
    (fun _ _ ↦ hasDerivAt_comp_affine (hasDerivAt_gamma1Arc n _))
  rw [show (1 : ℝ) + 1 = 2 by norm_num, show Real.pi * 1 + -(Real.pi / 2) = Real.pi / 2 by ring,
    show Real.pi * 2 + -(Real.pi / 2) = 3 * Real.pi / 2 by ring] at hI2
  have hI3 := piece_integral_eq (γ := keyholeCurve n) (φ := gamma1Seg2 n) (φ' := fun _ ↦ 1)
    (f := f) (k := 2) (c := a - 1) (d := 1 - 2 * (a - 1)) (by linarith) (fun t ht ↦ by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      simp only [keyholeCurve, keyholePiece3, show ¬(s ≤ 1) by linarith [hs.1],
        show ¬(s ≤ 2) by linarith [hs.1], show s ≤ 3 by linarith [hs.2], ↓reduceIte]
      congr 1; ring) (fun _ _ ↦ hasDerivAt_comp_affine (hasDerivAt_gamma1Seg2 n _))
  rw [show (2 : ℝ) + 1 = 3 by norm_num, show (a - 1) * 2 + (1 - 2 * (a - 1)) = 1 by ring,
    show (a - 1) * 3 + (1 - 2 * (a - 1)) = a by ring] at hI3
  simp only [one_mul] at hI3
  have hI4 := piece_integral_eq (γ := keyholeCurve n) (φ := gamma2Arc n)
    (φ' := fun θ ↦ I * gamma2Arc n θ) (f := f) (k := 3) (c := L) (d := θ₁ - 3 * L)
    (by linarith [Real.pi_pos]) (fun t ht ↦ by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      simp only [keyholeCurve, keyholePiece4, show ¬(s ≤ 1) by linarith [hs.1],
        show ¬(s ≤ 2) by linarith [hs.1], show ¬(s ≤ 3) by linarith [hs.1], ↓reduceIte]
      congr 1; ring) (fun _ _ ↦ hasDerivAt_comp_affine (hasDerivAt_gamma2Arc n _))
  rw [show (3 : ℝ) + 1 = 4 by norm_num, show L * 3 + (θ₁ - 3 * L) = θ₁ by ring,
    show L * 4 + (θ₁ - 3 * L) = 2 * Real.pi - θ₁ by simp only [L]; ring] at hI4
  rw [hI1, hI2, hI3, hI4]
private lemma integral_log_deriv_piece {γ γ' : ℝ → ℂ} {a b : ℝ} (hcont : ContinuousOn γ' (uIcc a b))
    (hγ_cont : ContinuousOn γ (uIcc a b)) (hd : ∀ t ∈ uIcc a b, HasDerivAt γ (γ' t) t)
    (hre : ∀ t ∈ uIcc a b, 0 < (γ t).re) :
    ∫ t in a..b, γ' t * (1 / γ t) = Complex.log (γ b) - Complex.log (γ a) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ Complex.log (γ t))
    (fun t ht ↦ ((Complex.hasDerivAt_log (Or.inl (hre t ht))).complexToReal_fderiv.comp_hasDerivAt
      t (hd t ht)).congr_deriv (by
        simp only [smul_apply, one_apply_eq_self, smul_eq_mul, one_div, mul_comm]))
    ((hcont.mul (continuousOn_const.div hγ_cont fun t ht h0 ↦ by
      have := hre t ht; rw [h0, Complex.zero_re] at this; linarith)).intervalIntegrable)
private lemma keyholeIntegral_inv {n : ℕ} (hn : 2 ≤ n) :
    keyholeIntegral n (fun u ↦ 1 / u) = 2 * Real.pi * I := by
  have ha := one_lt_contourR_mul_cos_contourTheta1 hn
  have hθ0 := contourTheta1_pos hn; have hθpi := contourTheta1_lt_pi_div_two hn
  have hR := one_lt_contourR (by omega : 1 ≤ n)
  set a := contourR n * Real.cos (contourTheta1 n)
  rw [keyholeIntegral_def, gamma1Integral_def, gamma2Integral_def]
  have h1 := integral_log_deriv_piece (γ := gamma1Seg1 n) (γ' := fun _ ↦ -1) continuousOn_const
    (continuous_gamma1Seg1 n).continuousOn (fun t _ ↦ hasDerivAt_gamma1Seg1 n t)
    (fun t ht ↦ (gamma1Seg1_bounds hn (by rwa [uIcc_of_le (show -a ≤ -1 by linarith)] at ht)).2.1)
  have h2 := integral_log_deriv_piece (γ := gamma1Arc n)
    (γ' := fun θ ↦ -I * Complex.exp (I * ((2 * Real.pi - θ : ℝ) : ℂ)) / (n : ℂ))
    (by fun_prop : Continuous _).continuousOn (continuous_gamma1Arc n).continuousOn
    (fun θ _ ↦ hasDerivAt_gamma1Arc n θ) (fun θ hθ ↦ (gamma1Arc_bounds hn (by
      rwa [uIcc_of_le (show Real.pi / 2 ≤ 3 * Real.pi / 2 by linarith [Real.pi_pos])] at hθ)).2.1)
  have h3 : ∫ t in (1 : ℝ)..a, 1 / gamma1Seg2 n t =
      Complex.log (gamma1Seg2 n a) - Complex.log (gamma1Seg2 n 1) := by
    simpa using integral_log_deriv_piece (γ := gamma1Seg2 n) (γ' := fun _ ↦ 1) continuousOn_const
      (continuous_gamma1Seg2 n).continuousOn (fun t _ ↦ hasDerivAt_gamma1Seg2 n t)
      (fun t ht ↦ (gamma1Seg2_bounds hn (by rwa [uIcc_of_le ha.le] at ht)).2.1)
  have h4 : ∫ θ in contourTheta1 n..(2 * Real.pi - contourTheta1 n),
        (I * gamma2Arc n θ) * (1 / gamma2Arc n θ) =
      ((2 * Real.pi - 2 * contourTheta1 n : ℝ) : ℂ) * I := by
    rw [intervalIntegral.integral_congr fun θ hθ ↦ by
          have hne := (gamma2Arc_bounds hn (by
            rwa [uIcc_of_le (by linarith [Real.pi_pos])] at hθ)).2.1
          field_simp [hne],
      intervalIntegral.integral_const, Complex.real_smul]; congr 1; push_cast; ring
  have hlog_pos : Complex.log (gamma1Seg2 n a) =
      (Real.log (contourR n) : ℂ) + (contourTheta1 n : ℂ) * I := by
    rw [keyhole_join3 hn, gamma2Arc_def, ← Real.exp_log (by linarith : 0 < contourR n),
      Complex.ofReal_exp, mul_comm I, ← Complex.exp_add, Complex.log_exp] <;>
      simp <;> linarith [Real.pi_pos]
  have hlog_neg : Complex.log (gamma1Seg1 n (-a)) =
      (Real.log (contourR n) : ℂ) - (contourTheta1 n : ℂ) * I := by
    rw [← keyhole_join4 hn, gamma2Arc_def, ← Real.exp_log (by linarith : 0 < contourR n),
      Complex.ofReal_exp, show Complex.exp (I * ((2 * Real.pi - contourTheta1 n : ℝ) : ℂ)) =
        Complex.exp (((-contourTheta1 n : ℝ) : ℂ) * I) by
        rw [show I * ((2 * Real.pi - contourTheta1 n : ℝ) : ℂ) =
          ((-contourTheta1 n : ℝ) : ℂ) * I + 2 * Real.pi * I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one], ← Complex.exp_add, Complex.log_exp]
    · rw [Real.log_exp]; push_cast; ring
    · simp; linarith [Real.pi_pos]
    · simp; linarith [Real.pi_pos]
  rw [h1, h2, h3, h4, keyhole_join1 n, keyhole_join2 n, hlog_pos, hlog_neg]; push_cast; ring
private lemma windingNumber_keyholeCurve_zero {n : ℕ} (hn : 2 ≤ n) :
    TauCeti.Contour.windingNumber (keyholeCurve n) 0 4 0 = 1 := by
  have hγ := isPiecewiseC1On_keyholeCurve hn
  have havoid : ∀ t ∈ uIcc (0 : ℝ) 4, keyholeCurve n t ≠ 0 := fun t ht ↦
    (keyholeSet_bounds hn (keyholeCurve_mem_keyholeSet hn ht)).2.1
  have hcont : ContinuousOn (fun u : ℂ ↦ 1 / u) (keyholeSet n) :=
    continuousOn_const.div continuousOn_id fun u hu ↦ (keyholeSet_bounds hn hu).2.1
  rw [TauCeti.Contour.windingNumber_eq_integral_of_avoidance hγ.continuousOn havoid
      (TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hγ.continuousOn havoid
        hγ.intervalIntegrable_deriv),
    intervalIntegral.integral_congr (g := fun t ↦ deriv (keyholeCurve n) t • (1 / keyholeCurve n t))
      fun t _ ↦ by dsimp only; rw [sub_zero, smul_eq_mul, one_div, mul_comm],
    intervalIntegral_keyholeCurve_eq_keyholeIntegral hn hcont, keyholeIntegral_inv hn]
  exact inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])

/-- **Keyhole Cauchy integral formula**: for $n \ge 2$, $R < R_0$, and $g$ holomorphic on
`slitBall R₀`,
$$\frac{1}{2\pi i} \int_\gamma \frac{g(u)}{u^{n+1}}\, du = \frac{g^{(n)}(0)}{n!}.$$ -/
theorem keyholeIntegral_div_pow_eq_iteratedDeriv {n : ℕ} (hn : 2 ≤ n) {R₀ : ℝ}
    (hR₀ : contourR n < R₀) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (slitBall R₀)) :
    (1 / (2 * Real.pi * Complex.I)) * keyholeIntegral n (fun u ↦ g u / u ^ (n + 1)) =
      iteratedDeriv n g 0 / (n.factorial : ℂ) := by
  have hR₀_pos : 0 < R₀ := lt_trans (lt_trans zero_lt_one (one_lt_contourR (by omega))) hR₀
  have hcif := TauCeti.Contour.cauchyIntegralFormula_iteratedDeriv_starConvex (z := 0)
    (starConvex_slitBall hR₀_pos) (isOpen_slitBall R₀) hg (isPiecewiseC1On_keyholeCurve hn)
    (fun t ht ↦ keyholeSet_subset_slitBall hn hR₀ (keyholeCurve_mem_keyholeSet hn ht))
    (keyholeCurve_closed hn)
    (fun t ht ↦ (keyholeSet_bounds hn (keyholeCurve_mem_keyholeSet hn ht)).2.1) n
  simp only [sub_zero, windingNumber_keyholeCurve_zero hn, mul_one] at hcif
  have hcont : ContinuousOn (fun u : ℂ ↦ g u / u ^ (n + 1)) (keyholeSet n) :=
    (hg.continuousOn.mono (keyholeSet_subset_slitBall hn hR₀)).div (continuousOn_id.pow (n + 1))
      fun u hu ↦ pow_ne_zero _ (keyholeSet_bounds hn hu).2.1
  rw [← intervalIntegral_keyholeCurve_eq_keyholeIntegral hn hcont, hcif]
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  field_simp [hpi]

/-! ### Auxiliary elementary estimates for Proposition 2.9 -/

private lemma absorb_exp_rpow {M A B : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ r : ℝ, 0 ≤ r →
      M * Real.exp (A * r) * (r + 1) ^ (B * (r + 1)) ≤ C * (r + 1) ^ (C * r) := by
  let C : ℝ := max 1 (max (M * Real.exp A * (2 : ℝ) ^ (2 * B)) (A / Real.log 2 + 2 * B))
  have hC0 : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
  have hC1 : M * Real.exp A * (2 : ℝ) ^ (2 * B) ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC2 : A / Real.log 2 + 2 * B ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun r hr ↦ ?_⟩
  have hr1 : 1 ≤ r + 1 := by linarith
  by_cases hr_le : r ≤ 1
  · have hexp : Real.exp (A * r) ≤ Real.exp A := Real.exp_le_exp.mpr (by nlinarith)
    have hrpow : (r + 1) ^ (B * (r + 1)) ≤ (2 : ℝ) ^ (2 * B) :=
      le_trans (Real.rpow_le_rpow (by linarith) (by linarith) (by positivity))
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith))
    have hge1 : 1 ≤ (r + 1) ^ (C * r) := Real.one_le_rpow hr1 (by positivity)
    exact le_trans (by gcongr : M * Real.exp (A * r) * (r + 1) ^ (B * (r + 1)) ≤
      M * Real.exp A * (2 : ℝ) ^ (2 * B)) (by nlinarith)
  · have : 1 ≤ r := le_of_not_ge hr_le; have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_ge : Real.log 2 ≤ Real.log (r + 1) := Real.log_le_log (by norm_num) (by linarith)
    have hexp : Real.exp (A * r) ≤ (r + 1) ^ ((A / Real.log 2) * r) := by
      rw [Real.rpow_def_of_pos (by linarith)]; refine Real.exp_le_exp.mpr ?_
      have h1 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hA hlog2 hlog_ge)
        (lt_of_lt_of_le hlog2 hlog_ge).le
      rw [div_mul_cancel₀ _ (lt_of_lt_of_le hlog2 hlog_ge).ne'] at h1; nlinarith
    have hrpow : (r + 1) ^ (B * (r + 1)) ≤ (r + 1) ^ (2 * B * r) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by nlinarith)
    have hM_le : M ≤ C := le_trans (le_mul_of_one_le_right hM (Real.one_le_exp hA))
      (le_trans (le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow (by norm_num) (by positivity))) hC1)
    calc M * Real.exp (A * r) * (r + 1) ^ (B * (r + 1)) ≤
          C * (r + 1) ^ ((A / Real.log 2) * r) * (r + 1) ^ (2 * B * r) := by gcongr
      _ = C * (r + 1) ^ ((A / Real.log 2 + 2 * B) * r) := by
        rw [mul_assoc, ← Real.rpow_add (by linarith)]; congr 2; ring
      _ ≤ C * (r + 1) ^ (C * r) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 (by nlinarith)) hC0
private lemma exp_half_le_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (x / 2) ≤ 1 + x := by
  have hden : 0 < 1 - x / 2 := by linarith
  have hexp : 1 - x / 2 ≤ (Real.exp (x / 2))⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(x / 2))]
  exact le_trans ((le_inv_comm₀ hden (Real.exp_pos _)).mp hexp)
    (by rw [inv_eq_one_div, div_le_iff₀ hden]; nlinarith)
private lemma integral_pow_mul_exp_neg_le_factorial (m : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∫ x in (0 : ℝ)..B, x ^ m * Real.exp (-x) ≤ (m.factorial : ℝ) := by
  have hce : Continuous (fun t : ℝ ↦ Real.exp (-t)) := Real.continuous_exp.comp continuous_neg
  have he : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := fun x ↦
    (((hasDerivAt_id (x : ℝ)).neg).exp).congr_deriv (by simp)
  induction m with
  | zero =>
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := B)
      (f := fun t : ℝ ↦ -Real.exp (-t)) (f' := fun t : ℝ ↦ (1 : ℝ) * Real.exp (-t))
      (fun x _ ↦ (he x).neg.congr_deriv (by ring))
      ((continuous_const.mul hce).intervalIntegrable 0 B)
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one]
    rw [hftc, neg_zero, Real.exp_zero]; linarith [Real.exp_pos (-B)]
  | succ k ih =>
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ x ^ (k + 1) * Real.exp (-x)) volume 0 B :=
      ((continuous_pow _).mul hce).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ ((k + 1 : ℕ) : ℝ) * (x ^ k * Real.exp (-x)))
        volume 0 B := (continuous_const.mul ((continuous_pow _).mul hce)).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := B)
      (f := fun t : ℝ ↦ -(t ^ (k + 1) * Real.exp (-t)))
      (f' := fun x : ℝ ↦ x ^ (k + 1) * Real.exp (-x) - ((k + 1 : ℕ) : ℝ) * (x ^ k * Real.exp (-x)))
      (fun x _ ↦ (((by simpa using hasDerivAt_pow (k + 1) (x : ℝ) :
        HasDerivAt (fun t : ℝ ↦ t ^ (k + 1)) _ x).mul (he x)).neg).congr_deriv
          (by push_cast; ring)) (hi1.sub hi2)
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      zero_pow (Nat.succ_ne_zero k), zero_mul, neg_zero, sub_zero] at hftc
    have hle0 : -(B ^ (k + 1) * Real.exp (-B)) ≤ 0 :=
      neg_nonpos.mpr (mul_nonneg (pow_nonneg hB _) (Real.exp_pos _).le)
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact le_trans (by linarith) (mul_le_mul_of_nonneg_left ih (by positivity))
private lemma ray_integral_bound {L r : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r) :
    ∫ s in (0 : ℝ)..L, (s + 1) ^ (r + 1) * Real.exp (-s / 2) ≤
      (32 * Real.exp (1 / 2)) * Real.exp (Real.log 4 * r) * (r + 1) ^ (2 * (r + 1)) := by
  let m : ℕ := Nat.ceil r; have hrm : r ≤ (m : ℝ) := Nat.le_ceil r
  have hmr : (m : ℝ) < r + 1 := Nat.ceil_lt_add_one hr
  have hstep1 : ∫ s in (0 : ℝ)..L, (s + 1) ^ (r + 1) * Real.exp (-s / 2) ≤
      ∫ s in (0 : ℝ)..L, (s + 1) ^ (m + 1) * Real.exp (-s / 2) :=
    intervalIntegral.integral_mono_on hL
      ((((continuousOn_id.add continuousOn_const).rpow_const fun s hs ↦
          Or.inl (by rw [uIcc_of_le hL] at hs; dsimp; linarith [hs.1])).mul
        (Real.continuous_exp.comp (continuous_neg.div_const 2)).continuousOn).intervalIntegrable)
      ((((continuous_id.add continuous_const).pow (m + 1)).mul
        (Real.continuous_exp.comp (continuous_neg.div_const 2))).intervalIntegrable _ _)
      fun s hs ↦ mul_le_mul_of_nonneg_right (by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [hs.1]) (by push_cast; linarith))
        (Real.exp_pos _).le
  have hstep2 : ∫ s in (0 : ℝ)..L, (s + 1) ^ (m + 1) * Real.exp (-s / 2) =
      Real.exp (1 / 2) * (2 : ℝ) ^ (m + 2) *
        ∫ x in (1 / 2 : ℝ)..((L + 1) / 2), x ^ (m + 1) * Real.exp (-x) := by
    simp_rw [show ∀ s : ℝ, (s + 1) ^ (m + 1) * Real.exp (-s / 2) =
        (Real.exp (1 / 2) * (2 : ℝ) ^ (m + 1)) *
          (((1 / 2 : ℝ) * s + 1 / 2) ^ (m + 1) * Real.exp (-((1 / 2 : ℝ) * s + 1 / 2))) from
      fun s ↦ by
        rw [show (s + 1) ^ (m + 1) = (2 : ℝ) ^ (m + 1) * ((1 / 2 : ℝ) * s + 1 / 2) ^ (m + 1) by
          rw [← mul_pow]; congr 1; ring,
          show Real.exp (-s / 2) = Real.exp (1 / 2) * Real.exp (-((1 / 2 : ℝ) * s + 1 / 2)) by
          rw [← Real.exp_add]; congr 1; ring]; ring]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_add (f := fun x : ℝ ↦ x ^ (m + 1) * Real.exp (-x))
        (c := (1 / 2 : ℝ)) (d := (1 / 2 : ℝ)) (by norm_num), smul_eq_mul,
      show (1 / 2 : ℝ) * 0 + 1 / 2 = 1 / 2 by ring,
      show (1 / 2 : ℝ) * L + 1 / 2 = (L + 1) / 2 by ring, pow_succ]; ring
  have hstep3 : ∫ x in (1 / 2 : ℝ)..((L + 1) / 2), x ^ (m + 1) * Real.exp (-x) ≤
      ((m + 1).factorial : ℝ) := by
    have hcont : Continuous (fun x : ℝ ↦ x ^ (m + 1) * Real.exp (-x)) :=
      (continuous_pow _).mul (Real.continuous_exp.comp continuous_neg)
    have hnn := intervalIntegral.integral_nonneg (μ := volume) (a := (0 : ℝ)) (b := 1 / 2)
      (by norm_num) fun x hx ↦ mul_nonneg (pow_nonneg hx.1 (m + 1)) (Real.exp_pos (-x)).le
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 (1 / 2))
      (hcont.intervalIntegrable (μ := volume) (1 / 2) ((L + 1) / 2))
    linarith [integral_pow_mul_exp_neg_le_factorial (m + 1) (by linarith : 0 ≤ (L + 1) / 2)]
  have hfact : ((m + 1).factorial : ℝ) ≤ 4 * (2 : ℝ) ^ r * (r + 1) ^ (r + 2) := by
    have h1 : ((m + 1).factorial : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ (m + 1) := by
      exact_mod_cast Nat.factorial_le_pow (m + 1)
    have h2 : ((m + 1 : ℕ) : ℝ) ^ (m + 1) ≤ (2 * (r + 1)) ^ (r + 2) := by
      rw [← Real.rpow_natCast]
      exact le_trans (Real.rpow_le_rpow (by positivity) (by push_cast; linarith) (by positivity))
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith))
    have h3 : (2 * (r + 1)) ^ (r + 2) = 4 * (2 : ℝ) ^ r * (r + 1) ^ (r + 2) := by
      rw [Real.mul_rpow (by norm_num) (by linarith), Real.rpow_add (by norm_num),
        show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]; ring
    linarith
  have h2m : (2 : ℝ) ^ (m + 2) ≤ 8 * (2 : ℝ) ^ r := by
    rw [← Real.rpow_natCast, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
      ← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  have h4r : (2 : ℝ) ^ r * (2 : ℝ) ^ r = Real.exp (Real.log 4 * r) := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num), show (2 : ℝ) * 2 = 4 by norm_num,
      Real.rpow_def_of_pos (by norm_num)]
  have hrpow : (r + 1) ^ (r + 2) ≤ (r + 1) ^ (2 * (r + 1)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  calc ∫ s in (0 : ℝ)..L, (s + 1) ^ (r + 1) * Real.exp (-s / 2) ≤
        Real.exp (1 / 2) * (2 : ℝ) ^ (m + 2) * ((m + 1).factorial : ℝ) :=
      le_trans hstep1 (by rw [hstep2]; exact mul_le_mul_of_nonneg_left hstep3 (by positivity))
    _ ≤ Real.exp (1 / 2) * (8 * (2 : ℝ) ^ r) * (4 * (2 : ℝ) ^ r * (r + 1) ^ (r + 2)) := by gcongr
    _ = (32 * Real.exp (1 / 2)) * ((2 : ℝ) ^ r * (2 : ℝ) ^ r) * (r + 1) ^ (r + 2) := by ring
    _ ≤ (32 * Real.exp (1 / 2)) * Real.exp (Real.log 4 * r) * (r + 1) ^ (2 * (r + 1)) := by
      rw [h4r]; gcongr
private lemma exp_div_r_pow_le_poissonProb {n k : ℕ} (hk : 1 < k) (hkn : k ≤ n) :
    let r : ℝ := ((k : ℝ) - 1) / Real.log n
    Real.exp (r * Real.log n) / r ^ k ≤
      2 * Real.exp 1 * (n : ℝ) * Real.sqrt (r * Real.log n) *
        poissonProb (Real.log n) (k - 1) * (Real.log n / (k : ℝ)) := by
  intro r; set m : ℕ := k - 1; have hm1 : 1 ≤ m := by omega
  have hkm : (m : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hr_eq : r = (m : ℝ) / Real.log n := by simp [r, hkm]
  have hrlog : r * Real.log n = (m : ℝ) := by rw [hr_eq, div_mul_cancel₀ _ hlog_pos.ne']
  have hfact_pos : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hstirl : (m.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt m * ((m : ℝ) / Real.exp 1) ^ m := by
    have hanti : Stirling.stirlingSeq m ≤ Stirling.stirlingSeq 1 := by
      rw [show m = (m - 1) + 1 by omega]; exact Stirling.stirlingSeq'_antitone (Nat.zero_le (m - 1))
    rw [Stirling.stirlingSeq_one] at hanti
    change (m.factorial : ℝ) / (Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) ≤ _ at hanti
    rw [div_le_iff₀ (by positivity)] at hanti
    refine le_trans hanti (le_of_eq ?_); rw [Real.sqrt_mul (by norm_num)]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  have hinv_pow : 1 / ((m : ℝ) / Real.exp 1) ^ m ≤ Real.exp 1 * Real.sqrt m / (m.factorial : ℝ) :=
    (div_le_div_iff₀ (by positivity) hfact_pos).mpr (by rwa [one_mul])
  have h2m : 1 / (m : ℝ) ≤ 2 / (k : ℝ) := by
    rw [div_le_div_iff₀ hm_pos (by exact_mod_cast (show 0 < k by omega))]
    linarith [(by exact_mod_cast hm1 : (1 : ℝ) ≤ m)]
  have hlhs : Real.exp (r * Real.log n) / r ^ k =
      (1 / ((m : ℝ) / Real.exp 1) ^ m) * ((Real.log n) ^ m * (Real.log n / (m : ℝ))) := by
    rw [hrlog, hr_eq, show k = m + 1 by omega, pow_succ, div_pow, div_pow,
      show Real.exp (m : ℝ) = Real.exp 1 ^ m by rw [← Real.exp_nat_mul, mul_one]]
    field_simp [hlog_pos.ne', hm_pos.ne', (Real.exp_pos 1).ne']
  rw [hlhs, hrlog, poissonProb_log_eq (show 1 ≤ n by omega) m]
  calc (1 / ((m : ℝ) / Real.exp 1) ^ m) * ((Real.log n) ^ m * (Real.log n / (m : ℝ))) ≤
        (Real.exp 1 * Real.sqrt m / (m.factorial : ℝ)) *
          ((Real.log n) ^ m * (Real.log n / (m : ℝ))) := by gcongr
    _ = Real.exp 1 * (n : ℝ) * Real.sqrt m * ((Real.log n) ^ m / ((n : ℝ) * (m.factorial : ℝ))) *
        (Real.log n * (1 / (m : ℝ))) := by field_simp [hfact_pos.ne', show (n : ℝ) ≠ 0 by linarith]
    _ ≤ Real.exp 1 * (n : ℝ) * Real.sqrt m * ((Real.log n) ^ m / ((n : ℝ) * (m.factorial : ℝ))) *
        (Real.log n * (2 / (k : ℝ))) := by gcongr
    _ = 2 * Real.exp 1 * (n : ℝ) * Real.sqrt m *
        ((Real.log n) ^ m / ((n : ℝ) * (m.factorial : ℝ))) * (Real.log n / (k : ℝ)) := by ring
private lemma cos_le_one_sub_sq {θ : ℝ} (hθ : θ ∈ Icc (-Real.pi) Real.pi) :
    Real.cos θ ≤ 1 - (2 / Real.pi ^ 2) * θ ^ 2 := by
  have hjord := Real.mul_le_sin (by positivity : 0 ≤ |θ| / 2)
    ((div_le_div_iff_of_pos_right (by norm_num)).mpr (abs_le.mpr hθ))
  have hsin_eq : |Real.sin (θ / 2)| = Real.sin (|θ| / 2) := by
    rcases le_total 0 θ with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [hθ.2]))]
    · rw [abs_of_nonpos h0, neg_div, Real.sin_neg, abs_of_nonpos (by
        have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -(θ / 2)) (by linarith [hθ.1])
        rw [Real.sin_neg] at this; linarith)]
  have hsq : θ ^ 2 / Real.pi ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
    have h2 := pow_le_pow_left₀ (by positivity) (show |θ| / Real.pi ≤ |Real.sin (θ / 2)| by
      rw [hsin_eq, show |θ| / Real.pi = 2 / Real.pi * (|θ| / 2) by ring]; exact hjord) 2
    rwa [div_pow, sq_abs, sq_abs] at h2
  have hcos := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at hcos
  linarith [Real.cos_sq_add_sin_sq (θ / 2),
    show (2 / Real.pi ^ 2) * θ ^ 2 = 2 * (θ ^ 2 / Real.pi ^ 2) by ring]
private lemma norm_exp_neg_mul_log_on_gamma1 {n : ℕ} (hn : 1 ≤ n) {z u : ℂ} {r : ℝ}
    (hz : ‖z‖ = r) (hv1 : 1 ≤ ‖(n : ℂ) * (u - 1)‖) :
    ‖Complex.exp (-z * Complex.log (1 - u))‖ ≤
      Real.exp (z.re * Real.log n) * Real.exp (Real.pi * r) * ‖(n : ℂ) * (u - 1)‖ ^ r := by
  set v : ℂ := (n : ℂ) * (u - 1); have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le zero_lt_one hv1
  have h1u : 1 - u = (((n : ℝ)⁻¹ : ℝ) : ℂ) * (-v) := by
    simp only [v]; push_cast
    rw [mul_neg, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul, neg_sub]
  have hlog : Complex.log (1 - u) =
      (((Real.log ‖v‖ - Real.log n : ℝ) : ℂ)) + (Complex.arg (-v) : ℂ) * I := by
    rw [Complex.log, h1u, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_neg, Real.log_mul (by positivity) hv_pos.ne', Real.log_inv,
      Complex.arg_real_mul (-v) (by positivity : (0 : ℝ) < (n : ℝ)⁻¹)]; push_cast; ring
  rw [Complex.norm_exp, hlog,
    show (-z * (((Real.log ‖v‖ - Real.log n : ℝ) : ℂ) + (Complex.arg (-v) : ℂ) * I)).re =
      z.re * Real.log n - z.re * Real.log ‖v‖ + z.im * Complex.arg (-v) by
      simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re,
        Complex.neg_im]; ring,
    Real.rpow_def_of_pos hv_pos, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hzre : -z.re ≤ r := le_trans (neg_le_abs z.re) (hz ▸ Complex.abs_re_le_norm z)
  have hzim : z.im * Complex.arg (-v) ≤ Real.pi * r := le_trans
    (by rw [← abs_mul]; exact le_abs_self _) (le_trans (mul_le_mul (Complex.abs_im_le_norm z)
      (Complex.abs_arg_le_pi _) (abs_nonneg _) (norm_nonneg z)) (by rw [hz, mul_comm]))
  nlinarith [Real.log_nonneg hv1]
private lemma inv_one_sub_inv_pow_le {n : ℕ} (hn : 2 ≤ n) :
    1 / (1 - 1 / (n : ℝ)) ^ (n + 1) ≤ 4 * Real.exp 1 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set t : ℝ := 1 / ((n : ℝ) - 1)
  have h1 : (1 - 1 / (n : ℝ))⁻¹ = 1 + t := by
    simp only [t]; field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith]; ring
  rw [one_div, ← inv_pow, h1, show (1 + t) ^ (n + 1) = (1 + t) ^ (n - 1) * (1 + t) ^ 2 by
      rw [← pow_add]; congr 1; omega]
  have ht0 : 0 ≤ t := div_nonneg zero_le_one (by linarith)
  have ht1 : t ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have ha : (1 + t) ^ (n - 1) ≤ Real.exp 1 :=
    le_trans (pow_le_pow_left₀ (b := Real.exp t) (by linarith)
      (by linarith [Real.add_one_le_exp t]) _)
      (le_of_eq (by
        rw [← Real.exp_nat_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        simp only [t, mul_one_div_cancel (show (n : ℝ) - 1 ≠ 0 by linarith)]))
  have ha_nn : 0 ≤ (1 + t) ^ (n - 1) := pow_nonneg (by linarith) _
  nlinarith [Real.exp_pos 1, show (1 + t) ^ 2 ≤ 4 by nlinarith]
private lemma continuousOn_prop_integrand {n k : ℕ} (hn : 2 ≤ n) {z : ℂ} (hz : z ≠ 0) :
    ContinuousOn (fun u : ℂ ↦ ‖Complex.exp (-z * Complex.log (1 - u))‖ /
      (‖u‖ ^ (n + 1) * ‖z‖ ^ (k + 1)) * ‖u - 1‖) (keyholeSet n) := by
  have hlog : ContinuousOn (fun u : ℂ ↦ Complex.log (1 - u)) (keyholeSet n) := fun u hu ↦
    ((Complex.hasDerivAt_log (keyholeSet_bounds hn hu).2.2).continuousAt.comp
      (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
  exact ((((continuousOn_const.mul hlog).cexp.norm).div
    ((continuousOn_id.norm.pow (n + 1)).mul continuousOn_const) fun u hu ↦
      mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr (keyholeSet_bounds hn hu).2.1))
        (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))).mul
    (continuousOn_id.sub continuousOn_const).norm)
private lemma norm_r_mul_exp_I {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * Complex.exp (I * (θ : ℂ))‖ = r := by
  simp [Complex.norm_real, Real.norm_of_nonneg hr, mul_comm I, Complex.norm_exp_ofReal_mul_I]

private lemma gamma1ArcIntegral_prop_bound :
    ∃ C₁ > 0, ∀ (n k : ℕ), 1 < k → k ≤ n →
      let r : ℝ := ((k : ℝ) - 1) / Real.log n
      ∀ z : ℂ, ‖z‖ = r →
        gamma1ArcIntegral n (fun u ↦ ‖Complex.exp (-z * Complex.log (1 - u))‖ /
            (‖u‖ ^ (n + 1) * ‖z‖ ^ (k + 1)) * ‖u - 1‖) ≤
          C₁ * (r + 1) ^ (C₁ * r) * Real.exp (z.re * Real.log n) /
            ((n : ℝ) ^ 2 * r ^ (k + 1)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := absorb_exp_rpow
    (M := 4 * Real.pi * Real.exp 1 + 64 * Real.exp (1 / 2))
    (A := Real.pi + Real.log 4) (B := 2) (by positivity) (by positivity) (by norm_num)
  refine ⟨C₁, hC₁_pos, fun n k hk hkn ↦ ?_⟩
  dsimp only; set r : ℝ := ((k : ℝ) - 1) / Real.log n; intro z hz
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hr_pos : 0 < r := div_pos (by linarith) hlog_pos
  have ha := one_lt_contourR_mul_cos_contourTheta1 hn2
  set a := contourR n * Real.cos (contourTheta1 n)
  set F : ℂ → ℝ := fun u ↦ ‖Complex.exp (-z * Complex.log (1 - u))‖ /
    (‖u‖ ^ (n + 1) * ‖z‖ ^ (k + 1)) * ‖u - 1‖
  set Mz : ℝ := Real.exp (z.re * Real.log n) * Real.exp (Real.pi * r) / ((n : ℝ) ^ 2 * r ^ (k + 1))
  have hMz_nn : 0 ≤ Mz := by positivity
  have hF_cont : ContinuousOn F (keyholeSet n) :=
    continuousOn_prop_integrand hn2 (norm_pos_iff.mp (hz ▸ hr_pos))
  have h_arc : ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), (1 / (n : ℝ)) * F (gamma1Arc n θ) ≤
      Mz * (4 * Real.pi * Real.exp 1) := by
    refine le_trans (intervalIntegral.integral_mono_on (g := fun _ ↦ Mz * (4 * Real.exp 1))
      (by linarith [Real.pi_pos])
      (continuousOn_const.mul (continuousOn_comp_arc1 hF_cont)).intervalIntegrable
      intervalIntegrable_const fun θ _ ↦ ?_)
      (by rw [intervalIntegral.integral_const, smul_eq_mul]; exact le_of_eq (by ring))
    have hv_norm : ‖(n : ℂ) * (gamma1Arc n θ - 1)‖ = 1 := by
      rw [gamma1Arc_def, add_sub_cancel_left, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)),
        mul_comm I, Complex.norm_exp_ofReal_mul_I]
    have hu1_norm : ‖gamma1Arc n θ - 1‖ = 1 / (n : ℝ) := by
      have := congrArg (· / (n : ℝ)) hv_norm
      rwa [norm_mul, Complex.norm_natCast, mul_div_cancel_left₀ _ hn_pos.ne'] at this
    have hu_norm : 1 - 1 / (n : ℝ) ≤ ‖gamma1Arc n θ‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (1 - gamma1Arc n θ)
      rwa [show (1 : ℂ) - (1 - gamma1Arc n θ) = gamma1Arc n θ by ring,
        norm_one, norm_sub_rev, hu1_norm] at h
    have hu_pos : 0 < 1 - 1 / (n : ℝ) := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith [(div_le_div_iff₀ hn_pos (by norm_num)).mpr (show 1 * 2 ≤ 1 * (n : ℝ) by linarith)]
    have hinv_u : 1 / ‖gamma1Arc n θ‖ ^ (n + 1) ≤ 4 * Real.exp 1 :=
      le_trans (by gcongr) (inv_one_sub_inv_pow_le hn2)
    have hexp := norm_exp_neg_mul_log_on_gamma1 (show 1 ≤ n by omega) hz (by rw [hv_norm])
    rw [hv_norm, Real.one_rpow, mul_one] at hexp; simp only [F, hz, hu1_norm]
    rw [show (1 / (n : ℝ)) * (‖Complex.exp (-z * Complex.log (1 - gamma1Arc n θ))‖ /
          (‖gamma1Arc n θ‖ ^ (n + 1) * r ^ (k + 1)) * (1 / (n : ℝ))) =
        (‖Complex.exp (-z * Complex.log (1 - gamma1Arc n θ))‖ / ((n : ℝ) ^ 2 * r ^ (k + 1))) *
          (1 / ‖gamma1Arc n θ‖ ^ (n + 1)) by simp only [div_eq_mul_inv, mul_inv]; ring]
    simp only [Mz]; gcongr
  have hray_pt : ∀ (s sgn : ℝ), s ∈ Icc 0 ((n : ℝ) * (a - 1)) → (sgn = 1 ∨ sgn = -1) →
      let u : ℂ := ((1 + s / (n : ℝ) : ℝ) : ℂ) + ((sgn / (n : ℝ) : ℝ) : ℂ) * I
      (1 / (n : ℝ)) * F u ≤ Mz * ((s + 1) ^ (r + 1) * Real.exp (-s / 2)) := by
    intro s sgn hs hsgn u; set v : ℂ := (n : ℂ) * (u - 1)
    have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hv_sq : ‖v‖ ^ 2 = s ^ 2 + 1 := by
      rw [show v = (s : ℂ) + (sgn : ℂ) * I by
        simp only [v, u]; apply Complex.ext <;> simp [mul_div_cancel₀ _ hn_pos.ne'],
        Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith [hsgn2]
    have hv_nn := norm_nonneg v; have hv1 : 1 ≤ ‖v‖ := by nlinarith [sq_nonneg s]
    have hv_le : ‖v‖ ≤ s + 1 := by nlinarith [hs.1]
    have hu1_norm : ‖u - 1‖ = ‖v‖ / (n : ℝ) := by
      simp only [v, norm_mul, Complex.norm_natCast, mul_div_cancel_left₀ _ hn_pos.ne']
    have hsn_le1 : s / (n : ℝ) ≤ 1 := by
      have ha1 : a - 1 ≤ 1 / Real.sqrt n := by
        have h1 : a ≤ contourR n := contourR_mul_cos_contourTheta1_le hn2
        rw [contourR_def] at h1; linarith
      have hsq1 : (1 : ℝ) ≤ Real.sqrt n := (Real.le_sqrt (by norm_num) hn_pos.le).mpr
        (by norm_num; exact_mod_cast (show 1 ≤ n by omega))
      have h2 := div_le_div_of_nonneg_right hs.2 hn_pos.le
      rw [mul_div_cancel_left₀ _ hn_pos.ne'] at h2
      exact le_trans h2 (le_trans ha1 (div_le_one_of_le₀ hsq1 (by positivity)))
    have hu_ge : Real.exp (s / (2 * (n : ℝ))) ≤ ‖u‖ := by
      have hexp := exp_half_le_one_add (div_nonneg hs.1 hn_pos.le) hsn_le1
      rw [div_div, mul_comm (n : ℝ) 2] at hexp
      have hure : 1 + s / (n : ℝ) = u.re := by simp [u]
      exact le_trans hexp (le_trans (hure ▸ le_abs_self u.re) (Complex.abs_re_le_norm u))
    have hinv_u : 1 / ‖u‖ ^ (n + 1) ≤ Real.exp (-s / 2) := by
      rw [neg_div, Real.exp_neg, one_div]; refine inv_anti₀ (Real.exp_pos _) ?_
      refine le_trans (Real.exp_le_exp.mpr ?_)
        (by rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (Real.exp_pos _).le hu_ge _)
      rw [show s / 2 = (n : ℝ) * (s / (2 * (n : ℝ))) by field_simp [hn_pos.ne']]
      exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (div_nonneg hs.1 (by positivity))
    have hexp := norm_exp_neg_mul_log_on_gamma1 (show 1 ≤ n by omega) hz hv1
    have hv_pow : ‖v‖ ^ r * ‖v‖ ≤ (s + 1) ^ (r + 1) := by
      have hp : 0 < ‖v‖ := lt_of_lt_of_le zero_lt_one hv1
      rw [← Real.rpow_add_one hp.ne']; exact Real.rpow_le_rpow hp.le hv_le (by linarith)
    have hnum : ‖exp (-z * log (1 - u))‖ * ‖v‖ ≤
        Real.exp (z.re * Real.log n) * Real.exp (Real.pi * r) * (s + 1) ^ (r + 1) :=
      le_trans (mul_le_mul_of_nonneg_right hexp hv_nn)
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hv_pow (by positivity))
    simp only [F, hz, hu1_norm]
    rw [show (1 / (n : ℝ)) * (‖exp (-z * log (1 - u))‖ / (‖u‖ ^ (n + 1) * r ^ (k + 1)) *
          (‖v‖ / (n : ℝ))) =
        (‖exp (-z * log (1 - u))‖ * ‖v‖) / ((n : ℝ) ^ 2 * r ^ (k + 1)) * (1 / ‖u‖ ^ (n + 1)) by
        simp only [div_eq_mul_inv, mul_inv]; ring,
      show Mz * ((s + 1) ^ (r + 1) * Real.exp (-s / 2)) =
        (Real.exp (z.re * Real.log n) * Real.exp (Real.pi * r) * (s + 1) ^ (r + 1)) /
          ((n : ℝ) ^ 2 * r ^ (k + 1)) * Real.exp (-s / 2) by simp only [Mz]; ring]
    exact mul_le_mul (div_le_div_of_nonneg_right hnum (by positivity)) hinv_u (by positivity)
      (div_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [hs.1]) _))
        (by positivity))
  have hL : 0 ≤ (n : ℝ) * (a - 1) := mul_nonneg hn_pos.le (by linarith)
  have h_ray_int : IntervalIntegrable (fun s : ℝ ↦ Mz * ((s + 1) ^ (r + 1) * Real.exp (-s / 2)))
      volume 0 ((n : ℝ) * (a - 1)) :=
    (continuousOn_const.mul (((continuousOn_id.add continuousOn_const).rpow_const fun s hs ↦
      Or.inl (by rw [uIcc_of_le hL] at hs; dsimp; linarith [hs.1])).mul
      (Real.continuous_exp.comp (continuous_neg.div_const 2)).continuousOn)).intervalIntegrable
  have h_ray_bd := mul_le_mul_of_nonneg_left (ray_integral_bound hL hr_pos.le) hMz_nn
  rw [← intervalIntegral.integral_const_mul] at h_ray_bd
  have h_seg : ∀ (c d sgn : ℝ) (γ : ℝ → ℂ) (lo hi : ℝ), (sgn = 1 ∨ sgn = -1) →
      (∫ t in lo..hi, F (γ t) =
        ∫ s in (0 : ℝ)..((n : ℝ) * (a - 1)), (1 / (n : ℝ)) * F (γ (c * s + d))) →
      ContinuousOn (fun s ↦ F (γ (c * s + d))) (uIcc 0 ((n : ℝ) * (a - 1))) →
      (∀ s ∈ Icc 0 ((n : ℝ) * (a - 1)), γ (c * s + d) =
        ((1 + s / (n : ℝ) : ℝ) : ℂ) + ((sgn / (n : ℝ) : ℝ) : ℂ) * I) →
      ∫ t in lo..hi, F (γ t) ≤
        Mz * ((32 * Real.exp (1 / 2)) * Real.exp (Real.log 4 * r) * (r + 1) ^ (2 * (r + 1))) :=
    fun c d sgn γ lo hi hsgn hsub hc hpt ↦ by
      rw [hsub]; exact le_trans (intervalIntegral.integral_mono_on hL
        (continuousOn_const.mul hc).intervalIntegrable h_ray_int fun s hs ↦
          hpt s hs ▸ hray_pt s sgn hs hsgn) h_ray_bd
  have hmap : ∀ s ∈ uIcc 0 ((n : ℝ) * (a - 1)), 0 ≤ (n : ℝ)⁻¹ * s ∧ (n : ℝ)⁻¹ * s ≤ a - 1 := by
    intro s hs; rw [uIcc_of_le hL] at hs
    have h1 := mul_le_mul_of_nonneg_left hs.2 (inv_nonneg.mpr hn_pos.le)
    rw [inv_mul_cancel_left₀ hn_pos.ne'] at h1
    exact ⟨mul_nonneg (inv_nonneg.mpr hn_pos.le) hs.1, h1⟩
  have h_seg2 := h_seg (n : ℝ)⁻¹ 1 1 (gamma1Seg2 n) 1 a (Or.inl rfl) (by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_add (f := fun t ↦ F (gamma1Seg2 n t))
        (inv_ne_zero hn_pos.ne'), smul_eq_mul, inv_inv, show (n : ℝ)⁻¹ * 0 + 1 = 1 by ring,
      show (n : ℝ)⁻¹ * ((n : ℝ) * (a - 1)) + 1 = a by rw [inv_mul_cancel_left₀ hn_pos.ne']; ring,
      ← mul_assoc, one_div, inv_mul_cancel₀ hn_pos.ne', one_mul])
    ((continuousOn_comp_seg2 hF_cont).comp ((continuous_const.mul continuous_id).add
      continuous_const).continuousOn fun s hs ↦ by
        rw [uIcc_of_le ha.le]; have := hmap s hs; exact ⟨by linarith, by linarith⟩)
    fun s _ ↦ by simp [gamma1Seg2_def, div_eq_inv_mul]; ring
  have h_seg1 := h_seg (-(n : ℝ)⁻¹) (-1) (-1) (gamma1Seg1 n) (-a) (-1) (Or.inr rfl) (by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_add (f := fun t ↦ F (gamma1Seg1 n t))
        (neg_ne_zero.mpr (inv_ne_zero hn_pos.ne')), smul_eq_mul, inv_neg, inv_inv,
      intervalIntegral.integral_symm, show -(n : ℝ)⁻¹ * 0 + -1 = -1 by ring,
      show -(n : ℝ)⁻¹ * ((n : ℝ) * (a - 1)) + -1 = -a by
        rw [neg_mul, inv_mul_cancel_left₀ hn_pos.ne']; ring]; field_simp [hn_pos.ne'])
    ((continuousOn_comp_seg1 hF_cont).comp ((continuous_const.mul continuous_id).add
      continuous_const).continuousOn fun s hs ↦ by
        rw [uIcc_of_le (show -a ≤ -1 by linarith)]; have := hmap s hs
        exact ⟨by linarith, by linarith⟩)
    fun s _ ↦ by simp [gamma1Seg1_def, div_eq_inv_mul]; ring
  have h1_le : (1 : ℝ) ≤ Real.exp (Real.log 4 * r) * (r + 1) ^ (2 * (r + 1)) := by
    have := Real.one_le_exp (mul_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)) hr_pos.le)
    have := Real.one_le_rpow (by linarith : 1 ≤ r + 1) (by positivity : 0 ≤ 2 * (r + 1)); nlinarith
  have habs := hC₁ r hr_pos.le; rw [gamma1ArcIntegral_def]
  have h_arc' := le_trans h_arc (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right
    (by positivity : 0 ≤ 4 * Real.pi * Real.exp 1) h1_le) hMz_nn)
  calc (∫ t in (-a)..(-1 : ℝ), F (gamma1Seg1 n t)) +
        (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), (1 / (n : ℝ)) * F (gamma1Arc n θ)) +
        (∫ t in (1 : ℝ)..a, F (gamma1Seg2 n t)) ≤
        Mz * ((4 * Real.pi * Real.exp 1 + 64 * Real.exp (1 / 2)) *
          Real.exp (Real.log 4 * r) * (r + 1) ^ (2 * (r + 1))) := by linarith
    _ = ((4 * Real.pi * Real.exp 1 + 64 * Real.exp (1 / 2)) *
          Real.exp ((Real.pi + Real.log 4) * r) * (r + 1) ^ (2 * (r + 1))) *
          (Real.exp (z.re * Real.log n) / ((n : ℝ) ^ 2 * r ^ (k + 1))) := by
        simp only [Mz]
        rw [show (Real.pi + Real.log 4) * r = Real.pi * r + Real.log 4 * r by ring, Real.exp_add]
        ring
    _ ≤ (C₁ * (r + 1) ^ (C₁ * r)) *
          (Real.exp (z.re * Real.log n) / ((n : ℝ) ^ 2 * r ^ (k + 1))) := by gcongr
    _ = C₁ * (r + 1) ^ (C₁ * r) * Real.exp (z.re * Real.log n) / ((n : ℝ) ^ 2 * r ^ (k + 1)) := by
      ring
private lemma gamma2ArcIntegral_prop_bound {n k : ℕ} (hk : 1 < k) (hkn : k ≤ n) :
    let r : ℝ := ((k : ℝ) - 1) / Real.log n
    ∀ z : ℂ, ‖z‖ = r →
      gamma2ArcIntegral n (fun u ↦ ‖Complex.exp (-z * Complex.log (1 - u))‖ /
          (‖u‖ ^ (n + 1) * ‖z‖ ^ (k + 1)) * ‖u - 1‖) ≤
        6 * Real.pi * Real.exp ((Real.pi + Real.log 3) * r + (k : ℝ) / 2) /
          (contourR n ^ n * r ^ (k + 1)) := by
  intro r z hz; have hn2 : 2 ≤ n := by omega
  have hθ0 := contourTheta1_pos hn2; have hθpi := contourTheta1_lt_pi_div_two hn2
  have hR := one_lt_contourR (by omega : 1 ≤ n); have hR2 := contourR_le_two (by omega : 1 ≤ n)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hr_pos : 0 < r := div_pos (by linarith) hlog_pos
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega))
  set F : ℂ → ℝ := fun u ↦ ‖Complex.exp (-z * Complex.log (1 - u))‖ /
    (‖u‖ ^ (n + 1) * ‖z‖ ^ (k + 1)) * ‖u - 1‖
  have hpt : ∀ θ ∈ Icc (contourTheta1 n) (2 * Real.pi - contourTheta1 n),
      contourR n * F (gamma2Arc n θ) ≤ 3 * Real.exp ((Real.pi + Real.log 3) * r + (k : ℝ) / 2) /
          (contourR n ^ n * r ^ (k + 1)) := fun θ hθ ↦ by
    have hu_norm := (gamma2Arc_bounds hn2 hθ).1
    have hu1_le : ‖gamma2Arc n θ - 1‖ ≤ 3 :=
      le_trans (norm_sub_le _ _) (by rw [hu_norm, norm_one]; linarith)
    have hu1_ge : 1 / Real.sqrt n ≤ ‖gamma2Arc n θ - 1‖ := by
      have h := norm_sub_norm_le (gamma2Arc n θ) 1
      rw [hu_norm, norm_one, contourR_def] at h; linarith
    have h1u : ‖1 - gamma2Arc n θ‖ = ‖gamma2Arc n θ - 1‖ := norm_sub_rev _ _
    have hexp_le : ‖Complex.exp (-z * Complex.log (1 - gamma2Arc n θ))‖ ≤
        Real.exp ((Real.pi + Real.log 3) * r + (k : ℝ) / 2) := by
      rw [Complex.norm_exp, Complex.log, show (-z * ((Real.log ‖1 - gamma2Arc n θ‖ : ℂ) +
            (Complex.arg (1 - gamma2Arc n θ) : ℂ) * I)).re =
          -z.re * Real.log ‖1 - gamma2Arc n θ‖ + z.im * Complex.arg (1 - gamma2Arc n θ) by
          simp [Complex.mul_re, Complex.add_re]; ring]
      refine Real.exp_le_exp.mpr ?_
      have him_bd : z.im * Complex.arg (1 - gamma2Arc n θ) ≤ Real.pi * r := le_trans
        (by rw [← abs_mul]; exact le_abs_self _) (le_trans (mul_le_mul (Complex.abs_im_le_norm z)
          (Complex.abs_arg_le_pi _) (abs_nonneg _) (norm_nonneg z)) (by rw [hz, mul_comm]))
      have hlog_bd : |Real.log ‖1 - gamma2Arc n θ‖| ≤ Real.log 3 + Real.log n / 2 := by
        rw [abs_le]; constructor
        · have h1 := Real.log_le_log (by positivity) (h1u.symm ▸ hu1_ge)
          rw [one_div, Real.log_inv, Real.log_sqrt (by positivity)] at h1
          linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]
        · linarith [Real.log_le_log (lt_of_lt_of_le (by positivity) (h1u.symm ▸ hu1_ge))
            (h1u.symm ▸ hu1_le), hlog_pos]
      have hre_bd : -z.re * Real.log ‖1 - gamma2Arc n θ‖ ≤ Real.log 3 * r + (k : ℝ) / 2 := by
        have h1 : -z.re * Real.log ‖1 - gamma2Arc n θ‖ ≤ r * (Real.log 3 + Real.log n / 2) :=
          le_trans (by rw [← abs_neg z.re, ← abs_mul]; exact le_abs_self _)
            (mul_le_mul (hz ▸ Complex.abs_re_le_norm z) hlog_bd (abs_nonneg _) hr_pos.le)
        have h2 : r * Real.log n = (k : ℝ) - 1 := div_mul_cancel₀ _ hlog_pos.ne'; linarith
      linarith
    simp only [F, hu_norm, hz]
    rw [show contourR n * (‖Complex.exp (-z * Complex.log (1 - gamma2Arc n θ))‖ /
          (contourR n ^ (n + 1) * r ^ (k + 1)) * ‖gamma2Arc n θ - 1‖) =
        ‖Complex.exp (-z * Complex.log (1 - gamma2Arc n θ))‖ * ‖gamma2Arc n θ - 1‖ /
          (contourR n ^ n * r ^ (k + 1)) by
        rw [pow_succ]; field_simp [show contourR n ≠ 0 by linarith]]
    exact div_le_div_of_nonneg_right
      (by have := mul_le_mul hexp_le hu1_le (norm_nonneg _) (Real.exp_pos _).le; linarith)
      (by positivity)
  rw [gamma2ArcIntegral_def]
  refine le_trans (intervalIntegral.integral_mono_on
    (g := fun _ ↦ 3 * Real.exp ((Real.pi + Real.log 3) * r + (k : ℝ) / 2) /
      (contourR n ^ n * r ^ (k + 1))) (by linarith [Real.pi_pos])
    (continuousOn_const.mul (continuousOn_comp_arc2
      (continuousOn_prop_integrand hn2 (norm_pos_iff.mp (hz ▸ hr_pos))))).intervalIntegrable
    intervalIntegrable_const hpt) ?_
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show 6 * Real.pi * Real.exp ((Real.pi + Real.log 3) * r + (k : ℝ) / 2) /
      (contourR n ^ n * r ^ (k + 1)) = 2 * Real.pi *
      (3 * Real.exp ((Real.pi + Real.log 3) * r + (k : ℝ) / 2) /
        (contourR n ^ n * r ^ (k + 1))) by ring]
  gcongr; linarith
private lemma continuous_parametric_prop_integrand {n k : ℕ} (hk : 1 < k) (hkn : k ≤ n)
    {r : ℝ} (hr_pos : 0 < r) {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hγ_cont : Continuous γ)
    (hγ_mem : ∀ t ∈ Icc a b, γ t ∈ keyholeSet n) (c : ℝ) :
    Continuous (fun θ : ℝ ↦ ∫ t in a..b, c *
        (‖Complex.exp (-((r : ℂ) * Complex.exp (I * (θ : ℂ))) * Complex.log (1 - γ t))‖ /
          (‖γ t‖ ^ (n + 1) * ‖(r : ℂ) * Complex.exp (I * (θ : ℂ))‖ ^ (k + 1)) * ‖γ t - 1‖)) := by
  have hn2 : 2 ≤ n := by omega
  let γp : ℝ → ℂ := fun t ↦ γ (Set.projIcc a b hab t)
  have hγp_cont : Continuous γp := hγ_cont.comp (continuous_subtype_val.comp continuous_projIcc)
  have hγp_mem : ∀ t : ℝ, γp t ∈ keyholeSet n := fun t ↦ hγ_mem _ (Set.projIcc a b hab t).2
  let Gp : ℝ → ℝ → ℝ := fun θ t ↦ c *
    (‖Complex.exp (-((r : ℂ) * Complex.exp (I * (θ : ℂ))) * Complex.log (1 - γp t))‖ /
      (‖γp t‖ ^ (n + 1) * r ^ (k + 1)) * ‖γp t - 1‖)
  have hGp_cont : Continuous Gp.uncurry := by
    have hlog : Continuous (fun p : ℝ × ℝ ↦ Complex.log (1 - γp p.2)) :=
      continuous_iff_continuousAt.mpr fun p ↦
        (Complex.hasDerivAt_log (keyholeSet_bounds hn2 (hγp_mem p.2)).2.2).continuousAt.comp
          (f := fun q : ℝ × ℝ ↦ 1 - γp q.2)
          (continuous_const.sub (hγp_cont.comp continuous_snd)).continuousAt
    have hz : Continuous (fun p : ℝ × ℝ ↦ -((r : ℂ) * Complex.exp (I * (p.1 : ℂ)))) := by fun_prop
    exact continuous_const.mul ((((hz.mul hlog).cexp.norm).div
      (((hγp_cont.comp continuous_snd).norm.pow (n + 1)).mul continuous_const) fun p ↦
        mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr (keyholeSet_bounds hn2 (hγp_mem p.2)).2.1))
          (pow_ne_zero _ hr_pos.ne')).mul
      ((hγp_cont.comp continuous_snd).sub continuous_const).norm)
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hGp_cont a b).congr
    fun θ ↦ intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht
  simp only [Gp, γp, Set.projIcc_of_mem hab ht, norm_r_mul_exp_I hr_pos.le]

/-- **Proposition 2.9** (`prop:I integral`, Elboim–Gorodetsky `arXiv:2008.05778`):
there exists an absolute constant $C > 0$ such that for all integers $1 < k \le n$ with
$r = (k - 1) / \log n$,
$$\int_\beta \int_\gamma \frac{|(1 - u)^{-z}|}{|u|^{n+1} |z|^{k+1}} |u - 1|\, |du|\, |dz|
  \le C\, \mathbb{P}(X = k - 1)\, (r + 1)^{C r} \frac{\log n}{n k}.$$ -/
theorem prop_I_integral :
    ∃ C > 0, ∀ (n k : ℕ), 1 < k → k ≤ n →
      let r : ℝ := ((k : ℝ) - 1) / Real.log n
      circleArcIntegral r
          (fun z ↦ keyholeArcIntegral n
            (fun u ↦ ‖Complex.exp (-z * Complex.log (1 - u))‖ /
              (‖u‖ ^ (n + 1) * ‖z‖ ^ (k + 1)) * ‖u - 1‖)) ≤
        C * poissonProb (Real.log n) (k - 1) * (r + 1) ^ (C * r) *
          (Real.log n / ((n : ℝ) * (k : ℝ))) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := gamma1ArcIntegral_prop_bound
  let K₁ : ℝ := 2 * Real.exp 1 * Real.pi * Real.sqrt (Real.pi / 2) * C₁
  let M₂ : ℝ := 98304 * Real.pi ^ 2 * Real.exp (3 / 2)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := absorb_exp_rpow (M := M₂) (A := Real.pi + Real.log 3) (B := 0)
    (by positivity) (by positivity) le_rfl
  let C : ℝ := max K₁ C₁ + C₂
  refine ⟨C, by positivity, fun n k hk hkn ↦ ?_⟩
  dsimp only; set r : ℝ := ((k : ℝ) - 1) / Real.log n
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log n := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hr_pos : 0 < r := div_pos (by linarith [(Nat.one_lt_cast.mpr hk : (1 : ℝ) < k)]) hlog_pos
  have hrlog : r * Real.log n = (k : ℝ) - 1 := div_mul_cancel₀ _ hlog_pos.ne'
  have hrlog_pos : 0 < r * Real.log n := mul_pos hr_pos hlog_pos
  have hpois_nn : 0 ≤ poissonProb (Real.log n) (k - 1) := by
    rw [poissonProb_log_eq (show 1 ≤ n by omega)]; positivity
  have ha := one_lt_contourR_mul_cos_contourTheta1 hn2; have hθpi := contourTheta1_lt_pi_div_two hn2
  set F : ℂ → ℂ → ℝ := fun z u ↦
    ‖Complex.exp (-z * Complex.log (1 - u))‖ / (‖u‖ ^ (n + 1) * ‖z‖ ^ (k + 1)) * ‖u - 1‖
  have hc_g1 : Continuous (fun θ : ℝ ↦
      r * gamma1ArcIntegral n (F ((r : ℂ) * Complex.exp (I * (θ : ℂ))))) := by
    simp only [gamma1ArcIntegral_def]
    refine continuous_const.mul ((Continuous.add (Continuous.add ?_ ?_) ?_))
    · simpa only [one_mul] using continuous_parametric_prop_integrand hk hkn hr_pos (by linarith)
        (continuous_gamma1Seg1 n) (fun t ht ↦
          Or.inl <| Or.inl <| Or.inl ⟨t, by rwa [uIcc_of_le (by linarith)], rfl⟩) 1
    · exact continuous_parametric_prop_integrand hk hkn hr_pos (by linarith [Real.pi_pos])
        (continuous_gamma1Arc n) (fun t ht ↦
          Or.inl <| Or.inl <| Or.inr ⟨t, by rwa [uIcc_of_le (by linarith [Real.pi_pos])], rfl⟩) _
    · simpa only [one_mul] using continuous_parametric_prop_integrand hk hkn hr_pos ha.le
        (continuous_gamma1Seg2 n) (fun t ht ↦
          Or.inl <| Or.inr ⟨t, by rwa [uIcc_of_le ha.le], rfl⟩) 1
  have hc_g2 : Continuous (fun θ : ℝ ↦
      r * gamma2ArcIntegral n (F ((r : ℂ) * Complex.exp (I * (θ : ℂ))))) := by
    simp only [gamma2ArcIntegral_def]
    exact continuous_const.mul (continuous_parametric_prop_integrand hk hkn hr_pos
      (by linarith [Real.pi_pos]) (continuous_gamma2Arc n) (fun t ht ↦
        Or.inr ⟨t, by rwa [uIcc_of_le (by linarith [Real.pi_pos])], rfl⟩) _)
  have hsplit : circleArcIntegral r (fun z ↦ keyholeArcIntegral n (F z)) =
      circleArcIntegral r (fun z ↦ gamma1ArcIntegral n (F z)) +
        circleArcIntegral r (fun z ↦ gamma2ArcIntegral n (F z)) := by
    simp only [circleArcIntegral_def, keyholeArcIntegral_def, mul_add]
    exact intervalIntegral.integral_add
      (hc_g1.intervalIntegrable _ _) (hc_g2.intervalIntegrable _ _)
  have hstirl := exp_div_r_pow_le_poissonProb hk hkn
  have hI1 : circleArcIntegral r (fun z ↦ gamma1ArcIntegral n (F z)) ≤
      K₁ * poissonProb (Real.log n) (k - 1) * (r + 1) ^ (C₁ * r) *
        (Real.log n / ((n : ℝ) * (k : ℝ))) := by
    set b : ℝ := 2 * (r * Real.log n) / Real.pi ^ 2; have hb_pos : 0 < b := by positivity
    have hpt : ∀ θ ∈ Icc (-Real.pi) Real.pi,
        r * gamma1ArcIntegral n (F ((r : ℂ) * Complex.exp (I * (θ : ℂ)))) ≤
          (C₁ * (r + 1) ^ (C₁ * r) * Real.exp (r * Real.log n) / ((n : ℝ) ^ 2 * r ^ k)) *
            Real.exp (-b * θ ^ 2) := fun θ hθ ↦ by
      set z : ℂ := (r : ℂ) * Complex.exp (I * (θ : ℂ))
      have hexp : Real.exp (z.re * Real.log n) ≤
          Real.exp (r * Real.log n) * Real.exp (-b * θ ^ 2) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        rw [show z.re = r * Real.cos θ by simp [z, exp_I_mul_ofReal_re]]
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cos_le_one_sub_sq hθ)
          hr_pos.le) hlog_pos.le
        linarith [show r * (1 - 2 / Real.pi ^ 2 * θ ^ 2) * Real.log n =
          r * Real.log n - b * θ ^ 2 by simp only [b]; ring]
      have hmul := mul_le_mul_of_nonneg_left
        (hC₁ n k hk hkn z (norm_r_mul_exp_I hr_pos.le θ)) hr_pos.le
      rw [show r * (C₁ * (r + 1) ^ (C₁ * r) * Real.exp (z.re * Real.log n) /
            ((n : ℝ) ^ 2 * r ^ (k + 1))) =
          C₁ * (r + 1) ^ (C₁ * r) * Real.exp (z.re * Real.log n) / ((n : ℝ) ^ 2 * r ^ k) by
        rw [pow_succ]; field_simp [hr_pos.ne']; ring] at hmul
      refine le_trans hmul (le_trans (by gcongr : _ ≤ C₁ * (r + 1) ^ (C₁ * r) *
        (Real.exp (r * Real.log n) * Real.exp (-b * θ ^ 2)) / ((n : ℝ) ^ 2 * r ^ k))
        (le_of_eq (by ring)))
    have hgauss : ∫ θ in (-Real.pi)..Real.pi, Real.exp (-b * θ ^ 2) ≤
        Real.pi * Real.sqrt (Real.pi / 2) / Real.sqrt (r * Real.log n) := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      refine le_trans (setIntegral_le_integral (integrable_exp_neg_mul_sq hb_pos)
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)) ?_
      rw [integral_gaussian b, show Real.pi / b = Real.pi ^ 2 * ((Real.pi / 2) / (r * Real.log n))
          by simp only [b]; field_simp [Real.pi_pos.ne', hrlog_pos.ne'],
        Real.sqrt_mul (sq_nonneg Real.pi), Real.sqrt_sq Real.pi_pos.le,
        Real.sqrt_div (by positivity), mul_div_assoc]
    rw [circleArcIntegral_def]
    calc ∫ θ in (-Real.pi)..Real.pi,
          r * gamma1ArcIntegral n (F ((r : ℂ) * exp (I * (θ : ℂ)))) ≤
        (Real.pi * Real.sqrt (Real.pi / 2) * C₁ * (r + 1) ^ (C₁ * r) /
          ((n : ℝ) ^ 2 * Real.sqrt (r * Real.log n))) * (Real.exp (r * Real.log n) / r ^ k) :=
        le_trans (by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
            (hc_g1.intervalIntegrable _ _) ((continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul (continuous_pow 2)))).intervalIntegrable _ _) hpt)
          (le_trans (mul_le_mul_of_nonneg_left hgauss (by positivity)) (le_of_eq (by ring)))
      _ ≤ (Real.pi * Real.sqrt (Real.pi / 2) * C₁ * (r + 1) ^ (C₁ * r) /
          ((n : ℝ) ^ 2 * Real.sqrt (r * Real.log n))) *
          (2 * Real.exp 1 * (n : ℝ) * Real.sqrt (r * Real.log n) *
            poissonProb (Real.log n) (k - 1) * (Real.log n / (k : ℝ))) :=
        mul_le_mul_of_nonneg_left hstirl (by positivity)
      _ = K₁ * poissonProb (Real.log n) (k - 1) * (r + 1) ^ (C₁ * r) *
          (Real.log n / ((n : ℝ) * (k : ℝ))) := by
        simp only [K₁]; field_simp [hn_pos.ne', hk_pos.ne', (Real.sqrt_pos.mpr hrlog_pos).ne']
  have hI2 : circleArcIntegral r (fun z ↦ gamma2ArcIntegral n (F z)) ≤
      C₂ * poissonProb (Real.log n) (k - 1) * (r + 1) ^ (C₂ * r) *
        (Real.log n / ((n : ℝ) * (k : ℝ))) := by
    have hR_pos : 0 < contourR n := lt_trans zero_lt_one (one_lt_contourR (by omega))
    have hsqrt_n_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hI2_raw : circleArcIntegral r (fun z ↦ gamma2ArcIntegral n (F z)) ≤
        12 * Real.pi ^ 2 * Real.exp ((Real.pi + Real.log 3) * r + (k : ℝ) / 2) /
          (contourR n ^ n * r ^ k) := by
      rw [circleArcIntegral_def]
      refine le_trans (intervalIntegral.integral_mono_on
        (g := fun _ ↦ 6 * Real.pi * Real.exp ((Real.pi + Real.log 3) * r + (k : ℝ) / 2) /
          (contourR n ^ n * r ^ k)) (by linarith [Real.pi_pos])
        (hc_g2.intervalIntegrable _ _) intervalIntegrable_const fun θ _ ↦ ?_)
        (by rw [intervalIntegral.integral_const, smul_eq_mul]; exact le_of_eq (by ring))
      have hmul := mul_le_mul_of_nonneg_left
        (gamma2ArcIntegral_prop_bound hk hkn _ (norm_r_mul_exp_I hr_pos.le θ)) hr_pos.le
      rwa [show r * (6 * Real.pi * Real.exp ((Real.pi + Real.log 3) * r + (k : ℝ) / 2) /
            (contourR n ^ n * r ^ (k + 1))) =
          6 * Real.pi * Real.exp ((Real.pi + Real.log 3) * r + (k : ℝ) / 2) /
            (contourR n ^ n * r ^ k) by rw [pow_succ]; field_simp [hr_pos.ne']] at hmul
    have hn2_div_R : (n : ℝ) ^ 2 / contourR n ^ n ≤ 4096 := by
      have h1 : Real.exp (Real.sqrt n / 2) ≤ contourR n ^ n := by
        have hstep := exp_half_le_one_add (by positivity : 0 ≤ 1 / Real.sqrt n) (div_le_one_of_le₀
          ((Real.le_sqrt (by norm_num) hn_pos.le).mpr
            (by norm_num; exact_mod_cast (show 1 ≤ n by omega))) hsqrt_n_pos.le)
        rw [← contourR_def, div_div] at hstep
        rw [show Real.sqrt n / 2 = (n : ℝ) * (1 / (Real.sqrt n * 2)) by
          have := Real.mul_self_sqrt hn_pos.le; field_simp [hsqrt_n_pos.ne']; linarith,
          Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le hstep n
      have h2 : (n : ℝ) ^ 2 ≤ 4096 * Real.exp (Real.sqrt n / 2) := by
        set t : ℝ := Real.sqrt n / 2
        have hpow4 : (t / 4) ^ 4 ≤ Real.exp t := le_trans (pow_le_pow_left₀ (b := Real.exp (t / 4))
          (by positivity) (by linarith [Real.add_one_le_exp (t / 4)]) 4)
          (le_of_eq (by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring))
        have hnt : (n : ℝ) ^ 2 = 16 * t ^ 4 := by
          have := Real.sq_sqrt hn_pos.le; simp only [t]; nlinarith
        rw [div_pow] at hpow4; linarith
      rw [div_le_iff₀ (pow_pos hR_pos n)]
      exact le_trans h2 (mul_le_mul_of_nonneg_left h1 (by norm_num))
    have hsqrt_exp : Real.sqrt (r * Real.log n) * Real.exp (-(r * Real.log n) / 2) ≤ 1 := by
      have h1 : Real.sqrt (r * Real.log n) ≤ Real.exp (r * Real.log n / 2) := by
        rw [← Real.sqrt_sq (Real.exp_pos (r * Real.log n / 2)).le, sq, ← Real.exp_add,
          show r * Real.log n / 2 + r * Real.log n / 2 = r * Real.log n by ring]
        exact Real.sqrt_le_sqrt (by linarith [Real.add_one_le_exp (r * Real.log n)])
      refine le_trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) ?_
      rw [← Real.exp_add, show r * Real.log n / 2 + -(r * Real.log n) / 2 = 0 by ring,
        Real.exp_zero]
    have hexp_split : Real.exp ((Real.pi + Real.log 3) * r + (k : ℝ) / 2) =
        Real.exp ((Real.pi + Real.log 3) * r) * Real.exp (1 / 2) *
          Real.exp (-(r * Real.log n) / 2) * Real.exp (r * Real.log n) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; linarith [hrlog]
    have hC₂_r := hC₂ r hr_pos.le; simp only [zero_mul, Real.rpow_zero, mul_one] at hC₂_r
    set P := poissonProb (Real.log n) (k - 1); set Q := Real.log n / ((n : ℝ) * (k : ℝ))
    calc circleArcIntegral r (fun z ↦ gamma2ArcIntegral n (F z)) ≤
          (12 * Real.pi ^ 2 * Real.exp ((Real.pi + Real.log 3) * r) * Real.exp (1 / 2) *
            Real.exp (-(r * Real.log n) / 2) / contourR n ^ n) *
            (Real.exp (r * Real.log n) / r ^ k) :=
          le_trans hI2_raw (le_of_eq (by rw [hexp_split]; ring))
      _ ≤ (12 * Real.pi ^ 2 * Real.exp ((Real.pi + Real.log 3) * r) * Real.exp (1 / 2) *
            Real.exp (-(r * Real.log n) / 2) / contourR n ^ n) *
            (2 * Real.exp 1 * (n : ℝ) * Real.sqrt (r * Real.log n) * P * (Real.log n / (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hstirl (by positivity)
      _ = (24 * Real.pi ^ 2 * Real.exp (3 / 2) * Real.exp ((Real.pi + Real.log 3) * r)) *
            ((n : ℝ) ^ 2 / contourR n ^ n) *
            (Real.sqrt (r * Real.log n) * Real.exp (-(r * Real.log n) / 2)) * P * Q := by
          have he32 : Real.exp (1 / 2) * Real.exp 1 = Real.exp (3 / 2) := by
            rw [← Real.exp_add]; congr 1; norm_num
          simp only [Q]; field_simp [hn_pos.ne', hk_pos.ne']; rw [← he32]; ring
      _ ≤ (24 * Real.pi ^ 2 * Real.exp (3 / 2) * Real.exp ((Real.pi + Real.log 3) * r)) *
            4096 * 1 * P * Q := by gcongr
      _ = (M₂ * Real.exp ((Real.pi + Real.log 3) * r)) * P * Q := by simp only [M₂]; ring
      _ ≤ C₂ * P * (r + 1) ^ (C₂ * r) * Q := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₂_r hpois_nn)
            (show 0 ≤ Q by positivity)
          linarith
  have hpow : ∀ c ≤ C, (r + 1) ^ (c * r) ≤ (r + 1) ^ (C * r) := fun c hc ↦
    Real.rpow_le_rpow_of_exponent_le (by linarith) (mul_le_mul_of_nonneg_right hc hr_pos.le)
  have hpow1 := hpow C₁ (by simp only [C]; linarith [le_max_right K₁ C₁])
  have hpow2 := hpow C₂ (by simp only [C]; linarith [le_max_right K₁ C₁])
  have hK1_le : K₁ ≤ max K₁ C₁ := le_max_left _ _
  calc circleArcIntegral r (fun z ↦ keyholeArcIntegral n (F z)) =
        circleArcIntegral r (fun z ↦ gamma1ArcIntegral n (F z)) +
          circleArcIntegral r (fun z ↦ gamma2ArcIntegral n (F z)) := hsplit
    _ ≤ max K₁ C₁ * poissonProb (Real.log n) (k - 1) * (r + 1) ^ (C * r) *
          (Real.log n / ((n : ℝ) * (k : ℝ))) +
        C₂ * poissonProb (Real.log n) (k - 1) * (r + 1) ^ (C * r) *
          (Real.log n / ((n : ℝ) * (k : ℝ))) :=
      add_le_add (le_trans hI1 (by gcongr)) (le_trans hI2 (by gcongr))
    _ = C * poissonProb (Real.log n) (k - 1) * (r + 1) ^ (C * r) *
          (Real.log n / ((n : ℝ) * (k : ℝ))) := by simp only [C]; ring

end Papers.arxiv_2008_05778

end
