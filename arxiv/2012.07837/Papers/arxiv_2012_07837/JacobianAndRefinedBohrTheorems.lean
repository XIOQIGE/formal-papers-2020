module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Vasudevarao Allu,
   Himadri Halder, "Improved Bohr inequalities for certain class of harmonic univalent
   functions", arXiv:2012.07837, https://arxiv.org/abs/2012.07837v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BohrInequality.Basic
public import Papers.arxiv_2012_07837.BohrCommon

import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Derivative, Jacobian, and Refined Bohr Inequalities

Establishes the sharp Bohr-type derivative inequality of Liu–Shang–Xu for holomorphic self-maps of
the open unit disc up to radius $(\sqrt{17} - 3)/4$ together with its harmonic Jacobian analogue
and refined quadratic-tail Bohr inequality for normalized harmonic mappings
$f \in \mathcal{P}_{\mathcal{H}}^0(M)$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_07837.liuShangXuRadius`,
  `Papers.arxiv_2012_07837.liu_shang_xu_bohr_deriv_le_one`,
  `Papers.arxiv_2012_07837.liu_shang_xu_bohr_deriv_sharp`: sharp Bohr-type derivative radius
  $(\sqrt{17} - 3)/4$, general inequality on `Complex.IsUnitDiscSelfMap`, and sharpness on
  `(liuShangXuRadius, 1)`.
* `Papers.arxiv_2012_07837.jacobianBohrRadiusFn`,
  `Papers.arxiv_2012_07837.jacobianBohrRadius`,
  `Papers.arxiv_2012_07837.theorem_2_16`,
  `Papers.arxiv_2012_07837.theorem_2_16_sharp`: Jacobian Bohr-type radius equation, sharp
  radius, general inequality, and sharpness analysis.
* `Papers.arxiv_2012_07837.refinedBohrRadiusFn`,
  `Papers.arxiv_2012_07837.refinedBohrRadius`,
  `Papers.arxiv_2012_07837.theorem_2_19`,
  `Papers.arxiv_2012_07837.theorem_2_19_sharp`: refined Bohr radius equation, sharp radius,
  general inequality, and sharpness analysis.

## Source correspondence

* `Ahamed-Allu-Halder-P2.tex` (`arXiv:2012.07837v1`):
  - Theorem 4.4 (, Liu–Shang–Xu 2018): `liuShangXuRadius`,
    `liu_shang_xu_bohr_deriv_le_one`, `liu_shang_xu_bohr_deriv_sharp`.
  - Theorem 4.5, , : `jacobianBohrRadiusFn`,
    `jacobianBohrRadius`, `jacobianBohrRadius_spec`, `theorem_2_16`, `theorem_2_16_sharp`.
  - Theorem 4.1, , : `refinedBohrRadiusFn`,
    `refinedBohrRadius`, `refinedBohrRadius_spec`, `theorem_2_19`, `theorem_2_19_sharp`.

## Formalization Notes

* Omitted right-hand constant in Theorem 4.4: the displayed inequality prints
  $|f(z)| + |f'(z)||z| + \sum_{n=2}^\infty |a_n||z|^n \le$ without the upper bound $1$;
  `liu_shang_xu_bohr_deriv_le_one` formalizes the bound $\le 1$ of Liu–Shang–Xu (2018).
* Equation  and tail lower index in Theorem 4.1:
   writes unsquared $\frac{2M}{n(n-1)}$ instead of
  $\left(\frac{2M}{n(n-1)}\right)^2$ on $2 \le n \le t$ and starts the subtracted finite sum at
  $n = 1$ (where $n(n - 1) = 0$) instead of $n = 2$, while  writes $n = t + 1$
  (whose $n = 1$ term when $t = 0$ has factor $n(n - 1) = 0$, normalized here to
  $\max(2, t + 1)$).
* Parameter bound $M < \frac{1}{2(2\ln 2 - 1)}$: Theorem 4.5 and Theorem 4.1 require $0 < M <
  \frac{1}{2(2\ln 2 - 1)}$ (`criticalMUpper`) for existence of
  a root in $(0, 1)$ (with integer exponents $p \ge 1$ and $N \ge 1$ made explicit in
  `theorem_2_16`).
* Univalence and sharpness threshold $M \le \frac{1}{2\ln 2}$: `extremalFunction M` attains
  equality at the stated radius for $0 < M \le \frac{1}{2\ln 2}$ (`criticalMUnivalent`), whereas
  for $\frac{1}{2\ln 2} < M < \frac{1}{2(2\ln 2 - 1)}$ it is non-univalent and satisfies strict
  inequality (`theorem_2_16_sharp`, `theorem_2_19_sharp`).
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2012_07837

/-! ### Liu–Shang–Xu Bohr-Type Derivative Radius -/

/-- Sharp Bohr-type derivative radius $(\sqrt{17} - 3) / 4$ for holomorphic self-maps of the open
unit disc. -/
noncomputable def liuShangXuRadius : ℝ :=
  (Real.sqrt 17 - 3) / 4

lemma liuShangXuRadius_def : liuShangXuRadius = (Real.sqrt 17 - 3) / 4 := rfl

private lemma liuShangXuRadius_pos : 0 < liuShangXuRadius := by
  rw [liuShangXuRadius_def]
  have h3 : (3 : ℝ) < Real.sqrt 17 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma liuShangXuRadius_lt_one_third : liuShangXuRadius < 1 / 3 := by
  rw [liuShangXuRadius_def]
  have h17 : Real.sqrt 17 < 13 / 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13 / 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma two_mul_sq_add_three_mul_sub_one_eq (r : ℝ) :
    2 * r ^ 2 + 3 * r - 1 =
      2 * (r - liuShangXuRadius) * (r + (Real.sqrt 17 + 3) / 4) := by
  rw [liuShangXuRadius_def]
  have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  calc
    2 * r ^ 2 + 3 * r - 1 = 2 * r ^ 2 + 3 * r + (9 - 17) / 8 := by ring
    _ = 2 * r ^ 2 + 3 * r + (9 - Real.sqrt 17 ^ 2) / 8 := by rw [hsq]
    _ = 2 * (r - (Real.sqrt 17 - 3) / 4) * (r + (Real.sqrt 17 + 3) / 4) := by ring

private lemma hasDerivAt_bohrExtremal_neg_ofReal {a r : ℝ} (hr0 : 0 ≤ r) (ha0 : 0 ≤ a) :
    HasDerivAt (Complex.bohrExtremal a)
      (-(((1 - a ^ 2) / (1 + r * a) ^ 2 : ℝ) : ℂ)) (-(r : ℂ)) := by
  rw [Complex.bohrExtremal_def]
  have hden_pos : 0 < 1 + r * a := by positivity
  have heq : (1 : ℂ) - (a : ℂ) * (-(r : ℂ)) = ((1 + r * a : ℝ) : ℂ) := by push_cast; ring
  have hne : ((1 + r * a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
  have hden_ne : (1 : ℂ) - (a : ℂ) * (-(r : ℂ)) ≠ 0 := heq ▸ hne
  have hnum : HasDerivAt (fun z : ℂ ↦ (a : ℂ) - z) (-1) (-(r : ℂ)) := by
    simpa using (hasDerivAt_id (-(r : ℂ))).const_sub (a : ℂ)
  have hden : HasDerivAt (fun z : ℂ ↦ (1 : ℂ) - (a : ℂ) * z) (-(a : ℂ)) (-(r : ℂ)) := by
    simpa using ((hasDerivAt_id (-(r : ℂ))).const_mul (a : ℂ)).const_sub (1 : ℂ)
  refine (hnum.div hden hden_ne).congr_deriv ?_
  rw [heq]
  push_cast
  field_simp [hne]
  ring

/-- Bohr-type derivative inequality of Liu–Shang–Xu: for every holomorphic self-map $f$ of the
open unit disc $\mathbb{D}$ and every $z$ with $\|z\| \le (\sqrt{17} - 3) / 4$,
$\|f z\| + \|f'(z)\| \|z\| + \sum_{k=0}^\infty \|a_{k+2}\| \|z\|^{k+2} \le 1$. -/
theorem liu_shang_xu_bohr_deriv_le_one {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f) {z : ℂ}
    (hz : ‖z‖ ≤ liuShangXuRadius) :
    ‖f z‖ + ‖deriv f z‖ * ‖z‖ +
      (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 2)‖ * ‖z‖ ^ (k + 2)) ≤ 1 := by
  set r : ℝ := ‖z‖
  set a : ℝ := ‖f 0‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr_lt3 : r < 1 / 3 := hz.trans_lt liuShangXuRadius_lt_one_third
  have hr1 : r < 1 := by linarith
  have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hr1
  have ha0 : 0 ≤ a := norm_nonneg (f 0)
  have ha1 : a < 1 := hf.norm_apply_zero_lt_one
  set u : ℝ := ‖f z‖
  set B : ℝ := (r + a) / (1 + r * a)
  have h1ra : 0 < 1 + r * a := by positivity
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have hu1 : u < 1 := hf.norm_lt_one hz_ball
  have h1u2 : 0 < 1 - u ^ 2 := by nlinarith [norm_nonneg (f z)]
  have huB : u ≤ B := hf.norm_apply_le hz_ball
  have hB1 : B < 1 := by
    rw [div_lt_one h1ra]
    nlinarith
  have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hf.differentiableOn hf.mapsTo hz_ball
  have hderiv_le : ‖deriv f z‖ ≤ (1 - u ^ 2) / (1 - r ^ 2) := by
    rwa [div_le_div_iff₀ h1u2 h1r2, one_mul, ← le_div_iff₀ h1r2] at hsp
  have hstep1 : u + ‖deriv f z‖ * r ≤
      (r + a) / (1 + r * a) + r * (1 - a ^ 2) / (1 + r * a) ^ 2 := by
    have hmon : u + (1 - u ^ 2) / (1 - r ^ 2) * r ≤ B + (1 - B ^ 2) / (1 - r ^ 2) * r := by
      have hdiff : (B + (1 - B ^ 2) / (1 - r ^ 2) * r) - (u + (1 - u ^ 2) / (1 - r ^ 2) * r) =
          (B - u) * (1 - r ^ 2 - r * (B + u)) / (1 - r ^ 2) := by
        field_simp [h1r2.ne']; ring
      have hnum_nn : 0 ≤ (B - u) * (1 - r ^ 2 - r * (B + u)) :=
        mul_nonneg (sub_nonneg.mpr huB) (by nlinarith)
      linarith [div_nonneg hnum_nn h1r2.le]
    have hB_eq : B + (1 - B ^ 2) / (1 - r ^ 2) * r =
        (r + a) / (1 + r * a) + r * (1 - a ^ 2) / (1 + r * a) ^ 2 := by
      dsimp only [B]
      field_simp [h1ra.ne', h1r2.ne']
      ring
    linarith [mul_le_mul_of_nonneg_right hderiv_le hr0]
  have hs_tail : Summable fun k : ℕ ↦ ‖Complex.taylorCoeffAtZero f (k + 2)‖ * r ^ (k + 2) :=
    (summable_nat_add_iff 2).mpr
      (Complex.summable_norm_taylorCoeffAtZero_mul_pow hf.differentiableOn
        (by rw [abs_of_nonneg hr0]; exact hr1))
  have hs_geom : Summable fun k : ℕ ↦ ((1 - a ^ 2) * r ^ 2) * r ^ k :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left ((1 - a ^ 2) * r ^ 2)
  have htail : (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 2)‖ * r ^ (k + 2)) ≤
      (1 - a ^ 2) * r ^ 2 / (1 - r) := by
    refine (hs_tail.tsum_le_tsum (fun k ↦ ?_) hs_geom).trans_eq
      (by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv])
    have hw := hf.norm_taylorCoeffAtZero_le (k := k + 2) (by omega)
    rw [show r ^ (k + 2) = r ^ 2 * r ^ k by ring, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hw (sq_nonneg r)) (pow_nonneg hr0 k)
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hquad_le : 2 * r ^ 2 + 3 * r - 1 ≤ 0 := by
    rw [two_mul_sq_add_three_mul_sub_one_eq]
    have hpos_fac : 0 < r + (Real.sqrt 17 + 3) / 4 := by
      have hs17 : 0 < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos_fac.le
  set N : ℝ := (1 - r) * (2 * r - 1 + r ^ 2 * a) + (1 + a) * r ^ 2 * (1 + r * a) ^ 2
  have hN_le : N ≤ (1 + r ^ 2) * (2 * r ^ 2 + 3 * r - 1) := by
    have h1 : (1 - r) * (r ^ 2 * a) ≤ (1 - r) * r ^ 2 :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg r) ha1.le) h1r.le
    have h2 : (1 + r * a) ^ 2 ≤ (1 + r) ^ 2 :=
      pow_le_pow_left₀ h1ra.le (by nlinarith) 2
    have h3 : (1 + a) * r ^ 2 * (1 + r * a) ^ 2 ≤ 2 * r ^ 2 * (1 + r) ^ 2 := by
      calc
        (1 + a) * r ^ 2 * (1 + r * a) ^ 2 ≤ (1 + a) * r ^ 2 * (1 + r) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ 2 * r ^ 2 * (1 + r) ^ 2 := by
          nlinarith [sq_nonneg r, sq_nonneg (1 + r)]
    have hN1 : (1 - r) * (2 * r - 1 + r ^ 2) + 2 * r ^ 2 * (1 + r) ^ 2 =
        (1 + r ^ 2) * (2 * r ^ 2 + 3 * r - 1) := by ring
    dsimp only [N]
    linarith
  have hN_nonpos : N ≤ 0 := hN_le.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hquad_le)
  have hrat_id : (r + a) / (1 + r * a) + r * (1 - a ^ 2) / (1 + r * a) ^ 2 +
      (1 - a ^ 2) * r ^ 2 / (1 - r) - 1 =
      (1 - a) * N / ((1 + r * a) ^ 2 * (1 - r)) := by
    dsimp only [N]
    field_simp [h1ra.ne', h1r.ne']
    ring
  have hfrac_nonpos : (1 - a) * N / ((1 + r * a) ^ 2 * (1 - r)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr ha1).le hN_nonpos) (by positivity)
  linarith

/-- Sharpness of `liuShangXuRadius`: for every $r \in ((\sqrt{17} - 3) / 4, 1)$, there exist a
holomorphic self-map $f$ of $\mathbb{D}$ and $z \in \mathbb{C}$ with $\|z\| = r$ such that
$1 < \|f z\| + \|f'(z)\| \|z\| + \sum_{k=0}^\infty \|a_{k+2}\| \|z\|^{k+2}$. -/
theorem liu_shang_xu_bohr_deriv_sharp :
    ∀ r ∈ Ioo liuShangXuRadius 1, ∃ f : ℂ → ℂ, Complex.IsUnitDiscSelfMap f ∧
      ∃ z : ℂ, ‖z‖ = r ∧
        1 < ‖f z‖ + ‖deriv f z‖ * ‖z‖ +
          ∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 2)‖ * ‖z‖ ^ (k + 2) := by
  rintro r ⟨hr_gt, hr_lt⟩
  have hr0 : 0 < r := liuShangXuRadius_pos.trans hr_gt
  have h1r : 0 < 1 - r := sub_pos.mpr hr_lt
  have h1pr : 0 < 1 + r := by linarith
  have hquad_pos : 0 < 2 * r ^ 2 + 3 * r - 1 := by
    rw [two_mul_sq_add_three_mul_sub_one_eq]
    have hpos_fac : 0 < r + (Real.sqrt 17 + 3) / 4 := by
      have hs17 : 0 < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    exact mul_pos (by linarith) hpos_fac
  let Φ : ℝ → ℝ := fun a ↦
    (r - 1) / (1 + r * a) + r * (1 + a) / (1 + r * a) ^ 2 +
      (1 + a) * a * r ^ 2 / (1 - a * r)
  have hΦ_cont : ContinuousAt Φ 1 := by
    have hne1 : 1 + r * (1 : ℝ) ≠ 0 := by linarith
    have hne2 : (1 + r * (1 : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 hne1
    have hne3 : 1 - (1 : ℝ) * r ≠ 0 := by linarith
    exact (((continuousAt_const.div (continuous_const.add (continuous_const.mul continuous_id)
      ).continuousAt hne1).add
      ((continuous_const.mul (continuous_const.add continuous_id)).continuousAt.div
        (((continuous_const.add (continuous_const.mul continuous_id)).pow 2).continuousAt)
        hne2)).add
      ((((continuous_const.add continuous_id).mul continuous_id).mul continuous_const
        ).continuousAt.div
        (continuous_const.sub (continuous_id.mul continuous_const)).continuousAt hne3))
  have hΦ1_eq : Φ 1 = (1 + r ^ 2) * (2 * r ^ 2 + 3 * r - 1) / ((1 + r) ^ 2 * (1 - r)) := by
    dsimp only [Φ]
    field_simp [h1pr.ne', h1r.ne']
    ring
  have hΦ1_pos : 0 < Φ 1 := by
    rw [hΦ1_eq]
    exact div_pos (mul_pos (by positivity) hquad_pos) (by positivity)
  have hneBot : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot (1 : ℝ)
  obtain ⟨a, ⟨ha0, ha1⟩, hΦa⟩ := hneBot.nonempty_of_mem <|
    Filter.inter_mem (Ioo_mem_nhdsLT zero_lt_one)
      ((hΦ_cont.tendsto.mono_left nhdsWithin_le_nhds) (Ioi_mem_nhds hΦ1_pos))
  have ha_abs : |a| < 1 := by rw [abs_of_nonneg ha0.le]; exact ha1
  refine ⟨Complex.bohrExtremal a, Complex.isUnitDiscSelfMap_bohrExtremal ha_abs, -(r : ℂ), ?_, ?_⟩
  · rw [norm_neg, Complex.norm_of_nonneg hr0.le]
  · have hnorm_z : ‖-(r : ℂ)‖ = r := by rw [norm_neg, Complex.norm_of_nonneg hr0.le]
    rw [hnorm_z]
    have h1ra : 0 < 1 + r * a := by positivity
    have h1ar : 0 < 1 - a * r := by nlinarith
    have hfz : ‖Complex.bohrExtremal a (-(r : ℂ))‖ = (r + a) / (1 + r * a) := by
      have heq : Complex.bohrExtremal a (-(r : ℂ)) = (((r + a) / (1 + r * a) : ℝ) : ℂ) := by
        rw [Complex.bohrExtremal_apply]
        have hden : (1 : ℂ) - (a : ℂ) * (-(r : ℂ)) = ((1 + r * a : ℝ) : ℂ) := by push_cast; ring
        have hnum : (a : ℂ) - (-(r : ℂ)) = ((r + a : ℝ) : ℂ) := by push_cast; ring
        rw [hnum, hden, ← Complex.ofReal_div]
      rw [heq, Complex.norm_of_nonneg (by positivity)]
    have hdfz : ‖deriv (Complex.bohrExtremal a) (-(r : ℂ))‖ = (1 - a ^ 2) / (1 + r * a) ^ 2 := by
      rw [(hasDerivAt_bohrExtremal_neg_ofReal hr0.le ha0.le).deriv, norm_neg,
        Complex.norm_of_nonneg (div_nonneg (by nlinarith) (by positivity))]
    have htail : (∑' k : ℕ, ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 2)‖ *
        r ^ (k + 2)) = (1 - a ^ 2) * a * r ^ 2 / (1 - a * r) := by
      have hcongr : (fun k : ℕ ↦
          ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 2)‖ * r ^ (k + 2)) =
          fun k : ℕ ↦ ((1 - a ^ 2) * a * r ^ 2) * (a * r) ^ k := funext fun k ↦ by
        rw [show k + 2 = (k + 1) + 1 by omega,
          Complex.norm_taylorCoeffAtZero_bohrExtremal_succ ⟨ha0.le, ha1⟩ (k + 1)]
        ring
      rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by nlinarith),
        div_eq_mul_inv]
    rw [hfz, hdfz, htail]
    have hid : (r + a) / (1 + r * a) + (1 - a ^ 2) / (1 + r * a) ^ 2 * r +
        (1 - a ^ 2) * a * r ^ 2 / (1 - a * r) - 1 = (1 - a) * Φ a := by
      dsimp only [Φ]
      field_simp [h1ra.ne', h1ar.ne']
      ring
    linarith [mul_pos (sub_pos.mpr ha1) hΦa]

/-! ### Jacobian Bohr Radius -/

/-- Radial equation function for the Jacobian Bohr-type inequality of
$\mathcal{P}_{\mathcal{H}}^0(M)$:
$F_6(r) = (r + 2M(r + (1 - r)\ln(1 - r)))^p + (1 - 2M\ln(1 - r))r + 2M(r + (1 - r)\ln(1 - r)) +
\frac{4M^2}{1 - r^N}(r^2 + (1 - r^2)\ln(1 - r^2)) - (1 + 2M(1 - 2\ln 2))$. -/
noncomputable def jacobianBohrRadiusFn (M : ℝ) (p N : ℕ) (r : ℝ) : ℝ :=
  (radialUpperFn M r) ^ p + (1 - 2 * M * Real.log (1 - r)) * r +
    2 * M * (r + (1 - r) * Real.log (1 - r)) +
    4 * M ^ 2 / (1 - r ^ N) * (r ^ 2 + (1 - r ^ 2) * Real.log (1 - r ^ 2)) -
    (1 + 2 * M * (1 - 2 * Real.log 2))

lemma jacobianBohrRadiusFn_def (M : ℝ) (p N : ℕ) (r : ℝ) :
    jacobianBohrRadiusFn M p N r =
      (radialUpperFn M r) ^ p + (1 - 2 * M * Real.log (1 - r)) * r +
        2 * M * (r + (1 - r) * Real.log (1 - r)) +
        4 * M ^ 2 / (1 - r ^ N) * (r ^ 2 + (1 - r ^ 2) * Real.log (1 - r ^ 2)) -
        (1 + 2 * M * (1 - 2 * Real.log 2)) := rfl

private lemma jacobianBohrRadiusFn_zero (M : ℝ) {p : ℕ} (hp : 1 ≤ p) {N : ℕ} (hN : 1 ≤ N) :
    jacobianBohrRadiusFn M p N 0 = -(1 + 2 * M * (1 - 2 * Real.log 2)) := by
  simp [jacobianBohrRadiusFn, radialUpperFn_zero, zero_pow (by omega : p ≠ 0),
    zero_pow (by omega : N ≠ 0)]

private lemma continuousOn_jacobianBohrRadiusFn (M : ℝ) {N : ℕ} (hN : 1 ≤ N) (p : ℕ) :
    ContinuousOn (jacobianBohrRadiusFn M p N) (Ico 0 1) := by
  have hc1 : ContinuousOn (fun r : ℝ ↦ (radialUpperFn M r) ^ p) (Ico 0 1) :=
    (continuousOn_radialUpperFn M).pow p
  have hc2 : ContinuousOn (fun r : ℝ ↦ (1 - 2 * M * Real.log (1 - r)) * r) (Ico 0 1) := by
    intro r hr
    have hlog : ContinuousAt (fun t : ℝ ↦ Real.log (1 - t)) r :=
      (Real.continuousAt_log (sub_pos.mpr hr.2).ne').comp
        (continuous_const.sub continuous_id).continuousAt
    exact (((continuousAt_const.sub (continuousAt_const.mul hlog)).mul
      continuousAt_id)).continuousWithinAt
  have hc3 : ContinuousOn (fun r : ℝ ↦ 2 * M * (r + (1 - r) * Real.log (1 - r))) (Ico 0 1) :=
    continuousOn_const.mul (fun _ hr ↦
      (hasDerivAt_one_sub_mul_log hr.2).continuousAt.continuousWithinAt)
  have hc4 : ContinuousOn (fun r : ℝ ↦
      4 * M ^ 2 / (1 - r ^ N) * (r ^ 2 + (1 - r ^ 2) * Real.log (1 - r ^ 2))) (Ico 0 1) := by
    have ha : ContinuousOn (fun r : ℝ ↦ 4 * M ^ 2 / (1 - r ^ N)) (Ico 0 1) :=
      continuousOn_const.div (continuousOn_const.sub (continuous_pow N).continuousOn) fun r hr ↦
        sub_ne_zero.mpr (ne_of_gt (pow_lt_one₀ hr.1 hr.2 (by omega)))
    have hb : ContinuousOn (fun r : ℝ ↦ r ^ 2 + (1 - r ^ 2) * Real.log (1 - r ^ 2)) (Ico 0 1) := by
      have h1 : ContinuousOn (fun x : ℝ ↦ x + (1 - x) * Real.log (1 - x)) (Ico 0 1) :=
        fun _ hx ↦ (hasDerivAt_one_sub_mul_log hx.2).continuousAt.continuousWithinAt
      exact h1.comp (continuous_pow 2).continuousOn fun r hr ↦
        ⟨sq_nonneg r, pow_lt_one₀ hr.1 hr.2 two_ne_zero⟩
    exact ha.mul hb
  exact (((hc1.add hc2).add hc3).add hc4).sub continuousOn_const

private lemma strictMonoOn_jacobianBohrRadiusFn {M : ℝ} (hM : 0 < M) {p : ℕ} (hp : 1 ≤ p)
    {N : ℕ} (hN : 1 ≤ N) :
    StrictMonoOn (jacobianBohrRadiusFn M p N) (Ico 0 1) := by
  have hs1 := strictMonoOn_radialUpperFn hM
  intro r₁ hr₁ r₂ hr₂ hlt
  have hpow : (radialUpperFn M r₁) ^ p < (radialUpperFn M r₂) ^ p :=
    pow_lt_pow_left₀ (hs1 hr₁ hr₂ hlt) (radialUpperFn_nonneg hM hr₁.1 hr₁.2) (by omega)
  have hlog1 : Real.log (1 - r₁) ≤ 0 := Real.log_nonpos (by linarith [hr₁.2]) (by linarith [hr₁.1])
  have hlog_le : Real.log (1 - r₂) ≤ Real.log (1 - r₁) :=
    Real.log_le_log (sub_pos.mpr hr₂.2) (by linarith)
  have hder_le : 1 - 2 * M * Real.log (1 - r₁) ≤ 1 - 2 * M * Real.log (1 - r₂) := by nlinarith
  have hder_pos1 : 0 < 1 - 2 * M * Real.log (1 - r₁) := by nlinarith
  have hterm2 : (1 - 2 * M * Real.log (1 - r₁)) * r₁ ≤
      (1 - 2 * M * Real.log (1 - r₂)) * r₂ :=
    mul_le_mul hder_le hlt.le hr₁.1 (by linarith)
  have htail := tailLogSumFn_monoOn (by norm_num : 2 ≤ 2) hr₁ hr₂ hlt.le
  rw [tailLogSumFn_two, tailLogSumFn_two] at htail
  have hterm3 : 2 * M * (r₁ + (1 - r₁) * Real.log (1 - r₁)) ≤
      2 * M * (r₂ + (1 - r₂) * Real.log (1 - r₂)) := by nlinarith
  have hden_pos : 0 < 1 - r₂ ^ N := sub_pos.mpr (pow_lt_one₀ hr₂.1 hr₂.2 (by omega))
  have hden_le : 1 - r₂ ^ N ≤ 1 - r₁ ^ N := by
    have := pow_le_pow_left₀ hr₁.1 hlt.le N
    linarith
  have hinv_le : 4 * M ^ 2 / (1 - r₁ ^ N) ≤ 4 * M ^ 2 / (1 - r₂ ^ N) :=
    div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  have htail2_nn : 0 ≤ r₁ ^ 2 + (1 - r₁ ^ 2) * Real.log (1 - r₁ ^ 2) := by
    have h := tailLogSumFn_nonneg (by norm_num : 2 ≤ 2) (sq_nonneg r₁)
      (pow_lt_one₀ hr₁.1 hr₁.2 two_ne_zero)
    rwa [tailLogSumFn_two] at h
  have htail2_le : r₁ ^ 2 + (1 - r₁ ^ 2) * Real.log (1 - r₁ ^ 2) ≤
      r₂ ^ 2 + (1 - r₂ ^ 2) * Real.log (1 - r₂ ^ 2) := by
    have h := tailLogSumFn_monoOn (by norm_num : 2 ≤ 2)
      ⟨sq_nonneg r₁, pow_lt_one₀ hr₁.1 hr₁.2 two_ne_zero⟩
      ⟨sq_nonneg r₂, pow_lt_one₀ hr₂.1 hr₂.2 two_ne_zero⟩ (pow_le_pow_left₀ hr₁.1 hlt.le 2)
    rwa [tailLogSumFn_two, tailLogSumFn_two] at h
  have hterm4 : 4 * M ^ 2 / (1 - r₁ ^ N) * (r₁ ^ 2 + (1 - r₁ ^ 2) * Real.log (1 - r₁ ^ 2)) ≤
      4 * M ^ 2 / (1 - r₂ ^ N) * (r₂ ^ 2 + (1 - r₂ ^ 2) * Real.log (1 - r₂ ^ 2)) :=
    mul_le_mul hinv_le htail2_le htail2_nn (div_nonneg (by positivity) hden_pos.le)
  dsimp [jacobianBohrRadiusFn]
  linarith

private lemma exists_unique_root_jacobianBohrRadiusFn {M : ℝ} (hM : 0 < M)
    (hM_lt : M < criticalMUpper) {p : ℕ} (hp : 1 ≤ p) {N : ℕ} (hN : 1 ≤ N) :
    ∃! r ∈ Ioo (0 : ℝ) 1, jacobianBohrRadiusFn M p N r = 0 := by
  refine exists_unique_root_Ioo_of_tendsto_atTop
    (continuousOn_jacobianBohrRadiusFn M hN p)
    (strictMonoOn_jacobianBohrRadiusFn hM hp hN) ?_ ?_
  · rw [jacobianBohrRadiusFn_zero M hp hN]
    linarith [one_add_two_mul_one_sub_two_log_two_pos hM_lt]
  · have ht_log : Tendsto (fun r : ℝ ↦ (1 - 2 * M * Real.log (1 - r)) * r) (𝓝[<] 1) atTop := by
      have h1r : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨(continuous_const.sub continuous_id).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds |>.trans_eq (by simp),
          eventually_nhdsWithin_of_forall fun r hr ↦ sub_pos.mpr hr⟩
      have hneg_log : Tendsto (fun r : ℝ ↦ -Real.log (1 - r)) (𝓝[<] 1) atTop :=
        tendsto_neg_atTop_iff.mpr ((Real.tendsto_log_nhdsGT_zero.comp h1r).congr fun _ ↦ rfl)
      have hlin : Tendsto (fun r : ℝ ↦ 1 + 2 * M * (-Real.log (1 - r))) (𝓝[<] 1) atTop :=
        tendsto_const_nhds.add_atTop (hneg_log.const_mul_atTop (mul_pos two_pos hM))
      have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) :=
        continuous_id.continuousWithinAt.tendsto
      have hmul := hlin.atTop_mul_pos zero_lt_one hid
      refine hmul.congr fun r ↦ by ring
    have ht_bdd : ∃ C : ℝ, ∀ᶠ r in 𝓝[<] (1 : ℝ), C ≤ (radialUpperFn M r) ^ p +
        2 * M * (r + (1 - r) * Real.log (1 - r)) +
        4 * M ^ 2 / (1 - r ^ N) * (r ^ 2 + (1 - r ^ 2) * Real.log (1 - r ^ 2)) -
        (1 + 2 * M * (1 - 2 * Real.log 2)) := by
      refine ⟨-(1 + 2 * M * (1 - 2 * Real.log 2)), ?_⟩
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have h1 := pow_nonneg (radialUpperFn_nonneg hM hr.1.le hr.2) p
      have h2 := tailLogSumFn_nonneg (by norm_num : 2 ≤ 2) hr.1.le hr.2
      rw [tailLogSumFn_two] at h2
      have h3 := tailLogSumFn_nonneg (by norm_num : 2 ≤ 2) (sq_nonneg r)
        (pow_lt_one₀ hr.1.le hr.2 two_ne_zero)
      rw [tailLogSumFn_two] at h3
      have hden : 0 < 1 - r ^ N := sub_pos.mpr (pow_lt_one₀ hr.1.le hr.2 (by omega))
      have h4 : 0 ≤ 4 * M ^ 2 / (1 - r ^ N) * (r ^ 2 + (1 - r ^ 2) * Real.log (1 - r ^ 2)) :=
        mul_nonneg (div_nonneg (by positivity) hden.le) h3
      linarith [mul_nonneg (mul_pos two_pos hM).le h2]
    obtain ⟨C, hC⟩ := ht_bdd
    rw [Filter.tendsto_atTop] at ht_log ⊢
    intro b
    filter_upwards [ht_log (b - C), hC] with r hr1 hr2
    dsimp [jacobianBohrRadiusFn]
    linarith

/-- The Jacobian Bohr-type radius $r_{p, N}(M)$, defined as the infimum of roots of
`jacobianBohrRadiusFn M p N` in $(0, 1)$ (and equal to the unique root in $(0, 1)$ when
$0 < M < \frac{1}{2(2\ln 2 - 1)}$, $p \ge 1$, and $N \ge 1$). -/
noncomputable def jacobianBohrRadius (M : ℝ) (p N : ℕ) : ℝ :=
  sInf {r ∈ Ioo (0 : ℝ) 1 | jacobianBohrRadiusFn M p N r = 0}

lemma jacobianBohrRadius_def (M : ℝ) (p N : ℕ) :
    jacobianBohrRadius M p N =
      sInf {r ∈ Ioo (0 : ℝ) 1 | jacobianBohrRadiusFn M p N r = 0} := rfl

/-- Existence, $(0, 1)$-membership, and uniqueness of `jacobianBohrRadius M p N` as a root of
`jacobianBohrRadiusFn M p N` on $(0, 1)$ when $0 < M < \frac{1}{2(2\ln 2 - 1)}$, $p \ge 1$, and
$N \ge 1$. -/
lemma jacobianBohrRadius_spec {M : ℝ} (hM : 0 < M) (hM_lt : M < criticalMUpper)
    {p : ℕ} (hp : 1 ≤ p) {N : ℕ} (hN : 1 ≤ N) :
    jacobianBohrRadius M p N ∈ Ioo (0 : ℝ) 1 ∧
      jacobianBohrRadiusFn M p N (jacobianBohrRadius M p N) = 0 ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, jacobianBohrRadiusFn M p N r = 0 → r = jacobianBohrRadius M p N :=
  sInf_root_eq_unique (exists_unique_root_jacobianBohrRadiusFn hM hM_lt hp hN)

/-- Jacobian Bohr-type inequality for $f \in \mathcal{P}_{\mathcal{H}}^0(M)$: if
$M < \frac{1}{2(2\ln 2 - 1)}$, $p \ge 1$, and $N \ge 1$, then
$\|f z\|^p + \sqrt{|J_f(z)|} \|z\| + \sum_{k=0}^\infty (\|a_{k+2}\| + \|b_{k+2}\|) \|z\|^{k+2} +
\frac{1}{1 - \|z\|^N} \sum_{k=0}^\infty (k + 2)(k + 1)(\|a_{k+2}\| + \|b_{k+2}\|)^2
\|z\|^{2(k+2)} \le d(f(0), \partial f(\mathbb{D}))$ whenever $\|z\| \le r_{p, N}(M)$. -/
theorem theorem_2_16 {M : ℝ} (hM_lt : M < criticalMUpper) {p : ℕ} (hp : 1 ≤ p)
    {N : ℕ} (hN : 1 ≤ N) {f : ℂ → ℂ} (hf : IsInHarmonicClassP0 M f) {z : ℂ}
    (hz : ‖z‖ ≤ jacobianBohrRadius M p N) :
    ‖f z‖ ^ p + Real.sqrt |Complex.complexJacobian f z| * ‖z‖ +
      (∑' k : ℕ, (‖analyticCoeff f (k + 2)‖ + ‖coanalyticCoeff f (k + 2)‖) * ‖z‖ ^ (k + 2)) +
      (1 / (1 - ‖z‖ ^ N)) * (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
        (‖analyticCoeff f (k + 2)‖ + ‖coanalyticCoeff f (k + 2)‖) ^ 2 * ‖z‖ ^ (2 * (k + 2))) ≤
      distFromOriginToFrontier f := by
  obtain ⟨hr_mem, hFr, _⟩ := jacobianBohrRadius_spec hf.pos hM_lt hp hN
  have hz1 : ‖z‖ < 1 := hz.trans_lt hr_mem.2
  have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz1
  have hz_nn : 0 ≤ ‖z‖ := norm_nonneg z
  have hnorm_p : ‖f z‖ ^ p ≤ (radialUpperFn M ‖z‖) ^ p :=
    pow_le_pow_left₀ (norm_nonneg _) (hf.norm_le hz_ball) p
  have hjac : Real.sqrt |Complex.complexJacobian f z| * ‖z‖ ≤
      (1 - 2 * M * Real.log (1 - ‖z‖)) * ‖z‖ := by
    have h1 := hf.abs_complexJacobian_le hz_ball
    have hpos : 0 ≤ 1 - 2 * M * Real.log (1 - ‖z‖) := by
      have hlog : Real.log (1 - ‖z‖) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      nlinarith [hf.pos]
    have hsqrt : Real.sqrt |Complex.complexJacobian f z| ≤ 1 - 2 * M * Real.log (1 - ‖z‖) := by
      rw [← Real.sqrt_sq hpos]
      exact Real.sqrt_le_sqrt h1
    exact mul_le_mul_of_nonneg_right hsqrt hz_nn
  have htail1 := hf.tail_coeff_sum_le (by norm_num : 2 ≤ 2) hz_nn hz1
  rw [tailLogSumFn_two] at htail1
  have hz2_lt : ‖z‖ ^ 2 < 1 := pow_lt_one₀ hz_nn hz1 two_ne_zero
  have hsum_rhs := (hasSum_tailLogSumFn (by norm_num : 2 ≤ 2)
    (by rw [abs_of_nonneg (sq_nonneg ‖z‖)]; exact hz2_lt)).mul_left (4 * M ^ 2)
  rw [tailLogSumFn_two] at hsum_rhs
  have hs_lhs : Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
      (‖analyticCoeff f (k + 2)‖ + ‖coanalyticCoeff f (k + 2)‖) ^ 2 * ‖z‖ ^ (2 * (k + 2)) := by
    have h := (summable_nat_add_iff 2).mpr
      (summable_nat_mul_pred_mul_norm_coeff_add_sq_mul_pow f (sq_nonneg ‖z‖) hz2_lt)
    exact h.congr fun k ↦ by rw [← pow_mul, mul_comm 2 (k + 2)]
  have htail2_sum : (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
      (‖analyticCoeff f (k + 2)‖ + ‖coanalyticCoeff f (k + 2)‖) ^ 2 * ‖z‖ ^ (2 * (k + 2))) ≤
      4 * M ^ 2 * (‖z‖ ^ 2 + (1 - ‖z‖ ^ 2) * Real.log (1 - ‖z‖ ^ 2)) := by
    rw [← hsum_rhs.tsum_eq]
    refine hs_lhs.tsum_le_tsum (fun k ↦ ?_) hsum_rhs.summable
    have hcoeff := hf.norm_analyticCoeff_add_norm_coanalyticCoeff_le (n := k + 2) (by omega)
    have hden_pos : 0 < ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) := by
      have : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
      nlinarith
    have hsq : ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
        (‖analyticCoeff f (k + 2)‖ + ‖coanalyticCoeff f (k + 2)‖) ^ 2 ≤
        4 * M ^ 2 / (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1)) := by
      have h1 := pow_le_pow_left₀ (by positivity) hcoeff 2
      have h2 := mul_le_mul_of_nonneg_left h1 hden_pos.le
      refine h2.trans_eq ?_
      field_simp [hden_pos.ne']
      ring
    have hpow : (‖z‖ ^ 2) ^ (k + 2) = ‖z‖ ^ (2 * (k + 2)) := by rw [← pow_mul]
    rw [← hpow]
    calc
      ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
          (‖analyticCoeff f (k + 2)‖ + ‖coanalyticCoeff f (k + 2)‖) ^ 2 * (‖z‖ ^ 2) ^ (k + 2)
        ≤ (4 * M ^ 2 / (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1))) * (‖z‖ ^ 2) ^ (k + 2) :=
          mul_le_mul_of_nonneg_right hsq (pow_nonneg (sq_nonneg _) _)
      _ = 4 * M ^ 2 *
            ((‖z‖ ^ 2) ^ (k + 2) / (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1))) := by ring
  have hden_pos : 0 < 1 - ‖z‖ ^ N := sub_pos.mpr (pow_lt_one₀ hz_nn hz1 (by omega))
  have htail2 : (1 / (1 - ‖z‖ ^ N)) *
      (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
        (‖analyticCoeff f (k + 2)‖ + ‖coanalyticCoeff f (k + 2)‖) ^ 2 * ‖z‖ ^ (2 * (k + 2))) ≤
      4 * M ^ 2 / (1 - ‖z‖ ^ N) * (‖z‖ ^ 2 + (1 - ‖z‖ ^ 2) * Real.log (1 - ‖z‖ ^ 2)) := by
    have h1 := mul_le_mul_of_nonneg_left htail2_sum (one_div_nonneg.mpr hden_pos.le)
    refine h1.trans_eq (by ring)
  have hle0 : jacobianBohrRadiusFn M p N ‖z‖ ≤ 0 :=
    le_root_implies_nonpos (strictMonoOn_jacobianBohrRadiusFn hf.pos hp hN) hr_mem hFr hz_nn hz
  dsimp [jacobianBohrRadiusFn] at hle0
  have hdist := hf.one_add_two_mul_one_sub_two_log_two_le_distFromOriginToFrontier
  linarith

/-- Sharpness of `jacobianBohrRadius M p N` for $0 < M < \frac{1}{2(2\ln 2 - 1)}$, $p \ge 1$, and
$N \ge 1$: when $M \le \frac{1}{2\ln 2}$, `extremalFunction M` attains equality at $r_{p, N}(M)$
and exceeds $d(0, \partial f_M(\mathbb{D}))$ for every $r \in (r_{p, N}(M), 1)$; when
$M > \frac{1}{2\ln 2}$, `extremalFunction M` satisfies strict inequality at $r_{p, N}(M)$. -/
theorem theorem_2_16_sharp {M : ℝ} (hM : 0 < M) (hM_lt : M < criticalMUpper)
    {p : ℕ} (hp : 1 ≤ p) {N : ℕ} (hN : 1 ≤ N) :
    (M ≤ criticalMUnivalent →
      let rstar := jacobianBohrRadius M p N
      (‖extremalFunction M (rstar : ℂ)‖ ^ p +
        Real.sqrt |Complex.complexJacobian (extremalFunction M) (rstar : ℂ)| * rstar +
        (∑' k : ℕ, (‖analyticCoeff (extremalFunction M) (k + 2)‖ +
          ‖coanalyticCoeff (extremalFunction M) (k + 2)‖) * rstar ^ (k + 2)) +
        (1 / (1 - rstar ^ N)) * (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
          (‖analyticCoeff (extremalFunction M) (k + 2)‖ +
            ‖coanalyticCoeff (extremalFunction M) (k + 2)‖) ^ 2 * rstar ^ (2 * (k + 2))) =
          distFromOriginToFrontier (extremalFunction M)) ∧
      ∀ r ∈ Ioo rstar 1,
        distFromOriginToFrontier (extremalFunction M) <
          ‖extremalFunction M (r : ℂ)‖ ^ p +
            Real.sqrt |Complex.complexJacobian (extremalFunction M) (r : ℂ)| * r +
            (∑' k : ℕ, (‖analyticCoeff (extremalFunction M) (k + 2)‖ +
              ‖coanalyticCoeff (extremalFunction M) (k + 2)‖) * r ^ (k + 2)) +
            (1 / (1 - r ^ N)) * (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
              (‖analyticCoeff (extremalFunction M) (k + 2)‖ +
                ‖coanalyticCoeff (extremalFunction M) (k + 2)‖) ^ 2 * r ^ (2 * (k + 2)))) ∧
    (criticalMUnivalent < M →
      let rstar := jacobianBohrRadius M p N
      ‖extremalFunction M (rstar : ℂ)‖ ^ p +
        Real.sqrt |Complex.complexJacobian (extremalFunction M) (rstar : ℂ)| * rstar +
        (∑' k : ℕ, (‖analyticCoeff (extremalFunction M) (k + 2)‖ +
          ‖coanalyticCoeff (extremalFunction M) (k + 2)‖) * rstar ^ (k + 2)) +
        (1 / (1 - rstar ^ N)) * (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
          (‖analyticCoeff (extremalFunction M) (k + 2)‖ +
            ‖coanalyticCoeff (extremalFunction M) (k + 2)‖) ^ 2 * rstar ^ (2 * (k + 2))) <
          distFromOriginToFrontier (extremalFunction M)) := by
  obtain ⟨hr_mem, hFr, _⟩ := jacobianBohrRadius_spec hM hM_lt hp hN
  have hval : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      ‖extremalFunction M (r : ℂ)‖ ^ p +
        Real.sqrt |Complex.complexJacobian (extremalFunction M) (r : ℂ)| * r +
        (∑' k : ℕ, (‖analyticCoeff (extremalFunction M) (k + 2)‖ +
          ‖coanalyticCoeff (extremalFunction M) (k + 2)‖) * r ^ (k + 2)) +
        (1 / (1 - r ^ N)) * (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
          (‖analyticCoeff (extremalFunction M) (k + 2)‖ +
            ‖coanalyticCoeff (extremalFunction M) (k + 2)‖) ^ 2 * r ^ (2 * (k + 2))) =
        (radialUpperFn M r) ^ p + (1 - 2 * M * Real.log (1 - r)) * r +
          2 * M * (r + (1 - r) * Real.log (1 - r)) +
          4 * M ^ 2 / (1 - r ^ N) * (r ^ 2 + (1 - r ^ 2) * Real.log (1 - r ^ 2)) := by
    intro r hr0 hr1
    have hnorm := norm_extremalFunction_ofReal hM hr0 hr1
    have hjac : Real.sqrt |Complex.complexJacobian (extremalFunction M) (r : ℂ)| =
        1 - 2 * M * Real.log (1 - r) := by
      have h1 := (norm_deriv_extremalFunction_ofReal hM hr0 hr1).2
      have hlog : Real.log (1 - r) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      have hnn : 0 ≤ 1 - 2 * M * Real.log (1 - r) := by nlinarith [hM, hlog]
      rw [h1, Real.sqrt_sq hnn]
    have htail1 := tsum_tail_extremalFunction hM (by norm_num : 2 ≤ 2) hr0 hr1
    rw [tailLogSumFn_two] at htail1
    have htail2 : (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
        (‖analyticCoeff (extremalFunction M) (k + 2)‖ +
          ‖coanalyticCoeff (extremalFunction M) (k + 2)‖) ^ 2 * r ^ (2 * (k + 2))) =
        4 * M ^ 2 * (r ^ 2 + (1 - r ^ 2) * Real.log (1 - r ^ 2)) := by
      have hr2 : r ^ 2 < 1 := pow_lt_one₀ hr0 hr1 two_ne_zero
      have hsum_rhs := (hasSum_tailLogSumFn (by norm_num : 2 ≤ 2)
        (by rw [abs_of_nonneg (sq_nonneg r)]; exact hr2)).mul_left (4 * M ^ 2)
      rw [tailLogSumFn_two] at hsum_rhs
      rw [← hsum_rhs.tsum_eq]
      refine tsum_congr fun k ↦ ?_
      rw [norm_analyticCoeff_add_norm_coanalyticCoeff_extremalFunction hM (by omega)]
      have hden_ne : ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) ≠ 0 := by
        have : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
        nlinarith
      have hpow : (r ^ 2) ^ (k + 2) = r ^ (2 * (k + 2)) := by rw [← pow_mul]
      rw [← hpow]
      field_simp [hden_ne]
      ring
    rw [hnorm, hjac, htail1, htail2]; ring
  refine ⟨fun hM_le ↦ ?_, fun hM_gt ↦ ?_⟩
  · dsimp only
    have hdist : distFromOriginToFrontier (extremalFunction M) = 1 + 2 * M * (1 - 2 * Real.log 2) :=
      distFromOriginToFrontier_extremalFunction hM hM_le
    refine ⟨?_, fun r hr ↦ ?_⟩
    · rw [hval hr_mem.1.le hr_mem.2, hdist]
      dsimp [jacobianBohrRadiusFn] at hFr
      linarith
    · rw [hval (hr_mem.1.le.trans hr.1.le) hr.2, hdist]
      have hgt : jacobianBohrRadiusFn M p N (jacobianBohrRadius M p N) <
          jacobianBohrRadiusFn M p N r :=
        strictMonoOn_jacobianBohrRadiusFn hM hp hN ⟨hr_mem.1.le, hr_mem.2⟩
          ⟨hr_mem.1.le.trans hr.1.le, hr.2⟩ hr.1
      rw [hFr] at hgt
      dsimp [jacobianBohrRadiusFn] at hgt
      linarith
  · dsimp only
    rw [hval hr_mem.1.le hr_mem.2]
    dsimp [jacobianBohrRadiusFn] at hFr
    have hdist := (isInHarmonicClassP0_extremalFunction hM
      ).one_add_two_mul_one_sub_two_log_two_lt_distFromOriginToFrontier hM_gt
    linarith

/-! ### Refined Bohr Radius -/

/-- Radial equation function for the refined Bohr inequality of $\mathcal{P}_{\mathcal{H}}^0(M)$
with $t = \lfloor (N - 1)/2 \rfloor$:
$F_7(r) = (r + 2M(r + (1 - r)\ln(1 - r)))^p + 2M T_N(r) +
\sum_{n=2}^t \left(\frac{2M}{n(n-1)}\right)^2 \frac{r^N}{1 - r} +
\frac{4M^2}{1 - r} T_{\max(2, t+1)}(r^2) - (1 + 2M(1 - 2\ln 2))$. -/
noncomputable def refinedBohrRadiusFn (M : ℝ) (p N : ℕ) (r : ℝ) : ℝ :=
  let t := (N - 1) / 2
  (radialUpperFn M r) ^ p + 2 * M * tailLogSumFn N r +
    (∑ n ∈ Finset.Icc 2 t, (2 * M / ((n : ℝ) * ((n : ℝ) - 1))) ^ 2) * (r ^ N / (1 - r)) +
    4 * M ^ 2 / (1 - r) * tailLogSumFn (max 2 (t + 1)) (r ^ 2) -
    (1 + 2 * M * (1 - 2 * Real.log 2))

lemma refinedBohrRadiusFn_def (M : ℝ) (p N : ℕ) (r : ℝ) :
    refinedBohrRadiusFn M p N r =
      let t := (N - 1) / 2
      (radialUpperFn M r) ^ p + 2 * M * tailLogSumFn N r +
        (∑ n ∈ Finset.Icc 2 t, (2 * M / ((n : ℝ) * ((n : ℝ) - 1))) ^ 2) * (r ^ N / (1 - r)) +
        4 * M ^ 2 / (1 - r) * tailLogSumFn (max 2 (t + 1)) (r ^ 2) -
        (1 + 2 * M * (1 - 2 * Real.log 2)) := rfl

private lemma refinedBohrRadiusFn_zero (M : ℝ) {p : ℕ} (hp : 1 ≤ p) {N : ℕ} (hN : 2 ≤ N) :
    refinedBohrRadiusFn M p N 0 = -(1 + 2 * M * (1 - 2 * Real.log 2)) := by
  simp [refinedBohrRadiusFn, radialUpperFn_zero, tailLogSumFn_zero, zero_pow (by omega : p ≠ 0),
    zero_pow (by omega : N ≠ 0)]

private lemma continuousOn_refinedBohrRadiusFn (M : ℝ) (p N : ℕ) :
    ContinuousOn (refinedBohrRadiusFn M p N) (Ico 0 1) := by
  let t := (N - 1) / 2
  have hc1 : ContinuousOn (fun r : ℝ ↦ (radialUpperFn M r) ^ p) (Ico 0 1) :=
    (continuousOn_radialUpperFn M).pow p
  have hc2 : ContinuousOn (fun r : ℝ ↦ 2 * M * tailLogSumFn N r) (Ico 0 1) :=
    continuousOn_const.mul (continuousOn_tailLogSumFn N)
  have hc3 : ContinuousOn (fun r : ℝ ↦
      (∑ n ∈ Finset.Icc 2 t, (2 * M / ((n : ℝ) * ((n : ℝ) - 1))) ^ 2) * (r ^ N / (1 - r)))
      (Ico 0 1) :=
    continuousOn_const.mul ((continuous_pow N).continuousOn.div
      (continuousOn_const.sub continuous_id.continuousOn) fun (_ : ℝ) hr ↦
        (sub_pos.mpr hr.2).ne')
  have hc4 : ContinuousOn (fun r : ℝ ↦
      4 * M ^ 2 / (1 - r) * tailLogSumFn (max 2 (t + 1)) (r ^ 2)) (Ico 0 1) := by
    have ha : ContinuousOn (fun r : ℝ ↦ 4 * M ^ 2 / (1 - r)) (Ico 0 1) :=
      continuousOn_const.div (continuousOn_const.sub continuous_id.continuousOn)
        fun _ (hr : _ ∈ Ico (0 : ℝ) 1) ↦ (sub_pos.mpr hr.2).ne'
    have hb : ContinuousOn (fun r : ℝ ↦ tailLogSumFn (max 2 (t + 1)) (r ^ 2)) (Ico 0 1) :=
      (continuousOn_tailLogSumFn (max 2 (t + 1))).comp (continuous_pow 2).continuousOn
        fun r hr ↦ ⟨sq_nonneg r, pow_lt_one₀ hr.1 hr.2 two_ne_zero⟩
    exact ha.mul hb
  exact (((hc1.add hc2).add hc3).add hc4).sub continuousOn_const

/-- Strict monotonicity of `refinedBohrRadiusFn M p N` on $[0, 1)$ for $M > 0$, $p \ge 1$, and
$N \ge 2$. -/
lemma strictMonoOn_refinedBohrRadiusFn {M : ℝ} (hM : 0 < M) {p : ℕ} (hp : 1 ≤ p)
    {N : ℕ} (hN : 2 ≤ N) :
    StrictMonoOn (refinedBohrRadiusFn M p N) (Ico 0 1) := by
  let t := (N - 1) / 2
  have hs1 := strictMonoOn_radialUpperFn hM
  intro r₁ hr₁ r₂ hr₂ hlt
  have hpow : (radialUpperFn M r₁) ^ p < (radialUpperFn M r₂) ^ p :=
    pow_lt_pow_left₀ (hs1 hr₁ hr₂ hlt) (radialUpperFn_nonneg hM hr₁.1 hr₁.2) (by omega)
  have htail1 := tailLogSumFn_monoOn hN hr₁ hr₂ hlt.le
  have hden2 : 0 < 1 - r₂ := sub_pos.mpr hr₂.2
  have hdiv_le : r₁ ^ N / (1 - r₁) ≤ r₂ ^ N / (1 - r₂) :=
    div_le_div₀ (pow_nonneg hr₂.1 N) (pow_le_pow_left₀ hr₁.1 hlt.le N) hden2 (by linarith)
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 2 t, (2 * M / ((n : ℝ) * ((n : ℝ) - 1))) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hinv_le : 4 * M ^ 2 / (1 - r₁) ≤ 4 * M ^ 2 / (1 - r₂) :=
    div_le_div_of_nonneg_left (by positivity) hden2 (by linarith)
  have htail2_nn : 0 ≤ tailLogSumFn (max 2 (t + 1)) (r₁ ^ 2) :=
    tailLogSumFn_nonneg (le_max_left _ _) (sq_nonneg r₁) (pow_lt_one₀ hr₁.1 hr₁.2 two_ne_zero)
  have htail2_le : tailLogSumFn (max 2 (t + 1)) (r₁ ^ 2) ≤
      tailLogSumFn (max 2 (t + 1)) (r₂ ^ 2) :=
    tailLogSumFn_monoOn (le_max_left _ _)
      ⟨sq_nonneg r₁, pow_lt_one₀ hr₁.1 hr₁.2 two_ne_zero⟩
      ⟨sq_nonneg r₂, pow_lt_one₀ hr₂.1 hr₂.2 two_ne_zero⟩ (pow_le_pow_left₀ hr₁.1 hlt.le 2)
  have hterm3 : (∑ n ∈ Finset.Icc 2 t, (2 * M / ((n : ℝ) * ((n : ℝ) - 1))) ^ 2) *
      (r₁ ^ N / (1 - r₁)) ≤
      (∑ n ∈ Finset.Icc 2 t, (2 * M / ((n : ℝ) * ((n : ℝ) - 1))) ^ 2) *
      (r₂ ^ N / (1 - r₂)) := mul_le_mul_of_nonneg_left hdiv_le hsum_nn
  have hterm4 : 4 * M ^ 2 / (1 - r₁) * tailLogSumFn (max 2 (t + 1)) (r₁ ^ 2) ≤
      4 * M ^ 2 / (1 - r₂) * tailLogSumFn (max 2 (t + 1)) (r₂ ^ 2) :=
    mul_le_mul hinv_le htail2_le htail2_nn (div_nonneg (by positivity) hden2.le)
  dsimp [refinedBohrRadiusFn]
  linarith [mul_le_mul_of_nonneg_left htail1 (mul_pos two_pos hM).le]

private lemma exists_unique_root_refinedBohrRadiusFn {M : ℝ} (hM : 0 < M)
    (hM_lt : M < criticalMUpper) {p : ℕ} (hp : 1 ≤ p) {N : ℕ} (hN : 2 ≤ N) :
    ∃! r ∈ Ioo (0 : ℝ) 1, refinedBohrRadiusFn M p N r = 0 := by
  refine exists_unique_root_Ioo_of_tendsto_atTop
    (continuousOn_refinedBohrRadiusFn M p N)
    (strictMonoOn_refinedBohrRadiusFn hM hp hN) ?_ ?_
  · rw [refinedBohrRadiusFn_zero M hp hN]
    linarith [one_add_two_mul_one_sub_two_log_two_pos hM_lt]
  · let t := (N - 1) / 2
    have hL : 0 < 1 - ∑ n ∈ Finset.Ico 2 (max 2 (t + 1)), (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) :=
      tendsto_tailLogSumFn_one_pos (le_max_left _ _)
    have ht_tail : Tendsto (fun r : ℝ ↦ tailLogSumFn (max 2 (t + 1)) (r ^ 2)) (𝓝[<] 1)
        (𝓝 (1 - ∑ n ∈ Finset.Ico 2 (max 2 (t + 1)), 1 / ((n : ℝ) * ((n : ℝ) - 1)))) := by
      have hpow_tend : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[<] 1) (𝓝[<] 1) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨((continuous_pow 2).tendsto 1).mono_left nhdsWithin_le_nhds |>.trans_eq (by simp),
          ?_⟩
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        exact pow_lt_one₀ hr.1.le hr.2 two_ne_zero
      exact (tendsto_tailLogSumFn_one (max 2 (t + 1))).comp hpow_tend
    have ht_inv : Tendsto (fun r : ℝ ↦ 4 * M ^ 2 / (1 - r)) (𝓝[<] 1) atTop := by
      have h1r : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨(continuous_const.sub continuous_id).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds |>.trans_eq (by simp),
          eventually_nhdsWithin_of_forall fun r hr ↦ sub_pos.mpr hr⟩
      exact (tendsto_inv_nhdsGT_zero.comp h1r).const_mul_atTop (by positivity)
    have ht4 : Tendsto (fun r : ℝ ↦ 4 * M ^ 2 / (1 - r) *
        tailLogSumFn (max 2 (t + 1)) (r ^ 2)) (𝓝[<] 1) atTop :=
      ht_inv.atTop_mul_pos hL ht_tail
    rw [Filter.tendsto_atTop] at ht4 ⊢
    intro b
    filter_upwards [ht4 (b + (1 + 2 * M * (1 - 2 * Real.log 2))), Ioo_mem_nhdsLT zero_lt_one]
      with r hr1 hr2
    have h1 := pow_nonneg (radialUpperFn_nonneg hM hr2.1.le hr2.2) p
    have h2 := mul_nonneg (mul_pos two_pos hM).le (tailLogSumFn_nonneg hN hr2.1.le hr2.2)
    have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 2 t, (2 * M / ((n : ℝ) * ((n : ℝ) - 1))) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h3 : 0 ≤ (∑ n ∈ Finset.Icc 2 t, (2 * M / ((n : ℝ) * ((n : ℝ) - 1))) ^ 2) *
        (r ^ N / (1 - r)) :=
      mul_nonneg hsum_nn (div_nonneg (pow_nonneg hr2.1.le N) (sub_pos.mpr hr2.2).le)
    dsimp [refinedBohrRadiusFn]
    linarith

/-- The refined Bohr radius $r_{p, t, N}(M)$ (with $t = \lfloor (N - 1)/2 \rfloor$), defined as the
infimum of roots of `refinedBohrRadiusFn M p N` in $(0, 1)$ (and equal to the unique root in
$(0, 1)$ when $0 < M < \frac{1}{2(2\ln 2 - 1)}$, $p \ge 1$, and $N \ge 2$). -/
noncomputable def refinedBohrRadius (M : ℝ) (p N : ℕ) : ℝ :=
  sInf {r ∈ Ioo (0 : ℝ) 1 | refinedBohrRadiusFn M p N r = 0}

lemma refinedBohrRadius_def (M : ℝ) (p N : ℕ) :
    refinedBohrRadius M p N =
      sInf {r ∈ Ioo (0 : ℝ) 1 | refinedBohrRadiusFn M p N r = 0} := rfl

/-- Existence, $(0, 1)$-membership, and uniqueness of `refinedBohrRadius M p N` as a root of
`refinedBohrRadiusFn M p N` on $(0, 1)$ when $0 < M < \frac{1}{2(2\ln 2 - 1)}$, $p \ge 1$, and
$N \ge 2$. -/
lemma refinedBohrRadius_spec {M : ℝ} (hM : 0 < M) (hM_lt : M < criticalMUpper)
    {p : ℕ} (hp : 1 ≤ p) {N : ℕ} (hN : 2 ≤ N) :
    refinedBohrRadius M p N ∈ Ioo (0 : ℝ) 1 ∧
      refinedBohrRadiusFn M p N (refinedBohrRadius M p N) = 0 ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, refinedBohrRadiusFn M p N r = 0 → r = refinedBohrRadius M p N :=
  sInf_root_eq_unique (exists_unique_root_refinedBohrRadiusFn hM hM_lt hp hN)

/-- Refined Bohr inequality for $f \in \mathcal{P}_{\mathcal{H}}^0(M)$: if
$M < \frac{1}{2(2\ln 2 - 1)}$, $p \ge 1$, $N \ge 2$, and $t = \lfloor (N - 1)/2 \rfloor$, then
$\|f z\|^p + \sum_{k=0}^\infty (\|a_{k+N}\| + \|b_{k+N}\|) \|z\|^{k+N} +
\sum_{n=2}^t (\|a_n\| + \|b_n\|)^2 \frac{\|z\|^N}{1 - \|z\|} +
\frac{1}{1 - \|z\|} \sum_{n=\max(2, t+1)}^\infty n(n-1)(\|a_n\| + \|b_n\|)^2 \|z\|^{2n} \le
d(f(0), \partial f(\mathbb{D}))$ whenever $\|z\| \le r_{p, t, N}(M)$. -/
theorem theorem_2_19 {M : ℝ} (hM_lt : M < criticalMUpper) {p : ℕ} (hp : 1 ≤ p)
    {N : ℕ} (hN : 2 ≤ N) {f : ℂ → ℂ} (hf : IsInHarmonicClassP0 M f) {z : ℂ}
    (hz : ‖z‖ ≤ refinedBohrRadius M p N) :
    let t := (N - 1) / 2
    ‖f z‖ ^ p +
      (∑' k : ℕ, (‖analyticCoeff f (k + N)‖ + ‖coanalyticCoeff f (k + N)‖) * ‖z‖ ^ (k + N)) +
      (∑ n ∈ Finset.Icc 2 t, (‖analyticCoeff f n‖ + ‖coanalyticCoeff f n‖) ^ 2) *
        (‖z‖ ^ N / (1 - ‖z‖)) +
      (1 / (1 - ‖z‖)) * (∑' k : ℕ, ((k + max 2 (t + 1) : ℕ) : ℝ) *
        (((k + max 2 (t + 1) : ℕ) : ℝ) - 1) *
        (‖analyticCoeff f (k + max 2 (t + 1))‖ + ‖coanalyticCoeff f (k + max 2 (t + 1))‖) ^ 2 *
        ‖z‖ ^ (2 * (k + max 2 (t + 1)))) ≤
      distFromOriginToFrontier f := by
  dsimp only
  let t := (N - 1) / 2
  obtain ⟨hr_mem, hFr, _⟩ := refinedBohrRadius_spec hf.pos hM_lt hp hN
  have hz1 : ‖z‖ < 1 := hz.trans_lt hr_mem.2
  have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz1
  have hz_nn : 0 ≤ ‖z‖ := norm_nonneg z
  have hnorm_p : ‖f z‖ ^ p ≤ (radialUpperFn M ‖z‖) ^ p :=
    pow_le_pow_left₀ (norm_nonneg _) (hf.norm_le hz_ball) p
  have htail1 := hf.tail_coeff_sum_le_of_mem_ball hN hz_ball
  have hden_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
  have hfin : (∑ n ∈ Finset.Icc 2 t, (‖analyticCoeff f n‖ + ‖coanalyticCoeff f n‖) ^ 2) *
      (‖z‖ ^ N / (1 - ‖z‖)) ≤
      (∑ n ∈ Finset.Icc 2 t, (2 * M / ((n : ℝ) * ((n : ℝ) - 1))) ^ 2) *
        (‖z‖ ^ N / (1 - ‖z‖)) := by
    refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun n hn ↦ ?_)
      (div_nonneg (pow_nonneg hz_nn N) hden_pos.le)
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    exact pow_le_pow_left₀ (by positivity)
      (hf.norm_analyticCoeff_add_norm_coanalyticCoeff_le hn2) 2
  have hz2_lt : ‖z‖ ^ 2 < 1 := pow_lt_one₀ hz_nn hz1 two_ne_zero
  have hsum_rhs := (hasSum_tailLogSumFn (le_max_left 2 (t + 1))
    (by rw [abs_of_nonneg (sq_nonneg ‖z‖)]; exact hz2_lt)).mul_left (4 * M ^ 2)
  have hs_lhs : Summable fun k : ℕ ↦ ((k + max 2 (t + 1) : ℕ) : ℝ) *
      (((k + max 2 (t + 1) : ℕ) : ℝ) - 1) *
      (‖analyticCoeff f (k + max 2 (t + 1))‖ + ‖coanalyticCoeff f (k + max 2 (t + 1))‖) ^ 2 *
      ‖z‖ ^ (2 * (k + max 2 (t + 1))) := by
    have h := (summable_nat_add_iff (max 2 (t + 1))).mpr
      (summable_nat_mul_pred_mul_norm_coeff_add_sq_mul_pow f (sq_nonneg ‖z‖) hz2_lt)
    exact h.congr fun k ↦ by rw [← pow_mul, mul_comm 2 (k + max 2 (t + 1))]
  have htail2_sum : (∑' k : ℕ, ((k + max 2 (t + 1) : ℕ) : ℝ) *
      (((k + max 2 (t + 1) : ℕ) : ℝ) - 1) *
      (‖analyticCoeff f (k + max 2 (t + 1))‖ + ‖coanalyticCoeff f (k + max 2 (t + 1))‖) ^ 2 *
      ‖z‖ ^ (2 * (k + max 2 (t + 1)))) ≤
      4 * M ^ 2 * tailLogSumFn (max 2 (t + 1)) (‖z‖ ^ 2) := by
    rw [← hsum_rhs.tsum_eq]
    refine hs_lhs.tsum_le_tsum (fun k ↦ ?_) hsum_rhs.summable
    have hk2 : 2 ≤ k + max 2 (t + 1) := le_trans (le_max_left _ _) (Nat.le_add_left _ _)
    have hcoeff := hf.norm_analyticCoeff_add_norm_coanalyticCoeff_le hk2
    have hden_k : 0 < ((k + max 2 (t + 1) : ℕ) : ℝ) *
        (((k + max 2 (t + 1) : ℕ) : ℝ) - 1) := by
      have : (2 : ℝ) ≤ ((k + max 2 (t + 1) : ℕ) : ℝ) := by exact_mod_cast hk2
      nlinarith
    have hsq : ((k + max 2 (t + 1) : ℕ) : ℝ) * (((k + max 2 (t + 1) : ℕ) : ℝ) - 1) *
        (‖analyticCoeff f (k + max 2 (t + 1))‖ + ‖coanalyticCoeff f (k + max 2 (t + 1))‖) ^ 2 ≤
        4 * M ^ 2 / (((k + max 2 (t + 1) : ℕ) : ℝ) *
          (((k + max 2 (t + 1) : ℕ) : ℝ) - 1)) := by
      have h1 := pow_le_pow_left₀ (by positivity) hcoeff 2
      have h2 := mul_le_mul_of_nonneg_left h1 hden_k.le
      refine h2.trans_eq ?_
      field_simp [hden_k.ne']
      ring
    have hpow : (‖z‖ ^ 2) ^ (k + max 2 (t + 1)) = ‖z‖ ^ (2 * (k + max 2 (t + 1))) := by
      rw [← pow_mul]
    rw [← hpow]
    calc
      ((k + max 2 (t + 1) : ℕ) : ℝ) * (((k + max 2 (t + 1) : ℕ) : ℝ) - 1) *
          (‖analyticCoeff f (k + max 2 (t + 1))‖ + ‖coanalyticCoeff f (k + max 2 (t + 1))‖) ^ 2 *
          (‖z‖ ^ 2) ^ (k + max 2 (t + 1))
        ≤ (4 * M ^ 2 / (((k + max 2 (t + 1) : ℕ) : ℝ) *
            (((k + max 2 (t + 1) : ℕ) : ℝ) - 1))) * (‖z‖ ^ 2) ^ (k + max 2 (t + 1)) :=
          mul_le_mul_of_nonneg_right hsq (pow_nonneg (sq_nonneg _) _)
      _ = 4 * M ^ 2 * ((‖z‖ ^ 2) ^ (k + max 2 (t + 1)) /
            (((k + max 2 (t + 1) : ℕ) : ℝ) * (((k + max 2 (t + 1) : ℕ) : ℝ) - 1))) := by ring
  have htail2 : (1 / (1 - ‖z‖)) * (∑' k : ℕ, ((k + max 2 (t + 1) : ℕ) : ℝ) *
      (((k + max 2 (t + 1) : ℕ) : ℝ) - 1) *
      (‖analyticCoeff f (k + max 2 (t + 1))‖ + ‖coanalyticCoeff f (k + max 2 (t + 1))‖) ^ 2 *
      ‖z‖ ^ (2 * (k + max 2 (t + 1)))) ≤
      4 * M ^ 2 / (1 - ‖z‖) * tailLogSumFn (max 2 (t + 1)) (‖z‖ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left htail2_sum (one_div_nonneg.mpr hden_pos.le)
    refine h1.trans_eq (by ring)
  have hle0 : refinedBohrRadiusFn M p N ‖z‖ ≤ 0 :=
    le_root_implies_nonpos (strictMonoOn_refinedBohrRadiusFn hf.pos hp hN) hr_mem hFr hz_nn hz
  dsimp [refinedBohrRadiusFn] at hle0
  have hdist := hf.one_add_two_mul_one_sub_two_log_two_le_distFromOriginToFrontier
  linarith

/-- Sharpness of `refinedBohrRadius M p N` for $0 < M < \frac{1}{2(2\ln 2 - 1)}$, $p \ge 1$, and
$N \ge 2$: when $M \le \frac{1}{2\ln 2}$, `extremalFunction M` attains equality at
$r_{p, t, N}(M)$ and exceeds $d(0, \partial f_M(\mathbb{D}))$ for every
$r \in (r_{p, t, N}(M), 1)$; when $M > \frac{1}{2\ln 2}$, `extremalFunction M` satisfies strict
inequality at $r_{p, t, N}(M)$. -/
theorem theorem_2_19_sharp {M : ℝ} (hM : 0 < M) (hM_lt : M < criticalMUpper)
    {p : ℕ} (hp : 1 ≤ p) {N : ℕ} (hN : 2 ≤ N) :
    let t := (N - 1) / 2
    (M ≤ criticalMUnivalent →
      let rstar := refinedBohrRadius M p N
      (‖extremalFunction M (rstar : ℂ)‖ ^ p +
        (∑' k : ℕ, (‖analyticCoeff (extremalFunction M) (k + N)‖ +
          ‖coanalyticCoeff (extremalFunction M) (k + N)‖) * rstar ^ (k + N)) +
        (∑ n ∈ Finset.Icc 2 t, (‖analyticCoeff (extremalFunction M) n‖ +
          ‖coanalyticCoeff (extremalFunction M) n‖) ^ 2) * (rstar ^ N / (1 - rstar)) +
        (1 / (1 - rstar)) * (∑' k : ℕ, ((k + max 2 (t + 1) : ℕ) : ℝ) *
          (((k + max 2 (t + 1) : ℕ) : ℝ) - 1) *
          (‖analyticCoeff (extremalFunction M) (k + max 2 (t + 1))‖ +
            ‖coanalyticCoeff (extremalFunction M) (k + max 2 (t + 1))‖) ^ 2 *
          rstar ^ (2 * (k + max 2 (t + 1)))) =
          distFromOriginToFrontier (extremalFunction M)) ∧
      ∀ r ∈ Ioo rstar 1,
        distFromOriginToFrontier (extremalFunction M) <
          ‖extremalFunction M (r : ℂ)‖ ^ p +
            (∑' k : ℕ, (‖analyticCoeff (extremalFunction M) (k + N)‖ +
              ‖coanalyticCoeff (extremalFunction M) (k + N)‖) * r ^ (k + N)) +
            (∑ n ∈ Finset.Icc 2 t, (‖analyticCoeff (extremalFunction M) n‖ +
              ‖coanalyticCoeff (extremalFunction M) n‖) ^ 2) * (r ^ N / (1 - r)) +
            (1 / (1 - r)) * (∑' k : ℕ, ((k + max 2 (t + 1) : ℕ) : ℝ) *
              (((k + max 2 (t + 1) : ℕ) : ℝ) - 1) *
              (‖analyticCoeff (extremalFunction M) (k + max 2 (t + 1))‖ +
                ‖coanalyticCoeff (extremalFunction M) (k + max 2 (t + 1))‖) ^ 2 *
              r ^ (2 * (k + max 2 (t + 1))))) ∧
    (criticalMUnivalent < M →
      let rstar := refinedBohrRadius M p N
      ‖extremalFunction M (rstar : ℂ)‖ ^ p +
        (∑' k : ℕ, (‖analyticCoeff (extremalFunction M) (k + N)‖ +
          ‖coanalyticCoeff (extremalFunction M) (k + N)‖) * rstar ^ (k + N)) +
        (∑ n ∈ Finset.Icc 2 t, (‖analyticCoeff (extremalFunction M) n‖ +
          ‖coanalyticCoeff (extremalFunction M) n‖) ^ 2) * (rstar ^ N / (1 - rstar)) +
        (1 / (1 - rstar)) * (∑' k : ℕ, ((k + max 2 (t + 1) : ℕ) : ℝ) *
          (((k + max 2 (t + 1) : ℕ) : ℝ) - 1) *
          (‖analyticCoeff (extremalFunction M) (k + max 2 (t + 1))‖ +
            ‖coanalyticCoeff (extremalFunction M) (k + max 2 (t + 1))‖) ^ 2 *
          rstar ^ (2 * (k + max 2 (t + 1)))) <
          distFromOriginToFrontier (extremalFunction M)) := by
  dsimp only
  let t := (N - 1) / 2
  obtain ⟨hr_mem, hFr, _⟩ := refinedBohrRadius_spec hM hM_lt hp hN
  have hval : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      ‖extremalFunction M (r : ℂ)‖ ^ p +
        (∑' k : ℕ, (‖analyticCoeff (extremalFunction M) (k + N)‖ +
          ‖coanalyticCoeff (extremalFunction M) (k + N)‖) * r ^ (k + N)) +
        (∑ n ∈ Finset.Icc 2 t, (‖analyticCoeff (extremalFunction M) n‖ +
          ‖coanalyticCoeff (extremalFunction M) n‖) ^ 2) * (r ^ N / (1 - r)) +
        (1 / (1 - r)) * (∑' k : ℕ, ((k + max 2 (t + 1) : ℕ) : ℝ) *
          (((k + max 2 (t + 1) : ℕ) : ℝ) - 1) *
          (‖analyticCoeff (extremalFunction M) (k + max 2 (t + 1))‖ +
            ‖coanalyticCoeff (extremalFunction M) (k + max 2 (t + 1))‖) ^ 2 *
          r ^ (2 * (k + max 2 (t + 1)))) =
        (radialUpperFn M r) ^ p + 2 * M * tailLogSumFn N r +
          (∑ n ∈ Finset.Icc 2 t, (2 * M / ((n : ℝ) * ((n : ℝ) - 1))) ^ 2) * (r ^ N / (1 - r)) +
          4 * M ^ 2 / (1 - r) * tailLogSumFn (max 2 (t + 1)) (r ^ 2) := by
    intro r hr0 hr1
    have hnorm := norm_extremalFunction_ofReal hM hr0 hr1
    have htail1 := tsum_tail_extremalFunction hM hN hr0 hr1
    have hfin : ∑ n ∈ Finset.Icc 2 t, (‖analyticCoeff (extremalFunction M) n‖ +
        ‖coanalyticCoeff (extremalFunction M) n‖) ^ 2 =
        ∑ n ∈ Finset.Icc 2 t, (2 * M / ((n : ℝ) * ((n : ℝ) - 1))) ^ 2 :=
      Finset.sum_congr rfl fun n hn ↦ by
        rw [norm_analyticCoeff_add_norm_coanalyticCoeff_extremalFunction hM
          (Finset.mem_Icc.mp hn).1]
    have htail2 : (∑' k : ℕ, ((k + max 2 (t + 1) : ℕ) : ℝ) *
        (((k + max 2 (t + 1) : ℕ) : ℝ) - 1) *
        (‖analyticCoeff (extremalFunction M) (k + max 2 (t + 1))‖ +
          ‖coanalyticCoeff (extremalFunction M) (k + max 2 (t + 1))‖) ^ 2 *
        r ^ (2 * (k + max 2 (t + 1)))) =
        4 * M ^ 2 * tailLogSumFn (max 2 (t + 1)) (r ^ 2) := by
      have hr2 : r ^ 2 < 1 := pow_lt_one₀ hr0 hr1 two_ne_zero
      have hsum_rhs := (hasSum_tailLogSumFn (le_max_left 2 (t + 1))
        (by rw [abs_of_nonneg (sq_nonneg r)]; exact hr2)).mul_left (4 * M ^ 2)
      rw [← hsum_rhs.tsum_eq]
      refine tsum_congr fun k ↦ ?_
      have hk2 : 2 ≤ k + max 2 (t + 1) := le_trans (le_max_left _ _) (Nat.le_add_left _ _)
      rw [norm_analyticCoeff_add_norm_coanalyticCoeff_extremalFunction hM hk2]
      have hden_ne : ((k + max 2 (t + 1) : ℕ) : ℝ) *
          (((k + max 2 (t + 1) : ℕ) : ℝ) - 1) ≠ 0 := by
        have : (2 : ℝ) ≤ ((k + max 2 (t + 1) : ℕ) : ℝ) := by exact_mod_cast hk2
        nlinarith
      have hpow : (r ^ 2) ^ (k + max 2 (t + 1)) = r ^ (2 * (k + max 2 (t + 1))) := by
        rw [← pow_mul]
      rw [← hpow]
      field_simp [hden_ne]
      ring
    rw [hnorm, htail1, hfin, htail2]; ring
  refine ⟨fun hM_le ↦ ?_, fun hM_gt ↦ ?_⟩
  · have hdist : distFromOriginToFrontier (extremalFunction M) = 1 + 2 * M * (1 - 2 * Real.log 2) :=
      distFromOriginToFrontier_extremalFunction hM hM_le
    refine ⟨?_, fun r hr ↦ ?_⟩
    · rw [hval hr_mem.1.le hr_mem.2, hdist]
      unfold refinedBohrRadiusFn at hFr
      linarith
    · rw [hval (hr_mem.1.le.trans hr.1.le) hr.2, hdist]
      have hgt : refinedBohrRadiusFn M p N (refinedBohrRadius M p N) <
          refinedBohrRadiusFn M p N r :=
        strictMonoOn_refinedBohrRadiusFn hM hp hN ⟨hr_mem.1.le, hr_mem.2⟩
          ⟨hr_mem.1.le.trans hr.1.le, hr.2⟩ hr.1
      rw [hFr] at hgt
      unfold refinedBohrRadiusFn at hgt
      linarith
  · rw [hval hr_mem.1.le hr_mem.2]
    unfold refinedBohrRadiusFn at hFr
    have hdist := (isInHarmonicClassP0_extremalFunction hM
      ).one_add_two_mul_one_sub_two_log_two_lt_distFromOriginToFrontier hM_gt
    linarith

end Papers.arxiv_2012_07837
