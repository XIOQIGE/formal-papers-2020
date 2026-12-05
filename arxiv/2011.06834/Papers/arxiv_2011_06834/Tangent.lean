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

public import PaperLib.Analysis.SpecialFunctions.GeneralizedTrig.Tangent
public import Papers.arxiv_2011_06834.MultipleAngle

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Generalized Tangent Function and Half-Angle Integrals

Formalization of Section 4 (lines 904–950) of Hiroki Miyakawa and Shingo
Takeuchi, *"Applications of a duality between generalized trigonometric and hyperbolic functions"*,
`arXiv:2011.06834` (`arXiv:2011.06834v1`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), together with repaired statements and concrete counterexamples
for the typographical slips in the displayed half-angle substitution and integral formulas.

## Main declarations

* `tauPQ`, `tauPQ_def`, `tauPQ_zero`, `tauPQ_neg`, `tanPQ_self_eq_tauPQ`, `tauPQ_two_two`,
  `tauPQ_one_two`, `tauPQ_nonneg_of_mem_halfPeriod`, `tauPQ_pos_of_mem_halfPeriod`,
  `continuousOn_tauPQ_abs_lt`, `strictMonoOn_tauPQ_halfPeriod`, `strictMonoOn_tauPQ_abs_lt`:
  definition, parity, specializations, positivity, continuity, and strict monotonicity of
  $\tau_{p,q}$.
* `one_add_tauPQ_rpow`, `hasDerivAt_tauPQ`, `hasDerivAt_tauPQ_eq`, `eq_reptau_sinh`,
  `eq_reptau_cosh`, `tauPQ_two_rpow_mul`, `tanPQ_eq_tauPQ_factor`,
  `tanPQ_eq_tauPQ_mul_one_add_tauPQ_rpow`: Pythagorean identity, derivatives, hyperbolic duality
  representation, multiple-angle identity, and the relation between
  $\tan_{p,q}$ and $\tau_{p,q}$.
* `tauPQ_conjExponent_div_rpow_lt_one`, `sinPQ_two_sub_step1`, `sinPQ_two_sub`,
  `cosPQ_two_sub_step1`, `cosPQ_two_sub`, `tanPQ_two_sub`, `tauPQ_two_sub_repaired`,
  `dt_dx_repaired`, `dt_dx_tau_repaired`: Weierstrass-type substitution
  $t = \tau_{q^*,q}(x / 2^{2/q})$ on $[0, \pi_{2,q}/2)$ for $q > 1$.
* `hasDerivAt_log_tauPQ_half`, `integral_inv_sinPQ_two_repaired`,
  `hasDerivAt_arcsinPQ_tauPQ_half`, `integral_inv_cosPQ_two_rpow_repaired`: repaired
  antiderivatives and definite integrals for $(\sin_{2,q} x)^{-1}$ and $(\cos_{2,q}^{2/q} x)^{-1}$.

## Source correspondence

* `main.tex` (`arXiv:2011.06834v1`): ,
   (lines 904–950).

## Formalization Notes

Lines 938–950 of `main.tex` (`arXiv:2011.06834v1`) contain five
typographical slips in the half-angle substitution identities and integrals for
$t = \tau_{q^*,q}(x / 2^{2/q})$:

1. **Omitted exponent in denominator of $\tau_{2,q}(x)$ (line 938)**: prints
   $(1 - \tau_{q^*,q}(x / 2^{2/q}))^{2/q}$ instead of $(1 - \tau_{q^*,q}^q(x / 2^{2/q}))^{2/q}$
   (`erratum3_tau_missing_pow`).
2. **Stray parameter $p$ in numerator of $\tau_{2,q}(x)$ (line 938)**: prints
   $\tau_{q^*,q}(x / 2^{2/p})$ instead of $\tau_{q^*,q}(x / 2^{2/q})$ (`erratum3_tau_stray_p`).
3. **Stray parameter $p$ in $dt / dx$ (line 939)**: prints
   $\cos_{q^*,q}^{2/(q-1)}(x / 2^{2/p})$ instead of $\cos_{q^*,q}^{2/(q-1)}(x / 2^{2/q})$
   (`erratum3_deriv_stray_p`).
4. **Inverted scaling in $\int (\sin_{2,q} x)^{-1}\,dx$ (line 945)**: prints
   $\log |\tau_{q^*,q}(2^{2/q} x)|$ instead of $\log |\tau_{q^*,q}(x / 2^{2/q})|$
   (`erratum3_integral_inv_sinPQ_two`).
5. **Inverted scaling in $\int (\cos_{2,q}^{2/q} x)^{-1}\,dx$ (line 949)**: prints
   $2^{2/q} \arcsin_{q/2, q}(\tau_{q^*,q}(2^{2/q} x))$ instead of
   $2^{2/q} \arcsin_{q/2, q}(\tau_{q^*,q}(x / 2^{2/q}))$
   (`erratum3_integral_inv_cosPQ_two_rpow`).
-/

public section

noncomputable section

namespace Papers.arxiv_2011_06834

open GeneralizedTrig Real MeasureTheory Set TauCeti.Manifold

/-! ### Private domain and arithmetic helpers -/

private lemma div_two_rpow_mem_Ico {q x : ℝ} (hq : 1 < q)
    (hx : x ∈ Ico (0 : ℝ) (piPQFinite 2 q / 2)) :
    x / (2 : ℝ) ^ (2 / q) ∈ Ico (0 : ℝ) (piPQFinite (conjExponent q) q / 4) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (2 / q) := rpow_pos_of_pos two_pos _
  refine ⟨div_nonneg hx.1 hpow.le, ?_⟩
  rw [← piPQFinite_two_div_eq hq, rpow_add_one two_ne_zero, div_lt_iff₀ hpow]
  calc x = x * 1 := (mul_one x).symm
    _ < (piPQFinite 2 q / 2) * 1 := by linarith [hx.2]
    _ = piPQFinite 2 q / ((2 : ℝ) ^ (2 / q) * 2) * (2 : ℝ) ^ (2 / q) := by field_simp [hpow.ne']

private lemma lt_piPQ_conjExponent_div_two {q y : ℝ} (hq : 1 < q)
    (hy : y < piPQFinite (conjExponent q) q / 4) :
    (y : EReal) < piPQ (conjExponent q) q / 2 := by
  have := piPQFinite_pos (Real.HolderConjugate.conjExponent hq).symm.lt (zero_lt_one.trans hq)
  exact coe_lt_piPQ_div_two_iff.mpr fun _ ↦ by linarith

private lemma conjExponent_div_add_sub_one {q : ℝ} (hq : 1 < q) :
    conjExponent q / q + conjExponent q - 1 = 2 / (q - 1) := by
  rw [conjExponent]
  field_simp [(zero_lt_one.trans hq).ne', sub_ne_zero.mpr hq.ne']; ring

private lemma conjExponent_mul_two_div {q : ℝ} (hq : 1 < q) :
    conjExponent q * (2 / q) = 2 / (q - 1) := by
  rw [conjExponent]
  field_simp [(zero_lt_one.trans hq).ne', sub_ne_zero.mpr hq.ne']

private lemma conjExponent_two : conjExponent (2 : ℝ) = 2 := by norm_num [conjExponent]

private lemma pi_div_three_mem_Ico : π / 3 ∈ Ico (0 : ℝ) (piPQFinite 2 2 / 2) := by
  rw [piPQFinite_two_two]; exact ⟨by positivity, by linarith [pi_pos]⟩

private lemma erratum3_stray_p_args :
    (0 : ℝ) < (2 : ℝ) ^ (2 / (3 : ℝ)) ∧
      π / 3 / 2 < π / 3 / (2 : ℝ) ^ (2 / (3 : ℝ)) ∧
      π / 3 / (2 : ℝ) ^ (2 / (3 : ℝ)) < π / 2 ∧
      π / 3 / (2 : ℝ) ^ (2 / (3 : ℝ)) ∈ Ico (0 : ℝ) (piPQFinite (conjExponent 2) 2 / 2) := by
  have hgt : (1 : ℝ) < (2 : ℝ) ^ (2 / (3 : ℝ)) := one_lt_rpow one_lt_two (by norm_num)
  have hlt : (2 : ℝ) ^ (2 / (3 : ℝ)) < 2 := by
    simpa only [rpow_one] using
      rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num : 2 / (3 : ℝ) < 1)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 / (3 : ℝ)) := zero_lt_one.trans hgt
  have hhi : π / 3 / (2 : ℝ) ^ (2 / (3 : ℝ)) < π / 2 := by
    have := (div_lt_iff₀ hpos).mpr (lt_mul_of_one_lt_right (by positivity : 0 < π / 3) hgt)
    linarith [pi_pos]
  refine ⟨hpos, div_lt_div_of_pos_left (by positivity) hpos hlt, hhi, ?_⟩
  rw [conjExponent_two, piPQFinite_two_two]
  exact ⟨div_nonneg (by positivity) hpos.le, hhi⟩

/-! ### Definition and basic API of `tauPQ` -/

/-- Rescaled two-parameter generalized tangent function
$\tau_{p,q}(x) := \sin_{p,q}(x) / \cos_{p,q}(x)^{p/q}$. -/
def tauPQ (p q x : ℝ) : ℝ := sinPQ p q x / cosPQ p q x ^ (p / q)

/-- Definitional unfolding of `tauPQ`. -/
theorem tauPQ_def (p q x : ℝ) : tauPQ p q x = sinPQ p q x / cosPQ p q x ^ (p / q) := by rw [tauPQ]

/-- Origin value $\tau_{p,q}(0) = 0$ for $p, q > 0$. -/
@[simp]
theorem tauPQ_zero {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : tauPQ p q 0 = 0 := by
  rw [tauPQ_def, sinPQ_zero hp hq, zero_div]

/-- Oddness $\tau_{p,q}(-x) = -\tau_{p,q}(x)$ for $p, q > 0$. -/
theorem tauPQ_neg {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (x : ℝ) :
    tauPQ p q (-x) = -tauPQ p q x := by
  rw [tauPQ_def, tauPQ_def, sinPQ_neg hp hq, cosPQ_neg hp hq, neg_div]

/-- Coincidence of $\tan_{p,p}$ and $\tau_{p,p}$ for $p \ne 0$. -/
theorem tanPQ_self_eq_tauPQ {p x : ℝ} (hp : p ≠ 0) : tanPQ p p x = tauPQ p p x := by
  rw [tanPQ_def, tauPQ_def, div_self hp, rpow_one]

/-- Euclidean specialization $\tau_{2,2}(x) = \tan x$. -/
@[simp]
theorem tauPQ_two_two (x : ℝ) : tauPQ 2 2 x = Real.tan x := by
  rw [← tanPQ_self_eq_tauPQ two_ne_zero, tanPQ_two_two]

/-- Hyperbolic specialization $\tau_{1,2}(x) = \sinh x$. -/
theorem tauPQ_one_two (x : ℝ) : tauPQ 1 2 x = Real.sinh x :=
  ((observation_one_two x ⟨neg_one_lt_zero, zero_lt_one⟩).2.2.2.1.trans
    (by rw [sqrt_eq_rpow, ← tauPQ_def])).symm

/-- Nonnegativity $0 \le \tau_{p,q}(x)$ on $[0, \pi_{p,q}/2)$ for $p, q > 0$. -/
theorem tauPQ_nonneg_of_mem_halfPeriod {p q x : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx0 : 0 ≤ x) (hx : (x : EReal) < piPQ p q / 2) : 0 ≤ tauPQ p q x := by
  rw [tauPQ_def]
  exact div_nonneg (sinPQ_mem_Ico_of_mem_halfPeriod hp hq hx0 hx).1
    (rpow_nonneg (cosPQ_pos_of_abs_lt hp hq (by rwa [abs_of_nonneg hx0])).le _)

/-- Strict positivity $0 < \tau_{p,q}(x)$ on $(0, \pi_{p,q}/2)$ for $p, q > 0$. -/
theorem tauPQ_pos_of_mem_halfPeriod {p q x : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx0 : 0 < x) (hx : (x : EReal) < piPQ p q / 2) : 0 < tauPQ p q x := by
  rw [tauPQ_def]
  exact div_pos (sinPQ_pos_of_mem_halfPeriod hp hq hx0 hx)
    (rpow_pos_of_pos (cosPQ_pos_of_abs_lt hp hq (by rwa [abs_of_pos hx0])) _)

/-- Continuity of $\tau_{p,q}$ on $\{x \in \mathbb{R} : |x| < \pi_{p,q}/2\}$ for $p, q > 0$. -/
theorem continuousOn_tauPQ_abs_lt {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ContinuousOn (tauPQ p q) {x : ℝ | ((|x| : ℝ) : EReal) < piPQ p q / 2} :=
  ((continuousOn_sinPQ_abs_lt hp hq).div
    ((continuousOn_cosPQ_abs_lt hp hq).rpow_const fun _ _ ↦ Or.inr (div_pos hp hq).le)
    fun _ hx ↦ (rpow_pos_of_pos (cosPQ_pos_of_abs_lt hp hq hx) _).ne').congr
    fun _ _ ↦ (tauPQ_def p q _).symm

/-- Strict monotonicity of $\tau_{p,q}$ on $[0, \pi_{p,q}/2)$ for $p, q > 0$. -/
theorem strictMonoOn_tauPQ_halfPeriod {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    StrictMonoOn (tauPQ p q) {x : ℝ | 0 ≤ x ∧ (x : EReal) < piPQ p q / 2} := by
  intro x hx y hy hxy
  have hx_abs : ((|x| : ℝ) : EReal) < piPQ p q / 2 := by rw [abs_of_nonneg hx.1]; exact hx.2
  have hy_abs : ((|y| : ℝ) : EReal) < piPQ p q / 2 := by rw [abs_of_nonneg hy.1]; exact hy.2
  have hsx : 0 ≤ sinPQ p q x := (sinPQ_mem_Ico_of_mem_halfPeriod hp hq hx.1 hx.2).1
  have hsin_lt := strictMonoOn_sinPQ_halfPeriod hp hq hx_abs hy_abs hxy
  have hcx := cosPQ_pos_of_abs_lt hp hq hx_abs; have hcy := cosPQ_pos_of_abs_lt hp hq hy_abs
  have hcp_lt : cosPQ p q y ^ p < cosPQ p q x ^ p := by
    linarith [cosPQ_rpow_add_sinPQ_rpow hp hq hx.1 hx.2,
      cosPQ_rpow_add_sinPQ_rpow hp hq hy.1 hy.2, rpow_lt_rpow hsx hsin_lt hq]
  have hc_lt : cosPQ p q y < cosPQ p q x := by
    by_contra hle; push Not at hle; exact hcp_lt.not_ge (rpow_le_rpow hcx.le hle hp.le)
  have hcpow_lt := rpow_lt_rpow hcy.le hc_lt (div_pos hp hq)
  rw [tauPQ_def, tauPQ_def]
  calc sinPQ p q x / cosPQ p q x ^ (p / q)
      ≤ sinPQ p q x / cosPQ p q y ^ (p / q) := by
        rcases eq_or_lt_of_le hsx with h0 | hpos
        · rw [← h0, zero_div, zero_div]
        · exact ((div_lt_div_iff_of_pos_left hpos (rpow_pos_of_pos hcx _)
            (rpow_pos_of_pos hcy _)).mpr hcpow_lt).le
    _ < sinPQ p q y / cosPQ p q y ^ (p / q) :=
        div_lt_div_of_pos_right hsin_lt (rpow_pos_of_pos hcy _)

/-- Strict monotonicity of $\tau_{p,q}$ on $\{x \in \mathbb{R} : |x| < \pi_{p,q}/2\}$ for
$p, q > 0$. -/
theorem strictMonoOn_tauPQ_abs_lt {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    StrictMonoOn (tauPQ p q) {x : ℝ | ((|x| : ℝ) : EReal) < piPQ p q / 2} := by
  intro x hx y hy hxy
  have hx' : ((|x| : ℝ) : EReal) < piPQ p q / 2 := hx
  have hy' : ((|y| : ℝ) : EReal) < piPQ p q / 2 := hy
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hx'; rw [abs_of_nonneg (hx0.trans hxy.le)] at hy'
    exact strictMonoOn_tauPQ_halfPeriod hp hq ⟨hx0, hx'⟩ ⟨hx0.trans hxy.le, hy'⟩ hxy
  · rcases le_or_gt y 0 with hy0 | hy0
    · rw [abs_of_neg hx0] at hx'; rw [abs_of_nonpos hy0] at hy'
      have hlt := strictMonoOn_tauPQ_halfPeriod hp hq
        ⟨neg_nonneg.mpr hy0, hy'⟩ ⟨(neg_pos.mpr hx0).le, hx'⟩ (neg_lt_neg hxy)
      rw [tauPQ_neg hp hq y, tauPQ_neg hp hq x] at hlt; linarith
    · rw [abs_of_neg hx0] at hx'; rw [abs_of_nonneg hy0.le] at hy'
      have hneg : tauPQ p q x < 0 := by
        rw [← neg_neg x, tauPQ_neg hp hq (-x)]
        linarith [tauPQ_pos_of_mem_halfPeriod hp hq (neg_pos.mpr hx0) hx']
      exact hneg.trans (tauPQ_pos_of_mem_halfPeriod hp hq hy0 hy')

/-! ### Core identities, derivatives, and duality representation -/

/-- Generalized Pythagorean identity $1 + \tau_{p,q}^q(x) = \cos_{p,q}^{-p}(x)$ on
$[0, \pi_{p,q}/2)$ for $p, q > 0$. -/
theorem one_add_tauPQ_rpow {p q x : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx0 : 0 ≤ x) (hx : (x : EReal) < piPQ p q / 2) :
    1 + tauPQ p q x ^ q = 1 / cosPQ p q x ^ p := by
  have hs0 := (sinPQ_mem_Ico_of_mem_halfPeriod hp hq hx0 hx).1
  have hcos := cosPQ_pos_of_abs_lt hp hq (by rwa [abs_of_nonneg hx0])
  rw [tauPQ_def, div_rpow hs0 (rpow_nonneg hcos.le _), ← rpow_mul hcos.le,
    div_mul_cancel₀ _ hq.ne', one_add_div (rpow_pos_of_pos hcos p).ne',
    cosPQ_rpow_add_sinPQ_rpow hp hq hx0 hx]

private lemma hasDerivAt_tauPQ_of_abs_lt {p q x : ℝ} (hp : 0 < p) (hq : 1 < q)
    (hx : ((|x| : ℝ) : EReal) < piPQ p q / 2) :
    HasDerivAt (tauPQ p q) (1 / cosPQ p q x ^ (p / q + p - 1)) x := by
  have hq0 := zero_lt_one.trans hq; have hcos_pos := cosPQ_pos_of_abs_lt hp hq0 hx
  have hsin := hasDerivAt_sinPQ_of_abs_lt hp hq0 hx
  have hcos_pow := (hasDerivAt_cosPQ_of_abs_lt hp hq hx).rpow_const (p := p / q)
    (Or.inl hcos_pos.ne')
  rw [show tauPQ p q = fun t ↦ sinPQ p q t / cosPQ p q t ^ (p / q) from funext (tauPQ_def p q)]
  refine (hsin.div hcos_pow (rpow_pos_of_pos hcos_pos _).ne').congr_deriv ?_
  have hpyth : cosPQ p q x ^ p + |sinPQ p q x| ^ q = 1 := by
    have h := abs_cosPQ_rpow_add_abs_sinPQ_rpow_of_abs_lt hp hq0 hx
    rwa [abs_of_pos hcos_pos] at h
  have hc1 : cosPQ p q x * cosPQ p q x ^ (p / q) =
      cosPQ p q x ^ (p / q + 1 - p) * cosPQ p q x ^ p := by
    conv_lhs => lhs; rw [← rpow_one (cosPQ p q x)]
    rw [← rpow_add hcos_pos, ← rpow_add hcos_pos]; congr 1; ring
  have hc2 : cosPQ p q x ^ (p / q - 1) * cosPQ p q x ^ (2 - p) =
      cosPQ p q x ^ (p / q + 1 - p) := by rw [← rpow_add hcos_pos]; congr 1; ring
  have hden : (cosPQ p q x ^ (p / q)) ^ 2 = cosPQ p q x ^ (2 * (p / q)) := by
    rw [← rpow_natCast, ← rpow_mul hcos_pos.le]; ring_nf
  have hnum : cosPQ p q x * cosPQ p q x ^ (p / q) -
      sinPQ p q x * (-(q / p) * cosPQ p q x ^ (2 - p) * signedPower q (sinPQ p q x) *
        (p / q) * cosPQ p q x ^ (p / q - 1)) =
      cosPQ p q x ^ (p / q + 1 - p) := by
    calc _ = cosPQ p q x ^ (p / q + 1 - p) * cosPQ p q x ^ p +
          ((p / q) * (q / p)) * (cosPQ p q x ^ (p / q - 1) * cosPQ p q x ^ (2 - p)) *
            (signedPower q (sinPQ p q x) * sinPQ p q x) := by rw [hc1]; ring
      _ = cosPQ p q x ^ (p / q + 1 - p) * (cosPQ p q x ^ p + |sinPQ p q x| ^ q) := by
          rw [show (p / q) * (q / p) = 1 by field_simp [hp.ne', hq0.ne'], hc2,
            signedPower_mul_self hq (sinPQ p q x)]; ring
      _ = cosPQ p q x ^ (p / q + 1 - p) := by rw [hpyth, mul_one]
  rw [hnum, hden, ← rpow_sub hcos_pos,
    show p / q + 1 - p - 2 * (p / q) = -(p / q + p - 1) by ring, rpow_neg hcos_pos.le, one_div]

/-- Cosine form of the derivative of $\tau_{p,q}$ on $[0, \pi_{p,q}/2)$ for $p > 0$ and
$q > 1$. -/
theorem hasDerivAt_tauPQ {p q x : ℝ} (hp : 0 < p) (hq : 1 < q)
    (hx0 : 0 ≤ x) (hx : (x : EReal) < piPQ p q / 2) :
    HasDerivAt (tauPQ p q) (1 / cosPQ p q x ^ (p / q + p - 1)) x :=
  hasDerivAt_tauPQ_of_abs_lt hp hq (by rwa [abs_of_nonneg hx0])

/-- Algebraic form of the derivative of $\tau_{p,q}$ on $[0, \pi_{p,q}/2)$ for $p > 0$ and
$q > 1$. -/
theorem hasDerivAt_tauPQ_eq {p q x : ℝ} (hp : 0 < p) (hq : 1 < q)
    (hx0 : 0 ≤ x) (hx : (x : EReal) < piPQ p q / 2) :
    HasDerivAt (tauPQ p q) ((1 + tauPQ p q x ^ q) ^ (1 / q + 1 - 1 / p)) x := by
  have hq0 := zero_lt_one.trans hq
  have hcos := cosPQ_pos_of_abs_lt hp hq0 (by rwa [abs_of_nonneg hx0])
  refine (hasDerivAt_tauPQ hp hq hx0 hx).congr_deriv ?_
  rw [one_add_tauPQ_rpow hp hq0 hx0 hx, one_div (cosPQ p q x ^ (p / q + p - 1)),
    one_div (cosPQ p q x ^ p), inv_rpow (rpow_nonneg hcos.le _), ← rpow_mul hcos.le,
    ← rpow_neg hcos.le, ← rpow_neg hcos.le]
  congr 1; field_simp [hp.ne']

/-- Hyperbolic-sine duality representation $\sinh_{p,q}(x) = \tau_{r,q}(x)$ with
$r = \mathrm{dualParam}\,p\,q$ on $[0, \pi_{r,q}/2)$ for $q > 1$ and $p > q / (q + 1)$. -/
theorem eq_reptau_sinh {p q x : ℝ} (hq : 1 < q) (hp : q / (q + 1) < p)
    (hx0 : 0 ≤ x) (hx : (x : EReal) < piPQ (dualParam p q) q / 2) :
    sinhPQ p q x = tauPQ (dualParam p q) q x := by
  rw [(lem_sinhtosin hq hp hx0 hx).1, ← tauPQ_def]

/-- Hyperbolic-cosine duality representation $\cosh_{p,q}(x) = (1 + \tau_{r,q}^q(x))^{1/p}$ with
$r = \mathrm{dualParam}\,p\,q$ on $[0, \pi_{r,q}/2)$ for $q > 1$ and $p > q / (q + 1)$. -/
theorem eq_reptau_cosh {p q x : ℝ} (hq : 1 < q) (hp : q / (q + 1) < p)
    (hx0 : 0 ≤ x) (hx : (x : EReal) < piPQ (dualParam p q) q / 2) :
    coshPQ p q x = (1 + tauPQ (dualParam p q) q x ^ q) ^ (1 / p) := by
  set r : ℝ := dualParam p q
  have hq0 := zero_lt_one.trans hq; have hr0 := dualParam_pos hq0 hp
  have hcos := cosPQ_pos_of_abs_lt hr0 hq0 (by rwa [abs_of_nonneg hx0])
  rw [(lem_sinhtosin hq hp hx0 hx).2, one_add_tauPQ_rpow hr0 hq0 hx0 hx,
    div_rpow zero_le_one (rpow_nonneg hcos.le r), one_rpow, ← rpow_mul hcos.le, mul_one_div]

/-- Multiple-angle identity for $\tau_{2,q}(2^{2/q} x)$ on $[0, \pi_{q^*,q}/4)$ for $q > 1$. -/
theorem tauPQ_two_rpow_mul {q x : ℝ} (hq : 1 < q)
    (hx : x ∈ Ico (0 : ℝ) (piPQFinite (conjExponent q) q / 4)) :
    tauPQ 2 q ((2 : ℝ) ^ (2 / q) * x) =
      (2 : ℝ) ^ (2 / q) * tauPQ (conjExponent q) q x /
        (1 - tauPQ (conjExponent q) q x ^ q) ^ (2 / q) := by
  have hq0 := zero_lt_one.trans hq
  have hp_half : q / (q + 1) < q / 2 := by rw [div_lt_div_iff₀ (by linarith) two_pos]; nlinarith
  have hp_two : q / (q + 1) < 2 * q / (q + 2) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hx_dual : (x : EReal) < piPQ (dualParam (q / 2) q) q / 2 := by
    rw [dualParam_half]; exact lt_piPQ_conjExponent_div_two hq hx.2
  have hz_mem := two_rpow_mul_mem_Ico hq hx
  have hz_dual : (((2 : ℝ) ^ (2 / q) * x : ℝ) : EReal) <
      piPQ (dualParam (2 * q / (q + 2)) q) q / 2 := by
    rw [dualParam_two_mul_div_add_two hq0]; exact coe_lt_piPQ_div_two_iff.mpr fun _ ↦ hz_mem.2
  have h1 := eq_reptau_sinh hq hp_two hz_mem.1 hz_dual; rw [dualParam_two_mul_div_add_two hq0] at h1
  have h2 := eq_reptau_sinh hq hp_half hx.1 hx_dual; rw [dualParam_half] at h2
  have hmaf := sinhPQ_two_mul_div_add_two_rpow_mul hq hx
  rwa [h1, h2] at hmaf

/-- Relation $\tan_{p,q}(x) = \tau_{p,q}(x)(1 + \tau_{p,q}^q(x))^{1/p - 1/q}$ on
$[0, \pi_{p,q}/2)$ for $q > 1$ and $p > q / (q + 1)$, deduced via trigonometric–hyperbolic
duality. -/
theorem tanPQ_eq_tauPQ_factor {p q x : ℝ} (hq : 1 < q) (hp : q / (q + 1) < p)
    (hx0 : 0 ≤ x) (hx : (x : EReal) < piPQ p q / 2) :
    tanPQ p q x = tauPQ p q x * (1 + tauPQ p q x ^ q) ^ (1 / p - 1 / q) := by
  set r : ℝ := dualParam p q
  have hq0 := zero_lt_one.trans hq; have hp0 : 0 < p := lt_trans (div_pos hq0 (by linarith)) hp
  have hr0 := dualParam_pos hq0 hp; have hr := (dualParam_gt_div_add_one_iff hq0).mpr hp
  have hrr := dualParam_dualParam hq0 hp
  have hxr : (x : EReal) < piPQ (dualParam r q) q / 2 := by rwa [hrr]
  obtain ⟨hsin, hcos⟩ := lem_sintosinh hq hp hx0 hx
  have hsinh := eq_reptau_sinh hq hr hx0 hxr; have hcosh := eq_reptau_cosh hq hr hx0 hxr
  rw [hrr] at hsinh hcosh
  have h1t : 0 < 1 + tauPQ p q x ^ q :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (rpow_nonneg (tauPQ_nonneg_of_mem_halfPeriod hp0 hq0 hx0 hx) q)
  have hcosh_pos : 0 < coshPQ r q x := by rw [hcosh]; exact rpow_pos_of_pos h1t _
  rw [tanPQ_def, hsin, hcos, one_div (coshPQ (dualParam p q) q x ^ (dualParam p q / p)),
    div_inv_eq_mul, div_mul_eq_mul_div, mul_div_assoc]
  dsimp only [r] at hcosh_pos hsinh hcosh hr0
  rw [← rpow_sub hcosh_pos, hsinh, hcosh, ← rpow_mul h1t.le]
  congr 2; field_simp [hr0.ne']

/-- General algebraic relation $\tan_{p,q}(x) = \tau_{p,q}(x)(1 + \tau_{p,q}^q(x))^{1/p - 1/q}$ on
$[0, \pi_{p,q}/2)$ for all $p, q > 0$. -/
theorem tanPQ_eq_tauPQ_mul_one_add_tauPQ_rpow {p q x : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx0 : 0 ≤ x) (hx : (x : EReal) < piPQ p q / 2) :
    tanPQ p q x = tauPQ p q x * (1 + tauPQ p q x ^ q) ^ (1 / p - 1 / q) := by
  have hcos := cosPQ_pos_of_abs_lt hp hq (by rwa [abs_of_nonneg hx0])
  rw [one_add_tauPQ_rpow hp hq hx0 hx, one_div, ← rpow_neg hcos.le, ← rpow_mul hcos.le,
    tauPQ_def, tanPQ_def,
    show -p * (1 / p - 1 / q) = p / q - 1 by field_simp [hp.ne']; ring,
    show cosPQ p q x ^ (p / q - 1) = cosPQ p q x ^ (p / q) / cosPQ p q x by
      rw [rpow_sub hcos, rpow_one]]
  field_simp [hcos.ne', (rpow_pos_of_pos hcos _).ne']

/-! ### Half-angle tangent substitution on $[0, \pi_{2,q}/2)$ -/

/-- Subunit bound $\tau_{q^*,q}(x / 2^{2/q})^q < 1$ on $[0, \pi_{2,q}/2)$ for $q > 1$. -/
theorem tauPQ_conjExponent_div_rpow_lt_one {q x : ℝ} (hq : 1 < q)
    (hx : x ∈ Ico (0 : ℝ) (piPQFinite 2 q / 2)) :
    tauPQ (conjExponent q) q (x / (2 : ℝ) ^ (2 / q)) ^ q < 1 := by
  have hq0 := zero_lt_one.trans hq; have hq_star0 := (Real.HolderConjugate.conjExponent hq).symm.pos
  have hy_mem := div_two_rpow_mem_Ico hq hx; set y : ℝ := x / (2 : ℝ) ^ (2 / q)
  have hy_star := lt_piPQ_conjExponent_div_two hq hy_mem.2
  have hsin0 := (sinPQ_mem_Ico_of_mem_halfPeriod hq_star0 hq0 hy_mem.1 hy_star).1
  have hcos_pos := cosPQ_pos_of_abs_lt hq_star0 hq0 (by rwa [abs_of_nonneg hy_mem.1])
  have hlt := sinPQ_conjExponent_rpow_lt_half hq hy_mem.1 hy_mem.2
  rw [tauPQ_def, div_rpow hsin0 (rpow_nonneg hcos_pos.le _), ← rpow_mul hcos_pos.le,
    div_mul_cancel₀ _ hq0.ne', div_lt_one (rpow_pos_of_pos hcos_pos _)]
  linarith [hlt.1, hlt.2]

/-- Intermediate trigonometric expression for $\sin_{2,q}(x)$ under the half-angle substitution
$y = x / 2^{2/q}$ on $[0, \pi_{2,q}/2)$ for $q > 1$. -/
theorem sinPQ_two_sub_step1 {q x : ℝ} (hq : 1 < q)
    (hx : x ∈ Ico (0 : ℝ) (piPQFinite 2 q / 2)) :
    sinPQ 2 q x =
      (2 : ℝ) ^ (2 / q) * sinPQ (conjExponent q) q (x / (2 : ℝ) ^ (2 / q)) *
          cosPQ (conjExponent q) q (x / (2 : ℝ) ^ (2 / q)) ^ (conjExponent q - 1) /
        (cosPQ (conjExponent q) q (x / (2 : ℝ) ^ (2 / q)) ^ conjExponent q +
          sinPQ (conjExponent q) q (x / (2 : ℝ) ^ (2 / q)) ^ q) ^ (2 / q) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (2 / q) := rpow_pos_of_pos two_pos _
  have hy_mem := div_two_rpow_mem_Ico hq hx
  have hpyth := cosPQ_rpow_add_sinPQ_rpow (Real.HolderConjugate.conjExponent hq).symm.pos
    (zero_lt_one.trans hq) hy_mem.1 (lt_piPQ_conjExponent_div_two hq hy_mem.2)
  have hsin := sinPQ_two_rpow_mul hq hy_mem; rw [mul_div_cancel₀ x hpow.ne'] at hsin
  rw [hsin, hpyth, one_rpow, div_one]

/-- Half-angle substitution formula for $\sin_{2,q}(x)$ in terms of
$t = \tau_{q^*,q}(x / 2^{2/q})$ on $[0, \pi_{2,q}/2)$ for $q > 1$. -/
theorem sinPQ_two_sub {q x : ℝ} (hq : 1 < q) (hx : x ∈ Ico (0 : ℝ) (piPQFinite 2 q / 2)) :
    sinPQ 2 q x =
      (2 : ℝ) ^ (2 / q) * tauPQ (conjExponent q) q (x / (2 : ℝ) ^ (2 / q)) /
        (1 + tauPQ (conjExponent q) q (x / (2 : ℝ) ^ (2 / q)) ^ q) ^ (2 / q) := by
  have hq0 := zero_lt_one.trans hq; have hq_star0 := (Real.HolderConjugate.conjExponent hq).symm.pos
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (2 / q) := rpow_pos_of_pos two_pos _
  have hy_mem := div_two_rpow_mem_Ico hq hx; set y : ℝ := x / (2 : ℝ) ^ (2 / q)
  have hy_star := lt_piPQ_conjExponent_div_two hq hy_mem.2
  have hcos_pos := cosPQ_pos_of_abs_lt hq_star0 hq0 (by rwa [abs_of_nonneg hy_mem.1])
  have hden : (1 + tauPQ (conjExponent q) q y ^ q) ^ (2 / q) =
      (cosPQ (conjExponent q) q y ^ (2 * (conjExponent q / q)))⁻¹ := by
    rw [one_add_tauPQ_rpow hq_star0 hq0 hy_mem.1 hy_star, one_div,
      inv_rpow (rpow_nonneg hcos_pos.le _), ← rpow_mul hcos_pos.le]
    congr 2; ring
  have hsin := sinPQ_two_rpow_mul hq hy_mem; rw [mul_div_cancel₀ x hpow.ne'] at hsin
  rw [hsin, hden, tauPQ_def, div_inv_eq_mul]
  have hc_pow : cosPQ (conjExponent q) q y ^ (conjExponent q / q) *
      cosPQ (conjExponent q) q y ^ (conjExponent q - 1) =
      cosPQ (conjExponent q) q y ^ (2 * (conjExponent q / q)) := by
    rw [← rpow_add hcos_pos, ← add_sub_assoc, conjExponent_div_add_sub_one hq]; congr 1
    rw [conjExponent]; field_simp [hq0.ne', sub_ne_zero.mpr hq.ne']
  rw [← hc_pow]; field_simp [(rpow_pos_of_pos hcos_pos (conjExponent q / q)).ne']

/-- Intermediate trigonometric expression for $\cos_{2,q}(x)$ under the half-angle substitution
$y = x / 2^{2/q}$ on $[0, \pi_{2,q}/2)$ for $q > 1$. -/
theorem cosPQ_two_sub_step1 {q x : ℝ} (hq : 1 < q)
    (hx : x ∈ Ico (0 : ℝ) (piPQFinite 2 q / 2)) :
    cosPQ 2 q x =
      (cosPQ (conjExponent q) q (x / (2 : ℝ) ^ (2 / q)) ^ conjExponent q -
          sinPQ (conjExponent q) q (x / (2 : ℝ) ^ (2 / q)) ^ q) /
        (cosPQ (conjExponent q) q (x / (2 : ℝ) ^ (2 / q)) ^ conjExponent q +
          sinPQ (conjExponent q) q (x / (2 : ℝ) ^ (2 / q)) ^ q) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (2 / q) := rpow_pos_of_pos two_pos _
  have hy_mem := div_two_rpow_mem_Ico hq hx
  have hpyth := cosPQ_rpow_add_sinPQ_rpow (Real.HolderConjugate.conjExponent hq).symm.pos
    (zero_lt_one.trans hq) hy_mem.1 (lt_piPQ_conjExponent_div_two hq hy_mem.2)
  have hcos := cosPQ_two_rpow_mul hq hy_mem; rw [mul_div_cancel₀ x hpow.ne'] at hcos
  rw [hcos, hpyth, div_one]

/-- Half-angle substitution formula for $\cos_{2,q}(x)$ in terms of
$t = \tau_{q^*,q}(x / 2^{2/q})$ on $[0, \pi_{2,q}/2)$ for $q > 1$. -/
theorem cosPQ_two_sub {q x : ℝ} (hq : 1 < q) (hx : x ∈ Ico (0 : ℝ) (piPQFinite 2 q / 2)) :
    cosPQ 2 q x =
      (1 - tauPQ (conjExponent q) q (x / (2 : ℝ) ^ (2 / q)) ^ q) /
        (1 + tauPQ (conjExponent q) q (x / (2 : ℝ) ^ (2 / q)) ^ q) := by
  have hq0 := zero_lt_one.trans hq; have hq_star0 := (Real.HolderConjugate.conjExponent hq).symm.pos
  have hy_mem := div_two_rpow_mem_Ico hq hx; set y : ℝ := x / (2 : ℝ) ^ (2 / q)
  have hy_star := lt_piPQ_conjExponent_div_two hq hy_mem.2
  have hsin0 := (sinPQ_mem_Ico_of_mem_halfPeriod hq_star0 hq0 hy_mem.1 hy_star).1
  have hcos_pos := cosPQ_pos_of_abs_lt hq_star0 hq0 (by rwa [abs_of_nonneg hy_mem.1])
  have hcos_star : 0 < cosPQ (conjExponent q) q y ^ conjExponent q := rpow_pos_of_pos hcos_pos _
  have htauq : tauPQ (conjExponent q) q y ^ q =
      sinPQ (conjExponent q) q y ^ q / cosPQ (conjExponent q) q y ^ conjExponent q := by
    rw [tauPQ_def, div_rpow hsin0 (rpow_nonneg hcos_pos.le _), ← rpow_mul hcos_pos.le,
      div_mul_cancel₀ _ hq0.ne']
  rw [cosPQ_two_sub_step1 hq hx, htauq, one_sub_div hcos_star.ne', one_add_div hcos_star.ne',
    div_div_div_cancel_right₀ hcos_star.ne']

/-- Half-angle substitution formula for $\tan_{2,q}(x)$ in terms of
$t = \tau_{q^*,q}(x / 2^{2/q})$ on $[0, \pi_{2,q}/2)$ for $q > 1$. -/
theorem tanPQ_two_sub {q x : ℝ} (hq : 1 < q) (hx : x ∈ Ico (0 : ℝ) (piPQFinite 2 q / 2)) :
    tanPQ 2 q x =
      (2 : ℝ) ^ (2 / q) * tauPQ (conjExponent q) q (x / (2 : ℝ) ^ (2 / q)) /
        ((1 + tauPQ (conjExponent q) q (x / (2 : ℝ) ^ (2 / q)) ^ q) ^ (2 / q - 1) *
          (1 - tauPQ (conjExponent q) q (x / (2 : ℝ) ^ (2 / q)) ^ q)) := by
  have hy_mem := div_two_rpow_mem_Ico hq hx
  set t : ℝ := tauPQ (conjExponent q) q (x / (2 : ℝ) ^ (2 / q))
  have ht0 := tauPQ_nonneg_of_mem_halfPeriod (Real.HolderConjugate.conjExponent hq).symm.pos
    (zero_lt_one.trans hq) hy_mem.1 (lt_piPQ_conjExponent_div_two hq hy_mem.2)
  have h1t : 0 < 1 + t ^ q := add_pos_of_pos_of_nonneg zero_lt_one (rpow_nonneg ht0 _)
  have h1tsub : 0 < 1 - t ^ q := sub_pos.mpr (tauPQ_conjExponent_div_rpow_lt_one hq hx)
  have hpow : (1 + t ^ q) ^ (2 / q) = (1 + t ^ q) ^ (2 / q - 1) * (1 + t ^ q) := by
    rw [← rpow_add_one h1t.ne', sub_add_cancel]
  rw [tanPQ_def, sinPQ_two_sub hq hx, cosPQ_two_sub hq hx, div_div_div_eq]
  change (2 : ℝ) ^ (2 / q) * t * (1 + t ^ q) / ((1 + t ^ q) ^ (2 / q) * (1 - t ^ q)) =
    (2 : ℝ) ^ (2 / q) * t / ((1 + t ^ q) ^ (2 / q - 1) * (1 - t ^ q))
  rw [hpow]; field_simp [h1t.ne', (rpow_pos_of_pos h1t _).ne', h1tsub.ne']

/-- Repaired half-angle substitution formula for $\tau_{2,q}(x)$ in terms of
$t = \tau_{q^*,q}(x / 2^{2/q})$ on $[0, \pi_{2,q}/2)$ for $q > 1$. -/
theorem tauPQ_two_sub_repaired {q x : ℝ} (hq : 1 < q)
    (hx : x ∈ Ico (0 : ℝ) (piPQFinite 2 q / 2)) :
    tauPQ 2 q x =
      (2 : ℝ) ^ (2 / q) * tauPQ (conjExponent q) q (x / (2 : ℝ) ^ (2 / q)) /
        (1 - tauPQ (conjExponent q) q (x / (2 : ℝ) ^ (2 / q)) ^ q) ^ (2 / q) := by
  have h := tauPQ_two_rpow_mul hq (div_two_rpow_mem_Ico hq hx)
  rwa [mul_div_cancel₀ x (rpow_pos_of_pos two_pos _).ne'] at h

/-- Repaired cosine form of the derivative $dt / dx$ for $t(x) = \tau_{q^*,q}(x / 2^{2/q})$ on
$[0, \pi_{2,q}/2)$ with $q > 1$. -/
theorem dt_dx_repaired {q x : ℝ} (hq : 1 < q) (hx : x ∈ Ico (0 : ℝ) (piPQFinite 2 q / 2)) :
    HasDerivAt (fun s : ℝ ↦ tauPQ (conjExponent q) q (s / (2 : ℝ) ^ (2 / q)))
      (1 / ((2 : ℝ) ^ (2 / q) *
        cosPQ (conjExponent q) q (x / (2 : ℝ) ^ (2 / q)) ^ (2 / (q - 1)))) x := by
  have hy_mem := div_two_rpow_mem_Ico hq hx
  have htau := hasDerivAt_tauPQ (Real.HolderConjugate.conjExponent hq).symm.pos hq hy_mem.1
    (lt_piPQ_conjExponent_div_two hq hy_mem.2)
  have hlin : HasDerivAt (fun s : ℝ ↦ s / (2 : ℝ) ^ (2 / q)) (1 / (2 : ℝ) ^ (2 / q)) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).div_const ((2 : ℝ) ^ (2 / q))
  refine (htau.comp x hlin).congr_deriv ?_
  rw [conjExponent_div_add_sub_one hq, div_mul_div_comm, one_mul, mul_comm]

/-- Algebraic form of the derivative $dt / dx$ for $t(x) = \tau_{q^*,q}(x / 2^{2/q})$ on
$[0, \pi_{2,q}/2)$ with $q > 1$. -/
theorem dt_dx_tau_repaired {q x : ℝ} (hq : 1 < q) (hx : x ∈ Ico (0 : ℝ) (piPQFinite 2 q / 2)) :
    HasDerivAt (fun s : ℝ ↦ tauPQ (conjExponent q) q (s / (2 : ℝ) ^ (2 / q)))
      ((1 + tauPQ (conjExponent q) q (x / (2 : ℝ) ^ (2 / q)) ^ q) ^ (2 / q) /
        (2 : ℝ) ^ (2 / q)) x := by
  have hq0 := zero_lt_one.trans hq; have hq_star0 := (Real.HolderConjugate.conjExponent hq).symm.pos
  have hy_mem := div_two_rpow_mem_Ico hq hx
  have hy_star := lt_piPQ_conjExponent_div_two hq hy_mem.2
  have hcos_pos := cosPQ_pos_of_abs_lt hq_star0 hq0 (by rwa [abs_of_nonneg hy_mem.1])
  refine (dt_dx_repaired hq hx).congr_deriv ?_
  rw [one_add_tauPQ_rpow hq_star0 hq0 hy_mem.1 hy_star,
    one_div (cosPQ (conjExponent q) q (x / (2 : ℝ) ^ (2 / q)) ^ conjExponent q),
    inv_rpow (rpow_nonneg hcos_pos.le _), ← rpow_mul hcos_pos.le, conjExponent_mul_two_div hq,
    one_div]
  simp only [div_eq_mul_inv]; ring

/-! ### Repaired antiderivatives and definite integrals -/

/-- Repaired antiderivative $\frac{d}{dx} \log |\tau_{q^*,q}(x / 2^{2/q})| = (\sin_{2,q} x)^{-1}$
on $(0, \pi_{2,q}/2)$ for $q > 1$. -/
theorem hasDerivAt_log_tauPQ_half {q x : ℝ} (hq : 1 < q)
    (hx : x ∈ Ioo (0 : ℝ) (piPQFinite 2 q / 2)) :
    HasDerivAt (fun s : ℝ ↦ Real.log |tauPQ (conjExponent q) q (s / (2 : ℝ) ^ (2 / q))|)
      (sinPQ 2 q x)⁻¹ x := by
  have hpow := rpow_pos_of_pos two_pos (2 / q); have hx_Ico : x ∈ Ico 0 _ := ⟨hx.1.le, hx.2⟩
  have hy_mem := div_two_rpow_mem_Ico hq hx_Ico
  have ht_pos := tauPQ_pos_of_mem_halfPeriod (Real.HolderConjugate.conjExponent hq).symm.pos
    (zero_lt_one.trans hq) (div_pos hx.1 hpow) (lt_piPQ_conjExponent_div_two hq hy_mem.2)
  have hderiv := (dt_dx_tau_repaired hq hx_Ico).log ht_pos.ne'
  rw [show (fun s : ℝ ↦ Real.log (tauPQ (conjExponent q) q (s / (2 : ℝ) ^ (2 / q)))) =
      fun s : ℝ ↦ Real.log |tauPQ (conjExponent q) q (s / (2 : ℝ) ^ (2 / q))| from
    funext fun _ ↦ (Real.log_abs _).symm] at hderiv
  refine hderiv.congr_deriv ?_
  rw [sinPQ_two_sub hq hx_Ico, inv_div]; field_simp [hpow.ne', ht_pos.ne']

/-- Repaired definite integral $\int_a^b (\sin_{2,q} x)^{-1}\,dx$ on $(0, \pi_{2,q}/2)$ for
$q > 1$. -/
theorem integral_inv_sinPQ_two_repaired {q a b : ℝ} (hq : 1 < q)
    (ha : a ∈ Ioo (0 : ℝ) (piPQFinite 2 q / 2)) (hb : b ∈ Ioo (0 : ℝ) (piPQFinite 2 q / 2)) :
    ∫ x in a..b, (sinPQ 2 q x)⁻¹ =
      Real.log |tauPQ (conjExponent q) q (b / (2 : ℝ) ^ (2 / q))| -
        Real.log |tauPQ (conjExponent q) q (a / (2 : ℝ) ^ (2 / q))| := by
  have hq0 := zero_lt_one.trans hq; have hsub := ordConnected_Ioo.uIcc_subset ha hb
  have hint : IntervalIntegrable (fun x : ℝ ↦ (sinPQ 2 q x)⁻¹) volume a b :=
    ((continuous_sinPQ one_lt_two hq0).continuousOn.inv₀ fun _ hx ↦
      (sinPQ_pos_of_mem_halfPeriod zero_lt_two hq0 (hsub hx).1
        (coe_lt_piPQ_div_two_iff.mpr fun _ ↦ (hsub hx).2)).ne').intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hx ↦ hasDerivAt_log_tauPQ_half hq (hsub hx)) hint

/-- Repaired antiderivative
$\frac{d}{dx}\bigl[2^{2/q}\arcsin_{q/2, q}(\tau_{q^*,q}(x / 2^{2/q}))\bigr] =
(\cos_{2,q}^{2/q} x)^{-1}$ on $[0, \pi_{2,q}/2)$ for $q > 1$. -/
theorem hasDerivAt_arcsinPQ_tauPQ_half {q x : ℝ} (hq : 1 < q)
    (hx : x ∈ Ico (0 : ℝ) (piPQFinite 2 q / 2)) :
    HasDerivAt
      (fun s : ℝ ↦ (2 : ℝ) ^ (2 / q) *
        arcsinPQ (q / 2) q (tauPQ (conjExponent q) q (s / (2 : ℝ) ^ (2 / q))))
      (cosPQ 2 q x ^ (2 / q))⁻¹ x := by
  have hq0 := zero_lt_one.trans hq; have hpow := rpow_pos_of_pos two_pos (2 / q)
  have hy_mem := div_two_rpow_mem_Ico hq hx
  set t : ℝ := tauPQ (conjExponent q) q (x / (2 : ℝ) ^ (2 / q))
  have ht0 := tauPQ_nonneg_of_mem_halfPeriod (Real.HolderConjugate.conjExponent hq).symm.pos hq0
    hy_mem.1 (lt_piPQ_conjExponent_div_two hq hy_mem.2)
  have htq_lt : t ^ q < 1 := tauPQ_conjExponent_div_rpow_lt_one hq hx
  have ht_lt1 : t < 1 := by by_contra hge; push Not at hge; linarith [one_le_rpow hge hq0.le]
  have harc :=
    (hasDerivAt_arcsinPQ (q / 2) hq0 ⟨by linarith, ht_lt1⟩).comp x (dt_dx_tau_repaired hq hx)
  refine (harc.const_mul ((2 : ℝ) ^ (2 / q))).congr_deriv ?_
  have h1t_sub : 0 < 1 - t ^ q := sub_pos.mpr htq_lt
  have h1t_add : 0 < 1 + t ^ q := add_pos_of_pos_of_nonneg zero_lt_one (rpow_nonneg ht0 _)
  rw [abs_of_nonneg ht0, show -(1 / (q / 2)) = -(2 / q) by ring, rpow_neg h1t_sub.le,
    cosPQ_two_sub hq hx, div_rpow h1t_sub.le h1t_add.le, inv_div]
  dsimp only [t]
  field_simp [hpow.ne', (rpow_pos_of_pos h1t_sub _).ne', (rpow_pos_of_pos h1t_add _).ne']

/-- Repaired definite integral $\int_a^b (\cos_{2,q}^{2/q} x)^{-1}\,dx$ on $[0, \pi_{2,q}/2)$
for $q > 1$. -/
theorem integral_inv_cosPQ_two_rpow_repaired {q a b : ℝ} (hq : 1 < q)
    (ha : a ∈ Ico (0 : ℝ) (piPQFinite 2 q / 2)) (hb : b ∈ Ico (0 : ℝ) (piPQFinite 2 q / 2)) :
    ∫ x in a..b, (cosPQ 2 q x ^ (2 / q))⁻¹ =
      (2 : ℝ) ^ (2 / q) *
        (arcsinPQ (q / 2) q (tauPQ (conjExponent q) q (b / (2 : ℝ) ^ (2 / q))) -
          arcsinPQ (q / 2) q (tauPQ (conjExponent q) q (a / (2 : ℝ) ^ (2 / q)))) := by
  have hq0 := zero_lt_one.trans hq; have hsub := ordConnected_Ico.uIcc_subset ha hb
  have hint : IntervalIntegrable (fun x : ℝ ↦ (cosPQ 2 q x ^ (2 / q))⁻¹) volume a b :=
    (((continuous_cosPQ one_lt_two hq0).continuousOn.rpow_const
      fun _ _ ↦ Or.inr (div_pos two_pos hq0).le).inv₀ fun _ hx ↦
      (rpow_pos_of_pos (cosPQ_pos_of_abs_lt zero_lt_two hq0
        (coe_lt_piPQ_div_two_iff.mpr fun _ ↦ by rw [abs_of_nonneg (hsub hx).1]; exact (hsub hx).2))
        _).ne').intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hx ↦ hasDerivAt_arcsinPQ_tauPQ_half hq (hsub hx)) hint, mul_sub]

/-! ### Concrete counterexamples for source discrepancies -/

/-- Counterexample to the omitted exponent $q$ in the denominator of $\tau_{2,q}(x)$:
at $q = 2$, $x = \pi / 3$, we have $x \in [0, \pi_{2,2}/2)$,
$t = \tau_{2,2}(\pi/6) = 1 / \sqrt{3} \in (0, 1)$, and
$\tau_{2,2}(\pi/3) = \sqrt{3} \ne 2 t / (1 - t)$. -/
theorem erratum3_tau_missing_pow :
    let q : ℝ := 2; let x : ℝ := π / 3
    let t : ℝ := tauPQ (conjExponent q) q (x / (2 : ℝ) ^ (2 / q))
    x ∈ Ico (0 : ℝ) (piPQFinite 2 q / 2) ∧ t ∈ Ioo (0 : ℝ) 1 ∧
      tauPQ 2 q x ≠ (2 : ℝ) ^ (2 / q) * t / (1 - t) ^ (2 / q) := by
  dsimp only
  have h2 : (2 : ℝ) ^ (2 / (2 : ℝ)) = 2 := by norm_num
  have ht_val : tauPQ (conjExponent 2) 2 (π / 3 / (2 : ℝ) ^ (2 / (2 : ℝ))) = 1 / √3 := by
    rw [conjExponent_two, h2, tauPQ_two_two, show π / 3 / 2 = π / 6 by ring, tan_pi_div_six]
  have hsqrt_gt : (1 : ℝ) < √3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  refine ⟨pi_div_three_mem_Ico, ?_, ?_⟩
  · rw [ht_val]; exact ⟨div_pos one_pos (by positivity), (div_lt_one (by positivity)).mpr hsqrt_gt⟩
  · rw [ht_val, h2, show (2 : ℝ) / 2 = 1 by norm_num, rpow_one, tauPQ_two_two, tan_pi_div_three]
    intro heq; have h1 : 0 < √3 - 1 := sub_pos.mpr hsqrt_gt
    field_simp [(by positivity : √3 ≠ 0), h1.ne'] at heq
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Counterexample to the stray parameter $p$ in the numerator of $\tau_{2,q}(x)$:
at $p = 3$, $q = 2$, $x = \pi / 3$, the rescaled argument $x / 2^{2/p}$ lies in
$[0, \pi_{2,2}/2)$, differs from $x / 2^{2/q} = \pi / 6$, and yields both
$\tau_{2,2}(x / 2^{2/p}) \ne \tan(\pi/6)$ and an invalid formula for $\tau_{2,2}(x)$. -/
theorem erratum3_tau_stray_p :
    let p : ℝ := 3; let q : ℝ := 2; let x : ℝ := π / 3
    let t : ℝ := tauPQ (conjExponent q) q (x / (2 : ℝ) ^ (2 / q))
    let tErr : ℝ := tauPQ (conjExponent q) q (x / (2 : ℝ) ^ (2 / p))
    x / (2 : ℝ) ^ (2 / p) ∈ Ico (0 : ℝ) (piPQFinite (conjExponent q) q / 2) ∧
      tErr ≠ t ∧
      tauPQ 2 q x ≠ (2 : ℝ) ^ (2 / q) * tErr / (1 - t ^ q) ^ (2 / q) := by
  dsimp only
  obtain ⟨hpow_pos, harg_lt, harg_hi, hy_mem⟩ := erratum3_stray_p_args
  have h2 : (2 : ℝ) ^ (2 / (2 : ℝ)) = 2 := by norm_num
  have ht_lt : tauPQ (conjExponent 2) 2 (π / 3 / (2 : ℝ) ^ (2 / (2 : ℝ))) <
      tauPQ (conjExponent 2) 2 (π / 3 / (2 : ℝ) ^ (2 / (3 : ℝ))) := by
    rw [conjExponent_two, h2, tauPQ_two_two, tauPQ_two_two]
    exact strictMonoOn_tan ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      ⟨by linarith [pi_pos, div_pos (by positivity : (0 : ℝ) < π / 3) hpow_pos], harg_hi⟩ harg_lt
  refine ⟨hy_mem, ht_lt.ne', ?_⟩
  rw [tauPQ_two_sub_repaired one_lt_two pi_div_three_mem_Ico]
  have hsub_pos := sub_pos.mpr (tauPQ_conjExponent_div_rpow_lt_one one_lt_two pi_div_three_mem_Ico)
  have hfac_pos : 0 < (2 : ℝ) ^ (2 / (2 : ℝ)) /
      (1 - tauPQ (conjExponent 2) 2 (π / 3 / (2 : ℝ) ^ (2 / (2 : ℝ))) ^ (2 : ℝ)) ^
        (2 / (2 : ℝ)) := div_pos (rpow_pos_of_pos two_pos _) (rpow_pos_of_pos hsub_pos _)
  simpa only [mul_div_assoc', mul_comm _ ((2 : ℝ) ^ (2 / (2 : ℝ)))] using
    (mul_lt_mul_of_pos_right ht_lt hfac_pos).ne

/-- Counterexample to the stray parameter $p$ in $dt / dx$:
at $p = 3$, $q = 2$, $x = \pi / 3$, replacing $x / 2^{2/q}$ with $x / 2^{2/p}$ in the cosine
denominator yields a value strictly greater than the true derivative
$(1 + t^q)^{2/q} / 2^{2/q}$. -/
theorem erratum3_deriv_stray_p :
    let p : ℝ := 3; let q : ℝ := 2; let x : ℝ := π / 3
    let t : ℝ := tauPQ (conjExponent q) q (x / (2 : ℝ) ^ (2 / q))
    x / (2 : ℝ) ^ (2 / p) ∈ Ico (0 : ℝ) (piPQFinite (conjExponent q) q / 2) ∧
      1 / ((2 : ℝ) ^ (2 / q) *
        cosPQ (conjExponent q) q (x / (2 : ℝ) ^ (2 / p)) ^ (2 / (q - 1))) ≠
        (1 + t ^ q) ^ (2 / q) / (2 : ℝ) ^ (2 / q) := by
  dsimp only
  obtain ⟨hpow_pos, harg_lt, harg_hi, hy_mem⟩ := erratum3_stray_p_args
  have h2 : (2 : ℝ) ^ (2 / (2 : ℝ)) = 2 := by norm_num
  refine ⟨hy_mem, ?_⟩
  have huniq := (dt_dx_tau_repaired one_lt_two pi_div_three_mem_Ico).unique
    (dt_dx_repaired one_lt_two pi_div_three_mem_Ico)
  rw [huniq, conjExponent_two, h2, show (2 : ℝ) / ((2 : ℝ) - 1) = 2 by norm_num,
    cosPQ_two_two, cosPQ_two_two, rpow_two, rpow_two]
  have hcos_lt : cos (π / 3 / (2 : ℝ) ^ (2 / (3 : ℝ))) < cos (π / 3 / 2) :=
    strictAntiOn_cos ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      ⟨div_nonneg (by positivity) hpow_pos.le, by linarith [pi_pos]⟩ harg_lt
  have hcos_pos : 0 < cos (π / 3 / (2 : ℝ) ^ (2 / (3 : ℝ))) :=
    cos_pos_of_mem_Ioo
      ⟨by linarith [pi_pos, div_pos (by positivity : (0 : ℝ) < π / 3) hpow_pos], harg_hi⟩
  have hsq_lt := sq_lt_sq' (by linarith) hcos_lt
  exact (one_div_lt_one_div_of_lt
    (by positivity : 0 < 2 * cos (π / 3 / (2 : ℝ) ^ (2 / (3 : ℝ))) ^ 2) (by linarith)).ne'

/-- Counterexample to the inverted argument $2^{2/q} x$ inside
$\log |\tau_{q^*,q}(2^{2/q} x)|$: at $q = 2$, $a = \pi / 6$, $b = \pi / 3$, all endpoints
satisfy $a, b \in (0, \pi_{2,2}/2)$, both $2a = \pi / 3$ and $2b = 2\pi / 3$ avoid poles of
$\tan$, the printed difference vanishes, and the definite integral is strictly positive. -/
theorem erratum3_integral_inv_sinPQ_two :
    let q : ℝ := 2
    let a : ℝ := π / 6
    let b : ℝ := π / 3
    a ∈ Ioo (0 : ℝ) (piPQFinite 2 q / 2) ∧
      b ∈ Ioo (0 : ℝ) (piPQFinite 2 q / 2) ∧
      cos ((2 : ℝ) ^ (2 / q) * a) ≠ 0 ∧
      cos ((2 : ℝ) ^ (2 / q) * b) ≠ 0 ∧
      Real.log |tauPQ (conjExponent q) q ((2 : ℝ) ^ (2 / q) * b)| -
        Real.log |tauPQ (conjExponent q) q ((2 : ℝ) ^ (2 / q) * a)| = 0 ∧
      0 < ∫ x in a..b, (sinPQ 2 q x)⁻¹ ∧
      ∫ x in a..b, (sinPQ 2 q x)⁻¹ ≠
        Real.log |tauPQ (conjExponent q) q ((2 : ℝ) ^ (2 / q) * b)| -
          Real.log |tauPQ (conjExponent q) q ((2 : ℝ) ^ (2 / q) * a)| := by
  dsimp only
  have h2 : (2 : ℝ) ^ (2 / (2 : ℝ)) = 2 := by norm_num
  have ha_mem : π / 6 ∈ Ioo (0 : ℝ) (piPQFinite 2 2 / 2) := by
    rw [piPQFinite_two_two]; exact ⟨by positivity, by linarith [pi_pos]⟩
  have hb_mem : π / 3 ∈ Ioo (0 : ℝ) (piPQFinite 2 2 / 2) := by
    rw [piPQFinite_two_two]; exact ⟨by positivity, by linarith [pi_pos]⟩
  have hca : cos ((2 : ℝ) ^ (2 / (2 : ℝ)) * (π / 6)) ≠ 0 := by
    rw [h2, show 2 * (π / 6) = π / 3 by ring, cos_pi_div_three]; norm_num
  have hcb : cos ((2 : ℝ) ^ (2 / (2 : ℝ)) * (π / 3)) ≠ 0 := by
    rw [h2, show 2 * (π / 3) = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]; norm_num
  have hlog_zero :
      Real.log |tauPQ (conjExponent 2) 2 ((2 : ℝ) ^ (2 / (2 : ℝ)) * (π / 3))| -
        Real.log |tauPQ (conjExponent 2) 2 ((2 : ℝ) ^ (2 / (2 : ℝ)) * (π / 6))| = 0 := by
    rw [conjExponent_two, h2, tauPQ_two_two, tauPQ_two_two,
      show 2 * (π / 3) = π - π / 3 by ring, show 2 * (π / 6) = π / 3 by ring,
      tan_pi_sub, abs_neg, sub_self]
  have hint_pos : 0 < ∫ x in (π / 6)..(π / 3), (sinPQ 2 2 x)⁻¹ := by
    have hpos : ∀ x ∈ uIcc (π / 6) (π / 3), 0 < sin x := fun x hx ↦ by
      rw [uIcc_of_le (by linarith [pi_pos])] at hx
      exact sin_pos_of_pos_of_lt_pi (by linarith [hx.1, pi_pos]) (by linarith [hx.2, pi_pos])
    have hcont : ContinuousOn (fun x : ℝ ↦ (sinPQ 2 2 x)⁻¹) (uIcc (π / 6) (π / 3)) :=
      (continuous_sinPQ one_lt_two zero_lt_two).continuousOn.inv₀ fun x hx ↦ by
        rw [sinPQ_two_two]; exact (hpos x hx).ne'
    have hconst := intervalIntegral.integral_mono_on (a := π / 6) (b := π / 3)
      (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun x : ℝ ↦ (sinPQ 2 2 x)⁻¹) (by linarith [pi_pos])
      (intervalIntegrable_const (μ := volume)) hcont.intervalIntegrable fun x hx ↦ by
      rw [sinPQ_two_two]; exact (one_le_inv₀ (hpos x (Icc_subset_uIcc hx))).mpr (sin_le_one x)
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one,
      show π / 3 - π / 6 = π / 6 by ring] at hconst; linarith [pi_pos]
  exact ⟨ha_mem, hb_mem, hca, hcb, hlog_zero, hint_pos, by rw [hlog_zero]; exact hint_pos.ne'⟩

/-- Counterexample to the inverted argument $2^{2/q} x$ inside
$2^{2/q}\arcsin_{q/2, q}(\tau_{q^*,q}(2^{2/q} x))$: at $q = 2$, $a = 0$, $b = \pi / 12$, the
argument $2 x \in [0, \pi / 6]$ stays inside $(-\pi/2, \pi/2)$ with $\tan(2x) \in [0, 1)$,
the printed antiderivative has derivative $4 \ne 1$ at $x = 0$, and the printed definite integral
difference strictly exceeds the true integral on $[0, \pi / 12]$. -/
theorem erratum3_integral_inv_cosPQ_two_rpow :
    let q : ℝ := 2
    let a : ℝ := 0
    let b : ℝ := π / 12
    a ∈ Ico (0 : ℝ) (piPQFinite 2 q / 2) ∧
      b ∈ Ico (0 : ℝ) (piPQFinite 2 q / 2) ∧
      HasDerivAt
        (fun s : ℝ ↦ (2 : ℝ) ^ (2 / q) *
          arcsinPQ (q / 2) q (tauPQ (conjExponent q) q ((2 : ℝ) ^ (2 / q) * s)))
        4 0 ∧
      (cosPQ 2 q 0 ^ (2 / q))⁻¹ = 1 ∧
      ∫ x in a..b, (cosPQ 2 q x ^ (2 / q))⁻¹ <
        (2 : ℝ) ^ (2 / q) *
          (arcsinPQ (q / 2) q (tauPQ (conjExponent q) q ((2 : ℝ) ^ (2 / q) * b)) -
            arcsinPQ (q / 2) q (tauPQ (conjExponent q) q ((2 : ℝ) ^ (2 / q) * a))) := by
  dsimp only
  have h2 : (2 : ℝ) ^ (2 / (2 : ℝ)) = 2 := by norm_num
  have ha_mem : (0 : ℝ) ∈ Ico (0 : ℝ) (piPQFinite 2 2 / 2) := by
    rw [piPQFinite_two_two]; exact ⟨le_rfl, by positivity⟩
  have hb_mem : π / 12 ∈ Ico (0 : ℝ) (piPQFinite 2 2 / 2) := by
    rw [piPQFinite_two_two]; exact ⟨by positivity, by linarith [pi_pos]⟩
  refine ⟨ha_mem, hb_mem, ?_, ?_, ?_⟩
  · have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
    have htan : HasDerivAt (fun s : ℝ ↦ tan (2 * s)) 2 0 :=
      ((hasDerivAt_tan (by simp : cos (2 * (0 : ℝ)) ≠ 0)).comp 0 hlin).congr_deriv (by simp)
    have harc : HasDerivAt (arcsinPQ 1 2) 1 (tan (2 * (0 : ℝ))) := by
      have h0 : tan (2 * (0 : ℝ)) ∈ Ioo (-1 : ℝ) 1 := by rw [mul_zero, tan_zero]; norm_num
      simpa [abs_zero, rpow_zero] using hasDerivAt_arcsinPQ 1 zero_lt_two h0
    have hcomp : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) * arcsinPQ 1 2 (tan (2 * s))) 4 0 :=
      ((harc.comp 0 htan).const_mul (2 : ℝ)).congr_deriv (by norm_num)
    simpa only [conjExponent_two, h2, tauPQ_two_two, show (2 : ℝ) / 2 = 1 by norm_num, rpow_one]
      using hcomp
  · rw [cosPQ_two_two, cos_zero, show (2 : ℝ) / 2 = 1 by norm_num, rpow_one, inv_one]
  · rw [integral_inv_cosPQ_two_rpow_repaired one_lt_two ha_mem hb_mem, conjExponent_two, h2,
      show (2 : ℝ) / 2 = 1 by norm_num]
    simp only [tauPQ_two_two, mul_zero, zero_div, tan_zero, arcsinPQ_zero, sub_zero,
      show π / 12 / 2 = π / 24 by ring, show 2 * (π / 12) = π / 6 by ring]
    have htan_mono : ∀ ⦃u v : ℝ⦄, 0 ≤ u → v ≤ π / 4 → u < v → tan u < tan v :=
      fun _ _ _ _ huv ↦ strictMonoOn_tan ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
        ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ huv
    have htan_pos : 0 < tan (π / 24) := by
      rw [← tan_zero]; exact htan_mono le_rfl (by linarith [pi_pos]) (by positivity)
    have htan_lt := htan_mono (by positivity) (by linarith [pi_pos])
      (by linarith [pi_pos] : π / 24 < π / 6)
    have htan_lt1 : tan (π / 6) < 1 := by
      rw [← tan_pi_div_four]; exact htan_mono (by positivity) le_rfl (by linarith [pi_pos])
    linarith [strictMonoOn_arcsinPQ_Ioo 1 zero_lt_two ⟨by linarith, htan_lt.trans htan_lt1⟩
      ⟨by linarith, htan_lt1⟩ htan_lt]

end Papers.arxiv_2011_06834

end
