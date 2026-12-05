module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi-Guo Liu, "Kronecker theta function and
   a decomposition theorem for theta functions I", arXiv:2012.01670,
   https://arxiv.org/abs/2012.01670v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2012_01670.LogDerivTheta
public import Papers.arxiv_2012_01670.QuotientDecomposition

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Data.Fin.VecNotation
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Shen's Lambert Series Identities and Liu's Quarter-Nome Analogue

This module formalizes Section 6.4 of Zhi-Guo Liu, *Kronecker theta function and a decomposition
theorem for theta functions I* (`arXiv:2012.01670`) in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2012_01670.two_mul_theta1_two_mul_theta4_two_mul`,
  `Papers.arxiv_2012_01670.two_mul_theta1_two_mul_sq_source_counterexample`,
  `Papers.arxiv_2012_01670.theta1_half_mul_theta2_half`: half-modulus doubling identities for
  theta products and the counterexample to the source misprint in the doubling identity.
- `Papers.arxiv_2012_01670.shen_lambert_cot_meromorphic`,
  `Papers.arxiv_2012_01670.shen_lambert_cot`: Shen's cotangent Lambert series identity and its
  meromorphic logarithmic-derivative decomposition.
- `Papers.arxiv_2012_01670.shen_lambert_cos_add`,
  `Papers.arxiv_2012_01670.shen_eqn2_source_counterexample`,
  `Papers.arxiv_2012_01670.shen_lambert_cos_sub`: Shen's cosine Lambert series identities, the
  repaired numerator in the addition formula, and its counterexample.
- `Papers.arxiv_2012_01670.shen_lambert_csc_meromorphic`,
  `Papers.arxiv_2012_01670.shen_lambert_csc`,
  `Papers.arxiv_2012_01670.liu_lambert_jell12`: Shen's cosecant Lambert series identity and Liu's
  quarter-nome Lambert series identity.

## Source correspondence

- `main.tex`, Section 6.4 (lines 955--1027):
  - Theorem (, , lines 958--994):
    `two_mul_theta1_two_mul_theta4_two_mul`, `shen_lambert_cot_meromorphic`, `shen_lambert_cot`.
  - Theorem (, , ,
    , , lines 998--1025): `shen_lambert_cos_add`,
    `shen_lambert_cos_sub`, `shen_lambert_csc_meromorphic`, `shen_lambert_csc`,
    `liu_lambert_jell12`.

## Formalization Notes

- In the proof of Theorem 6.5 (line 971 of `arXiv:2012.01670`), the intermediate doubling relation
  prints $2\theta_1(y \mid 2\tau)\theta_1(y \mid 2\tau) =
  \theta_2(0 \mid \tau)\theta_1(y \mid \tau)$ instead of
  $2\theta_1(y \mid 2\tau)\theta_4(y \mid 2\tau) = \theta_2(0 \mid \tau)
  \theta_1(y \mid \tau)$. The repaired identity is proved in
  `two_mul_theta1_two_mul_theta4_two_mul` and the printed relation is refuted at $\tau = i$,
  $y = \pi i$ by `two_mul_theta1_two_mul_sq_source_counterexample`.
- In Theorem 6.6, Eq. (6.32) (, line 1001 of `arXiv:2012.01670`), the numerator
  prints $\theta_4(x + y \mid \tau)\theta_4(x - y \mid 2\tau)$ instead of
  $\theta_4(x + y \mid 2\tau)\theta_4(x - y \mid 2\tau)$. The repaired identity is proved in
  `shen_lambert_cos_add` and the printed formula is refuted at $\tau = i$, $x = y = \pi / 4$ by
  `shen_eqn2_source_counterexample`.
-/

public section

namespace Papers.arxiv_2012_01670

/-! ### 1. Half-Modulus Doubling Identities and First Source Counterexample -/

private lemma norm_sq_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hq two_ne_zero

private lemma multipliable_one_sub_pow_odd_mul {q w : ℂ} (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ ↦ 1 - q ^ (2 * n + 1) * w := by
  refine (TauCeti.multipliable_one_sub_pow_mul (norm_sq_lt_one hq) (q⁻¹ * w)).congr fun n ↦ ?_
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  · rw [← pow_mul, show 2 * (n + 1) = (2 * n + 1) + 1 by ring, pow_succ]
    field_simp [hq0]

private lemma tprod_even_odd_split_one_sub {q w : ℂ} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 - q ^ (n + 1) * w)) =
      (∏' n : ℕ, (1 - q ^ (2 * n + 1) * w)) * (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1) * w)) := by
  have hm : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1) * w :=
    TauCeti.multipliable_one_sub_pow_mul hq w
  have hm_odd : Multipliable fun n : ℕ ↦ 1 - q ^ (2 * n + 1) * w :=
    multipliable_one_sub_pow_odd_mul hq
  have hm_even : Multipliable fun n : ℕ ↦ 1 - (q ^ 2) ^ (n + 1) * w :=
    TauCeti.multipliable_one_sub_pow_mul (norm_sq_lt_one hq) w
  rw [← (hm.hasProd.prod_fin_mul_add_nat 2).tprod_eq, ← hm_odd.tprod_mul hm_even]
  refine tprod_congr fun n ↦ ?_
  rw [Fin.prod_univ_two, Fin.val_zero, Fin.val_one]
  ring

/-- Half-modulus doubling identity for $\theta_1\theta_4$: for $\mathrm{Im}\,\tau > 0$ and all
$y \in \mathbb{C}$,
$2\theta_1(y \mid 2\tau)\theta_4(y \mid 2\tau) = \theta_2(0 \mid \tau)\theta_1(y \mid \tau)$. -/
theorem two_mul_theta1_two_mul_theta4_two_mul (y : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    2 * theta1 y (2 * τ) * theta4 y (2 * τ) = theta2 0 τ * theta1 y τ := by
  have h2τ : 0 < (2 * τ).im := by simpa using mul_pos two_pos hτ
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  have hq2 : ‖qParam (2 * τ)‖ < 1 := norm_qParam_lt_one h2τ
  have hq2_eq : qParam (2 * τ) = qParam τ ^ 2 := by
    rw [← qPow_one, qPow_mul_tau, show (2 : ℂ) * 1 = ((2 : ℕ) : ℂ) by norm_num, qPow_natCast]
  have hq_half : ∀ n : ℕ, qPow (2 * τ) ((n : ℂ) + 1 / 2) = qParam τ ^ (2 * n + 1) := fun n ↦ by
    rw [qPow_mul_tau, show (2 : ℂ) * ((n : ℂ) + 1 / 2) = ((2 * n + 1 : ℕ) : ℂ) by push_cast; ring,
      qPow_natCast]
  have hm_sub : Multipliable fun n : ℕ ↦ 1 - qParam τ ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq 1
  have hm_add : Multipliable fun n : ℕ ↦ 1 + qParam τ ^ (n + 1) :=
    TauCeti.multipliable_one_add_pow hq
  have hm_sub2 : Multipliable fun n : ℕ ↦ 1 - qParam (2 * τ) ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq2 1
  have hm_o1 : Multipliable fun n : ℕ ↦
      1 - qPow (2 * τ) ((n : ℂ) + 1 / 2) * Complex.exp (2 * Complex.I * y) := by
    simp_rw [hq_half]; exact multipliable_one_sub_pow_odd_mul hq
  have hm_o2 : Multipliable fun n : ℕ ↦
      1 - qPow (2 * τ) ((n : ℂ) + 1 / 2) * Complex.exp (-2 * Complex.I * y) := by
    simp_rw [hq_half]; exact multipliable_one_sub_pow_odd_mul hq
  have ht1_2 : theta1 y (2 * τ) = 2 * qPow (2 * τ) (1 / 8) * Complex.sin y *
      (∏' n : ℕ, (1 - qParam (2 * τ) ^ (n + 1))) *
      (∏' n : ℕ, (1 - qParam (2 * τ) ^ (n + 1) * Complex.exp (2 * Complex.I * y))) *
      (∏' n : ℕ, (1 - qParam (2 * τ) ^ (n + 1) * Complex.exp (-2 * Complex.I * y))) := by
    rw [theta1_eq_tprod y h2τ, (hm_sub2.mul (TauCeti.multipliable_one_sub_pow_mul hq2 _)).tprod_mul
      (TauCeti.multipliable_one_sub_pow_mul hq2 _),
      hm_sub2.tprod_mul (TauCeti.multipliable_one_sub_pow_mul hq2 _)]
    ring
  have ht4_2 : theta4 y (2 * τ) = (∏' n : ℕ, (1 - qParam (2 * τ) ^ (n + 1))) *
      (∏' n : ℕ, (1 - qPow (2 * τ) ((n : ℂ) + 1 / 2) * Complex.exp (2 * Complex.I * y))) *
      (∏' n : ℕ, (1 - qPow (2 * τ) ((n : ℂ) + 1 / 2) * Complex.exp (-2 * Complex.I * y))) := by
    rw [theta4_eq_tprod y h2τ, (hm_sub2.mul hm_o1).tprod_mul hm_o2, hm_sub2.tprod_mul hm_o1]
  have ht2_0 : theta2 0 τ = 2 * qPow τ (1 / 8) * (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) *
      (∏' n : ℕ, (1 + qParam τ ^ (n + 1))) ^ 2 := by
    rw [theta2_eq_tprod 0 hτ]
    simp only [Complex.cos_zero, mul_one, mul_zero, Complex.exp_zero]
    rw [(hm_sub.mul hm_add).tprod_mul hm_add, hm_sub.tprod_mul hm_add]; ring
  have ht1_1 : theta1 y τ = 2 * qPow τ (1 / 8) * Complex.sin y *
      (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) *
      (∏' n : ℕ, (1 - qParam τ ^ (n + 1) * Complex.exp (2 * Complex.I * y))) *
      (∏' n : ℕ, (1 - qParam τ ^ (n + 1) * Complex.exp (-2 * Complex.I * y))) := by
    rw [theta1_eq_tprod y hτ, (hm_sub.mul (TauCeti.multipliable_one_sub_pow_mul hq _)).tprod_mul
      (TauCeti.multipliable_one_sub_pow_mul hq _),
      hm_sub.tprod_mul (TauCeti.multipliable_one_sub_pow_mul hq _)]
    ring
  have hprod_sq : (∏' n : ℕ, (1 - qParam (2 * τ) ^ (n + 1))) =
      (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) * (∏' n : ℕ, (1 + qParam τ ^ (n + 1))) := by
    rw [← hm_sub.tprod_mul hm_add]; exact tprod_congr fun n ↦ by rw [hq2_eq]; ring
  have he_pos : (∏' n : ℕ, (1 - qParam τ ^ (n + 1) * Complex.exp (2 * Complex.I * y))) =
      (∏' n : ℕ, (1 - qPow (2 * τ) ((n : ℂ) + 1 / 2) * Complex.exp (2 * Complex.I * y))) *
        (∏' n : ℕ, (1 - qParam (2 * τ) ^ (n + 1) * Complex.exp (2 * Complex.I * y))) := by
    rw [tprod_even_odd_split_one_sub hq]; simp_rw [hq_half, hq2_eq]
  have he_neg : (∏' n : ℕ, (1 - qParam τ ^ (n + 1) * Complex.exp (-2 * Complex.I * y))) =
      (∏' n : ℕ, (1 - qPow (2 * τ) ((n : ℂ) + 1 / 2) * Complex.exp (-2 * Complex.I * y))) *
        (∏' n : ℕ, (1 - qParam (2 * τ) ^ (n + 1) * Complex.exp (-2 * Complex.I * y))) := by
    rw [tprod_even_odd_split_one_sub hq]; simp_rw [hq_half, hq2_eq]
  have hqpow : qPow (2 * τ) (1 / 8) = qPow τ (1 / 8) * qPow τ (1 / 8) := by
    rw [qPow_mul_tau, ← qPow_add]; congr 1; ring
  rw [ht1_2, ht4_2, ht2_0, ht1_1, hprod_sq, he_pos, he_neg, hqpow]; ring

/-- Counterexample at $\tau = i, y = \pi i$ refuting the source misprint
$2\theta_1(y \mid 2\tau)^2 = \theta_2(0 \mid \tau)\theta_1(y \mid \tau)$. -/
theorem two_mul_theta1_two_mul_sq_source_counterexample :
    0 < Complex.I.im ∧
      2 * theta1 (Real.pi * Complex.I) (2 * Complex.I) *
          theta1 (Real.pi * Complex.I) (2 * Complex.I) ≠
        theta2 0 Complex.I * theta1 (Real.pi * Complex.I) Complex.I := by
  have hI : 0 < Complex.I.im := by simp
  have h2I : 0 < (2 * Complex.I).im := by simp
  refine ⟨hI, ?_⟩
  have hzero : theta1 (Real.pi * Complex.I) Complex.I = 0 := by
    rw [theta1_eq_zero_iff _ hI, mem_periodLattice_iff]; exact ⟨0, 1, by simp⟩
  have hval : theta1 (Real.pi * Complex.I) (2 * Complex.I) =
      Complex.I * qPow (2 * Complex.I) (-1 / 8) * theta4 0 (2 * Complex.I) := by
    simpa [show (0 : ℂ) + Real.pi * (2 * Complex.I) / 2 = Real.pi * Complex.I by ring] using
      theta1_add_pi_mul_tau_div_two 0 h2I
  have hne : theta1 (Real.pi * Complex.I) (2 * Complex.I) ≠ 0 := by
    rw [hval]
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (qPow_ne_zero _ _)) (theta4_zero_ne_zero h2I)
  rw [hzero, mul_zero]; exact mul_ne_zero (mul_ne_zero two_ne_zero hne) hne

private lemma tprod_one_sub_mul_one_add {q z : ℂ} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 - q ^ (n + 1) * z)) * (∏' n : ℕ, (1 + q ^ (n + 1) * z)) =
      ∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1) * z ^ 2) := by
  have h1 := TauCeti.multipliable_one_sub_pow_mul hq z
  have h2 : Multipliable fun n : ℕ ↦ 1 + q ^ (n + 1) * z := by
    simpa [sub_neg_eq_add] using TauCeti.multipliable_one_sub_pow_mul hq (-z)
  rw [← h1.tprod_mul h2]; exact tprod_congr fun n ↦ by ring

/-- Half-modulus product identity for $\theta_1(w \mid \tau/2)\theta_2(w \mid \tau/2)$: for
$\mathrm{Im}\,\tau > 0$ and all $w \in \mathbb{C}$,
$\theta_1(w \mid \tau/2)\theta_2(w \mid \tau/2) = \theta_4(0 \mid \tau)\theta_1(2w \mid \tau)$. -/
theorem theta1_half_mul_theta2_half (w : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta1 w (τ / 2) * theta2 w (τ / 2) = theta4 0 τ * theta1 (2 * w) τ := by
  have hτ2 : 0 < (τ / 2).im := by simpa [Complex.div_ofNat_im] using half_pos hτ
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  have hqs : ‖qParam (τ / 2)‖ < 1 := norm_qParam_lt_one hτ2
  have hq_sq' : qParam (τ / 2) ^ 2 = qParam τ := by
    rw [← qPow_natCast, show τ / 2 = (1 / 2 : ℂ) * τ by ring, qPow_mul_tau]; simp
  have hq_half : ∀ n : ℕ, qPow τ ((n : ℂ) + 1 / 2) = qParam (τ / 2) ^ (2 * n + 1) := fun n ↦ by
    rw [qPow_def, qParam_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hm_s : Multipliable fun n : ℕ ↦ 1 - qParam (τ / 2) ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hqs 1
  have hm_s1a : Multipliable fun n : ℕ ↦
      1 + qParam (τ / 2) ^ (n + 1) * Complex.exp (2 * Complex.I * w) := by
    simpa [sub_neg_eq_add] using
      TauCeti.multipliable_one_sub_pow_mul hqs (-Complex.exp (2 * Complex.I * w))
  have hm_s2a : Multipliable fun n : ℕ ↦
      1 + qParam (τ / 2) ^ (n + 1) * Complex.exp (-2 * Complex.I * w) := by
    simpa [sub_neg_eq_add] using
      TauCeti.multipliable_one_sub_pow_mul hqs (-Complex.exp (-2 * Complex.I * w))
  have hm_q : Multipliable fun n : ℕ ↦ 1 - qParam τ ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq 1
  have hm_o : Multipliable fun n : ℕ ↦ 1 - qPow τ ((n : ℂ) + 1 / 2) := by
    simp_rw [hq_half]; simpa using multipliable_one_sub_pow_odd_mul (w := 1) hqs
  have ht1_half : theta1 w (τ / 2) = 2 * qPow (τ / 2) (1 / 8) * Complex.sin w *
      (∏' n : ℕ, (1 - qParam (τ / 2) ^ (n + 1))) *
      (∏' n : ℕ, (1 - qParam (τ / 2) ^ (n + 1) * Complex.exp (2 * Complex.I * w))) *
      (∏' n : ℕ, (1 - qParam (τ / 2) ^ (n + 1) * Complex.exp (-2 * Complex.I * w))) := by
    rw [theta1_eq_tprod w hτ2, (hm_s.mul (TauCeti.multipliable_one_sub_pow_mul hqs _)).tprod_mul
      (TauCeti.multipliable_one_sub_pow_mul hqs _),
      hm_s.tprod_mul (TauCeti.multipliable_one_sub_pow_mul hqs _)]
    ring
  have ht2_half : theta2 w (τ / 2) = 2 * qPow (τ / 2) (1 / 8) * Complex.cos w *
      (∏' n : ℕ, (1 - qParam (τ / 2) ^ (n + 1))) *
      (∏' n : ℕ, (1 + qParam (τ / 2) ^ (n + 1) * Complex.exp (2 * Complex.I * w))) *
      (∏' n : ℕ, (1 + qParam (τ / 2) ^ (n + 1) * Complex.exp (-2 * Complex.I * w))) := by
    rw [theta2_eq_tprod w hτ2, (hm_s.mul hm_s1a).tprod_mul hm_s2a, hm_s.tprod_mul hm_s1a]; ring
  have ht4_0 : theta4 0 τ =
      (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) * (∏' n : ℕ, (1 - qPow τ ((n : ℂ) + 1 / 2))) ^ 2 := by
    rw [theta4_eq_tprod 0 hτ]; simp only [mul_zero, Complex.exp_zero, mul_one]
    rw [(hm_q.mul hm_o).tprod_mul hm_o, hm_q.tprod_mul hm_o]; ring
  have ht1_2w : theta1 (2 * w) τ = 2 * qPow τ (1 / 8) * Complex.sin (2 * w) *
      (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) *
      (∏' n : ℕ, (1 - qParam τ ^ (n + 1) * Complex.exp (2 * Complex.I * (2 * w)))) *
      (∏' n : ℕ, (1 - qParam τ ^ (n + 1) * Complex.exp (-2 * Complex.I * (2 * w)))) := by
    rw [theta1_eq_tprod (2 * w) hτ,
      (hm_q.mul (TauCeti.multipliable_one_sub_pow_mul hq _)).tprod_mul
        (TauCeti.multipliable_one_sub_pow_mul hq _),
      hm_q.tprod_mul (TauCeti.multipliable_one_sub_pow_mul hq _)]
    ring
  have hsplit_s : (∏' n : ℕ, (1 - qParam (τ / 2) ^ (n + 1))) =
      (∏' n : ℕ, (1 - qPow τ ((n : ℂ) + 1 / 2))) * (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) := by
    simpa only [mul_one, hq_half, hq_sq'] using tprod_even_odd_split_one_sub (w := 1) hqs
  have hprod_pos := tprod_one_sub_mul_one_add (z := Complex.exp (2 * Complex.I * w)) hqs
  have hprod_neg := tprod_one_sub_mul_one_add (z := Complex.exp (-2 * Complex.I * w)) hqs
  rw [hq_sq', show Complex.exp (2 * Complex.I * w) ^ 2 = Complex.exp (2 * Complex.I * (2 * w)) by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring] at hprod_pos
  rw [hq_sq', show Complex.exp (-2 * Complex.I * w) ^ 2 = Complex.exp (-2 * Complex.I * (2 * w)) by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring] at hprod_neg
  have hqpow : qPow (τ / 2) (1 / 8) * qPow (τ / 2) (1 / 8) = qPow τ (1 / 8) := by
    rw [show τ / 2 = (1 / 2 : ℂ) * τ by ring, qPow_mul_tau, ← qPow_add]; congr 1; ring
  have hsin : 2 * Complex.sin w * Complex.cos w = Complex.sin (2 * w) :=
    (Complex.sin_two_mul w).symm
  rw [ht1_half, ht2_half, ht4_0, ht1_2w, hsplit_s, ← hsin, ← hqpow, ← hprod_pos, ← hprod_neg]
  ring

/-! ### 2. Shen's Cotangent Lambert Series Identity -/

private lemma im_two_mul {τ : ℂ} (hτ : 0 < τ.im) : 0 < (2 * τ).im := by
  simpa using mul_pos two_pos hτ

private lemma im_int_mul_pi_add_int_mul_pi_tau (m n : ℤ) (τ : ℂ) :
    ((m : ℂ) * Real.pi + (n : ℂ) * Real.pi * τ).im = (n : ℝ) * (Real.pi * τ.im) := by
  rw [show (m : ℂ) * Real.pi + (n : ℂ) * Real.pi * τ =
      (((m : ℝ) * Real.pi : ℝ) : ℂ) + (((n : ℝ) * Real.pi : ℝ) : ℂ) * τ by push_cast; ring,
    Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
  ring

private lemma isCompleteModPeriodZeroFamily_theta1_two_mul_tau {τ : ℂ} (hτ : 0 < τ.im) :
    IsCompleteModPeriodZeroFamily (2 * τ) (fun w ↦ theta1 w τ) ![(0 : ℂ), Real.pi * τ] := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    fin_cases k
    · simp
    · rw [theta1_eq_zero_iff _ hτ, mem_periodLattice_iff]
      exact ⟨0, 1, by simp⟩
  · intro i j hij
    rw [ModPeriodEquiv_iff, mem_periodLattice_iff]
    rintro ⟨m, n, hmn⟩
    have him : ((m : ℂ) * Real.pi + (n : ℂ) * Real.pi * (2 * τ)).im =
        (2 * (n : ℝ)) * (Real.pi * τ.im) := by
      rw [im_int_mul_pi_add_int_mul_pi_tau,
        show (2 : ℂ) * τ = ((2 : ℝ) : ℂ) * τ by norm_num, Complex.im_ofReal_mul]
      ring
    have hpi_tau : 0 < Real.pi * τ.im := mul_pos Real.pi_pos hτ
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · have him' := congrArg Complex.im hmn
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_sub, Complex.neg_im] at him'
      rw [him, Complex.im_ofReal_mul] at him'
      have h1 : (2 * (n : ℝ)) = -1 := by
        apply mul_right_cancel₀ hpi_tau.ne'
        linarith
      have h1z : 2 * n = -1 := by exact_mod_cast h1
      omega
    · have him' := congrArg Complex.im hmn
      simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.zero_eta, Matrix.cons_val_zero, sub_zero] at him'
      rw [him, Complex.im_ofReal_mul] at him'
      have h1 : (2 * (n : ℝ)) = 1 := by
        apply mul_right_cancel₀ hpi_tau.ne'
        linarith
      have h1z : 2 * n = 1 := by exact_mod_cast h1
      omega
    · exact hij rfl
  · intro w hw
    rw [theta1_eq_zero_iff _ hτ, mem_periodLattice_iff] at hw
    obtain ⟨m, n, hmn⟩ := hw
    rcases Int.emod_two_eq_zero_or_one n with hn | hn
    · refine ⟨0, ModPeriodEquiv_iff.mpr (mem_periodLattice_iff.mpr ⟨m, n / 2, ?_⟩)⟩
      have hn' : (n : ℂ) = 2 * ((n / 2 : ℤ) : ℂ) := by exact_mod_cast (by omega : n = 2 * (n / 2))
      simp only [Matrix.cons_val_zero, sub_zero]
      rw [hmn, hn']; ring
    · refine ⟨1, ModPeriodEquiv_iff.mpr (mem_periodLattice_iff.mpr ⟨m, n / 2, ?_⟩)⟩
      have hn' : (n : ℂ) = 2 * ((n / 2 : ℤ) : ℂ) + 1 := by
        exact_mod_cast (by omega : n = 2 * (n / 2) + 1)
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hmn, hn']; ring

private lemma complex_sin_int_mul_pi (m : ℤ) : Complex.sin ((m : ℂ) * Real.pi) = 0 := by
  rw [Complex.sin_eq_zero_iff]
  exact ⟨m, by ring⟩

private lemma theta1_ne_zero_of_abs_im_lt {w τ : ℂ} (hτ : 0 < τ.im)
    (hw_im : |w.im| < Real.pi * τ.im) (hw_sin : Complex.sin w ≠ 0) :
    theta1 w τ ≠ 0 := by
  intro h0
  rw [theta1_eq_zero_iff w hτ, mem_periodLattice_iff] at h0
  obtain ⟨m, n, hmn⟩ := h0
  have him : w.im = (n : ℝ) * (Real.pi * τ.im) := by
    rw [hmn, im_int_mul_pi_add_int_mul_pi_tau]
  have hpi_tau : 0 < Real.pi * τ.im := mul_pos Real.pi_pos hτ
  have hn_lt : |(n : ℝ)| < 1 := by
    have h1 : |(n : ℝ)| * (Real.pi * τ.im) < 1 * (Real.pi * τ.im) := by
      calc |(n : ℝ)| * (Real.pi * τ.im)
          = |(n : ℝ)| * |Real.pi * τ.im| := by rw [abs_of_pos hpi_tau]
        _ = |w.im| := by rw [← abs_mul, ← him]
        _ < 1 * (Real.pi * τ.im) := by linarith
    exact lt_of_mul_lt_mul_right h1 hpi_tau.le
  have hn0 : n = 0 := by
    have h1 : |n| < 1 := by exact_mod_cast hn_lt
    rcases le_or_gt 0 n with hn | hn
    · rw [abs_of_nonneg hn] at h1; omega
    · rw [abs_of_neg hn] at h1; omega
  rw [hn0, Int.cast_zero, zero_mul, zero_mul, add_zero] at hmn
  exact hw_sin (hmn ▸ complex_sin_int_mul_pi m)

private lemma theta4_two_mul_ne_zero_of_abs_im_lt {w τ : ℂ} (hτ : 0 < τ.im)
    (hw_im : |w.im| < Real.pi * τ.im) :
    theta4 w (2 * τ) ≠ 0 := by
  have h2τ : 0 < (2 * τ).im := im_two_mul hτ
  intro h0
  rw [theta4_eq_zero_iff w h2τ, mem_periodLattice_iff] at h0
  obtain ⟨m, n, hmn⟩ := h0
  have hw_eq : w = (m : ℂ) * Real.pi + ((2 * n - 1 : ℤ) : ℂ) * Real.pi * τ := by
    push_cast
    linear_combination hmn
  have him : w.im = ((2 * n - 1 : ℤ) : ℝ) * (Real.pi * τ.im) := by
    rw [hw_eq, im_int_mul_pi_add_int_mul_pi_tau]
  have hpi_tau : 0 < Real.pi * τ.im := mul_pos Real.pi_pos hτ
  have hge_z : (1 : ℤ) ≤ |2 * n - 1| := by
    rcases le_or_gt 0 (2 * n - 1) with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_neg h]; omega
  have hge : (1 : ℝ) ≤ |((2 * n - 1 : ℤ) : ℝ)| := by exact_mod_cast hge_z
  have hle : Real.pi * τ.im ≤ |w.im| := by
    rw [him, abs_mul, abs_of_pos hpi_tau]
    nlinarith
  linarith

/-- Meromorphic logarithmic-derivative decomposition for Shen's cotangent Lambert identity:
for $\mathrm{Im}\,\tau > 0$ with $\theta_1(x \mid \tau) \ne 0$, $\theta_1(y \mid \tau) \ne 0$,
$\theta_4(x \mid 2\tau) \ne 0$, and $\theta_4(y \mid 2\tau) \ne 0$,
$$\frac{2\theta_3(0\mid\tau)\theta_4(0\mid\tau)\theta_1(x+y\mid 2\tau)\theta_4(x-y\mid 2\tau)}
{\theta_1(x\mid\tau)\theta_1(y\mid\tau)} =
\left(\frac{\theta_1'(x\mid 2\tau)}{\theta_1(x\mid 2\tau)} -
\frac{\theta_4'(x\mid 2\tau)}{\theta_4(x\mid 2\tau)}\right) +
\left(\frac{\theta_1'(y\mid 2\tau)}{\theta_1(y\mid 2\tau)} -
\frac{\theta_4'(y\mid 2\tau)}{\theta_4(y\mid 2\tau)}\right).$$ -/
theorem shen_lambert_cot_meromorphic {x y τ : ℂ} (hτ : 0 < τ.im)
    (hx : theta1 x τ ≠ 0) (hy : theta1 y τ ≠ 0)
    (hx4 : theta4 x (2 * τ) ≠ 0) (hy4 : theta4 y (2 * τ) ≠ 0) :
    2 * theta3 0 τ * theta4 0 τ * theta1 (x + y) (2 * τ) * theta4 (x - y) (2 * τ) /
        (theta1 x τ * theta1 y τ) =
      (deriv (fun w ↦ theta1 w (2 * τ)) x / theta1 x (2 * τ) -
          deriv (fun w ↦ theta4 w (2 * τ)) x / theta4 x (2 * τ)) +
        (deriv (fun w ↦ theta1 w (2 * τ)) y / theta1 y (2 * τ) -
          deriv (fun w ↦ theta4 w (2 * τ)) y / theta4 y (2 * τ)) := by
  have h2τ : 0 < (2 * τ).im := im_two_mul hτ
  let F : ℂ → ℂ := fun w ↦ theta1 (w + y) (2 * τ) * theta4 (w - y) (2 * τ)
  let G : ℂ → ℂ := fun w ↦ theta1 w τ
  have hF : Differentiable ℂ F :=
    ((differentiable_theta1 h2τ).comp (differentiable_id.add (differentiable_const y))).mul
      ((differentiable_theta4 h2τ).comp (differentiable_id.sub (differentiable_const y)))
  have hG : Differentiable ℂ G := differentiable_theta1 hτ
  let c₂ : ℂ → ℂ := fun w ↦ qParam τ ^ 2 * Complex.exp (4 * Complex.I * w)
  have hc₁ : (-1 : ℂ) ≠ 0 := by norm_num
  have hc₂ : ∀ w : ℂ, c₂ w ≠ 0 := fun w ↦
    mul_ne_zero (pow_ne_zero 2 (qParam_ne_zero τ)) (Complex.exp_ne_zero _)
  have hF_pi : ∀ w : ℂ, F w = (-1 : ℂ) * F (w + Real.pi) := fun w ↦ by
    dsimp only [F]
    rw [show w + Real.pi + y = (w + y) + Real.pi by ring,
      show w + Real.pi - y = (w - y) + Real.pi by ring,
      theta1_add_pi _ h2τ, theta4_add_pi _ h2τ]
    ring
  have hG_pi : ∀ w : ℂ, G w = (-1 : ℂ) * G (w + Real.pi) := fun w ↦ by
    dsimp only [G]
    rw [theta1_add_pi _ hτ]
    ring
  have hq2τ : qPow (2 * τ) (1 / 2) * qPow (2 * τ) (1 / 2) = qParam τ ^ 2 := by
    rw [← qPow_add, show (1 / 2 : ℂ) + 1 / 2 = 1 by ring, qPow_mul_tau, mul_one,
      show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, qPow_natCast]
  have hF_tau : ∀ w : ℂ, F w = c₂ w * F (w + Real.pi * (2 * τ)) := fun w ↦ by
    dsimp only [F, c₂]
    rw [show w + Real.pi * (2 * τ) + y = (w + y) + Real.pi * (2 * τ) by ring,
      show w + Real.pi * (2 * τ) - y = (w - y) + Real.pi * (2 * τ) by ring,
      theta1_eq_neg_qPow_mul_exp_mul_add_pi_mul_tau (w + y) h2τ,
      theta4_eq_neg_qPow_mul_exp_mul_add_pi_mul_tau (w - y) h2τ]
    have hexp : Complex.exp (2 * Complex.I * (w + y)) * Complex.exp (2 * Complex.I * (w - y)) =
        Complex.exp (4 * Complex.I * w) := by rw [← Complex.exp_add]; congr 1; ring
    rw [← hq2τ, ← hexp]; ring
  have hG_tau : ∀ w : ℂ, G w = c₂ w * G (w + Real.pi * (2 * τ)) := fun w ↦ by
    dsimp only [G, c₂]
    have h := theta1_add_int_mul_pi_add_int_mul_pi_tau w hτ 0 2
    rw [show w + ((0 : ℤ) : ℂ) * Real.pi + ((2 : ℤ) : ℂ) * Real.pi * τ =
        w + Real.pi * (2 * τ) by push_cast; ring] at h
    have hq : qParam τ ^ 2 * qPow τ (-((2 : ℤ) : ℂ) ^ 2 / 2) = 1 := by
      rw [← qPow_natCast, ← qPow_add,
        show ((2 : ℕ) : ℂ) + -((2 : ℤ) : ℂ) ^ 2 / 2 = 0 by norm_num, qPow_zero]
    have he : Complex.exp (4 * Complex.I * w) *
        Complex.exp (-2 * ((2 : ℤ) : ℂ) * Complex.I * w) = 1 := by
      rw [← Complex.exp_add,
        show 4 * Complex.I * w + -2 * ((2 : ℤ) : ℂ) * Complex.I * w = 0 by push_cast; ring,
        Complex.exp_zero]
    rw [h, show (-1 : ℂ) ^ ((0 : ℤ) + 2) = 1 by norm_num, one_mul]
    linear_combination -theta1 w τ *
      (Complex.exp (4 * Complex.I * w) * Complex.exp (-2 * ((2 : ℤ) : ℂ) * Complex.I * w) * hq + he)
  have hG_simple : ∀ w : ℂ, G w = 0 → deriv G w ≠ 0 := fun w hw ↦
    deriv_theta1_ne_zero_of_mem_periodLattice hτ ((theta1_eq_zero_iff w hτ).mp hw)
  obtain ⟨⟨C, hpt⟩, _⟩ := elliptic_quotient_decomposition h2τ hF hG hc₁ hc₂ hF_pi hF_tau hG_pi
    hG_tau hG_simple (isCompleteModPeriodZeroFamily_theta1_two_mul_tau hτ)
  have hres0 : F 0 / deriv G 0 = theta1 y τ / (2 * theta3 0 τ * theta4 0 τ) := by
    have hF0 : F 0 = theta1 y (2 * τ) * theta4 y (2 * τ) := by
      dsimp only [F]; simp [theta4_neg]
    have hdG0 : deriv G 0 = theta2 0 τ * theta3 0 τ * theta4 0 τ :=
      deriv_theta1_zero_eq_theta2_zero_mul_theta3_zero_mul_theta4_zero hτ
    have hdub := two_mul_theta1_two_mul_theta4_two_mul y hτ
    have ht2 : theta2 0 τ ≠ 0 := theta2_zero_ne_zero hτ
    have ht3 : theta3 0 τ ≠ 0 := theta3_zero_ne_zero hτ
    have ht4 : theta4 0 τ ≠ 0 := theta4_zero_ne_zero hτ
    rw [hF0, hdG0, div_eq_div_iff (mul_ne_zero (mul_ne_zero ht2 ht3) ht4)
      (mul_ne_zero (mul_ne_zero two_ne_zero ht3) ht4)]
    linear_combination (theta3 0 τ * theta4 0 τ) * hdub
  have hres1 : F (Real.pi * τ) / deriv G (Real.pi * τ) = -(F 0 / deriv G 0) := by
    have hF1_a : theta1 (Real.pi * τ + y) (2 * τ) =
        Complex.I * qPow (2 * τ) (-1 / 8) * Complex.exp (-Complex.I * y) * theta4 y (2 * τ) := by
      rw [show Real.pi * τ + y = y + Real.pi * (2 * τ) / 2 by ring]
      exact theta1_add_pi_mul_tau_div_two y h2τ
    have hF1_b : theta4 (Real.pi * τ - y) (2 * τ) =
        -Complex.I * qPow (2 * τ) (-1 / 8) * Complex.exp (Complex.I * y) * theta1 y (2 * τ) := by
      rw [show Real.pi * τ - y = -y + Real.pi * (2 * τ) / 2 by ring,
        theta4_add_pi_mul_tau_div_two (-y) h2τ, theta1_neg]
      simp only [mul_neg, neg_mul]; ring_nf
    have hF1 : F (Real.pi * τ) = qPow τ (-1 / 2) * (theta1 y (2 * τ) * theta4 y (2 * τ)) := by
      dsimp only [F]; rw [hF1_a, hF1_b]
      have hq : qPow (2 * τ) (-1 / 8) * qPow (2 * τ) (-1 / 8) = qPow τ (-1 / 2) := by
        rw [← qPow_add, show (-1 / 8 : ℂ) + (-1 / 8) = -1 / 4 by ring, qPow_mul_tau]
        congr 1; ring
      have he : Complex.exp (-Complex.I * y) * Complex.exp (Complex.I * y) = 1 := by
        rw [← Complex.exp_add, show -Complex.I * y + Complex.I * y = 0 by ring, Complex.exp_zero]
      rw [show (Complex.I * qPow (2 * τ) (-1 / 8) * Complex.exp (-Complex.I * y) *
            theta4 y (2 * τ)) *
          (-Complex.I * qPow (2 * τ) (-1 / 8) * Complex.exp (Complex.I * y) * theta1 y (2 * τ)) =
          -(Complex.I ^ 2) * (qPow (2 * τ) (-1 / 8) * qPow (2 * τ) (-1 / 8)) *
          (Complex.exp (-Complex.I * y) * Complex.exp (Complex.I * y)) *
          (theta1 y (2 * τ) * theta4 y (2 * τ)) by ring, Complex.I_sq, hq, he]; ring
    have hdG1 : deriv G (Real.pi * τ) = -qPow τ (-1 / 2) * deriv G 0 := by
      simpa using deriv_theta1_int_mul_pi_add_int_mul_pi_tau hτ 0 1
    have hF0 : F 0 = theta1 y (2 * τ) * theta4 y (2 * τ) := by dsimp only [F]; simp [theta4_neg]
    rw [hF1, hdG1, ← hF0, neg_mul, div_neg, mul_div_mul_left _ _ (qPow_ne_zero _ _)]
  have hx_eq := hpt x hx
  have hy_neg_ne : G (-y) ≠ 0 := by
    dsimp only [G]; rw [theta1_neg]; exact neg_ne_zero.mpr hy
  have hy_eq := hpt (-y) hy_neg_ne
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    sub_zero] at hx_eq hy_eq
  rw [hres1] at hx_eq hy_eq
  have hFy : F (-y) = 0 := by dsimp only [F]; simp
  rw [hFy, zero_div] at hy_eq
  have hdiff : F x / G x = (F 0 / deriv G 0) *
      ((deriv (fun w ↦ theta1 w (2 * τ)) x / theta1 x (2 * τ) -
          deriv (fun w ↦ theta1 w (2 * τ)) (x - Real.pi * τ) / theta1 (x - Real.pi * τ) (2 * τ)) -
        (deriv (fun w ↦ theta1 w (2 * τ)) (-y) / theta1 (-y) (2 * τ) -
          deriv (fun w ↦ theta1 w (2 * τ)) (-y - Real.pi * τ) /
            theta1 (-y - Real.pi * τ) (2 * τ))) := by
    linear_combination hx_eq - hy_eq
  have hx_br : deriv (fun w ↦ theta1 w (2 * τ)) (x - Real.pi * τ) /
      theta1 (x - Real.pi * τ) (2 * τ) =
      Complex.I + deriv (fun w ↦ theta4 w (2 * τ)) x / theta4 x (2 * τ) := by
    rw [show x - Real.pi * τ = x - Real.pi * (2 * τ) / 2 by ring]
    exact deriv_theta1_div_sub_pi_mul_tau_div_two h2τ hx4
  have hy4_neg : theta4 (-y) (2 * τ) ≠ 0 := by rwa [theta4_neg]
  have hy_br : deriv (fun w ↦ theta1 w (2 * τ)) (-y - Real.pi * τ) /
      theta1 (-y - Real.pi * τ) (2 * τ) =
      Complex.I + deriv (fun w ↦ theta4 w (2 * τ)) (-y) / theta4 (-y) (2 * τ) := by
    rw [show -y - Real.pi * τ = -y - Real.pi * (2 * τ) / 2 by ring]
    exact deriv_theta1_div_sub_pi_mul_tau_div_two h2τ hy4_neg
  rw [hx_br, hy_br, deriv_theta1_div_neg, deriv_theta4_div_neg, hres0] at hdiff
  have ht3 : theta3 0 τ ≠ 0 := theta3_zero_ne_zero hτ
  have ht4 : theta4 0 τ ≠ 0 := theta4_zero_ne_zero hτ
  have hden : 2 * theta3 0 τ * theta4 0 τ ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero ht3) ht4
  have hmul := congrArg (fun u ↦ (2 * theta3 0 τ * theta4 0 τ / theta1 y τ) * u) hdiff
  have hlhs : (2 * theta3 0 τ * theta4 0 τ / theta1 y τ) * (F x / G x) =
      2 * theta3 0 τ * theta4 0 τ * theta1 (x + y) (2 * τ) * theta4 (x - y) (2 * τ) /
        (theta1 x τ * theta1 y τ) := by
    dsimp only [F, G]
    field_simp [hx, hy]
  rw [hlhs] at hmul
  rw [hmul]
  field_simp [hy, hden]
  ring

private lemma one_sub_ne_zero_of_norm_lt_one {v : ℂ} (hv : ‖v‖ < 1) : 1 - v ≠ 0 := fun h ↦ by
  have hv1 : v = 1 := by linear_combination -h
  rw [hv1, norm_one] at hv; exact lt_irrefl 1 hv

private lemma summable_lambert_cot_term {w τ : ℂ} (hτ : 0 < τ.im)
    (hw_im : |w.im| < Real.pi * τ.im) (hw_sin : Complex.sin w ≠ 0) :
    Summable fun n : ℕ ↦
      (qParam τ ^ (n + 1) / (1 + qParam τ ^ (n + 1))) *
        Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * w) := by
  have h2τ : 0 < (2 * τ).im := im_two_mul hτ
  have h2im1 : |w.im| < Real.pi * (2 * τ).im := by
    rw [show (2 * τ).im = 2 * τ.im by simp]; nlinarith [abs_nonneg w.im, Real.pi_pos]
  have h2im4 : |w.im| < Real.pi * (2 * τ).im / 2 := by
    rw [show (2 * τ).im = 2 * τ.im by simp]; nlinarith [Real.pi_pos]
  have hs1 := (hasSum_logDeriv_theta1 h2τ h2im1 hw_sin).summable
  have hs4 := (hasSum_logDeriv_theta4 h2τ h2im4).summable
  refine ((hs1.sub hs4).mul_left (-1 / 4)).congr fun n ↦ ?_
  have hlt : ‖qParam τ ^ (n + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (norm_qParam_lt_one hτ) (Nat.succ_ne_zero n)
  have hne_sub : 1 - qParam τ ^ (n + 1) ≠ 0 := one_sub_ne_zero_of_norm_lt_one hlt
  have hne_add : 1 + qParam τ ^ (n + 1) ≠ 0 := by
    rw [← sub_neg_eq_add]; exact one_sub_ne_zero_of_norm_lt_one (by simpa only [norm_neg] using hlt)
  have hq2 : qParam (2 * τ) ^ (n + 1) = (qParam τ ^ (n + 1)) ^ 2 := by
    rw [← qPow_natCast, qPow_mul_tau,
      show 2 * ((n + 1 : ℕ) : ℂ) = ((2 * (n + 1) : ℕ) : ℂ) by push_cast; ring,
      qPow_natCast, pow_mul]; ring
  have hqh : qPow (2 * τ) ((n + 1 : ℂ) / 2) = qParam τ ^ (n + 1) := by
    rw [qPow_mul_tau, show 2 * ((n + 1 : ℂ) / 2) = ((n + 1 : ℕ) : ℂ) by push_cast; ring,
      qPow_natCast]
  rw [hq2, hqh, show (1 : ℂ) - (qParam τ ^ (n + 1)) ^ 2 =
      (1 - qParam τ ^ (n + 1)) * (1 + qParam τ ^ (n + 1)) by ring]
  push_cast; field_simp [hne_sub, hne_add]; ring

/-- **Shen's cotangent Lambert series identity**: for $\mathrm{Im}\,\tau > 0$,
$|\mathrm{Im}\,x| < \pi\,\mathrm{Im}\,\tau$, $|\mathrm{Im}\,y| < \pi\,\mathrm{Im}\,\tau$,
$\sin x \ne 0$, and $\sin y \ne 0$,
$$\cot x + \cot y - 4 \sum_{n=1}^{\infty} \frac{q^n}{1 + q^n} (\sin 2nx + \sin 2ny) =
\frac{2\theta_3(0 \mid \tau)\theta_4(0 \mid \tau)\theta_1(x + y \mid 2\tau)
\theta_4(x - y \mid 2\tau)}{\theta_1(x \mid \tau)\theta_1(y \mid \tau)}.$$ -/
theorem shen_lambert_cot {x y τ : ℂ} (hτ : 0 < τ.im)
    (hx_im : |x.im| < Real.pi * τ.im) (hy_im : |y.im| < Real.pi * τ.im)
    (hx_sin : Complex.sin x ≠ 0) (hy_sin : Complex.sin y ≠ 0) :
    Complex.cos x / Complex.sin x + Complex.cos y / Complex.sin y -
        4 * ∑' n : ℕ, (qParam τ ^ (n + 1) / (1 + qParam τ ^ (n + 1))) *
          (Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * x) +
            Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * y)) =
      2 * theta3 0 τ * theta4 0 τ * theta1 (x + y) (2 * τ) * theta4 (x - y) (2 * τ) /
        (theta1 x τ * theta1 y τ) := by
  have hx1 : theta1 x τ ≠ 0 := theta1_ne_zero_of_abs_im_lt hτ hx_im hx_sin
  have hy1 : theta1 y τ ≠ 0 := theta1_ne_zero_of_abs_im_lt hτ hy_im hy_sin
  have hx4 : theta4 x (2 * τ) ≠ 0 := theta4_two_mul_ne_zero_of_abs_im_lt hτ hx_im
  have hy4 : theta4 y (2 * τ) ≠ 0 := theta4_two_mul_ne_zero_of_abs_im_lt hτ hy_im
  have hmero := shen_lambert_cot_meromorphic hτ hx1 hy1 hx4 hy4
  have hdx := deriv_theta1_div_sub_deriv_theta4_div_two_mul hτ hx_im hx_sin
  have hdy := deriv_theta1_div_sub_deriv_theta4_div_two_mul hτ hy_im hy_sin
  have hsx := summable_lambert_cot_term hτ hx_im hx_sin
  have hsy := summable_lambert_cot_term hτ hy_im hy_sin
  have hsum : (∑' n : ℕ, (qParam τ ^ (n + 1) / (1 + qParam τ ^ (n + 1))) *
        (Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * x) + Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * y))) =
      (∑' n : ℕ, qParam τ ^ (n + 1) / (1 + qParam τ ^ (n + 1)) *
          Complex.sin (2 * (n + 1 : ℂ) * x)) +
        ∑' n : ℕ, qParam τ ^ (n + 1) / (1 + qParam τ ^ (n + 1)) *
          Complex.sin (2 * (n + 1 : ℂ) * y) := by
    rw [tsum_congr (fun n ↦ mul_add _ _ _), hsx.tsum_add hsy]
    simp_rw [Nat.cast_add, Nat.cast_one]
  rw [hmero, hdx, hdy, hsum]
  ring

/-! ### 3. Shen's Cosine Lambert Series Identities and Second Source Counterexample -/

private lemma tsum_mul_add_eq {a b c : ℕ → ℂ} (hb : Summable fun n ↦ a n * b n)
    (hc : Summable fun n ↦ a n * c n) :
    (∑' n : ℕ, a n * (b n + c n)) = (∑' n : ℕ, a n * b n) + ∑' n : ℕ, a n * c n := by
  rw [← hb.tsum_add hc]; exact tsum_congr fun n ↦ mul_add _ _ _

private lemma tsum_mul_sub_eq {a b c : ℕ → ℂ} (hb : Summable fun n ↦ a n * b n)
    (hc : Summable fun n ↦ a n * c n) :
    (∑' n : ℕ, a n * (b n - c n)) = (∑' n : ℕ, a n * b n) - ∑' n : ℕ, a n * c n := by
  rw [← hb.tsum_sub hc]; exact tsum_congr fun n ↦ mul_sub _ _ _

private lemma sin_ne_zero_of_im_ne_zero {w : ℂ} (hw : w.im ≠ 0) : Complex.sin w ≠ 0 := by
  intro h0
  rw [Complex.sin_eq_zero_iff] at h0
  obtain ⟨k, hk⟩ := h0
  have him := congrArg Complex.im hk
  rw [show (k : ℂ) * Real.pi = (((k : ℝ) * Real.pi : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_im] at him
  exact hw him

private lemma norm_qPow_half_mul_exp_two_I_lt_one {x τ : ℂ} (_hτ : 0 < τ.im)
    (hx : |x.im| < Real.pi * τ.im / 2) :
    ‖qPow τ (1 / 2) * Complex.exp (2 * Complex.I * x)‖ < 1 := by
  have hre : (2 * Complex.I * x).re = -2 * x.im := by
    rw [show 2 * Complex.I * x = (2 : ℝ) * (Complex.I * x) by push_cast; ring,
      Complex.re_ofReal_mul, Complex.I_mul_re]
    ring
  rw [norm_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, norm_qPow_ofReal,
    Complex.norm_exp, hre, ← Real.exp_add, Real.exp_lt_one_iff]
  have h1 : -x.im ≤ |x.im| := neg_le_abs x.im
  linarith [Real.pi_pos]

private lemma add_pi_mul_tau_div_two_im_bounds {x τ : ℂ} (_hτ : 0 < τ.im)
    (hx : |x.im| < Real.pi * τ.im / 2) :
    0 < (x + Real.pi * τ / 2).im ∧ |(x + Real.pi * τ / 2).im| < Real.pi * τ.im := by
  have him : (x + Real.pi * τ / 2).im = x.im + Real.pi * τ.im / 2 := by
    rw [Complex.add_im, show Real.pi * τ / 2 = (((Real.pi / 2 : ℝ)) : ℂ) * τ by push_cast; ring,
      Complex.im_ofReal_mul]; ring
  have hx' := abs_lt.mp hx
  have hpos : 0 < x.im + Real.pi * τ.im / 2 := by linarith
  rw [him]
  exact ⟨hpos, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

private lemma sub_pi_mul_tau_div_two_im_bounds {x τ : ℂ} (hτ : 0 < τ.im)
    (hx : |x.im| < Real.pi * τ.im / 2) :
    (x - Real.pi * τ / 2).im ≠ 0 ∧ |(x - Real.pi * τ / 2).im| < Real.pi * τ.im := by
  have h := add_pi_mul_tau_div_two_im_bounds hτ (by simpa using hx :
    |(-x).im| < Real.pi * τ.im / 2)
  have heq : x - Real.pi * τ / 2 = -(-x + Real.pi * τ / 2) := by ring
  rw [heq, Complex.neg_im, abs_neg]
  exact ⟨neg_ne_zero.mpr h.1.ne', h.2⟩

private lemma hasSum_lambert_cos_single {x τ : ℂ} (hτ : 0 < τ.im)
    (hx : |x.im| < Real.pi * τ.im / 2) :
    HasSum
      (fun n : ℕ ↦ 4 * Complex.I * (qPow τ ((n + 1 : ℂ) / 2) / (1 + qParam τ ^ (n + 1))) *
        Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * x))
      (-(Complex.cos (x + Real.pi * τ / 2) / Complex.sin (x + Real.pi * τ / 2) -
          4 * ∑' n : ℕ, (qParam τ ^ (n + 1) / (1 + qParam τ ^ (n + 1))) *
            Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (x + Real.pi * τ / 2))) - Complex.I) := by
  set w : ℂ := x + Real.pi * τ / 2
  set u : ℂ := qPow τ (1 / 2) * Complex.exp (2 * Complex.I * x)
  obtain ⟨hw_pos, hw_im⟩ := add_pi_mul_tau_div_two_im_bounds hτ hx
  have hw_sin : Complex.sin w ≠ 0 := sin_ne_zero_of_im_ne_zero hw_pos.ne'
  have hu : ‖u‖ < 1 := norm_qPow_half_mul_exp_two_I_lt_one hτ hx
  have h1u : 1 - u ≠ 0 := one_sub_ne_zero_of_norm_lt_one hu
  have hu_exp : Complex.exp (w * Complex.I) * Complex.exp (w * Complex.I) = u := by
    dsimp only [u, w]; rw [qPow_def, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have hexp_inv : Complex.exp (w * Complex.I) * Complex.exp (-w * Complex.I) = 1 := by
    rw [← Complex.exp_add, show w * Complex.I + -w * Complex.I = 0 by ring, Complex.exp_zero]
  have hcot_val : -(Complex.cos w / Complex.sin w) - Complex.I = 2 * Complex.I * u / (1 - u) := by
    have hcos : 2 * Complex.exp (w * Complex.I) * Complex.cos w = 1 + u := by
      rw [Complex.cos]; linear_combination hexp_inv + hu_exp
    have hsin : 2 * Complex.exp (w * Complex.I) * Complex.sin w = Complex.I * (1 - u) := by
      rw [Complex.sin]; linear_combination Complex.I * hexp_inv - Complex.I * hu_exp
    rw [show Complex.cos w / Complex.sin w = (1 + u) / (Complex.I * (1 - u)) by
      rw [← hcos, ← hsin, mul_div_mul_left _ _ (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _))]]
    field_simp [h1u, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  have hgeom : HasSum (fun n : ℕ ↦ 2 * Complex.I * u ^ (n + 1))
      (-(Complex.cos w / Complex.sin w) - Complex.I) := by
    rw [hcot_val]
    exact ((hasSum_geometric_of_norm_lt_one hu).mul_left (2 * Complex.I * u)).congr_fun
      fun n ↦ by rw [pow_succ']; ring
  have hlam := (summable_lambert_cot_term hτ hw_im hw_sin).hasSum.mul_left 4
  have hadd := hgeom.add hlam
  rw [show (-(Complex.cos w / Complex.sin w) - Complex.I) +
      4 * ∑' n : ℕ, (qParam τ ^ (n + 1) / (1 + qParam τ ^ (n + 1))) *
        Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * w) =
      -(Complex.cos w / Complex.sin w -
        4 * ∑' n : ℕ, (qParam τ ^ (n + 1) / (1 + qParam τ ^ (n + 1))) *
          Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * w)) - Complex.I by ring] at hadd
  refine hadd.congr_fun fun n ↦ ?_
  set Q : ℂ := qPow τ ((n + 1 : ℂ) / 2)
  set E : ℂ := Complex.exp (2 * ((n + 1 : ℕ) : ℂ) * Complex.I * x)
  have hQ_ne : Q ≠ 0 := qPow_ne_zero _ _
  have hE_ne : E ≠ 0 := Complex.exp_ne_zero _
  have hQ_sq : qParam τ ^ (n + 1) = Q ^ 2 := by
    dsimp only [Q]; rw [qPow_pow, ← qPow_natCast]; congr 1; push_cast; ring
  have h1Q : 1 + Q ^ 2 ≠ 0 := by
    rw [← hQ_sq, ← sub_neg_eq_add]
    exact one_sub_ne_zero_of_norm_lt_one (by
      simpa only [norm_neg, norm_pow] using
        pow_lt_one₀ (norm_nonneg _) (norm_qParam_lt_one hτ) (Nat.succ_ne_zero n))
  have hu_pow : u ^ (n + 1) = Q * E := by
    dsimp only [u, Q, E]; rw [mul_pow, qPow_pow, ← Complex.exp_nat_mul]
    congr 1 <;> [congr 1; congr 1] <;> push_cast <;> ring
  have hexp_pos : Complex.exp ((2 * ((n + 1 : ℕ) : ℂ) * w) * Complex.I) = Q * E := by
    dsimp only [w, Q, E]; rw [qPow_def, ← Complex.exp_add]; congr 1; push_cast; ring
  have hexp_neg : Complex.exp (-(2 * ((n + 1 : ℕ) : ℂ) * w) * Complex.I) = (Q * E)⁻¹ := by
    rw [← hexp_pos, ← Complex.exp_neg]; congr 1; ring
  have hcos_x : Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * x) = (E + E⁻¹) / 2 := by
    rw [Complex.cos, show (2 * ((n + 1 : ℕ) : ℂ) * x) * Complex.I =
        2 * ((n + 1 : ℕ) : ℂ) * Complex.I * x by ring,
      show -(2 * ((n + 1 : ℕ) : ℂ) * x) * Complex.I =
        -(2 * ((n + 1 : ℕ) : ℂ) * Complex.I * x) by ring, Complex.exp_neg]
  have hsin_w : Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * w) =
      ((Q * E)⁻¹ - Q * E) * Complex.I / 2 := by rw [Complex.sin, hexp_pos, hexp_neg]
  rw [hu_pow, hQ_sq, hcos_x, hsin_w]
  field_simp [hQ_ne, hE_ne, h1Q]; ring

private lemma summable_lambert_cos_single {x τ : ℂ} (hτ : 0 < τ.im)
    (hx : |x.im| < Real.pi * τ.im / 2) :
    Summable fun n : ℕ ↦
      (qPow τ ((n + 1 : ℂ) / 2) / (1 + qParam τ ^ (n + 1))) *
        Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * x) := by
  refine ((hasSum_lambert_cos_single hτ hx).summable.mul_left
      (1 / (4 * Complex.I))).congr fun n ↦ ?_
  have hI : (4 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  field_simp [hI]

private lemma cot_sub_lambert_add_pi_mul_tau_div_two {x τ : ℂ} (hτ : 0 < τ.im)
    (hx : |x.im| < Real.pi * τ.im / 2) :
    Complex.cos (x + Real.pi * τ / 2) / Complex.sin (x + Real.pi * τ / 2) -
        4 * ∑' n : ℕ, (qParam τ ^ (n + 1) / (1 + qParam τ ^ (n + 1))) *
          Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (x + Real.pi * τ / 2)) =
      -Complex.I - 4 * Complex.I * ∑' n : ℕ,
        (qPow τ ((n + 1 : ℂ) / 2) / (1 + qParam τ ^ (n + 1))) *
          Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * x) := by
  have hts := (hasSum_lambert_cos_single hτ hx).tsum_eq
  rw [show (fun n : ℕ ↦ 4 * Complex.I * (qPow τ ((n + 1 : ℂ) / 2) / (1 + qParam τ ^ (n + 1))) *
      Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * x)) =
      fun n : ℕ ↦ (4 * Complex.I) * ((qPow τ ((n + 1 : ℂ) / 2) / (1 + qParam τ ^ (n + 1))) *
      Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * x)) from funext fun n ↦ by ring,
    tsum_mul_left] at hts
  linear_combination hts

private lemma cot_sub_lambert_sub_pi_mul_tau_div_two {x τ : ℂ} (hτ : 0 < τ.im)
    (hx : |x.im| < Real.pi * τ.im / 2) :
    Complex.cos (x - Real.pi * τ / 2) / Complex.sin (x - Real.pi * τ / 2) -
        4 * ∑' n : ℕ, (qParam τ ^ (n + 1) / (1 + qParam τ ^ (n + 1))) *
          Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (x - Real.pi * τ / 2)) =
      Complex.I + 4 * Complex.I * ∑' n : ℕ,
        (qPow τ ((n + 1 : ℂ) / 2) / (1 + qParam τ ^ (n + 1))) *
          Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * x) := by
  have h := cot_sub_lambert_add_pi_mul_tau_div_two hτ (by simpa using hx :
    |(-x).im| < Real.pi * τ.im / 2)
  rw [show -x + Real.pi * τ / 2 = -(x - Real.pi * τ / 2) by ring,
    Complex.cos_neg, Complex.sin_neg, div_neg] at h
  have hsin_neg : (∑' n : ℕ, (qParam τ ^ (n + 1) / (1 + qParam τ ^ (n + 1))) *
        Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * -(x - Real.pi * τ / 2))) =
      -(∑' n : ℕ, (qParam τ ^ (n + 1) / (1 + qParam τ ^ (n + 1))) *
        Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (x - Real.pi * τ / 2))) := by
    rw [← tsum_neg]; exact tsum_congr fun n ↦ by rw [mul_neg, Complex.sin_neg, mul_neg]
  have hcos_neg : (∑' n : ℕ, (qPow τ ((n + 1 : ℂ) / 2) / (1 + qParam τ ^ (n + 1))) *
        Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * -x)) =
      ∑' n : ℕ, (qPow τ ((n + 1 : ℂ) / 2) / (1 + qParam τ ^ (n + 1))) *
        Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * x) :=
    tsum_congr fun n ↦ by rw [mul_neg, Complex.cos_neg]
  rw [hsin_neg, hcos_neg] at h
  linear_combination -h

/-- **Shen's addition cosine Lambert series identity** (repaired numerator $\theta_4(x + y \mid
2\tau)$): for $\mathrm{Im}\,\tau > 0$, $|\mathrm{Im}\,x| < \pi\,\mathrm{Im}\,\tau / 2$, and
$|\mathrm{Im}\,y| < \pi\,\mathrm{Im}\,\tau / 2$,
$$1 + 2 \sum_{n=1}^{\infty} \frac{q^{n/2}}{1 + q^n} (\cos 2nx + \cos 2ny) =
\theta_3(0 \mid \tau)\theta_4(0 \mid \tau)
\frac{\theta_4(x + y \mid 2\tau)\theta_4(x - y \mid 2\tau)}
{\theta_4(x \mid \tau)\theta_4(y \mid \tau)}.$$ -/
theorem shen_lambert_cos_add {x y τ : ℂ} (hτ : 0 < τ.im)
    (hx_im : |x.im| < Real.pi * τ.im / 2) (hy_im : |y.im| < Real.pi * τ.im / 2) :
    1 + 2 * ∑' n : ℕ, (qPow τ ((n + 1 : ℂ) / 2) / (1 + qParam τ ^ (n + 1))) *
        (Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * x) +
          Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * y)) =
      theta3 0 τ * theta4 0 τ * theta4 (x + y) (2 * τ) * theta4 (x - y) (2 * τ) /
        (theta4 x τ * theta4 y τ) := by
  have h2τ : 0 < (2 * τ).im := im_two_mul hτ
  set x' : ℂ := x + Real.pi * τ / 2
  set y' : ℂ := y + Real.pi * τ / 2
  obtain ⟨hx'_pos, hx'_im⟩ := add_pi_mul_tau_div_two_im_bounds hτ hx_im
  obtain ⟨hy'_pos, hy'_im⟩ := add_pi_mul_tau_div_two_im_bounds hτ hy_im
  have hx'_sin : Complex.sin x' ≠ 0 := sin_ne_zero_of_im_ne_zero hx'_pos.ne'
  have hy'_sin : Complex.sin y' ≠ 0 := sin_ne_zero_of_im_ne_zero hy'_pos.ne'
  have hcot := shen_lambert_cot hτ hx'_im hy'_im hx'_sin hy'_sin
  rw [tsum_mul_add_eq (summable_lambert_cot_term hτ hx'_im hx'_sin)
    (summable_lambert_cot_term hτ hy'_im hy'_sin)] at hcot
  have hlhs_x := cot_sub_lambert_add_pi_mul_tau_div_two hτ hx_im
  have hlhs_y := cot_sub_lambert_add_pi_mul_tau_div_two hτ hy_im
  have hsum_cos := tsum_mul_add_eq (summable_lambert_cos_single hτ hx_im)
    (summable_lambert_cos_single hτ hy_im)
  have hrhs_num : theta1 (x' + y') (2 * τ) =
      Complex.I * qPow (2 * τ) (-1 / 8) * Complex.exp (-Complex.I * (x + y)) *
        theta4 (x + y) (2 * τ) := by
    dsimp only [x', y']
    rw [show (x + Real.pi * τ / 2) + (y + Real.pi * τ / 2) =
        (x + y) + Real.pi * (2 * τ) / 2 by ring]
    exact theta1_add_pi_mul_tau_div_two (x + y) h2τ
  have hq : qPow (2 * τ) (-1 / 8) = qPow τ (-1 / 8) * qPow τ (-1 / 8) := by
    rw [qPow_mul_tau, ← qPow_add]; congr 1; ring
  have hexp : Complex.exp (-Complex.I * (x + y)) =
      Complex.exp (-Complex.I * x) * Complex.exp (-Complex.I * y) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hfac : (Complex.I * qPow τ (-1 / 8) * Complex.exp (-Complex.I * x)) *
      (Complex.I * qPow τ (-1 / 8) * Complex.exp (-Complex.I * y)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (qPow_ne_zero _ _))
        (Complex.exp_ne_zero _))
      (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (qPow_ne_zero _ _)) (Complex.exp_ne_zero _))
  have hnum_eq : 2 * theta3 0 τ * theta4 0 τ * theta1 (x' + y') (2 * τ) *
        theta4 (x' - y') (2 * τ) =
      -(2 * Complex.I) * (theta3 0 τ * theta4 0 τ * theta4 (x + y) (2 * τ) *
        theta4 (x - y) (2 * τ)) *
        ((Complex.I * qPow τ (-1 / 8) * Complex.exp (-Complex.I * x)) *
          (Complex.I * qPow τ (-1 / 8) * Complex.exp (-Complex.I * y))) := by
    rw [hrhs_num, show x' - y' = x - y by dsimp only [x', y']; ring, hq, hexp]
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    ring_nf; rw [hI3]; ring
  have hden_eq : theta1 x' τ * theta1 y' τ = (theta4 x τ * theta4 y τ) *
      ((Complex.I * qPow τ (-1 / 8) * Complex.exp (-Complex.I * x)) *
        (Complex.I * qPow τ (-1 / 8) * Complex.exp (-Complex.I * y))) := by
    rw [theta1_add_pi_mul_tau_div_two x hτ, theta1_add_pi_mul_tau_div_two y hτ]; ring
  have hcot' : -(2 * Complex.I) * (1 + 2 * ∑' n : ℕ,
        (qPow τ ((n + 1 : ℂ) / 2) / (1 + qParam τ ^ (n + 1))) *
          (Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * x) +
            Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * y))) =
      -(2 * Complex.I) * (theta3 0 τ * theta4 0 τ * theta4 (x + y) (2 * τ) *
        theta4 (x - y) (2 * τ) / (theta4 x τ * theta4 y τ)) := by
    rw [hsum_cos]
    have hL : -(2 * Complex.I) * (1 + 2 * ((∑' n : ℕ,
          (qPow τ ((n + 1 : ℂ) / 2) / (1 + qParam τ ^ (n + 1))) *
            Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * x)) +
        ∑' n : ℕ, (qPow τ ((n + 1 : ℂ) / 2) / (1 + qParam τ ^ (n + 1))) *
          Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * y))) =
        2 * theta3 0 τ * theta4 0 τ * theta1 (x' + y') (2 * τ) * theta4 (x' - y') (2 * τ) /
          (theta1 x' τ * theta1 y' τ) := by
      linear_combination hcot - hlhs_x - hlhs_y
    rw [hL, hnum_eq, hden_eq, mul_div_mul_right _ _ hfac, mul_div_assoc]
  exact mul_left_cancel₀ (neg_ne_zero.mpr (mul_ne_zero two_ne_zero Complex.I_ne_zero)) hcot'

private lemma qPow_I_mul_real_sq_div_two (n : ℕ) (t : ℝ) :
    qPow (Complex.I * (t : ℂ)) (((n + 1 : ℂ) ^ 2) / 2) =
      ((Real.exp (-2 * Real.pi * (((n : ℝ) + 1) ^ 2 / 2) * t) : ℝ) : ℂ) := by
  rw [qPow_def, Complex.ofReal_exp]; congr 1; push_cast
  linear_combination (2 * (Real.pi : ℂ) * (((n : ℂ) + 1) ^ 2 / 2) * (t : ℂ)) * Complex.I_sq

private lemma theta3_zero_I_mul_real_eq (t : ℝ) :
    (theta3 0 (Complex.I * (t : ℂ))).re =
      1 + 2 * ∑' n : ℕ, Real.exp (-2 * Real.pi * (((n : ℝ) + 1) ^ 2 / 2) * t) := by
  have hterm : ∀ n : ℕ,
      qPow (Complex.I * (t : ℂ)) (((n + 1 : ℂ) ^ 2) / 2) * Complex.cos (2 * (n + 1 : ℂ) * 0) =
        ((Real.exp (-2 * Real.pi * (((n : ℝ) + 1) ^ 2 / 2) * t) : ℝ) : ℂ) := fun n ↦ by
    simp only [mul_zero, Complex.cos_zero, mul_one, qPow_I_mul_real_sq_div_two]
  rw [theta3_def, tsum_congr hterm, ← Complex.ofReal_tsum]
  simp

private lemma theta3_zero_I_ne_theta3_zero_two_I :
    theta3 0 Complex.I ≠ theta3 0 (2 * Complex.I) := by
  intro heq
  have h1 : (theta3 0 Complex.I).re =
      1 + 2 * ∑' n : ℕ, Real.exp (-2 * Real.pi * (((n : ℝ) + 1) ^ 2 / 2) * 1) := by
    simpa using theta3_zero_I_mul_real_eq 1
  have h2 : (theta3 0 (2 * Complex.I)).re =
      1 + 2 * ∑' n : ℕ, Real.exp (-2 * Real.pi * (((n : ℝ) + 1) ^ 2 / 2) * 2) := by
    simpa [mul_comm] using theta3_zero_I_mul_real_eq 2
  have hre := congrArg Complex.re heq
  rw [h1, h2] at hre
  have hs_iff : ∀ {t : ℝ}, 0 < t →
      Summable fun n : ℕ ↦ Real.exp (-2 * Real.pi * (((n : ℝ) + 1) ^ 2 / 2) * t) := fun {t} ht ↦
    (summable_norm_theta3_term 0 (by simpa using ht : 0 < (Complex.I * (t : ℂ)).im)).congr fun n ↦
      by simp only [mul_zero, Complex.cos_zero, mul_one, qPow_I_mul_real_sq_div_two,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hlt : (∑' n : ℕ, Real.exp (-2 * Real.pi * (((n : ℝ) + 1) ^ 2 / 2) * 2)) <
      ∑' n : ℕ, Real.exp (-2 * Real.pi * (((n : ℝ) + 1) ^ 2 / 2) * 1) := by
    refine (hs_iff zero_lt_two).tsum_lt_tsum (i := 0) (fun n ↦ Real.exp_le_exp.mpr ?_)
      (Real.exp_lt_exp.mpr ?_) (hs_iff zero_lt_one)
    · have hpos : 0 < Real.pi * (((n : ℝ) + 1) ^ 2 / 2) := by positivity
      linarith
    · norm_num; linarith [Real.pi_pos]
  linarith

/-- Counterexample at $\tau = i, x = y = \pi / 4$ refuting the printed numerator factor
$\theta_4(x + y \mid \tau)$ in Shen's addition cosine Lambert identity. -/
theorem shen_eqn2_source_counterexample :
    0 < Complex.I.im ∧
      |((Real.pi / 4 : ℂ)).im| < Real.pi * Complex.I.im / 2 ∧
      1 + 2 * ∑' n : ℕ, (qPow Complex.I ((n + 1 : ℂ) / 2) / (1 + qParam Complex.I ^ (n + 1))) *
          (Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * (Real.pi / 4)) +
            Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * (Real.pi / 4))) ≠
        theta3 0 Complex.I * theta4 0 Complex.I *
            theta4 ((Real.pi / 4 : ℂ) + (Real.pi / 4 : ℂ)) Complex.I *
            theta4 ((Real.pi / 4 : ℂ) - (Real.pi / 4 : ℂ)) (2 * Complex.I) /
          (theta4 (Real.pi / 4) Complex.I * theta4 (Real.pi / 4) Complex.I) := by
  have hI : 0 < Complex.I.im := by simp
  have h2I : 0 < (2 * Complex.I).im := by simp
  have hx_im : |((Real.pi / 4 : ℂ)).im| < Real.pi * Complex.I.im / 2 := by
    have him : ((Real.pi / 4 : ℂ)).im = 0 := by
      rw [show (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im]
    rw [him, abs_zero]
    simp only [Complex.I_im, mul_one]
    positivity
  refine ⟨hI, hx_im, fun hbad ↦ ?_⟩
  have hgood := shen_lambert_cos_add hI hx_im hx_im
  rw [hgood] at hbad
  have hsum_pi : (Real.pi / 4 : ℂ) + (Real.pi / 4 : ℂ) = 0 + Real.pi / 2 := by ring
  have hsub_0 : (Real.pi / 4 : ℂ) - (Real.pi / 4 : ℂ) = 0 := by ring
  rw [hsum_pi, hsub_0, theta4_add_pi_div_two 0 h2I, theta4_add_pi_div_two 0 hI] at hbad
  have ht4_pi4 : theta4 (Real.pi / 4) Complex.I ≠ 0 := by
    intro h0
    rw [theta4_eq_zero_iff _ hI, mem_periodLattice_iff] at h0
    obtain ⟨m, n, hmn⟩ := h0
    have him := congrArg Complex.im hmn
    rw [im_int_mul_pi_add_int_mul_pi_tau, Complex.add_im,
      show (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_im, zero_add, show (Real.pi * Complex.I / 2).im = Real.pi / 2 by
        rw [show Real.pi * Complex.I / 2 = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.im_ofReal_mul, Complex.I_im, mul_one]] at him
    have h1 : (n : ℝ) * (Real.pi * 1) = Real.pi / 2 := by simpa using him.symm
    have h2 : 2 * (n : ℝ) = 1 := by
      apply mul_right_cancel₀ Real.pi_ne_zero
      linarith
    have h2z : 2 * n = 1 := by exact_mod_cast h2
    omega
  have hden : theta4 (Real.pi / 4) Complex.I * theta4 (Real.pi / 4) Complex.I ≠ 0 :=
    mul_ne_zero ht4_pi4 ht4_pi4
  have hnum : theta3 0 Complex.I * theta4 0 Complex.I ≠ 0 :=
    mul_ne_zero (theta3_zero_ne_zero hI) (theta4_zero_ne_zero hI)
  have ht40 : theta4 0 (2 * Complex.I) ≠ 0 := theta4_zero_ne_zero h2I
  have hmul := congrArg
    (fun u ↦ u * (theta4 (Real.pi / 4) Complex.I * theta4 (Real.pi / 4) Complex.I)) hbad
  rw [div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden] at hmul
  have heq_th3 : theta3 0 (2 * Complex.I) = theta3 0 Complex.I := by
    apply mul_left_cancel₀ hnum
    apply mul_right_cancel₀ ht40
    linear_combination hmul
  exact theta3_zero_I_ne_theta3_zero_two_I heq_th3.symm

/-- **Shen's difference cosine Lambert series identity**: for $\mathrm{Im}\,\tau > 0$,
$|\mathrm{Im}\,x| < \pi\,\mathrm{Im}\,\tau / 2$, and
$|\mathrm{Im}\,y| < \pi\,\mathrm{Im}\,\tau / 2$,
$$\sum_{n=1}^{\infty} \frac{q^{n/2}}{1 + q^n} (\cos 2nx - \cos 2ny) =
-\theta_3(0 \mid \tau)\theta_4(0 \mid \tau)
\frac{\theta_1(x + y \mid 2\tau)\theta_1(x - y \mid 2\tau)}
{2\theta_4(x \mid \tau)\theta_4(y \mid \tau)}.$$ -/
theorem shen_lambert_cos_sub {x y τ : ℂ} (hτ : 0 < τ.im)
    (hx_im : |x.im| < Real.pi * τ.im / 2) (hy_im : |y.im| < Real.pi * τ.im / 2) :
    ∑' n : ℕ, (qPow τ ((n + 1 : ℂ) / 2) / (1 + qParam τ ^ (n + 1))) *
        (Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * x) -
          Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * y)) =
      -(theta3 0 τ * theta4 0 τ * theta1 (x + y) (2 * τ) * theta1 (x - y) (2 * τ)) /
        (2 * theta4 x τ * theta4 y τ) := by
  have h2τ : 0 < (2 * τ).im := im_two_mul hτ
  set x' : ℂ := x - Real.pi * τ / 2
  set y' : ℂ := y + Real.pi * τ / 2
  obtain ⟨hx'_ne, hx'_im⟩ := sub_pi_mul_tau_div_two_im_bounds hτ hx_im
  obtain ⟨hy'_pos, hy'_im⟩ := add_pi_mul_tau_div_two_im_bounds hτ hy_im
  have hx'_sin : Complex.sin x' ≠ 0 := sin_ne_zero_of_im_ne_zero hx'_ne
  have hy'_sin : Complex.sin y' ≠ 0 := sin_ne_zero_of_im_ne_zero hy'_pos.ne'
  have hcot := shen_lambert_cot hτ hx'_im hy'_im hx'_sin hy'_sin
  rw [tsum_mul_add_eq (summable_lambert_cot_term hτ hx'_im hx'_sin)
    (summable_lambert_cot_term hτ hy'_im hy'_sin)] at hcot
  have hlhs_x := cot_sub_lambert_sub_pi_mul_tau_div_two hτ hx_im
  have hlhs_y := cot_sub_lambert_add_pi_mul_tau_div_two hτ hy_im
  have hsum_cos := tsum_mul_sub_eq (summable_lambert_cos_single hτ hx_im)
    (summable_lambert_cos_single hτ hy_im)
  have hrhs_sub : theta4 (x' - y') (2 * τ) =
      -Complex.I * qPow (2 * τ) (-1 / 8) * Complex.exp (Complex.I * (x - y)) *
        theta1 (x - y) (2 * τ) := by
    dsimp only [x', y']
    rw [show (x - Real.pi * τ / 2) - (y + Real.pi * τ / 2) =
        (x - y) - Real.pi * (2 * τ) / 2 by ring]
    exact theta4_sub_pi_mul_tau_div_two (x - y) h2τ
  have hq : qPow (2 * τ) (-1 / 8) = qPow τ (-1 / 8) * qPow τ (-1 / 8) := by
    rw [qPow_mul_tau, ← qPow_add]; congr 1; ring
  have hexp : Complex.exp (Complex.I * (x - y)) =
      Complex.exp (Complex.I * x) * Complex.exp (-Complex.I * y) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hfac : (qPow τ (-1 / 8) * Complex.exp (Complex.I * x)) *
      (qPow τ (-1 / 8) * Complex.exp (-Complex.I * y)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (qPow_ne_zero _ _) (Complex.exp_ne_zero _))
      (mul_ne_zero (qPow_ne_zero _ _) (Complex.exp_ne_zero _))
  have hnum_eq : 2 * theta3 0 τ * theta4 0 τ * theta1 (x' + y') (2 * τ) *
        theta4 (x' - y') (2 * τ) =
      -(2 * Complex.I) * (theta3 0 τ * theta4 0 τ * theta1 (x + y) (2 * τ) *
        theta1 (x - y) (2 * τ)) *
        ((qPow τ (-1 / 8) * Complex.exp (Complex.I * x)) *
          (qPow τ (-1 / 8) * Complex.exp (-Complex.I * y))) := by
    rw [show x' + y' = x + y by dsimp only [x', y']; ring, hrhs_sub, hq, hexp]; ring
  have hden_eq : theta1 x' τ * theta1 y' τ = (theta4 x τ * theta4 y τ) *
      ((qPow τ (-1 / 8) * Complex.exp (Complex.I * x)) *
        (qPow τ (-1 / 8) * Complex.exp (-Complex.I * y))) := by
    rw [theta1_sub_pi_mul_tau_div_two x hτ, theta1_add_pi_mul_tau_div_two y hτ]
    have hI2 := Complex.I_sq
    linear_combination -(theta4 x τ * theta4 y τ * qPow τ (-1 / 8) *
      Complex.exp (Complex.I * x) * qPow τ (-1 / 8) * Complex.exp (-Complex.I * y)) * hI2
  have hcot' : (4 * Complex.I) * ∑' n : ℕ,
        (qPow τ ((n + 1 : ℂ) / 2) / (1 + qParam τ ^ (n + 1))) *
          (Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * x) -
            Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * y)) =
      (4 * Complex.I) * (-(theta3 0 τ * theta4 0 τ * theta1 (x + y) (2 * τ) *
        theta1 (x - y) (2 * τ)) / (2 * theta4 x τ * theta4 y τ)) := by
    rw [hsum_cos]
    have hL : (4 * Complex.I) * ((∑' n : ℕ, (qPow τ ((n + 1 : ℂ) / 2) / (1 + qParam τ ^ (n + 1))) *
          Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * x)) -
        ∑' n : ℕ, (qPow τ ((n + 1 : ℂ) / 2) / (1 + qParam τ ^ (n + 1))) *
          Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * y)) =
        2 * theta3 0 τ * theta4 0 τ * theta1 (x' + y') (2 * τ) * theta4 (x' - y') (2 * τ) /
          (theta1 x' τ * theta1 y' τ) := by
      linear_combination hcot - hlhs_x - hlhs_y
    rw [hL, hnum_eq, hden_eq, mul_div_mul_right _ _ hfac]; ring
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero) hcot'

/-! ### 4. Shen's Cosecant and Liu's Quarter-Nome Lambert Series Identities -/

private lemma im_div_two {τ : ℂ} (hτ : 0 < τ.im) : 0 < (τ / 2).im := by
  simpa [Complex.div_ofNat_im] using half_pos hτ

private lemma isCompleteModPeriodZeroFamily_theta1_two_mul_half {τ : ℂ} (hτ : 0 < τ.im) :
    IsCompleteModPeriodZeroFamily (τ / 2) (fun w ↦ theta1 (2 * w) τ)
      ![(0 : ℂ), Real.pi / 2] := by
  refine ⟨?_, ?_, ?_⟩
  · intro k; fin_cases k
    · simp
    · dsimp; rw [show (2 : ℂ) * (Real.pi / 2) = 0 + Real.pi by ring, theta1_add_pi 0 hτ]; simp
  · have hnot : ∀ s : ℤ, s = 1 ∨ s = -1 →
        (s : ℂ) * (Real.pi / 2) ∉ periodLattice (τ / 2) := by
      rintro s hs hmem
      rw [mem_periodLattice_iff] at hmem
      obtain ⟨m, n, hmn⟩ := hmem
      have him := congrArg Complex.im hmn
      have him0 : ((s : ℂ) * (Real.pi / 2)).im = 0 := by
        rw [show (s : ℂ) * (Real.pi / 2) = (((s : ℝ) * (Real.pi / 2) : ℝ) : ℂ) by
            push_cast; ring, Complex.ofReal_im]
      rw [him0, im_int_mul_pi_add_int_mul_pi_tau, Complex.div_ofNat_im] at him
      have hn0 : n = 0 := by
        have hpi2 : 0 < Real.pi * (τ.im / 2) := mul_pos Real.pi_pos (half_pos hτ)
        have hnr : (n : ℝ) = 0 := (mul_eq_zero.mp (by linear_combination -him)).resolve_right
          hpi2.ne'
        exact_mod_cast hnr
      have hre := congrArg Complex.re hmn
      rw [hn0] at hre
      simp only [Int.cast_zero, zero_mul, add_zero] at hre
      rw [show (s : ℂ) * (Real.pi / 2) = (((s : ℝ) * (Real.pi / 2) : ℝ) : ℂ) by
          push_cast; ring, Complex.ofReal_re,
        show (m : ℂ) * Real.pi = (((m : ℝ) * Real.pi : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re] at hre
      have hm2 : 2 * (m : ℝ) = (s : ℝ) := by
        apply mul_right_cancel₀ Real.pi_ne_zero; linear_combination -2 * hre
      have hm2z : 2 * m = s := by exact_mod_cast hm2
      omega
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rw [ModPeriodEquiv_iff]
      change (0 : ℂ) - Real.pi / 2 ∉ periodLattice (τ / 2)
      rw [zero_sub, show -(Real.pi / 2 : ℂ) = ((-1 : ℤ) : ℂ) * (Real.pi / 2) by norm_num]
      exact hnot (-1) (.inr rfl)
    · rw [ModPeriodEquiv_iff]
      change (Real.pi / 2 : ℂ) - 0 ∉ periodLattice (τ / 2)
      rw [sub_zero, show (Real.pi / 2 : ℂ) = ((1 : ℤ) : ℂ) * (Real.pi / 2) by norm_num]
      exact hnot 1 (.inl rfl)
    · exact absurd rfl hij
  · intro w hw
    rw [theta1_eq_zero_iff _ hτ, mem_periodLattice_iff] at hw
    obtain ⟨m, n, hmn⟩ := hw
    rcases Int.emod_two_eq_zero_or_one m with hm | hm
    · refine ⟨0, ModPeriodEquiv_iff.mpr (mem_periodLattice_iff.mpr ⟨m / 2, n, ?_⟩)⟩
      have hm' : (m : ℂ) = 2 * ((m / 2 : ℤ) : ℂ) := by exact_mod_cast (by omega : m = 2 * (m / 2))
      rw [hm'] at hmn; simp only [Matrix.cons_val_zero, sub_zero]
      linear_combination (1 / 2 : ℂ) * hmn
    · refine ⟨1, ModPeriodEquiv_iff.mpr (mem_periodLattice_iff.mpr ⟨m / 2, n, ?_⟩)⟩
      have hm' : (m : ℂ) = 2 * ((m / 2 : ℤ) : ℂ) + 1 := by
        exact_mod_cast (by omega : m = 2 * (m / 2) + 1)
      rw [hm'] at hmn; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination (1 / 2 : ℂ) * hmn

/-- Meromorphic logarithmic-derivative decomposition for Shen's cosecant Lambert identity:
for $\mathrm{Im}\,\tau > 0$ with $\theta_1(x \mid \tau) \ne 0$ and $\theta_1(y \mid \tau) \ne 0$,
$$\frac{\theta_2(0\mid\tau)\theta_3(0\mid\tau)\theta_1(\frac{x+y}{2}\mid\frac{\tau}{2})
\theta_2(\frac{x-y}{2}\mid\frac{\tau}{2})}{\theta_1(x\mid\tau)\theta_1(y\mid\tau)} =
\frac{1}{2}\!\left(\frac{\theta_1'(\frac{x}{2}\mid\frac{\tau}{2})}
{\theta_1(\frac{x}{2}\mid\frac{\tau}{2})} - \frac{\theta_2'(\frac{x}{2}\mid\frac{\tau}{2})}
{\theta_2(\frac{x}{2}\mid\frac{\tau}{2})}\right) +
\frac{1}{2}\!\left(\frac{\theta_1'(\frac{y}{2}\mid\frac{\tau}{2})}
{\theta_1(\frac{y}{2}\mid\frac{\tau}{2})} - \frac{\theta_2'(\frac{y}{2}\mid\frac{\tau}{2})}
{\theta_2(\frac{y}{2}\mid\frac{\tau}{2})}\right).$$ -/
theorem shen_lambert_csc_meromorphic {x y τ : ℂ} (hτ : 0 < τ.im)
    (hx : theta1 x τ ≠ 0) (hy : theta1 y τ ≠ 0) :
    theta2 0 τ * theta3 0 τ * theta1 ((x + y) / 2) (τ / 2) *
          theta2 ((x - y) / 2) (τ / 2) / (theta1 x τ * theta1 y τ) =
      (1 / 2) * (deriv (fun w ↦ theta1 w (τ / 2)) (x / 2) / theta1 (x / 2) (τ / 2) -
          deriv (fun w ↦ theta2 w (τ / 2)) (x / 2) / theta2 (x / 2) (τ / 2)) +
        (1 / 2) * (deriv (fun w ↦ theta1 w (τ / 2)) (y / 2) / theta1 (y / 2) (τ / 2) -
          deriv (fun w ↦ theta2 w (τ / 2)) (y / 2) / theta2 (y / 2) (τ / 2)) := by
  have hτ2 : 0 < (τ / 2).im := im_div_two hτ
  let F : ℂ → ℂ := fun w ↦ theta1 (w + y / 2) (τ / 2) * theta2 (w - y / 2) (τ / 2)
  let G : ℂ → ℂ := fun w ↦ theta1 (2 * w) τ
  have hF : Differentiable ℂ F :=
    ((differentiable_theta1 hτ2).comp (differentiable_id.add (differentiable_const _))).mul
      ((differentiable_theta2 hτ2).comp (differentiable_id.sub (differentiable_const _)))
  have hG : Differentiable ℂ G :=
    (differentiable_theta1 hτ).comp ((differentiable_const (2 : ℂ)).mul differentiable_id)
  let c₂ : ℂ → ℂ := fun w ↦ -qPow τ (1 / 2) * Complex.exp (4 * Complex.I * w)
  have hc₂ : ∀ w : ℂ, c₂ w ≠ 0 := fun w ↦
    mul_ne_zero (neg_ne_zero.mpr (qPow_ne_zero _ _)) (Complex.exp_ne_zero _)
  have hF_pi : ∀ w : ℂ, F w = 1 * F (w + Real.pi) := fun w ↦ by
    dsimp only [F]
    rw [show w + Real.pi + y / 2 = (w + y / 2) + Real.pi by ring,
      show w + Real.pi - y / 2 = (w - y / 2) + Real.pi by ring,
      theta1_add_pi _ hτ2, theta2_add_pi _ hτ2]
    ring
  have hG_pi : ∀ w : ℂ, G w = 1 * G (w + Real.pi) := fun w ↦ by
    dsimp only [G]
    rw [show 2 * (w + Real.pi) = (2 * w + Real.pi) + Real.pi by ring,
      theta1_add_pi _ hτ, theta1_add_pi _ hτ]
    ring
  have hq_half : qPow (τ / 2) (1 / 2) * qPow (τ / 2) (1 / 2) = qPow τ (1 / 2) := by
    rw [← qPow_add, show (1 / 2 : ℂ) + 1 / 2 = 1 by ring,
      show τ / 2 = (1 / 2 : ℂ) * τ by ring, qPow_mul_tau, mul_one]
  have hF_tau : ∀ w : ℂ, F w = c₂ w * F (w + Real.pi * (τ / 2)) := fun w ↦ by
    dsimp only [F, c₂]
    rw [show w + Real.pi * (τ / 2) + y / 2 = (w + y / 2) + Real.pi * (τ / 2) by ring,
      show w + Real.pi * (τ / 2) - y / 2 = (w - y / 2) + Real.pi * (τ / 2) by ring,
      theta1_eq_neg_qPow_mul_exp_mul_add_pi_mul_tau (w + y / 2) hτ2,
      theta2_eq_qPow_mul_exp_mul_add_pi_mul_tau (w - y / 2) hτ2]
    have hexp : Complex.exp (2 * Complex.I * (w + y / 2)) *
        Complex.exp (2 * Complex.I * (w - y / 2)) = Complex.exp (4 * Complex.I * w) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [← hq_half, ← hexp]; ring
  have hG_tau : ∀ w : ℂ, G w = c₂ w * G (w + Real.pi * (τ / 2)) := fun w ↦ by
    dsimp only [G, c₂]
    rw [show 2 * (w + Real.pi * (τ / 2)) = 2 * w + Real.pi * τ by ring,
      show 4 * Complex.I * w = 2 * Complex.I * (2 * w) by ring]
    exact theta1_eq_neg_qPow_mul_exp_mul_add_pi_mul_tau (2 * w) hτ
  have hdG : ∀ w : ℂ, deriv G w = 2 * deriv (fun u ↦ theta1 u τ) (2 * w) := fun w ↦ by
    have h := ((differentiable_theta1 hτ (2 * w)).hasDerivAt.comp w
      ((hasDerivAt_id w).const_mul (2 : ℂ))).deriv
    change deriv ((fun u ↦ theta1 u τ) ∘ (fun u ↦ 2 * u)) w = _
    rw [h]; ring
  have hG_simple : ∀ w : ℂ, G w = 0 → deriv G w ≠ 0 := fun w hw ↦ by
    rw [hdG w]
    exact mul_ne_zero two_ne_zero
      (deriv_theta1_ne_zero_of_mem_periodLattice hτ ((theta1_eq_zero_iff (2 * w) hτ).mp hw))
  obtain ⟨⟨C, hpt⟩, _⟩ := elliptic_quotient_decomposition hτ2 hF hG one_ne_zero hc₂ hF_pi hF_tau
    hG_pi hG_tau hG_simple (isCompleteModPeriodZeroFamily_theta1_two_mul_half hτ)
  have hF0 : F 0 = theta1 (y / 2) (τ / 2) * theta2 (y / 2) (τ / 2) := by
    dsimp only [F]; simp [theta2_neg]
  have hres0 : F 0 / deriv G 0 = theta1 y τ / (2 * theta2 0 τ * theta3 0 τ) := by
    have hprod := theta1_half_mul_theta2_half (y / 2) hτ
    rw [show 2 * (y / 2) = y by ring] at hprod
    have hdG0 : deriv G 0 = 2 * (theta2 0 τ * theta3 0 τ * theta4 0 τ) := by
      rw [hdG 0, mul_zero, deriv_theta1_zero_eq_theta2_zero_mul_theta3_zero_mul_theta4_zero hτ]
    rw [hF0, hprod, hdG0, mul_comm (theta4 0 τ) (theta1 y τ),
      show 2 * (theta2 0 τ * theta3 0 τ * theta4 0 τ) =
        (2 * theta2 0 τ * theta3 0 τ) * theta4 0 τ by ring,
      mul_div_mul_right _ _ (theta4_zero_ne_zero hτ)]
  have hres1 : F (Real.pi / 2) / deriv G (Real.pi / 2) = -(F 0 / deriv G 0) := by
    have hF1 : F (Real.pi / 2) = F 0 := by
      dsimp only [F]
      rw [add_comm (Real.pi / 2 : ℂ) (y / 2), theta1_add_pi_div_two_all,
        show (Real.pi / 2 : ℂ) - y / 2 = -y / 2 + Real.pi / 2 by ring,
        theta2_add_pi_div_two _ hτ2, show (-y / 2 : ℂ) = -(y / 2) by ring, theta1_neg,
        zero_add, zero_sub, theta2_neg]
      ring
    have hdG1 : deriv G (Real.pi / 2) = -deriv G 0 := by
      rw [hdG (Real.pi / 2), hdG 0, show 2 * (Real.pi / 2 : ℂ) = 0 + Real.pi by ring,
        deriv_theta1_add_pi 0 hτ, mul_zero]
      ring
    rw [hF1, hdG1, div_neg]
  have hx_eq := hpt (x / 2) (by dsimp only [G]; rwa [show 2 * (x / 2) = x by ring])
  have hy_eq := hpt (-y / 2) (by
    dsimp only [G]; rw [show 2 * (-y / 2) = -y by ring, theta1_neg]; exact neg_ne_zero.mpr hy)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    sub_zero] at hx_eq hy_eq
  rw [hres1] at hx_eq hy_eq
  have hFy : F (-y / 2) = 0 := by
    dsimp only [F]; rw [show -y / 2 + y / 2 = 0 by ring, theta1_zero, zero_mul]
  rw [hFy, zero_div] at hy_eq
  have hdiff : F (x / 2) / G (x / 2) = (F 0 / deriv G 0) *
      ((deriv (fun u ↦ theta1 u (τ / 2)) (x / 2) / theta1 (x / 2) (τ / 2) -
          deriv (fun u ↦ theta1 u (τ / 2)) (x / 2 - Real.pi / 2) /
            theta1 (x / 2 - Real.pi / 2) (τ / 2)) -
        (deriv (fun u ↦ theta1 u (τ / 2)) (-y / 2) / theta1 (-y / 2) (τ / 2) -
          deriv (fun u ↦ theta1 u (τ / 2)) (-y / 2 - Real.pi / 2) /
            theta1 (-y / 2 - Real.pi / 2) (τ / 2))) := by
    linear_combination hx_eq - hy_eq
  rw [deriv_theta1_div_sub_pi_div_two (x / 2) hτ2, deriv_theta1_div_sub_pi_div_two (-y / 2) hτ2,
    show (-y / 2 : ℂ) = -(y / 2) by ring, deriv_theta1_div_neg, deriv_theta2_div_neg, hres0]
    at hdiff
  have ht23 : theta2 0 τ * theta3 0 τ ≠ 0 :=
    mul_ne_zero (theta2_zero_ne_zero hτ) (theta3_zero_ne_zero hτ)
  have hmul := congrArg (fun u ↦ (theta2 0 τ * theta3 0 τ / theta1 y τ) * u) hdiff
  have hlhs : (theta2 0 τ * theta3 0 τ / theta1 y τ) * (F (x / 2) / G (x / 2)) =
      theta2 0 τ * theta3 0 τ * theta1 ((x + y) / 2) (τ / 2) *
        theta2 ((x - y) / 2) (τ / 2) / (theta1 x τ * theta1 y τ) := by
    dsimp only [F, G]
    rw [show 2 * (x / 2) = x by ring, show x / 2 + y / 2 = (x + y) / 2 by ring,
      show x / 2 - y / 2 = (x - y) / 2 by ring]
    ring
  have hfac : (theta2 0 τ * theta3 0 τ / theta1 y τ) *
      (theta1 y τ / (2 * theta2 0 τ * theta3 0 τ)) = 1 / 2 := by
    rw [div_mul_div_cancel₀ hy, show 2 * theta2 0 τ * theta3 0 τ = (theta2 0 τ * theta3 0 τ) * 2 by
      ring, ← div_div, div_self ht23]
  rw [hlhs, ← mul_assoc, hfac] at hmul
  rw [hmul]; ring

private lemma complex_sin_sub_even_nat_mul_pi (z : ℂ) (m : ℕ) :
    Complex.sin (z - ((2 * m : ℕ) : ℂ) * Real.pi) = Complex.sin z := by
  rw [show z - ((2 * m : ℕ) : ℂ) * Real.pi = z + ((-m : ℤ) : ℂ) * (2 * Real.pi) by
    push_cast; ring, Complex.sin_add_int_mul_two_pi]

private lemma complex_sin_sub_odd_nat_mul_pi (z : ℂ) (m : ℕ) :
    Complex.sin (z - ((2 * m + 1 : ℕ) : ℂ) * Real.pi) = -Complex.sin z := by
  rw [show z - ((2 * m + 1 : ℕ) : ℂ) * Real.pi =
      (z - Real.pi) + ((-m : ℤ) : ℂ) * (2 * Real.pi) by push_cast; ring,
    Complex.sin_add_int_mul_two_pi, Complex.sin_sub_pi]

private lemma hasSum_half_logDeriv_theta1_sub_theta2 {w τ : ℂ} (hτ : 0 < τ.im)
    (hw_im : |w.im| < Real.pi * τ.im) (hw_sin : Complex.sin w ≠ 0) :
    HasSum
      (fun m : ℕ ↦ 4 * (qPow τ ((m : ℂ) + 1 / 2) / (1 - qPow τ ((m : ℂ) + 1 / 2)) *
        Complex.sin ((2 * (m : ℂ) + 1) * w)))
      ((1 / 2) * (deriv (fun u ↦ theta1 u (τ / 2)) (w / 2) / theta1 (w / 2) (τ / 2) -
          deriv (fun u ↦ theta2 u (τ / 2)) (w / 2) / theta2 (w / 2) (τ / 2)) -
        1 / Complex.sin w) := by
  have hτ2 : 0 < (τ / 2).im := im_div_two hτ
  have him1 : |(w / 2).im| < Real.pi * (τ / 2).im := by
    rw [Complex.div_ofNat_im, Complex.div_ofNat_im, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    linarith
  have him2 : |(w / 2 - Real.pi / 2).im| < Real.pi * (τ / 2).im := by
    rwa [Complex.sub_im, show ((Real.pi / 2 : ℂ)).im = 0 by
      rw [Complex.div_ofNat_im, Complex.ofReal_im, zero_div], sub_zero]
  have hsin_prod : Complex.sin w = 2 * Complex.sin (w / 2) * Complex.cos (w / 2) := by
    rw [← Complex.sin_two_mul, show 2 * (w / 2) = w by ring]
  have hsin1 : Complex.sin (w / 2) ≠ 0 := fun h0 ↦ hw_sin (by rw [hsin_prod, h0]; simp)
  have hcos1 : Complex.cos (w / 2) ≠ 0 := fun h0 ↦ hw_sin (by rw [hsin_prod, h0]; simp)
  have hsin2 : Complex.sin (w / 2 - Real.pi / 2) ≠ 0 := by
    rw [Complex.sin_sub_pi_div_two]; exact neg_ne_zero.mpr hcos1
  have hcot_diff : (1 / 2 : ℂ) * (Complex.cos (w / 2) / Complex.sin (w / 2) -
        Complex.cos (w / 2 - Real.pi / 2) / Complex.sin (w / 2 - Real.pi / 2)) =
      1 / Complex.sin w := by
    rw [Complex.cos_sub_pi_div_two, Complex.sin_sub_pi_div_two, hsin_prod]
    have hsq := Complex.sin_sq_add_cos_sq (w / 2)
    field_simp [hsin1, hcos1]; linear_combination hsq
  have hf_sum := ((hasSum_logDeriv_theta1 hτ2 him1 hsin1).sub
    (hasSum_logDeriv_theta1 hτ2 him2 hsin2)).mul_left (1 / 2 : ℂ)
  rw [show (1 / 2 : ℂ) *
        ((deriv (fun u ↦ theta1 u (τ / 2)) (w / 2) / theta1 (w / 2) (τ / 2) -
            Complex.cos (w / 2) / Complex.sin (w / 2)) -
          (deriv (fun u ↦ theta1 u (τ / 2)) (w / 2 - Real.pi / 2) /
              theta1 (w / 2 - Real.pi / 2) (τ / 2) -
            Complex.cos (w / 2 - Real.pi / 2) / Complex.sin (w / 2 - Real.pi / 2))) =
      (1 / 2) * (deriv (fun u ↦ theta1 u (τ / 2)) (w / 2) / theta1 (w / 2) (τ / 2) -
          deriv (fun u ↦ theta2 u (τ / 2)) (w / 2) / theta2 (w / 2) (τ / 2)) -
        1 / Complex.sin w by
    rw [deriv_theta1_div_sub_pi_div_two (w / 2) hτ2]; linear_combination -hcot_diff] at hf_sum
  have hf_odd : ∀ n ∉ Set.range (fun m : ℕ ↦ 2 * m),
      ((1 / 2 : ℂ) * (4 * (qParam (τ / 2) ^ (n + 1) / (1 - qParam (τ / 2) ^ (n + 1)) *
          Complex.sin (2 * (n + 1 : ℂ) * (w / 2))) -
        4 * (qParam (τ / 2) ^ (n + 1) / (1 - qParam (τ / 2) ^ (n + 1)) *
          Complex.sin (2 * (n + 1 : ℂ) * (w / 2 - Real.pi / 2))))) = 0 := by
    intro n hn
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · exact absurd ⟨m, rfl⟩ hn
    · rw [show 2 * ((2 * m + 1 : ℕ) + 1 : ℂ) * (w / 2 - Real.pi / 2) =
          2 * ((2 * m + 1 : ℕ) + 1 : ℂ) * (w / 2) - ((2 * (m + 1) : ℕ) : ℂ) * Real.pi by
          push_cast; ring, complex_sin_sub_even_nat_mul_pi]
      ring
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun a b h ↦ by dsimp at h; omega
  refine ((hinj.hasSum_iff hf_odd).mpr hf_sum).congr_fun fun m ↦ ?_
  dsimp only [Function.comp_def]
  have hq : qParam (τ / 2) ^ (2 * m + 1) = qPow τ ((m : ℂ) + 1 / 2) := by
    rw [← qPow_natCast, show τ / 2 = (1 / 2 : ℂ) * τ by ring, qPow_mul_tau]
    congr 1; push_cast; ring
  rw [hq, show 2 * ((2 * m : ℕ) + 1 : ℂ) * (w / 2) = (2 * (m : ℂ) + 1) * w by push_cast; ring,
    show 2 * ((2 * m : ℕ) + 1 : ℂ) * (w / 2 - Real.pi / 2) =
      (2 * (m : ℂ) + 1) * w - ((2 * m + 1 : ℕ) : ℂ) * Real.pi by push_cast; ring,
    complex_sin_sub_odd_nat_mul_pi]
  ring

/-- **Shen's cosecant Lambert series identity**: for $\mathrm{Im}\,\tau > 0$,
$|\mathrm{Im}\,x| < \pi\,\mathrm{Im}\,\tau$, $|\mathrm{Im}\,y| < \pi\,\mathrm{Im}\,\tau$,
$\sin x \ne 0$, and $\sin y \ne 0$,
$$\csc x + \csc y + 4 \sum_{n=0}^{\infty} \frac{q^{n+1/2}}{1 - q^{n+1/2}}
(\sin (2n+1)x + \sin (2n+1)y) =
\theta_2(0 \mid \tau)\theta_3(0 \mid \tau)
\frac{\theta_1(\frac{x+y}{2} \mid \frac{\tau}{2})\theta_2(\frac{x-y}{2} \mid \frac{\tau}{2})}
{\theta_1(x \mid \tau)\theta_1(y \mid \tau)}.$$ -/
theorem shen_lambert_csc {x y τ : ℂ} (hτ : 0 < τ.im)
    (hx_im : |x.im| < Real.pi * τ.im) (hy_im : |y.im| < Real.pi * τ.im)
    (hx_sin : Complex.sin x ≠ 0) (hy_sin : Complex.sin y ≠ 0) :
    1 / Complex.sin x + 1 / Complex.sin y +
        4 * ∑' n : ℕ, (qPow τ ((n : ℂ) + 1 / 2) / (1 - qPow τ ((n : ℂ) + 1 / 2))) *
          (Complex.sin ((2 * (n : ℂ) + 1) * x) + Complex.sin ((2 * (n : ℂ) + 1) * y)) =
      theta2 0 τ * theta3 0 τ * theta1 ((x + y) / 2) (τ / 2) *
          theta2 ((x - y) / 2) (τ / 2) / (theta1 x τ * theta1 y τ) := by
  have hmero := shen_lambert_csc_meromorphic hτ
    (theta1_ne_zero_of_abs_im_lt hτ hx_im hx_sin) (theta1_ne_zero_of_abs_im_lt hτ hy_im hy_sin)
  have hts := ((hasSum_half_logDeriv_theta1_sub_theta2 hτ hx_im hx_sin).add
    (hasSum_half_logDeriv_theta1_sub_theta2 hτ hy_im hy_sin)).tsum_eq
  have hcongr : (∑' n : ℕ,
      (4 * (qPow τ ((n : ℂ) + 1 / 2) / (1 - qPow τ ((n : ℂ) + 1 / 2)) *
          Complex.sin ((2 * (n : ℂ) + 1) * x)) +
        4 * (qPow τ ((n : ℂ) + 1 / 2) / (1 - qPow τ ((n : ℂ) + 1 / 2)) *
          Complex.sin ((2 * (n : ℂ) + 1) * y)))) =
      4 * ∑' n : ℕ, (qPow τ ((n : ℂ) + 1 / 2) / (1 - qPow τ ((n : ℂ) + 1 / 2))) *
        (Complex.sin ((2 * (n : ℂ) + 1) * x) + Complex.sin ((2 * (n : ℂ) + 1) * y)) := by
    rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by ring
  rw [hcongr] at hts
  linear_combination hts - hmero

private lemma hasSum_lambert_jell12_single {x τ : ℂ} (hτ : 0 < τ.im)
    (hx : |x.im| < Real.pi * τ.im / 2) :
    HasSum
      (fun n : ℕ ↦ 4 * (qPow τ ((2 * (n : ℂ) + 1) / 4) / (1 - qPow τ ((n : ℂ) + 1 / 2))) *
        Complex.sin ((2 * (n : ℂ) + 1) * x))
      (1 / Complex.sin (x + Real.pi * τ / 2) +
        4 * ∑' n : ℕ, (qPow τ ((n : ℂ) + 1 / 2) / (1 - qPow τ ((n : ℂ) + 1 / 2))) *
          Complex.sin ((2 * (n : ℂ) + 1) * (x + Real.pi * τ / 2))) := by
  set w : ℂ := x + Real.pi * τ / 2
  set r : ℂ := qPow τ (1 / 4) * Complex.exp (Complex.I * x)
  set v : ℂ := qPow τ (1 / 2) * Complex.exp (2 * Complex.I * x)
  obtain ⟨hw_pos, hw_im⟩ := add_pi_mul_tau_div_two_im_bounds hτ hx
  have hw_sin : Complex.sin w ≠ 0 := sin_ne_zero_of_im_ne_zero hw_pos.ne'
  have hv : ‖v‖ < 1 := norm_qPow_half_mul_exp_two_I_lt_one hτ hx
  have h1v : 1 - v ≠ 0 := one_sub_ne_zero_of_norm_lt_one hv
  have hr_exp : Complex.exp (w * Complex.I) = r := by
    dsimp only [w, r]; rw [qPow_def, ← Complex.exp_add]; congr 1; ring
  have hr_inv : Complex.exp (-w * Complex.I) = r⁻¹ := by
    rw [← hr_exp, ← Complex.exp_neg]; congr 1; ring
  have hr_sq : r ^ 2 = v := by
    dsimp only [r, v]; rw [mul_pow, sq, ← qPow_add, ← Complex.exp_nat_mul]
    congr 1; · congr 1; ring
    · congr 1; push_cast; ring
  have hcsc_val : 1 / Complex.sin w = -2 * Complex.I * r / (1 - v) := by
    have hr_ne : r ≠ 0 := mul_ne_zero (qPow_ne_zero _ _) (Complex.exp_ne_zero _)
    have hsin_w : 2 * r * Complex.sin w = Complex.I * (1 - v) := by
      rw [Complex.sin, hr_exp, hr_inv]
      linear_combination Complex.I * mul_inv_cancel₀ hr_ne - Complex.I * hr_sq
    rw [div_eq_div_iff hw_sin h1v,
      show -2 * Complex.I * r * Complex.sin w = -Complex.I * (2 * r * Complex.sin w) by ring,
      hsin_w, ← mul_assoc, neg_mul, Complex.I_mul_I]; ring
  have hgeom : HasSum (fun n : ℕ ↦ -2 * Complex.I * r * v ^ n) (1 / Complex.sin w) := by
    rw [hcsc_val, div_eq_mul_inv]
    exact (hasSum_geometric_of_norm_lt_one hv).mul_left (-2 * Complex.I * r)
  have hs := (hasSum_half_logDeriv_theta1_sub_theta2 hτ hw_im hw_sin).summable
  have hlam : HasSum (fun n : ℕ ↦
        4 * ((qPow τ ((n : ℂ) + 1 / 2) / (1 - qPow τ ((n : ℂ) + 1 / 2))) *
          Complex.sin ((2 * (n : ℂ) + 1) * w)))
      (4 * ∑' n : ℕ, (qPow τ ((n : ℂ) + 1 / 2) / (1 - qPow τ ((n : ℂ) + 1 / 2))) *
        Complex.sin ((2 * (n : ℂ) + 1) * w)) := by
    rw [← tsum_mul_left]; exact (hs.congr fun n ↦ by ring).hasSum
  refine (hgeom.add hlam).congr_fun fun n ↦ ?_
  set Q : ℂ := qPow τ ((2 * (n : ℂ) + 1) / 4)
  set E : ℂ := Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * x)
  have hQ_ne : Q ≠ 0 := qPow_ne_zero _ _
  have hE_ne : E ≠ 0 := Complex.exp_ne_zero _
  have hQ_sq : qPow τ ((n : ℂ) + 1 / 2) = Q ^ 2 := by
    dsimp only [Q]; rw [sq, ← qPow_add]; congr 1; ring
  have h1Q : 1 - Q ^ 2 ≠ 0 := by
    rw [← hQ_sq]
    have hlt : ‖qPow τ (((n : ℝ) + 1 / 2 : ℝ) : ℂ)‖ < 1 :=
      norm_qPow_ofReal_lt_one hτ (by positivity)
    rw [show (((n : ℝ) + 1 / 2 : ℝ) : ℂ) = (n : ℂ) + 1 / 2 by push_cast; ring] at hlt
    exact one_sub_ne_zero_of_norm_lt_one hlt
  have hrv : r * v ^ n = Q * E := by
    dsimp only [r, v, Q, E]
    rw [mul_pow, qPow_pow, ← Complex.exp_nat_mul, mul_mul_mul_comm, ← qPow_add, ← Complex.exp_add]
    congr 1; · congr 1; ring
    · congr 1; ring
  have hexp_pos : Complex.exp (((2 * (n : ℂ) + 1) * w) * Complex.I) = Q * E := by
    dsimp only [w, Q, E]; rw [qPow_def, ← Complex.exp_add]; congr 1; ring
  have hexp_neg : Complex.exp (-((2 * (n : ℂ) + 1) * w) * Complex.I) = (Q * E)⁻¹ := by
    rw [← hexp_pos, ← Complex.exp_neg]; congr 1; ring
  have hsin_x : Complex.sin ((2 * (n : ℂ) + 1) * x) = (E⁻¹ - E) * Complex.I / 2 := by
    rw [Complex.sin, show ((2 * (n : ℂ) + 1) * x) * Complex.I =
        (2 * (n : ℂ) + 1) * Complex.I * x by ring,
      show -((2 * (n : ℂ) + 1) * x) * Complex.I = -((2 * (n : ℂ) + 1) * Complex.I * x) by ring,
      Complex.exp_neg]
  have hsin_w : Complex.sin ((2 * (n : ℂ) + 1) * w) = ((Q * E)⁻¹ - Q * E) * Complex.I / 2 := by
    rw [Complex.sin, hexp_pos, hexp_neg]
  rw [show -2 * Complex.I * r * v ^ n = -2 * Complex.I * (r * v ^ n) by ring,
    hrv, hQ_sq, hsin_x, hsin_w, mul_inv]
  field_simp [hQ_ne, hE_ne, h1Q]; ring

private lemma csc_add_lambert_sub_pi_mul_tau_div_two {x τ : ℂ} (hτ : 0 < τ.im)
    (hx : |x.im| < Real.pi * τ.im / 2) :
    1 / Complex.sin (x - Real.pi * τ / 2) +
        4 * ∑' n : ℕ, (qPow τ ((n : ℂ) + 1 / 2) / (1 - qPow τ ((n : ℂ) + 1 / 2))) *
          Complex.sin ((2 * (n : ℂ) + 1) * (x - Real.pi * τ / 2)) =
      ∑' n : ℕ, 4 * (qPow τ ((2 * (n : ℂ) + 1) / 4) / (1 - qPow τ ((n : ℂ) + 1 / 2))) *
        Complex.sin ((2 * (n : ℂ) + 1) * x) := by
  have h := (hasSum_lambert_jell12_single hτ (by simpa using hx :
    |(-x).im| < Real.pi * τ.im / 2)).tsum_eq
  rw [show -x + Real.pi * τ / 2 = -(x - Real.pi * τ / 2) by ring, Complex.sin_neg, div_neg,
    show (∑' n : ℕ, 4 * (qPow τ ((2 * (n : ℂ) + 1) / 4) / (1 - qPow τ ((n : ℂ) + 1 / 2))) *
        Complex.sin ((2 * (n : ℂ) + 1) * -x)) =
      -(∑' n : ℕ, 4 * (qPow τ ((2 * (n : ℂ) + 1) / 4) / (1 - qPow τ ((n : ℂ) + 1 / 2))) *
        Complex.sin ((2 * (n : ℂ) + 1) * x)) by
      rw [← tsum_neg]; exact tsum_congr fun n ↦ by rw [mul_neg, Complex.sin_neg, mul_neg],
    show (∑' n : ℕ, (qPow τ ((n : ℂ) + 1 / 2) / (1 - qPow τ ((n : ℂ) + 1 / 2))) *
        Complex.sin ((2 * (n : ℂ) + 1) * -(x - Real.pi * τ / 2))) =
      -(∑' n : ℕ, (qPow τ ((n : ℂ) + 1 / 2) / (1 - qPow τ ((n : ℂ) + 1 / 2))) *
        Complex.sin ((2 * (n : ℂ) + 1) * (x - Real.pi * τ / 2))) by
      rw [← tsum_neg]; exact tsum_congr fun n ↦ by rw [mul_neg, Complex.sin_neg, mul_neg]] at h
  linear_combination h

/-- **Liu's quarter-nome Lambert series identity**: for $\mathrm{Im}\,\tau > 0$,
$|\mathrm{Im}\,x| < \pi\,\mathrm{Im}\,\tau / 2$, and
$|\mathrm{Im}\,y| < \pi\,\mathrm{Im}\,\tau / 2$,
$$4 \sum_{n=0}^{\infty} \frac{q^{(2n+1)/4}}{1 - q^{n+1/2}} (\sin (2n+1)x + \sin (2n+1)y) =
\theta_2(0 \mid \tau)\theta_3(0 \mid \tau)
\frac{\theta_1(\frac{x+y}{2} \mid \frac{\tau}{2})\theta_2(\frac{x-y}{2} \mid \frac{\tau}{2})}
{\theta_4(x \mid \tau)\theta_4(y \mid \tau)}.$$ -/
theorem liu_lambert_jell12 {x y τ : ℂ} (hτ : 0 < τ.im)
    (hx_im : |x.im| < Real.pi * τ.im / 2) (hy_im : |y.im| < Real.pi * τ.im / 2) :
    4 * ∑' n : ℕ, (qPow τ ((2 * (n : ℂ) + 1) / 4) / (1 - qPow τ ((n : ℂ) + 1 / 2))) *
        (Complex.sin ((2 * (n : ℂ) + 1) * x) + Complex.sin ((2 * (n : ℂ) + 1) * y)) =
      theta2 0 τ * theta3 0 τ * theta1 ((x + y) / 2) (τ / 2) *
          theta2 ((x - y) / 2) (τ / 2) / (theta4 x τ * theta4 y τ) := by
  have hτ2 : 0 < (τ / 2).im := im_div_two hτ
  set x' : ℂ := x - Real.pi * τ / 2
  set y' : ℂ := y + Real.pi * τ / 2
  obtain ⟨hx'_ne, hx'_im⟩ := sub_pi_mul_tau_div_two_im_bounds hτ hx_im
  obtain ⟨hy'_pos, hy'_im⟩ := add_pi_mul_tau_div_two_im_bounds hτ hy_im
  have hx'_sin : Complex.sin x' ≠ 0 := sin_ne_zero_of_im_ne_zero hx'_ne
  have hy'_sin : Complex.sin y' ≠ 0 := sin_ne_zero_of_im_ne_zero hy'_pos.ne'
  have hcsc := shen_lambert_csc hτ hx'_im hy'_im hx'_sin hy'_sin
  rw [tsum_mul_add_eq
    ((hasSum_half_logDeriv_theta1_sub_theta2 hτ hx'_im hx'_sin).summable.mul_left (1 / 4) |>.congr
      fun n ↦ by ring)
    ((hasSum_half_logDeriv_theta1_sub_theta2 hτ hy'_im hy'_sin).summable.mul_left (1 / 4) |>.congr
      fun n ↦ by ring)] at hcsc
  have hlhs_x := csc_add_lambert_sub_pi_mul_tau_div_two hτ hx_im
  have hlhs_y := (hasSum_lambert_jell12_single hτ hy_im).tsum_eq
  have hsum_12 : 4 * ∑' n : ℕ, (qPow τ ((2 * (n : ℂ) + 1) / 4) /
        (1 - qPow τ ((n : ℂ) + 1 / 2))) *
        (Complex.sin ((2 * (n : ℂ) + 1) * x) + Complex.sin ((2 * (n : ℂ) + 1) * y)) =
      (∑' n : ℕ, 4 * (qPow τ ((2 * (n : ℂ) + 1) / 4) / (1 - qPow τ ((n : ℂ) + 1 / 2))) *
          Complex.sin ((2 * (n : ℂ) + 1) * x)) +
        ∑' n : ℕ, 4 * (qPow τ ((2 * (n : ℂ) + 1) / 4) / (1 - qPow τ ((n : ℂ) + 1 / 2))) *
          Complex.sin ((2 * (n : ℂ) + 1) * y) := by
    rw [← tsum_mul_left, ← (hasSum_lambert_jell12_single hτ hx_im).summable.tsum_add
      (hasSum_lambert_jell12_single hτ hy_im).summable]
    exact tsum_congr fun n ↦ by ring
  have hnum_sub : theta2 ((x' - y') / 2) (τ / 2) =
      qPow τ (-1 / 4) * Complex.exp (Complex.I * (x - y)) * theta2 ((x - y) / 2) (τ / 2) := by
    have h2 := theta2_eq_qPow_mul_exp_mul_add_pi_mul_tau ((x' - y') / 2) hτ2
    rw [show (x' - y') / 2 + Real.pi * (τ / 2) = (x - y) / 2 by dsimp only [x', y']; ring] at h2
    rw [h2, show τ / 2 = (1 / 2 : ℂ) * τ by ring, qPow_def, qPow_def, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1; congr 1; dsimp only [x', y']; ring
  have hfac : qPow τ (-1 / 4) * Complex.exp (Complex.I * (x - y)) ≠ 0 :=
    mul_ne_zero (qPow_ne_zero _ _) (Complex.exp_ne_zero _)
  have hnum_eq : theta2 0 τ * theta3 0 τ * theta1 ((x' + y') / 2) (τ / 2) *
        theta2 ((x' - y') / 2) (τ / 2) =
      (theta2 0 τ * theta3 0 τ * theta1 ((x + y) / 2) (τ / 2) *
        theta2 ((x - y) / 2) (τ / 2)) * (qPow τ (-1 / 4) * Complex.exp (Complex.I * (x - y))) := by
    rw [show (x' + y') / 2 = (x + y) / 2 by dsimp only [x', y']; ring, hnum_sub]; ring
  have hq_pow : qPow τ (-1 / 8) * qPow τ (-1 / 8) = qPow τ (-1 / 4) := by
    rw [← qPow_add]; congr 1; ring
  have hexp_sub : Complex.exp (Complex.I * x) * Complex.exp (-Complex.I * y) =
      Complex.exp (Complex.I * (x - y)) := by rw [← Complex.exp_add]; congr 1; ring
  have hden_eq : theta1 x' τ * theta1 y' τ =
      (theta4 x τ * theta4 y τ) * (qPow τ (-1 / 4) * Complex.exp (Complex.I * (x - y))) := by
    calc theta1 x' τ * theta1 y' τ
        = -(Complex.I ^ 2) * (qPow τ (-1 / 8) * qPow τ (-1 / 8)) *
            (Complex.exp (Complex.I * x) * Complex.exp (-Complex.I * y)) *
            (theta4 x τ * theta4 y τ) := by
          rw [theta1_sub_pi_mul_tau_div_two x hτ, theta1_add_pi_mul_tau_div_two y hτ]; ring
      _ = _ := by rw [Complex.I_sq, hq_pow, hexp_sub]; ring
  have hrhs_eq : theta2 0 τ * theta3 0 τ * theta1 ((x' + y') / 2) (τ / 2) *
        theta2 ((x' - y') / 2) (τ / 2) / (theta1 x' τ * theta1 y' τ) =
      theta2 0 τ * theta3 0 τ * theta1 ((x + y) / 2) (τ / 2) *
        theta2 ((x - y) / 2) (τ / 2) / (theta4 x τ * theta4 y τ) := by
    rw [hnum_eq, hden_eq, mul_div_mul_right _ _ hfac]
  rw [hsum_12]
  linear_combination hcsc + hrhs_eq - hlhs_x + hlhs_y

end Papers.arxiv_2012_01670
