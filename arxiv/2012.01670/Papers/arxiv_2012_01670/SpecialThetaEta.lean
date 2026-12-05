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

public import Papers.arxiv_2012_01670.ThetaPeriods

import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Special-Value Dedekind $\eta$-Quotient Evaluations of Jacobi Theta Functions

This module formalizes in Lean with standard axioms the special-value Dedekind $\eta$-quotient
evaluations of $\theta_1, \theta_2, \theta_4$ at $\pi/3$, $2\pi/3$, $\pi/4$, $\pi/5$, $2\pi/5$,
and $(\pi\tau, 2\pi\tau)$ with modulus $5\tau$, used in Sections 6.2--6.3 of Zhi-Guo Liu,
*Kronecker theta function and a decomposition theorem for theta functions I* (`arXiv:2012.01670`).

## Main declarations

- `Papers.arxiv_2012_01670.theta1_pi_div_three_eq_eta`,
- `Papers.arxiv_2012_01670.theta1_two_pi_div_three_eq_eta`,
- `Papers.arxiv_2012_01670.theta2_pi_div_three_eq_eta`,
- `Papers.arxiv_2012_01670.theta2_pi_div_four_eq_eta`,
- `Papers.arxiv_2012_01670.theta4_pi_div_four_eq_eta`,
- `Papers.arxiv_2012_01670.theta4_pi_div_four_two_mul_eq_eta`,
- `Papers.arxiv_2012_01670.theta4_pi_div_three_two_mul_eq_eta`,
- `Papers.arxiv_2012_01670.theta1_pi_div_five_mul_two_pi_div_five`,
- `Papers.arxiv_2012_01670.theta1_pi_mul_tau_five_mul_two`.

## Source correspondence

- `main.tex`:
  - Section 6.2 and Section 6.3: special-value $\eta$-quotients for $\theta_1, \theta_2, \theta_4$
    at $\pi/3, 2\pi/3, \pi/4, \pi/5, 2\pi/5$, and $(\pi\tau, 2\pi\tau)$ at modulus $5\tau$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_01670

private lemma qPow_two_mul (τ c : ℂ) : qPow (2 * τ) c = qPow τ (2 * c) := by
  rw [qPow_def, qPow_def]; congr 1; ring

private lemma qPow_three_mul (τ c : ℂ) : qPow (3 * τ) c = qPow τ (3 * c) := by
  rw [qPow_def, qPow_def]; congr 1; ring

private lemma qPow_four_mul (τ c : ℂ) : qPow (4 * τ) c = qPow τ (4 * c) := by
  rw [qPow_def, qPow_def]; congr 1; ring

private lemma qPow_five_mul (τ c : ℂ) : qPow (5 * τ) c = qPow τ (5 * c) := by
  rw [qPow_def, qPow_def]; congr 1; ring

private lemma qPow_six_mul (τ c : ℂ) : qPow (6 * τ) c = qPow τ (6 * c) := by
  rw [qPow_def, qPow_def]; congr 1; ring

private lemma qParam_mul_nat (τ : ℂ) (k : ℕ) : qParam ((k : ℂ) * τ) = qParam τ ^ k := by
  rw [qParam_def, qParam_def, ← Complex.exp_nat_mul]
  congr 1; ring

private lemma eta_one_mul_expr {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta τ = qPow τ (1 / 24) * ∏' n : ℕ, (1 - qParam τ ^ (n + 1)) :=
  eta_eq_qPow_mul_tprod hτ

private lemma eta_two_mul_expr {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta (2 * τ) = qPow τ (1 / 12) * ∏' n : ℕ, (1 - (qParam τ ^ 2) ^ (n + 1)) := by
  have h2τ : 0 < (2 * τ).im := by simpa using mul_pos two_pos hτ
  rw [eta_eq_qPow_mul_tprod h2τ, qPow_two_mul, show (2 : ℂ) * τ = ((2 : ℕ) : ℂ) * τ by norm_num,
    qParam_mul_nat, show (2 : ℂ) * (1 / 24) = 1 / 12 by norm_num]

private lemma eta_three_mul {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta (3 * τ) = qPow τ (1 / 8) * ∏' n : ℕ, (1 - (qParam τ ^ 3) ^ (n + 1)) := by
  have h3τ : 0 < (3 * τ).im := by simpa using mul_pos (by norm_num : (0 : ℝ) < 3) hτ
  rw [eta_eq_qPow_mul_tprod h3τ, qPow_three_mul, show (3 : ℂ) * τ = ((3 : ℕ) : ℂ) * τ by norm_num,
    qParam_mul_nat, show (3 : ℂ) * (1 / 24) = 1 / 8 by norm_num]

private lemma eta_four_mul {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta (4 * τ) = qPow τ (1 / 6) * ∏' n : ℕ, (1 - (qParam τ ^ 4) ^ (n + 1)) := by
  have h4τ : 0 < (4 * τ).im := by simpa using mul_pos (by norm_num : (0 : ℝ) < 4) hτ
  rw [eta_eq_qPow_mul_tprod h4τ, qPow_four_mul, show (4 : ℂ) * τ = ((4 : ℕ) : ℂ) * τ by norm_num,
    qParam_mul_nat, show (4 : ℂ) * (1 / 24) = 1 / 6 by norm_num]

private lemma eta_five_mul {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta (5 * τ) = qPow τ (5 / 24) * ∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1)) := by
  have h5τ : 0 < (5 * τ).im := by simpa using mul_pos (by norm_num : (0 : ℝ) < 5) hτ
  rw [eta_eq_qPow_mul_tprod h5τ, qPow_five_mul, show (5 : ℂ) * τ = ((5 : ℕ) : ℂ) * τ by norm_num,
    qParam_mul_nat, show (5 : ℂ) * (1 / 24) = 5 / 24 by norm_num]

private lemma eta_six_mul_expr {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta (6 * τ) = qPow τ (1 / 4) * ∏' n : ℕ, (1 - (qParam τ ^ 6) ^ (n + 1)) := by
  have h6τ : 0 < (6 * τ).im := by simpa using mul_pos (by norm_num : (0 : ℝ) < 6) hτ
  rw [eta_eq_qPow_mul_tprod h6τ, qPow_six_mul, show (6 : ℂ) * τ = ((6 : ℕ) : ℂ) * τ by norm_num,
    qParam_mul_nat, show (6 : ℂ) * (1 / 24) = 1 / 4 by norm_num]

private lemma exp_two_pi_I_div_three_sq :
    Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 +
      Complex.exp (2 * Real.pi * Complex.I / 3) + 1 = 0 := by
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hw3 : w ^ 3 = 1 := by
    dsimp only [w]
    rw [← Complex.exp_nat_mul]
    simp [mul_div_cancel₀ _ (by norm_num : (3 : ℂ) ≠ 0), Complex.exp_two_pi_mul_I]
  have hw1 : w ≠ 1 := by
    dsimp only [w]
    rw [show (2 * Real.pi * Complex.I / 3 : ℂ) = (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, Complex.one_re] at hre
    have hcos : Real.cos (2 * Real.pi / 3) = 1 := by linarith
    have hcos' : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
      ring
    linarith
  have hfac : (w - 1) * (w ^ 2 + w + 1) = 0 := by
    linear_combination hw3
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hw1)

private lemma sin_pi_div_three_eq : Complex.sin (Real.pi / 3) = (Real.sqrt 3 : ℂ) / 2 := by
  rw [← Complex.ofReal_ofNat 3, ← Complex.ofReal_div, ← Complex.ofReal_sin, Real.sin_pi_div_three]
  push_cast; rfl

private lemma cos_pi_div_three_eq : Complex.cos (Real.pi / 3) = 1 / 2 := by
  rw [← Complex.ofReal_ofNat 3, ← Complex.ofReal_div, ← Complex.ofReal_cos, Real.cos_pi_div_three]
  push_cast; rfl

private lemma cos_pi_div_four_eq : Complex.cos (Real.pi / 4) = (Real.sqrt 2 : ℂ) / 2 := by
  rw [← Complex.ofReal_ofNat 4, ← Complex.ofReal_div, ← Complex.ofReal_cos, Real.cos_pi_div_four]
  push_cast; rfl

private lemma tprod_one_sub_qParam_mul_zeta3 {q : ℂ} (hq : ‖q‖ < 1) (ζ : ℂ)
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (∏' n : ℕ, (1 - q ^ (n + 1) * ζ)) * (∏' n : ℕ, (1 - q ^ (n + 1) * ζ⁻¹)) =
      (∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1))) / ∏' n : ℕ, (1 - q ^ (n + 1)) := by
  have hm1 : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq 1
  have hmζ : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1) * ζ :=
    TauCeti.multipliable_one_sub_pow_mul hq ζ
  have hmζi : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1) * ζ⁻¹ :=
    TauCeti.multipliable_one_sub_pow_mul hq ζ⁻¹
  have hne : (∏' n : ℕ, (1 - q ^ (n + 1))) ≠ 0 := by
    rw [← QSeries.qPochhammerInf_self_eq_tprod hq]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hinv : ζ⁻¹ = -1 - ζ := inv_eq_of_mul_eq_one_right (by linear_combination -hζ)
  rw [eq_div_iff hne, mul_assoc, ← hmζi.tprod_mul hm1, ← hmζ.tprod_mul (hmζi.mul hm1)]
  refine tprod_congr fun n ↦ ?_
  rw [hinv]
  linear_combination (-(1 - q ^ (n + 1)) * (q ^ (n + 1)) ^ 2) * hζ

private lemma tprod_one_add_qParam_mul_zeta3 {q : ℂ} (hq : ‖q‖ < 1) (ζ : ℂ)
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (∏' n : ℕ, (1 + q ^ (n + 1) * ζ)) * (∏' n : ℕ, (1 + q ^ (n + 1) * ζ⁻¹)) =
      (∏' n : ℕ, (1 + (q ^ 3) ^ (n + 1))) / ∏' n : ℕ, (1 + q ^ (n + 1)) := by
  have hm1 : Multipliable fun n : ℕ ↦ 1 + q ^ (n + 1) :=
    TauCeti.multipliable_one_add_pow hq
  have hmζ : Multipliable fun n : ℕ ↦ 1 + q ^ (n + 1) * ζ :=
    (TauCeti.multipliable_one_sub_pow_mul hq (-ζ)).congr fun n ↦ by ring
  have hmζi : Multipliable fun n : ℕ ↦ 1 + q ^ (n + 1) * ζ⁻¹ :=
    (TauCeti.multipliable_one_sub_pow_mul hq (-ζ⁻¹)).congr fun n ↦ by ring
  have hne : (∏' n : ℕ, (1 + q ^ (n + 1))) ≠ 0 := by
    have hq_sub : (∏' n : ℕ, (1 + q ^ (n + 1))) =
        TauCeti.qPochhammerInf (-q) q := by
      rw [QSeries.qPochhammerInf_eq_tprod _ hq]
      exact tprod_congr fun n ↦ by rw [pow_succ]; ring
    rw [hq_sub]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by simpa using hq)
  have hinv : ζ⁻¹ = -1 - ζ := inv_eq_of_mul_eq_one_right (by linear_combination -hζ)
  rw [eq_div_iff hne, mul_assoc, ← hmζi.tprod_mul hm1, ← hmζ.tprod_mul (hmζi.mul hm1)]
  refine tprod_congr fun n ↦ ?_
  rw [hinv]
  linear_combination (-(1 + q ^ (n + 1)) * (q ^ (n + 1)) ^ 2) * hζ

private lemma prod_one_add_qPow_I {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 + q ^ (n + 1) * Complex.I)) *
      (∏' n : ℕ, (1 + q ^ (n + 1) * (-Complex.I))) =
      ∏' n : ℕ, (1 + (q ^ 2) ^ (n + 1)) := by
  have hm1 : Multipliable fun n : ℕ ↦ 1 + q ^ (n + 1) * Complex.I :=
    (TauCeti.multipliable_one_sub_pow_mul hq (-Complex.I)).congr fun n ↦ by ring
  have hm2 : Multipliable fun n : ℕ ↦ 1 + q ^ (n + 1) * (-Complex.I) :=
    (TauCeti.multipliable_one_sub_pow_mul hq Complex.I).congr fun n ↦ by ring
  rw [← hm1.tprod_mul hm2]
  refine tprod_congr fun n ↦ ?_
  calc (1 + q ^ (n + 1) * Complex.I) * (1 + q ^ (n + 1) * (-Complex.I))
      = 1 - (q ^ (n + 1)) ^ 2 * Complex.I ^ 2 := by ring
    _ = 1 + (q ^ 2) ^ (n + 1) := by rw [Complex.I_sq]; ring

private lemma prod_one_sub_qPow_half_I {s : ℂ} (hs : ‖s‖ < 1) :
    (∏' n : ℕ, (1 - s ^ (2 * n + 1) * Complex.I)) *
      (∏' n : ℕ, (1 - s ^ (2 * n + 1) * (-Complex.I))) =
      ∏' n : ℕ, (1 + (s ^ 2) ^ (2 * n + 1)) := by
  by_cases hs0 : s = 0
  · subst hs0; simp
  have hs2 := TauCeti.norm_pow_lt_one hs two_ne_zero
  have hm1 : Multipliable fun n : ℕ ↦ 1 - s ^ (2 * n + 1) * Complex.I := by
    have h := TauCeti.multipliable_one_sub_pow_mul hs2 (s⁻¹ * Complex.I)
    exact h.congr fun n ↦ by
      rw [← pow_mul, show 2 * (n + 1) = (2 * n + 1) + 1 by ring, pow_succ, mul_assoc,
        ← mul_assoc s s⁻¹ Complex.I, mul_inv_cancel₀ hs0, one_mul]
  have hm2 : Multipliable fun n : ℕ ↦ 1 - s ^ (2 * n + 1) * (-Complex.I) := by
    have h := TauCeti.multipliable_one_sub_pow_mul hs2 (s⁻¹ * (-Complex.I))
    exact h.congr fun n ↦ by
      rw [← pow_mul, show 2 * (n + 1) = (2 * n + 1) + 1 by ring, pow_succ, mul_assoc,
        ← mul_assoc s s⁻¹ (-Complex.I), mul_inv_cancel₀ hs0, one_mul]
  rw [← hm1.tprod_mul hm2]
  refine tprod_congr fun n ↦ ?_
  calc (1 - s ^ (2 * n + 1) * Complex.I) * (1 - s ^ (2 * n + 1) * (-Complex.I))
      = 1 - (s ^ (2 * n + 1)) ^ 2 * Complex.I ^ 2 := by ring
    _ = 1 + (s ^ 2) ^ (2 * n + 1) := by rw [Complex.I_sq]; ring

private lemma euler_one_add_mul_one_sub_even {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 + q ^ (n + 1))) * (∏' n : ℕ, (1 - q ^ (n + 1))) =
      ∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1)) := by
  have hm1 : Multipliable fun n : ℕ ↦ 1 + q ^ (n + 1) := TauCeti.multipliable_one_add_pow hq
  have hm2 : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq 1
  rw [← hm1.tprod_mul hm2]
  refine tprod_congr fun n ↦ ?_
  ring

private lemma tprod_one_add_odd_eq_euler_ratio {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 + q ^ (2 * n + 1))) =
      (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) ^ 2 /
        ((∏' n : ℕ, (1 - q ^ (n + 1))) * (∏' n : ℕ, (1 - (q ^ 4) ^ (n + 1)))) := by
  have hq2 : ‖q ^ 2‖ < 1 := TauCeti.norm_pow_lt_one hq two_ne_zero
  have hm1 : Multipliable fun n : ℕ ↦ 1 + q ^ (n + 1) := TauCeti.multipliable_one_add_pow hq
  have hne1 : (∏' n : ℕ, (1 - q ^ (n + 1))) ≠ 0 := by
    rw [← QSeries.qPochhammerInf_self_eq_tprod hq]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hne2 : (∏' n : ℕ, (1 - (q ^ 4) ^ (n + 1))) ≠ 0 := by
    have hq4 : ‖q ^ 4‖ < 1 := TauCeti.norm_pow_lt_one hq (by norm_num)
    rw [← QSeries.qPochhammerInf_self_eq_tprod hq4]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 hq4
  have hsplit : (∏' n : ℕ, (1 + q ^ (n + 1))) =
      (∏' n : ℕ, (1 + q ^ (2 * n + 1))) * (∏' n : ℕ, (1 + (q ^ 2) ^ (n + 1))) := by
    have hodd : Multipliable fun n : ℕ ↦ 1 + q ^ (2 * n + 1) := by
      simpa using TauCeti.multipliable_one_add_pow_odd hq
    have heven : Multipliable fun n : ℕ ↦ 1 + (q ^ 2) ^ (n + 1) :=
      TauCeti.multipliable_one_add_pow hq2
    rw [← hodd.tprod_mul heven]
    refine (hm1.hasProd.prod_fin_mul_add_nat 2).tprod_eq.symm.trans (tprod_congr fun n ↦ ?_)
    simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one]
    ring
  have he1 := euler_one_add_mul_one_sub_even hq
  have he2 := euler_one_add_mul_one_sub_even hq2
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at he2
  rw [eq_div_iff (mul_ne_zero hne1 hne2)]
  calc (∏' n : ℕ, (1 + q ^ (2 * n + 1))) *
        ((∏' n : ℕ, (1 - q ^ (n + 1))) * (∏' n : ℕ, (1 - (q ^ 4) ^ (n + 1))))
      = (∏' n : ℕ, (1 + q ^ (2 * n + 1))) *
          ((∏' n : ℕ, (1 + (q ^ 2) ^ (n + 1))) * (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1)))) *
          (∏' n : ℕ, (1 - q ^ (n + 1))) := by
        rw [he2]; ring
    _ = ((∏' n : ℕ, (1 + q ^ (n + 1))) * (∏' n : ℕ, (1 - q ^ (n + 1)))) *
          (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) := by
        rw [hsplit]; ring
    _ = (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) * (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) := by
        rw [he1]
    _ = (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) ^ 2 := (sq _).symm

private lemma tprod_one_sub_odd_eq_euler_ratio {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 - q ^ (2 * n + 1))) =
      (∏' n : ℕ, (1 - q ^ (n + 1))) / (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) := by
  have hq2 : ‖q ^ 2‖ < 1 := TauCeti.norm_pow_lt_one hq two_ne_zero
  have hm1 : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq 1
  have hne : (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) ≠ 0 := by
    rw [← QSeries.qPochhammerInf_self_eq_tprod hq2]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hsplit : (∏' n : ℕ, (1 - q ^ (n + 1))) =
      (∏' n : ℕ, (1 - q ^ (2 * n + 1))) * (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) := by
    have hodd : Multipliable fun n : ℕ ↦ 1 - q ^ (2 * n + 1) :=
      TauCeti.multipliable_one_sub_pow_odd hq
    have heven : Multipliable fun n : ℕ ↦ 1 - (q ^ 2) ^ (n + 1) := by
      simpa using TauCeti.multipliable_one_sub_pow_mul hq2 1
    rw [← hodd.tprod_mul heven]
    refine (hm1.hasProd.prod_fin_mul_add_nat 2).tprod_eq.symm.trans (tprod_congr fun n ↦ ?_)
    simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one]
    ring
  rw [eq_div_iff hne]
  exact hsplit.symm

/-- Special-value evaluation of $\theta_1(\pi/3 \mid \tau)$: for $\mathrm{Im}\,\tau > 0$,
$\theta_1(\pi / 3 \mid \tau) = \sqrt{3}\,\eta(3\tau)$. -/
theorem theta1_pi_div_three_eq_eta {τ : ℂ} (hτ : 0 < τ.im) :
    theta1 (Real.pi / 3) τ = (Real.sqrt 3 : ℂ) * ModularForm.eta (3 * τ) := by
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  have hmul : Multipliable fun n : ℕ ↦ 1 - qParam τ ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq 1
  have hm1 : Multipliable fun n : ℕ ↦
      1 - qParam τ ^ (n + 1) * Complex.exp (2 * Complex.I * (Real.pi / 3)) :=
    TauCeti.multipliable_one_sub_pow_mul hq _
  have hm2 : Multipliable fun n : ℕ ↦
      1 - qParam τ ^ (n + 1) * (Complex.exp (2 * Complex.I * (Real.pi / 3)))⁻¹ :=
    TauCeti.multipliable_one_sub_pow_mul hq _
  have hexp : Complex.exp (-2 * Complex.I * (Real.pi / 3)) =
      (Complex.exp (2 * Complex.I * (Real.pi / 3)))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hsplit : (∏' n : ℕ, (1 - qParam τ ^ (n + 1)) *
        (1 - qParam τ ^ (n + 1) * Complex.exp (2 * Complex.I * (Real.pi / 3))) *
        (1 - qParam τ ^ (n + 1) * Complex.exp (-2 * Complex.I * (Real.pi / 3)))) =
      (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) *
        ((∏' n : ℕ, (1 - qParam τ ^ (n + 1) * Complex.exp (2 * Complex.I * (Real.pi / 3)))) *
          (∏' n : ℕ, (1 - qParam τ ^ (n + 1) *
            (Complex.exp (2 * Complex.I * (Real.pi / 3)))⁻¹))) := by
    rw [← hm1.tprod_mul hm2, ← hmul.tprod_mul (hm1.mul hm2)]
    refine tprod_congr fun n ↦ ?_
    rw [hexp]; ring
  have hζ3 := tprod_one_sub_qParam_mul_zeta3 hq (Complex.exp (2 * Complex.I * (Real.pi / 3))) (by
    rw [show (2 * Complex.I * (Real.pi / 3 : ℂ) : ℂ) = 2 * Real.pi * Complex.I / 3 by ring]
    exact exp_two_pi_I_div_three_sq)
  have hne : (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) ≠ 0 := by
    rw [← QSeries.qPochhammerInf_self_eq_tprod hq]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  rw [theta1_eq_tprod (Real.pi / 3) hτ, sin_pi_div_three_eq, hsplit, hζ3,
    mul_div_cancel₀ _ hne, eta_three_mul hτ]
  ring

/-- Special-value evaluation of $\theta_1(2\pi/3 \mid \tau)$: for $\mathrm{Im}\,\tau > 0$,
$\theta_1(2\pi / 3 \mid \tau) = \sqrt{3}\,\eta(3\tau)$. -/
theorem theta1_two_pi_div_three_eq_eta {τ : ℂ} (hτ : 0 < τ.im) :
    theta1 (2 * Real.pi / 3) τ = (Real.sqrt 3 : ℂ) * ModularForm.eta (3 * τ) := by
  have harg : (2 * Real.pi / 3 : ℂ) = Real.pi - Real.pi / 3 := by ring
  rw [harg, show (Real.pi : ℂ) - Real.pi / 3 = -(Real.pi / 3) + Real.pi by ring,
    theta1_add_pi _ hτ, theta1_neg, neg_neg, theta1_pi_div_three_eq_eta hτ]

/-- Special-value evaluation of $\theta_2(\pi/3 \mid \tau)$: for $\mathrm{Im}\,\tau > 0$,
$\theta_2(\pi / 3 \mid \tau) = \eta(\tau)^2 \, \eta(6\tau) / (\eta(2\tau) \, \eta(3\tau))$. -/
theorem theta2_pi_div_three_eq_eta {τ : ℂ} (hτ : 0 < τ.im) :
    theta2 (Real.pi / 3) τ =
      ModularForm.eta τ ^ 2 * ModularForm.eta (6 * τ) /
        (ModularForm.eta (2 * τ) * ModularForm.eta (3 * τ)) := by
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  have hq3 : ‖qParam τ ^ 3‖ < 1 := TauCeti.norm_pow_lt_one hq (by norm_num)
  have hm1 : Multipliable fun n : ℕ ↦ 1 - qParam τ ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq 1
  have hm2 : Multipliable fun n : ℕ ↦
      1 + qParam τ ^ (n + 1) * Complex.exp (2 * Complex.I * (Real.pi / 3)) :=
    (TauCeti.multipliable_one_sub_pow_mul hq
      (-Complex.exp (2 * Complex.I * (Real.pi / 3)))).congr fun n ↦ by ring
  have hm3 : Multipliable fun n : ℕ ↦
      1 + qParam τ ^ (n + 1) * Complex.exp (-2 * Complex.I * (Real.pi / 3)) :=
    (TauCeti.multipliable_one_sub_pow_mul hq
      (-Complex.exp (-2 * Complex.I * (Real.pi / 3)))).congr fun n ↦ by ring
  have hsplit : (∏' n : ℕ, (1 - qParam τ ^ (n + 1)) *
        (1 + qParam τ ^ (n + 1) * Complex.exp (2 * Complex.I * (Real.pi / 3))) *
        (1 + qParam τ ^ (n + 1) * Complex.exp (-2 * Complex.I * (Real.pi / 3)))) =
      (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) *
        ((∏' n : ℕ, (1 + qParam τ ^ (n + 1) * Complex.exp (2 * Complex.I * (Real.pi / 3)))) *
          (∏' n : ℕ, (1 + qParam τ ^ (n + 1) * Complex.exp (-2 * Complex.I * (Real.pi / 3))))) := by
    rw [← hm2.tprod_mul hm3, ← hm1.tprod_mul (hm2.mul hm3)]
    exact tprod_congr fun n ↦ by ring
  have hexp_inv : Complex.exp (-2 * Complex.I * (Real.pi / 3)) =
      (Complex.exp (2 * Complex.I * (Real.pi / 3)))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hζ_sq : Complex.exp (2 * Complex.I * (Real.pi / 3)) ^ 2 +
      Complex.exp (2 * Complex.I * (Real.pi / 3)) + 1 = 0 := by
    rw [show (2 * Complex.I * (Real.pi / 3 : ℂ) : ℂ) = 2 * Real.pi * Complex.I / 3 by ring]
    exact exp_two_pi_I_div_three_sq
  have hζ := tprod_one_add_qParam_mul_zeta3 hq (Complex.exp (2 * Complex.I * (Real.pi / 3))) hζ_sq
  rw [← hexp_inv] at hζ
  have he1 := euler_one_add_mul_one_sub_even hq
  have he3 := euler_one_add_mul_one_sub_even hq3
  rw [show (qParam τ ^ 3) ^ 2 = qParam τ ^ 6 by ring] at he3
  have hne_add : (∏' n : ℕ, (1 + qParam τ ^ (n + 1))) ≠ 0 := by
    have hmul : (∏' n : ℕ, (1 + qParam τ ^ (n + 1))) = TauCeti.qPochhammerInf (-qParam τ)
        (qParam τ) := by
      rw [QSeries.qPochhammerInf_eq_tprod _ hq]
      exact tprod_congr fun n ↦ by rw [pow_succ]; ring
    rw [hmul]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by simpa using hq)
  have hne_eta2 : ModularForm.eta (2 * τ) ≠ 0 :=
    eta_ne_zero (by simpa using mul_pos two_pos hτ)
  have hne_eta3 : ModularForm.eta (3 * τ) ≠ 0 :=
    eta_ne_zero (by simpa using mul_pos (by norm_num : (0 : ℝ) < 3) hτ)
  rw [theta2_eq_tprod (Real.pi / 3) hτ, cos_pi_div_three_eq, hsplit, hζ,
    eq_div_iff (mul_ne_zero hne_eta2 hne_eta3)]
  rw [eta_one_mul_expr hτ, eta_two_mul_expr hτ, eta_three_mul hτ, eta_six_mul_expr hτ]
  have hpow_eq : qPow τ (1 / 8) * qPow τ (1 / 12) * qPow τ (1 / 8) =
      qPow τ (1 / 24) ^ 2 * qPow τ (1 / 4) := by
    rw [sq, ← qPow_add, ← qPow_add, ← qPow_add, ← qPow_add]; congr 1; norm_num
  have hprod_mul : ((∏' n : ℕ, (1 + (qParam τ ^ 3) ^ (n + 1))) /
        ∏' n : ℕ, (1 + qParam τ ^ (n + 1))) *
      ((∏' n : ℕ, (1 - (qParam τ ^ 2) ^ (n + 1))) * (∏' n : ℕ, (1 - (qParam τ ^ 3) ^ (n + 1)))) =
      (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) * (∏' n : ℕ, (1 - (qParam τ ^ 6) ^ (n + 1))) := by
    rw [div_mul_eq_mul_div, div_eq_iff hne_add]
    calc (∏' n : ℕ, (1 + (qParam τ ^ 3) ^ (n + 1))) *
          ((∏' n : ℕ, (1 - (qParam τ ^ 2) ^ (n + 1))) * (∏' n : ℕ, (1 - (qParam τ ^ 3) ^ (n + 1))))
        = ((∏' n : ℕ, (1 + (qParam τ ^ 3) ^ (n + 1))) *
            (∏' n : ℕ, (1 - (qParam τ ^ 3) ^ (n + 1)))) *
            (∏' n : ℕ, (1 - (qParam τ ^ 2) ^ (n + 1))) := by ring
      _ = (∏' n : ℕ, (1 - (qParam τ ^ 6) ^ (n + 1))) *
            ((∏' n : ℕ, (1 + qParam τ ^ (n + 1))) * (∏' n : ℕ, (1 - qParam τ ^ (n + 1)))) := by
          rw [he3, he1]
      _ = (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) * (∏' n : ℕ, (1 - (qParam τ ^ 6) ^ (n + 1))) *
            (∏' n : ℕ, (1 + qParam τ ^ (n + 1))) := by ring
  calc 2 * qPow τ (1 / 8) * (1 / 2) *
        ((∏' n : ℕ, (1 - qParam τ ^ (n + 1))) *
          ((∏' n : ℕ, (1 + (qParam τ ^ 3) ^ (n + 1))) / ∏' n : ℕ, (1 + qParam τ ^ (n + 1)))) *
        ((qPow τ (1 / 12) * (∏' n : ℕ, (1 - (qParam τ ^ 2) ^ (n + 1)))) *
          (qPow τ (1 / 8) * (∏' n : ℕ, (1 - (qParam τ ^ 3) ^ (n + 1)))))
      = (qPow τ (1 / 8) * qPow τ (1 / 12) * qPow τ (1 / 8)) *
          (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) *
          (((∏' n : ℕ, (1 + (qParam τ ^ 3) ^ (n + 1))) / ∏' n : ℕ, (1 + qParam τ ^ (n + 1))) *
            ((∏' n : ℕ, (1 - (qParam τ ^ 2) ^ (n + 1))) *
              (∏' n : ℕ, (1 - (qParam τ ^ 3) ^ (n + 1))))) := by ring
    _ = (qPow τ (1 / 24) ^ 2 * qPow τ (1 / 4)) * (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) *
          ((∏' n : ℕ, (1 - qParam τ ^ (n + 1))) * (∏' n : ℕ, (1 - (qParam τ ^ 6) ^ (n + 1)))) := by
        rw [hpow_eq, hprod_mul]
    _ = (qPow τ (1 / 24) * (∏' n : ℕ, (1 - qParam τ ^ (n + 1)))) ^ 2 *
          (qPow τ (1 / 4) * (∏' n : ℕ, (1 - (qParam τ ^ 6) ^ (n + 1)))) := by ring

/-- Special-value evaluation of $\theta_2(\pi/4 \mid \tau)$: for $\mathrm{Im}\,\tau > 0$,
$\theta_2(\pi / 4 \mid \tau) = \sqrt{2} \, \eta(\tau) \, \eta(4\tau) / \eta(2\tau)$. -/
theorem theta2_pi_div_four_eq_eta {τ : ℂ} (hτ : 0 < τ.im) :
    theta2 (Real.pi / 4) τ =
      (Real.sqrt 2 : ℂ) * ModularForm.eta τ * ModularForm.eta (4 * τ) /
        ModularForm.eta (2 * τ) := by
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  have hq2 : ‖qParam τ ^ 2‖ < 1 := TauCeti.norm_pow_lt_one hq two_ne_zero
  have hm1 : Multipliable fun n : ℕ ↦ 1 - qParam τ ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq 1
  have hm2 : Multipliable fun n : ℕ ↦
      1 + qParam τ ^ (n + 1) * Complex.exp (2 * Complex.I * (Real.pi / 4)) :=
    (TauCeti.multipliable_one_sub_pow_mul hq
      (-Complex.exp (2 * Complex.I * (Real.pi / 4)))).congr fun n ↦ by ring
  have hm3 : Multipliable fun n : ℕ ↦
      1 + qParam τ ^ (n + 1) * Complex.exp (-2 * Complex.I * (Real.pi / 4)) :=
    (TauCeti.multipliable_one_sub_pow_mul hq
      (-Complex.exp (-2 * Complex.I * (Real.pi / 4)))).congr fun n ↦ by ring
  have hsplit : (∏' n : ℕ, (1 - qParam τ ^ (n + 1)) *
        (1 + qParam τ ^ (n + 1) * Complex.exp (2 * Complex.I * (Real.pi / 4))) *
        (1 + qParam τ ^ (n + 1) * Complex.exp (-2 * Complex.I * (Real.pi / 4)))) =
      (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) *
        ((∏' n : ℕ, (1 + qParam τ ^ (n + 1) * Complex.exp (2 * Complex.I * (Real.pi / 4)))) *
          (∏' n : ℕ, (1 + qParam τ ^ (n + 1) * Complex.exp (-2 * Complex.I * (Real.pi / 4))))) := by
    rw [← hm2.tprod_mul hm3, ← hm1.tprod_mul (hm2.mul hm3)]
    exact tprod_congr fun n ↦ by ring
  have hi1 : Complex.exp (2 * Complex.I * (Real.pi / 4)) = Complex.I := by
    rw [show (2 * Complex.I * (Real.pi / 4 : ℂ) : ℂ) = Real.pi / 2 * Complex.I by ring]
    exact Complex.exp_pi_div_two_mul_I
  have hi2 : Complex.exp (-2 * Complex.I * (Real.pi / 4)) = -Complex.I := by
    rw [show (-2 * Complex.I * (Real.pi / 4 : ℂ) : ℂ) = -(Real.pi / 2 * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have he2 := euler_one_add_mul_one_sub_even hq2
  rw [show (qParam τ ^ 2) ^ 2 = qParam τ ^ 4 by ring] at he2
  have hne_eta2 : ModularForm.eta (2 * τ) ≠ 0 :=
    eta_ne_zero (by simpa using mul_pos two_pos hτ)
  rw [theta2_eq_tprod (Real.pi / 4) hτ, cos_pi_div_four_eq, hsplit, hi1, hi2,
    prod_one_add_qPow_I hq]
  rw [eq_div_iff hne_eta2, eta_one_mul_expr hτ, eta_two_mul_expr hτ, eta_four_mul hτ]
  have hqpow : qPow τ (1 / 8) * qPow τ (1 / 12) = qPow τ (1 / 24) * qPow τ (1 / 6) := by
    rw [← qPow_add, ← qPow_add]; congr 1; norm_num
  calc 2 * qPow τ (1 / 8) * ((Real.sqrt 2 : ℂ) / 2) *
        ((∏' n : ℕ, (1 - qParam τ ^ (n + 1))) * (∏' n : ℕ, (1 + (qParam τ ^ 2) ^ (n + 1)))) *
        (qPow τ (1 / 12) * (∏' n : ℕ, (1 - (qParam τ ^ 2) ^ (n + 1))))
      = (Real.sqrt 2 : ℂ) * (qPow τ (1 / 8) * qPow τ (1 / 12)) *
          (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) *
          ((∏' n : ℕ, (1 + (qParam τ ^ 2) ^ (n + 1))) *
            (∏' n : ℕ, (1 - (qParam τ ^ 2) ^ (n + 1)))) := by ring
    _ = (Real.sqrt 2 : ℂ) * (qPow τ (1 / 24) * qPow τ (1 / 6)) *
          (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) *
          (∏' n : ℕ, (1 - (qParam τ ^ 4) ^ (n + 1))) := by rw [hqpow, he2]
    _ = (Real.sqrt 2 : ℂ) * (qPow τ (1 / 24) * (∏' n : ℕ, (1 - qParam τ ^ (n + 1)))) *
          (qPow τ (1 / 6) * (∏' n : ℕ, (1 - (qParam τ ^ 4) ^ (n + 1)))) := by ring

/-- Special-value evaluation of $\theta_4(\pi/4 \mid \tau)$: for $\mathrm{Im}\,\tau > 0$,
$\theta_4(\pi / 4 \mid \tau) = \eta(2\tau)^2 / \eta(4\tau)$. -/
theorem theta4_pi_div_four_eq_eta {τ : ℂ} (hτ : 0 < τ.im) :
    theta4 (Real.pi / 4) τ = ModularForm.eta (2 * τ) ^ 2 / ModularForm.eta (4 * τ) := by
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  set s : ℂ := Complex.exp (Real.pi * Complex.I * τ)
  have hs_eq : s = qPow τ ((1 / 2 : ℝ) : ℂ) := by
    dsimp only [s]; rw [qPow_def]; congr 1; push_cast; ring
  have hs : ‖s‖ < 1 := hs_eq ▸ norm_qPow_ofReal_lt_one hτ (by norm_num)
  have hs2 : s ^ 2 = qParam τ := by
    dsimp only [s]; rw [qParam_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hpow : ∀ n : ℕ, qPow τ ((n : ℂ) + 1 / 2) = s ^ (2 * n + 1) := by
    intro n; dsimp only [s]; rw [qPow_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hs0 : s ≠ 0 := Complex.exp_ne_zero _
  have hm1 : Multipliable fun n : ℕ ↦ 1 - qParam τ ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq 1
  have hm2 : Multipliable fun n : ℕ ↦
      1 - s ^ (2 * n + 1) * Complex.exp (2 * Complex.I * (Real.pi / 4)) := by
    have h := TauCeti.multipliable_one_sub_pow_mul hq
      (s⁻¹ * Complex.exp (2 * Complex.I * (Real.pi / 4)))
    exact h.congr fun n ↦ by
      rw [← hs2, ← pow_mul, show 2 * (n + 1) = (2 * n + 1) + 1 by ring, pow_succ, mul_assoc,
        ← mul_assoc s s⁻¹, mul_inv_cancel₀ hs0, one_mul]
  have hm3 : Multipliable fun n : ℕ ↦
      1 - s ^ (2 * n + 1) * Complex.exp (-2 * Complex.I * (Real.pi / 4)) := by
    have h := TauCeti.multipliable_one_sub_pow_mul hq
      (s⁻¹ * Complex.exp (-2 * Complex.I * (Real.pi / 4)))
    exact h.congr fun n ↦ by
      rw [← hs2, ← pow_mul, show 2 * (n + 1) = (2 * n + 1) + 1 by ring, pow_succ, mul_assoc,
        ← mul_assoc s s⁻¹, mul_inv_cancel₀ hs0, one_mul]
  have hsplit : (∏' n : ℕ, (1 - qParam τ ^ (n + 1)) *
        (1 - s ^ (2 * n + 1) * Complex.exp (2 * Complex.I * (Real.pi / 4))) *
        (1 - s ^ (2 * n + 1) * Complex.exp (-2 * Complex.I * (Real.pi / 4)))) =
      (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) *
        ((∏' n : ℕ, (1 - s ^ (2 * n + 1) * Complex.exp (2 * Complex.I * (Real.pi / 4)))) *
          (∏' n : ℕ, (1 - s ^ (2 * n + 1) * Complex.exp (-2 * Complex.I * (Real.pi / 4))))) := by
    rw [← hm2.tprod_mul hm3, ← hm1.tprod_mul (hm2.mul hm3)]
    exact tprod_congr fun n ↦ by ring
  have hi1 : Complex.exp (2 * Complex.I * (Real.pi / 4)) = Complex.I := by
    rw [show (2 * Complex.I * (Real.pi / 4 : ℂ) : ℂ) = Real.pi / 2 * Complex.I by ring]
    exact Complex.exp_pi_div_two_mul_I
  have hi2 : Complex.exp (-2 * Complex.I * (Real.pi / 4)) = -Complex.I := by
    rw [show (-2 * Complex.I * (Real.pi / 4 : ℂ) : ℂ) = -(Real.pi / 2 * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have hodd := tprod_one_add_odd_eq_euler_ratio hq
  have hne1 : (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) ≠ 0 := by
    rw [← QSeries.qPochhammerInf_self_eq_tprod hq]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hq4 : ‖qParam τ ^ 4‖ < 1 := TauCeti.norm_pow_lt_one hq (by norm_num)
  have hne4 : (∏' n : ℕ, (1 - (qParam τ ^ 4) ^ (n + 1))) ≠ 0 := by
    rw [← QSeries.qPochhammerInf_self_eq_tprod hq4]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 hq4
  have hne_eta4 : ModularForm.eta (4 * τ) ≠ 0 :=
    eta_ne_zero (by simpa using mul_pos (by norm_num : (0 : ℝ) < 4) hτ)
  rw [theta4_eq_tprod (Real.pi / 4) hτ]
  simp_rw [hpow]
  rw [hsplit, hi1, hi2, prod_one_sub_qPow_half_I hs, hs2, hodd,
    eq_div_iff hne_eta4, eta_two_mul_expr hτ, eta_four_mul hτ]
  have hqpow : qPow τ (1 / 6) = qPow τ (1 / 12) ^ 2 := by
    rw [sq, ← qPow_add]; congr 1; norm_num
  rw [hqpow]
  field_simp [hne1, hne4]

/-- Special-value evaluation of $\theta_4(\pi/4 \mid 2\tau)$: for $\mathrm{Im}\,\tau > 0$,
$\theta_4(\pi / 4 \mid 2\tau) = \eta(4\tau)^2 / \eta(8\tau)$. -/
theorem theta4_pi_div_four_two_mul_eq_eta {τ : ℂ} (hτ : 0 < τ.im) :
    theta4 (Real.pi / 4) (2 * τ) =
      ModularForm.eta (4 * τ) ^ 2 / ModularForm.eta (8 * τ) := by
  have h2τ : 0 < (2 * τ).im := by simpa using mul_pos two_pos hτ
  simpa [show 2 * (2 * τ) = 4 * τ by ring, show 4 * (2 * τ) = 8 * τ by ring] using
    theta4_pi_div_four_eq_eta h2τ

/-- Special-value evaluation of $\theta_4(\pi/3 \mid 2\tau)$: for $\mathrm{Im}\,\tau > 0$,
$\theta_4(\pi / 3 \mid 2\tau) = \eta(2\tau)^2 \, \eta(3\tau) / (\eta(\tau) \, \eta(6\tau))$. -/
theorem theta4_pi_div_three_two_mul_eq_eta {τ : ℂ} (hτ : 0 < τ.im) :
    theta4 (Real.pi / 3) (2 * τ) =
      ModularForm.eta (2 * τ) ^ 2 * ModularForm.eta (3 * τ) /
        (ModularForm.eta τ * ModularForm.eta (6 * τ)) := by
  have h2τ : 0 < (2 * τ).im := by simpa using mul_pos two_pos hτ
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  have hq0 : qParam τ ≠ 0 := qParam_ne_zero τ
  have hq2 : ‖qParam τ ^ 2‖ < 1 := TauCeti.norm_pow_lt_one hq two_ne_zero
  have hq3 : ‖qParam τ ^ 3‖ < 1 := TauCeti.norm_pow_lt_one hq (by norm_num)
  have hq_eq : qParam (2 * τ) = qParam τ ^ 2 := by
    rw [show (2 : ℂ) * τ = ((2 : ℕ) : ℂ) * τ by norm_num, qParam_mul_nat]
  have hpow : ∀ n : ℕ, qPow (2 * τ) ((n : ℂ) + 1 / 2) = qParam τ ^ (2 * n + 1) := by
    intro n
    rw [qPow_two_mul, show 2 * ((n : ℂ) + 1 / 2) = ((2 * n + 1 : ℕ) : ℂ) by push_cast; ring,
      qPow_natCast]
  have hm1 : Multipliable fun n : ℕ ↦ 1 - (qParam τ ^ 2) ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq2 1
  set ζ : ℂ := Complex.exp (2 * Complex.I * (Real.pi / 3))
  have hζ : ζ ^ 2 + ζ + 1 = 0 := by
    dsimp only [ζ]
    rw [show (2 * Complex.I * (Real.pi / 3 : ℂ) : ℂ) = 2 * Real.pi * Complex.I / 3 by ring]
    exact exp_two_pi_I_div_three_sq
  have hinv : Complex.exp (-2 * Complex.I * (Real.pi / 3)) = ζ⁻¹ := by
    dsimp only [ζ]; rw [← Complex.exp_neg]; congr 1; ring
  have hm2 : Multipliable fun n : ℕ ↦ 1 - qParam τ ^ (2 * n + 1) * ζ := by
    have h := TauCeti.multipliable_one_sub_pow_mul hq2 ((qParam τ)⁻¹ * ζ)
    exact h.congr fun n ↦ by
      rw [← pow_mul, show 2 * (n + 1) = (2 * n + 1) + 1 by ring, pow_succ, mul_assoc,
        ← mul_assoc (qParam τ) (qParam τ)⁻¹ ζ, mul_inv_cancel₀ hq0, one_mul]
  have hm3 : Multipliable fun n : ℕ ↦ 1 - qParam τ ^ (2 * n + 1) * ζ⁻¹ := by
    have h := TauCeti.multipliable_one_sub_pow_mul hq2 ((qParam τ)⁻¹ * ζ⁻¹)
    exact h.congr fun n ↦ by
      rw [← pow_mul, show 2 * (n + 1) = (2 * n + 1) + 1 by ring, pow_succ, mul_assoc,
        ← mul_assoc (qParam τ) (qParam τ)⁻¹ ζ⁻¹, mul_inv_cancel₀ hq0, one_mul]
  have hsplit : (∏' n : ℕ, (1 - (qParam τ ^ 2) ^ (n + 1)) *
        (1 - qParam τ ^ (2 * n + 1) * ζ) *
        (1 - qParam τ ^ (2 * n + 1) * Complex.exp (-2 * Complex.I * (Real.pi / 3)))) =
      (∏' n : ℕ, (1 - (qParam τ ^ 2) ^ (n + 1))) *
        ((∏' n : ℕ, (1 - qParam τ ^ (2 * n + 1) * ζ)) *
          (∏' n : ℕ, (1 - qParam τ ^ (2 * n + 1) * ζ⁻¹))) := by
    rw [← hm2.tprod_mul hm3, ← hm1.tprod_mul (hm2.mul hm3)]
    exact tprod_congr fun n ↦ by rw [hinv]; ring
  have hζ_inv : ζ⁻¹ = -1 - ζ := inv_eq_of_mul_eq_one_right (by linear_combination -hζ)
  have hm_odd : Multipliable fun n : ℕ ↦ 1 - qParam τ ^ (2 * n + 1) :=
    TauCeti.multipliable_one_sub_pow_odd hq
  have hne_odd : (∏' n : ℕ, (1 - qParam τ ^ (2 * n + 1))) ≠ 0 :=
    TauCeti.tprod_one_sub_pow_odd_ne_zero hq
  have hcube_odd :
      (∏' n : ℕ, (1 - qParam τ ^ (2 * n + 1) * ζ)) *
        (∏' n : ℕ, (1 - qParam τ ^ (2 * n + 1) * ζ⁻¹)) =
      (∏' n : ℕ, (1 - (qParam τ ^ 3) ^ (2 * n + 1))) /
        ∏' n : ℕ, (1 - qParam τ ^ (2 * n + 1)) := by
    rw [eq_div_iff hne_odd, mul_assoc, ← hm3.tprod_mul hm_odd,
      ← hm2.tprod_mul (hm3.mul hm_odd)]
    refine tprod_congr fun n ↦ ?_
    rw [hζ_inv]
    linear_combination (-(1 - qParam τ ^ (2 * n + 1)) * (qParam τ ^ (2 * n + 1)) ^ 2) * hζ
  have hr1 := tprod_one_sub_odd_eq_euler_ratio hq
  have hr3 := tprod_one_sub_odd_eq_euler_ratio hq3
  rw [show (qParam τ ^ 3) ^ 2 = qParam τ ^ 6 by ring] at hr3
  have hne1 : (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) ≠ 0 := by
    rw [← QSeries.qPochhammerInf_self_eq_tprod hq]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hne2 : (∏' n : ℕ, (1 - (qParam τ ^ 2) ^ (n + 1))) ≠ 0 := by
    rw [← QSeries.qPochhammerInf_self_eq_tprod hq2]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hq6 : ‖qParam τ ^ 6‖ < 1 := TauCeti.norm_pow_lt_one hq (by norm_num)
  have hne6 : (∏' n : ℕ, (1 - (qParam τ ^ 6) ^ (n + 1))) ≠ 0 := by
    rw [← QSeries.qPochhammerInf_self_eq_tprod hq6]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq6 hq6
  have hne_eta1 : ModularForm.eta τ ≠ 0 := eta_ne_zero hτ
  have hne_eta6 : ModularForm.eta (6 * τ) ≠ 0 :=
    eta_ne_zero (by simpa using mul_pos (by norm_num : (0 : ℝ) < 6) hτ)
  rw [theta4_eq_tprod (Real.pi / 3) h2τ, hq_eq]
  simp_rw [hpow]
  rw [hsplit, hcube_odd, hr1, hr3, eq_div_iff (mul_ne_zero hne_eta1 hne_eta6),
    eta_one_mul_expr hτ, eta_two_mul_expr hτ, eta_three_mul hτ, eta_six_mul_expr hτ]
  have hqpow : qPow τ (1 / 24) * qPow τ (1 / 4) = qPow τ (1 / 12) ^ 2 * qPow τ (1 / 8) := by
    rw [sq, ← qPow_add, ← qPow_add, ← qPow_add]; congr 1; norm_num
  field_simp [hne1, hne2, hne6]
  calc (∏' n : ℕ, (1 - (qParam τ ^ 3) ^ (n + 1))) * qPow τ (1 / 24) * qPow τ (1 / 4)
      = (∏' n : ℕ, (1 - (qParam τ ^ 3) ^ (n + 1))) * (qPow τ (1 / 24) * qPow τ (1 / 4)) := by
        ring
    _ = (∏' n : ℕ, (1 - (qParam τ ^ 3) ^ (n + 1))) *
          (qPow τ (1 / 12) ^ 2 * qPow τ (1 / 8)) := by rw [hqpow]
    _ = (∏' n : ℕ, (1 - (qParam τ ^ 3) ^ (n + 1))) * qPow τ (1 / 12) ^ 2 * qPow τ (1 / 8) := by
        ring

private lemma sin_pi_div_five_mul_sin_two_pi_div_five :
    Complex.sin (Real.pi / 5) * Complex.sin (2 * Real.pi / 5) = (Real.sqrt 5 : ℂ) / 4 := by
  have h5 : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  have h25 : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    rw [show (2 * Real.pi / 5 : ℝ) = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, h5]
    have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linear_combination (1 / 8 : ℝ) * hs
  have hs1 : Real.sin (Real.pi / 5) ^ 2 = (5 - Real.sqrt 5) / 8 := by
    have h := Real.sin_sq_add_cos_sq (Real.pi / 5)
    rw [h5] at h
    have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linear_combination h - (1 / 16 : ℝ) * hs
  have hs2 : Real.sin (2 * Real.pi / 5) ^ 2 = (5 + Real.sqrt 5) / 8 := by
    have h := Real.sin_sq_add_cos_sq (2 * Real.pi / 5)
    rw [h25] at h
    have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linear_combination h - (1 / 16 : ℝ) * hs
  have hpos1 : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hpos2 : 0 < Real.sin (2 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hprod_sq : (Real.sin (Real.pi / 5) * Real.sin (2 * Real.pi / 5)) ^ 2 =
      (Real.sqrt 5 / 4) ^ 2 := by
    rw [mul_pow, hs1, hs2, div_pow]
    have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    calc ((5 - Real.sqrt 5) / 8) * ((5 + Real.sqrt 5) / 8)
        = (25 - Real.sqrt 5 ^ 2) / 64 := by ring
      _ = (25 - 5) / 64 := by rw [hs]
      _ = Real.sqrt 5 ^ 2 / 4 ^ 2 := by rw [hs]; norm_num
  have hreal : Real.sin (Real.pi / 5) * Real.sin (2 * Real.pi / 5) = Real.sqrt 5 / 4 := by
    nlinarith [mul_pos hpos1 hpos2, Real.sqrt_nonneg 5]
  have hs1c : Complex.sin (Real.pi / 5) = (Real.sin (Real.pi / 5) : ℂ) := by
    rw [← Complex.ofReal_ofNat 5, ← Complex.ofReal_div, ← Complex.ofReal_sin]
  have hs2c : Complex.sin (2 * Real.pi / 5) = (Real.sin (2 * Real.pi / 5) : ℂ) := by
    rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_ofNat 5, ← Complex.ofReal_mul,
      ← Complex.ofReal_div, ← Complex.ofReal_sin]
  rw [hs1c, hs2c, ← Complex.ofReal_mul, hreal]
  push_cast; rfl

private lemma fifth_root_cyclotomic_prod (x : ℂ) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
    (1 - x) * (1 - x * ζ) * (1 - x * ζ⁻¹) * (1 - x * ζ ^ 2) * (1 - x * (ζ ^ 2)⁻¹) =
      1 - x ^ 5 := by
  intro ζ
  have hζ5 : ζ ^ 5 = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    simp [mul_div_cancel₀ _ (by norm_num : (5 : ℂ) ≠ 0), Complex.exp_two_pi_mul_I]
  have hζ1 : ζ ≠ 1 := by
    dsimp only [ζ]
    rw [show (2 * Real.pi * Complex.I / 5 : ℂ) = ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, Complex.one_re] at hre
    have hcos : Real.cos (2 * Real.pi / 5) = 1 := by linarith
    have hcos' : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
      rw [show (2 * Real.pi / 5 : ℝ) = 2 * (Real.pi / 5) by ring, Real.cos_two_mul,
        Real.cos_pi_div_five]
      have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      linear_combination (1 / 8 : ℝ) * hs
    have hlt : Real.sqrt 5 < 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
    linarith
  have hcyc : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
    have hfac : (ζ - 1) * (ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) = 0 := by
      linear_combination hζ5
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hζ1)
  have hinv1 : ζ⁻¹ = ζ ^ 4 := inv_eq_of_mul_eq_one_right (by linear_combination hζ5)
  have hinv2 : (ζ ^ 2)⁻¹ = ζ ^ 3 := inv_eq_of_mul_eq_one_right (by linear_combination hζ5)
  rw [hinv1, hinv2]
  have he1 : ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = -1 := by linear_combination hcyc
  have he2 : ζ * ζ ^ 2 + ζ * ζ ^ 3 + ζ * ζ ^ 4 + ζ ^ 2 * ζ ^ 3 + ζ ^ 2 * ζ ^ 4 + ζ ^ 3 * ζ ^ 4 =
      1 := by
    have h1 : ζ ^ 5 = 1 := hζ5
    have h2 : ζ ^ 6 = ζ := by rw [show (6 : ℕ) = 5 + 1 by rfl, pow_add, h1, one_mul, pow_one]
    have h3 : ζ ^ 7 = ζ ^ 2 := by rw [show (7 : ℕ) = 5 + 2 by rfl, pow_add, h1, one_mul]
    calc ζ * ζ ^ 2 + ζ * ζ ^ 3 + ζ * ζ ^ 4 + ζ ^ 2 * ζ ^ 3 + ζ ^ 2 * ζ ^ 4 + ζ ^ 3 * ζ ^ 4
        = ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 5 + ζ ^ 6 + ζ ^ 7 := by ring
      _ = ζ ^ 3 + ζ ^ 4 + 1 + 1 + ζ + ζ ^ 2 := by rw [h1, h2, h3]
      _ = (ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) + 1 := by ring
      _ = 1 := by rw [hcyc, zero_add]
  have he3 : ζ * ζ ^ 2 * ζ ^ 3 + ζ * ζ ^ 2 * ζ ^ 4 + ζ * ζ ^ 3 * ζ ^ 4 +
      ζ ^ 2 * ζ ^ 3 * ζ ^ 4 = -1 := by
    have h1 : ζ ^ 5 = 1 := hζ5
    have h2 : ζ ^ 6 = ζ := by rw [show (6 : ℕ) = 5 + 1 by rfl, pow_add, h1, one_mul, pow_one]
    have h3 : ζ ^ 7 = ζ ^ 2 := by rw [show (7 : ℕ) = 5 + 2 by rfl, pow_add, h1, one_mul]
    have h4 : ζ ^ 8 = ζ ^ 3 := by rw [show (8 : ℕ) = 5 + 3 by rfl, pow_add, h1, one_mul]
    have h9 : ζ ^ 9 = ζ ^ 4 := by rw [show (9 : ℕ) = 5 + 4 by rfl, pow_add, h1, one_mul]
    calc ζ * ζ ^ 2 * ζ ^ 3 + ζ * ζ ^ 2 * ζ ^ 4 + ζ * ζ ^ 3 * ζ ^ 4 + ζ ^ 2 * ζ ^ 3 * ζ ^ 4
        = ζ ^ 6 + ζ ^ 7 + ζ ^ 8 + ζ ^ 9 := by ring
      _ = ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 := by rw [h2, h3, h4, h9]
      _ = -1 := he1
  have hζ10 : ζ ^ 10 = 1 := by rw [show (10 : ℕ) = 5 * 2 by rfl, pow_mul, hζ5, one_pow]
  have hprod_rem : (1 - x * ζ) * (1 - x * ζ ^ 4) * (1 - x * ζ ^ 2) * (1 - x * ζ ^ 3) =
      1 + x + x ^ 2 + x ^ 3 + x ^ 4 := by
    have hLHS : (1 - x * ζ) * (1 - x * ζ ^ 4) * (1 - x * ζ ^ 2) * (1 - x * ζ ^ 3) =
        1 - x * (ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) +
          x ^ 2 * (ζ * ζ ^ 2 + ζ * ζ ^ 3 + ζ * ζ ^ 4 +
            ζ ^ 2 * ζ ^ 3 + ζ ^ 2 * ζ ^ 4 + ζ ^ 3 * ζ ^ 4) -
          x ^ 3 * (ζ * ζ ^ 2 * ζ ^ 3 + ζ * ζ ^ 2 * ζ ^ 4 + ζ * ζ ^ 3 * ζ ^ 4 +
            ζ ^ 2 * ζ ^ 3 * ζ ^ 4) + x ^ 4 * ζ ^ 10 := by ring
    rw [hLHS, he1, he2, he3, hζ10]
    ring
  calc (1 - x) * (1 - x * ζ) * (1 - x * ζ ^ 4) * (1 - x * ζ ^ 2) * (1 - x * ζ ^ 3)
      = (1 - x) * ((1 - x * ζ) * (1 - x * ζ ^ 4) * (1 - x * ζ ^ 2) * (1 - x * ζ ^ 3)) := by ring
    _ = (1 - x) * (1 + x + x ^ 2 + x ^ 3 + x ^ 4) := by rw [hprod_rem]
    _ = 1 - x ^ 5 := by ring

/-- Special-value product evaluation at $\pi/5$ and $2\pi/5$: for $\mathrm{Im}\,\tau > 0$,
$\theta_1(\pi / 5 \mid \tau)\,\theta_1(2\pi / 5 \mid \tau) = \sqrt{5}\,\eta(\tau)\,\eta(5\tau)$. -/
theorem theta1_pi_div_five_mul_two_pi_div_five {τ : ℂ} (hτ : 0 < τ.im) :
    theta1 (Real.pi / 5) τ * theta1 (2 * Real.pi / 5) τ =
      (Real.sqrt 5 : ℂ) * ModularForm.eta τ * ModularForm.eta (5 * τ) := by
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  have hm1 : Multipliable fun n : ℕ ↦ 1 - qParam τ ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq 1
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
  have hζ1 : Complex.exp (2 * Complex.I * (Real.pi / 5)) = ζ := by
    dsimp only [ζ]; congr 1; ring
  have hζ1i : Complex.exp (-2 * Complex.I * (Real.pi / 5)) = ζ⁻¹ := by
    dsimp only [ζ]; rw [← Complex.exp_neg]; congr 1; ring
  have hζ2 : Complex.exp (2 * Complex.I * (2 * Real.pi / 5)) = ζ ^ 2 := by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hζ2i : Complex.exp (-2 * Complex.I * (2 * Real.pi / 5)) = (ζ ^ 2)⁻¹ := by
    rw [← hζ2]
    rw [show (-2 * Complex.I * (2 * Real.pi / 5 : ℂ) : ℂ) =
      -(2 * Complex.I * (2 * Real.pi / 5)) by ring]
    exact Complex.exp_neg _
  have hsplit1 : (∏' n : ℕ, (1 - qParam τ ^ (n + 1)) *
        (1 - qParam τ ^ (n + 1) * ζ) * (1 - qParam τ ^ (n + 1) * ζ⁻¹)) =
      (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) *
        ((∏' n : ℕ, (1 - qParam τ ^ (n + 1) * ζ)) *
          (∏' n : ℕ, (1 - qParam τ ^ (n + 1) * ζ⁻¹))) := by
    have hm_a := TauCeti.multipliable_one_sub_pow_mul hq ζ
    have hm_b := TauCeti.multipliable_one_sub_pow_mul hq ζ⁻¹
    rw [← hm_a.tprod_mul hm_b, ← hm1.tprod_mul (hm_a.mul hm_b)]
    exact tprod_congr fun n ↦ by ring
  have hsplit2 : (∏' n : ℕ, (1 - qParam τ ^ (n + 1)) *
        (1 - qParam τ ^ (n + 1) * ζ ^ 2) * (1 - qParam τ ^ (n + 1) * (ζ ^ 2)⁻¹)) =
      (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) *
        ((∏' n : ℕ, (1 - qParam τ ^ (n + 1) * ζ ^ 2)) *
          (∏' n : ℕ, (1 - qParam τ ^ (n + 1) * (ζ ^ 2)⁻¹))) := by
    have hm_a := TauCeti.multipliable_one_sub_pow_mul hq (ζ ^ 2)
    have hm_b := TauCeti.multipliable_one_sub_pow_mul hq (ζ ^ 2)⁻¹
    rw [← hm_a.tprod_mul hm_b, ← hm1.tprod_mul (hm_a.mul hm_b)]
    exact tprod_congr fun n ↦ by ring
  have hm_a1 := TauCeti.multipliable_one_sub_pow_mul hq ζ
  have hm_b1 := TauCeti.multipliable_one_sub_pow_mul hq ζ⁻¹
  have hm_a2 := TauCeti.multipliable_one_sub_pow_mul hq (ζ ^ 2)
  have hm_b2 := TauCeti.multipliable_one_sub_pow_mul hq (ζ ^ 2)⁻¹
  have h5_prod : (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) *
        ((∏' n : ℕ, (1 - qParam τ ^ (n + 1) * ζ)) *
          (∏' n : ℕ, (1 - qParam τ ^ (n + 1) * ζ⁻¹))) *
        ((∏' n : ℕ, (1 - qParam τ ^ (n + 1) * ζ ^ 2)) *
          (∏' n : ℕ, (1 - qParam τ ^ (n + 1) * (ζ ^ 2)⁻¹))) =
      ∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1)) := by
    rw [mul_assoc (∏' n : ℕ, (1 - qParam τ ^ (n + 1))),
      ← hm_a1.tprod_mul hm_b1, ← hm_a2.tprod_mul hm_b2,
      ← (hm_a1.mul hm_b1).tprod_mul (hm_a2.mul hm_b2),
      ← hm1.tprod_mul ((hm_a1.mul hm_b1).mul (hm_a2.mul hm_b2))]
    refine tprod_congr fun n ↦ ?_
    have h := fifth_root_cyclotomic_prod (qParam τ ^ (n + 1))
    dsimp only at h
    have hp : (qParam τ ^ (n + 1)) ^ 5 = (qParam τ ^ 5) ^ (n + 1) := by
      rw [← pow_mul, mul_comm, pow_mul]
    rw [← hp, ← h]
    ring
  rw [theta1_eq_tprod (Real.pi / 5) hτ, theta1_eq_tprod (2 * Real.pi / 5) hτ,
    hζ1, hζ1i, hζ2, hζ2i, hsplit1, hsplit2, eta_one_mul_expr hτ, eta_five_mul hτ]
  have hqpow : qPow τ (1 / 8) * qPow τ (1 / 8) = qPow τ (1 / 24) * qPow τ (5 / 24) := by
    rw [← qPow_add, ← qPow_add]; congr 1; norm_num
  calc (2 * qPow τ (1 / 8) * Complex.sin (Real.pi / 5) *
          ((∏' n : ℕ, (1 - qParam τ ^ (n + 1))) *
            ((∏' n : ℕ, (1 - qParam τ ^ (n + 1) * ζ)) *
              (∏' n : ℕ, (1 - qParam τ ^ (n + 1) * ζ⁻¹))))) *
        (2 * qPow τ (1 / 8) * Complex.sin (2 * Real.pi / 5) *
          ((∏' n : ℕ, (1 - qParam τ ^ (n + 1))) *
            ((∏' n : ℕ, (1 - qParam τ ^ (n + 1) * ζ ^ 2)) *
              (∏' n : ℕ, (1 - qParam τ ^ (n + 1) * (ζ ^ 2)⁻¹)))))
      = 4 * (Complex.sin (Real.pi / 5) * Complex.sin (2 * Real.pi / 5)) *
          (qPow τ (1 / 8) * qPow τ (1 / 8)) * (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) *
          ((∏' n : ℕ, (1 - qParam τ ^ (n + 1))) *
            ((∏' n : ℕ, (1 - qParam τ ^ (n + 1) * ζ)) *
              (∏' n : ℕ, (1 - qParam τ ^ (n + 1) * ζ⁻¹))) *
            ((∏' n : ℕ, (1 - qParam τ ^ (n + 1) * ζ ^ 2)) *
              (∏' n : ℕ, (1 - qParam τ ^ (n + 1) * (ζ ^ 2)⁻¹)))) := by ring
    _ = 4 * ((Real.sqrt 5 : ℂ) / 4) * (qPow τ (1 / 24) * qPow τ (5 / 24)) *
          (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) * (∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1))) := by
        rw [sin_pi_div_five_mul_sin_two_pi_div_five, hqpow, h5_prod]
    _ = (Real.sqrt 5 : ℂ) * (qPow τ (1 / 24) * (∏' n : ℕ, (1 - qParam τ ^ (n + 1)))) *
          (qPow τ (5 / 24) * (∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1)))) := by ring

private lemma tprod_one_sub_qParam_five_mul_shift {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (1 - q) * (∏' n : ℕ, (1 - (q ^ 5) ^ (n + 1) * q)) =
      ∏' n : ℕ, (1 - (q ^ 5) ^ (n + 1) * (q ^ 4)⁻¹) := by
  have hq5 : ‖q ^ 5‖ < 1 := TauCeti.norm_pow_lt_one hq (by norm_num)
  have hq_step : q ^ 5 * (q ^ 4)⁻¹ = q := by
    rw [show q ^ 5 = q * q ^ 4 by ring, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 4 hq0), mul_one]
  have h := (TauCeti.tprod_one_sub_pow_mul_eq hq5 (q ^ 4)⁻¹).symm
  rw [show (∏' n : ℕ, (1 - (q ^ 5) ^ (n + 1) * q)) =
      ∏' n : ℕ, (1 - (q ^ 5) ^ (n + 1) * (q ^ 5 * (q ^ 4)⁻¹)) from
      tprod_congr fun _ ↦ by rw [hq_step],
    show 1 - q = 1 - q ^ 5 * (q ^ 4)⁻¹ by rw [hq_step]]
  exact h

private lemma tprod_one_sub_qParam_five_mul_shift2 {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (1 - q ^ 2) * (∏' n : ℕ, (1 - (q ^ 5) ^ (n + 1) * q ^ 2)) =
      ∏' n : ℕ, (1 - (q ^ 5) ^ (n + 1) * (q ^ 3)⁻¹) := by
  have hq5 : ‖q ^ 5‖ < 1 := TauCeti.norm_pow_lt_one hq (by norm_num)
  have hq_step : q ^ 5 * (q ^ 3)⁻¹ = q ^ 2 := by
    rw [show q ^ 5 = q ^ 2 * q ^ 3 by ring, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hq0), mul_one]
  have h := (TauCeti.tprod_one_sub_pow_mul_eq hq5 (q ^ 3)⁻¹).symm
  rw [show (∏' n : ℕ, (1 - (q ^ 5) ^ (n + 1) * q ^ 2)) =
      ∏' n : ℕ, (1 - (q ^ 5) ^ (n + 1) * (q ^ 5 * (q ^ 3)⁻¹)) from
      tprod_congr fun _ ↦ by rw [hq_step],
    show 1 - q ^ 2 = 1 - q ^ 5 * (q ^ 3)⁻¹ by rw [hq_step]]
  exact h

private lemma tprod_one_sub_mod5_split {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∏' n : ℕ, (1 - q ^ (n + 1))) =
      (∏' n : ℕ, (1 - (q ^ 5) ^ (n + 1) * (q ^ 4)⁻¹)) *
        (∏' n : ℕ, (1 - (q ^ 5) ^ (n + 1) * (q ^ 3)⁻¹)) *
        (∏' n : ℕ, (1 - (q ^ 5) ^ (n + 1) * (q ^ 2)⁻¹)) *
        (∏' n : ℕ, (1 - (q ^ 5) ^ (n + 1) * q⁻¹)) *
        (∏' n : ℕ, (1 - (q ^ 5) ^ (n + 1))) := by
  have hq5 : ‖q ^ 5‖ < 1 := TauCeti.norm_pow_lt_one hq (by norm_num)
  have hm : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq 1
  have hm1 := TauCeti.multipliable_one_sub_pow_mul hq5 (q ^ 4)⁻¹
  have hm2 := TauCeti.multipliable_one_sub_pow_mul hq5 (q ^ 3)⁻¹
  have hm3 := TauCeti.multipliable_one_sub_pow_mul hq5 (q ^ 2)⁻¹
  have hm4 := TauCeti.multipliable_one_sub_pow_mul hq5 q⁻¹
  have hm5 : Multipliable fun n : ℕ ↦ 1 - (q ^ 5) ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq5 1
  rw [← hm1.tprod_mul hm2, ← (hm1.mul hm2).tprod_mul hm3,
    ← ((hm1.mul hm2).mul hm3).tprod_mul hm4,
    ← (((hm1.mul hm2).mul hm3).mul hm4).tprod_mul hm5]
  have hfin := ((Nat.divModEquiv 5).symm.hasProd_iff.mpr hm.hasProd)
  have hgrp : HasProd (fun n : ℕ ↦ ∏ m : Fin 5, (1 - q ^ ((n * 5 + m.1) + 1)))
      (∏' n : ℕ, (1 - q ^ (n + 1))) := by
    simpa only [Function.comp_def, Nat.divModEquiv_symm_apply] using hfin.prod_fiberwise_of_fintype
  refine hgrp.tprod_eq.symm.trans (tprod_congr fun n ↦ ?_)
  rw [Fin.prod_univ_five]
  have h0 : (0 : Fin 5).1 = 0 := rfl
  have h1 : (1 : Fin 5).1 = 1 := rfl
  have h2 : (2 : Fin 5).1 = 2 := rfl
  have h3 : (3 : Fin 5).1 = 3 := rfl
  have h4 : (4 : Fin 5).1 = 4 := rfl
  have ha : (q ^ 5) ^ (n + 1) * (q ^ 4)⁻¹ = q ^ (n * 5 + (0 : Fin 5).1 + 1) := by
    rw [h0, ← pow_mul, show 5 * (n + 1) = (n * 5 + 0 + 1) + 4 by ring, pow_add,
      mul_inv_cancel_right₀ (pow_ne_zero 4 hq0)]
  have hb : (q ^ 5) ^ (n + 1) * (q ^ 3)⁻¹ = q ^ (n * 5 + (1 : Fin 5).1 + 1) := by
    rw [h1, ← pow_mul, show 5 * (n + 1) = (n * 5 + 1 + 1) + 3 by ring, pow_add,
      mul_inv_cancel_right₀ (pow_ne_zero 3 hq0)]
  have hc : (q ^ 5) ^ (n + 1) * (q ^ 2)⁻¹ = q ^ (n * 5 + (2 : Fin 5).1 + 1) := by
    rw [h2, ← pow_mul, show 5 * (n + 1) = (n * 5 + 2 + 1) + 2 by ring, pow_add,
      mul_inv_cancel_right₀ (pow_ne_zero 2 hq0)]
  have hd : (q ^ 5) ^ (n + 1) * q⁻¹ = q ^ (n * 5 + (3 : Fin 5).1 + 1) := by
    rw [h3, ← pow_mul, show 5 * (n + 1) = (n * 5 + 3 + 1) + 1 by ring, pow_succ,
      mul_inv_cancel_right₀ hq0]
  have he : (q ^ 5) ^ (n + 1) = q ^ (n * 5 + (4 : Fin 5).1 + 1) := by
    rw [h4, ← pow_mul]; congr 1; ring
  rw [ha, hb, hc, hd, he]

/-- Special-value product evaluation at $\pi\tau$ and $2\pi\tau$ with modulus $5\tau$: for
$\mathrm{Im}\,\tau > 0$,
$\theta_1(\pi\tau \mid 5\tau)\,\theta_1(2\pi\tau \mid 5\tau) =
-q^{-1/2}\,\eta(\tau)\,\eta(5\tau)$. -/
theorem theta1_pi_mul_tau_five_mul_two {τ : ℂ} (hτ : 0 < τ.im) :
    theta1 (Real.pi * τ) (5 * τ) * theta1 (2 * Real.pi * τ) (5 * τ) =
      -qPow τ (-1 / 2) * ModularForm.eta τ * ModularForm.eta (5 * τ) := by
  have h5τ : 0 < (5 * τ).im := by simpa using mul_pos (by norm_num : (0 : ℝ) < 5) hτ
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  have hq5 : ‖qParam τ ^ 5‖ < 1 := TauCeti.norm_pow_lt_one hq (by norm_num)
  have hq0 : qParam τ ≠ 0 := qParam_ne_zero τ
  have hq_five : qParam (5 * τ) = qParam τ ^ 5 := by
    rw [show (5 : ℂ) * τ = ((5 : ℕ) : ℂ) * τ by norm_num, qParam_mul_nat]
  have hsplit := tprod_one_sub_mod5_split hq hq0
  have h1_a : Complex.exp (2 * Complex.I * (Real.pi * τ)) = qParam τ := by
    rw [qParam_def]; congr 1; ring
  have h1_b : Complex.exp (-2 * Complex.I * (Real.pi * τ)) = (qParam τ)⁻¹ := by
    rw [qParam_def, ← Complex.exp_neg]; congr 1; ring
  have h2_a : Complex.exp (2 * Complex.I * (2 * Real.pi * τ)) = qParam τ ^ 2 := by
    rw [qParam_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h2_b : Complex.exp (-2 * Complex.I * (2 * Real.pi * τ)) = (qParam τ ^ 2)⁻¹ := by
    rw [qParam_def, ← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; push_cast; ring
  have hsin1 : 2 * Complex.sin (Real.pi * τ) =
      Complex.I * (qPow τ (-1 / 2) - qPow τ (1 / 2)) := by
    rw [Complex.sin]
    have e1 : Complex.exp ((Real.pi * τ : ℂ) * Complex.I) = qPow τ (1 / 2) := by
      rw [qPow_def]; congr 1; ring
    have e2 : Complex.exp (-(Real.pi * τ : ℂ) * Complex.I) = qPow τ (-1 / 2) := by
      rw [qPow_def]; congr 1; ring
    rw [e1, e2]
    field_simp [Complex.I_ne_zero]
  have hsin2 : 2 * Complex.sin (2 * Real.pi * τ) =
      Complex.I * ((qParam τ)⁻¹ - qParam τ) := by
    rw [Complex.sin]
    have e1 : Complex.exp ((2 * Real.pi * τ : ℂ) * Complex.I) = qParam τ := by
      rw [qParam_def]; congr 1; ring
    have e2 : Complex.exp (-(2 * Real.pi * τ : ℂ) * Complex.I) = (qParam τ)⁻¹ := by
      rw [qParam_def, ← Complex.exp_neg]; congr 1; ring
    rw [e1, e2]
    field_simp [Complex.I_ne_zero]
  have hsin_prod : (2 * Complex.sin (Real.pi * τ)) * (2 * Complex.sin (2 * Real.pi * τ)) =
      -qPow τ (-3 / 2) * (1 - qParam τ) * (1 - qParam τ ^ 2) := by
    rw [hsin1, hsin2]
    have hq_half : qPow τ (1 / 2) ^ 2 = qParam τ := by
      rw [qPow_pow, show ((2 : ℕ) : ℂ) * (1 / 2) = 1 by norm_num, qPow_one]
    have hq_nhalf : qPow τ (-1 / 2) * qPow τ (1 / 2) = 1 := by
      rw [← qPow_add, show (-1 / 2 : ℂ) + 1 / 2 = 0 by norm_num, qPow_zero]
    have hq_inv_eq : (qParam τ)⁻¹ = qPow τ (-1) := by
      rw [← qPow_one, ← qPow_neg]
    have hq_n32 : qPow τ (-1 / 2) * qPow τ (-1) = qPow τ (-3 / 2) := by
      rw [← qPow_add]; congr 1; norm_num
    have hfac_a : qPow τ (-1 / 2) - qPow τ (1 / 2) = qPow τ (-1 / 2) * (1 - qParam τ) := by
      rw [← hq_half, mul_sub, mul_one, sq, ← mul_assoc, hq_nhalf, one_mul]
    have hfac_b : (qParam τ)⁻¹ - qParam τ = (qParam τ)⁻¹ * (1 - qParam τ ^ 2) := by
      field_simp [hq0]
    rw [hfac_a, hfac_b, hq_inv_eq]
    calc (Complex.I * (qPow τ (-1 / 2) * (1 - qParam τ))) *
          (Complex.I * (qPow τ (-1) * (1 - qParam τ ^ 2)))
        = Complex.I ^ 2 * (qPow τ (-1 / 2) * qPow τ (-1)) *
            (1 - qParam τ) * (1 - qParam τ ^ 2) := by ring
      _ = -qPow τ (-3 / 2) * (1 - qParam τ) * (1 - qParam τ ^ 2) := by
          rw [Complex.I_sq, hq_n32]; ring
  have hne_s1 : 1 - qParam τ ≠ 0 := by
    intro h
    have heq : qParam τ = 1 := by linear_combination -h
    have hlt := hq
    rw [heq, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hne_s2 : 1 - qParam τ ^ 2 ≠ 0 := by
    have hlt := TauCeti.norm_pow_lt_one hq two_ne_zero
    intro h
    have heq : qParam τ ^ 2 = 1 := by linear_combination -h
    rw [heq, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hfac1 : (∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1) * qParam τ) *
        (1 - (qParam τ ^ 5) ^ (n + 1) * (qParam τ)⁻¹)) =
      (∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1) * (qParam τ ^ 4)⁻¹)) *
        (∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1) * (qParam τ)⁻¹)) /
        (1 - qParam τ) := by
    have ha := TauCeti.multipliable_one_sub_pow_mul hq5 (qParam τ)
    have hb := TauCeti.multipliable_one_sub_pow_mul hq5 (qParam τ)⁻¹
    rw [show (∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1) * qParam τ) *
          (1 - (qParam τ ^ 5) ^ (n + 1) * (qParam τ)⁻¹)) =
        (∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1) * qParam τ)) *
          ∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1) * (qParam τ)⁻¹) from ha.tprod_mul hb,
      eq_div_iff hne_s1]
    calc ((∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1) * qParam τ)) *
            ∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1) * (qParam τ)⁻¹)) * (1 - qParam τ)
        = ((1 - qParam τ) * ∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1) * qParam τ)) *
            ∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1) * (qParam τ)⁻¹) := by ring
      _ = (∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1) * (qParam τ ^ 4)⁻¹)) *
            (∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1) * (qParam τ)⁻¹)) := by
          rw [tprod_one_sub_qParam_five_mul_shift hq hq0]
  have hfac2 : (∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1) * qParam τ ^ 2) *
        (1 - (qParam τ ^ 5) ^ (n + 1) * (qParam τ ^ 2)⁻¹)) =
      (∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1) * (qParam τ ^ 3)⁻¹)) *
        (∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1) * (qParam τ ^ 2)⁻¹)) /
        (1 - qParam τ ^ 2) := by
    have ha := TauCeti.multipliable_one_sub_pow_mul hq5 (qParam τ ^ 2)
    have hb := TauCeti.multipliable_one_sub_pow_mul hq5 (qParam τ ^ 2)⁻¹
    rw [show (∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1) * qParam τ ^ 2) *
          (1 - (qParam τ ^ 5) ^ (n + 1) * (qParam τ ^ 2)⁻¹)) =
        (∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1) * qParam τ ^ 2)) *
          ∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1) * (qParam τ ^ 2)⁻¹) from ha.tprod_mul hb,
      eq_div_iff hne_s2]
    calc ((∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1) * qParam τ ^ 2)) *
            ∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1) * (qParam τ ^ 2)⁻¹)) * (1 - qParam τ ^ 2)
        = ((1 - qParam τ ^ 2) * ∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1) * qParam τ ^ 2)) *
            ∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1) * (qParam τ ^ 2)⁻¹) := by ring
      _ = (∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1) * (qParam τ ^ 3)⁻¹)) *
            (∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1) * (qParam τ ^ 2)⁻¹)) := by
          rw [tprod_one_sub_qParam_five_mul_shift2 hq hq0]
  have hm_e : Multipliable fun n : ℕ ↦ 1 - (qParam τ ^ 5) ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq5 1
  have hsep1 : (∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1)) *
        (1 - (qParam τ ^ 5) ^ (n + 1) * qParam τ) *
        (1 - (qParam τ ^ 5) ^ (n + 1) * (qParam τ)⁻¹)) =
      (∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1))) *
        (∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1) * qParam τ) *
          (1 - (qParam τ ^ 5) ^ (n + 1) * (qParam τ)⁻¹)) := by
    have hm_ab := (TauCeti.multipliable_one_sub_pow_mul hq5 (qParam τ)).mul
      (TauCeti.multipliable_one_sub_pow_mul hq5 (qParam τ)⁻¹)
    rw [← hm_e.tprod_mul hm_ab]
    exact tprod_congr fun n ↦ by ring
  have hsep2 : (∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1)) *
        (1 - (qParam τ ^ 5) ^ (n + 1) * qParam τ ^ 2) *
        (1 - (qParam τ ^ 5) ^ (n + 1) * (qParam τ ^ 2)⁻¹)) =
      (∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1))) *
        (∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1) * qParam τ ^ 2) *
          (1 - (qParam τ ^ 5) ^ (n + 1) * (qParam τ ^ 2)⁻¹)) := by
    have hm_ab := (TauCeti.multipliable_one_sub_pow_mul hq5 (qParam τ ^ 2)).mul
      (TauCeti.multipliable_one_sub_pow_mul hq5 (qParam τ ^ 2)⁻¹)
    rw [← hm_e.tprod_mul hm_ab]
    exact tprod_congr fun n ↦ by ring
  rw [theta1_eq_tprod (Real.pi * τ) h5τ, theta1_eq_tprod (2 * Real.pi * τ) h5τ,
    hq_five, h1_a, h1_b, h2_a, h2_b, hsep1, hsep2, hfac1, hfac2,
    eta_one_mul_expr hτ, eta_five_mul hτ]
  have hqpow : qPow (5 * τ) (1 / 8) * qPow (5 * τ) (1 / 8) * qPow τ (-3 / 2) =
      qPow τ (-1 / 2) * qPow τ (1 / 24) * qPow τ (5 / 24) := by
    rw [qPow_five_mul, ← qPow_add, ← qPow_add, ← qPow_add, ← qPow_add]
    congr 1; norm_num
  set P4 := ∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1) * (qParam τ ^ 4)⁻¹)
  set P3 := ∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1) * (qParam τ ^ 3)⁻¹)
  set P2 := ∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1) * (qParam τ ^ 2)⁻¹)
  set P1 := ∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1) * (qParam τ)⁻¹)
  set P5 := ∏' n : ℕ, (1 - (qParam τ ^ 5) ^ (n + 1))
  have hP_eq : P4 * P3 * P2 * P1 * P5 = ∏' n : ℕ, (1 - qParam τ ^ (n + 1)) := hsplit.symm
  have hleft : (2 * qPow (5 * τ) (1 / 8) * Complex.sin (Real.pi * τ) *
        (P5 * (P4 * P1 / (1 - qParam τ)))) *
      (2 * qPow (5 * τ) (1 / 8) * Complex.sin (2 * Real.pi * τ) *
        (P5 * (P3 * P2 / (1 - qParam τ ^ 2)))) =
      (qPow (5 * τ) (1 / 8) * qPow (5 * τ) (1 / 8)) *
        (((2 * Complex.sin (Real.pi * τ)) * (2 * Complex.sin (2 * Real.pi * τ))) /
          ((1 - qParam τ) * (1 - qParam τ ^ 2))) * (P4 * P3 * P2 * P1 * P5) * P5 := by
    field_simp [hne_s1, hne_s2]
  rw [hleft, hsin_prod, hP_eq]
  have hcancel : (-qPow τ (-3 / 2) * (1 - qParam τ) * (1 - qParam τ ^ 2)) /
        ((1 - qParam τ) * (1 - qParam τ ^ 2)) = -qPow τ (-3 / 2) := by
    field_simp [hne_s1, hne_s2]
  rw [hcancel]
  calc (qPow (5 * τ) (1 / 8) * qPow (5 * τ) (1 / 8)) * (-qPow τ (-3 / 2)) *
        (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) * P5
      = -(qPow (5 * τ) (1 / 8) * qPow (5 * τ) (1 / 8) * qPow τ (-3 / 2)) *
          (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) * P5 := by ring
    _ = -qPow τ (-1 / 2) * (qPow τ (1 / 24) * ∏' n : ℕ, (1 - qParam τ ^ (n + 1))) *
          (qPow τ (5 / 24) * P5) := by rw [hqpow]; ring

end Papers.arxiv_2012_01670
