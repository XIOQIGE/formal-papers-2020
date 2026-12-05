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

public import Papers.arxiv_2012_01670.AdditionFormula

import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import Papers.arxiv_2012_01670.SpecialThetaEta
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Winquist's Identity via the Theta Function Addition Formula

This module formalizes Theorem 4.4 (Winquist's identity) from Section 4 of Zhi-Guo Liu,
*Kronecker theta function and a decomposition theorem for theta functions I* (`arXiv:2012.01670`)
in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_01670.winquist_theta_identity`: Theorem 4.4.

## Source correspondence

- `main.tex`, Section 4:
  - Theorem (, lines 648--661): `winquist_theta_identity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_01670

private lemma tprod_one_sub_mod3_split {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∏' n : ℕ, (1 - q ^ (n + 1))) =
      (∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1) * (q ^ 2)⁻¹)) *
        (∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1) * q⁻¹)) *
        (∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1))) := by
  have hq3 : ‖q ^ 3‖ < 1 := TauCeti.norm_pow_lt_one hq (by norm_num)
  have hm : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq 1
  have hm1 := TauCeti.multipliable_one_sub_pow_mul hq3 (q ^ 2)⁻¹
  have hm2 := TauCeti.multipliable_one_sub_pow_mul hq3 q⁻¹
  have hm3 : Multipliable fun n : ℕ ↦ 1 - (q ^ 3) ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq3 1
  rw [← hm1.tprod_mul hm2, ← (hm1.mul hm2).tprod_mul hm3]
  refine (hm.hasProd.prod_fin_mul_add_nat 3).tprod_eq.symm.trans (tprod_congr fun n ↦ ?_)
  rw [Fin.prod_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  have ha : 1 - q ^ (n * 3 + 0 + 1) = 1 - (q ^ 3) ^ (n + 1) * (q ^ 2)⁻¹ := by
    rw [← pow_mul, show 3 * (n + 1) = (n * 3 + 0 + 1) + 2 by ring,
      pow_add q (n * 3 + 0 + 1) 2, mul_inv_cancel_right₀ (pow_ne_zero 2 hq0)]
  have hb : 1 - q ^ (n * 3 + 1 + 1) = 1 - (q ^ 3) ^ (n + 1) * q⁻¹ := by
    rw [← pow_mul, show 3 * (n + 1) = (n * 3 + 1 + 1) + 1 by ring,
      pow_succ q (n * 3 + 1 + 1), mul_inv_cancel_right₀ hq0]
  have hc : 1 - q ^ (n * 3 + 2 + 1) = 1 - (q ^ 3) ^ (n + 1) := by
    rw [← pow_mul, show 3 * (n + 1) = n * 3 + 2 + 1 by ring]
  rw [ha, hb, hc]

private lemma theta1_pi_mul_tau_three_mul {τ : ℂ} (hτ : 0 < τ.im) :
    theta1 (Real.pi * τ) (3 * τ) =
      Complex.I * qPow τ (-1 / 8) * TauCeti.qPochhammerInf (qParam τ) (qParam τ) := by
  have h3τ : 0 < (3 * τ).im := by simpa using mul_pos (by norm_num : (0 : ℝ) < 3) hτ
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  have hq3 : ‖qParam τ ^ 3‖ < 1 := TauCeti.norm_pow_lt_one hq (by norm_num)
  have hq0 : qParam τ ≠ 0 := qParam_ne_zero τ
  have hq_three : qParam (3 * τ) = qParam τ ^ 3 := by
    rw [show (3 : ℂ) * τ = ((3 : ℕ) : ℂ) * τ by norm_num, qParam_def, qParam_def,
      ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hsin : 2 * Complex.sin (Real.pi * τ) = Complex.I * qPow τ (-1 / 2) * (1 - qParam τ) := by
    rw [Complex.sin,
      show Complex.exp ((Real.pi * τ : ℂ) * Complex.I) = qPow τ (1 / 2) by
        rw [qPow_def]; congr 1; ring,
      show Complex.exp (-(Real.pi * τ : ℂ) * Complex.I) = qPow τ (-1 / 2) by
        rw [qPow_def]; congr 1; ring,
      show qPow τ (1 / 2) = qPow τ (-1 / 2) * qParam τ by
        rw [← qPow_one, ← qPow_add]; congr 1; norm_num]
    field_simp [Complex.I_ne_zero]
  have hshift : (1 - qParam τ) * (∏' n : ℕ, (1 - (qParam τ ^ 3) ^ (n + 1) * qParam τ)) =
      ∏' n : ℕ, (1 - (qParam τ ^ 3) ^ (n + 1) * (qParam τ ^ 2)⁻¹) := by
    have hq_step : qParam τ ^ 3 * (qParam τ ^ 2)⁻¹ = qParam τ := by
      rw [show qParam τ ^ 3 = qParam τ * qParam τ ^ 2 by ring, mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero 2 hq0), mul_one]
    have h := (TauCeti.tprod_one_sub_pow_mul_eq hq3 (qParam τ ^ 2)⁻¹).symm
    rw [show (∏' n : ℕ, (1 - (qParam τ ^ 3) ^ (n + 1) * qParam τ)) =
        ∏' n : ℕ, (1 - (qParam τ ^ 3) ^ (n + 1) * (qParam τ ^ 3 * (qParam τ ^ 2)⁻¹)) from
        tprod_congr fun _ ↦ by rw [hq_step],
      show 1 - qParam τ = 1 - qParam τ ^ 3 * (qParam τ ^ 2)⁻¹ by rw [hq_step]]
    exact h
  have hsep : (∏' n : ℕ, (1 - (qParam τ ^ 3) ^ (n + 1)) *
        (1 - (qParam τ ^ 3) ^ (n + 1) * qParam τ) *
        (1 - (qParam τ ^ 3) ^ (n + 1) * (qParam τ)⁻¹)) =
      (∏' n : ℕ, (1 - (qParam τ ^ 3) ^ (n + 1))) *
        ((∏' n : ℕ, (1 - (qParam τ ^ 3) ^ (n + 1) * qParam τ)) *
          (∏' n : ℕ, (1 - (qParam τ ^ 3) ^ (n + 1) * (qParam τ)⁻¹))) := by
    have hm_e : Multipliable fun n : ℕ ↦ 1 - (qParam τ ^ 3) ^ (n + 1) := by
      simpa using TauCeti.multipliable_one_sub_pow_mul hq3 1
    have ha := TauCeti.multipliable_one_sub_pow_mul hq3 (qParam τ)
    have hb := TauCeti.multipliable_one_sub_pow_mul hq3 (qParam τ)⁻¹
    rw [← ha.tprod_mul hb, ← hm_e.tprod_mul (ha.mul hb)]
    exact tprod_congr fun n ↦ by ring
  rw [theta1_eq_tprod (Real.pi * τ) h3τ, hq_three,
    show Complex.exp (2 * Complex.I * (Real.pi * τ)) = qParam τ by rw [qParam_def]; congr 1; ring,
    show Complex.exp (-2 * Complex.I * (Real.pi * τ)) = (qParam τ)⁻¹ by
      rw [qParam_def, ← Complex.exp_neg]; congr 1; ring,
    hsep, QSeries.qPochhammerInf_self_eq_tprod hq, tprod_one_sub_mod3_split hq hq0, ← hshift]
  calc 2 * qPow (3 * τ) (1 / 8) * Complex.sin (Real.pi * τ) *
        ((∏' n : ℕ, (1 - (qParam τ ^ 3) ^ (n + 1))) *
          ((∏' n : ℕ, (1 - (qParam τ ^ 3) ^ (n + 1) * qParam τ)) *
            (∏' n : ℕ, (1 - (qParam τ ^ 3) ^ (n + 1) * (qParam τ)⁻¹))))
      = qPow (3 * τ) (1 / 8) * (2 * Complex.sin (Real.pi * τ)) *
          ((∏' n : ℕ, (1 - (qParam τ ^ 3) ^ (n + 1))) *
            ((∏' n : ℕ, (1 - (qParam τ ^ 3) ^ (n + 1) * qParam τ)) *
              (∏' n : ℕ, (1 - (qParam τ ^ 3) ^ (n + 1) * (qParam τ)⁻¹)))) := by ring
    _ = Complex.I * (qPow τ (-1 / 2) * qPow (3 * τ) (1 / 8)) *
          ((1 - qParam τ) * (∏' n : ℕ, (1 - (qParam τ ^ 3) ^ (n + 1) * qParam τ)) *
            (∏' n : ℕ, (1 - (qParam τ ^ 3) ^ (n + 1) * (qParam τ)⁻¹)) *
            (∏' n : ℕ, (1 - (qParam τ ^ 3) ^ (n + 1)))) := by rw [hsin]; ring
    _ = _ := by rw [show qPow τ (-1 / 2) * qPow (3 * τ) (1 / 8) = qPow τ (-1 / 8) by
          rw [qPow_def, qPow_def, qPow_def, ← Complex.exp_add]; congr 1; ring]

private lemma winquist_numerators_props {τ : ℂ} (hτ : 0 < τ.im) :
    let N₁ : ℂ → ℂ := fun z ↦ theta1 (3 * z) (3 * τ)
    let N₂ : ℂ → ℂ := fun z ↦
      Complex.exp (2 * Complex.I * z) * theta1 (3 * z + Real.pi * τ) (3 * τ) +
        Complex.exp (-2 * Complex.I * z) * theta1 (3 * z - Real.pi * τ) (3 * τ)
    Differentiable ℂ N₁ ∧ Differentiable ℂ N₂ ∧
      (∀ ω ∈ periodLattice τ, N₁ ω = 0) ∧ (∀ ω ∈ periodLattice τ, N₂ ω = 0) ∧
      (∀ z : ℂ, N₁ (z + Real.pi) = -N₁ z) ∧ (∀ z : ℂ, N₂ (z + Real.pi) = -N₂ z) ∧
      (∀ z : ℂ, N₁ z = -qPow τ (3 / 2) * Complex.exp (6 * Complex.I * z) * N₁ (z + Real.pi * τ)) ∧
      (∀ z : ℂ, N₂ z =
        -qPow τ (3 / 2) * Complex.exp (6 * Complex.I * z) * N₂ (z + Real.pi * τ)) := by
  intro N₁ N₂
  have h3τ : 0 < (3 * τ).im := by simpa using mul_pos (by norm_num : (0 : ℝ) < 3) hτ
  have hN₁_diff : Differentiable ℂ N₁ :=
    (differentiable_theta1 h3τ).comp ((differentiable_const 3).mul differentiable_id)
  have hN₂_diff : Differentiable ℂ N₂ :=
    ((Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id)).mul
      ((differentiable_theta1 h3τ).comp
        (((differentiable_const 3).mul differentiable_id).add (differentiable_const _)))).add
      ((Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id)).mul
      ((differentiable_theta1 h3τ).comp
        (((differentiable_const 3).mul differentiable_id).sub (differentiable_const _))))
  have hN₁_pi : ∀ z : ℂ, N₁ (z + Real.pi) = -N₁ z := fun z ↦ by
    dsimp only [N₁]
    rw [show 3 * (z + Real.pi) = 3 * z + (3 : ℤ) * Real.pi + (0 : ℤ) * Real.pi * (3 * τ) by
        push_cast; ring, theta1_add_int_mul_pi_add_int_mul_pi_tau (3 * z) h3τ 3 0]
    norm_num
  have hN₂_pi : ∀ z : ℂ, N₂ (z + Real.pi) = -N₂ z := fun z ↦ by
    dsimp only [N₂]
    have he1 : Complex.exp (2 * Complex.I * (z + Real.pi)) = Complex.exp (2 * Complex.I * z) := by
      rw [show 2 * Complex.I * (z + Real.pi) = 2 * Complex.I * z + 2 * Real.pi * Complex.I by ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have he2 : Complex.exp (-2 * Complex.I * (z + Real.pi)) = Complex.exp (-2 * Complex.I * z) := by
      rw [show -2 * Complex.I * (z + Real.pi) = -2 * Complex.I * z + -(2 * Real.pi * Complex.I) by
          ring, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
    rw [he1, he2,
      show 3 * (z + Real.pi) + Real.pi * τ =
        (3 * z + Real.pi * τ) + (3 : ℤ) * Real.pi + (0 : ℤ) * Real.pi * (3 * τ) by push_cast; ring,
      show 3 * (z + Real.pi) - Real.pi * τ =
        (3 * z - Real.pi * τ) + (3 : ℤ) * Real.pi + (0 : ℤ) * Real.pi * (3 * τ) by push_cast; ring,
      theta1_add_int_mul_pi_add_int_mul_pi_tau _ h3τ 3 0,
      theta1_add_int_mul_pi_add_int_mul_pi_tau _ h3τ 3 0]
    norm_num; ring
  have hq32 : qPow (3 * τ) (1 / 2) = qPow τ (3 / 2) := by rw [qPow_def, qPow_def]; congr 1; ring
  have hN₁_tau : ∀ z : ℂ, N₁ z =
      -qPow τ (3 / 2) * Complex.exp (6 * Complex.I * z) * N₁ (z + Real.pi * τ) := fun z ↦ by
    dsimp only [N₁]
    rw [show 3 * (z + Real.pi * τ) = 3 * z + Real.pi * (3 * τ) by ring,
      theta1_eq_neg_qPow_mul_exp_mul_add_pi_mul_tau (3 * z) h3τ, hq32]
    congr 1; ring
  have hN₂_tau : ∀ z : ℂ, N₂ z =
      -qPow τ (3 / 2) * Complex.exp (6 * Complex.I * z) * N₂ (z + Real.pi * τ) := fun z ↦ by
    dsimp only [N₂]
    have ha := theta1_eq_neg_qPow_mul_exp_mul_add_pi_mul_tau (3 * z + Real.pi * τ) h3τ
    have hb := theta1_eq_neg_qPow_mul_exp_mul_add_pi_mul_tau (3 * z - Real.pi * τ) h3τ
    rw [hq32, show 3 * z + Real.pi * τ + Real.pi * (3 * τ) =
        3 * (z + Real.pi * τ) + Real.pi * τ by ring] at ha
    rw [hq32, show 3 * z - Real.pi * τ + Real.pi * (3 * τ) =
        3 * (z + Real.pi * τ) - Real.pi * τ by ring] at hb
    have he1 : Complex.exp (2 * Complex.I * z) *
          Complex.exp (2 * Complex.I * (3 * z + Real.pi * τ)) =
        Complex.exp (6 * Complex.I * z) * Complex.exp (2 * Complex.I * (z + Real.pi * τ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    have he2 : Complex.exp (-2 * Complex.I * z) *
          Complex.exp (2 * Complex.I * (3 * z - Real.pi * τ)) =
        Complex.exp (6 * Complex.I * z) * Complex.exp (-2 * Complex.I * (z + Real.pi * τ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [ha, hb]
    calc Complex.exp (2 * Complex.I * z) *
            (-qPow τ (3 / 2) * Complex.exp (2 * Complex.I * (3 * z + Real.pi * τ)) *
              theta1 (3 * (z + Real.pi * τ) + Real.pi * τ) (3 * τ)) +
          Complex.exp (-2 * Complex.I * z) *
            (-qPow τ (3 / 2) * Complex.exp (2 * Complex.I * (3 * z - Real.pi * τ)) *
              theta1 (3 * (z + Real.pi * τ) - Real.pi * τ) (3 * τ))
        = -qPow τ (3 / 2) *
            ((Complex.exp (2 * Complex.I * z) *
                Complex.exp (2 * Complex.I * (3 * z + Real.pi * τ))) *
              theta1 (3 * (z + Real.pi * τ) + Real.pi * τ) (3 * τ) +
             (Complex.exp (-2 * Complex.I * z) *
                Complex.exp (2 * Complex.I * (3 * z - Real.pi * τ))) *
              theta1 (3 * (z + Real.pi * τ) - Real.pi * τ) (3 * τ)) := by ring
      _ = _ := by rw [he1, he2]; ring
  have hN₁_lat : ∀ ω ∈ periodLattice τ, N₁ ω = 0 := fun ω hω ↦ by
    obtain ⟨m, n, rfl⟩ := mem_periodLattice_iff.mp hω
    dsimp only [N₁]; rw [theta1_eq_zero_iff _ h3τ, mem_periodLattice_iff]
    exact ⟨3 * m, n, by push_cast; ring⟩
  have hN₂0 : N₂ 0 = 0 := by
    dsimp only [N₂]; simp only [mul_zero, Complex.exp_zero, one_mul, zero_add, zero_sub, theta1_neg]
    ring
  have hN₂_lat : ∀ ω ∈ periodLattice τ, N₂ ω = 0 := fun ω hω ↦
    eq_zero_of_mem_periodLattice_of_quasiPeriodic (by norm_num : (-1 : ℂ) ≠ 0)
      (fun z ↦ mul_ne_zero (neg_ne_zero.mpr (qPow_ne_zero _ _)) (Complex.exp_ne_zero _))
      (fun z ↦ by rw [hN₂_pi z]; ring) hN₂_tau hN₂0 (by simpa using hω)
  exact ⟨hN₁_diff, hN₂_diff, hN₁_lat, hN₂_lat, hN₁_pi, hN₂_pi, hN₁_tau, hN₂_tau⟩

/-- **Theorem 4.4 (Winquist's Identity, , lines 648--661)**: for
$\mathrm{Im}\,\tau > 0$ and all $x, y \in \mathbb{C}$,
$$q^{1/4} (q; q)_\infty^2\,\theta_1(3y \mid 3\tau)
    \bigl(e^{2ix} \theta_1(3x + \pi\tau \mid 3\tau) +
          e^{-2ix} \theta_1(3x - \pi\tau \mid 3\tau)\bigr)$$
$$- q^{1/4} (q; q)_\infty^2\,\theta_1(3x \mid 3\tau)
    \bigl(e^{2iy} \theta_1(3y + \pi\tau \mid 3\tau) +
          e^{-2iy} \theta_1(3y - \pi\tau \mid 3\tau)\bigr)$$
$$= \theta_1(x \mid \tau)\,\theta_1(y \mid \tau)\,
    \theta_1(x + y \mid \tau)\,\theta_1(x - y \mid \tau).$$ -/
theorem winquist_theta_identity (x y : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    qPow τ (1 / 4) * TauCeti.qPochhammerInf (qParam τ) (qParam τ) ^ 2 * theta1 (3 * y) (3 * τ) *
        (Complex.exp (2 * Complex.I * x) * theta1 (3 * x + Real.pi * τ) (3 * τ) +
          Complex.exp (-2 * Complex.I * x) * theta1 (3 * x - Real.pi * τ) (3 * τ)) -
      qPow τ (1 / 4) * TauCeti.qPochhammerInf (qParam τ) (qParam τ) ^ 2 * theta1 (3 * x) (3 * τ) *
        (Complex.exp (2 * Complex.I * y) * theta1 (3 * y + Real.pi * τ) (3 * τ) +
          Complex.exp (-2 * Complex.I * y) * theta1 (3 * y - Real.pi * τ) (3 * τ)) =
      theta1 x τ * theta1 y τ * theta1 (x + y) τ * theta1 (x - y) τ := by
  have h3τ : 0 < (3 * τ).im := by simpa using mul_pos (by norm_num : (0 : ℝ) < 3) hτ
  let N₁ : ℂ → ℂ := fun z ↦ theta1 (3 * z) (3 * τ)
  let N₂ : ℂ → ℂ := fun z ↦
    Complex.exp (2 * Complex.I * z) * theta1 (3 * z + Real.pi * τ) (3 * τ) +
      Complex.exp (-2 * Complex.I * z) * theta1 (3 * z - Real.pi * τ) (3 * τ)
  obtain ⟨hN₁_diff, hN₂_diff, hN₁_lat, hN₂_lat, hN₁_pi, hN₂_pi, hN₁_tau, hN₂_tau⟩ :=
    winquist_numerators_props hτ
  let F := toMeromorphicNFOn (fun z ↦ N₁ z / theta1 z τ) Set.univ
  let G := toMeromorphicNFOn (fun z ↦ N₂ z / theta1 z τ) Set.univ
  obtain ⟨hF_diff, hF_mul, hF0⟩ := entire_div_theta1 hτ hN₁_diff hN₁_lat
  obtain ⟨hG_diff, hG_mul, _⟩ := entire_div_theta1 hτ hN₂_diff hN₂_lat
  have hshift_fn : ∀ {N Q : ℂ → ℂ},
      Differentiable ℂ Q → (∀ z : ℂ, Q z * theta1 z τ = N z) →
      (∀ z : ℂ, N (z + Real.pi) = -N z) →
      (∀ z : ℂ, N z = -qPow τ (3 / 2) * Complex.exp (6 * Complex.I * z) * N (z + Real.pi * τ)) →
      (∀ z : ℂ, Q z = Q (z + Real.pi)) ∧
        (∀ z : ℂ, Q z =
          qParam τ * Complex.exp ((4 * z + 2 * 0) * Complex.I) * Q (z + Real.pi * τ)) := by
    intro N Q hQ_diff hQ_mul hN_pi hN_tau
    refine ⟨fun z ↦ sub_eq_zero.mp (eq_zero_of_mul_theta1_eq_zero hτ
      (hQ_diff.sub (hQ_diff.comp (differentiable_id.add (differentiable_const _)))) (fun w ↦ by
        dsimp only [Pi.sub_apply, Function.comp_def, Pi.add_apply, id_eq]
        rw [sub_mul, hQ_mul w]
        have hpi := hQ_mul (w + Real.pi)
        rw [theta1_add_pi w hτ, hN_pi w] at hpi
        linear_combination hpi) z),
      fun z ↦ sub_eq_zero.mp (eq_zero_of_mul_theta1_eq_zero hτ
        (hQ_diff.sub ((differentiable_const _ |>.mul
          (Complex.differentiable_exp.comp
            (((differentiable_const 4).mul differentiable_id |>.add (differentiable_const _)).mul
              (differentiable_const _)))).mul
          (hQ_diff.comp (differentiable_id.add (differentiable_const _))))) (fun w ↦ by
          dsimp only [Pi.sub_apply, Pi.mul_apply, Function.comp_def, Pi.add_apply, id_eq]
          rw [sub_mul, hQ_mul w, hN_tau w,
            show qPow τ (3 / 2) = qParam τ * qPow τ (1 / 2) by
              rw [← qPow_one, ← qPow_add]; congr 1; norm_num,
            show Complex.exp (6 * Complex.I * w) =
              Complex.exp ((4 * w + 2 * 0) * Complex.I) * Complex.exp (2 * Complex.I * w) by
              rw [← Complex.exp_add]; congr 1; ring,
            ← hQ_mul (w + Real.pi * τ)]
          conv_lhs => rhs; rw [theta1_eq_neg_qPow_mul_exp_mul_add_pi_mul_tau w hτ]
          ring) z)⟩
  obtain ⟨hF_pi, hF_tau⟩ := hshift_fn hF_diff hF_mul hN₁_pi hN₁_tau
  obtain ⟨hG_pi, hG_tau⟩ := hshift_fn hG_diff hG_mul hN₂_pi hN₂_tau
  obtain ⟨C, hC⟩ :=
    theta_addition_formula_poly (α := 0) hτ hF_diff hG_diff hF_pi hF_tau hG_pi hG_tau
  have hθ_pi3 : theta1 (Real.pi / 3) τ = (Real.sqrt 3 : ℂ) * ModularForm.eta (3 * τ) :=
    theta1_pi_div_three_eq_eta hτ
  have hθ_pi3_ne : theta1 (Real.pi / 3) τ ≠ 0 := by
    rw [hθ_pi3]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))))
      (eta_ne_zero h3τ)
  have hF_pi3 : F (Real.pi / 3) = 0 := by
    have h1 := hF_mul (Real.pi / 3)
    change F (Real.pi / 3) * theta1 (Real.pi / 3) τ = N₁ (Real.pi / 3) at h1
    have hN₁_pi3 : N₁ (Real.pi / 3) = 0 := by
      dsimp only [N₁]
      rw [show 3 * ((Real.pi : ℂ) / 3) = 0 + Real.pi by ring, theta1_add_pi 0 h3τ, theta1_zero,
        neg_zero]
    rw [hN₁_pi3] at h1
    exact (mul_eq_zero.mp h1).resolve_right hθ_pi3_ne
  set P₀ : ℂ := TauCeti.qPochhammerInf (qParam τ) (qParam τ)
  have hN₂_pi3 : N₂ (Real.pi / 3) = (Real.sqrt 3 : ℂ) * qPow τ (-1 / 8) * P₀ := by
    dsimp only [N₂]
    rw [show 3 * ((Real.pi : ℂ) / 3) + Real.pi * τ = Real.pi * τ + Real.pi by ring,
      show 3 * ((Real.pi : ℂ) / 3) - Real.pi * τ = -(Real.pi * τ) + Real.pi by ring,
      theta1_add_pi (Real.pi * τ) h3τ, theta1_add_pi (-(Real.pi * τ)) h3τ,
      theta1_neg (Real.pi * τ) (3 * τ), neg_neg, theta1_pi_mul_tau_three_mul hτ]
    have hsin : Complex.exp (2 * Complex.I * (Real.pi / 3)) -
          Complex.exp (-2 * Complex.I * (Real.pi / 3)) = Complex.I * (Real.sqrt 3 : ℂ) := by
      have he1 : Complex.exp (2 * Complex.I * (Real.pi / 3)) =
          Complex.cos (2 * Real.pi / 3) + Complex.sin (2 * Real.pi / 3) * Complex.I := by
        rw [show 2 * Complex.I * ((Real.pi : ℂ) / 3) = (2 * Real.pi / 3 : ℂ) * Complex.I by ring,
          Complex.exp_mul_I]
      have he2 : Complex.exp (-2 * Complex.I * (Real.pi / 3)) =
          Complex.cos (2 * Real.pi / 3) - Complex.sin (2 * Real.pi / 3) * Complex.I := by
        rw [show -2 * Complex.I * ((Real.pi : ℂ) / 3) = -(2 * Real.pi / 3 : ℂ) * Complex.I by ring,
          Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
      have hsin_val : Complex.sin (2 * Real.pi / 3) = (Real.sqrt 3 : ℂ) / 2 := by
        rw [show (2 * Real.pi / 3 : ℂ) = (((Real.pi - Real.pi / 3 : ℝ) : ℂ)) by push_cast; ring,
          ← Complex.ofReal_sin, Real.sin_pi_sub, Real.sin_pi_div_three]; push_cast; rfl
      rw [he1, he2, hsin_val]; ring
    have hI : -(Complex.I * Complex.I) = 1 := by simp
    calc Complex.exp (2 * Complex.I * (Real.pi / 3)) * (-(Complex.I * qPow τ (-1 / 8) * P₀)) +
          Complex.exp (-2 * Complex.I * (Real.pi / 3)) * (Complex.I * qPow τ (-1 / 8) * P₀)
        = -(Complex.exp (2 * Complex.I * (Real.pi / 3)) -
              Complex.exp (-2 * Complex.I * (Real.pi / 3))) *
            (Complex.I * qPow τ (-1 / 8) * P₀) := by ring
      _ = (-(Complex.I * Complex.I)) * ((Real.sqrt 3 : ℂ) * qPow τ (-1 / 8) * P₀) := by
            rw [hsin]; ring
      _ = _ := by rw [hI, one_mul]
  have hF0_val : F 0 = 3 * ModularForm.eta (3 * τ) ^ 3 / ModularForm.eta τ ^ 3 := by
    have hdN₁ : deriv N₁ 0 = 3 * deriv (fun w ↦ theta1 w (3 * τ)) 0 := by
      have hd : HasDerivAt (fun x ↦ theta1 (3 * x) (3 * τ))
          (deriv (fun w ↦ theta1 w (3 * τ)) (3 * 0) * (3 * 1)) 0 :=
        (differentiable_theta1 h3τ (3 * 0)).hasDerivAt.comp 0 ((hasDerivAt_id 0).const_mul 3)
      change deriv (fun x ↦ theta1 (3 * x) (3 * τ)) 0 = _
      rw [hd.deriv]; simp [mul_comm]
    change toMeromorphicNFOn (fun z ↦ N₁ z / theta1 z τ) Set.univ 0 = _
    rw [hF0, hdN₁, deriv_theta1_zero_eq_two_mul_eta_cube h3τ,
      deriv_theta1_zero_eq_two_mul_eta_cube hτ]
    field_simp [eta_ne_zero hτ]
  have hC_rel := hC (Real.pi / 3) 0
  change F (Real.pi / 3) * G 0 - G (Real.pi / 3) * F 0 =
    C * theta1 (Real.pi / 3 + 0 + 0) τ * theta1 (Real.pi / 3 - 0) τ at hC_rel
  rw [hF_pi3, zero_mul, zero_sub, add_zero, add_zero, sub_zero] at hC_rel
  have hC_rel' := congrArg (· * theta1 (Real.pi / 3) τ) hC_rel
  rw [show -(G (Real.pi / 3) * F 0) * theta1 (Real.pi / 3) τ =
      -(G (Real.pi / 3) * theta1 (Real.pi / 3) τ) * F 0 by ring] at hC_rel'
  have hG_pi3 : G (Real.pi / 3) * theta1 (Real.pi / 3) τ = N₂ (Real.pi / 3) := hG_mul (Real.pi / 3)
  rw [hG_pi3, hN₂_pi3, hF0_val, hθ_pi3] at hC_rel'
  have hsqrt3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hC_eq : C * (qPow τ (1 / 4) * P₀ ^ 2) = -1 := by
    have hden_cancel : C * ((Real.sqrt 3 : ℂ) * ModularForm.eta (3 * τ)) *
          ((Real.sqrt 3 : ℂ) * ModularForm.eta (3 * τ)) *
          ((Real.sqrt 3 : ℂ) * ModularForm.eta (3 * τ)) =
        C * (3 * (Real.sqrt 3 : ℂ) * ModularForm.eta (3 * τ) ^ 3) := by
      calc _ = C * ((Real.sqrt 3 : ℂ) ^ 2 * (Real.sqrt 3 : ℂ) * ModularForm.eta (3 * τ) ^ 3) := by
              ring
        _ = _ := by rw [hsqrt3]
    rw [hden_cancel] at hC_rel'
    have hq_exp : qPow τ (-1 / 8) * qPow τ (1 / 4) = qPow τ (1 / 24) ^ 3 := by
      rw [← qPow_add, qPow_pow]; congr 1; norm_num
    have heta_P₀ : qPow τ (1 / 24) * P₀ = ModularForm.eta τ := by
      dsimp only [P₀]
      rw [eta_eq_qPow_mul_tprod hτ, QSeries.qPochhammerInf_self_eq_tprod (norm_qParam_lt_one hτ)]
    have hcoeff_ne : 3 * (Real.sqrt 3 : ℂ) * ModularForm.eta (3 * τ) ^ 3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))))
        (pow_ne_zero 3 (eta_ne_zero h3τ))
    apply mul_left_cancel₀ hcoeff_ne
    calc 3 * (Real.sqrt 3 : ℂ) * ModularForm.eta (3 * τ) ^ 3 * (C * (qPow τ (1 / 4) * P₀ ^ 2))
        = (C * (3 * (Real.sqrt 3 : ℂ) * ModularForm.eta (3 * τ) ^ 3)) *
            (qPow τ (1 / 4) * P₀ ^ 2) := by ring
      _ = -(3 * (Real.sqrt 3 : ℂ) * ModularForm.eta (3 * τ) ^ 3) *
            ((qPow τ (1 / 24) * P₀) ^ 3 / ModularForm.eta τ ^ 3) := by
          rw [← hC_rel', mul_pow, ← hq_exp]; ring
      _ = -(3 * (Real.sqrt 3 : ℂ) * ModularForm.eta (3 * τ) ^ 3) *
            (ModularForm.eta τ ^ 3 / ModularForm.eta τ ^ 3) := by rw [heta_P₀]
      _ = 3 * (Real.sqrt 3 : ℂ) * ModularForm.eta (3 * τ) ^ 3 * (-1) := by
          rw [div_self (pow_ne_zero 3 (eta_ne_zero hτ)), mul_one]; ring
  have hxy := hC x y
  change F x * G y - G x * F y = C * theta1 (x + y + 0) τ * theta1 (x - y) τ at hxy
  rw [add_zero] at hxy
  have hxy_mul :=
    congrArg (fun u ↦ (qPow τ (1 / 4) * P₀ ^ 2) * (u * (theta1 x τ * theta1 y τ))) hxy
  have hFx : F x * theta1 x τ = N₁ x := hF_mul x
  have hFy : F y * theta1 y τ = N₁ y := hF_mul y
  have hGx : G x * theta1 x τ = N₂ x := hG_mul x
  have hGy : G y * theta1 y τ = N₂ y := hG_mul y
  rw [show (qPow τ (1 / 4) * P₀ ^ 2) * ((F x * G y - G x * F y) * (theta1 x τ * theta1 y τ)) =
      (qPow τ (1 / 4) * P₀ ^ 2) *
        ((F x * theta1 x τ) * (G y * theta1 y τ) - (F y * theta1 y τ) * (G x * theta1 x τ)) by ring,
    hFx, hFy, hGx, hGy,
    show (qPow τ (1 / 4) * P₀ ^ 2) *
        (C * theta1 (x + y) τ * theta1 (x - y) τ * (theta1 x τ * theta1 y τ)) =
      (C * (qPow τ (1 / 4) * P₀ ^ 2)) *
        (theta1 x τ * theta1 y τ * theta1 (x + y) τ * theta1 (x - y) τ) by ring,
    hC_eq] at hxy_mul
  dsimp only [N₁, N₂, P₀] at hxy_mul
  linear_combination -hxy_mul

end Papers.arxiv_2012_01670
