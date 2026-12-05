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

public import Papers.arxiv_2012_01670.QuotientDecomposition

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Odd-Multiplier Jacobi Theta Decomposition Identities

This module formalizes in Lean under standard Lean axioms the odd-multiplier Jacobi theta quotient
decomposition identities and finite-sum evaluations from Section 3 (Theorems 3.4--3.7 and
Equations (3.13), (3.15), (3.16), and (3.19)) of Zhi-Guo Liu, *Kronecker theta function and a
decomposition theorem for theta functions I* (`arXiv:2012.01670`), together with the repaired
statement and genuine-carrier counterexample for the extraneous denominator factor in Theorem 3.7.

## Main declarations

- `Papers.arxiv_2012_01670.isCompleteModPeriodZeroFamily_theta1_natCast_mul_natCast_mul_tau`,
  `Papers.arxiv_2012_01670.deriv_theta1_natCast_mul_at_pi_div_natCast`: complete
  `periodLattice τ`-inequivalent zero family `k ↦ kπ / n` and derivative evaluations for
  `z ↦ θ₁(nz | nτ)`.
- `Papers.arxiv_2012_01670.isCompleteModPeriodZeroFamily_theta1_tau_div_natCast`,
  `Papers.arxiv_2012_01670.deriv_theta1_tau_div_natCast_at_pi_mul_tau_div_natCast`: complete
  `periodLattice τ`-inequivalent zero family `k ↦ kπτ / n` and derivative evaluations for
  `z ↦ θ₁(z | τ/n)`.
- `Papers.arxiv_2012_01670.odd_theta1_pow_nat_mul_tau_sum`,
  `Papers.arxiv_2012_01670.odd_sum_neg_one_pow_exp_mul_theta1_pow_eq_zero`: odd-power `θ₁`
  decomposition at modulus `nτ` and its alternating finite-sum specialization at `y = πτ`.
- `Papers.arxiv_2012_01670.odd_theta3_div_theta1_nat_mul_tau_sum`,
  `Papers.arxiv_2012_01670.odd_theta4_div_theta1_nat_mul_tau_sum`,
  `Papers.arxiv_2012_01670.odd_theta1_div_theta3_nat_mul_tau_sum`: `θ₃ / θ₁` decomposition at
  modulus `nτ` and its half-period specializations in `θ₄ / θ₁` and `θ₁ / θ₃`.
- `Papers.arxiv_2012_01670.odd_theta1_tau_div_nat_sum`: `θ₁` decomposition at modulus `τ / n`.
- `Papers.arxiv_2012_01670.odd_theta1_pow_tau_div_nat_sum`,
  `Papers.arxiv_2012_01670.odd_theta1_pow_tau_div_nat_source_lhs_ne_rhs`,
  `Papers.arxiv_2012_01670.odd_sum_neg_one_pow_theta1_pow_mul_qPow_eq_zero`: odd-power `θ₁`
  decomposition at modulus `τ / n`, counterexample refuting the extraneous denominator factor
  `θ₁(y/n | τ/n)` at `n = 1, τ = i, z = π/4, y = π/4`, and alternating finite-sum specialization
  at `y = π`.

## Source correspondence

- `main.tex`, Section 3:
  - Theorem 3.4 (, , lines 453--462):
    `odd_theta1_pow_nat_mul_tau_sum`.
  - Equation (3.13) (, lines 463--467):
    `odd_sum_neg_one_pow_exp_mul_theta1_pow_eq_zero`.
  - Theorem 3.5 (, , lines 469--477):
    `odd_theta3_div_theta1_nat_mul_tau_sum`.
  - Equation (3.15) (, lines 479--484):
    `odd_theta4_div_theta1_nat_mul_tau_sum`.
  - Equation (3.16) (, lines 486--491):
    `odd_theta1_div_theta3_nat_mul_tau_sum`.
  - Theorem 3.6 (, , lines 494--517):
    `isCompleteModPeriodZeroFamily_theta1_tau_div_natCast`,
    `deriv_theta1_tau_div_natCast_at_pi_mul_tau_div_natCast`, `odd_theta1_tau_div_nat_sum`.
  - Theorem 3.7 (, , lines 519--530):
    `odd_theta1_pow_tau_div_nat_sum`, `odd_theta1_pow_tau_div_nat_source_lhs_ne_rhs`.
  - Equation (3.19) (, lines 531--534):
    `odd_sum_neg_one_pow_theta1_pow_mul_qPow_eq_zero`.

## Formalization Notes

- In Theorem 3.7 (, Eq. , line 526 of
  `arXiv:2012.01670`), the left-hand denominator prints `\theta_1'(0 \mid \tau)\,
  \theta_1(z \mid \tau/n)\,\theta_1(y/n \mid \tau/n)` with an extraneous factor
  `\theta_1(y/n \mid \tau/n)` carried over from Theorem 3.6; for
  `F(z) = \theta_1^n(z + y/n \mid \tau)` and `G(z) = \theta_1(z \mid \tau/n)`,
  `F(k\pi\tau/n) = \theta_1^n((y + k\pi\tau)/n \mid \tau)` already appears uncancelled on the
  right-hand side, so the left-hand denominator is
  `\theta_1'(0 \mid \tau)\,\theta_1(z \mid \tau/n)`. The printed equation is refuted at
  `n = 1, \tau = i, z = \pi/4, y = \pi/4` (with all denominators nonzero) by
  `odd_theta1_pow_tau_div_nat_source_lhs_ne_rhs`, and the repaired identity is proved in
  `odd_theta1_pow_tau_div_nat_sum` (from which Eq.  follows cleanly at
  `y = \pi`, where `\theta_1(\pi/n \mid \tau/n)` at `n = 1` would vanish).
-/

public section

namespace Papers.arxiv_2012_01670

/-! ### 1. Complete Zero Families and Lattice-Scaled Derivatives -/

private lemma im_natCast_mul_pos {τ : ℂ} (hτ : 0 < τ.im) {n : ℕ} (hn : 0 < n) :
    0 < ((n : ℂ) * τ).im := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcast : ((n : ℂ) * τ).im = (n : ℝ) * τ.im := by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast, Complex.im_ofReal_mul]
  rw [hcast]
  exact mul_pos hn' hτ

private lemma im_div_natCast_pos {τ : ℂ} (hτ : 0 < τ.im) {n : ℕ} (hn : 0 < n) :
    0 < (τ / (n : ℂ)).im := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcast : (τ / (n : ℂ)).im = τ.im / (n : ℝ) := by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
  rw [hcast]
  exact div_pos hτ hn'

private lemma deriv_theta1_natCast_mul_eq {τ : ℂ} (hτ : 0 < τ.im) {n : ℕ} (hn : 0 < n) (z : ℂ) :
    deriv (fun w ↦ theta1 ((n : ℂ) * w) ((n : ℂ) * τ)) z =
      (n : ℂ) * deriv (fun u ↦ theta1 u ((n : ℂ) * τ)) ((n : ℂ) * z) := by
  have hnτ := im_natCast_mul_pos hτ hn
  have hin : HasDerivAt (fun w : ℂ ↦ (n : ℂ) * w) (n : ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (n : ℂ)
  have hcomp := (differentiable_theta1 hnτ ((n : ℂ) * z)).hasDerivAt.comp z hin
  simpa only [Function.comp_def, mul_comm _ (n : ℂ)] using hcomp.deriv

private lemma deriv_theta1_natCast_mul_ne_zero_of_eq_zero {τ : ℂ} (hτ : 0 < τ.im) {n : ℕ}
    (hn : 0 < n) {w : ℂ} (hw : theta1 ((n : ℂ) * w) ((n : ℂ) * τ) = 0) :
    deriv (fun z ↦ theta1 ((n : ℂ) * z) ((n : ℂ) * τ)) w ≠ 0 := by
  have hnτ := im_natCast_mul_pos hτ hn
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [deriv_theta1_natCast_mul_eq hτ hn w]
  exact mul_ne_zero hn0
    (deriv_theta1_ne_zero_of_mem_periodLattice hnτ ((theta1_eq_zero_iff _ hnτ).mp hw))

/-- For $\mathrm{Im}\,\tau > 0$ and $n > 0$, the points $a_k = k\pi / n$ ($0 \le k < n$) form a
complete system of pairwise $\Lambda$-inequivalent zeros of $z \mapsto \theta_1(nz \mid n\tau)$. -/
theorem isCompleteModPeriodZeroFamily_theta1_natCast_mul_natCast_mul_tau {τ : ℂ} {n : ℕ}
    (hτ : 0 < τ.im) (hn : 0 < n) :
    IsCompleteModPeriodZeroFamily τ (fun z ↦ theta1 ((n : ℂ) * z) ((n : ℂ) * τ))
      (fun k : Fin n ↦ (k.1 : ℂ) * Real.pi / (n : ℂ)) := by
  have hnτ := im_natCast_mul_pos hτ hn
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnZ_pos : (0 : ℤ) < n := Nat.cast_pos.mpr hn
  refine ⟨?_, ?_, ?_⟩
  · intro k
    rw [theta1_eq_zero_iff _ hnτ, mem_periodLattice_iff]
    refine ⟨k.1, 0, ?_⟩
    push_cast
    field_simp [hn0]
    ring
  · intro i j hij heq
    rw [ModPeriodEquiv_iff, mem_periodLattice_iff] at heq
    obtain ⟨m, r, hmr⟩ := heq
    have hlin : (-(r : ℝ)) • (piPeriodPair τ hτ).ω₁ +
        (((i.1 : ℝ) - (j.1 : ℝ)) / (n : ℝ) - (m : ℝ)) • (piPeriodPair τ hτ).ω₂ = 0 := by
      simp only [piPeriodPair_ω₁, piPeriodPair_ω₂, Complex.real_smul]
      push_cast
      linear_combination hmr
    obtain ⟨_, hm0⟩ := LinearIndependent.pair_iff.mp (piPeriodPair τ hτ).indep _ _ hlin
    have hdiv : ((i.1 : ℝ) - (j.1 : ℝ)) / (n : ℝ) = (m : ℝ) := sub_eq_zero.mp hm0
    have hmulR : (i.1 : ℝ) - (j.1 : ℝ) = (m : ℝ) * (n : ℝ) :=
      (div_eq_iff hnR).mp hdiv
    have hmulZ : (i.1 : ℤ) - (j.1 : ℤ) = m * (n : ℤ) := by exact_mod_cast hmulR
    have hi : (i.1 : ℤ) < n := Nat.cast_lt.mpr i.2
    have hj : (j.1 : ℤ) < n := Nat.cast_lt.mpr j.2
    have hi0 : (0 : ℤ) ≤ i.1 := Nat.cast_nonneg i.1
    have hj0 : (0 : ℤ) ≤ j.1 := Nat.cast_nonneg j.1
    have hm_zero : m = 0 := by nlinarith
    rw [hm_zero, zero_mul, sub_eq_zero] at hmulZ
    exact hij (Fin.ext (Nat.cast_injective hmulZ))
  · intro w hw
    rw [theta1_eq_zero_iff _ hnτ, mem_periodLattice_iff] at hw
    obtain ⟨M, R, hMR⟩ := hw
    set q : ℤ := M / (n : ℤ)
    set rem : ℤ := M % (n : ℤ)
    have hrem0 : 0 ≤ rem := Int.emod_nonneg M hnZ_pos.ne'
    have hrem_lt : rem < n := Int.emod_lt_of_pos M hnZ_pos
    have hM_eq : M = (n : ℤ) * q + rem := (Int.mul_ediv_add_emod M (n : ℤ)).symm
    let k : Fin n := ⟨rem.toNat, by omega⟩
    have hkZ : (k.1 : ℤ) = rem := Int.toNat_of_nonneg hrem0
    have hkC : (k.1 : ℂ) = (rem : ℂ) := by exact_mod_cast hkZ
    refine ⟨k, ?_⟩
    rw [ModPeriodEquiv_iff, mem_periodLattice_iff]
    refine ⟨q, R, ?_⟩
    have hMC : (M : ℂ) = (n : ℂ) * (q : ℂ) + (rem : ℂ) := by exact_mod_cast hM_eq
    have hdiv_cancel : (n : ℂ) * ((rem : ℂ) * Real.pi / (n : ℂ)) = (rem : ℂ) * Real.pi :=
      mul_div_cancel₀ _ hn0
    apply mul_left_cancel₀ hn0
    dsimp only
    rw [hkC]
    linear_combination hMR - hdiv_cancel + (Real.pi : ℂ) * hMC

/-- Evaluation of the derivative of $z \mapsto \theta_1(nz \mid n\tau)$ at $z = k\pi / n$:
$\frac{d}{dz}[\theta_1(nz \mid n\tau)]_{z = k\pi/n} = (-1)^k n\,\theta_1'(0 \mid n\tau)$. -/
theorem deriv_theta1_natCast_mul_at_pi_div_natCast {τ : ℂ} {n : ℕ} (hτ : 0 < τ.im) (hn : 0 < n)
    (k : ℕ) :
    deriv (fun z ↦ theta1 ((n : ℂ) * z) ((n : ℂ) * τ)) ((k : ℂ) * Real.pi / (n : ℂ)) =
      (-1 : ℂ) ^ k * (n : ℂ) * deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 := by
  have hnτ := im_natCast_mul_pos hτ hn
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [deriv_theta1_natCast_mul_eq hτ hn,
    show (n : ℂ) * ((k : ℂ) * Real.pi / (n : ℂ)) =
      ((k : ℤ) : ℂ) * Real.pi + ((0 : ℤ) : ℂ) * Real.pi * ((n : ℂ) * τ) by
      push_cast; field_simp [hn0]; ring,
    deriv_theta1_int_mul_pi_add_int_mul_pi_tau hnτ (k : ℤ) 0]
  simp only [add_zero, zpow_natCast, Int.cast_zero, neg_zero, zero_pow two_ne_zero, zero_div,
    qPow_zero, mul_one]
  ring

private lemma deriv_theta1_tau_div_natCast_ne_zero_of_eq_zero {τ : ℂ} (hτ : 0 < τ.im) {n : ℕ}
    (hn : 0 < n) {w : ℂ} (hw : theta1 w (τ / (n : ℂ)) = 0) :
    deriv (fun z ↦ theta1 z (τ / (n : ℂ))) w ≠ 0 := by
  have hτn := im_div_natCast_pos hτ hn
  exact deriv_theta1_ne_zero_of_mem_periodLattice hτn ((theta1_eq_zero_iff w hτn).mp hw)

/-- For $\mathrm{Im}\,\tau > 0$ and $n > 0$, the points $b_k = k\pi\tau / n$ ($0 \le k < n$) form a
complete system of pairwise $\Lambda$-inequivalent zeros of $z \mapsto \theta_1(z \mid \tau / n)$.
-/
theorem isCompleteModPeriodZeroFamily_theta1_tau_div_natCast {τ : ℂ} {n : ℕ}
    (hτ : 0 < τ.im) (hn : 0 < n) :
    IsCompleteModPeriodZeroFamily τ (fun z ↦ theta1 z (τ / (n : ℂ)))
      (fun k : Fin n ↦ (k.1 : ℂ) * Real.pi * τ / (n : ℂ)) := by
  have hτn := im_div_natCast_pos hτ hn
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnZ_pos : (0 : ℤ) < n := Nat.cast_pos.mpr hn
  refine ⟨?_, ?_, ?_⟩
  · intro k
    rw [theta1_eq_zero_iff _ hτn, mem_periodLattice_iff]
    refine ⟨0, k.1, ?_⟩
    push_cast
    ring
  · intro i j hij heq
    rw [ModPeriodEquiv_iff, mem_periodLattice_iff] at heq
    obtain ⟨m, r, hmr⟩ := heq
    have hlin : (((i.1 : ℝ) - (j.1 : ℝ)) / (n : ℝ) - (r : ℝ)) • (piPeriodPair τ hτ).ω₁ +
        (-(m : ℝ)) • (piPeriodPair τ hτ).ω₂ = 0 := by
      simp only [piPeriodPair_ω₁, piPeriodPair_ω₂, Complex.real_smul]
      push_cast
      linear_combination hmr
    obtain ⟨hr0, _⟩ := LinearIndependent.pair_iff.mp (piPeriodPair τ hτ).indep _ _ hlin
    have hdiv : ((i.1 : ℝ) - (j.1 : ℝ)) / (n : ℝ) = (r : ℝ) := sub_eq_zero.mp hr0
    have hmulR : (i.1 : ℝ) - (j.1 : ℝ) = (r : ℝ) * (n : ℝ) :=
      (div_eq_iff hnR).mp hdiv
    have hmulZ : (i.1 : ℤ) - (j.1 : ℤ) = r * (n : ℤ) := by exact_mod_cast hmulR
    have hi : (i.1 : ℤ) < n := Nat.cast_lt.mpr i.2
    have hj : (j.1 : ℤ) < n := Nat.cast_lt.mpr j.2
    have hi0 : (0 : ℤ) ≤ i.1 := Nat.cast_nonneg i.1
    have hj0 : (0 : ℤ) ≤ j.1 := Nat.cast_nonneg j.1
    have hr_zero : r = 0 := by nlinarith
    rw [hr_zero, zero_mul, sub_eq_zero] at hmulZ
    exact hij (Fin.ext (Nat.cast_injective hmulZ))
  · intro w hw
    rw [theta1_eq_zero_iff _ hτn, mem_periodLattice_iff] at hw
    obtain ⟨M, R, hMR⟩ := hw
    set q : ℤ := R / (n : ℤ)
    set rem : ℤ := R % (n : ℤ)
    have hrem0 : 0 ≤ rem := Int.emod_nonneg R hnZ_pos.ne'
    have hrem_lt : rem < n := Int.emod_lt_of_pos R hnZ_pos
    have hR_eq : R = (n : ℤ) * q + rem := (Int.mul_ediv_add_emod R (n : ℤ)).symm
    let k : Fin n := ⟨rem.toNat, by omega⟩
    have hkZ : (k.1 : ℤ) = rem := Int.toNat_of_nonneg hrem0
    have hkC : (k.1 : ℂ) = (rem : ℂ) := by exact_mod_cast hkZ
    refine ⟨k, ?_⟩
    rw [ModPeriodEquiv_iff, mem_periodLattice_iff]
    refine ⟨M, q, ?_⟩
    have hRC : (R : ℂ) = (n : ℂ) * (q : ℂ) + (rem : ℂ) := by exact_mod_cast hR_eq
    have hdiv_cancel : (n : ℂ) * ((rem : ℂ) * Real.pi * τ / (n : ℂ)) = (rem : ℂ) * Real.pi * τ :=
      mul_div_cancel₀ _ hn0
    apply mul_left_cancel₀ hn0
    dsimp only
    rw [hkC]
    have hMR' : (n : ℂ) * w = (n : ℂ) * (M : ℂ) * Real.pi + (R : ℂ) * Real.pi * τ := by
      rw [hMR]
      field_simp [hn0]
    linear_combination hMR' - hdiv_cancel + (Real.pi : ℂ) * τ * hRC

/-- Evaluation of the derivative of $z \mapsto \theta_1(z \mid \tau / n)$ at $z = k\pi\tau / n$:
$\theta_1'(k\pi\tau / n \mid \tau / n) = (-1)^k q^{-k^2/(2n)}\,\theta_1'(0 \mid \tau / n)$. -/
theorem deriv_theta1_tau_div_natCast_at_pi_mul_tau_div_natCast {τ : ℂ} {n : ℕ}
    (hτ : 0 < τ.im) (hn : 0 < n) (k : ℕ) :
    deriv (fun z ↦ theta1 z (τ / (n : ℂ))) ((k : ℂ) * Real.pi * τ / (n : ℂ)) =
      (-1 : ℂ) ^ k * qPow τ (-((k : ℂ) ^ 2 / (2 * (n : ℂ)))) *
        deriv (fun w ↦ theta1 w (τ / (n : ℂ))) 0 := by
  have hτn := im_div_natCast_pos hτ hn
  rw [show (k : ℂ) * Real.pi * τ / (n : ℂ) =
      ((0 : ℤ) : ℂ) * Real.pi + ((k : ℤ) : ℂ) * Real.pi * (τ / (n : ℂ)) by
      push_cast; ring,
    deriv_theta1_int_mul_pi_add_int_mul_pi_tau hτn 0 (k : ℤ)]
  simp only [zero_add, zpow_natCast, Int.cast_natCast]
  congr 2
  rw [qPow_def, qPow_def]
  congr 1
  ring

private lemma theta1_sub_pi_div_nat_ne_zero {τ z : ℂ} {n : ℕ} (hτ : 0 < τ.im) (hn : 0 < n)
    (hz : theta1 ((n : ℂ) * z) ((n : ℂ) * τ) ≠ 0) (k : ℕ) :
    theta1 (z - (k : ℂ) * Real.pi / (n : ℂ)) τ ≠ 0 := by
  intro h0
  have hnτ := im_natCast_mul_pos hτ hn
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [theta1_eq_zero_iff _ hτ, mem_periodLattice_iff] at h0
  obtain ⟨m, r, hmr⟩ := h0
  apply hz
  rw [theta1_eq_zero_iff _ hnτ, mem_periodLattice_iff]
  refine ⟨(n : ℤ) * m + (k : ℤ), r, ?_⟩
  push_cast
  have hmul : (n : ℂ) * (z - (k : ℂ) * Real.pi / (n : ℂ)) = (n : ℂ) * z - (k : ℂ) * Real.pi := by
    field_simp [hn0]
  linear_combination (n : ℂ) * hmr - hmul

private lemma theta1_sub_pi_mul_tau_div_nat_ne_zero {τ z : ℂ} {n : ℕ} (hτ : 0 < τ.im) (hn : 0 < n)
    (hz : theta1 z (τ / (n : ℂ)) ≠ 0) (k : ℕ) :
    theta1 (z - (k : ℂ) * Real.pi * τ / (n : ℂ)) τ ≠ 0 := by
  intro h0
  have hτn := im_div_natCast_pos hτ hn
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [theta1_eq_zero_iff _ hτ, mem_periodLattice_iff] at h0
  obtain ⟨m, r, hmr⟩ := h0
  apply hz
  rw [theta1_eq_zero_iff _ hτn, mem_periodLattice_iff]
  refine ⟨m, (n : ℤ) * r + (k : ℤ), ?_⟩
  push_cast
  field_simp [hn0] at hmr ⊢
  linear_combination hmr

/-! ### 2. Odd-Power $\theta_1$ Decomposition at Modulus $n\tau$ -/

private lemma theta1_pow_odd_pi_shift {τ y : ℂ} {n : ℕ} (hτ : 0 < τ.im) (hn : Odd n) (w : ℂ) :
    theta1 (w + y / (n : ℂ)) τ ^ n = (-1 : ℂ) * theta1 (w + Real.pi + y / (n : ℂ)) τ ^ n := by
  rw [show w + Real.pi + y / (n : ℂ) = (w + y / (n : ℂ)) + Real.pi by ring,
    theta1_add_pi _ hτ, neg_pow, hn.neg_one_pow]
  ring

private lemma theta1_pow_odd_tau_shift {τ y : ℂ} {n : ℕ} (hτ : 0 < τ.im) (hn : Odd n) (w : ℂ) :
    theta1 (w + y / (n : ℂ)) τ ^ n =
      (-qPow τ ((n : ℂ) / 2) * Complex.exp (2 * Complex.I * (n : ℂ) * w)) *
        Complex.exp (2 * Complex.I * y) *
        theta1 (w + Real.pi * τ + y / (n : ℂ)) τ ^ n := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.pos.ne'
  rw [show w + Real.pi * τ + y / (n : ℂ) = (w + y / (n : ℂ)) + Real.pi * τ by ring,
    theta1_eq_neg_qPow_mul_exp_mul_add_pi_mul_tau (w + y / (n : ℂ)) hτ,
    mul_pow, mul_pow, neg_pow, hn.neg_one_pow, qPow_pow, ← Complex.exp_nat_mul]
  have hq : qPow τ ((n : ℂ) * (1 / 2)) = qPow τ ((n : ℂ) / 2) := by
    congr 1; ring
  have hexp : Complex.exp ((n : ℂ) * (2 * Complex.I * (w + y / (n : ℂ)))) =
      Complex.exp (2 * Complex.I * (n : ℂ) * w) * Complex.exp (2 * Complex.I * y) := by
    rw [← Complex.exp_add]
    congr 1
    field_simp [hn0]
  rw [hq, hexp]
  ring

private lemma theta1_natCast_mul_odd_pi_shift {τ : ℂ} {n : ℕ} (hτ : 0 < τ.im) (hn : Odd n)
    (w : ℂ) :
    theta1 ((n : ℂ) * w) ((n : ℂ) * τ) =
      (-1 : ℂ) * theta1 ((n : ℂ) * (w + Real.pi)) ((n : ℂ) * τ) := by
  have hnτ := im_natCast_mul_pos hτ hn.pos
  have hshift := theta1_add_int_mul_pi_add_int_mul_pi_tau ((n : ℂ) * w) hnτ (n : ℤ) 0
  simp only [Int.cast_natCast, Int.cast_zero, zero_mul, mul_zero, add_zero, zpow_natCast,
    hn.neg_one_pow, neg_zero, zero_pow two_ne_zero, zero_div, qPow_zero, mul_one,
    Complex.exp_zero] at hshift
  rw [show (n : ℂ) * (w + Real.pi) = (n : ℂ) * w + (n : ℂ) * Real.pi by ring, hshift]
  ring

private lemma theta1_natCast_mul_tau_shift {τ : ℂ} {n : ℕ} (hτ : 0 < τ.im) (hn : 0 < n)
    (w : ℂ) :
    theta1 ((n : ℂ) * w) ((n : ℂ) * τ) =
      (-qPow τ ((n : ℂ) / 2) * Complex.exp (2 * Complex.I * (n : ℂ) * w)) *
        theta1 ((n : ℂ) * (w + Real.pi * τ)) ((n : ℂ) * τ) := by
  have hnτ := im_natCast_mul_pos hτ hn
  rw [show (n : ℂ) * (w + Real.pi * τ) = (n : ℂ) * w + Real.pi * ((n : ℂ) * τ) by ring,
    theta1_eq_neg_qPow_mul_exp_mul_add_pi_mul_tau ((n : ℂ) * w) hnτ, qPow_mul_tau,
    show (n : ℂ) * (1 / 2) = (n : ℂ) / 2 by ring,
    show 2 * Complex.I * ((n : ℂ) * w) = 2 * Complex.I * (n : ℂ) * w by ring]

/-- Odd-power $\theta_1$ decomposition at modulus $n\tau$: for $\mathrm{Im}\,\tau > 0$, odd
$n \in \mathbb{N}$, and $\theta_1(nz \mid n\tau) \neq 0$,
$$\frac{n\,\theta_1'(0 \mid n\tau)\,\theta_1(z + y/n \mid \tau)^n\,\theta_1(y \mid \tau)}
       {\theta_1'(0 \mid \tau)\,\theta_1(nz \mid n\tau)}
  = \sum_{k=0}^{n-1} (-1)^k
      \frac{\theta_1(z + y - k\pi/n \mid \tau)\,\theta_1((y + k\pi)/n \mid \tau)^n}
           {\theta_1(z - k\pi/n \mid \tau)}.$$ -/
theorem odd_theta1_pow_nat_mul_tau_sum {τ z y : ℂ} {n : ℕ} (hτ : 0 < τ.im) (hn : Odd n)
    (hz : theta1 ((n : ℂ) * z) ((n : ℂ) * τ) ≠ 0) :
    (n : ℂ) * deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 *
        theta1 (z + y / (n : ℂ)) τ ^ n * theta1 y τ /
        (deriv (fun w ↦ theta1 w τ) 0 * theta1 ((n : ℂ) * z) ((n : ℂ) * τ)) =
      ∑ k ∈ Finset.range n, (-1 : ℂ) ^ k *
        (theta1 (z + y - (k : ℂ) * Real.pi / (n : ℂ)) τ *
          theta1 ((y + (k : ℂ) * Real.pi) / (n : ℂ)) τ ^ n /
          theta1 (z - (k : ℂ) * Real.pi / (n : ℂ)) τ) := by
  have hn_pos : 0 < n := hn.pos
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hnτ := im_natCast_mul_pos hτ hn_pos
  have hd0 : deriv (fun w ↦ theta1 w τ) 0 ≠ 0 := deriv_theta1_zero_ne_zero hτ
  have hdn0 : deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 ≠ 0 := deriv_theta1_zero_ne_zero hnτ
  let F : ℂ → ℂ := fun w ↦ theta1 (w + y / (n : ℂ)) τ ^ n
  let G : ℂ → ℂ := fun w ↦ theta1 ((n : ℂ) * w) ((n : ℂ) * τ)
  let a : Fin n → ℂ := fun k ↦ (k.1 : ℂ) * Real.pi / (n : ℂ)
  have hF : Differentiable ℂ F :=
    ((differentiable_theta1 hτ).comp (differentiable_id.add_const (y / (n : ℂ)))).pow n
  have hG : Differentiable ℂ G :=
    (differentiable_theta1 hnτ).comp ((differentiable_const (n : ℂ)).mul differentiable_id)
  have hc₂ : ∀ w : ℂ, -qPow τ ((n : ℂ) / 2) * Complex.exp (2 * Complex.I * (n : ℂ) * w) ≠ 0 :=
    fun w ↦ mul_ne_zero (neg_ne_zero.mpr (qPow_ne_zero _ _)) (Complex.exp_ne_zero _)
  have hdec := theta1_quotient_decomposition_general (y := y) hτ hF hG
    (neg_ne_zero.mpr one_ne_zero) hc₂
    (theta1_pow_odd_pi_shift hτ hn) (theta1_pow_odd_tau_shift hτ hn)
    (theta1_natCast_mul_odd_pi_shift hτ hn) (theta1_natCast_mul_tau_shift hτ hn_pos)
    (fun w hw ↦ deriv_theta1_natCast_mul_ne_zero_of_eq_zero hτ hn_pos hw)
    (isCompleteModPeriodZeroFamily_theta1_natCast_mul_natCast_mul_tau hτ hn_pos) hz
  have hlhs : (n : ℂ) * deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 *
        theta1 (z + y / (n : ℂ)) τ ^ n * theta1 y τ /
        (deriv (fun w ↦ theta1 w τ) 0 * theta1 ((n : ℂ) * z) ((n : ℂ) * τ)) =
      (n : ℂ) * deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 *
        (F z * theta1 y τ / (deriv (fun w ↦ theta1 w τ) 0 * G z)) := by
    dsimp only [F, G]
    ring
  rw [hlhs, hdec, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hzk : theta1 (z - (k.1 : ℂ) * Real.pi / (n : ℂ)) τ ≠ 0 :=
    theta1_sub_pi_div_nat_ne_zero hτ hn_pos hz k.1
  have hsign : (-1 : ℂ) ^ k.1 ≠ 0 := pow_ne_zero k.1 (by norm_num)
  have hsign_sq : (-1 : ℂ) ^ k.1 * (-1 : ℂ) ^ k.1 = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hG' : deriv G (a k) =
      (-1 : ℂ) ^ k.1 * (n : ℂ) * deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 :=
    deriv_theta1_natCast_mul_at_pi_div_natCast hτ hn_pos k.1
  have hFa : F (a k) = theta1 ((y + (k.1 : ℂ) * Real.pi) / (n : ℂ)) τ ^ n := by
    dsimp only [F, a]
    congr 2
    ring
  dsimp only [a] at hG' ⊢
  rw [hFa, hG', mul_div_assoc', mul_div_assoc',
    div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hsign hn0) hdn0) hzk) hzk]
  linear_combination -(n : ℂ) * deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 *
    theta1 (z + y - (k.1 : ℂ) * Real.pi / (n : ℂ)) τ *
    theta1 ((y + (k.1 : ℂ) * Real.pi) / (n : ℂ)) τ ^ n *
    theta1 (z - (k.1 : ℂ) * Real.pi / (n : ℂ)) τ * hsign_sq

/-- Finite alternating odd-power sum identity for $\theta_1$ at $(k\pi + \pi\tau) / n$: for
$\mathrm{Im}\,\tau > 0$ and odd $n \in \mathbb{N}$,
$$\sum_{k=0}^{n-1} (-1)^k e^{2k\pi i / n}
    \theta_1\!\left(\frac{k\pi + \pi\tau}{n} \,\middle|\, \tau\right)^n = 0.$$ -/
theorem odd_sum_neg_one_pow_exp_mul_theta1_pow_eq_zero {τ : ℂ} {n : ℕ}
    (hτ : 0 < τ.im) (hn : Odd n) :
    ∑ k ∈ Finset.range n, (-1 : ℂ) ^ k *
        Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I / (n : ℂ)) *
        theta1 (((k : ℂ) * Real.pi + Real.pi * τ) / (n : ℂ)) τ ^ n = 0 := by
  have hn_pos : 0 < n := hn.pos
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hnτ := im_natCast_mul_pos hτ hn_pos
  set z : ℂ := Real.pi / (2 * (n : ℂ))
  have hnz : (n : ℂ) * z = 0 + Real.pi / 2 := by
    dsimp only [z]
    field_simp [hn0]
    ring
  have hz : theta1 ((n : ℂ) * z) ((n : ℂ) * τ) ≠ 0 := by
    rw [hnz, theta1_add_pi_div_two_all]
    exact theta2_zero_ne_zero hnτ
  have hid := odd_theta1_pow_nat_mul_tau_sum (y := Real.pi * τ) hτ hn hz
  have hy0 : theta1 (Real.pi * τ) τ = 0 := by
    simpa using theta1_add_pi_mul_tau 0 hτ
  rw [hy0, mul_zero, zero_div] at hid
  set C : ℂ := -qPow τ (-1 / 2) * Complex.exp (-2 * Complex.I * z)
  have hC : C ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (qPow_ne_zero _ _)) (Complex.exp_ne_zero _)
  have hrhs : (∑ k ∈ Finset.range n, (-1 : ℂ) ^ k *
        (theta1 (z + Real.pi * τ - (k : ℂ) * Real.pi / (n : ℂ)) τ *
          theta1 ((Real.pi * τ + (k : ℂ) * Real.pi) / (n : ℂ)) τ ^ n /
          theta1 (z - (k : ℂ) * Real.pi / (n : ℂ)) τ)) =
      C * ∑ k ∈ Finset.range n, (-1 : ℂ) ^ k *
        Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I / (n : ℂ)) *
        theta1 (((k : ℂ) * Real.pi + Real.pi * τ) / (n : ℂ)) τ ^ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    set u : ℂ := z - (k : ℂ) * Real.pi / (n : ℂ)
    have hu : theta1 u τ ≠ 0 := theta1_sub_pi_div_nat_ne_zero hτ hn_pos hz k
    have hshift : theta1 (z + Real.pi * τ - (k : ℂ) * Real.pi / (n : ℂ)) τ =
        C * Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I / (n : ℂ)) * theta1 u τ := by
      rw [show z + Real.pi * τ - (k : ℂ) * Real.pi / (n : ℂ) = u + Real.pi * τ by dsimp [u]; ring,
        theta1_add_pi_mul_tau u hτ]
      dsimp only [C, u]
      have hexp : Complex.exp (-2 * Complex.I * (z - (k : ℂ) * Real.pi / (n : ℂ))) =
          Complex.exp (-2 * Complex.I * z) *
            Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I / (n : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      rw [hexp]
      ring
    rw [hshift, show Real.pi * τ + (k : ℂ) * Real.pi = (k : ℂ) * Real.pi + Real.pi * τ by ring]
    field_simp [hu]
  rw [hrhs] at hid
  exact (mul_eq_zero.mp hid.symm).resolve_left hC

/-! ### 3. Odd-Multiplier $\theta_3 / \theta_1$, $\theta_4 / \theta_1$, and $\theta_1 / \theta_3$
Identities at Modulus $n\tau$ -/

/-- Odd-multiplier $\theta_3 / \theta_1$ decomposition at modulus $n\tau$: for
$\mathrm{Im}\,\tau > 0$, odd $n \in \mathbb{N}$, $m \in \mathbb{Z}$,
$\theta_3(y + m\pi\tau \mid n\tau) \neq 0$, and $\theta_1(nz \mid n\tau) \neq 0$,
$$e^{2miz}\,\frac{n\,\theta_1'(0 \mid n\tau)\,\theta_3(y \mid \tau)\,
                  \theta_3(nz + y + m\pi\tau \mid n\tau)}
                 {\theta_1'(0 \mid \tau)\,\theta_3(y + m\pi\tau \mid n\tau)\,
                  \theta_1(nz \mid n\tau)}
  = \sum_{k=0}^{n-1} (-1)^k e^{2km\pi i / n}
      \frac{\theta_3(z + y - k\pi/n \mid \tau)}{\theta_1(z - k\pi/n \mid \tau)}.$$ -/
theorem odd_theta3_div_theta1_nat_mul_tau_sum {τ z y : ℂ} {n : ℕ} (hτ : 0 < τ.im) (hn : Odd n)
    (m : ℤ) (hy : theta3 (y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) ≠ 0)
    (hz : theta1 ((n : ℂ) * z) ((n : ℂ) * τ) ≠ 0) :
    Complex.exp (2 * (m : ℂ) * Complex.I * z) *
        ((n : ℂ) * deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 * theta3 y τ *
          theta3 ((n : ℂ) * z + y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) /
        (deriv (fun w ↦ theta1 w τ) 0 *
          theta3 (y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) *
          theta1 ((n : ℂ) * z) ((n : ℂ) * τ))) =
      ∑ k ∈ Finset.range n, (-1 : ℂ) ^ k *
        Complex.exp (2 * (k : ℂ) * (m : ℂ) * Real.pi * Complex.I / (n : ℂ)) *
        (theta3 (z + y - (k : ℂ) * Real.pi / (n : ℂ)) τ /
          theta1 (z - (k : ℂ) * Real.pi / (n : ℂ)) τ) := by
  have hn_pos : 0 < n := hn.pos
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hnτ := im_natCast_mul_pos hτ hn_pos
  have hd0 : deriv (fun w ↦ theta1 w τ) 0 ≠ 0 := deriv_theta1_zero_ne_zero hτ
  have hdn0 : deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 ≠ 0 := deriv_theta1_zero_ne_zero hnτ
  let F : ℂ → ℂ := fun w ↦
    Complex.exp (2 * (m : ℂ) * Complex.I * w) *
      theta3 ((n : ℂ) * w + (m : ℂ) * Real.pi * τ + y) ((n : ℂ) * τ)
  let G : ℂ → ℂ := fun w ↦ theta1 ((n : ℂ) * w) ((n : ℂ) * τ)
  let c₂ : ℂ → ℂ := fun w ↦
    qPow τ ((n : ℂ) / 2) * Complex.exp (2 * Complex.I * (n : ℂ) * w)
  let a : Fin n → ℂ := fun k ↦ (k.1 : ℂ) * Real.pi / (n : ℂ)
  have hF : Differentiable ℂ F :=
    (Complex.differentiable_exp.comp
      ((differentiable_const (2 * (m : ℂ) * Complex.I)).mul differentiable_id)).mul
      ((differentiable_theta3 hnτ).comp
        ((((differentiable_const (n : ℂ)).mul differentiable_id).add_const
          ((m : ℂ) * Real.pi * τ)).add_const y))
  have hG : Differentiable ℂ G :=
    (differentiable_theta1 hnτ).comp ((differentiable_const (n : ℂ)).mul differentiable_id)
  have hc₂ : ∀ w : ℂ, c₂ w ≠ 0 := fun w ↦
    mul_ne_zero (qPow_ne_zero _ _) (Complex.exp_ne_zero _)
  have hF_pi : ∀ w : ℂ, F w = 1 * F (w + Real.pi) := fun w ↦ by
    dsimp only [F]
    have hexp : Complex.exp (2 * (m : ℂ) * Complex.I * (w + Real.pi)) =
        Complex.exp (2 * (m : ℂ) * Complex.I * w) := by
      rw [show 2 * (m : ℂ) * Complex.I * (w + Real.pi) =
          2 * (m : ℂ) * Complex.I * w + (m : ℂ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
    have hθ : theta3 ((n : ℂ) * (w + Real.pi) + (m : ℂ) * Real.pi * τ + y) ((n : ℂ) * τ) =
        theta3 ((n : ℂ) * w + (m : ℂ) * Real.pi * τ + y) ((n : ℂ) * τ) := by
      have hs := theta3_add_int_mul_pi_add_int_mul_pi_tau
        ((n : ℂ) * w + (m : ℂ) * Real.pi * τ + y) hnτ (n : ℤ) 0
      simp only [Int.cast_natCast, Int.cast_zero, zero_mul, mul_zero, add_zero, neg_zero,
        zero_pow two_ne_zero, zero_div, qPow_zero, Complex.exp_zero, one_mul] at hs
      rw [show (n : ℂ) * (w + Real.pi) + (m : ℂ) * Real.pi * τ + y =
        ((n : ℂ) * w + (m : ℂ) * Real.pi * τ + y) + (n : ℂ) * Real.pi by ring, hs]
    rw [hexp, hθ, one_mul]
  have hF_tau : ∀ w : ℂ, F w = c₂ w * Complex.exp (2 * Complex.I * y) * F (w + Real.pi * τ) :=
    fun w ↦ by
      dsimp only [F, c₂]
      rw [show (n : ℂ) * (w + Real.pi * τ) + (m : ℂ) * Real.pi * τ + y =
          ((n : ℂ) * w + (m : ℂ) * Real.pi * τ + y) + Real.pi * ((n : ℂ) * τ) by ring,
        theta3_eq_qPow_mul_exp_mul_add_pi_mul_tau
          ((n : ℂ) * w + (m : ℂ) * Real.pi * τ + y) hnτ,
        qPow_mul_tau, show (n : ℂ) * (1 / 2) = (n : ℂ) / 2 by ring]
      have hexp : Complex.exp (2 * (m : ℂ) * Complex.I * w) *
            Complex.exp (2 * Complex.I * ((n : ℂ) * w + (m : ℂ) * Real.pi * τ + y)) =
          Complex.exp (2 * Complex.I * (n : ℂ) * w) * Complex.exp (2 * Complex.I * y) *
            Complex.exp (2 * (m : ℂ) * Complex.I * (w + Real.pi * τ)) := by
        simp only [← Complex.exp_add]
        congr 1
        ring
      linear_combination qPow τ ((n : ℂ) / 2) *
        theta3 ((n : ℂ) * w + (m : ℂ) * Real.pi * τ + y + Real.pi * ((n : ℂ) * τ))
          ((n : ℂ) * τ) * hexp
  have hG_tau : ∀ w : ℂ, G w = -c₂ w * G (w + Real.pi * τ) := fun w ↦ by
    simpa [c₂, neg_mul] using theta1_natCast_mul_tau_shift hτ hn_pos w
  have hdec := theta3_quotient_decomposition_general (y := y) hτ hF hG one_ne_zero hc₂
    hF_pi hF_tau (theta1_natCast_mul_odd_pi_shift hτ hn) hG_tau
    (fun w hw ↦ deriv_theta1_natCast_mul_ne_zero_of_eq_zero hτ hn_pos hw)
    (isCompleteModPeriodZeroFamily_theta1_natCast_mul_natCast_mul_tau hτ hn_pos) hz
  have hlhs : Complex.exp (2 * (m : ℂ) * Complex.I * z) *
        ((n : ℂ) * deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 * theta3 y τ *
          theta3 ((n : ℂ) * z + y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) /
        (deriv (fun w ↦ theta1 w τ) 0 *
          theta3 (y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) *
          theta1 ((n : ℂ) * z) ((n : ℂ) * τ))) =
      ((n : ℂ) * deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 /
        theta3 (y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ)) *
        (F z * theta3 y τ / (deriv (fun w ↦ theta1 w τ) 0 * G z)) := by
    dsimp only [F, G]
    rw [show (n : ℂ) * z + y + (m : ℂ) * Real.pi * τ =
      (n : ℂ) * z + (m : ℂ) * Real.pi * τ + y by ring]
    field_simp [hd0, hy, hz]
  rw [hlhs, hdec, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hzk : theta1 (z - (k.1 : ℂ) * Real.pi / (n : ℂ)) τ ≠ 0 :=
    theta1_sub_pi_div_nat_ne_zero hτ hn_pos hz k.1
  have hsign : (-1 : ℂ) ^ k.1 ≠ 0 := pow_ne_zero k.1 (by norm_num)
  have hsign_sq : (-1 : ℂ) ^ k.1 * (-1 : ℂ) ^ k.1 = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hG' : deriv G (a k) =
      (-1 : ℂ) ^ k.1 * (n : ℂ) * deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 :=
    deriv_theta1_natCast_mul_at_pi_div_natCast hτ hn_pos k.1
  have hFa : F (a k) =
      Complex.exp (2 * (k.1 : ℂ) * (m : ℂ) * Real.pi * Complex.I / (n : ℂ)) *
        theta3 (y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) := by
    dsimp only [F, a]
    have hexp : 2 * (m : ℂ) * Complex.I * ((k.1 : ℂ) * Real.pi / (n : ℂ)) =
        2 * (k.1 : ℂ) * (m : ℂ) * Real.pi * Complex.I / (n : ℂ) := by ring
    have hθ : theta3 ((n : ℂ) * ((k.1 : ℂ) * Real.pi / (n : ℂ)) + (m : ℂ) * Real.pi * τ + y)
          ((n : ℂ) * τ) =
        theta3 (y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) := by
      have hs := theta3_add_int_mul_pi_add_int_mul_pi_tau
        (y + (m : ℂ) * Real.pi * τ) hnτ (k.1 : ℤ) 0
      simp only [Int.cast_natCast, Int.cast_zero, zero_mul, mul_zero, add_zero, neg_zero,
        zero_pow two_ne_zero, zero_div, qPow_zero, Complex.exp_zero, one_mul] at hs
      have harg : (n : ℂ) * ((k.1 : ℂ) * Real.pi / (n : ℂ)) + (m : ℂ) * Real.pi * τ + y =
          (y + (m : ℂ) * Real.pi * τ) + (k.1 : ℂ) * Real.pi := by
        field_simp [hn0]; ring
      rw [harg, hs]
    rw [hexp, hθ]
  dsimp only [a] at hG' ⊢
  rw [hFa, hG', div_mul_div_comm, mul_div_assoc',
    div_eq_div_iff
      (mul_ne_zero hy (mul_ne_zero (mul_ne_zero (mul_ne_zero hsign hn0) hdn0) hzk)) hzk]
  linear_combination -(n : ℂ) * deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 *
    theta3 (y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) *
    Complex.exp (2 * (k.1 : ℂ) * (m : ℂ) * Real.pi * Complex.I / (n : ℂ)) *
    theta3 (z + y - (k.1 : ℂ) * Real.pi / (n : ℂ)) τ *
    theta1 (z - (k.1 : ℂ) * Real.pi / (n : ℂ)) τ * hsign_sq

/-- Odd-multiplier $\theta_4 / \theta_1$ decomposition at modulus $n\tau$: for
$\mathrm{Im}\,\tau > 0$, odd $n \in \mathbb{N}$, $m \in \mathbb{Z}$,
$\theta_4(y + m\pi\tau \mid n\tau) \neq 0$, and $\theta_1(nz \mid n\tau) \neq 0$,
$$e^{2miz}\,\frac{n\,\theta_1'(0 \mid n\tau)\,\theta_4(y \mid \tau)\,
                  \theta_4(nz + y + m\pi\tau \mid n\tau)}
                 {\theta_1'(0 \mid \tau)\,\theta_4(y + m\pi\tau \mid n\tau)\,
                  \theta_1(nz \mid n\tau)}
  = \sum_{k=0}^{n-1} (-1)^k e^{2km\pi i / n}
      \frac{\theta_4(z + y - k\pi/n \mid \tau)}{\theta_1(z - k\pi/n \mid \tau)}.$$ -/
theorem odd_theta4_div_theta1_nat_mul_tau_sum {τ z y : ℂ} {n : ℕ} (hτ : 0 < τ.im) (hn : Odd n)
    (m : ℤ) (hy : theta4 (y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) ≠ 0)
    (hz : theta1 ((n : ℂ) * z) ((n : ℂ) * τ) ≠ 0) :
    Complex.exp (2 * (m : ℂ) * Complex.I * z) *
        ((n : ℂ) * deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 * theta4 y τ *
          theta4 ((n : ℂ) * z + y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) /
        (deriv (fun w ↦ theta1 w τ) 0 *
          theta4 (y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) *
          theta1 ((n : ℂ) * z) ((n : ℂ) * τ))) =
      ∑ k ∈ Finset.range n, (-1 : ℂ) ^ k *
        Complex.exp (2 * (k : ℂ) * (m : ℂ) * Real.pi * Complex.I / (n : ℂ)) *
        (theta4 (z + y - (k : ℂ) * Real.pi / (n : ℂ)) τ /
          theta1 (z - (k : ℂ) * Real.pi / (n : ℂ)) τ) := by
  have hnτ := im_natCast_mul_pos hτ hn.pos
  have hy' : theta3 ((y + Real.pi / 2) + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) ≠ 0 := by
    rw [show (y + Real.pi / 2) + (m : ℂ) * Real.pi * τ =
        (y + (m : ℂ) * Real.pi * τ) + Real.pi / 2 by ring,
      theta3_add_pi_div_two _ hnτ]
    exact hy
  have hid := odd_theta3_div_theta1_nat_mul_tau_sum hτ hn m hy' hz
  rw [theta3_add_pi_div_two y hτ,
    show (n : ℂ) * z + (y + Real.pi / 2) + (m : ℂ) * Real.pi * τ =
      ((n : ℂ) * z + y + (m : ℂ) * Real.pi * τ) + Real.pi / 2 by ring,
    theta3_add_pi_div_two _ hnτ,
    show (y + Real.pi / 2) + (m : ℂ) * Real.pi * τ =
      (y + (m : ℂ) * Real.pi * τ) + Real.pi / 2 by ring,
    theta3_add_pi_div_two _ hnτ] at hid
  rw [hid]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show z + (y + Real.pi / 2) - (k : ℂ) * Real.pi / (n : ℂ) =
      (z + y - (k : ℂ) * Real.pi / (n : ℂ)) + Real.pi / 2 by ring,
    theta3_add_pi_div_two _ hτ]

/-- Odd-multiplier $\theta_1 / \theta_3$ decomposition at modulus $n\tau$: for
$\mathrm{Im}\,\tau > 0$, odd $n \in \mathbb{N}$, $m \in \mathbb{Z}$,
$\theta_3(y + m\pi\tau \mid n\tau) \neq 0$, and $\theta_3(nz \mid n\tau) \neq 0$,
$$(-1)^{m + (n-1)/2} n e^{2miz}\,
    \frac{\theta_1'(0 \mid n\tau)\,\theta_3(y \mid \tau)\,\theta_1(nz + y + m\pi\tau \mid n\tau)}
         {\theta_1'(0 \mid \tau)\,\theta_3(y + m\pi\tau \mid n\tau)\,\theta_3(nz \mid n\tau)}
  = \sum_{k=0}^{n-1} (-1)^k e^{2ikm\pi / n}
      \frac{\theta_1(z + y - k\pi/n \mid \tau)}{\theta_3(z - k\pi/n \mid \tau)}.$$ -/
theorem odd_theta1_div_theta3_nat_mul_tau_sum {τ z y : ℂ} {n : ℕ} (hτ : 0 < τ.im) (hn : Odd n)
    (m : ℤ) (hy : theta3 (y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) ≠ 0)
    (hz : theta3 ((n : ℂ) * z) ((n : ℂ) * τ) ≠ 0) :
    (-1 : ℂ) ^ (m + ((n : ℤ) - 1) / 2) * (n : ℂ) * Complex.exp (2 * (m : ℂ) * Complex.I * z) *
        (deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 * theta3 y τ *
          theta1 ((n : ℂ) * z + y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) /
        (deriv (fun w ↦ theta1 w τ) 0 *
          theta3 (y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) *
          theta3 ((n : ℂ) * z) ((n : ℂ) * τ))) =
      ∑ k ∈ Finset.range n, (-1 : ℂ) ^ k *
        Complex.exp (2 * Complex.I * (k : ℂ) * (m : ℂ) * Real.pi / (n : ℂ)) *
        (theta1 (z + y - (k : ℂ) * Real.pi / (n : ℂ)) τ /
          theta3 (z - (k : ℂ) * Real.pi / (n : ℂ)) τ) := by
  have hn_pos : 0 < n := hn.pos
  have hnτ := im_natCast_mul_pos hτ hn_pos
  have hd0 : deriv (fun w ↦ theta1 w τ) 0 ≠ 0 := deriv_theta1_zero_ne_zero hτ
  obtain ⟨r, hr⟩ := hn
  have hr_div : ((n : ℤ) - 1) / 2 = (r : ℤ) := by omega
  set z' : ℂ := z + (Real.pi + Real.pi * τ) / 2
  have hnz' : (n : ℂ) * z' =
      ((n : ℂ) * z + (Real.pi + Real.pi * ((n : ℂ) * τ)) / 2) + (r : ℂ) * Real.pi := by
    dsimp only [z']
    rw [hr]
    push_cast
    ring
  have hden_z' : theta1 ((n : ℂ) * z') ((n : ℂ) * τ) =
      (-1 : ℂ) ^ r * qPow ((n : ℂ) * τ) (-1 / 8) *
        Complex.exp (-Complex.I * ((n : ℂ) * z)) * theta3 ((n : ℂ) * z) ((n : ℂ) * τ) := by
    have hs := theta1_add_int_mul_pi_add_int_mul_pi_tau
      ((n : ℂ) * z + (Real.pi + Real.pi * ((n : ℂ) * τ)) / 2) hnτ (r : ℤ) 0
    simp only [Int.cast_natCast, Int.cast_zero, zero_mul, mul_zero, add_zero, zpow_natCast,
      neg_zero, zero_pow two_ne_zero, zero_div, qPow_zero, Complex.exp_zero, mul_one] at hs
    rw [hnz', hs, theta1_add_pi_add_pi_mul_tau_div_two ((n : ℂ) * z) hnτ]
    ring
  have hz' : theta1 ((n : ℂ) * z') ((n : ℂ) * τ) ≠ 0 := by
    rw [hden_z']
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (pow_ne_zero r (by norm_num)) (qPow_ne_zero _ _))
        (Complex.exp_ne_zero _))
      hz
  have hid := odd_theta3_div_theta1_nat_mul_tau_sum (z := z') hτ ⟨r, hr⟩ m hy hz'
  have hnum_z' : theta3 ((n : ℂ) * z' + y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) =
      Complex.I * qPow ((n : ℂ) * τ) (-1 / 8) *
        Complex.exp (-Complex.I * ((n : ℂ) * z + y + (m : ℂ) * Real.pi * τ)) *
        theta1 ((n : ℂ) * z + y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) := by
    have hs := theta3_add_int_mul_pi_add_int_mul_pi_tau
      (((n : ℂ) * z + y + (m : ℂ) * Real.pi * τ) + (Real.pi + Real.pi * ((n : ℂ) * τ)) / 2)
      hnτ (r : ℤ) 0
    simp only [Int.cast_natCast, Int.cast_zero, zero_mul, mul_zero, add_zero, neg_zero,
      zero_pow two_ne_zero, zero_div, qPow_zero, Complex.exp_zero, one_mul] at hs
    have harg : (n : ℂ) * z' + y + (m : ℂ) * Real.pi * τ =
        (((n : ℂ) * z + y + (m : ℂ) * Real.pi * τ) +
          (Real.pi + Real.pi * ((n : ℂ) * τ)) / 2) + (r : ℂ) * Real.pi := by
      rw [hnz']; ring
    rw [harg, hs,
      theta3_add_pi_add_pi_mul_tau_div_two ((n : ℂ) * z + y + (m : ℂ) * Real.pi * τ) hnτ]
  have hexp_z' : Complex.exp (2 * (m : ℂ) * Complex.I * z') *
        Complex.exp (-Complex.I * ((n : ℂ) * z + y + (m : ℂ) * Real.pi * τ)) =
      (-1 : ℂ) ^ m * Complex.exp (2 * (m : ℂ) * Complex.I * z) *
        Complex.exp (-Complex.I * ((n : ℂ) * z)) * Complex.exp (-Complex.I * y) := by
    have hm_pi : Complex.exp ((m : ℂ) * (Real.pi * Complex.I)) = (-1 : ℂ) ^ m := by
      rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
    dsimp only [z']
    rw [← hm_pi]
    simp only [← Complex.exp_add]
    congr 1
    ring
  set P : ℂ := Complex.I * Complex.exp (-Complex.I * y)
  have hP : P ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
  have hqn8 : qPow ((n : ℂ) * τ) (-1 / 8) ≠ 0 := qPow_ne_zero _ _
  have hexp_nz : Complex.exp (-Complex.I * ((n : ℂ) * z)) ≠ 0 := Complex.exp_ne_zero _
  have hr_ne : (-1 : ℂ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
  have hr_sq : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hsign_mr : (-1 : ℂ) ^ (m + ((n : ℤ) - 1) / 2) = (-1 : ℂ) ^ m * (-1 : ℂ) ^ r := by
    rw [hr_div, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast]
  have hlhs_eq : Complex.exp (2 * (m : ℂ) * Complex.I * z') *
        ((n : ℂ) * deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 * theta3 y τ *
          theta3 ((n : ℂ) * z' + y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) /
        (deriv (fun w ↦ theta1 w τ) 0 *
          theta3 (y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) *
          theta1 ((n : ℂ) * z') ((n : ℂ) * τ))) =
      P * ((-1 : ℂ) ^ (m + ((n : ℤ) - 1) / 2) * (n : ℂ) *
        Complex.exp (2 * (m : ℂ) * Complex.I * z) *
        (deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 * theta3 y τ *
          theta1 ((n : ℂ) * z + y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) /
        (deriv (fun w ↦ theta1 w τ) 0 *
          theta3 (y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) *
          theta3 ((n : ℂ) * z) ((n : ℂ) * τ)))) := by
    have hden1 : deriv (fun w ↦ theta1 w τ) 0 *
        theta3 (y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) *
        ((-1 : ℂ) ^ r * qPow ((n : ℂ) * τ) (-1 / 8) *
          Complex.exp (-Complex.I * ((n : ℂ) * z)) * theta3 ((n : ℂ) * z) ((n : ℂ) * τ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hd0 hy)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hr_ne hqn8) hexp_nz) hz)
    have hden2 : deriv (fun w ↦ theta1 w τ) 0 *
        theta3 (y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) *
        theta3 ((n : ℂ) * z) ((n : ℂ) * τ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hd0 hy) hz
    rw [hnum_z', hden_z', hsign_mr, mul_div_assoc', mul_div_assoc', mul_div_assoc',
      div_eq_div_iff hden1 hden2]
    dsimp only [P]
    linear_combination
      (deriv (fun w ↦ theta1 w τ) 0 * theta3 (y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) *
        theta3 ((n : ℂ) * z) ((n : ℂ) * τ) * (n : ℂ) *
        deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 * theta3 y τ *
        Complex.I * qPow ((n : ℂ) * τ) (-1 / 8) *
        theta1 ((n : ℂ) * z + y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ)) * hexp_z' -
      (deriv (fun w ↦ theta1 w τ) 0 * theta3 (y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) *
        theta3 ((n : ℂ) * z) ((n : ℂ) * τ) * (n : ℂ) *
        deriv (fun w ↦ theta1 w ((n : ℂ) * τ)) 0 * theta3 y τ *
        Complex.I * qPow ((n : ℂ) * τ) (-1 / 8) *
        theta1 ((n : ℂ) * z + y + (m : ℂ) * Real.pi * τ) ((n : ℂ) * τ) *
        (-1 : ℂ) ^ m * Complex.exp (2 * (m : ℂ) * Complex.I * z) *
        Complex.exp (-Complex.I * ((n : ℂ) * z)) * Complex.exp (-Complex.I * y)) * hr_sq
  have hrhs_eq : (∑ k ∈ Finset.range n, (-1 : ℂ) ^ k *
        Complex.exp (2 * (k : ℂ) * (m : ℂ) * Real.pi * Complex.I / (n : ℂ)) *
        (theta3 (z' + y - (k : ℂ) * Real.pi / (n : ℂ)) τ /
          theta1 (z' - (k : ℂ) * Real.pi / (n : ℂ)) τ)) =
      P * ∑ k ∈ Finset.range n, (-1 : ℂ) ^ k *
        Complex.exp (2 * Complex.I * (k : ℂ) * (m : ℂ) * Real.pi / (n : ℂ)) *
        (theta1 (z + y - (k : ℂ) * Real.pi / (n : ℂ)) τ /
          theta3 (z - (k : ℂ) * Real.pi / (n : ℂ)) τ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    set u : ℂ := z - (k : ℂ) * Real.pi / (n : ℂ)
    have hθ1_z' : theta1 (z' - (k : ℂ) * Real.pi / (n : ℂ)) τ ≠ 0 :=
      theta1_sub_pi_div_nat_ne_zero hτ hn_pos hz' k
    have hden_k : theta1 (z' - (k : ℂ) * Real.pi / (n : ℂ)) τ =
        qPow τ (-1 / 8) * Complex.exp (-Complex.I * u) * theta3 u τ := by
      rw [show z' - (k : ℂ) * Real.pi / (n : ℂ) = u + (Real.pi + Real.pi * τ) / 2 by
          dsimp [z', u]; ring,
        theta1_add_pi_add_pi_mul_tau_div_two u hτ]
    have hθ3_u : theta3 u τ ≠ 0 := by
      intro h0
      rw [hden_k, h0, mul_zero] at hθ1_z'
      exact hθ1_z' rfl
    have hnum_k : theta3 (z' + y - (k : ℂ) * Real.pi / (n : ℂ)) τ =
        Complex.I * qPow τ (-1 / 8) * Complex.exp (-Complex.I * u) *
          Complex.exp (-Complex.I * y) * theta1 (z + y - (k : ℂ) * Real.pi / (n : ℂ)) τ := by
      rw [show z' + y - (k : ℂ) * Real.pi / (n : ℂ) =
          (z + y - (k : ℂ) * Real.pi / (n : ℂ)) + (Real.pi + Real.pi * τ) / 2 by
          dsimp [z']; ring,
        theta3_add_pi_add_pi_mul_tau_div_two _ hτ,
        show -Complex.I * (z + y - (k : ℂ) * Real.pi / (n : ℂ)) =
          -Complex.I * u + (-Complex.I * y) by dsimp [u]; ring,
        Complex.exp_add]
      ring
    have hq8 : qPow τ (-1 / 8) ≠ 0 := qPow_ne_zero _ _
    have hexp_u : Complex.exp (-Complex.I * u) ≠ 0 := Complex.exp_ne_zero _
    rw [hnum_k, hden_k,
      show 2 * (k : ℂ) * (m : ℂ) * Real.pi * Complex.I / (n : ℂ) =
        2 * Complex.I * (k : ℂ) * (m : ℂ) * Real.pi / (n : ℂ) by ring,
      mul_div_assoc', mul_div_assoc', mul_div_assoc',
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hq8 hexp_u) hθ3_u) hθ3_u]
    dsimp only [P, u]
    ring
  rw [hlhs_eq, hrhs_eq] at hid
  exact mul_left_cancel₀ hP hid

/-! ### 4. Odd-Multiplier $\theta_1$ Decomposition at Modulus $\tau / n$ -/

private lemma theta1_tau_div_nat_odd_tau_shift {τ : ℂ} {n : ℕ} (hτ : 0 < τ.im) (hn : Odd n)
    (u : ℂ) :
    theta1 u (τ / (n : ℂ)) =
      (-qPow τ ((n : ℂ) / 2) * Complex.exp (2 * Complex.I * (n : ℂ) * u)) *
        theta1 (u + Real.pi * τ) (τ / (n : ℂ)) := by
  have hτn := im_div_natCast_pos hτ hn.pos
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.pos.ne'
  have hs := theta1_add_int_mul_pi_add_int_mul_pi_tau u hτn 0 (n : ℤ)
  simp only [Int.cast_zero, zero_mul, add_zero, zero_add, Int.cast_natCast, zpow_natCast,
    hn.neg_one_pow] at hs
  have harg : u + (n : ℂ) * Real.pi * (τ / (n : ℂ)) = u + Real.pi * τ := by
    field_simp [hn0]
  rw [harg] at hs
  have hcancel : (qPow τ ((n : ℂ) / 2) * Complex.exp (2 * Complex.I * (n : ℂ) * u)) *
      (qPow (τ / (n : ℂ)) (-(n : ℂ) ^ 2 / 2) * Complex.exp (-2 * (n : ℂ) * Complex.I * u)) = 1 := by
    have hq : qPow τ ((n : ℂ) / 2) * qPow (τ / (n : ℂ)) (-(n : ℂ) ^ 2 / 2) = 1 := by
      rw [qPow_def, qPow_def, ← Complex.exp_add]
      have hz : 2 * Real.pi * Complex.I * ((n : ℂ) / 2) * τ +
          2 * Real.pi * Complex.I * (-(n : ℂ) ^ 2 / 2) * (τ / (n : ℂ)) = 0 := by
        field_simp [hn0]; ring
      rw [hz, Complex.exp_zero]
    have he : Complex.exp (2 * Complex.I * (n : ℂ) * u) *
        Complex.exp (-2 * (n : ℂ) * Complex.I * u) = 1 := by
      rw [← Complex.exp_add,
        show 2 * Complex.I * (n : ℂ) * u + -2 * (n : ℂ) * Complex.I * u = 0 by ring,
        Complex.exp_zero]
    linear_combination Complex.exp (2 * Complex.I * (n : ℂ) * u) *
      Complex.exp (-2 * (n : ℂ) * Complex.I * u) * hq + he
  rw [hs]
  linear_combination -theta1 u (τ / (n : ℂ)) * hcancel

/-- Odd-multiplier $\theta_1$ decomposition at modulus $\tau / n$: for $\mathrm{Im}\,\tau > 0$,
odd $n \in \mathbb{N}$, $\theta_1(y/n \mid \tau/n) \neq 0$, and $\theta_1(z \mid \tau/n) \neq 0$,
$$\frac{\theta_1'(0 \mid \tau/n)\,\theta_1(z + y/n \mid \tau/n)\,\theta_1(y \mid \tau)}
       {\theta_1'(0 \mid \tau)\,\theta_1(z \mid \tau/n)\,\theta_1(y/n \mid \tau/n)}
  = \sum_{k=0}^{n-1} e^{-2kiy / n}
      \frac{\theta_1(z + y - k\pi\tau/n \mid \tau)}{\theta_1(z - k\pi\tau/n \mid \tau)}.$$ -/
theorem odd_theta1_tau_div_nat_sum {τ z y : ℂ} {n : ℕ} (hτ : 0 < τ.im) (hn : Odd n)
    (hy : theta1 (y / (n : ℂ)) (τ / (n : ℂ)) ≠ 0)
    (hz : theta1 z (τ / (n : ℂ)) ≠ 0) :
    deriv (fun w ↦ theta1 w (τ / (n : ℂ))) 0 *
        theta1 (z + y / (n : ℂ)) (τ / (n : ℂ)) * theta1 y τ /
        (deriv (fun w ↦ theta1 w τ) 0 * theta1 z (τ / (n : ℂ)) *
          theta1 (y / (n : ℂ)) (τ / (n : ℂ))) =
      ∑ k ∈ Finset.range n, Complex.exp (-2 * (k : ℂ) * Complex.I * y / (n : ℂ)) *
        (theta1 (z + y - (k : ℂ) * Real.pi * τ / (n : ℂ)) τ /
          theta1 (z - (k : ℂ) * Real.pi * τ / (n : ℂ)) τ) := by
  have hn_pos : 0 < n := hn.pos
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hτn := im_div_natCast_pos hτ hn_pos
  have hd0 : deriv (fun w ↦ theta1 w τ) 0 ≠ 0 := deriv_theta1_zero_ne_zero hτ
  have hdn0 : deriv (fun w ↦ theta1 w (τ / (n : ℂ))) 0 ≠ 0 := deriv_theta1_zero_ne_zero hτn
  let F : ℂ → ℂ := fun w ↦ theta1 (w + y / (n : ℂ)) (τ / (n : ℂ))
  let G : ℂ → ℂ := fun w ↦ theta1 w (τ / (n : ℂ))
  let c₂ : ℂ → ℂ := fun w ↦
    -qPow τ ((n : ℂ) / 2) * Complex.exp (2 * Complex.I * (n : ℂ) * w)
  let b : Fin n → ℂ := fun k ↦ (k.1 : ℂ) * Real.pi * τ / (n : ℂ)
  have hF : Differentiable ℂ F :=
    (differentiable_theta1 hτn).comp (differentiable_id.add_const (y / (n : ℂ)))
  have hG : Differentiable ℂ G := differentiable_theta1 hτn
  have hc₂ : ∀ w : ℂ, c₂ w ≠ 0 := fun w ↦
    mul_ne_zero (neg_ne_zero.mpr (qPow_ne_zero _ _)) (Complex.exp_ne_zero _)
  have hF_pi : ∀ w : ℂ, F w = (-1 : ℂ) * F (w + Real.pi) := fun w ↦ by
    dsimp only [F]
    rw [show w + Real.pi + y / (n : ℂ) = (w + y / (n : ℂ)) + Real.pi by ring,
      theta1_add_pi _ hτn]
    ring
  have hG_pi : ∀ w : ℂ, G w = (-1 : ℂ) * G (w + Real.pi) := fun w ↦ by
    dsimp only [G]
    rw [theta1_add_pi w hτn]
    ring
  have hF_tau : ∀ w : ℂ, F w = c₂ w * Complex.exp (2 * Complex.I * y) * F (w + Real.pi * τ) :=
    fun w ↦ by
      dsimp only [F, c₂]
      rw [show w + Real.pi * τ + y / (n : ℂ) = (w + y / (n : ℂ)) + Real.pi * τ by ring,
        theta1_tau_div_nat_odd_tau_shift hτ hn (w + y / (n : ℂ))]
      have hexp : Complex.exp (2 * Complex.I * (n : ℂ) * (w + y / (n : ℂ))) =
          Complex.exp (2 * Complex.I * (n : ℂ) * w) * Complex.exp (2 * Complex.I * y) := by
        rw [← Complex.exp_add]
        congr 1
        field_simp [hn0]
      rw [hexp]
      ring
  have hdec := theta1_quotient_decomposition_general (y := y) hτ hF hG
    (neg_ne_zero.mpr one_ne_zero) hc₂ hF_pi hF_tau hG_pi
    (theta1_tau_div_nat_odd_tau_shift hτ hn)
    (fun w hw ↦ deriv_theta1_tau_div_natCast_ne_zero_of_eq_zero hτ hn_pos hw)
    (isCompleteModPeriodZeroFamily_theta1_tau_div_natCast hτ hn_pos) hz
  have hlhs : deriv (fun w ↦ theta1 w (τ / (n : ℂ))) 0 *
        theta1 (z + y / (n : ℂ)) (τ / (n : ℂ)) * theta1 y τ /
        (deriv (fun w ↦ theta1 w τ) 0 * theta1 z (τ / (n : ℂ)) *
          theta1 (y / (n : ℂ)) (τ / (n : ℂ))) =
      (deriv (fun w ↦ theta1 w (τ / (n : ℂ))) 0 /
        theta1 (y / (n : ℂ)) (τ / (n : ℂ))) *
        (F z * theta1 y τ / (deriv (fun w ↦ theta1 w τ) 0 * G z)) := by
    dsimp only [F, G]
    field_simp [hd0, hy, hz]
  rw [hlhs, hdec, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hzk : theta1 (z - (k.1 : ℂ) * Real.pi * τ / (n : ℂ)) τ ≠ 0 :=
    theta1_sub_pi_mul_tau_div_nat_ne_zero hτ hn_pos hz k.1
  have hsign : (-1 : ℂ) ^ k.1 ≠ 0 := pow_ne_zero k.1 (by norm_num)
  have hqk : qPow τ (-((k.1 : ℂ) ^ 2 / (2 * (n : ℂ)))) ≠ 0 := qPow_ne_zero _ _
  have hG' : deriv G (b k) =
      (-1 : ℂ) ^ k.1 * qPow τ (-((k.1 : ℂ) ^ 2 / (2 * (n : ℂ)))) *
        deriv (fun w ↦ theta1 w (τ / (n : ℂ))) 0 :=
    deriv_theta1_tau_div_natCast_at_pi_mul_tau_div_natCast hτ hn_pos k.1
  have hFb : F (b k) =
      (-1 : ℂ) ^ k.1 * qPow τ (-((k.1 : ℂ) ^ 2 / (2 * (n : ℂ)))) *
        Complex.exp (-2 * (k.1 : ℂ) * Complex.I * y / (n : ℂ)) *
        theta1 (y / (n : ℂ)) (τ / (n : ℂ)) := by
    dsimp only [F, b]
    have hs := theta1_add_int_mul_pi_add_int_mul_pi_tau (y / (n : ℂ)) hτn 0 (k.1 : ℤ)
    simp only [Int.cast_zero, zero_mul, add_zero, zero_add, Int.cast_natCast,
      zpow_natCast] at hs
    have harg : (k.1 : ℂ) * Real.pi * τ / (n : ℂ) + y / (n : ℂ) =
        y / (n : ℂ) + (k.1 : ℂ) * Real.pi * (τ / (n : ℂ)) := by ring
    have hq_eq : qPow (τ / (n : ℂ)) (-(k.1 : ℂ) ^ 2 / 2) =
        qPow τ (-((k.1 : ℂ) ^ 2 / (2 * (n : ℂ)))) := by
      rw [qPow_def, qPow_def]
      congr 1
      ring
    rw [harg, hs, hq_eq,
      show -2 * (k.1 : ℂ) * Complex.I * (y / (n : ℂ)) =
        -2 * (k.1 : ℂ) * Complex.I * y / (n : ℂ) by ring]
  dsimp only [b] at hG' ⊢
  rw [hFb, hG', div_mul_div_comm, mul_div_assoc',
    div_eq_div_iff
      (mul_ne_zero hy (mul_ne_zero (mul_ne_zero (mul_ne_zero hsign hqk) hdn0) hzk)) hzk]
  ring

/-! ### 5. Odd-Power $\theta_1$ Decomposition at Modulus $\tau / n$ -/

/-- Odd-power $\theta_1$ decomposition at modulus $\tau / n$: for $\mathrm{Im}\,\tau > 0$, odd
$n \in \mathbb{N}$, and $\theta_1(z \mid \tau/n) \neq 0$,
$$\frac{\theta_1'(0 \mid \tau/n)\,\theta_1(z + y/n \mid \tau)^n\,\theta_1(y \mid \tau)}
       {\theta_1'(0 \mid \tau)\,\theta_1(z \mid \tau/n)}
  = \sum_{k=0}^{n-1} (-1)^k
      \theta_1\!\left(\frac{y + k\pi\tau}{n} \,\middle|\, \tau\right)^n
      \frac{\theta_1(z + y - k\pi\tau/n \mid \tau)}{\theta_1(z - k\pi\tau/n \mid \tau)}
      q^{k^2 / (2n)}.$$ -/
theorem odd_theta1_pow_tau_div_nat_sum {τ z y : ℂ} {n : ℕ} (hτ : 0 < τ.im) (hn : Odd n)
    (hz : theta1 z (τ / (n : ℂ)) ≠ 0) :
    deriv (fun w ↦ theta1 w (τ / (n : ℂ))) 0 *
        theta1 (z + y / (n : ℂ)) τ ^ n * theta1 y τ /
        (deriv (fun w ↦ theta1 w τ) 0 * theta1 z (τ / (n : ℂ))) =
      ∑ k ∈ Finset.range n, (-1 : ℂ) ^ k *
        theta1 ((y + (k : ℂ) * Real.pi * τ) / (n : ℂ)) τ ^ n *
        (theta1 (z + y - (k : ℂ) * Real.pi * τ / (n : ℂ)) τ /
          theta1 (z - (k : ℂ) * Real.pi * τ / (n : ℂ)) τ) *
        qPow τ ((k : ℂ) ^ 2 / (2 * (n : ℂ))) := by
  have hn_pos : 0 < n := hn.pos
  have hτn := im_div_natCast_pos hτ hn_pos
  have hdn0 : deriv (fun w ↦ theta1 w (τ / (n : ℂ))) 0 ≠ 0 := deriv_theta1_zero_ne_zero hτn
  let F : ℂ → ℂ := fun w ↦ theta1 (w + y / (n : ℂ)) τ ^ n
  let G : ℂ → ℂ := fun w ↦ theta1 w (τ / (n : ℂ))
  let c₂ : ℂ → ℂ := fun w ↦
    -qPow τ ((n : ℂ) / 2) * Complex.exp (2 * Complex.I * (n : ℂ) * w)
  let b : Fin n → ℂ := fun k ↦ (k.1 : ℂ) * Real.pi * τ / (n : ℂ)
  have hF : Differentiable ℂ F :=
    ((differentiable_theta1 hτ).comp (differentiable_id.add_const (y / (n : ℂ)))).pow n
  have hG : Differentiable ℂ G := differentiable_theta1 hτn
  have hc₂ : ∀ w : ℂ, c₂ w ≠ 0 := fun w ↦
    mul_ne_zero (neg_ne_zero.mpr (qPow_ne_zero _ _)) (Complex.exp_ne_zero _)
  have hG_pi : ∀ w : ℂ, G w = (-1 : ℂ) * G (w + Real.pi) := fun w ↦ by
    dsimp only [G]
    rw [theta1_add_pi w hτn]
    ring
  have hdec := theta1_quotient_decomposition_general (y := y) hτ hF hG
    (neg_ne_zero.mpr one_ne_zero) hc₂
    (theta1_pow_odd_pi_shift hτ hn) (theta1_pow_odd_tau_shift hτ hn)
    hG_pi (theta1_tau_div_nat_odd_tau_shift hτ hn)
    (fun w hw ↦ deriv_theta1_tau_div_natCast_ne_zero_of_eq_zero hτ hn_pos hw)
    (isCompleteModPeriodZeroFamily_theta1_tau_div_natCast hτ hn_pos) hz
  have hlhs : deriv (fun w ↦ theta1 w (τ / (n : ℂ))) 0 *
        theta1 (z + y / (n : ℂ)) τ ^ n * theta1 y τ /
        (deriv (fun w ↦ theta1 w τ) 0 * theta1 z (τ / (n : ℂ))) =
      deriv (fun w ↦ theta1 w (τ / (n : ℂ))) 0 *
        (F z * theta1 y τ / (deriv (fun w ↦ theta1 w τ) 0 * G z)) := by
    dsimp only [F, G]
    ring
  rw [hlhs, hdec, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hzk : theta1 (z - (k.1 : ℂ) * Real.pi * τ / (n : ℂ)) τ ≠ 0 :=
    theta1_sub_pi_mul_tau_div_nat_ne_zero hτ hn_pos hz k.1
  have hsign : (-1 : ℂ) ^ k.1 ≠ 0 := pow_ne_zero k.1 (by norm_num)
  have hsign_sq : (-1 : ℂ) ^ k.1 * (-1 : ℂ) ^ k.1 = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hqk : qPow τ (-((k.1 : ℂ) ^ 2 / (2 * (n : ℂ)))) ≠ 0 := qPow_ne_zero _ _
  have hq_cancel : qPow τ (-((k.1 : ℂ) ^ 2 / (2 * (n : ℂ)))) *
      qPow τ ((k.1 : ℂ) ^ 2 / (2 * (n : ℂ))) = 1 := by
    rw [← qPow_add, neg_add_cancel, qPow_zero]
  have hG' : deriv G (b k) =
      (-1 : ℂ) ^ k.1 * qPow τ (-((k.1 : ℂ) ^ 2 / (2 * (n : ℂ)))) *
        deriv (fun w ↦ theta1 w (τ / (n : ℂ))) 0 :=
    deriv_theta1_tau_div_natCast_at_pi_mul_tau_div_natCast hτ hn_pos k.1
  have hFb : F (b k) = theta1 ((y + (k.1 : ℂ) * Real.pi * τ) / (n : ℂ)) τ ^ n := by
    dsimp only [F, b]
    congr 2
    ring
  dsimp only [b] at hG' ⊢
  rw [hFb, hG', mul_div_assoc', mul_div_assoc', div_mul_eq_mul_div,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hsign hqk) hdn0) hzk) hzk]
  linear_combination
    -deriv (fun w ↦ theta1 w (τ / (n : ℂ))) 0 *
      theta1 ((y + (k.1 : ℂ) * Real.pi * τ) / (n : ℂ)) τ ^ n *
      theta1 (z + y - (k.1 : ℂ) * Real.pi * τ / (n : ℂ)) τ *
      theta1 (z - (k.1 : ℂ) * Real.pi * τ / (n : ℂ)) τ *
      (qPow τ (-((k.1 : ℂ) ^ 2 / (2 * (n : ℂ)))) *
        qPow τ ((k.1 : ℂ) ^ 2 / (2 * (n : ℂ))) * hsign_sq + hq_cancel)

private lemma norm_theta1_pi_div_four_I_lt_one :
    ‖theta1 (Real.pi / 4) Complex.I‖ < 1 := by
  have hI : 0 < Complex.I.im := by simp
  have hsum_norm : Summable fun m : ℕ ↦
      ‖(-1 : ℂ) ^ m * qPow Complex.I (((2 * (m : ℂ) + 1) ^ 2) / 8) *
        Complex.sin ((2 * (m : ℂ) + 1) * (Real.pi / 4))‖ :=
    summable_norm_theta1_term (Real.pi / 4) hI
  have hr_lt : Real.exp (-6) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hr_nn : 0 ≤ Real.exp (-6) := (Real.exp_pos _).le
  have hgeom : Summable fun m : ℕ ↦ Real.exp (-3 / 4) * Real.exp (-6) ^ m :=
    (summable_geometric_of_lt_one hr_nn hr_lt).mul_left (Real.exp (-3 / 4))
  have hterm : ∀ m : ℕ,
      ‖(-1 : ℂ) ^ m * qPow Complex.I (((2 * (m : ℂ) + 1) ^ 2) / 8) *
        Complex.sin ((2 * (m : ℂ) + 1) * (Real.pi / 4))‖ ≤
        Real.exp (-3 / 4) * Real.exp (-6) ^ m := by
    intro m
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hq_cast : (((2 * (m : ℂ) + 1) ^ 2) / 8 : ℂ) =
        ((((2 * (m : ℝ) + 1) ^ 2) / 8 : ℝ) : ℂ) := by
      push_cast; ring
    have hsin_le : ‖Complex.sin ((2 * (m : ℂ) + 1) * (Real.pi / 4))‖ ≤ 1 := by
      have hreal : ((2 * (m : ℂ) + 1) * (Real.pi / 4) : ℂ) =
          (((2 * (m : ℝ) + 1) * (Real.pi / 4) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hreal, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_sin_le_one _
    have hsq : 1 + 8 * (m : ℝ) ≤ (2 * (m : ℝ) + 1) ^ 2 := by
      rcases m with _ | m
      · norm_num
      · push_cast; nlinarith
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hq_le : ‖qPow Complex.I (((2 * (m : ℂ) + 1) ^ 2) / 8)‖ ≤
        Real.exp (-3 / 4) * Real.exp (-6) ^ m := by
      rw [hq_cast, norm_qPow_ofReal, Complex.I_im, mul_one, ← Real.exp_nat_mul, ← Real.exp_add,
        Real.exp_le_exp]
      nlinarith
    exact (mul_le_of_le_one_right (norm_nonneg _) hsin_le).trans hq_le
  have htsum_le : ‖theta1 (Real.pi / 4) Complex.I‖ ≤
      2 * (Real.exp (-3 / 4) * (1 - Real.exp (-6))⁻¹) := by
    rw [theta1_def, norm_mul, Complex.norm_two]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    calc ‖∑' m : ℕ, (-1 : ℂ) ^ m * qPow Complex.I (((2 * (m : ℂ) + 1) ^ 2) / 8) *
            Complex.sin ((2 * (m : ℂ) + 1) * (Real.pi / 4))‖
        ≤ ∑' m : ℕ, ‖(-1 : ℂ) ^ m * qPow Complex.I (((2 * (m : ℂ) + 1) ^ 2) / 8) *
            Complex.sin ((2 * (m : ℂ) + 1) * (Real.pi / 4))‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' m : ℕ, Real.exp (-3 / 4) * Real.exp (-6) ^ m :=
          hsum_norm.tsum_le_tsum hterm hgeom
      _ = Real.exp (-3 / 4) * (1 - Real.exp (-6))⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt]
  have hexp34_gt : (256 / 125 : ℝ) < Real.exp (3 / 4) := by
    have h1 : (35 / 32 : ℝ) ≤ Real.exp (3 / 32) := by
      linarith [Real.add_one_le_exp (3 / 32 : ℝ)]
    have h8 : (35 / 32 : ℝ) ^ 8 ≤ Real.exp (3 / 32) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) h1 8
    rw [← Real.exp_nat_mul, show (8 : ℕ) * (3 / 32 : ℝ) = 3 / 4 by norm_num] at h8
    exact lt_of_lt_of_le (by norm_num : (256 / 125 : ℝ) < (35 / 32) ^ 8) h8
  have hexp_neg34 : Real.exp (-3 / 4) < 125 / 256 := by
    rw [show (-3 / 4 : ℝ) = -(3 / 4) by ring, Real.exp_neg]
    have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 256 / 125) hexp34_gt
    simpa using hinv
  have hexp6_ge : (64 : ℝ) ≤ Real.exp 6 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h6 : (2 : ℝ) ^ 6 ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) h1 6
    rw [← Real.exp_nat_mul] at h6
    norm_num at h6
    exact h6
  have hexp_neg6 : Real.exp (-6) ≤ 1 / 64 := by
    rw [Real.exp_neg]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 64) hexp6_ge
    simpa using hinv
  have hinv_le : (1 - Real.exp (-6))⁻¹ ≤ 64 / 63 := by
    have hsub : (63 / 64 : ℝ) ≤ 1 - Real.exp (-6) := by linarith
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 63 / 64) hsub
    simpa using hinv
  have hprod_lt : 2 * (Real.exp (-3 / 4) * (1 - Real.exp (-6))⁻¹) < 1 := by
    have hpos_inv : 0 < (1 - Real.exp (-6))⁻¹ := inv_pos.mpr (by linarith)
    nlinarith [Real.exp_pos (-3 / 4)]
  exact htsum_le.trans_lt hprod_lt

/-- Counterexample at $n = 1, \tau = i, z = \pi/4, y = \pi/4$ showing that dividing the left-hand
side of `odd_theta1_pow_tau_div_nat_sum` by $\theta_1(y/n \mid \tau/n)$ fails even when all
hypotheses hold and all denominators on both sides are nonzero. -/
theorem odd_theta1_pow_tau_div_nat_source_lhs_ne_rhs :
    0 < Complex.I.im ∧
      Odd (1 : ℕ) ∧
      deriv (fun w ↦ theta1 w Complex.I) 0 ≠ 0 ∧
      theta1 (Real.pi / 4) (Complex.I / ((1 : ℕ) : ℂ)) ≠ 0 ∧
      theta1 ((Real.pi / 4) / ((1 : ℕ) : ℂ)) (Complex.I / ((1 : ℕ) : ℂ)) ≠ 0 ∧
      (∀ k ∈ Finset.range (1 : ℕ),
        theta1 (Real.pi / 4 - (k : ℂ) * Real.pi * Complex.I / ((1 : ℕ) : ℂ)) Complex.I ≠ 0) ∧
      deriv (fun w ↦ theta1 w (Complex.I / ((1 : ℕ) : ℂ))) 0 *
          theta1 (Real.pi / 4 + (Real.pi / 4) / ((1 : ℕ) : ℂ)) Complex.I ^ (1 : ℕ) *
          theta1 (Real.pi / 4) Complex.I /
          (deriv (fun w ↦ theta1 w Complex.I) 0 *
            theta1 (Real.pi / 4) (Complex.I / ((1 : ℕ) : ℂ)) *
            theta1 ((Real.pi / 4) / ((1 : ℕ) : ℂ)) (Complex.I / ((1 : ℕ) : ℂ))) ≠
        ∑ k ∈ Finset.range (1 : ℕ), (-1 : ℂ) ^ k *
          theta1 ((Real.pi / 4 + (k : ℂ) * Real.pi * Complex.I) / ((1 : ℕ) : ℂ))
            Complex.I ^ (1 : ℕ) *
          (theta1 (Real.pi / 4 + Real.pi / 4 - (k : ℂ) * Real.pi * Complex.I / ((1 : ℕ) : ℂ))
              Complex.I /
            theta1 (Real.pi / 4 - (k : ℂ) * Real.pi * Complex.I / ((1 : ℕ) : ℂ)) Complex.I) *
          qPow Complex.I ((k : ℂ) ^ 2 / (2 * ((1 : ℕ) : ℂ))) := by
  have hI : 0 < Complex.I.im := by simp
  have hodd1 : Odd (1 : ℕ) := ⟨0, rfl⟩
  have hdI : deriv (fun w ↦ theta1 w Complex.I) 0 ≠ 0 := deriv_theta1_zero_ne_zero hI
  have hpi4_mem : (Real.pi / 4 : ℂ) ∈ fundamentalParallelogram Complex.I := by
    rw [mem_fundamentalParallelogram_iff]
    refine ⟨1 / 4, by norm_num, 0, by norm_num, ?_⟩
    push_cast
    ring
  have hpi4_ne : (Real.pi / 4 : ℂ) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by norm_num)
  have hθ_pi4 : theta1 (Real.pi / 4) Complex.I ≠ 0 :=
    mt (theta1_eq_zero_in_fundamentalParallelogram_iff hI hpi4_mem).mp hpi4_ne
  have hθ_pi2 : theta1 (Real.pi / 4 + Real.pi / 4) Complex.I ≠ 0 := by
    rw [show (Real.pi / 4 : ℂ) + Real.pi / 4 = 0 + Real.pi / 2 by ring,
      theta1_add_pi_div_two_all]
    exact theta2_zero_ne_zero hI
  have hθ_pi4_ne_one : theta1 (Real.pi / 4) Complex.I ≠ 1 := by
    intro h1
    have hlt := norm_theta1_pi_div_four_I_lt_one
    rw [h1, norm_one] at hlt
    exact lt_irrefl 1 hlt
  refine ⟨hI, hodd1, hdI, by simpa using hθ_pi4, by simpa using hθ_pi4, ?_, ?_⟩
  · intro k hk
    simp only [Finset.range_one, Finset.mem_singleton] at hk
    subst hk
    simpa using hθ_pi4
  · simp only [Nat.cast_one, div_one, pow_one, Finset.sum_range_one, pow_zero, Nat.cast_zero,
      zero_mul, zero_div, sub_zero, add_zero, zero_pow two_ne_zero, qPow_zero, mul_one, one_mul]
    intro heq
    have hlhs : deriv (fun w ↦ theta1 w Complex.I) 0 *
          theta1 (Real.pi / 4 + Real.pi / 4) Complex.I *
          theta1 (Real.pi / 4) Complex.I /
          (deriv (fun w ↦ theta1 w Complex.I) 0 *
            theta1 (Real.pi / 4) Complex.I * theta1 (Real.pi / 4) Complex.I) =
        theta1 (Real.pi / 4 + Real.pi / 4) Complex.I / theta1 (Real.pi / 4) Complex.I := by
      field_simp [hdI, hθ_pi4]
    have hrhs : theta1 (Real.pi / 4) Complex.I *
          (theta1 (Real.pi / 4 + Real.pi / 4) Complex.I / theta1 (Real.pi / 4) Complex.I) =
        theta1 (Real.pi / 4 + Real.pi / 4) Complex.I :=
      mul_div_cancel₀ _ hθ_pi4
    rw [hlhs, hrhs, div_eq_iff hθ_pi4] at heq
    exact hθ_pi4_ne_one (mul_left_cancel₀ hθ_pi2 (by linear_combination -heq))

/-- Finite alternating odd-power sum identity for $\theta_1$ at $(\pi + k\pi\tau) / n$: for
$\mathrm{Im}\,\tau > 0$ and odd $n \in \mathbb{N}$,
$$\sum_{k=0}^{n-1} (-1)^k
    \theta_1\!\left(\frac{\pi + k\pi\tau}{n} \,\middle|\, \tau\right)^n q^{k^2 / (2n)} = 0.$$ -/
theorem odd_sum_neg_one_pow_theta1_pow_mul_qPow_eq_zero {τ : ℂ} {n : ℕ}
    (hτ : 0 < τ.im) (hn : Odd n) :
    ∑ k ∈ Finset.range n, (-1 : ℂ) ^ k *
        theta1 ((Real.pi + (k : ℂ) * Real.pi * τ) / (n : ℂ)) τ ^ n *
        qPow τ ((k : ℂ) ^ 2 / (2 * (n : ℂ))) = 0 := by
  have hn_pos : 0 < n := hn.pos
  have hτn := im_div_natCast_pos hτ hn_pos
  have hz : theta1 (Real.pi / 2) (τ / (n : ℂ)) ≠ 0 := by
    rw [show (Real.pi / 2 : ℂ) = 0 + Real.pi / 2 by ring, theta1_add_pi_div_two_all]
    exact theta2_zero_ne_zero hτn
  have hid := odd_theta1_pow_tau_div_nat_sum (z := Real.pi / 2) (y := Real.pi) hτ hn hz
  have hy0 : theta1 Real.pi τ = 0 := by
    simpa using theta1_add_pi 0 hτ
  rw [hy0, mul_zero, zero_div] at hid
  have hrhs : (∑ k ∈ Finset.range n, (-1 : ℂ) ^ k *
        theta1 ((Real.pi + (k : ℂ) * Real.pi * τ) / (n : ℂ)) τ ^ n *
        (theta1 (Real.pi / 2 + Real.pi - (k : ℂ) * Real.pi * τ / (n : ℂ)) τ /
          theta1 (Real.pi / 2 - (k : ℂ) * Real.pi * τ / (n : ℂ)) τ) *
        qPow τ ((k : ℂ) ^ 2 / (2 * (n : ℂ)))) =
      -(∑ k ∈ Finset.range n, (-1 : ℂ) ^ k *
        theta1 ((Real.pi + (k : ℂ) * Real.pi * τ) / (n : ℂ)) τ ^ n *
        qPow τ ((k : ℂ) ^ 2 / (2 * (n : ℂ)))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    set u : ℂ := Real.pi / 2 - (k : ℂ) * Real.pi * τ / (n : ℂ)
    have hu : theta1 u τ ≠ 0 := theta1_sub_pi_mul_tau_div_nat_ne_zero hτ hn_pos hz k
    have hshift : theta1 (Real.pi / 2 + Real.pi - (k : ℂ) * Real.pi * τ / (n : ℂ)) τ /
        theta1 u τ = -1 := by
      rw [show Real.pi / 2 + Real.pi - (k : ℂ) * Real.pi * τ / (n : ℂ) = u + Real.pi by
          dsimp [u]; ring,
        theta1_add_pi u hτ, neg_div, div_self hu]
    rw [hshift]
    ring
  rw [hrhs] at hid
  exact neg_eq_zero.mp hid.symm

end Papers.arxiv_2012_01670
