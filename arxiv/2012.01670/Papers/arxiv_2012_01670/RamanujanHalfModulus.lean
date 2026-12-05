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

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Papers.arxiv_2012_01670.LogDerivTheta
public import Papers.arxiv_2012_01670.QuotientDecomposition

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum.LegendreSymbol
import Papers.arxiv_2012_01670.SpecialThetaEta

/-!
# Ramanujan and Shen Half-Modulus Lambert Series and Eta-Quotient Identities

This module formalizes in Lean under standard Lean axioms the second part of Section 6.2 of
Zhi-Guo Liu, *Kronecker theta function and a decomposition theorem for theta functions I*
(`arXiv:2012.01670v1`).

## Main declarations

- `Papers.arxiv_2012_01670.theta4_theta1_two_mul_div_theta4_five_mul_decomposition`: meromorphic
  logarithmic-derivative decomposition of
  $2\sqrt{5}\,\eta(10\tau)^2\,\theta_4(z \mid 2\tau)\,\theta_1(2z \mid 2\tau) /
  (\eta(2\tau)\,\theta_4(5z \mid 10\tau))$ on $\mathbb{C}$ away from the zeros of
  $\theta_4(5z \mid 10\tau)$.
- `Papers.arxiv_2012_01670.ramanujan_half_modulus_lambert_theta4_theta1`: half-modulus
  quadratic-denominator Lambert series identity for
  $\theta_4(z \mid 2\tau)\,\theta_1(2z \mid 2\tau) / \theta_4(5z \mid 10\tau)$ on
  $|\mathrm{Im}\,z| < \pi\,\mathrm{Im}\,\tau$.
- `Papers.arxiv_2012_01670.shen_half_modulus_eta_quotient`: $z \to 0$ limit yielding Shen's
  Dedekind $\eta$-quotient identity.
- `Papers.arxiv_2012_01670.ramanujan_half_modulus_eta_quotient_thirty` and
  `Papers.arxiv_2012_01670.kiepert_eqn20_source_counterexample`: the repaired $z = \pi/3$
  Dedekind $\eta$-quotient identity (without the extraneous factor $n$ in the summand) and an
  explicit counterexample at $\tau = i$ refuting the printed $n$-weighted series.
- `Papers.arxiv_2012_01670.ramanujan_half_modulus_eta_quotient_forty`: the $z = \pi/4$
  alternating odd-index Dedekind $\eta$-quotient identity.

## Source correspondence

- `main.tex`, Section 6.2 (lines 874--899):
  - Theorem (, , lines 875--880):
    `theta4_theta1_two_mul_div_theta4_five_mul_decomposition`,
    `ramanujan_half_modulus_lambert_theta4_theta1`.
  - Lines 882--886: `shen_half_modulus_eta_quotient`.
  - Lines 888--892: `ramanujan_half_modulus_eta_quotient_thirty`,
    `kiepert_eqn20_source_counterexample`.
  - Lines 894--899: `ramanujan_half_modulus_eta_quotient_forty`.

## Formalization Notes

- In Section 6.2 (, lines 888--892 of `arXiv:2012.01670v1`), setting
  $z = \pi/3$ in the preceding Lambert series identity yields the unweighted series
  $\sum_{n=1}^\infty \left(\frac{n}{15}\right) \frac{q^n}{1 - q^{2n}}$, whereas the source prints an
  extraneous factor $n$ in the numerator. The printed $n$-weighted identity is refuted at
  $\tau = i$ by `kiepert_eqn20_source_counterexample`, and the repaired identity is proved in
  `ramanujan_half_modulus_eta_quotient_thirty`.
-/

public section

namespace Papers.arxiv_2012_01670

open scoped Topology

/-! ### 1. Fifth-Root and Third-Root Trigonometric Helpers -/

private lemma im_mul_pos {τ : ℂ} (hτ : 0 < τ.im) (k : ℂ) (hre : 0 < k.re) (him : k.im = 0) :
    0 < (k * τ).im := by
  rw [Complex.mul_im, him, zero_mul, add_zero]
  exact mul_pos hre hτ

private lemma cos_pi_div_five_complex :
    Complex.cos (Real.pi / 5) = (1 + (Real.sqrt 5 : ℂ)) / 4 := by
  rw [← Complex.ofReal_ofNat 5, ← Complex.ofReal_div, ← Complex.ofReal_cos, Real.cos_pi_div_five]
  push_cast; ring

private lemma cos_two_pi_div_five_complex :
    Complex.cos (2 * Real.pi / 5) = ((Real.sqrt 5 : ℂ) - 1) / 4 := by
  have h25 : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    rw [show (2 * Real.pi / 5 : ℝ) = 2 * (Real.pi / 5) by ring, Real.cos_two_mul,
      Real.cos_pi_div_five]
    have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linear_combination (1 / 8 : ℝ) * hs
  rw [show (2 * (Real.pi : ℂ) / 5 : ℂ) = ((2 * Real.pi / 5 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cos, h25]
  push_cast; ring

private lemma complex_cos_add_nat_mul_two_pi (w : ℂ) (k : ℕ) :
    Complex.cos (w + (k : ℂ) * (2 * Real.pi)) = Complex.cos w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, Complex.cos_add_two_pi, ih]

private lemma cos_fifth_root_jacobiSym (m : ℕ) :
    Complex.cos (2 * (m : ℂ) * Real.pi / 5) - Complex.cos (4 * (m : ℂ) * Real.pi / 5) =
      ((Real.sqrt 5 : ℂ) / 2) * (jacobiSym (m : ℤ) 5 : ℂ) := by
  set q := m / 5
  set r := m % 5
  have hm : m = 5 * q + r := (Nat.div_add_mod m 5).symm
  have hr : r < 5 := Nat.mod_lt m (by decide)
  have hmC : (m : ℂ) = 5 * (q : ℂ) + (r : ℂ) := by exact_mod_cast hm
  have hc1 : Complex.cos (2 * (m : ℂ) * Real.pi / 5) =
      Complex.cos (2 * (r : ℂ) * Real.pi / 5) := by
    rw [hmC, show 2 * (5 * (q : ℂ) + (r : ℂ)) * Real.pi / 5 =
      2 * (r : ℂ) * Real.pi / 5 + (q : ℂ) * (2 * Real.pi) by ring,
      complex_cos_add_nat_mul_two_pi]
  have hc2 : Complex.cos (4 * (m : ℂ) * Real.pi / 5) =
      Complex.cos (4 * (r : ℂ) * Real.pi / 5) := by
    rw [hmC, show 4 * (5 * (q : ℂ) + (r : ℂ)) * Real.pi / 5 =
      4 * (r : ℂ) * Real.pi / 5 + ((2 * q : ℕ) : ℂ) * (2 * Real.pi) by push_cast; ring,
      complex_cos_add_nat_mul_two_pi]
  have hj : jacobiSym (m : ℤ) 5 = jacobiSym (r : ℤ) 5 := by
    rw [jacobiSym.mod_left (m : ℤ) 5]
    exact congrArg (fun x : ℤ ↦ jacobiSym x 5) (by exact_mod_cast (rfl : m % 5 = r))
  rw [hc1, hc2, hj]
  interval_cases r
  · norm_num [Complex.cos_zero]
  · have h4 : Complex.cos (4 * ((1 : ℕ) : ℂ) * Real.pi / 5) = -Complex.cos (Real.pi / 5) := by
      rw [show 4 * ((1 : ℕ) : ℂ) * Real.pi / 5 = Real.pi - Real.pi / 5 by push_cast; ring,
        Complex.cos_pi_sub]
    rw [show 2 * ((1 : ℕ) : ℂ) * Real.pi / 5 = 2 * Real.pi / 5 by push_cast; ring, h4,
      cos_two_pi_div_five_complex, cos_pi_div_five_complex]
    have hj1 : jacobiSym 1 5 = 1 := by norm_num
    simp only [Nat.cast_one, hj1, Int.cast_one]; ring
  · have h2 : Complex.cos (2 * ((2 : ℕ) : ℂ) * Real.pi / 5) = -Complex.cos (Real.pi / 5) := by
      rw [show 2 * ((2 : ℕ) : ℂ) * Real.pi / 5 = Real.pi - Real.pi / 5 by push_cast; ring,
        Complex.cos_pi_sub]
    have h4 : Complex.cos (4 * ((2 : ℕ) : ℂ) * Real.pi / 5) = Complex.cos (2 * Real.pi / 5) := by
      rw [show 4 * ((2 : ℕ) : ℂ) * Real.pi / 5 = -(2 * Real.pi / 5) + 2 * Real.pi by
        push_cast; ring, Complex.cos_add_two_pi, Complex.cos_neg]
    rw [h2, h4, cos_pi_div_five_complex, cos_two_pi_div_five_complex]
    have hj2 : jacobiSym 2 5 = -1 := by norm_num
    simp only [Nat.cast_ofNat, hj2, Int.cast_neg, Int.cast_one]; ring
  · have h2 : Complex.cos (2 * ((3 : ℕ) : ℂ) * Real.pi / 5) = -Complex.cos (Real.pi / 5) := by
      rw [show 2 * ((3 : ℕ) : ℂ) * Real.pi / 5 = -(Real.pi - Real.pi / 5) + 2 * Real.pi by
        push_cast; ring, Complex.cos_add_two_pi, Complex.cos_neg, Complex.cos_pi_sub]
    have h4 : Complex.cos (4 * ((3 : ℕ) : ℂ) * Real.pi / 5) = Complex.cos (2 * Real.pi / 5) := by
      rw [show 4 * ((3 : ℕ) : ℂ) * Real.pi / 5 = 2 * Real.pi / 5 + 2 * Real.pi by
        push_cast; ring, Complex.cos_add_two_pi]
    rw [h2, h4, cos_pi_div_five_complex, cos_two_pi_div_five_complex]
    have hj3 : jacobiSym 3 5 = -1 := by norm_num
    simp only [Nat.cast_ofNat, hj3, Int.cast_neg, Int.cast_one]; ring
  · have h2 : Complex.cos (2 * ((4 : ℕ) : ℂ) * Real.pi / 5) = Complex.cos (2 * Real.pi / 5) := by
      rw [show 2 * ((4 : ℕ) : ℂ) * Real.pi / 5 = -(2 * Real.pi / 5) + 2 * Real.pi by
        push_cast; ring, Complex.cos_add_two_pi, Complex.cos_neg]
    have h4 : Complex.cos (4 * ((4 : ℕ) : ℂ) * Real.pi / 5) = -Complex.cos (Real.pi / 5) := by
      rw [show 4 * ((4 : ℕ) : ℂ) * Real.pi / 5 =
        -(Real.pi - Real.pi / 5) + ((2 : ℕ) : ℂ) * (2 * Real.pi) by push_cast; ring,
        complex_cos_add_nat_mul_two_pi, Complex.cos_neg, Complex.cos_pi_sub]
    rw [h2, h4, cos_two_pi_div_five_complex, cos_pi_div_five_complex]
    have hj4 : jacobiSym 4 5 = 1 := by norm_num
    simp only [Nat.cast_ofNat, hj4, Int.cast_one]; ring

/-! ### 2. Meromorphic Decomposition and Half-Modulus Lambert Series Identity -/

private noncomputable def fifthPiZeroFamily : Fin 5 → ℂ :=
  ![(0 : ℂ), (Real.pi : ℂ) / 5, -(Real.pi : ℂ) / 5,
    2 * (Real.pi : ℂ) / 5, -2 * (Real.pi : ℂ) / 5]

private def fifthPiCoords : Fin 5 → ℤ := ![0, 1, -1, 2, -2]

private lemma fifthPiZeroFamily_eq (k : Fin 5) :
    fifthPiZeroFamily k = ((fifthPiCoords k : ℤ) : ℂ) * Real.pi / 5 := by
  fin_cases k <;> simp [fifthPiZeroFamily, fifthPiCoords]

private noncomputable def fifthTheta4ZeroFamily (τ : ℂ) : Fin 5 → ℂ :=
  fun k ↦ fifthPiZeroFamily k - Real.pi * τ

private lemma fifthTheta4ZeroFamily_eq (τ : ℂ) (k : Fin 5) :
    fifthTheta4ZeroFamily τ k = ((fifthPiCoords k : ℤ) : ℂ) * Real.pi / 5 - Real.pi * τ := by
  rw [fifthTheta4ZeroFamily, fifthPiZeroFamily_eq]

private lemma isCompleteModPeriodZeroFamily_theta4_five_mul {τ : ℂ} (hτ : 0 < τ.im) :
    IsCompleteModPeriodZeroFamily (2 * τ) (fun w ↦ theta4 (5 * w) (10 * τ))
      (fifthTheta4ZeroFamily τ) := by
  have h2τ := im_mul_pos hτ 2 (by norm_num) (by norm_num)
  have h10τ := im_mul_pos hτ 10 (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro k
    dsimp only
    rw [fifthTheta4ZeroFamily_eq, theta4_eq_zero_iff _ h10τ, mem_periodLattice_iff]
    exact ⟨fifthPiCoords k, 0, by push_cast; ring⟩
  · intro i j hij heq
    rw [ModPeriodEquiv_iff, fifthTheta4ZeroFamily_eq, fifthTheta4ZeroFamily_eq,
      mem_periodLattice_iff] at heq
    obtain ⟨m, r, hmr⟩ := heq
    have hlin : (-(r : ℝ)) • (piPeriodPair (2 * τ) h2τ).ω₁ +
        (((fifthPiCoords i : ℝ) - (fifthPiCoords j : ℝ)) / 5 - (m : ℝ)) •
          (piPeriodPair (2 * τ) h2τ).ω₂ = 0 := by
      simp only [piPeriodPair_ω₁, piPeriodPair_ω₂, Complex.real_smul]
      push_cast; linear_combination hmr
    obtain ⟨_, hm0⟩ := LinearIndependent.pair_iff.mp (piPeriodPair (2 * τ) h2τ).indep _ _ hlin
    have hZ : fifthPiCoords i - fifthPiCoords j = 5 * m := by
      have hR : (fifthPiCoords i : ℝ) - (fifthPiCoords j : ℝ) = 5 * (m : ℝ) := by linarith
      exact_mod_cast hR
    fin_cases i <;> fin_cases j <;> simp_all [fifthPiCoords] <;> omega
  · intro w hw
    dsimp only at hw
    rw [theta4_eq_zero_iff _ h10τ, mem_periodLattice_iff] at hw
    obtain ⟨M, R, hMR⟩ := hw
    have hmod : M % 5 = 0 ∨ M % 5 = 1 ∨ M % 5 = 2 ∨ M % 5 = 3 ∨ M % 5 = 4 := by omega
    rcases hmod with h | h | h | h | h
    · refine ⟨0, ModPeriodEquiv_iff.mpr (mem_periodLattice_iff.mpr ⟨M / 5, R, ?_⟩)⟩
      have hM : (M : ℂ) = 5 * ((M / 5 : ℤ) : ℂ) := by
        exact_mod_cast (by omega : M = 5 * (M / 5))
      have hc : fifthPiCoords 0 = 0 := rfl
      rw [fifthTheta4ZeroFamily_eq, hc]; push_cast
      linear_combination (hMR + hM * Real.pi) / 5
    · refine ⟨1, ModPeriodEquiv_iff.mpr (mem_periodLattice_iff.mpr ⟨M / 5, R, ?_⟩)⟩
      have hM : (M : ℂ) = 5 * ((M / 5 : ℤ) : ℂ) + 1 := by
        exact_mod_cast (by omega : M = 5 * (M / 5) + 1)
      have hc : fifthPiCoords 1 = 1 := rfl
      rw [fifthTheta4ZeroFamily_eq, hc]; push_cast
      linear_combination (hMR + hM * Real.pi) / 5
    · refine ⟨3, ModPeriodEquiv_iff.mpr (mem_periodLattice_iff.mpr ⟨M / 5, R, ?_⟩)⟩
      have hM : (M : ℂ) = 5 * ((M / 5 : ℤ) : ℂ) + 2 := by
        exact_mod_cast (by omega : M = 5 * (M / 5) + 2)
      have hc : fifthPiCoords 3 = 2 := rfl
      rw [fifthTheta4ZeroFamily_eq, hc]; push_cast
      linear_combination (hMR + hM * Real.pi) / 5
    · refine ⟨4, ModPeriodEquiv_iff.mpr (mem_periodLattice_iff.mpr ⟨M / 5 + 1, R, ?_⟩)⟩
      have hM : (M : ℂ) = 5 * (((M / 5 + 1 : ℤ) : ℂ)) - 2 := by
        exact_mod_cast (by omega : M = 5 * (M / 5 + 1) - 2)
      have hc : fifthPiCoords 4 = -2 := rfl
      rw [fifthTheta4ZeroFamily_eq, hc]; push_cast at hM ⊢
      linear_combination (hMR + hM * Real.pi) / 5
    · refine ⟨2, ModPeriodEquiv_iff.mpr (mem_periodLattice_iff.mpr ⟨M / 5 + 1, R, ?_⟩)⟩
      have hM : (M : ℂ) = 5 * (((M / 5 + 1 : ℤ) : ℂ)) - 1 := by
        exact_mod_cast (by omega : M = 5 * (M / 5 + 1) - 1)
      have hc : fifthPiCoords 2 = -1 := rfl
      rw [fifthTheta4ZeroFamily_eq, hc]; push_cast at hM ⊢
      linear_combination (hMR + hM * Real.pi) / 5

private lemma deriv_theta4_sub_pi_mul_tau_div_two_at_lattice {u τ' : ℂ} (hτ' : 0 < τ'.im)
    (hu : u ∈ periodLattice τ') :
    deriv (fun w ↦ theta4 w τ') (u - Real.pi * τ' / 2) =
      -Complex.I * qPow τ' (-1 / 8) * Complex.exp (Complex.I * u) *
        deriv (fun w ↦ theta1 w τ') u := by
  set C : ℂ := -Complex.I * qPow τ' (-1 / 8)
  have hfn : (fun w ↦ theta4 (w - Real.pi * τ' / 2) τ') =
      fun w ↦ C * Complex.exp (Complex.I * w) * theta1 w τ' := by
    ext w
    exact theta4_sub_pi_mul_tau_div_two w hτ'
  have hlhs : deriv (fun w ↦ theta4 (w - Real.pi * τ' / 2) τ') u =
      deriv (fun w ↦ theta4 w τ') (u - Real.pi * τ' / 2) := by
    have hin : HasDerivAt (fun w : ℂ ↦ w - Real.pi * τ' / 2) 1 u := by
      simpa using (hasDerivAt_id u).sub_const (Real.pi * τ' / 2)
    simpa only [Function.comp_def, mul_one] using
      ((differentiable_theta4 hτ' _).hasDerivAt.comp u hin).deriv
  have hexp : HasDerivAt (fun w ↦ Complex.exp (Complex.I * w))
      (Complex.exp (Complex.I * u) * Complex.I) u := by
    simpa only [Function.comp_def, mul_one] using
      (Complex.hasDerivAt_exp (Complex.I * u)).comp u ((hasDerivAt_id u).const_mul Complex.I)
  have hprod := (hexp.const_mul C).fun_mul (differentiable_theta1 hτ' u).hasDerivAt
  have hu0 : theta1 u τ' = 0 := (theta1_eq_zero_iff u hτ').mpr hu
  rw [← hlhs, hfn, hprod.deriv, hu0, mul_zero, zero_add]

private lemma deriv_theta4_scale_five (w : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (fun z ↦ theta4 (5 * z) (10 * τ)) w =
      5 * deriv (fun u ↦ theta4 u (10 * τ)) (5 * w) := by
  have h10τ := im_mul_pos hτ 10 (by norm_num) (by norm_num)
  have hin : HasDerivAt (fun z : ℂ ↦ 5 * z) 5 w := by
    simpa using (hasDerivAt_id w).const_mul (5 : ℂ)
  have hcomp := (differentiable_theta4 h10τ (5 * w)).hasDerivAt.comp w hin
  simpa only [Function.comp_def, mul_comm _ (5 : ℂ)] using hcomp.deriv

private lemma theta4_shift_ne_zero_of_theta4_five_mul_ne_zero {z τ : ℂ} (hτ : 0 < τ.im)
    (hz : theta4 (5 * z) (10 * τ) ≠ 0) (m : ℤ) :
    theta4 (z - (m : ℂ) * Real.pi / 5) (2 * τ) ≠ 0 := by
  have h2τ := im_mul_pos hτ 2 (by norm_num) (by norm_num)
  have h10τ := im_mul_pos hτ 10 (by norm_num) (by norm_num)
  intro h0
  rw [theta4_eq_zero_iff _ h2τ, mem_periodLattice_iff] at h0
  obtain ⟨M, N, hMN⟩ := h0
  apply hz
  rw [theta4_eq_zero_iff _ h10τ, mem_periodLattice_iff]
  refine ⟨5 * M + m, N, ?_⟩
  push_cast
  linear_combination 5 * hMN

private lemma theta4_ne_zero_of_abs_im_lt {w τ' : ℂ} (hτ' : 0 < τ'.im)
    (hw : |w.im| < Real.pi * τ'.im / 2) : theta4 w τ' ≠ 0 := by
  intro h0
  rw [theta4_eq_zero_iff w hτ', mem_periodLattice_iff] at h0
  obtain ⟨m, n, hmn⟩ := h0
  have him : w.im + Real.pi * τ'.im / 2 = (n : ℝ) * (Real.pi * τ'.im) := by
    have h1 := congrArg Complex.im hmn
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.div_ofNat_im, Complex.intCast_re, Complex.intCast_im,
      mul_zero, zero_mul, add_zero, sub_zero] at h1
    linarith
  have hpos : 0 < Real.pi * τ'.im := mul_pos Real.pi_pos hτ'
  have hlt1 : (0 : ℝ) * (Real.pi * τ'.im) < (n : ℝ) * (Real.pi * τ'.im) := by
    linarith [(abs_lt.mp hw).1]
  have hlt2 : (n : ℝ) * (Real.pi * τ'.im) < 1 * (Real.pi * τ'.im) := by
    linarith [(abs_lt.mp hw).2]
  have hn_gt : (0 : ℤ) < n := by exact_mod_cast lt_of_mul_lt_mul_right hlt1 hpos.le
  have hn_lt : n < (1 : ℤ) := by exact_mod_cast lt_of_mul_lt_mul_right hlt2 hpos.le
  omega

/-- Meromorphic logarithmic-derivative decomposition of
$\frac{2\sqrt{5}\,\eta(10\tau)^2\,\theta_4(z \mid 2\tau)\,\theta_1(2z \mid 2\tau)}
{\eta(2\tau)\,\theta_4(5z \mid 10\tau)}$ across $\mathbb{C}$ wherever
$\theta_4(5z \mid 10\tau) \neq 0$. -/
theorem theta4_theta1_two_mul_div_theta4_five_mul_decomposition {z τ : ℂ} (hτ : 0 < τ.im)
    (hz : theta4 (5 * z) (10 * τ) ≠ 0) :
    2 * (Real.sqrt 5 : ℂ) * ModularForm.eta (10 * τ) ^ 2 *
          theta4 z (2 * τ) * theta1 (2 * z) (2 * τ) /
        (ModularForm.eta (2 * τ) * theta4 (5 * z) (10 * τ)) =
      deriv (fun w ↦ theta4 w (2 * τ)) (z - Real.pi / 5) / theta4 (z - Real.pi / 5) (2 * τ) +
        deriv (fun w ↦ theta4 w (2 * τ)) (z + Real.pi / 5) / theta4 (z + Real.pi / 5) (2 * τ) -
        deriv (fun w ↦ theta4 w (2 * τ)) (z - 2 * Real.pi / 5) /
          theta4 (z - 2 * Real.pi / 5) (2 * τ) -
        deriv (fun w ↦ theta4 w (2 * τ)) (z + 2 * Real.pi / 5) /
          theta4 (z + 2 * Real.pi / 5) (2 * τ) := by
  have h2τ := im_mul_pos hτ 2 (by norm_num) (by norm_num)
  have h10τ := im_mul_pos hτ 10 (by norm_num) (by norm_num)
  let F : ℂ → ℂ := fun w ↦ theta4 w (2 * τ) * theta1 (2 * w) (2 * τ)
  let G : ℂ → ℂ := fun w ↦ theta4 (5 * w) (10 * τ)
  have hF : Differentiable ℂ F :=
    (differentiable_theta4 h2τ).mul
      ((differentiable_theta1 h2τ).comp ((differentiable_const (2 : ℂ)).mul differentiable_id))
  have hG : Differentiable ℂ G :=
    (differentiable_theta4 h10τ).comp ((differentiable_const (5 : ℂ)).mul differentiable_id)
  have hF_pi : ∀ w : ℂ, F w = 1 * F (w + Real.pi) := fun w ↦ by
    dsimp only [F]
    have h4 := theta4_add_pi w h2τ
    have h1 : theta1 (2 * (w + Real.pi)) (2 * τ) = theta1 (2 * w) (2 * τ) := by
      rw [show 2 * (w + Real.pi) = 2 * w + ((2 : ℤ) : ℂ) * Real.pi +
        ((0 : ℤ) : ℂ) * Real.pi * (2 * τ) by push_cast; ring,
        theta1_add_int_mul_pi_add_int_mul_pi_tau (2 * w) h2τ 2 0]
      norm_num
    rw [h4, h1, one_mul]
  have hG_pi : ∀ w : ℂ, G w = 1 * G (w + Real.pi) := fun w ↦ by
    dsimp only [G]
    have h5 : theta4 (5 * (w + Real.pi)) (10 * τ) = theta4 (5 * w) (10 * τ) := by
      rw [show 5 * (w + Real.pi) = 5 * w + ((5 : ℤ) : ℂ) * Real.pi +
        ((0 : ℤ) : ℂ) * Real.pi * (10 * τ) by push_cast; ring,
        theta4_add_int_mul_pi_add_int_mul_pi_tau (5 * w) h10τ 5 0]
      norm_num
    rw [h5, one_mul]
  let c₂ : ℂ → ℂ := fun w ↦ -qParam τ ^ 5 * Complex.exp (10 * Complex.I * w)
  have hc₂ : ∀ w : ℂ, c₂ w ≠ 0 := fun w ↦
    mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 5 (qParam_ne_zero τ))) (Complex.exp_ne_zero _)
  have hF_tau : ∀ w : ℂ, F w = c₂ w * F (w + Real.pi * (2 * τ)) := fun w ↦ by
    dsimp only [F, c₂]
    have h4 := theta4_eq_neg_qPow_mul_exp_mul_add_pi_mul_tau w h2τ
    have h1 : theta1 (2 * w) (2 * τ) =
        qParam τ ^ 4 * Complex.exp (8 * Complex.I * w) *
          theta1 (2 * (w + Real.pi * (2 * τ))) (2 * τ) := by
      have ht := theta1_add_int_mul_pi_add_int_mul_pi_tau (2 * w) h2τ 0 2
      rw [show 2 * w + ((0 : ℤ) : ℂ) * Real.pi + ((2 : ℤ) : ℂ) * Real.pi * (2 * τ) =
        2 * (w + Real.pi * (2 * τ)) by push_cast; ring] at ht
      have hsgn : (-1 : ℂ) ^ ((0 : ℤ) + 2) = 1 := by norm_num
      have hq_cancel : qParam τ ^ 4 * qPow (2 * τ) (-(((2 : ℤ) : ℂ)) ^ 2 / 2) = 1 := by
        rw [← qPow_natCast, qPow_mul_tau, ← qPow_add,
          show ((4 : ℕ) : ℂ) + 2 * (-(((2 : ℤ) : ℂ)) ^ 2 / 2) = 0 by push_cast; norm_num,
          qPow_zero]
      have he_cancel : Complex.exp (8 * Complex.I * w) *
          Complex.exp (-2 * ((2 : ℤ) : ℂ) * Complex.I * (2 * w)) = 1 := by
        rw [← Complex.exp_add, show 8 * Complex.I * w +
          -2 * ((2 : ℤ) : ℂ) * Complex.I * (2 * w) = 0 by push_cast; ring, Complex.exp_zero]
      rw [ht, hsgn, one_mul]
      linear_combination -(theta1 (2 * w) (2 * τ) * hq_cancel) -
        qParam τ ^ 4 * qPow (2 * τ) (-(((2 : ℤ) : ℂ)) ^ 2 / 2) * theta1 (2 * w) (2 * τ) *
          he_cancel
    have hq_mul : qPow (2 * τ) (1 / 2) * qParam τ ^ 4 = qParam τ ^ 5 := by
      rw [qPow_mul_tau, ← qPow_natCast, ← qPow_natCast, ← qPow_add]
      congr 1; push_cast; norm_num
    have he_mul : Complex.exp (2 * Complex.I * w) * Complex.exp (8 * Complex.I * w) =
        Complex.exp (10 * Complex.I * w) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc theta4 w (2 * τ) * theta1 (2 * w) (2 * τ)
        = -(qPow (2 * τ) (1 / 2) * qParam τ ^ 4) *
            (Complex.exp (2 * Complex.I * w) * Complex.exp (8 * Complex.I * w)) *
            (theta4 (w + Real.pi * (2 * τ)) (2 * τ) *
              theta1 (2 * (w + Real.pi * (2 * τ))) (2 * τ)) := by
          rw [h4, h1]; ring
      _ = _ := by rw [hq_mul, he_mul]
  have hG_tau : ∀ w : ℂ, G w = c₂ w * G (w + Real.pi * (2 * τ)) := fun w ↦ by
    dsimp only [G, c₂]
    have h := theta4_eq_neg_qPow_mul_exp_mul_add_pi_mul_tau (5 * w) h10τ
    have hq10 : qPow (10 * τ) (1 / 2) = qParam τ ^ 5 := by
      rw [qPow_mul_tau, show (10 : ℂ) * (1 / 2) = ((5 : ℕ) : ℂ) by norm_num, qPow_natCast]
    rw [show 5 * w + Real.pi * (10 * τ) = 5 * (w + Real.pi * (2 * τ)) by ring, hq10,
      show 2 * Complex.I * (5 * w) = 10 * Complex.I * w by ring] at h
    exact h
  have hG_simple : ∀ w : ℂ, G w = 0 → deriv G w ≠ 0 := fun w hw ↦ by
    dsimp only [G] at hw ⊢
    rw [deriv_theta4_scale_five w hτ]
    have hlat : 5 * w + Real.pi * (10 * τ) / 2 ∈ periodLattice (10 * τ) :=
      (theta4_eq_zero_iff _ h10τ).mp hw
    have hd := deriv_theta4_sub_pi_mul_tau_div_two_at_lattice h10τ hlat
    rw [show 5 * w + Real.pi * (10 * τ) / 2 - Real.pi * (10 * τ) / 2 = 5 * w by ring] at hd
    rw [hd]
    refine mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (neg_ne_zero.mpr Complex.I_ne_zero) (qPow_ne_zero _ _)) (Complex.exp_ne_zero _)) ?_)
    exact deriv_theta1_ne_zero_of_mem_periodLattice h10τ hlat
  obtain ⟨⟨C, hdec⟩, _⟩ := elliptic_quotient_decomposition h2τ hF hG one_ne_zero hc₂
    hF_pi hF_tau hG_pi hG_tau hG_simple (isCompleteModPeriodZeroFamily_theta4_five_mul hτ)
  have hdG : ∀ m : ℤ, deriv G ((m : ℂ) * Real.pi / 5 - Real.pi * τ) =
      -10 * Complex.I * qPow τ (-5 / 4) * ModularForm.eta (10 * τ) ^ 3 := fun m ↦ by
    dsimp only [G]
    rw [deriv_theta4_scale_five _ hτ,
      show 5 * ((m : ℂ) * Real.pi / 5 - Real.pi * τ) =
        (m : ℂ) * Real.pi - Real.pi * (10 * τ) / 2 by ring,
      deriv_theta4_sub_pi_mul_tau_div_two_at_lattice h10τ
        (mem_periodLattice_iff.mpr ⟨m, 0, by simp⟩),
      show (m : ℂ) * Real.pi = (m : ℂ) * Real.pi + ((0 : ℤ) : ℂ) * Real.pi * (10 * τ) by
        push_cast; ring,
      deriv_theta1_int_mul_pi_add_int_mul_pi_tau h10τ m 0,
      deriv_theta1_zero_eq_two_mul_eta_cube h10τ]
    have hexp : Complex.exp (Complex.I * ((m : ℂ) * Real.pi +
        ((0 : ℤ) : ℂ) * Real.pi * (10 * τ))) = (-1 : ℂ) ^ m := by
      rw [Int.cast_zero, zero_mul, zero_mul, add_zero,
        show Complex.I * ((m : ℂ) * Real.pi) = (m : ℂ) * (Real.pi * Complex.I) by ring,
        Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have hsgn : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show m + m = 2 * m by ring,
        zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
    have hqpow : qPow (10 * τ) (-1 / 8) = qPow τ (-5 / 4) := by
      rw [qPow_mul_tau]; congr 1; norm_num
    rw [hexp, hqpow, add_zero]
    simp only [Int.cast_zero, neg_zero, zero_pow two_ne_zero, zero_div, qPow_zero, mul_one]
    linear_combination -10 * Complex.I * qPow τ (-5 / 4) * ModularForm.eta (10 * τ) ^ 3 * hsgn
  have hF_eval : ∀ m : ℤ, F ((m : ℂ) * Real.pi / 5 - Real.pi * τ) =
      Complex.I * qPow τ (-5 / 4) * (-1 : ℂ) ^ m *
        theta1 ((m : ℂ) * Real.pi / 5) (2 * τ) *
        theta1 (2 * ((m : ℂ) * Real.pi / 5)) (2 * τ) := fun m ↦ by
    dsimp only [F]
    set c : ℂ := (m : ℂ) * Real.pi / 5
    have h4 : theta4 (c - Real.pi * τ) (2 * τ) =
        -Complex.I * qPow τ (-1 / 4) * Complex.exp (Complex.I * c) * theta1 c (2 * τ) := by
      rw [show c - Real.pi * τ = c - Real.pi * (2 * τ) / 2 by ring,
        theta4_sub_pi_mul_tau_div_two c h2τ, qPow_mul_tau,
        show (2 : ℂ) * (-1 / 8) = -1 / 4 by norm_num]
    have h1 : theta1 (2 * (c - Real.pi * τ)) (2 * τ) =
        -qPow τ (-1) * Complex.exp (4 * Complex.I * c) * theta1 (2 * c) (2 * τ) := by
      have ht := theta1_add_int_mul_pi_add_int_mul_pi_tau (2 * c) h2τ 0 (-1)
      rw [show 2 * c + ((0 : ℤ) : ℂ) * Real.pi + ((-1 : ℤ) : ℂ) * Real.pi * (2 * τ) =
        2 * (c - Real.pi * τ) by push_cast; ring, qPow_mul_tau] at ht
      have hsgn : (-1 : ℂ) ^ ((0 : ℤ) + (-1 : ℤ)) = -1 := by norm_num
      rw [ht, hsgn]
      congr 2
      · push_cast; norm_num
      · congr 1; push_cast; ring
    have hqmul : qPow τ (-1 / 4) * qPow τ (-1) = qPow τ (-5 / 4) := by
      rw [← qPow_add]; congr 1; norm_num
    have hemul : Complex.exp (Complex.I * c) * Complex.exp (4 * Complex.I * c) =
        (-1 : ℂ) ^ m := by
      rw [← Complex.exp_add, show Complex.I * c + 4 * Complex.I * c =
        (m : ℂ) * (Real.pi * Complex.I) by dsimp only [c]; ring,
        Complex.exp_int_mul, Complex.exp_pi_mul_I]
    calc theta4 (c - Real.pi * τ) (2 * τ) * theta1 (2 * (c - Real.pi * τ)) (2 * τ)
        = Complex.I * (qPow τ (-1 / 4) * qPow τ (-1)) *
            (Complex.exp (Complex.I * c) * Complex.exp (4 * Complex.I * c)) *
            theta1 c (2 * τ) * theta1 (2 * c) (2 * τ) := by rw [h4, h1]; ring
      _ = _ := by rw [hqmul, hemul]
  have hprod5 := theta1_pi_div_five_mul_two_pi_div_five h2τ
  rw [show 5 * (2 * τ) = 10 * τ by ring] at hprod5
  have heta2 : ModularForm.eta (2 * τ) ≠ 0 := eta_ne_zero h2τ
  have heta10 : ModularForm.eta (10 * τ) ≠ 0 := eta_ne_zero h10τ
  have hsqrt5 : (Real.sqrt 5 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hs5 : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hq54 : qPow τ (-5 / 4) ≠ 0 := qPow_ne_zero _ _
  set K : ℂ := (Real.sqrt 5 : ℂ) * ModularForm.eta (2 * τ) / (10 * ModularForm.eta (10 * τ) ^ 2)
  have hFa0 : F (fifthTheta4ZeroFamily τ 0) / deriv G (fifthTheta4ZeroFamily τ 0) = 0 := by
    have ha : fifthTheta4ZeroFamily τ 0 = ((0 : ℤ) : ℂ) * Real.pi / 5 - Real.pi * τ := by
      rw [fifthTheta4ZeroFamily_eq]; rfl
    rw [ha, hF_eval 0]
    simp [theta1_zero]
  have hFa1 : F (fifthTheta4ZeroFamily τ 1) / deriv G (fifthTheta4ZeroFamily τ 1) = K := by
    have ha : fifthTheta4ZeroFamily τ 1 = ((1 : ℤ) : ℂ) * Real.pi / 5 - Real.pi * τ := by
      rw [fifthTheta4ZeroFamily_eq]; rfl
    rw [ha, hF_eval 1, hdG 1,
      show ((1 : ℤ) : ℂ) * Real.pi / 5 = Real.pi / 5 by push_cast; ring,
      show 2 * ((Real.pi : ℂ) / 5) = 2 * Real.pi / 5 by ring, mul_assoc, hprod5]
    have hsgn : (-1 : ℂ) ^ (1 : ℤ) = -1 := by norm_num
    rw [hsgn]; dsimp only [K]
    generalize qPow τ (-5 / 4) = q54 at hq54 ⊢
    generalize ModularForm.eta (10 * τ) = e10 at heta10 ⊢
    field_simp [Complex.I_ne_zero, hq54, heta10]
  have hFa2 : F (fifthTheta4ZeroFamily τ 2) / deriv G (fifthTheta4ZeroFamily τ 2) = K := by
    have ha : fifthTheta4ZeroFamily τ 2 = ((-1 : ℤ) : ℂ) * Real.pi / 5 - Real.pi * τ := by
      rw [fifthTheta4ZeroFamily_eq]; rfl
    rw [ha, hF_eval (-1), hdG (-1),
      show ((-1 : ℤ) : ℂ) * Real.pi / 5 = -(Real.pi / 5) by push_cast; ring,
      show 2 * -((Real.pi : ℂ) / 5) = -(2 * Real.pi / 5) by ring,
      theta1_neg, theta1_neg,
      show Complex.I * qPow τ (-5 / 4) * (-1 : ℂ) ^ (-1 : ℤ) * -theta1 (Real.pi / 5) (2 * τ) *
          -theta1 (2 * Real.pi / 5) (2 * τ) =
        Complex.I * qPow τ (-5 / 4) * (-1 : ℂ) ^ (-1 : ℤ) *
          (theta1 (Real.pi / 5) (2 * τ) * theta1 (2 * Real.pi / 5) (2 * τ)) by ring,
      hprod5]
    have hsgn : (-1 : ℂ) ^ (-1 : ℤ) = -1 := by norm_num
    rw [hsgn]; dsimp only [K]
    generalize qPow τ (-5 / 4) = q54 at hq54 ⊢
    generalize ModularForm.eta (10 * τ) = e10 at heta10 ⊢
    field_simp [Complex.I_ne_zero, hq54, heta10]
  have hFa3 : F (fifthTheta4ZeroFamily τ 3) / deriv G (fifthTheta4ZeroFamily τ 3) = -K := by
    have ha : fifthTheta4ZeroFamily τ 3 = ((2 : ℤ) : ℂ) * Real.pi / 5 - Real.pi * τ := by
      rw [fifthTheta4ZeroFamily_eq]; rfl
    rw [ha, hF_eval 2, hdG 2]
    have h45 : theta1 (2 * (((2 : ℤ) : ℂ) * Real.pi / 5)) (2 * τ) =
        theta1 (Real.pi / 5) (2 * τ) := by
      rw [show 2 * (((2 : ℤ) : ℂ) * Real.pi / 5) = -(Real.pi / 5) + Real.pi by push_cast; ring,
        theta1_add_pi _ h2τ, theta1_neg, neg_neg]
    rw [h45, show ((2 : ℤ) : ℂ) * Real.pi / 5 = 2 * Real.pi / 5 by push_cast; ring,
      show Complex.I * qPow τ (-5 / 4) * (-1 : ℂ) ^ (2 : ℤ) *
          theta1 (2 * Real.pi / 5) (2 * τ) * theta1 (Real.pi / 5) (2 * τ) =
        Complex.I * qPow τ (-5 / 4) * (-1 : ℂ) ^ (2 : ℤ) *
          (theta1 (Real.pi / 5) (2 * τ) * theta1 (2 * Real.pi / 5) (2 * τ)) by ring,
      hprod5]
    have hsgn : (-1 : ℂ) ^ (2 : ℤ) = 1 := by norm_num
    rw [hsgn]; dsimp only [K]
    generalize qPow τ (-5 / 4) = q54 at hq54 ⊢
    generalize ModularForm.eta (10 * τ) = e10 at heta10 ⊢
    field_simp [Complex.I_ne_zero, hq54, heta10]
  have hFa4 : F (fifthTheta4ZeroFamily τ 4) / deriv G (fifthTheta4ZeroFamily τ 4) = -K := by
    have ha : fifthTheta4ZeroFamily τ 4 = ((-2 : ℤ) : ℂ) * Real.pi / 5 - Real.pi * τ := by
      rw [fifthTheta4ZeroFamily_eq]; rfl
    rw [ha, hF_eval (-2), hdG (-2)]
    have h45 : theta1 (2 * (((-2 : ℤ) : ℂ) * Real.pi / 5)) (2 * τ) =
        -theta1 (Real.pi / 5) (2 * τ) := by
      rw [show 2 * (((-2 : ℤ) : ℂ) * Real.pi / 5) = -(-(Real.pi / 5) + Real.pi) by
        push_cast; ring, theta1_neg, theta1_add_pi _ h2τ, theta1_neg, neg_neg]
    rw [h45, show ((-2 : ℤ) : ℂ) * Real.pi / 5 = -(2 * Real.pi / 5) by push_cast; ring,
      theta1_neg,
      show Complex.I * qPow τ (-5 / 4) * (-1 : ℂ) ^ (-2 : ℤ) *
          -theta1 (2 * Real.pi / 5) (2 * τ) * -theta1 (Real.pi / 5) (2 * τ) =
        Complex.I * qPow τ (-5 / 4) * (-1 : ℂ) ^ (-2 : ℤ) *
          (theta1 (Real.pi / 5) (2 * τ) * theta1 (2 * Real.pi / 5) (2 * τ)) by ring,
      hprod5]
    have hsgn : (-1 : ℂ) ^ (-2 : ℤ) = 1 := by norm_num
    rw [hsgn]; dsimp only [K]
    generalize qPow τ (-5 / 4) = q54 at hq54 ⊢
    generalize ModularForm.eta (10 * τ) = e10 at heta10 ⊢
    field_simp [Complex.I_ne_zero, hq54, heta10]
  let S : ℂ → ℂ := fun w ↦
    deriv (fun u ↦ theta4 u (2 * τ)) (w - Real.pi / 5) / theta4 (w - Real.pi / 5) (2 * τ) +
      deriv (fun u ↦ theta4 u (2 * τ)) (w + Real.pi / 5) / theta4 (w + Real.pi / 5) (2 * τ) -
      deriv (fun u ↦ theta4 u (2 * τ)) (w - 2 * Real.pi / 5) /
        theta4 (w - 2 * Real.pi / 5) (2 * τ) -
      deriv (fun u ↦ theta4 u (2 * τ)) (w + 2 * Real.pi / 5) /
        theta4 (w + 2 * Real.pi / 5) (2 * τ)
  have hdec_S : ∀ w : ℂ, G w ≠ 0 → F w / G w = C + K * S w := fun w hw ↦ by
    have h1 := theta4_shift_ne_zero_of_theta4_five_mul_ne_zero hτ hw 1
    have h2 := theta4_shift_ne_zero_of_theta4_five_mul_ne_zero hτ hw (-1)
    have h3 := theta4_shift_ne_zero_of_theta4_five_mul_ne_zero hτ hw 2
    have h4 := theta4_shift_ne_zero_of_theta4_five_mul_ne_zero hτ hw (-2)
    simp only [Int.cast_one, one_mul, Int.cast_neg, neg_mul, Int.cast_ofNat] at h1 h2 h3 h4
    rw [show w - -(Real.pi : ℂ) / 5 = w + Real.pi / 5 by ring] at h2
    rw [show w - -(2 * (Real.pi : ℂ)) / 5 = w + 2 * Real.pi / 5 by ring] at h4
    rw [show 2 * (Real.pi : ℂ) / 5 = 2 * Real.pi / 5 by ring] at h3
    have hb1 := deriv_theta1_div_add_pi_mul_tau_div_two h2τ h1
    have hb2 := deriv_theta1_div_add_pi_mul_tau_div_two h2τ h2
    have hb3 := deriv_theta1_div_add_pi_mul_tau_div_two h2τ h3
    have hb4 := deriv_theta1_div_add_pi_mul_tau_div_two h2τ h4
    have ha0 : fifthTheta4ZeroFamily τ 0 = -Real.pi * τ := by
      simp [fifthTheta4ZeroFamily, fifthPiZeroFamily]
    have ha1 : fifthTheta4ZeroFamily τ 1 = Real.pi / 5 - Real.pi * τ := by
      simp [fifthTheta4ZeroFamily, fifthPiZeroFamily]
    have ha2 : fifthTheta4ZeroFamily τ 2 = -Real.pi / 5 - Real.pi * τ := by
      simp [fifthTheta4ZeroFamily, fifthPiZeroFamily]
    have ha3 : fifthTheta4ZeroFamily τ 3 = 2 * Real.pi / 5 - Real.pi * τ := by
      simp [fifthTheta4ZeroFamily, fifthPiZeroFamily]
    have ha4 : fifthTheta4ZeroFamily τ 4 = -2 * Real.pi / 5 - Real.pi * τ := by
      simp [fifthTheta4ZeroFamily, fifthPiZeroFamily]
    have h := hdec w hw
    rw [Fin.sum_univ_five, hFa0, hFa1, hFa2, hFa3, hFa4, ha0, ha1, ha2, ha3, ha4,
      zero_mul, zero_add] at h
    rw [show w - (Real.pi / 5 - Real.pi * τ) = (w - Real.pi / 5) + Real.pi * (2 * τ) / 2 by
        ring, hb1,
      show w - (-Real.pi / 5 - Real.pi * τ) = (w + Real.pi / 5) + Real.pi * (2 * τ) / 2 by
        ring, hb2,
      show w - (2 * Real.pi / 5 - Real.pi * τ) = (w - 2 * Real.pi / 5) + Real.pi * (2 * τ) / 2 by
        ring, hb3,
      show w - (-2 * Real.pi / 5 - Real.pi * τ) = (w + 2 * Real.pi / 5) + Real.pi * (2 * τ) / 2 by
        ring, hb4] at h
    rw [h]
    dsimp only [S]
    ring
  have hC0 : C = 0 := by
    have hG0 : G 0 ≠ 0 := by
      dsimp only [G]; rw [mul_zero]; exact theta4_zero_ne_zero h10τ
    have h0 := hdec_S 0 hG0
    have hF0 : F 0 = 0 := by dsimp only [F]; simp [theta1_zero]
    have hS0 : S 0 = 0 := by
      dsimp only [S]
      rw [show (0 : ℂ) - Real.pi / 5 = -(Real.pi / 5) by ring,
        show (0 : ℂ) + Real.pi / 5 = Real.pi / 5 by ring,
        show (0 : ℂ) - 2 * Real.pi / 5 = -(2 * Real.pi / 5) by ring,
        show (0 : ℂ) + 2 * Real.pi / 5 = 2 * Real.pi / 5 by ring,
        deriv_theta4_div_neg, deriv_theta4_div_neg]
      ring
    rw [hF0, zero_div, hS0, mul_zero, add_zero] at h0
    exact h0.symm
  have hz_eq := hdec_S z hz
  rw [hC0, zero_add] at hz_eq
  calc 2 * (Real.sqrt 5 : ℂ) * ModularForm.eta (10 * τ) ^ 2 * theta4 z (2 * τ) *
        theta1 (2 * z) (2 * τ) / (ModularForm.eta (2 * τ) * theta4 (5 * z) (10 * τ))
      = (2 * (Real.sqrt 5 : ℂ) * ModularForm.eta (10 * τ) ^ 2 / ModularForm.eta (2 * τ)) *
          (F z / G z) := by dsimp only [F, G]; ring
    _ = (2 * (Real.sqrt 5 : ℂ) * ModularForm.eta (10 * τ) ^ 2 / ModularForm.eta (2 * τ)) *
          (K * S z) := by rw [hz_eq]
    _ = ((Real.sqrt 5 : ℂ) ^ 2 / 5) * S z := by
          dsimp only [K]
          generalize S z = sz
          generalize ModularForm.eta (2 * τ) = e2 at heta2 ⊢
          generalize ModularForm.eta (10 * τ) = e10 at heta10 ⊢
          field_simp [heta2, heta10]
          ring
    _ = S z := by rw [hs5]; ring

/-- **Ramanujan--Liu half-modulus Lambert series identity**: for $\mathrm{Im}\,\tau > 0$ and
$|\mathrm{Im}\,z| < \pi\,\mathrm{Im}\,\tau$,
$$\sum_{n=0}^{\infty} \left(\frac{n+1}{5}\right)
  \frac{q^{n+1}}{1 - q^{2(n+1)}}\,\sin(2(n+1)z)
  = \frac{\eta(10\tau)^2\,\theta_4(z \mid 2\tau)\,\theta_1(2z \mid 2\tau)}
         {2\,\eta(2\tau)\,\theta_4(5z \mid 10\tau)}.$$ -/
theorem ramanujan_half_modulus_lambert_theta4_theta1 {z τ : ℂ} (hτ : 0 < τ.im)
    (hz_im : |z.im| < Real.pi * τ.im) :
    ∑' n : ℕ, (jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ) *
        (qParam τ ^ (n + 1) / (1 - qParam τ ^ (2 * (n + 1)))) *
        Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * z) =
      ModularForm.eta (10 * τ) ^ 2 * theta4 z (2 * τ) * theta1 (2 * z) (2 * τ) /
        (2 * ModularForm.eta (2 * τ) * theta4 (5 * z) (10 * τ)) := by
  have h2τ := im_mul_pos hτ 2 (by norm_num) (by norm_num)
  have h10τ := im_mul_pos hτ 10 (by norm_num) (by norm_num)
  have h5im : |(5 * z).im| < Real.pi * (10 * τ).im / 2 := by
    have h1 : (5 * z).im = 5 * z.im := by simp
    have h2 : (10 * τ).im = 10 * τ.im := by simp
    rw [h1, h2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    linarith
  have hz5 : theta4 (5 * z) (10 * τ) ≠ 0 := theta4_ne_zero_of_abs_im_lt h10τ h5im
  have him_shift : ∀ c : ℝ, |(z + (c : ℂ)).im| < Real.pi * (2 * τ).im / 2 := fun c ↦ by
    have h2 : (2 * τ).im = 2 * τ.im := by simp
    rw [Complex.add_im, Complex.ofReal_im, add_zero, h2]
    linarith
  have him_sub : ∀ c : ℝ, |(z - (c : ℂ)).im| < Real.pi * (2 * τ).im / 2 := fun c ↦ by
    have h2 : (2 * τ).im = 2 * τ.im := by simp
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero, h2]
    linarith
  have hs1 := hasSum_logDeriv_theta4 (z := z - Real.pi / 5) h2τ
    (by simpa using him_sub (Real.pi / 5))
  have hs2 := hasSum_logDeriv_theta4 (z := z + Real.pi / 5) h2τ
    (by simpa using him_shift (Real.pi / 5))
  have hs3 := hasSum_logDeriv_theta4 (z := z - 2 * Real.pi / 5) h2τ
    (by simpa using him_sub (2 * Real.pi / 5))
  have hs4 := hasSum_logDeriv_theta4 (z := z + 2 * Real.pi / 5) h2τ
    (by simpa using him_shift (2 * Real.pi / 5))
  have hcomb := (((hs1.add hs2).sub hs3).sub hs4).tsum_eq
  have htsum_eq : (4 * (Real.sqrt 5 : ℂ)) *
        (∑' n : ℕ, (jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ) *
          (qParam τ ^ (n + 1) / (1 - qParam τ ^ (2 * (n + 1)))) *
          Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * z)) =
      deriv (fun w ↦ theta4 w (2 * τ)) (z - Real.pi / 5) / theta4 (z - Real.pi / 5) (2 * τ) +
        deriv (fun w ↦ theta4 w (2 * τ)) (z + Real.pi / 5) / theta4 (z + Real.pi / 5) (2 * τ) -
        deriv (fun w ↦ theta4 w (2 * τ)) (z - 2 * Real.pi / 5) /
          theta4 (z - 2 * Real.pi / 5) (2 * τ) -
        deriv (fun w ↦ theta4 w (2 * τ)) (z + 2 * Real.pi / 5) /
          theta4 (z + 2 * Real.pi / 5) (2 * τ) := by
    rw [← hcomb, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    set m : ℕ := n + 1
    have hm_cast : ((n : ℂ) + 1) = (m : ℂ) := by dsimp only [m]; push_cast; rfl
    have hq_num : qPow (2 * τ) ((m : ℂ) / 2) = qParam τ ^ m := by
      rw [qPow_mul_tau, show 2 * ((m : ℂ) / 2) = (m : ℂ) by ring, qPow_natCast]
    have hq_den : qParam (2 * τ) ^ m = qParam τ ^ (2 * m) := by
      rw [← qPow_natCast, qPow_mul_tau, show (2 : ℂ) * (m : ℂ) = ((2 * m : ℕ) : ℂ) by
        push_cast; ring, qPow_natCast]
    have htrig1 : Complex.sin (2 * (m : ℂ) * (z - Real.pi / 5)) +
          Complex.sin (2 * (m : ℂ) * (z + Real.pi / 5)) =
        2 * Complex.cos (2 * (m : ℂ) * Real.pi / 5) * Complex.sin (2 * (m : ℂ) * z) := by
      rw [show 2 * (m : ℂ) * (z - Real.pi / 5) = 2 * (m : ℂ) * z - 2 * (m : ℂ) * Real.pi / 5 by
          ring,
        show 2 * (m : ℂ) * (z + Real.pi / 5) = 2 * (m : ℂ) * z + 2 * (m : ℂ) * Real.pi / 5 by
          ring,
        Complex.sin_sub, Complex.sin_add]
      ring
    have htrig2 : Complex.sin (2 * (m : ℂ) * (z - 2 * Real.pi / 5)) +
          Complex.sin (2 * (m : ℂ) * (z + 2 * Real.pi / 5)) =
        2 * Complex.cos (4 * (m : ℂ) * Real.pi / 5) * Complex.sin (2 * (m : ℂ) * z) := by
      rw [show 2 * (m : ℂ) * (z - 2 * Real.pi / 5) =
          2 * (m : ℂ) * z - 4 * (m : ℂ) * Real.pi / 5 by ring,
        show 2 * (m : ℂ) * (z + 2 * Real.pi / 5) =
          2 * (m : ℂ) * z + 4 * (m : ℂ) * Real.pi / 5 by ring,
        Complex.sin_sub, Complex.sin_add]
      ring
    have hcos := cos_fifth_root_jacobiSym m
    dsimp only [m] at hm_cast hq_num hq_den htrig1 htrig2 hcos ⊢
    rw [hm_cast, hq_num, hq_den]
    calc 4 * (Real.sqrt 5 : ℂ) * ((jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ) *
          (qParam τ ^ (n + 1) / (1 - qParam τ ^ (2 * (n + 1)))) *
          Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * z))
        = 4 * (qParam τ ^ (n + 1) / (1 - qParam τ ^ (2 * (n + 1)))) *
            (2 * (((Real.sqrt 5 : ℂ) / 2) * (jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ)) *
              Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * z)) := by ring
      _ = 4 * (qParam τ ^ (n + 1) / (1 - qParam τ ^ (2 * (n + 1)))) *
            (2 * (Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * Real.pi / 5) -
              Complex.cos (4 * ((n + 1 : ℕ) : ℂ) * Real.pi / 5)) *
              Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * z)) := by rw [hcos]
      _ = 4 * (qParam τ ^ (n + 1) / (1 - qParam τ ^ (2 * (n + 1)))) *
            ((Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (z - Real.pi / 5)) +
                Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (z + Real.pi / 5))) -
              (Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (z - 2 * Real.pi / 5)) +
                Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (z + 2 * Real.pi / 5)))) := by
          linear_combination -4 * (qParam τ ^ (n + 1) / (1 - qParam τ ^ (2 * (n + 1)))) *
            (htrig1 - htrig2)
      _ = _ := by push_cast; ring
  have hmero := theta4_theta1_two_mul_div_theta4_five_mul_decomposition hτ hz5
  have h4sqrt5 : 4 * (Real.sqrt 5 : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
  apply mul_left_cancel₀ h4sqrt5
  linear_combination htsum_eq - hmero

/-! ### 3. Limit at `z = 0` and Specializations at `z = \pi/3` and `z = \pi/4` -/

private lemma tendsto_div_id_nhdsNE_zero {g : ℂ → ℂ} {g' : ℂ} (hg0 : g 0 = 0)
    (hg : HasDerivAt g g' 0) :
    Filter.Tendsto (fun w : ℂ ↦ g w / w) (𝓝[≠] 0) (𝓝 g') := by
  have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hg
  refine hsl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w _hw
  simp only [smul_eq_mul, zero_add, hg0, sub_zero, div_eq_mul_inv, mul_comm]

private lemma norm_jacobiSym_le_one (a : ℤ) (b : ℕ) : ‖(jacobiSym a b : ℂ)‖ ≤ 1 := by
  rcases jacobiSym.trichotomy a b with h | h | h <;> simp [h]

private lemma summable_nat_add_one_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * r ^ (n + 1) := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hs := (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).comp_injective Nat.succ_injective
  simpa only [Function.comp_def, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, pow_one] using hs

/-- **Shen's half-modulus Dedekind $\eta$-quotient identity**: for $\mathrm{Im}\,\tau > 0$,
$$\sum_{n=0}^{\infty} \left(\frac{n+1}{5}\right)
  \frac{(n+1) q^{n+1}}{1 - q^{2(n+1)}}
  = \frac{\eta(\tau)^2\,\eta(2\tau)\,\eta(10\tau)^3}{\eta(5\tau)^2}.$$ -/
theorem shen_half_modulus_eta_quotient {τ : ℂ} (hτ : 0 < τ.im) :
    ∑' n : ℕ, (jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ) *
        (((n + 1 : ℕ) : ℂ) * qParam τ ^ (n + 1) / (1 - qParam τ ^ (2 * (n + 1)))) =
      ModularForm.eta τ ^ 2 * ModularForm.eta (2 * τ) * ModularForm.eta (10 * τ) ^ 3 /
        ModularForm.eta (5 * τ) ^ 2 := by
  have h2τ := im_mul_pos hτ 2 (by norm_num) (by norm_num)
  have h5τ := im_mul_pos hτ 5 (by norm_num) (by norm_num)
  have h10τ := im_mul_pos hτ 10 (by norm_num) (by norm_num)
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  have hq0 : 0 ≤ ‖qParam τ‖ := norm_nonneg _
  have h1q2 : 0 < 1 - ‖qParam τ‖ ^ 2 :=
    sub_pos.mpr (by nlinarith [hq, hq0])
  have hofReal : Filter.Tendsto (Complex.ofReal : ℝ → ℂ) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨Complex.continuous_ofReal.tendsto 0 |>.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact Complex.ofReal_ne_zero.mpr ht
  have ht_th1 : Filter.Tendsto (fun t : ℝ ↦ theta1 (2 * (t : ℂ)) (2 * τ) / (2 * (t : ℂ)))
      (𝓝[≠] 0) (𝓝 (2 * ModularForm.eta (2 * τ) ^ 3)) := by
    have hmul2 : Filter.Tendsto (fun t : ℝ ↦ 2 * (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      have hc : Continuous fun t : ℝ ↦ (2 : ℂ) * (t : ℂ) := by fun_prop
      refine tendsto_nhdsWithin_iff.mpr
        ⟨by simpa only [Complex.ofReal_zero, mul_zero] using
          (hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr ht)
    have h := tendsto_div_id_nhdsNE_zero (theta1_zero (2 * τ))
      (differentiable_theta1 h2τ 0).hasDerivAt
    rw [deriv_theta1_zero_eq_two_mul_eta_cube h2τ] at h
    exact h.comp hmul2
  have ht_th4_num : Filter.Tendsto (fun t : ℝ ↦ theta4 (t : ℂ) (2 * τ)) (𝓝[≠] 0)
      (𝓝 (ModularForm.eta τ ^ 2 / ModularForm.eta (2 * τ))) := by
    have h := ((differentiable_theta4 h2τ).continuous.tendsto 0).comp
      (hofReal.mono_right nhdsWithin_le_nhds)
    rw [theta4_zero_eq_eta h2τ, show 2 * τ / 2 = τ by ring] at h
    exact h
  have ht_th4_den : Filter.Tendsto (fun t : ℝ ↦ theta4 (5 * (t : ℂ)) (10 * τ)) (𝓝[≠] 0)
      (𝓝 (ModularForm.eta (5 * τ) ^ 2 / ModularForm.eta (10 * τ))) := by
    have hc : Continuous fun w : ℂ ↦ theta4 (5 * w) (10 * τ) :=
      ((differentiable_theta4 h10τ).comp ((differentiable_const (5 : ℂ)).mul
        differentiable_id)).continuous
    have h := (hc.tendsto 0).comp (hofReal.mono_right nhdsWithin_le_nhds)
    dsimp only [Function.comp_def] at h
    rw [mul_zero, theta4_zero_eq_eta h10τ, show 10 * τ / 2 = 5 * τ by ring] at h
    exact h
  have heta1 : ModularForm.eta τ ≠ 0 := eta_ne_zero hτ
  have heta2 : ModularForm.eta (2 * τ) ≠ 0 := eta_ne_zero h2τ
  have heta5 : ModularForm.eta (5 * τ) ≠ 0 := eta_ne_zero h5τ
  have heta10 : ModularForm.eta (10 * τ) ≠ 0 := eta_ne_zero h10τ
  have hden_ne : 2 * ModularForm.eta (2 * τ) *
      (ModularForm.eta (5 * τ) ^ 2 / ModularForm.eta (10 * τ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero heta2) (div_ne_zero (pow_ne_zero 2 heta5) heta10)
  have ht_rhs : Filter.Tendsto
      (fun t : ℝ ↦
        ModularForm.eta (10 * τ) ^ 2 * theta4 (t : ℂ) (2 * τ) *
            theta1 (2 * (t : ℂ)) (2 * τ) /
          (2 * ModularForm.eta (2 * τ) * theta4 (5 * (t : ℂ)) (10 * τ)) / (2 * (t : ℂ)))
      (𝓝[≠] 0)
      (𝓝 (ModularForm.eta τ ^ 2 * ModularForm.eta (2 * τ) * ModularForm.eta (10 * τ) ^ 3 /
        ModularForm.eta (5 * τ) ^ 2)) := by
    have hnum :=
      ((tendsto_const_nhds (x := ModularForm.eta (10 * τ) ^ 2)).mul ht_th4_num).mul ht_th1
    have hden := (tendsto_const_nhds (x := 2 * ModularForm.eta (2 * τ))).mul ht_th4_den
    have hq_lim := hnum.div hden hden_ne
    have hval : ModularForm.eta (10 * τ) ^ 2 *
          (ModularForm.eta τ ^ 2 / ModularForm.eta (2 * τ)) *
          (2 * ModularForm.eta (2 * τ) ^ 3) /
          (2 * ModularForm.eta (2 * τ) *
            (ModularForm.eta (5 * τ) ^ 2 / ModularForm.eta (10 * τ))) =
        ModularForm.eta τ ^ 2 * ModularForm.eta (2 * τ) * ModularForm.eta (10 * τ) ^ 3 /
          ModularForm.eta (5 * τ) ^ 2 := by
      generalize ModularForm.eta τ = e1 at heta1 ⊢
      generalize ModularForm.eta (2 * τ) = e2 at heta2 ⊢
      generalize ModularForm.eta (5 * τ) = e5 at heta5 ⊢
      generalize ModularForm.eta (10 * τ) = e10 at heta10 ⊢
      field_simp [heta2, heta5, heta10]
    rw [hval] at hq_lim
    refine hq_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htc : 2 * (t : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr ht)
    simp only [Pi.div_apply]
    ring
  let f : ℝ → ℕ → ℂ := fun t n ↦
    (jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ) *
      (qParam τ ^ (n + 1) / (1 - qParam τ ^ (2 * (n + 1)))) *
      (Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (t : ℂ)) / (2 * (t : ℂ)))
  let g : ℕ → ℂ := fun n ↦
    (jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ) *
      (((n + 1 : ℕ) : ℂ) * qParam τ ^ (n + 1) / (1 - qParam τ ^ (2 * (n + 1))))
  let bound : ℕ → ℝ := fun n ↦
    ((n + 1 : ℕ) : ℝ) * ‖qParam τ‖ ^ (n + 1) / (1 - ‖qParam τ‖ ^ 2)
  have hsum_bound : Summable bound :=
    (summable_nat_add_one_mul_geom hq0 hq).div_const (1 - ‖qParam τ‖ ^ 2)
  have hab : ∀ n : ℕ, Filter.Tendsto (fun t : ℝ ↦ f t n) (𝓝[≠] 0) (𝓝 (g n)) := by
    intro n
    have hd : HasDerivAt (fun w : ℂ ↦ Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * w))
        (2 * ((n + 1 : ℕ) : ℂ)) 0 := by
      have h := (Complex.hasDerivAt_sin (2 * ((n + 1 : ℕ) : ℂ) * 0)).comp 0
        ((hasDerivAt_id (0 : ℂ)).const_mul (2 * ((n + 1 : ℕ) : ℂ)))
      simpa only [Function.comp_def, mul_zero, mul_one, Complex.cos_zero, one_mul] using h
    have hts : Filter.Tendsto
        (fun t : ℝ ↦ Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (t : ℂ)) / (2 * (t : ℂ)))
        (𝓝[≠] 0) (𝓝 ((n + 1 : ℕ) : ℂ)) := by
      have h1 := ((tendsto_div_id_nhdsNE_zero (by simp) hd).comp hofReal).div_const (2 : ℂ)
      rw [show (2 * ((n + 1 : ℕ) : ℂ)) / 2 = ((n + 1 : ℕ) : ℂ) by ring] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _ht
      simp only [Function.comp_def, div_div, mul_comm (t : ℂ) 2]
    have hlim : (jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ) *
        (qParam τ ^ (n + 1) / (1 - qParam τ ^ (2 * (n + 1)))) * ((n + 1 : ℕ) : ℂ) = g n := by
      dsimp only [g]; ring
    simpa only [f, hlim] using hts.const_mul
      ((jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ) *
        (qParam τ ^ (n + 1) / (1 - qParam τ ^ (2 * (n + 1)))))
  have hbound : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ n : ℕ, ‖f t n‖ ≤ bound n := by
    refine Filter.Eventually.of_forall fun t n ↦ ?_
    have h1q_le : 1 - ‖qParam τ‖ ^ 2 ≤ ‖1 - qParam τ ^ (2 * (n + 1))‖ := by
      have hpow_le : ‖qParam τ ^ (2 * (n + 1))‖ ≤ ‖qParam τ‖ ^ 2 := by
        rw [norm_pow, pow_mul, pow_succ']
        exact mul_le_of_le_one_right (sq_nonneg _)
          (pow_le_one₀ (sq_nonneg _) (by nlinarith [hq, hq0]))
      have hrev := norm_sub_norm_le (1 : ℂ) (qParam τ ^ (2 * (n + 1)))
      rw [norm_one] at hrev
      linarith
    have hq_div : ‖qParam τ ^ (n + 1) / (1 - qParam τ ^ (2 * (n + 1)))‖ ≤
        ‖qParam τ‖ ^ (n + 1) / (1 - ‖qParam τ‖ ^ 2) := by
      rw [norm_div, norm_pow]
      exact div_le_div₀ (pow_nonneg hq0 _) le_rfl h1q2 h1q_le
    have hsin_le : ‖Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (t : ℂ)) / (2 * (t : ℂ))‖ ≤
        ((n + 1 : ℕ) : ℝ) := by
      have hreal : Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (t : ℂ)) / (2 * (t : ℂ)) =
          ((Real.sin (2 * ((n + 1 : ℕ) : ℝ) * t) / (2 * t) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_div]
      by_cases ht0 : t = 0
      · subst ht0
        simp only [mul_zero, Real.sin_zero, abs_zero, div_zero]
        exact Nat.cast_nonneg _
      · have hle : |Real.sin (2 * ((n + 1 : ℕ) : ℝ) * t)| ≤ |((n + 1 : ℕ) : ℝ) * (2 * t)| := by
          rw [show ((n + 1 : ℕ) : ℝ) * (2 * t) = 2 * ((n + 1 : ℕ) : ℝ) * t by ring]
          exact Real.abs_sin_le_abs
        rw [abs_mul,
          show |((n + 1 : ℕ) : ℝ)| = ((n + 1 : ℕ) : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
          at hle
        exact (div_le_div_of_nonneg_right hle (abs_nonneg (2 * t))).trans_eq
          (mul_div_cancel_right₀ _ (abs_ne_zero.mpr (mul_ne_zero two_ne_zero ht0)))
    dsimp only [f, bound]
    rw [norm_mul, norm_mul]
    calc ‖(jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ)‖ *
          ‖qParam τ ^ (n + 1) / (1 - qParam τ ^ (2 * (n + 1)))‖ *
          ‖Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (t : ℂ)) / (2 * (t : ℂ))‖
        ≤ 1 * (‖qParam τ‖ ^ (n + 1) / (1 - ‖qParam τ‖ ^ 2)) * ((n + 1 : ℕ) : ℝ) := by
          gcongr
          exact norm_jacobiSym_le_one _ _
      _ = ((n + 1 : ℕ) : ℝ) * ‖qParam τ‖ ^ (n + 1) / (1 - ‖qParam τ‖ ^ 2) := by ring
  have ht_tsum := tendsto_tsum_of_dominated_convergence hsum_bound hab hbound
  have hev_eq : (fun t : ℝ ↦ ∑' n : ℕ, f t n) =ᶠ[𝓝[≠] 0]
      fun t : ℝ ↦
        ModularForm.eta (10 * τ) ^ 2 * theta4 (t : ℂ) (2 * τ) *
            theta1 (2 * (t : ℂ)) (2 * τ) /
          (2 * ModularForm.eta (2 * τ) * theta4 (5 * (t : ℂ)) (10 * τ)) / (2 * (t : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with t _ht
    have him : |(t : ℂ).im| < Real.pi * τ.im := by
      simpa [abs_zero] using mul_pos Real.pi_pos hτ
    have hc := congrArg (fun u ↦ u / (2 * (t : ℂ)))
      (ramanujan_half_modulus_lambert_theta4_theta1 hτ him)
    rw [← tsum_div_const] at hc
    have hsum_f : (∑' n : ℕ, (jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ) *
        (qParam τ ^ (n + 1) / (1 - qParam τ ^ (2 * (n + 1)))) *
        Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (t : ℂ)) / (2 * (t : ℂ))) = ∑' n : ℕ, f t n := by
      refine tsum_congr fun n ↦ ?_
      dsimp only [f]; ring
    rw [hsum_f] at hc
    exact hc
  exact tendsto_nhds_unique ht_tsum (ht_rhs.congr' hev_eq.symm)

private lemma sin_two_mul_pi_div_three (m : ℕ) :
    Complex.sin (2 * (m : ℂ) * (Real.pi / 3)) =
      ((Real.sqrt 3 : ℂ) / 2) * (jacobiSym (m : ℤ) 3 : ℂ) := by
  set q := m / 3
  set r := m % 3
  have hm : m = 3 * q + r := (Nat.div_add_mod m 3).symm
  have hr : r < 3 := Nat.mod_lt m (by decide)
  have hmC : (m : ℂ) = 3 * (q : ℂ) + (r : ℂ) := by exact_mod_cast hm
  have hper : Complex.sin (2 * (m : ℂ) * (Real.pi / 3)) =
      Complex.sin (2 * (r : ℂ) * (Real.pi / 3)) := by
    rw [hmC, show 2 * (3 * (q : ℂ) + (r : ℂ)) * (Real.pi / 3) =
      2 * (r : ℂ) * (Real.pi / 3) + (q : ℂ) * (2 * Real.pi) by ring]
    induction q with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, Complex.sin_add_two_pi, ih]
  have hj : jacobiSym (m : ℤ) 3 = jacobiSym (r : ℤ) 3 := by
    rw [jacobiSym.mod_left (m : ℤ) 3]
    exact congrArg (fun x : ℤ ↦ jacobiSym x 3) (by exact_mod_cast (rfl : m % 3 = r))
  have hs3 : Complex.sin (Real.pi / 3) = (Real.sqrt 3 : ℂ) / 2 := by
    rw [← Complex.ofReal_ofNat 3, ← Complex.ofReal_div, ← Complex.ofReal_sin,
      Real.sin_pi_div_three]
    push_cast; rfl
  rw [hper, hj]
  interval_cases r
  · norm_num [Complex.sin_zero]
  · rw [show 2 * ((1 : ℕ) : ℂ) * (Real.pi / 3) = Real.pi - Real.pi / 3 by push_cast; ring,
      Complex.sin_pi_sub, hs3]
    have hj1 : jacobiSym ((1 : ℕ) : ℤ) 3 = 1 := by norm_num
    rw [hj1, Int.cast_one, mul_one]
  · rw [show 2 * ((2 : ℕ) : ℂ) * (Real.pi / 3) = Real.pi / 3 + Real.pi by push_cast; ring,
      Complex.sin_add_pi, hs3]
    have hj2 : jacobiSym ((2 : ℕ) : ℤ) 3 = -1 := by norm_num
    rw [hj2, Int.cast_neg, Int.cast_one]
    ring

/-- **Repaired Ramanujan--Liu half-modulus $\eta$-quotient identity of modulus $30$**: for
$\mathrm{Im}\,\tau > 0$,
$$\sum_{n=0}^{\infty} \left(\frac{n+1}{15}\right)
  \frac{q^{n+1}}{1 - q^{2(n+1)}}
  = \frac{\eta(2\tau)\,\eta(3\tau)\,\eta(5\tau)\,\eta(30\tau)}
         {\eta(\tau)\,\eta(15\tau)}.$$ -/
theorem ramanujan_half_modulus_eta_quotient_thirty {τ : ℂ} (hτ : 0 < τ.im) :
    ∑' n : ℕ, (jacobiSym ((n + 1 : ℕ) : ℤ) 15 : ℂ) *
        (qParam τ ^ (n + 1) / (1 - qParam τ ^ (2 * (n + 1)))) =
      ModularForm.eta (2 * τ) * ModularForm.eta (3 * τ) * ModularForm.eta (5 * τ) *
          ModularForm.eta (30 * τ) /
        (ModularForm.eta τ * ModularForm.eta (15 * τ)) := by
  have h2τ := im_mul_pos hτ 2 (by norm_num) (by norm_num)
  have h5τ := im_mul_pos hτ 5 (by norm_num) (by norm_num)
  have h10τ := im_mul_pos hτ 10 (by norm_num) (by norm_num)
  have him : |((Real.pi : ℂ) / 3).im| < Real.pi * τ.im := by
    simpa [abs_zero] using mul_pos Real.pi_pos hτ
  have hspec := ramanujan_half_modulus_lambert_theta4_theta1 hτ him
  have hsin : ∀ n : ℕ,
      (jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ) *
          (qParam τ ^ (n + 1) / (1 - qParam τ ^ (2 * (n + 1)))) *
          Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (Real.pi / 3)) =
        ((Real.sqrt 3 : ℂ) / 2) * ((jacobiSym ((n + 1 : ℕ) : ℤ) 15 : ℂ) *
          (qParam τ ^ (n + 1) / (1 - qParam τ ^ (2 * (n + 1))))) := fun n ↦ by
    have hmul : jacobiSym ((n + 1 : ℕ) : ℤ) 15 =
        jacobiSym ((n + 1 : ℕ) : ℤ) 3 * jacobiSym ((n + 1 : ℕ) : ℤ) 5 := by
      rw [show (15 : ℕ) = 3 * 5 by norm_num, jacobiSym.mul_right]
    rw [sin_two_mul_pi_div_three (n + 1), hmul, Int.cast_mul]
    ring
  rw [tsum_congr hsin, tsum_mul_left] at hspec
  have ht4_2 := theta4_pi_div_three_two_mul_eq_eta hτ
  have ht1_2 : theta1 (2 * ((Real.pi : ℂ) / 3)) (2 * τ) =
      (Real.sqrt 3 : ℂ) * ModularForm.eta (6 * τ) := by
    rw [show 2 * ((Real.pi : ℂ) / 3) = 2 * Real.pi / 3 by ring,
      theta1_two_pi_div_three_eq_eta h2τ, show 3 * (2 * τ) = 6 * τ by ring]
  have ht4_10 : theta4 (5 * ((Real.pi : ℂ) / 3)) (10 * τ) =
      ModularForm.eta (10 * τ) ^ 2 * ModularForm.eta (15 * τ) /
        (ModularForm.eta (5 * τ) * ModularForm.eta (30 * τ)) := by
    rw [show 5 * ((Real.pi : ℂ) / 3) = (-(Real.pi / 3) + Real.pi) + Real.pi by ring,
      theta4_add_pi _ h10τ, theta4_add_pi _ h10τ, theta4_neg,
      show 10 * τ = 2 * (5 * τ) by ring, theta4_pi_div_three_two_mul_eq_eta h5τ,
      show 2 * (5 * τ) = 10 * τ by ring, show 3 * (5 * τ) = 15 * τ by ring,
      show 6 * (5 * τ) = 30 * τ by ring]
  rw [ht4_2, ht1_2, ht4_10] at hspec
  have hsqrt3 : (Real.sqrt 3 : ℂ) / 2 ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))) two_ne_zero
  have heta1 : ModularForm.eta τ ≠ 0 := eta_ne_zero hτ
  have heta2 : ModularForm.eta (2 * τ) ≠ 0 := eta_ne_zero h2τ
  have heta5 : ModularForm.eta (5 * τ) ≠ 0 := eta_ne_zero h5τ
  have heta6 : ModularForm.eta (6 * τ) ≠ 0 :=
    eta_ne_zero (im_mul_pos hτ 6 (by norm_num) (by norm_num))
  have heta10 : ModularForm.eta (10 * τ) ≠ 0 := eta_ne_zero h10τ
  have heta15 : ModularForm.eta (15 * τ) ≠ 0 :=
    eta_ne_zero (im_mul_pos hτ 15 (by norm_num) (by norm_num))
  have heta30 : ModularForm.eta (30 * τ) ≠ 0 :=
    eta_ne_zero (im_mul_pos hτ 30 (by norm_num) (by norm_num))
  apply mul_left_cancel₀ hsqrt3
  rw [hspec]
  generalize ModularForm.eta τ = e1 at heta1 ⊢
  generalize ModularForm.eta (2 * τ) = e2 at heta2 ⊢
  generalize ModularForm.eta (3 * τ) = e3
  generalize ModularForm.eta (5 * τ) = e5 at heta5 ⊢
  generalize ModularForm.eta (6 * τ) = e6 at heta6 ⊢
  generalize ModularForm.eta (10 * τ) = e10 at heta10 ⊢
  generalize ModularForm.eta (15 * τ) = e15 at heta15 ⊢
  generalize ModularForm.eta (30 * τ) = e30 at heta30 ⊢
  field_simp [heta1, heta2, heta5, heta6, heta10, heta15, heta30]

private lemma two_mul_nat_add_two_le (m : ℕ) : (m + 2 : ℝ) ≤ 2 * (2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    rw [pow_succ']
    push_cast at ih ⊢
    linarith

/-- Counterexample at $\tau = i$ showing that multiplying the summand by $(n + 1)$ in the
modulus-$15$ Lambert series breaks equality with the modulus-$30$ $\eta$-quotient. -/
theorem kiepert_eqn20_source_counterexample :
    0 < Complex.I.im ∧
      ∑' n : ℕ, (jacobiSym ((n + 1 : ℕ) : ℤ) 15 : ℂ) *
          (((n + 1 : ℕ) : ℂ) * qParam Complex.I ^ (n + 1) /
            (1 - qParam Complex.I ^ (2 * (n + 1)))) ≠
        ModularForm.eta (2 * Complex.I) * ModularForm.eta (3 * Complex.I) *
            ModularForm.eta (5 * Complex.I) * ModularForm.eta (30 * Complex.I) /
          (ModularForm.eta Complex.I * ModularForm.eta (15 * Complex.I)) := by
  have hI : 0 < Complex.I.im := by simp
  refine ⟨hI, fun heq ↦ ?_⟩
  rw [← ramanujan_half_modulus_eta_quotient_thirty hI] at heq
  set q : ℂ := qParam Complex.I
  set r : ℝ := Real.exp (-2 * Real.pi)
  have hr_pos : 0 < r := Real.exp_pos _
  have hq_real : q = (r : ℂ) := by
    dsimp only [q, r]
    rw [qParam_def, show 2 * (Real.pi : ℂ) * Complex.I * Complex.I = ((-2 * Real.pi : ℝ) : ℂ) by
      push_cast; rw [mul_assoc, Complex.I_mul_I]; ring, Complex.ofReal_exp]
  have hr_lt : r < 1 / 10 := by
    have hpi : 6 < 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hexp6 : (64 : ℝ) < Real.exp 6 := by
      rw [show (6 : ℝ) = (6 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact (by norm_num : (64 : ℝ) = 2 ^ 6) ▸ pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    have hexp2pi : (64 : ℝ) < Real.exp (2 * Real.pi) :=
      hexp6.trans (Real.exp_strictMono hpi)
    have hr_inv : r = (Real.exp (2 * Real.pi))⁻¹ := by
      dsimp only [r]
      rw [show (-2 : ℝ) * Real.pi = -(2 * Real.pi) by ring, Real.exp_neg]
    have hinv : (Real.exp (2 * Real.pi))⁻¹ < (64 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num) hexp2pi
    linarith
  have hr1 : r < 1 := by linarith
  have hr0 : 0 ≤ r := hr_pos.le
  have hq_norm : ‖q‖ = r := by rw [hq_real, Complex.norm_real, Real.norm_of_nonneg hr0]
  have h1q2 : 0 < 1 - r ^ 2 := sub_pos.mpr (by nlinarith)
  have hs_w : Summable fun n : ℕ ↦ (jacobiSym ((n + 1 : ℕ) : ℤ) 15 : ℂ) *
      (((n + 1 : ℕ) : ℂ) * q ^ (n + 1) / (1 - q ^ (2 * (n + 1)))) := by
    refine Summable.of_norm_bounded ((summable_nat_add_one_mul_geom hr0 hr1).div_const (1 - r ^ 2))
      fun n ↦ ?_
    have h1q_le : 1 - r ^ 2 ≤ ‖1 - q ^ (2 * (n + 1))‖ := by
      have hpow_le : ‖q ^ (2 * (n + 1))‖ ≤ r ^ 2 := by
        rw [norm_pow, hq_norm, pow_mul, pow_succ']
        exact mul_le_of_le_one_right (sq_nonneg r) (pow_le_one₀ (sq_nonneg r) (by nlinarith))
      have hrev := norm_sub_norm_le (1 : ℂ) (q ^ (2 * (n + 1)))
      rw [norm_one] at hrev
      linarith
    rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, norm_pow, hq_norm]
    calc ‖(jacobiSym ((n + 1 : ℕ) : ℤ) 15 : ℂ)‖ *
          (((n + 1 : ℕ) : ℝ) * r ^ (n + 1) / ‖1 - q ^ (2 * (n + 1))‖)
        ≤ 1 * (((n + 1 : ℕ) : ℝ) * r ^ (n + 1) / (1 - r ^ 2)) := by
          gcongr
          exact norm_jacobiSym_le_one _ _
      _ = ((n + 1 : ℕ) : ℝ) * r ^ (n + 1) / (1 - r ^ 2) := one_mul _
  have hs_u : Summable fun n : ℕ ↦ (jacobiSym ((n + 1 : ℕ) : ℤ) 15 : ℂ) *
      (q ^ (n + 1) / (1 - q ^ (2 * (n + 1)))) := by
    refine Summable.of_norm_bounded ((summable_nat_add_one_mul_geom hr0 hr1).div_const (1 - r ^ 2))
      fun n ↦ ?_
    have h1q_le : 1 - r ^ 2 ≤ ‖1 - q ^ (2 * (n + 1))‖ := by
      have hpow_le : ‖q ^ (2 * (n + 1))‖ ≤ r ^ 2 := by
        rw [norm_pow, hq_norm, pow_mul, pow_succ']
        exact mul_le_of_le_one_right (sq_nonneg r) (pow_le_one₀ (sq_nonneg r) (by nlinarith))
      have hrev := norm_sub_norm_le (1 : ℂ) (q ^ (2 * (n + 1)))
      rw [norm_one] at hrev
      linarith
    have hle1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    rw [norm_mul, norm_div, norm_pow, hq_norm]
    calc ‖(jacobiSym ((n + 1 : ℕ) : ℤ) 15 : ℂ)‖ * (r ^ (n + 1) / ‖1 - q ^ (2 * (n + 1))‖)
        ≤ 1 * (((n + 1 : ℕ) : ℝ) * r ^ (n + 1) / (1 - r ^ 2)) := by
          gcongr
          · exact norm_jacobiSym_le_one _ _
          · exact le_mul_of_one_le_left (pow_nonneg hr0 _) hle1
      _ = ((n + 1 : ℕ) : ℝ) * r ^ (n + 1) / (1 - r ^ 2) := one_mul _
  let diff : ℕ → ℂ := fun n ↦
    (jacobiSym ((n + 1 : ℕ) : ℤ) 15 : ℂ) *
      ((n : ℂ) * q ^ (n + 1) / (1 - q ^ (2 * (n + 1))))
  have hdiff_eq : ∀ n : ℕ, diff n =
      (jacobiSym ((n + 1 : ℕ) : ℤ) 15 : ℂ) *
          (((n + 1 : ℕ) : ℂ) * q ^ (n + 1) / (1 - q ^ (2 * (n + 1)))) -
        (jacobiSym ((n + 1 : ℕ) : ℤ) 15 : ℂ) * (q ^ (n + 1) / (1 - q ^ (2 * (n + 1)))) :=
    fun n ↦ by dsimp only [diff]; push_cast; ring
  have hs_diff : Summable diff := by
    simpa only [← hdiff_eq] using hs_w.sub hs_u
  have hdiff_zero : ∑' n : ℕ, diff n = 0 := by
    rw [tsum_congr hdiff_eq, hs_w.tsum_sub hs_u, sub_eq_zero]
    exact heq
  have hsplit := hs_diff.sum_add_tsum_nat_add 2
  rw [hdiff_zero, Finset.sum_range_succ, Finset.sum_range_one] at hsplit
  have hd0 : diff 0 = 0 := by dsimp only [diff]; simp
  have hj2 : jacobiSym (2 : ℤ) 15 = 1 := by norm_num
  have hd1 : diff 1 = (r ^ 2 / (1 - r ^ 4) : ℂ) := by
    dsimp only [diff]
    norm_num [hj2, hq_real]
  rw [hd0, zero_add, hd1] at hsplit
  have hnorm_tail : ‖∑' m : ℕ, diff (m + 2)‖ ≤
      2 * r ^ 3 / ((1 - r ^ 2) * (1 - 2 * r)) := by
    have h2r : 0 ≤ 2 * r ∧ 2 * r < 1 := ⟨by linarith, by linarith⟩
    have hgeom : Summable fun m : ℕ ↦ (2 * r ^ 3 / (1 - r ^ 2)) * (2 * r) ^ m :=
      (summable_geometric_of_lt_one h2r.1 h2r.2).mul_left _
    have hle_m : ∀ m : ℕ, ‖diff (m + 2)‖ ≤ (2 * r ^ 3 / (1 - r ^ 2)) * (2 * r) ^ m := fun m ↦ by
      have h1q_le : 1 - r ^ 2 ≤ ‖1 - q ^ (2 * (m + 2 + 1))‖ := by
        have hpow_le : ‖q ^ (2 * (m + 2 + 1))‖ ≤ r ^ 2 := by
          rw [norm_pow, hq_norm, pow_mul, pow_succ']
          exact mul_le_of_le_one_right (sq_nonneg r) (pow_le_one₀ (sq_nonneg r) (by nlinarith))
        have hrev := norm_sub_norm_le (1 : ℂ) (q ^ (2 * (m + 2 + 1)))
        rw [norm_one] at hrev
        linarith
      dsimp only [diff]
      rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, norm_pow, hq_norm]
      have hm_le := two_mul_nat_add_two_le m
      calc ‖(jacobiSym (((m + 2) + 1 : ℕ) : ℤ) 15 : ℂ)‖ *
            (((m + 2 : ℕ) : ℝ) * r ^ (m + 2 + 1) / ‖1 - q ^ (2 * (m + 2 + 1))‖)
          ≤ 1 * (((m + 2 : ℝ) * r ^ (m + 2 + 1)) / (1 - r ^ 2)) := by
            gcongr
            · exact norm_jacobiSym_le_one _ _
            · push_cast; rfl
        _ = ((m + 2 : ℝ) * r ^ (m + 2 + 1)) / (1 - r ^ 2) := one_mul _
        _ ≤ ((2 * (2 : ℝ) ^ m) * (r ^ 3 * r ^ m)) / (1 - r ^ 2) := by
            gcongr
            rw [show m + 2 + 1 = 3 + m by ring, pow_add]
        _ = (2 * r ^ 3 / (1 - r ^ 2)) * (2 * r) ^ m := by rw [mul_pow]; ring
    have hts_norm : ∑' m : ℕ, ‖diff (m + 2)‖ ≤
        ∑' m : ℕ, (2 * r ^ 3 / (1 - r ^ 2)) * (2 * r) ^ m :=
      (hs_diff.comp_injective (add_left_injective 2)).norm.tsum_le_tsum hle_m hgeom
    have hts_eq : (∑' m : ℕ, (2 * r ^ 3 / (1 - r ^ 2)) * (2 * r) ^ m) =
        2 * r ^ 3 / ((1 - r ^ 2) * (1 - 2 * r)) := by
      have h12r : 1 - 2 * r ≠ 0 := by linarith
      rw [tsum_mul_left, tsum_geometric_of_lt_one h2r.1 h2r.2]
      field_simp [h1q2.ne', h12r]
    exact (norm_tsum_le_tsum_norm (hs_diff.comp_injective (add_left_injective 2)).norm).trans
      (hts_norm.trans_eq hts_eq)
  have hnorm_eq : ‖∑' m : ℕ, diff (m + 2)‖ = r ^ 2 / (1 - r ^ 4) := by
    have heq' : (∑' m : ℕ, diff (m + 2)) = -((r ^ 2 / (1 - r ^ 4) : ℝ) : ℂ) := by
      push_cast at hsplit ⊢
      linear_combination hsplit
    have h1r4 : 0 ≤ 1 - r ^ 4 := sub_nonneg.mpr (pow_le_one₀ hr0 hr1.le)
    rw [heq', norm_neg, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (sq_nonneg r) h1r4)]
  rw [hnorm_eq] at hnorm_tail
  have h1r4_pos : 0 < 1 - r ^ 4 := by nlinarith
  have hden_pos : 0 < (1 - r ^ 2) * (1 - 2 * r) := by nlinarith
  have hcross : r ^ 2 * ((1 - r ^ 2) * (1 - 2 * r)) ≤ 2 * r ^ 3 * (1 - r ^ 4) := by
    have h1 := (div_le_div_iff₀ h1r4_pos hden_pos).mp hnorm_tail
    linarith
  have hpoly : r ^ 2 * (1 - r ^ 2) * (1 - 2 * r - 2 * r * (1 + r ^ 2)) ≤ 0 := by
    have hfact : r ^ 2 * ((1 - r ^ 2) * (1 - 2 * r)) - 2 * r ^ 3 * (1 - r ^ 4) =
        r ^ 2 * (1 - r ^ 2) * (1 - 2 * r - 2 * r * (1 + r ^ 2)) := by ring
    linarith
  have hpos_left : 0 < r ^ 2 * (1 - r ^ 2) * (1 - 2 * r - 2 * r * (1 + r ^ 2)) := by
    have hlin : 0 < 1 - 2 * r - 2 * r * (1 + r ^ 2) := by nlinarith [hr_pos, hr_lt]
    exact mul_pos (mul_pos (sq_pos_of_pos hr_pos) h1q2) hlin
  linarith

private lemma sin_odd_pi_div_two (k : ℕ) :
    Complex.sin (2 * ((2 * k + 1 : ℕ) : ℂ) * (Real.pi / 4)) = (-1 : ℂ) ^ k := by
  rw [show 2 * ((2 * k + 1 : ℕ) : ℂ) * (Real.pi / 4) =
    Real.pi / 2 + (k : ℂ) * Real.pi by push_cast; ring]
  induction k with
  | zero => simp [Complex.sin_pi_div_two]
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, Complex.sin_add_pi, ih,
      pow_succ]
    ring

private lemma sin_even_pi_div_two (k : ℕ) :
    Complex.sin (2 * ((2 * k + 2 : ℕ) : ℂ) * (Real.pi / 4)) = 0 := by
  rw [show 2 * ((2 * k + 2 : ℕ) : ℂ) * (Real.pi / 4) = ((k + 1 : ℕ) : ℂ) * Real.pi by
    push_cast; ring]
  exact Complex.sin_nat_mul_pi (k + 1)

/-- **Ramanujan--Liu half-modulus alternating $\eta$-quotient identity of modulus $40$**: for
$\mathrm{Im}\,\tau > 0$,
$$\sum_{n=0}^{\infty} (-1)^n \left(\frac{2n+1}{5}\right)
  \frac{q^{2n+1}}{1 - q^{4n+2}}
  = \frac{\eta(4\tau)^4\,\eta(10\tau)^2\,\eta(40\tau)}
         {\eta(2\tau)^2\,\eta(8\tau)\,\eta(20\tau)^2}.$$ -/
theorem ramanujan_half_modulus_eta_quotient_forty {τ : ℂ} (hτ : 0 < τ.im) :
    ∑' n : ℕ, (-1 : ℂ) ^ n * (jacobiSym ((2 * n + 1 : ℕ) : ℤ) 5 : ℂ) *
        (qParam τ ^ (2 * n + 1) / (1 - qParam τ ^ (4 * n + 2))) =
      ModularForm.eta (4 * τ) ^ 4 * ModularForm.eta (10 * τ) ^ 2 * ModularForm.eta (40 * τ) /
        (ModularForm.eta (2 * τ) ^ 2 * ModularForm.eta (8 * τ) * ModularForm.eta (20 * τ) ^ 2) := by
  have h2τ := im_mul_pos hτ 2 (by norm_num) (by norm_num)
  have h4τ := im_mul_pos hτ 4 (by norm_num) (by norm_num)
  have h5τ := im_mul_pos hτ 5 (by norm_num) (by norm_num)
  have h8τ := im_mul_pos hτ 8 (by norm_num) (by norm_num)
  have h10τ := im_mul_pos hτ 10 (by norm_num) (by norm_num)
  have h20τ := im_mul_pos hτ 20 (by norm_num) (by norm_num)
  have h40τ := im_mul_pos hτ 40 (by norm_num) (by norm_num)
  have him : |((Real.pi : ℂ) / 4).im| < Real.pi * τ.im := by
    simpa [abs_zero] using mul_pos Real.pi_pos hτ
  have hspec := ramanujan_half_modulus_lambert_theta4_theta1 hτ him
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  have hq0 : 0 ≤ ‖qParam τ‖ := norm_nonneg _
  have h1q2 : 0 < 1 - ‖qParam τ‖ ^ 2 := sub_pos.mpr (by nlinarith)
  let term : ℕ → ℂ := fun n ↦
    (jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ) *
      (qParam τ ^ (n + 1) / (1 - qParam τ ^ (2 * (n + 1)))) *
      Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (Real.pi / 4))
  have hs_term : Summable term := by
    refine Summable.of_norm_bounded ((summable_nat_add_one_mul_geom hq0 hq).div_const
      (1 - ‖qParam τ‖ ^ 2)) fun n ↦ ?_
    have h1q_le : 1 - ‖qParam τ‖ ^ 2 ≤ ‖1 - qParam τ ^ (2 * (n + 1))‖ := by
      have hpow_le : ‖qParam τ ^ (2 * (n + 1))‖ ≤ ‖qParam τ‖ ^ 2 := by
        rw [norm_pow, pow_mul, pow_succ']
        exact mul_le_of_le_one_right (sq_nonneg _)
          (pow_le_one₀ (sq_nonneg _) (by nlinarith))
      have hrev := norm_sub_norm_le (1 : ℂ) (qParam τ ^ (2 * (n + 1)))
      rw [norm_one] at hrev
      linarith
    have hsin_le : ‖Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (Real.pi / 4))‖ ≤ 1 := by
      rw [show 2 * ((n + 1 : ℕ) : ℂ) * ((Real.pi : ℂ) / 4) =
          (((2 * ((n + 1 : ℕ) : ℝ) * (Real.pi / 4) : ℝ)) : ℂ) by push_cast; ring,
        ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_sin_le_one _
    have hle1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    dsimp only [term]
    rw [norm_mul, norm_mul, norm_div, norm_pow]
    calc ‖(jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ)‖ *
          (‖qParam τ‖ ^ (n + 1) / ‖1 - qParam τ ^ (2 * (n + 1))‖) *
          ‖Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (Real.pi / 4))‖
        ≤ 1 * (((n + 1 : ℕ) : ℝ) * ‖qParam τ‖ ^ (n + 1) / (1 - ‖qParam τ‖ ^ 2)) * 1 := by
          gcongr
          · exact norm_jacobiSym_le_one _ _
          · exact le_mul_of_one_le_left (pow_nonneg hq0 _) hle1
      _ = ((n + 1 : ℕ) : ℝ) * ‖qParam τ‖ ^ (n + 1) / (1 - ‖qParam τ‖ ^ 2) := by ring
  have hpair : HasSum (fun p : ℕ × Fin 2 ↦ term ((Nat.divModEquiv 2).symm p))
      (∑' n : ℕ, term n) :=
    (Nat.divModEquiv 2).symm.hasSum_iff.mpr hs_term.hasSum
  have hgrp : HasSum (fun k : ℕ ↦ ∑ m : Fin 2, term (2 * k + m.1)) (∑' n : ℕ, term n) := by
    refine hpair.prod_fiberwise fun k ↦ ?_
    have hfin := hasSum_fintype fun m : Fin 2 ↦ term ((Nat.divModEquiv 2).symm (k, m))
    simpa only [Nat.divModEquiv_symm_apply, mul_comm _ 2] using hfin
  have hlhs_eq : (∑' n : ℕ, term n) =
      ∑' k : ℕ, (-1 : ℂ) ^ k * (jacobiSym ((2 * k + 1 : ℕ) : ℤ) 5 : ℂ) *
        (qParam τ ^ (2 * k + 1) / (1 - qParam τ ^ (4 * k + 2))) := by
    rw [← hgrp.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
    dsimp only [term]
    rw [show 2 * k + 0 + 1 = 2 * k + 1 by ring, show 2 * k + 1 + 1 = 2 * k + 2 by ring,
      sin_odd_pi_div_two k, sin_even_pi_div_two k, mul_zero, add_zero,
      show 2 * (2 * k + 1) = 4 * k + 2 by ring]
    ring
  change (∑' n : ℕ, term n) = _ at hspec
  rw [hlhs_eq] at hspec
  have ht4_2 := theta4_pi_div_four_two_mul_eq_eta hτ
  have ht1_2 : theta1 (2 * ((Real.pi : ℂ) / 4)) (2 * τ) =
      2 * ModularForm.eta (4 * τ) ^ 2 / ModularForm.eta (2 * τ) := by
    rw [show 2 * ((Real.pi : ℂ) / 4) = 0 + Real.pi / 2 by ring, theta1_add_pi_div_two_all,
      theta2_zero_eq_eta h2τ, show 2 * (2 * τ) = 4 * τ by ring]
  have ht4_10 : theta4 (5 * ((Real.pi : ℂ) / 4)) (10 * τ) =
      ModularForm.eta (20 * τ) ^ 2 / ModularForm.eta (40 * τ) := by
    rw [show 5 * ((Real.pi : ℂ) / 4) = Real.pi / 4 + Real.pi by ring, theta4_add_pi _ h10τ,
      show 10 * τ = 2 * (5 * τ) by ring, theta4_pi_div_four_two_mul_eq_eta h5τ,
      show 4 * (5 * τ) = 20 * τ by ring, show 8 * (5 * τ) = 40 * τ by ring]
  rw [ht4_2, ht1_2, ht4_10] at hspec
  have heta2 : ModularForm.eta (2 * τ) ≠ 0 := eta_ne_zero h2τ
  have heta4 : ModularForm.eta (4 * τ) ≠ 0 := eta_ne_zero h4τ
  have heta8 : ModularForm.eta (8 * τ) ≠ 0 := eta_ne_zero h8τ
  have heta10 : ModularForm.eta (10 * τ) ≠ 0 := eta_ne_zero h10τ
  have heta20 : ModularForm.eta (20 * τ) ≠ 0 := eta_ne_zero h20τ
  have heta40 : ModularForm.eta (40 * τ) ≠ 0 := eta_ne_zero h40τ
  rw [hspec]
  generalize ModularForm.eta (2 * τ) = e2 at heta2 ⊢
  generalize ModularForm.eta (4 * τ) = e4 at heta4 ⊢
  generalize ModularForm.eta (8 * τ) = e8 at heta8 ⊢
  generalize ModularForm.eta (10 * τ) = e10 at heta10 ⊢
  generalize ModularForm.eta (20 * τ) = e20 at heta20 ⊢
  generalize ModularForm.eta (40 * τ) = e40 at heta40 ⊢
  field_simp [heta2, heta4, heta8, heta10, heta20, heta40]

end Papers.arxiv_2012_01670
