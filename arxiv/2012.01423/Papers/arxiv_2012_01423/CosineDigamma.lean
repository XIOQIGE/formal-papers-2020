module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. B. Paris, "On some F\'ejer-type
   trigonometric sums", arXiv:2012.01423, https://arxiv.org/abs/2012.01423. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Papers.arxiv_2012_01423.Defs
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Cosine Sums, Digamma Relations, and W. H. Young's Inequality

Exact harmonic/digamma formulas, large-$n$ asymptotics, off-$2\pi\mathbb{Z}$ boundedness, and
W. H. Young's lower bound $-1 < c_n(x)$ for $c_n(x) = \sum_{k=1}^n \frac{\cos(kx)}{k}$ in
R. B. Paris, *On some F\'ejer-type trigonometric sums* (`arXiv:2012.01423v1`). All declarations
live strictly in `namespace Papers.arxiv_2012_01423`.

## Source correspondence

* `FejerSums.tex` (`arXiv:2012.01423v1`):
  - Eq. `(1.2)` (line 80): `neg_one_lt_fejerCosineSum`.
  - Eq. `(2.7)` (line 185): `harmonic_eq_digamma_add_eulerMascheroni`.
  - Eq. `(2.9)` (line 193): `fejerCosineSum_le_harmonic`, `neg_one_le_fejerCosineSum`,
    `neg_one_lt_fejerCosineSum_of_ge_two`, `not_forall_neg_one_lt_fejerCosineSum_of_pos`.
  - Eq. `(2.10)` (lines 197–203): `abs_real_digamma_sub_log_add_inv_two_mul_le`,
    `isBigO_harmonic_sub_log_add_eulerMascheroni_add_inv_two_mul`,
    `isBigO_fejerCosineSum_two_pi_mul_sub`.
  - Eq. `(2.11)` (lines 206–216): `fejerCosineSum_pi_eq_harmonic_sub`,
    `fejerCosineSum_pi_eq_digamma_sub`, `fejerCosineSum_two_pi_div_three_eq_harmonic_sub`,
    `fejerCosineSum_two_pi_div_three_eq_digamma_sub`.
  - Eq. `(2.12)` (line 220): `isBigO_fejerCosineSum_pi_sub`,
    `isBigO_fejerCosineSum_two_pi_div_three_sub`.

## Formalization Notes

* §2.2 (`FejerSums.tex` line 193, eq. `(2.9)`, `arXiv:2012.01423v1`): `-1 < c_n(x)` for all
  $x > 0$ fails at $(n, x) = (1, \pi)$ since $c_1(\pi) = -1$ (`fejerCosineSum_one_pi`,
  `not_forall_neg_one_lt_fejerCosineSum_of_pos`). The sharp repair holds strictly for $n \ge 2$ on
  $\mathbb{R}$ (`neg_one_lt_fejerCosineSum_of_ge_two`), strictly for $n \ge 1$ on $(0, \pi)$
  (`neg_one_lt_fejerCosineSum`), and non-strictly for all $n, x$ (`neg_one_le_fejerCosineSum`).
-/

public section

noncomputable section

namespace Papers.arxiv_2012_01423

open Filter Set Real Asymptotics
open scoped Topology Real

/-! ### Harmonic–digamma identities -/

/-- Exact identity $\sum_{k=1}^n \frac{1}{k} = \psi(n + 1) + \gamma$ relating the $n$th harmonic
number to the real digamma function and Euler's constant. -/
theorem harmonic_eq_digamma_add_eulerMascheroni (n : ℕ) :
    (harmonic n : ℝ) = Real.digamma (n + 1) + Real.eulerMascheroniConstant := by
  induction n with
  | zero =>
    simp only [harmonic_zero, Rat.cast_zero, Nat.cast_zero, zero_add, Real.digamma_one]
    ring
  | succ n ih =>
    have hreg : ∀ m : ℕ, ((n : ℝ) + 1) ≠ -(m : ℝ) := fun m hm ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, ih, Nat.cast_add_one,
      Real.digamma_apply_add_one hreg]
    ring

/-- Evaluation $\psi(1/2) = -\gamma - 2 \log 2$ of the real digamma function at $1/2$. -/
theorem real_digamma_half :
    Real.digamma (1 / 2 : ℝ) = -Real.eulerMascheroniConstant - 2 * Real.log 2 := by
  apply Complex.ofReal_injective
  have h12 : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; rfl
  rw [← Complex.digamma_ofReal, h12, Complex.digamma_one_half]
  simp only [Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-! ### Digamma and harmonic asymptotics -/

private lemma real_ne_neg_nat_of_pos {x : ℝ} (hx : 0 < x) (m : ℕ) : x ≠ -(m : ℝ) := by
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Second-order remainder bound $|\psi(x) - \log x + \frac{1}{2x}| \le \frac{2}{x^2}$ for $x > 0$
from the sectorial complex digamma asymptotic. -/
theorem abs_real_digamma_sub_log_add_inv_two_mul_le {x : ℝ} (hx : 0 < x) :
    |Real.digamma x - Real.log x + (2 * x)⁻¹| ≤ 2 / x ^ 2 := by
  have hsec := Complex.norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le
    (s := (x : ℂ)) (δ := π / 2) (by positivity) (by linarith [pi_pos])
    (by rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero]; linarith [pi_pos])
  have hlhs : ‖Complex.digamma (x : ℂ) - Complex.log (x : ℂ) + (2 * (x : ℂ))⁻¹‖ =
      |Real.digamma x - Real.log x + (2 * x)⁻¹| := by
    rw [Complex.digamma_ofReal, ← Complex.ofReal_log hx.le]
    have hcast : ((Real.digamma x - Real.log x + (2 * x)⁻¹ : ℝ) : ℂ) =
        (Real.digamma x : ℂ) - (Real.log x : ℂ) + (2 * (x : ℂ))⁻¹ := by push_cast; rfl
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs]
  have hrhs : 2 / ((1 - Real.cos (π / 2)) ^ 3 * ‖(x : ℂ)‖ ^ 2) = 2 / x ^ 2 := by
    rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hx]
  rwa [hlhs, hrhs] at hsec

/-- Asymptotic formula $H_n = \log n + \gamma + \frac{1}{2n} + O(n^{-2})$ as $n \to \infty$. -/
theorem isBigO_harmonic_sub_log_add_eulerMascheroni_add_inv_two_mul :
    (fun n : ℕ ↦ (harmonic n : ℝ) -
      (Real.log n + Real.eulerMascheroniConstant + (2 * (n : ℝ))⁻¹)) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdig := Real.digamma_apply_add_one (real_ne_neg_nat_of_pos hnpos)
  have heq : (harmonic n : ℝ) - (Real.log n + Real.eulerMascheroniConstant + (2 * (n : ℝ))⁻¹) =
      Real.digamma n - Real.log n + (2 * (n : ℝ))⁻¹ := by
    rw [harmonic_eq_digamma_add_eulerMascheroni, hdig]
    field_simp [hnpos.ne']; ring
  rw [heq, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) ^ 2)⁻¹)]
  simpa only [div_eq_mul_inv, mul_comm (2 : ℝ)] using
    abs_real_digamma_sub_log_add_inv_two_mul_le hnpos

private lemma abs_harmonic_sub_log_add_eulerMascheroni_le {n : ℕ} (hn : 1 ≤ n) :
    |(harmonic n : ℝ) - (Real.log n + Real.eulerMascheroniConstant)| ≤ 2 / n := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have heq : (harmonic n : ℝ) - (Real.log n + Real.eulerMascheroniConstant) =
      (Real.digamma n - Real.log n) + 1 / n := by
    rw [harmonic_eq_digamma_add_eulerMascheroni,
      Real.digamma_apply_add_one (real_ne_neg_nat_of_pos hnpos)]
    ring
  rw [heq]
  calc |(Real.digamma n - Real.log n) + 1 / n|
      ≤ |Real.digamma n - Real.log n| + |1 / (n : ℝ)| := abs_add_le _ _
    _ ≤ 1 / n + 1 / n := add_le_add (Real.abs_digamma_sub_log_le hnpos)
      (by rw [abs_of_nonneg (by positivity)])
    _ = 2 / n := by ring

/-- Leading-order asymptotic $H_n = \log n + \gamma + O(n^{-1})$ as $n \to \infty$. -/
theorem isBigO_harmonic_sub_log_add_eulerMascheroni :
    (fun n : ℕ ↦ (harmonic n : ℝ) - (Real.log n + Real.eulerMascheroniConstant)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ)⁻¹ := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
  simpa only [div_eq_mul_inv] using abs_harmonic_sub_log_add_eulerMascheroni_le hn

/-- Asymptotic formula $c_n(2\pi k) = \log n + \gamma + O(n^{-1})$ for every $k \in \mathbb{Z}$. -/
theorem isBigO_fejerCosineSum_two_pi_mul_sub (k : ℤ) :
    (fun n : ℕ ↦ fejerCosineSum n (2 * π * k) -
      (Real.log n + Real.eulerMascheroniConstant)) =O[atTop] fun n : ℕ ↦ (n : ℝ)⁻¹ := by
  simpa only [fejerCosineSum_two_pi_mul_int] using isBigO_harmonic_sub_log_add_eulerMascheroni

/-! ### Special evaluations and asymptotics at `π` and `2π/3` -/

/-- Harmonic representation $c_n(\pi) = H_{\lfloor n/2 \rfloor} - H_n$. -/
theorem fejerCosineSum_pi_eq_harmonic_sub (n : ℕ) :
    fejerCosineSum n π = (harmonic (n / 2) : ℝ) - harmonic n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fejerCosineSum_succ, ih, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
      show ((n : ℝ) + 1) * π = ((n + 1 : ℕ) : ℝ) * π by push_cast; rfl, cos_nat_mul_pi]
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hp : (-1 : ℝ) ^ (m + m + 1) = -1 := by rw [← two_mul, pow_add, pow_mul]; norm_num
      rw [show (m + m) / 2 = m by omega, show (m + m + 1) / 2 = m by omega, hp]
      push_cast; ring
    · have hp : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
        rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul]; norm_num
      rw [show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega, hp,
        harmonic_succ m, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      push_cast
      rw [show 2 * (m : ℝ) + 1 + 1 = 2 * ((m : ℝ) + 1) by ring]
      field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]; ring

/-- Digamma representation $c_n(\pi) = \psi(\frac{n}{2} + 1 - \frac{r}{2}) - \psi(n + 1)$, where
$r = n \bmod 2$. -/
theorem fejerCosineSum_pi_eq_digamma_sub (n : ℕ) :
    fejerCosineSum n π =
      Real.digamma ((n : ℝ) / 2 + 1 - ((n % 2 : ℕ) : ℝ) / 2) - Real.digamma (n + 1) := by
  rw [fejerCosineSum_pi_eq_harmonic_sub, harmonic_eq_digamma_add_eulerMascheroni,
    harmonic_eq_digamma_add_eulerMascheroni]
  have h := congrArg (fun k : ℕ ↦ (k : ℝ)) (Nat.div_add_mod n 2); push_cast at h
  rw [show ((n / 2 : ℕ) : ℝ) + 1 = (n : ℝ) / 2 + 1 - ((n % 2 : ℕ) : ℝ) / 2 by linarith]
  ring

private lemma cos_nat_mul_two_pi_div_three (k : ℕ) :
    Real.cos ((k : ℝ) * (2 * π / 3)) = if k % 3 = 0 then 1 else -1 / 2 := by
  have hdiv := congrArg (fun t : ℕ ↦ (t : ℝ)) (Nat.div_add_mod k 3)
  push_cast at hdiv
  have heq : (k : ℝ) * (2 * π / 3) =
      ((k % 3 : ℕ) : ℝ) * (2 * π / 3) + (k / 3 : ℕ) * (2 * π) := by
    linear_combination (2 * π / 3) * (-hdiv)
  rw [heq, (Real.cos_periodic.nat_mul (k / 3)) _]
  have hmod : k % 3 < 3 := Nat.mod_lt k (by decide)
  interval_cases h : k % 3
  · simp
  · simp only [Nat.cast_one, one_mul, one_ne_zero, ↓reduceIte]
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  · simp only [Nat.cast_ofNat, OfNat.ofNat_ne_zero, ↓reduceIte]
    rw [show 2 * (2 * π / 3) = π + π / 3 by ring, Real.cos_add, Real.cos_pi, Real.sin_pi,
      Real.cos_pi_div_three]; ring

/-- Harmonic representation $c_n(\frac{2}{3}\pi) = \frac{1}{2}(H_{\lfloor n/3 \rfloor} - H_n)$. -/
theorem fejerCosineSum_two_pi_div_three_eq_harmonic_sub (n : ℕ) :
    fejerCosineSum n (2 * π / 3) = (1 / 2 : ℝ) * ((harmonic (n / 3) : ℝ) - harmonic n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fejerCosineSum_succ, ih, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
      show ((n : ℝ) + 1) * (2 * π / 3) = ((n + 1 : ℕ) : ℝ) * (2 * π / 3) by push_cast; rfl,
      cos_nat_mul_two_pi_div_three]
    have hmod : n % 3 < 3 := Nat.mod_lt n (by decide)
    interval_cases hr : n % 3
    · rw [show (n + 1) % 3 = 1 by omega, show (n + 1) / 3 = n / 3 by omega]
      simp only [one_ne_zero, ↓reduceIte]; push_cast; ring
    · rw [show (n + 1) % 3 = 2 by omega, show (n + 1) / 3 = n / 3 by omega]
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte]; push_cast; ring
    · have hn_eq : (n : ℝ) + 1 = 3 * (((n / 3 : ℕ) : ℝ) + 1) := by
        exact_mod_cast (by omega : n + 1 = 3 * (n / 3 + 1))
      rw [show (n + 1) % 3 = 0 by omega, show (n + 1) / 3 = n / 3 + 1 by omega,
        harmonic_succ (n / 3), Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      simp only [↓reduceIte]
      push_cast; rw [hn_eq]
      field_simp [(by positivity : ((n / 3 : ℕ) : ℝ) + 1 ≠ 0)]; ring

/-- Digamma representation
$c_n(\frac{2}{3}\pi) = \frac{1}{2}\{\psi(\frac{n}{3} + 1 - \frac{r}{3}) - \psi(n + 1)\}$, where
$r = n \bmod 3$. -/
theorem fejerCosineSum_two_pi_div_three_eq_digamma_sub (n : ℕ) :
    fejerCosineSum n (2 * π / 3) = (1 / 2 : ℝ) *
      (Real.digamma ((n : ℝ) / 3 + 1 - ((n % 3 : ℕ) : ℝ) / 3) - Real.digamma (n + 1)) := by
  rw [fejerCosineSum_two_pi_div_three_eq_harmonic_sub, harmonic_eq_digamma_add_eulerMascheroni,
    harmonic_eq_digamma_add_eulerMascheroni]
  have h := congrArg (fun k : ℕ ↦ (k : ℝ)) (Nat.div_add_mod n 3); push_cast at h
  rw [show ((n / 3 : ℕ) : ℝ) + 1 = (n : ℝ) / 3 + 1 - ((n % 3 : ℕ) : ℝ) / 3 by linarith]
  ring

private lemma isBigO_harmonic_div_sub_harmonic {q : ℕ} (hq : 1 ≤ q) :
    (fun n : ℕ ↦ (harmonic (n / q) : ℝ) - harmonic n - (-Real.log q)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ)⁻¹ := by
  refine IsBigO.of_bound (6 * (q : ℝ) + 2) ?_
  filter_upwards [eventually_ge_atTop q] with n hn
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hm1 : 1 ≤ n / q := Nat.div_pos hn hq
  have hmpos : (0 : ℝ) < (n / q : ℕ) := Nat.cast_pos.mpr hm1
  have hn1 : 1 ≤ n := hq.trans hn
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hdiv : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
  have hmod_lt : n % q < q := Nat.mod_lt n hq
  have hn_le_mul : (n : ℝ) ≤ 2 * q * (n / q : ℕ) := by
    have hmul : n ≤ q * (n / q + 1) := by rw [mul_add, mul_one]; omega
    exact_mod_cast hmul.trans (by nlinarith)
  have hm_inv_le : ((n / q : ℕ) : ℝ)⁻¹ ≤ 2 * q * (n : ℝ)⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hmpos hnpos]; linarith
  have hqm_le_n : (q : ℝ) * (n / q : ℕ) ≤ n := by exact_mod_cast (show q * (n / q) ≤ n by omega)
  have hqm_pos : (0 : ℝ) < q * (n / q : ℕ) := mul_pos hqpos hmpos
  have hlog_eq : Real.log ((n / q : ℕ) : ℝ) - Real.log n + Real.log q =
      -Real.log ((n : ℝ) / (q * (n / q : ℕ))) := by
    rw [Real.log_div hnpos.ne' hqm_pos.ne', Real.log_mul hqpos.ne' hmpos.ne']; ring
  have hlog_nonneg : 0 ≤ Real.log ((n : ℝ) / (q * (n / q : ℕ))) :=
    Real.log_nonneg ((one_le_div hqm_pos).mpr hqm_le_n)
  have hlog_le : Real.log ((n : ℝ) / (q * (n / q : ℕ))) ≤ 2 * q * (n : ℝ)⁻¹ := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hnpos hqm_pos)
    have h2 : (n : ℝ) / (q * (n / q : ℕ)) - 1 = (n % q : ℕ) / ((q : ℝ) * (n / q : ℕ)) := by
      have hcast : (n : ℝ) = q * (n / q : ℕ) + (n % q : ℕ) := by exact_mod_cast hdiv
      rw [hcast]; field_simp [hqm_pos.ne']; ring
    have h3 : ((n % q : ℕ) : ℝ) / ((q : ℝ) * (n / q : ℕ)) ≤ ((n / q : ℕ) : ℝ)⁻¹ := by
      have hmod_le : ((n % q : ℕ) : ℝ) ≤ q := by exact_mod_cast hmod_lt.le
      calc ((n % q : ℕ) : ℝ) / ((q : ℝ) * (n / q : ℕ))
          ≤ (q : ℝ) / ((q : ℝ) * (n / q : ℕ)) := by gcongr
        _ = ((n / q : ℕ) : ℝ)⁻¹ := by field_simp [hqpos.ne', hmpos.ne']
    exact h1.trans (h2.le.trans (h3.trans hm_inv_le))
  have hsplit : (harmonic (n / q) : ℝ) - harmonic n - (-Real.log q) =
      ((harmonic (n / q) : ℝ) - (Real.log ((n / q : ℕ) : ℝ) + Real.eulerMascheroniConstant)) -
        ((harmonic n : ℝ) - (Real.log n + Real.eulerMascheroniConstant)) +
        (Real.log ((n / q : ℕ) : ℝ) - Real.log n + Real.log q) := by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹), hsplit]
  have habs : |Real.log ((n / q : ℕ) : ℝ) - Real.log n + Real.log q| =
      Real.log ((n : ℝ) / (q * (n / q : ℕ))) := by
    rw [hlog_eq, abs_neg, abs_of_nonneg hlog_nonneg]
  have hhm := abs_harmonic_sub_log_add_eulerMascheroni_le hm1
  have hhn := abs_harmonic_sub_log_add_eulerMascheroni_le hn1
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  rw [habs]
  linarith [show 2 / ((n / q : ℕ) : ℝ) = 2 * ((n / q : ℕ) : ℝ)⁻¹ from div_eq_mul_inv _ _,
    show 2 / (n : ℝ) = 2 * (n : ℝ)⁻¹ from div_eq_mul_inv _ _]

/-- Asymptotic formula $c_n(\pi) = -\log 2 + O(n^{-1})$ as $n \to \infty$. -/
theorem isBigO_fejerCosineSum_pi_sub :
    (fun n : ℕ ↦ fejerCosineSum n π - (-Real.log 2)) =O[atTop] fun n : ℕ ↦ (n : ℝ)⁻¹ := by
  simpa only [fejerCosineSum_pi_eq_harmonic_sub, Nat.cast_ofNat] using
    isBigO_harmonic_div_sub_harmonic (q := 2) (by decide)

/-- Asymptotic formula $c_n(\frac{2}{3}\pi) = -\frac{1}{2}\log 3 + O(n^{-1})$ as $n \to \infty$. -/
theorem isBigO_fejerCosineSum_two_pi_div_three_sub :
    (fun n : ℕ ↦ fejerCosineSum n (2 * π / 3) - (-(1 / 2 : ℝ) * Real.log 3)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ)⁻¹ := by
  have h := (isBigO_harmonic_div_sub_harmonic (q := 3) (by decide)).const_mul_left (1 / 2 : ℝ)
  convert h using 1
  ext n; rw [fejerCosineSum_two_pi_div_three_eq_harmonic_sub]; norm_num; ring

/-! ### Off-`2πℤ` boundedness via Dirichlet kernel and Abel summation -/

private def dirichletCosSum (k : ℕ) (x : ℝ) : ℝ := ∑ j ∈ Finset.Icc 1 k, Real.cos (j * x)

private lemma dirichletCosSum_zero (x : ℝ) : dirichletCosSum 0 x = 0 := by simp [dirichletCosSum]

private lemma dirichletCosSum_succ (k : ℕ) (x : ℝ) :
    dirichletCosSum (k + 1) x = dirichletCosSum k x + Real.cos ((k + 1) * x) := by
  rw [dirichletCosSum, Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), Nat.cast_add_one]; rfl

private lemma two_mul_sin_half_mul_dirichletCosSum (k : ℕ) (x : ℝ) :
    2 * Real.sin (x / 2) * dirichletCosSum k x =
      Real.sin ((k + 1 / 2 : ℝ) * x) - Real.sin (x / 2) := by
  induction k with
  | zero => simp [dirichletCosSum_zero, div_eq_inv_mul]
  | succ k ih =>
    rw [dirichletCosSum_succ, mul_add, ih]
    have ha : (((k + 1 : ℕ) + 1 / 2 : ℝ) * x) = (k + 1) * x + x / 2 := by push_cast; ring
    have hb : ((k + 1 / 2 : ℝ) * x) = (k + 1) * x - x / 2 := by ring
    rw [ha, hb, Real.sin_add, Real.sin_sub]; ring

private lemma abs_dirichletCosSum_le {x : ℝ} (hsin : Real.sin (x / 2) ≠ 0) (k : ℕ) :
    |dirichletCosSum k x| ≤ |Real.sin (x / 2)|⁻¹ := by
  have hid := two_mul_sin_half_mul_dirichletCosSum k x
  have hdiv : dirichletCosSum k x =
      (Real.sin ((k + 1 / 2 : ℝ) * x) - Real.sin (x / 2)) / (2 * Real.sin (x / 2)) :=
    (eq_div_iff (mul_ne_zero two_ne_zero hsin)).mpr (by linear_combination hid)
  rw [hdiv, abs_div, abs_mul, abs_two]
  have hnum : |Real.sin ((k + 1 / 2 : ℝ) * x) - Real.sin (x / 2)| ≤ 2 := by
    have h1 := Real.abs_sin_le_one ((k + 1 / 2 : ℝ) * x)
    have h2 := Real.abs_sin_le_one (x / 2)
    linarith [abs_sub (Real.sin ((k + 1 / 2 : ℝ) * x)) (Real.sin (x / 2))]
  calc |Real.sin ((k + 1 / 2 : ℝ) * x) - Real.sin (x / 2)| / (2 * |Real.sin (x / 2)|)
      ≤ 2 / (2 * |Real.sin (x / 2)|) := div_le_div_of_nonneg_right hnum (by positivity)
    _ = |Real.sin (x / 2)|⁻¹ := by field_simp [abs_ne_zero.mpr hsin]

private lemma fejerCosineSum_succ_abel (n : ℕ) (x : ℝ) :
    fejerCosineSum (n + 1) x = dirichletCosSum (n + 1) x / (n + 1) +
      ∑ k ∈ Finset.Icc 1 n, dirichletCosSum k x * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) := by
  induction n with
  | zero => rw [fejerCosineSum_one]; simp [dirichletCosSum_succ, dirichletCosSum_zero]
  | succ n ih =>
    rw [fejerCosineSum_succ, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]
    have hcos : Real.cos (((n : ℝ) + 1 + 1) * x) =
        dirichletCosSum (n + 2) x - dirichletCosSum (n + 1) x := by
      rw [show (n + 2 : ℕ) = n + 1 + 1 by ring, dirichletCosSum_succ,
        show ((n + 1 : ℕ) + 1 : ℝ) * x = ((n : ℝ) + 1 + 1) * x by push_cast; ring]
      ring
    push_cast at hcos ⊢; rw [hcos]; ring

private lemma inv_add_sum_inv_sub (n : ℕ) :
    ((n + 1 : ℕ) : ℝ)⁻¹ + ∑ k ∈ Finset.Icc 1 n, ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]; linarith

/-- Explicit uniform bound $|c_n(x)| \le |\sin(x/2)|^{-1}$ whenever $\cos x \ne 1$. -/
theorem abs_fejerCosineSum_le_inv_abs_sin_half (n : ℕ) {x : ℝ} (hx : Real.cos x ≠ 1) :
    |fejerCosineSum n x| ≤ |Real.sin (x / 2)|⁻¹ := by
  have hsin : Real.sin (x / 2) ≠ 0 := by
    intro h; apply hx
    have hsq := Real.sin_sq_eq_half_sub (x / 2)
    rw [h, show 2 * (x / 2) = x by ring] at hsq
    linarith
  cases n with
  | zero => simp
  | succ n =>
    rw [fejerCosineSum_succ_abel]
    set M : ℝ := |Real.sin (x / 2)|⁻¹
    have hdiff : ∀ k ∈ Finset.Icc 1 n, 0 ≤ (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ := fun k hk ↦
      sub_nonneg.mpr (inv_anti₀ (Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1)
        (by exact_mod_cast Nat.le_succ k))
    have h1 : |dirichletCosSum (n + 1) x / (n + 1)| ≤ M * ((n + 1 : ℕ) : ℝ)⁻¹ := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 1), div_eq_mul_inv]
      push_cast
      exact mul_le_mul_of_nonneg_right (abs_dirichletCosSum_le hsin (n + 1)) (by positivity)
    have h2 : |∑ k ∈ Finset.Icc 1 n, dirichletCosSum k x * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹)| ≤
        ∑ k ∈ Finset.Icc 1 n, M * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      rw [abs_mul, abs_of_nonneg (hdiff k hk)]
      exact mul_le_mul_of_nonneg_right (abs_dirichletCosSum_le hsin k) (hdiff k hk)
    calc |dirichletCosSum (n + 1) x / (n + 1) +
          ∑ k ∈ Finset.Icc 1 n, dirichletCosSum k x * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹)|
        ≤ |dirichletCosSum (n + 1) x / (n + 1)| +
          |∑ k ∈ Finset.Icc 1 n, dirichletCosSum k x * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹)| :=
        abs_add_le _ _
      _ ≤ M * ((n + 1 : ℕ) : ℝ)⁻¹ +
          ∑ k ∈ Finset.Icc 1 n, M * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) := add_le_add h1 h2
      _ = M * (((n + 1 : ℕ) : ℝ)⁻¹ +
            ∑ k ∈ Finset.Icc 1 n, ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹)) := by
        rw [← Finset.mul_sum, mul_add]
      _ = M := by rw [inv_add_sum_inv_sub, mul_one]

/-- Boundedness $c_n(x) = O(1)$ as $n \to \infty$ whenever $\cos x \ne 1$. -/
theorem isBigO_fejerCosineSum_atTop_of_cos_ne_one {x : ℝ} (hx : Real.cos x ≠ 1) :
    (fun n : ℕ ↦ fejerCosineSum n x) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
  refine IsBigO.of_bound |Real.sin (x / 2)|⁻¹ (Eventually.of_forall fun n ↦ ?_)
  simpa only [Real.norm_eq_abs, norm_one, mul_one] using
    abs_fejerCosineSum_le_inv_abs_sin_half n hx

/-- Boundedness $c_n(x) = O(1)$ as $n \to \infty$ for every $x \notin 2\pi\mathbb{Z}$. -/
theorem isBigO_fejerCosineSum_atTop_of_ne_two_pi_mul {x : ℝ} (hx : ∀ k : ℤ, x ≠ 2 * π * k) :
    (fun n : ℕ ↦ fejerCosineSum n x) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
  refine isBigO_fejerCosineSum_atTop_of_cos_ne_one fun hcos ↦ ?_
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff x).mp hcos
  exact hx k (by linarith)

/-! ### Boundary equality in eq. (2.9), global bounds, and W. H. Young's inequality -/

/-- Exact value $c_1(\pi) = -1$, witnessing the boundary failure of `-1 < c_n(x)` for `x > 0`. -/
theorem fejerCosineSum_one_pi : fejerCosineSum 1 π = -1 := by rw [fejerCosineSum_one, Real.cos_pi]

/-- Negation of the strict inequality `-1 < c_1(π)`. -/
theorem not_neg_one_lt_fejerCosineSum_one_pi : ¬(-1 < fejerCosineSum 1 π) := by
  rw [fejerCosineSum_one_pi]; norm_num

/-- Boundary-equality witness: Paris's eq. `(2.9)` (`-1 < c_n(x)` for all $n \ge 1$ and $x > 0$)
fails
at $(n, x) = (1, \pi)$. -/
theorem not_forall_neg_one_lt_fejerCosineSum_of_pos :
    ¬(∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 < x → -1 < fejerCosineSum n x) :=
  fun h ↦ not_neg_one_lt_fejerCosineSum_one_pi (h 1 le_rfl π pi_pos)

/-- Global upper bound $c_n(x) \le H_n$ for all $n \in \mathbb{N}$ and $x \in \mathbb{R}$. -/
theorem fejerCosineSum_le_harmonic (n : ℕ) (x : ℝ) :
    fejerCosineSum n x ≤ (harmonic n : ℝ) := by
  rw [fejerCosineSum_def, harmonic_eq_sum_Icc, Rat.cast_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (Real.cos_le_one _)

private lemma neg_one_lt_fejerCosineSum_two (x : ℝ) : -1 < fejerCosineSum 2 x := by
  rw [fejerCosineSum_succ, fejerCosineSum_one]; push_cast
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.cos_two_mul]
  linarith [sq_nonneg (Real.cos x + 1 / 2)]

private lemma neg_one_lt_fejerCosineSum_three (x : ℝ) : -1 < fejerCosineSum 3 x := by
  rw [fejerCosineSum_succ, fejerCosineSum_succ, fejerCosineSum_one]; push_cast
  rw [show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) + 1 = 3 by norm_num,
    Real.cos_two_mul, Real.cos_three_mul]
  set t := Real.cos x
  have h1 : 0 ≤ t + 1 := by linarith [Real.neg_one_le_cos x]
  have h2 : 0 ≤ 7 * t ^ 2 + (t - 1) ^ 2 + 1 := by positivity
  nlinarith

private lemma neg_one_lt_fejerCosineSum_four (x : ℝ) : -1 < fejerCosineSum 4 x := by
  rw [fejerCosineSum_succ, fejerCosineSum_succ, fejerCosineSum_succ, fejerCosineSum_one]
  push_cast
  rw [show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) + 1 = 3 by norm_num,
    show (3 : ℝ) + 1 = 4 by norm_num]
  set t := Real.cos x
  have hc2 : Real.cos (2 * x) = 2 * t ^ 2 - 1 := Real.cos_two_mul x
  have hc3 : Real.cos (3 * x) = 4 * t ^ 3 - 3 * t := Real.cos_three_mul x
  have hc4 : Real.cos (4 * x) = 8 * t ^ 4 - 8 * t ^ 2 + 1 := by
    rw [show 4 * x = 2 * (2 * x) by ring, Real.cos_two_mul, hc2]; ring
  rw [hc2, hc3, hc4]
  nlinarith [sq_nonneg (t ^ 2 + t / 3 - 1 / 2), sq_nonneg (t + 3 / 7)]

private lemma neg_one_lt_fejerCosineSum_five (x : ℝ) : -1 < fejerCosineSum 5 x := by
  rw [fejerCosineSum_succ, fejerCosineSum_succ, fejerCosineSum_succ, fejerCosineSum_succ,
    fejerCosineSum_one]; push_cast
  rw [show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) + 1 = 3 by norm_num,
    show (3 : ℝ) + 1 = 4 by norm_num, show (4 : ℝ) + 1 = 5 by norm_num]
  set t := Real.cos x
  have hc2 : Real.cos (2 * x) = 2 * t ^ 2 - 1 := Real.cos_two_mul x
  have hc3 : Real.cos (3 * x) = 4 * t ^ 3 - 3 * t := Real.cos_three_mul x
  have hc4 : Real.cos (4 * x) = 8 * t ^ 4 - 8 * t ^ 2 + 1 := by
    rw [show 4 * x = 2 * (2 * x) by ring, Real.cos_two_mul, hc2]; ring
  have hc5 : Real.cos (5 * x) = 16 * t ^ 5 - 20 * t ^ 3 + 5 * t := by
    have hadd := Real.cos_add (4 * x) x; have hsub := Real.cos_sub (4 * x) x
    rw [show 4 * x + x = 5 * x by ring] at hadd; rw [show 4 * x - x = 3 * x by ring] at hsub
    rw [show Real.cos (5 * x) = 2 * Real.cos (4 * x) * t - Real.cos (3 * x) by linarith,
      hc4, hc3]; ring
  rw [hc2, hc3, hc4, hc5]
  have h1 : 0 ≤ t + 1 := by linarith [Real.neg_one_le_cos x]
  have h2 : 0 ≤ 192 * (t ^ 2 - 3 / 16 * t - 1 / 3) ^ 2 + 32 * (t + 1 / 16) ^ 2 +
      (5 / 4) * t ^ 2 + 253 / 24 := by positivity
  nlinarith

private lemma neg_five_sixths_le_fejerCosineSum_pi {n : ℕ} (hn : 2 ≤ n) :
    -(5 / 6 : ℝ) ≤ fejerCosineSum n π := by
  have hstep : ∀ m : ℕ, 1 ≤ m → -(5 / 6 : ℝ) ≤ fejerCosineSum (2 * m + 1) π := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      rw [fejerCosineSum_succ, fejerCosineSum_succ, fejerCosineSum_one]
      norm_num [show ((1 : ℝ) + 1) * π = 2 * π by ring, show ((2 : ℝ) + 1) * π = 3 * π by ring,
        show (3 * π : ℝ) = 2 * π + π by ring, Real.cos_add_two_pi]
    | succ m hm ih =>
      rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, fejerCosineSum_succ, fejerCosineSum_succ,
        show ((2 * m + 1 : ℕ) : ℝ) + 1 = ((2 * (m + 1) : ℕ) : ℝ) by push_cast; ring,
        show ((2 * m + 1 + 1 : ℕ) : ℝ) + 1 = ((2 * (m + 1) + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.cos_nat_mul_pi, Real.cos_nat_mul_pi]
      have h1 : (-1 : ℝ) ^ (2 * (m + 1)) = 1 := by rw [pow_mul]; norm_num
      have h2 : (-1 : ℝ) ^ (2 * (m + 1) + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
      rw [h1, h2, neg_div]
      have ha : (0 : ℝ) < ((2 * (m + 1) : ℕ) : ℝ) := by positivity
      have hab : ((2 * (m + 1) : ℕ) : ℝ) ≤ ((2 * (m + 1) + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith [one_div_le_one_div_of_le ha hab]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hodd := hstep m (by omega)
    rw [show 2 * m + 1 = m + m + 1 by ring, fejerCosineSum_succ,
      show (((m + m : ℕ) : ℝ) + 1) * π = ((m + m + 1 : ℕ) : ℝ) * π by push_cast; rfl,
      Real.cos_nat_mul_pi, show (-1 : ℝ) ^ (m + m + 1) = -1 by
        rw [← two_mul, pow_add, pow_mul]; norm_num] at hodd
    linarith [div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0)
      (by positivity : (0 : ℝ) ≤ (((m + m : ℕ) : ℝ) + 1))]
  · exact hstep m (by omega)

private lemma neg_sum_sin_add_cos_half_div (n : ℕ) {t : ℝ} (hsin : Real.sin (t / 2) ≠ 0) :
    -(∑ k ∈ Finset.Icc 1 n, Real.sin (k * t)) + Real.cos (t / 2) / (2 * Real.sin (t / 2)) =
      Real.cos ((n + 1 / 2 : ℝ) * t) / (2 * Real.sin (t / 2)) := by
  have hmul : -(2 * Real.sin (t / 2) * ∑ k ∈ Finset.Icc 1 n, Real.sin (k * t)) +
      Real.cos (t / 2) = Real.cos ((n + 1 / 2 : ℝ) * t) := by
    induction n with
    | zero => simp [div_eq_inv_mul]
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), mul_add]
      have ha : ((n + 1 / 2 : ℝ) * t) = ((n + 1 : ℕ) : ℝ) * t - t / 2 := by push_cast; ring
      have hb : (((n + 1 : ℕ) + 1 / 2 : ℝ) * t) = ((n + 1 : ℕ) : ℝ) * t + t / 2 := by
        push_cast; ring
      have htrig : 2 * Real.sin (t / 2) * Real.sin (((n + 1 : ℕ) : ℝ) * t) =
          Real.cos ((n + 1 / 2 : ℝ) * t) - Real.cos (((n + 1 : ℕ) + 1 / 2 : ℝ) * t) := by
        rw [ha, hb, Real.cos_sub, Real.cos_add]; ring
      linarith
  refine (eq_div_iff (mul_ne_zero two_ne_zero hsin)).mpr ?_
  rw [add_mul, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hsin)]
  linear_combination hmul

private lemma abs_fejerCosineSum_add_log_sub_pi_le (n : ℕ) {x : ℝ} (hx0 : 0 < x) (hxπ : x ≤ π) :
    |fejerCosineSum n x + Real.log (2 * Real.sin (x / 2)) -
      (fejerCosineSum n π + Real.log 2)| ≤ 1 / (((n : ℝ) + 1 / 2) * Real.sin (x / 2)) := by
  set c : ℝ := (n : ℝ) + 1 / 2
  have hc : 0 < c := by positivity
  have hsin_pos : ∀ t ∈ Set.Icc x π, 0 < Real.sin (t / 2) := fun t ht ↦
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, pi_pos])
  have hcos_nonneg : ∀ t ∈ Set.Icc x π, 0 ≤ Real.cos (t / 2) := fun t ht ↦
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let g : ℝ → ℝ := fun t ↦ fejerCosineSum n t + Real.log (2 * Real.sin (t / 2))
  let u : ℝ → ℝ := fun t ↦ (2 * Real.sin (t / 2))⁻¹
  let u' : ℝ → ℝ := fun t ↦ -Real.cos (t / 2) / (4 * Real.sin (t / 2) ^ 2)
  let v : ℝ → ℝ := fun t ↦ Real.sin (c * t) / c
  let v' : ℝ → ℝ := fun t ↦ Real.cos (c * t)
  have hinner : ∀ t, HasDerivAt (fun y ↦ 2 * Real.sin (y / 2)) (Real.cos (t / 2)) t := fun t ↦ by
    have hd := (Real.hasDerivAt_sin (t / 2)).comp t ((hasDerivAt_id' t).div_const 2)
    simpa only [Function.comp_def] using (hd.const_mul 2).congr_deriv (by ring)
  have hu : ∀ t ∈ Set.Icc x π, HasDerivAt u (u' t) t := fun t ht ↦
    ((hinner t).inv (mul_pos two_pos (hsin_pos t ht)).ne').congr_deriv (by simp only [u']; ring)
  have hv : ∀ t ∈ Set.Icc x π, HasDerivAt v (v' t) t := fun t _ ↦ by
    have hd := (Real.hasDerivAt_sin (c * t)).comp t ((hasDerivAt_id' t).const_mul c)
    simpa only [Function.comp_def] using
      (hd.div_const c).congr_deriv (by simp only [v']; field_simp [hc.ne'])
  have hg_deriv : ∀ t ∈ Set.uIcc x π, HasDerivAt g (u t * v' t) t := by
    intro t ht; rw [Set.uIcc_of_le hxπ] at ht
    have hs : Real.sin (t / 2) ≠ 0 := (hsin_pos t ht).ne'
    have hlog := ((hinner t).log (mul_ne_zero two_ne_zero hs)).congr_deriv (by rfl)
    refine ((hasDerivAt_fejerCosineSum n t).add hlog).congr_deriv ?_
    simp only [u, v']; rw [neg_sum_sin_add_cos_half_div n hs]; ring
  have hcont_uv' : ContinuousOn (fun t ↦ u t * v' t) (Set.Icc x π) :=
    ((continuous_const.mul (Real.continuous_sin.comp
      (continuous_id.div_const 2))).continuousOn.inv₀
      fun t ht ↦ (mul_pos two_pos (hsin_pos t ht)).ne').mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  have hint_g := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv
    (hcont_uv'.intervalIntegrable_of_Icc hxπ)
  have hu'cont : ContinuousOn u' (Set.Icc x π) :=
    (Real.continuous_cos.comp (continuous_id.div_const 2)).continuousOn.neg.div
      (continuous_const.mul ((Real.continuous_sin.comp
        (continuous_id.div_const 2)).pow 2)).continuousOn
      fun t ht ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 (hsin_pos t ht).ne')
  have hv'cont : ContinuousOn v' (Set.Icc x π) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht ↦ hu t (by rwa [Set.uIcc_of_le hxπ] at ht))
    (fun t ht ↦ hv t (by rwa [Set.uIcc_of_le hxπ] at ht))
    (hu'cont.intervalIntegrable_of_Icc hxπ) (hv'cont.intervalIntegrable_of_Icc hxπ)
  have hint_u' : ∫ t in x..π, (-u' t) * c⁻¹ = (u x - u π) * c⁻¹ := by
    have hd : ∀ t ∈ Set.uIcc x π, HasDerivAt (fun y ↦ -u y * c⁻¹) ((-u' t) * c⁻¹) t :=
      fun t ht ↦ (hu t (by rwa [Set.uIcc_of_le hxπ] at ht)).neg.mul_const c⁻¹
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hu'cont.neg.mul continuousOn_const).intervalIntegrable_of_Icc hxπ)]; ring
  have hnorm_int : |∫ t in x..π, u' t * v t| ≤ (u x - u π) * c⁻¹ := by
    have hbd : ∀ t ∈ Set.Ioc x π, ‖u' t * v t‖ ≤ (-u' t) * c⁻¹ := fun t ht ↦ by
      have hu'le : u' t ≤ 0 := by
        simp only [u', neg_div, neg_nonpos]
        exact div_nonneg (hcos_nonneg t (Set.Ioc_subset_Icc_self ht)) (by positivity)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos hu'le]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      simp only [v, div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.mpr hc)]
      exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)
    have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) hxπ
      (Eventually.of_forall hbd)
      ((hu'cont.neg.mul continuousOn_const).intervalIntegrable_of_Icc hxπ)
    simpa only [Real.norm_eq_abs, hint_u'] using hle
  have hpi : u π = 1 / 2 := by simp [u]
  have huπvπ : |u π * v π| ≤ (2 * c)⁻¹ := by
    rw [hpi, abs_mul, abs_of_nonneg (by norm_num)]
    simp only [v, abs_div, abs_of_pos hc]
    calc 1 / 2 * (|Real.sin (c * π)| / c) ≤ 1 / 2 * (1 / c) := by
          gcongr; exact Real.abs_sin_le_one _
      _ = (2 * c)⁻¹ := by rw [one_div, one_div, ← mul_inv]
  have huxvx : |u x * v x| ≤ (2 * c * Real.sin (x / 2))⁻¹ := by
    have hsx : 0 < Real.sin (x / 2) := hsin_pos x ⟨le_rfl, hxπ⟩
    rw [abs_mul, abs_of_nonneg (by simp only [u]; positivity)]
    simp only [v, abs_div, abs_of_pos hc, u]
    calc (2 * Real.sin (x / 2))⁻¹ * (|Real.sin (c * x)| / c)
        ≤ (2 * Real.sin (x / 2))⁻¹ * (1 / c) := by gcongr; exact Real.abs_sin_le_one _
      _ = (2 * c * Real.sin (x / 2))⁻¹ := by rw [one_div, ← mul_inv]; congr 1; ring
  have hgp : g π = fejerCosineSum n π + Real.log 2 := by simp [g]
  rw [show fejerCosineSum n x + Real.log (2 * Real.sin (x / 2)) -
      (fejerCosineSum n π + Real.log 2) = -(g π - g x) by rw [hgp]; ring,
    abs_neg, ← hint_g, hibp]
  have htri : |u π * v π - u x * v x - ∫ t in x..π, u' t * v t| ≤
      |u π * v π| + |u x * v x| + |∫ t in x..π, u' t * v t| :=
    (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  have hsum_eq : (2 * c)⁻¹ + (2 * c * Real.sin (x / 2))⁻¹ + (u x - u π) * c⁻¹ =
      1 / (c * Real.sin (x / 2)) := by
    have hs0 : Real.sin (x / 2) ≠ 0 := (hsin_pos x ⟨le_rfl, hxπ⟩).ne'
    simp only [u, hpi]; field_simp [hc.ne', hs0]; ring
  linarith

private lemma neg_log_sub_inv_ge {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs1 : 2 / ((n : ℝ) + 1) ≤ s) (hs2 : s ≤ 1) :
    -((n : ℝ) + 1 / 2)⁻¹ ≤ -Real.log s - (((n : ℝ) + 1 / 2) * s)⁻¹ := by
  set c : ℝ := (n : ℝ) + 1 / 2
  set a : ℝ := 2 / ((n : ℝ) + 1)
  have hc : 0 < c := by positivity
  have ha0 : 0 < a := by positivity
  let f : ℝ → ℝ := fun t ↦ -Real.log t - (c * t)⁻¹
  let f' : ℝ → ℝ := fun t ↦ (1 - c * t) / (c * t ^ 2)
  have hf_cont : ContinuousOn f (Set.Icc a 1) :=
    (Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc a 1) ↦
      Set.mem_compl_singleton_iff.mpr (ha0.trans_le ht.1).ne').neg.sub
      ((continuous_const.mul continuous_id).continuousOn.inv₀
        fun t (ht : t ∈ Set.Icc a 1) ↦ mul_ne_zero hc.ne' (ha0.trans_le ht.1).ne')
  have hf_deriv : ∀ t ∈ interior (Set.Icc a 1),
      HasDerivWithinAt f (f' t) (interior (Set.Icc a 1)) t := fun t ht ↦ by
    rw [interior_Icc] at ht
    have ht0 : 0 < t := ha0.trans ht.1
    have hd1 : HasDerivAt (fun y ↦ -Real.log y) (-t⁻¹) t := (Real.hasDerivAt_log ht0.ne').fun_neg
    have hd2 : HasDerivAt (fun y ↦ (c * y)⁻¹) (-1 / (c * t ^ 2)) t :=
      (((hasDerivAt_id' t).const_mul c).inv (mul_ne_zero hc.ne' ht0.ne')).congr_deriv
        (by field_simp [hc.ne', ht0.ne'])
    refine (hd1.fun_sub hd2).hasDerivWithinAt.congr_deriv ?_
    simp only [f']; field_simp [hc.ne', ht0.ne']; ring
  have hf'_nonpos : ∀ t ∈ interior (Set.Icc a 1), f' t ≤ 0 := fun t ht ↦ by
    rw [interior_Icc] at ht
    have hna : 1 ≤ c * a := by
      simp only [c, a]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]; nlinarith
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hna.trans (mul_le_mul_of_nonneg_left ht.1.le hc.le))) (by positivity)
  have ha1 : a ≤ 1 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hle := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a 1) hf_cont hf_deriv hf'_nonpos
    ⟨hs1, hs2⟩ ⟨ha1, le_rfl⟩ hs2
  simpa only [f, Real.log_one, neg_zero, zero_sub, mul_one] using hle

private lemma sum_Icc_sin_eq_range (m : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.Icc 1 m, Real.sin (k * x) = ∑ i ∈ Finset.range m, Real.sin (x * i + x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), Finset.sum_range_succ, ih]
    congr 2; push_cast; ring

private lemma neg_one_lt_fejerCosineSum_Icc_zero_pi {n : ℕ} (hn : 2 ≤ n) :
    ∀ x ∈ Set.Icc 0 π, -1 < fejerCosineSum n x := by
  induction n, hn using Nat.le_induction with
  | base => exact fun x _ ↦ neg_one_lt_fejerCosineSum_two x
  | succ n hn ih =>
    rcases lt_or_ge (n + 1) 6 with hsmall | hlarge
    · rcases (by omega : n + 1 = 3 ∨ n + 1 = 4 ∨ n + 1 = 5) with h | h | h
      · rw [h]; exact fun x _ ↦ neg_one_lt_fejerCosineSum_three x
      · rw [h]; exact fun x _ ↦ neg_one_lt_fejerCosineSum_four x
      · rw [h]; exact fun x _ ↦ neg_one_lt_fejerCosineSum_five x
    · intro x hx
      obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn
        (⟨0, ⟨le_rfl, pi_pos.le⟩⟩ : (Set.Icc 0 π).Nonempty)
        (continuous_fejerCosineSum (n + 1)).continuousOn
      suffices hmin_gt : -1 < fejerCosineSum (n + 1) x₀ from hmin_gt.trans_le (hmin hx)
      rcases eq_or_lt_of_le hx₀.1 with rfl | hx₀_pos
      · rw [fejerCosineSum_apply_zero]
        have hh : (1 : ℝ) ≤ harmonic (n + 1) := by
          exact_mod_cast (show (1 : ℚ) ≤ harmonic (n + 1) by
            rw [harmonic_eq_sum_Icc]
            exact (Finset.single_le_sum (fun _ _ ↦ by positivity)
              (Finset.left_mem_Icc.mpr (by omega))).trans_eq' (by simp))
        linarith
      rcases eq_or_lt_of_le hx₀.2 with rfl | hx₀_lt
      · exact (by norm_num : (-1 : ℝ) < -(5 / 6)).trans_le
          (neg_five_sixths_le_fejerCosineSum_pi (by omega))
      · have hderiv : deriv (fejerCosineSum (n + 1)) x₀ = 0 :=
          (hmin.isLocalMin (Icc_mem_nhds hx₀_pos hx₀_lt)).deriv_eq_zero
        rw [deriv_fejerCosineSum] at hderiv
        have hprod := Real.sin_mul_sum_sin (n + 1) x₀ x₀
        rw [← sum_Icc_sin_eq_range, show ∑ k ∈ Finset.Icc 1 (n + 1), Real.sin (k * x₀) = 0 by
          linarith, mul_zero,
          show (((n + 1 : ℕ) : ℝ) - 1) * x₀ / 2 + x₀ = (((n + 1 : ℕ) + 1 : ℝ) * x₀ / 2) by
            push_cast; ring] at hprod
        rcases mul_eq_zero.mp hprod.symm with hsin1 | hsin2
        · have hcos1 : Real.cos ((n + 1 : ℕ) * x₀) = 1 := by
            have hsq := Real.sin_sq_eq_half_sub (((n + 1 : ℕ) : ℝ) * x₀ / 2)
            rw [hsin1, show 2 * (((n + 1 : ℕ) : ℝ) * x₀ / 2) = (n + 1 : ℕ) * x₀ by ring] at hsq
            linarith
          rw [fejerCosineSum_succ, show ((n : ℝ) + 1) * x₀ = ((n + 1 : ℕ) : ℝ) * x₀ by
            push_cast; rfl, hcos1]
          linarith [ih x₀ ⟨hx₀_pos.le, hx₀_lt.le⟩, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
        · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin2
          have hk_int : (1 : ℤ) ≤ k := by
            by_contra h
            have hle : (k : ℝ) ≤ 0 := by exact_mod_cast (by omega : k ≤ 0)
            have h1 : (0 : ℝ) < ((n + 1 : ℕ) + 1 : ℝ) * x₀ / 2 := by positivity
            nlinarith [pi_pos]
          have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk_int
          have hx_ge : π / ((n + 1 : ℕ) + 1 : ℝ) ≤ x₀ / 2 := by
            rw [div_le_iff₀ (by positivity)]; nlinarith [pi_pos]
          have hs_ge : 2 / (((n + 1 : ℕ) : ℝ) + 1) ≤ Real.sin (x₀ / 2) := by
            have hj := Real.mul_le_sin (x := x₀ / 2) (by linarith) (by linarith)
            have h1 : 2 / π * (π / ((n + 1 : ℕ) + 1 : ℝ)) = 2 / (((n + 1 : ℕ) : ℝ) + 1) := by
              field_simp [pi_pos.ne']
            linarith [mul_le_mul_of_nonneg_left hx_ge (by positivity : 0 ≤ 2 / π)]
          have hs_pos : 0 < Real.sin (x₀ / 2) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
          have hge_log : fejerCosineSum (n + 1) π + Real.log 2 -
              1 / (((n + 1 : ℕ) + 1 / 2 : ℝ) * Real.sin (x₀ / 2)) ≤
              fejerCosineSum (n + 1) x₀ + Real.log (2 * Real.sin (x₀ / 2)) := by
            linarith [(abs_le.mp (abs_fejerCosineSum_add_log_sub_pi_le (n + 1)
              hx₀_pos hx₀_lt.le)).1]
          rw [Real.log_mul two_ne_zero hs_pos.ne'] at hge_log
          have hnl := neg_log_sub_inv_ge (show 1 ≤ n + 1 by omega) hs_ge (Real.sin_le_one _)
          have hpi_bd := neg_five_sixths_le_fejerCosineSum_pi (show 2 ≤ n + 1 by omega)
          have hinv_bd : (((n + 1 : ℕ) : ℝ) + 1 / 2)⁻¹ ≤ 2 / 13 := by
            have hn6 : (6 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast hlarge
            rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          have hdiv_inv : 1 / (((n + 1 : ℕ) + 1 / 2 : ℝ) * Real.sin (x₀ / 2)) =
              ((((n + 1 : ℕ) : ℝ) + 1 / 2) * Real.sin (x₀ / 2))⁻¹ := one_div _
          linarith

/-- Repaired W. H. Young inequality: $-1 < c_n(x)$ for every $n \ge 2$ and every
$x \in \mathbb{R}$. -/
theorem neg_one_lt_fejerCosineSum_of_ge_two {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    -1 < fejerCosineSum n x := by
  set k : ℤ := ⌊x / (2 * π)⌋
  set y : ℝ := x - k * (2 * π)
  have hy0 : 0 ≤ y := by
    have h2pi : 0 < 2 * π := by positivity
    nlinarith [(le_div_iff₀ h2pi).mp (Int.floor_le (x / (2 * π)))]
  have hy2pi : y < 2 * π := by
    have h2pi : 0 < 2 * π := by positivity
    nlinarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (x / (2 * π)))]
  have hper : fejerCosineSum n x = fejerCosineSum n y := by
    have h := (fejerCosineSum_periodic n).int_mul k y
    rwa [show y + (k : ℝ) * (2 * π) = x by simp only [y]; ring] at h
  rw [hper]
  rcases le_or_gt y π with hyπ | hπy
  · exact neg_one_lt_fejerCosineSum_Icc_zero_pi hn y ⟨hy0, hyπ⟩
  · rw [← fejerCosineSum_two_pi_sub]
    exact neg_one_lt_fejerCosineSum_Icc_zero_pi hn (2 * π - y) ⟨by linarith, by linarith⟩

/-- Global non-strict lower bound $-1 \le c_n(x)$ for all $n \in \mathbb{N}$ and
$x \in \mathbb{R}$. -/
theorem neg_one_le_fejerCosineSum (n : ℕ) (x : ℝ) : -1 ≤ fejerCosineSum n x := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · simp [Nat.lt_one_iff.mp hn0]
  · rw [fejerCosineSum_one]; exact Real.neg_one_le_cos x
  · exact (neg_one_lt_fejerCosineSum_of_ge_two hn2 x).le

/-- W. H. Young's inequality (eq. `(1.2)`): $-1 < c_n(x)$ for all $n \ge 1$ and
$x \in (0, \pi)$. -/
theorem neg_one_lt_fejerCosineSum {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Ioo 0 π) :
    -1 < fejerCosineSum n x := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [fejerCosineSum_one, ← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨hx.1.le, hx.2.le⟩ ⟨pi_pos.le, le_rfl⟩ hx.2
  · exact neg_one_lt_fejerCosineSum_of_ge_two hn2 x

end Papers.arxiv_2012_01423

end
