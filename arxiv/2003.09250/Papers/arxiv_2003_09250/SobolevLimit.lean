/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajan Puri, "Non-uniqueness for the ab
   family of equations in periodic case", arXiv:2003.09250v1, https://arxiv.org/abs/2003.09250v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_09250.SobolevOps

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Sharp `H^s(𝕋)` Peakon Regularity, Collision-Time Limit, and Two-Peakon Distinctness

Establishes the sharp `H^s(𝕋)` regularity threshold `s < 3 / 2` for periodic peakons on
`AddCircle (2 * π)`, constructs the Sobolev representative `circlePeakonSobolev`, proves continuous
dependence and the collision-time `H^s(𝕋)` convergence lemma via dominated convergence of Fourier
series, and proves that a superposition of two nonzero periodic peakons at distinct circle positions
cannot equal any single peakon (or zero) in `H^s(𝕋)`, for Rajan Puri,
*Non-uniqueness for the ab-family of equations in Periodic case* (`arXiv:2003.09250v1`).

## Main declarations

* `Papers.arxiv_2003_09250.peakonFourierCoeff`: exact `n`-th Haar-normalized Fourier coefficient
  `((c * sinh π / π) * (1 + n²)⁻¹) * exp (-I * n * q)` of `circlePeakonProfile c q`.
* `Papers.arxiv_2003_09250.memℓp_peakonFourierCoeff_of_lt`,
  `Papers.arxiv_2003_09250.not_memℓp_peakonFourierCoeff_of_ge`,
  `Papers.arxiv_2003_09250.memℓp_peakonFourierCoeff_iff`: exact `H^s(𝕋)` membership threshold
  `s < 3 / 2` and harmonic-series sharpness at `s ≥ 3 / 2` for `c ≠ 0`.
* `Papers.arxiv_2003_09250.circlePeakonSobolev`: periodic peakon profile in
  `TauCeti.CircleSobolev s ℂ` for `s < 3 / 2`, with `@[simp]` coefficient, zero-amplitude, and
  spatial-reflection (`TauCeti.CircleSobolev.reflect`) lemmas.
* `Papers.arxiv_2003_09250.tendsto_circlePeakonSobolev`,
  `Papers.arxiv_2003_09250.continuous_circlePeakonSobolev`: continuous dependence of
  `circlePeakonSobolev s hs c q` on `(c, q)` in `H^s(𝕋)` (`s < 3 / 2`).
* `Papers.arxiv_2003_09250.tendsto_twoPeakonSobolev_collision`,
  `Papers.arxiv_2003_09250.tendsto_twoPeakonSobolev_position_collision`,
  `Papers.arxiv_2003_09250.tendsto_twoPeakonSobolev_vanish_left`,
  `Papers.arxiv_2003_09250.tendsto_twoPeakonSobolev_vanish_right`: collision-time `H^s(𝕋)` limit
  lemma covering both position collision (`T = T^c`) and momentum vanishing (`T = T^p`).
* `Papers.arxiv_2003_09250.twoPeakonSobolev_ne_onePeakonSobolev`,
  `Papers.arxiv_2003_09250.twoPeakonSobolev_ne_zero`: distinctness of non-colliding two-peakon
  superpositions from single-peakon and zero profiles in `H^s(𝕋)`.

## Source correspondence

* `periodic_case.tex` (`arXiv:2003.09250v1`):
  * Theorem 1.1 (lines 139–140): sharp Sobolev exponent range `s < 3 / 2` and
    structural non-uniqueness ingredients on `AddCircle (2 * π)`.
  * Section 2.1 (Eq. (17) and Lemma 2.4 at lines 428–453): collision function `C(x)` and
    dominated-convergence proof that `lim_{t → T⁻} ‖u(t) - C‖_{H^s} = 0` for `s < 3 / 2`.

## Formalization notes

* Eq. (17) (line 430) writes $C(x) = p^*\cosh([q^*]_p - \pi)$, omitting $x - $ inside the
  argument; its Fourier transform on line 443 confirms the intended single-peakon profile
  $C(x) = p^*\cosh([x - q^*]_p - \pi)$.
* Lines 440 and 443 use the unnormalized integral $\int_0^{2\pi} e^{-inx}\cosh(x-\pi)\,dx =
  2\sinh\pi/(1+n^2)$; under probability Haar normalization on `AddCircle (2 * π)`, the coefficient
  is $(\sinh\pi/\pi)(1+n^2)^{-1} e^{-inq}$.
* See `## Formalization Notes` in `README.md` for details.
-/

public noncomputable section

namespace Papers.arxiv_2003_09250

open Filter Set TopologicalSpace
open scoped Real Topology

private lemma sinh_pi_div_pi_pos : 0 < Real.sinh Real.pi / Real.pi :=
  div_pos (Real.sinh_pos_iff.mpr Real.pi_pos) Real.pi_pos

private lemma one_add_int_sq_pos (n : ℤ) : 0 < 1 + (n : ℝ) ^ 2 := by
  positivity

private lemma weight_sq (r : ℝ) (n : ℤ) :
    TauCeti.CircleSobolev.weight r n ^ 2 = TauCeti.CircleSobolev.weight (2 * r) n := by
  rw [sq, ← TauCeti.CircleSobolev.weight_add, two_mul]

private lemma inv_one_add_sq_le_two_mul_weight_neg_two (n : ℤ) :
    (1 + (n : ℝ) ^ 2)⁻¹ ≤ 2 * TauCeti.CircleSobolev.weight (-2) n := by
  rw [TauCeti.CircleSobolev.weight_neg, TauCeti.CircleSobolev.weight_def 2, Real.rpow_two]
  have hpos1 : 0 < 1 + (n : ℝ) ^ 2 := one_add_int_sq_pos n
  have hpos2 : 0 < (1 + |(n : ℝ)|) ^ 2 := by positivity
  rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hpos1 hpos2]
  nlinarith [sq_nonneg (1 - |(n : ℝ)|), sq_abs (n : ℝ)]

private lemma weight_mul_inv_one_add_sq_le (s : ℝ) (n : ℤ) :
    TauCeti.CircleSobolev.weight s n * (1 + (n : ℝ) ^ 2)⁻¹ ≤
      2 * TauCeti.CircleSobolev.weight (s - 2) n := by
  have hw0 : 0 ≤ TauCeti.CircleSobolev.weight s n := TauCeti.CircleSobolev.weight_nonneg s n
  calc TauCeti.CircleSobolev.weight s n * (1 + (n : ℝ) ^ 2)⁻¹
      ≤ TauCeti.CircleSobolev.weight s n * (2 * TauCeti.CircleSobolev.weight (-2) n) :=
        mul_le_mul_of_nonneg_left (inv_one_add_sq_le_two_mul_weight_neg_two n) hw0
    _ = 2 * (TauCeti.CircleSobolev.weight s n * TauCeti.CircleSobolev.weight (-2) n) := by ring
    _ = 2 * TauCeti.CircleSobolev.weight (s - 2) n := by
        rw [← TauCeti.CircleSobolev.weight_add, sub_eq_add_neg]

/-! ### Fourier Coefficients and Sharp `H^s(𝕋)` Threshold `s < 3 / 2` -/

/-- Exact `n`-th Haar-normalized Fourier coefficient
`((c * sinh π / π) * (1 + n²)⁻¹) * exp (-I * n * q)` of the periodic peakon profile
`x ↦ c * cosh([x - q]_p - π)` on `AddCircle (2 * π)`. -/
def peakonFourierCoeff (c q : ℝ) (n : ℤ) : ℂ :=
  ((c * Real.sinh Real.pi / Real.pi : ℝ) : ℂ) * ((1 + (n : ℝ) ^ 2 : ℝ)⁻¹ : ℂ) *
    Complex.exp (-Complex.I * n * q)

theorem peakonFourierCoeff_def (c q : ℝ) (n : ℤ) :
    peakonFourierCoeff c q n =
      ((c * Real.sinh Real.pi / Real.pi : ℝ) : ℂ) * ((1 + (n : ℝ) ^ 2 : ℝ)⁻¹ : ℂ) *
        Complex.exp (-Complex.I * n * q) :=
  (rfl)

@[simp]
theorem peakonFourierCoeff_zero_left (q : ℝ) (n : ℤ) :
    peakonFourierCoeff 0 q n = 0 := by
  simp [peakonFourierCoeff_def]

theorem peakonFourierCoeff_add_left (c₁ c₂ q : ℝ) (n : ℤ) :
    peakonFourierCoeff (c₁ + c₂) q n =
      peakonFourierCoeff c₁ q n + peakonFourierCoeff c₂ q n := by
  rw [peakonFourierCoeff_def, peakonFourierCoeff_def, peakonFourierCoeff_def]
  push_cast
  ring

theorem peakonFourierCoeff_mul_left (r c q : ℝ) (n : ℤ) :
    peakonFourierCoeff (r * c) q n = (r : ℂ) * peakonFourierCoeff c q n := by
  rw [peakonFourierCoeff_def, peakonFourierCoeff_def]
  push_cast
  ring

@[simp]
theorem peakonFourierCoeff_neg_left (c q : ℝ) (n : ℤ) :
    peakonFourierCoeff (-c) q n = -peakonFourierCoeff c q n := by
  simpa using peakonFourierCoeff_mul_left (-1) c q n

theorem peakonFourierCoeff_neg_q (c q : ℝ) (n : ℤ) :
    peakonFourierCoeff c (-q) n = peakonFourierCoeff c q (-n) := by
  rw [peakonFourierCoeff_def, peakonFourierCoeff_def]
  have hsq : ((-n : ℤ) : ℝ) ^ 2 = (n : ℝ) ^ 2 := by push_cast; ring
  have hexp : -Complex.I * (n : ℂ) * ((-q : ℝ) : ℂ) =
      -Complex.I * ((-n : ℤ) : ℂ) * (q : ℂ) := by push_cast; ring
  rw [hsq, hexp]

theorem peakonFourierCoeff_add_two_pi_mul_int (c q : ℝ) (k n : ℤ) :
    peakonFourierCoeff c (q + 2 * Real.pi * k) n = peakonFourierCoeff c q n := by
  rw [peakonFourierCoeff_def, peakonFourierCoeff_def]
  have hexp : Complex.exp (-Complex.I * (n : ℂ) * ((q + 2 * Real.pi * k : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (n : ℂ) * (q : ℂ)) := by
    have hsplit : (-Complex.I * (n : ℂ) * ((q + 2 * Real.pi * k : ℝ) : ℂ)) =
        (-Complex.I * (n : ℂ) * (q : ℂ)) + ((-n * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp]

/-- Exact modulus `|c| * (sinh π / π) * (1 + n²)⁻¹` of `peakonFourierCoeff c q n`, independent of
the peak position `q`. -/
theorem norm_peakonFourierCoeff (c q : ℝ) (n : ℤ) :
    ‖peakonFourierCoeff c q n‖ =
      |c| * (Real.sinh Real.pi / Real.pi) * (1 + (n : ℝ) ^ 2)⁻¹ := by
  rw [peakonFourierCoeff_def, norm_mul, norm_mul]
  have hexp : ‖Complex.exp (-Complex.I * (n : ℂ) * (q : ℂ))‖ = 1 := by
    have harg : -Complex.I * (n : ℂ) * (q : ℂ) = ((-(n * q : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have h1 : ‖((c * Real.sinh Real.pi / Real.pi : ℝ) : ℂ)‖ =
      |c| * (Real.sinh Real.pi / Real.pi) := by
    rw [Complex.norm_real, Real.norm_eq_abs, mul_div_assoc, abs_mul,
      abs_of_pos sinh_pi_div_pi_pos]
  have h2 : ‖((1 + (n : ℝ) ^ 2 : ℝ) : ℂ)⁻¹‖ = (1 + (n : ℝ) ^ 2)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (one_add_int_sq_pos n).le]
  rw [h1, h2, hexp, mul_one]

/-- Every periodic peakon Fourier sequence belongs to the Sobolev-weighted `ℓ²(ℤ)` space for all
`s < 3 / 2`. -/
theorem memℓp_peakonFourierCoeff_of_lt {s : ℝ} (hs : s < 3 / 2) (c q : ℝ) :
    Memℓp (fun n : ℤ ↦ TauCeti.CircleSobolev.weight s n • peakonFourierCoeff c q n) 2 := by
  let C : ℝ := 2 * |c| * (Real.sinh Real.pi / Real.pi)
  rw [TauCeti.CircleSobolev.memℓp_weight_smul_iff]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    ((TauCeti.CircleSobolev.summable_weight (r := 2 * (s - 2)) (by linarith)).mul_left (C ^ 2))
  have hw0 : 0 ≤ TauCeti.CircleSobolev.weight s n := TauCeti.CircleSobolev.weight_nonneg s n
  have hle : TauCeti.CircleSobolev.weight s n * ‖peakonFourierCoeff c q n‖ ≤
      C * TauCeti.CircleSobolev.weight (s - 2) n := by
    rw [norm_peakonFourierCoeff]
    calc TauCeti.CircleSobolev.weight s n *
          (|c| * (Real.sinh Real.pi / Real.pi) * (1 + (n : ℝ) ^ 2)⁻¹)
        = (|c| * (Real.sinh Real.pi / Real.pi)) *
            (TauCeti.CircleSobolev.weight s n * (1 + (n : ℝ) ^ 2)⁻¹) := by ring
      _ ≤ (|c| * (Real.sinh Real.pi / Real.pi)) *
            (2 * TauCeti.CircleSobolev.weight (s - 2) n) :=
          mul_le_mul_of_nonneg_left (weight_mul_inv_one_add_sq_le s n)
            (mul_nonneg (abs_nonneg c) sinh_pi_div_pi_pos.le)
      _ = C * TauCeti.CircleSobolev.weight (s - 2) n := by dsimp [C]; ring
  calc (TauCeti.CircleSobolev.weight s n * ‖peakonFourierCoeff c q n‖) ^ 2
      ≤ (C * TauCeti.CircleSobolev.weight (s - 2) n) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hw0 (norm_nonneg _)) hle 2
    _ = C ^ 2 * TauCeti.CircleSobolev.weight (s - 2) n ^ 2 := by ring
    _ = C ^ 2 * TauCeti.CircleSobolev.weight (2 * (s - 2)) n := by rw [weight_sq]

/-- Sharpness of the `s < 3 / 2` threshold: for `3 / 2 ≤ s` and any nonzero amplitude `c ≠ 0`, the
periodic peakon Fourier sequence fails to lie in the `H^s(𝕋)`-weighted `ℓ²(ℤ)` space. -/
theorem not_memℓp_peakonFourierCoeff_of_ge {s c q : ℝ} (hs : 3 / 2 ≤ s) (hc : c ≠ 0) :
    ¬ Memℓp (fun n : ℤ ↦ TauCeti.CircleSobolev.weight s n • peakonFourierCoeff c q n) 2 := by
  intro hmem
  rw [TauCeti.CircleSobolev.memℓp_weight_smul_iff] at hmem
  have hnat : Summable (fun k : ℕ ↦
      (TauCeti.CircleSobolev.weight s (k : ℤ) * ‖peakonFourierCoeff c q (k : ℤ)‖) ^ 2) :=
    hmem.comp_injective Nat.cast_injective
  let C₀ : ℝ := |c| * (Real.sinh Real.pi / Real.pi)
  have hC₀ : 0 < C₀ := mul_pos (abs_pos.mpr hc) sinh_pi_div_pi_pos
  have hlow : ∀ k : ℕ, (C₀ ^ 2 / 2) * (k : ℝ)⁻¹ ≤
      (TauCeti.CircleSobolev.weight s (k : ℤ) * ‖peakonFourierCoeff c q (k : ℤ)‖) ^ 2 := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [Nat.cast_zero, inv_zero, mul_zero]
      exact sq_nonneg _
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
      have hw_le : TauCeti.CircleSobolev.weight (3 / 2) (k : ℤ) ≤
          TauCeti.CircleSobolev.weight s (k : ℤ) :=
        TauCeti.CircleSobolev.weight_le_weight hs (k : ℤ)
      have hw_sq : TauCeti.CircleSobolev.weight (3 / 2) (k : ℤ) ^ 2 = (1 + (k : ℝ)) ^ 3 := by
        rw [weight_sq, show (2 : ℝ) * (3 / 2) = (3 : ℕ) by norm_num,
          TauCeti.CircleSobolev.weight_def, Real.rpow_natCast, Int.cast_natCast,
          abs_of_nonneg k.cast_nonneg]
      have hpoly1 : 1 + (k : ℝ) ^ 2 ≤ (1 + (k : ℝ)) ^ 2 := by nlinarith
      have hpoly2 : 1 + (k : ℝ) ^ 2 ≤ 2 * (k : ℝ) * (1 + (k : ℝ)) := by nlinarith
      have hpoly : (1 + (k : ℝ) ^ 2) ^ 2 ≤ 2 * (k : ℝ) * (1 + (k : ℝ)) ^ 3 := by
        calc (1 + (k : ℝ) ^ 2) ^ 2
            = (1 + (k : ℝ) ^ 2) * (1 + (k : ℝ) ^ 2) := sq _
          _ ≤ (1 + (k : ℝ)) ^ 2 * (2 * (k : ℝ) * (1 + (k : ℝ))) :=
              mul_le_mul hpoly1 hpoly2 (by positivity) (by positivity)
          _ = 2 * (k : ℝ) * (1 + (k : ℝ)) ^ 3 := by ring
      have hrat : (1 / 2 : ℝ) * (k : ℝ)⁻¹ ≤
          (1 + (k : ℝ)) ^ 3 * ((1 + (k : ℝ) ^ 2)⁻¹) ^ 2 := by
        have hd1 : 0 < 2 * (k : ℝ) := by positivity
        have hd2 : 0 < (1 + (k : ℝ) ^ 2) ^ 2 := by positivity
        rw [show (1 / 2 : ℝ) * (k : ℝ)⁻¹ = 1 / (2 * (k : ℝ)) by field_simp,
          inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ hd1 hd2, one_mul, mul_comm _ (2 * (k : ℝ))]
        exact hpoly
      have hstep1 : (TauCeti.CircleSobolev.weight (3 / 2) (k : ℤ) *
            ‖peakonFourierCoeff c q (k : ℤ)‖) ^ 2 ≤
          (TauCeti.CircleSobolev.weight s (k : ℤ) *
            ‖peakonFourierCoeff c q (k : ℤ)‖) ^ 2 :=
        pow_le_pow_left₀
          (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hw_le (norm_nonneg _)) 2
      refine le_trans ?_ hstep1
      rw [norm_peakonFourierCoeff, Int.cast_natCast]
      calc (C₀ ^ 2 / 2) * (k : ℝ)⁻¹
          = C₀ ^ 2 * ((1 / 2 : ℝ) * (k : ℝ)⁻¹) := by ring
        _ ≤ C₀ ^ 2 * ((1 + (k : ℝ)) ^ 3 * ((1 + (k : ℝ) ^ 2)⁻¹) ^ 2) :=
            mul_le_mul_of_nonneg_left hrat (sq_nonneg C₀)
        _ = TauCeti.CircleSobolev.weight (3 / 2) (k : ℤ) ^ 2 *
              (C₀ * (1 + (k : ℝ) ^ 2)⁻¹) ^ 2 := by rw [hw_sq]; ring
        _ = (TauCeti.CircleSobolev.weight (3 / 2) (k : ℤ) *
              (C₀ * (1 + (k : ℝ) ^ 2)⁻¹)) ^ 2 := by ring
  have hsum_scaled : Summable (fun k : ℕ ↦ (C₀ ^ 2 / 2) * (k : ℝ)⁻¹) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hlow hnat
  have hsum_inv : Summable (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
    refine (hsum_scaled.mul_left (C₀ ^ 2 / 2)⁻¹).congr fun k ↦ ?_
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  exact Real.not_summable_natCast_inv hsum_inv

/-- Exact `H^s(𝕋)` membership threshold for nonzero periodic peakons: `peakonFourierCoeff c q`
belongs to the `H^s`-weighted `ℓ²(ℤ)` space if and only if `s < 3 / 2`. -/
theorem memℓp_peakonFourierCoeff_iff {s c : ℝ} (hc : c ≠ 0) (q : ℝ) :
    Memℓp (fun n : ℤ ↦ TauCeti.CircleSobolev.weight s n • peakonFourierCoeff c q n) 2 ↔
      s < 3 / 2 :=
  ⟨fun h ↦ lt_of_not_ge fun hs ↦ not_memℓp_peakonFourierCoeff_of_ge hs hc h,
   fun hs ↦ memℓp_peakonFourierCoeff_of_lt hs c q⟩

/-- Exact characterization of when `peakonFourierCoeff c q` arises as the Fourier coefficient
sequence of an element of `TauCeti.CircleSobolev s ℂ` for `c ≠ 0`. -/
theorem exists_circleSobolev_peakonFourierCoeff_iff {s c : ℝ} (hc : c ≠ 0) (q : ℝ) :
    (∃ a : TauCeti.CircleSobolev s ℂ, a.coeff = peakonFourierCoeff c q) ↔ s < 3 / 2 := by
  rw [TauCeti.CircleSobolev.exists_coeff_eq_iff, memℓp_peakonFourierCoeff_iff hc q]

/-! ### Periodic Peakon Element in `TauCeti.CircleSobolev s ℂ` (`s < 3 / 2`) -/

/-- Periodic single-peakon element in `TauCeti.CircleSobolev s ℂ` for `s < 3 / 2` with amplitude `c`
and peak location `q`. -/
def circlePeakonSobolev (s : ℝ) (hs : s < 3 / 2) (c q : ℝ) : TauCeti.CircleSobolev s ℂ :=
  Classical.choose
    ((TauCeti.CircleSobolev.exists_coeff_eq_iff (peakonFourierCoeff c q)).2
      (memℓp_peakonFourierCoeff_of_lt hs c q))

@[simp]
theorem coeff_circlePeakonSobolev (s : ℝ) (hs : s < 3 / 2) (c q : ℝ) (n : ℤ) :
    (circlePeakonSobolev s hs c q).coeff n = peakonFourierCoeff c q n :=
  congrFun
    (Classical.choose_spec
      ((TauCeti.CircleSobolev.exists_coeff_eq_iff (peakonFourierCoeff c q)).2
        (memℓp_peakonFourierCoeff_of_lt hs c q)))
    n

@[simp]
theorem circlePeakonSobolev_zero_left (s : ℝ) (hs : s < 3 / 2) (q : ℝ) :
    circlePeakonSobolev s hs 0 q = 0 := by
  ext n
  simp

/-- Spatial reflection `x ↦ -x` (`TauCeti.CircleSobolev.reflect`) maps the periodic peakon at `q`
to the periodic peakon at `-q` with the same amplitude `c`. -/
@[simp]
theorem circlePeakonSobolev_neg_x (s : ℝ) (hs : s < 3 / 2) (c q : ℝ) :
    TauCeti.CircleSobolev.reflect (circlePeakonSobolev s hs c q) =
      circlePeakonSobolev s hs c (-q) := by
  ext n
  rw [TauCeti.CircleSobolev.coeff_reflect, coeff_circlePeakonSobolev, coeff_circlePeakonSobolev,
    peakonFourierCoeff_neg_q]

theorem circlePeakonSobolev_add_left (s : ℝ) (hs : s < 3 / 2) (c₁ c₂ q : ℝ) :
    circlePeakonSobolev s hs (c₁ + c₂) q =
      circlePeakonSobolev s hs c₁ q + circlePeakonSobolev s hs c₂ q := by
  ext n
  simp [peakonFourierCoeff_add_left]

theorem circlePeakonSobolev_mul_left (s : ℝ) (hs : s < 3 / 2) (r c q : ℝ) :
    circlePeakonSobolev s hs (r * c) q = (r : ℂ) • circlePeakonSobolev s hs c q := by
  ext n
  simp [peakonFourierCoeff_mul_left]

@[simp]
theorem circlePeakonSobolev_neg_left (s : ℝ) (hs : s < 3 / 2) (c q : ℝ) :
    circlePeakonSobolev s hs (-c) q = -circlePeakonSobolev s hs c q := by
  ext n
  simp

theorem circlePeakonSobolev_add_two_pi_mul_int (s : ℝ) (hs : s < 3 / 2) (c q : ℝ) (k : ℤ) :
    circlePeakonSobolev s hs c (q + 2 * Real.pi * k) = circlePeakonSobolev s hs c q := by
  ext n
  simp [peakonFourierCoeff_add_two_pi_mul_int]

/-- Equality of `q₁` and `q₂` in `AddCircle (2 * π)` implies equality of the corresponding
`circlePeakonSobolev` elements. -/
theorem circlePeakonSobolev_eq_of_addCircle_eq (s : ℝ) (hs : s < 3 / 2) (c : ℝ) {q₁ q₂ : ℝ}
    (hq : (q₁ : AddCircle (2 * Real.pi)) = (q₂ : AddCircle (2 * Real.pi))) :
    circlePeakonSobolev s hs c q₁ = circlePeakonSobolev s hs c q₂ := by
  obtain ⟨k, hk⟩ := (addCircle_coe_eq_coe_iff q₁ q₂).1 hq
  have hq₁ : q₁ = q₂ + 2 * Real.pi * k := by linarith
  rw [hq₁, circlePeakonSobolev_add_two_pi_mul_int]

/-- Compatibility of `circlePeakonSobolev` with Sobolev level inclusions `H^s(𝕋) ↪ H^t(𝕋)` for
`t ≤ s < 3 / 2`. -/
@[simp]
theorem inclusion_circlePeakonSobolev {s t : ℝ} (hs : s < 3 / 2) (hts : t ≤ s) (c q : ℝ) :
    TauCeti.CircleSobolev.inclusion hts (circlePeakonSobolev s hs c q) =
      circlePeakonSobolev t (hts.trans_lt hs) c q := by
  ext n
  simp

/-- Translation invariance of the `H^s(𝕋)` norm of a periodic peakon:
`‖circlePeakonSobolev s hs c q‖ = |c| * ‖circlePeakonSobolev s hs 1 0‖`. -/
theorem norm_circlePeakonSobolev (s : ℝ) (hs : s < 3 / 2) (c q : ℝ) :
    ‖circlePeakonSobolev s hs c q‖ = |c| * ‖circlePeakonSobolev s hs 1 0‖ := by
  have hsq : ‖circlePeakonSobolev s hs c q‖ ^ 2 =
      (|c| * ‖circlePeakonSobolev s hs 1 0‖) ^ 2 := by
    rw [TauCeti.CircleSobolev.norm_sq_eq_tsum, mul_pow, TauCeti.CircleSobolev.norm_sq_eq_tsum,
      ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [coeff_circlePeakonSobolev, coeff_circlePeakonSobolev, norm_peakonFourierCoeff,
      norm_peakonFourierCoeff, abs_one, one_mul]
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (mul_nonneg (abs_nonneg c) (norm_nonneg _))
    two_ne_zero).mp hsq

/-! ### Continuity and Collision-Time `H^s(𝕋)` Limit Lemma -/

private lemma continuous_peakonFourierCoeff_uncurry (n : ℤ) :
    Continuous (fun cq : ℝ × ℝ ↦ peakonFourierCoeff cq.1 cq.2 n) := by
  simp_rw [peakonFourierCoeff_def]
  fun_prop

/-- Continuous dependence of a single periodic peakon in `H^s(𝕋)` (`s < 3 / 2`) along any filter
under which its amplitude `p t → p_star` and position `q t → q_star`. -/
theorem tendsto_circlePeakonSobolev {α : Type*} {l : Filter α} {s : ℝ} (hs : s < 3 / 2)
    {p q : α → ℝ} {p_star q_star : ℝ}
    (hp : Tendsto p l (𝓝 p_star)) (hq : Tendsto q l (𝓝 q_star)) :
    Tendsto (fun t ↦ circlePeakonSobolev s hs (p t) (q t)) l
      (𝓝 (circlePeakonSobolev s hs p_star q_star)) := by
  let M : ℝ := 2 * (2 * |p_star| + 1) * (Real.sinh Real.pi / Real.pi)
  have hM0 : 0 ≤ M := by positivity
  have hbound : Summable (fun n : ℤ ↦ M ^ 2 * TauCeti.CircleSobolev.weight (2 * (s - 2)) n) :=
    (TauCeti.CircleSobolev.summable_weight (r := 2 * (s - 2)) (by linarith)).mul_left (M ^ 2)
  refine TauCeti.CircleSobolev.tendsto_of_tendsto_coeff hbound (fun n ↦ ?_) ?_
  · simp only [coeff_circlePeakonSobolev]
    exact ((continuous_peakonFourierCoeff_uncurry n).tendsto (p_star, q_star)).comp
      (hp.prodMk_nhds hq)
  · have hp_abs : ∀ᶠ t in l, |p t| < |p_star| + 1 :=
      (continuous_abs.tendsto p_star).comp hp (Iio_mem_nhds (lt_add_one |p_star|))
    filter_upwards [hp_abs] with t ht n
    rw [coeff_circlePeakonSobolev, coeff_circlePeakonSobolev]
    have hw0 : 0 ≤ TauCeti.CircleSobolev.weight s n := TauCeti.CircleSobolev.weight_nonneg s n
    have hdiff : ‖peakonFourierCoeff (p t) (q t) n - peakonFourierCoeff p_star q_star n‖ ≤
        (2 * |p_star| + 1) * (Real.sinh Real.pi / Real.pi) * (1 + (n : ℝ) ^ 2)⁻¹ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_peakonFourierCoeff, norm_peakonFourierCoeff]
      have hp_sum : |p t| + |p_star| ≤ 2 * |p_star| + 1 := by linarith
      calc |p t| * (Real.sinh Real.pi / Real.pi) * (1 + (n : ℝ) ^ 2)⁻¹ +
            |p_star| * (Real.sinh Real.pi / Real.pi) * (1 + (n : ℝ) ^ 2)⁻¹
          = (|p t| + |p_star|) *
              ((Real.sinh Real.pi / Real.pi) * (1 + (n : ℝ) ^ 2)⁻¹) := by ring
        _ ≤ (2 * |p_star| + 1) *
              ((Real.sinh Real.pi / Real.pi) * (1 + (n : ℝ) ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_right hp_sum
              (mul_nonneg sinh_pi_div_pi_pos.le (inv_nonneg.mpr (one_add_int_sq_pos n).le))
        _ = (2 * |p_star| + 1) * (Real.sinh Real.pi / Real.pi) * (1 + (n : ℝ) ^ 2)⁻¹ := by ring
    have hle : TauCeti.CircleSobolev.weight s n *
          ‖peakonFourierCoeff (p t) (q t) n - peakonFourierCoeff p_star q_star n‖ ≤
        M * TauCeti.CircleSobolev.weight (s - 2) n := by
      calc TauCeti.CircleSobolev.weight s n *
            ‖peakonFourierCoeff (p t) (q t) n - peakonFourierCoeff p_star q_star n‖
          ≤ TauCeti.CircleSobolev.weight s n *
              ((2 * |p_star| + 1) * (Real.sinh Real.pi / Real.pi) * (1 + (n : ℝ) ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left hdiff hw0
        _ = ((2 * |p_star| + 1) * (Real.sinh Real.pi / Real.pi)) *
              (TauCeti.CircleSobolev.weight s n * (1 + (n : ℝ) ^ 2)⁻¹) := by ring
        _ ≤ ((2 * |p_star| + 1) * (Real.sinh Real.pi / Real.pi)) *
              (2 * TauCeti.CircleSobolev.weight (s - 2) n) :=
            mul_le_mul_of_nonneg_left (weight_mul_inv_one_add_sq_le s n) (by positivity)
        _ = M * TauCeti.CircleSobolev.weight (s - 2) n := by dsimp [M]; ring
    calc (TauCeti.CircleSobolev.weight s n *
          ‖peakonFourierCoeff (p t) (q t) n - peakonFourierCoeff p_star q_star n‖) ^ 2
        ≤ (M * TauCeti.CircleSobolev.weight (s - 2) n) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hw0 (norm_nonneg _)) hle 2
      _ = M ^ 2 * TauCeti.CircleSobolev.weight (s - 2) n ^ 2 := by ring
      _ = M ^ 2 * TauCeti.CircleSobolev.weight (2 * (s - 2)) n := by rw [weight_sq]

/-- Joint continuity of `(c, q) ↦ circlePeakonSobolev s hs c q` from `ℝ × ℝ` into `H^s(𝕋)` for
`s < 3 / 2`. -/
theorem continuous_circlePeakonSobolev {s : ℝ} (hs : s < 3 / 2) :
    Continuous (fun cq : ℝ × ℝ ↦ circlePeakonSobolev s hs cq.1 cq.2) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    tendsto_circlePeakonSobolev hs continuousAt_fst continuousAt_snd

/-- Continuity of `t ↦ circlePeakonSobolev s hs (p t) (q t)` on a set `S` when `p` and `q` are
continuous on `S`. -/
theorem continuousOn_circlePeakonSobolev {s : ℝ} (hs : s < 3 / 2) {S : Set ℝ} {p q : ℝ → ℝ}
    (hp : ContinuousOn p S) (hq : ContinuousOn q S) :
    ContinuousOn (fun t ↦ circlePeakonSobolev s hs (p t) (q t)) S :=
  (continuous_circlePeakonSobolev hs).comp_continuousOn (hp.prodMk hq)

/-- If the amplitude `p t → 0`, then `circlePeakonSobolev s hs (p t) (q t) → 0` in `H^s(𝕋)` for
arbitrary positions `q : α → ℝ` (even without convergence of `q`). -/
theorem tendsto_circlePeakonSobolev_zero_of_tendsto_zero {α : Type*} {l : Filter α} {s : ℝ}
    (hs : s < 3 / 2) {p : α → ℝ} (q : α → ℝ) (hp : Tendsto p l (𝓝 0)) :
    Tendsto (fun t ↦ circlePeakonSobolev s hs (p t) (q t)) l (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : (fun t ↦ ‖circlePeakonSobolev s hs (p t) (q t) - 0‖) =
      fun t ↦ |p t| * ‖circlePeakonSobolev s hs 1 0‖ := by
    ext t
    rw [sub_zero, norm_circlePeakonSobolev]
  rw [hnorm]
  simpa using ((continuous_abs.tendsto 0).comp hp).mul_const ‖circlePeakonSobolev s hs 1 0‖

/-- Position-collision `H^s(𝕋)` limit: when `q₁ t → q₁_star` and `q₂ t → q₂_star` with
`(q₁_star : AddCircle (2 * π)) = (q₂_star : AddCircle (2 * π))`, `p₁ t + p₂ t → p_star`, and
`|p₁ t| + |p₂ t|` is eventually bounded (without requiring `p₁` and `p₂` to converge individually),
the two-peakon profile converges in `H^s(𝕋)` (`s < 3 / 2`) to
`circlePeakonSobolev s hs p_star q₁_star`. -/
theorem tendsto_twoPeakonSobolev_position_collision {α : Type*} {l : Filter α} {s : ℝ}
    (hs : s < 3 / 2) {p₁ p₂ q₁ q₂ : α → ℝ} {p_star q₁_star q₂_star : ℝ}
    (hp_sum : Tendsto (fun t ↦ p₁ t + p₂ t) l (𝓝 p_star))
    (hp_bdd : ∃ B : ℝ, ∀ᶠ t in l, |p₁ t| + |p₂ t| ≤ B)
    (hq₁ : Tendsto q₁ l (𝓝 q₁_star)) (hq₂ : Tendsto q₂ l (𝓝 q₂_star))
    (hq_eq : (q₁_star : AddCircle (2 * Real.pi)) = (q₂_star : AddCircle (2 * Real.pi))) :
    Tendsto (fun t ↦ circlePeakonSobolev s hs (p₁ t) (q₁ t) +
      circlePeakonSobolev s hs (p₂ t) (q₂ t)) l
      (𝓝 (circlePeakonSobolev s hs p_star q₁_star)) := by
  obtain ⟨B, hB⟩ := hp_bdd
  let B₀ : ℝ := max B 0 + |p_star|
  let M : ℝ := 2 * B₀ * (Real.sinh Real.pi / Real.pi)
  have hbound : Summable (fun n : ℤ ↦ M ^ 2 * TauCeti.CircleSobolev.weight (2 * (s - 2)) n) :=
    (TauCeti.CircleSobolev.summable_weight (r := 2 * (s - 2)) (by linarith)).mul_left (M ^ 2)
  refine TauCeti.CircleSobolev.tendsto_of_tendsto_coeff hbound (fun n ↦ ?_) ?_
  · simp only [TauCeti.CircleSobolev.coeff_add, Pi.add_apply, coeff_circlePeakonSobolev]
    obtain ⟨k, hk⟩ := (addCircle_coe_eq_coe_iff q₂_star q₁_star).1 hq_eq.symm
    have hq₂_k : q₂_star = q₁_star + 2 * Real.pi * k := by linarith
    have hexp_eq : Complex.exp (-Complex.I * (n : ℂ) * (q₂_star : ℂ)) =
        Complex.exp (-Complex.I * (n : ℂ) * (q₁_star : ℂ)) := by
      rw [hq₂_k]
      have hsplit : (-Complex.I * (n : ℂ) * ((q₁_star + 2 * Real.pi * k : ℝ) : ℂ)) =
          (-Complex.I * (n : ℂ) * (q₁_star : ℂ)) +
            ((-n * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    let κ : ℂ := ((Real.sinh Real.pi / Real.pi : ℝ) : ℂ) * ((1 + (n : ℝ) ^ 2 : ℝ) : ℂ)⁻¹
    let e₁ : α → ℂ := fun t ↦ Complex.exp (-Complex.I * (n : ℂ) * (q₁ t : ℂ))
    let e₂ : α → ℂ := fun t ↦ Complex.exp (-Complex.I * (n : ℂ) * (q₂ t : ℂ))
    let e_star : ℂ := Complex.exp (-Complex.I * (n : ℂ) * (q₁_star : ℂ))
    have he₁ : Tendsto e₁ l (𝓝 e_star) :=
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).tendsto q₁_star).comp hq₁
    have he₂ : Tendsto e₂ l (𝓝 e_star) := by
      dsimp only [e₂, e_star]
      rw [← hexp_eq]
      exact ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).tendsto q₂_star).comp hq₂
    have hdiff_e : Tendsto (fun t ↦ e₂ t - e₁ t) l (𝓝 0) := by
      simpa using he₂.sub he₁
    have hp₂_diff : Tendsto (fun t ↦ (p₂ t : ℂ) * (e₂ t - e₁ t)) l (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine squeeze_zero_norm' (a := fun t ↦ max B 0 * ‖e₂ t - e₁ t‖) ?_ ?_
      · filter_upwards [hB] with t ht
        rw [Real.norm_of_nonneg (by positivity)]
        have hp₂_le : |p₂ t| ≤ max B 0 := by linarith [abs_nonneg (p₁ t), le_max_left B 0]
        exact mul_le_mul_of_nonneg_right hp₂_le (norm_nonneg _)
      · simpa using (hdiff_e.norm.const_mul (max B 0))
    have hsum_term : Tendsto (fun t ↦ ((p₁ t + p₂ t : ℝ) : ℂ) * e₁ t +
        (p₂ t : ℂ) * (e₂ t - e₁ t)) l (𝓝 ((p_star : ℂ) * e_star)) := by
      have hmain : Tendsto (fun t ↦ ((p₁ t + p₂ t : ℝ) : ℂ) * e₁ t) l
          (𝓝 ((p_star : ℂ) * e_star)) :=
        ((Complex.continuous_ofReal.tendsto p_star).comp hp_sum).mul he₁
      simpa using hmain.add hp₂_diff
    have hconst_mul := hsum_term.const_mul κ
    have htarget : κ * ((p_star : ℂ) * e_star) = peakonFourierCoeff p_star q₁_star n := by
      dsimp [κ, e_star]
      rw [peakonFourierCoeff_def]
      push_cast
      ring
    rw [htarget] at hconst_mul
    refine hconst_mul.congr fun t ↦ ?_
    dsimp [κ, e₁, e₂]
    rw [peakonFourierCoeff_def, peakonFourierCoeff_def]
    push_cast
    ring
  · filter_upwards [hB] with t ht n
    rw [TauCeti.CircleSobolev.coeff_add, Pi.add_apply, coeff_circlePeakonSobolev,
      coeff_circlePeakonSobolev, coeff_circlePeakonSobolev]
    have hw0 : 0 ≤ TauCeti.CircleSobolev.weight s n := TauCeti.CircleSobolev.weight_nonneg s n
    have htri : ‖peakonFourierCoeff (p₁ t) (q₁ t) n + peakonFourierCoeff (p₂ t) (q₂ t) n -
          peakonFourierCoeff p_star q₁_star n‖ ≤
        B₀ * (Real.sinh Real.pi / Real.pi) * (1 + (n : ℝ) ^ 2)⁻¹ := by
      have h1 := norm_sub_le
        (peakonFourierCoeff (p₁ t) (q₁ t) n + peakonFourierCoeff (p₂ t) (q₂ t) n)
        (peakonFourierCoeff p_star q₁_star n)
      have h2 := norm_add_le
        (peakonFourierCoeff (p₁ t) (q₁ t) n) (peakonFourierCoeff (p₂ t) (q₂ t) n)
      have h3 : ‖peakonFourierCoeff (p₁ t) (q₁ t) n + peakonFourierCoeff (p₂ t) (q₂ t) n -
            peakonFourierCoeff p_star q₁_star n‖ ≤
          ‖peakonFourierCoeff (p₁ t) (q₁ t) n‖ + ‖peakonFourierCoeff (p₂ t) (q₂ t) n‖ +
            ‖peakonFourierCoeff p_star q₁_star n‖ := by linarith
      refine h3.trans ?_
      rw [norm_peakonFourierCoeff, norm_peakonFourierCoeff, norm_peakonFourierCoeff]
      have hB₀ : |p₁ t| + |p₂ t| + |p_star| ≤ B₀ := by
        dsimp [B₀]; linarith [le_max_left B 0]
      calc |p₁ t| * (Real.sinh Real.pi / Real.pi) * (1 + (n : ℝ) ^ 2)⁻¹ +
            |p₂ t| * (Real.sinh Real.pi / Real.pi) * (1 + (n : ℝ) ^ 2)⁻¹ +
            |p_star| * (Real.sinh Real.pi / Real.pi) * (1 + (n : ℝ) ^ 2)⁻¹
          = (|p₁ t| + |p₂ t| + |p_star|) *
              ((Real.sinh Real.pi / Real.pi) * (1 + (n : ℝ) ^ 2)⁻¹) := by ring
        _ ≤ B₀ * ((Real.sinh Real.pi / Real.pi) * (1 + (n : ℝ) ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_right hB₀
              (mul_nonneg sinh_pi_div_pi_pos.le (inv_nonneg.mpr (one_add_int_sq_pos n).le))
        _ = B₀ * (Real.sinh Real.pi / Real.pi) * (1 + (n : ℝ) ^ 2)⁻¹ := by ring
    have hle : TauCeti.CircleSobolev.weight s n *
          ‖peakonFourierCoeff (p₁ t) (q₁ t) n + peakonFourierCoeff (p₂ t) (q₂ t) n -
            peakonFourierCoeff p_star q₁_star n‖ ≤
        M * TauCeti.CircleSobolev.weight (s - 2) n := by
      calc TauCeti.CircleSobolev.weight s n *
            ‖peakonFourierCoeff (p₁ t) (q₁ t) n + peakonFourierCoeff (p₂ t) (q₂ t) n -
              peakonFourierCoeff p_star q₁_star n‖
          ≤ TauCeti.CircleSobolev.weight s n *
              (B₀ * (Real.sinh Real.pi / Real.pi) * (1 + (n : ℝ) ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left htri hw0
        _ = (B₀ * (Real.sinh Real.pi / Real.pi)) *
              (TauCeti.CircleSobolev.weight s n * (1 + (n : ℝ) ^ 2)⁻¹) := by ring
        _ ≤ (B₀ * (Real.sinh Real.pi / Real.pi)) *
              (2 * TauCeti.CircleSobolev.weight (s - 2) n) :=
            mul_le_mul_of_nonneg_left (weight_mul_inv_one_add_sq_le s n)
              (mul_nonneg (by dsimp [B₀]; positivity) sinh_pi_div_pi_pos.le)
        _ = M * TauCeti.CircleSobolev.weight (s - 2) n := by dsimp [M]; ring
    calc (TauCeti.CircleSobolev.weight s n *
          ‖peakonFourierCoeff (p₁ t) (q₁ t) n + peakonFourierCoeff (p₂ t) (q₂ t) n -
            peakonFourierCoeff p_star q₁_star n‖) ^ 2
        ≤ (M * TauCeti.CircleSobolev.weight (s - 2) n) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hw0 (norm_nonneg _)) hle 2
      _ = M ^ 2 * TauCeti.CircleSobolev.weight (s - 2) n ^ 2 := by ring
      _ = M ^ 2 * TauCeti.CircleSobolev.weight (2 * (s - 2)) n := by rw [weight_sq]

/-- Amplitude-vanishing `H^s(𝕋)` limit (`p₁ t → 0`): for arbitrary `q₁ : α → ℝ`, if `p₁ t → 0`,
`p₂ t → p_star`, and `q₂ t → q_star`, the two-peakon profile converges in `H^s(𝕋)` to
`circlePeakonSobolev s hs p_star q_star`. -/
theorem tendsto_twoPeakonSobolev_vanish_left {α : Type*} {l : Filter α} {s : ℝ}
    (hs : s < 3 / 2) {p₁ p₂ q₁ q₂ : α → ℝ} {p_star q_star : ℝ}
    (hp₁ : Tendsto p₁ l (𝓝 0)) (hp₂ : Tendsto p₂ l (𝓝 p_star))
    (hq₂ : Tendsto q₂ l (𝓝 q_star)) :
    Tendsto (fun t ↦ circlePeakonSobolev s hs (p₁ t) (q₁ t) +
      circlePeakonSobolev s hs (p₂ t) (q₂ t)) l
      (𝓝 (circlePeakonSobolev s hs p_star q_star)) := by
  simpa using (tendsto_circlePeakonSobolev_zero_of_tendsto_zero hs q₁ hp₁).add
    (tendsto_circlePeakonSobolev hs hp₂ hq₂)

/-- Amplitude-vanishing `H^s(𝕋)` limit (`p₂ t → 0`): for arbitrary `q₂ : α → ℝ`, if `p₁ t → p_star`,
`p₂ t → 0`, and `q₁ t → q_star`, the two-peakon profile converges in `H^s(𝕋)` to
`circlePeakonSobolev s hs p_star q_star`. -/
theorem tendsto_twoPeakonSobolev_vanish_right {α : Type*} {l : Filter α} {s : ℝ}
    (hs : s < 3 / 2) {p₁ p₂ q₁ q₂ : α → ℝ} {p_star q_star : ℝ}
    (hp₁ : Tendsto p₁ l (𝓝 p_star)) (hp₂ : Tendsto p₂ l (𝓝 0))
    (hq₁ : Tendsto q₁ l (𝓝 q_star)) :
    Tendsto (fun t ↦ circlePeakonSobolev s hs (p₁ t) (q₁ t) +
      circlePeakonSobolev s hs (p₂ t) (q₂ t)) l
      (𝓝 (circlePeakonSobolev s hs p_star q_star)) := by
  simpa using (tendsto_circlePeakonSobolev hs hp₁ hq₁).add
    (tendsto_circlePeakonSobolev_zero_of_tendsto_zero hs q₂ hp₂)

/-- Unified collision-time `H^s(𝕋)` limit lemma (`s < 3 / 2`) when `(p₁, p₂, q₁, q₂)` converge to
`(p₁_star, p₂_star, q₁_star, q₂_star)`: covers position collision modulo `2πℤ`
(`q₁_star ≡ q₂_star ≡ q_star` in `AddCircle (2 * π)` and `p_star = p₁_star + p₂_star`, including
`q₁_star = q₂_star = q_star`), single-momentum vanishing (`p₁_star = 0` or `p₂_star = 0`), and
simultaneous momentum vanishing (`p₁_star = p₂_star = p_star = 0` with arbitrary `q_star`). -/
theorem tendsto_twoPeakonSobolev_collision {α : Type*} {l : Filter α} {s : ℝ} (hs : s < 3 / 2)
    {p₁ p₂ q₁ q₂ : α → ℝ} {p₁_star p₂_star q₁_star q₂_star p_star q_star : ℝ}
    (hp₁ : Tendsto p₁ l (𝓝 p₁_star)) (hp₂ : Tendsto p₂ l (𝓝 p₂_star))
    (hq₁ : Tendsto q₁ l (𝓝 q₁_star)) (hq₂ : Tendsto q₂ l (𝓝 q₂_star))
    (hcoll :
      ((q₁_star : AddCircle (2 * Real.pi)) = (q_star : AddCircle (2 * Real.pi)) ∧
        (q₂_star : AddCircle (2 * Real.pi)) = (q_star : AddCircle (2 * Real.pi)) ∧
        p_star = p₁_star + p₂_star) ∨
      (p₁_star = 0 ∧ p_star = p₂_star ∧ q_star = q₂_star) ∨
      (p₂_star = 0 ∧ p_star = p₁_star ∧ q_star = q₁_star) ∨
      (p₁_star = 0 ∧ p₂_star = 0 ∧ p_star = 0)) :
    Tendsto (fun t ↦ circlePeakonSobolev s hs (p₁ t) (q₁ t) +
      circlePeakonSobolev s hs (p₂ t) (q₂ t)) l
      (𝓝 (circlePeakonSobolev s hs p_star q_star)) := by
  have hlim := (tendsto_circlePeakonSobolev hs hp₁ hq₁).add
    (tendsto_circlePeakonSobolev hs hp₂ hq₂)
  suffices htarget : circlePeakonSobolev s hs p₁_star q₁_star +
      circlePeakonSobolev s hs p₂_star q₂_star =
      circlePeakonSobolev s hs p_star q_star by
    rwa [htarget] at hlim
  rcases hcoll with ⟨hq1, hq2, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rw [circlePeakonSobolev_eq_of_addCircle_eq s hs p₁_star hq1,
      circlePeakonSobolev_eq_of_addCircle_eq s hs p₂_star hq2,
      ← circlePeakonSobolev_add_left]
  · simp
  · simp
  · simp

/-- Left-hand collision norm limit `lim_{t → T⁻} ‖u(t) - C‖_{H^s} = 0` for `s < 3 / 2`. -/
theorem tendsto_norm_sub_twoPeakonSobolev_collision_nhdsLT {s : ℝ} (hs : s < 3 / 2) {T : ℝ}
    {p₁ p₂ q₁ q₂ : ℝ → ℝ} {p₁_star p₂_star q₁_star q₂_star p_star q_star : ℝ}
    (hp₁ : Tendsto p₁ (𝓝[<] T) (𝓝 p₁_star)) (hp₂ : Tendsto p₂ (𝓝[<] T) (𝓝 p₂_star))
    (hq₁ : Tendsto q₁ (𝓝[<] T) (𝓝 q₁_star)) (hq₂ : Tendsto q₂ (𝓝[<] T) (𝓝 q₂_star))
    (hcoll :
      ((q₁_star : AddCircle (2 * Real.pi)) = (q_star : AddCircle (2 * Real.pi)) ∧
        (q₂_star : AddCircle (2 * Real.pi)) = (q_star : AddCircle (2 * Real.pi)) ∧
        p_star = p₁_star + p₂_star) ∨
      (p₁_star = 0 ∧ p_star = p₂_star ∧ q_star = q₂_star) ∨
      (p₂_star = 0 ∧ p_star = p₁_star ∧ q_star = q₁_star) ∨
      (p₁_star = 0 ∧ p₂_star = 0 ∧ p_star = 0)) :
    Tendsto (fun t ↦ ‖(circlePeakonSobolev s hs (p₁ t) (q₁ t) +
      circlePeakonSobolev s hs (p₂ t) (q₂ t)) -
      circlePeakonSobolev s hs p_star q_star‖) (𝓝[<] T) (𝓝 0) :=
  tendsto_iff_norm_sub_tendsto_zero.mp
    (tendsto_twoPeakonSobolev_collision hs hp₁ hp₂ hq₁ hq₂ hcoll)

/-! ### Distinctness of Two-Peakon and One-Peakon Profiles in `H^s(𝕋)` -/

/-- Exact equality criterion for two single-peakon profiles in `H^s(𝕋)` (`s < 3 / 2`). -/
theorem circlePeakonSobolev_eq_iff {s : ℝ} (hs : s < 3 / 2) {c₁ q₁ c₂ q₂ : ℝ} :
    circlePeakonSobolev s hs c₁ q₁ = circlePeakonSobolev s hs c₂ q₂ ↔
      c₁ = c₂ ∧ (c₁ = 0 ∨ (q₁ : AddCircle (2 * Real.pi)) = (q₂ : AddCircle (2 * Real.pi))) := by
  constructor
  · intro h
    have h0 := congrArg (fun a ↦ a.coeff 0) h
    simp only [coeff_circlePeakonSobolev, peakonFourierCoeff_def, Int.cast_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Complex.ofReal_one, inv_one,
      mul_one, mul_zero, zero_mul, Complex.exp_zero] at h0
    have hsinh_ne : (Real.sinh Real.pi / Real.pi : ℝ) ≠ 0 := sinh_pi_div_pi_pos.ne'
    have hc_real : c₁ * Real.sinh Real.pi / Real.pi = c₂ * Real.sinh Real.pi / Real.pi :=
      Complex.ofReal_injective h0
    have hc : c₁ = c₂ := by
      rw [mul_div_assoc, mul_div_assoc] at hc_real
      exact mul_right_cancel₀ hsinh_ne hc_real
    subst hc
    refine ⟨rfl, ?_⟩
    by_cases hc0 : c₁ = 0
    · exact Or.inl hc0
    · refine Or.inr ?_
      have h1 := congrArg (fun a ↦ a.coeff 1) h
      simp only [coeff_circlePeakonSobolev, peakonFourierCoeff_def, Int.cast_one, one_pow,
        mul_one] at h1
      have hpref_ne : (((c₁ * Real.sinh Real.pi / Real.pi : ℝ) : ℂ) *
          ((1 + (1 : ℝ) : ℝ) : ℂ)⁻¹) ≠ 0 := by
        refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_)
          (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by norm_num)))
        rw [mul_div_assoc]
        exact mul_ne_zero hc0 hsinh_ne
      have hexp := mul_left_cancel₀ hpref_ne h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
      have hI : Complex.I * ((-q₁ : ℝ) : ℂ) =
          Complex.I * ((-q₂ + 2 * Real.pi * k : ℝ) : ℂ) := by
        push_cast; linear_combination hk
      have hreal := Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hI)
      rw [addCircle_coe_eq_coe_iff]
      exact ⟨-k, by push_cast; linarith⟩
  · rintro ⟨rfl, rfl | hq⟩
    · simp
    · exact circlePeakonSobolev_eq_of_addCircle_eq s hs c₁ hq

/-- A superposition of two periodic peakons with nonzero amplitudes `p₁ ≠ 0`, `p₂ ≠ 0` at distinct
circle positions `q₂ - q₁ ∉ 2πℤ` can never equal a single periodic peakon (or the zero profile, when
`p_star = 0`) in `H^s(𝕋)` for `s < 3 / 2`. -/
theorem twoPeakonSobolev_ne_onePeakonSobolev {s : ℝ} (hs : s < 3 / 2)
    {p₁ p₂ q₁ q₂ p_star q_star : ℝ} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0)
    (hq : ∀ k : ℤ, q₂ - q₁ ≠ 2 * Real.pi * k) :
    circlePeakonSobolev s hs p₁ q₁ + circlePeakonSobolev s hs p₂ q₂ ≠
      circlePeakonSobolev s hs p_star q_star := by
  intro heq
  have hmode : ∀ n : ℤ,
      (p₁ : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (q₁ : ℂ)) +
        (p₂ : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (q₂ : ℂ)) =
        (p_star : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (q_star : ℂ)) := by
    intro n
    have hn := congrArg (fun a ↦ a.coeff n) heq
    rw [TauCeti.CircleSobolev.coeff_add, Pi.add_apply, coeff_circlePeakonSobolev,
      coeff_circlePeakonSobolev, coeff_circlePeakonSobolev, peakonFourierCoeff_def,
      peakonFourierCoeff_def, peakonFourierCoeff_def] at hn
    let κ : ℂ := ((Real.sinh Real.pi / Real.pi : ℝ) : ℂ) * ((1 + (n : ℝ) ^ 2 : ℝ) : ℂ)⁻¹
    have hκ : κ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr sinh_pi_div_pi_pos.ne')
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr (one_add_int_sq_pos n).ne'))
    refine mul_left_cancel₀ hκ ?_
    have hrew : ∀ c q : ℝ,
        κ * ((c : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (q : ℂ))) =
          ((c * Real.sinh Real.pi / Real.pi : ℝ) : ℂ) * ((1 + (n : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ *
            Complex.exp (-Complex.I * (n : ℂ) * (q : ℂ)) := fun c q ↦ by
      dsimp [κ]; push_cast; ring
    rw [mul_add, hrew, hrew, hrew]
    exact hn
  let z₁ : ℂ := Complex.exp (-Complex.I * ((q₁ - q_star : ℝ) : ℂ))
  let z₂ : ℂ := Complex.exp (-Complex.I * ((q₂ - q_star : ℝ) : ℂ))
  have eq0 : (p₁ : ℂ) + (p₂ : ℂ) = (p_star : ℂ) := by
    simpa using hmode 0
  have eq1 : (p₁ : ℂ) * z₁ + (p₂ : ℂ) * z₂ = (p_star : ℂ) := by
    have h1 := congrArg (· * Complex.exp (Complex.I * (q_star : ℂ))) (hmode 1)
    simp only [Int.cast_one, mul_one, add_mul, mul_assoc, ← Complex.exp_add] at h1
    have ha1 : -Complex.I * (q₁ : ℂ) + Complex.I * (q_star : ℂ) =
        -Complex.I * ((q₁ - q_star : ℝ) : ℂ) := by push_cast; ring
    have ha2 : -Complex.I * (q₂ : ℂ) + Complex.I * (q_star : ℂ) =
        -Complex.I * ((q₂ - q_star : ℝ) : ℂ) := by push_cast; ring
    have ha3 : -Complex.I * (q_star : ℂ) + Complex.I * (q_star : ℂ) = 0 := by ring
    rw [ha1, ha2, ha3, Complex.exp_zero, mul_one] at h1
    exact h1
  have eq2 : (p₁ : ℂ) * z₁ ^ 2 + (p₂ : ℂ) * z₂ ^ 2 = (p_star : ℂ) := by
    have h2 := congrArg (· * Complex.exp (2 * Complex.I * (q_star : ℂ))) (hmode 2)
    simp only [Int.cast_ofNat, add_mul, mul_assoc, ← Complex.exp_add] at h2
    have hb1 : Complex.exp (-Complex.I * (2 * (q₁ : ℂ)) + 2 * (Complex.I * (q_star : ℂ))) =
        z₁ ^ 2 := by
      dsimp [z₁]
      rw [sq, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hb2 : Complex.exp (-Complex.I * (2 * (q₂ : ℂ)) + 2 * (Complex.I * (q_star : ℂ))) =
        z₂ ^ 2 := by
      dsimp [z₂]
      rw [sq, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hb3 : -Complex.I * (2 * (q_star : ℂ)) + 2 * (Complex.I * (q_star : ℂ)) = 0 := by ring
    rw [hb1, hb2, hb3, Complex.exp_zero, mul_one] at h2
    exact h2
  have hz_ne : z₂ ≠ z₁ := by
    intro hz
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hz
    have hI : Complex.I * ((-(q₂ - q_star) : ℝ) : ℂ) =
        Complex.I * ((-(q₁ - q_star) + 2 * Real.pi * k : ℝ) : ℂ) := by
      push_cast at hk ⊢; linear_combination hk
    have hreal := Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hI)
    exact hq (-k) (by push_cast; linarith)
  have hlin1 : (p₁ : ℂ) * (z₁ - 1) + (p₂ : ℂ) * (z₂ - 1) = 0 := by
    calc (p₁ : ℂ) * (z₁ - 1) + (p₂ : ℂ) * (z₂ - 1)
        = ((p₁ : ℂ) * z₁ + (p₂ : ℂ) * z₂) - ((p₁ : ℂ) + (p₂ : ℂ)) := by ring
      _ = (p_star : ℂ) - (p_star : ℂ) := by rw [eq1, eq0]
      _ = 0 := sub_self _
  have hlin2 : (p₁ : ℂ) * (z₁ ^ 2 - 1) + (p₂ : ℂ) * (z₂ ^ 2 - 1) = 0 := by
    calc (p₁ : ℂ) * (z₁ ^ 2 - 1) + (p₂ : ℂ) * (z₂ ^ 2 - 1)
        = ((p₁ : ℂ) * z₁ ^ 2 + (p₂ : ℂ) * z₂ ^ 2) - ((p₁ : ℂ) + (p₂ : ℂ)) := by ring
      _ = (p_star : ℂ) - (p_star : ℂ) := by rw [eq2, eq0]
      _ = 0 := sub_self _
  have hfac : (p₂ : ℂ) * (z₂ - 1) * (z₂ - z₁) = 0 := by
    calc (p₂ : ℂ) * (z₂ - 1) * (z₂ - z₁)
        = ((p₁ : ℂ) * (z₁ ^ 2 - 1) + (p₂ : ℂ) * (z₂ ^ 2 - 1)) -
            (z₁ + 1) * ((p₁ : ℂ) * (z₁ - 1) + (p₂ : ℂ) * (z₂ - 1)) := by ring
      _ = 0 - (z₁ + 1) * 0 := by rw [hlin2, hlin1]
      _ = 0 := by ring
  have hz2_sub : z₂ - 1 = 0 := by
    have h1 := (mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hz_ne)
    exact (mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr hp₂)
  have hz1_sub : z₁ - 1 = 0 := by
    rw [hz2_sub, mul_zero, add_zero] at hlin1
    exact (mul_eq_zero.mp hlin1).resolve_left (Complex.ofReal_ne_zero.mpr hp₁)
  exact sub_ne_zero.mpr hz_ne (by linear_combination hz2_sub - hz1_sub)

/-- A superposition of two periodic peakons with nonzero amplitudes `p₁ ≠ 0`, `p₂ ≠ 0` at distinct
circle positions `q₂ - q₁ ∉ 2πℤ` is nonzero in `H^s(𝕋)` for `s < 3 / 2`. -/
theorem twoPeakonSobolev_ne_zero {s : ℝ} (hs : s < 3 / 2) {p₁ p₂ q₁ q₂ : ℝ}
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hq : ∀ k : ℤ, q₂ - q₁ ≠ 2 * Real.pi * k) :
    circlePeakonSobolev s hs p₁ q₁ + circlePeakonSobolev s hs p₂ q₂ ≠ 0 := by
  rw [← circlePeakonSobolev_zero_left s hs 0]
  exact twoPeakonSobolev_ne_onePeakonSobolev hs hp₁ hp₂ hq

end Papers.arxiv_2003_09250

end
