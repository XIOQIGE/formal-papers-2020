module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, "A uniform set with fewer
   than expected arithmetic progressions of length 4", arXiv:2004.07598 (v2),
   https://arxiv.org/abs/2004.07598, DOI: https://doi.org/10.1007/s10474-020-01072-z. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_07598.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Quadratic-Phase Fourier Bounds and Cyclic Interval Estimates on `ZMod N`

This module formalizes the quadratic-phase and cyclic-interval Fourier analysis on
$\mathbb{Z}_N = \mathbb{Z}/N\mathbb{Z}$ (`ZMod N`) from Section 2 of W. T. Gowers, *A uniform set
with fewer than expected arithmetic progressions of length 4* (`arXiv:2004.07598v2`):

1. **Multiplication-kernel cardinality on `ZMod N`**: exact count of solutions to $k z = 0$ via
   $\gcd(|k|, N)$.
2. **Quadratic-phase Fourier bounds via Weyl differencing**: the general bound
   $\|\widehat{Q}(r)\| \le \sqrt{\gcd(2|a|, N)}\,N^{-1/2}$ for $Q(x) = \omega^{a x^2 + b x + c}$
   on any `ZMod N` (`[NeZero N]`) and exact equality $\|\widehat{Q}(r)\| = N^{-1/2}$ whenever
   `IsUnit (2 * a)`.
3. **Cyclic interval Fourier $L^1$ bounds for all $N \ge 3$**:
   $\sum_{r \in \mathbb{Z}_N} \|\widehat{I}(r)\| \le |I|/N + \log N \le 2\log N$ for every cyclic
   interval $I \subseteq \mathbb{Z}_N$ and every modulus $N \ge 3$ (odd or even, prime or
   composite).
4. **Products of intervals and signed interval combinations with quadratic phases**: general $\gcd$
   bounds, the $2 N^{-1/2} \log N$ estimate under $N \ge 3$ and `IsUnit (2 * a)`, its odd-prime
   specialization, and the multi-interval signed combination bound.
5. **Sharpness counterexamples and positive witness**: counterexamples at $N = 2$ and composite
   $N = 100$ together with a nontrivial witness at $N = 3$.

## Main declarations

* `card_mul_eq_zero_int`, `card_mul_eq_zero`: multiplication-kernel cardinalities.
* `norm_dftCoeff_quadPhase_sq_le_int`, `norm_dftCoeff_quadPhase_le_int`,
  `norm_dftCoeff_quadPhase_le`, `norm_dftCoeff_quadPhase_eq_of_isUnit`: Weyl-differencing
  quadratic-phase Fourier bounds and exact unit-case identity.
* `sum_norm_setDftCoeff_cyclicInterval_le`, `sum_norm_setDftCoeff_isCyclicInterval_le`,
  `sum_norm_setDftCoeff_isCyclicInterval_le_two_log`: cyclic interval Fourier $L^1$ bounds.
* `norm_dftCoeff_interval_mul_quadPhase_le_int`,
  `norm_dftCoeff_interval_mul_quadPhase_le_general`,
  `lemma3_norm_dftCoeff_interval_mul_quadPhase_le`, `lemma3_odd_prime`,
  `norm_dftCoeff_signedIntervalSum_mul_quadPhase_le_int`: interval and signed-interval
  quadratic-phase Fourier estimates.
* `lemma3_counterexample_prime_two`, `lemma3_counterexample_composite_hundred`,
  `lemma3_witness_prime_three`: boundary counterexamples and positive witness.

## Source correspondence

* `quadraticexample.tex` (`arXiv:2004.07598v2`):
  - Section 2, Lemma 3 (lines 300–325), with multi-interval application on lines 327–331 and
    349–357: Weyl differencing (lines 304–313), geometric-sum interval $L^1$ bound (lines 320–324),
    and convolution product estimate (lines 315–325).

## Implementation notes

* In `arXiv:2004.07598v2`, Section 2, Lemma 3 (lines 300–325) states the bound
  $2 N^{-1/2} \log N$ for any quadratic polynomial $q(x) = a x^2 + b x + c$ with $a \ne 0$ in
  $\mathbb{Z}_N$, omitting the hypotheses $N \ge 3$ and that $2a$ be invertible in $\mathbb{Z}_N$
  (line 311 assumes $2az = 0 \implies z = 0$, requiring `IsUnit (2 * a)`, and line 324 uses
  $1 \le \log N$, requiring $N \ge 3$). Both hypotheses are necessary, as witnessed by
  `lemma3_counterexample_prime_two` ($N = 2$, $a = 1$) and
  `lemma3_counterexample_composite_hundred` ($N = 100$, $a = 50$). The amended statements
  `lemma3_norm_dftCoeff_interval_mul_quadPhase_le`, `lemma3_odd_prime`, and the general
  $\gcd$-dependent bound `norm_dftCoeff_interval_mul_quadPhase_le_int` cover all $N \ge 3$.
-/

public section

open scoped BigOperators Finset ZMod

namespace Papers.arxiv_2004_07598

open ZMod

/-! ### Multiplication-Kernel Cardinality on `ZMod N` -/

section KernelCard

/-- Exact cardinality of the multiplication kernel $\{z \in \mathbb{Z}_N : k z = 0\}$ for an
integer multiplier `k : ℤ` and nonzero modulus `N`. -/
theorem card_mul_eq_zero_int {N : ℕ} [NeZero N] (k : ℤ) :
    #(Finset.univ.filter fun z : ZMod N ↦ (k : ZMod N) * z = 0) = Nat.gcd k.natAbs N := by
  set d : ℕ := Nat.gcd k.natAbs N
  set N' : ℕ := N / d
  set m : ℕ := k.natAbs / d
  have hN_pos : 0 < N := NeZero.pos N
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right k.natAbs hN_pos
  have hd_dvd_N : d ∣ N := Nat.gcd_dvd_right k.natAbs N
  have hN_eq : d * N' = N := Nat.mul_div_cancel' hd_dvd_N
  have hk_eq : d * m = k.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_left k.natAbs N)
  have hN'_pos : 0 < N' := Nat.div_pos (Nat.le_of_dvd hN_pos hd_dvd_N) hd_pos
  have hcop : Nat.Coprime m N' := Nat.coprime_div_gcd_div_gcd hd_pos
  have hmem_iff (z : ZMod N) : (k : ZMod N) * z = 0 ↔ N' ∣ z.val := by
    have hcast : (k : ZMod N) * z = ((k * (z.val : ℤ) : ℤ) : ZMod N) := by
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast,
      Int.natAbs_mul, Int.natAbs_natCast]
    have h1 : N ∣ k.natAbs * z.val ↔ d * N' ∣ d * (m * z.val) := by
      rw [hN_eq, ← mul_assoc, hk_eq]
    rw [h1, mul_dvd_mul_iff_left hd_pos.ne']
    exact ⟨fun h ↦ hcop.symm.dvd_of_dvd_mul_left h, fun h ↦ dvd_mul_of_dvd_right h m⟩
  have hfilt : (Finset.univ.filter fun z : ZMod N ↦ (k : ZMod N) * z = 0) =
      (Finset.range d).image (fun j : ℕ ↦ ((j * N' : ℕ) : ZMod N)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    rw [hmem_iff]
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨j, hj, hzj⟩ ↦ ?_⟩
    · have hlt : j * N' < d * N' := by rw [hN_eq, mul_comm, ← hj]; exact ZMod.val_lt z
      exact ⟨j, Nat.lt_of_mul_lt_mul_right hlt, by rw [mul_comm, ← hj, ZMod.natCast_zmod_val]⟩
    · have hjN : j * N' < N := hN_eq ▸ Nat.mul_lt_mul_of_pos_right hj hN'_pos
      rw [← hzj, ZMod.val_natCast_of_lt hjN]
      exact dvd_mul_left N' j
  rw [hfilt, Finset.card_image_of_injOn, Finset.card_range]
  intro j₁ hj₁ j₂ hj₂ heq
  dsimp only at heq
  have hj₁_lt : j₁ * N' < N := hN_eq ▸ Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hj₁) hN'_pos
  have hj₂_lt : j₂ * N' < N := hN_eq ▸ Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hj₂) hN'_pos
  have hval : j₁ * N' = j₂ * N' := by
    rw [← ZMod.val_natCast_of_lt hj₁_lt, heq, ZMod.val_natCast_of_lt hj₂_lt]
  exact Nat.eq_of_mul_eq_mul_right hN'_pos hval

/-- Exact cardinality of the multiplication kernel $\{z \in \mathbb{Z}_N : c z = 0\}$ for any
element `c : ZMod N` and nonzero modulus `N`. -/
theorem card_mul_eq_zero {N : ℕ} [NeZero N] (c : ZMod N) :
    #(Finset.univ.filter fun z : ZMod N ↦ c * z = 0) = Nat.gcd c.val N := by
  have h := card_mul_eq_zero_int (N := N) (c.val : ℤ)
  rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.natAbs_natCast] at h
  exact h

end KernelCard

/-! ### Quadratic-Phase Fourier Bounds via Weyl Differencing -/

section QuadPhase

private lemma inv_sqrt_eq_rpow {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x)⁻¹ = x ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_neg hx]

private lemma norm_dftCoeff_quadPhase_sq_eq {N : ℕ} [NeZero N] (a b c r : ZMod N) :
    ((‖dftCoeff (fun x : ZMod N ↦ stdAddChar (a * x ^ 2 + b * x + c)) r‖ ^ 2 : ℝ) : ℂ) =
      (N : ℂ)⁻¹ * ∑ z ∈ Finset.univ.filter (fun z : ZMod N ↦ 2 * a * z = 0),
        stdAddChar (a * z ^ 2 + (b - r) * z) := by
  set S : ℂ := dftCoeff (fun x : ZMod N ↦ stdAddChar (a * x ^ 2 + b * x + c)) r
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hS : S = (N : ℂ)⁻¹ * ∑ x : ZMod N, stdAddChar (a * x ^ 2 + (b - r) * x + c) := by
    dsimp only [S]
    rw [dftCoeff_apply, Fintype.expect_eq_sum_div_card, ZMod.card, div_eq_inv_mul]
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ by rw [← AddChar.map_add_eq_mul]; congr 1; ring
  have hconj : starRingEnd ℂ S =
      (N : ℂ)⁻¹ * ∑ y : ZMod N, stdAddChar (-(a * y ^ 2 + (b - r) * y + c)) := by
    rw [hS, map_mul, map_inv₀, map_natCast, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun y _ ↦ (AddChar.map_neg_eq_conj _ _).symm
  have hsq : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * starRingEnd ℂ S := by
    rw [Complex.mul_conj', Complex.ofReal_pow]
  rw [hsq, hconj, hS]
  have hprod :
      ((N : ℂ)⁻¹ * ∑ x : ZMod N, stdAddChar (a * x ^ 2 + (b - r) * x + c)) *
          ((N : ℂ)⁻¹ * ∑ y : ZMod N, stdAddChar (-(a * y ^ 2 + (b - r) * y + c))) =
        (N : ℂ)⁻¹ * (N : ℂ)⁻¹ *
          ∑ y : ZMod N, ∑ x : ZMod N,
            stdAddChar ((a * x ^ 2 + (b - r) * x + c) + -(a * y ^ 2 + (b - r) * y + c)) := by
    rw [mul_mul_mul_comm, Finset.sum_mul_sum, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦
      (AddChar.map_add_eq_mul _ _ _).symm
  rw [hprod]
  have hinner (y : ZMod N) :
      (∑ x : ZMod N,
          stdAddChar ((a * x ^ 2 + (b - r) * x + c) + -(a * y ^ 2 + (b - r) * y + c))) =
        ∑ z : ZMod N, stdAddChar (a * z ^ 2 + (b - r) * z) * stdAddChar ((2 * a * z) * y) := by
    refine (Fintype.sum_equiv (Equiv.addLeft y) _ _ fun z ↦ ?_).symm
    change stdAddChar (a * z ^ 2 + (b - r) * z) * stdAddChar ((2 * a * z) * y) =
      stdAddChar ((a * (y + z) ^ 2 + (b - r) * (y + z) + c) + -(a * y ^ 2 + (b - r) * y + c))
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have hsum_char (k : ZMod N) :
      (∑ x : ZMod N, (ZMod.stdAddChar (k * x) : ℂ)) = if k = 0 then (N : ℂ) else 0 := by
    simp_rw [mul_comm k]
    have h := AddChar.sum_mulShift k (ZMod.isPrimitive_stdAddChar N)
    rw [ZMod.card] at h
    exact h.trans (by split_ifs <;> simp)
  simp_rw [← Finset.mul_sum, hsum_char, mul_ite, mul_zero, ← Finset.sum_filter,
    ← Finset.sum_mul]
  field_simp [hN_ne]

/-- Squared Fourier-coefficient upper bound for a quadratic phase
$Q(x) = \omega^{a x^2 + b x + c}$ on `ZMod N` (`[NeZero N]`) with integer leading coefficient
`a : ℤ`. -/
theorem norm_dftCoeff_quadPhase_sq_le_int {N : ℕ} [NeZero N] (a : ℤ) (b c r : ZMod N) :
    ‖dftCoeff (fun x : ZMod N ↦ stdAddChar ((a : ZMod N) * x ^ 2 + b * x + c)) r‖ ^ 2 ≤
      (Nat.gcd (2 * a.natAbs) N : ℝ) / (N : ℝ) := by
  have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) (norm_dftCoeff_quadPhase_sq_eq (a : ZMod N) b c r)
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_inv,
    Complex.norm_natCast] at hnorm
  set s : Finset (ZMod N) := Finset.univ.filter (fun z : ZMod N ↦ 2 * (a : ZMod N) * z = 0)
  have hsum_le : ‖∑ z ∈ s, stdAddChar ((a : ZMod N) * z ^ 2 + (b - r) * z)‖ ≤ (#s : ℝ) :=
    (norm_sum_le _ _).trans_eq <| by
      rw [Finset.sum_congr rfl fun _ _ ↦ by rw [ZMod.stdAddChar_apply, Circle.norm_coe],
        Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : #s = Nat.gcd (2 * a.natAbs) N := by
    have hfilt : s = Finset.univ.filter fun z : ZMod N ↦ ((2 * a : ℤ) : ZMod N) * z = 0 :=
      Finset.filter_congr fun z _ ↦ by rw [Int.cast_mul, Int.cast_ofNat]
    rw [hfilt, card_mul_eq_zero_int, Int.natAbs_mul]; rfl
  rw [hcard] at hsum_le
  rw [hnorm, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg N))

/-- Fourier-coefficient upper bound for a quadratic phase $Q(x) = \omega^{a x^2 + b x + c}$ on
`ZMod N` (`[NeZero N]`) with integer leading coefficient `a : ℤ`. -/
theorem norm_dftCoeff_quadPhase_le_int {N : ℕ} [NeZero N] (a : ℤ) (b c r : ZMod N) :
    ‖dftCoeff (fun x : ZMod N ↦ stdAddChar ((a : ZMod N) * x ^ 2 + b * x + c)) r‖ ≤
      Real.sqrt (Nat.gcd (2 * a.natAbs) N) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  calc
    ‖dftCoeff (fun x : ZMod N ↦ stdAddChar ((a : ZMod N) * x ^ 2 + b * x + c)) r‖
      = Real.sqrt (‖dftCoeff (fun x : ZMod N ↦
          stdAddChar ((a : ZMod N) * x ^ 2 + b * x + c)) r‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((Nat.gcd (2 * a.natAbs) N : ℝ) / (N : ℝ)) :=
          Real.sqrt_le_sqrt (norm_dftCoeff_quadPhase_sq_le_int (N := N) a b c r)
    _ = Real.sqrt (Nat.gcd (2 * a.natAbs) N) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.sqrt_div (Nat.cast_nonneg _), div_eq_mul_inv,
            inv_sqrt_eq_rpow (Nat.cast_nonneg N)]

/-- Fourier-coefficient upper bound for a quadratic phase $Q(x) = \omega^{a x^2 + b x + c}$ on
`ZMod N` (`[NeZero N]`) with arbitrary leading coefficient `a : ZMod N`. -/
theorem norm_dftCoeff_quadPhase_le {N : ℕ} [NeZero N] (a b c r : ZMod N) :
    ‖dftCoeff (fun x : ZMod N ↦ stdAddChar (a * x ^ 2 + b * x + c)) r‖ ≤
      Real.sqrt (Nat.gcd (2 * a.val) N) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have h := norm_dftCoeff_quadPhase_le_int (N := N) (a.val : ℤ) b c r
  rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.natAbs_natCast] at h
  exact h

/-- Exact Fourier-coefficient modulus $\|\widehat{Q}(r)\| = N^{-1/2}$ for a quadratic phase
$Q(x) = \omega^{a x^2 + b x + c}$ on `ZMod N` (`[NeZero N]`) whenever `2 * a` is a unit. -/
theorem norm_dftCoeff_quadPhase_eq_of_isUnit {N : ℕ} [NeZero N] {a : ZMod N}
    (ha : IsUnit (2 * a)) (b c r : ZMod N) :
    ‖dftCoeff (fun x : ZMod N ↦ stdAddChar (a * x ^ 2 + b * x + c)) r‖ =
      (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have heq := norm_dftCoeff_quadPhase_sq_eq a b c r
  have hfilt : (Finset.univ.filter fun z : ZMod N ↦ 2 * a * z = 0) = {0} := by
    ext z; simp [ha.mul_right_eq_zero]
  rw [hfilt, Finset.sum_singleton] at heq
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    AddChar.map_zero_eq_one, mul_one] at heq
  have hsq : ‖dftCoeff (fun x : ZMod N ↦ stdAddChar (a * x ^ 2 + b * x + c)) r‖ ^ 2 =
      (N : ℝ)⁻¹ :=
    Complex.ofReal_injective (by simpa [Complex.ofReal_inv] using heq)
  calc
    ‖dftCoeff (fun x : ZMod N ↦ stdAddChar (a * x ^ 2 + b * x + c)) r‖
      = Real.sqrt (‖dftCoeff (fun x : ZMod N ↦ stdAddChar (a * x ^ 2 + b * x + c)) r‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
    _ = (Real.sqrt (N : ℝ))⁻¹ := by rw [hsq, Real.sqrt_inv]
    _ = (N : ℝ) ^ (-(1 / 2 : ℝ)) := inv_sqrt_eq_rpow (Nat.cast_nonneg N)

end QuadPhase

/-! ### Cyclic Interval Fourier $L^1$ Bounds for $N \ge 3$ -/

section IntervalFourierL1

private lemma inv_le_log_add_half_sub_log_sub_half {a : ℕ} (ha : 1 ≤ a) :
    (a : ℝ)⁻¹ ≤ Real.log (2 * (a : ℝ) + 1) - Real.log (2 * (a : ℝ) - 1) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt g (2 * t ^ 2 / (1 - t ^ 2)) t := fun t ⟨ht0, ht1⟩ ↦ by
    have h1p : 1 + t ≠ 0 := by linarith
    have h1m : 1 - t ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
      simpa using (((hasDerivAt_id t).const_add 1).log h1p)
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - t)) t := by
      simpa [neg_div] using (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1m)
    have hd3 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
    have hprod : 1 - t ^ 2 ≠ 0 := by nlinarith
    field_simp [h1p, h1m, hprod]; ring
  have hg_mono : MonotoneOn g (Set.Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (Set.Ioo_subset_Icc_self
        (by rwa [interior_Icc] at ht))).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rcases Set.Ioo_subset_Icc_self (by rwa [interior_Icc] at ht) with ⟨ht0, ht1⟩
        rw [(hg_deriv t ⟨ht0, ht1⟩).deriv]
        exact div_nonneg (by positivity) (by nlinarith)
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
  set t : ℝ := (2 * (a : ℝ))⁻¹
  have ht_mem : t ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨by positivity, by dsimp [t]; rw [inv_eq_one_div]; gcongr; linarith⟩
  have hg0 : g 0 ≤ g t := hg_mono ⟨le_rfl, by norm_num⟩ ht_mem ht_mem.1
  have hg0_val : g 0 = 0 := by simp [g]
  have hgt_eq : g t = Real.log (2 * (a : ℝ) + 1) - Real.log (2 * (a : ℝ) - 1) - (a : ℝ)⁻¹ := by
    dsimp [g, t]
    have h2a_pos : (0 : ℝ) < 2 * a := by positivity
    rw [show 1 + (2 * (a : ℝ))⁻¹ = (2 * (a : ℝ) + 1) / (2 * (a : ℝ)) by field_simp,
      show 1 - (2 * (a : ℝ))⁻¹ = (2 * (a : ℝ) - 1) / (2 * (a : ℝ)) by field_simp,
      Real.log_div (by linarith) h2a_pos.ne', Real.log_div (by linarith) h2a_pos.ne']
    field_simp [ha_pos.ne']; ring
  linarith

private lemma sum_Icc_inv_sin_half_le {N K : ℕ} (h2K : 2 * K ≤ N) :
    2 * ∑ m ∈ Finset.Icc 1 K, (Real.sin (Real.pi * m / N))⁻¹ ≤
      (N : ℝ) * Real.log (2 * (K : ℝ) + 1) := by
  have htele (n : ℕ) :
      ∑ m ∈ Finset.Icc 1 n, (Real.log (2 * (m : ℝ) + 1) - Real.log (2 * (m : ℝ) - 1)) =
        Real.log (2 * (n : ℝ) + 1) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih, Nat.cast_add, Nat.cast_one]; ring_nf
  have hlog : ∑ m ∈ Finset.Icc 1 K, (m : ℝ)⁻¹ ≤ Real.log (2 * (K : ℝ) + 1) :=
    (Finset.sum_le_sum fun m hm ↦
      inv_le_log_add_half_sub_log_sub_half (Finset.mem_Icc.mp hm).1).trans_eq (htele K)
  have hjord : ∑ m ∈ Finset.Icc 1 K, (Real.sin (Real.pi * m / N))⁻¹ ≤
      ∑ m ∈ Finset.Icc 1 K, (N : ℝ) / (2 * m) := Finset.sum_le_sum fun m hm ↦ by
    simp only [Finset.mem_Icc] at hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm.1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have h2mN : 2 * (m : ℝ) ≤ N := by exact_mod_cast (by omega : 2 * m ≤ N)
    have hx2 : Real.pi * m / N ≤ Real.pi / 2 :=
      (div_le_div_iff₀ hN_pos two_pos).mpr (by nlinarith [Real.pi_pos])
    have hs : 2 * (m : ℝ) / N ≤ Real.sin (Real.pi * m / N) := by
      linarith [Real.mul_le_sin (by positivity) hx2,
        show 2 / Real.pi * (Real.pi * m / N) = 2 * (m : ℝ) / N by field_simp [Real.pi_ne_zero]]
    simpa only [inv_div] using inv_anti₀ (by positivity) hs
  calc
    2 * ∑ m ∈ Finset.Icc 1 K, (Real.sin (Real.pi * m / N))⁻¹
      ≤ 2 * ∑ m ∈ Finset.Icc 1 K, (N : ℝ) / (2 * m) := by linarith
    _ = (N : ℝ) * ∑ m ∈ Finset.Icc 1 K, (m : ℝ)⁻¹ := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (N : ℝ) * Real.log (2 * (K : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg N)

private lemma sum_Icc_inv_sin_symm {N K : ℕ} (hKN : K < N) :
    ∑ m ∈ Finset.Icc (N - K) (N - 1), (Real.sin (Real.pi * m / N))⁻¹ =
      ∑ m ∈ Finset.Icc 1 K, (Real.sin (Real.pi * m / N))⁻¹ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  refine Finset.sum_nbij (N - ·)
    (fun m hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega)
    (fun m₁ h₁ m₂ h₂ h ↦ by simp only [Finset.mem_coe, Finset.mem_Icc] at h₁ h₂; dsimp at h; omega)
    (fun b hb ↦ ⟨N - b, by simp only [Finset.mem_coe, Finset.mem_Icc] at hb ⊢; omega, by
      simp only [Finset.mem_coe, Finset.mem_Icc] at hb; dsimp; omega⟩)
    fun m hm ↦ ?_
  simp only [Finset.mem_Icc] at hm
  rw [show Real.pi * ((N - m : ℕ) : ℝ) / N = Real.pi - Real.pi * m / N by
    rw [Nat.cast_sub (by omega)]; field_simp [hN_pos.ne'], Real.sin_pi_sub]

private lemma sum_Icc_inv_sin_le_mul_log {N : ℕ} (hN : 3 ≤ N) :
    ∑ m ∈ Finset.Icc 1 (N - 1), (Real.sin (Real.pi * m / N))⁻¹ ≤ (N : ℝ) * Real.log N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  set k : ℕ := N / 2
  by_cases hodd : N % 2 = 1
  · have hsp : Finset.Icc 1 (N - 1) = Finset.Icc 1 k ∪ Finset.Icc (N - k) (N - 1) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (N - k) (N - 1)) :=
      Finset.disjoint_left.mpr fun m h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
    have hlog_eq : 2 * (k : ℝ) + 1 = (N : ℝ) := by exact_mod_cast (show 2 * k + 1 = N by omega)
    have hhalf := sum_Icc_inv_sin_half_le (N := N) (K := k) (by omega)
    rw [hlog_eq] at hhalf
    rw [hsp, Finset.sum_union hdisj, sum_Icc_inv_sin_symm (by omega)]
    linarith
  · have hsp : Finset.Icc 1 (N - 1) =
        (Finset.Icc 1 (k - 1) ∪ {k}) ∪ Finset.Icc (N - (k - 1)) (N - 1) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    have hdisj1 : Disjoint (Finset.Icc 1 (k - 1)) ({k} : Finset ℕ) :=
      Finset.disjoint_left.mpr fun m h1 h2 ↦ by
        simp only [Finset.mem_Icc, Finset.mem_singleton] at h1 h2; omega
    have hdisj2 : Disjoint (Finset.Icc 1 (k - 1) ∪ {k}) (Finset.Icc (N - (k - 1)) (N - 1)) :=
      Finset.disjoint_left.mpr fun m h1 h2 ↦ by
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at h1 h2; omega
    have hmid : (Real.sin (Real.pi * (k : ℝ) / (N : ℝ)))⁻¹ = 1 := by
      have hN_cast : (N : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (show N = 2 * k by omega)
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [show Real.pi * (k : ℝ) / (N : ℝ) = Real.pi / 2 by rw [hN_cast]; field_simp [hk_ne],
        Real.sin_pi_div_two, inv_one]
    have hlog_eq : 2 * ((k - 1 : ℕ) : ℝ) + 1 = (N : ℝ) - 1 := by
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]
      rw [← hcast]
      exact_mod_cast (show 2 * (k - 1) + 1 = N - 1 by omega)
    have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have h3 : (3 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
      linarith
    have hlog_le := Real.log_le_sub_one_of_pos (div_pos hNm1_pos hN_pos)
    rw [Real.log_div hNm1_pos.ne' hN_pos.ne',
      show ((N : ℝ) - 1) / (N : ℝ) - 1 = -(1 / (N : ℝ)) by field_simp [hN_pos.ne']; ring]
      at hlog_le
    have hmul := mul_le_mul_of_nonneg_left hlog_le hN_pos.le
    rw [show (N : ℝ) * -(1 / (N : ℝ)) = -1 by field_simp [hN_pos.ne']] at hmul
    have hhalf := sum_Icc_inv_sin_half_le (N := N) (K := k - 1) (by omega)
    rw [hlog_eq] at hhalf
    rw [hsp, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton, hmid,
      sum_Icc_inv_sin_symm (by omega)]
    linarith

private lemma norm_sum_range_stdAddChar_neg_le_inv_sin {N : ℕ} [NeZero N] {r : ZMod N}
    (hr : r ≠ 0) (t : ℕ) :
    ‖∑ j ∈ Finset.range t, stdAddChar (-(r * (j : ZMod N)))‖ ≤
      (Real.sin (Real.pi * r.val / N))⁻¹ := by
  have hr_pos : 0 < r.val := Nat.pos_of_ne_zero fun h0 ↦ hr ((ZMod.val_eq_zero r).mp h0)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hrv_pos : (0 : ℝ) < r.val := Nat.cast_pos.mpr hr_pos
  have hrv_lt : (r.val : ℝ) < N := Nat.cast_lt.mpr (ZMod.val_lt r)
  have hsin_pos : 0 < Real.sin (Real.pi * r.val / N) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ hN_pos).mpr (by nlinarith [Real.pi_pos]))
  have hconj :
      ‖∑ j ∈ Finset.range t, stdAddChar (-(r * (j : ZMod N)))‖ =
        ‖∑ j ∈ Finset.range t, (stdAddChar r) ^ j‖ := by
    have hsum :
        (∑ j ∈ Finset.range t, stdAddChar (-(r * (j : ZMod N)))) =
          starRingEnd ℂ (∑ j ∈ Finset.range t, (stdAddChar r) ^ j) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm, ← AddChar.map_neg_eq_conj]
    rw [hsum, RCLike.norm_conj]
  have hne : stdAddChar r ≠ 1 := fun h1 ↦ by
    rw [← (stdAddChar (N := N)).map_zero_eq_one] at h1
    exact hr (ZMod.injective_stdAddChar h1)
  have hdenom : ‖stdAddChar r - 1‖ = 2 * Real.sin (Real.pi * r.val / N) := by
    have hexp : stdAddChar r =
        Complex.exp (Complex.I * ((2 * (Real.pi * r.val / N) : ℝ) : ℂ)) := by
      have hr_eq : r = ((r.val : ℤ) : ZMod N) := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      conv_lhs => rw [hr_eq, ZMod.stdAddChar_coe]
      congr 1; push_cast; ring
    rw [hexp, Complex.norm_exp_I_mul_ofReal_sub_one,
      show 2 * (Real.pi * ↑r.val / ↑N) / 2 = Real.pi * ↑r.val / ↑N by ring,
      Real.norm_of_nonneg (mul_pos zero_lt_two hsin_pos).le]
  have hnorm1 : ‖(stdAddChar r : ℂ)‖ = 1 := by rw [ZMod.stdAddChar_apply, Circle.norm_coe]
  rw [hconj, geom_sum_eq hne, norm_div, hdenom]
  have hnum : ‖(stdAddChar r) ^ t - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by rw [norm_pow, hnorm1, one_pow, norm_one]; norm_num)
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq
    (by field_simp [hsin_pos.ne'])

private lemma norm_setDftCoeff_cyclicInterval_le_of_ne_zero {N : ℕ} [NeZero N] (a : ZMod N)
    {t : ℕ} (ht : t ≤ N) {r : ZMod N} (hr : r ≠ 0) :
    ‖setDftCoeff (cyclicInterval a t) r‖ ≤ (N : ℝ)⁻¹ * (Real.sin (Real.pi * r.val / N))⁻¹ := by
  rw [setDftCoeff_eq_dftCoeff, dftCoeff_apply, Fintype.expect_eq_sum_div_card, ZMod.card,
    div_eq_inv_mul]
  have hsum_ind :
      (∑ x : ZMod N, ((cyclicInterval a t : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) x *
          stdAddChar (-(r * x))) =
        ∑ x ∈ cyclicInterval a t, stdAddChar (-(r * x)) := by
    rw [← Finset.sum_subset (Finset.subset_univ (cyclicInterval a t))]
    · exact Finset.sum_congr rfl fun x hx ↦ by
        rw [Set.indicator_of_mem (Finset.mem_coe.mpr hx), Pi.one_apply, one_mul]
    · exact fun x _ hx ↦ by rw [Set.indicator_of_notMem (Finset.mem_coe.not.mpr hx), zero_mul]
  have hsum_img :
      (∑ x ∈ cyclicInterval a t, stdAddChar (-(r * x))) =
        stdAddChar (-(r * a)) * ∑ j ∈ Finset.range t, stdAddChar (-(r * (j : ZMod N))) := by
    rw [cyclicInterval_def, Finset.sum_image]
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← AddChar.map_add_eq_mul]; congr 1; ring
    · intro j₁ hj₁ j₂ hj₂ heq
      have hcast : (j₁ : ZMod N) = (j₂ : ZMod N) := add_left_cancel heq
      rw [← ZMod.val_natCast_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj₁) ht), hcast,
        ZMod.val_natCast_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj₂) ht)]
  rw [hsum_ind, hsum_img, norm_mul, norm_mul, norm_inv, Complex.norm_natCast,
    show ‖(stdAddChar (-(r * a)) : ℂ)‖ = 1 by rw [ZMod.stdAddChar_apply, Circle.norm_coe], one_mul]
  exact mul_le_mul_of_nonneg_left (norm_sum_range_stdAddChar_neg_le_inv_sin hr t)
    (inv_nonneg.mpr (Nat.cast_nonneg N))

/-- Fourier $L^1$ upper bound for any cyclic interval `I` satisfying `IsCyclicInterval I` in
`ZMod N` ($N \ge 3$): $\sum_{r \in \mathbb{Z}_N} \|\widehat{I}(r)\| \le |I|/N + \log N$. -/
theorem sum_norm_setDftCoeff_isCyclicInterval_le {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {I : Finset (ZMod N)} (hI : IsCyclicInterval I) :
    ∑ r : ZMod N, ‖setDftCoeff I r‖ ≤ (#I : ℝ) / (N : ℝ) + Real.log N := by
  rcases isCyclicInterval_iff.mp hI with ⟨a, t, ht, rfl⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod N))]
  have h0 : ‖setDftCoeff (cyclicInterval a t) 0‖ = (#(cyclicInterval a t) : ℝ) / (N : ℝ) := by
    rw [setDftCoeff_zero, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have hsum_le :
      ∑ r ∈ Finset.univ.erase (0 : ZMod N), ‖setDftCoeff (cyclicInterval a t) r‖ ≤
        (N : ℝ)⁻¹ * ∑ r ∈ Finset.univ.erase (0 : ZMod N), (Real.sin (Real.pi * r.val / N))⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r hr ↦
      norm_setDftCoeff_cyclicInterval_le_of_ne_zero a ht (Finset.ne_of_mem_erase hr)
  have hbij :
      ∑ r ∈ Finset.univ.erase (0 : ZMod N), (Real.sin (Real.pi * r.val / N))⁻¹ =
        ∑ m ∈ Finset.Icc 1 (N - 1), (Real.sin (Real.pi * m / N))⁻¹ := by
    refine Finset.sum_nbij ZMod.val
      (fun r hr ↦ by
        have hpos : 0 < r.val :=
          Nat.pos_of_ne_zero fun h ↦ Finset.ne_of_mem_erase hr ((ZMod.val_eq_zero r).mp h)
        have hlt : r.val < N := ZMod.val_lt r
        simp only [Finset.mem_Icc]; omega)
      (fun _ _ _ _ h ↦ ZMod.val_injective N h)
      (fun m hm ↦ by
        simp only [Finset.mem_coe, Finset.mem_Icc] at hm
        refine ⟨(m : ZMod N), Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩),
          ZMod.val_natCast_of_lt (by omega)⟩
        intro hzero
        have hval0 : ((m : ZMod N)).val = 0 := by rw [hzero, ZMod.val_zero]
        rw [ZMod.val_natCast_of_lt (by omega)] at hval0; omega)
      (fun _ _ ↦ rfl)
  have hrest :
      ∑ r ∈ Finset.univ.erase (0 : ZMod N), ‖setDftCoeff (cyclicInterval a t) r‖ ≤ Real.log N :=
    calc
      ∑ r ∈ Finset.univ.erase (0 : ZMod N), ‖setDftCoeff (cyclicInterval a t) r‖
        ≤ (N : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 (N - 1), (Real.sin (Real.pi * m / N))⁻¹ := by
          rwa [← hbij]
      _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * Real.log N) :=
          mul_le_mul_of_nonneg_left (sum_Icc_inv_sin_le_mul_log hN) (inv_nonneg.mpr hN_pos.le)
      _ = Real.log N := by field_simp [hN_pos.ne']
  linarith

/-- Fourier $L^1$ upper bound for `cyclicInterval a t` in `ZMod N` ($N \ge 3$):
$\sum_{r \in \mathbb{Z}_N} \|\widehat{I}(r)\| \le |I|/N + \log N$. -/
theorem sum_norm_setDftCoeff_cyclicInterval_le {N : ℕ} [NeZero N] (hN : 3 ≤ N) (a : ZMod N)
    (t : ℕ) :
    ∑ r : ZMod N, ‖setDftCoeff (cyclicInterval a t) r‖ ≤
      (#(cyclicInterval a t) : ℝ) / (N : ℝ) + Real.log N :=
  sum_norm_setDftCoeff_isCyclicInterval_le hN (isCyclicInterval_cyclicInterval a t)

/-- Simplified Fourier $L^1$ upper bound $\sum_{r \in \mathbb{Z}_N} \|\widehat{I}(r)\| \le 2\log N$
for any cyclic interval `I` in `ZMod N` ($N \ge 3$). -/
theorem sum_norm_setDftCoeff_isCyclicInterval_le_two_log {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {I : Finset (ZMod N)} (hI : IsCyclicInterval I) :
    ∑ r : ZMod N, ‖setDftCoeff I r‖ ≤ 2 * Real.log N := by
  have hmain := sum_norm_setDftCoeff_isCyclicInterval_le hN hI
  have hdens : (#I : ℝ) / (N : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr (NeZero.pos N))).mpr
      (Nat.cast_le.mpr ((Finset.card_le_univ I).trans_eq (ZMod.card N)))
  have hlog : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have hexp : Real.exp 1 ≤ (N : ℝ) := by
      have h3 : (3 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
      linarith [Real.exp_one_lt_d9]
    have hmono := Real.log_le_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at hmono
  linarith

end IntervalFourierL1

/-! ### Interval-Quadratic Product Fourier Bounds -/

section IntervalQuadProduct

private lemma norm_dftCoeff_interval_mul_le_of_bound {N : ℕ} [NeZero N] (I : Finset (ZMod N))
    (Q : ZMod N → ℂ) (B : ℝ) (hQ : ∀ s : ZMod N, ‖dftCoeff Q s‖ ≤ B) (r : ZMod N) :
    ‖dftCoeff (fun x : ZMod N ↦ (I : Set (ZMod N)).indicator (1 : ZMod N → ℂ) x * Q x) r‖ ≤
      (∑ s : ZMod N, ‖setDftCoeff I s‖) * B := by
  change ‖dftCoeff (((I : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) * Q) r‖ ≤ _
  rw [dftCoeff_mul]
  calc
    ‖∑ s : ZMod N, dftCoeff ((I : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) s *
        dftCoeff Q (r - s)‖
      ≤ ∑ s : ZMod N, ‖dftCoeff ((I : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) s *
          dftCoeff Q (r - s)‖ := norm_sum_le _ _
    _ = ∑ s : ZMod N, ‖setDftCoeff I s‖ * ‖dftCoeff Q (r - s)‖ :=
          Finset.sum_congr rfl fun s _ ↦ by rw [norm_mul, setDftCoeff_eq_dftCoeff]
    _ ≤ ∑ s : ZMod N, ‖setDftCoeff I s‖ * B :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hQ (r - s)) (norm_nonneg _)
    _ = (∑ s : ZMod N, ‖setDftCoeff I s‖) * B := (Finset.sum_mul _ _ _).symm

/-- General $\gcd$-dependent Fourier upper bound for the product of a cyclic interval indicator
with a quadratic phase $Q(x) = \omega^{a x^2 + b x + c}$ (`a : ℤ`) on `ZMod N` ($N \ge 3$). -/
theorem norm_dftCoeff_interval_mul_quadPhase_le_int {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {I : Finset (ZMod N)} (hI : IsCyclicInterval I) (a : ℤ) (b c r : ZMod N) :
    ‖dftCoeff (fun x : ZMod N ↦
        (I : Set (ZMod N)).indicator (1 : ZMod N → ℂ) x *
          stdAddChar ((a : ZMod N) * x ^ 2 + b * x + c)) r‖ ≤
      Real.sqrt (Nat.gcd (2 * a.natAbs) N) * ((#I : ℝ) / (N : ℝ) + Real.log N) *
        (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hconv := norm_dftCoeff_interval_mul_le_of_bound I
    (fun x : ZMod N ↦ stdAddChar ((a : ZMod N) * x ^ 2 + b * x + c))
    (Real.sqrt (Nat.gcd (2 * a.natAbs) N) * (N : ℝ) ^ (-(1 / 2 : ℝ)))
    (fun s ↦ norm_dftCoeff_quadPhase_le_int a b c s) r
  have hmul := mul_le_mul_of_nonneg_right (sum_norm_setDftCoeff_isCyclicInterval_le hN hI)
    (show 0 ≤ Real.sqrt (Nat.gcd (2 * a.natAbs) N) * (N : ℝ) ^ (-(1 / 2 : ℝ)) by positivity)
  linarith [hconv.trans hmul]

/-- General $\gcd$-dependent Fourier upper bound for the product of a cyclic interval indicator
with a quadratic phase $Q(x) = \omega^{a x^2 + b x + c}$ (`a : ZMod N`) on `ZMod N` ($N \ge 3$). -/
theorem norm_dftCoeff_interval_mul_quadPhase_le_general {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {I : Finset (ZMod N)} (hI : IsCyclicInterval I) (a b c r : ZMod N) :
    ‖dftCoeff (fun x : ZMod N ↦
        (I : Set (ZMod N)).indicator (1 : ZMod N → ℂ) x *
          stdAddChar (a * x ^ 2 + b * x + c)) r‖ ≤
      Real.sqrt (Nat.gcd (2 * a.val) N) * ((#I : ℝ) / (N : ℝ) + Real.log N) *
        (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have h := norm_dftCoeff_interval_mul_quadPhase_le_int hN hI (a.val : ℤ) b c r
  rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.natAbs_natCast] at h
  exact h

/-- Fourier-coefficient upper bound $2 N^{-1/2} \log N$ for the product of a cyclic interval
indicator with a quadratic phase $Q(x) = \omega^{a x^2 + b x + c}$ on `ZMod N` whenever $N \ge 3$
and `2 * a` is a unit in `ZMod N`. -/
theorem lemma3_norm_dftCoeff_interval_mul_quadPhase_le {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {I : Finset (ZMod N)} (hI : IsCyclicInterval I) {a : ZMod N} (ha : IsUnit (2 * a))
    (b c r : ZMod N) :
    ‖dftCoeff (fun x : ZMod N ↦
        (I : Set (ZMod N)).indicator (1 : ZMod N → ℂ) x *
          stdAddChar (a * x ^ 2 + b * x + c)) r‖ ≤
      2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N := by
  have hconv := norm_dftCoeff_interval_mul_le_of_bound I
    (fun x : ZMod N ↦ stdAddChar (a * x ^ 2 + b * x + c))
    ((N : ℝ) ^ (-(1 / 2 : ℝ)))
    (fun s ↦ (norm_dftCoeff_quadPhase_eq_of_isUnit ha b c s).le) r
  have hmul := mul_le_mul_of_nonneg_right (sum_norm_setDftCoeff_isCyclicInterval_le_two_log hN hI)
    (show 0 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) by positivity)
  linarith [hconv.trans hmul]

/-- Specialization of the interval-quadratic Fourier bound to an odd prime modulus $N \ge 3$ and
any nonzero leading coefficient `a ≠ 0` in `ZMod N`. -/
theorem lemma3_odd_prime {N : ℕ} [Fact N.Prime] (hN : 3 ≤ N) {I : Finset (ZMod N)}
    (hI : IsCyclicInterval I) {a : ZMod N} (ha : a ≠ 0) (b c r : ZMod N) :
    ‖dftCoeff (fun x : ZMod N ↦
        (I : Set (ZMod N)).indicator (1 : ZMod N → ℂ) x *
          stdAddChar (a * x ^ 2 + b * x + c)) r‖ ≤
      2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log N := by
  have htwo_ne : (2 : ZMod N) ≠ 0 := fun h0 ↦ by
    have hle : N ≤ 2 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 N).mp h0)
    omega
  exact lemma3_norm_dftCoeff_interval_mul_quadPhase_le hN hI
    (isUnit_iff_ne_zero.mpr (mul_ne_zero htwo_ne ha)) b c r

/-- Fourier-coefficient upper bound for a bounded linear combination of `k` cyclic interval
indicators (each of length at most `L`) multiplied by a quadratic phase on `ZMod N` ($N \ge 3$). -/
theorem norm_dftCoeff_signedIntervalSum_mul_quadPhase_le_int {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {k L : ℕ} {I : Fin k → Finset (ZMod N)} {ε : Fin k → ℝ} {F : ZMod N → ℝ}
    (hI : ∀ i, IsCyclicInterval (I i)) (hL : ∀ i, #(I i) ≤ L) (hε : ∀ i, |ε i| ≤ 1)
    (hF : ∀ x : ZMod N, F x = ∑ i : Fin k, ε i * (I i : Set (ZMod N)).indicator 1 x)
    (a : ℤ) (b c r : ZMod N) :
    ‖dftCoeff (fun x : ZMod N ↦
        (F x : ℂ) * stdAddChar ((a : ZMod N) * x ^ 2 + b * x + c)) r‖ ≤
      (k : ℝ) * Real.sqrt (Nat.gcd (2 * a.natAbs) N) * ((L : ℝ) / (N : ℝ) + Real.log N) *
        (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  set Q : ZMod N → ℂ := fun x ↦ stdAddChar ((a : ZMod N) * x ^ 2 + b * x + c)
  set C : ℝ := Real.sqrt (Nat.gcd (2 * a.natAbs) N) * ((L : ℝ) / (N : ℝ) + Real.log N) *
    (N : ℝ) ^ (-(1 / 2 : ℝ))
  have hdecomp : (fun x : ZMod N ↦ (F x : ℂ) * Q x) = fun x : ZMod N ↦
      ∑ i : Fin k, (ε i : ℂ) * ((I i : Set (ZMod N)).indicator (1 : ZMod N → ℂ) x * Q x) := by
    ext x
    rw [hF x, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.ofReal_mul, mul_assoc]
    congr 2; by_cases hx : x ∈ (I i : Set (ZMod N)) <;> simp [hx]
  rw [hdecomp, dftCoeff_sum]
  have hterm (i : Fin k) :
      ‖dftCoeff (fun x : ZMod N ↦
          (ε i : ℂ) * ((I i : Set (ZMod N)).indicator (1 : ZMod N → ℂ) x * Q x)) r‖ ≤ C := by
    rw [dftCoeff_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hL_le : (#(I i) : ℝ) / (N : ℝ) + Real.log N ≤ (L : ℝ) / (N : ℝ) + Real.log N := by
      gcongr; exact Nat.cast_le.mpr (hL i)
    have hstep : Real.sqrt (Nat.gcd (2 * a.natAbs) N) * ((#(I i) : ℝ) / (N : ℝ) + Real.log N) *
        (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ C :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hL_le (Real.sqrt_nonneg _)) (by positivity)
    exact (mul_le_mul_of_nonneg_right (hε i) (norm_nonneg _)).trans
      ((one_mul _).le.trans ((norm_dftCoeff_interval_mul_quadPhase_le_int hN (hI i) a b c r).trans
        hstep))
  calc
    ‖∑ i : Fin k, dftCoeff (fun x : ZMod N ↦
        (ε i : ℂ) * ((I i : Set (ZMod N)).indicator (1 : ZMod N → ℂ) x * Q x)) r‖
      ≤ ∑ i : Fin k, ‖dftCoeff (fun x : ZMod N ↦
          (ε i : ℂ) * ((I i : Set (ZMod N)).indicator (1 : ZMod N → ℂ) x * Q x)) r‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _i : Fin k, C := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (k : ℝ) * Real.sqrt (Nat.gcd (2 * a.natAbs) N) * ((L : ℝ) / (N : ℝ) + Real.log N) *
          (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [C]; ring

end IntervalQuadProduct

/-! ### Sharpness Counterexamples and Concrete Witness -/

section CounterexamplesAndWitness

private lemma dftCoeff_univ_quadPhase_eq_one {N : ℕ} [NeZero N] (a : ZMod N)
    (ha : ∀ x : ZMod N, a * x ^ 2 + 0 * x + 0 + -(a * x) = 0) :
    dftCoeff (fun x : ZMod N ↦
        (cyclicInterval (0 : ZMod N) N : Set (ZMod N)).indicator (1 : ZMod N → ℂ) x *
          stdAddChar (a * x ^ 2 + 0 * x + 0)) a = 1 := by
  have huniv : cyclicInterval (0 : ZMod N) N = Finset.univ :=
    cyclicInterval_eq_univ_of_le (0 : ZMod N) le_rfl
  rw [dftCoeff_apply]
  have hconst : ∀ x ∈ (Finset.univ : Finset (ZMod N)),
      (cyclicInterval (0 : ZMod N) N : Set (ZMod N)).indicator (1 : ZMod N → ℂ) x *
          stdAddChar (a * x ^ 2 + 0 * x + 0) * stdAddChar (-(a * x)) = 1 := fun x _ ↦ by
    have hx_mem : x ∈ (cyclicInterval (0 : ZMod N) N : Set (ZMod N)) := by rw [huniv]; simp
    rw [Set.indicator_of_mem hx_mem, Pi.one_apply, one_mul, ← AddChar.map_add_eq_mul, ha x,
      AddChar.map_zero_eq_one]
  rw [Finset.expect_congr rfl hconst]; simp

/-- Counterexample at the prime modulus $N = 2$ showing that the bound $2 N^{-1/2} \log N$ fails
without $N \ge 3$ (and invertibility of $2a$): taking $I = \mathbb{Z}_2$, $a = 1$, $r = 1$ yields
Fourier coefficient modulus $1 > \sqrt{2}\,\log 2$. -/
theorem lemma3_counterexample_prime_two :
    Nat.Prime 2 ∧
      IsCyclicInterval (cyclicInterval (0 : ZMod 2) 2) ∧
      (1 : ZMod 2) ≠ 0 ∧
      2 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log 2 <
        ‖dftCoeff (fun x : ZMod 2 ↦
            (cyclicInterval (0 : ZMod 2) 2 : Set (ZMod 2)).indicator (1 : ZMod 2 → ℂ) x *
              stdAddChar ((1 : ZMod 2) * x ^ 2 + 0 * x + 0)) 1‖ := by
  refine ⟨Nat.prime_two, isCyclicInterval_cyclicInterval 0 2, by decide, ?_⟩
  rw [dftCoeff_univ_quadPhase_eq_one (1 : ZMod 2) (by decide), norm_one]
  have hpow_sq : (2 * (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 2 := by
    rw [mul_pow, ← inv_sqrt_eq_rpow (by norm_num : (0 : ℝ) ≤ 2), inv_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hprod_nonneg : 0 ≤ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log 2 := by positivity
  have hsq_lt : (2 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log 2) ^ 2 < 1 := by
    rw [mul_pow, hpow_sq]; nlinarith
  nlinarith

/-- Counterexample at the composite modulus $N = 100$ showing that the bound $2 N^{-1/2} \log N$
fails when $2a$ is not a unit even for large $N$: taking $I = \mathbb{Z}_{100}$, $a = 50$,
$r = 50$ yields Fourier coefficient modulus $1 > 2 \cdot 100^{-1/2} \log 100$. -/
theorem lemma3_counterexample_composite_hundred :
    IsCyclicInterval (cyclicInterval (0 : ZMod 100) 100) ∧
      (50 : ZMod 100) ≠ 0 ∧
      2 * (100 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log 100 <
        ‖dftCoeff (fun x : ZMod 100 ↦
            (cyclicInterval (0 : ZMod 100) 100 : Set (ZMod 100)).indicator (1 : ZMod 100 → ℂ) x *
              stdAddChar ((50 : ZMod 100) * x ^ 2 + 0 * x + 0)) 50‖ := by
  refine ⟨isCyclicInterval_cyclicInterval 0 100, by decide, ?_⟩
  have h50 : ∀ x : ZMod 100, (50 : ZMod 100) * x ^ 2 + 0 * x + 0 + -(50 * x) = 0 := fun x ↦ by
    have h100 : (100 : ZMod 100) = 0 := by decide
    rcases Nat.even_or_odd x.val with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hx : x = 2 * (k : ZMod 100) := by
        rw [← ZMod.natCast_zmod_val x, hk]; push_cast; ring
      rw [hx]; linear_combination (2 * (k : ZMod 100) ^ 2 - k) * h100
    · have hx : x = 2 * (k : ZMod 100) + 1 := by
        rw [← ZMod.natCast_zmod_val x, hk]; push_cast; ring
      rw [hx]; linear_combination (2 * (k : ZMod 100) ^ 2 + k) * h100
  rw [dftCoeff_univ_quadPhase_eq_one (50 : ZMod 100) h50, norm_one]
  have hrp : (100 : ℝ) ^ (-(1 / 2 : ℝ)) = 10⁻¹ := by
    rw [← inv_sqrt_eq_rpow (by norm_num : (0 : ℝ) ≤ 100)]
    congr 1; rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlog : Real.log 100 < 5 := by
    have hexp1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (100 : ℝ) < Real.exp 5 := by
      have h1 : (100 : ℝ) < (2.7 : ℝ) ^ 5 := by norm_num
      have h2 : (2.7 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := by gcongr
      rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith
    have hlt := Real.log_lt_log (by norm_num) hpow
    rwa [Real.log_exp] at hlt
  rw [hrp]; linarith

/-- Positive witness at the odd prime modulus $N = 3$ with proper cyclic interval
$I = \{0, 1\} \subset \mathbb{Z}_3$ and unit leading coefficient $a = 1$, showing non-vacuity and
a strictly positive Fourier coefficient bounded by $2 \cdot 3^{-1/2} \log 3$. -/
theorem lemma3_witness_prime_three :
    Nat.Prime 3 ∧
      IsCyclicInterval (cyclicInterval (0 : ZMod 3) 2) ∧
      IsUnit (2 * (1 : ZMod 3)) ∧
      0 < ‖dftCoeff (fun x : ZMod 3 ↦
          (cyclicInterval (0 : ZMod 3) 2 : Set (ZMod 3)).indicator (1 : ZMod 3 → ℂ) x *
            stdAddChar ((1 : ZMod 3) * x ^ 2 + 0 * x + 0)) 0‖ ∧
      ∀ b c r : ZMod 3,
        ‖dftCoeff (fun x : ZMod 3 ↦
            (cyclicInterval (0 : ZMod 3) 2 : Set (ZMod 3)).indicator (1 : ZMod 3 → ℂ) x *
              stdAddChar ((1 : ZMod 3) * x ^ 2 + b * x + c)) r‖ ≤
          2 * (3 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log 3 := by
  have hI : IsCyclicInterval (cyclicInterval (0 : ZMod 3) 2) :=
    isCyclicInterval_cyclicInterval 0 2
  have hunit : IsUnit (2 * (1 : ZMod 3)) := ⟨⟨2, 2, by decide, by decide⟩, by decide⟩
  refine ⟨Nat.prime_three, hI, hunit, ?_,
    fun b c r ↦ lemma3_norm_dftCoeff_interval_mul_quadPhase_le le_rfl hI hunit b c r⟩
  rw [norm_pos_iff]
  intro hzero
  rw [dftCoeff_zero, Fintype.expect_eq_sum_div_card, ZMod.card, div_eq_zero_iff] at hzero
  have hsum0 :
      (∑ x : ZMod 3,
          (cyclicInterval (0 : ZMod 3) 2 : Set (ZMod 3)).indicator (1 : ZMod 3 → ℂ) x *
            stdAddChar ((1 : ZMod 3) * x ^ 2 + 0 * x + 0)) = 0 :=
    hzero.resolve_right (by norm_num)
  have hI_eq : cyclicInterval (0 : ZMod 3) 2 = {0, 1} := by rw [cyclicInterval_def]; decide
  have hsum_val :
      (∑ x : ZMod 3,
          (cyclicInterval (0 : ZMod 3) 2 : Set (ZMod 3)).indicator (1 : ZMod 3 → ℂ) x *
            stdAddChar ((1 : ZMod 3) * x ^ 2 + 0 * x + 0)) =
        1 + stdAddChar (1 : ZMod 3) := by
    have huniv3 : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    have h0mem : (0 : ZMod 3) ∈ (({0, 1} : Finset (ZMod 3)) : Set (ZMod 3)) := by decide
    have h1mem : (1 : ZMod 3) ∈ (({0, 1} : Finset (ZMod 3)) : Set (ZMod 3)) := by decide
    have h2not : (2 : ZMod 3) ∉ (({0, 1} : Finset (ZMod 3)) : Set (ZMod 3)) := by decide
    rw [huniv3, hI_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, Set.indicator_of_mem h0mem, Set.indicator_of_mem h1mem,
      Set.indicator_of_notMem h2not]
    simp
  rw [hsum_val] at hsum0
  have hneg : stdAddChar (1 : ZMod 3) = -1 := eq_neg_of_add_eq_zero_right hsum0
  have h2eq : stdAddChar (2 : ZMod 3) = stdAddChar (0 : ZMod 3) := by
    rw [show (2 : ZMod 3) = 1 + 1 by decide, AddChar.map_add_eq_mul, hneg,
      AddChar.map_zero_eq_one]
    norm_num
  exact absurd (ZMod.injective_stdAddChar h2eq) (by decide)

end CounterexamplesAndWitness

end Papers.arxiv_2004_07598
