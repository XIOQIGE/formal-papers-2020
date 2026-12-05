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

public import Papers.arxiv_2012_01423.BesselBounds
public import Papers.arxiv_2012_01423.CosineInnerSums

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Papers.arxiv_2012_01423.JacobiAnger

/-!
# Fejér-Type Sums `S_n^{(2)}` and `S_n^{(3)}`, Bessel Spikes, and Errata #2–#3

Analysis of $S_n^{(2)}(x) = \sum_{k=1}^n \frac{\cos(\sin(kx))}{k}$ and
$S_n^{(3)}(x) = \sum_{k=1}^n \frac{\sin(\cos(kx))}{k}$ from Sections 3.2–3.3 of R. B. Paris,
*On some F\'ejer-type trigonometric sums* (`arXiv:2012.01423v1`), covering Erratum #2, digamma
and harmonic evaluations, spike asymptotics, Jacobi–Anger Bessel splitting at $\frac{2}{3}\pi$,
$\frac{2}{5}\pi$, $\frac{4}{5}\pi$, $\frac{2a}{7}\pi$ ($a \in \{1, 2, 3\}$), and Erratum #3.
Section 3.1 is re-exported from `CosineInnerSums`. All declarations live in
`namespace Papers.arxiv_2012_01423`.

## Source correspondence

* `FejerSums.tex` (`arXiv:2012.01423v1`):
  - §3.2 (`\label{e2100}`, eq. `(3.4)`, lines 286–309): `fejerCosSinSum_one_pi_div_two`,
    `not_forall_harmonic_mul_cos_one_lt_fejerCosSinSum`, `harmonic_mul_cos_one_le_fejerCosSinSum`,
    `harmonic_mul_cos_one_lt_fejerCosSinSum_of_ge_two`, `fejerCosSinSum_le_harmonic`,
    `fejerCosSinSum_pi_div_two_eq_harmonic`, `fejerCosSinSum_pi_div_two_even`,
    `fejerCosSinSum_pi_div_two_odd`, `isEquivalent_fejerCosSinSum_pi_div_two_atTop`,
    `tendsto_fejerCosSinSum_pi_div_two_atTop`, `tendsto_fejerCosSinSum_pi_div_two_div_zero`,
    `half_one_add_cos_one_lt_one`.
  - §3.3 (lines 315–356): `fejerSinCosSum_pi_eq_digamma`, `isBigO_fejerSinCosSum_pi_sub`,
    `tendsto_fejerSinCosSum_pi_atTop`, `neg_sin_one_mul_log_two_bounds`,
    `fejerSinCosSum_two_pi_div_three_eq_harmonic`, `fejerSinCosSum_two_pi_div_three_eq_digamma`,
    `isBigO_fejerSinCosSum_two_pi_div_three_sub_const`,
    `isBigO_fejerSinCosSum_two_pi_div_three_sub`, `one_third_sin_one_sub_two_sin_half_bounds`,
    `isEquivalent_fejerSinCosSum_two_pi_div_three_atTop`,
    `tendsto_fejerSinCosSum_two_pi_div_three_atBot`, `fejerSinCosSum_two_pi_div_three_eq_besselJ`,
    `isBigO_fejerSinCosSum_two_pi_div_three_add_two_mul_harmonic`,
    `two_mul_tsum_alternating_besselJ_six_add_three_eq`,
    `neg_two_mul_tsum_alternating_besselJ_six_add_three_lt_two_add_three`,
    `isBigO_fejerSinCosSum_two_pi_div_five_sub`, `isBigO_fejerSinCosSum_four_pi_div_five_sub`,
    `tendsto_fejerSinCosSum_two_pi_div_five_atTop`, `tendsto_fejerSinCosSum_four_pi_div_five_atTop`,
    `isBigO_fejerSinCosSum_mul_pi_div_seven_add`, `tendsto_fejerSinCosSum_mul_pi_div_seven_atBot`.

## Formalization Notes

* §3.2 (`FejerSums.tex` lines 288 and 308): $\sigma_n \cos(1) < S_n^{(2)}(x)$ fails
  at $(1, \frac{1}{2}\pi)$ (`not_forall_harmonic_mul_cos_one_lt_fejerCosSinSum`); repaired
  non-strictly for all $n, x$ and strictly for $n \ge 2$
  (`harmonic_mul_cos_one_lt_fejerCosSinSum_of_ge_two`).
* §3.3 (`FejerSums.tex` line 348): $-0.0386302$ evaluates $-2\sum_{j=0}^\infty (-1)^j J_{2j+3}(1)$
  rather than $-2\sum_{j=0}^\infty (-1)^j J_{6j+3}(1) \approx -0.0391267$
  (`neg_two_mul_tsum_alternating_besselJ_six_add_three_lt_two_add_three`).
-/

public section

noncomputable section

namespace Papers.arxiv_2012_01423

open Filter Set Real Asymptotics
open scoped Topology Real

/-! ### Private Taylor bounds and asymptotic helpers -/

private lemma sin_taylor_bounds {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880 - u ^ 11 / 39916800 ≤ sin u ∧
      sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880 := by
  have dnn (f : ℝ → ℝ) {v : ℝ} (hv : 0 ≤ v) (h0 : f 0 = 0) (hd : Differentiable ℝ f)
      (h : ∀ t, 0 ≤ t → 0 ≤ deriv f t) : 0 ≤ f v :=
    h0 ▸ monotoneOn_of_deriv_nonneg (convex_Ici 0) hd.continuous.continuousOn
      hd.differentiableOn (fun t ht ↦ h t (interior_subset ht)) (by simp) hv hv
  have c4 {v : ℝ} (hv : 0 ≤ v) := sub_nonneg.mp <|
    dnn (fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t) hv (by simp) (by fun_prop)
      fun t ht ↦ by simp (disch := fun_prop); linarith [sin_ge_sub_cube ht]
  have s5 {v : ℝ} (hv : 0 ≤ v) := sub_nonneg.mp <|
    dnn (fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - sin t) hv (by simp) (by fun_prop)
      fun t ht ↦ by simp (disch := fun_prop); linarith [c4 ht]
  have c6 {v : ℝ} (hv : 0 ≤ v) := sub_nonneg.mp <|
    dnn (fun t ↦ cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) hv (by simp) (by fun_prop)
      fun t ht ↦ by simp (disch := fun_prop); linarith [s5 ht]
  have s7 {v : ℝ} (hv : 0 ≤ v) := sub_nonneg.mp <|
    dnn (fun t ↦ sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)) hv (by simp) (by fun_prop)
      fun t ht ↦ by simp (disch := fun_prop); linarith [c6 ht]
  have c8 {v : ℝ} (hv : 0 ≤ v) := sub_nonneg.mp <|
    dnn (fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - cos t) hv
      (by simp) (by fun_prop) fun t ht ↦ by simp (disch := fun_prop); linarith [s7 ht]
  have s9 {v : ℝ} (hv : 0 ≤ v) := sub_nonneg.mp <|
    dnn (fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - sin t) hv
      (by simp) (by fun_prop) fun t ht ↦ by simp (disch := fun_prop); linarith [c8 ht]
  have c10 {v : ℝ} (hv : 0 ≤ v) := sub_nonneg.mp <|
    dnn (fun t ↦ cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 +
      t ^ 8 / 40320 - t ^ 10 / 3628800)) hv (by simp) (by fun_prop)
      fun t ht ↦ by simp (disch := fun_prop); linarith [s9 ht]
  exact ⟨sub_nonneg.mp <| dnn (fun t ↦ sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 +
    t ^ 9 / 362880 - t ^ 11 / 39916800)) hu (by simp) (by fun_prop)
    fun t ht ↦ by simp (disch := fun_prop); linarith [c10 ht], s9 hu⟩

private lemma sin_one_tight : 0.8414709 < sin 1 ∧ sin 1 < 0.8414711 := by
  have := sin_taylor_bounds (u := 1) zero_le_one; exact ⟨by linarith, by linarith⟩
private lemma sin_half_tight : 0.4794255 < sin (1 / 2) ∧ sin (1 / 2) < 0.4794256 := by
  have := sin_taylor_bounds (u := 1 / 2) (by norm_num); exact ⟨by linarith, by linarith⟩

private lemma isBigO_inv_one : (fun n : ℕ ↦ (n : ℝ)⁻¹) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) :=
  IsBigO.of_bound 1 (eventually_ge_atTop 1 |>.mono fun n hn ↦ by
    simpa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)] using
      inv_le_one_of_one_le₀ (by exact_mod_cast hn))

private lemma tendsto_harmonic_atTop : Tendsto (fun n : ℕ ↦ (harmonic n : ℝ)) atTop atTop := by
  obtain ⟨C, hC⟩ := (isBigO_harmonic_sub_log_add_eulerMascheroni.trans isBigO_inv_one).bound
  refine tendsto_atTop_mono' atTop (hC.mono fun n hn ↦ ?_)
    (((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_add
      (tendsto_const_nhds (x := Real.eulerMascheroniConstant))).atTop_add
      (tendsto_const_nhds (x := -C)))
  rw [Real.norm_eq_abs, norm_one, mul_one] at hn
  dsimp only [Function.comp_apply]; linarith [(abs_le.mp hn).1]

/-! ### Section 3.2: Properties of `S_n^{(2)}(x)` (`fejerCosSinSum`) and Erratum #2 -/

private lemma cos_one_le_cos_of_abs_le_one {u : ℝ} (hu : |u| ≤ 1) : Real.cos 1 ≤ Real.cos u :=
  Real.cos_abs u ▸ Real.antitoneOn_cos ⟨abs_nonneg _, hu.trans (by linarith [two_le_pi])⟩
    ⟨zero_le_one, by linarith [two_le_pi]⟩ hu
private lemma cos_one_lt_cos_of_abs_lt_one {u : ℝ} (hu : |u| < 1) : Real.cos 1 < Real.cos u :=
  Real.cos_abs u ▸ Real.strictAntiOn_cos ⟨abs_nonneg _, hu.le.trans (by linarith [two_le_pi])⟩
    ⟨zero_le_one, by linarith [two_le_pi]⟩ hu

private lemma fejerCosCosSum_pi_div_two_add_fejerCosSinSum_pi_div_two (n : ℕ) :
    fejerCosCosSum n (π / 2) + fejerCosSinSum n (π / 2) =
      (1 + Real.cos 1) * (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fejerCosCosSum_succ, fejerCosSinSum_succ, harmonic_succ, Rat.cast_add, Rat.cast_inv,
      Rat.cast_natCast]
    have hterm : Real.cos (Real.cos (((n : ℝ) + 1) * (π / 2))) +
        Real.cos (Real.sin (((n : ℝ) + 1) * (π / 2))) = 1 + Real.cos 1 := by
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [show (((m + m : ℕ) : ℝ) + 1) * (π / 2) = (m : ℝ) * π + π / 2 by push_cast; ring,
          Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.sin_nat_mul_pi,
          Real.cos_nat_mul_pi, neg_zero, Real.cos_zero]
        rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;>
          simp [← two_mul, pow_add, pow_mul, add_comm]
      · rw [show (((2 * m + 1 : ℕ) : ℝ) + 1) * (π / 2) = ((m + 1 : ℕ) : ℝ) * π by
          push_cast; ring, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, Real.cos_zero]
        rcases Nat.even_or_odd (m + 1) with ⟨r, hr⟩ | ⟨r, hr⟩ <;>
          (simp [hr, ← two_mul, pow_add, pow_mul]; ring)
    rw [add_add_add_comm, ih, ← add_div, hterm]; push_cast; ring

/-- Boundary equality $S_1^{(2)}(\frac{1}{2}\pi) = \cos 1$ at $(n, x) = (1, \frac{1}{2}\pi)$. -/
theorem fejerCosSinSum_one_pi_div_two : fejerCosSinSum 1 (π / 2) = Real.cos 1 := by
  rw [fejerCosSinSum_one, Real.sin_pi_div_two]

/-- Erratum #2 witness: strict $H_n \cos 1 < S_n^{(2)}(x)$ fails at $(1, \frac{1}{2}\pi)$. -/
theorem not_forall_harmonic_mul_cos_one_lt_fejerCosSinSum :
    ¬ (∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc 0 π,
      (harmonic n : ℝ) * Real.cos 1 < fejerCosSinSum n x) := by
  intro h
  have hlt := h 1 le_rfl (π / 2) ⟨by positivity, by linarith [pi_pos]⟩
  simp [harmonic_succ] at hlt

/-- Non-strict lower bound $H_n \cos 1 \le S_n^{(2)}(x)$ for all $n, x$. -/
theorem harmonic_mul_cos_one_le_fejerCosSinSum (n : ℕ) (x : ℝ) :
    (harmonic n : ℝ) * Real.cos 1 ≤ fejerCosSinSum n x := by
  rw [fejerCosSinSum_def, harmonic_eq_sum_Icc, Rat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Rat.cast_inv, Rat.cast_natCast, mul_comm, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (cos_one_le_cos_of_abs_le_one (abs_sin_le_one _)) (by positivity)

/-- Repaired strict lower bound: $H_n \cos 1 < S_n^{(2)}(x)$ for $n \ge 2$. -/
theorem harmonic_mul_cos_one_lt_fejerCosSinSum_of_ge_two {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    (harmonic n : ℝ) * Real.cos 1 < fejerCosSinSum n x := by
  have hk_strict : ∃ k ∈ Finset.Icc 1 n, |Real.sin (k * x)| < 1 := by
    by_cases hsin1 : |Real.sin x| = 1
    · refine ⟨2, Finset.mem_Icc.mpr ⟨by omega, hn⟩, ?_⟩
      have hsq : Real.sin x ^ 2 = 1 := by nlinarith [sq_abs (Real.sin x)]
      have hcos0 : Real.cos x = 0 := by nlinarith [Real.sin_sq_add_cos_sq x]
      rw [Nat.cast_ofNat, Real.sin_two_mul, hcos0, mul_zero, abs_zero]; exact zero_lt_one
    · refine ⟨1, Finset.left_mem_Icc.mpr (by omega),
        lt_of_le_of_ne (Real.abs_sin_le_one _) (by simpa using hsin1)⟩
  obtain ⟨k₀, hk₀, hlt⟩ := hk_strict
  rw [fejerCosSinSum_def, harmonic_eq_sum_Icc, Rat.cast_sum, Finset.sum_mul]
  refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, hk₀, ?_⟩
  · rw [Rat.cast_inv, Rat.cast_natCast, mul_comm, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (cos_one_le_cos_of_abs_le_one (abs_sin_le_one _)) (by positivity)
  · rw [Rat.cast_inv, Rat.cast_natCast, mul_comm, div_eq_mul_inv]
    have hk₀_pos : (0 : ℝ) < (k₀ : ℝ)⁻¹ := by have := (Finset.mem_Icc.mp hk₀).1; positivity
    exact mul_lt_mul_of_pos_right (cos_one_lt_cos_of_abs_lt_one hlt) hk₀_pos

/-- Global upper bound of eq. `(3.4)`: $S_n^{(2)}(x) \le H_n$ for all $n, x$. -/
theorem fejerCosSinSum_le_harmonic (n : ℕ) (x : ℝ) : fejerCosSinSum n x ≤ (harmonic n : ℝ) := by
  rw [fejerCosSinSum_def, harmonic_eq_sum_Icc, Rat.cast_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (Real.cos_le_one _)

/-- $S_n^{(2)}(\frac{1}{2}\pi) = \cos(1) H_n + \frac{1 - \cos 1}{2} H_{\lfloor n/2 \rfloor}$. -/
theorem fejerCosSinSum_pi_div_two_eq_harmonic (n : ℕ) :
    fejerCosSinSum n (π / 2) =
      Real.cos 1 * (harmonic n : ℝ) + ((1 - Real.cos 1) / 2) * (harmonic (n / 2) : ℝ) := by
  linear_combination fejerCosCosSum_pi_div_two_add_fejerCosSinSum_pi_div_two n -
    fejerCosCosSum_pi_div_two_eq_harmonic n

/-- Exact digamma evaluation of $S_n^{(2)}(\frac{1}{2}\pi)$ for even $n$. -/
theorem fejerCosSinSum_pi_div_two_even {n : ℕ} (hn : Even n) :
    fejerCosSinSum n (π / 2) =
      Real.cos 1 * ((1 / 2 : ℝ) * Real.digamma ((n : ℝ) / 2 + 1 / 2) +
        (1 / 2 : ℝ) * Real.eulerMascheroniConstant + Real.log 2) +
        (1 / 2 : ℝ) * (Real.digamma ((n : ℝ) / 2 + 1) + Real.eulerMascheroniConstant) := by
  rcases hn with ⟨m, rfl⟩
  have h1 := fejerCosCosSum_pi_div_two_even ⟨m, rfl⟩
  have h2 := fejerCosCosSum_pi_div_two_eq_harmonic (m + m)
  have h3 := fejerCosSinSum_pi_div_two_eq_harmonic (m + m)
  have h4 := harmonic_eq_digamma_add_eulerMascheroni m
  simp only [show (m + m) / 2 = m by omega,
    show ((m + m : ℕ) : ℝ) / 2 = (m : ℝ) by push_cast; ring] at h1 h2 h3 ⊢
  linear_combination h3 + Real.cos 1 * (h1 - h2 - (Real.cos 1 / 2) * h4) + (1 / 2 : ℝ) * h4

/-- Exact digamma evaluation of $S_n^{(2)}(\frac{1}{2}\pi)$ for odd $n$. -/
theorem fejerCosSinSum_pi_div_two_odd {n : ℕ} (hn : Odd n) :
    fejerCosSinSum n (π / 2) =
      Real.cos 1 * ((1 / 2 : ℝ) * Real.digamma ((n : ℝ) / 2 + 1) +
        (1 / 2 : ℝ) * Real.eulerMascheroniConstant + Real.log 2) +
        (1 / 2 : ℝ) * (Real.digamma ((n : ℝ) / 2 + 1 / 2) + Real.eulerMascheroniConstant) := by
  rcases hn with ⟨m, rfl⟩
  have h1 := fejerCosCosSum_pi_div_two_odd ⟨m, rfl⟩
  have h2 := fejerCosCosSum_pi_div_two_eq_harmonic (2 * m + 1)
  have h3 := fejerCosSinSum_pi_div_two_eq_harmonic (2 * m + 1)
  have h4 := harmonic_eq_digamma_add_eulerMascheroni m
  simp only [show (2 * m + 1) / 2 = m by omega,
    show ((2 * m + 1 : ℕ) : ℝ) / 2 + 1 / 2 = (m : ℝ) + 1 by push_cast; ring,
    show ((2 * m + 1 : ℕ) : ℝ) / 2 + 1 = (m : ℝ) + 3 / 2 by push_cast; ring] at h1 h2 h3 ⊢
  linear_combination h3 + Real.cos 1 * (h1 - h2 - (Real.cos 1 / 2) * h4) + (1 / 2 : ℝ) * h4

/-- $S_n^{(2)}(\frac{1}{2}\pi) \sim \frac{1 + \cos 1}{2} \log(\frac{1}{2}n)$ as $n \to \infty$. -/
theorem isEquivalent_fejerCosSinSum_pi_div_two_atTop :
    (fun n : ℕ ↦ fejerCosSinSum n (π / 2)) ~[atTop]
      fun n : ℕ ↦ ((1 + Real.cos 1) / 2) * Real.log ((n : ℝ) / 2) := by
  have hlog2 : (fun _ : ℕ ↦ -Real.log 2) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) :=
    IsBigO.of_bound |Real.log 2| (Eventually.of_forall fun _ ↦ by simp)
  have hpi : (fun n : ℕ ↦ fejerCosineSum n π) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) :=
    ((isBigO_fejerCosineSum_pi_sub.trans isBigO_inv_one).add hlog2).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl
  have hdiff : (fun n : ℕ ↦ fejerCosSinSum n (π / 2) - fejerCosCosSum n (π / 2)) =O[atTop]
      fun _ : ℕ ↦ (1 : ℝ) :=
    (hpi.const_mul_left (1 - Real.cos 1)).congr' (Eventually.of_forall fun n ↦ by
      dsimp only; rw [fejerCosSinSum_pi_div_two_eq_harmonic, fejerCosCosSum_pi_div_two_eq_harmonic,
        fejerCosineSum_pi_eq_harmonic_sub]; ring) EventuallyEq.rfl
  have hnorm : Tendsto (fun n : ℕ ↦ ‖fejerCosCosSum n (π / 2)‖) atTop atTop :=
    (tendsto_abs_atTop_atTop.comp tendsto_fejerCosCosSum_pi_div_two_atTop).congr fun n ↦
      (Real.norm_eq_abs _).symm
  exact (hdiff.trans_isLittleO (isLittleO_const_left.mpr
    (Or.inr hnorm))).isEquivalent.trans isEquivalent_fejerCosCosSum_pi_div_two_atTop

/-- Divergence of the midpoint spike: $S_n^{(2)}(\frac{1}{2}\pi) \to +\infty$ as $n \to \infty$. -/
theorem tendsto_fejerCosSinSum_pi_div_two_atTop :
    Tendsto (fun n : ℕ ↦ fejerCosSinSum n (π / 2)) atTop atTop :=
  tendsto_atTop_mono (fun n ↦ by
    have hdiff : fejerCosSinSum n (π / 2) - fejerCosCosSum n (π / 2) =
        (1 - Real.cos 1) * fejerCosineSum n π := by
      rw [fejerCosSinSum_pi_div_two_eq_harmonic, fejerCosCosSum_pi_div_two_eq_harmonic,
        fejerCosineSum_pi_eq_harmonic_sub]; ring
    nlinarith [neg_one_le_fejerCosineSum n π, Real.cos_le_one 1])
    (tendsto_fejerCosCosSum_pi_div_two_atTop.atTop_add
      (tendsto_const_nhds (x := -(1 - Real.cos 1))))

/-- Asymptotic spike ratio $S_n^{(2)}(\frac{1}{2}\pi) / S_n^{(2)}(0) \to \frac{1 + \cos 1}{2}$. -/
theorem tendsto_fejerCosSinSum_pi_div_two_div_zero :
    Tendsto (fun n : ℕ ↦ fejerCosSinSum n (π / 2) / fejerCosSinSum n 0) atTop
      (𝓝 ((1 + Real.cos 1) / 2)) := by
  have hpi : Tendsto (fun n : ℕ ↦ fejerCosineSum n π) atTop (𝓝 (-Real.log 2)) := by
    simpa using (isBigO_fejerCosineSum_pi_sub.trans_tendsto
      tendsto_inv_atTop_nhds_zero_nat).add (tendsto_const_nhds (x := -Real.log 2))
  have hdiv : Tendsto (fun n : ℕ ↦ (1 + Real.cos 1) / 2 +
      ((1 - Real.cos 1) / 2) * (fejerCosineSum n π / (harmonic n : ℝ))) atTop
      (𝓝 ((1 + Real.cos 1) / 2)) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.mul (hpi.div_atTop tendsto_harmonic_atTop))
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hH0 : (harmonic n : ℝ) ≠ 0 := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    exact (Finset.sum_pos (fun k hk ↦ by have := (Finset.mem_Icc.mp hk).1; positivity)
      ⟨1, Finset.left_mem_Icc.mpr hn⟩).ne'
  rw [fejerCosSinSum_apply_zero, fejerCosSinSum_pi_div_two_eq_harmonic,
    fejerCosineSum_pi_eq_harmonic_sub]
  field_simp [hH0]; ring

/-- The limiting spike-to-origin ratio $\frac{1 + \cos 1}{2}$ is strictly less than $1$. -/
theorem half_one_add_cos_one_lt_one : (1 + Real.cos 1) / 2 < 1 :=
  have hcos : Real.cos 1 < 1 := (Real.strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩
    ⟨zero_le_one, by linarith [two_le_pi]⟩ zero_lt_one).trans_eq Real.cos_zero
  by linarith

/-! ### Private modular Bessel-series splitting and harmonic-spike helpers for §3.3 -/

private lemma tsum_split_mod {f : ℕ → ℝ} (hf : Summable f) {p : ℕ} (hp : 1 ≤ p) :
    ∑' n : ℕ, f n = ∑ r ∈ Finset.range p, ∑' j : ℕ, f (p * j + r) := by
  have hsub : ∀ r : ℕ, Summable (fun j : ℕ ↦ f (p * j + r)) := fun r ↦
    hf.comp_injective fun i j hij ↦ by nlinarith
  have hsum : HasSum (fun j : ℕ ↦ ∑ r ∈ Finset.range p, f (p * j + r))
      (∑ r ∈ Finset.range p, ∑' j : ℕ, f (p * j + r)) :=
    hasSum_sum fun r _ ↦ (hsub r).hasSum
  have hpart : ∀ M : ℕ, ∑ j ∈ Finset.range M, ∑ r ∈ Finset.range p, f (p * j + r) =
      ∑ n ∈ Finset.range (p * M), f n := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, ih, show p * (M + 1) = p * M + p by ring,
        Finset.sum_range_add]
  have ht2 : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range (p * M), f n) atTop (𝓝 (∑' n, f n)) :=
    hf.hasSum.tendsto_sum_nat.comp
      (tendsto_atTop_mono (fun M : ℕ ↦ show M ≤ p * M by nlinarith) tendsto_id)
  simp_rw [← hpart] at ht2
  exact (tendsto_nhds_unique hsum.tendsto_sum_nat ht2).symm

private lemma tsum_alternating_besselJ_arith_pos {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    0 < ∑' j : ℕ, (-1 : ℝ) ^ j * besselJ (a * j + b) 1 := by
  let f : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * besselJ (a * j + b) 1
  have hpair : ∀ m : ℕ, 0 < f (2 * m) + f (2 * m + 1) := fun m ↦ by
    dsimp [f]; rw [pow_add, pow_mul]; norm_num
    have hlt := strictAnti_besselJ_natCast_one (show a * (2 * m) + b < a * (2 * m + 1) + b by
      nlinarith)
    push_cast at hlt; linarith
  have hpart : ∀ M : ℕ, 1 ≤ M → f 0 + f 1 ≤ ∑ j ∈ Finset.range (2 * M), f j := fun M hM ↦ by
    induction M, hM using Nat.le_induction with
    | base => rw [show 2 * 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
    | succ M hM ih =>
      rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        add_assoc]
      exact ih.trans (le_add_of_nonneg_right (hpair M).le)
  have ht := (summable_alternating_besselJ_arith_one ha b).hasSum.tendsto_sum_nat.comp
    (tendsto_atTop_mono (fun M : ℕ ↦ show M ≤ 2 * M by omega) tendsto_id)
  exact lt_of_lt_of_le (hpair 0)
    (ge_of_tendsto ht (eventually_ge_atTop 1 |>.mono fun M hM ↦ hpart M hM))

private lemma neg_one_pow_odd_mul_add (p q j : ℕ) (hp : Odd p) :
    (-1 : ℝ) ^ (p * j + q) = (-1 : ℝ) ^ q * (-1 : ℝ) ^ j := by
  rcases hp with ⟨m, rfl⟩
  rw [pow_add, add_mul, one_mul, pow_add, mul_assoc 2 m j, pow_mul, neg_one_sq, one_pow, one_mul]
  ring

private lemma fejerCosineSum_odd_mul_two_pi_div (p q a j n : ℕ) (hp : p = 2 * q + 1) :
    fejerCosineSum n ((2 * ((p * j + q : ℕ) : ℝ) + 1) * (2 * (a : ℝ) * π / p)) =
      (harmonic n : ℝ) := by
  have hp0 : (p : ℝ) ≠ 0 := by rw [hp]; positivity
  have hpeq : (2 * ((p * j + q : ℕ) : ℝ) + 1) = (p : ℝ) * (2 * (j : ℝ) + 1) := by
    exact_mod_cast (by rw [hp]; ring : 2 * (p * j + q) + 1 = p * (2 * j + 1))
  rw [show (2 * ((p * j + q : ℕ) : ℝ) + 1) * (2 * (a : ℝ) * π / p) =
      2 * π * ((2 * j + 1) * a : ℕ) by rw [hpeq]; push_cast; field_simp [hp0],
    fejerCosineSum_two_pi_mul_nat]

private lemma isBigO_fejerSinCosSum_odd_spike {p q a : ℕ} (hp : p = 2 * q + 1)
    (hcop : Nat.Coprime a p) :
    (fun n : ℕ ↦ fejerSinCosSum n (2 * (a : ℝ) * π / p) -
      (-1 : ℝ) ^ q * (2 * ∑' j : ℕ, (-1 : ℝ) ^ j * besselJ (2 * p * j + p) 1) *
        (harmonic n : ℝ)) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
  let x : ℝ := 2 * (a : ℝ) * π / p
  have hp_ge1 : 1 ≤ p := by rw [hp]; omega
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_ge1
  have hq_lt : q < p := by rw [hp]; omega
  let M : ℝ := ∑ m ∈ Finset.Ico 1 p, |Real.sin ((m : ℝ) * π / p)|⁻¹
  have hrem_bd : ∀ n r : ℕ, r % p ≠ q →
      |2 * (-1 : ℝ) ^ r * besselJ (2 * r + 1) 1 * fejerCosineSum n ((2 * r + 1) * x)| ≤
        2 * M * besselJ (2 * r + 1) 1 := fun n r hrq ↦ by
    have hnotdiv : ¬ p ∣ (2 * r + 1) := fun hdiv ↦ by
      rw [show 2 * r + 1 = 2 * (p * (r / p)) + (2 * (r % p) + 1) by
        have := Nat.div_add_mod r p; omega] at hdiv
      obtain ⟨t, ht⟩ := (Nat.dvd_add_right ⟨2 * (r / p), by ring⟩).mp hdiv
      have hrp := Nat.mod_lt r hp_ge1
      rcases t with _ | _ | t <;> [omega; exact hrq (by omega); nlinarith]
    let m : ℕ := ((2 * r + 1) * a) % p
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h ↦
      hnotdiv (hcop.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h))
    have hmp : m < p := Nat.mod_lt _ hp_ge1
    have hmod : (2 * (r : ℝ) + 1) * a =
        p * ((((2 * r + 1) * a) / p : ℕ) : ℝ) + m := by
      exact_mod_cast (Nat.div_add_mod ((2 * r + 1) * a) p).symm
    have hhalf : (2 * (r : ℝ) + 1) * x / 2 =
        (m : ℝ) * π / p + ((((2 * r + 1) * a) / p : ℕ) : ℝ) * π := by
      dsimp [x]
      rw [show (2 * (r : ℝ) + 1) * (2 * a * π / p) / 2 =
          ((2 * (r : ℝ) + 1) * a) * π / p by ring, hmod]
      field_simp [hp_pos.ne']; ring
    have hsin_eq : |Real.sin (((2 * (r : ℝ) + 1) * x) / 2)| = |Real.sin ((m : ℝ) * π / p)| := by
      rw [hhalf, Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hsin_pos : 0 < |Real.sin ((m : ℝ) * π / p)| :=
      abs_pos.mpr (Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (by rw [div_lt_iff₀ hp_pos]; nlinarith [pi_pos, (by exact_mod_cast hmp : (m : ℝ) < p)])).ne'
    have hcos_ne : Real.cos ((2 * (r : ℝ) + 1) * x) ≠ 1 := fun hcos ↦ by
      have hsq := Real.sin_sq_eq_half_sub (((2 * (r : ℝ) + 1) * x) / 2)
      rw [show 2 * (((2 * (r : ℝ) + 1) * x) / 2) = (2 * (r : ℝ) + 1) * x by ring, hcos] at hsq
      have : Real.sin (((2 * (r : ℝ) + 1) * x) / 2) = 0 := by nlinarith
      rw [this, abs_zero] at hsin_eq; linarith
    have hc_le : |fejerCosineSum n ((2 * (r : ℝ) + 1) * x)| ≤ M :=
      (abs_fejerCosineSum_le_inv_abs_sin_half n hcos_ne).trans <| hsin_eq ▸
        Finset.single_le_sum (f := fun j : ℕ ↦ |Real.sin ((j : ℝ) * π / p)|⁻¹)
          (fun _ _ ↦ by positivity) (Finset.mem_Ico.mpr ⟨hm1, hmp⟩)
    have hJ : 0 ≤ besselJ (2 * r + 1) 1 := (besselJ_one_pos (by positivity)).le
    rw [abs_mul, abs_mul, abs_mul, abs_two, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_nonneg hJ]
    exact (mul_le_mul_of_nonneg_left hc_le (mul_nonneg zero_le_two hJ)).trans_eq (by ring)
  let C : ℝ := 2 * M * ∑' r : ℕ, besselJ (2 * r + 1) 1
  refine IsBigO.of_bound C (Eventually.of_forall fun n ↦ ?_)
  let g : ℕ → ℝ := fun r ↦
    2 * (-1 : ℝ) ^ r * besselJ (2 * r + 1) 1 * fejerCosineSum n ((2 * r + 1) * x)
  have hs := hasSum_fejerSinCosSum_besselJ n x
  have hg_sum : Summable g := hs.summable
  have htsum_eq : fejerSinCosSum n x = ∑ k ∈ Finset.range p, ∑' j : ℕ, g (p * j + k) := by
    rw [← hs.tsum_eq, tsum_split_mod hg_sum hp_ge1]
  have hq_term : (∑' j : ℕ, g (p * j + q)) =
      (-1 : ℝ) ^ q * (2 * ∑' j : ℕ, (-1 : ℝ) ^ j * besselJ (2 * p * j + p) 1) *
        (harmonic n : ℝ) := by
    rw [show (-1 : ℝ) ^ q * (2 * ∑' j : ℕ, (-1 : ℝ) ^ j * besselJ (2 * p * j + p) 1) *
        (harmonic n : ℝ) = ∑' j : ℕ, ((-1 : ℝ) ^ q * 2 * (harmonic n : ℝ)) *
          ((-1 : ℝ) ^ j * besselJ (2 * p * j + p) 1) by rw [tsum_mul_left]; ring]
    refine tsum_congr fun j ↦ ?_; dsimp [g, x]
    rw [neg_one_pow_odd_mul_add p q j ⟨q, by omega⟩,
      fejerCosineSum_odd_mul_two_pi_div p q a j n hp,
      show 2 * ((p * j + q : ℕ) : ℝ) + 1 = ((2 * p * j + p : ℕ) : ℝ) by
        exact_mod_cast (by rw [hp]; ring : 2 * (p * j + q) + 1 = 2 * p * j + p)]
    push_cast; ring
  rw [Real.norm_eq_abs, norm_one, mul_one, htsum_eq,
    ← Finset.add_sum_erase (Finset.range p) _ (Finset.mem_range.mpr hq_lt), hq_term,
    add_sub_cancel_left]
  have hsum_all : Summable (fun r : ℕ ↦ 2 * M * besselJ (2 * r + 1) 1) := by
    simpa only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_add, Nat.cast_mul] using
      (summable_besselJ_arith_one (by omega : 1 ≤ 2) 1).mul_left (2 * M)
  have hmajor : ∀ k ∈ (Finset.range p).erase q,
      |∑' j : ℕ, g (p * j + k)| ≤ ∑' j : ℕ, 2 * M * besselJ (2 * (p * j + k) + 1) 1 :=
    fun k hk ↦ by
      have hk_lt := Finset.mem_range.mp (Finset.mem_of_mem_erase hk)
      have hj_sum : Summable (fun j : ℕ ↦ g (p * j + k)) :=
        hg_sum.comp_injective (fun i j (hij : p * i + k = p * j + k) ↦ by nlinarith)
      have hbd_j : ∀ j : ℕ, |g (p * j + k)| ≤ 2 * M * besselJ (2 * (p * j + k) + 1) 1 :=
        fun j ↦ by
          simpa only [g, Nat.cast_add, Nat.cast_mul] using hrem_bd n (p * j + k)
            (by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk_lt]; exact Finset.ne_of_mem_erase hk)
      have hsum_maj : Summable (fun j : ℕ ↦ 2 * M * besselJ (2 * (p * j + k) + 1) 1) := by
        simpa only [Function.comp_def, Nat.cast_add, Nat.cast_mul] using
          hsum_all.comp_injective (fun i j (hij : p * i + k = p * j + k) ↦ by nlinarith)
      have h1 := norm_tsum_le_tsum_norm hj_sum.norm
      simp only [Real.norm_eq_abs] at h1
      exact h1.trans (hj_sum.abs.tsum_le_tsum hbd_j hsum_maj)
  calc |∑ k ∈ (Finset.range p).erase q, ∑' j : ℕ, g (p * j + k)|
      ≤ ∑ k ∈ (Finset.range p).erase q, |∑' j : ℕ, g (p * j + k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ (Finset.range p).erase q, ∑' j : ℕ, 2 * M * besselJ (2 * (p * j + k) + 1) 1 :=
        Finset.sum_le_sum hmajor
    _ ≤ ∑ k ∈ Finset.range p, ∑' j : ℕ, 2 * M * besselJ (2 * (p * j + k) + 1) 1 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦
          tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (besselJ_one_pos (by positivity)).le
    _ = ∑' r : ℕ, 2 * M * besselJ (2 * r + 1) 1 := by
        simpa only [Nat.cast_add, Nat.cast_mul] using (tsum_split_mod hsum_all hp_ge1).symm
    _ = C := by dsimp [C]; rw [tsum_mul_left]

private lemma tendsto_atTop_of_sub_mul_harmonic {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : (fun n : ℕ ↦ f n - c * (harmonic n : ℝ)) =O[atTop] fun _ : ℕ ↦ (1 : ℝ)) :
    Tendsto f atTop atTop := by
  obtain ⟨C, hC⟩ := h.bound
  have hev : ∀ᶠ n : ℕ in atTop, c * (harmonic n : ℝ) - C ≤ f n := hC.mono fun n hn ↦ by
    rw [Real.norm_eq_abs, norm_one, mul_one] at hn; linarith [(abs_le.mp hn).1]
  exact tendsto_atTop_mono' atTop hev
    ((tendsto_harmonic_atTop.const_mul_atTop hc).atTop_add tendsto_const_nhds)

/-! ### Section 3.3: Evaluations and asymptotics at `π` and `2π/3` -/

/-- Exact digamma representation $S_n^{(3)}(\pi) =
\sin(1)\{\psi(\frac{n}{2} + 1 - \frac{r}{2}) - \psi(n + 1)\}$, where $r = n \bmod 2$. -/
theorem fejerSinCosSum_pi_eq_digamma (n : ℕ) :
    fejerSinCosSum n π =
      Real.sin 1 * (Real.digamma ((n : ℝ) / 2 + 1 - ((n % 2 : ℕ) : ℝ) / 2) -
        Real.digamma (n + 1)) := by
  rw [fejerSinCosSum_pi, fejerCosineSum_pi_eq_digamma_sub]

/-- Asymptotic expansion $S_n^{(3)}(\pi) = -\sin(1) \log 2 + O(n^{-1})$ as $n \to \infty$. -/
theorem isBigO_fejerSinCosSum_pi_sub :
    (fun n : ℕ ↦ fejerSinCosSum n π - (-Real.sin 1 * Real.log 2)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ)⁻¹ := by
  refine (isBigO_fejerCosineSum_pi_sub.const_mul_left (Real.sin 1)).congr'
    (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [fejerSinCosSum_pi]; ring

/-- Limit at $\pi$: $S_n^{(3)}(\pi) \to -\sin(1) \log 2$ as $n \to \infty$. -/
theorem tendsto_fejerSinCosSum_pi_atTop :
    Tendsto (fun n : ℕ ↦ fejerSinCosSum n π) atTop (𝓝 (-Real.sin 1 * Real.log 2)) := by
  simpa using (isBigO_fejerSinCosSum_pi_sub.trans_tendsto
    tendsto_inv_atTop_nhds_zero_nat).add (tendsto_const_nhds (x := -Real.sin 1 * Real.log 2))

/-- Numerical enclosure $-0.583264 < -\sin(1) \log 2 < -0.583262$. -/
theorem neg_sin_one_mul_log_two_bounds :
    -0.583264 < -Real.sin 1 * Real.log 2 ∧ -Real.sin 1 * Real.log 2 < -0.583262 := by
  have hs := sin_one_tight; have hl1 := Real.log_two_gt_d9; have hl2 := Real.log_two_lt_d9
  constructor <;> nlinarith

private lemma sin_cos_nat_mul_two_pi_div_three (k : ℕ) :
    Real.sin (Real.cos ((k : ℝ) * (2 * π / 3))) =
      if k % 3 = 0 then Real.sin 1 else -Real.sin (1 / 2) := by
  have hdiv := congrArg (fun t : ℕ ↦ (t : ℝ)) (Nat.div_add_mod k 3); push_cast at hdiv
  rw [show (k : ℝ) * (2 * π / 3) = ((k % 3 : ℕ) : ℝ) * (2 * π / 3) + (k / 3 : ℕ) * (2 * π) by
      linear_combination (2 * π / 3) * (-hdiv), (Real.cos_periodic.nat_mul (k / 3)) _]
  have hmod : k % 3 < 3 := Nat.mod_lt k (by decide)
  interval_cases h : k % 3
  · simp
  · simp only [Nat.cast_one, one_mul, one_ne_zero, ↓reduceIte]
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    simp [Real.sin_neg]
  · simp only [Nat.cast_ofNat, OfNat.ofNat_ne_zero, ↓reduceIte]
    rw [show 2 * (2 * π / 3) = π / 3 + π by ring, Real.cos_add_pi, Real.cos_pi_div_three,
      Real.sin_neg]

/-- Harmonic representation
$S_n^{(3)}(\frac{2}{3}\pi) = \frac{1}{3}(\sin(\frac{1}{2}) + \sin 1) H_{\lfloor n/3 \rfloor} -
\sin(\frac{1}{2}) H_n$. -/
theorem fejerSinCosSum_two_pi_div_three_eq_harmonic (n : ℕ) :
    fejerSinCosSum n (2 * π / 3) =
      (1 / 3 : ℝ) * (Real.sin (1 / 2) + Real.sin 1) * (harmonic (n / 3) : ℝ) -
        Real.sin (1 / 2) * (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fejerSinCosSum_succ, ih, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
      show ((n : ℝ) + 1) * (2 * π / 3) = ((n + 1 : ℕ) : ℝ) * (2 * π / 3) by push_cast; rfl,
      sin_cos_nat_mul_two_pi_div_three]
    have hmod : n % 3 < 3 := Nat.mod_lt n (by decide)
    interval_cases hr : n % 3
    · simp only [show (n + 1) % 3 = 1 by omega, show (n + 1) / 3 = n / 3 by omega,
        one_ne_zero, ↓reduceIte]; push_cast; ring
    · simp only [show (n + 1) % 3 = 2 by omega, show (n + 1) / 3 = n / 3 by omega,
        OfNat.ofNat_ne_zero, ↓reduceIte]; push_cast; ring
    · have hn_eq : (n : ℝ) + 1 = 3 * (((n / 3 : ℕ) : ℝ) + 1) := by
        exact_mod_cast (by omega : n + 1 = 3 * (n / 3 + 1))
      rw [show (n + 1) % 3 = 0 by omega, show (n + 1) / 3 = n / 3 + 1 by omega,
        harmonic_succ (n / 3), Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      simp only [↓reduceIte]; push_cast; rw [hn_eq]
      field_simp [(by positivity : ((n / 3 : ℕ) : ℝ) + 1 ≠ 0)]; ring

/-- Digamma representation of $S_n^{(3)}(\frac{2}{3}\pi)$, where $r = n \bmod 3$. -/
theorem fejerSinCosSum_two_pi_div_three_eq_digamma (n : ℕ) :
    fejerSinCosSum n (2 * π / 3) =
      (1 / 3 : ℝ) * (Real.sin (1 / 2) + Real.sin 1) *
          (Real.digamma ((n : ℝ) / 3 + 1 - ((n % 3 : ℕ) : ℝ) / 3) +
            Real.eulerMascheroniConstant) -
        Real.sin (1 / 2) * (Real.digamma (n + 1) + Real.eulerMascheroniConstant) := by
  rw [fejerSinCosSum_two_pi_div_three_eq_harmonic, harmonic_eq_digamma_add_eulerMascheroni,
    harmonic_eq_digamma_add_eulerMascheroni]
  have h := congrArg (fun k : ℕ ↦ (k : ℝ)) (Nat.div_add_mod n 3); push_cast at h
  rw [show ((n / 3 : ℕ) : ℝ) + 1 = (n : ℝ) / 3 + 1 - ((n % 3 : ℕ) : ℝ) / 3 by linarith]

/-- Sharp $O(n^{-1})$ asymptotic expansion of $S_n^{(3)}(\frac{2}{3}\pi)$ with constant term. -/
theorem isBigO_fejerSinCosSum_two_pi_div_three_sub_const :
    (fun n : ℕ ↦ fejerSinCosSum n (2 * π / 3) -
      ((1 / 3 : ℝ) * (Real.sin 1 - 2 * Real.sin (1 / 2)) *
          (Real.log n + Real.eulerMascheroniConstant) -
        (1 / 3 : ℝ) * (Real.sin (1 / 2) + Real.sin 1) * Real.log 3)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ)⁻¹ := by
  have h1 := isBigO_harmonic_sub_log_add_eulerMascheroni.const_mul_left
    ((1 / 3 : ℝ) * (Real.sin 1 - 2 * Real.sin (1 / 2)))
  have h2 := isBigO_fejerCosineSum_two_pi_div_three_sub.const_mul_left
    ((2 / 3 : ℝ) * (Real.sin (1 / 2) + Real.sin 1))
  refine (h1.add h2).congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [fejerSinCosSum_two_pi_div_three_eq_harmonic,
    fejerCosineSum_two_pi_div_three_eq_harmonic_sub]; ring

/-- Bounded deviation $S_n^{(3)}(\frac{2}{3}\pi) -
\frac{1}{3}(\sin 1 - 2\sin\frac{1}{2})\log n = O(1)$ as $n \to \infty$. -/
theorem isBigO_fejerSinCosSum_two_pi_div_three_sub :
    (fun n : ℕ ↦ fejerSinCosSum n (2 * π / 3) -
      (1 / 3 : ℝ) * (Real.sin 1 - 2 * Real.sin (1 / 2)) * Real.log n) =O[atTop]
      fun _ : ℕ ↦ (1 : ℝ) := by
  let c : ℝ := (1 / 3 : ℝ) * (Real.sin 1 - 2 * Real.sin (1 / 2)) * Real.eulerMascheroniConstant -
    (1 / 3 : ℝ) * (Real.sin (1 / 2) + Real.sin 1) * Real.log 3
  have hc : (fun _ : ℕ ↦ c) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) :=
    IsBigO.of_bound |c| (Eventually.of_forall fun _ ↦ by simp)
  refine ((isBigO_fejerSinCosSum_two_pi_div_three_sub_const.trans isBigO_inv_one).add hc).congr'
    (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
  dsimp only [c]; ring

/-- Numerical enclosure $-0.0391268 < \frac{1}{3}(\sin 1 - 2\sin\frac{1}{2}) < -0.0391266$. -/
theorem one_third_sin_one_sub_two_sin_half_bounds :
    -0.0391268 < (1 / 3 : ℝ) * (Real.sin 1 - 2 * Real.sin (1 / 2)) ∧
      (1 / 3 : ℝ) * (Real.sin 1 - 2 * Real.sin (1 / 2)) < -0.0391266 := by
  have := sin_one_tight; have := sin_half_tight; exact ⟨by linarith, by linarith⟩

/-- Asymptotic equivalence $S_n^{(3)}(\frac{2}{3}\pi) \sim
\frac{1}{3}(\sin 1 - 2\sin\frac{1}{2})\log n$ as $n \to \infty$. -/
theorem isEquivalent_fejerSinCosSum_two_pi_div_three_atTop :
    (fun n : ℕ ↦ fejerSinCosSum n (2 * π / 3)) ~[atTop]
      fun n : ℕ ↦ (1 / 3 : ℝ) * (Real.sin 1 - 2 * Real.sin (1 / 2)) * Real.log n := by
  set c : ℝ := (1 / 3 : ℝ) * (Real.sin 1 - 2 * Real.sin (1 / 2))
  have hc_neg : c < 0 := one_third_sin_one_sub_two_sin_half_bounds.2.trans (by norm_num)
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hnorm : Tendsto (fun n : ℕ ↦ ‖c * Real.log n‖) atTop atTop := by
    refine (hlog.const_mul_atTop (abs_pos.mpr hc_neg.ne)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs, abs_mul c (Real.log n),
      abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hn))]
  exact (isBigO_fejerSinCosSum_two_pi_div_three_sub.trans_isLittleO
    (isLittleO_const_left.mpr (Or.inr hnorm))).isEquivalent

/-- Negative spike divergence: $S_n^{(3)}(\frac{2}{3}\pi) \to -\infty$ as $n \to \infty$. -/
theorem tendsto_fejerSinCosSum_two_pi_div_three_atBot :
    Tendsto (fun n : ℕ ↦ fejerSinCosSum n (2 * π / 3)) atTop atBot := by
  have hbot : Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) * (Real.sin 1 - 2 * Real.sin (1 / 2)) *
      Real.log n) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp ((Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop
      (neg_pos.mpr (one_third_sin_one_sub_two_sin_half_bounds.2.trans (by norm_num))))).congr
      fun n ↦ by dsimp [Function.comp_apply]; ring
  exact isEquivalent_fejerSinCosSum_two_pi_div_three_atTop.symm.tendsto_atBot hbot

/-! ### Bessel-series splitting at `2π/3`, Erratum #3, and spikes at `2aπ/5`, `2aπ/7` -/

/-- Exact Bessel-series decomposition at $x = \frac{2}{3}\pi$. -/
theorem fejerSinCosSum_two_pi_div_three_eq_besselJ (n : ℕ) :
    fejerSinCosSum n (2 * π / 3) =
      -(2 * ∑' j : ℕ, (-1 : ℝ) ^ j * besselJ (6 * j + 3) 1) * (harmonic n : ℝ) +
        2 * fejerCosineSum n (2 * π / 3) *
          ∑' j : ℕ, (-1 : ℝ) ^ j * (besselJ (6 * j + 1) 1 + besselJ (6 * j + 5) 1) := by
  let g : ℕ → ℝ := fun r ↦
    2 * (-1 : ℝ) ^ r * besselJ (2 * r + 1) 1 * fejerCosineSum n ((2 * r + 1) * (2 * π / 3))
  have hs := hasSum_fejerSinCosSum_besselJ n (2 * π / 3)
  rw [← hs.tsum_eq, tsum_split_mod hs.summable (p := 3) (by decide), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hs0 : (∑' j : ℕ, g (3 * j + 0)) = (2 * fejerCosineSum n (2 * π / 3)) *
      ∑' j : ℕ, (-1 : ℝ) ^ j * besselJ (6 * j + 1) 1 := by
    rw [← tsum_mul_left]; refine tsum_congr fun j ↦ ?_; dsimp [g]; push_cast
    rw [show (2 * (3 * (j : ℝ)) + 1) * (2 * π / 3) =
        2 * π / 3 + ((2 * j : ℕ) : ℝ) * (2 * π) by push_cast; ring,
      (fejerCosineSum_periodic n).nat_mul (2 * j),
      show (-1 : ℝ) ^ (3 * j) = (-1 : ℝ) ^ j by rw [pow_mul]; norm_num,
      show (2 : ℝ) * (3 * (j : ℝ)) + 1 = 6 * (j : ℝ) + 1 by ring]; ring
  have hs1 : (∑' j : ℕ, g (3 * j + 1)) =
      -(2 * ∑' j : ℕ, (-1 : ℝ) ^ j * besselJ (6 * j + 3) 1) * (harmonic n : ℝ) := by
    rw [show -(2 * ∑' j : ℕ, (-1 : ℝ) ^ j * besselJ (6 * j + 3) 1) * (harmonic n : ℝ) =
        ∑' j : ℕ, (-2 * (harmonic n : ℝ)) * ((-1 : ℝ) ^ j * besselJ (6 * j + 3) 1) by
      rw [tsum_mul_left]; ring]
    refine tsum_congr fun j ↦ ?_; dsimp [g]
    have h1 := fejerCosineSum_odd_mul_two_pi_div 3 1 1 j n (by decide)
    simp only [Nat.cast_one, mul_one] at h1; push_cast at h1 ⊢
    rw [h1, neg_one_pow_odd_mul_add 3 1 j (by decide), pow_one,
      show (2 : ℝ) * (3 * (j : ℝ) + 1) + 1 = (6 : ℝ) * j + 3 by ring]; ring
  have hs2 : (∑' j : ℕ, g (3 * j + 2)) = (2 * fejerCosineSum n (2 * π / 3)) *
      ∑' j : ℕ, (-1 : ℝ) ^ j * besselJ (6 * j + 5) 1 := by
    rw [← tsum_mul_left]; refine tsum_congr fun j ↦ ?_; dsimp [g]; push_cast
    rw [show (2 * (3 * (j : ℝ) + 2) + 1) * (2 * π / 3) =
        (2 * π - 2 * π / 3) + ((2 * j + 1 : ℕ) : ℝ) * (2 * π) by push_cast; ring,
      (fejerCosineSum_periodic n).nat_mul (2 * j + 1), fejerCosineSum_two_pi_sub,
      neg_one_pow_odd_mul_add 3 2 j (by decide), show (-1 : ℝ) ^ 2 = 1 by norm_num, one_mul,
      show (2 : ℝ) * (3 * (j : ℝ) + 2) + 1 = (6 : ℝ) * j + 5 by ring]; ring
  have h1 := (summable_alternating_besselJ_arith_one (a := 6) (by decide) 1).hasSum
  have h5 := (summable_alternating_besselJ_arith_one (a := 6) (by decide) 5).hasSum
  push_cast at h1 h5
  have h15 : ∑' j : ℕ, (-1 : ℝ) ^ j * (besselJ (6 * j + 1) 1 + besselJ (6 * j + 5) 1) =
      (∑' j : ℕ, (-1 : ℝ) ^ j * besselJ (6 * j + 1) 1) +
        ∑' j : ℕ, (-1 : ℝ) ^ j * besselJ (6 * j + 5) 1 :=
    (tsum_congr fun j ↦ by ring).trans (h1.add h5).tsum_eq
  rw [hs0, hs1, hs2, h15]; ring

/-- Leading harmonic asymptotic at $x = \frac{2}{3}\pi$:
$S_n^{(3)}(\frac{2}{3}\pi) + 2 H_n \sum_{j=0}^\infty (-1)^j J_{6j+3}(1) = O(1)$. -/
theorem isBigO_fejerSinCosSum_two_pi_div_three_add_two_mul_harmonic :
    (fun n : ℕ ↦ fejerSinCosSum n (2 * π / 3) +
      (2 * ∑' j : ℕ, (-1 : ℝ) ^ j * besselJ (6 * j + 3) 1) * (harmonic n : ℝ)) =O[atTop]
      fun _ : ℕ ↦ (1 : ℝ) :=
  (isBigO_fejerSinCosSum_odd_spike (p := 3) (q := 1) (a := 1) rfl (by decide)).congr'
    (Eventually.of_forall fun _ ↦ by norm_num) EventuallyEq.rfl

/-- Exact Jacobi–Anger identity linking the period-$6$ Bessel spike constant to elementary trig
values: $2\sum_{j=0}^\infty (-1)^j J_{6j+3}(1) = -\frac{1}{3}(\sin 1 - 2\sin\frac{1}{2})$. -/
theorem two_mul_tsum_alternating_besselJ_six_add_three_eq :
    2 * ∑' j : ℕ, (-1 : ℝ) ^ j * besselJ (6 * j + 3) 1 =
      -(1 / 3 : ℝ) * (Real.sin 1 - 2 * Real.sin (1 / 2)) := by
  have hs0 := hasSum_besselJ_odd_cos 1 0
  have hs23 := hasSum_besselJ_odd_cos 1 (2 * π / 3)
  have hcos_half : Real.cos (2 * π / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  simp only [mul_zero, Real.cos_zero, mul_one] at hs0
  simp only [hcos_half, mul_neg, Real.sin_neg] at hs23
  have hcomb := (hs0.add (hs23.mul_left 2)).mul_left (1 / 3 : ℝ)
  let F : ℕ → ℝ := fun r ↦ (1 / 3 : ℝ) * (2 * (-1 : ℝ) ^ r * besselJ (2 * r + 1) 1 +
    2 * (2 * (-1 : ℝ) ^ r * besselJ (2 * r + 1) 1 * Real.cos ((2 * r + 1) * (2 * π / 3))))
  have hsplit := tsum_split_mod hcomb.summable (p := 3) (by decide)
  change ∑' r, F r = ∑ r ∈ Finset.range 3, ∑' j : ℕ, F (3 * j + r) at hsplit
  rw [hcomb.tsum_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsplit
  have hz0 : ∀ j : ℕ, F (3 * j + 0) = 0 := fun j ↦ by
    dsimp [F]; push_cast
    rw [show (2 * (3 * (j : ℝ)) + 1) * (2 * π / 3) = 2 * π / 3 + ((2 * j : ℕ) : ℝ) * (2 * π) by
        push_cast; ring, Real.cos_periodic.nat_mul (2 * j), hcos_half]; ring
  have hz2 : ∀ j : ℕ, F (3 * j + 2) = 0 := fun j ↦ by
    dsimp [F]; push_cast
    rw [show (2 * (3 * (j : ℝ) + 2) + 1) * (2 * π / 3) =
        -(2 * π / 3) + ((2 * j + 2 : ℕ) : ℝ) * (2 * π) by push_cast; ring,
      Real.cos_periodic.nat_mul (2 * j + 2), Real.cos_neg, hcos_half]; ring
  have ho1 : ∀ j : ℕ, F (3 * j + 1) = -(2 * ((-1 : ℝ) ^ j * besselJ (6 * j + 3) 1)) := fun j ↦ by
    dsimp [F]; push_cast
    rw [show (2 * (3 * (j : ℝ) + 1) + 1) * (2 * π / 3) = ((2 * j + 1 : ℕ) : ℝ) * (2 * π) by
        push_cast; ring, Real.cos_nat_mul_two_pi, neg_one_pow_odd_mul_add 3 1 j (by decide),
      pow_one, show (2 : ℝ) * (3 * (j : ℝ) + 1) + 1 = (6 : ℝ) * j + 3 by ring]; ring
  simp_rw [hz0, hz2, ho1, tsum_zero, zero_add, add_zero, tsum_neg, tsum_mul_left] at hsplit
  linarith

/-- Erratum #3 comparison theorem contrasting $-2\sum_{j=0}^\infty (-1)^j J_{6j+3}(1)$ with the
value $-2\sum_{j=0}^\infty (-1)^j J_{2j+3}(1)$ displayed in `FejerSums.tex` line 348. -/
theorem neg_two_mul_tsum_alternating_besselJ_six_add_three_lt_two_add_three :
    -(2 * ∑' j : ℕ, (-1 : ℝ) ^ j * besselJ (6 * j + 3) 1) < -0.0391266 ∧
      -0.0386303 < -(2 * ∑' j : ℕ, (-1 : ℝ) ^ j * besselJ (2 * j + 3) 1) ∧
      -(2 * ∑' j : ℕ, (-1 : ℝ) ^ j * besselJ (6 * j + 3) 1) <
        -(2 * ∑' j : ℕ, (-1 : ℝ) ^ j * besselJ (2 * j + 3) 1) := by
  have := two_mul_tsum_alternating_besselJ_six_add_three_bounds
  have := two_mul_tsum_alternating_besselJ_two_add_three_bounds
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Positive spike asymptotic at $x = \frac{2}{5}\pi$. -/
theorem isBigO_fejerSinCosSum_two_pi_div_five_sub :
    (fun n : ℕ ↦ fejerSinCosSum n (2 * π / 5) -
      (2 * ∑' j : ℕ, (-1 : ℝ) ^ j * besselJ (10 * j + 5) 1) * (harmonic n : ℝ)) =O[atTop]
      fun _ : ℕ ↦ (1 : ℝ) :=
  (isBigO_fejerSinCosSum_odd_spike (p := 5) (q := 2) (a := 1) rfl (by decide)).congr'
    (Eventually.of_forall fun _ ↦ by norm_num) EventuallyEq.rfl

/-- Positive spike asymptotic at $x = \frac{4}{5}\pi$. -/
theorem isBigO_fejerSinCosSum_four_pi_div_five_sub :
    (fun n : ℕ ↦ fejerSinCosSum n (4 * π / 5) -
      (2 * ∑' j : ℕ, (-1 : ℝ) ^ j * besselJ (10 * j + 5) 1) * (harmonic n : ℝ)) =O[atTop]
      fun _ : ℕ ↦ (1 : ℝ) :=
  (isBigO_fejerSinCosSum_odd_spike (p := 5) (q := 2) (a := 2) rfl (by decide)).congr'
    (Eventually.of_forall fun _ ↦ by norm_num) EventuallyEq.rfl

/-- Positive spike divergence at $x = \frac{2}{5}\pi$: $S_n^{(3)}(\frac{2}{5}\pi) \to +\infty$. -/
theorem tendsto_fejerSinCosSum_two_pi_div_five_atTop :
    Tendsto (fun n : ℕ ↦ fejerSinCosSum n (2 * π / 5)) atTop atTop :=
  tendsto_atTop_of_sub_mul_harmonic
    (two_mul_tsum_alternating_besselJ_ten_add_five_bounds.1.trans' (by norm_num))
    isBigO_fejerSinCosSum_two_pi_div_five_sub

/-- Positive spike divergence at $x = \frac{4}{5}\pi$: $S_n^{(3)}(\frac{4}{5}\pi) \to +\infty$. -/
theorem tendsto_fejerSinCosSum_four_pi_div_five_atTop :
    Tendsto (fun n : ℕ ↦ fejerSinCosSum n (4 * π / 5)) atTop atTop :=
  tendsto_atTop_of_sub_mul_harmonic
    (two_mul_tsum_alternating_besselJ_ten_add_five_bounds.1.trans' (by norm_num))
    isBigO_fejerSinCosSum_four_pi_div_five_sub

/-- Negative spike asymptotic at $x = \frac{2a}{7}\pi$ for $a \in \{1, 2, 3\}$. -/
theorem isBigO_fejerSinCosSum_mul_pi_div_seven_add {a : ℕ} (ha1 : 1 ≤ a) (ha3 : a ≤ 3) :
    (fun n : ℕ ↦ fejerSinCosSum n (2 * (a : ℝ) * π / 7) +
      (2 * ∑' j : ℕ, (-1 : ℝ) ^ j * besselJ (14 * j + 7) 1) * (harmonic n : ℝ)) =O[atTop]
      fun _ : ℕ ↦ (1 : ℝ) :=
  (isBigO_fejerSinCosSum_odd_spike (p := 7) (q := 3) (a := a) rfl
    (by interval_cases a <;> decide)).congr'
    (Eventually.of_forall fun _ ↦ by norm_num) EventuallyEq.rfl

/-- Negative spike divergence at $x = \frac{2a}{7}\pi$ for $a \in \{1, 2, 3\}$. -/
theorem tendsto_fejerSinCosSum_mul_pi_div_seven_atBot {a : ℕ} (ha1 : 1 ≤ a) (ha3 : a ≤ 3) :
    Tendsto (fun n : ℕ ↦ fejerSinCosSum n (2 * (a : ℝ) * π / 7)) atTop atBot := by
  have hneg : (fun n : ℕ ↦ -fejerSinCosSum n (2 * (a : ℝ) * π / 7) -
      (2 * ∑' j : ℕ, (-1 : ℝ) ^ j * besselJ (14 * j + 7) 1) * (harmonic n : ℝ)) =O[atTop]
      fun _ : ℕ ↦ (1 : ℝ) :=
    (isBigO_fejerSinCosSum_mul_pi_div_seven_add ha1 ha3).neg_left.congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl
  exact (tendsto_neg_atTop_atBot.comp (tendsto_atTop_of_sub_mul_harmonic
    (mul_pos two_pos (tsum_alternating_besselJ_arith_pos (a := 14) (by decide) 7)) hneg)).congr
    fun _ ↦ by simp

end Papers.arxiv_2012_01423

end
