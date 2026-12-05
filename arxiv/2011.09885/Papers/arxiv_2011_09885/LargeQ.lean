/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Barron, "An L^4 Maximal Estimate for
   Quadratic Weyl Sums", arXiv:2011.09885v4, https://arxiv.org/abs/2011.09885, DOI:
   https://doi.org/10.1093/imrn/rnab182. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GaussSum.GeneralQuadratic
public import Papers.arxiv_2011_09885.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Large-$q$ Congruence Decomposition, Periodicity Folding, and Parabolic Rescaling

This module formalizes Section 2.3 of Alex Barron,
*An $L^4$ maximal estimate for quadratic Weyl sums* (`arXiv:2011.09885v4`):

1. **Congruence decomposition and cross-phase error (displays (2.10)–(2.12))**:
   `Papers.arxiv_2011_09885.quadWeylSum_congruence_decomp`.
2. **Weyl outer-factor bound and $L^4$ reduction on $X_q$ (display (2.13))**:
   `Papers.arxiv_2011_09885.integral_quadWeylSum_pow_four_largeq_le`.
3. **Greedy interval coloring, periodicity folding (Lemma 2.4), and parabolic rescaling
   (displays (2.16)–(2.18))**:
   `Papers.arxiv_2011_09885.qPeriod_folding_lemma` and
   `Papers.arxiv_2011_09885.largeq_single_q_L4_le`.

## Main declarations

* `Papers.arxiv_2011_09885.quadWeylSum_congruence_decomp`.
* `Papers.arxiv_2011_09885.integral_quadWeylSum_pow_four_largeq_le`.
* `Papers.arxiv_2011_09885.qPeriod_folding_lemma`.
* `Papers.arxiv_2011_09885.largeq_single_q_L4_le`.

## Source correspondence

`main.tex`:
* Displays (2.10)–(2.12): `quadWeylSum_congruence_decomp`.
* Displays (2.13)–(2.14): `integral_quadWeylSum_pow_four_largeq_le`.
* Lemma 2.4 and displays (2.15)–(2.18): `qPeriod_folding_lemma`, `largeq_single_q_L4_le`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set GaussSum
open scoped ENNReal Real

namespace Papers.arxiv_2011_09885

/-! ### Part 1: Congruence Decomposition and Cross-Phase Error (`eq:decomp`, `eq:error`) -/

private lemma norm_exp_two_pi_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) - 1‖ ≤ 2 * Real.pi * |θ| := by
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) =
      Complex.I * ((2 * Real.pi * θ : ℝ) : ℂ) := by push_cast; ring
  rw [harg, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg zero_le_two]
  have hsin : |Real.sin (2 * Real.pi * θ / 2)| ≤ |2 * Real.pi * θ / 2| := Real.abs_sin_le_abs
  calc
    2 * |Real.sin (2 * Real.pi * θ / 2)| ≤ 2 * |2 * Real.pi * θ / 2| :=
        mul_le_mul_of_nonneg_left hsin zero_le_two
    _ = 2 * Real.pi * |θ| := by
        rw [show 2 * Real.pi * θ / 2 = Real.pi * θ by ring, abs_mul,
          abs_of_pos Real.pi_pos]
        ring

private lemma norm_exp_two_pi_I_mul_eq_one (θ : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))‖ = 1 := by
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) =
      ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma sum_Icc_mul_q_split {q K : ℕ} (hq : 1 ≤ q) (f : ℕ → ℂ) :
    ∑ l ∈ Finset.Icc 1 K, ∑ r ∈ Finset.Icc 1 q, f (l * q + r) =
      ∑ n ∈ Finset.Icc (q + 1) (K * q + q), f n := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun p _ ↦ p.1 * q + p.2)
    (fun n _ ↦ ((n - 1) / q, (n - 1) % q + 1)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hl, hr⟩
    rw [Finset.mem_Icc] at hl hr ⊢
    constructor
    · have : 1 * q ≤ p.1 * q := Nat.mul_le_mul_right q hl.1
      omega
    · have : p.1 * q ≤ K * q := Nat.mul_le_mul_right q hl.2
      omega
  · intro n hn
    rw [Finset.mem_Icc] at hn
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    have hmul : K * q = q * K := Nat.mul_comm K q
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact Nat.le_div_iff_mul_le hq |>.mpr (by omega)
    · rw [Nat.div_le_iff_le_mul_add_pred hq]
      omega
    · omega
    · have hmod := Nat.mod_lt (n - 1) hq
      omega
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨_, hr⟩
    rw [Finset.mem_Icc] at hr
    have hmul : p.1 * q = q * p.1 := Nat.mul_comm p.1 q
    ext
    · have h1 : p.1 * q + p.2 - 1 = q * p.1 + (p.2 - 1) := by omega
      rw [h1, Nat.mul_add_div hq, Nat.div_eq_of_lt (by omega), add_zero]
    · have h1 : p.1 * q + p.2 - 1 = q * p.1 + (p.2 - 1) := by omega
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
  · intro n hn
    rw [Finset.mem_Icc] at hn
    have hdm := Nat.div_add_mod (n - 1) q
    have hmul : ((n - 1) / q) * q = q * ((n - 1) / q) := Nat.mul_comm _ q
    dsimp only
    omega
  · intro _ _; rfl

/-- **Congruence decomposition and cross-phase error (`eq:decomp`, `eq:error`, `eq:mainDecomp`)**:
for any `N : ℕ`, `1 ≤ q`, `a : ℤ`, `0 ≤ R`, and `x, t : ℝ` with `|t - a / q| ≤ R / q`,
`‖W_N(x, t) - W_q(x, t) * W_{N / q}(q x, q² t)‖ ≤ 2 q + 4 π N² R`. -/
theorem quadWeylSum_congruence_decomp {N q : ℕ} (hq : 1 ≤ q) {a : ℤ} {R : ℝ} (hR : 0 ≤ R)
    {x t : ℝ} (ht : |t - (a : ℝ) / (q : ℝ)| ≤ R / (q : ℝ)) :
    ‖quadWeylSum N x t -
        quadWeylSum q x t * quadWeylSum (N / q) ((q : ℝ) * x) ((q : ℝ) ^ 2 * t)‖ ≤
      2 * (q : ℝ) + 4 * Real.pi * (N : ℝ) ^ 2 * R := by
  let K : ℕ := N / q
  let f : ℕ → ℂ := fun n ↦
    Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ) + (n : ℂ) ^ 2 * (t : ℂ)))
  let S : ℂ := ∑ l ∈ Finset.Icc 1 K, ∑ r ∈ Finset.Icc 1 q, f (l * q + r)
  have hS_head : ‖quadWeylSum N x t - S‖ ≤ 2 * (q : ℝ) := by
    by_cases hK0 : K = 0
    · have hlt : N < q := (Nat.div_eq_zero_iff.mp hK0).resolve_left (by omega)
      have hS0 : S = 0 := by
        dsimp [S]; rw [hK0, show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty]
      rw [hS0, sub_zero]
      refine (norm_quadWeylSum_le N x t).trans ?_
      have hNq : (N : ℝ) ≤ (q : ℝ) := by exact_mod_cast hlt.le
      linarith [Nat.cast_nonneg (α := ℝ) q]
    · have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK0
      have hqN : q ≤ N := calc
        q = 1 * q := (one_mul q).symm
        _ ≤ K * q := Nat.mul_le_mul_right q hK1
        _ ≤ N := Nat.div_mul_le_self N q
      have hKN_lt : N < K * q + q := by
        have hdm := Nat.div_add_mod N q
        have hm := Nat.mod_lt N hq
        have hmul : K * q = q * (N / q) := by dsimp [K]; exact Nat.mul_comm _ q
        omega
      have hKqN : K * q ≤ N := Nat.div_mul_le_self N q
      have hS_eq : S = ∑ n ∈ Finset.Icc (q + 1) (K * q + q), f n :=
        sum_Icc_mul_q_split hq f
      have hw_split : quadWeylSum N x t =
          (∑ n ∈ Finset.Icc 1 q, f n) + ∑ n ∈ Finset.Icc (q + 1) N, f n := by
        rw [quadWeylSum_def]
        have hu : Finset.Icc 1 N = Finset.Icc 1 q ∪ Finset.Icc (q + 1) N := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 1 q) (Finset.Icc (q + 1) N) := by
          rw [Finset.disjoint_left]; intro n h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
        rw [hu, Finset.sum_union hdisj]
      have hS_split : S =
          (∑ n ∈ Finset.Icc (q + 1) N, f n) + ∑ n ∈ Finset.Icc (N + 1) (K * q + q), f n := by
        rw [hS_eq]
        have hu : Finset.Icc (q + 1) (K * q + q) =
            Finset.Icc (q + 1) N ∪ Finset.Icc (N + 1) (K * q + q) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc (q + 1) N) (Finset.Icc (N + 1) (K * q + q)) := by
          rw [Finset.disjoint_left]; intro n h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
        rw [hu, Finset.sum_union hdisj]
      have hdiff : quadWeylSum N x t - S =
          (∑ n ∈ Finset.Icc 1 q, f n) - ∑ n ∈ Finset.Icc (N + 1) (K * q + q), f n := by
        rw [hw_split, hS_split]; ring
      rw [hdiff]
      have hfn (n : ℕ) : ‖f n‖ = 1 := by
        dsimp [f]
        rw [show ((n : ℂ) * (x : ℂ) + (n : ℂ) ^ 2 * (t : ℂ)) =
            (((n : ℝ) * x + (n : ℝ) ^ 2 * t : ℝ) : ℂ) by push_cast; ring]
        exact norm_exp_two_pi_I_mul_eq_one ((n : ℝ) * x + (n : ℝ) ^ 2 * t)
      have hb1 : ‖∑ n ∈ Finset.Icc 1 q, f n‖ ≤ (q : ℝ) := by
        refine (norm_sum_le _ _).trans_eq ?_
        simp_rw [hfn, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
        congr 1
      have hb2 : ‖∑ n ∈ Finset.Icc (N + 1) (K * q + q), f n‖ ≤ (q : ℝ) := by
        refine (norm_sum_le _ _).trans ?_
        simp_rw [hfn, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
        exact_mod_cast (show K * q + q + 1 - (N + 1) ≤ q by omega)
      exact (norm_sub_le _ _).trans (by linarith)
  have hprod_eq : quadWeylSum q x t * quadWeylSum K ((q : ℝ) * x) ((q : ℝ) ^ 2 * t) =
      ∑ l ∈ Finset.Icc 1 K, ∑ r ∈ Finset.Icc 1 q,
        Complex.exp (2 * Real.pi * Complex.I *
          (((l * q + r : ℕ) : ℂ) * (x : ℂ) +
            (((l : ℂ) * (q : ℂ)) ^ 2 + (r : ℂ) ^ 2) * (t : ℂ))) := by
    rw [quadWeylSum_def, quadWeylSum_def, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hS_phase :
      ‖S - quadWeylSum q x t * quadWeylSum K ((q : ℝ) * x) ((q : ℝ) ^ 2 * t)‖ ≤
        4 * Real.pi * (N : ℝ) ^ 2 * R := by
    rw [hprod_eq]
    dsimp [S]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ l ∈ Finset.Icc 1 K,
        ‖∑ r ∈ Finset.Icc 1 q, f (l * q + r) -
          ∑ r ∈ Finset.Icc 1 q, Complex.exp (2 * Real.pi * Complex.I *
            (((l * q + r : ℕ) : ℂ) * (x : ℂ) +
              (((l : ℂ) * (q : ℂ)) ^ 2 + (r : ℂ) ^ 2) * (t : ℂ)))‖ ≤
          (q : ℝ) * (4 * Real.pi * (N : ℝ) * R) := by
      intro l hl
      rw [Finset.mem_Icc] at hl
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hinner : ∀ r ∈ Finset.Icc 1 q,
          ‖f (l * q + r) - Complex.exp (2 * Real.pi * Complex.I *
            (((l * q + r : ℕ) : ℂ) * (x : ℂ) +
              (((l : ℂ) * (q : ℂ)) ^ 2 + (r : ℂ) ^ 2) * (t : ℂ)))‖ ≤
            4 * Real.pi * (N : ℝ) * R := by
        intro r hr
        rw [Finset.mem_Icc] at hr
        let g : ℂ := Complex.exp (2 * Real.pi * Complex.I *
          (((l * q + r : ℕ) : ℂ) * (x : ℂ) +
            (((l : ℂ) * (q : ℂ)) ^ 2 + (r : ℂ) ^ 2) * (t : ℂ)))
        let θ : ℝ := 2 * (r : ℝ) * (l : ℝ) * (q : ℝ) * (t - (a : ℝ) / (q : ℝ))
        let w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))
        have hfac : f (l * q + r) = g * w := by
          dsimp [f, g, w, θ]
          have hmod_int : Complex.exp (2 * Real.pi * Complex.I *
              ((((2 * r * l : ℕ) : ℤ) * a : ℤ) : ℂ)) = 1 := by
            have := Complex.exp_int_mul_two_pi_mul_I ((2 * r * l : ℕ) * a : ℤ)
            simpa [mul_comm, mul_assoc, mul_left_comm] using this
          rw [← Complex.exp_add]
          calc
            Complex.exp (2 * Real.pi * Complex.I *
                (((l * q + r : ℕ) : ℂ) * (x : ℂ) +
                  ((l * q + r : ℕ) : ℂ) ^ 2 * (t : ℂ)))
                = Complex.exp (2 * Real.pi * Complex.I *
                    (((l * q + r : ℕ) : ℂ) * (x : ℂ) +
                      (((l : ℂ) * (q : ℂ)) ^ 2 + (r : ℂ) ^ 2) * (t : ℂ)) +
                    2 * Real.pi * Complex.I *
                      ((2 * (r : ℝ) * (l : ℝ) * (q : ℝ) *
                        (t - (a : ℝ) / (q : ℝ)) : ℝ) : ℂ)) *
                    Complex.exp (2 * Real.pi * Complex.I *
                      ((((2 * r * l : ℕ) : ℤ) * a : ℤ) : ℂ)) := by
                  rw [← Complex.exp_add]
                  congr 1
                  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                  push_cast
                  field_simp [hq0]
                  ring
            _ = Complex.exp (2 * Real.pi * Complex.I *
                    (((l * q + r : ℕ) : ℂ) * (x : ℂ) +
                      (((l : ℂ) * (q : ℂ)) ^ 2 + (r : ℂ) ^ 2) * (t : ℂ)) +
                    2 * Real.pi * Complex.I *
                      ((2 * (r : ℝ) * (l : ℝ) * (q : ℝ) *
                        (t - (a : ℝ) / (q : ℝ)) : ℝ) : ℂ)) := by
                  rw [hmod_int, mul_one]
        have hg_norm : ‖g‖ = 1 := by
          dsimp [g]
          rw [show (((l * q + r : ℕ) : ℂ) * (x : ℂ) +
              (((l : ℂ) * (q : ℂ)) ^ 2 + (r : ℂ) ^ 2) * (t : ℂ)) =
              ((((l * q + r : ℕ) : ℝ) * x + (((l : ℝ) * (q : ℝ)) ^ 2 + (r : ℝ) ^ 2) * t : ℝ) : ℂ) by
            push_cast; ring]
          exact norm_exp_two_pi_I_mul_eq_one _
        change ‖f (l * q + r) - g‖ ≤ 4 * Real.pi * (N : ℝ) * R
        rw [hfac, show g * w - g = g * (w - 1) by ring, norm_mul, hg_norm, one_mul]
        refine (norm_exp_two_pi_I_mul_sub_one_le θ).trans ?_
        have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
        have hlq_le : (l : ℝ) * (q : ℝ) ≤ (N : ℝ) := by
          have : l * q ≤ N := (Nat.mul_le_mul_right q hl.2).trans (Nat.div_mul_le_self N q)
          exact_mod_cast this
        have hr_le : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hr.2
        calc
          2 * Real.pi * |θ|
              = 2 * Real.pi * (2 * (r : ℝ) * ((l : ℝ) * (q : ℝ)) *
                  |t - (a : ℝ) / (q : ℝ)|) := by
                dsimp [θ]
                rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg zero_le_two,
                  abs_of_nonneg (Nat.cast_nonneg r), abs_of_nonneg (Nat.cast_nonneg l),
                  abs_of_nonneg hq_pos.le]
                ring
          _ ≤ 2 * Real.pi * (2 * (q : ℝ) * (N : ℝ) * (R / (q : ℝ))) := by gcongr
          _ = 4 * Real.pi * (N : ℝ) * R := by field_simp [hq_pos.ne']; ring
      refine (Finset.sum_le_sum hinner).trans_eq ?_
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show q + 1 - 1 = q by omega]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel K 1]
    have hKq : (K : ℝ) * (q : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Nat.div_mul_le_self N q : K * q ≤ N)
    calc
      (K : ℝ) * ((q : ℝ) * (4 * Real.pi * (N : ℝ) * R))
          = ((K : ℝ) * (q : ℝ)) * (4 * Real.pi * (N : ℝ) * R) := by ring
      _ ≤ (N : ℝ) * (4 * Real.pi * (N : ℝ) * R) :=
          mul_le_mul_of_nonneg_right hKq (by positivity)
      _ = 4 * Real.pi * (N : ℝ) ^ 2 * R := by ring
  have hsplit :
      quadWeylSum N x t - quadWeylSum q x t * quadWeylSum K ((q : ℝ) * x) ((q : ℝ) ^ 2 * t) =
      (quadWeylSum N x t - S) +
        (S - quadWeylSum q x t * quadWeylSum K ((q : ℝ) * x) ((q : ℝ) ^ 2 * t)) := by ring
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hS_head hS_phase)

/-! ### Part 2: Single-`q` $L^4$ Reduction (`eq:qContribution`) -/

private lemma pow_four_add_le (a b : ℝ) :
    (a + b) ^ 4 ≤ 8 * a ^ 4 + 8 * b ^ 4 := by
  have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h2 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  have h3 : (a + b) ^ 4 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 := by
    have : (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
    rw [this]
    exact pow_le_pow_left₀ (sq_nonneg _) h1 2
  nlinarith

/-- **Single-`q` large-`q` $L^4$ integral bound (`eq:qContribution`)**:
on any axis-parallel rectangle `Q` whose time projection lies within `min (R / q) (1 / q²)` of a
reduced fraction `a / q` (`1 ≤ q`, `Nat.Coprime a.natAbs q`),
`∫_Q ‖W_N‖^4 ≤ 5000 q² (1 + log q)² ∫_Q ‖W_{N/q}(q x, q² t)‖^4 + 8 (2 q + 4 π N² R)^4 vol(Q)`. -/
theorem integral_quadWeylSum_pow_four_largeq_le {N q : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (ha : Nat.Coprime a.natAbs q) {R : ℝ} (hR : 0 ≤ R) {Q : Set (ℝ × ℝ)} {dx dt : ℝ}
    (hQ : IsAxisParallelRect Q dx dt)
    (ht_R : ∀ p ∈ Q, |p.2 - (a : ℝ) / (q : ℝ)| ≤ R / (q : ℝ))
    (ht_sq : ∀ p ∈ Q, |p.2 - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 ≤
      5000 * (q : ℝ) ^ 2 * (1 + Real.log (q : ℝ)) ^ 2 *
          (∫ p in Q, ‖quadWeylSum (N / q) ((q : ℝ) * p.1) ((q : ℝ) ^ 2 * p.2)‖ ^ 4) +
        8 * (2 * (q : ℝ) + 4 * Real.pi * (N : ℝ) ^ 2 * R) ^ 4 * volume.real Q := by
  have hcomp : IsCompact Q := by
    rcases hQ with ⟨x₀, t₀, rfl⟩
    exact isCompact_Icc.prod isCompact_Icc
  have hmeas : MeasurableSet Q := hQ.measurableSet
  have hvol_fin : volume Q ≠ ⊤ := hcomp.measure_lt_top.ne
  have hcont_lhs : Continuous (fun p : ℝ × ℝ ↦ ‖quadWeylSum N p.1 p.2‖ ^ 4) :=
    ((continuous_quadWeylSum N).norm).pow 4
  have hcont_rhs : Continuous (fun p : ℝ × ℝ ↦
      ‖quadWeylSum (N / q) ((q : ℝ) * p.1) ((q : ℝ) ^ 2 * p.2)‖ ^ 4) :=
    (((continuous_quadWeylSum (N / q)).comp
      (Continuous.prodMk (continuous_const.mul continuous_fst)
        (continuous_const.mul continuous_snd))).norm).pow 4
  let Cw : ℝ := 5000 * (q : ℝ) ^ 2 * (1 + Real.log (q : ℝ)) ^ 2
  let Ce : ℝ := 8 * (2 * (q : ℝ) + 4 * Real.pi * (N : ℝ) ^ 2 * R) ^ 4
  have hpt : ∀ p ∈ Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 ≤
      Cw * ‖quadWeylSum (N / q) ((q : ℝ) * p.1) ((q : ℝ) ^ 2 * p.2)‖ ^ 4 + Ce := by
    intro p hp
    have hdec := quadWeylSum_congruence_decomp (N := N) hq hR (x := p.1) (ht_R p hp)
    have hweyl := norm_quadWeylSum_self_le_of_rat_approx hq ha p.1 (ht_sq p hp)
    have htri : ‖quadWeylSum N p.1 p.2‖ ≤
        5 * Real.sqrt ((q : ℝ) * (1 + Real.log (q : ℝ))) *
          ‖quadWeylSum (N / q) ((q : ℝ) * p.1) ((q : ℝ) ^ 2 * p.2)‖ +
        (2 * (q : ℝ) + 4 * Real.pi * (N : ℝ) ^ 2 * R) := by
      have h1 := norm_sub_norm_le (quadWeylSum N p.1 p.2)
        (quadWeylSum q p.1 p.2 * quadWeylSum (N / q) ((q : ℝ) * p.1) ((q : ℝ) ^ 2 * p.2))
      rw [norm_mul] at h1
      have h2 := mul_le_mul_of_nonneg_right hweyl
        (norm_nonneg (quadWeylSum (N / q) ((q : ℝ) * p.1) ((q : ℝ) ^ 2 * p.2)))
      linarith
    have h4 := (pow_le_pow_left₀ (norm_nonneg _) htri 4).trans (pow_four_add_le _ _)
    have hq_nn : 0 ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) := by
      have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg this
      positivity
    have hsqrt4 : (5 * Real.sqrt ((q : ℝ) * (1 + Real.log (q : ℝ)))) ^ 4 =
        625 * (q : ℝ) ^ 2 * (1 + Real.log (q : ℝ)) ^ 2 := by
      calc
        (5 * Real.sqrt ((q : ℝ) * (1 + Real.log (q : ℝ)))) ^ 4
            = 625 * ((Real.sqrt ((q : ℝ) * (1 + Real.log (q : ℝ)))) ^ 2) ^ 2 := by ring
        _ = 625 * ((q : ℝ) * (1 + Real.log (q : ℝ))) ^ 2 := by rw [Real.sq_sqrt hq_nn]
        _ = 625 * (q : ℝ) ^ 2 * (1 + Real.log (q : ℝ)) ^ 2 := by ring
    refine h4.trans_eq ?_
    rw [mul_pow, hsqrt4]
    dsimp [Cw, Ce]
    ring
  have hint_lhs : IntegrableOn (fun p : ℝ × ℝ ↦ ‖quadWeylSum N p.1 p.2‖ ^ 4) Q :=
    hcont_lhs.continuousOn.integrableOn_compact hcomp
  have hint_w : IntegrableOn (fun p : ℝ × ℝ ↦
      Cw * ‖quadWeylSum (N / q) ((q : ℝ) * p.1) ((q : ℝ) ^ 2 * p.2)‖ ^ 4) Q :=
    (hcont_rhs.continuousOn.integrableOn_compact hcomp).const_mul Cw
  have hint_c : IntegrableOn (fun _ : ℝ × ℝ ↦ Ce) Q := integrableOn_const hvol_fin
  have hmono : ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 ≤
      ∫ p in Q, Cw * ‖quadWeylSum (N / q) ((q : ℝ) * p.1) ((q : ℝ) ^ 2 * p.2)‖ ^ 4 + Ce :=
    setIntegral_mono_on hint_lhs (hint_w.add hint_c) hmeas hpt
  have hadd_eq : ∫ p in Q,
      (Cw * ‖quadWeylSum (N / q) ((q : ℝ) * p.1) ((q : ℝ) ^ 2 * p.2)‖ ^ 4 + Ce) =
      Cw * (∫ p in Q, ‖quadWeylSum (N / q) ((q : ℝ) * p.1) ((q : ℝ) ^ 2 * p.2)‖ ^ 4) +
        Ce * volume.real Q := by
    rw [integral_add hint_w hint_c, integral_const_mul, setIntegral_const, smul_eq_mul,
      mul_comm (volume.real Q) Ce]
  exact hmono.trans_eq hadd_eq

/-! ### Part 3: Greedy Interval Coloring and Periodicity Folding (`lem:qPeriod`) -/

private lemma greedy_interval_coloring {ι : Type*} {s : Finset ι} {lo hi : ι → ℝ}
    (hle : ∀ i ∈ s, lo i ≤ hi i) {M : ℕ} (hM : 1 ≤ M)
    (hmult : ∀ x : ℝ, (s.filter fun i ↦ x ∈ Set.Icc (lo i) (hi i)).card ≤ M) :
    ∃ color : ι → Fin M, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → color i = color j →
      Disjoint (Set.Icc (lo i) (hi i)) (Set.Icc (lo j) (hi j)) := by
  classical
  have hlist : ∀ (L : List ι), L.Nodup → (∀ i ∈ L, i ∈ s) →
      ∃ color : ι → Fin M, ∀ a ∈ L, ∀ b ∈ L, a ≠ b → color a = color b →
        Disjoint (Set.Icc (lo a) (hi a)) (Set.Icc (lo b) (hi b)) := by
    intro L hnd hsub
    let sorted := L.insertionSort (fun a b ↦ lo a ≤ lo b)
    have hperm : sorted.Perm L := List.perm_insertionSort _ L
    have hs_nd : sorted.Nodup := hperm.nodup_iff.mpr hnd
    have hs_sort : sorted.Pairwise (fun a b ↦ lo a ≤ lo b) :=
      List.pairwise_insertionSort _ L
    have hs_sub : ∀ i ∈ sorted, i ∈ s := fun i hi ↦ hsub i (hperm.subset hi)
    suffices haux : ∀ (P : List ι), P.Nodup → P.Pairwise (fun a b ↦ lo a ≤ lo b) →
        (∀ i ∈ P, i ∈ s) →
        ∃ color : ι → Fin M, ∀ a ∈ P, ∀ b ∈ P, a ≠ b → color a = color b →
          Disjoint (Set.Icc (lo a) (hi a)) (Set.Icc (lo b) (hi b)) by
      obtain ⟨color, hc⟩ := haux sorted hs_nd hs_sort hs_sub
      exact ⟨color, fun a ha b hb hab hcol ↦
        hc a (hperm.symm.subset ha) b (hperm.symm.subset hb) hab hcol⟩
    intro P
    induction P using List.reverseRecOn with
    | nil =>
      intro _ _ _
      exact ⟨fun _ ↦ ⟨0, hM⟩, fun _ ha ↦ by simp at ha⟩
    | append_singleton P x ih =>
      intro hndP hpwP hsubP
      rw [List.nodup_append] at hndP
      rcases hndP with ⟨hndP', _, hx_notin⟩
      have hP_sub : ∀ i ∈ P, i ∈ s := fun i hi ↦ hsubP i (by simp [hi])
      have hx_s : x ∈ s := hsubP x (by simp)
      rw [List.pairwise_append] at hpwP
      rcases hpwP with ⟨hpwP', _, hle_P_x⟩
      obtain ⟨color, hcolor⟩ := ih hndP' hpwP' hP_sub
      let conf : Finset ι := P.toFinset.filter (fun y ↦ lo x ≤ hi y)
      have hconf_mem : conf ⊆ (s.filter fun i ↦ lo x ∈ Set.Icc (lo i) (hi i)).erase x := by
        intro y hy
        rw [Finset.mem_filter, List.mem_toFinset] at hy
        rw [Finset.mem_erase, Finset.mem_filter]
        refine ⟨fun heq ↦ hx_notin y hy.1 x (List.mem_singleton_self x) heq, hP_sub y hy.1,
          hle_P_x y hy.1 x (by simp), hy.2⟩
      have hconf_card : conf.card < M := by
        have hmx : x ∈ s.filter fun i ↦ lo x ∈ Set.Icc (lo i) (hi i) :=
          Finset.mem_filter.mpr ⟨hx_s, le_rfl, hle x hx_s⟩
        have her := Finset.card_erase_lt_of_mem hmx
        exact (Finset.card_le_card hconf_mem).trans_lt (her.trans_le (hmult (lo x)))
      have hused_card : (conf.image color).card ≤ conf.card := Finset.card_image_le
      have hfree : ∃ c : Fin M, c ∉ conf.image color := by
        by_contra hall
        push Not at hall
        have hsub_univ : (Finset.univ : Finset (Fin M)) ⊆ conf.image color :=
          fun c _ ↦ hall c
        have := (Finset.card_le_card hsub_univ).trans (hused_card.trans_eq rfl)
        rw [Finset.card_fin] at this
        omega
      obtain ⟨c, hc⟩ := hfree
      refine ⟨fun i ↦ if i = x then c else color i, fun a ha b hb hab hceq ↦ ?_⟩
      simp only [List.mem_append, List.mem_singleton] at ha hb
      rcases ha with haP | ha_eq <;> rcases hb with hbP | hb_eq
      · have hax : a ≠ x := fun h ↦ hx_notin a haP x (List.mem_singleton_self x) h
        have hbx : b ≠ x := fun h ↦ hx_notin b hbP x (List.mem_singleton_self x) h
        simp only [ite_eq_right hax, ite_eq_right hbx] at hceq
        exact hcolor a haP b hbP hab hceq
      · have hax : a ≠ x := fun h ↦ hx_notin a haP x (List.mem_singleton_self x) h
        simp only [ite_eq_right hax, ite_eq_left hb_eq] at hceq
        have ha_not : a ∉ conf := fun h ↦ hc (Finset.mem_image.mpr ⟨a, h, hceq⟩)
        have hlt : hi a < lo x := by
          by_contra hge; push Not at hge
          exact ha_not (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr haP, hge⟩)
        rw [Set.disjoint_left]
        intro u hua hux
        rw [hb_eq] at hux
        linarith [hua.2, hux.1]
      · have hbx : b ≠ x := fun h ↦ hx_notin b hbP x (List.mem_singleton_self x) h
        simp only [ite_eq_right hbx, ite_eq_left ha_eq] at hceq
        have hb_not : b ∉ conf := fun h ↦ hc (Finset.mem_image.mpr ⟨b, h, hceq.symm⟩)
        have hlt : hi b < lo x := by
          by_contra hge; push Not at hge
          exact hb_not (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hbP, hge⟩)
        rw [Set.disjoint_left]
        intro u hux hub
        rw [ha_eq] at hux
        linarith [hux.1, hub.2]
      · exact (hab (ha_eq.trans hb_eq.symm)).elim
  obtain ⟨color, hcol⟩ := hlist s.toList (Finset.nodup_toList s) fun i hi ↦ Finset.mem_toList.mp hi
  exact ⟨color, fun i hi j hj hij hceq ↦
    hcol i (Finset.mem_toList.mpr hi) j (Finset.mem_toList.mpr hj) hij hceq⟩

private lemma setIntegral_Icc_prod_eq_interval {f : ℝ → ℝ → ℝ}
    (hf : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2)
    {x₀ x₁ t₀ t₁ : ℝ} (hx : x₀ ≤ x₁) (ht : t₀ ≤ t₁) :
    ∫ p in Set.Icc x₀ x₁ ×ˢ Set.Icc t₀ t₁, f p.1 p.2 =
      ∫ x in x₀..x₁, ∫ t in t₀..t₁, f x t := by
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Icc x₀ x₁ ×ˢ Set.Icc t₀ t₁)
      (volume.prod volume) :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]

private lemma setIntegral_quadWeylSum_translate {M q : ℕ} (hq : 1 ≤ q) (kx kt : ℤ)
    {x₀ x₁ t₀ t₁ : ℝ} (hx : x₀ ≤ x₁) (ht : t₀ ≤ t₁) :
    ∫ p in Set.Icc x₀ x₁ ×ˢ Set.Icc t₀ t₁,
        ‖quadWeylSum M ((q : ℝ) * p.1) ((q : ℝ) ^ 2 * p.2)‖ ^ 4 =
      ∫ p in Set.Icc (x₀ - (kx : ℝ) / (q : ℝ)) (x₁ - (kx : ℝ) / (q : ℝ)) ×ˢ
          Set.Icc (t₀ - (kt : ℝ) / (q : ℝ) ^ 2) (t₁ - (kt : ℝ) / (q : ℝ) ^ 2),
        ‖quadWeylSum M ((q : ℝ) * p.1) ((q : ℝ) ^ 2 * p.2)‖ ^ 4 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hcont : Continuous fun p : ℝ × ℝ ↦
      ‖quadWeylSum M ((q : ℝ) * p.1) ((q : ℝ) ^ 2 * p.2)‖ ^ 4 :=
    (((continuous_quadWeylSum M).comp
      (Continuous.prodMk (continuous_const.mul continuous_fst)
        (continuous_const.mul continuous_snd))).norm).pow 4
  rw [setIntegral_Icc_prod_eq_interval
      (f := fun x t ↦ ‖quadWeylSum M ((q : ℝ) * x) ((q : ℝ) ^ 2 * t)‖ ^ 4) hcont hx ht,
    setIntegral_Icc_prod_eq_interval
      (f := fun x t ↦ ‖quadWeylSum M ((q : ℝ) * x) ((q : ℝ) ^ 2 * t)‖ ^ 4) hcont
      (sub_le_sub_right hx _) (sub_le_sub_right ht _)]
  have hper (x t : ℝ) :
      ‖quadWeylSum M ((q : ℝ) * x) ((q : ℝ) ^ 2 * t)‖ ^ 4 =
        ‖quadWeylSum M ((q : ℝ) * (x - (kx : ℝ) / (q : ℝ)))
          ((q : ℝ) ^ 2 * (t - (kt : ℝ) / (q : ℝ) ^ 2))‖ ^ 4 := by
    have hx' : (q : ℝ) * (x - (kx : ℝ) / (q : ℝ)) = (q : ℝ) * x + ((-kx : ℤ) : ℝ) := by
      push_cast; field_simp [hq_pos.ne']; ring
    have ht' : (q : ℝ) ^ 2 * (t - (kt : ℝ) / (q : ℝ) ^ 2) =
        (q : ℝ) ^ 2 * t + ((-kt : ℤ) : ℝ) := by
      push_cast; field_simp [hq_pos.ne']; ring
    rw [hx', ht', quadWeylSum_add_int_left, quadWeylSum_add_int_right]
  calc
    ∫ x in x₀..x₁, ∫ t in t₀..t₁,
        ‖quadWeylSum M ((q : ℝ) * x) ((q : ℝ) ^ 2 * t)‖ ^ 4
        = ∫ x in x₀..x₁, ∫ t in t₀..t₁,
            ‖quadWeylSum M ((q : ℝ) * (x - (kx : ℝ) / (q : ℝ)))
              ((q : ℝ) ^ 2 * (t - (kt : ℝ) / (q : ℝ) ^ 2))‖ ^ 4 :=
          intervalIntegral.integral_congr fun x _ ↦
            intervalIntegral.integral_congr fun t _ ↦ hper x t
    _ = ∫ x in x₀..x₁,
            ∫ s in (t₀ - (kt : ℝ) / (q : ℝ) ^ 2)..(t₁ - (kt : ℝ) / (q : ℝ) ^ 2),
              ‖quadWeylSum M ((q : ℝ) * (x - (kx : ℝ) / (q : ℝ))) ((q : ℝ) ^ 2 * s)‖ ^ 4 := by
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          exact intervalIntegral.integral_comp_sub_right
            (fun s ↦ ‖quadWeylSum M ((q : ℝ) * (x - (kx : ℝ) / (q : ℝ)))
              ((q : ℝ) ^ 2 * s)‖ ^ 4)
            ((kt : ℝ) / (q : ℝ) ^ 2)
    _ = ∫ y in (x₀ - (kx : ℝ) / (q : ℝ))..(x₁ - (kx : ℝ) / (q : ℝ)),
          ∫ s in (t₀ - (kt : ℝ) / (q : ℝ) ^ 2)..(t₁ - (kt : ℝ) / (q : ℝ) ^ 2),
            ‖quadWeylSum M ((q : ℝ) * y) ((q : ℝ) ^ 2 * s)‖ ^ 4 :=
          intervalIntegral.integral_comp_sub_right
            (fun y ↦ ∫ s in (t₀ - (kt : ℝ) / (q : ℝ) ^ 2)..(t₁ - (kt : ℝ) / (q : ℝ) ^ 2),
              ‖quadWeylSum M ((q : ℝ) * y) ((q : ℝ) ^ 2 * s)‖ ^ 4)
            ((kx : ℝ) / (q : ℝ))

private lemma setIntegral_quadWeylSum_rescale {M q : ℕ} (hq : 1 ≤ q)
    {y₀ y₁ s₀ s₁ : ℝ} (hy : y₀ ≤ y₁) (hs : s₀ ≤ s₁) :
    (q : ℝ) ^ 3 * ∫ r in Set.Icc y₀ y₁ ×ˢ Set.Icc s₀ s₁,
        ‖quadWeylSum M ((q : ℝ) * r.1) ((q : ℝ) ^ 2 * r.2)‖ ^ 4 =
      ∫ p in Set.Icc ((q : ℝ) * y₀) ((q : ℝ) * y₁) ×ˢ
          Set.Icc ((q : ℝ) ^ 2 * s₀) ((q : ℝ) ^ 2 * s₁),
        ‖quadWeylSum M p.1 p.2‖ ^ 4 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq2_pos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
  have hcont_l : Continuous fun p : ℝ × ℝ ↦
      ‖quadWeylSum M ((q : ℝ) * p.1) ((q : ℝ) ^ 2 * p.2)‖ ^ 4 :=
    (((continuous_quadWeylSum M).comp
      (Continuous.prodMk (continuous_const.mul continuous_fst)
        (continuous_const.mul continuous_snd))).norm).pow 4
  have hcont_r : Continuous fun p : ℝ × ℝ ↦ ‖quadWeylSum M p.1 p.2‖ ^ 4 :=
    ((continuous_quadWeylSum M).norm).pow 4
  rw [setIntegral_Icc_prod_eq_interval
      (f := fun x t ↦ ‖quadWeylSum M ((q : ℝ) * x) ((q : ℝ) ^ 2 * t)‖ ^ 4) hcont_l hy hs,
    setIntegral_Icc_prod_eq_interval (f := fun x t ↦ ‖quadWeylSum M x t‖ ^ 4) hcont_r
      (mul_le_mul_of_nonneg_left hy hq_pos.le)
      (mul_le_mul_of_nonneg_left hs hq2_pos.le)]
  have hinner (y : ℝ) :
      (q : ℝ) ^ 2 * ∫ s in s₀..s₁, ‖quadWeylSum M ((q : ℝ) * y) ((q : ℝ) ^ 2 * s)‖ ^ 4 =
        ∫ v in ((q : ℝ) ^ 2 * s₀)..((q : ℝ) ^ 2 * s₁),
          ‖quadWeylSum M ((q : ℝ) * y) v‖ ^ 4 := by
    rw [intervalIntegral.integral_comp_mul_left
      (f := fun v ↦ ‖quadWeylSum M ((q : ℝ) * y) v‖ ^ 4) hq2_pos.ne']
    simp [hq2_pos.ne']
  calc
    (q : ℝ) ^ 3 * ∫ y in y₀..y₁, ∫ s in s₀..s₁,
        ‖quadWeylSum M ((q : ℝ) * y) ((q : ℝ) ^ 2 * s)‖ ^ 4
        = ∫ y in y₀..y₁, (q : ℝ) ^ 3 * ∫ s in s₀..s₁,
            ‖quadWeylSum M ((q : ℝ) * y) ((q : ℝ) ^ 2 * s)‖ ^ 4 :=
          (intervalIntegral.integral_const_mul _ _).symm
    _ = ∫ y in y₀..y₁, (q : ℝ) * ((q : ℝ) ^ 2 * ∫ s in s₀..s₁,
            ‖quadWeylSum M ((q : ℝ) * y) ((q : ℝ) ^ 2 * s)‖ ^ 4) :=
          intervalIntegral.integral_congr fun _ _ ↦ by ring
    _ = (q : ℝ) * ∫ y in y₀..y₁, (q : ℝ) ^ 2 *
          ∫ s in s₀..s₁, ‖quadWeylSum M ((q : ℝ) * y) ((q : ℝ) ^ 2 * s)‖ ^ 4 :=
          intervalIntegral.integral_const_mul _ _
    _ = (q : ℝ) * ∫ y in y₀..y₁,
          ∫ v in ((q : ℝ) ^ 2 * s₀)..((q : ℝ) ^ 2 * s₁),
            ‖quadWeylSum M ((q : ℝ) * y) v‖ ^ 4 := by
          congr 1
          exact intervalIntegral.integral_congr fun y _ ↦ hinner y
    _ = ∫ u in ((q : ℝ) * y₀)..((q : ℝ) * y₁),
          ∫ v in ((q : ℝ) ^ 2 * s₀)..((q : ℝ) ^ 2 * s₁), ‖quadWeylSum M u v‖ ^ 4 := by
          rw [intervalIntegral.integral_comp_mul_left
            (f := fun u ↦
              ∫ v in ((q : ℝ) ^ 2 * s₀)..((q : ℝ) ^ 2 * s₁), ‖quadWeylSum M u v‖ ^ 4)
            hq_pos.ne']
          simp [hq_pos.ne']

private noncomputable def foldXK (q : ℕ) (x₀ : ℝ) (j : Fin 2) : ℤ :=
  if j = 0 then ⌊x₀ * (q : ℝ)⌋ else ⌊x₀ * (q : ℝ)⌋ + 1

private noncomputable def foldXActive (q : ℕ) (x₀ dx : ℝ) (j : Fin 2) : Bool :=
  @decide (if j = 0 then 0 < dx else
    0 < dx ∧ (((⌊x₀ * (q : ℝ)⌋ + 1 : ℤ) : ℝ) / (q : ℝ)) < x₀ + dx) (Classical.propDecidable _)

private noncomputable def foldXLo (q : ℕ) (x₀ : ℝ) (j : Fin 2) : ℝ :=
  if j = 0 then x₀ - (⌊x₀ * (q : ℝ)⌋ : ℝ) / (q : ℝ) else 0

private noncomputable def foldXHi (q : ℕ) (x₀ dx : ℝ) (j : Fin 2) : ℝ :=
  let k : ℤ := ⌊x₀ * (q : ℝ)⌋
  let b : ℝ := ((k + 1 : ℤ) : ℝ) / (q : ℝ)
  if j = 0 then min (b - (k : ℝ) / (q : ℝ)) (x₀ + dx - (k : ℝ) / (q : ℝ))
  else x₀ + dx - b

private lemma foldX_spec {q : ℕ} (hq : 1 ≤ q) {x₀ dx : ℝ} (hx₀ : 0 ≤ x₀)
    (hdx_le : dx ≤ 1 / (q : ℝ)) (hx1 : x₀ + dx ≤ 1) :
    (∀ j : Fin 2, foldXActive q x₀ dx j = true →
      foldXLo q x₀ j < foldXHi q x₀ dx j ∧
      Set.Icc (foldXLo q x₀ j) (foldXHi q x₀ dx j) ⊆ Set.Icc 0 (1 / (q : ℝ)) ∧
      0 ≤ foldXK q x₀ j ∧ foldXK q x₀ j ≤ (q : ℤ) ∧
      ∀ y ∈ Set.Icc (foldXLo q x₀ j) (foldXHi q x₀ dx j),
        y + (foldXK q x₀ j : ℝ) / (q : ℝ) ∈ Set.Icc x₀ (x₀ + dx)) ∧
    (∀ f : ℝ → ℝ, Continuous f → 0 ≤ dx →
      ∫ x in x₀..(x₀ + dx), f x =
        ∑ j : Fin 2, if foldXActive q x₀ dx j = true then
          ∫ y in (foldXLo q x₀ j)..(foldXHi q x₀ dx j),
            f (y + (foldXK q x₀ j : ℝ) / (q : ℝ))
        else 0) := by
  classical
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let k : ℤ := ⌊x₀ * (q : ℝ)⌋
  let base : ℝ := (k : ℝ) / (q : ℝ)
  let b : ℝ := ((k + 1 : ℤ) : ℝ) / (q : ℝ)
  have hk_nn : 0 ≤ k := Int.floor_nonneg.mpr (mul_nonneg hx₀ hq_pos.le)
  have hk_le : base ≤ x₀ := by
    dsimp [base]
    rw [div_le_iff₀ hq_pos]
    exact Int.floor_le (x₀ * (q : ℝ))
  have hlt : x₀ < b := by
    dsimp [b]
    rw [lt_div_iff₀ hq_pos]
    have hfl := Int.lt_floor_add_one (x₀ * (q : ℝ))
    push_cast
    exact hfl
  have hb_sub : b - base = 1 / (q : ℝ) := by
    dsimp [b, base]; push_cast; field_simp [hq_pos.ne']; ring
  constructor
  · intro j hj
    have hj2 : j.val = 0 ∨ j.val = 1 := by omega
    rcases hj2 with hj0 | hj1
    · obtain rfl : j = 0 := Fin.ext hj0
      have hdx : 0 < dx := by simpa [foldXActive] using hj
      have hlo_lt : foldXLo q x₀ 0 < foldXHi q x₀ dx 0 := by
        simp only [foldXLo, foldXHi, ↓reduceIte, lt_min_iff]
        refine ⟨by linarith [hlt], by linarith [hdx]⟩
      have hsub : Set.Icc (foldXLo q x₀ 0) (foldXHi q x₀ dx 0) ⊆ Set.Icc 0 (1 / (q : ℝ)) := by
        simp only [foldXLo, foldXHi, ↓reduceIte]
        refine Set.Icc_subset_Icc (by change 0 ≤ x₀ - base; linarith [hk_le]) ?_
        exact (min_le_left _ _).trans_eq hb_sub
      have hkq : k ≤ (q : ℤ) := by
        have : (k : ℝ) / (q : ℝ) ≤ 1 := hk_le.trans (by linarith [hdx.le])
        exact_mod_cast (div_le_one hq_pos).mp this
      refine ⟨hlo_lt, hsub, hk_nn, hkq, fun y hy ↦ ?_⟩
      simp only [foldXLo, foldXHi, foldXK, ↓reduceIte, Set.mem_Icc] at hy ⊢
      have h1 : x₀ - base ≤ y := hy.1
      have h2 : y ≤ x₀ + dx - base := hy.2.trans (min_le_right _ _)
      change y + base ∈ Set.Icc x₀ (x₀ + dx)
      exact ⟨by linarith, by linarith⟩
    · obtain rfl : j = 1 := Fin.ext hj1
      have hact : 0 < dx ∧ b < x₀ + dx := by simpa [foldXActive, k, b] using hj
      have hxb_le : x₀ + dx - b ≤ 1 / (q : ℝ) := by linarith [hlt, hdx_le]
      have hk1_le_q : k + 1 ≤ (q : ℤ) := by
        have hb1 : b ≤ 1 := hact.2.le.trans hx1
        have : ((k + 1 : ℤ) : ℝ) / (q : ℝ) ≤ 1 := hb1
        exact_mod_cast (div_le_one hq_pos).mp this
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      refine ⟨?_, ?_, by simp only [foldXK, h10, ↓reduceIte]; omega, hk1_le_q, fun y hy ↦ ?_⟩
      · simp only [foldXLo, foldXHi, h10, ↓reduceIte]
        change 0 < x₀ + dx - b; linarith [hact.2]
      · simp only [foldXLo, foldXHi, h10, ↓reduceIte]
        exact Set.Icc_subset_Icc le_rfl hxb_le
      · simp only [foldXLo, foldXHi, foldXK, h10, ↓reduceIte, Set.mem_Icc] at hy ⊢
        change 0 ≤ y ∧ y ≤ x₀ + dx - b at hy
        change x₀ ≤ y + b ∧ y + b ≤ x₀ + dx
        exact ⟨by linarith [hlt], by linarith⟩
  · intro f hf hdx_nn
    rw [Fin.sum_univ_two]
    by_cases hdx : 0 < dx
    · by_cases hsplit : b < x₀ + dx
      · have hact0 : foldXActive q x₀ dx 0 = true := by simp [foldXActive, hdx]
        have hact1 : foldXActive q x₀ dx 1 = true := by simpa [foldXActive, k, b, hdx] using hsplit
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [ite_eq_left hact0, ite_eq_left hact1, foldXLo, foldXHi, foldXK, ↓reduceIte, h10]
        have hmin : min (b - (k : ℝ) / (q : ℝ)) (x₀ + dx - (k : ℝ) / (q : ℝ)) =
            b - (k : ℝ) / (q : ℝ) := min_eq_left (by linarith)
        rw [hmin]
        have hi0 : ∫ y in (x₀ - (k : ℝ) / (q : ℝ))..(b - (k : ℝ) / (q : ℝ)),
            f (y + (k : ℝ) / (q : ℝ)) = ∫ x in x₀..b, f x := by
          rw [intervalIntegral.integral_comp_add_right]
          congr 1 <;> ring
        have hi1 : ∫ y in (0 : ℝ)..(x₀ + dx - b),
            f (y + ((k + 1 : ℤ) : ℝ) / (q : ℝ)) = ∫ x in b..(x₀ + dx), f x := by
          change ∫ y in (0 : ℝ)..(x₀ + dx - b), f (y + b) = ∫ x in b..(x₀ + dx), f x
          rw [intervalIntegral.integral_comp_add_right]
          congr 1 <;> ring
        change ∫ x in x₀..(x₀ + dx), f x =
          (∫ y in (x₀ - base)..(b - base), f (y + base)) +
            ∫ y in (0 : ℝ)..(x₀ + dx - b), f (y + b)
        rw [show base = (k : ℝ) / (q : ℝ) from rfl, hi0, hi1]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hf.intervalIntegrable x₀ b) (hf.intervalIntegrable b (x₀ + dx))).symm
      · have hact0 : foldXActive q x₀ dx 0 = true := by simp [foldXActive, hdx]
        have hact1 : foldXActive q x₀ dx 1 ≠ true := by
          simpa [foldXActive, k, b, hdx] using hsplit
        simp only [ite_eq_left hact0, ite_eq_right hact1, add_zero, foldXLo, foldXHi, foldXK,
          ↓reduceIte]
        have hmin : min (b - (k : ℝ) / (q : ℝ)) (x₀ + dx - (k : ℝ) / (q : ℝ)) =
            x₀ + dx - (k : ℝ) / (q : ℝ) := min_eq_right (by linarith [le_of_not_gt hsplit])
        rw [hmin, intervalIntegral.integral_comp_add_right]
        congr 1 <;> ring
    · have hdx0 : dx = 0 := le_antisymm (le_of_not_gt hdx) hdx_nn
      subst hdx0
      have hna0 : foldXActive q x₀ 0 0 ≠ true := by simp [foldXActive]
      have hna1 : foldXActive q x₀ 0 1 ≠ true := by simp [foldXActive]
      rw [ite_eq_right hna0, ite_eq_right hna1, add_zero, add_zero,
        intervalIntegral.integral_same]

private noncomputable def foldTK (q : ℕ) (t₀ : ℝ) (j : Fin 2) : ℤ :=
  if j = 0 then ⌊t₀ * (q : ℝ) ^ 2⌋ else ⌊t₀ * (q : ℝ) ^ 2⌋ + 1

private noncomputable def foldTActive (q : ℕ) (t₀ dt : ℝ) (j : Fin 2) : Bool :=
  @decide (if j = 0 then 0 < dt else
    0 < dt ∧ (((⌊t₀ * (q : ℝ) ^ 2⌋ + 1 : ℤ) : ℝ) / (q : ℝ) ^ 2) < t₀ + dt)
    (Classical.propDecidable _)

private noncomputable def foldTLo (q : ℕ) (t₀ : ℝ) (j : Fin 2) : ℝ :=
  if j = 0 then t₀ - (⌊t₀ * (q : ℝ) ^ 2⌋ : ℝ) / (q : ℝ) ^ 2 else 0

private noncomputable def foldTHi (q : ℕ) (t₀ dt : ℝ) (j : Fin 2) : ℝ :=
  let k : ℤ := ⌊t₀ * (q : ℝ) ^ 2⌋
  let b : ℝ := ((k + 1 : ℤ) : ℝ) / (q : ℝ) ^ 2
  if j = 0 then min (b - (k : ℝ) / (q : ℝ) ^ 2) (t₀ + dt - (k : ℝ) / (q : ℝ) ^ 2)
  else t₀ + dt - b

private lemma foldT_spec {q : ℕ} (hq : 1 ≤ q) (t₀ dt : ℝ) (hdt_le : dt ≤ 1 / (q : ℝ) ^ 2) :
    (∀ j : Fin 2, foldTActive q t₀ dt j = true →
      foldTLo q t₀ j < foldTHi q t₀ dt j ∧
      foldTHi q t₀ dt j - foldTLo q t₀ j ≤ dt ∧
      Set.Icc (foldTLo q t₀ j) (foldTHi q t₀ dt j) ⊆ Set.Icc 0 (1 / (q : ℝ) ^ 2)) ∧
    (∀ f : ℝ → ℝ, Continuous f → 0 ≤ dt →
      ∫ t in t₀..(t₀ + dt), f t =
        ∑ j : Fin 2, if foldTActive q t₀ dt j = true then
          ∫ s in (foldTLo q t₀ j)..(foldTHi q t₀ dt j),
            f (s + (foldTK q t₀ j : ℝ) / (q : ℝ) ^ 2)
        else 0) := by
  classical
  have hq2_pos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
  let k : ℤ := ⌊t₀ * (q : ℝ) ^ 2⌋
  let base : ℝ := (k : ℝ) / (q : ℝ) ^ 2
  let b : ℝ := ((k + 1 : ℤ) : ℝ) / (q : ℝ) ^ 2
  have hk_le : base ≤ t₀ := by
    dsimp [base]
    rw [div_le_iff₀ hq2_pos]
    exact Int.floor_le (t₀ * (q : ℝ) ^ 2)
  have hlt : t₀ < b := by
    dsimp [b]
    rw [lt_div_iff₀ hq2_pos]
    have hfl := Int.lt_floor_add_one (t₀ * (q : ℝ) ^ 2)
    push_cast
    exact hfl
  have hb_sub : b - base = 1 / (q : ℝ) ^ 2 := by
    dsimp [b, base]; push_cast; field_simp [hq2_pos.ne']; ring
  constructor
  · intro j hj
    have hj2 : j.val = 0 ∨ j.val = 1 := by omega
    rcases hj2 with hj0 | hj1
    · obtain rfl : j = 0 := Fin.ext hj0
      have hdt : 0 < dt := by simpa [foldTActive] using hj
      simp only [foldTLo, foldTHi, ↓reduceIte]
      have hlt_s : t₀ - base < min (b - base) (t₀ + dt - base) :=
        lt_min (by linarith [hlt]) (by linarith [hdt])
      have hds_le : min (b - base) (t₀ + dt - base) - (t₀ - base) ≤ dt := by
        have := min_le_right (b - base) (t₀ + dt - base)
        linarith
      have hsub : Set.Icc (t₀ - base) (min (b - base) (t₀ + dt - base)) ⊆
          Set.Icc 0 (1 / (q : ℝ) ^ 2) :=
        Set.Icc_subset_Icc (by linarith [hk_le]) ((min_le_left _ _).trans_eq hb_sub)
      exact ⟨hlt_s, hds_le, hsub⟩
    · obtain rfl : j = 1 := Fin.ext hj1
      have hact : 0 < dt ∧ b < t₀ + dt := by simpa [foldTActive, k, b] using hj
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [foldTLo, foldTHi, h10, ↓reduceIte]
      change 0 < t₀ + dt - b ∧ t₀ + dt - b - 0 ≤ dt ∧
        Set.Icc 0 (t₀ + dt - b) ⊆ Set.Icc 0 (1 / (q : ℝ) ^ 2)
      exact ⟨by linarith [hact.2], by linarith [hlt],
        Set.Icc_subset_Icc le_rfl (by linarith [hlt, hdt_le])⟩
  · intro f hf hdt_nn
    rw [Fin.sum_univ_two]
    by_cases hdt : 0 < dt
    · by_cases hsplit : b < t₀ + dt
      · have hact0 : foldTActive q t₀ dt 0 = true := by simp [foldTActive, hdt]
        have hact1 : foldTActive q t₀ dt 1 = true := by
          simpa [foldTActive, k, b, hdt] using hsplit
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [ite_eq_left hact0, ite_eq_left hact1, foldTLo, foldTHi, foldTK, ↓reduceIte, h10]
        have hmin : min (b - (k : ℝ) / (q : ℝ) ^ 2) (t₀ + dt - (k : ℝ) / (q : ℝ) ^ 2) =
            b - (k : ℝ) / (q : ℝ) ^ 2 := min_eq_left (by linarith)
        rw [hmin]
        have hi0 : ∫ s in (t₀ - (k : ℝ) / (q : ℝ) ^ 2)..(b - (k : ℝ) / (q : ℝ) ^ 2),
            f (s + (k : ℝ) / (q : ℝ) ^ 2) = ∫ t in t₀..b, f t := by
          rw [intervalIntegral.integral_comp_add_right]
          congr 1 <;> ring
        have hi1 : ∫ s in (0 : ℝ)..(t₀ + dt - b),
            f (s + ((k + 1 : ℤ) : ℝ) / (q : ℝ) ^ 2) = ∫ t in b..(t₀ + dt), f t := by
          change ∫ s in (0 : ℝ)..(t₀ + dt - b), f (s + b) = ∫ t in b..(t₀ + dt), f t
          rw [intervalIntegral.integral_comp_add_right]
          congr 1 <;> ring
        change ∫ t in t₀..(t₀ + dt), f t =
          (∫ s in (t₀ - base)..(b - base), f (s + base)) +
            ∫ s in (0 : ℝ)..(t₀ + dt - b), f (s + b)
        rw [show base = (k : ℝ) / (q : ℝ) ^ 2 from rfl, hi0, hi1]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hf.intervalIntegrable t₀ b) (hf.intervalIntegrable b (t₀ + dt))).symm
      · have hact0 : foldTActive q t₀ dt 0 = true := by simp [foldTActive, hdt]
        have hact1 : foldTActive q t₀ dt 1 ≠ true := by
          simpa [foldTActive, k, b, hdt] using hsplit
        simp only [ite_eq_left hact0, ite_eq_right hact1, add_zero, foldTLo, foldTHi, foldTK,
          ↓reduceIte]
        have hmin : min (b - (k : ℝ) / (q : ℝ) ^ 2) (t₀ + dt - (k : ℝ) / (q : ℝ) ^ 2) =
            t₀ + dt - (k : ℝ) / (q : ℝ) ^ 2 := min_eq_right (by linarith [le_of_not_gt hsplit])
        rw [hmin, intervalIntegral.integral_comp_add_right]
        congr 1 <;> ring
    · have hdt0 : dt = 0 := le_antisymm (le_of_not_gt hdt) hdt_nn
      subst hdt0
      have hna0 : foldTActive q t₀ 0 0 ≠ true := by simp [foldTActive]
      have hna1 : foldTActive q t₀ 0 1 ≠ true := by simp [foldTActive]
      rw [ite_eq_right hna0, ite_eq_right hna1, add_zero, add_zero,
        intervalIntegral.integral_same]

private lemma fold_rect_split {q : ℕ} (hq : 1 ≤ q) {x₀ t₀ dx dt : ℝ}
    (hx₀ : 0 ≤ x₀) (hdx0 : 0 ≤ dx) (hdx_le : dx ≤ 1 / (q : ℝ)) (hx1 : x₀ + dx ≤ 1)
    (hdt0 : 0 ≤ dt) (hdt_le : dt ≤ 1 / (q : ℝ) ^ 2)
    {f : ℝ → ℝ → ℝ} (hf_cont : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2)
    (hper_x : ∀ y : ℝ, ∀ kx : ℤ, ∀ s : ℝ, f (y + (kx : ℝ) / (q : ℝ)) s = f y s)
    (hper_t : ∀ x s : ℝ, ∀ kt : ℤ, f x (s + (kt : ℝ) / (q : ℝ) ^ 2) = f x s) :
    ∫ p in Set.Icc x₀ (x₀ + dx) ×ˢ Set.Icc t₀ (t₀ + dt), f p.1 p.2 =
      ∑ jx : Fin 2, ∑ jt : Fin 2,
        if foldXActive q x₀ dx jx = true ∧ foldTActive q t₀ dt jt = true then
          ∫ p in Set.Icc (foldXLo q x₀ jx) (foldXHi q x₀ dx jx) ×ˢ
            Set.Icc (foldTLo q t₀ jt) (foldTHi q t₀ dt jt), f p.1 p.2
        else 0 := by
  have hFX := foldX_spec hq hx₀ hdx_le hx1
  have hFT := foldT_spec hq t₀ dt hdt_le
  have ht_int (x : ℝ) : ∫ t in t₀..(t₀ + dt), f x t = ∑ jt : Fin 2,
      if foldTActive q t₀ dt jt = true then
        ∫ s in (foldTLo q t₀ jt)..(foldTHi q t₀ dt jt), f x s
      else 0 := by
    rw [hFT.2 (f x) (hf_cont.comp (continuous_const.prodMk continuous_id)) hdt0]
    refine Finset.sum_congr rfl fun jt _ ↦ ?_
    split_ifs
    · exact intervalIntegral.integral_congr fun s _ ↦ hper_t x s _
    · rfl
  let Fjt : Fin 2 → ℝ → ℝ := fun jt x ↦
    if foldTActive q t₀ dt jt = true then
      ∫ s in (foldTLo q t₀ jt)..(foldTHi q t₀ dt jt), f x s
    else 0
  have hFjt_cont (jt : Fin 2) : Continuous (Fjt jt) := by
    dsimp [Fjt]
    split_ifs
    · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hf_cont (foldTLo q t₀ jt) (foldTHi q t₀ dt jt)
    · exact continuous_const
  calc
    ∫ p in Set.Icc x₀ (x₀ + dx) ×ˢ Set.Icc t₀ (t₀ + dt), f p.1 p.2
        = ∫ x in x₀..(x₀ + dx), ∫ t in t₀..(t₀ + dt), f x t :=
          setIntegral_Icc_prod_eq_interval (f := f) hf_cont
            (le_add_of_nonneg_right hdx0) (le_add_of_nonneg_right hdt0)
    _ = ∫ x in x₀..(x₀ + dx), (Fjt 0 x + Fjt 1 x) := by
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          rw [ht_int x, Fin.sum_univ_two]
    _ = (∫ x in x₀..(x₀ + dx), Fjt 0 x) + ∫ x in x₀..(x₀ + dx), Fjt 1 x :=
          intervalIntegral.integral_add
            ((hFjt_cont 0).intervalIntegrable x₀ (x₀ + dx))
            ((hFjt_cont 1).intervalIntegrable x₀ (x₀ + dx))
    _ = ∑ jt : Fin 2, ∫ x in x₀..(x₀ + dx), Fjt jt x :=
          (Fin.sum_univ_two fun jt : Fin 2 ↦ ∫ x in x₀..(x₀ + dx), Fjt jt x).symm
    _ = ∑ jt : Fin 2, ∑ jx : Fin 2,
          if foldXActive q x₀ dx jx = true then
            ∫ y in (foldXLo q x₀ jx)..(foldXHi q x₀ dx jx),
              Fjt jt (y + (foldXK q x₀ jx : ℝ) / (q : ℝ))
          else 0 := by
          refine Finset.sum_congr rfl fun jt _ ↦ ?_
          exact hFX.2 (Fjt jt) (hFjt_cont jt) hdx0
    _ = ∑ jx : Fin 2, ∑ jt : Fin 2,
          if foldXActive q x₀ dx jx = true ∧ foldTActive q t₀ dt jt = true then
            ∫ p in Set.Icc (foldXLo q x₀ jx) (foldXHi q x₀ dx jx) ×ˢ
              Set.Icc (foldTLo q t₀ jt) (foldTHi q t₀ dt jt), f p.1 p.2
          else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun jx _ ↦ Finset.sum_congr rfl fun jt _ ↦ ?_
          by_cases hxa : foldXActive q x₀ dx jx = true <;>
            by_cases hta : foldTActive q t₀ dt jt = true
          · simp only [hxa, hta, and_self, ↓reduceIte, Fjt]
            have hxl := (hFX.1 jx hxa).1.le
            have htl := (hFT.1 jt hta).1.le
            rw [setIntegral_Icc_prod_eq_interval (f := f) hf_cont hxl htl]
            refine intervalIntegral.integral_congr fun y _ ↦ ?_
            exact intervalIntegral.integral_congr fun s _ ↦ hper_x y _ s
          · simp only [eq_true hxa, eq_false hta, Fjt, and_false, ↓reduceIte,
              intervalIntegral.integral_zero]
          · simp only [eq_false hxa, false_and, ↓reduceIte]
          · simp only [eq_false hxa, false_and, ↓reduceIte]

private lemma qPeriod_sum_repartition {q : ℕ} {𝒬 : Finset (Set (ℝ × ℝ))}
    (activeX activeT : Set (ℝ × ℝ) → Fin 2 → Bool)
    (xPieces : Finset (Set (ℝ × ℝ) × Fin 2))
    (hxPieces : ∀ p, p ∈ xPieces ↔ p.1 ∈ 𝒬 ∧ activeX p.1 p.2 = true)
    (color : Set (ℝ × ℝ) × Fin 2 → Fin (2 * (q + 1)))
    (rectOf : Set (ℝ × ℝ) × Fin 2 → Fin 2 → Set (ℝ × ℝ))
    (subFinset : Fin (2 * (q + 1)) → Fin 2 → Finset (Set (ℝ × ℝ) × Fin 2))
    (hsub : ∀ c jt p, p ∈ subFinset c jt ↔ p ∈ xPieces ∧ color p = c ∧ activeT p.1 jt = true)
    (bin : Fin (2 * (q + 1)) → Fin 2 → Finset (Set (ℝ × ℝ)))
    (hbin : ∀ c jt, bin c jt = (subFinset c jt).image (fun p ↦ rectOf p jt))
    (hbin_inj : ∀ c jt,
      Set.InjOn (fun p ↦ rectOf p jt) ((subFinset c jt) : Set (Set (ℝ × ℝ) × Fin 2)))
    (ℬ : Fin (4 * (q + 1)) → Finset (Set (ℝ × ℝ)))
    (hℬ : ∀ i : Fin (4 * (q + 1)), ℬ i = bin ⟨i.val / 2, by omega⟩ ⟨i.val % 2, by omega⟩)
    (F : ℝ → ℝ → ℝ)
    (hQ_eq : ∀ Q ∈ 𝒬, ∫ p in Q, F p.1 p.2 =
      ∑ jx : Fin 2, ∑ jt : Fin 2,
        if activeX Q jx = true ∧ activeT Q jt = true then
          ∫ p in rectOf (Q, jx) jt, F p.1 p.2
        else 0) :
    ∑ Q ∈ 𝒬, ∫ p in Q, F p.1 p.2 =
      ∑ i : Fin (4 * (q + 1)), ∑ R ∈ ℬ i, ∫ p in R, F p.1 p.2 := by
  classical
  calc
    ∑ Q ∈ 𝒬, ∫ p in Q, F p.1 p.2
        = ∑ Q ∈ 𝒬, ∑ jx : Fin 2, ∑ jt : Fin 2,
            if activeX Q jx = true ∧ activeT Q jt = true then
              ∫ p in rectOf (Q, jx) jt, F p.1 p.2
            else 0 := Finset.sum_congr rfl hQ_eq
    _ = ∑ p ∈ 𝒬 ×ˢ (Finset.univ : Finset (Fin 2)),
          if activeX p.1 p.2 = true then
            ∑ jt : Fin 2,
              if activeT p.1 jt = true then
                ∫ r in rectOf p jt, F r.1 r.2
              else 0
          else 0 := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun Q _ ↦ Finset.sum_congr rfl fun jx _ ↦ ?_
          split_ifs with hxa
          · refine Finset.sum_congr rfl fun jt _ ↦ ?_
            by_cases hta : activeT Q jt = true <;> simp [hxa, hta]
          · simp [hxa]
    _ = ∑ p ∈ xPieces, ∑ jt : Fin 2,
          if activeT p.1 jt = true then
            ∫ r in rectOf p jt, F r.1 r.2
          else 0 := by
          rw [← Finset.sum_filter]
          congr 1
          ext p
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, hxPieces]
    _ = ∑ jt : Fin 2, ∑ p ∈ xPieces,
          if activeT p.1 jt = true then
            ∫ r in rectOf p jt, F r.1 r.2
          else 0 := Finset.sum_comm
    _ = ∑ jt : Fin 2, ∑ c : Fin (2 * (q + 1)),
          ∑ p ∈ xPieces.filter (fun p ↦ color p = c),
            if activeT p.1 jt = true then
              ∫ r in rectOf p jt, F r.1 r.2
            else 0 := by
          refine Finset.sum_congr rfl fun jt _ ↦ ?_
          exact (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
    _ = ∑ jt : Fin 2, ∑ c : Fin (2 * (q + 1)),
          ∑ R ∈ bin c jt, ∫ r in R, F r.1 r.2 := by
          refine Finset.sum_congr rfl fun jt _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
          have hfeq : (xPieces.filter (fun p ↦ color p = c)).filter
              (fun p ↦ activeT p.1 jt = true) = subFinset c jt := by
            ext p
            simp only [Finset.mem_filter, hsub]
            tauto
          rw [← Finset.sum_filter, hfeq, hbin c jt]
          exact (Finset.sum_image (f := fun R ↦ ∫ r in R, F r.1 r.2) (hbin_inj c jt)).symm
    _ = ∑ i : Fin (4 * (q + 1)), ∑ R ∈ ℬ i, ∫ r in R, F r.1 r.2 := by
          rw [← Finset.sum_product']
          refine Finset.sum_bij'
            (fun p _ ↦ ⟨2 * p.2.val + p.1.val, by omega⟩)
            (fun i _ ↦ (⟨i.val % 2, by omega⟩, ⟨i.val / 2, by omega⟩))
            ?_ ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro _ _; exact Finset.mem_univ _
          · intro p _
            ext
            · dsimp; omega
            · dsimp; omega
          · intro i _
            ext; dsimp; omega
          · intro p _
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            rw [hℬ]
            congr 1 <;> ext <;> dsimp <;> omega

/-- **Periodicity folding lemma (`lem:qPeriod`)**:
given `1 ≤ q` and a one-dimensional collection `𝒬` of axis-parallel rectangles
`Q = [x₀, x₀ + dx] ×ˢ [t₀, t₀ + dt]` with `[x₀, x₀ + dx] ⊆ [0, 1]`, `dx ≤ 1 / q`, and
`dt ≤ L_t ≤ 1 / q²`, there exist at most `4 * (q + 1)` collections
`ℬ : Fin (4 * (q + 1)) → Finset (Set (ℝ × ℝ))` such that every `R ∈ ℬ i` is an axis-parallel
rectangle inside `[0, 1 / q] ×ˢ [0, 1 / q²]` of height at most `L_t`, each `ℬ i` is a
one-dimensional collection, and for every `M : ℕ`,
`∑ Q ∈ 𝒬, ∫ p in Q, ‖W_M(q p.1, q² p.2)‖^4 ≤ ∑ i, ∑ R ∈ ℬ i, ∫ p in R, ‖W_M(q p.1, q² p.2)‖^4`. -/
theorem qPeriod_folding_lemma {q : ℕ} (hq : 1 ≤ q) {L_t : ℝ}
    (hLt_q : L_t ≤ 1 / (q : ℝ) ^ 2) {𝒬 : Finset (Set (ℝ × ℝ))}
    (h𝒬 : IsOneDimRectCollection 𝒬)
    (hrect : ∀ Q ∈ 𝒬, ∃ x₀ t₀ dx dt, 0 ≤ dx ∧ 0 ≤ dt ∧ dx ≤ 1 / (q : ℝ) ∧ dt ≤ L_t ∧
      Q = Set.Icc x₀ (x₀ + dx) ×ˢ Set.Icc t₀ (t₀ + dt) ∧ Set.Icc x₀ (x₀ + dx) ⊆ Set.Icc 0 1) :
    ∃ (ℬ : Fin (4 * (q + 1)) → Finset (Set (ℝ × ℝ))),
      (∀ i, IsOneDimRectCollection (ℬ i)) ∧
      (∀ i, ∀ R ∈ ℬ i, ∃ y₀ s₀ dy ds, 0 < dy ∧ 0 < ds ∧ ds ≤ L_t ∧
        R = Set.Icc y₀ (y₀ + dy) ×ˢ Set.Icc s₀ (s₀ + ds) ∧
        R ⊆ Set.Icc (0 : ℝ) (1 / (q : ℝ)) ×ˢ Set.Icc (0 : ℝ) (1 / (q : ℝ) ^ 2)) ∧
      ∀ (M : ℕ),
        ∑ Q ∈ 𝒬, ∫ p in Q, ‖quadWeylSum M ((q : ℝ) * p.1) ((q : ℝ) ^ 2 * p.2)‖ ^ 4 ≤
          ∑ i, ∑ R ∈ ℬ i,
            ∫ p in R, ‖quadWeylSum M ((q : ℝ) * p.1) ((q : ℝ) ^ 2 * p.2)‖ ^ 4 := by
  classical
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let param : Set (ℝ × ℝ) → ℝ × ℝ × ℝ × ℝ := fun Q ↦
    if h : Q ∈ 𝒬 then
      let x₀ := Classical.choose (hrect Q h)
      let t₀ := Classical.choose (Classical.choose_spec (hrect Q h))
      let dx := Classical.choose (Classical.choose_spec (Classical.choose_spec (hrect Q h)))
      let dt := Classical.choose (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (hrect Q h))))
      (x₀, t₀, dx, dt)
    else (0, 0, 0, 0)
  have hparam_spec (Q : Set (ℝ × ℝ)) (hQ : Q ∈ 𝒬) :
      0 ≤ (param Q).2.2.1 ∧ 0 ≤ (param Q).2.2.2 ∧
      (param Q).2.2.1 ≤ 1 / (q : ℝ) ∧ (param Q).2.2.2 ≤ L_t ∧
      Q = Set.Icc (param Q).1 ((param Q).1 + (param Q).2.2.1) ×ˢ
        Set.Icc (param Q).2.1 ((param Q).2.1 + (param Q).2.2.2) ∧
      Set.Icc (param Q).1 ((param Q).1 + (param Q).2.2.1) ⊆ Set.Icc 0 1 := by
    dsimp [param]; rw [dite_eq_left hQ]
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (hrect Q hQ))))
  let activeX : Set (ℝ × ℝ) → Fin 2 → Bool :=
    fun Q jx ↦ foldXActive q (param Q).1 (param Q).2.2.1 jx
  let activeT : Set (ℝ × ℝ) → Fin 2 → Bool :=
    fun Q jt ↦ foldTActive q (param Q).2.1 (param Q).2.2.2 jt
  let xPieces : Finset (Set (ℝ × ℝ) × Fin 2) :=
    (𝒬 ×ˢ Finset.univ).filter fun p ↦ activeX p.1 p.2 = true
  let lo : Set (ℝ × ℝ) × Fin 2 → ℝ := fun p ↦ foldXLo q (param p.1).1 p.2
  let hi : Set (ℝ × ℝ) × Fin 2 → ℝ := fun p ↦ foldXHi q (param p.1).1 (param p.1).2.2.1 p.2
  have hxSpec (p : Set (ℝ × ℝ) × Fin 2) (hp : p ∈ xPieces) :
      p.1 ∈ 𝒬 ∧ lo p < hi p ∧ Set.Icc (lo p) (hi p) ⊆ Set.Icc 0 (1 / (q : ℝ)) ∧
      0 ≤ foldXK q (param p.1).1 p.2 ∧ foldXK q (param p.1).1 p.2 ≤ (q : ℤ) ∧
      ∀ y ∈ Set.Icc (lo p) (hi p),
        y + (foldXK q (param p.1).1 p.2 : ℝ) / (q : ℝ) ∈
          Set.Icc (param p.1).1 ((param p.1).1 + (param p.1).2.2.1) := by
    rw [Finset.mem_filter, Finset.mem_product] at hp
    have hQ := hp.1.1
    have hsp := hparam_spec p.1 hQ
    have hx₀ : 0 ≤ (param p.1).1 := (hsp.2.2.2.2.2 ⟨le_rfl, by linarith⟩).1
    have hx1 : (param p.1).1 + (param p.1).2.2.1 ≤ 1 :=
      (hsp.2.2.2.2.2 ⟨by linarith, le_rfl⟩).2
    exact ⟨hQ, (foldX_spec hq hx₀ hsp.2.2.1 hx1).1 p.2 hp.2⟩
  have hmult : ∀ y : ℝ,
      (xPieces.filter fun p ↦ y ∈ Set.Icc (lo p) (hi p)).card ≤ 2 * (q + 1) := by
    intro y
    let F := xPieces.filter fun p ↦ y ∈ Set.Icc (lo p) (hi p)
    let g : Set (ℝ × ℝ) × Fin 2 → Set (ℝ × ℝ) × ℤ :=
      fun p ↦ (p.1, foldXK q (param p.1).1 p.2)
    have hginj : Set.InjOn g (F : Set (Set (ℝ × ℝ) × Fin 2)) := by
      intro p₁ _ p₂ _ heq
      have hQeq : p₁.1 = p₂.1 := congrArg (fun z : Set (ℝ × ℝ) × ℤ ↦ z.1) heq
      have hkeq : foldXK q (param p₁.1).1 p₁.2 = foldXK q (param p₂.1).1 p₂.2 :=
        congrArg (fun z : Set (ℝ × ℝ) × ℤ ↦ z.2) heq
      rw [hQeq] at hkeq
      have htag : p₁.2 = p₂.2 := by
        have hp12 : p₁.2.val = 0 ∨ p₁.2.val = 1 := by omega
        have hp22 : p₂.2.val = 0 ∨ p₂.2.val = 1 := by omega
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        rcases hp12 with h1 | h1 <;> rcases hp22 with h2 | h2
        · exact Fin.ext (by omega)
        · have hp1 : p₁.2 = 0 := Fin.ext h1
          have hp2 : p₂.2 = 1 := Fin.ext h2
          rw [hp1, hp2] at hkeq
          simp only [foldXK, ↓reduceIte, h10] at hkeq
          omega
        · have hp1 : p₁.2 = 1 := Fin.ext h1
          have hp2 : p₂.2 = 0 := Fin.ext h2
          rw [hp1, hp2] at hkeq
          simp only [foldXK, ↓reduceIte, h10] at hkeq
          omega
        · exact Fin.ext (by omega)
      exact Prod.ext hQeq htag
    have himg_sub : F.image g ⊆ (Finset.Icc (0 : ℤ) q).biUnion fun k ↦
        (𝒬.filter fun Q ↦ (y + (k : ℝ) / (q : ℝ)) ∈ Prod.fst '' Q).image fun Q ↦ (Q, k) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨p, hpF, rfl⟩
      rcases Finset.mem_filter.mp hpF with ⟨hpP, hyI⟩
      obtain ⟨hQ, _, _, hk0, hkq, hy_in⟩ := hxSpec p hpP
      refine Finset.mem_biUnion.mpr ⟨foldXK q (param p.1).1 p.2,
        Finset.mem_Icc.mpr ⟨hk0, hkq⟩, Finset.mem_image.mpr ⟨p.1, Finset.mem_filter.mpr
          ⟨hQ, ?_⟩, rfl⟩⟩
      have hsp := hparam_spec p.1 hQ
      have hfst_p : Prod.fst '' p.1 =
          Set.Icc (param p.1).1 ((param p.1).1 + (param p.1).2.2.1) := by
        conv_lhs => rw [hsp.2.2.2.2.1]
        exact Set.fst_image_prod _ (Set.nonempty_Icc.2 (by linarith [hsp.2.1]))
      rw [hfst_p]
      exact hy_in y hyI
    calc
      F.card = (F.image g).card := (Finset.card_image_of_injOn hginj).symm
      _ ≤ ((Finset.Icc (0 : ℤ) q).biUnion fun k ↦
            (𝒬.filter fun Q ↦ (y + (k : ℝ) / (q : ℝ)) ∈ Prod.fst '' Q).image
              fun Q ↦ (Q, k)).card := Finset.card_le_card himg_sub
      _ ≤ ∑ k ∈ Finset.Icc (0 : ℤ) q,
            ((𝒬.filter fun Q ↦ (y + (k : ℝ) / (q : ℝ)) ∈ Prod.fst '' Q).image
              fun Q ↦ (Q, k)).card := Finset.card_biUnion_le
      _ ≤ ∑ k ∈ Finset.Icc (0 : ℤ) q,
            (𝒬.filter fun Q ↦ (y + (k : ℝ) / (q : ℝ)) ∈ Prod.fst '' Q).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ ≤ ∑ _k ∈ Finset.Icc (0 : ℤ) q, 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          by_cases hy01 : y + (k : ℝ) / (q : ℝ) ∈ Set.Icc (0 : ℝ) 1
          · exact h𝒬 _ hy01
          · have hemp : 𝒬.filter (fun Q ↦ (y + (k : ℝ) / (q : ℝ)) ∈ Prod.fst '' Q) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro Q hQ hmem
              have hsp := hparam_spec Q hQ
              have hfst_Q : Prod.fst '' Q =
                  Set.Icc (param Q).1 ((param Q).1 + (param Q).2.2.1) := by
                conv_lhs => rw [hsp.2.2.2.2.1]
                exact Set.fst_image_prod _ (Set.nonempty_Icc.2 (by linarith [hsp.2.1]))
              rw [hfst_Q] at hmem
              exact hy01 (hsp.2.2.2.2.2 hmem)
            rw [hemp, Finset.card_empty]
            exact zero_le_two
      _ = 2 * (q + 1) := by
          rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
          have : ((q : ℤ) + 1 - 0).toNat = q + 1 := by omega
          rw [this]; push_cast; ring
  obtain ⟨color, hcolor⟩ := greedy_interval_coloring
    (fun p hp ↦ (hxSpec p hp).2.1.le) (by omega : 1 ≤ 2 * (q + 1)) hmult
  let rectOf : Set (ℝ × ℝ) × Fin 2 → Fin 2 → Set (ℝ × ℝ) := fun p jt ↦
    Set.Icc (lo p) (hi p) ×ˢ
      Set.Icc (foldTLo q (param p.1).2.1 jt) (foldTHi q (param p.1).2.1 (param p.1).2.2.2 jt)
  let subFinset : Fin (2 * (q + 1)) → Fin 2 → Finset (Set (ℝ × ℝ) × Fin 2) := fun c jt ↦
    xPieces.filter fun p ↦ color p = c ∧ activeT p.1 jt = true
  let bin : Fin (2 * (q + 1)) → Fin 2 → Finset (Set (ℝ × ℝ)) := fun c jt ↦
    (subFinset c jt).image (fun p ↦ rectOf p jt)
  let ℬ : Fin (4 * (q + 1)) → Finset (Set (ℝ × ℝ)) := fun i ↦
    bin ⟨i.val / 2, by omega⟩ ⟨i.val % 2, by omega⟩
  have hbin_inj (c : Fin (2 * (q + 1))) (jt : Fin 2) :
      Set.InjOn (fun p ↦ rectOf p jt)
        ((subFinset c jt) : Set (Set (ℝ × ℝ) × Fin 2)) := by
    intro p₁ hp₁ p₂ hp₂ hreq
    rcases Finset.mem_filter.mp hp₁ with ⟨hp₁P, hc₁, hta₁⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨hp₂P, hc₂, _⟩
    by_contra hne
    have hdisj := hcolor p₁ hp₁P p₂ hp₂P hne (hc₁.trans hc₂.symm)
    have ht1 := (foldT_spec hq (param p₁.1).2.1 (param p₁.1).2.2.2
      ((hparam_spec p₁.1 (hxSpec p₁ hp₁P).1).2.2.2.1.trans hLt_q)).1 jt hta₁
    have hfst1 : Prod.fst '' rectOf p₁ jt = Set.Icc (lo p₁) (hi p₁) :=
      Set.fst_image_prod _ (Set.nonempty_Icc.2 ht1.1.le)
    have hfst2 : lo p₁ ∈ Prod.fst '' rectOf p₁ jt := by
      rw [hfst1]; exact ⟨le_rfl, (hxSpec p₁ hp₁P).2.1.le⟩
    have hfst2' : lo p₁ ∈ Prod.fst '' rectOf p₂ jt := by
      dsimp only at hreq
      exact hreq ▸ hfst2
    rcases hfst2' with ⟨⟨u, v⟩, huv, rfl⟩
    exact Set.disjoint_left.mp hdisj ⟨le_rfl, (hxSpec p₁ hp₁P).2.1.le⟩ huv.1
  refine ⟨ℬ, fun i x₀ _ ↦ ?_, fun i R hR ↦ ?_, fun M ↦ ?_⟩
  · let c : Fin (2 * (q + 1)) := ⟨i.val / 2, by omega⟩
    let jt : Fin 2 := ⟨i.val % 2, by omega⟩
    have hle1 : ((ℬ i).filter fun R ↦ x₀ ∈ Prod.fst '' R).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro R₁ hR₁ R₂ hR₂
      rw [Finset.mem_filter] at hR₁ hR₂
      rcases Finset.mem_image.mp hR₁.1 with ⟨p₁, hp₁, rfl⟩
      rcases Finset.mem_image.mp hR₂.1 with ⟨p₂, hp₂, rfl⟩
      rcases Finset.mem_filter.mp hp₁ with ⟨hp₁P, hc₁, _⟩
      rcases Finset.mem_filter.mp hp₂ with ⟨hp₂P, hc₂, _⟩
      have hx1 : x₀ ∈ Set.Icc (lo p₁) (hi p₁) := by
        rcases hR₁.2 with ⟨q₁, hq₁, rfl⟩; exact hq₁.1
      have hx2 : x₀ ∈ Set.Icc (lo p₂) (hi p₂) := by
        rcases hR₂.2 with ⟨q₂, hq₂, rfl⟩; exact hq₂.1
      by_contra hneR
      have hnep : p₁ ≠ p₂ := fun heq ↦ hneR (congrArg (fun p ↦ rectOf p jt) heq)
      exact Set.disjoint_left.mp (hcolor p₁ hp₁P p₂ hp₂P hnep (hc₁.trans hc₂.symm)) hx1 hx2
    exact hle1.trans (by decide)
  · let c : Fin (2 * (q + 1)) := ⟨i.val / 2, by omega⟩
    let jt : Fin 2 := ⟨i.val % 2, by omega⟩
    rcases Finset.mem_image.mp hR with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hpP, _, hta⟩
    obtain ⟨hQ, hx_lt, hx_sub, -, -, -⟩ := hxSpec p hpP
    have hsp := hparam_spec p.1 hQ
    obtain ⟨ht_lt, hds_le, ht_sub⟩ :=
      (foldT_spec hq (param p.1).2.1 (param p.1).2.2.2 (hsp.2.2.2.1.trans hLt_q)).1 jt hta
    refine ⟨lo p, foldTLo q (param p.1).2.1 jt, hi p - lo p,
      foldTHi q (param p.1).2.1 (param p.1).2.2.2 jt - foldTLo q (param p.1).2.1 jt,
      sub_pos.mpr hx_lt, sub_pos.mpr ht_lt, hds_le.trans hsp.2.2.2.1, ?_,
      Set.prod_mono hx_sub ht_sub⟩
    dsimp [rectOf]
    rw [add_sub_cancel, add_sub_cancel]
  · let f : ℝ → ℝ → ℝ := fun x t ↦ ‖quadWeylSum M ((q : ℝ) * x) ((q : ℝ) ^ 2 * t)‖ ^ 4
    have hf_cont : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2 :=
      (((continuous_quadWeylSum M).comp
        (Continuous.prodMk (continuous_const.mul continuous_fst)
          (continuous_const.mul continuous_snd))).norm).pow 4
    have hper_x (y : ℝ) (kx : ℤ) (s : ℝ) : f (y + (kx : ℝ) / (q : ℝ)) s = f y s := by
      dsimp [f]
      have hx : (q : ℝ) * (y + (kx : ℝ) / (q : ℝ)) = (q : ℝ) * y + (kx : ℝ) := by
        rw [mul_add, mul_div_cancel₀ _ hq_pos.ne']
      rw [hx, quadWeylSum_add_int_left]
    have hper_t (x s : ℝ) (kt : ℤ) : f x (s + (kt : ℝ) / (q : ℝ) ^ 2) = f x s := by
      dsimp [f]
      have ht : (q : ℝ) ^ 2 * (s + (kt : ℝ) / (q : ℝ) ^ 2) = (q : ℝ) ^ 2 * s + (kt : ℝ) := by
        rw [mul_add, mul_div_cancel₀ _ (by positivity)]
      rw [ht, quadWeylSum_add_int_right]
    have hQ_eq (Q : Set (ℝ × ℝ)) (hQ : Q ∈ 𝒬) :
        ∫ p in Q, f p.1 p.2 = ∑ jx : Fin 2, ∑ jt : Fin 2,
          if activeX Q jx = true ∧ activeT Q jt = true then
            ∫ p in rectOf (Q, jx) jt, f p.1 p.2
          else 0 := by
      have hsp := hparam_spec Q hQ
      have hx₀ : 0 ≤ (param Q).1 := (hsp.2.2.2.2.2 ⟨le_rfl, by linarith [hsp.1]⟩).1
      have hx1 : (param Q).1 + (param Q).2.2.1 ≤ 1 :=
        (hsp.2.2.2.2.2 ⟨by linarith [hsp.1], le_rfl⟩).2
      conv_lhs => rw [hsp.2.2.2.2.1]
      exact fold_rect_split hq hx₀ hsp.1 hsp.2.2.1 hx1 hsp.2.1 (hsp.2.2.2.1.trans hLt_q)
        hf_cont hper_x hper_t
    have hxP_iff : ∀ p, p ∈ xPieces ↔ p.1 ∈ 𝒬 ∧ activeX p.1 p.2 = true := fun p ↦ by
      simp [xPieces]
    have hsub_iff : ∀ c jt p,
        p ∈ subFinset c jt ↔ p ∈ xPieces ∧ color p = c ∧ activeT p.1 jt = true :=
      fun c jt p ↦ by simp [subFinset]
    exact le_of_eq (qPeriod_sum_repartition activeX activeT xPieces hxP_iff color rectOf
      subFinset hsub_iff bin (fun _ _ ↦ rfl) hbin_inj ℬ (fun _ ↦ rfl) f hQ_eq)

/-! ### Part 4: Parabolic Rescaling & Combined Single-`q` Estimate (`sec:largeq`, `eq:induct3`) -/

private lemma largeq_bin_bound {q : ℕ} (hq : 1 ≤ q) {L_t : ℝ} (hLt : 0 ≤ L_t)
    (B_i : Finset (Set (ℝ × ℝ))) (hB1D : IsOneDimRectCollection B_i)
    (hBrect : ∀ R ∈ B_i, ∃ y₀ s₀ dy ds, 0 < dy ∧ 0 < ds ∧ ds ≤ L_t ∧
      R = Set.Icc y₀ (y₀ + dy) ×ˢ Set.Icc s₀ (s₀ + ds) ∧
      R ⊆ Set.Icc (0 : ℝ) (1 / (q : ℝ)) ×ˢ Set.Icc (0 : ℝ) (1 / (q : ℝ) ^ 2))
    (F : ℝ → ℝ → ℝ) (G : ℝ → ℝ)
    (hF_cont : Continuous fun p : ℝ × ℝ ↦ F p.1 p.2)
    (hG_cont : Continuous G) (hG_nn : ∀ x, 0 ≤ G x)
    (hFG : ∀ x t : ℝ, F x t ≤ G x)
    (hrescale : ∀ y₀ s₀ dy ds : ℝ, 0 ≤ dy → 0 ≤ ds →
      (q : ℝ) ^ 3 * ∫ r in Set.Icc y₀ (y₀ + dy) ×ˢ Set.Icc s₀ (s₀ + ds),
          F ((q : ℝ) * r.1) ((q : ℝ) ^ 2 * r.2) =
        ∫ p in Set.Icc ((q : ℝ) * y₀) ((q : ℝ) * y₀ + (q : ℝ) * dy) ×ˢ
          Set.Icc ((q : ℝ) ^ 2 * s₀) ((q : ℝ) ^ 2 * s₀ + (q : ℝ) ^ 2 * ds), F p.1 p.2) :
    ∑ R ∈ B_i, ∫ p in R, F ((q : ℝ) * p.1) ((q : ℝ) ^ 2 * p.2) ≤
      2 * (L_t / (q : ℝ)) * ∫ x in (0 : ℝ)..1, G x := by
  classical
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq3_pos : (0 : ℝ) < (q : ℝ) ^ 3 := pow_pos hq_pos 3
  let scaleMap : ℝ × ℝ → ℝ × ℝ := fun p ↦ ((q : ℝ) * p.1, (q : ℝ) ^ 2 * p.2)
  have hscale_inj : Function.Injective scaleMap := by
    intro p₁ p₂ h
    ext
    · exact mul_left_cancel₀ hq_pos.ne' (congrArg Prod.fst h)
    · exact mul_left_cancel₀ (by positivity : (q : ℝ) ^ 2 ≠ 0) (congrArg Prod.snd h)
  have himg_rect (y₀ dy s₀ ds : ℝ) :
      scaleMap '' (Set.Icc y₀ (y₀ + dy) ×ˢ Set.Icc s₀ (s₀ + ds)) =
        Set.Icc ((q : ℝ) * y₀) ((q : ℝ) * y₀ + (q : ℝ) * dy) ×ˢ
          Set.Icc ((q : ℝ) ^ 2 * s₀) ((q : ℝ) ^ 2 * s₀ + (q : ℝ) ^ 2 * ds) := by
    ext ⟨u, v⟩
    constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, hst⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hst
      exact ⟨⟨mul_le_mul_of_nonneg_left hx.1 hq_pos.le,
        (mul_le_mul_of_nonneg_left hx.2 hq_pos.le).trans_eq (by ring)⟩,
        ⟨mul_le_mul_of_nonneg_left ht.1 (by positivity),
        (mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans_eq (by ring)⟩⟩
    · rintro ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
      refine ⟨⟨u / (q : ℝ), v / (q : ℝ) ^ 2⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
      · exact (le_div_iff₀ hq_pos).mpr (by linarith)
      · exact (div_le_iff₀ hq_pos).mpr (by linarith)
      · exact (le_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) ^ 2)).mpr (by linarith)
      · exact (div_le_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) ^ 2)).mpr (by linarith)
      · dsimp [scaleMap]; ext <;> field_simp [hq_pos.ne']
  let Y_i : Finset (Set (ℝ × ℝ)) := B_i.image (fun R ↦ scaleMap '' R)
  have hY_1D : IsOneDimRectCollection Y_i := by
    intro u hu
    let x : ℝ := u / (q : ℝ)
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      exact ⟨div_nonneg hu.1 hq_pos.le, (div_le_one hq_pos).mpr (hu.2.trans hq1)⟩
    let filtY := @Finset.filter _ (fun R' ↦ u ∈ Prod.fst '' R') (Classical.decPred _) Y_i
    let filtB := @Finset.filter _ (fun R ↦ x ∈ Prod.fst '' R) (Classical.decPred _) B_i
    have hsub : filtY ⊆ filtB.image (fun R ↦ scaleMap '' R) := by
      intro R' hR'
      rw [Finset.mem_filter] at hR'
      rcases Finset.mem_image.mp hR'.1 with ⟨R, hRB, rfl⟩
      refine Finset.mem_image.mpr ⟨R, Finset.mem_filter.mpr ⟨hRB, ?_⟩, rfl⟩
      rcases hR'.2 with ⟨p, ⟨r, hr, hpr⟩, hpu⟩
      have hq1 : (q : ℝ) * r.1 = u := by dsimp [scaleMap] at hpr; rw [← hpu, ← hpr]
      exact ⟨r, hr, by dsimp [x]; rw [← hq1]; field_simp [hq_pos.ne']⟩
    calc
      filtY.card ≤ (filtB.image (fun R ↦ scaleMap '' R)).card := Finset.card_le_card hsub
      _ ≤ filtB.card := Finset.card_image_le
      _ ≤ 2 := hB1D x hx_mem
  have hY_rect : ∀ R' ∈ Y_i, ∃ y₀ s₀ dy ds, 0 ≤ dy ∧ 0 ≤ ds ∧ ds ≤ (q : ℝ) ^ 2 * L_t ∧
      R' = Set.Icc y₀ (y₀ + dy) ×ˢ Set.Icc s₀ (s₀ + ds) ∧
      Set.Icc y₀ (y₀ + dy) ⊆ Set.Icc 0 1 := by
    intro R' hR'
    rcases Finset.mem_image.mp hR' with ⟨R, hRB, rfl⟩
    rcases hBrect R hRB with ⟨y₀, s₀, dy, ds, hdy, hds, hdsL, rfl, hRsub⟩
    refine ⟨(q : ℝ) * y₀, (q : ℝ) ^ 2 * s₀, (q : ℝ) * dy, (q : ℝ) ^ 2 * ds,
      mul_nonneg hq_pos.le hdy.le, mul_nonneg (by positivity) hds.le,
      mul_le_mul_of_nonneg_left hdsL (by positivity), himg_rect y₀ dy s₀ ds, ?_⟩
    intro u hu
    have hMem : (y₀, s₀) ∈ Set.Icc y₀ (y₀ + dy) ×ˢ Set.Icc s₀ (s₀ + ds) :=
      ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩
    have hMem2 : (y₀ + dy, s₀) ∈ Set.Icc y₀ (y₀ + dy) ×ˢ Set.Icc s₀ (s₀ + ds) :=
      ⟨⟨by linarith, le_rfl⟩, ⟨le_rfl, by linarith⟩⟩
    have hy0_nn : 0 ≤ y₀ := (hRsub hMem).1.1
    have hy1_le : y₀ + dy ≤ 1 / (q : ℝ) := (hRsub hMem2).1.2
    have hmul_le : (q : ℝ) * (y₀ + dy) ≤ 1 := by linarith [(le_div_iff₀ hq_pos).mp hy1_le]
    exact ⟨by nlinarith [hu.1, hy0_nn, hq_pos.le], by linarith [hu.2, hmul_le]⟩
  have hY_int :
      (q : ℝ) ^ 3 * ∑ R ∈ B_i, ∫ p in R, F ((q : ℝ) * p.1) ((q : ℝ) ^ 2 * p.2) =
        ∑ R' ∈ Y_i, ∫ p in R', F p.1 p.2 := by
    rw [Finset.mul_sum]
    calc
      ∑ R ∈ B_i, (q : ℝ) ^ 3 * ∫ p in R, F ((q : ℝ) * p.1) ((q : ℝ) ^ 2 * p.2)
          = ∑ R ∈ B_i, ∫ p in scaleMap '' R, F p.1 p.2 := by
            refine Finset.sum_congr rfl fun R hR ↦ ?_
            rcases hBrect R hR with ⟨y₀, s₀, dy, ds, hdy, hds, -, rfl, -⟩
            rw [himg_rect y₀ dy s₀ ds]
            exact hrescale y₀ s₀ dy ds hdy.le hds.le
      _ = ∑ R' ∈ Y_i, ∫ p in R', F p.1 p.2 := by
          symm
          exact Finset.sum_image (f := fun R' ↦ ∫ p in R', F p.1 p.2)
            (fun R₁ _ R₂ _ h ↦ hscale_inj.image_injective h)
  have hY_dom :
      ∑ R' ∈ Y_i, ∫ p in R', F p.1 p.2 ≤
        2 * ((q : ℝ) ^ 2 * L_t) * ∫ x in (0 : ℝ)..1, G x :=
    sum_setIntegral_le_two_mul_integral_sup (f := F) (mul_nonneg (by positivity) hLt)
      hY_1D hY_rect hF_cont hG_cont (fun x _ ↦ hG_nn x) (fun _ _ p _ ↦ hFG p.1 p.2)
  have hmul_le :
      (q : ℝ) ^ 3 * ∑ R ∈ B_i, ∫ p in R, F ((q : ℝ) * p.1) ((q : ℝ) ^ 2 * p.2) ≤
        (q : ℝ) ^ 3 * (2 * (L_t / (q : ℝ)) * ∫ x in (0 : ℝ)..1, G x) := by
    rw [hY_int]
    refine hY_dom.trans_eq ?_
    field_simp [hq_pos.ne']
  exact le_of_mul_le_mul_left hmul_le hq3_pos

/-- **Combined single-`q` large-`q` $L^4$ rectangle estimate (`sec:largeq`,
`eq:induct1`–`eq:induct3`)**:
for `1 ≤ q`, `0 ≤ L_t ≤ 1 / q²`, `0 ≤ R`, and any one-dimensional collection `𝒬` of rectangles
`Q = [x₀, x₀ + dx] ×ˢ [t₀, t₀ + dt] ⊆ [0, 1] × ℝ` with `dx ≤ 1 / q`, `dt ≤ L_t`, and time
approximation `|p.2 - a_Q / q| ≤ min (R / q) (1 / q²)` for some `a_Q` coprime to `q`,
`∑ Q ∈ 𝒬, ∫ p in Q, ‖W_N(p)‖^4 ≤`
`80000 q² (1 + log q)² L_t ∫_0^1 (quadWeylMax (N / q) x)^4 dx + 16 L_t (2 q + 4 π N² R)^4`. -/
theorem largeq_single_q_L4_le {N q : ℕ} (hq : 1 ≤ q) {L_t R : ℝ} (hLt : 0 ≤ L_t)
    (hLt_q : L_t ≤ 1 / (q : ℝ) ^ 2) (hR : 0 ≤ R) {𝒬 : Finset (Set (ℝ × ℝ))}
    (h𝒬 : IsOneDimRectCollection 𝒬)
    (hrect : ∀ Q ∈ 𝒬, ∃ x₀ t₀ dx dt, 0 ≤ dx ∧ 0 ≤ dt ∧ dx ≤ 1 / (q : ℝ) ∧ dt ≤ L_t ∧
      Q = Set.Icc x₀ (x₀ + dx) ×ˢ Set.Icc t₀ (t₀ + dt) ∧ Set.Icc x₀ (x₀ + dx) ⊆ Set.Icc 0 1)
    (happrox : ∀ Q ∈ 𝒬, ∃ a : ℤ, Nat.Coprime a.natAbs q ∧
      ∀ p ∈ Q, |p.2 - (a : ℝ) / (q : ℝ)| ≤ R / (q : ℝ) ∧
        |p.2 - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ Q ∈ 𝒬, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 ≤
      80000 * (q : ℝ) ^ 2 * (1 + Real.log (q : ℝ)) ^ 2 * L_t *
          (∫ x in (0 : ℝ)..1, (quadWeylMax (N / q) x) ^ 4) +
        16 * L_t * (2 * (q : ℝ) + 4 * Real.pi * (N : ℝ) ^ 2 * R) ^ 4 := by
  classical
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let Cw : ℝ := 5000 * (q : ℝ) ^ 2 * (1 + Real.log (q : ℝ)) ^ 2
  let Ce : ℝ := 8 * (2 * (q : ℝ) + 4 * Real.pi * (N : ℝ) ^ 2 * R) ^ 4
  have hQ_step (Q : Set (ℝ × ℝ)) (hQ : Q ∈ 𝒬) :
      ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 ≤
        Cw * (∫ p in Q, ‖quadWeylSum (N / q) ((q : ℝ) * p.1) ((q : ℝ) ^ 2 * p.2)‖ ^ 4) +
          Ce * volume.real Q := by
    rcases hrect Q hQ with ⟨x₀, t₀, dx, dt, -, -, -, -, hQeq, -⟩
    rcases happrox Q hQ with ⟨a, ha, hp_dist⟩
    exact integral_quadWeylSum_pow_four_largeq_le (N := N) hq ha hR ⟨x₀, t₀, hQeq⟩
      (fun p hp ↦ (hp_dist p hp).1) (fun p hp ↦ (hp_dist p hp).2)
  have hsum_step :
      ∑ Q ∈ 𝒬, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 ≤
        Cw * (∑ Q ∈ 𝒬, ∫ p in Q, ‖quadWeylSum (N / q) ((q : ℝ) * p.1) ((q : ℝ) ^ 2 * p.2)‖ ^ 4) +
          Ce * (∑ Q ∈ 𝒬, volume.real Q) := by
    calc
      ∑ Q ∈ 𝒬, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4
          ≤ ∑ Q ∈ 𝒬,
              (Cw * (∫ p in Q, ‖quadWeylSum (N / q) ((q : ℝ) * p.1) ((q : ℝ) ^ 2 * p.2)‖ ^ 4) +
                Ce * volume.real Q) := Finset.sum_le_sum hQ_step
      _ = Cw * (∑ Q ∈ 𝒬, ∫ p in Q, ‖quadWeylSum (N / q) ((q : ℝ) * p.1) ((q : ℝ) ^ 2 * p.2)‖ ^ 4) +
            Ce * (∑ Q ∈ 𝒬, volume.real Q) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hvol_sum : ∑ Q ∈ 𝒬, volume.real Q ≤ 2 * L_t := by
    have hvol_eq (Q : Set (ℝ × ℝ)) : volume.real Q = ∫ _p in Q, (1 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
    simp_rw [hvol_eq]
    have hbound := sum_setIntegral_le_two_mul_integral_sup hLt h𝒬
      (fun Q hQ ↦ by
        rcases hrect Q hQ with ⟨x₀, t₀, dx, dt, hdx, hdt, _, hdtL, hQeq, hsub⟩
        exact ⟨x₀, t₀, dx, dt, hdx, hdt, hdtL, hQeq, hsub⟩)
      (f := fun _ _ ↦ (1 : ℝ)) (g := fun _ ↦ (1 : ℝ))
      continuous_const continuous_const (fun _ _ ↦ zero_le_one) (fun _ _ _ _ ↦ le_rfl)
    simpa using hbound
  obtain ⟨ℬ, hℬ1D, hℬrect, hℬint⟩ := qPeriod_folding_lemma hq hLt_q h𝒬 hrect
  have hbin_bound (i : Fin (4 * (q + 1))) :
      ∑ R ∈ ℬ i, ∫ p in R, ‖quadWeylSum (N / q) ((q : ℝ) * p.1) ((q : ℝ) ^ 2 * p.2)‖ ^ 4 ≤
        2 * (L_t / (q : ℝ)) * ∫ x in (0 : ℝ)..1, (quadWeylMax (N / q) x) ^ 4 := by
    refine largeq_bin_bound hq hLt (ℬ i) (hℬ1D i) (hℬrect i)
      (fun x t ↦ ‖quadWeylSum (N / q) x t‖ ^ 4) (fun x ↦ (quadWeylMax (N / q) x) ^ 4)
      (((continuous_quadWeylSum (N / q)).norm).pow 4)
      ((continuous_quadWeylMax (N / q)).pow 4)
      (fun x ↦ pow_nonneg (quadWeylMax_nonneg (N / q) x) 4)
      (fun x t ↦ pow_le_pow_left₀ (norm_nonneg _)
        (norm_quadWeylSum_le_quadWeylMax (N / q) x t) 4)
      fun y₀ s₀ dy ds hdy hds ↦ ?_
    have hres := setIntegral_quadWeylSum_rescale (M := N / q) hq
      (y₀ := y₀) (y₁ := y₀ + dy) (s₀ := s₀) (s₁ := s₀ + ds)
      (by linarith) (by linarith)
    rwa [mul_add, mul_add] at hres
  let I_max : ℝ := ∫ x in (0 : ℝ)..1, (quadWeylMax (N / q) x) ^ 4
  have hI_nn : 0 ≤ I_max := intervalIntegral.integral_nonneg zero_le_one
    fun x _ ↦ pow_nonneg (quadWeylMax_nonneg (N / q) x) 4
  have hmain_sum :
      ∑ Q ∈ 𝒬, ∫ p in Q, ‖quadWeylSum (N / q) ((q : ℝ) * p.1) ((q : ℝ) ^ 2 * p.2)‖ ^ 4 ≤
        16 * L_t * I_max := by
    calc
      ∑ Q ∈ 𝒬, ∫ p in Q, ‖quadWeylSum (N / q) ((q : ℝ) * p.1) ((q : ℝ) ^ 2 * p.2)‖ ^ 4
          ≤ ∑ i : Fin (4 * (q + 1)), ∑ R ∈ ℬ i,
              ∫ p in R, ‖quadWeylSum (N / q) ((q : ℝ) * p.1) ((q : ℝ) ^ 2 * p.2)‖ ^ 4 :=
            hℬint (N / q)
      _ ≤ ∑ _i : Fin (4 * (q + 1)), (2 * (L_t / (q : ℝ)) * I_max) :=
          Finset.sum_le_sum fun i _ ↦ hbin_bound i
      _ = 8 * (((q : ℝ) + 1) / (q : ℝ)) * L_t * I_max := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          push_cast; field_simp [hq_pos.ne']; ring
      _ ≤ 8 * 2 * L_t * I_max := by
          have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
          have hratio : ((q : ℝ) + 1) / (q : ℝ) ≤ 2 := (div_le_iff₀ hq_pos).mpr (by linarith)
          have h1 : 0 ≤ 8 * L_t * I_max := mul_nonneg (mul_nonneg (by norm_num) hLt) hI_nn
          calc
            8 * (((q : ℝ) + 1) / (q : ℝ)) * L_t * I_max
                = (((q : ℝ) + 1) / (q : ℝ)) * (8 * L_t * I_max) := by ring
            _ ≤ 2 * (8 * L_t * I_max) := mul_le_mul_of_nonneg_right hratio h1
            _ = 8 * 2 * L_t * I_max := by ring
      _ = 16 * L_t * I_max := by ring
  have hCw_nn : 0 ≤ Cw := by dsimp [Cw]; positivity
  have hCe_nn : 0 ≤ Ce := by dsimp [Ce]; positivity
  calc
    ∑ Q ∈ 𝒬, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4
        ≤ Cw * (∑ Q ∈ 𝒬, ∫ p in Q,
              ‖quadWeylSum (N / q) ((q : ℝ) * p.1) ((q : ℝ) ^ 2 * p.2)‖ ^ 4) +
            Ce * (∑ Q ∈ 𝒬, volume.real Q) := hsum_step
    _ ≤ Cw * (16 * L_t * I_max) + Ce * (2 * L_t) :=
        add_le_add (mul_le_mul_of_nonneg_left hmain_sum hCw_nn)
          (mul_le_mul_of_nonneg_left hvol_sum hCe_nn)
    _ = 80000 * (q : ℝ) ^ 2 * (1 + Real.log (q : ℝ)) ^ 2 * L_t * I_max +
          16 * L_t * (2 * (q : ℝ) + 4 * Real.pi * (N : ℝ) ^ 2 * R) ^ 4 := by
        dsimp [Cw, Ce]; ring

end Papers.arxiv_2011_09885
end
end
