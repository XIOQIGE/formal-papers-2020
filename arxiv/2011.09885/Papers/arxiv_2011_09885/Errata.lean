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

public import Papers.arxiv_2011_09885.Defs

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Source Discrepancy Counterexamples for Barron's $L^4$ Weyl Maximal Estimate

Compiling Lean 4 counterexamples verifying the statement discrepancy in Section 4 (Lemma 4.1,
lines 287–291) of `main.tex` (Alex Barron, *An $L^4$ maximal estimate for quadratic Weyl sums*,
`arXiv:2011.09885v4`):

The literal sum $S_M(x, t) = \sum_{h=1}^M h^{-1} |w_M(x + h / M, t)|$
(`Papers.arxiv_2011_09885.barronCompletionSum`) fails $|w_N(x, t)| \lesssim S_M(x, t)$ uniformly
for $1 \le N \le M$ both because the $h = 0$ mode $|w_M(x, t)|$ is omitted
(`Papers.arxiv_2011_09885.not_exists_norm_quadWeylSum_le_mul_barronCompletionSum`, at $N = M$,
$x = t = 0$, where $|w_M(0, 0)| = M$ while $S_M(0, 0) = 1$), and—even after adding
$|w_M(x, t)|$—because the asymmetric weight $1 / h$ underweights $h = M - 1$
(`Papers.arxiv_2011_09885.not_exists_norm_quadWeylSum_le_mul_add_barronCompletionSum`, at $M = 2K$,
$N = K$, $x = 1 / M$, $t = 0$, where $|w_M(1/M, 0)| = 0$, $S_M(1/M, 0) = M / (M - 1)$, while
$|w_K(1/M, 0)| \ge K / 2$). Replacing $S_M$ by the symmetric cyclic completion sum
`Papers.arxiv_2011_09885.cyclicCompletionSum` repairs the inequality while preserving the
logarithmic weight loss $O(\log M)$ in Section 4.1.

## Main declarations

* `Papers.arxiv_2011_09885.quadWeylSum_div_zero_eq_zero`,
  `Papers.arxiv_2011_09885.barronCompletionSum_zero_zero`,
  `Papers.arxiv_2011_09885.not_exists_norm_quadWeylSum_le_mul_barronCompletionSum`,
  `Papers.arxiv_2011_09885.barronCompletionSum_inv_zero`,
  `Papers.arxiv_2011_09885.norm_quadWeylSum_half_inv_ge`,
  `Papers.arxiv_2011_09885.not_exists_norm_quadWeylSum_le_mul_add_barronCompletionSum`.

## Source correspondence

`main.tex`:
* Lemma 4.1 (lines 287–291): counterexamples refuting the literal `barronCompletionSum`
  formulation (`not_exists_norm_quadWeylSum_le_mul_barronCompletionSum` and
  `not_exists_norm_quadWeylSum_le_mul_add_barronCompletionSum`).

## Formalization notes

See `Papers/arxiv_2011_09885/README.md` (`## Formalization Notes`). The repaired completion
inequality using `Papers.arxiv_2011_09885.cyclicCompletionSum` is proved in
`Papers.arxiv_2011_09885.Dimension`.
-/

@[expose] public section

noncomputable section

open Complex Finset GaussSum
open scoped Real

namespace Papers.arxiv_2011_09885

private lemma quadWeylSum_zero_time (N : ℕ) (x : ℝ) :
    quadWeylSum N x 0 =
      ∑ n ∈ Icc 1 N, Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) ^ n := by
  rw [quadWeylSum_def]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [← Complex.exp_nat_mul]; congr 1
  simp only [Complex.ofReal_zero, mul_zero, add_zero]; ring

private lemma sum_Icc_one_pow_eq_mul_geom {N : ℕ} (ζ : ℂ) :
    ∑ n ∈ Icc 1 N, ζ ^ n = ζ * ∑ i ∈ range N, ζ ^ i := by
  rw [mul_sum]
  refine sum_bij' (fun n _ ↦ n - 1) (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_ ?_
  · intro n hn; rw [mem_Icc] at hn; rw [mem_range]; omega
  · intro i hi; rw [mem_range] at hi; rw [mem_Icc]; omega
  · intro n hn; rw [mem_Icc] at hn; omega
  · intro i _; omega
  · intro n hn
    rw [mem_Icc] at hn
    conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ']

/-- Vanishing of `quadWeylSum M (k / M) 0` for `1 ≤ M` and `1 ≤ k < M`, as a sum of nontrivial
$M$-th roots of unity over `Finset.Icc 1 M`. -/
theorem quadWeylSum_div_zero_eq_zero {M k : ℕ} (hM : 1 ≤ M) (hk1 : 1 ≤ k) (hkM : k < M) :
    quadWeylSum M ((k : ℝ) / (M : ℝ)) 0 = 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) / (M : ℝ) : ℝ))
  have hζ_ne : ζ ≠ 1 := by
    dsimp [ζ]
    rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast, mul_div_assoc']
    exact (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (by omega)).not.mpr
      (Nat.not_dvd_of_pos_of_lt hk1 hkM)
  have hζM : ζ ^ M = 1 := by
    dsimp [ζ]; rw [← Complex.exp_nat_mul]
    have harg : (M : ℂ) * (2 * (Real.pi : ℂ) * Complex.I *
        (((k : ℝ) / (M : ℝ) : ℝ) : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [show (M : ℂ) ≠ 0 by exact_mod_cast (by omega : M ≠ 0)]
    rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
  rw [quadWeylSum_zero_time]
  change ∑ n ∈ Icc 1 M, ζ ^ n = 0
  rw [sum_Icc_one_pow_eq_mul_geom, geom_sum_eq hζ_ne, hζM, sub_self, zero_div, mul_zero]

/-- Exact evaluation of the literal completion sum at zero frequencies:
`barronCompletionSum M 0 0 = 1` for every `M ≥ 1`. -/
theorem barronCompletionSum_zero_zero {M : ℕ} (hM : 1 ≤ M) :
    barronCompletionSum M 0 0 = 1 := by
  rw [barronCompletionSum_def]
  have hIcc : Icc 1 M = insert M (Icc 1 (M - 1)) := by
    ext h; simp only [mem_Icc, mem_insert]; omega
  have hnot : M ∉ Icc 1 (M - 1) := by simp only [mem_Icc]; omega
  have hzero : ∑ h ∈ Icc 1 (M - 1),
      (1 / (h : ℝ)) * ‖quadWeylSum M (0 + (h : ℝ) / (M : ℝ)) 0‖ = 0 :=
    sum_eq_zero fun h hh ↦ by
      rw [mem_Icc] at hh
      rw [zero_add, quadWeylSum_div_zero_eq_zero hM hh.1 (by omega), norm_zero, mul_zero]
  rw [hIcc, sum_insert hnot, hzero, add_zero, zero_add,
    div_self (Nat.cast_ne_zero.mpr (by omega)), show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num,
    show quadWeylSum M ((1 : ℤ) : ℝ) 0 = quadWeylSum M (0 + ((1 : ℤ) : ℝ)) 0 by rw [zero_add],
    quadWeylSum_add_int_left, quadWeylSum_zero_zero, Complex.norm_natCast]
  field_simp [Nat.cast_ne_zero.mpr (by omega : M ≠ 0)]

/-- Disproof of the literal completion bound without the `h = 0` term (Lemma 4.1):
`‖quadWeylSum N x t‖ ≤ C * barronCompletionSum M x t` fails to hold uniformly over `1 ≤ N ≤ M`
and `(x, t)` (witnessed at `N = M`, `x = 0`, `t = 0`). -/
theorem not_exists_norm_quadWeylSum_le_mul_barronCompletionSum :
    ¬ ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M → ∀ N : ℕ, 1 ≤ N → N ≤ M → ∀ x t : ℝ,
      ‖quadWeylSum N x t‖ ≤ C * barronCompletionSum M x t := by
  rintro ⟨C, hC⟩
  let M : ℕ := Nat.floor (max C 0) + 2
  have hM : 1 ≤ M := by omega
  have h := hC M hM M hM le_rfl 0 0
  rw [quadWeylSum_zero_zero, Complex.norm_natCast, barronCompletionSum_zero_zero hM, mul_one] at h
  have hle : C ≤ max C 0 := le_max_left _ _
  have hlt : max C 0 < (M : ℝ) := by
    have h1 := Nat.lt_floor_add_one (max C 0)
    have hM_eq : (M : ℝ) = (Nat.floor (max C 0) : ℝ) + 2 := by dsimp [M]; push_cast; ring
    linarith
  linarith

/-- Exact evaluation at `x = 1 / M, t = 0` for `M ≥ 2`: `quadWeylSum M (1 / M) 0 = 0`, while
`barronCompletionSum M (1 / M) 0 = M / (M - 1)`. -/
theorem barronCompletionSum_inv_zero {M : ℕ} (hM : 2 ≤ M) :
    quadWeylSum M (1 / (M : ℝ)) 0 = 0 ∧
      barronCompletionSum M (1 / (M : ℝ)) 0 = (M : ℝ) / ((M : ℝ) - 1) := by
  have hw0 : quadWeylSum M (1 / (M : ℝ)) 0 = 0 := by
    simpa using quadWeylSum_div_zero_eq_zero (M := M) (k := 1) (by omega) le_rfl (by omega)
  refine ⟨hw0, ?_⟩
  rw [barronCompletionSum_def]
  have hsplit1 : Icc 1 M = insert M (Icc 1 (M - 1)) := by
    ext h; simp only [mem_Icc, mem_insert]; omega
  have hsplit2 : Icc 1 (M - 1) = insert (M - 1) (Icc 1 (M - 2)) := by
    ext h; simp only [mem_Icc, mem_insert]; omega
  have hM_term :
      (1 / (M : ℝ)) * ‖quadWeylSum M (1 / (M : ℝ) + (M : ℝ) / (M : ℝ)) 0‖ = 0 := by
    rw [show (1 : ℝ) / (M : ℝ) + (M : ℝ) / (M : ℝ) = 1 / (M : ℝ) + ((1 : ℤ) : ℝ) by
        rw [div_self (Nat.cast_ne_zero.mpr (by omega))]; norm_num,
      quadWeylSum_add_int_left, hw0, norm_zero, mul_zero]
  have hmid_zero : ∑ h ∈ Icc 1 (M - 2),
      (1 / (h : ℝ)) * ‖quadWeylSum M (1 / (M : ℝ) + (h : ℝ) / (M : ℝ)) 0‖ = 0 :=
    sum_eq_zero fun h hh ↦ by
      rw [mem_Icc] at hh
      rw [show (1 : ℝ) / (M : ℝ) + (h : ℝ) / (M : ℝ) = ((1 + h : ℕ) : ℝ) / (M : ℝ) by
        push_cast; ring, quadWeylSum_div_zero_eq_zero (by omega) (by omega) (by omega),
        norm_zero, mul_zero]
  have hsurv : (1 / ((M - 1 : ℕ) : ℝ)) *
      ‖quadWeylSum M (1 / (M : ℝ) + ((M - 1 : ℕ) : ℝ) / (M : ℝ)) 0‖ =
      (M : ℝ) / ((M : ℝ) - 1) := by
    have hadd : (1 : ℝ) / (M : ℝ) + ((M - 1 : ℕ) : ℝ) / (M : ℝ) = ((1 : ℤ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
      field_simp [Nat.cast_ne_zero.mpr (by omega : M ≠ 0)]; ring
    rw [hadd, show quadWeylSum M ((1 : ℤ) : ℝ) 0 = quadWeylSum M (0 + ((1 : ℤ) : ℝ)) 0 by
        rw [zero_add], quadWeylSum_add_int_left, quadWeylSum_zero_zero, Complex.norm_natCast,
      Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
    ring
  rw [hsplit1, sum_insert (by simp only [mem_Icc]; omega), hM_term, zero_add,
    hsplit2, sum_insert (by simp only [mem_Icc]; omega), hmid_zero, add_zero, hsurv]

/-- Half-sum lower bound at `M = 2 * K`, `N = K`, `x = 1 / M`, `t = 0`:
for every `K ≥ 2`, `(K : ℝ) / 2 ≤ ‖quadWeylSum K (1 / ((2 * K : ℕ) : ℝ)) 0‖`. -/
theorem norm_quadWeylSum_half_inv_ge {K : ℕ} (hK : 2 ≤ K) :
    (K : ℝ) / 2 ≤ ‖quadWeylSum K (1 / ((2 * K : ℕ) : ℝ)) 0‖ := by
  have hKR_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  let θ : ℝ := Real.pi / (K : ℝ)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hKR_pos
  have hθ_lt : θ < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < K))
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((1 / ((2 * K : ℕ) : ℝ) : ℝ) : ℂ))
  have hζ_arg : 2 * (Real.pi : ℂ) * Complex.I * ((1 / ((2 * K : ℕ) : ℝ) : ℝ) : ℂ) =
      Complex.I * (θ : ℂ) := by
    dsimp [θ]; push_cast; field_simp [hKR_pos.ne']
  have hζ_norm : ‖ζ‖ = 1 := by dsimp [ζ]; rw [hζ_arg, Complex.norm_exp_I_mul_ofReal]
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hζ_ne : ζ ≠ 1 := fun heq ↦ by
    have hzero : ‖ζ - 1‖ = 0 := by rw [heq, sub_self, norm_zero]
    dsimp [ζ] at hzero
    rw [hζ_arg, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
      abs_of_pos (mul_pos zero_lt_two hsin_pos)] at hzero
    linarith
  have hζK : ζ ^ K = -1 := by
    dsimp [ζ]; rw [← Complex.exp_nat_mul]
    have harg : (K : ℂ) * (2 * (Real.pi : ℂ) * Complex.I *
        ((1 / ((2 * K : ℕ) : ℝ) : ℝ) : ℂ)) = (Real.pi : ℂ) * Complex.I := by
      push_cast; field_simp [show (K : ℂ) ≠ 0 by exact_mod_cast (by omega : K ≠ 0)]
    rw [harg, Complex.exp_pi_mul_I]
  have hval : quadWeylSum K (1 / ((2 * K : ℕ) : ℝ)) 0 = ζ * (-2) / (ζ - 1) := by
    rw [quadWeylSum_zero_time]
    change ∑ n ∈ Icc 1 K, ζ ^ n = ζ * (-2) / (ζ - 1)
    rw [sum_Icc_one_pow_eq_mul_geom, geom_sum_eq hζ_ne, hζK, mul_div_assoc]; ring_nf
  have hden : ‖ζ - 1‖ = 2 * Real.sin (θ / 2) := by
    dsimp [ζ]
    rw [hζ_arg, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
      abs_of_pos (mul_pos zero_lt_two hsin_pos)]
  have hnorm : ‖quadWeylSum K (1 / ((2 * K : ℕ) : ℝ)) 0‖ = 1 / Real.sin (θ / 2) := by
    rw [hval, norm_div, norm_mul, hζ_norm, one_mul, show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num,
      Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos zero_lt_two, hden]
    field_simp [hsin_pos.ne']
  have hsin_le : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le (by positivity)
  have hinv_ge : 2 / θ ≤ 1 / Real.sin (θ / 2) := by
    rw [div_le_div_iff₀ (by positivity) hsin_pos]; nlinarith
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hK_le : (K : ℝ) / 2 ≤ 2 / θ := by
    dsimp [θ]; rw [div_div_eq_mul_div, le_div_iff₀ Real.pi_pos]; nlinarith
  rw [hnorm]; exact hK_le.trans hinv_ge

/-- Disproof of the literal completion bound even with `‖quadWeylSum M x t‖` added (Lemma 4.1):
the non-symmetric weight `1 / h` fails uniformly over `2 ≤ M` and
`1 ≤ N ≤ M` (witnessed at `M = 2 * K`, `N = K`, `x = 1 / M`, `t = 0`). -/
theorem not_exists_norm_quadWeylSum_le_mul_add_barronCompletionSum :
    ¬ ∃ C : ℝ, ∀ M : ℕ, 2 ≤ M → ∀ N : ℕ, 1 ≤ N → N ≤ M → ∀ x t : ℝ,
      ‖quadWeylSum N x t‖ ≤ C * (‖quadWeylSum M x t‖ + barronCompletionSum M x t) := by
  rintro ⟨C, hC⟩
  let K : ℕ := Nat.floor (max (4 * C) 0) + 2
  have hK : 2 ≤ K := by omega
  let M : ℕ := 2 * K
  have hM : 2 ≤ M := by omega
  have h := hC M hM K (by omega) (by omega) (1 / (M : ℝ)) 0
  obtain ⟨hw0, hs0⟩ := barronCompletionSum_inv_zero hM
  rw [hw0, norm_zero, zero_add, hs0] at h
  have hge := norm_quadWeylSum_half_inv_ge hK
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hdiv_le : (M : ℝ) / ((M : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hrhs : C * ((M : ℝ) / ((M : ℝ) - 1)) ≤ 2 * max C 0 := by
    calc C * ((M : ℝ) / ((M : ℝ) - 1))
        ≤ max C 0 * ((M : ℝ) / ((M : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg (by linarith) (by linarith))
      _ ≤ max C 0 * 2 := mul_le_mul_of_nonneg_left hdiv_le (le_max_right _ _)
      _ = 2 * max C 0 := by ring
  have hK_lt : 4 * max C 0 < (K : ℝ) := by
    have h1 := Nat.lt_floor_add_one (max (4 * C) 0)
    have hK_eq : (K : ℝ) = (Nat.floor (max (4 * C) 0) : ℝ) + 2 := by dsimp [K]; push_cast; ring
    have hmax : 4 * max C 0 = max (4 * C) 0 := by
      rcases le_total C 0 with hC0 | hC0
      · rw [max_eq_right hC0, max_eq_right (by linarith : 4 * C ≤ 0), mul_zero]
      · rw [max_eq_left hC0, max_eq_left (by linarith : 0 ≤ 4 * C)]
    linarith
  have hhalf : (K : ℝ) / 2 ≤ 2 * max C 0 := hge.trans (h.trans hrhs)
  linarith

end Papers.arxiv_2011_09885
end
end
