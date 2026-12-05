module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Mosunov, "On the Area of the
   Fundamental Region of a Binary Form Associated with Algebraic Trigonometric Quantities",
   arXiv:2012.13274, https://arxiv.org/abs/2012.13274, DOI: https://doi.org/10.1112/mtk.12087.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_13274.ChebyshevSecond

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Papers.arxiv_2012_13274.ChebyshevTBeanBound

/-!
# Folded Trig Sums, Tail Integrals, and Degree-4 Secant Bound for $U_n$ (`arXiv:2012.13274`)

This module develops the analytic core used to compare Bean's invariant $Q(U_n)$ of the Chebyshev
binary form of the second kind against Mosunov's scaled Bean form $S_n$ (`arXiv:2012.13274`, §8):

1. **Folded angle sums**:
   - Exact telescoping bounds for $\sum_{k=0}^{n} \sin(\theta_k(s) / (n + 1))$ and the exact
     identity $\sum_{k=0}^{n} \sin^2(\theta_k(s) / (n + 1)) = (n + 1) / 2$.
   - Hölder interpolation bounding $\sum_{k=0}^{n} \sin(\theta_k(s) / (n + 1))^{1 + 2/n}$.
2. **Area split and tail integral bounds**:
   - Decomposition of $A_{U_n}$ into `tailIntegralU n` and the folded core integral over
     $[0, \pi / 2]$.
   - Explicit upper bounds on `tailIntegralU n` for all $n \ge 1$ and a 6-panel Riemann bound
     at $n = 4$.
3. **Degree-$4$ secant envelope**:
   - Uniform upper bound $\sum_{k=0}^{4} \sin(\theta_k(s) / 5)^{3/2} \le 2.81$ on $[0, \pi / 2]$
     via piecewise secant linearization and Cauchy–Schwarz.

## Main declarations

- `Papers.arxiv_2012_13274.foldedAngleU`, `Papers.arxiv_2012_13274.tailIntegralU`.
- `Papers.arxiv_2012_13274.sum_sin_foldedAngleU_le`,
  `Papers.arxiv_2012_13274.sum_sin_sq_foldedAngleU_eq`,
  `Papers.arxiv_2012_13274.sum_sin_rpow_foldedAngleU_le_holder`.
- `Papers.arxiv_2012_13274.fundamentalRegionArea_chebyshevUForm_eq_split`.
- `Papers.arxiv_2012_13274.tailIntegralU_lt_two_thirds`,
  `Papers.arxiv_2012_13274.tailIntegralU_le_half_split`,
  `Papers.arxiv_2012_13274.tailIntegralU_four_le`.
- `Papers.arxiv_2012_13274.sum_sin_rpow_foldedAngleU_four_le`.

## Source correspondence

Supports Proposition 8.1 (, `lines 1034–1106`) of
`mosunov-chebyshev-area.tex` (`arXiv:2012.13274`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_13274

open Filter MeasureTheory Polynomial Polynomial.Chebyshev Set Topology
open scoped BigOperators

/-! ### Section 1: Folded Angle Definition and Basic Properties -/

/-- The $k$-th folded branch angle $\theta_k(s)$ associated with the $n + 1$ preimages of
$|\sin((n + 1) \theta)| = \sin s$ on $(0, \pi / 2)$. -/
noncomputable def foldedAngleU (k : ℕ) (s : ℝ) : ℝ :=
  if Even k then ((k / 2 : ℕ) : ℝ) * Real.pi + s else ((k / 2 + 1 : ℕ) : ℝ) * Real.pi - s

/-- Definitional expansion of `foldedAngleU`. -/
theorem foldedAngleU_def (k : ℕ) (s : ℝ) :
    foldedAngleU k s =
      if Even k then ((k / 2 : ℕ) : ℝ) * Real.pi + s
      else ((k / 2 + 1 : ℕ) : ℝ) * Real.pi - s := by
  unfold foldedAngleU; rfl

/-- For each branch index `k`, `s ↦ foldedAngleU k s` is continuous. -/
theorem continuous_foldedAngleU (k : ℕ) : Continuous (foldedAngleU k) := by
  unfold foldedAngleU
  split_ifs <;> fun_prop

private lemma foldedAngleU_zero (s : ℝ) : foldedAngleU 0 s = s := by
  simp [foldedAngleU]

private lemma foldedAngleU_one (s : ℝ) : foldedAngleU 1 s = Real.pi - s := by
  simp [foldedAngleU]

private lemma foldedAngleU_two (s : ℝ) : foldedAngleU 2 s = Real.pi + s := by
  have h2 : Even (2 : ℕ) := by decide
  simp [foldedAngleU, h2]

private lemma foldedAngleU_three (s : ℝ) : foldedAngleU 3 s = 2 * Real.pi - s := by
  have h3 : ¬ Even (3 : ℕ) := by decide
  simp [foldedAngleU, h3]

private lemma foldedAngleU_four (s : ℝ) : foldedAngleU 4 s = 2 * Real.pi + s := by
  have h4 : Even (4 : ℕ) := by decide
  simp [foldedAngleU, h4]

private lemma foldedAngleU_add_two (k : ℕ) (s : ℝ) :
    foldedAngleU (k + 2) s = foldedAngleU k s + Real.pi := by
  simp only [foldedAngleU, show Even (k + 2) ↔ Even k by simp [Nat.even_add]]
  split_ifs
  · rw [Nat.add_div_right _ two_pos, Nat.cast_add, Nat.cast_one]; ring
  · rw [Nat.add_div_right _ two_pos, Nat.cast_add, Nat.cast_one]; ring

private lemma foldedAngleU_mem_Ioo {n k : ℕ} (hk : k < n + 1) {s : ℝ}
    (hs : s ∈ Ioo 0 (Real.pi / 2)) :
    foldedAngleU k s ∈ Ioo 0 (((n : ℝ) + 1) * Real.pi / 2) := by
  dsimp only [foldedAngleU]; split_ifs with hev
  · obtain ⟨m, rfl⟩ := hev
    rw [show m + m = 2 * m by ring, Nat.mul_div_right m two_pos]
    have hm0 : (0 : ℝ) ≤ (m : ℝ) * Real.pi := by positivity
    have hle : (2 * (m : ℝ) + 1) ≤ (n : ℝ) + 1 := by
      exact_mod_cast (by omega : 2 * m + 1 ≤ n + 1)
    exact ⟨by linarith [hs.1], by nlinarith [hs.2, Real.pi_pos]⟩
  · have hodd : 2 * (k / 2 + 1) = k + 1 := by rw [Nat.even_iff] at hev; omega
    have hcast : (2 : ℝ) * ((k / 2 + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hodd
    have hle : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast hk
    have hpi_eq : ((k / 2 + 1 : ℕ) : ℝ) * Real.pi = ((k : ℝ) + 1) * (Real.pi / 2) := by
      linear_combination (Real.pi / 2) * hcast
    rw [hpi_eq]
    exact ⟨by nlinarith [hs.2, Real.pi_pos], by nlinarith [hs.1, Real.pi_pos]⟩

/-- For `k < n + 1` and `s ∈ (0, π / 2)`, `sin (foldedAngleU k s / (n + 1))` lies in `(0, 1]`. -/
theorem sin_foldedAngleU_bounds {n k : ℕ} (hk : k < n + 1) {s : ℝ}
    (hs : s ∈ Ioo 0 (Real.pi / 2)) :
    0 < Real.sin (foldedAngleU k s / ((n : ℝ) + 1)) ∧
      Real.sin (foldedAngleU k s / ((n : ℝ) + 1)) ≤ 1 := by
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hfa := foldedAngleU_mem_Ioo hk hs
  exact ⟨Real.sin_pos_of_pos_of_lt_pi (div_pos hfa.1 hN)
    ((div_lt_iff₀ hN).mpr (by nlinarith [hfa.2, Real.pi_pos])), Real.sin_le_one _⟩

/-- For `k < n + 1` and `s ∈ [0, π / 2]`, `sin (foldedAngleU k s / (n + 1)) ≥ 0`. -/
theorem sin_foldedAngleU_nonneg {n k : ℕ} (hk : k < n + 1) {s : ℝ}
    (hs : s ∈ Icc 0 (Real.pi / 2)) :
    0 ≤ Real.sin (foldedAngleU k s / ((n : ℝ) + 1)) := by
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlo : 0 ≤ foldedAngleU k s := by
    dsimp only [foldedAngleU]; split_ifs
    · have : (0 : ℝ) ≤ ((k / 2 : ℕ) : ℝ) * Real.pi := by positivity
      linarith [hs.1]
    · have hge1 : (1 : ℝ) ≤ ((k / 2 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ k / 2 + 1)
      nlinarith [hs.2, Real.pi_pos]
  have hhi : foldedAngleU k s ≤ ((n : ℝ) + 1) * (Real.pi / 2) := by
    dsimp only [foldedAngleU]; split_ifs with hev
    · obtain ⟨m, rfl⟩ := hev
      rw [show m + m = 2 * m by ring, Nat.mul_div_right m two_pos]
      have hle : (2 * (m : ℝ) + 1) ≤ (n : ℝ) + 1 := by
        exact_mod_cast (by omega : 2 * m + 1 ≤ n + 1)
      nlinarith [hs.2, Real.pi_pos]
    · have hodd : 2 * (k / 2 + 1) = k + 1 := by rw [Nat.even_iff] at hev; omega
      have hcast : (2 : ℝ) * ((k / 2 + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hodd
      have hle : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast hk
      have hpi_eq : ((k / 2 + 1 : ℕ) : ℝ) * Real.pi = ((k : ℝ) + 1) * (Real.pi / 2) := by
        linear_combination (Real.pi / 2) * hcast
      rw [hpi_eq]
      nlinarith [hs.1, Real.pi_pos]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg hlo hN.le)
    ((div_le_iff₀ hN).mpr (by nlinarith [Real.pi_pos]))

/-- Nonnegativity of the folded core integral appearing in the area split of `chebyshevUForm n`. -/
theorem coreIntegralU_nonneg (n : ℕ) :
    0 ≤ (2 / ((n : ℝ) + 1)) * ∫ s in (0 : ℝ)..(Real.pi / 2),
      (Real.sin s) ^ (-((2 : ℝ) / n)) *
        ∑ k ∈ Finset.range (n + 1),
          (Real.sin (foldedAngleU k s / ((n : ℝ) + 1))) ^ (1 + (2 : ℝ) / n) := by
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun s hs ↦ ?_)
  refine mul_nonneg
    (Real.rpow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2, Real.pi_pos])) _)
    (Finset.sum_nonneg fun k hk ↦
      Real.rpow_nonneg (sin_foldedAngleU_nonneg (Finset.mem_range.mp hk) hs) _)

/-! ### Section 2: Exact Trigonometric Sums and Hölder Interpolation -/

private lemma sum_two_mul_sin_foldedAngleU_partial (m : ℕ) (s B : ℝ) :
    ∑ k ∈ Finset.range (m + 1),
        2 * Real.sin (Real.pi * B / 2) * Real.sin (foldedAngleU k s * B) =
      2 * Real.cos ((Real.pi / 2 - s) * B) -
        Real.cos ((foldedAngleU m s + Real.pi / 2) * B) -
        Real.cos ((foldedAngleU (m + 1) s - Real.pi / 2) * B) := by
  have hprod : ∀ x y : ℝ, 2 * Real.sin x * Real.sin y = Real.cos (y - x) - Real.cos (y + x) :=
    fun x y ↦ by rw [Real.cos_sub, Real.cos_add]; ring
  induction m with
  | zero =>
    rw [Finset.sum_range_one, hprod, foldedAngleU_zero, foldedAngleU_one,
      show Real.cos (s * B - Real.pi * B / 2) = Real.cos ((Real.pi / 2 - s) * B) by
        rw [← Real.cos_neg]; congr 1; ring,
      show (Real.pi - s - Real.pi / 2) * B = (Real.pi / 2 - s) * B by ring,
      show (s + Real.pi / 2) * B = s * B + Real.pi * B / 2 by ring]
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, hprod,
      show (foldedAngleU (m + 2) s - Real.pi / 2) * B =
        (foldedAngleU m s + Real.pi / 2) * B by rw [foldedAngleU_add_two]; ring,
      show (foldedAngleU (m + 1) s + Real.pi / 2) * B =
        foldedAngleU (m + 1) s * B + Real.pi * B / 2 by ring,
      show (foldedAngleU (m + 1) s - Real.pi / 2) * B =
        foldedAngleU (m + 1) s * B - Real.pi * B / 2 by ring]
    ring

/-- Telescoping upper bound on the folded sine sum $\sum_{k=0}^n \sin(\theta_k(s) / (n + 1))$. -/
theorem sum_sin_foldedAngleU_le {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    ∑ k ∈ Finset.range (n + 1), Real.sin (foldedAngleU k s / ((n : ℝ) + 1)) ≤
      (Real.sin (Real.pi / (2 * ((n : ℝ) + 1))))⁻¹ := by
  set N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by positivity
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * N)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ (by positivity)).mpr (by
        have hN2 : (2 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast (by omega : 2 ≤ n + 1)
        nlinarith [Real.pi_pos]))
  have hsum_eq : 2 * Real.sin (Real.pi / (2 * N)) *
      ∑ k ∈ Finset.range (n + 1), Real.sin (foldedAngleU k s / N) =
      2 * Real.cos ((Real.pi / 2 - s) / N) := by
    rw [Finset.mul_sum, show Real.pi / (2 * N) = Real.pi * (1 / N) / 2 by field_simp [hN.ne'],
      Finset.sum_congr rfl fun k _ ↦ by rw [div_eq_mul_one_div (foldedAngleU k s)],
      sum_two_mul_sin_foldedAngleU_partial]
    have hnum : (foldedAngleU n s + Real.pi / 2) + (foldedAngleU (n + 1) s - Real.pi / 2) =
        N * Real.pi := by
      simp only [foldedAngleU, Nat.even_add_one, N]
      by_cases hev : Even n
      · obtain ⟨m, rfl⟩ := hev
        have hdiv1 : (m + m) / 2 = m := by omega
        have hdiv2 : (m + m + 1) / 2 = m := by omega
        simp [Even.add_self, hdiv1, hdiv2]; ring
      · have hodd : 2 * (n / 2 + 1) = n + 1 := by rw [Nat.even_iff] at hev; omega
        have hdiv2 : (n + 1) / 2 = n / 2 + 1 := by omega
        have hcast : (2 : ℝ) * ((n / 2 + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hodd
        simp only [hev, ↓reduceIte, not_false_eq_true, hdiv2]
        linear_combination Real.pi * hcast
    set u := (foldedAngleU n s + Real.pi / 2) * (1 / N)
    have hv : (foldedAngleU (n + 1) s - Real.pi / 2) * (1 / N) = Real.pi - u := by
      have hsum : u + (foldedAngleU (n + 1) s - Real.pi / 2) * (1 / N) = Real.pi := by
        dsimp only [u]
        calc _ = ((foldedAngleU n s + Real.pi / 2) +
              (foldedAngleU (n + 1) s - Real.pi / 2)) / N := by ring
          _ = Real.pi := by rw [hnum, mul_div_cancel_left₀ Real.pi hN.ne']
      linarith
    rw [hv, Real.cos_pi_sub, ← div_eq_mul_one_div]; ring
  have h2 : 2 * Real.sin (Real.pi / (2 * N)) *
      ∑ k ∈ Finset.range (n + 1), Real.sin (foldedAngleU k s / N) ≤ 2 := by
    rw [hsum_eq]; nlinarith [Real.cos_le_one ((Real.pi / 2 - s) / N)]
  rw [← one_div, le_div_iff₀ hsin_pos]; linarith

private lemma sum_two_mul_sin_cos_two_foldedAngleU_partial (m : ℕ) (s B : ℝ) :
    ∑ k ∈ Finset.range (m + 1),
        2 * Real.sin (Real.pi * B) * Real.cos (2 * foldedAngleU k s * B) =
      Real.sin ((2 * foldedAngleU m s + Real.pi) * B) +
        Real.sin ((2 * foldedAngleU (m + 1) s - Real.pi) * B) := by
  have hprod : ∀ x y : ℝ, 2 * Real.sin x * Real.cos y = Real.sin (y + x) - Real.sin (y - x) :=
    fun x y ↦ by rw [Real.sin_add, Real.sin_sub]; ring
  induction m with
  | zero =>
    rw [Finset.sum_range_one, hprod, foldedAngleU_zero, foldedAngleU_one,
      show Real.sin (2 * s * B - Real.pi * B) = -Real.sin ((Real.pi - 2 * s) * B) by
        rw [← Real.sin_neg]; congr 1; ring,
      show (2 * s + Real.pi) * B = 2 * s * B + Real.pi * B by ring,
      show (2 * (Real.pi - s) - Real.pi) * B = (Real.pi - 2 * s) * B by ring]
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, hprod,
      show (2 * foldedAngleU (m + 2) s - Real.pi) * B =
        (2 * foldedAngleU m s + Real.pi) * B by rw [foldedAngleU_add_two]; ring,
      show (2 * foldedAngleU (m + 1) s + Real.pi) * B =
        2 * foldedAngleU (m + 1) s * B + Real.pi * B by ring,
      show (2 * foldedAngleU (m + 1) s - Real.pi) * B =
        2 * foldedAngleU (m + 1) s * B - Real.pi * B by ring]
    ring

/-- Exact squared-sine sum identity $\sum_{k=0}^n \sin^2(\theta_k(s) / (n + 1)) = (n + 1) / 2$. -/
theorem sum_sin_sq_foldedAngleU_eq {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    ∑ k ∈ Finset.range (n + 1), Real.sin (foldedAngleU k s / ((n : ℝ) + 1)) ^ 2 =
      ((n : ℝ) + 1) / 2 := by
  set N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by positivity
  have hsin_pos : 0 < Real.sin (Real.pi / N) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ hN).mpr (by
        have hN2 : (2 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast (by omega : 2 ≤ n + 1)
        nlinarith [Real.pi_pos]))
  have hcos_zero : ∑ k ∈ Finset.range (n + 1), Real.cos (2 * foldedAngleU k s / N) = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hsin_pos.ne')
    rw [mul_zero, Finset.mul_sum, show Real.pi / N = Real.pi * (1 / N) by ring,
      Finset.sum_congr rfl fun k _ ↦ by rw [div_eq_mul_one_div (2 * foldedAngleU k s)],
      sum_two_mul_sin_cos_two_foldedAngleU_partial]
    have hnum : (2 * foldedAngleU n s + Real.pi) + (2 * foldedAngleU (n + 1) s - Real.pi) =
        2 * N * Real.pi := by
      simp only [foldedAngleU, Nat.even_add_one, N]
      by_cases hev : Even n
      · obtain ⟨m, rfl⟩ := hev
        have hdiv1 : (m + m) / 2 = m := by omega
        have hdiv2 : (m + m + 1) / 2 = m := by omega
        simp [Even.add_self, hdiv1, hdiv2]; ring
      · have hodd : 2 * (n / 2 + 1) = n + 1 := by rw [Nat.even_iff] at hev; omega
        have hdiv2 : (n + 1) / 2 = n / 2 + 1 := by omega
        have hcast : (2 : ℝ) * ((n / 2 + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hodd
        simp only [hev, ↓reduceIte, not_false_eq_true, hdiv2]
        linear_combination 2 * Real.pi * hcast
    set u := (2 * foldedAngleU n s + Real.pi) * (1 / N)
    have hv : (2 * foldedAngleU (n + 1) s - Real.pi) * (1 / N) = 2 * Real.pi - u := by
      have hsum : u + (2 * foldedAngleU (n + 1) s - Real.pi) * (1 / N) = 2 * Real.pi := by
        dsimp only [u]
        calc _ = ((2 * foldedAngleU n s + Real.pi) +
              (2 * foldedAngleU (n + 1) s - Real.pi)) / N := by ring
          _ = 2 * Real.pi := by rw [hnum]; field_simp [hN.ne']
      linarith
    rw [hv, Real.sin_two_pi_sub]; ring
  have hsq : ∀ k : ℕ, Real.sin (foldedAngleU k s / N) ^ 2 =
      (1 - Real.cos (2 * foldedAngleU k s / N)) / 2 := fun k ↦ by
    have h := Real.sin_sq_add_cos_sq (foldedAngleU k s / N)
    have h2 := Real.cos_two_mul (foldedAngleU k s / N)
    rw [show 2 * (foldedAngleU k s / N) = 2 * foldedAngleU k s / N by ring] at h2
    linarith
  simp_rw [hsq, sub_div, Finset.sum_sub_distrib, ← Finset.sum_div, hcos_zero, zero_div, sub_zero,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

/-- Hölder upper bound on the $(1 + 2 / n)$-power folded sine sum for all $n \ge 3$. -/
theorem sum_sin_rpow_foldedAngleU_le_holder {n : ℕ} (hn : 3 ≤ n) {s : ℝ}
    (hs : s ∈ Ioo 0 (Real.pi / 2)) :
    ∑ k ∈ Finset.range (n + 1),
        (Real.sin (foldedAngleU k s / ((n : ℝ) + 1))) ^ (1 + (2 : ℝ) / n) ≤
      ((Real.sin (Real.pi / (2 * ((n : ℝ) + 1))))⁻¹) ^ (1 - (2 : ℝ) / n) *
        (((n : ℝ) + 1) / 2) ^ ((2 : ℝ) / n) := by
  set N : ℝ := (n : ℝ) + 1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  set p : ℝ := (n : ℝ) / ((n : ℝ) - 2)
  set q : ℝ := (n : ℝ) / 2
  have hp_gt : 1 < p := (one_lt_div (by linarith)).mpr (by linarith)
  have hq_gt : 1 < q := (one_lt_div two_pos).mpr (by linarith)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp_gt, ?_⟩
    dsimp [p, q]; field_simp [hn_pos.ne', show (n : ℝ) - 2 ≠ 0 by linarith]; ring
  let a : ℕ → ℝ := fun k ↦ Real.sin (foldedAngleU k s / N)
  have ha_pos : ∀ k ∈ Finset.range (n + 1), 0 < a k := fun k hk ↦
    (sin_foldedAngleU_bounds (Finset.mem_range.mp hk) hs).1
  let f : ℕ → ℝ := fun k ↦ a k ^ (1 / p)
  let g : ℕ → ℝ := fun k ↦ (a k ^ 2) ^ (1 / q)
  have hfg : ∀ k ∈ Finset.range (n + 1), a k ^ (1 + (2 : ℝ) / n) = f k * g k := fun k hk ↦ by
    have hak := ha_pos k hk
    dsimp only [f, g]
    rw [← Real.rpow_natCast (a k) 2, ← Real.rpow_mul hak.le, ← Real.rpow_add hak]
    congr 1; dsimp [p, q]
    field_simp [hn_pos.ne', show (n : ℝ) - 2 ≠ 0 by linarith]; ring
  have hf_pow : ∀ k ∈ Finset.range (n + 1), f k ^ p = a k := fun k hk ↦ by
    dsimp only [f]
    rw [← Real.rpow_mul (ha_pos k hk).le, one_div_mul_cancel (by linarith), Real.rpow_one]
  have hg_pow : ∀ k ∈ Finset.range (n + 1), g k ^ q = a k ^ 2 := fun k hk ↦ by
    dsimp only [g]
    rw [← Real.rpow_mul (sq_nonneg _), one_div_mul_cancel (by linarith), Real.rpow_one]
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.range (n + 1)) (f := f) (g := g)
    hpq (fun k hk ↦ Real.rpow_nonneg (ha_pos k hk).le _)
    (fun k _ ↦ Real.rpow_nonneg (sq_nonneg _) _)
  rw [Finset.sum_congr rfl hfg]
  refine hholder.trans ?_
  rw [Finset.sum_congr rfl hf_pow, Finset.sum_congr rfl hg_pow,
    show 1 / p = 1 - (2 : ℝ) / n by
      dsimp [p]; field_simp [hn_pos.ne', show (n : ℝ) - 2 ≠ 0 by linarith],
    show 1 / q = (2 : ℝ) / n by dsimp [q]; field_simp [hn_pos.ne'],
    sum_sin_sq_foldedAngleU_eq (by omega) s]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (Finset.sum_nonneg fun k hk ↦ (ha_pos k hk).le)
      (sum_sin_foldedAngleU_le (by omega) s)
      (by rw [sub_nonneg]; exact (div_le_one hn_pos).mpr (by linarith)))
    (Real.rpow_nonneg (by positivity) _)

/-! ### Section 3: Area Split and Tail Integral Bounds for `U_n` -/

/-- The outer tail integral $\int_0^1 (1 - v^2) (\sum_{k=0}^n v^{2k})^{-2/n} \, dv$ equal to
$2 \int_1^\infty |U_n(x)|^{-2/n} \, dx$. -/
noncomputable def tailIntegralU (n : ℕ) : ℝ :=
  ∫ v in (0 : ℝ)..1,
    (1 - v ^ 2) * (∑ k ∈ Finset.range (n + 1), v ^ (2 * k)) ^ (-(2 : ℝ) / n)

/-- Definitional expansion of `tailIntegralU`. -/
theorem tailIntegralU_def (n : ℕ) :
    tailIntegralU n =
      ∫ v in (0 : ℝ)..1,
        (1 - v ^ 2) * (∑ k ∈ Finset.range (n + 1), v ^ (2 * k)) ^ (-(2 : ℝ) / n) := by
  unfold tailIntegralU; rfl

/-- Nonnegativity of `tailIntegralU n`. -/
theorem tailIntegralU_nonneg (n : ℕ) : 0 ≤ tailIntegralU n := by
  rw [tailIntegralU_def]
  refine intervalIntegral.integral_nonneg zero_le_one fun v hv ↦ mul_nonneg
    (by nlinarith [hv.1, hv.2])
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hv.1 _) _)

/-- Exact split of the fundamental region area $A_{U_n}$ into its outer tail integral and its
folded inner trigonometric integral over $[0, \pi / 2]$. -/
theorem fundamentalRegionArea_chebyshevUForm_eq_split {n : ℕ} (hn : 3 ≤ n) :
    fundamentalRegionArea (chebyshevUForm n) =
      tailIntegralU n +
        (2 / ((n : ℝ) + 1)) * ∫ s in (0 : ℝ)..(Real.pi / 2),
          (Real.sin s) ^ (-((2 : ℝ) / n)) *
            ∑ k ∈ Finset.range (n + 1),
              (Real.sin (foldedAngleU k s / ((n : ℝ) + 1))) ^ (1 + (2 : ℝ) / n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2n_lt : (2 : ℝ) / n < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast (by omega : 2 < n))
  have hint := integrable_abs_eval_U_rpow_neg hn le_rfl h2n_lt
  rw [fundamentalRegionArea_eq_integral hn (isHomogeneous_chebyshevUForm n)
    (binaryFormClassicDiscr_chebyshevUForm_ne_zero (by omega))]
  set g : ℝ → ℝ := fun x ↦ |(U ℝ n).eval x| ^ (-((2 : ℝ) / n))
  have heq_norm :
      (∫ x : ℝ, ‖(chebyshevUForm n).eval ![↑x, 1]‖ ^ (-(2 : ℝ) / n)) = ∫ x : ℝ, g x := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [g]; rw [norm_eval_chebyshevUForm_ofReal_one, neg_div]
  have heven : (∫ x : ℝ, g x) = 2 * ∫ x in Ioi (0 : ℝ), g x := by
    have hg_abs : g = fun x ↦ g |x| := _root_.funext fun x ↦ by
      dsimp only [g]; congr 1
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_neg hx, U_eval_neg, Int.cast_negOnePow_natCast, abs_mul, abs_pow, abs_neg,
          abs_one, one_pow, one_mul]
    conv_lhs => rw [hg_abs]
    rw [integral_comp_abs]
  rw [heq_norm, heven, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn,
    mul_add, add_comm, ← intervalIntegral.integral_of_le zero_le_one]
  have hioi : 2 * ∫ x in Ioi (1 : ℝ), g x = tailIntegralU n := by
    rw [tailIntegralU_def, ← integral_Ioi_one_eval_U_rpow_eq (by omega : 1 ≤ n)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hU_pos : 0 < (U ℝ n).eval x := by
      have hx1 : (1 : ℝ) < x := hx
      set t : ℝ := Real.log (x + √(x ^ 2 - 1))
      have hsq_pos : 0 < x ^ 2 - 1 := by nlinarith
      have harg_gt1 : 1 < x + √(x ^ 2 - 1) := by linarith [Real.sqrt_pos.mpr hsq_pos]
      have ht : 0 < t := Real.log_pos harg_gt1
      have hcosh : Real.cosh t = x := by
        have hmul : (x + √(x ^ 2 - 1)) * (x - √(x ^ 2 - 1)) = 1 := by
          nlinarith [Real.sq_sqrt hsq_pos.le]
        have hexp : Real.exp t = x + √(x ^ 2 - 1) := Real.exp_log (by linarith)
        have hexp_neg : Real.exp (-t) = x - √(x ^ 2 - 1) := by
          rw [Real.exp_neg, hexp]
          exact inv_eq_of_mul_eq_one_right hmul
        rw [Real.cosh_eq, hexp, hexp_neg]; ring
      rw [← hcosh]
      exact lt_trans (Real.exp_pos _) (U_real_cosh_bounds (by omega) ht).1
    dsimp only [g]; rw [abs_of_pos hU_pos, neg_div]
  have hicc := integral_Icc_zero_one_abs_eval_U_rpow_eq (n := n) (by omega)
    (by positivity : (0 : ℝ) < (2 : ℝ) / n) h2n_lt
  rw [hioi]
  exact congrArg (tailIntegralU n + ·) hicc

private lemma polyU_pos_and_ge_one (n : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    1 ≤ ∑ k ∈ Finset.range (n + 1), v ^ (2 * k) := by
  rw [Finset.sum_range_succ']
  simp only [mul_zero, pow_zero]
  linarith [Finset.sum_nonneg (s := Finset.range n) (f := fun k ↦ v ^ (2 * (k + 1)))
    fun _ _ ↦ pow_nonneg hv _]

private lemma integrable_tailIntegrandU (n : ℕ) (a b : ℝ) :
    IntervalIntegrable
      (fun v : ℝ ↦ (1 - v ^ 2) * (∑ k ∈ Finset.range (n + 1), v ^ (2 * k)) ^ (-(2 : ℝ) / n))
      volume a b := by
  refine ContinuousOn.intervalIntegrable (Continuous.continuousOn ?_)
  have hsum_cont : Continuous (fun v : ℝ ↦ ∑ k ∈ Finset.range (n + 1), v ^ (2 * k)) := by
    fun_prop
  refine (continuous_const.sub (continuous_pow 2)).mul ?_
  exact hsum_cont.rpow_const fun v ↦ Or.inl <| by
    rw [Finset.sum_range_succ']
    simp only [mul_zero, pow_zero]
    have hnn : 0 ≤ ∑ k ∈ Finset.range n, v ^ (2 * (k + 1)) :=
      Finset.sum_nonneg fun k _ ↦ by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg v) _
    linarith

private lemma intervalIntegrable_one_sub_sq (a b : ℝ) :
    IntervalIntegrable (fun v : ℝ ↦ (1 : ℝ) - v ^ 2) volume a b :=
  (by fun_prop : Continuous (fun v : ℝ ↦ (1 : ℝ) - v ^ 2)).intervalIntegrable a b

private lemma integral_one_sub_sq (a b : ℝ) :
    ∫ v in a..b, ((1 : ℝ) - v ^ 2) = (b - b ^ 3 / 3) - (a - a ^ 3 / 3) := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((continuous_pow 2).intervalIntegrable a b)]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, integral_pow]
  norm_num; ring

/-- Elementary bound `tailIntegralU n ≤ 2 / 3` for all `n ≥ 1`. -/
theorem tailIntegralU_lt_two_thirds {n : ℕ} (hn : 1 ≤ n) :
    tailIntegralU n ≤ 2 / 3 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hval : ∫ v in (0 : ℝ)..1, ((1 : ℝ) - v ^ 2) = 2 / 3 := by
    rw [integral_one_sub_sq]; norm_num
  rw [tailIntegralU_def, ← hval]
  refine intervalIntegral.integral_mono_on zero_le_one (integrable_tailIntegrandU n 0 1)
    (intervalIntegrable_one_sub_sq 0 1) fun v hv ↦ ?_
  have h1v : 0 ≤ 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  have hpow : (∑ k ∈ Finset.range (n + 1), v ^ (2 * k)) ^ (-(2 : ℝ) / n) ≤ 1 := by
    calc (∑ k ∈ Finset.range (n + 1), v ^ (2 * k)) ^ (-(2 : ℝ) / n)
        ≤ (1 : ℝ) ^ (-(2 : ℝ) / n) :=
          Real.rpow_le_rpow_of_nonpos zero_lt_one (polyU_pos_and_ge_one n hv.1)
            (div_nonpos_of_nonpos_of_nonneg (by norm_num) hn_pos.le)
      _ = 1 := Real.one_rpow _
  nlinarith

/-- Two-interval bound `tailIntegralU n ≤ 11 / 24 + (5 / 24) * (5 / 4) ^ (-2 / n)` for `n ≥ 1`. -/
theorem tailIntegralU_le_half_split {n : ℕ} (hn : 1 ≤ n) :
    tailIntegralU n ≤ 11 / 24 + 5 / 24 * (5 / 4 : ℝ) ^ (-((2 : ℝ) / n)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [tailIntegralU_def, ← intervalIntegral.integral_add_adjacent_intervals
    (integrable_tailIntegrandU n 0 (1 / 2))
    (integrable_tailIntegrandU n (1 / 2) 1)]
  have hleft : ∫ v in (0 : ℝ)..(1 / 2),
      (1 - v ^ 2) * (∑ k ∈ Finset.range (n + 1), v ^ (2 * k)) ^ (-(2 : ℝ) / n) ≤ 11 / 24 := by
    have hval : ∫ v in (0 : ℝ)..(1 / 2), ((1 : ℝ) - v ^ 2) = 11 / 24 := by
      rw [integral_one_sub_sq]; norm_num
    rw [← hval]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (integrable_tailIntegrandU n 0 (1 / 2))
      (intervalIntegrable_one_sub_sq 0 (1 / 2)) fun v hv ↦ ?_
    have h1v : 0 ≤ 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
    have hpow : (∑ k ∈ Finset.range (n + 1), v ^ (2 * k)) ^ (-(2 : ℝ) / n) ≤ 1 := by
      calc (∑ k ∈ Finset.range (n + 1), v ^ (2 * k)) ^ (-(2 : ℝ) / n)
          ≤ (1 : ℝ) ^ (-(2 : ℝ) / n) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_one (polyU_pos_and_ge_one n hv.1)
              (div_nonpos_of_nonpos_of_nonneg (by norm_num) hn_pos.le)
        _ = 1 := Real.one_rpow _
    nlinarith
  have hright : ∫ v in (1 / 2 : ℝ)..1,
      (1 - v ^ 2) * (∑ k ∈ Finset.range (n + 1), v ^ (2 * k)) ^ (-(2 : ℝ) / n) ≤
      5 / 24 * (5 / 4 : ℝ) ^ (-((2 : ℝ) / n)) := by
    have hval : ∫ v in (1 / 2 : ℝ)..1, ((1 : ℝ) - v ^ 2) * (5 / 4 : ℝ) ^ (-((2 : ℝ) / n)) =
        5 / 24 * (5 / 4 : ℝ) ^ (-((2 : ℝ) / n)) := by
      rw [intervalIntegral.integral_mul_const, integral_one_sub_sq]; norm_num
    rw [← hval]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (integrable_tailIntegrandU n (1 / 2) 1)
      ((intervalIntegrable_one_sub_sq (1 / 2) 1).mul_const _) fun v hv ↦ ?_
    have h1v : 0 ≤ 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
    have hsum_ge : (5 / 4 : ℝ) ≤ ∑ k ∈ Finset.range (n + 1), v ^ (2 * k) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [mul_zero, pow_zero, zero_add, mul_one, pow_two]
      have hrest : 0 ≤ ∑ k ∈ Finset.range m, v ^ (2 * (k + 1 + 1)) :=
        Finset.sum_nonneg fun _ _ ↦ pow_nonneg (by linarith [hv.1]) _
      nlinarith [hv.1]
    have hpow : (∑ k ∈ Finset.range (n + 1), v ^ (2 * k)) ^ (-(2 : ℝ) / n) ≤
        (5 / 4 : ℝ) ^ (-((2 : ℝ) / n)) := by
      rw [show -(2 : ℝ) / n = -((2 : ℝ) / n) by ring]
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) hsum_ge
        (neg_nonpos.mpr (by positivity))
    exact mul_le_mul_of_nonneg_left hpow h1v
  linarith

/-- Six-panel Riemann upper bound `tailIntegralU 4 ≤ 614 / 1000`. -/
theorem tailIntegralU_four_le : tailIntegralU 4 ≤ 614 / 1000 := by
  let a : ℕ → ℝ := fun j ↦ (j : ℝ) / 6
  have ha0 : a 0 = 0 := by simp [a]
  have ha6 : a 6 = 1 := by simp [a]
  have hpiece : ∀ j < 6,
      ∫ v in (a j)..(a (j + 1)),
        (1 - v ^ 2) * (∑ k ∈ Finset.range 5, v ^ (2 * k)) ^ (-(2 : ℝ) / (4 : ℕ)) ≤
      ((a (j + 1) - a (j + 1) ^ 3 / 3) - (a j - a j ^ 3 / 3)) *
        (√(∑ k ∈ Finset.range 5, a j ^ (2 * k)))⁻¹ := fun j hj ↦ by
    have haj : 0 ≤ a j := by dsimp [a]; positivity
    have hab : a j ≤ a (j + 1) := by
      dsimp [a]; exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) (by norm_num)
    have hb1 : a (j + 1) ≤ 1 := by
      dsimp [a]; rw [div_le_one (by norm_num)]; exact_mod_cast (by omega : j + 1 ≤ 6)
    have hval : ∫ v in (a j)..(a (j + 1)),
        ((1 : ℝ) - v ^ 2) * (√(∑ k ∈ Finset.range 5, a j ^ (2 * k)))⁻¹ =
        ((a (j + 1) - a (j + 1) ^ 3 / 3) - (a j - a j ^ 3 / 3)) *
          (√(∑ k ∈ Finset.range 5, a j ^ (2 * k)))⁻¹ := by
      rw [intervalIntegral.integral_mul_const, integral_one_sub_sq]
    rw [← hval]
    refine intervalIntegral.integral_mono_on hab (integrable_tailIntegrandU 4 (a j) (a (j + 1)))
      ((intervalIntegrable_one_sub_sq (a j) (a (j + 1))).mul_const _) fun v hv ↦ ?_
    have h1v : 0 ≤ 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
    have hsum_pos : 0 < ∑ k ∈ Finset.range 5, a j ^ (2 * k) :=
      lt_of_lt_of_le zero_lt_one (polyU_pos_and_ge_one 4 haj)
    have hsum_le : ∑ k ∈ Finset.range 5, a j ^ (2 * k) ≤ ∑ k ∈ Finset.range 5, v ^ (2 * k) :=
      Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ haj hv.1 _
    have hpow : (∑ k ∈ Finset.range 5, v ^ (2 * k)) ^ (-(2 : ℝ) / (4 : ℕ)) ≤
        (√(∑ k ∈ Finset.range 5, a j ^ (2 * k)))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hsum_pos.le,
        show -(2 : ℝ) / (4 : ℕ) = -(1 / 2 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_nonpos hsum_pos hsum_le (by norm_num)
    exact mul_le_mul_of_nonneg_left hpow h1v
  have hadj := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun v : ℝ ↦ (1 - v ^ 2) * (∑ k ∈ Finset.range 5, v ^ (2 * k)) ^ (-(2 : ℝ) / (4 : ℕ)))
    (a := a) (n := 6) fun j _ ↦ integrable_tailIntegrandU 4 (a j) (a (j + 1))
  rw [ha0, ha6] at hadj
  have hsum6 : tailIntegralU 4 ≤ ∑ j ∈ Finset.range 6,
      ((a (j + 1) - a (j + 1) ^ 3 / 3) - (a j - a j ^ 3 / 3)) *
        (√(∑ k ∈ Finset.range 5, a j ^ (2 * k)))⁻¹ := by
    rw [tailIntegralU_def, ← hadj]
    exact Finset.sum_le_sum fun j hj ↦ hpiece j (Finset.mem_range.mp hj)
  have hinv_sqrt : ∀ {x r : ℝ}, 0 < x → 0 < r → 1 ≤ r ^ 2 * x → (√x)⁻¹ ≤ r :=
    fun hx hr hsq ↦ by
      rw [inv_le_comm₀ (Real.sqrt_pos.mpr hx) hr]
      exact Real.le_sqrt_of_sq_le <| by
        rw [inv_pow]
        exact (inv_le_iff_one_le_mul₀' (pow_pos hr 2)).mpr hsq
  have ht : ∀ j : ℕ, (r : ℝ) →
      (√(∑ k ∈ Finset.range 5, a j ^ (2 * k)))⁻¹ ≤ r →
      ((a (j + 1) - a (j + 1) ^ 3 / 3) - (a j - a j ^ 3 / 3)) ≥ 0 →
      ((a (j + 1) - a (j + 1) ^ 3 / 3) - (a j - a j ^ 3 / 3)) *
        (√(∑ k ∈ Finset.range 5, a j ^ (2 * k)))⁻¹ ≤
      ((a (j + 1) - a (j + 1) ^ 3 / 3) - (a j - a j ^ 3 / 3)) * r :=
    fun _ _ h hnn ↦ mul_le_mul_of_nonneg_left h hnn
  have hb0 : (√(∑ k ∈ Finset.range 5, a 0 ^ (2 * k)))⁻¹ ≤ 1 :=
    hinv_sqrt (by norm_num [a, Finset.sum_range_succ]) zero_lt_one
      (by norm_num [a, Finset.sum_range_succ])
  have hb1 : (√(∑ k ∈ Finset.range 5, a 1 ^ (2 * k)))⁻¹ ≤ 9861 / 10000 :=
    hinv_sqrt (by norm_num [a, Finset.sum_range_succ]) (by norm_num)
      (by norm_num [a, Finset.sum_range_succ])
  have hb2 : (√(∑ k ∈ Finset.range 5, a 2 ^ (2 * k)))⁻¹ ≤ 9429 / 10000 :=
    hinv_sqrt (by norm_num [a, Finset.sum_range_succ]) (by norm_num)
      (by norm_num [a, Finset.sum_range_succ])
  have hb3 : (√(∑ k ∈ Finset.range 5, a 3 ^ (2 * k)))⁻¹ ≤ 8665 / 10000 :=
    hinv_sqrt (by norm_num [a, Finset.sum_range_succ]) (by norm_num)
      (by norm_num [a, Finset.sum_range_succ])
  have hb4 : (√(∑ k ∈ Finset.range 5, a 4 ^ (2 * k)))⁻¹ ≤ 7547 / 10000 :=
    hinv_sqrt (by norm_num [a, Finset.sum_range_succ]) (by norm_num)
      (by norm_num [a, Finset.sum_range_succ])
  have hb5 : (√(∑ k ∈ Finset.range 5, a 5 ^ (2 * k)))⁻¹ ≤ 6038 / 10000 :=
    hinv_sqrt (by norm_num [a, Finset.sum_range_succ]) (by norm_num)
      (by norm_num [a, Finset.sum_range_succ])
  have hp0 := ht 0 1 hb0 (by norm_num [a])
  have hp1 := ht 1 (9861 / 10000) hb1 (by norm_num [a])
  have hp2 := ht 2 (9429 / 10000) hb2 (by norm_num [a])
  have hp3 := ht 3 (8665 / 10000) hb3 (by norm_num [a])
  have hp4 := ht 4 (7547 / 10000) hb4 (by norm_num [a])
  have hp5 := ht 5 (6038 / 10000) hb5 (by norm_num [a])
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum6
  have hbound : tailIntegralU 4 ≤
      ((a 1 - a 1 ^ 3 / 3) - (a 0 - a 0 ^ 3 / 3)) * 1 +
      ((a 2 - a 2 ^ 3 / 3) - (a 1 - a 1 ^ 3 / 3)) * (9861 / 10000) +
      ((a 3 - a 3 ^ 3 / 3) - (a 2 - a 2 ^ 3 / 3)) * (9429 / 10000) +
      ((a 4 - a 4 ^ 3 / 3) - (a 3 - a 3 ^ 3 / 3)) * (8665 / 10000) +
      ((a 5 - a 5 ^ 3 / 3) - (a 4 - a 4 ^ 3 / 3)) * (7547 / 10000) +
      ((a 6 - a 6 ^ 3 / 3) - (a 5 - a 5 ^ 3 / 3)) * (6038 / 10000) := by
    linarith
  have hnum :
      ((a 1 - a 1 ^ 3 / 3) - (a 0 - a 0 ^ 3 / 3)) * 1 +
      ((a 2 - a 2 ^ 3 / 3) - (a 1 - a 1 ^ 3 / 3)) * (9861 / 10000) +
      ((a 3 - a 3 ^ 3 / 3) - (a 2 - a 2 ^ 3 / 3)) * (9429 / 10000) +
      ((a 4 - a 4 ^ 3 / 3) - (a 3 - a 3 ^ 3 / 3)) * (8665 / 10000) +
      ((a 5 - a 5 ^ 3 / 3) - (a 4 - a 4 ^ 3 / 3)) * (7547 / 10000) +
      ((a 6 - a 6 ^ 3 / 3) - (a 5 - a 5 ^ 3 / 3)) * (6038 / 10000) ≤ 614 / 1000 := by
    dsimp only [a]; norm_num
  exact hbound.trans hnum

/-! ### Section 4: Piecewise Secant Bound at Degree 4 -/

private lemma secant_cube_le_sq {su sv w : ℝ} (hsu : 0 ≤ su) (hw_lo : su ≤ w) (hw_hi : w ≤ sv)
    (hsum : 0 < su + sv) :
    w ^ 3 ≤ ((su ^ 2 + su * sv + sv ^ 2) / (su + sv)) * w ^ 2 - (su ^ 2 * sv ^ 2) / (su + sv) := by
  have hnum : 0 ≤ (w - su) * (sv - w) * ((su + sv) * w + su * sv) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
  have hdiv : 0 ≤ ((w - su) * (sv - w) * ((su + sv) * w + su * sv)) / (su + sv) :=
    div_nonneg hnum hsum.le
  have hid : ((su ^ 2 + su * sv + sv ^ 2) / (su + sv)) * w ^ 2 -
      (su ^ 2 * sv ^ 2) / (su + sv) - w ^ 3 =
      ((w - su) * (sv - w) * ((su + sv) * w + su * sv)) / (su + sv) := by
    field_simp [hsum.ne']; ring
  linarith

private lemma rpow_three_halves_le_secant {su sv y : ℝ} (hsu : 0 ≤ su) (hsv : 0 ≤ sv) (hy0 : 0 ≤ y)
    (hlo : su ^ 2 ≤ y) (hhi : y ≤ sv ^ 2) (hsum : 0 < su + sv) :
    y ^ ((3 : ℝ) / 2) ≤
      ((su ^ 2 + su * sv + sv ^ 2) / (su + sv)) * y - (su ^ 2 * sv ^ 2) / (su + sv) := by
  have hsqrt_lo : su ≤ √y := Real.le_sqrt_of_sq_le hlo
  have hsqrt_hi : √y ≤ sv := (Real.sqrt_le_iff).mpr ⟨hsv, hhi⟩
  have hpow : y ^ ((3 : ℝ) / 2) = √y ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (y ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hy0]
    norm_num
  have hsec := secant_cube_le_sq hsu hsqrt_lo hsqrt_hi hsum
  rwa [Real.sq_sqrt hy0, ← hpow] at hsec

private lemma cauchy_schwarz_sin_cos (A B t : ℝ) :
    A * Real.sin t + B * Real.cos t ≤ √(A ^ 2 + B ^ 2) := by
  have hsq : (A * Real.sin t + B * Real.cos t) ^ 2 ≤ A ^ 2 + B ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq t
    nlinarith [sq_nonneg (A * Real.cos t - B * Real.sin t)]
  exact Real.le_sqrt_of_sq_le hsq

private lemma foldedAngleU_four_linear_expand (s a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℝ) :
    (a0 * Real.sin (foldedAngleU 0 s / 5) + b0) +
      (a1 * Real.sin (foldedAngleU 1 s / 5) + b1) +
      (a2 * Real.sin (foldedAngleU 2 s / 5) + b2) +
      (a3 * Real.sin (foldedAngleU 3 s / 5) + b3) +
      (a4 * Real.sin (foldedAngleU 4 s / 5) + b4) =
    (a0 + (a2 - a1) * Real.cos (Real.pi / 5) + (a4 - a3) * Real.cos (2 * Real.pi / 5)) *
        Real.sin (s / 5) +
      ((a1 + a2) * Real.sin (Real.pi / 5) + (a3 + a4) * Real.sin (2 * Real.pi / 5)) *
        Real.cos (s / 5) +
      (b0 + b1 + b2 + b3 + b4) := by
  have h0 : foldedAngleU 0 s / 5 = s / 5 := by rw [foldedAngleU_zero]
  have h1 : foldedAngleU 1 s / 5 = Real.pi / 5 - s / 5 := by rw [foldedAngleU_one]; ring
  have h2 : foldedAngleU 2 s / 5 = Real.pi / 5 + s / 5 := by rw [foldedAngleU_two]; ring
  have h3 : foldedAngleU 3 s / 5 = 2 * Real.pi / 5 - s / 5 := by rw [foldedAngleU_three]; ring
  have h4 : foldedAngleU 4 s / 5 = 2 * Real.pi / 5 + s / 5 := by rw [foldedAngleU_four]; ring
  rw [h0, h1, h2, h3, h4, Real.sin_sub, Real.sin_add, Real.sin_sub, Real.sin_add]
  ring

private lemma cos_pi_div_five_bounds :
    (80901 : ℝ) / 100000 < Real.cos (Real.pi / 5) ∧ Real.cos (Real.pi / 5) < 80902 / 100000 := by
  rw [Real.cos_pi_div_five]
  have hs5_lo : (223606 : ℝ) / 100000 < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs5_hi : √5 < (223607 : ℝ) / 100000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

private lemma cos_two_pi_div_five_bounds :
    (30899 : ℝ) / 100000 < Real.cos (2 * Real.pi / 5) ∧
      Real.cos (2 * Real.pi / 5) < 30903 / 100000 := by
  have h2 : Real.cos (2 * Real.pi / 5) = 2 * Real.cos (Real.pi / 5) ^ 2 - 1 := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul]
  obtain ⟨hlo, hhi⟩ := cos_pi_div_five_bounds
  rw [h2]
  constructor <;> nlinarith

private lemma sin_pi_div_five_bounds :
    (58778 : ℝ) / 100000 < Real.sin (Real.pi / 5) ∧ Real.sin (Real.pi / 5) < 58780 / 100000 := by
  have hsq : Real.sin (Real.pi / 5) ^ 2 = 1 - Real.cos (Real.pi / 5) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (Real.pi / 5)]
  have hpos : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  obtain ⟨hlo, hhi⟩ := cos_pi_div_five_bounds
  constructor <;> nlinarith

private lemma sin_two_pi_div_five_bounds :
    (9510 : ℝ) / 10000 < Real.sin (2 * Real.pi / 5) ∧
      Real.sin (2 * Real.pi / 5) < 9511 / 10000 := by
  have h2 : Real.sin (2 * Real.pi / 5) = 2 * Real.sin (Real.pi / 5) * Real.cos (Real.pi / 5) := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.sin_two_mul]
  obtain ⟨hslo, hshi⟩ := sin_pi_div_five_bounds
  obtain ⟨hclo, hchi⟩ := cos_pi_div_five_bounds
  rw [h2]
  constructor
  · have : (58778 / 100000 : ℝ) * (80901 / 100000) <
        Real.sin (Real.pi / 5) * Real.cos (Real.pi / 5) :=
      mul_lt_mul'' hslo hclo (by norm_num) (by norm_num)
    linarith
  · have : Real.sin (Real.pi / 5) * Real.cos (Real.pi / 5) <
        (58780 / 100000 : ℝ) * (80902 / 100000) :=
      mul_lt_mul'' hshi hchi (by linarith) (by linarith)
    linarith

private lemma sin_pi_div_twenty_bounds :
    (156 : ℝ) / 1000 < Real.sin (Real.pi / 20) ∧ Real.sin (Real.pi / 20) < 1571 / 10000 := by
  have hpi_lo : (31415 : ℝ) / 10000 < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < (31416 : ℝ) / 10000 := by linarith [Real.pi_lt_d4]
  constructor
  · have h := Real.sin_gt_sub_cube (by positivity : 0 < Real.pi / 20)
    have h3 : (Real.pi / 20) ^ 3 ≤ (31416 / 200000 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    linarith
  · have h := Real.sin_lt (by positivity : 0 < Real.pi / 20)
    linarith

private lemma sin_three_pi_div_twenty_bounds :
    (453 : ℝ) / 1000 < Real.sin (3 * Real.pi / 20) ∧
      Real.sin (3 * Real.pi / 20) < 4541 / 10000 := by
  have hpi_lo : (31415 : ℝ) / 10000 < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < (31416 : ℝ) / 10000 := by linarith [Real.pi_lt_d4]
  constructor
  · have h := Real.sin_gt_sub_cube (by positivity : 0 < 3 * Real.pi / 20)
    have h3 : (3 * Real.pi / 20) ^ 3 ≤ (3 * 31416 / 200000 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    linarith
  · have h := sin_le_sub_cube_add_fifth (by positivity : 0 ≤ 3 * Real.pi / 20)
    have h3_lo : (3 * 31415 / 200000 : ℝ) ^ 3 ≤ (3 * Real.pi / 20) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have h5_hi : (3 * Real.pi / 20) ^ 5 ≤ (3 * 31416 / 200000 : ℝ) ^ 5 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 5
    linarith

private lemma sin_seven_pi_div_twenty_bounds :
    (888 : ℝ) / 1000 < Real.sin (7 * Real.pi / 20) ∧
      Real.sin (7 * Real.pi / 20) < 8912 / 10000 := by
  have hpi_lo : (31415 : ℝ) / 10000 < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < (31416 : ℝ) / 10000 := by linarith [Real.pi_lt_d4]
  rw [show 7 * Real.pi / 20 = Real.pi / 2 - 3 * Real.pi / 20 by ring, Real.sin_pi_div_two_sub]
  constructor
  · have h := Real.one_sub_sq_div_two_lt_cos (by positivity : 3 * Real.pi / 20 ≠ 0)
    have hsq : (3 * Real.pi / 20) ^ 2 ≤ (3 * 31416 / 200000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    linarith
  · have h := cos_le_one_sub_sq_add_fourth (by positivity : 0 ≤ 3 * Real.pi / 20)
    have hsq_lo : (3 * 31415 / 200000 : ℝ) ^ 2 ≤ (3 * Real.pi / 20) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have h4_hi : (3 * Real.pi / 20) ^ 4 ≤ (3 * 31416 / 200000 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 4
    linarith

private lemma sin_nine_pi_div_twenty_gt :
    (987 : ℝ) / 1000 < Real.sin (9 * Real.pi / 20) := by
  have hpi_hi : Real.pi < (31416 : ℝ) / 10000 := by linarith [Real.pi_lt_d4]
  rw [show 9 * Real.pi / 20 = Real.pi / 2 - Real.pi / 20 by ring, Real.sin_pi_div_two_sub]
  have h := Real.one_sub_sq_div_two_lt_cos (by positivity : Real.pi / 20 ≠ 0)
  have hsq : (Real.pi / 20) ^ 2 ≤ (31416 / 200000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  linarith

private lemma sin_pi_div_four_bounds :
    (707 : ℝ) / 1000 < Real.sin (Real.pi / 4) ∧ Real.sin (Real.pi / 4) < 708 / 1000 := by
  rw [Real.sin_pi_div_four]
  constructor
  · have h : (1414 / 1000 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  · have h : √2 < (1416 / 1000 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith

private lemma sum_sin_rpow_foldedAngleU_four_left {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ Real.pi / 4) :
    ∑ k ∈ Finset.range 5, (Real.sin (foldedAngleU k s / 5)) ^ ((3 : ℝ) / 2) ≤ 281 / 100 := by
  have hmono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ Real.pi / 2 → Real.sin x ≤ Real.sin y :=
    fun hx hxy hy ↦ Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hy hxy
  have hpi := Real.pi_pos
  have hθ0_lo : (0 : ℝ) ≤ foldedAngleU 0 s / 5 := by rw [foldedAngleU_zero]; linarith
  have hθ0_hi : foldedAngleU 0 s / 5 ≤ Real.pi / 20 := by rw [foldedAngleU_zero]; linarith
  have hθ1_lo : 3 * Real.pi / 20 ≤ foldedAngleU 1 s / 5 := by rw [foldedAngleU_one]; linarith
  have hθ1_hi : foldedAngleU 1 s / 5 ≤ Real.pi / 5 := by rw [foldedAngleU_one]; linarith
  have hθ2_lo : Real.pi / 5 ≤ foldedAngleU 2 s / 5 := by rw [foldedAngleU_two]; linarith
  have hθ2_hi : foldedAngleU 2 s / 5 ≤ Real.pi / 4 := by rw [foldedAngleU_two]; linarith
  have hθ3_lo : 7 * Real.pi / 20 ≤ foldedAngleU 3 s / 5 := by rw [foldedAngleU_three]; linarith
  have hθ3_hi : foldedAngleU 3 s / 5 ≤ 2 * Real.pi / 5 := by rw [foldedAngleU_three]; linarith
  have hθ4_lo : 2 * Real.pi / 5 ≤ foldedAngleU 4 s / 5 := by rw [foldedAngleU_four]; linarith
  have hθ4_hi : foldedAngleU 4 s / 5 ≤ 9 * Real.pi / 20 := by rw [foldedAngleU_four]; linarith
  have hs0_nn : 0 ≤ Real.sin (foldedAngleU 0 s / 5) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0_lo (by linarith)
  have hs1_nn : 0 ≤ Real.sin (foldedAngleU 1 s / 5) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs2_nn : 0 ≤ Real.sin (foldedAngleU 2 s / 5) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs3_nn : 0 ≤ Real.sin (foldedAngleU 3 s / 5) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs4_nn : 0 ≤ Real.sin (foldedAngleU 4 s / 5) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hb0 := rpow_three_halves_le_secant (su := 0) (sv := 2 / 5)
    (by norm_num) (by norm_num) hs0_nn (by linarith)
    (le_trans (hmono hθ0_lo hθ0_hi (by linarith)) (by linarith [sin_pi_div_twenty_bounds.2]))
    (by norm_num)
  have hb1 := rpow_three_halves_le_secant (su := 2 / 3) (sv := 77 / 100)
    (by norm_num) (by norm_num) hs1_nn
    (le_trans (by linarith [sin_three_pi_div_twenty_bounds.1])
      (hmono (by positivity) hθ1_lo (by linarith)))
    (le_trans (hmono (by linarith) hθ1_hi (by linarith)) (by linarith [sin_pi_div_five_bounds.2]))
    (by norm_num)
  have hb2 := rpow_three_halves_le_secant (su := 19 / 25) (sv := 17 / 20)
    (by norm_num) (by norm_num) hs2_nn
    (le_trans (by linarith [sin_pi_div_five_bounds.1]) (hmono (by positivity) hθ2_lo (by linarith)))
    (le_trans (hmono (by linarith) hθ2_hi (by linarith)) (by linarith [sin_pi_div_four_bounds.2]))
    (by norm_num)
  have hb3 := rpow_three_halves_le_secant (su := 47 / 50) (sv := 49 / 50)
    (by norm_num) (by norm_num) hs3_nn
    (le_trans (by linarith [sin_seven_pi_div_twenty_bounds.1])
      (hmono (by positivity) hθ3_lo (by linarith)))
    (le_trans (hmono (by linarith) hθ3_hi (by linarith))
      (by linarith [sin_two_pi_div_five_bounds.2]))
    (by norm_num)
  have hb4 := rpow_three_halves_le_secant (su := 97 / 100) (sv := 1)
    (by norm_num) (by norm_num) hs4_nn
    (le_trans (by linarith [sin_two_pi_div_five_bounds.1])
      (hmono (by positivity) hθ4_lo (by linarith)))
    (le_trans (Real.sin_le_one _) (by norm_num)) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add hb0 hb1) hb2) hb3) hb4
  norm_num at hsum
  have hexp := foldedAngleU_four_linear_expand s (2 / 5) (139561 / 129300) (19461 / 16100)
    (6913 / 4800) (29109 / 19700) 0 (-(5929 / 32325)) (-(104329 / 402500)) (-(5303809 / 12000000))
    (-(9409 / 19700))
  set A : ℝ := (2 / 5 : ℝ) + (19461 / 16100 - 139561 / 129300) * Real.cos (Real.pi / 5) +
    (29109 / 19700 - 6913 / 4800) * Real.cos (2 * Real.pi / 5)
  set B : ℝ := (139561 / 129300 + 19461 / 16100) * Real.sin (Real.pi / 5) +
    (6913 / 4800 + 29109 / 19700) * Real.sin (2 * Real.pi / 5)
  have hsum' :
      Real.sin (foldedAngleU 0 s / 5) ^ ((3 : ℝ) / 2) +
        Real.sin (foldedAngleU 1 s / 5) ^ ((3 : ℝ) / 2) +
        Real.sin (foldedAngleU 2 s / 5) ^ ((3 : ℝ) / 2) +
        Real.sin (foldedAngleU 3 s / 5) ^ ((3 : ℝ) / 2) +
        Real.sin (foldedAngleU 4 s / 5) ^ ((3 : ℝ) / 2) ≤
      A * Real.sin (s / 5) + B * Real.cos (s / 5) +
        (0 + -(5929 / 32325) + -(104329 / 402500) + -(5303809 / 12000000) + -(9409 / 19700)) := by
    calc _ ≤ (2 / 5 * Real.sin (foldedAngleU 0 s / 5) + 0) +
          (139561 / 129300 * Real.sin (foldedAngleU 1 s / 5) + -(5929 / 32325)) +
          (19461 / 16100 * Real.sin (foldedAngleU 2 s / 5) + -(104329 / 402500)) +
          (6913 / 4800 * Real.sin (foldedAngleU 3 s / 5) + -(5303809 / 12000000)) +
          (29109 / 19700 * Real.sin (foldedAngleU 4 s / 5) + -(9409 / 19700)) := by
            linarith only [hsum]
      _ = _ := hexp
  have hA_lo : 0 ≤ A := by
    dsimp only [A]; linarith only [cos_pi_div_five_bounds.1, cos_two_pi_div_five_bounds.1]
  have hA_hi : A ≤ 517 / 1000 := by
    dsimp only [A]; linarith only [cos_pi_div_five_bounds.2, cos_two_pi_div_five_bounds.2]
  have hB_lo : 0 ≤ B := by
    dsimp only [B]; linarith only [sin_pi_div_five_bounds.1, sin_two_pi_div_five_bounds.1]
  have hB_hi : B ≤ 413 / 100 := by
    dsimp only [B]; linarith only [sin_pi_div_five_bounds.2, sin_two_pi_div_five_bounds.2]
  have hsqrt_le : √(A ^ 2 + B ^ 2) ≤ 417 / 100 := by
    rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
    have hA2 : A ^ 2 ≤ (517 / 1000 : ℝ) ^ 2 := sq_le_sq' (by linarith only [hA_lo]) hA_hi
    have hB2 : B ^ 2 ≤ (413 / 100 : ℝ) ^ 2 := sq_le_sq' (by linarith only [hB_lo]) hB_hi
    linarith only [hA2, hB2]
  have hcs := cauchy_schwarz_sin_cos A B (s / 5)
  linarith only [hsum', hcs, hsqrt_le]

private lemma sum_sin_rpow_foldedAngleU_four_right {s : ℝ} (h1 : Real.pi / 4 < s)
    (h2 : s ≤ Real.pi / 2) :
    ∑ k ∈ Finset.range 5, (Real.sin (foldedAngleU k s / 5)) ^ ((3 : ℝ) / 2) ≤ 281 / 100 := by
  have hmono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ Real.pi / 2 → Real.sin x ≤ Real.sin y :=
    fun hx hxy hy ↦ Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hy hxy
  have hpi := Real.pi_pos
  have hsin_pi10_lo : (30899 : ℝ) / 100000 < Real.sin (Real.pi / 10) := by
    rw [show Real.pi / 10 = Real.pi / 2 - 2 * Real.pi / 5 by ring, Real.sin_pi_div_two_sub]
    exact cos_two_pi_div_five_bounds.1
  have hsin_pi10_hi : Real.sin (Real.pi / 10) < 30903 / 100000 := by
    rw [show Real.pi / 10 = Real.pi / 2 - 2 * Real.pi / 5 by ring, Real.sin_pi_div_two_sub]
    exact cos_two_pi_div_five_bounds.2
  have hsin_3pi10_lo : (80901 : ℝ) / 100000 < Real.sin (3 * Real.pi / 10) := by
    rw [show 3 * Real.pi / 10 = Real.pi / 2 - Real.pi / 5 by ring, Real.sin_pi_div_two_sub]
    exact cos_pi_div_five_bounds.1
  have hsin_3pi10_hi : Real.sin (3 * Real.pi / 10) < 80902 / 100000 := by
    rw [show 3 * Real.pi / 10 = Real.pi / 2 - Real.pi / 5 by ring, Real.sin_pi_div_two_sub]
    exact cos_pi_div_five_bounds.2
  have hθ0_lo : Real.pi / 20 ≤ foldedAngleU 0 s / 5 := by rw [foldedAngleU_zero]; linarith
  have hθ0_hi : foldedAngleU 0 s / 5 ≤ Real.pi / 10 := by rw [foldedAngleU_zero]; linarith
  have hθ1_lo : Real.pi / 10 ≤ foldedAngleU 1 s / 5 := by rw [foldedAngleU_one]; linarith
  have hθ1_hi : foldedAngleU 1 s / 5 ≤ 3 * Real.pi / 20 := by rw [foldedAngleU_one]; linarith
  have hθ2_lo : Real.pi / 4 ≤ foldedAngleU 2 s / 5 := by rw [foldedAngleU_two]; linarith
  have hθ2_hi : foldedAngleU 2 s / 5 ≤ 3 * Real.pi / 10 := by rw [foldedAngleU_two]; linarith
  have hθ3_lo : 3 * Real.pi / 10 ≤ foldedAngleU 3 s / 5 := by rw [foldedAngleU_three]; linarith
  have hθ3_hi : foldedAngleU 3 s / 5 ≤ 7 * Real.pi / 20 := by rw [foldedAngleU_three]; linarith
  have hθ4_lo : 9 * Real.pi / 20 ≤ foldedAngleU 4 s / 5 := by rw [foldedAngleU_four]; linarith
  have hθ4_hi : foldedAngleU 4 s / 5 ≤ Real.pi / 2 := by rw [foldedAngleU_four]; linarith
  have hs0_nn : 0 ≤ Real.sin (foldedAngleU 0 s / 5) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs1_nn : 0 ≤ Real.sin (foldedAngleU 1 s / 5) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs2_nn : 0 ≤ Real.sin (foldedAngleU 2 s / 5) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs3_nn : 0 ≤ Real.sin (foldedAngleU 3 s / 5) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs4_nn : 0 ≤ Real.sin (foldedAngleU 4 s / 5) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hb0 := rpow_three_halves_le_secant (su := 39 / 100) (sv := 14 / 25)
    (by norm_num) (by norm_num) hs0_nn
    (le_trans (by linarith [sin_pi_div_twenty_bounds.1])
      (hmono (by positivity) hθ0_lo (by linarith)))
    (le_trans (hmono (by linarith) hθ0_hi (by linarith)) (by linarith)) (by norm_num)
  have hb1 := rpow_three_halves_le_secant (su := 11 / 20) (sv := 17 / 25)
    (by norm_num) (by norm_num) hs1_nn
    (le_trans (by linarith) (hmono (by positivity) hθ1_lo (by linarith)))
    (le_trans (hmono (by linarith) hθ1_hi (by linarith))
      (by linarith [sin_three_pi_div_twenty_bounds.2])) (by norm_num)
  have hb2 := rpow_three_halves_le_secant (su := 21 / 25) (sv := 9 / 10)
    (by norm_num) (by norm_num) hs2_nn
    (le_trans (by linarith [sin_pi_div_four_bounds.1]) (hmono (by positivity) hθ2_lo (by linarith)))
    (le_trans (hmono (by linarith) hθ2_hi (by linarith)) (by linarith)) (by norm_num)
  have hb3 := rpow_three_halves_le_secant (su := 89 / 100) (sv := 19 / 20)
    (by norm_num) (by norm_num) hs3_nn
    (le_trans (by linarith) (hmono (by positivity) hθ3_lo (by linarith)))
    (le_trans (hmono (by linarith) hθ3_hi (by linarith))
      (by linarith [sin_seven_pi_div_twenty_bounds.2])) (by norm_num)
  have hb4 := rpow_three_halves_le_secant (su := 99 / 100) (sv := 1)
    (by norm_num) (by norm_num) hs4_nn
    (le_trans (by linarith [sin_nine_pi_div_twenty_gt])
      (hmono (by positivity) hθ4_lo (by linarith)))
    (le_trans (Real.sin_le_one _) (by norm_num)) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add hb0 hb1) hb2) hb3) hb4
  norm_num at hsum
  have hexp := foldedAngleU_four_linear_expand s (6841 / 9500) (11389 / 12300) (1893 / 1450)
    (25401 / 18400) (29701 / 19900) (-(74529 / 1484375)) (-(34969 / 307500))
    (-(11907 / 36250)) (-(2859481 / 7360000)) (-(9801 / 19900))
  set A : ℝ := (6841 / 9500 : ℝ) + (1893 / 1450 - 11389 / 12300) * Real.cos (Real.pi / 5) +
    (29701 / 19900 - 25401 / 18400) * Real.cos (2 * Real.pi / 5)
  set B : ℝ := (11389 / 12300 + 1893 / 1450) * Real.sin (Real.pi / 5) +
    (25401 / 18400 + 29701 / 19900) * Real.sin (2 * Real.pi / 5)
  have hsum' :
      Real.sin (foldedAngleU 0 s / 5) ^ ((3 : ℝ) / 2) +
        Real.sin (foldedAngleU 1 s / 5) ^ ((3 : ℝ) / 2) +
        Real.sin (foldedAngleU 2 s / 5) ^ ((3 : ℝ) / 2) +
        Real.sin (foldedAngleU 3 s / 5) ^ ((3 : ℝ) / 2) +
        Real.sin (foldedAngleU 4 s / 5) ^ ((3 : ℝ) / 2) ≤
      A * Real.sin (s / 5) + B * Real.cos (s / 5) +
        (-(74529 / 1484375) + -(34969 / 307500) + -(11907 / 36250) +
          -(2859481 / 7360000) + -(9801 / 19900)) := by
    calc _ ≤ (6841 / 9500 * Real.sin (foldedAngleU 0 s / 5) + -(74529 / 1484375)) +
          (11389 / 12300 * Real.sin (foldedAngleU 1 s / 5) + -(34969 / 307500)) +
          (1893 / 1450 * Real.sin (foldedAngleU 2 s / 5) + -(11907 / 36250)) +
          (25401 / 18400 * Real.sin (foldedAngleU 3 s / 5) + -(2859481 / 7360000)) +
          (29701 / 19900 * Real.sin (foldedAngleU 4 s / 5) + -(9801 / 19900)) := by
            linarith only [hsum]
      _ = _ := hexp
  have hA_lo : 0 ≤ A := by
    dsimp only [A]; linarith only [cos_pi_div_five_bounds.1, cos_two_pi_div_five_bounds.1]
  have hA_hi : A ≤ 1062 / 1000 := by
    dsimp only [A]; linarith only [cos_pi_div_five_bounds.2, cos_two_pi_div_five_bounds.2]
  have hB_lo : 0 ≤ B := by
    dsimp only [B]; linarith only [sin_pi_div_five_bounds.1, sin_two_pi_div_five_bounds.1]
  have hB_hi : B ≤ 4045 / 1000 := by
    dsimp only [B]; linarith only [sin_pi_div_five_bounds.2, sin_two_pi_div_five_bounds.2]
  have hsqrt_le : √(A ^ 2 + B ^ 2) ≤ 4183 / 1000 := by
    rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
    have hA2 : A ^ 2 ≤ (1062 / 1000 : ℝ) ^ 2 := sq_le_sq' (by linarith only [hA_lo]) hA_hi
    have hB2 : B ^ 2 ≤ (4045 / 1000 : ℝ) ^ 2 := sq_le_sq' (by linarith only [hB_lo]) hB_hi
    linarith only [hA2, hB2]
  have hcs := cauchy_schwarz_sin_cos A B (s / 5)
  linarith only [hsum', hcs, hsqrt_le]

/-- Uniform degree-$4$ upper bound $\sum_{k=0}^{4} \sin(\theta_k(s) / 5)^{3/2} \le 2.81$
on $[0, \pi / 2]$. -/
theorem sum_sin_rpow_foldedAngleU_four_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    ∑ k ∈ Finset.range 5,
        (Real.sin (foldedAngleU k s / ((4 : ℝ) + 1))) ^ (1 + (2 : ℝ) / (4 : ℕ)) ≤ 281 / 100 := by
  have hexp : (1 : ℝ) + (2 : ℝ) / (4 : ℕ) = 3 / 2 := by norm_num
  simp_rw [hexp, show ((4 : ℝ) + 1) = 5 by norm_num]
  rcases le_or_gt s (Real.pi / 4) with hs1 | hs2
  · exact sum_sin_rpow_foldedAngleU_four_left hs.1 hs1
  · exact sum_sin_rpow_foldedAngleU_four_right hs2 hs.2

end Papers.arxiv_2012_13274
