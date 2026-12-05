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

public import Papers.arxiv_2012_01423.SineMinimums
public import Papers.arxiv_2012_01423.TailRoots

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Papers.arxiv_2012_01423.JacobiAnger

/-!
# Positivity of `S_n^{(4)}`, Alzer's Conjecture, and the Gibbs Jump near `2π/3`

Section 4 and Section 5 of R. B. Paris, *On some F\'ejer-type trigonometric sums*
(`arXiv:2012.01423v1`), establishing the Bessel decomposition $S_n^{(4)} = 2(F_m + T_m)$,
the tail majoration $|T_m| < B_m$, Lemma 2 ($F_1(n; x) > 0$ on $(0, \pi)$) together with
Erratum #4, the stepwise positivity induction on $[x_m^-, x_m^+]$ culminating in the
unconditional proof and endpoint sharpness of Alzer's conjecture $S_n^{(4)}(x) > 0$ on
$(0, \pi)$, and the Gibbs jump constant and peak-to-peak jump limit near $x = 2\pi / 3$.
All declarations live strictly in `namespace Papers.arxiv_2012_01423` under standard Lean
axioms.

## Main declarations

* **Decomposition and tail bound**: `fejerSinSinPart`,
  `fejerSinSinPart_def`, `fejerSinSinPart_zero`, `fejerSinSinPart_succ`, `fejerSinSinTail`,
  `fejerSinSinTail_def`, `summable_fejerSinSinTail`, `fejerSinSinSum_eq_two_mul_add`,
  `abs_fejerSinSinTail_lt_fejerTailBound`, `two_mul_sub_fejerTailBound_lt_fejerSinSinSum`.
* **Lemma 2 and Erratum #4**: `fejerSinSinPart_one_gt_of_mem_Icc`,
  `not_forall_fejerSinSinPart_one_lt`,
  `sqrt_three_div_four_mul_besselJ_one_sub_two_mul_besselJ_three_bounds`,
  `fejerSinSinPart_one_pos`.
* **Stepwise positivity and Alzer's conjecture**:
  `fejerSinSinSum_pos_of_mem_Icc_one`, `fejerSinSinPart_gt_zero_arch`,
  `fejerSinSinSum_pos_of_mem_Icc`, `fejerSinSinSum_pos_of_mem_Icc_two`, `fejerSinSinSum_pos`,
  `tendsto_fejerSinSinSum_nhds_zero`, `tendsto_fejerSinSinSum_nhds_pi`,
  `fejerSinSinSum_pos_sharp`.
* **Gibbs jump near $2\pi / 3$**: `fejerSinSinJumpApprox`,
  `fejerSinSinJumpApprox_def`, `fejerSinSinJumpApprox_bounds`,
  `summable_besselJ_six_add_three_mul_sineIntegral`, `fejerSinSinJump`,
  `fejerSinSinJump_def`, `tendsto_fejerSinSinSum_two_pi_div_three_jump`,
  `fejerSinSinJump_bounds`.

## Source correspondence

* `FejerSums.tex` (`arXiv:2012.01423v1`):
  - §4 (`\label{e42}`, lines 377–395): `fejerSinSinPart`, `fejerSinSinTail`,
    `fejerSinSinSum_eq_two_mul_add`, `abs_fejerSinSinTail_lt_fejerTailBound`,
    `two_mul_sub_fejerTailBound_lt_fejerSinSinSum`.
  - §4 Lemma 2 (lines 426–435): `fejerSinSinPart_one_gt_of_mem_Icc`,
    `not_forall_fejerSinSinPart_one_lt`,
    `sqrt_three_div_four_mul_besselJ_one_sub_two_mul_besselJ_three_bounds`,
    `fejerSinSinPart_one_pos`.
  - §4 (`\label{e44}`, lines 438–559):
    `fejerSinSinSum_pos_of_mem_Icc_one`, `fejerSinSinPart_gt_zero_arch`,
    `fejerSinSinSum_pos_of_mem_Icc`, `fejerSinSinSum_pos_of_mem_Icc_two`,
    `fejerSinSinSum_pos`, `tendsto_fejerSinSinSum_nhds_zero`, `tendsto_fejerSinSinSum_nhds_pi`,
    `fejerSinSinSum_pos_sharp`.
  - §5 (`\label{e52}`, lines 568–572): `fejerSinSinJumpApprox`,
    `fejerSinSinJumpApprox_bounds`, `summable_besselJ_six_add_three_mul_sineIntegral`,
    `fejerSinSinJump`, `tendsto_fejerSinSinSum_two_pi_div_three_jump`,
    `fejerSinSinJump_bounds`.

## Formalization Notes

* §4 (`FejerSums.tex` line 434, `arXiv:2012.01423v1`): in the proof of Lemma 2, the paper prints
  $F_1(n; x) < \frac{\sqrt{3}}{4} J_1(1) - \xi J_3(1)$ on $[\pi / 3, 2\pi / 3]$, which is false
  (`not_forall_fejerSinSinPart_one_lt`); the lower bound holds in the reverse direction
  (`fejerSinSinPart_one_gt_of_mem_Icc`).
-/

public section

noncomputable section

namespace Papers.arxiv_2012_01423

open Filter Set Real
open scoped Topology Real

/-! ### §4 Decomposition `S_n^{(4)} = 2(F_m + T_m)` and tail bound -/

/-- Partial Bessel-sine sum $F_m(n; x) = \sum_{k=0}^m J_{2k+1}(1) s_n((2k+1)x)$. -/
def fejerSinSinPart (m n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), besselJ (2 * k + 1) 1 * fejerSineSum n ((2 * k + 1) * x)

/-- Unfolds `fejerSinSinPart` to its defining finite sum. -/
theorem fejerSinSinPart_def (m n : ℕ) (x : ℝ) :
    fejerSinSinPart m n x =
      ∑ k ∈ Finset.range (m + 1), besselJ (2 * k + 1) 1 * fejerSineSum n ((2 * k + 1) * x) := by
  rfl

@[simp, grind =]
theorem fejerSinSinPart_zero (n : ℕ) (x : ℝ) :
    fejerSinSinPart 0 n x = besselJ 1 1 * fejerSineSum n x := by
  simp [fejerSinSinPart_def]

@[simp, grind =]
theorem fejerSinSinPart_succ (m n : ℕ) (x : ℝ) :
    fejerSinSinPart (m + 1) n x =
      fejerSinSinPart m n x +
        besselJ (2 * (m + 1) + 1) 1 * fejerSineSum n ((2 * (m + 1) + 1) * x) := by
  rw [fejerSinSinPart_def, Finset.sum_range_succ, fejerSinSinPart_def]
  push_cast
  rfl

/-- Bessel-sine tail
$T_m(n; x) = \sum_{k=0}^\infty J_{2(m+1+k)+1}(1) s_n((2(m+1+k)+1)x)$. -/
def fejerSinSinTail (m n : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, besselJ (2 * (m + 1 + k) + 1) 1 * fejerSineSum n ((2 * (m + 1 + k) + 1) * x)

/-- Unfolds `fejerSinSinTail` to its defining infinite series. -/
theorem fejerSinSinTail_def (m n : ℕ) (x : ℝ) :
    fejerSinSinTail m n x =
      ∑' k : ℕ,
        besselJ (2 * (m + 1 + k) + 1) 1 * fejerSineSum n ((2 * (m + 1 + k) + 1) * x) := by
  rfl

/-- Summability of the tail series defining `fejerSinSinTail m n x`. -/
theorem summable_fejerSinSinTail (m n : ℕ) (x : ℝ) :
    Summable (fun k : ℕ ↦
      besselJ (2 * (m + 1 + k) + 1) 1 * fejerSineSum n ((2 * (m + 1 + k) + 1) * x)) := by
  refine ((summable_besselJ_odd_tail m).mul_left 2).of_norm_bounded fun k ↦ ?_
  have hJ : 0 < besselJ (2 * (m + 1 + k) + 1) 1 := besselJ_one_pos (by positivity)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hJ]
  nlinarith [(abs_fejerSineSum_lt_two n ((2 * (m + 1 + k) + 1) * x)).le]

/-- Decomposition identity:
$S_n^{(4)}(x) = 2(F_m(n; x) + T_m(n; x))$. -/
theorem fejerSinSinSum_eq_two_mul_add (m n : ℕ) (x : ℝ) :
    fejerSinSinSum n x = 2 * (fejerSinSinPart m n x + fejerSinSinTail m n x) := by
  have hshift := (hasSum_nat_add_iff' (m + 1)).mpr (hasSum_fejerSinSinSum_besselJ n x)
  have hpart : ∑ r ∈ Finset.range (m + 1),
      2 * besselJ (2 * r + 1) 1 * fejerSineSum n ((2 * r + 1) * x) =
      2 * fejerSinSinPart m n x := by
    rw [fejerSinSinPart_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have htail : HasSum (fun k : ℕ ↦
      2 * besselJ (2 * (m + 1 + k) + 1) 1 * fejerSineSum n ((2 * (m + 1 + k) + 1) * x))
      (2 * fejerSinSinTail m n x) := by
    rw [fejerSinSinTail_def, ← tsum_mul_left]
    exact ((summable_fejerSinSinTail m n x).mul_left 2).hasSum.congr_fun fun k ↦ by ring
  have htail' : HasSum (fun k : ℕ ↦
      2 * besselJ (2 * ↑(k + (m + 1)) + 1) 1 *
        fejerSineSum n ((2 * ↑(k + (m + 1)) + 1) * x))
      (2 * fejerSinSinTail m n x) :=
    htail.congr_fun fun k ↦ by
      rw [show (↑(k + (m + 1)) : ℝ) = (m : ℝ) + 1 + k by push_cast; ring]
  have heq := hshift.unique htail'
  linarith

/-- Strict tail bound $|T_m(n; x)| < B_m$ for all $m, n \in \mathbb{N}$ and $x \in \mathbb{R}$. -/
theorem abs_fejerSinSinTail_lt_fejerTailBound (m n : ℕ) (x : ℝ) :
    |fejerSinSinTail m n x| < fejerTailBound m := by
  rw [fejerSinSinTail_def, ← Real.norm_eq_abs]
  have hsum := summable_fejerSinSinTail m n x
  have hle1 : ‖∑' k : ℕ, besselJ (2 * (m + 1 + k) + 1) 1 *
      fejerSineSum n ((2 * (m + 1 + k) + 1) * x)‖ ≤
      ∑' k : ℕ, ‖besselJ (2 * (m + 1 + k) + 1) 1 *
        fejerSineSum n ((2 * (m + 1 + k) + 1) * x)‖ :=
    norm_tsum_le_tsum_norm hsum.norm
  have hle2 : ∑' k : ℕ, ‖besselJ (2 * (m + 1 + k) + 1) 1 *
        fejerSineSum n ((2 * (m + 1 + k) + 1) * x)‖ ≤
      2 * ∑' k : ℕ, besselJ (2 * (m + 1 + k) + 1) 1 := by
    rw [← tsum_mul_left]
    refine hsum.norm.tsum_le_tsum (fun k ↦ ?_) ((summable_besselJ_odd_tail m).mul_left 2)
    have hJ : 0 < besselJ (2 * (m + 1 + k) + 1) 1 := besselJ_one_pos (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hJ]
    nlinarith [(abs_fejerSineSum_lt_two n ((2 * (m + 1 + k) + 1) * x)).le]
  exact (hle1.trans hle2).trans_lt (two_mul_tsum_besselJ_odd_tail_lt m)

/-- Fundamental lower bound:
$2(F_m(n; x) - B_m) < S_n^{(4)}(x)$ for all $m, n \in \mathbb{N}$ and $x \in \mathbb{R}$. -/
theorem two_mul_sub_fejerTailBound_lt_fejerSinSinSum (m n : ℕ) (x : ℝ) :
    2 * (fejerSinSinPart m n x - fejerTailBound m) < fejerSinSinSum n x := by
  rw [fejerSinSinSum_eq_two_mul_add m n x]
  linarith [(abs_lt.mp (abs_fejerSinSinTail_lt_fejerTailBound m n x)).1]

/-! ### §4 Lemma 2 (`F_1 > 0` on `(0, π)`) and Erratum #4 -/

private lemma fejerSinSinPart_one_eq (n : ℕ) (x : ℝ) :
    fejerSinSinPart 1 n x =
      besselJ 1 1 * fejerSineSum n x + besselJ 3 1 * fejerSineSum n (3 * x) := by
  rw [fejerSinSinPart_succ, fejerSinSinPart_zero]
  norm_num

private lemma fejerSinSinPart_one_gt_of_mem_Icc_five {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (π / 5) (2 * π / 3)) :
    Real.sqrt 3 / 4 * besselJ 1 1 - 2 * besselJ 3 1 < fejerSinSinPart 1 n x := by
  rw [fejerSinSinPart_one_eq]
  have hs := sqrt_three_div_four_le_fejerSineSum_Icc_five hn hx
  have h1 : Real.sqrt 3 / 4 * besselJ 1 1 ≤ besselJ 1 1 * fejerSineSum n x := by
    rw [mul_comm (Real.sqrt 3 / 4) (besselJ 1 1)]
    exact mul_le_mul_of_nonneg_left hs (besselJ_one_pos zero_le_one).le
  have h2 : -(2 * besselJ 3 1) < besselJ 3 1 * fejerSineSum n (3 * x) := by
    rw [show -(2 * besselJ 3 1) = besselJ 3 1 * (-2) by ring]
    exact mul_lt_mul_of_pos_left (abs_lt.mp (abs_fejerSineSum_lt_two n (3 * x))).1
      (besselJ_one_pos (by norm_num))
  linarith

/-- Corrected lower bound in Lemma 2: for $n \ge 2$ and $x \in [\pi/3, 2\pi/3]$,
$\frac{\sqrt{3}}{4} J_1(1) - 2 J_3(1) < F_1(n; x)$. -/
theorem fejerSinSinPart_one_gt_of_mem_Icc {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (π / 3) (2 * π / 3)) :
    Real.sqrt 3 / 4 * besselJ 1 1 - 2 * besselJ 3 1 < fejerSinSinPart 1 n x :=
  fejerSinSinPart_one_gt_of_mem_Icc_five hn
    ⟨(by linarith [pi_pos] : π / 5 ≤ π / 3).trans hx.1, hx.2⟩

/-- Erratum #4 witness: the reversed inequality printed in the proof of Lemma 2
($F_1(n; x) < \frac{\sqrt{3}}{4} J_1(1) - 2 J_3(1)$ on $[\pi/3, 2\pi/3]$) is false. -/
theorem not_forall_fejerSinSinPart_one_lt :
    ¬ (∀ n : ℕ, 2 ≤ n → ∀ x ∈ Set.Icc (π / 3) (2 * π / 3),
      fejerSinSinPart 1 n x < Real.sqrt 3 / 4 * besselJ 1 1 - 2 * besselJ 3 1) := by
  intro h
  have hx : 2 * π / 3 ∈ Set.Icc (π / 3) (2 * π / 3) := ⟨by linarith [pi_pos], le_rfl⟩
  linarith [h 2 le_rfl (2 * π / 3) hx, fejerSinSinPart_one_gt_of_mem_Icc (n := 2) le_rfl hx]

/-- Numerical enclosure $0.151420 < \frac{\sqrt{3}}{4} J_1(1) - 2 J_3(1) < 0.151422$. -/
theorem sqrt_three_div_four_mul_besselJ_one_sub_two_mul_besselJ_three_bounds :
    0.151420 < Real.sqrt 3 / 4 * besselJ 1 1 - 2 * besselJ 3 1 ∧
      Real.sqrt 3 / 4 * besselJ 1 1 - 2 * besselJ 3 1 < 0.151422 := by
  have hs_lo : (1.73205 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs_hi : Real.sqrt 3 < 1.73206 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1 := besselJ_one_one_tight
  have h3 := besselJ_three_one_tight
  exact ⟨by nlinarith, by nlinarith⟩

/-- Lemma 2: $F_1(n; x) > 0$ for every $n \ge 1$ and $x \in (0, \pi)$. -/
theorem fejerSinSinPart_one_pos {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Ioo 0 π) :
    0 < fejerSinSinPart 1 n x := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [fejerSinSinPart_one_eq, fejerSineSum_one, fejerSineSum_one]
    have hsin3 : sin (3 * x) = sin x * (3 - 4 * sin x ^ 2) := by
      rw [show 3 * x = 2 * x + x by ring, sin_add, sin_two_mul, cos_two_mul']
      linear_combination 3 * sin x * cos_sq_add_sin_sq x
    rw [hsin3]
    have hfac : besselJ 1 1 * sin x + besselJ 3 1 * (sin x * (3 - 4 * sin x ^ 2)) =
        sin x * (besselJ 1 1 + besselJ 3 1 * (3 - 4 * sin x ^ 2)) := by ring
    rw [hfac]
    have hJ3 := besselJ_one_pos (by norm_num : (0 : ℝ) ≤ 3)
    have hge : -1 ≤ 3 - 4 * sin x ^ 2 := by linarith [sin_sq_le_one x]
    have hJ : besselJ 3 1 < besselJ 1 1 := by
      simpa using strictAnti_besselJ_natCast_one (by decide : 1 < 3)
    exact mul_pos (sin_pos_of_mem_Ioo hx) (by nlinarith)
  · rcases lt_or_ge x (π / 3) with hx1 | hx1
    · rw [fejerSinSinPart_one_eq]
      exact add_pos
        (mul_pos (besselJ_one_pos zero_le_one) (fejerSineSum_pos hn hx))
        (mul_pos (besselJ_one_pos (by norm_num))
          (fejerSineSum_pos hn ⟨by linarith [hx.1], by linarith⟩))
    rcases le_or_gt x (2 * π / 3) with hx2 | hx2
    · exact lt_trans (lt_trans (by norm_num)
        sqrt_three_div_four_mul_besselJ_one_sub_two_mul_besselJ_three_bounds.1)
        (fejerSinSinPart_one_gt_of_mem_Icc hn2 ⟨hx1, hx2⟩)
    · rw [fejerSinSinPart_one_eq]
      exact add_pos
        (mul_pos (besselJ_one_pos zero_le_one) (fejerSineSum_pos hn hx))
        (mul_pos (besselJ_one_pos (by norm_num))
          (fejerSineSum_mul_pos_of_mem_Ioo (n := n) (p := 3) (j := 1)
            hn (by omega) ⟨by push_cast; linarith, by push_cast; linarith [hx.2]⟩))

/-! ### §4 Stepwise positivity and unconditional proof of Alzer's conjecture -/

/-- Base step: for $n \ge 2$ and $x \in [x_1^-, x_1^+]$, $S_n^{(4)}(x) > 0$. -/
theorem fejerSinSinSum_pos_of_mem_Icc_one {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (fejerLowerRoot 1) (fejerUpperRoot 1)) : 0 < fejerSinSinSum n x := by
  have hx_Ioo : x ∈ Ioo 0 π :=
    ⟨(fejerLowerRoot_mem_Ioo 1).1.trans_le hx.1, hx.2.trans_lt (fejerUpperRoot_mem_Ioo 1).2⟩
  refine lt_of_le_of_lt ?_ (two_mul_sub_fejerTailBound_lt_fejerSinSinSum 1 n x)
  suffices h : fejerTailBound 1 ≤ fejerSinSinPart 1 n x by linarith
  have harch : fejerTailBound 1 ≤ besselJ 1 1 * sin x * (1 + cos x) :=
    (fejerTailBound_le_iff_mem_Icc hx_Ioo).mpr hx
  rcases lt_or_ge x (π * fejerLambda) with hlam | hlam
  · have h2le := fejerSineSum_two_le_of_mem_lambda_or_Ioo hn (.inl ⟨hx_Ioo.1, hlam⟩)
    have hs3 : 0 < fejerSineSum n (3 * x) := fejerSineSum_pos (by omega)
      ⟨by positivity [hx_Ioo.1], by nlinarith [fejerLambda_bounds.2, pi_pos]⟩
    rw [fejerSineSum_two] at h2le
    rw [fejerSinSinPart_one_eq]
    nlinarith [besselJ_one_pos zero_le_one, besselJ_one_pos (by norm_num : (0 : ℝ) ≤ 3)]
  rcases lt_or_ge (2 * π / 3) x with h23 | h23
  · have h2le := fejerSineSum_two_le_of_mem_lambda_or_Ioo hn (.inr ⟨h23, hx_Ioo.2⟩)
    have hs3 : 0 < fejerSineSum n (3 * x) :=
      fejerSineSum_mul_pos_of_mem_Ioo (n := n) (p := 3) (j := 1)
        (by omega) (by omega)
        ⟨by push_cast; linarith, by push_cast; linarith [hx_Ioo.2]⟩
    rw [fejerSineSum_two] at h2le
    rw [fejerSinSinPart_one_eq]
    nlinarith [besselJ_one_pos zero_le_one, besselJ_one_pos (by norm_num : (0 : ℝ) ≤ 3)]
  · have hx_five : x ∈ Icc (π / 5) (2 * π / 3) :=
      ⟨(by nlinarith [fejerLambda_bounds.1, pi_pos] : π / 5 ≤ π * fejerLambda).trans hlam, h23⟩
    have hgt := fejerSinSinPart_one_gt_of_mem_Icc_five hn hx_five
    linarith [fejerTailBound_one_bounds.2,
      sqrt_three_div_four_mul_besselJ_one_sub_two_mul_besselJ_three_bounds.1]

/-- Archimedean dominance on the outer strips $L_m = (0, \frac{\pi}{2m+1}) \cup
(\frac{2m\pi}{2m+1}, \pi)$ for $m \ge 2$ and $n \ge 2$:
$J_1(1) \sin x (1 + \cos x) < F_m(n; x)$. -/
theorem fejerSinSinPart_gt_zero_arch {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (π / (2 * m + 1)) ∪ Set.Ioo (2 * m * π / (2 * m + 1)) π) :
    besselJ 1 1 * Real.sin x * (1 + Real.cos x) < fejerSinSinPart m n x := by
  have hden : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have hm_real : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  have hx_lam : x ∈ Ioo 0 (π * fejerLambda) ∪ Ioo (2 * π / 3) π := by
    rcases hx with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩
    · refine .inl ⟨hx0, lt_trans hx1 ?_⟩
      have h1 : π / (2 * (m : ℝ) + 1) ≤ π / 5 :=
        div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by linarith)
      nlinarith [fejerLambda_bounds.1, pi_pos]
    · refine .inr ⟨lt_trans ?_ hx0, hx1⟩
      rw [div_lt_div_iff₀ (by norm_num) hden]
      nlinarith [pi_pos]
  have h0_le : besselJ 1 1 * sin x * (1 + cos x) ≤ besselJ 1 1 * fejerSineSum n x := by
    rw [mul_assoc, ← fejerSineSum_two]
    exact mul_le_mul_of_nonneg_left (fejerSineSum_two_le_of_mem_lambda_or_Ioo hn hx_lam)
      (besselJ_one_pos zero_le_one).le
  have hsplit : fejerSinSinPart m n x = besselJ 1 1 * fejerSineSum n x +
      ∑ k ∈ Finset.range m,
        besselJ (2 * (k + 1) + 1) 1 * fejerSineSum n ((2 * (k + 1) + 1) * x) := by
    rw [fejerSinSinPart_def, Finset.sum_range_succ']
    norm_num [add_comm]
  have htail_pos : 0 < ∑ k ∈ Finset.range m,
      besselJ (2 * (k + 1) + 1) 1 * fejerSineSum n ((2 * (k + 1) + 1) * x) := by
    refine Finset.sum_pos (fun k hk ↦ ?_) ⟨0, Finset.mem_range.mpr (by omega)⟩
    have hk_lt : k < m := Finset.mem_range.mp hk
    have hk_le : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk_lt
    refine mul_pos (besselJ_one_pos (by positivity)) ?_
    rcases hx with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩
    · refine fejerSineSum_pos (by omega) ⟨mul_pos (by positivity) hx0, ?_⟩
      have h1 : (2 * ((k : ℝ) + 1) + 1) * x <
          (2 * ((k : ℝ) + 1) + 1) * (π / (2 * (m : ℝ) + 1)) :=
        mul_lt_mul_of_pos_left hx1 (by positivity)
      have h2 : (2 * ((k : ℝ) + 1) + 1) * (π / (2 * (m : ℝ) + 1)) ≤ π := by
        rw [← mul_div_assoc, div_le_iff₀ hden]
        nlinarith [pi_pos]
      exact h1.trans_le h2
    · rw [show (2 * ((k : ℝ) + 1) + 1) = ((2 * (k + 1) + 1 : ℕ) : ℝ) by push_cast; ring]
      refine fejerSineSum_mul_pos_of_mem_Ioo (n := n) (p := 2 * (k + 1) + 1) (j := k + 1)
        (by omega) (by omega) ⟨lt_of_le_of_lt ?_ hx0, ?_⟩
      · push_cast
        rw [div_le_div_iff₀ (by positivity) hden]
        nlinarith [pi_pos]
      · push_cast
        rwa [mul_div_cancel_left₀ _ (by positivity : (2 * ((k : ℝ) + 1) + 1) ≠ 0)]
  linarith

/-- Stepwise positivity: for every $m \ge 1$, $n \ge 2$, and $x \in [x_m^-, x_m^+]$,
$S_n^{(4)}(x) > 0$. -/
theorem fejerSinSinSum_pos_of_mem_Icc {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (fejerLowerRoot m) (fejerUpperRoot m)) : 0 < fejerSinSinSum n x := by
  induction m, hm using Nat.le_induction generalizing x with
  | base => exact fejerSinSinSum_pos_of_mem_Icc_one hn hx
  | succ m hm ih =>
    obtain ⟨hL1, hL2⟩ := fejerLowerRoot_lt_pred_and_lt_div (m := m + 1) (by omega)
    obtain ⟨hU1, hU2⟩ := div_lt_fejerUpperRoot_pred_and_lt (m := m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hL1 hL2 hU1 hU2
    rcases lt_or_ge x (fejerLowerRoot m) with hlt | hge
    · have hx_arch : x ∈ Ioo 0 (π / (2 * ((m + 1 : ℕ) : ℝ) + 1)) ∪
          Ioo (2 * ((m + 1 : ℕ) : ℝ) * π / (2 * ((m + 1 : ℕ) : ℝ) + 1)) π :=
        .inl ⟨(fejerLowerRoot_mem_Ioo (m + 1)).1.trans_le hx.1, hlt.trans hL2⟩
      have hx_Ioo : x ∈ Ioo 0 π :=
        ⟨(fejerLowerRoot_mem_Ioo (m + 1)).1.trans_le hx.1,
          hx.2.trans_lt (fejerUpperRoot_mem_Ioo (m + 1)).2⟩
      have htb := (fejerTailBound_le_iff_mem_Icc hx_Ioo).mpr hx
      have hgt := fejerSinSinPart_gt_zero_arch (m := m + 1) (n := n) (by omega) hn hx_arch
      linarith [two_mul_sub_fejerTailBound_lt_fejerSinSinSum (m + 1) n x]
    rcases lt_or_ge (fejerUpperRoot m) x with hgtU | hleU
    · have hx_arch : x ∈ Ioo 0 (π / (2 * ((m + 1 : ℕ) : ℝ) + 1)) ∪
          Ioo (2 * ((m + 1 : ℕ) : ℝ) * π / (2 * ((m + 1 : ℕ) : ℝ) + 1)) π :=
        .inr ⟨hU1.trans hgtU, hx.2.trans_lt (fejerUpperRoot_mem_Ioo (m + 1)).2⟩
      have hx_Ioo : x ∈ Ioo 0 π :=
        ⟨(fejerLowerRoot_mem_Ioo (m + 1)).1.trans_le hx.1,
          hx.2.trans_lt (fejerUpperRoot_mem_Ioo (m + 1)).2⟩
      have htb := (fejerTailBound_le_iff_mem_Icc hx_Ioo).mpr hx
      have hgt := fejerSinSinPart_gt_zero_arch (m := m + 1) (n := n) (by omega) hn hx_arch
      linarith [two_mul_sub_fejerTailBound_lt_fejerSinSinSum (m + 1) n x]
    · exact ih ⟨hge, hleU⟩

/-- Step 2: for $n \ge 2$ and $x \in [x_2^-, x_2^+]$, $S_n^{(4)}(x) > 0$. -/
theorem fejerSinSinSum_pos_of_mem_Icc_two {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (fejerLowerRoot 2) (fejerUpperRoot 2)) : 0 < fejerSinSinSum n x :=
  fejerSinSinSum_pos_of_mem_Icc (by omega) hn hx

/-- **Alzer's conjecture**: for every $n \ge 1$ and $x \in (0, \pi)$,
$S_n^{(4)}(x) = \sum_{k=1}^n \frac{\sin(\sin(kx))}{k} > 0$. -/
theorem fejerSinSinSum_pos {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Ioo 0 π) :
    0 < fejerSinSinSum n x := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [fejerSinSinSum_one]
    exact sin_pos_of_pos_of_lt_pi (sin_pos_of_mem_Ioo hx)
      ((sin_le_one x).trans_lt (by linarith [two_le_pi]))
  · have hL : ∀ᶠ m in atTop, fejerLowerRoot m < x :=
      tendsto_fejerLowerRoot_atTop.eventually (Iio_mem_nhds hx.1)
    have hU : ∀ᶠ m in atTop, x < fejerUpperRoot m :=
      tendsto_fejerUpperRoot_atTop.eventually (Ioi_mem_nhds hx.2)
    obtain ⟨m, hm1, hmL, hmU⟩ := ((eventually_ge_atTop 1).and (hL.and hU)).exists
    exact fejerSinSinSum_pos_of_mem_Icc hm1 hn2 ⟨hmL.le, hmU.le⟩

/-- Boundary limit $S_n^{(4)}(x) \to 0$ as $x \to 0$. -/
theorem tendsto_fejerSinSinSum_nhds_zero (n : ℕ) :
    Filter.Tendsto (fejerSinSinSum n) (𝓝 0) (𝓝 0) := by
  simpa only [fejerSinSinSum_apply_zero] using (continuous_fejerSinSinSum n).tendsto 0

/-- Boundary limit $S_n^{(4)}(x) \to 0$ as $x \to \pi$. -/
theorem tendsto_fejerSinSinSum_nhds_pi (n : ℕ) :
    Filter.Tendsto (fejerSinSinSum n) (𝓝 π) (𝓝 0) := by
  simpa only [fejerSinSinSum_pi] using (continuous_fejerSinSinSum n).tendsto π

/-- Endpoint sharpness of Alzer's positivity theorem: no strictly positive constant $c > 0$
can satisfy $c < S_n^{(4)}(x)$ for all $n \ge 1$ and $x \in (0, \pi)$. -/
theorem fejerSinSinSum_pos_sharp (c : ℝ)
    (hc : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Ioo 0 π, c < fejerSinSinSum n x) : c ≤ 0 := by
  refine ge_of_tendsto ((tendsto_fejerSinSinSum_nhds_zero 1).mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)) ?_
  filter_upwards [Ioo_mem_nhdsGT pi_pos] with x hx
  exact (hc 1 le_rfl x hx).le

/-! ### §5 Gibbs jump near `2π / 3` -/

private lemma summable_besselJ_six_add_three :
    Summable (fun j : ℕ ↦ besselJ (6 * j + 3) 1) :=
  (summable_besselJ_arith_one (a := 6) (by omega) 3).congr fun j ↦
    congrArg (besselJ · 1) (by push_cast; ring)

private lemma summable_besselJ_two_add_one :
    Summable (fun r : ℕ ↦ besselJ (2 * r + 1) 1) :=
  (summable_besselJ_arith_one (a := 2) (by omega) 1).congr fun r ↦
    congrArg (besselJ · 1) (by push_cast; ring)

/-- Approximate Gibbs jump constant
$4 \left(\sum_{j=0}^\infty J_{6j+3}(1)\right) \mathrm{Si}(\pi)$ from `(\ref{e52})`. -/
def fejerSinSinJumpApprox : ℝ :=
  (2 * ∑' j : ℕ, besselJ (6 * j + 3) 1) * (2 * Real.sineIntegral π)

/-- Unfolds `fejerSinSinJumpApprox`. -/
theorem fejerSinSinJumpApprox_def :
    fejerSinSinJumpApprox =
      (2 * ∑' j : ℕ, besselJ (6 * j + 3) 1) * (2 * Real.sineIntegral π) := by
  rfl

/-- Decimal enclosure $0.14485 < \mathrm{fejerSinSinJumpApprox} < 0.14495$, matching
`0.1449` in `(\ref{e52})`. -/
theorem fejerSinSinJumpApprox_bounds :
    0.14485 < fejerSinSinJumpApprox ∧ fejerSinSinJumpApprox < 0.14495 := by
  rw [fejerSinSinJumpApprox_def]
  have hB := two_mul_tsum_besselJ_six_add_three_bounds
  have hS := sineIntegral_pi_bounds
  exact ⟨by nlinarith, by nlinarith⟩

/-- Summability of the exact Gibbs jump series
$j \mapsto J_{6j+3}(1)\,\mathrm{Si}((2j+1)\pi)$. -/
theorem summable_besselJ_six_add_three_mul_sineIntegral :
    Summable (fun j : ℕ ↦ besselJ (6 * j + 3) 1 * Real.sineIntegral ((2 * j + 1) * π)) := by
  refine (summable_besselJ_six_add_three.mul_left 4).of_norm_bounded fun j ↦ ?_
  have hJ : 0 < besselJ (6 * j + 3) 1 := besselJ_one_pos (by positivity)
  have hsi : |Real.sineIntegral ((2 * (j : ℝ) + 1) * π)| ≤ 4 :=
    (Real.abs_sineIntegral_le _).trans (by linarith [pi_lt_d2])
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hJ]
  nlinarith

/-- Exact peak-to-peak Gibbs jump limit near $x = 2\pi / 3$:
$4 \sum_{j=0}^\infty J_{6j+3}(1)\,\mathrm{Si}((2j+1)\pi)$. -/
def fejerSinSinJump : ℝ :=
  4 * ∑' j : ℕ, besselJ (6 * j + 3) 1 * Real.sineIntegral ((2 * j + 1) * π)

/-- Unfolds `fejerSinSinJump`. -/
theorem fejerSinSinJump_def :
    fejerSinSinJump =
      4 * ∑' j : ℕ, besselJ (6 * j + 3) 1 * Real.sineIntegral ((2 * j + 1) * π) := by
  rfl

private lemma tendsto_fejerSineSum_comp_two_pi_div_three (c : ℝ) :
    Tendsto (fun n : ℕ ↦ fejerSineSum n (2 * π / 3 + c / (n + 1))) atTop (𝓝 (π / 6)) := by
  let y : ℕ → ℝ := fun n ↦ 2 * π / 3 + c / ((n : ℝ) + 1)
  have hy_lim : Tendsto y atTop (𝓝 (2 * π / 3)) := by
    have h0 : Tendsto (fun n : ℕ ↦ c / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [y] using tendsto_const_nhds.add h0
  have hy_mem : ∀ᶠ n in atTop, y n ∈ Ioo (π / 3) π :=
    hy_lim.eventually (Ioo_mem_nhds (by linarith [pi_pos]) (by linarith [pi_pos]))
  have hdiff : Tendsto (fun n : ℕ ↦ fejerSineSum n (y n) - (π - y n) / 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ ↦ 2 / ((n : ℝ) + 1 / 2)) ?_ ?_
    · filter_upwards [hy_mem] with n hn
      rw [Real.norm_eq_abs]
      have hrem := abs_fejerSineSum_sub_le n ⟨by linarith [hn.1, pi_pos], hn.2.le⟩
      have hsin : (1 / 2 : ℝ) ≤ sin (y n / 2) := by
        rw [← sin_pi_div_six]
        exact strictMonoOn_sin.monotoneOn ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
          ⟨by linarith [pi_pos, hn.1], by linarith [hn.2]⟩ (by linarith [hn.1])
      have hpos : 0 < ((n : ℝ) + 1 / 2) * sin (y n / 2) := by positivity
      have hden : ((n : ℝ) + 1 / 2) * (1 / 2) ≤ ((n : ℝ) + 1 / 2) * sin (y n / 2) := by gcongr
      calc |fejerSineSum n (y n) - (π - y n) / 2|
          ≤ 1 / (((n : ℝ) + 1 / 2) * sin (y n / 2)) := hrem
        _ ≤ 1 / (((n : ℝ) + 1 / 2) * (1 / 2)) := one_div_le_one_div_of_le (by positivity) hden
        _ = 2 / ((n : ℝ) + 1 / 2) := by field_simp
    · exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim_sub : Tendsto (fun n : ℕ ↦ (π - y n) / 2) atTop (𝓝 (π / 6)) := by
    have heq : (π - 2 * π / 3) / 2 = π / 6 := by ring
    rw [← heq]
    exact (tendsto_const_nhds.sub hy_lim).div_const 2
  simpa using hdiff.add hlim_sub

/-- **Gibbs jump theorem**:
$S_n^{(4)}\!\left(\frac{2\pi}{3} + \frac{\pi}{3(n+1)}\right) -
S_n^{(4)}\!\left(\frac{2\pi}{3} - \frac{\pi}{3(n+1)}\right) \to \mathrm{fejerSinSinJump}$
as $n \to \infty$. -/
theorem tendsto_fejerSinSinSum_two_pi_div_three_jump :
    Filter.Tendsto
      (fun n : ℕ ↦
        fejerSinSinSum n (2 * π / 3 + π / (3 * (n + 1))) -
          fejerSinSinSum n (2 * π / 3 - π / (3 * (n + 1))))
      Filter.atTop (𝓝 fejerSinSinJump) := by
  let xPlus : ℕ → ℝ := fun n ↦ 2 * π / 3 + π / (3 * (n + 1))
  let xMinus : ℕ → ℝ := fun n ↦ 2 * π / 3 - π / (3 * (n + 1))
  let F : ℕ → ℕ → ℝ := fun n r ↦
    2 * besselJ (2 * r + 1) 1 *
      (fejerSineSum n ((2 * r + 1) * xPlus n) - fejerSineSum n ((2 * r + 1) * xMinus n))
  let G : ℕ → ℝ := fun r ↦
    if r % 3 = 1 then
      4 * (besselJ (2 * r + 1) 1 * Real.sineIntegral ((2 * (r / 3 : ℕ) + 1) * π))
    else 0
  have hsum_eq (n : ℕ) :
      fejerSinSinSum n (xPlus n) - fejerSinSinSum n (xMinus n) = ∑' r : ℕ, F n r := by
    have hdiff := (hasSum_fejerSinSinSum_besselJ n (xPlus n)).sub
      (hasSum_fejerSinSinSum_besselJ n (xMinus n))
    rw [← hdiff.tsum_eq]
    exact tsum_congr fun r ↦ by dsimp [F]; ring
  have hbound : Summable (fun r : ℕ ↦ 8 * besselJ (2 * r + 1) 1) :=
    summable_besselJ_two_add_one.mul_left 8
  have hnorm : ∀ n r : ℕ, ‖F n r‖ ≤ 8 * besselJ (2 * r + 1) 1 := fun n r ↦ by
    have hJ : 0 < besselJ (2 * r + 1) 1 := besselJ_one_pos (by positivity)
    rw [Real.norm_eq_abs]
    dsimp [F]
    rw [abs_mul, abs_of_pos (mul_pos two_pos hJ)]
    have hs1 := abs_fejerSineSum_lt_two n ((2 * (r : ℝ) + 1) * xPlus n)
    have hs2 := abs_fejerSineSum_lt_two n ((2 * (r : ℝ) + 1) * xMinus n)
    have hdiff : |fejerSineSum n ((2 * (r : ℝ) + 1) * xPlus n) -
        fejerSineSum n ((2 * (r : ℝ) + 1) * xMinus n)| ≤ 4 :=
      (abs_sub _ _).trans (by linarith)
    nlinarith
  have hterm : ∀ r : ℕ, Tendsto (fun n ↦ F n r) atTop (𝓝 (G r)) := fun r ↦ by
    set j : ℕ := r / 3
    have hmod : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · have hr : r = 3 * j := by omega
      have hG : G r = 0 := by
        dsimp [G]
        exact ite_eq_right_iff.mpr fun h ↦ by omega
      rw [hG]
      have hper1 (n : ℕ) : fejerSineSum n ((2 * (r : ℝ) + 1) * xPlus n) =
          fejerSineSum n (2 * π / 3 + (((6 * (j : ℝ) + 1) * π / 3) / (n + 1))) := by
        have harg : (2 * (r : ℝ) + 1) * xPlus n =
            (2 * π / 3 + (((6 * (j : ℝ) + 1) * π / 3) / (n + 1))) +
              ((2 * j : ℕ) : ℝ) * (2 * π) := by
          dsimp [xPlus]; rw [hr]; push_cast; field_simp; ring
        rw [harg, (fejerSineSum_periodic n).nat_mul]
      have hper2 (n : ℕ) : fejerSineSum n ((2 * (r : ℝ) + 1) * xMinus n) =
          fejerSineSum n (2 * π / 3 + (-((6 * (j : ℝ) + 1) * π / 3) / (n + 1))) := by
        have harg : (2 * (r : ℝ) + 1) * xMinus n =
            (2 * π / 3 + (-((6 * (j : ℝ) + 1) * π / 3) / (n + 1))) +
              ((2 * j : ℕ) : ℝ) * (2 * π) := by
          dsimp [xMinus]; rw [hr]; push_cast; field_simp; ring
        rw [harg, (fejerSineSum_periodic n).nat_mul]
      have hlim := ((tendsto_fejerSineSum_comp_two_pi_div_three
        ((6 * (j : ℝ) + 1) * π / 3)).sub
        (tendsto_fejerSineSum_comp_two_pi_div_three
          (-((6 * (j : ℝ) + 1) * π / 3)))).const_mul (2 * besselJ (2 * r + 1) 1)
      refine (hlim.congr fun n ↦ ?_).trans_eq (by ring)
      dsimp [F]
      rw [hper1 n, hper2 n]
    · have hr : r = 3 * j + 1 := by omega
      have hG : G r =
          4 * (besselJ (2 * r + 1) 1 * Real.sineIntegral ((2 * (j : ℝ) + 1) * π)) := by
        dsimp [G, j]
        exact ite_eq_left_iff.mpr fun h ↦ False.elim (h h1)
      rw [hG]
      have hper (n : ℕ) :
          fejerSineSum n ((2 * (r : ℝ) + 1) * xPlus n) -
            fejerSineSum n ((2 * (r : ℝ) + 1) * xMinus n) =
          2 * fejerSineSum n ((2 * (j : ℝ) + 1) * π / (n + 1)) := by
        have harg1 : (2 * (r : ℝ) + 1) * xPlus n =
            ((2 * (j : ℝ) + 1) * π / (n + 1)) + ((2 * j + 1 : ℕ) : ℝ) * (2 * π) := by
          dsimp [xPlus]; rw [hr]; push_cast; field_simp; ring
        have harg2 : (2 * (r : ℝ) + 1) * xMinus n =
            (-((2 * (j : ℝ) + 1) * π / (n + 1))) + ((2 * j + 1 : ℕ) : ℝ) * (2 * π) := by
          dsimp [xMinus]; rw [hr]; push_cast; field_simp; ring
        rw [harg1, harg2, (fejerSineSum_periodic n).nat_mul, (fejerSineSum_periodic n).nat_mul,
          fejerSineSum_neg]
        ring
      have hlim := ((tendsto_fejerSineSum_div_add_one
        ((2 * (j : ℝ) + 1) * π)).const_mul 2).const_mul (2 * besselJ (2 * r + 1) 1)
      refine (hlim.congr fun n ↦ ?_).trans_eq (by ring)
      dsimp [F]
      rw [hper n]
    · have hr : r = 3 * j + 2 := by omega
      have hG : G r = 0 := by
        dsimp [G]
        exact ite_eq_right_iff.mpr fun h ↦ by omega
      rw [hG]
      have hper1 (n : ℕ) : fejerSineSum n ((2 * (r : ℝ) + 1) * xPlus n) =
          -fejerSineSum n (2 * π / 3 + (-((6 * (j : ℝ) + 5) * π / 3) / (n + 1))) := by
        have harg : (2 * (r : ℝ) + 1) * xPlus n =
            -(2 * π / 3 + (-((6 * (j : ℝ) + 5) * π / 3) / (n + 1))) +
              ((2 * j + 2 : ℕ) : ℝ) * (2 * π) := by
          dsimp [xPlus]; rw [hr]; push_cast; field_simp; ring
        rw [harg, (fejerSineSum_periodic n).nat_mul, fejerSineSum_neg]
      have hper2 (n : ℕ) : fejerSineSum n ((2 * (r : ℝ) + 1) * xMinus n) =
          -fejerSineSum n (2 * π / 3 + (((6 * (j : ℝ) + 5) * π / 3) / (n + 1))) := by
        have harg : (2 * (r : ℝ) + 1) * xMinus n =
            -(2 * π / 3 + (((6 * (j : ℝ) + 5) * π / 3) / (n + 1))) +
              ((2 * j + 2 : ℕ) : ℝ) * (2 * π) := by
          dsimp [xMinus]; rw [hr]; push_cast; field_simp; ring
        rw [harg, (fejerSineSum_periodic n).nat_mul, fejerSineSum_neg]
      have hlim := ((tendsto_fejerSineSum_comp_two_pi_div_three
        (-((6 * (j : ℝ) + 5) * π / 3))).neg.sub
        (tendsto_fejerSineSum_comp_two_pi_div_three
          ((6 * (j : ℝ) + 5) * π / 3)).neg).const_mul (2 * besselJ (2 * r + 1) 1)
      refine (hlim.congr fun n ↦ ?_).trans_eq (by ring)
      dsimp [F]
      rw [hper1 n, hper2 n]
  have htsum_eq : ∑' r : ℕ, G r = fejerSinSinJump := by
    let idx : ℕ → ℕ := fun j ↦ 3 * j + 1
    have hinj : Function.Injective idx := fun _ _ h ↦ by dsimp [idx] at h; omega
    let term : ℕ → ℝ := fun j ↦
      4 * (besselJ (6 * j + 3) 1 * Real.sineIntegral ((2 * j + 1) * π))
    have hG_ext : G = Function.extend idx term 0 := by
      ext r
      by_cases hr : r % 3 = 1
      · have hidx : r = idx (r / 3) := by dsimp [idx]; omega
        rw [hidx, hinj.extend_apply]
        dsimp [G, term, idx]
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (by omega))]
        refine congrArg (4 * ·)
          (congrArg₂ (· * ·) (congrArg (besselJ · 1) ?_) (congrArg Real.sineIntegral ?_))
        · push_cast; ring
        · rw [show (3 * (r / 3) + 1) / 3 = r / 3 by omega]
      · have hnot : r ∉ Set.range idx := by
          rintro ⟨j, rfl⟩; dsimp [idx] at hr; omega
        rw [Function.extend_apply' _ _ _ hnot]
        dsimp [G]
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hr h)
    rw [hG_ext, tsum_extend_zero hinj term, fejerSinSinJump_def, ← tsum_mul_left]
  have hlim := tendsto_tsum_of_dominated_convergence hbound hterm (Eventually.of_forall hnorm)
  rw [htsum_eq] at hlim
  exact hlim.congr fun n ↦ (hsum_eq n).symm

/-- Decimal enclosure $0.14485 < \mathrm{fejerSinSinJump} < 0.14495$ for the exact Gibbs jump
near $x = 2\pi / 3$. -/
theorem fejerSinSinJump_bounds :
    0.14485 < fejerSinSinJump ∧ fejerSinSinJump < 0.14495 := by
  have hsum := summable_besselJ_six_add_three_mul_sineIntegral
  rw [fejerSinSinJump_def, hsum.tsum_eq_zero_add]
  have h0_eq : besselJ (6 * (0 : ℕ) + 3) 1 * Real.sineIntegral ((2 * (0 : ℕ) + 1) * π) =
      besselJ 3 1 * Real.sineIntegral π := by norm_num
  have h0_lo : 0.14491 < 4 * (besselJ 3 1 * Real.sineIntegral π) := by
    nlinarith [besselJ_three_one_tight.1, sineIntegral_pi_bounds.1]
  have h0_hi : 4 * (besselJ 3 1 * Real.sineIntegral π) < 0.14493 := by
    nlinarith [besselJ_three_one_tight.1, besselJ_three_one_tight.2,
      sineIntegral_pi_bounds.1, sineIntegral_pi_bounds.2]
  have hJsum : Summable (fun j : ℕ ↦ besselJ (6 * j + 3) 1) :=
    summable_besselJ_six_add_three
  let tailJ : ℝ := ∑' j : ℕ, besselJ (6 * ((j + 1 : ℕ) : ℝ) + 3) 1
  have hJtail : 2 * tailJ < 1e-7 := by
    have hsplit : ∑' j : ℕ, besselJ (6 * j + 3) 1 = besselJ 3 1 + tailJ := by
      have hs := hJsum.tsum_eq_zero_add
      rwa [show besselJ (6 * (0 : ℕ) + 3) 1 = besselJ 3 1 from
        congrArg (besselJ · 1) (by norm_num)] at hs
    linarith [two_mul_tsum_besselJ_six_add_three_bounds.2, besselJ_three_one_tight.1]
  have htail_sum : Summable (fun j : ℕ ↦
      besselJ (6 * ((j + 1 : ℕ) : ℝ) + 3) 1 *
        Real.sineIntegral ((2 * ((j + 1 : ℕ) : ℝ) + 1) * π)) :=
    hsum.comp_injective Nat.succ_injective
  let tailSum : ℝ := ∑' j : ℕ,
    besselJ (6 * ((j + 1 : ℕ) : ℝ) + 3) 1 *
      Real.sineIntegral ((2 * ((j + 1 : ℕ) : ℝ) + 1) * π)
  have htail_abs : |tailSum| ≤ 4 * tailJ := by
    dsimp [tailSum, tailJ]
    rw [← Real.norm_eq_abs, ← tsum_mul_left]
    refine (norm_tsum_le_tsum_norm htail_sum.norm).trans ?_
    refine htail_sum.norm.tsum_le_tsum (fun j ↦ ?_)
      ((hJsum.comp_injective Nat.succ_injective).mul_left 4)
    have hJ : 0 < besselJ (6 * ((j + 1 : ℕ) : ℝ) + 3) 1 := besselJ_one_pos (by positivity)
    have hsi : |Real.sineIntegral ((2 * ((j + 1 : ℕ) : ℝ) + 1) * π)| ≤ 4 :=
      (Real.abs_sineIntegral_le _).trans (by linarith [pi_lt_d2])
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hJ]
    nlinarith
  have htail_bound : |tailSum| < 2.5e-7 := by linarith
  have htail_bounds := abs_lt.mp htail_bound
  change 0.14485 < 4 * (besselJ (6 * (0 : ℕ) + 3) 1 *
      Real.sineIntegral ((2 * (0 : ℕ) + 1) * π) + tailSum) ∧
    4 * (besselJ (6 * (0 : ℕ) + 3) 1 * Real.sineIntegral ((2 * (0 : ℕ) + 1) * π) + tailSum) <
      0.14495
  rw [h0_eq]
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2012_01423

end
