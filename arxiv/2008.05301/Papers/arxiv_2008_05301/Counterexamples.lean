module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaid Laadjal, Nacer Adjeroud, "Sharp
   estimates for the unique solution of the Hadamard-type two-point fractional boundary value
   problems", arXiv:2008.05301 (v1), https://arxiv.org/abs/2008.05301. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2008_05301.Defs
import PaperLib.Analysis.SpecialFunctions.MittagLeffler
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Formal Counterexamples for Printed Formula Discrepancies in `arXiv:2008.05301v1`

Provides machine-checked disproofs under standard Lean axioms for three printed mathematical
discrepancies in Laadjal and Adjeroud (`arXiv:2008.05301v1`):

1. **Printed Theorem 9** (Eq. (17), `main.tex:403-411`): the printed bound
   `printedHadamardBound σ K` places the exponent $(\sigma + 1) / \sigma$ rather than
   $(\sigma - 1) / \sigma$ on $(\sigma - 1)$ in the denominator. For $\sigma = 3/2$ on $[1, e]$,
   choosing $K \in (0, 6)$ with $E_{3/2, 3/2}(-K) = 0$ yields two distinct solutions $u_1 \equiv 0$
   and $u_2(x) = (\log x)^{1/2} E_{3/2, 3/2}(-K (\log x)^{3/2})$ of the linear Hadamard BVP while
   $b / a = e < \mathrm{printedHadamardBound}(3/2, K)$.
2. **Printed Example 12** (BVP Eq. (20), `main.tex:525-527`): evaluating the printed formula at
   $\sigma = 3/2$, $K = 1$ gives $\exp(\frac{3}{2} (18 \pi)^{1/3})$, strictly exceeding the
   reported value $\exp(\frac{3}{4} (9 \pi)^{1/3})$, which equals `sharpHadamardBound (3 / 2) 1`.
3. **Printed Theorem 3** (BVP Eq. (3), `main.tex:155-166`): the printed formula
   `caputoZeroPointPrinted` for $\varphi(x)$ has $-1$ instead of $-x$ in the numerator, forcing the
   printed profile to be $\le -1 < 1 / K$ for all $x \in [2, 3)$ and every $K > 0$, even when
   $\sigma = 2$, $K = \pi^2$, and $u_2(x) = \sin(\pi (x - 2))$ gives a second solution alongside
   $u_1 \equiv 0$.

## Main declarations

- `Papers.arxiv_2008_05301.sharpHadamardBound_lt_printedHadamardBound`: strict inequality between
  the repaired and printed exponential bounds for $1 < \sigma < 2$ and $K > 0$.
- `Papers.arxiv_2008_05301.disproof_printed_example_12_identity`: refutation of the literal printed
  display identity in Example 12.
- `Papers.arxiv_2008_05301.disproof_printed_theorem_9`: counterexample refuting the literal printed
  Theorem 9 (Eq. (17)).
- `Papers.arxiv_2008_05301.disproof_printed_theorem_3`: counterexample refuting the literal printed
  Theorem 3.
-/

public section

open MeasureTheory PaperLib.MeasureTheory Set Filter
open scoped ContDiff Real Topology ENNReal

namespace Papers.arxiv_2008_05301

/-! ### Private Gamma and Mittag--Leffler Helpers -/

private lemma gamma_add_three {x : ℝ} (hx : 0 < x) :
    Real.Gamma (x + 3) = (x + 2) * (x + 1) * x * Real.Gamma x := by
  have h1 : x + 3 = (x + 2) + 1 := by ring
  have h2 : x + 2 = (x + 1) + 1 := by ring
  rw [h1, Real.Gamma_add_one (by linarith), h2, Real.Gamma_add_one (by linarith),
    Real.Gamma_add_one (by linarith)]
  ring

private lemma gamma_three_halves : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
  have h : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
  rw [h, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

private lemma gamma_seven_halves :
    Real.Gamma (7 / 2 : ℝ) = 15 / 8 * Real.sqrt Real.pi := by
  have h1 : (7 / 2 : ℝ) = 5 / 2 + 1 := by norm_num
  have h2 : (5 / 2 : ℝ) = 3 / 2 + 1 := by norm_num
  rw [h1, Real.Gamma_add_one (by norm_num), h2, Real.Gamma_add_one (by norm_num),
    gamma_three_halves]
  ring

private lemma gamma_nine_halves :
    Real.Gamma (9 / 2 : ℝ) = 105 / 16 * Real.sqrt Real.pi := by
  have h : (9 / 2 : ℝ) = 3 / 2 + 3 := by norm_num
  rw [h, gamma_add_three (by norm_num), gamma_three_halves]
  ring

private lemma gamma_fifteen_halves :
    Real.Gamma (15 / 2 : ℝ) = 135135 / 128 * Real.sqrt Real.pi := by
  have h : (15 / 2 : ℝ) = 9 / 2 + 3 := by norm_num
  rw [h, gamma_add_three (by norm_num), gamma_nine_halves]
  ring

private lemma gamma_twentyone_halves :
    Real.Gamma (21 / 2 : ℝ) = 654729075 / 1024 * Real.sqrt Real.pi := by
  have h : (21 / 2 : ℝ) = 15 / 2 + 3 := by norm_num
  rw [h, gamma_add_three (by norm_num), gamma_fifteen_halves]
  ring

private lemma gamma_two : Real.Gamma (2 : ℝ) = 1 := by
  rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num

private lemma gamma_three : Real.Gamma (3 : ℝ) = 2 := by
  rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num

private lemma gamma_six : Real.Gamma (6 : ℝ) = 120 := by
  rw [show (6 : ℝ) = ((5 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num

private lemma gamma_nine : Real.Gamma (9 : ℝ) = 40320 := by
  rw [show (9 : ℝ) = ((8 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num

private lemma gamma_three_mul_add_three_le (m : ℕ) :
    Real.Gamma (3 * (m : ℝ) + 3) ≤ Real.Gamma (3 * (m : ℝ) + 7 / 2) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_add]
    rw [gamma_three, gamma_seven_halves]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsq : (16 / 15 : ℝ) < Real.sqrt Real.pi := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16 / 15)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    linarith
  | succ m ih =>
    have h1 : 3 * ((m + 1 : ℕ) : ℝ) + 3 = (3 * (m : ℝ) + 3) + 3 := by push_cast; ring
    have h2 : 3 * ((m + 1 : ℕ) : ℝ) + 7 / 2 = (3 * (m : ℝ) + 7 / 2) + 3 := by push_cast; ring
    rw [h1, h2, gamma_add_three (x := 3 * (m : ℝ) + 3) (by positivity),
      gamma_add_three (x := 3 * (m : ℝ) + 7 / 2) (by positivity)]
    have hGpos : 0 < Real.Gamma (3 * (m : ℝ) + 3) := Real.Gamma_pos_of_pos (by positivity)
    have hfac :
        ((3 * (m : ℝ) + 3) + 2) * ((3 * (m : ℝ) + 3) + 1) * (3 * (m : ℝ) + 3) ≤
          ((3 * (m : ℝ) + 7 / 2) + 2) * ((3 * (m : ℝ) + 7 / 2) + 1) * (3 * (m : ℝ) + 7 / 2) := by
      gcongr <;> linarith
    exact mul_le_mul hfac ih hGpos.le (by positivity)

private lemma mittagLeffler_term_pair_nonpos {m : ℕ} (hm : 1 ≤ m) :
    (-6 : ℝ) ^ (2 * m + 1) / Real.Gamma (3 / 2 * ((2 * m + 1 : ℕ) : ℝ) + 3 / 2) +
      (-6 : ℝ) ^ (2 * m + 2) / Real.Gamma (3 / 2 * ((2 * m + 2 : ℕ) : ℝ) + 3 / 2) ≤ 0 := by
  have ha : 3 / 2 * ((2 * m + 1 : ℕ) : ℝ) + 3 / 2 = 3 * (m : ℝ) + 3 := by push_cast; ring
  have hb : 3 / 2 * ((2 * m + 2 : ℕ) : ℝ) + 3 / 2 = (3 * (m : ℝ) + 7 / 2) + 1 := by
    push_cast; ring
  rw [ha, hb, Real.Gamma_add_one (by positivity)]
  have hp1 : (-6 : ℝ) ^ (2 * m + 1) = -(6 : ℝ) ^ (2 * m + 1) := by
    rw [neg_pow, Odd.neg_one_pow ⟨m, rfl⟩]; ring
  have hp2 : (-6 : ℝ) ^ (2 * m + 2) = 6 * (6 : ℝ) ^ (2 * m + 1) := by
    rw [pow_succ, hp1]; ring
  rw [hp1, hp2]
  have hGa : 0 < Real.Gamma (3 * (m : ℝ) + 3) := Real.Gamma_pos_of_pos (by positivity)
  have hGb : 0 < (3 * (m : ℝ) + 7 / 2) * Real.Gamma (3 * (m : ℝ) + 7 / 2) :=
    mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity))
  have hcle : 6 * Real.Gamma (3 * (m : ℝ) + 3) ≤
      (3 * (m : ℝ) + 7 / 2) * Real.Gamma (3 * (m : ℝ) + 7 / 2) := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hle := gamma_three_mul_add_three_le m
    calc 6 * Real.Gamma (3 * (m : ℝ) + 3)
        ≤ (3 * (m : ℝ) + 7 / 2) * Real.Gamma (3 * (m : ℝ) + 3) := by nlinarith
      _ ≤ (3 * (m : ℝ) + 7 / 2) * Real.Gamma (3 * (m : ℝ) + 7 / 2) := by
        exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hdiv :
      6 / ((3 * (m : ℝ) + 7 / 2) * Real.Gamma (3 * (m : ℝ) + 7 / 2)) ≤
        1 / Real.Gamma (3 * (m : ℝ) + 3) := by
    rw [div_le_div_iff₀ hGb hGa]
    linarith
  have hpow : (0 : ℝ) < (6 : ℝ) ^ (2 * m + 1) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hdiv hpow.le
  linarith [show (6 : ℝ) ^ (2 * m + 1) *
      (6 / ((3 * (m : ℝ) + 7 / 2) * Real.Gamma (3 * (m : ℝ) + 7 / 2))) =
      6 * (6 : ℝ) ^ (2 * m + 1) /
        ((3 * (m : ℝ) + 7 / 2) * Real.Gamma (3 * (m : ℝ) + 7 / 2)) by ring,
    show (6 : ℝ) ^ (2 * m + 1) * (1 / Real.Gamma (3 * (m : ℝ) + 3)) =
      (6 : ℝ) ^ (2 * m + 1) / Real.Gamma (3 * (m : ℝ) + 3) by ring,
    show -(6 : ℝ) ^ (2 * m + 1) / Real.Gamma (3 * (m : ℝ) + 3) =
      -((6 : ℝ) ^ (2 * m + 1) / Real.Gamma (3 * (m : ℝ) + 3)) by ring]

private lemma mittagLeffler_three_halves_neg_six_lt_zero :
    Real.mittagLeffler (3 / 2) (3 / 2) (-6) < 0 := by
  let f : ℕ → ℝ := fun k ↦ (-6 : ℝ) ^ k / Real.Gamma (3 / 2 * (k : ℝ) + 3 / 2)
  have hf : HasSum f (Real.mittagLeffler (3 / 2) (3 / 2) (-6)) :=
    Real.hasSum_mittagLeffler (by norm_num) (3 / 2) (-6)
  rw [← hf.tsum_eq, ← hf.summable.sum_add_tsum_nat_add 7]
  have htail_sum : Summable (fun k ↦ f (k + 7)) :=
    hf.summable.comp_injective (add_left_injective 7)
  have heven : Summable (fun m ↦ f (2 * m + 7)) :=
    htail_sum.comp_injective (fun _ _ h ↦ by omega)
  have hodd : Summable (fun m ↦ f (2 * m + 1 + 7)) :=
    htail_sum.comp_injective (fun _ _ h ↦ by omega)
  have htail_le : (∑' k, f (k + 7)) ≤ 0 := by
    rw [← tsum_even_add_odd heven hodd, ← heven.tsum_add hodd]
    apply tsum_nonpos
    intro m
    have h1 : 2 * m + 7 = 2 * (m + 3) + 1 := by omega
    have h2 : 2 * m + 1 + 7 = 2 * (m + 3) + 2 := by omega
    rw [h1, h2]
    exact mittagLeffler_term_pair_nonpos (by omega)
  have hhead_lt : (∑ k ∈ Finset.range 7, f k) < 0 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, f]
    have h0 : 3 / 2 * ((0 : ℕ) : ℝ) + 3 / 2 = 3 / 2 := by norm_num
    have h1 : 3 / 2 * ((1 : ℕ) : ℝ) + 3 / 2 = 3 := by norm_num
    have h2 : 3 / 2 * ((2 : ℕ) : ℝ) + 3 / 2 = 9 / 2 := by norm_num
    have h3 : 3 / 2 * ((3 : ℕ) : ℝ) + 3 / 2 = 6 := by norm_num
    have h4 : 3 / 2 * ((4 : ℕ) : ℝ) + 3 / 2 = 15 / 2 := by norm_num
    have h5 : 3 / 2 * ((5 : ℕ) : ℝ) + 3 / 2 = 9 := by norm_num
    have h6 : 3 / 2 * ((6 : ℕ) : ℝ) + 3 / 2 = 21 / 2 := by norm_num
    rw [h0, h1, h2, h3, h4, h5, h6, gamma_three_halves, gamma_three, gamma_nine_halves,
      gamma_six, gamma_fifteen_halves, gamma_nine, gamma_twentyone_halves]
    have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hsimp :
        (-6 : ℝ) ^ 0 / (Real.sqrt Real.pi / 2) + (-6 : ℝ) ^ 1 / 2 +
          (-6 : ℝ) ^ 2 / (105 / 16 * Real.sqrt Real.pi) + (-6 : ℝ) ^ 3 / 120 +
          (-6 : ℝ) ^ 4 / (135135 / 128 * Real.sqrt Real.pi) + (-6 : ℝ) ^ 5 / 40320 +
          (-6 : ℝ) ^ 6 / (654729075 / 1024 * Real.sqrt Real.pi) =
        (71019974 / 8083075 - 699 / 140 * Real.sqrt Real.pi) / Real.sqrt Real.pi := by
      field_simp [hsqrt_pos.ne']
      ring
    rw [hsimp]
    apply div_neg_of_neg_of_pos _ hsqrt_pos
    have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hsq : (71019974 / 8083075 : ℝ) < 699 / 140 * Real.sqrt Real.pi := by
      have hsq' : ((71019974 / 8083075 : ℝ) / (699 / 140)) ^ 2 < Real.pi := by
        calc ((71019974 / 8083075 : ℝ) / (699 / 140)) ^ 2 < 3.14 := by norm_num
          _ < Real.pi := hpi
      have hlt : (71019974 / 8083075 : ℝ) / (699 / 140) < Real.sqrt Real.pi := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (71019974 / 8083075) / (699 / 140))]
        exact Real.sqrt_lt_sqrt (by positivity) hsq'
      linarith
    linarith
  linarith

private lemma exists_root_mittagLeffler_three_halves :
    ∃ K ∈ Ioo (0 : ℝ) 6, Real.mittagLeffler (3 / 2) (3 / 2) (-K) = 0 := by
  let g : ℝ → ℝ := fun t ↦ Real.mittagLeffler (3 / 2) (3 / 2) (-t)
  have hcont : ContinuousOn g (Icc 0 6) :=
    ((Real.contDiff_mittagLeffler (by norm_num) (3 / 2)).continuous.comp
      continuous_neg).continuousOn
  have hg0 : 0 < g 0 := by
    simp only [g, neg_zero, Real.mittagLeffler_zero]
    exact inv_pos.mpr (Real.Gamma_pos_of_pos (by norm_num))
  have hg6 : g 6 < 0 := mittagLeffler_three_halves_neg_six_lt_zero
  have h0_mem : (0 : ℝ) ∈ Icc (g 6) (g 0) := ⟨hg6.le, hg0.le⟩
  obtain ⟨K, hK_icc, hK_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 6) hcont h0_mem
  refine ⟨K, ⟨?_, ?_⟩, hK_eq⟩
  · refine lt_of_le_of_ne hK_icc.1 ?_
    rintro rfl
    linarith
  · refine lt_of_le_of_ne hK_icc.2 ?_
    rintro rfl
    linarith

/-! ### Printed vs. Sharp Exponential Bounds and Example 12 Disproof -/

/-- For $1 < \sigma < 2$ and $K > 0$, the repaired exponential bound `sharpHadamardBound σ K`
is strictly smaller than the literal printed bound `printedHadamardBound σ K` from Eq. (17)
(`main.tex:406-408`). -/
theorem sharpHadamardBound_lt_printedHadamardBound {σ K : ℝ}
    (hσ1 : 1 < σ) (hσ2 : σ < 2) (hK : 0 < K) :
    sharpHadamardBound σ K < printedHadamardBound σ K := by
  rw [sharpHadamardBound_def, printedHadamardBound_def, Real.exp_lt_exp]
  have hσ_pos : 0 < σ := by linarith
  have hσm_pos : 0 < σ - 1 := by linarith
  have hσm_lt1 : σ - 1 < 1 := by linarith
  have hnum_pos : 0 < σ ^ ((σ + 1) / σ) * (Real.Gamma σ) ^ (1 / σ) :=
    mul_pos (Real.rpow_pos_of_pos hσ_pos _)
      (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos hσ_pos) _)
  have hpow_lt : (σ - 1) ^ ((σ + 1) / σ) < (σ - 1) ^ ((σ - 1) / σ) :=
    Real.rpow_lt_rpow_of_exponent_gt hσm_pos hσm_lt1 (by gcongr; linarith)
  have hden_lt :
      (σ - 1) ^ ((σ + 1) / σ) * K ^ (1 / σ) < (σ - 1) ^ ((σ - 1) / σ) * K ^ (1 / σ) :=
    mul_lt_mul_of_pos_right hpow_lt (Real.rpow_pos_of_pos hK _)
  have hden_pos : 0 < (σ - 1) ^ ((σ + 1) / σ) * K ^ (1 / σ) :=
    mul_pos (Real.rpow_pos_of_pos hσm_pos _) (Real.rpow_pos_of_pos hK _)
  exact div_lt_div_of_pos_left hnum_pos hden_pos hden_lt

private lemma sharpHadamardBound_three_halves_one :
    sharpHadamardBound (3 / 2) 1 = Real.exp (3 / 4 * (9 * Real.pi) ^ ((1 : ℝ) / 3)) := by
  rw [sharpHadamardBound_def]
  congr 1
  have hlhs_nn :
      0 ≤ (3 / 2 : ℝ) ^ (((3 / 2 : ℝ) + 1) / (3 / 2)) *
        (Real.Gamma (3 / 2)) ^ (1 / (3 / 2 : ℝ)) /
        (((3 / 2 : ℝ) - 1) ^ (((3 / 2 : ℝ) - 1) / (3 / 2)) *
          (1 : ℝ) ^ (1 / (3 / 2 : ℝ))) := by
    have hG : 0 < Real.Gamma (3 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  have hrhs_nn : 0 ≤ 3 / 4 * (9 * Real.pi) ^ ((1 : ℝ) / 3) := by positivity
  refine (pow_left_inj₀ hlhs_nn hrhs_nn (by norm_num : 6 ≠ 0)).mp ?_
  have h1 : (((3 / 2 : ℝ) + 1) / (3 / 2)) = 5 / 3 := by norm_num
  have h2 : (1 / (3 / 2 : ℝ)) = 2 / 3 := by norm_num
  have h3 : ((3 / 2 : ℝ) - 1) = 1 / 2 := by norm_num
  have h4 : (((3 / 2 : ℝ) - 1) / (3 / 2)) = 1 / 3 := by norm_num
  rw [h1, h2, h4, h3, Real.one_rpow, mul_one, gamma_three_halves]
  have hsqrt_nn : 0 ≤ Real.sqrt Real.pi / 2 := by positivity
  rw [div_pow, mul_pow, mul_pow]
  rw [← Real.rpow_natCast ((3 / 2 : ℝ) ^ (5 / 3 : ℝ)) 6,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2),
    ← Real.rpow_natCast ((Real.sqrt Real.pi / 2) ^ (2 / 3 : ℝ)) 6,
    ← Real.rpow_mul hsqrt_nn,
    ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (1 / 3 : ℝ)) 6,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← Real.rpow_natCast ((9 * Real.pi) ^ (1 / 3 : ℝ)) 6,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 9 * Real.pi)]
  norm_num
  have hsq : (Real.sqrt Real.pi / 2) ^ 4 = Real.pi ^ 2 / 16 := by
    rw [div_pow, show (Real.sqrt Real.pi) ^ 4 = ((Real.sqrt Real.pi) ^ 2) ^ 2 by ring,
      Real.sq_sqrt Real.pi_pos.le]
    ring
  rw [hsq]
  ring

/-- Refutation of the literal printed display identity in Example 12 (`main.tex:525-527`):
evaluating `printedHadamardBound (3 / 2) 1` does not equal
$\exp(\frac{3}{4} (9 \pi)^{1/3})$. -/
theorem disproof_printed_example_12_identity :
    printedHadamardBound (3 / 2) 1 ≠ Real.exp (3 / 4 * (9 * Real.pi) ^ ((1 : ℝ) / 3)) := by
  rw [← sharpHadamardBound_three_halves_one]
  exact ne_of_gt (sharpHadamardBound_lt_printedHadamardBound (by norm_num) (by norm_num)
    (by norm_num))

/-! ### Eigenfunction Construction and Disproof of Printed Theorem 9 -/

private lemma exp_one_lt_printedHadamardBound {K : ℝ} (hK0 : 0 < K) (hK6 : K < 6) :
    Real.exp 1 / 1 < printedHadamardBound (3 / 2) K := by
  rw [div_one, printedHadamardBound_def, Real.exp_lt_exp]
  have h1 : (((3 / 2 : ℝ) + 1) / (3 / 2)) = 5 / 3 := by norm_num
  have h2 : (1 / (3 / 2 : ℝ)) = 2 / 3 := by norm_num
  have h3 : ((3 / 2 : ℝ) - 1) = 1 / 2 := by norm_num
  rw [h1, h2, h3, gamma_three_halves]
  set E : ℝ := (3 / 2 : ℝ) ^ (5 / 3 : ℝ) * (Real.sqrt Real.pi / 2) ^ (2 / 3 : ℝ) /
    ((1 / 2 : ℝ) ^ (5 / 3 : ℝ) * K ^ (2 / 3 : ℝ))
  have hE_nn : 0 ≤ E := by positivity
  suffices h6 : (1 : ℝ) ^ 6 < E ^ 6 by
    by_contra hle
    push Not at hle
    have hpow : E ^ 6 ≤ (1 : ℝ) ^ 6 := pow_le_pow_left₀ hE_nn hle 6
    linarith
  have hsqrt_nn : 0 ≤ Real.sqrt Real.pi / 2 := by positivity
  have hE6 : E ^ 6 = 3 ^ 10 * Real.pi ^ 2 / (16 * K ^ 4) := by
    simp only [E]
    rw [div_pow, mul_pow, mul_pow]
    rw [← Real.rpow_natCast ((3 / 2 : ℝ) ^ (5 / 3 : ℝ)) 6,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2),
      ← Real.rpow_natCast ((Real.sqrt Real.pi / 2) ^ (2 / 3 : ℝ)) 6,
      ← Real.rpow_mul hsqrt_nn,
      ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (5 / 3 : ℝ)) 6,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Real.rpow_natCast (K ^ (2 / 3 : ℝ)) 6,
      ← Real.rpow_mul hK0.le]
    norm_num
    have hsq : (Real.sqrt Real.pi / 2) ^ 4 = Real.pi ^ 2 / 16 := by
      rw [div_pow, show (Real.sqrt Real.pi) ^ 4 = ((Real.sqrt Real.pi) ^ 2) ^ 2 by ring,
        Real.sq_sqrt Real.pi_pos.le]
      ring
    rw [hsq]
    ring
  rw [hE6, one_pow, lt_div_iff₀ (by positivity)]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hK4 : K ^ 4 < 6 ^ 4 := pow_lt_pow_left₀ hK6 hK0.le (by norm_num)
  nlinarith

private noncomputable def mlEigenfun (K t : ℝ) : ℝ :=
  t ^ (1 / 2 : ℝ) * Real.mittagLeffler (3 / 2) (3 / 2) (-K * t ^ (3 / 2 : ℝ))

private lemma continuous_mlEigenfun (K : ℝ) : Continuous (mlEigenfun K) := by
  have h1 : Continuous (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) :=
    continuous_id.rpow_const (fun _ ↦ Or.inr (by norm_num))
  have h2 : Continuous (fun t : ℝ ↦ t ^ (3 / 2 : ℝ)) :=
    continuous_id.rpow_const (fun _ ↦ Or.inr (by norm_num))
  have h3 : Continuous (Real.mittagLeffler (3 / 2) (3 / 2)) :=
    (Real.contDiff_mittagLeffler (by norm_num) (3 / 2)).continuous
  exact h1.mul (h3.comp (continuous_const.mul h2))

private lemma mlEigenfun_eq_tsum (K : ℝ) {s : ℝ} (hs : 0 < s) :
    mlEigenfun K s =
      ∑' k : ℕ, (-K) ^ k / Real.Gamma (3 / 2 * (k : ℝ) + 3 / 2) *
        s ^ (3 / 2 * (k : ℝ) + 1 / 2) := by
  rw [mlEigenfun, ← (Real.hasSum_mittagLeffler (by norm_num) (3 / 2)
    (-K * s ^ (3 / 2 : ℝ))).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [mul_pow, ← Real.rpow_natCast (s ^ (3 / 2 : ℝ)) k, ← Real.rpow_mul hs.le]
  have hrpow : s ^ (1 / 2 : ℝ) * s ^ (3 / 2 * (k : ℝ)) = s ^ (3 / 2 * (k : ℝ) + 1 / 2) := by
    rw [← Real.rpow_add hs]; ring_nf
  calc s ^ (1 / 2 : ℝ) * ((-K) ^ k * s ^ (3 / 2 * (k : ℝ)) /
          Real.Gamma (3 / 2 * (k : ℝ) + 3 / 2))
      = (-K) ^ k / Real.Gamma (3 / 2 * (k : ℝ) + 3 / 2) *
          (s ^ (1 / 2 : ℝ) * s ^ (3 / 2 * (k : ℝ))) := by ring
    _ = (-K) ^ k / Real.Gamma (3 / 2 * (k : ℝ) + 3 / 2) *
          s ^ (3 / 2 * (k : ℝ) + 1 / 2) := by rw [hrpow]

private lemma riemannLiouvilleIntegral_mlEigenfun {K α t : ℝ}
    (hK : 0 < K) (hα : 0 < α) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    riemannLiouvilleIntegral α 0 (mlEigenfun K) t =
      ∑' k : ℕ, (-K) ^ k / Real.Gamma (3 / 2 * (k : ℝ) + 3 / 2 + α) *
        t ^ (3 / 2 * (k : ℝ) + 1 / 2 + α) := by
  rw [riemannLiouvilleIntegral_def]
  let term : ℕ → ℝ → ℝ := fun k s ↦
    ((t - s) ^ (α - 1) / Real.Gamma α) *
      ((-K) ^ k / Real.Gamma (3 / 2 * (k : ℝ) + 3 / 2) * s ^ (3 / 2 * (k : ℝ) + 1 / 2))
  have hcongr :
      ∫ s in Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) • mlEigenfun K s =
        ∫ s in Ioo 0 t, ∑' k : ℕ, term k s := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    simp only [smul_eq_mul, term]
    rw [mlEigenfun_eq_tsum K hs.1, ← tsum_mul_left]
  rw [hcongr]
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable (term k) (volume.restrict (Ioo 0 t)) := by
    intro k
    have hcont : ContinuousOn (term k) (Ioo 0 t) := by
      refine ContinuousOn.mul ?_ ?_
      · refine ContinuousOn.div ?_ continuousOn_const (fun _ _ ↦ (Real.Gamma_pos_of_pos hα).ne')
        exact (continuousOn_const.sub continuousOn_id).rpow_const
          (fun s hs ↦ Or.inl (sub_ne_zero.mpr hs.2.ne'))
      · refine continuousOn_const.mul ?_
        exact continuousOn_id.rpow_const (fun _ _ ↦ Or.inr (by positivity))
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  have hdom : (∑' k : ℕ, ∫⁻ s in Ioo 0 t, ‖term k s‖ₑ) ≠ ⊤ := by
    have hker_int :
        IntegrableOn (fun s : ℝ ↦ (t - s) ^ (α - 1) / Real.Gamma α) (Ioo 0 t) := by
      have hrl := riemannLiouvilleIntegrable_sub_rpow hα (by norm_num : (-1 : ℝ) < 0) 0 t
      rw [riemannLiouvilleIntegrable_iff] at hrl
      refine hrl.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
      simp [Real.rpow_zero]
    have hker_fin :
        (∫⁻ s in Ioo 0 t, ‖(t - s) ^ (α - 1) / Real.Gamma α‖ₑ) ≠ ⊤ :=
      hker_int.2.ne
    have hcoeff_sum :
        Summable (fun k : ℕ ↦ K ^ k / Real.Gamma (3 / 2 * (k : ℝ) + 3 / 2)) :=
      (Real.hasSum_mittagLeffler (by norm_num) (3 / 2) K).summable
    have hcoeff_fin :
        (∑' k : ℕ, ENNReal.ofReal (K ^ k / Real.Gamma (3 / 2 * (k : ℝ) + 3 / 2))) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by
        exact div_nonneg (pow_nonneg hK.le _) (Real.Gamma_pos_of_pos (by positivity)).le)
        hcoeff_sum]
      exact ENNReal.ofReal_ne_top
    have hbound : ∀ k : ℕ,
        ∫⁻ s in Ioo 0 t, ‖term k s‖ₑ ≤
          ENNReal.ofReal (K ^ k / Real.Gamma (3 / 2 * (k : ℝ) + 3 / 2)) *
            ∫⁻ s in Ioo 0 t, ‖(t - s) ^ (α - 1) / Real.Gamma α‖ₑ := by
      intro k
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall fun s hs ↦ ?_)
      have hGpos : 0 < Real.Gamma (3 / 2 * (k : ℝ) + 3 / 2) :=
        Real.Gamma_pos_of_pos (by positivity)
      have hs1 : s ^ (3 / 2 * (k : ℝ) + 1 / 2) ≤ 1 :=
        Real.rpow_le_one hs.1.le (le_trans hs.2.le ht1) (by positivity)
      have hnorm :
          ‖term k s‖ ≤
            K ^ k / Real.Gamma (3 / 2 * (k : ℝ) + 3 / 2) *
              ‖(t - s) ^ (α - 1) / Real.Gamma α‖ := by
        simp only [term, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg,
          abs_of_pos hK, abs_of_pos hGpos,
          abs_of_nonneg (Real.rpow_nonneg hs.1.le _)]
        have hle :
            K ^ k / Real.Gamma (3 / 2 * (k : ℝ) + 3 / 2) * s ^ (3 / 2 * (k : ℝ) + 1 / 2) ≤
              K ^ k / Real.Gamma (3 / 2 * (k : ℝ) + 3 / 2) :=
          mul_le_of_le_one_right (div_nonneg (pow_nonneg hK.le _) hGpos.le) hs1
        calc |(t - s) ^ (α - 1)| / |Real.Gamma α| *
              (K ^ k / Real.Gamma (3 / 2 * (k : ℝ) + 3 / 2) * s ^ (3 / 2 * (k : ℝ) + 1 / 2))
            ≤ |(t - s) ^ (α - 1)| / |Real.Gamma α| *
                (K ^ k / Real.Gamma (3 / 2 * (k : ℝ) + 3 / 2)) :=
              mul_le_mul_of_nonneg_left hle (by positivity)
          _ = K ^ k / Real.Gamma (3 / 2 * (k : ℝ) + 3 / 2) *
                (|(t - s) ^ (α - 1)| / |Real.Gamma α|) := by ring
      calc ‖term k s‖ₑ
          = ENNReal.ofReal ‖term k s‖ := (ofReal_norm _).symm
        _ ≤ ENNReal.ofReal (K ^ k / Real.Gamma (3 / 2 * (k : ℝ) + 3 / 2) *
              ‖(t - s) ^ (α - 1) / Real.Gamma α‖) := ENNReal.ofReal_le_ofReal hnorm
        _ = ENNReal.ofReal (K ^ k / Real.Gamma (3 / 2 * (k : ℝ) + 3 / 2)) *
              ‖(t - s) ^ (α - 1) / Real.Gamma α‖ₑ := by
            rw [ENNReal.ofReal_mul (div_nonneg (pow_nonneg hK.le _) hGpos.le), ofReal_norm]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hcoeff_fin hker_fin) ?_
    rw [← ENNReal.tsum_mul_right]
    exact tsum_le_tsum hbound
  rw [integral_tsum hmeas hdom]
  refine tsum_congr fun k ↦ ?_
  have hterm_eq :
      ∫ s in Ioo 0 t, term k s =
        ((-K) ^ k / Real.Gamma (3 / 2 * (k : ℝ) + 3 / 2)) *
          riemannLiouvilleIntegral α 0 (fun s : ℝ ↦ (s - 0) ^ (3 / 2 * (k : ℝ) + 1 / 2)) t := by
    rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    simp only [term, smul_eq_mul, sub_zero]
    ring
  rw [hterm_eq, riemannLiouvilleIntegral_sub_rpow hα (by linarith) ht0, sub_zero]
  have hGne : Real.Gamma (3 / 2 * (k : ℝ) + 3 / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have harg1 : 3 / 2 * (k : ℝ) + 1 / 2 + 1 = 3 / 2 * (k : ℝ) + 3 / 2 := by ring
  have harg2 : α + (3 / 2 * (k : ℝ) + 1 / 2) + 1 = 3 / 2 * (k : ℝ) + 3 / 2 + α := by ring
  have harg3 : α + (3 / 2 * (k : ℝ) + 1 / 2) = 3 / 2 * (k : ℝ) + 1 / 2 + α := by ring
  rw [harg1, harg2, harg3]
  field_simp [hGne]

private lemma riemannLiouvilleIntegral_half_mlEigenfun {K t : ℝ}
    (hK : 0 < K) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    riemannLiouvilleIntegral (1 / 2) 0 (mlEigenfun K) t =
      t - K * riemannLiouvilleIntegral 2 0 (mlEigenfun K) t := by
  rw [riemannLiouvilleIntegral_mlEigenfun hK (by norm_num) ht0 ht1,
    riemannLiouvilleIntegral_mlEigenfun hK (by norm_num) ht0 ht1]
  have hsum :
      Summable (fun k : ℕ ↦ (-K) ^ k / Real.Gamma (3 / 2 * (k : ℝ) + 3 / 2 + 1 / 2) *
        t ^ (3 / 2 * (k : ℝ) + 1 / 2 + 1 / 2)) := by
    have hml := (Real.hasSum_mittagLeffler (by norm_num : (0 : ℝ) < 3 / 2) 2
      (-K * t ^ (3 / 2 : ℝ))).summable.mul_left t
    refine hml.congr fun k ↦ ?_
    rw [mul_pow, ← Real.rpow_natCast (t ^ (3 / 2 : ℝ)) k, ← Real.rpow_mul ht0.le]
    have harg1 : 3 / 2 * (k : ℝ) + 2 = 3 / 2 * (k : ℝ) + 3 / 2 + 1 / 2 := by ring
    have harg2 : t * t ^ (3 / 2 * (k : ℝ)) = t ^ (3 / 2 * (k : ℝ) + 1 / 2 + 1 / 2) := by
      calc t * t ^ (3 / 2 * (k : ℝ))
          = t ^ (1 : ℝ) * t ^ (3 / 2 * (k : ℝ)) := by rw [Real.rpow_one]
        _ = t ^ (1 + 3 / 2 * (k : ℝ)) := (Real.rpow_add ht0 _ _).symm
        _ = t ^ (3 / 2 * (k : ℝ) + 1 / 2 + 1 / 2) := by congr 1; ring
    rw [harg1]
    calc t * ((-K) ^ k * t ^ (3 / 2 * (k : ℝ)) /
            Real.Gamma (3 / 2 * (k : ℝ) + 3 / 2 + 1 / 2))
        = (-K) ^ k / Real.Gamma (3 / 2 * (k : ℝ) + 3 / 2 + 1 / 2) *
            (t * t ^ (3 / 2 * (k : ℝ))) := by ring
      _ = (-K) ^ k / Real.Gamma (3 / 2 * (k : ℝ) + 3 / 2 + 1 / 2) *
            t ^ (3 / 2 * (k : ℝ) + 1 / 2 + 1 / 2) := by rw [harg2]
  rw [hsum.tsum_eq_zero_add]
  have h0 :
      (-K) ^ 0 / Real.Gamma (3 / 2 * ((0 : ℕ) : ℝ) + 3 / 2 + 1 / 2) *
        t ^ (3 / 2 * ((0 : ℕ) : ℝ) + 1 / 2 + 1 / 2) = t := by
    norm_num [gamma_two]
  rw [h0, sub_eq_add_neg, ← tsum_mul_left, ← tsum_neg]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have ha : 3 / 2 * ((k + 1 : ℕ) : ℝ) + 3 / 2 + 1 / 2 = 3 / 2 * (k : ℝ) + 3 / 2 + 2 := by
    push_cast; ring
  have hb : 3 / 2 * ((k + 1 : ℕ) : ℝ) + 1 / 2 + 1 / 2 = 3 / 2 * (k : ℝ) + 1 / 2 + 2 := by
    push_cast; ring
  rw [ha, hb, pow_succ]
  ring

private lemma isHadamardBVP_mlEigenfun {K : ℝ} (hK : 0 < K)
    (hroot : Real.mittagLeffler (3 / 2) (3 / 2) (-K) = 0) :
    IsHadamardBVP (3 / 2) 1 (Real.exp 1) 0 (fun _ v ↦ K * v)
      (fun x ↦ mlEigenfun K (Real.log x)) := by
  rw [isHadamardBVP_iff]
  have hlog_cont : ContinuousOn Real.log (Icc 1 (Real.exp 1)) :=
    Real.continuousOn_log.mono (fun x hx ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1))
  have hv_cont : ContinuousOn (mlEigenfun K) (Icc 0 1) :=
    (continuous_mlEigenfun K).continuousOn
  have hcd_rl2 : ContDiffOn ℝ 2 (riemannLiouvilleIntegral (2 : ℝ) 0 (mlEigenfun K)) (Ioo 0 1) :=
    contDiffOn_riemannLiouvilleIntegral_nat (n := 2) (by norm_num) hv_cont
  have hcd_rlhalf :
      ContDiffOn ℝ 2 (riemannLiouvilleIntegral (1 / 2) 0 (mlEigenfun K)) (Ioo 0 1) := by
    have hcd_rhs :
        ContDiffOn ℝ 2 (fun t : ℝ ↦ t - K * riemannLiouvilleIntegral 2 0 (mlEigenfun K) t)
          (Ioo 0 1) :=
      contDiffOn_id.sub (contDiffOn_const.mul hcd_rl2)
    exact hcd_rhs.congr fun t ht ↦ riemannLiouvilleIntegral_half_mlEigenfun hK ht.1 ht.2.le
  have hlog_maps : MapsTo Real.log (Ioo 1 (Real.exp 1)) (Ioo 0 1) := by
    intro x hx
    exact ⟨Real.log_pos hx.1, by
      rw [← Real.log_exp 1]; exact Real.log_lt_log (by linarith [hx.1]) hx.2⟩
  have hlog_cd : ContDiffOn ℝ 2 Real.log (Ioo 1 (Real.exp 1)) := by
    intro x hx
    exact (Real.contDiffAt_log.mpr (by linarith [hx.1])).contDiffWithinAt
  have hcomp_eq : (fun x ↦ mlEigenfun K (Real.log x)) ∘ Real.exp = mlEigenfun K := by
    ext t
    simp [Real.log_exp]
  refine ⟨(continuous_mlEigenfun K).comp_continuousOn hlog_cont, ?_, ?_, ?_, ?_⟩
  · have hcomp_cd :
        ContDiffOn ℝ 2 (fun x ↦ riemannLiouvilleIntegral (1 / 2) 0 (mlEigenfun K) (Real.log x))
          (Ioo 1 (Real.exp 1)) :=
      hcd_rlhalf.comp hlog_cd hlog_maps
    refine hcomp_cd.congr fun x hx ↦ ?_
    have hne : (2 : ℝ) - 3 / 2 ≠ 0 := by norm_num
    rw [hadamardIntegralUnital_of_ne_zero hne,
      hadamardIntegral_eq_riemannLiouvilleIntegral _ zero_lt_one hx.1.le,
      Real.log_one, hcomp_eq, show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num]
  · simp [mlEigenfun, Real.log_one]
  · simp [mlEigenfun, Real.log_exp, hroot]
  · intro x hx
    have hceil : Nat.ceil (3 / 2 : ℝ) = 2 := by
      rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
    rw [hadamardDeriv_eq_riemannLiouvilleDerivOrder (by norm_num)
      (by rw [hceil]; norm_num) zero_lt_one hx.1,
      hceil, Real.log_one, hcomp_eq, riemannLiouvilleDerivOrder_def]
    have ht : Real.log x ∈ Ioo 0 1 := hlog_maps hx
    have hev :
        riemannLiouvilleIntegral ((2 : ℕ) - 3 / 2 : ℝ) 0 (mlEigenfun K) =ᶠ[𝓝 (Real.log x)]
          fun t ↦ t - K * riemannLiouvilleIntegral 2 0 (mlEigenfun K) t := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with t ht'
      rw [show ((2 : ℕ) : ℝ) - 3 / 2 = 1 / 2 by norm_num]
      exact riemannLiouvilleIntegral_half_mlEigenfun hK ht'.1 ht'.2.le
    rw [hev.iteratedDeriv_eq 2]
    have hcd_at :
        ContDiffAt ℝ 2 (riemannLiouvilleIntegral 2 0 (mlEigenfun K)) (Real.log x) :=
      hcd_rl2.contDiffAt (isOpen_Ioo.mem_nhds ht)
    have hid_sub :
        iteratedDeriv 2 (fun t ↦ t - K * riemannLiouvilleIntegral 2 0 (mlEigenfun K) t)
          (Real.log x) =
        iteratedDeriv 2 (fun t : ℝ ↦ t) (Real.log x) -
          iteratedDeriv 2 (fun t ↦ K * riemannLiouvilleIntegral 2 0 (mlEigenfun K) t)
            (Real.log x) := by
      exact iteratedDeriv_sub contDiffAt_id (contDiffAt_const.mul hcd_at)
    rw [hid_sub, show (fun t ↦ K * riemannLiouvilleIntegral 2 0 (mlEigenfun K) t) =
      K • riemannLiouvilleIntegral 2 0 (mlEigenfun K) by rfl,
      iteratedDeriv_const_smul_field]
    have hid_id : iteratedDeriv 2 (fun t : ℝ ↦ t) (Real.log x) = 0 := by
      simp [iteratedDeriv_succ, iteratedDeriv_zero]
    have hrl2 :
        iteratedDeriv 2 (riemannLiouvilleIntegral 2 0 (mlEigenfun K)) (Real.log x) =
          mlEigenfun K (Real.log x) := by
      simpa using iteratedDeriv_riemannLiouvilleIntegral_nat (n := 2) (by norm_num) hv_cont ht
    rw [hid_id, zero_sub, smul_eq_mul, hrl2]

private lemma exists_mlEigenfun_ne_zero (K : ℝ) :
    ∃ x ∈ Icc (1 : ℝ) (Real.exp 1), (0 : ℝ → ℝ) x ≠ mlEigenfun K (Real.log x) := by
  let g : ℝ → ℝ := fun t ↦ Real.mittagLeffler (3 / 2) (3 / 2) (-K * t ^ (3 / 2 : ℝ))
  have hg_cont : Continuous g :=
    (Real.contDiff_mittagLeffler (by norm_num) (3 / 2)).continuous.comp
      (continuous_const.mul (continuous_id.rpow_const (fun _ ↦ Or.inr (by norm_num))))
  have hg0 : 0 < g 0 := by
    simp only [g, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), mul_zero,
      Real.mittagLeffler_zero]
    exact inv_pos.mpr (Real.Gamma_pos_of_pos (by norm_num))
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < g t := hg_cont.continuousAt.eventually (Ioi_mem_nhds hg0)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  let t : ℝ := min (1 / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδ_pos)
  have ht_le1 : t ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hgt_pos : 0 < g t := by
    apply hδ
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
  refine ⟨Real.exp t, ⟨Real.one_le_exp ht_pos.le, Real.exp_le_exp.mpr ht_le1⟩, ?_⟩
  simp only [Pi.zero_apply, mlEigenfun, Real.log_exp]
  exact ne_of_lt (mul_pos (Real.rpow_pos_of_pos ht_pos _) hgt_pos)

/-- Counterexample refuting the literal printed statement of Theorem 9 (Eq. (17),
`main.tex:403-411`): with $\sigma = 3/2$, $[a, b] = [1, e]$, $B = 0$,
and $\mathcal{F}(x, v) = K v$ where $K \in (0, 6)$ satisfies $E_{3/2, 3/2}(-K) = 0$, every
hypothesis of printed Theorem 9 holds (including
$b / a < \mathrm{printedHadamardBound}(\sigma, K)$), yet the BVP admits two distinct solutions
$u_1 \equiv 0$ and $u_2(x) = (\log x)^{1/2} E_{3/2, 3/2}(-K (\log x)^{3/2})$. -/
theorem disproof_printed_theorem_9 :
    ∃ (σ a b B K : ℝ) (F : ℝ → ℝ → ℝ) (u₁ u₂ : ℝ → ℝ),
      1 < σ ∧ σ ≤ 2 ∧ 0 < a ∧ a < b ∧
      ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ) ∧
      SatisfiesH1 a b K F ∧
      b / a < printedHadamardBound σ K ∧
      IsHadamardBVP σ a b B F u₁ ∧
      IsHadamardBVP σ a b B F u₂ ∧
      ∃ x ∈ Icc a b, u₁ x ≠ u₂ x := by
  obtain ⟨K, ⟨hK0, hK6⟩, hroot⟩ := exists_root_mittagLeffler_three_halves
  refine ⟨3 / 2, 1, Real.exp 1, 0, K, fun _ v ↦ K * v, 0,
    fun x ↦ mlEigenfun K (Real.log x), by norm_num, by norm_num, zero_lt_one,
    Real.one_lt_exp_iff.mpr zero_lt_one, ?_, ?_,
    exp_one_lt_printedHadamardBound hK0 hK6, ?_,
    isHadamardBVP_mlEigenfun hK0 hroot, exists_mlEigenfun_ne_zero K⟩
  · exact (continuous_const.mul continuous_snd).continuousOn
  · rw [satisfiesH1_iff]
    refine ⟨hK0, fun _ _ y₁ y₂ ↦ ?_⟩
    rw [← mul_sub, abs_mul, abs_of_pos hK0]
  · rw [isHadamardBVP_iff]
    refine ⟨continuousOn_const, ?_, rfl, rfl, fun x _ ↦ ?_⟩
    · have hzero : hadamardIntegralUnital (2 - 3 / 2) 1 (0 : ℝ → ℝ) = fun _ ↦ 0 := by
        ext x
        rw [hadamardIntegralUnital_of_ne_zero (by norm_num), hadamardIntegral_zero]
      rw [hzero]
      exact contDiffOn_const
    · simp [hadamardDeriv_zero_fun]

/-! ### Disproof of Printed Theorem 3 -/

private lemma ferreiraCaputoProfile_printed_le_neg_one {x : ℝ} (hx : x ∈ Ico (2 : ℝ) 3) :
    ferreiraCaputoProfile (caputoZeroPointPrinted 2 2 3) 2 2 3 x ≤ -1 := by
  rw [ferreiraCaputoProfile_def, caputoZeroPointPrinted_def]
  have hsub : (3 : ℝ) - 2 = 1 := by norm_num
  have h1 : (1 : ℝ) / (2 - 1) = 1 := by norm_num
  have h2 : (2 : ℝ) + 1 = 3 := by norm_num
  have h3 : (2 : ℝ) - 1 = 1 := by norm_num
  have hx3 : x - 3 < 0 := by linarith [hx.2]
  have hx3_ne : x - 3 ≠ 0 := hx3.ne
  rw [hsub, h1, h2, h3, div_one, Real.rpow_one, Real.rpow_one, gamma_three,
    Real.rpow_two, Real.rpow_two, Real.rpow_two]
  have hphi : ((x - 2) * 3 - 1) / ((x - 2) - 1) = (3 * x - 7) / (x - 3) := by
    congr 1 <;> ring
  rw [hphi]
  have hid :
      1 / 2 * (-2 * (x - (3 * x - 7) / (x - 3)) ^ 2 +
        2 * ((x - 2) * (3 - (3 * x - 7) / (x - 3)) ^ 2 / 1) +
        (x - 2) ^ 2 - (x - 2) * 1) + 1 =
      -(x - 7) * (x - 2) * (x - 1) / (2 * (x - 3)) := by
    field_simp [hx3_ne]
    ring
  have hnum_nn : 0 ≤ -(x - 7) * (x - 2) * (x - 1) := by
    have h7 : 0 ≤ -(x - 7) := by linarith [hx.2]
    have h2' : 0 ≤ x - 2 := by linarith [hx.1]
    have h1' : 0 ≤ x - 1 := by linarith [hx.1]
    positivity
  have hquot_np : -(x - 7) * (x - 2) * (x - 1) / (2 * (x - 3)) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos hnum_nn (by linarith)
  linarith

private lemma isCaputoBVP_sin_counterexample :
    IsCaputoBVP 2 2 3 0 0 (fun _ v ↦ Real.pi ^ 2 * v)
      (fun x ↦ Real.sin (Real.pi * (x - 2))) := by
  rw [isCaputoBVP_iff]
  have hcd : ContDiff ℝ 2 (fun x : ℝ ↦ Real.sin (Real.pi * (x - 2))) :=
    Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  refine ⟨hcd.continuous.continuousOn, ?_, ?_, ?_, ?_⟩
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    exact hcd.contDiffOn
  · simp
  · norm_num [Real.sin_pi]
  · intro x _
    rw [caputoDerivReg_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      iteratedDeriv_succ, iteratedDeriv_one]
    have hderiv1 : deriv (fun y : ℝ ↦ Real.sin (Real.pi * (y - 2))) =
        fun y : ℝ ↦ Real.pi * Real.cos (Real.pi * (y - 2)) := by
      ext y
      have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * (t - 2)) Real.pi y := by
        simpa using ((hasDerivAt_id y).sub_const 2).const_mul Real.pi
      have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * (t - 2)))
          (Real.cos (Real.pi * (y - 2)) * Real.pi) y := hlin.sin
      rw [hsin.deriv]
      ring
    rw [hderiv1]
    have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * (t - 2)) Real.pi x := by
      simpa using ((hasDerivAt_id x).sub_const 2).const_mul Real.pi
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.pi * Real.cos (Real.pi * (t - 2)))
        (Real.pi * (-Real.sin (Real.pi * (x - 2)) * Real.pi)) x := hlin.cos.const_mul Real.pi
    rw [hcos.deriv]
    ring

/-- Counterexample refuting the literal printed statement of Theorem 3 (`main.tex:155-166`):
with $\sigma = 2$, $[a, b] = [2, 3]$, $A = B = 0$, $K = \pi^2$, and
$\mathcal{F}(x, v) = \pi^2 v$, the printed profile evaluated with `caputoZeroPointPrinted`
satisfies $\le -1 < 1 / \pi^2$ for all $x \in [2, 3)$, yet the Caputo BVP admits two distinct
solutions $u_1 \equiv 0$ and $u_2(x) = \sin(\pi (x - 2))$. -/
theorem disproof_printed_theorem_3 :
    ∃ (σ a b A B K : ℝ) (F : ℝ → ℝ → ℝ) (u₁ u₂ : ℝ → ℝ),
      1 < σ ∧ σ ≤ 2 ∧ a < b ∧
      ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ) ∧
      SatisfiesH1 a b K F ∧
      (∀ x ∈ Ico a b, ferreiraCaputoProfile (caputoZeroPointPrinted σ a b) σ a b x < 1 / K) ∧
      IsCaputoBVP σ a b A B F u₁ ∧
      IsCaputoBVP σ a b A B F u₂ ∧
      ∃ x ∈ Icc a b, u₁ x ≠ u₂ x := by
  refine ⟨2, 2, 3, 0, 0, Real.pi ^ 2, fun _ v ↦ Real.pi ^ 2 * v, 0,
    fun x ↦ Real.sin (Real.pi * (x - 2)), by norm_num, le_rfl, by norm_num, ?_, ?_, ?_, ?_,
    isCaputoBVP_sin_counterexample, ?_⟩
  · exact (continuous_const.mul continuous_snd).continuousOn
  · rw [satisfiesH1_iff]
    refine ⟨sq_pos_of_pos Real.pi_pos, fun _ _ y₁ y₂ ↦ ?_⟩
    rw [← mul_sub, abs_mul, abs_of_pos (sq_pos_of_pos Real.pi_pos)]
  · intro x hx
    have hle := ferreiraCaputoProfile_printed_le_neg_one hx
    have hpos : (0 : ℝ) < 1 / Real.pi ^ 2 := by positivity
    linarith
  · rw [isCaputoBVP_iff]
    refine ⟨continuousOn_const, ?_, rfl, rfl, fun x _ ↦ ?_⟩
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      exact (contDiffOn_const : ContDiffOn ℝ 2 (fun _ : ℝ ↦ (0 : ℝ)) (Ioo 2 3))
    · rw [caputoDerivReg_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      simp [iteratedDeriv_const_zero]
  · refine ⟨5 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have h : Real.pi * ((5 / 2 : ℝ) - 2) = Real.pi / 2 := by ring
    simp [h, Real.sin_pi_div_two]

end Papers.arxiv_2008_05301
