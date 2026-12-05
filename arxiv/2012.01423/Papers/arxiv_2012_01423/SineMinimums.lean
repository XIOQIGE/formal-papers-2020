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

public import Papers.arxiv_2012_01423.SineGibbs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Minimum Bounds and Crossing Behavior of Fejér Sine Sums

Exact minimum $\sqrt{3}/4$ of $s_n(x)$ on $[\pi/3, 2\pi/3]$, crossing
parameter $\lambda \in (0.207684, 0.207686)$, dominance of $s_2$ on
$(0, \pi\lambda) \cup (2\pi/3, \pi)$, and the $[\pi/5, 2\pi/3]$ lower bound for R. B. Paris,
*On some F\'ejer-type trigonometric sums* (`arXiv:2012.01423v1`). All declarations live in
`namespace Papers.arxiv_2012_01423` under standard Lean axioms.

## Source correspondence

* `FejerSums.tex` (`arXiv:2012.01423v1`), lines 160–170.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_01423

open Filter MeasureTheory Set Real
open scoped Topology Real Nat

/-! ### Private arithmetic & Maclaurin helpers -/

private lemma fejerSineSum_sub_eq {a n : ℕ} (h : a ≤ n) (x : ℝ) : fejerSineSum n x -
    fejerSineSum a x = ∑ k ∈ Finset.Icc (a + 1) n, sin ((k : ℝ) * x) / k := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [fejerSineSum_succ, Finset.sum_Icc_succ_top (by omega), Nat.cast_add_one]; linarith

private lemma fejerSineSum_add (a r : ℕ) (x : ℝ) : fejerSineSum (a + r) x = fejerSineSum a x +
    ∑ j ∈ Finset.Icc 1 r, sin (((a + j : ℕ) : ℝ) * x) / ((a + j : ℕ) : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih => rw [← add_assoc, fejerSineSum_succ, ih, Finset.sum_Icc_succ_top (by omega),
      show ((a + r : ℕ) : ℝ) + 1 = ((a + (r + 1) : ℕ) : ℝ) by push_cast; ring]; ring

private lemma sin_two_pi_div_three : sin (2 * π / 3) = Real.sqrt 3 / 2 := by
  rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]
private lemma sin_pi_add_eq (u : ℝ) : sin (π + u) = -sin u := by rw [add_comm, sin_add_pi]
private lemma one_sub_cos_eq (u : ℝ) : 1 - cos u = 2 * sin (u / 2) ^ 2 := by
  have hc := cos_two_mul (u / 2); rw [mul_div_cancel₀ _ two_ne_zero] at hc
  linarith [sin_sq_add_cos_sq (u / 2)]
private lemma two_cos_mul_sin (a b : ℝ) :
    2 * cos a * sin b = sin (a + b) - sin (a - b) := by rw [sin_add, sin_sub]; ring

private lemma sin_nat_mul_pi_div_three (k : ℕ) :
    sin ((k : ℝ) * (π / 3)) = if k % 6 = 1 ∨ k % 6 = 2 then Real.sqrt 3 / 2
      else if k % 6 = 4 ∨ k % 6 = 5 then -(Real.sqrt 3 / 2) else 0 := by
  have hper : sin ((k : ℝ) * (π / 3)) = sin (((k % 6 : ℕ) : ℝ) * (π / 3)) := by
    conv_lhs => rw [← Nat.div_add_mod k 6]
    rw [show ((6 * (k / 6) + k % 6 : ℕ) : ℝ) * (π / 3) = ((k % 6 : ℕ) : ℝ) * (π / 3) +
      ((k / 6 : ℕ) : ℝ) * (2 * π) by push_cast; ring, sin_periodic.nat_mul]
  rw [hper]; have hlt := Nat.mod_lt k (by decide : 0 < 6); generalize k % 6 = r at hlt ⊢
  interval_cases r <;> simp [sin_pi_div_three, sin_two_pi_div_three, sin_pi_add_eq,
    show (2 : ℝ) * (π / 3) = 2 * π / 3 by ring, show (3 : ℝ) * (π / 3) = π by ring,
    show (4 : ℝ) * (π / 3) = π + π / 3 by ring, show (5 : ℝ) * (π / 3) = π + 2 * π / 3 by ring]

private lemma sin_mul_pi_lo6 (c a : ℝ) (hc0 : 0 ≤ c := by norm_num)
    (hc1 : c ≤ 0.49 := by norm_num) (ha : a ≤ let u := c * 3.141592; u - u ^ 3 / 6 + u ^ 5 / 120 -
      u ^ 7 / 5040 + u ^ 9 / 362880 - u ^ 11 / 39916800 := by norm_num) : a ≤ sin (c * π) := by
  have hs := strictMonoOn_sin.monotoneOn ⟨by nlinarith [pi_gt_d6], by nlinarith [pi_gt_d6]⟩
    ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩ (mul_le_mul_of_nonneg_left pi_gt_d6.le hc0)
  have ht := taylorSin_even_le_sin 2 (mul_nonneg hc0 (by norm_num : (0 : ℝ) ≤ 3.141592))
  simp only [show 2 * 2 + 2 = 6 by rfl, taylorSin_def, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add] at ht; norm_num [Nat.factorial] at ht; linarith

private lemma sin_mul_pi_hi5 (c b : ℝ) (hc0 : 0 ≤ c := by norm_num)
    (hc1 : c ≤ 0.49 := by norm_num) (hb : (let u := c * 3.141593; u - u ^ 3 / 6 + u ^ 5 / 120 -
      u ^ 7 / 5040 + u ^ 9 / 362880) ≤ b := by norm_num) : sin (c * π) ≤ b := by
  have hs := strictMonoOn_sin.monotoneOn ⟨by nlinarith [pi_pos], by nlinarith [pi_gt_d6]⟩
    ⟨by nlinarith [pi_pos], by nlinarith [pi_gt_d6]⟩ (mul_le_mul_of_nonneg_left pi_lt_d6.le hc0)
  have ht := sin_le_taylorSin_odd 2 (mul_nonneg hc0 (by norm_num : (0 : ℝ) ≤ 3.141593))
  simp only [show 2 * 2 + 1 = 5 by rfl, taylorSin_def, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add] at ht; norm_num [Nat.factorial] at ht; linarith

private lemma sin_mul_pi_ge_of_Icc {u : ℝ} (a b lo : ℝ) (hu : u ∈ Icc a b)
    (ha : 0 ≤ a := by norm_num) (hb : b ≤ 1 := by norm_num)
    (hlo : lo ≤ let v := min a (1 - b) * 3.14159; v - v ^ 3 / 6 := by norm_num) :
    lo ≤ sin (u * π) := by
  set w := min u (1 - u); set m := min a (1 - b); have hm0 : 0 ≤ m := le_min ha (by linarith)
  have hw0 : 0 ≤ w := le_min (ha.trans hu.1) (by linarith [hu.2])
  have hw_half : w ≤ 1 / 2 := by linarith [min_le_left u (1 - u), min_le_right u (1 - u)]
  have hcm : m ≤ w :=
    le_min ((min_le_left _ _).trans hu.1) ((min_le_right _ _).trans (by linarith [hu.2]))
  have hmw : m * 3.14159 ≤ w * π := mul_le_mul hcm (by linarith [pi_gt_d6]) (by norm_num) hw0
  have hs := strictMonoOn_sin.monotoneOn
    ⟨by nlinarith [pi_pos, hw_half, hm0], hmw.trans (by nlinarith [pi_pos, hw_half])⟩
    ⟨by nlinarith [pi_pos, hw0], by nlinarith [pi_pos, hw_half]⟩ hmw
  have ht := taylorSin_even_le_sin 0 (mul_nonneg hm0 (by norm_num : (0 : ℝ) ≤ 3.14159))
  simp only [mul_zero, zero_add, taylorSin_def, Finset.sum_range_succ,
    Finset.sum_range_zero] at ht; norm_num [Nat.factorial] at ht
  rcases min_cases u (1 - u) with ⟨hw, _⟩ | ⟨hw, _⟩
  · rw [← hw]; linarith
  · rw [← sin_pi_sub, show π - u * π = (1 - u) * π by ring, ← hw]; linarith

private lemma ibp_rem_le {a a₀ c c₀ : ℝ} (ha0 : 0 < a₀) (ha : a₀ ≤ a) (hc0 : 0 < c₀)
    (hc : c₀ ≤ c) (hc1 : c ≤ 1) : 1 / (a * c) - 1 / (2 * a) ≤ (1 / c₀ - 1 / 2) / a₀ := by
  rw [show 1 / (a * c) - 1 / (2 * a) = (1 / c - 1 / 2) / a by field_simp]
  exact (div_le_div_of_nonneg_right (sub_le_sub_right (one_div_le_one_div_of_le hc0 hc) _)
    (ha0.trans_le ha).le).trans (div_le_div_of_nonneg_left
    (by linarith [one_le_one_div hc0 (hc.trans hc1)]) ha0 ha)

/-! ### §2.1(iv): Minimum of `fejerSineSum n` on `[π / 3, 2 * π / 3]` -/

/-- Exact endpoint evaluation $s_2(2\pi/3) = \sqrt{3}/4$. -/
theorem fejerSineSum_two_two_pi_div_three : fejerSineSum 2 (2 * π / 3) = Real.sqrt 3 / 4 := by
  rw [fejerSineSum_two, sin_two_pi_div_three, show cos (2 * π / 3) = -1 / 2 by
    rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]; ring]; ring

/-- Exact endpoint evaluation $s_3(2\pi/3) = \sqrt{3}/4$. -/
theorem fejerSineSum_three_two_pi_div_three : fejerSineSum 3 (2 * π / 3) = Real.sqrt 3 / 4 := by
  rw [fejerSineSum_succ, fejerSineSum_two_two_pi_div_three, show (((2 : ℕ) : ℝ) + 1) *
    (2 * π / 3) = 2 * π by norm_num; ring, sin_two_pi, zero_div, add_zero]

private lemma fejerSineSum_two_pi_div_three_ge {n : ℕ} (hn : 3 ≤ n) :
    Real.sqrt 3 / 4 ≤ fejerSineSum n (2 * π / 3) := by
  have hblk (m r : ℕ) (hr : r ≤ 3) : 0 ≤ ∑ j ∈ Finset.Icc 1 r,
      sin (((3 * m + j : ℕ) : ℝ) * (2 * π / 3)) / ((3 * m + j : ℕ) : ℝ) := by
    let t : ℕ → ℝ := fun j ↦ sin ((j : ℝ) * (2 * π / 3)) / (3 * (m : ℝ) + j)
    have hf (j : ℕ) : sin (((3 * m + j : ℕ) : ℝ) * (2 * π / 3)) / ((3 * m + j : ℕ) : ℝ) = t j :=
      by dsimp [t]; rw [show ((3 * m + j : ℕ) : ℝ) * (2 * π / 3) = (j : ℝ) * (2 * π / 3) +
        (m : ℝ) * (2 * π) by push_cast; ring, sin_periodic.nat_mul]; push_cast; rfl
    have ht1 : 0 ≤ t 1 := by norm_num [t, sin_two_pi_div_three]; positivity
    have ht2 : 0 ≤ t 1 + t 2 := by
      dsimp [t]; rw [Nat.cast_one, one_mul, show (2 : ℝ) * (2 * π / 3) = 2 * π - 2 * π / 3 by
        ring, sin_two_pi_sub, sin_two_pi_div_three, neg_div]
      exact sub_nonneg.mpr <|
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have ht3 : t 3 = 0 := by dsimp [t]; simp [show (3 : ℝ) * (2 * π / 3) = 2 * π by ring]
    simp_rw [hf]; interval_cases r <;> simp [Finset.sum_Icc_succ_top] <;> linarith
  have h3m (m : ℕ) (hm : 1 ≤ m) : Real.sqrt 3 / 4 ≤ fejerSineSum (3 * m) (2 * π / 3) := by
    induction m, hm using Nat.le_induction with
    | base => rw [mul_one]; exact fejerSineSum_three_two_pi_div_three.ge
    | succ m _ ih => rw [mul_add, mul_one, fejerSineSum_add]; linarith [hblk m 3 le_rfl]
  conv_rhs => rw [show n = 3 * (n / 3) + n % 3 by omega]
  rw [fejerSineSum_add]; linarith [h3m (n / 3) (by omega), hblk (n / 3) (n % 3) (by omega)]

private lemma sum_Icc_pi_div_three_block (m r : ℕ) (hr : r ≤ 6) : 0 ≤ ∑ j ∈ Finset.Icc 1 r,
    sin (((6 * m + j : ℕ) : ℝ) * (π / 3)) / ((6 * m + j : ℕ) : ℝ) := by
  let f : ℕ → ℝ := fun j ↦ (if j % 6 = 1 ∨ j % 6 = 2 then Real.sqrt 3 / 2 else
    if j % 6 = 4 ∨ j % 6 = 5 then -(Real.sqrt 3 / 2) else 0) / (6 * (m : ℝ) + j)
  have hf (j : ℕ) : sin (((6 * m + j : ℕ) : ℝ) * (π / 3)) / ((6 * m + j : ℕ) : ℝ) = f j := by
    dsimp [f]; rw [show ((6 * m + j : ℕ) : ℝ) * (π / 3) = (j : ℝ) * (π / 3) + (m : ℝ) * (2 * π)
      by push_cast; ring, sin_periodic.nat_mul, sin_nat_mul_pi_div_three]; push_cast; rfl
  have hp {a b : ℕ} (ha : a % 6 = 1 ∨ a % 6 = 2 := by decide)
      (hb : b % 6 = 4 ∨ b % 6 = 5 := by decide) (h : a ≤ b := by decide) : 0 ≤ f a + f b := by
    have ha0 : 0 < a := by omega
    dsimp [f]; simp only [ha, hb, show ¬(b % 6 = 1 ∨ b % 6 = 2) by omega, ↓reduceIte, neg_div]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr))
  have h12 : 0 ≤ f 1 ∧ 0 ≤ f 2 := ⟨by dsimp [f]; positivity, by dsimp [f]; positivity⟩
  have h36 : f 3 = 0 ∧ f 6 = 0 := ⟨by dsimp [f]; exact zero_div _, by dsimp [f]; exact zero_div _⟩
  simp_rw [hf]; interval_cases r <;> simp [Finset.sum_Icc_succ_top] <;>
    linarith [hp (a := 1) (b := 4), hp (a := 2) (b := 5)]

private lemma fejerSineSum_pi_div_three_ge {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt 3 / 4 ≤ fejerSineSum n (π / 3) := by
  have hsix (m : ℕ) (hm : 1 ≤ m) : 21 / 40 * Real.sqrt 3 ≤ fejerSineSum (6 * m) (π / 3) := by
    induction m, hm using Nat.le_induction with
    | base => rw [mul_one, fejerSineSum_def, show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide]
              simp [sin_nat_mul_pi_div_three]; norm_num; linarith
    | succ m _ ih =>
      rw [mul_add, mul_one, fejerSineSum_add]; linarith [sum_Icc_pi_div_three_block m 6 le_rfl]
  rcases le_or_gt n 5 with hn5 | hn6
  · rw [fejerSineSum_def]; interval_cases n <;>
      simp [Finset.sum_Icc_succ_top, sin_nat_mul_pi_div_three] <;> nlinarith [Real.sqrt_nonneg 3]
  · conv_rhs => rw [show n = 6 * (n / 6) + n % 6 by omega]
    rw [fejerSineSum_add]; nlinarith [hsix (n / 6) (by omega),
      sum_Icc_pi_div_three_block (n / 6) (n % 6) (Nat.mod_lt n (by omega)).le, Real.sqrt_nonneg 3]

/-- Minimum bound: for $n \ge 2$ and $x \in [\pi/3, 2\pi/3]$,
$\sqrt{3}/4 \le s_n(x)$. -/
theorem sqrt_three_div_four_le_fejerSineSum {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (π / 3) (2 * π / 3)) : Real.sqrt 3 / 4 ≤ fejerSineSum n x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn; induction m generalizing x with
  | zero =>
    have hanti : AntitoneOn (fejerSineSum 2) (Icc (π / 3) (2 * π / 3)) :=
      antitoneOn_of_deriv_nonpos (convex_Icc _ _) (continuous_fejerSineSum 2).continuousOn
        (differentiable_fejerSineSum 2).differentiableOn fun y hy ↦ by
          rw [interior_Icc] at hy; rw [deriv_fejerSineSum, show Finset.Icc 1 2 = {1, 2} by decide,
            Finset.sum_pair (by decide), show cos (((1 : ℕ) : ℝ) * y) + cos (((2 : ℕ) : ℝ) * y) =
              (2 * cos y - 1) * (cos y + 1) by simp [cos_two_mul]; ring]
          have hcos_lt : cos y < 1 / 2 := cos_pi_div_three ▸ strictAntiOn_cos
            ⟨by positivity [pi_pos], by linarith [pi_pos]⟩
            ⟨by linarith [hy.1, pi_pos], by linarith [hy.2, pi_pos]⟩ hy.1
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [neg_one_le_cos y])
    rw [zero_add, ← fejerSineSum_two_two_pi_div_three]
    exact hanti hx (right_mem_Icc.mpr (by linarith [pi_pos])) hx.2
  | succ m ih =>
    obtain ⟨x₀, hx₀_mem, hmin, hcase⟩ := exists_isMinOn_fejerSineSum_succ (n := m + 2)
      (a := π / 3) (b := 2 * π / 3) (by positivity [pi_pos]) (by linarith [pi_pos])
      (by linarith [pi_pos])
    rcases hcase with rfl | rfl | heq
    · exact (fejerSineSum_pi_div_three_ge (by omega)).trans (hmin x hx)
    · exact (fejerSineSum_two_pi_div_three_ge (by omega)).trans (hmin x hx)
    · exact ((ih hx₀_mem).trans_eq heq.symm).trans (hmin x hx)

/-- Exact infimum identity:
$\inf \{s_n(x) : n \ge 2,\, x \in [\pi/3, 2\pi/3]\} = \sqrt{3}/4$. -/
theorem sInf_fejerSineSum_Icc_eq :
    sInf {y : ℝ | ∃ n : ℕ, 2 ≤ n ∧ ∃ x ∈ Set.Icc (π / 3) (2 * π / 3), y = fejerSineSum n x} =
      Real.sqrt 3 / 4 :=
  let S := {y : ℝ | ∃ n : ℕ, 2 ≤ n ∧ ∃ x ∈ Set.Icc (π / 3) (2 * π / 3), y = fejerSineSum n x}
  let hm : Real.sqrt 3 / 4 ∈ S :=
    ⟨2, le_rfl, 2 * π / 3, ⟨by linarith [pi_pos], le_rfl⟩, fejerSineSum_two_two_pi_div_three.symm⟩
  let hlb : Real.sqrt 3 / 4 ∈ lowerBounds S :=
    fun _ ⟨_, hn, _, hx, hy⟩ ↦ hy ▸ sqrt_three_div_four_le_fejerSineSum hn hx
  le_antisymm (csInf_le ⟨_, hlb⟩ hm) (le_csInf ⟨_, hm⟩ hlb)

/-! ### §2.1(v): Crossing parameter `fejerLambda` -/

/-- The first crossing parameter $\lambda \in (0, 1)$ where $s_9(\pi\lambda) = s_2(\pi\lambda)$. -/
def fejerLambda : ℝ :=
  sInf {t : ℝ | t ∈ Set.Ioo 0 1 ∧ fejerSineSum 9 (π * t) = fejerSineSum 2 (π * t)}

/-- Unfolds `fejerLambda`. -/
theorem fejerLambda_def : fejerLambda =
    sInf {t : ℝ | t ∈ Set.Ioo 0 1 ∧ fejerSineSum 9 (π * t) = fejerSineSum 2 (π * t)} := by rfl

private lemma d9_quad (t : ℝ) : fejerSineSum 9 (π * t) - fejerSineSum 2 (π * t) =
    sin ((1 - 3 * t) * π) / 3 + sin ((1 - 4 * t) * π) / 4 - sin ((5 * t - 1) * π) / 5 -
      sin ((6 * t - 1) * π) / 6 - sin ((7 * t - 1) * π) / 7 - sin ((2 - 8 * t) * π) / 8 -
      sin ((2 - 9 * t) * π) / 9 := by
  rw [fejerSineSum_succ 8, fejerSineSum_succ 7, fejerSineSum_succ 6, fejerSineSum_succ 5,
    fejerSineSum_succ 4, fejerSineSum_succ 3, fejerSineSum_succ 2,
    show (((2 : ℕ) : ℝ) + 1) * (π * t) = π - (1 - 3 * t) * π by norm_num; ring,
    show (((3 : ℕ) : ℝ) + 1) * (π * t) = π - (1 - 4 * t) * π by norm_num; ring,
    show (((4 : ℕ) : ℝ) + 1) * (π * t) = π + (5 * t - 1) * π by norm_num; ring,
    show (((5 : ℕ) : ℝ) + 1) * (π * t) = π + (6 * t - 1) * π by norm_num; ring,
    show (((6 : ℕ) : ℝ) + 1) * (π * t) = π + (7 * t - 1) * π by norm_num; ring,
    show (((7 : ℕ) : ℝ) + 1) * (π * t) = 2 * π - (2 - 8 * t) * π by norm_num; ring,
    show (((8 : ℕ) : ℝ) + 1) * (π * t) = 2 * π - (2 - 9 * t) * π by norm_num; ring]
  simp_rw [sin_pi_sub, sin_pi_add_eq, sin_two_pi_sub]; norm_num; ring

private lemma fejerSineSum_nine_sub_two_pos_small {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 9) :
    fejerSineSum 2 (π * t) < fejerSineSum 9 (π * t) := by
  rw [← sub_pos, fejerSineSum_sub_eq (by decide : 2 ≤ 9),
    show Finset.Icc 3 9 = insert 3 (Finset.Icc 4 9) by decide, Finset.sum_insert (by decide)]
  have hpt : π * t ≤ π / 9 := by nlinarith [pi_pos]
  refine add_pos_of_pos_of_nonneg (div_pos (sin_pos_of_mem_Ioo
    ⟨by push_cast; positivity [pi_pos], by push_cast; nlinarith [pi_pos]⟩) (by norm_num))
    (Finset.sum_nonneg fun k hk ↦ div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity)
      ((mul_le_mul (by exact_mod_cast (Finset.mem_Icc.mp hk).2 : (k : ℝ) ≤ 9) hpt
        (by positivity) (by norm_num)).trans_eq (by ring))) (by positivity))

private lemma strictAntiOn_fejerSineSum_nine_sub_two :
    StrictAntiOn (fun t ↦ fejerSineSum 9 (π * t) - fejerSineSum 2 (π * t))
      (Icc (1 / 9 : ℝ) 0.207686) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (((continuous_fejerSineSum 9).sub
    (continuous_fejerSineSum 2)).comp (continuous_const.mul continuous_id)).continuousOn
    fun t ht ↦ ?_
  rw [interior_Icc] at ht
  have hd : HasDerivAt (fun u : ℝ ↦ fejerSineSum 9 (π * u) - fejerSineSum 2 (π * u))
      (π * (deriv (fejerSineSum 9) (π * t) - deriv (fejerSineSum 2) (π * t))) t :=
    (((hasDerivAt_fejerSineSum 9 (π * t)).comp t ((hasDerivAt_id' t).const_mul π)).sub
      ((hasDerivAt_fejerSineSum 2 (π * t)).comp t ((hasDerivAt_id' t).const_mul π))).congr_deriv
      (by rw [← deriv_fejerSineSum, ← deriv_fejerSineSum]; ring)
  rw [hd.deriv]; set x := π * t
  have hs_half := sin_pos_of_mem_Ioo ⟨by positivity [pi_pos, ht.1], by nlinarith [pi_pos, ht.2]⟩
    (x := x / 2)
  have hs5 := sin_pos_of_mem_Ioo ⟨by positivity [pi_pos, ht.1], by nlinarith [pi_pos, ht.2]⟩
    (x := 5 * x / 2)
  have hs19 : sin (19 * x / 2) < 0 := by
    rw [show 19 * x / 2 = π + (19 * x / 2 - π) by ring, sin_pi_add_eq, neg_lt_zero]
    exact sin_pos_of_mem_Ioo ⟨by nlinarith [pi_pos, ht.1], by nlinarith [pi_pos, ht.2]⟩
  have hfac9 := deriv_fejerSineSum_mul_sin_half 9 x
  have hfac2 := deriv_fejerSineSum_mul_sin_half 2 x
  have h1 := two_cos_mul_sin (5 * x) (9 * x / 2); have h2' := two_cos_mul_sin (3 * x / 2) x
  push_cast at hfac9 hfac2; ring_nf at hfac9 hfac2 h1 h2' hs_half hs5 hs19
  exact mul_neg_of_pos_of_neg pi_pos (neg_of_mul_neg_left (by linarith) hs_half.le)

private lemma fejerSineSum_nine_sub_two_pos_left :
    0 < fejerSineSum 9 (π * 0.207684) - fejerSineSum 2 (π * 0.207684) := by
  rw [d9_quad]
  linarith [sin_mul_pi_lo6 (1 - 3 * 0.207684) 0.926204,
    sin_mul_pi_lo6 (1 - 4 * 0.207684) 0.507049, sin_mul_pi_hi5 (5 * 0.207684 - 1) 0.120408,
    sin_mul_pi_hi5 (6 * 0.207684 - 1) 0.698400, sin_mul_pi_hi5 (7 * 0.207684 - 1) 0.989482,
    sin_mul_pi_hi5 (2 - 8 * 0.207684) 0.874070, sin_mul_pi_hi5 (2 - 9 * 0.207684) 0.399581]

private lemma fejerSineSum_nine_sub_two_neg_right :
    fejerSineSum 9 (π * 0.207686) - fejerSineSum 2 (π * 0.207686) < 0 := by
  rw [d9_quad]
  linarith [sin_mul_pi_hi5 (1 - 3 * 0.207686) 0.926198,
    sin_mul_pi_hi5 (1 - 4 * 0.207686) 0.507029, sin_mul_pi_lo6 (5 * 0.207686 - 1) 0.120438,
    sin_mul_pi_lo6 (6 * 0.207686 - 1) 0.698426, sin_mul_pi_lo6 (7 * 0.207686 - 1) 0.989486,
    sin_mul_pi_lo6 (2 - 8 * 0.207686) 0.874044, sin_mul_pi_lo6 (2 - 9 * 0.207686) 0.399527]

private lemma fejerLambda_spec : fejerLambda ∈ Ioo (0.207684 : ℝ) 0.207686 ∧
    fejerSineSum 9 (π * fejerLambda) = fejerSineSum 2 (π * fejerLambda) := by
  obtain ⟨t₀, ht₀, heq⟩ := intermediate_value_Icc' (by norm_num) (((continuous_fejerSineSum 9).sub
    (continuous_fejerSineSum 2)).comp (continuous_const.mul continuous_id)).continuousOn
    ⟨fejerSineSum_nine_sub_two_neg_right.le, fejerSineSum_nine_sub_two_pos_left.le⟩
  have heq' : fejerSineSum 9 (π * t₀) - fejerSineSum 2 (π * t₀) = 0 := heq
  have hIoo : t₀ ∈ Ioo (0.207684 : ℝ) 0.207686 :=
    ⟨lt_of_le_of_ne ht₀.1 (by rintro rfl; exact fejerSineSum_nine_sub_two_pos_left.ne' heq'),
     lt_of_le_of_ne ht₀.2 (by rintro rfl; exact fejerSineSum_nine_sub_two_neg_right.ne heq')⟩
  let S := {t : ℝ | t ∈ Set.Ioo 0 1 ∧ fejerSineSum 9 (π * t) = fejerSineSum 2 (π * t)}
  have hmin : t₀ ∈ lowerBounds S := fun t ht ↦ by
    by_contra! hlt; rcases le_or_gt t (1 / 9 : ℝ) with ht19 | ht19
    · linarith [fejerSineSum_nine_sub_two_pos_small ht.1.1 ht19, ht.2]
    · linarith [strictAntiOn_fejerSineSum_nine_sub_two ⟨ht19.le, (hlt.trans hIoo.2).le⟩
        ⟨by linarith [hIoo.1], ht₀.2⟩ hlt, sub_eq_zero.mpr ht.2, heq']
  have hin : t₀ ∈ S := ⟨⟨by linarith [hIoo.1], by linarith [hIoo.2]⟩, sub_eq_zero.mp heq'⟩
  have hlam : fejerLambda = t₀ := by
    rw [fejerLambda_def]; exact le_antisymm (csInf_le ⟨t₀, hmin⟩ hin) (le_csInf ⟨t₀, hin⟩ hmin)
  exact hlam ▸ ⟨hIoo, sub_eq_zero.mp heq'⟩

/-- The crossing parameter satisfies $\lambda \in (0, 1)$. -/
theorem fejerLambda_mem_Ioo : fejerLambda ∈ Set.Ioo 0 1 :=
  ⟨by linarith [fejerLambda_spec.1.1], by linarith [fejerLambda_spec.1.2]⟩

/-- Crossing identity $s_9(\pi\lambda) = s_2(\pi\lambda)$. -/
theorem fejerSineSum_nine_mul_fejerLambda :
    fejerSineSum 9 (π * fejerLambda) = fejerSineSum 2 (π * fejerLambda) := fejerLambda_spec.2

/-- Numerical enclosure $0.207684 < \lambda < 0.207686$. -/
theorem fejerLambda_bounds : 0.207684 < fejerLambda ∧ fejerLambda < 0.207686 := fejerLambda_spec.1

/-- Strict dominance $s_2(\pi t) < s_9(\pi t)$ for $t \in (0, \lambda)$. -/
theorem fejerSineSum_two_lt_nine_of_lt_fejerLambda {t : ℝ} (ht : t ∈ Set.Ioo 0 fejerLambda) :
    fejerSineSum 2 (π * t) < fejerSineSum 9 (π * t) := by
  rcases le_or_gt t (1 / 9 : ℝ) with ht19 | ht19
  · exact fejerSineSum_nine_sub_two_pos_small ht.1 ht19
  · have hb := fejerLambda_bounds
    linarith [strictAntiOn_fejerSineSum_nine_sub_two ⟨ht19.le, (ht.2.trans hb.2).le⟩
      ⟨by linarith [hb.1], hb.2.le⟩ ht.2, sub_eq_zero.mpr fejerSineSum_nine_mul_fejerLambda]

/-! ### Dominance of `s_2` on `(2 * π / 3, π)` -/

private lemma fejerSineSum_pi_sub_sub_two_small {n : ℕ} (hn3 : 3 ≤ n) (hn6 : n ≤ 6)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < π / 3) :
    0 < fejerSineSum n (π - u) - fejerSineSum 2 (π - u) := by
  set c := cos u; have hs_pos : 0 < sin u := sin_pos_of_mem_Ioo ⟨hu0, by linarith [pi_pos]⟩
  have hc_lt1 : c < 1 := cos_zero ▸ strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩
    ⟨hu0.le, by linarith [pi_pos]⟩ hu0
  have hc_gt : 1 / 2 < c := cos_pi_div_three ▸ strictAntiOn_cos ⟨hu0.le, by linarith [pi_pos]⟩
    ⟨by positivity, by linarith [pi_pos]⟩ hu1
  have hs3 : sin (3 * u) = sin u * (4 * c ^ 2 - 1) := by
    rw [show 3 * u = 2 * u + u by ring, sin_add, sin_two_mul, cos_two_mul]; dsimp [c]; ring
  have hs4 : sin (4 * u) = sin u * (8 * c ^ 3 - 4 * c) := by
    rw [show 4 * u = 2 * (2 * u) by ring, sin_two_mul, sin_two_mul, cos_two_mul]; dsimp [c]; ring
  have hs5 : sin (5 * u) = sin u * (16 * c ^ 4 - 12 * c ^ 2 + 1) := by
    rw [show 5 * u = 4 * u + u by ring, sin_add, hs4, show 4 * u = 2 * (2 * u) by ring,
      cos_two_mul, cos_two_mul]; dsimp [c]; ring
  have hs6 : sin (6 * u) = sin u * (32 * c ^ 5 - 32 * c ^ 3 + 6 * c) := by
    have hc3 : cos (3 * u) = 4 * c ^ 3 - 3 * c := by
      rw [show 3 * u = 2 * u + u by ring, cos_add, sin_two_mul, cos_two_mul]; dsimp [c]
      linear_combination -2 * c * sin_sq_add_cos_sq u
    rw [show 6 * u = 2 * (3 * u) by ring, sin_two_mul, hs3, hc3]; ring
  have hsin (k : ℕ) : sin ((k : ℝ) * (π - u)) = (-1 : ℝ) ^ (k + 1) * sin ((k : ℝ) * u) := by
    rw [mul_sub, sin_nat_mul_pi_sub, pow_succ]; ring
  rw [fejerSineSum_sub_eq (by omega : 2 ≤ n) (π - u), show (2 + 1 : ℕ) = 3 by rfl]
  simp_rw [hsin]; interval_cases n <;> repeat (rw [Finset.sum_Icc_succ_top]; swap; decide)
  all_goals rw [show Finset.Icc 3 2 = ∅ by decide, Finset.sum_empty, zero_add]
  · norm_num [hs3]; exact mul_pos hs_pos (by nlinarith)
  · norm_num [hs3, hs4]
    exact lt_of_lt_of_eq (mul_pos hs_pos (div_pos (mul_pos (by linarith : 0 < 1 - c)
      (by nlinarith : 0 < 6 * c ^ 2 + 2 * c - 1)) (by norm_num : (0 : ℝ) < 3))) (by ring)
  · norm_num [hs3, hs4, hs5]
    have hb : 0 < 2 * c - 1 := by linarith
    exact lt_of_lt_of_eq (mul_pos hs_pos (by positivity : 0 < (3 + (2 * c - 1) + 11 *
      (2 * c - 1) ^ 2 + 33 * (2 * c - 1) ^ 3 + 12 * (2 * c - 1) ^ 4) / 60)) (by ring)
  · norm_num [hs3, hs4, hs5, hs6]
    set a := 2 - 2 * c; set b := 2 * c - 1
    have ⟨ha, hb⟩ : 0 < a ∧ 0 < b := ⟨by linarith, by linarith⟩
    exact lt_of_lt_of_eq (mul_pos hs_pos (mul_pos (by linarith : 0 < (1 - c) / 30)
      (by positivity : 0 < 180 * b ^ 4 + 342 * a * b ^ 3 + 225 * a ^ 2 * b ^ 2 +
        56 * a ^ 3 * b + 3 * a ^ 4))) (by dsimp [a, b]; ring)

private lemma two_cos_half_mul_deriv_fejerSineSum_pi_sub (m : ℕ) (t : ℝ) :
    2 * cos (t / 2) * deriv (fejerSineSum m) (π - t) =
      (-1 : ℝ) ^ m * cos (((m : ℝ) + 1 / 2) * t) - cos (t / 2) := by
  have hm := deriv_fejerSineSum_mul_sin_half m (π - t)
  have htr := two_cos_mul_sin (((m : ℝ) + 1) * (π - t) / 2) ((m : ℝ) * (π - t) / 2)
  rw [show ((m : ℝ) + 1) * (π - t) / 2 + (m : ℝ) * (π - t) / 2 = ((m : ℝ) + 1 / 2) * (π - t)
    by ring, show ((m : ℝ) + 1) * (π - t) / 2 - (m : ℝ) * (π - t) / 2 =
    (π - t) / 2 by ring] at htr
  have hsn : sin (((m : ℝ) + 1 / 2) * (π - t)) = (-1 : ℝ) ^ m * cos (((m : ℝ) + 1 / 2) * t) := by
    rw [show ((m : ℝ) + 1 / 2) * (π - t) = (m : ℝ) * π + (π / 2 - ((m : ℝ) + 1 / 2) * t) by ring,
      sin_add, sin_nat_mul_pi, cos_nat_mul_pi, sin_pi_div_two_sub]; ring
  rw [show sin ((π - t) / 2) = cos (t / 2) by
    rw [show (π - t) / 2 = π / 2 - t / 2 by ring, sin_pi_div_two_sub]] at hm htr
  linear_combination 2 * hm + htr + hsn

private lemma fejerSineSum_pi_sub_sub_two_large {n : ℕ} (hn : 7 ≤ n)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < π / 3) :
    0 < fejerSineSum n (π - u) - fejerSineSum 2 (π - u) := by
  rcases le_or_gt u (π / (2 * n + 1)) with hu_sm | hu_lg
  · let g : ℝ → ℝ := fun t ↦ fejerSineSum n (π - t) - fejerSineSum 2 (π - t)
    have hmono : StrictMonoOn g (Icc 0 u) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 u) (by dsimp [g]; fun_prop) fun t ht ↦ ?_
      have hd : HasDerivAt g
          (-(deriv (fejerSineSum n) (π - t) - deriv (fejerSineSum 2) (π - t))) t := by
        have hn' := (hasDerivAt_fejerSineSum n (π - t)).comp t ((hasDerivAt_id' t).const_sub π)
        have h2' := (hasDerivAt_fejerSineSum 2 (π - t)).comp t ((hasDerivAt_id' t).const_sub π)
        rw [← deriv_fejerSineSum] at hn' h2'; exact (hn'.sub h2').congr_deriv (by ring)
      rw [hd.deriv]; rw [interior_Icc] at ht
      have hprod : 2 * cos (t / 2) * -(deriv (fejerSineSum n) (π - t) -
          deriv (fejerSineSum 2) (π - t)) = cos (5 * t / 2) +
          (-1 : ℝ) ^ (n + 1) * cos (((n : ℝ) + 1 / 2) * t) := by
        have hf2 := two_cos_half_mul_deriv_fejerSineSum_pi_sub 2 t
        norm_num at hf2; rw [show (5 / 2 : ℝ) * t = 5 * t / 2 by ring] at hf2
        rw [pow_succ]; linear_combination hf2 - two_cos_half_mul_deriv_fejerSineSum_pi_sub n t
      have ht_hi : ((n : ℝ) + 1 / 2) * t < π / 2 := by
        linarith [(lt_div_iff₀' (by positivity : (0 : ℝ) < 2 * n + 1)).mp (ht.2.trans_le hu_sm)]
      have ht5_lt : 5 * t / 2 < ((n : ℝ) + 1 / 2) * t := by
        nlinarith [ht.1, show (7 : ℝ) ≤ n by exact_mod_cast hn]
      have hnum : 0 < cos (5 * t / 2) + (-1 : ℝ) ^ (n + 1) * cos (((n : ℝ) + 1 / 2) * t) := by
        rcases Nat.even_or_odd (n + 1) with he | ho
        · rw [he.neg_one_pow, one_mul]; exact add_pos
            (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, ht.1], by linarith⟩)
            (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, ht.1], ht_hi⟩)
        · rw [ho.neg_one_pow, neg_one_mul, ← sub_eq_add_neg, sub_pos]; exact strictAntiOn_cos
            ⟨by linarith [ht.1], by linarith [pi_pos]⟩ ⟨by linarith [ht.1], by linarith [pi_pos]⟩
            ht5_lt
      nlinarith [cos_pos_of_mem_Ioo (x := t / 2)
        ⟨by linarith [pi_pos, ht.1], by linarith [ht.2, hu1]⟩]
    exact lt_of_eq_of_lt (by dsimp [g]; rw [sub_zero, fejerSineSum_pi, fejerSineSum_pi]; ring :
      (0 : ℝ) = g 0) (hmono (left_mem_Icc.mpr hu0.le) (right_mem_Icc.mpr hu0.le) hu0)
  · set a := (n : ℝ) + 1 / 2; have ha_pos : 0 < a := by dsimp [a]; positivity
    let f : ℝ → ℝ := fun s ↦ s / 2 - sin s * (1 - cos s)
    have hf_lo : f u - (1 / (a * cos (u / 2)) - 1 / (2 * a)) ≤
        fejerSineSum n (π - u) - fejerSineSum 2 (π - u) := by
      have h1 := neg_le_of_abs_le (abs_fejerSineSum_sub_le_sub n (x := π - u)
        ⟨by linarith [hu1, pi_pos], by linarith⟩)
      rw [show sin ((π - u) / 2) = cos (u / 2) by
        rw [show (π - u) / 2 = π / 2 - u / 2 by ring, sin_pi_div_two_sub]] at h1
      rw [fejerSineSum_two, sin_pi_sub, cos_pi_sub]; dsimp [f, a] at h1 ⊢; linarith
    have h1c : 1 - cos u ≤ u ^ 2 / 2 := by
      rw [one_sub_cos_eq]; nlinarith [sin_le (by linarith : 0 ≤ u / 2),
        sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ u / 2) (by linarith [hu1, pi_pos])]
    have hm := mul_le_mul (sin_le hu0.le) h1c (sub_nonneg.mpr (cos_le_one u)) hu0.le
    rcases le_or_gt u (π / 15) with hu15 | hu15
    · have hcos_lo : (0.99 : ℝ) ≤ cos (u / 2) := by
        have h1c' := one_sub_cos_eq (u / 2); rw [show (u / 2) / 2 = u / 4 by ring] at h1c'
        nlinarith [sin_le (by linarith : 0 ≤ u / 4), pi_lt_d2,
          sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ u / 4) (by linarith [hu1, pi_pos])]
      have hua : π / (2 * a) < u := by rwa [show 2 * a = 2 * (n : ℝ) + 1 by dsimp [a]; ring]
      linarith [hf_lo, show 0.47 * u ≤ f u by dsimp [f]; nlinarith [pi_lt_d2],
        ibp_rem_le ha_pos le_rfl (by norm_num : (0 : ℝ) < 0.99) hcos_lo (cos_le_one _),
        ((div_lt_div_of_pos_right (by linarith [pi_gt_d2] :
          (1 / 0.99 - 1 / 2 : ℝ) < 0.47 * π / 2) ha_pos).trans_eq
          (by rw [div_div, mul_div_assoc]) :
          (1 / 0.99 - 1 / 2 : ℝ) / a < 0.47 * (π / (2 * a)))]
    · have hf_ge : 0.0905 < f u := by
        rcases le_or_gt u 0.80 with hu80 | hu80
        · have hpoly : 0 ≤ (u - 0.20) * (0.80 - u) * (u + 1) :=
            mul_nonneg (mul_nonneg (by linarith [pi_gt_d4]) (by linarith)) (by linarith)
          dsimp [f]; linarith [hm, hpoly, pi_gt_d4, show u - u ^ 3 - 0.181 =
            (u - 0.20) * (0.80 - u) * (u + 1) + (0.16 * u - 0.021) by ring,
            show u * (u ^ 2 / 2) = u ^ 3 / 2 by ring]
        · have hf_anti : AntitoneOn f (Icc (π / 4) (π / 3)) := antitoneOn_of_deriv_nonpos
            (convex_Icc _ _) (by dsimp [f]; fun_prop) (by dsimp [f]; fun_prop) fun s hs ↦ by
              have hd : HasDerivAt f (1 / 2 - cos s + (2 * cos s ^ 2 - 1)) s :=
                (((hasDerivAt_id' s).div_const 2).sub ((hasDerivAt_sin s).mul
                  ((hasDerivAt_cos s).const_sub 1))).congr_deriv
                    (by linear_combination -(sin_sq_add_cos_sq s))
              rw [hd.deriv]; rw [interior_Icc] at hs
              have h4 := cos_pi_div_four ▸ strictAntiOn_cos.antitoneOn ⟨by positivity [pi_pos],
                by linarith [pi_pos]⟩ ⟨by linarith [hs.1, pi_pos], by linarith [hs.2, pi_pos]⟩
                hs.1.le
              have hc0 := cos_nonneg_of_mem_Icc (x := s)
                ⟨by linarith [hs.1, pi_pos], by linarith [hs.2, pi_pos]⟩
              have hs2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
              nlinarith [show cos s ≤ 3 / 4 by linarith]
          exact (show 0.0905 < f (π / 3) by
            dsimp [f]; rw [sin_pi_div_three, cos_pi_div_three]
            linarith [pi_gt_d6, (by rw [Real.sqrt_lt' (by norm_num)]; norm_num :
              Real.sqrt 3 < 1.73206)]).trans_le (hf_anti ⟨by linarith [pi_lt_d4], hu1.le⟩
                ⟨by linarith [pi_pos], le_rfl⟩ hu1.le)
      have hcos_num : (0.866025 : ℝ) < cos (u / 2) := by
        have := cos_pi_div_six ▸ strictAntiOn_cos ⟨by positivity, by linarith [pi_pos]⟩
          ⟨by positivity [pi_pos], by linarith [pi_pos]⟩ (by linarith [hu1] : u / 2 < π / 6)
        linarith [show (1.73205 : ℝ) < Real.sqrt 3 by rw [Real.lt_sqrt (by norm_num)]; norm_num]
      linarith [hf_lo, hf_ge, (ibp_rem_le (a := a) (by norm_num : (0 : ℝ) < 7.5)
        (by dsimp [a]; linarith [show (7 : ℝ) ≤ n by exact_mod_cast hn]) (by norm_num)
        hcos_num.le (cos_le_one _)).trans_lt
        (by norm_num : (1 / 0.866025 - 1 / 2 : ℝ) / 7.5 < 0.088)]

private lemma fejerSineSum_two_lt_of_mem_Ioo_right {n : ℕ} (hn : 3 ≤ n)
    {x : ℝ} (hx : x ∈ Ioo (2 * π / 3) π) : fejerSineSum 2 x < fejerSineSum n x := by
  have hsub := if h6 : n ≤ 6 then fejerSineSum_pi_sub_sub_two_small hn h6
    (sub_pos.mpr hx.2) (by linarith [hx.1]) else fejerSineSum_pi_sub_sub_two_large (by omega)
    (sub_pos.mpr hx.2) (by linarith [hx.1])
  rw [sub_sub_cancel] at hsub; linarith

/-! ### Dominance of `s_2` on `(0, π * fejerLambda)` and `§4` bridge -/

private lemma fejerSineSum_two_lt_of_le_pi_div {n : ℕ} (hn : 3 ≤ n) {x : ℝ}
    (hx0 : 0 < x) (hx_lam : x < π * fejerLambda) (hx_le : x ≤ π / n) :
    fejerSineSum 2 x < fejerSineSum n x := by
  have h3 : 0 < sin (3 * x) / 3 := div_pos (sin_pos_of_mem_Ioo
    ⟨by positivity, by nlinarith [pi_pos, fejerLambda_bounds.2]⟩) (by norm_num)
  have hrest : 0 ≤ ∑ k ∈ Finset.Icc 4 n, sin ((k : ℝ) * x) / k := Finset.sum_nonneg fun k hk ↦
    div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by
      nlinarith [(by exact_mod_cast (Finset.mem_Icc.mp hk).2 : (k : ℝ) ≤ n),
        (le_div_iff₀' (by positivity : (0 : ℝ) < n)).mp hx_le])) (by positivity)
  have h3s : fejerSineSum 3 x - fejerSineSum 2 x = sin (3 * x) / 3 := by
    rw [fejerSineSum_succ 2]; norm_num
  have hdiff := fejerSineSum_sub_eq (a := 3) (n := n) hn x
  rw [show (3 + 1 : ℕ) = 4 by rfl] at hdiff; linarith

private lemma fejerSineSum_two_lt_five_of_mem_lambda {x : ℝ}
    (hx_lo : π / 5 ≤ x) (hx_hi : x < π * fejerLambda) : fejerSineSum 2 x < fejerSineSum 5 x := by
  have hdiff : fejerSineSum 5 x - fejerSineSum 2 x =
      sin (3 * x) / 3 + sin (4 * x) / 4 + sin (5 * x) / 5 := by
    rw [fejerSineSum_succ 4, fejerSineSum_succ 3, fejerSineSum_succ 2]; norm_num; ring
  have h3 : (0.90 : ℝ) ≤ sin (3 * x) := by
    have hxp1 : 1 / 5 ≤ x / π := (le_div_iff₀ pi_pos).mpr (by linarith)
    have hxp2 : x / π < 0.207686 :=
      (div_lt_iff₀ pi_pos).mpr (by nlinarith [pi_pos, fejerLambda_bounds.2])
    rw [show 3 * x = (3 * (x / π)) * π by field_simp [pi_pos.ne']]
    exact sin_mul_pi_ge_of_Icc (3 / 5) (3 * 0.207686) 0.90 ⟨by linarith, by linarith⟩
  have h4 := div_nonneg (sin_nonneg_of_nonneg_of_le_pi (x := 4 * x) (by linarith [pi_pos])
    (by nlinarith [pi_pos, fejerLambda_bounds.2])) (by norm_num : (0 : ℝ) ≤ 4)
  have h5 : -(0.03843 * 3.15) ≤ sin (5 * x) := by
    rw [show 5 * x = π + (5 * x - π) by ring, sin_pi_add_eq]
    nlinarith [sin_le (by linarith [pi_pos] : 0 ≤ 5 * x - π), pi_pos, pi_lt_d2,
      fejerLambda_bounds.2]
  linarith

private lemma fejerSineSum_two_lt_six_to_eight_of_mem_lambda {n : ℕ} (hn6 : 6 ≤ n) (hn8 : n ≤ 8)
    {x : ℝ} (hx_lo : π / n ≤ x) (hx_hi : x < π * fejerLambda) :
    fejerSineSum 2 x < fejerSineSum n x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity [pi_pos]) hx_lo
  have h9 := (mul_div_cancel₀ x pi_pos.ne') ▸ fejerSineSum_two_lt_nine_of_lt_fejerLambda
    ⟨div_pos hx0 pi_pos, (div_lt_iff₀ pi_pos).mpr (by linarith)⟩
  have hdiff := fejerSineSum_sub_eq (a := n) (n := 9) (by omega) x
  have hnonpos : ∑ k ∈ Finset.Icc (n + 1) 9, sin ((k : ℝ) * x) / k ≤ 0 :=
    Finset.sum_nonpos fun k hk ↦ by
      rw [Finset.mem_Icc] at hk; refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
      rw [show (k : ℝ) * x = π + ((k : ℝ) * x - π) by ring, sin_pi_add_eq, neg_nonpos]
      have hkx := mul_le_mul (by exact_mod_cast hk.2 : (k : ℝ) ≤ 9)
        (by nlinarith [pi_pos, fejerLambda_bounds.2] : x ≤ 0.21 * π) hx0.le (by norm_num)
      exact sin_nonneg_of_nonneg_of_le_pi
        (by nlinarith [(by exact_mod_cast hk.1 : (n + 1 : ℝ) ≤ k),
          (div_le_iff₀' (by positivity : (0 : ℝ) < n)).mp hx_lo]) (by linarith [pi_pos])
  linarith

private lemma antitoneOn_half_pi_sub_two :
    AntitoneOn (fun u ↦ (π - u) / 2 - fejerSineSum 2 u) (Icc 0 (π / 4)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (by fun_prop) (by fun_prop) fun u hu ↦ ?_
  rw [interior_Icc] at hu
  have h1 := ((hasDerivAt_id' u).const_sub π).div_const 2
  have h2 := hasDerivAt_fejerSineSum 2 u
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)] at h2; norm_num at h2
  rw [(h1.fun_sub h2).deriv]
  linarith [cos_nonneg_of_mem_Icc (x := u)
      ⟨by linarith [hu.1, pi_pos], by linarith [hu.2, pi_pos]⟩,
    cos_nonneg_of_mem_Icc (x := 2 * u) ⟨by linarith [hu.1, pi_pos], by linarith [hu.2]⟩]

private lemma fejerSineSum_two_mul_pi_le (b B : ℝ) (hb0 : 0 ≤ b := by norm_num)
    (hb1 : b ≤ 0.24 := by norm_num) (hB : let u := b * 3.141593; let w := 2 * b * 3.141593;
      (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880) +
        (w - w ^ 3 / 6 + w ^ 5 / 120 - w ^ 7 / 5040 + w ^ 9 / 362880) / 2 ≤ B := by norm_num) :
    fejerSineSum 2 (b * π) ≤ B := by
  rw [fejerSineSum_two, show sin (b * π) * (1 + cos (b * π)) = sin (b * π) + sin (2 * b * π) / 2
    by rw [show 2 * b * π = 2 * (b * π) by ring, sin_two_mul]; ring]
  dsimp at hB; linarith [sin_mul_pi_hi5 b _ hb0 (by linarith) le_rfl,
    sin_mul_pi_hi5 (2 * b) _ (by linarith) (by linarith) le_rfl]

private lemma h_sub_rem_pos {n n₀ : ℕ} (hn : n₀ ≤ n) {x : ℝ} (a b s B : ℝ) (hxa : a * π ≤ x)
    (hxb : x ≤ b * π) (ha0 : 0 < a := by norm_num) (hb : b ≤ 0.21 := by norm_num)
    (hs0 : 0 < s := by norm_num)
    (hs : s ≤ let v := (a / 2) * 3.14159; v - v ^ 3 / 6 := by norm_num)
    (hgap : (1 / s - 1 / 2) / ((n₀ : ℝ) + 1 / 2) < (1 - b) * 1.570796 - B := by norm_num)
    (hB : let u := b * 3.141593; let w := 2 * b * 3.141593;
      (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880) +
        (w - w ^ 3 / 6 + w ^ 5 / 120 - w ^ 7 / 5040 + w ^ 9 / 362880) / 2 ≤ B := by norm_num) :
    fejerSineSum 2 x < fejerSineSum n x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity [pi_pos]) hxa
  have hxb4 : b * π ≤ π / 4 := by nlinarith [pi_pos]
  have hsa : s ≤ sin ((a / 2) * π) := sin_mul_pi_ge_of_Icc (a / 2) (a / 2) s ⟨le_rfl, le_rfl⟩
    (by linarith) (by nlinarith [pi_pos]) (by rwa [min_eq_left (by nlinarith [pi_pos])])
  have hsin_le : s ≤ sin (x / 2) := hsa.trans (strictMonoOn_sin.monotoneOn
    ⟨by linarith [pi_pos, mul_pos ha0 pi_pos], by nlinarith [pi_pos, hxb]⟩
    ⟨by linarith [pi_pos, hx0], by linarith [hxb, hxb4]⟩ (by linarith))
  linarith [neg_le_of_abs_le (abs_fejerSineSum_sub_le_sub n (x := x)
      ⟨hx0, by linarith [hxb, hxb4]⟩),
    ibp_rem_le (a := (n : ℝ) + 1 / 2) (by positivity : (0 : ℝ) < (n₀ : ℝ) + 1 / 2)
      (by gcongr) hs0 hsin_le (sin_le_one _),
    antitoneOn_half_pi_sub_two ⟨hx0.le, hxb.trans hxb4⟩ ⟨by linarith [hx0, hxb], hxb4⟩ hxb,
    fejerSineSum_two_mul_pi_le b B (by nlinarith [pi_pos]) (by linarith) hB,
    mul_le_mul_of_nonneg_left pi_gt_d6.le (by linarith : 0 ≤ 1 - b), hgap]

private lemma fejerSineSum_two_lt_ten_le_small {n : ℕ} (hn : 10 ≤ n) {x : ℝ}
    (hx_lo : π / n < x) (hx175 : x ≤ 0.175 * π) : fejerSineSum 2 x < fejerSineSum n x := by
  rcases le_or_gt x (0.12 * π) with hx12 | hx12
  · have hx0 : 0 < x := lt_of_lt_of_le (by positivity [pi_pos]) hx_lo.le
    have hts := taylorSin_even_le_sin 0 (by positivity : 0 ≤ x / 2)
    simp only [mul_zero, zero_add, taylorSin_def, Finset.sum_range_succ,
      Finset.sum_range_zero] at hts; norm_num [Nat.factorial] at hts
    have hsin_lb : 0.994 * (x / 2) ≤ sin (x / 2) := by
      have : x / 2 ≤ 0.06 * 3.1416 := by nlinarith [pi_lt_d4]
      nlinarith [show (x / 2) * (1 - (x / 2) ^ 2 / 6) = x / 2 - (x / 2) ^ 3 / 6 by ring]
    have hden_lb : (1.56 : ℝ) ≤ ((n : ℝ) + 1 / 2) * sin (x / 2) := by
      nlinarith [(div_lt_iff₀' (by positivity : (0 : ℝ) < n)).mp hx_lo,
        pi_gt_d6, hx0.le, show (0 : ℝ) ≤ (n : ℝ) + 1 / 2 by positivity]
    linarith [neg_le_of_abs_le (abs_fejerSineSum_sub_le n (x := x)
        ⟨hx0, by nlinarith [pi_pos, hx12]⟩),
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1.56) hden_lb,
      antitoneOn_half_pi_sub_two ⟨hx0.le, hx12.trans (by nlinarith [pi_pos])⟩
        ⟨by positivity [pi_pos], by nlinarith [pi_pos]⟩ hx12,
      fejerSineSum_two_mul_pi_le 0.12 0.711, pi_gt_d6]
  · exact if hx145 : x ≤ 0.145 * π then h_sub_rem_pos hn 0.12 0.145 0.187 0.836 hx12.le hx145
    else if hx165 : x ≤ 0.165 * π then
      h_sub_rem_pos hn 0.145 0.165 0.225 0.927 (le_of_not_ge hx145) hx165
    else h_sub_rem_pos hn 0.165 0.175 0.256 0.969 (le_of_not_ge hx165) hx175

private lemma sin_pi_nn_23 {u : ℝ} (h2 : 2 ≤ u) (h3 : u ≤ 3) : 0 ≤ sin (u * π) := by
  rw [show u * π = (u - 2) * π + 2 * π by ring, sin_periodic]
  exact sin_nonneg_of_nonneg_of_le_pi (by nlinarith [pi_pos]) (by nlinarith [pi_pos])

private lemma sin_pi_ge_sub_two (u a : ℝ) (ha : a ≤ u := by linarith) (h3 : u ≤ 3 := by linarith)
    (ha2 : a ≤ 2 := by norm_num) : -((2 - a) * 3.1416) ≤ sin (u * π) := by
  rcases le_or_gt u 2 with hu2 | hu2
  · rw [show u * π = 2 * π - (2 - u) * π by ring, sin_two_pi_sub]
    nlinarith [sin_le (by nlinarith [pi_pos] : 0 ≤ (2 - u) * π), pi_lt_d4]
  · nlinarith [sin_pi_nn_23 hu2.le h3]

private lemma fejerSineSum_two_lt_ten_le_hi {n : ℕ} (hn : 10 ≤ n) {x : ℝ}
    (hx_lo : 0.175 * π < x) (hx_hi : x < π * fejerLambda) :
    fejerSineSum 2 x < fejerSineSum n x := by
  set t := x / π; have hx_eq : π * t = x := by dsimp [t]; field_simp [pi_pos.ne']
  have ht_lo : (0.175 : ℝ) < t := (lt_div_iff₀ pi_pos).mpr (by linarith)
  have ht_hi : t < fejerLambda := (div_lt_iff₀ pi_pos).mpr (by linarith)
  have ht_ub : t < 0.207686 := ht_hi.trans fejerLambda_bounds.2
  have hsx (k : ℕ) (m : ℝ) (hm : (k : ℝ) + 1 = m := by norm_num) :
      fejerSineSum (k + 1) x = fejerSineSum k x + sin (m * t * π) / m := by
    rw [fejerSineSum_succ, ← hx_eq, hm]; congr 3; ring
  have hnn (k : ℝ) (hk0 : 0 < k) (h2 : 2 ≤ k * t) (h3 : k * t ≤ 3) :
      0 ≤ sin (k * t * π) / k := div_nonneg (sin_pi_nn_23 h2 h3) hk0.le
  have d9_lb {t₀ L : ℝ} (h0 : 1 / 9 ≤ t₀) (h1 : t₀ ≤ 0.200) (ht_le : t ≤ t₀)
      (hL : L ≤ fejerSineSum 9 (π * t₀) - fejerSineSum 2 (π * t₀)) :
      L ≤ fejerSineSum 9 x - fejerSineSum 2 x := by
    rw [← hx_eq]; exact hL.trans (strictAntiOn_fejerSineSum_nine_sub_two.antitoneOn
      ⟨by linarith, (ht_le.trans h1).trans (by norm_num)⟩ ⟨h0, h1.trans (by norm_num)⟩ ht_le)
  have hsum_nn {a b : ℕ} (h2 : 2 ≤ (a : ℝ) * t) (h3 : (b : ℝ) * t ≤ 3) (hb : n ≤ b) :
      0 ≤ ∑ k ∈ Finset.Icc a n, sin ((k : ℝ) * x) / k := Finset.sum_nonneg fun k hk ↦ by
    rw [Finset.mem_Icc] at hk; rw [← hx_eq, show (k : ℝ) * (π * t) = (k : ℝ) * t * π by ring]
    exact hnn k (by nlinarith [ht_lo, (by exact_mod_cast hk.1 : (a : ℝ) ≤ k)])
      (by nlinarith [(by exact_mod_cast hk.1 : (a : ℝ) ≤ k)])
      (by nlinarith [(by exact_mod_cast hk.2.trans hb : (k : ℝ) ≤ b)])
  rcases le_or_gt t (3 / 16 : ℝ) with ht1875 | ht1875
  · rcases le_or_gt 12 n with hn12 | hn11
    · exact h_sub_rem_pos hn12 0.175 0.1875 0.271 1.018 hx_lo.le (by nlinarith [pi_pos])
    · have h_at : 0.11 ≤ fejerSineSum 9 (π * (3 / 16)) - fejerSineSum 2 (π * (3 / 16)) := by
        rw [d9_quad, show (5 * (3 / 16 : ℝ) - 1) * π = -((1 / 16 : ℝ) * π) by ring, sin_neg,
          show (2 - 8 * (3 / 16 : ℝ)) * π = π / 2 by ring, sin_pi_div_two]; norm_num
        linarith [sin_mul_pi_ge_of_Icc (7 / 16) (7 / 16) 0.941 ⟨le_rfl, le_rfl⟩,
          sin_mul_pi_ge_of_Icc (1 / 4) (1 / 4) 0.704 ⟨le_rfl, le_rfl⟩,
          sin_mul_pi_ge_of_Icc (1 / 16) (1 / 16) 0.195 ⟨le_rfl, le_rfl⟩,
          sin_mul_pi_hi5 (5 / 16) 0.832,
          sin_le (x := (1 / 8 : ℝ) * π) (by positivity), pi_lt_d4]
      rw [← sub_pos]; rcases (by omega : n = 10 ∨ n = 11) with rfl | rfl <;>
        [rw [hsx 9 10]; rw [hsx 10 11, hsx 9 10]] <;>
        linarith [d9_lb (by norm_num) (by norm_num) ht1875 h_at,
          sin_pi_ge_sub_two (10 * t) 1.75, sin_pi_ge_sub_two (11 * t) 1.925]
  rcases le_or_gt t 0.200 with ht200 | ht200
  · rcases le_or_gt 15 n with hn15 | hn14
    · exact h_sub_rem_pos hn15 0.1875 0.200 0.290 1.064 (by nlinarith [pi_pos])
        (by nlinarith [pi_pos])
    · have hd9_200 : 0.043 ≤ fejerSineSum 9 (π * 0.200) - fejerSineSum 2 (π * 0.200) := by
        rw [d9_quad]; norm_num [sin_zero]
        linarith [sin_mul_pi_ge_of_Icc (2 / 5) (2 / 5) 0.925 ⟨le_rfl, le_rfl⟩,
          sin_le (x := (1 / 5 : ℝ) * π) (by positivity), pi_lt_d4]
      have hsub := fejerSineSum_sub_eq (a := 10) (n := n) (by omega) x
      rw [show (10 + 1 : ℕ) = 11 by rfl, hsx 9 10] at hsub; rw [← sub_pos]
      linarith [d9_lb (by norm_num) (by norm_num) ht200 hd9_200,
        sin_pi_ge_sub_two (10 * t) 1.875,
        hsum_nn (a := 11) (b := 14) (by norm_num; linarith) (by norm_num; linarith) (by omega)]
  · rcases le_or_gt 18 n with hn18 | hn17
    · exact h_sub_rem_pos hn18 0.200 0.207686 0.308 1.090 (by nlinarith [pi_pos])
        (by nlinarith [pi_pos])
    · have hd9 : 0 < fejerSineSum 9 x - fejerSineSum 2 x := sub_pos.mpr
        (by rw [← hx_eq]; exact fejerSineSum_two_lt_nine_of_lt_fejerLambda ⟨by linarith, ht_hi⟩)
      rcases le_or_gt n 14 with hn14 | hn15
      · rw [← sub_pos]; linarith [fejerSineSum_sub_eq (a := 9) (n := n) (by omega) x,
          hsum_nn (a := 10) (b := 14) (by norm_num; linarith) (by norm_num; linarith) hn14]
      · have hs14 : (0.191 : ℝ) < fejerSineSum 14 x - fejerSineSum 2 x := by
          have hs2 (m a b L : ℝ) (h1 : a ≤ m * t - 2 := by linarith)
              (h2 : m * t - 2 ≤ b := by linarith) (ha : 0 ≤ a := by norm_num)
              (hb : b ≤ 1 := by norm_num) (hL : L ≤ let v := min a (1 - b) * 3.14159;
                v - v ^ 3 / 6 := by norm_num) : L ≤ sin (m * t * π) := by
            rw [show m * t * π = (m * t - 2) * π + 2 * π by ring, sin_periodic]
            exact sin_mul_pi_ge_of_Icc a b L ⟨h1, h2⟩ ha hb hL
          rw [hsx 13 14, hsx 12 13, hsx 11 12, hsx 10 11, hsx 9 10]
          linarith [hnn 10 (by norm_num) (by linarith) (by linarith),
            hnn 14 (by norm_num) (by linarith) (by linarith),
            hs2 11 0.20 0.285 0.586, hs2 12 0.40 0.493 0.925, hs2 13 0.60 0.700 0.802]
        have hl (k : ℝ) := neg_one_le_sin (k * t * π)
        rcases (by omega : n = 15 ∨ n = 16 ∨ n = 17) with rfl | rfl | rfl <;> rw [← sub_pos] <;>
          [rw [hsx 14 15]; rw [hsx 15 16, hsx 14 15]; rw [hsx 16 17, hsx 15 16, hsx 14 15]] <;>
          linarith [hl 15, hl 16, hl 17]

/-- Global dominance: $s_2(x) < s_n(x)$ for $n \ge 3$ on
$(0, \pi\lambda) \cup (2\pi/3, \pi)$. -/
theorem fejerSineSum_two_lt_of_mem_lambda_or_Ioo {n : ℕ} (hn : 3 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (π * fejerLambda) ∪ Set.Ioo (2 * π / 3) π) :
    fejerSineSum 2 x < fejerSineSum n x := by
  rcases hx with ⟨hx0, hx_lam⟩ | hxR
  · rcases le_or_gt x (π / n) with hle | hgt
    · exact fejerSineSum_two_lt_of_le_pi_div hn hx0 hx_lam hle
    · have hfl : π * fejerLambda ≤ π / 4 := by nlinarith [pi_pos, fejerLambda_bounds.2]
      have hn5 : 5 ≤ n := Nat.lt_of_not_ge fun hn4 ↦ hgt.not_ge (hx_lam.le.trans (hfl.trans
        (div_le_div_of_nonneg_left pi_pos.le (by positivity) (by exact_mod_cast hn4))))
      rcases eq_or_ne n 5 with rfl | _
      · exact fejerSineSum_two_lt_five_of_mem_lambda hgt.le hx_lam
      rcases le_or_gt n 8 with hn8 | _
      · exact fejerSineSum_two_lt_six_to_eight_of_mem_lambda (by omega) hn8 hgt.le hx_lam
      rcases eq_or_ne n 9 with rfl | _
      · exact (mul_div_cancel₀ x pi_pos.ne') ▸ fejerSineSum_two_lt_nine_of_lt_fejerLambda
          ⟨div_pos hx0 pi_pos, (div_lt_iff₀ pi_pos).mpr (by linarith)⟩
      exact if hx175 : x ≤ 0.175 * π then fejerSineSum_two_lt_ten_le_small (by omega) hgt hx175
        else fejerSineSum_two_lt_ten_le_hi (by omega) (lt_of_not_ge hx175) hx_lam
  · exact fejerSineSum_two_lt_of_mem_Ioo_right hn hxR

/-- Global dominance: $s_2(x) \le s_n(x)$ for $n \ge 2$ on
$(0, \pi\lambda) \cup (2\pi/3, \pi)$. -/
theorem fejerSineSum_two_le_of_mem_lambda_or_Ioo {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (π * fejerLambda) ∪ Set.Ioo (2 * π / 3) π) :
    fejerSineSum 2 x ≤ fejerSineSum n x :=
  (eq_or_lt_of_le hn).elim (fun h ↦ h ▸ le_rfl)
    fun h ↦ (fejerSineSum_two_lt_of_mem_lambda_or_Ioo h hx).le

/-- Extended minimum bridge: $\sqrt{3}/4 \le s_n(x)$ for $n \ge 2$ and $x \in [\pi/5, 2\pi/3]$. -/
theorem sqrt_three_div_four_le_fejerSineSum_Icc_five {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (π / 5) (2 * π / 3)) : Real.sqrt 3 / 4 ≤ fejerSineSum n x := by
  rcases le_or_gt (π / 3) x with hge | hlt
  · exact sqrt_three_div_four_le_fejerSineSum hn ⟨hge, hx.2⟩
  · have hbase : ∀ y ∈ Icc (π / 5) (π / 3), Real.sqrt 3 / 4 ≤ fejerSineSum 2 y := fun y hy ↦ by
      have hs : 1 / 2 ≤ sin y := sin_pi_div_six ▸ strictMonoOn_sin.monotoneOn
        ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
        ⟨by linarith [pi_pos, hy.1], by linarith [pi_pos, hy.2]⟩ (by linarith [hy.1, pi_pos])
      have hc : 1 / 2 ≤ cos y := cos_pi_div_three ▸ strictAntiOn_cos.antitoneOn
        ⟨by linarith [pi_pos, hy.1], by linarith [hy.2, pi_pos]⟩
        ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hy.2
      rw [fejerSineSum_two]; nlinarith [show Real.sqrt 3 ≤ 3 by rw [Real.sqrt_le_iff]; norm_num]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn
    have hx' : x ∈ Icc (π / 5) (π / 3) := ⟨hx.1, hlt.le⟩; clear hx hlt
    induction m generalizing x with
    | zero => exact hbase x hx'
    | succ m ih =>
      obtain ⟨x₀, hx₀_mem, hmin, hcase⟩ := exists_isMinOn_fejerSineSum_succ (n := m + 2)
        (a := π / 5) (b := π / 3) (by positivity) (by linarith [pi_pos]) (by linarith [pi_pos])
      rcases hcase with rfl | rfl | heq
      · exact ((hbase (π / 5) (left_mem_Icc.mpr (by linarith [pi_pos]))).trans
          (fejerSineSum_two_le_of_mem_lambda_or_Ioo (by omega) (.inl ⟨by positivity [pi_pos],
            by nlinarith [pi_pos, fejerLambda_bounds.1]⟩))).trans (hmin x hx')
      · exact (sqrt_three_div_four_le_fejerSineSum (by omega)
          (left_mem_Icc.mpr (by linarith [pi_pos]))).trans (hmin x hx')
      · exact ((ih hx₀_mem).trans_eq heq.symm).trans (hmin x hx')

end Papers.arxiv_2012_01423
end
