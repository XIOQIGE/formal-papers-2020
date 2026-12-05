module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans-Joachim Boeckenhauer, Elisabet
   Burjons, Fabian Frei, Juraj Hromkovic, Henri Lotze, Peter Rossmanith, "Online Simple Knapsack
   with Reservation Costs", arXiv:2009.14043, https://arxiv.org/abs/2009.14043. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_14043.UpperLarge
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper Bound for Medium Reservation Costs (`0 < α < φ - 1`)

This module formalizes Section 2.2 (Algorithm 2 `fig:Asub`, Theorem 2 `thm:ubsmall`, Theorem 3
`thm:ubsmall2`, Lemma 4 `lem:res_size`, Lemma 5 `lem:minpack`, Lemma 6 `lem:order`, and Lemma 7
`lem:largeitems`) of Boeckenhauer, Burjons, Frei, Hromkovic, Lotze, and Rossmanith,
*Online Simple Knapsack with Reservation Costs* (`arXiv:2009.14043`). Lemma 8 (`lem:smallelements`)
is formalized in `UpperMediumSmall.lean`.

## Main definitions

* `algMedium`: Algorithm 2 (`fig:Asub`), defined as `triggerAlg α (1 / (2 + α))`.
* `smallThreshold`, `IsSmallItem`, `IsLargeItem`: the small/large item cutoff
  `(1 - α - α^2) / ((2 + α) * (1 - α))`.
* `alpha4`: the trigonometric closed form
  `1/3 + (2√7 / 3) * cos((1/3) * arccos(-1 / (2√7)) - 2π / 3) ≈ 0.445`.

## Main results

* `lem_res_size`: the total reserved size `R` of Algorithm 2 is `< 1 / ((2 + α) * (1 - α))`.
* `lem_minpack`: packing at least `1 / ((2 + α) * (1 - α))` yields competitive ratio `≤ 2 + α`.
* `lem_order`: prefix-sorting reduction preserving competitive ratio `> 2 + α`.
* `alpha4_poly`, `alpha4_bounds`, `alpha4_unique_in_Icc`: characterization of `α₄` as the unique
  root of `1 - 2α - α^2 + α^3` in `[0, 1]`.
* `lem_largeitems`: at most 1 large item before trigger for `0 < α ≤ α₄` and at most 2 for
  `α₄ < α ≤ 1/2`.
* `thm_ubsmall`: Algorithm 2 achieves competitive ratio `≤ 2 + α` for `0 < α ≤ 1/2`.
* `thm_ubsmall2`: Algorithm 2 achieves competitive ratio `≤ 2 + α` for `1/2 < α < φ - 1`.
* `algMedium_isNonrejecting`: Algorithm 2 is nonrejecting for `0 < α < φ - 1`.
-/

public section

namespace Papers.arxiv_2009_14043

/-- Algorithm 2 (`fig:Asub`, `main.tex:631-648`): threshold-trigger algorithm with threshold
`τ = 1 / (2 + α)`. -/
noncomputable def algMedium (α : ℝ) : OnlineAlgorithm :=
  triggerAlg α (1 / (2 + α))

/-- Expansion of `algMedium`. -/
theorem algMedium_eq (α : ℝ) : algMedium α = triggerAlg α (1 / (2 + α)) := by rfl

/-- The small/large item cutoff (`main.tex:790-795`):
`1 - 1 / ((2 + α) * (1 - α)) = (1 - α - α^2) / ((2 + α) * (1 - α))`. -/
noncomputable def smallThreshold (α : ℝ) : ℝ :=
  (1 - α - α ^ 2) / ((2 + α) * (1 - α))

/-- An item is small (`main.tex:789-795`) if its size is strictly less than `smallThreshold α`. -/
def IsSmallItem (α x : ℝ) : Prop :=
  x < smallThreshold α

/-- Expansion of `IsSmallItem`. -/
theorem isSmallItem_iff {α x : ℝ} : IsSmallItem α x ↔ x < smallThreshold α := by rfl

/-- An item is large (`main.tex:799-800`) if its size is at least `smallThreshold α`. -/
def IsLargeItem (α x : ℝ) : Prop :=
  smallThreshold α ≤ x

/-- The root `α₄ ≈ 0.445` of `1 - 2α - α^2 + α^3 = 0` in `(0, 1)` (`main.tex:801-807`). -/
noncomputable def alpha4 : ℝ :=
  1 / 3 + (2 * Real.sqrt 7 / 3) *
    Real.cos (Real.arccos (-1 / (2 * Real.sqrt 7)) / 3 - 2 * Real.pi / 3)

/-- Helper: `1 - α - α^2 > 0` for `0 ≤ α < φ - 1`. -/
theorem goldenRatio_quad_pos {α : ℝ} (hα0 : 0 ≤ α) (hφ : α < Real.goldenRatio - 1) :
    0 < 1 - α - α ^ 2 := by
  have h0 := goldenRatio_sub_one_sq
  have hpos : 0 < Real.goldenRatio - 1 := lt_trans (by norm_num) half_lt_goldenRatio_sub_one
  nlinarith

/-- Helper: `1 - α - α^2 ≥ 0` for `0 ≤ α ≤ φ - 1`. -/
theorem goldenRatio_quad_nonneg_le {α : ℝ} (hα0 : 0 ≤ α) (hφ : α ≤ Real.goldenRatio - 1) :
    0 ≤ 1 - α - α ^ 2 := by
  have h0 := goldenRatio_sub_one_sq
  have hpos : 0 < Real.goldenRatio - 1 := lt_trans (by norm_num) half_lt_goldenRatio_sub_one
  nlinarith

/-- Equation (`equ:smallitems`, `main.tex:790-795`):
`smallThreshold α = 1 - 1 / ((2 + α) * (1 - α))`. -/
theorem smallThreshold_eq_one_sub {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    smallThreshold α = 1 - 1 / ((2 + α) * (1 - α)) := by
  unfold smallThreshold
  have h1α : (1 : ℝ) - α ≠ 0 := ne_of_gt (sub_pos.mpr hα1)
  have h2α : (2 : ℝ) + α ≠ 0 := by linarith
  field_simp
  ring

/-- `smallThreshold α > 0` for `0 ≤ α < φ - 1`. -/
theorem smallThreshold_pos {α : ℝ} (hα0 : 0 ≤ α) (hφ : α < Real.goldenRatio - 1) :
    0 < smallThreshold α := by
  unfold smallThreshold
  have hα1 : α < 1 := by linarith [Real.goldenRatio_lt_two]
  exact div_pos (goldenRatio_quad_pos hα0 hφ) (mul_pos (by linarith) (sub_pos.mpr hα1))

/-- Additivity of `packingSum` over disjoint index sets. -/
theorem packingSum_union (xs : List ℝ) {S T : Finset (Fin xs.length)} (hdisj : Disjoint S T) :
    packingSum xs (S ∪ T) = packingSum xs S + packingSum xs T := by
  rw [packingSum_eq_sum, packingSum_eq_sum, packingSum_eq_sum, Finset.sum_union hdisj]

/-- Lemma 4 (`lem:res_size`, `main.tex:657-660`): For Algorithm 2 (`fig:Asub`), the total reserved
size `R` is strictly less than `1 / ((2 + α) * (1 - α))`. -/
theorem lem_res_size {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {xs : List ℝ} (hxs : ValidInstance xs) :
    (algMedium α).reservedSum xs < 1 / ((2 + α) * (1 - α)) := by
  have hτ : 0 < 1 / (2 + α) := div_pos one_pos (by linarith)
  have h := triggerAlg_reservedSum_lt hα0 hα1 hτ hxs
  rw [div_div] at h
  exact h

/-- Lemma 5 (`lem:minpack`, `main.tex:682-686`): If Algorithm 2 (`fig:Asub`) packs at least
`1 / ((2 + α) * (1 - α))` into the knapsack, then its competitive ratio on `xs` is at most
`2 + α`. -/
theorem lem_minpack {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {xs : List ℝ} (hxs : ValidInstance xs)
    (hpack : 1 / ((2 + α) * (1 - α)) ≤ (algMedium α).finalPackedSum xs) :
    optGain xs ≤ (2 + α) * (algMedium α).gain α xs := by
  have hR : (algMedium α).reservedSum xs < 1 / ((2 + α) * (1 - α)) :=
    lem_res_size hα0 hα1 hxs
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h2α : 0 < 2 + α := by linarith
  have hgain : 1 / (2 + α) ≤ (algMedium α).gain α xs := by
    rw [OnlineAlgorithm.gain_eq]
    have hcalc : (1 - α) * (1 / ((2 + α) * (1 - α))) = 1 / (2 + α) := by
      field_simp
    nlinarith
  have hopt : optGain xs ≤ 1 := optGain_le_one xs
  have hmul : 1 ≤ (2 + α) * (algMedium α).gain α xs := by
    have h1 : (2 + α) * (1 / (2 + α)) = 1 := by field_simp
    nlinarith
  linarith

/-- Lemma 6 (`lem:order`, `main.tex:704-712`): If `xs` triggers Algorithm 2 at `k` and has
competitive ratio strictly larger than `2 + α`, then permuting the first `k` items into decreasing
order yields a valid instance triggering at `k` with competitive ratio strictly larger than
`2 + α`. -/
theorem lem_order {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {xs : List ℝ} (hxs : ValidInstance xs) {k : Fin xs.length}
    (htrig : IsTriggerAt α (1 / (2 + α)) xs k)
    (hbad : (2 + α) * (algMedium α).gain α xs < optGain xs) :
    ∃ (ys : List ℝ) (hlen : ys.length = xs.length),
      ValidInstance ys ∧
      (ys.take k.val).Perm (xs.take k.val) ∧
      ys.drop k.val = xs.drop k.val ∧
      (∀ i j : Fin ys.length, i.val < j.val → j.val < k.val → ys[j] ≤ ys[i]) ∧
      IsTriggerAt α (1 / (2 + α)) ys ⟨k.val, hlen.symm ▸ k.isLt⟩ ∧
      (2 + α) * (algMedium α).gain α ys < optGain ys := by
  obtain ⟨ys, hlen, hys, hperm, hdrop, hdec, htrig_y, hgain_y, hopt_y⟩ :=
    triggerAlg_sort_prefix hα0 hα1.le hxs htrig
  refine ⟨ys, hlen, hys, hperm, hdrop, hdec, htrig_y, ?_⟩
  unfold algMedium at hbad ⊢
  rw [hgain_y, hopt_y]
  exact hbad

/-! ### Characterization of `α₄` (`main.tex:801-807`) -/

/-- Triple-angle identity `cos (3 * θ) = 4 * cos θ ^ 3 - 3 * cos θ`. -/
private theorem real_cos_three_mul (θ : ℝ) :
    Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := by
  have h1 : 3 * θ = 2 * θ + θ := by ring
  rw [h1, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
  have hsq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have hr : (2 * Real.cos θ ^ 2 - 1) * Real.cos θ - 2 * Real.sin θ * Real.cos θ * Real.sin θ =
      (2 * Real.cos θ ^ 2 - 1) * Real.cos θ - 2 * Real.cos θ * Real.sin θ ^ 2 := by ring
  rw [hr, hsq]
  ring

/-- `alpha4` satisfies the defining cubic equation `1 - 2α - α^2 + α^3 = 0` (`main.tex:801-807`). -/
theorem alpha4_poly : 1 - 2 * alpha4 - alpha4 ^ 2 + alpha4 ^ 3 = 0 := by
  unfold alpha4
  set s := Real.sqrt 7
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hs_ge : (1 : ℝ) ≤ s := by
    have : (1 : ℝ) ^ 2 ≤ s ^ 2 := by linarith
    nlinarith
  have harg_ge : -1 ≤ -1 / (2 * s) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have harg_le : -1 / (2 * s) ≤ 1 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  set θ := Real.arccos (-1 / (2 * s)) / 3 - 2 * Real.pi / 3
  have h3θ : 3 * θ = Real.arccos (-1 / (2 * s)) - 2 * Real.pi := by ring
  have hcos3 : Real.cos (3 * θ) = -1 / (2 * s) := by
    rw [h3θ, Real.cos_sub_two_pi, Real.cos_arccos harg_ge harg_le]
  have hcubic : 4 * Real.cos θ ^ 3 - 3 * Real.cos θ = -1 / (2 * s) := by
    rw [← real_cos_three_mul θ, hcos3]
  have hclear : 8 * s * Real.cos θ ^ 3 - 6 * s * Real.cos θ + 1 = 0 := by
    have hmul := congrArg (fun t => 2 * s * t) hcubic
    have hne : (2 : ℝ) * s ≠ 0 := by linarith
    have hrhs : 2 * s * (-1 / (2 * s)) = -1 := by field_simp
    rw [hrhs] at hmul
    linarith
  set c := Real.cos θ
  have h27 : 27 * (1 - 2 * (1 / 3 + 2 * s / 3 * c) - (1 / 3 + 2 * s / 3 * c) ^ 2 +
      (1 / 3 + 2 * s / 3 * c) ^ 3) =
      8 * s ^ 3 * c ^ 3 - 42 * s * c + 7 := by ring
  have hs3 : s ^ 3 = 7 * s := by nlinarith
  rw [hs3] at h27
  linarith

/-- The cubic `p(x) = 1 - 2x - x^2 + x^3` is strictly decreasing on `[0, 1]`. -/
theorem cubic_alpha4_strictAnti {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hxy : x < y) :
    1 - 2 * y - y ^ 2 + y ^ 3 < 1 - 2 * x - x ^ 2 + x ^ 3 := by
  have hfac : (1 - 2 * x - x ^ 2 + x ^ 3) - (1 - 2 * y - y ^ 2 + y ^ 3) =
      (y - x) * (2 + x + y - x ^ 2 - x * y - y ^ 2) := by ring
  have hpos : 0 < 2 + x + y - x ^ 2 - x * y - y ^ 2 := by nlinarith
  nlinarith

/-- `alpha4` lies strictly in `(0.445, 0.446)` (in particular in `(0, 1/2)`). -/
theorem alpha4_bounds : (0.445 : ℝ) < alpha4 ∧ alpha4 < 0.446 := by
  set s := Real.sqrt 7
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hs_ge : (1 : ℝ) ≤ s := by nlinarith
  have hs_lt3 : s < 3 := by nlinarith
  have harg_gt : -1 < -1 / (2 * s) := by
    rw [lt_div_iff₀ (by linarith)]
    nlinarith
  have harg_lt : -1 / (2 * s) < 0 := div_neg_of_neg_of_pos (by norm_num) (by linarith)
  set φ₀ := Real.arccos (-1 / (2 * s))
  have hφ_gt : Real.pi / 2 < φ₀ := by
    rw [← Real.arccos_zero]
    exact Real.arccos_lt_arccos harg_gt.le harg_lt (by norm_num)
  have hφ_lt : φ₀ < Real.pi := Real.arccos_lt_pi.mpr harg_gt
  set θ := φ₀ / 3 - 2 * Real.pi / 3
  have hnegθ_gt : Real.pi / 3 < -θ := by dsimp only [θ]; linarith
  have hnegθ_lt : -θ < Real.pi / 2 := by dsimp only [θ]; linarith
  have hcos_pos : 0 < Real.cos θ := by
    rw [← Real.cos_neg]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hnegθ_lt⟩
  have hcos_lt_half : Real.cos θ < 1 / 2 := by
    rw [← Real.cos_neg, ← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hnegθ_gt
  have hα_gt_third : (1 : ℝ) / 3 < alpha4 := by
    unfold alpha4
    have : 0 < 2 * s / 3 * Real.cos θ := mul_pos (by positivity) hcos_pos
    linarith
  have hα_lt_four_thirds : alpha4 < 4 / 3 := by
    unfold alpha4
    have : 2 * s / 3 * Real.cos θ < 1 := by nlinarith
    linarith
  -- For all x ∈ [1/2, 4/3], 1 - 2x - x^2 + x^3 ≤ -1/8 < 0, hence alpha4 < 1/2
  have hα_lt_half : alpha4 < 1 / 2 := by
    by_contra hge
    push Not at hge
    have hpoly := alpha4_poly
    have hfac : 1 - 2 * alpha4 - alpha4 ^ 2 + alpha4 ^ 3 =
        (alpha4 - 1 / 2) * (alpha4 ^ 2 - alpha4 / 2 - 9 / 4) - 1 / 8 := by ring
    have hneg : alpha4 ^ 2 - alpha4 / 2 - 9 / 4 < 0 := by nlinarith
    nlinarith
  have h0 : 0 ≤ alpha4 := by linarith
  have h1 : alpha4 ≤ 1 := by linarith
  have hpoly := alpha4_poly
  constructor
  · by_contra hle
    push Not at hle
    have hcmp : 1 - 2 * (0.445 : ℝ) - 0.445 ^ 2 + 0.445 ^ 3 ≤
        1 - 2 * alpha4 - alpha4 ^ 2 + alpha4 ^ 3 := by
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact (cubic_alpha4_strictAnti h0 h1 (by norm_num) (by norm_num) hlt).le
      · rw [heq]
    norm_num at hcmp
    linarith
  · by_contra hge
    push Not at hge
    have hcmp : 1 - 2 * alpha4 - alpha4 ^ 2 + alpha4 ^ 3 ≤
        1 - 2 * (0.446 : ℝ) - 0.446 ^ 2 + 0.446 ^ 3 := by
      rcases lt_or_eq_of_le hge with hlt | heq
      · exact (cubic_alpha4_strictAnti (by norm_num) (by norm_num) h0 h1 hlt).le
      · rw [heq]
    norm_num at hcmp
    linarith

/-- `alpha4` is the unique root of `1 - 2α - α^2 + α^3 = 0` in `[0, 1]`. -/
theorem alpha4_unique_in_Icc {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (hroot : 1 - 2 * α - α ^ 2 + α ^ 3 = 0) : α = alpha4 := by
  have hb := alpha4_bounds
  rcases lt_trichotomy α alpha4 with hlt | heq | hgt
  · have := cubic_alpha4_strictAnti h0 h1 (by linarith) (by linarith) hlt
    linarith [alpha4_poly]
  · exact heq
  · have := cubic_alpha4_strictAnti (by linarith) (by linarith) h0 h1 hgt
    linarith [alpha4_poly]

/-- Witness that `1 - 2α - α^2 + α^3 = 0` also has a second positive real root `> 1`
(specifically `1/3 + (2√7 / 3) * cos((1/3) * arccos(-1 / (2√7))) ≈ 1.8019`). -/
theorem cubic_alpha4_second_pos_root :
    ∃ β : ℝ, 1 < β ∧ 1 - 2 * β - β ^ 2 + β ^ 3 = 0 := by
  set s := Real.sqrt 7
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hs_ge : (2 : ℝ) < s := by nlinarith
  have harg_gt : -1 < -1 / (2 * s) := by
    rw [lt_div_iff₀ (by linarith)]
    nlinarith
  have harg_lt : -1 / (2 * s) < 0 := div_neg_of_neg_of_pos (by norm_num) (by linarith)
  set φ₀ := Real.arccos (-1 / (2 * s))
  have hφ_gt : 0 < φ₀ := Real.arccos_pos.mpr (by linarith)
  have hφ_lt : φ₀ < Real.pi := Real.arccos_lt_pi.mpr harg_gt
  set θ := φ₀ / 3
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  have hθ_lt : θ < Real.pi / 3 := by dsimp only [θ]; linarith
  refine ⟨1 / 3 + (2 * s / 3) * Real.cos θ, ?_, ?_⟩
  · have hcos_gt : 1 / 2 < Real.cos θ := by
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos
        ⟨by linarith, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ_lt
    nlinarith
  · have h3θ : 3 * θ = φ₀ := by ring
    have hcos3 : Real.cos (3 * θ) = -1 / (2 * s) := by
      rw [h3θ, Real.cos_arccos harg_gt.le (by linarith)]
    have hcubic : 4 * Real.cos θ ^ 3 - 3 * Real.cos θ = -1 / (2 * s) := by
      rw [← real_cos_three_mul θ, hcos3]
    have hclear : 8 * s * Real.cos θ ^ 3 - 6 * s * Real.cos θ + 1 = 0 := by
      have hmul := congrArg (fun t => 2 * s * t) hcubic
      have hne : (2 : ℝ) * s ≠ 0 := by linarith
      have hrhs : 2 * s * (-1 / (2 * s)) = -1 := by field_simp
      rw [hrhs] at hmul
      linarith
    set c := Real.cos θ
    have h27 : 27 * (1 - 2 * (1 / 3 + 2 * s / 3 * c) - (1 / 3 + 2 * s / 3 * c) ^ 2 +
        (1 / 3 + 2 * s / 3 * c) ^ 3) =
        8 * s ^ 3 * c ^ 3 - 42 * s * c + 7 := by ring
    have hs3 : s ^ 3 = 7 * s := by nlinarith
    rw [hs3] at h27
    linarith

/-- Witness that `2 - 4α - α^2 + 2α^3 = 0` (`main.tex:861-864`) also has a second positive root
`√2 > 1` besides `1/2`. -/
theorem cubic_half_second_pos_root :
    1 < Real.sqrt 2 ∧ 2 - 4 * Real.sqrt 2 - (Real.sqrt 2) ^ 2 + 2 * (Real.sqrt 2) ^ 3 = 0 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨by nlinarith, ?_⟩
  have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by nlinarith
  linarith

/-- On `[0, 1]`, `0 ≤ 1 - 2α - α^2 + α^3` holds whenever `α ≤ alpha4`. -/
theorem cubic_alpha4_nonneg {α : ℝ} (h0 : 0 ≤ α) (hα : α ≤ alpha4) :
    0 ≤ 1 - 2 * α - α ^ 2 + α ^ 3 := by
  have hb := alpha4_bounds
  rcases lt_or_eq_of_le hα with hlt | rfl
  · have := cubic_alpha4_strictAnti h0 (by linarith) (by linarith) (by linarith) hlt
    linarith [alpha4_poly]
  · linarith [alpha4_poly]

/-! ### Lemma 7 (`lem:largeitems`) and Greedy Small-Item Packing -/

/-- Prefix lower bound on a decreasing list: if `xs[0] ≥ … ≥ xs[i]`, then
`i * xs[i] ≤ (xs.take i).sum`. -/
private theorem mul_le_take_sum_of_decreasing {xs : List ℝ} {i : ℕ} (hi : i < xs.length)
    (hdec : ∀ a b : Fin xs.length, a.val < b.val → b.val ≤ i → xs[b] ≤ xs[a]) :
    (i : ℝ) * xs[i]'hi ≤ (xs.take i).sum := by
  have hlen : (xs.take i).length = i := by simp [List.length_take]; omega
  rw [← packingSum_univ, packingSum_eq_sum]
  have hcard : (Finset.univ : Finset (Fin (xs.take i).length)).card = i := by
    simp [hlen]
  have hconst : (i : ℝ) * xs[i]'hi =
      ∑ _j : Fin (xs.take i).length, xs[i]'hi := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
  rw [hconst]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj_lt : j.val < i := by omega
  have hget : (xs.take i)[j] = xs[j.val]'(by omega) := by
    simp [Fin.getElem_fin, List.getElem_take]
  rw [hget]
  exact hdec ⟨j.val, by omega⟩ ⟨i, hi⟩ hj_lt le_rfl

/-- Number of large items among the first `k` elements of `xs`. -/
noncomputable def largeCountBefore (α : ℝ) (xs : List ℝ) (k : ℕ) : ℕ :=
  by
    classical
    exact ((Finset.univ : Finset (Fin xs.length)).filter
      fun i => i.val < k ∧ IsLargeItem α xs[i]).card

/-- If `m < largeCountBefore α xs k` on a decreasing prefix of length `k`, then `m < k` and
`xs[m]` is a large item. -/
private theorem isLargeItem_of_lt_largeCountBefore {α : ℝ} {xs : List ℝ} {k : Fin xs.length}
    (hdec : ∀ i j : Fin xs.length, i.val < j.val → j.val < k.val → xs[j] ≤ xs[i])
    {m : ℕ} (hm : m < largeCountBefore α xs k.val) :
    ∃ hmk : m < k.val, IsLargeItem α (xs[m]'(lt_trans hmk k.isLt)) := by
  classical
  set S : Finset (Fin xs.length) :=
    Finset.univ.filter fun i => i.val < k.val ∧ IsLargeItem α xs[i]
  have hcard : m < S.card := by simpa [largeCountBefore, S] using hm
  have hex : ∃ j ∈ S, m ≤ j.val := by
    by_contra hall
    push Not at hall
    have hsub : S.image Fin.val ⊆ Finset.range m := by
      intro n hn
      obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_range.mpr (hall j hjS)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at hle
    omega
  obtain ⟨j, hjS, hmj⟩ := hex
  have hj_lt : j.val < k.val := (Finset.mem_filter.mp hjS).2.1
  have hj_large : IsLargeItem α xs[j] := (Finset.mem_filter.mp hjS).2.2
  have hmk : m < k.val := lt_of_le_of_lt hmj hj_lt
  refine ⟨hmk, ?_⟩
  rcases lt_or_eq_of_le hmj with hlt | heq
  · have hle := hdec ⟨m, lt_trans hmk k.isLt⟩ j hlt hj_lt
    exact le_trans hj_large hle
  · have hfin : (⟨m, lt_trans hmk k.isLt⟩ : Fin xs.length) = j := Fin.ext heq
    have hget : xs[m]'(lt_trans hmk k.isLt) = xs[j] := by
      simpa [Fin.getElem_fin] using congrArg (fun r : Fin xs.length => xs[r]) hfin
    rw [hget]
    exact hj_large

/-- Lemma 7 (`lem:largeitems`, `main.tex:809-816`): In any sequence with decreasing prefix before
Algorithm 2 triggers at `k`, there is at most one large item before `k` when `0 < α ≤ α₄`, and
at most two large items before `k` when `α₄ < α ≤ 1/2` (in fact for all `0 < α ≤ 1/2`). -/
theorem lem_largeitems {α : ℝ} {xs : List ℝ} {k : Fin xs.length}
    (htrig : IsTriggerAt α (1 / (2 + α)) xs k)
    (hdec : ∀ i j : Fin xs.length, i.val < j.val → j.val < k.val → xs[j] ≤ xs[i]) :
    (0 < α ∧ α ≤ alpha4 → largeCountBefore α xs k.val ≤ 1) ∧
    (alpha4 < α ∧ α ≤ 1 / 2 → largeCountBefore α xs k.val ≤ 2) := by
  have hbound_le_half : ∀ (hα0 : 0 < α) (hαh : α ≤ 1 / 2), largeCountBefore α xs k.val ≤ 2 := by
    intro hα0 hαh
    by_contra hgt
    push Not at hgt
    obtain ⟨h2k, h2large⟩ := isLargeItem_of_lt_largeCountBefore hdec hgt
    have h2len : 2 < xs.length := lt_trans h2k k.isLt
    have hnot2 : xs[2]'h2len + (1 - α) * (xs.take 2).sum < 1 / (2 + α) := by
      have := (isTriggerAt_iff.mp htrig).1 ⟨2, h2len⟩ h2k
      simpa using this
    have hsum2 : (2 : ℝ) * xs[2]'h2len ≤ (xs.take 2).sum := by
      have h := mul_le_take_sum_of_decreasing h2len
        (fun a b hab hb => hdec a b hab (lt_of_le_of_lt hb h2k))
      simpa using h
    have h1α : 0 < 1 - α := by linarith
    have h2α : 0 < 2 + α := by linarith
    have hupper : (3 - 2 * α) * xs[2]'h2len < 1 / (2 + α) := by nlinarith
    have hlower : smallThreshold α ≤ xs[2]'h2len := h2large
    unfold smallThreshold at hlower
    have hmul_upper : (3 - 2 * α) * ((1 - α - α ^ 2) / ((2 + α) * (1 - α))) < 1 / (2 + α) := by
      nlinarith
    have hclear : (3 - 2 * α) * (1 - α - α ^ 2) < 1 - α := by
      have hpos : 0 < (2 + α) * (1 - α) := mul_pos h2α h1α
      have h1 : (2 + α) * (1 - α) *
          ((3 - 2 * α) * ((1 - α - α ^ 2) / ((2 + α) * (1 - α)))) =
          (3 - 2 * α) * (1 - α - α ^ 2) := by field_simp
      have h2 : (2 + α) * (1 - α) * (1 / (2 + α)) = 1 - α := by field_simp
      nlinarith
    have hpoly : (3 - 2 * α) * (1 - α - α ^ 2) - (1 - α) = (1 - 2 * α) * (2 - α ^ 2) := by ring
    have hnn : 0 ≤ (1 - 2 * α) * (2 - α ^ 2) := mul_nonneg (by linarith) (by nlinarith)
    linarith
  refine ⟨fun ⟨hα0, hα4⟩ => ?_, fun ⟨hα4, hαh⟩ => ?_⟩
  · by_contra hgt
    push Not at hgt
    obtain ⟨h1k, h1large⟩ := isLargeItem_of_lt_largeCountBefore hdec hgt
    have h1len : 1 < xs.length := lt_trans h1k k.isLt
    have hnot1 : xs[1]'h1len + (1 - α) * (xs.take 1).sum < 1 / (2 + α) := by
      have := (isTriggerAt_iff.mp htrig).1 ⟨1, h1len⟩ h1k
      simpa using this
    have hsum1 : (1 : ℝ) * xs[1]'h1len ≤ (xs.take 1).sum := by
      have h := mul_le_take_sum_of_decreasing h1len
        (fun a b hab hb => hdec a b hab (lt_of_le_of_lt hb h1k))
      simpa using h
    have hb := alpha4_bounds
    have h1α : 0 < 1 - α := by linarith
    have h2α : 0 < 2 + α := by linarith
    have hupper : (2 - α) * xs[1]'h1len < 1 / (2 + α) := by nlinarith
    have hlower : smallThreshold α ≤ xs[1]'h1len := h1large
    unfold smallThreshold at hlower
    have hmul_upper : (2 - α) * ((1 - α - α ^ 2) / ((2 + α) * (1 - α))) < 1 / (2 + α) := by
      nlinarith
    have hclear : (2 - α) * (1 - α - α ^ 2) < 1 - α := by
      have hpos : 0 < (2 + α) * (1 - α) := mul_pos h2α h1α
      have h1 : (2 + α) * (1 - α) *
          ((2 - α) * ((1 - α - α ^ 2) / ((2 + α) * (1 - α)))) =
          (2 - α) * (1 - α - α ^ 2) := by field_simp
      have h2 : (2 + α) * (1 - α) * (1 / (2 + α)) = 1 - α := by field_simp
      nlinarith
    have hpoly : (2 - α) * (1 - α - α ^ 2) - (1 - α) = 1 - 2 * α - α ^ 2 + α ^ 3 := by ring
    have hnn := cubic_alpha4_nonneg hα0.le hα4
    linarith
  · exact hbound_le_half (lt_trans (by linarith [alpha4_bounds.1]) hα4) hαh

/-- Greedy small-item extension: starting from a feasible base packing `B` and a disjoint set `S`
of items each `< δ`, we can extend `B` inside `B ∪ S` to a feasible packing `P` that either
includes all of `S` (`P = B ∪ S`) or exceeds `1 - δ`. -/
theorem exists_greedy_extend_small {tk : List ℝ} {δ : ℝ}
    {B S : Finset (Fin tk.length)} (hdisj : Disjoint B S)
    (hB : packingSum tk B ≤ 1) (hS : ∀ j ∈ S, tk[j] < δ) :
    ∃ P : Finset (Fin tk.length),
      B ⊆ P ∧ P ⊆ B ∪ S ∧ packingSum tk P ≤ 1 ∧
      (P = B ∪ S ∨ 1 - δ < packingSum tk P) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨B, Finset.Subset.rfl, by simp, hB, Or.inl (by simp)⟩
  | @insert a S' ha ih =>
    have hdisj' : Disjoint B S' :=
      Finset.disjoint_of_subset_right (Finset.subset_insert a S') hdisj
    have hS' : ∀ j ∈ S', tk[j] < δ := fun j hj => hS j (Finset.mem_insert_of_mem hj)
    obtain ⟨P', hBP', hP'sub, hP'le, hP'case⟩ := ih hdisj' hS'
    rcases hP'case with rfl | hgt
    · by_cases hfit : packingSum tk (B ∪ S') + tk[a] ≤ 1
      · have ha_not : a ∉ B ∪ S' := by
          rw [Finset.mem_union, not_or]
          exact ⟨fun haB => Finset.disjoint_left.mp hdisj haB (Finset.mem_insert_self a S'), ha⟩
        refine ⟨insert a (B ∪ S'), ?_, ?_, ?_, Or.inl ?_⟩
        · exact Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert a _)
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact Finset.mem_union_right _ (Finset.mem_insert_self x S')
          · rcases Finset.mem_union.mp hx2 with hxB | hxS'
            · exact Finset.mem_union_left _ hxB
            · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hxS')
        · rw [packingSum_insert tk ha_not]; linarith
        · ext x
          simp only [Finset.mem_insert, Finset.mem_union]
          tauto
      · push Not at hfit
        have ha_lt : tk[a] < δ := hS a (Finset.mem_insert_self a S')
        refine ⟨B ∪ S', Finset.subset_union_left,
          Finset.union_subset_union_right (Finset.subset_insert a S'), hP'le,
          Or.inr (by linarith)⟩
    · exact ⟨P', hBP', Finset.Subset.trans hP'sub
        (Finset.union_subset_union_right (Finset.subset_insert a S')), hP'le, Or.inr hgt⟩

/-! ### Theorem 2 (`thm:ubsmall`: `0 < α ≤ 1/2`) -/

/-- Helper: if `tk` has an optimal packing sum `≥ 1 / ((2 + α) * (1 - α))` and
`R < 1 / ((2 + α) * (1 - α))`, then `optGain tk - α * R ≥ 1 / (2 + α)`. -/
theorem trigger_gain_of_pack_ge {α R P : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hR : R < 1 / ((2 + α) * (1 - α))) (hP : 1 / ((2 + α) * (1 - α)) ≤ P) :
    1 / (2 + α) ≤ P - α * R := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h2α : 0 < 2 + α := by linarith
  have hcalc : (1 - α) * (1 / ((2 + α) * (1 - α))) = 1 / (2 + α) := by field_simp
  nlinarith

/-- Core trigger gain bound for Algorithm 2 when `0 < α ≤ 1/2` (following `main.tex:869-997` via
Lemma 7 `lem_largeitems` and greedy small-item extension). -/
private theorem algMedium_trigger_gain_le_half {α : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2)
    {xs : List ℝ} (hxs : ValidInstance xs) {k : Fin xs.length}
    (htrig : IsTriggerAt α (1 / (2 + α)) xs k) :
    1 / (2 + α) ≤ (algMedium α).gain α xs := by
  classical
  have hα1 : α < 1 := by linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h2α : 0 < 2 + α := by linarith
  obtain ⟨ys, hlen, hys, _, _, hdec, htrig_y, hgain_y, _⟩ :=
    triggerAlg_sort_prefix hα0 hα1.le hxs htrig
  change 1 / (2 + α) ≤ (triggerAlg α (1 / (2 + α))).gain α xs
  rw [← hgain_y]
  set ky : Fin ys.length := ⟨k.val, hlen.symm ▸ k.isLt⟩
  rw [triggerAlg_isTriggerAt_gain hys htrig_y]
  set tk := ys.take (ky.val + 1)
  set R := (ys.take ky.val).sum
  have hR_lt : R < 1 / ((2 + α) * (1 - α)) := by
    have h1 := triggerAlg_reservedSum_lt hα0.le hα1 (div_pos one_pos h2α) hys
    rw [triggerAlg_isTriggerAt_reservedSum htrig_y, div_div] at h1
    exact h1
  have htk_len : tk.length = ky.val + 1 := by simp [tk, List.length_take]
  have htk_get : ∀ i : Fin tk.length, tk[i] = ys[i.val]'(by omega) := fun i => by
    simp [tk, Fin.getElem_fin, List.getElem_take]
  have htk_sum : tk.sum = R + ys[ky] := by
    rw [show tk = ys.take ky.val ++ [ys[ky]] from List.take_succ_eq_append_getElem ky.isLt,
      List.sum_append, List.sum_singleton]
  have htrig_ge : 1 / (2 + α) ≤ ys[ky] + (1 - α) * R := (isTriggerAt_iff.mp htrig_y).2
  have hδ : 1 - smallThreshold α = 1 / ((2 + α) * (1 - α)) := by
    rw [smallThreshold_eq_one_sub hα0.le hα1]; ring
  -- Trivial case: all items up to ky fit together in the knapsack
  by_cases hall_fit : tk.sum ≤ 1
  · have hopt_ge : tk.sum ≤ optGain tk := by
      have h1 := le_optGain (xs := tk) (S := Finset.univ) (by rw [packingSum_univ]; exact hall_fit)
      rwa [packingSum_univ] at h1
    linarith
  push Not at hall_fit
  -- Helper: if some feasible packing has sum ≥ 1 / ((2 + α) * (1 - α)), done
  have hdone_of_pack : ∀ P : Finset (Fin tk.length),
      packingSum tk P ≤ 1 → 1 / ((2 + α) * (1 - α)) ≤ packingSum tk P →
      1 / (2 + α) ≤ optGain tk - α * R := fun P hPle hPge =>
    trigger_gain_of_pack_ge hα0.le hα1 hR_lt (le_trans hPge (le_optGain hPle))
  -- Note k ≥ 1 since if k = 0 then tk.sum = ys[0] ≤ 1
  have hk_pos : 1 ≤ ky.val := by
    by_contra h0
    have hk0 : ky.val = 0 := by omega
    have hR0 : R = 0 := by simp [R, hk0]
    have hle1 : ys[ky] ≤ 1 := hys.getElem_le_one ky
    linarith
  -- By Lemma 7, largeCountBefore ≤ 2 (in fact for any 0 < α ≤ 1/2)
  have hlc_le2 : largeCountBefore α ys ky.val ≤ 2 := by
    have h := lem_largeitems htrig_y hdec
    by_cases h4 : α ≤ alpha4
    · exact le_trans (h.1 ⟨hα0, h4⟩) (by omega)
    · exact h.2 ⟨lt_of_not_ge h4, hαh⟩
  -- For any j with largeCountBefore ≤ j < ky, ys[j] is small
  have hsmall_ge : ∀ j : Fin tk.length,
      largeCountBefore α ys ky.val ≤ j.val → j.val < ky.val → tk[j] < smallThreshold α := by
    intro j hjl hjk
    rw [htk_get j]
    by_contra hnot
    push Not at hnot
    have hsub : (Finset.univ.filter fun i : Fin ys.length => i.val ≤ j.val) ⊆
        (Finset.univ.filter fun i : Fin ys.length => i.val < ky.val ∧ IsLargeItem α ys[i]) := by
      intro i hi
      have hij : i.val ≤ j.val := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_le_of_lt hij hjk, ?_⟩
      rcases lt_or_eq_of_le hij with hlt | heq
      · exact le_trans hnot (hdec i ⟨j.val, by omega⟩ hlt hjk)
      · have hfin : i = ⟨j.val, by omega⟩ := Fin.ext heq
        have hget : ys[i] = ys[j.val]'(by omega) := by
          simpa [Fin.getElem_fin] using congrArg (fun r : Fin ys.length => ys[r]) hfin
        unfold IsLargeItem
        rw [hget]
        exact hnot
    have hcard_le := Finset.card_le_card hsub
    have hcard_lhs : (Finset.univ.filter fun i : Fin ys.length => i.val ≤ j.val).card =
        j.val + 1 := by
      have himg : (Finset.univ.filter fun i : Fin ys.length => i.val ≤ j.val).image Fin.val =
          Finset.range (j.val + 1) := by
        ext n
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        constructor
        · rintro ⟨i, hi, rfl⟩; omega
        · intro hn; exact ⟨⟨n, by omega⟩, Nat.le_of_lt_succ hn, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
    change _ ≤ largeCountBefore α ys ky.val at hcard_le
    omega
  -- Common index idxK
  let idxK : Fin tk.length := ⟨ky.val, by omega⟩
  have hidxK_get : tk[idxK] = ys[ky] := by simp [idxK, htk_get, Fin.getElem_fin]
  have h0len : 0 < ys.length := by omega
  have hnot0 : ys[0]'h0len < 1 / (2 + α) := by
    have := (isTriggerAt_iff.mp htrig_y).1 ⟨0, h0len⟩ hk_pos
    simpa using this
  -- Split on largeCountBefore ∈ {0, 1, 2}
  set L := largeCountBefore α ys ky.val
  have hL_cases : L = 0 ∨ L = 1 ∨ L = 2 := by omega
  rcases hL_cases with hL0 | hL1 | hL2
  · -- Case 0 large items: all j < ky are small
    let B : Finset (Fin tk.length) := {idxK}
    let S : Finset (Fin tk.length) := Finset.univ.filter fun j => j.val < ky.val
    have hdisj : Disjoint B S := by
      rw [Finset.disjoint_singleton_left]; simp [S, idxK]
    have hB : packingSum tk B ≤ 1 := by
      rw [packingSum_singleton, hidxK_get]; exact hys.getElem_le_one ky
    have hS : ∀ j ∈ S, tk[j] < smallThreshold α := fun j hj =>
      hsmall_ge j (by omega) (Finset.mem_filter.mp hj).2
    obtain ⟨P, _, _, hPle, hPcase⟩ := exists_greedy_extend_small hdisj hB hS
    rcases hPcase with rfl | hPgt
    · have huniv : B ∪ S = Finset.univ := by
        ext j; simp only [B, S, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
          Finset.mem_univ, true_and, iff_true, Fin.ext_iff, idxK]; omega
      rw [huniv, packingSum_univ] at hPle; linarith
    · rw [hδ] at hPgt; exact hdone_of_pack P hPle hPgt.le
  · -- Case 1 large item (index 0); all 1 ≤ j < ky are small
    let idx0 : Fin tk.length := ⟨0, by omega⟩
    have hidx0_get : tk[idx0] = ys[0]'h0len := by simp [idx0, htk_get]
    have hidx0_neK : idx0 ≠ idxK := by
      intro h; have := congrArg Fin.val h; simp [idx0, idxK] at this; omega
    let S : Finset (Fin tk.length) := Finset.univ.filter fun j => 1 ≤ j.val ∧ j.val < ky.val
    have hS : ∀ j ∈ S, tk[j] < smallThreshold α := fun j hj =>
      hsmall_ge j (by have := (Finset.mem_filter.mp hj).2.1; omega) (Finset.mem_filter.mp hj).2.2
    have hS_sum : packingSum tk S = R - ys[0]'h0len := by
      have hpart : ({idx0, idxK} : Finset (Fin tk.length)) ∪ S = Finset.univ := by
        ext j
        simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
          Finset.mem_univ, true_and, iff_true, Fin.ext_iff, idx0, idxK]
        have := j.isLt
        omega
      have hdisj : Disjoint ({idx0, idxK} : Finset (Fin tk.length)) S := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, idx0, idxK] at hj1
        have := (Finset.mem_filter.mp hj2).2
        omega
      have htot := packingSum_univ tk
      rw [← hpart, packingSum_union tk hdisj,
        packingSum_insert tk (by simp [hidx0_neK]), packingSum_singleton,
        hidx0_get, hidxK_get] at htot
      linarith
    have hS_nn : (0 : ℝ) ≤ R - ys[0]'h0len := by
      rw [← hS_sum]; exact packingSum_nonneg (hys.take _) S
    by_cases hfit0 : ys[0]'h0len + ys[ky] ≤ 1
    · let B : Finset (Fin tk.length) := {idx0, idxK}
      have hdisj : Disjoint B S := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [B, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, idx0, idxK] at hj1
        have := (Finset.mem_filter.mp hj2).2; omega
      have hB : packingSum tk B ≤ 1 := by
        rw [packingSum_insert tk (by simp [hidx0_neK]), packingSum_singleton, hidx0_get, hidxK_get]
        exact hfit0
      obtain ⟨P, _, _, hPle, hPcase⟩ := exists_greedy_extend_small hdisj hB hS
      rcases hPcase with rfl | hPgt
      · have huniv : B ∪ S = Finset.univ := by
          ext j
          simp only [B, S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.ext_iff, idx0, idxK]
          have := j.isLt
          omega
        rw [huniv, packingSum_univ] at hPle; linarith
      · rw [hδ] at hPgt; exact hdone_of_pack P hPle hPgt.le
    · push Not at hfit0
      let B : Finset (Fin tk.length) := {idxK}
      have hdisj : Disjoint B S := by
        rw [Finset.disjoint_singleton_left]; simp [S, idxK]
      have hB : packingSum tk B ≤ 1 := by
        rw [packingSum_singleton, hidxK_get]; exact hys.getElem_le_one ky
      obtain ⟨P, _, _, hPle, hPcase⟩ := exists_greedy_extend_small hdisj hB hS
      rcases hPcase with rfl | hPgt
      · have hPsum : packingSum tk (B ∪ S) = ys[ky] + (R - ys[0]'h0len) := by
          rw [packingSum_union tk hdisj, packingSum_singleton, hidxK_get, hS_sum]
        have hopt_ge : ys[ky] + (R - ys[0]'h0len) ≤ optGain tk := by
          rw [← hPsum]; exact le_optGain hPle
        have hcalc : (1 : ℝ) - (1 + α) * (1 / (2 + α)) = 1 / (2 + α) := by field_simp; ring
        nlinarith
      · rw [hδ] at hPgt; exact hdone_of_pack P hPle hPgt.le
  · -- Case 2 large items (indices 0 and 1); necessarily ky ≥ 2 and all 2 ≤ j < ky are small
    have hk2 : 2 ≤ ky.val := by
      obtain ⟨h1k, _⟩ := isLargeItem_of_lt_largeCountBefore hdec (by omega : 1 < L)
      omega
    have h1len : 1 < ys.length := by omega
    have h1_lt_ky : (⟨1, h1len⟩ : Fin ys.length) < ky :=
      Fin.mk_lt_mk.mpr (Nat.lt_of_lt_of_le (by norm_num) hk2)
    let y0 : ℝ := ys[0]'h0len
    let y1 : ℝ := ys[1]'h1len
    have hnot0' : y0 < 1 / (2 + α) := hnot0
    have hnot1 : y1 + (1 - α) * y0 < 1 / (2 + α) := by
      have h := (isTriggerAt_iff.mp htrig_y).1 ⟨1, h1len⟩ h1_lt_ky
      have ht1 : (ys.take 1).sum = y0 := by
        have hts := List.take_succ_eq_append_getElem h0len
        simpa [y0] using congrArg List.sum hts
      simpa [ht1, y1] using h
    have hy1_le_y0 : y1 ≤ y0 :=
      hdec ⟨0, h0len⟩ ⟨1, h1len⟩ (by norm_num) (Nat.lt_of_lt_of_le (by norm_num) hk2)
    have hy1_ub : (2 - α) * y1 < 1 / (2 + α) := by nlinarith only [hnot1, hy1_le_y0, h1α]
    let idx0 : Fin tk.length := ⟨0, by omega⟩
    let idx1 : Fin tk.length := ⟨1, by omega⟩
    have hidx0_get : tk[idx0] = y0 := by simp [idx0, htk_get, y0]
    have hidx1_get : tk[idx1] = y1 := by simp [idx1, htk_get, y1]
    have h01 : idx0 ≠ idx1 := by intro h; have := congrArg Fin.val h; simp [idx0, idx1] at this
    have h0K : idx0 ≠ idxK := by
      intro h; have := congrArg Fin.val h; simp [idx0, idxK] at this; omega
    have h1K : idx1 ≠ idxK := by
      intro h; have := congrArg Fin.val h; simp [idx1, idxK] at this; omega
    let S : Finset (Fin tk.length) := Finset.univ.filter fun j => 2 ≤ j.val ∧ j.val < ky.val
    have hS : ∀ j ∈ S, tk[j] < smallThreshold α := fun j hj =>
      hsmall_ge j (by have := (Finset.mem_filter.mp hj).2.1; omega) (Finset.mem_filter.mp hj).2.2
    have hS_sum : packingSum tk S = R - y0 - y1 := by
      have hpart : ({idx0, idx1, idxK} : Finset (Fin tk.length)) ∪ S = Finset.univ := by
        ext j
        simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
          Finset.mem_univ, true_and, iff_true, Fin.ext_iff, idx0, idx1, idxK]
        have := j.isLt
        omega
      have hdisj : Disjoint ({idx0, idx1, idxK} : Finset (Fin tk.length)) S := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, idx0, idx1, idxK] at hj1
        have := (Finset.mem_filter.mp hj2).2; omega
      have htot := packingSum_univ tk
      rw [← hpart, packingSum_union tk hdisj,
        packingSum_insert tk (by simp [h01, h0K]),
        packingSum_insert tk (by simp [h1K]), packingSum_singleton,
        hidx0_get, hidx1_get, hidxK_get] at htot
      linarith
    have hS_nn : (0 : ℝ) ≤ R - y0 - y1 := by
      rw [← hS_sum]; exact packingSum_nonneg (hys.take _) S
    -- Shared algebraic bound for subcases 2 and 4: 1 - α*y0 - (1+α)*y1 > 1 / (2+α)
    have hbound24 : 1 / (2 + α) < 1 - α * y0 - (1 + α) * y1 := by
      have h2mα : 0 < 2 - α := by linarith
      have hpos := mul_pos h2α h2mα
      suffices h : 0 < (2 + α) * (2 - α) * (1 - α * y0 - (1 + α) * y1 - 1 / (2 + α)) by
        nlinarith only [h, hpos]
      have h1 : (2 + α) * y0 < 1 := by
        have := mul_lt_mul_of_pos_left hnot0' h2α
        have hmul : (2 + α) * (1 / (2 + α)) = 1 := by field_simp
        linarith
      have h2 : (2 + α) * (2 - α) * y1 < 1 := by
        have := mul_lt_mul_of_pos_left hy1_ub h2α
        have hmul : (2 + α) * (1 / (2 + α)) = 1 := by field_simp
        nlinarith only [this, hmul]
      have hcalc : (2 + α) * (2 - α) * (1 / (2 + α)) = 2 - α := by field_simp
      have h3 : α * (2 - α) * ((2 + α) * y0) < α * (2 - α) := by
        simpa [mul_one] using mul_lt_mul_of_pos_left h1 (mul_pos hα0 h2mα)
      have h4 : (1 + α) * ((2 + α) * (2 - α) * y1) < 1 + α := by
        simpa [mul_one] using mul_lt_mul_of_pos_left h2 (by linarith : 0 < 1 + α)
      have hexp : (2 + α) * (2 - α) * (1 - α * y0 - (1 + α) * y1 - 1 / (2 + α)) =
          ((2 + α) * (2 - α) - (2 - α)) - α * (2 - α) * ((2 + α) * y0) -
            (1 + α) * ((2 + α) * (2 - α) * y1) := by
        have hsub : (2 + α) * (2 - α) * (1 / (2 + α)) = 2 - α := hcalc
        calc (2 + α) * (2 - α) * (1 - α * y0 - (1 + α) * y1 - 1 / (2 + α))
            = (2 + α) * (2 - α) - (2 + α) * (2 - α) * (1 / (2 + α)) -
                α * (2 - α) * ((2 + α) * y0) - (1 + α) * ((2 + α) * (2 - α) * y1) := by ring
          _ = ((2 + α) * (2 - α) - (2 - α)) - α * (2 - α) * ((2 + α) * y0) -
                (1 + α) * ((2 + α) * (2 - α) * y1) := by rw [hsub]
      rw [hexp]
      nlinarith only [h3, h4, hαh]
    by_cases h01K : y0 + y1 + ys[ky] ≤ 1
    · -- Subcase 1: x_1 + x_2 + x_k ≤ 1
      let B : Finset (Fin tk.length) := {idx0, idx1, idxK}
      have hdisj : Disjoint B S := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [B, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, idx0, idx1, idxK] at hj1
        have := (Finset.mem_filter.mp hj2).2; omega
      have hB : packingSum tk B ≤ 1 := by
        rw [packingSum_insert tk (by simp [h01, h0K]),
          packingSum_insert tk (by simp [h1K]), packingSum_singleton,
          hidx0_get, hidx1_get, hidxK_get]
        linarith
      obtain ⟨P, _, _, hPle, hPcase⟩ := exists_greedy_extend_small hdisj hB hS
      rcases hPcase with rfl | hPgt
      · have huniv : B ∪ S = Finset.univ := by
          ext j
          simp only [B, S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.ext_iff, idx0, idx1, idxK]
          have := j.isLt
          omega
        rw [huniv, packingSum_univ] at hPle; linarith
      · rw [hδ] at hPgt; exact hdone_of_pack P hPle hPgt.le
    · push Not at h01K
      by_cases h0K_fit : y0 + ys[ky] ≤ 1
      · -- Subcase 2: x_1 + x_2 + x_k > 1, x_1 + x_k ≤ 1
        let B : Finset (Fin tk.length) := {idx0, idxK}
        have hdisj : Disjoint B S := by
          rw [Finset.disjoint_left]; intro j hj1 hj2
          simp only [B, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, idx0, idxK] at hj1
          have := (Finset.mem_filter.mp hj2).2; omega
        have hB : packingSum tk B ≤ 1 := by
          rw [packingSum_insert tk (by simp [h0K]), packingSum_singleton, hidx0_get, hidxK_get]
          exact h0K_fit
        obtain ⟨P, _, _, hPle, hPcase⟩ := exists_greedy_extend_small hdisj hB hS
        rcases hPcase with rfl | hPgt
        · have hPsum : packingSum tk (B ∪ S) = y0 + ys[ky] + (R - y0 - y1) := by
            rw [packingSum_union tk hdisj, packingSum_insert tk (by simp [h0K]),
              packingSum_singleton, hidx0_get, hidxK_get, hS_sum]
          have hopt_ge : y0 + ys[ky] + (R - y0 - y1) ≤ optGain tk := by
            rw [← hPsum]; exact le_optGain hPle
          nlinarith only [hopt_ge, h01K, hbound24, hS_nn, h1α]
        · rw [hδ] at hPgt; exact hdone_of_pack P hPle hPgt.le
      · push Not at h0K_fit
        by_cases h1K_fit : y1 + ys[ky] ≤ 1
        · -- Subcase 3: x_1 + x_k > 1, x_2 + x_k ≤ 1
          let B : Finset (Fin tk.length) := {idx1, idxK}
          have hdisj : Disjoint B S := by
            rw [Finset.disjoint_left]; intro j hj1 hj2
            simp only [B, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, idx1, idxK] at hj1
            have := (Finset.mem_filter.mp hj2).2; omega
          have hB : packingSum tk B ≤ 1 := by
            rw [packingSum_insert tk (by simp [h1K]), packingSum_singleton, hidx1_get, hidxK_get]
            exact h1K_fit
          obtain ⟨P, _, _, hPle, hPcase⟩ := exists_greedy_extend_small hdisj hB hS
          rcases hPcase with rfl | hPgt
          · have hPsum : packingSum tk (B ∪ S) = ys[ky] + (R - y0) := by
              rw [packingSum_union tk hdisj, packingSum_insert tk (by simp [h1K]),
                packingSum_singleton, hidx1_get, hidxK_get, hS_sum]
              ring
            have hopt_ge : ys[ky] + (R - y0) ≤ optGain tk := by
              rw [← hPsum]; exact le_optGain hPle
            have hy1_nn : (0 : ℝ) ≤ y1 := hys.getElem_nonneg ⟨1, h1len⟩
            have hcalc : (1 : ℝ) - (1 + α) * (1 / (2 + α)) = 1 / (2 + α) := by field_simp; ring
            nlinarith only [hopt_ge, h0K_fit, hnot0', hS_nn, hy1_nn, h1α, hα0, hcalc]
          · rw [hδ] at hPgt; exact hdone_of_pack P hPle hPgt.le
        · push Not at h1K_fit
          -- Subcase 4: x_2 + x_k > 1
          let B : Finset (Fin tk.length) := {idxK}
          have hdisj : Disjoint B S := by
            rw [Finset.disjoint_singleton_left]; simp [S, idxK]
          have hB : packingSum tk B ≤ 1 := by
            rw [packingSum_singleton, hidxK_get]; exact hys.getElem_le_one ky
          obtain ⟨P, _, _, hPle, hPcase⟩ := exists_greedy_extend_small hdisj hB hS
          rcases hPcase with rfl | hPgt
          · have hPsum : packingSum tk (B ∪ S) = ys[ky] + (R - y0 - y1) := by
              rw [packingSum_union tk hdisj, packingSum_singleton, hidxK_get, hS_sum]
            have hopt_ge : ys[ky] + (R - y0 - y1) ≤ optGain tk := by
              rw [← hPsum]; exact le_optGain hPle
            nlinarith only [hopt_ge, h1K_fit, hbound24, hS_nn, h1α]
          · rw [hδ] at hPgt; exact hdone_of_pack P hPle hPgt.le

/-- Theorem 2 (`thm:ubsmall`, `main.tex:622-624`): Algorithm 2 (`fig:Asub`) achieves competitive
ratio at most `2 + α` for all `0 < α ≤ 1/2`. -/
theorem thm_ubsmall {α : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2) :
    IsCompetitive α (algMedium α) (2 + α) := by
  have h2α : 0 < 2 + α := by linarith
  have hα1 : α < 1 := by linarith
  rw [isCompetitive_iff]
  refine ⟨h2α, fun xs hxs => ?_⟩
  rcases noTrigger_or_exists_isTriggerAt α (1 / (2 + α)) xs with hnt | ⟨k, htrig⟩
  · have hR : (algMedium α).reservedSum xs < 1 / ((2 + α) * (1 - α)) :=
      lem_res_size hα0.le hα1 hxs
    have hsum_eq : (algMedium α).reservedSum xs = xs.sum := by
      unfold algMedium
      have hres := (triggerAlg_noTrigger_indices hnt).2
      rw [OnlineAlgorithm.reservedSum_eq, hres, packingSum_univ]
    have hsum_lt1 : xs.sum < 1 := by
      have hden : 1 < (2 + α) * (1 - α) := by nlinarith
      have h1 : 1 / ((2 + α) * (1 - α)) < 1 := (div_lt_one (by linarith)).mpr hden
      linarith
    have hgain : (algMedium α).gain α xs = (1 - α) * xs.sum :=
      triggerAlg_noTrigger_gain hxs hnt hsum_lt1.le
    have hopt : optGain xs = xs.sum := by
      refine le_antisymm (optGain_le_sum hxs) ?_
      have h1 := le_optGain (xs := xs) (S := Finset.univ)
        (by rw [packingSum_univ]; exact hsum_lt1.le)
      rwa [packingSum_univ] at h1
    have hsum_nn : 0 ≤ xs.sum := by rw [← packingSum_univ]; exact packingSum_nonneg hxs _
    have hprod : 1 ≤ (2 + α) * (1 - α) := by nlinarith
    rw [hgain, hopt]
    nlinarith only [hprod, hsum_nn]
  · have hgain := algMedium_trigger_gain_le_half hα0 hαh hxs htrig
    have hopt : optGain xs ≤ 1 := optGain_le_one xs
    have h1 : (2 + α) * (1 / (2 + α)) = 1 := by field_simp
    nlinarith

/-! ### Theorem 3 (`thm:ubsmall2`: `1/2 < α < φ - 1`) -/

/-- Case-1 algebraic bound for Algorithm 2: for any `0 ≤ α ≤ φ - 1`, if
`optGain (xs.take (m+2)) + xs[m] > 1` where `m + 1` triggers packing, then
`optGain (xs.take (m+2)) - α * (xs.take (m+1)).sum ≥ 1 / (2 + α)`. -/
private theorem algMedium_case1_bound {α : ℝ} (hα0 : 0 ≤ α) (hφ : α ≤ Real.goldenRatio - 1)
    {xs : List ℝ} (hxs : ValidInstance xs) {m : ℕ} (hk : m + 1 < xs.length)
    (htrig : IsTriggerAt α (1 / (2 + α)) xs ⟨m + 1, hk⟩)
    (hover : 1 < optGain (xs.take (m + 2)) + xs[m]'(Nat.lt_of_succ_lt hk)) :
    1 / (2 + α) ≤ optGain (xs.take (m + 2)) - α * (xs.take (m + 1)).sum := by
  have hα1 : α < 1 := by linarith [Real.goldenRatio_lt_two]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h2α : 0 < 2 + α := by linarith
  have hquad : 0 ≤ 1 - α - α ^ 2 := goldenRatio_quad_nonneg_le hα0 hφ
  have hm_lt : m < xs.length := Nat.lt_of_succ_lt hk
  have hnot_trig_m : xs[m]'hm_lt + (1 - α) * (xs.take m).sum < 1 / (2 + α) := by
    have := (isTriggerAt_iff.mp htrig).1 ⟨m, hm_lt⟩ (Nat.lt_succ_self m)
    simpa using this
  have htm_nn : 0 ≤ (xs.take m).sum := by
    rw [← packingSum_univ]; exact packingSum_nonneg (hxs.take m) _
  have hxm_lt : xs[m]'hm_lt < 1 / (2 + α) := by nlinarith
  have hR_split : (xs.take (m + 1)).sum = (xs.take m).sum + xs[m]'hm_lt := by
    rw [List.take_succ_eq_append_getElem hm_lt, List.sum_append, List.sum_singleton]
  rw [hR_split]
  set τ := 1 / (2 + α)
  have hτ : (2 + α) * τ = 1 := by simp only [τ]; field_simp
  suffices h : 0 ≤ (1 - α) * (2 + α) *
      (optGain (xs.take (m + 2)) - α * ((xs.take m).sum + xs[m]'hm_lt) - τ) by
    nlinarith
  have h1 : (2 + α) * xs[m]'hm_lt < 1 := by nlinarith
  have h2 : (2 + α) * (1 - α) * (xs.take m).sum < 1 - (2 + α) * xs[m]'hm_lt := by nlinarith
  -- Direct expansion: (1-α)(2+α)(1 - (1+α)x - αR' - τ) ≥ (1 - α - α^2)(1 - (2+α)x) ≥ 0
  nlinarith

/-- Core inductive trigger-gain bound for Algorithm 2 when `1/2 ≤ α < φ - 1`: whenever `xs`
triggers at index `k`, the gain is at least `1 / (2 + α)`. -/
theorem algMedium_trigger_gain_ge_gt_half {α : ℝ} (hαh : 1 / 2 ≤ α)
    (hφ : α < Real.goldenRatio - 1) :
    ∀ (k : ℕ) (xs : List ℝ), ValidInstance xs → (hk : k < xs.length) →
      IsTriggerAt α (1 / (2 + α)) xs ⟨k, hk⟩ →
      1 / (2 + α) ≤ optGain (xs.take (k + 1)) - α * (xs.take k).sum := by
  have hα0 : 0 < α := by linarith
  have hα1 : α < 1 := by linarith [Real.goldenRatio_lt_two]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h2α : 0 < 2 + α := by linarith
  have hquad : 0 < 1 - α - α ^ 2 := goldenRatio_quad_pos hα0.le hφ
  set τ := 1 / (2 + α)
  have hτ : (2 + α) * τ = 1 := by simp only [τ]; field_simp
  have hτ_pos : 0 < τ := div_pos one_pos h2α
  intro k
  induction k with
  | zero =>
    intro xs hxs hk htrig
    have h0 := (isTriggerAt_iff.mp htrig).2
    have hsum0 : (xs.take 0).sum = 0 := by simp
    have htk : xs.take 1 = [xs[0]'hk] := by
      have := List.take_succ_eq_append_getElem hk
      simpa using this
    have hsum1 : (xs.take 1).sum = xs[0]'hk := by rw [htk, List.sum_singleton]
    have hopt : xs[0]'hk ≤ optGain (xs.take 1) := by
      have h1 := le_optGain (xs := xs.take 1) (S := Finset.univ)
        (by rw [packingSum_univ, hsum1]; exact hxs.getElem_le_one ⟨0, hk⟩)
      rwa [packingSum_univ, hsum1] at h1
    simp only [Fin.getElem_fin, hsum0, mul_zero, add_zero, sub_zero] at h0 ⊢
    linarith
  | succ m ih =>
    intro xs hxs hk htrig
    -- Step 0: sort prefix xs.take (m + 1) in decreasing order
    obtain ⟨ys, hlen, hys, hperm, _, hdec, htrig_y, hgain_y, _⟩ :=
      triggerAlg_sort_prefix hα0 hα1.le hxs htrig
    have hky_len : m + 1 < ys.length := hlen.symm ▸ hk
    let ky : Fin ys.length := ⟨m + 1, hky_len⟩
    have hgain_eq : optGain (xs.take (m + 2)) - α * (xs.take (m + 1)).sum =
        optGain (ys.take (m + 2)) - α * (ys.take (m + 1)).sum := by
      have h1 := triggerAlg_isTriggerAt_gain (α := α) (τ := τ) hxs htrig
      have h2 := triggerAlg_isTriggerAt_gain (α := α) (τ := τ) hys htrig_y
      linarith
    rw [hgain_eq]
    have hm_lt : m < ys.length := Nat.lt_of_succ_lt hky_len
    have hR_split : (ys.take (m + 1)).sum = (ys.take m).sum + ys[m]'hm_lt := by
      rw [List.take_succ_eq_append_getElem hm_lt, List.sum_append, List.sum_singleton]
    have hR_lt : (ys.take (m + 1)).sum < 1 / ((2 + α) * (1 - α)) := by
      have h := triggerAlg_reservedSum_lt hα0.le hα1 hτ_pos hys
      rw [triggerAlg_isTriggerAt_reservedSum htrig_y, div_div] at h
      exact h
    have hR_lt1 : (ys.take (m + 1)).sum < 1 := by
      have hden : 1 < (2 + α) * (1 - α) := by nlinarith only [hquad]
      have h1 : 1 / ((2 + α) * (1 - α)) < 1 := (div_lt_one (by linarith)).mpr hden
      linarith
    have htk_sum : (ys.take (m + 2)).sum = (ys.take (m + 1)).sum + ys[m + 1]'hky_len := by
      rw [List.take_succ_eq_append_getElem hky_len, List.sum_append, List.sum_singleton]
    -- Easy subcase: all items up to m + 1 fit together
    by_cases hall_fit : (ys.take (m + 2)).sum ≤ 1
    · have hopt_ge : (ys.take (m + 2)).sum ≤ optGain (ys.take (m + 2)) := by
        have h1 := le_optGain (xs := ys.take (m + 2)) (S := Finset.univ)
          (by rw [packingSum_univ]; exact hall_fit)
        rwa [packingSum_univ] at h1
      have htrig_k := (isTriggerAt_iff.mp htrig_y).2
      simp only [Fin.getElem_fin] at htrig_k
      linarith
    push Not at hall_fit
    -- Case A: removing ys[m] still triggers packing -> IH + Case 1 fallback
    by_cases hstill : τ ≤ ys[m + 1]'hky_len + (1 - α) * (ys.take m).sum
    · obtain ⟨hzs_val, hzs_trig⟩ := dropM_isTriggerAt hys hky_len htrig_y hstill
      set zs := ys.take m ++ [ys[m + 1]'hky_len]
      have hzs_len : zs.length = m + 1 := by simp [zs, List.length_take]; omega
      have hzs_tm : zs.take m = ys.take m := by
        simp [zs, List.length_take, le_of_lt hm_lt]
      have hzs_full : zs.take (m + 1) = zs := List.take_of_length_le hzs_len.le
      have hih : τ ≤ optGain zs - α * (ys.take m).sum := by
        have h := ih zs hzs_val (by omega) hzs_trig
        rwa [hzs_full, hzs_tm] at h
      let tk := ys.take (m + 2)
      obtain ⟨T, hM_not_T, hTle, hTeq⟩ := exists_lifted_dropM_packing hky_len
      let idxM : Fin tk.length := ⟨m, by simp [tk, List.length_take]; omega⟩
      have hT_le_opt : optGain zs ≤ optGain tk := hTeq ▸ le_optGain hTle
      by_cases hfitM : optGain zs + ys[m]'hm_lt ≤ 1
      · have htk_M : tk[idxM] = ys[m]'hm_lt := by
          simp [tk, idxM, Fin.getElem_fin, List.getElem_take]
        have hsum_ins : packingSum tk (insert idxM T) = optGain zs + ys[m]'hm_lt := by
          rw [packingSum_insert tk hM_not_T, hTeq, htk_M]; ring
        have hopt_ge : optGain zs + ys[m]'hm_lt ≤ optGain tk := by
          rw [← hsum_ins]; exact le_optGain (by linarith)
        have hxm_nn : 0 ≤ ys[m]'hm_lt := hys.getElem_nonneg ⟨m, hm_lt⟩
        rw [hR_split]
        nlinarith only [hih, hopt_ge, hxm_nn, h1α]
      · push Not at hfitM
        exact algMedium_case1_bound hα0.le hφ.le hys hky_len htrig_y (by linarith)
    · -- Case B: removing ys[m] does NOT trigger packing
      push Not at hstill
      set tk := ys.take (m + 2)
      have htk_len : tk.length = m + 2 := by simp [tk, List.length_take]; omega
      have htk_val : ValidInstance tk := hys.take (m + 2)
      let idxM : Fin tk.length := ⟨m, by omega⟩
      let idxK : Fin tk.length := ⟨m + 1, by omega⟩
      have htk_get : ∀ r : Fin tk.length, tk[r] = ys[r.val]'(by omega) := fun r => by
        simp [tk, Fin.getElem_fin, List.getElem_take]
      -- If any optimal packing of tk omits idxM, Case 1 applies immediately
      by_cases hcase1 : ∀ S : Finset (Fin tk.length),
          packingSum tk S ≤ 1 → packingSum tk S = optGain tk → idxM ∈ S
      swap
      · push Not at hcase1
        obtain ⟨S, hSle, hSeq, hM_not_S⟩ := hcase1
        have hxm_pos : 0 < ys[m]'hm_lt := by
          have htrig_k := (isTriggerAt_iff.mp htrig_y).2
          rw [hR_split] at htrig_k
          nlinarith
        have hover : 1 < optGain tk + ys[m]'hm_lt := by
          by_contra hle
          push Not at hle
          have hsum_ins : packingSum tk (insert idxM S) = optGain tk + ys[m]'hm_lt := by
            rw [packingSum_insert tk hM_not_S, htk_get idxM, hSeq]; ring
          have hle_opt := le_optGain (xs := tk) (S := insert idxM S) (by linarith)
          linarith
        exact algMedium_case1_bound hα0.le hφ.le hys hky_len htrig_y hover
      · -- Case 2b: EVERY optimal packing of tk contains idxM!
        classical
        obtain ⟨S, hSle, hSeq⟩ := exists_optPacking tk
        have hM_in_S : idxM ∈ S := hcase1 S hSle hSeq
        have hnot_trig_m : ys[m]'hm_lt + (1 - α) * (ys.take m).sum < τ := by
          have := (isTriggerAt_iff.mp htrig_y).1 ⟨m, hm_lt⟩ (Nat.lt_succ_self m)
          simpa using this
        have htrig_k : τ ≤ ys[m + 1]'hky_len + (1 - α) * (ys.take (m + 1)).sum :=
          (isTriggerAt_iff.mp htrig_y).2
        -- Step 1: ys[m] < ys[m + 1] and (ys.take m).sum + ys[m + 1] < 1, hence idxK ∈ S
        have hxm_lt_xk : ys[m]'hm_lt < ys[m + 1]'hky_len := by
          by_contra hge
          push Not at hge
          have h1 : α * ys[m]'hm_lt + (1 - α) * (ys.take (m + 1)).sum < τ := by
            rw [hR_split]; linarith only [hnot_trig_m]
          have h2 : 1 - (ys.take (m + 1)).sum < ys[m]'hm_lt := by
            linarith only [hall_fit, htk_sum, hge]
          have h3 : α + (1 - 2 * α) * (ys.take (m + 1)).sum < τ := by
            nlinarith only [h1, h2, hα0]
          have h4 : (2 + α) * (1 - α) * (ys.take (m + 1)).sum < 1 := by
            have hmul := mul_lt_mul_of_pos_left hR_lt (mul_pos h2α h1α)
            have hrhs : (2 + α) * (1 - α) * (1 / ((2 + α) * (1 - α))) = 1 := by field_simp
            linarith only [hmul, hrhs]
          have h5 : (2 + α) * (1 - α) * (α + (1 - 2 * α) * (ys.take (m + 1)).sum) < 1 - α := by
            have hrhs : (2 + α) * (1 - α) * τ = 1 - α := by simp only [τ]; field_simp
            have hpos := mul_pos h2α h1α
            nlinarith only [h3, hpos, hrhs]
          nlinarith only [h4, h5, hαh, hα0, hquad]
        have hdropM_fit : (ys.take m).sum + ys[m + 1]'hky_len < 1 := by
          have hxk_nn : 0 ≤ ys[m + 1]'hky_len := hys.getElem_nonneg ⟨m + 1, hky_len⟩
          have h1 : (1 - α) * ((ys.take m).sum + ys[m + 1]'hky_len) < τ := by
            nlinarith only [hstill, hxk_nn, hα0]
          have h2 : τ < 1 - α := by
            have hden : 1 < (2 + α) * (1 - α) := by nlinarith only [hquad]
            nlinarith only [hden, hτ, h2α]
          nlinarith only [h1, h2, h1α]
        have hK_in_S : idxK ∈ S := by
          by_contra hnotK
          have hS_le_R : packingSum tk S ≤ (ys.take (m + 1)).sum := by
            have hsum_eraseK : packingSum tk (Finset.univ.erase idxK) = (ys.take (m + 1)).sum := by
              have h1 := add_packingSum_erase tk (Finset.mem_univ idxK)
              rw [packingSum_univ, htk_sum, htk_get idxK] at h1
              linarith
            rw [← hsum_eraseK]
            refine packingSum_le_of_subset htk_val (fun i hi => ?_)
            rw [Finset.mem_erase]
            exact ⟨fun heq => hnotK (heq ▸ hi), Finset.mem_univ i⟩
          have hsum_eraseM : packingSum tk (Finset.univ.erase idxM) =
              (ys.take m).sum + ys[m + 1]'hky_len := by
            have h1 := add_packingSum_erase tk (Finset.mem_univ idxM)
            rw [packingSum_univ, htk_sum, hR_split, htk_get idxM] at h1
            linarith
          have hle_opt := le_optGain (xs := tk) (S := Finset.univ.erase idxM)
            (hsum_eraseM.le.trans hdropM_fit.le)
          linarith
        -- Step 2: Some j ∉ S exists; necessarily j.val < m
        have hex_notS : ∃ j : Fin tk.length, j ∉ S := by
          by_contra hall
          push Not at hall
          have hSu : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
          rw [hSu, packingSum_univ] at hSle
          linarith
        obtain ⟨j, hj_notS⟩ := hex_notS
        have hj_neM : j ≠ idxM := fun heq => hj_notS (heq ▸ hM_in_S)
        have hj_neK : j ≠ idxK := fun heq => hj_notS (heq ▸ hK_in_S)
        have hj_lt_m : j.val < m := by
          have h1 : j.val < m + 2 := by omega
          have h2 : j.val ≠ m := fun heq => hj_neM (Fin.ext heq)
          have h3 : j.val ≠ m + 1 := fun heq => hj_neK (Fin.ext heq)
          omega
        -- Step 3: ys[m] ≤ ys[j]
        have hxm_le_xj : ys[m]'hm_lt ≤ ys[j.val]'(by omega) := by
          have := hdec ⟨j.val, by omega⟩ ⟨m, hm_lt⟩ hj_lt_m (by simp)
          simpa using this
        -- Step 4: swapping M for j exceeds 1
        have hswapM : 1 < packingSum tk S - ys[m]'hm_lt + ys[j.val]'(by omega) := by
          by_contra hfit
          push Not at hfit
          let S' := insert j (S.erase idxM)
          have hj_not_er : j ∉ S.erase idxM := fun h => hj_notS (Finset.mem_of_mem_erase h)
          have hsumS' :
              packingSum tk S' = packingSum tk S - ys[m]'hm_lt + ys[j.val]'(by omega) := by
            have h1 := add_packingSum_erase tk hM_in_S
            rw [htk_get idxM] at h1
            rw [packingSum_insert tk hj_not_er, htk_get j]
            linarith
          have hS'le : packingSum tk S' ≤ 1 := by linarith
          have hS'ge : optGain tk ≤ packingSum tk S' := by linarith
          have hS'eq : packingSum tk S' = optGain tk := le_antisymm (le_optGain hS'le) hS'ge
          have hM_not_S' : idxM ∉ S' := by
            simp only [S', Finset.mem_insert, Finset.mem_erase, not_or, not_and]
            exact ⟨hj_neM.symm, fun h _ => h rfl⟩
          exact hM_not_S' (hcase1 S' hS'le hS'eq)
        -- Step 5: ys[j] ≤ ys[m + 1] (since (S.erase idxK) ∪ {j} ⊆ univ.erase idxK fits as R < 1)
        have hxj_le_xk : ys[j.val]'(by omega) ≤ ys[m + 1]'hky_len := by
          let S'' := insert j (S.erase idxK)
          have hj_not_er : j ∉ S.erase idxK := fun h => hj_notS (Finset.mem_of_mem_erase h)
          have hsub_erK : S'' ⊆ Finset.univ.erase idxK := by
            intro r hr
            rw [Finset.mem_erase]
            refine ⟨?_, Finset.mem_univ r⟩
            rcases Finset.mem_insert.mp hr with rfl | hr2
            · exact hj_neK
            · exact (Finset.mem_erase.mp hr2).1
          have hsum_eraseK : packingSum tk (Finset.univ.erase idxK) = (ys.take (m + 1)).sum := by
            have h1 := add_packingSum_erase tk (Finset.mem_univ idxK)
            rw [packingSum_univ, htk_sum, htk_get idxK] at h1
            linarith
          have hS''le : packingSum tk S'' ≤ 1 := by
            have h1 := packingSum_le_of_subset htk_val hsub_erK
            linarith
          have hsumS'' : packingSum tk S'' =
              packingSum tk S - ys[m + 1]'hky_len + ys[j.val]'(by omega) := by
            have h1 := add_packingSum_erase tk hK_in_S
            rw [htk_get idxK] at h1
            rw [packingSum_insert tk hj_not_er, htk_get j]
            linarith
          have hle_opt := le_optGain hS''le
          linarith
        -- Step 6: Final algebra (clearing (1 - α) * (2 + α) > 0)
        have hxk_nn : 0 ≤ ys[m + 1]'hky_len := hys.getElem_nonneg ⟨m + 1, hky_len⟩
        rw [← hSeq]
        have hpos := mul_pos h1α h2α
        suffices hgoal : 0 ≤ (1 - α) * (2 + α) *
            (packingSum tk S - α * (ys.take (m + 1)).sum - τ) by
          nlinarith only [hgoal, hpos]
        have hxm_lb : ys[m + 1]'hky_len + (1 - α) * (ys.take (m + 1)).sum - τ <
            (1 - α) * ys[m]'hm_lt := by
          rw [hR_split]; linarith only [hstill]
        have h1 : 0 < (1 - α) * (packingSum tk S - ys[m]'hm_lt + ys[j.val]'(by omega) - 1) :=
          mul_pos h1α (by linarith only [hswapM])
        have h2 : 0 ≤ (1 - α) * (ys[m + 1]'hky_len + (1 - α) * (ys.take (m + 1)).sum - τ) :=
          mul_nonneg h1α.le (by linarith only [htrig_k])
        have h3 : 0 ≤ (1 - α) * (ys[m + 1]'hky_len - ys[j.val]'(by omega)) :=
          mul_nonneg h1α.le (by linarith only [hxj_le_xk])
        have h4 : 0 ≤ (2 * α - 1) * ys[m + 1]'hky_len :=
          mul_nonneg (by linarith only [hαh]) hxk_nn
        nlinarith only [h1, h2, h3, h4, hxm_lb, hτ, h2α, hquad]

/-- Theorem 3 (`thm:ubsmall2`, `main.tex:626-628`): Algorithm 2 (`fig:Asub`) achieves competitive
ratio at most `2 + α` for all `1/2 < α < φ - 1`. -/
theorem thm_ubsmall2 {α : ℝ} (hαh : 1 / 2 < α) (hφ : α < Real.goldenRatio - 1) :
    IsCompetitive α (algMedium α) (2 + α) := by
  have hα0 : 0 < α := by linarith
  have hα1 : α < 1 := by linarith [Real.goldenRatio_lt_two]
  have h2α : 0 < 2 + α := by linarith
  have hquad : 0 < 1 - α - α ^ 2 := goldenRatio_quad_pos hα0.le hφ
  rw [isCompetitive_iff]
  refine ⟨h2α, fun xs hxs => ?_⟩
  rcases noTrigger_or_exists_isTriggerAt α (1 / (2 + α)) xs with hnt | ⟨k, htrig⟩
  · have hR : (algMedium α).reservedSum xs < 1 / ((2 + α) * (1 - α)) :=
      lem_res_size hα0.le hα1 hxs
    have hsum_eq : (algMedium α).reservedSum xs = xs.sum := by
      unfold algMedium
      have hres := (triggerAlg_noTrigger_indices hnt).2
      rw [OnlineAlgorithm.reservedSum_eq, hres, packingSum_univ]
    have hsum_lt1 : xs.sum < 1 := by
      have hden : 1 < (2 + α) * (1 - α) := by nlinarith only [hquad]
      have h1 : 1 / ((2 + α) * (1 - α)) < 1 := (div_lt_one (by linarith)).mpr hden
      linarith
    have hgain : (algMedium α).gain α xs = (1 - α) * xs.sum :=
      triggerAlg_noTrigger_gain hxs hnt hsum_lt1.le
    have hopt : optGain xs = xs.sum := by
      refine le_antisymm (optGain_le_sum hxs) ?_
      have h1 := le_optGain (xs := xs) (S := Finset.univ)
        (by rw [packingSum_univ]; exact hsum_lt1.le)
      rwa [packingSum_univ] at h1
    have hsum_nn : 0 ≤ xs.sum := by rw [← packingSum_univ]; exact packingSum_nonneg hxs _
    have hprod : 1 ≤ (2 + α) * (1 - α) := by nlinarith only [hquad]
    rw [hgain, hopt]
    nlinarith only [hprod, hsum_nn]
  · have hgain_eq : (algMedium α).gain α xs =
        optGain (xs.take (k.val + 1)) - α * (xs.take k.val).sum :=
      triggerAlg_isTriggerAt_gain hxs htrig
    have hgain_ge := algMedium_trigger_gain_ge_gt_half hαh.le hφ k.val xs hxs k.isLt htrig
    have hopt : optGain xs ≤ 1 := optGain_le_one xs
    have h1 : (2 + α) * (1 / (2 + α)) = 1 := by field_simp
    nlinarith

/-- Unified upper bound for Algorithm 2 across the entire interval `0 < α < φ - 1`
(combining Theorem 2 `thm_ubsmall` and Theorem 3 `thm_ubsmall2`). -/
theorem algMedium_competitive {α : ℝ} (hα0 : 0 < α) (hφ : α < Real.goldenRatio - 1) :
    IsCompetitive α (algMedium α) (2 + α) := by
  by_cases hαh : α ≤ 1 / 2
  · exact thm_ubsmall hα0 hαh
  · exact thm_ubsmall2 (lt_of_not_ge hαh) hφ

/-- Algorithm 2 (`fig:Asub`) is nonrejecting for all `0 < α < φ - 1` (`main.tex:650-654,
1615-1617`). -/
theorem algMedium_isNonrejecting {α : ℝ} (hα0 : 0 < α) (hφ : α < Real.goldenRatio - 1) :
    (algMedium α).IsNonrejecting := by
  have hα1 : α < 1 := by linarith [Real.goldenRatio_lt_two]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h2α : 0 < 2 + α := by linarith
  refine triggerAlg_isNonrejecting_of_opt_gt_reserved fun xs hxs k htrig => ?_
  have hR : (xs.take k.val).sum < 1 / ((2 + α) * (1 - α)) := by
    have h := triggerAlg_reservedSum_lt hα0.le hα1 (div_pos one_pos h2α) hxs
    rw [triggerAlg_isTriggerAt_reservedSum htrig, div_div] at h
    exact h
  have hgain : 1 / (2 + α) ≤ optGain (xs.take (k.val + 1)) - α * (xs.take k.val).sum := by
    by_cases hαh : α ≤ 1 / 2
    · have h := algMedium_trigger_gain_le_half hα0 hαh hxs htrig
      unfold algMedium at h
      rwa [triggerAlg_isTriggerAt_gain hxs htrig] at h
    · exact algMedium_trigger_gain_ge_gt_half (le_of_not_ge hαh) hφ k.val xs hxs k.isLt htrig
  have hcalc : (1 - α) * (1 / ((2 + α) * (1 - α))) = 1 / (2 + α) := by field_simp
  nlinarith only [hR, hgain, hcalc, h1α]

end Papers.arxiv_2009_14043
