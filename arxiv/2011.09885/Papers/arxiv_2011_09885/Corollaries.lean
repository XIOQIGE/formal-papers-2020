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

public import PaperLib.Analysis.HarmonicAnalysis.PeriodicSchrodinger.Basic
public import Papers.arxiv_2011_09885.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2011_09885.MaximalEstimate

/-!
# Corollaries of the $L^4$ Maximal Estimate for Quadratic Weyl Sums

This module formalizes Section 3 of Alex Barron,
*An $L^4$ maximal estimate for quadratic Weyl sums* (`arXiv:2011.09885v4`), deriving all
consequences of the $L^4$ maximal estimate under standard Lean axioms:

1. **Discrete one-dimensional rectangle count bounds**: elementary $x$-projection counting
   `#𝒬 ≤ 2 / dx` (`card_oneDim_rect_le_two_div_width`, `card_oneDim_rect_scale_trivial_le`, and
   `card_oneDim_rect_scale_le_of_le_three_quarters`), together with
   `card_oneDim_rect_le_of_large_weyl` and `mainWeylProp` (Proposition 3.1).
2. **Large-value measure bounds on `UnitAddCircle`**: grid-covering derivation
   `measure_weylLargeSet_le_of_mainWeylProp` and full bounds `measure_weylLargeSet_le` and
   `measure_weylSuperlevelSet_le` (Corollary 3.1, display (1.5)).
3. **Refined Strichartz-type $L^4$ estimate at scale `(N, 1)` and sharpness**: `weylCor_L4_le`,
   `weylCor_scale_one_L4_le` (Corollary 3.2), `weylCor_sharp_lower`, and
   `weylCor_scale_one_sharp_lower`.
4. **Maximal estimates for Weyl sums along arithmetic progressions**: `arithProgFreqs`, exact
   rescaling identities (`periodicSchrodingerSum_arithProgFreqs`,
   `periodicSchrodingerMax_arithProgFreqs`,
   `integral_periodicSchrodingerMax_arithProgFreqs_pow_four`), `arithProg_weylMaximal_L4`,
   `arithProg_weylMaximal_L4_circle`, and `arithProg_weylMaximal_L4_l2_normalized` (Corollary 3.3).

## Main declarations

* `Papers.arxiv_2011_09885.card_oneDim_rect_le_two_div_width`,
  `Papers.arxiv_2011_09885.card_oneDim_rect_scale_trivial_le`,
  `Papers.arxiv_2011_09885.card_oneDim_rect_scale_le_of_le_three_quarters`,
  `Papers.arxiv_2011_09885.card_oneDim_rect_le_of_large_weyl`,
  `Papers.arxiv_2011_09885.mainWeylProp`.
* `Papers.arxiv_2011_09885.measure_weylLargeSet_le_of_mainWeylProp`,
  `Papers.arxiv_2011_09885.measure_weylLargeSet_le`,
  `Papers.arxiv_2011_09885.measure_weylSuperlevelSet_le`.
* `Papers.arxiv_2011_09885.weylCor_L4_le`, `Papers.arxiv_2011_09885.weylCor_scale_one_L4_le`,
  `Papers.arxiv_2011_09885.weylCor_sharp_lower`,
  `Papers.arxiv_2011_09885.weylCor_scale_one_sharp_lower`.
* `Papers.arxiv_2011_09885.arithProgFreqs`, `Papers.arxiv_2011_09885.arithProgFreqs_def`,
  `Papers.arxiv_2011_09885.card_arithProgFreqs`,
  `Papers.arxiv_2011_09885.arithProgFreqs_subset_Icc`,
  `Papers.arxiv_2011_09885.periodicSchrodingerSum_arithProgFreqs`,
  `Papers.arxiv_2011_09885.periodicSchrodingerMax_arithProgFreqs`,
  `Papers.arxiv_2011_09885.integral_periodicSchrodingerMax_arithProgFreqs_pow_four`,
  `Papers.arxiv_2011_09885.arithProg_weylMaximal_L4`,
  `Papers.arxiv_2011_09885.arithProg_weylMaximal_L4_circle`,
  `Papers.arxiv_2011_09885.arithProg_weylMaximal_L4_l2_normalized`.

## Source correspondence

`main.tex` (Section 3, lines 239–283):
* Proposition 3.1 and line 246 remark: `card_oneDim_rect_le_two_div_width`,
  `card_oneDim_rect_scale_trivial_le`, `card_oneDim_rect_scale_le_of_le_three_quarters`,
  `card_oneDim_rect_le_of_large_weyl`, `mainWeylProp`.
* Corollary 3.1 and display (1.5) (lines 104, 252–253):
  `measure_weylLargeSet_le_of_mainWeylProp`, `measure_weylLargeSet_le`,
  `measure_weylSuperlevelSet_le`.
* Corollary 3.2 and line 269 sharpness remark: `weylCor_L4_le`,
  `weylCor_scale_one_L4_le`, `weylCor_sharp_lower`, `weylCor_scale_one_sharp_lower`.
* Corollary 3.3 and $L^2$-normalized remark (lines 273–281): `arithProgFreqs`,
  `periodicSchrodingerSum_arithProgFreqs`, `periodicSchrodingerMax_arithProgFreqs`,
  `integral_periodicSchrodingerMax_arithProgFreqs_pow_four`, `arithProg_weylMaximal_L4`,
  `arithProg_weylMaximal_L4_circle`, `arithProg_weylMaximal_L4_l2_normalized`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set GaussSum
open scoped ENNReal Real

namespace Papers.arxiv_2011_09885

/-! ### Part 1: Discrete One-Dimensional Level-Set Bounds -/

/-- Elementary counting bound for a one-dimensional collection `𝒬`: if every `Q ∈ 𝒬` has an
`x`-projection containing `[x₀, x₀ + dx] ⊆ [0, 1]` with `0 < dx`, then `#𝒬 ≤ 2 / dx`. -/
theorem card_oneDim_rect_le_two_div_width {𝒬 : Finset (Set (ℝ × ℝ))} {dx : ℝ}
    (hdx : 0 < dx) (h𝒬 : IsOneDimRectCollection 𝒬)
    (hwidth : ∀ Q ∈ 𝒬, ∃ x₀ : ℝ,
      Set.Icc x₀ (x₀ + dx) ⊆ Prod.fst '' Q ∧ Set.Icc x₀ (x₀ + dx) ⊆ Set.Icc 0 1) :
    (𝒬.card : ℝ) ≤ 2 / dx := by
  classical
  let x₀ : Set (ℝ × ℝ) → ℝ := fun Q ↦ if h : Q ∈ 𝒬 then Classical.choose (hwidth Q h) else 0
  let I : Set (ℝ × ℝ) → Set ℝ := fun Q ↦ Set.Icc (x₀ Q) (x₀ Q + dx)
  have hI_spec (Q) (hQ : Q ∈ 𝒬) : I Q ⊆ Prod.fst '' Q ∧ I Q ⊆ Set.Icc 0 1 := by
    dsimp only [I, x₀]; split_ifs; exact Classical.choose_spec (hwidth Q hQ)
  have hI_int (Q) (_ : Q ∈ 𝒬) :
      IntegrableOn ((I Q).indicator fun _ ↦ (1 : ℝ)) (Set.Icc (0 : ℝ) 1) volume :=
    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).indicator
      measurableSet_Icc
  have hI_eval (Q) (hQ : Q ∈ 𝒬) :
      ∫ x in Set.Icc (0 : ℝ) 1, (I Q).indicator (fun _ ↦ (1 : ℝ)) x = dx := by
    rw [setIntegral_indicator measurableSet_Icc,
      Set.inter_eq_self_of_subset_right (hI_spec Q hQ).2, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Real.volume_Icc, add_sub_cancel_left, ENNReal.toReal_ofReal hdx.le]
  have hpt (x) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      ∑ Q ∈ 𝒬, (I Q).indicator (fun _ ↦ (1 : ℝ)) x ≤ 2 := by
    have hle : ∑ Q ∈ 𝒬, (I Q).indicator (fun _ ↦ (1 : ℝ)) x ≤
        ∑ Q ∈ 𝒬, (Prod.fst '' Q).indicator (fun _ ↦ (1 : ℝ)) x :=
      Finset.sum_le_sum fun Q hQ ↦
        Set.indicator_le_indicator_of_subset (hI_spec Q hQ).1 (fun _ ↦ zero_le_one) x
    have hcard : ∑ Q ∈ 𝒬, (Prod.fst '' Q).indicator (fun _ ↦ (1 : ℝ)) x =
        ((@Finset.filter _ (fun Q ↦ x ∈ Prod.fst '' Q) (Classical.decPred _) 𝒬).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun Q _ ↦ by by_cases h : x ∈ Prod.fst '' Q <;> simp [h]
    exact hle.trans (hcard.trans_le (by exact_mod_cast h𝒬 x hx))
  refine (le_div_iff₀ hdx).mpr ?_
  calc (𝒬.card : ℝ) * dx
      = ∑ Q ∈ 𝒬, ∫ x in Set.Icc (0 : ℝ) 1, (I Q).indicator (fun _ ↦ (1 : ℝ)) x := by
        rw [Finset.sum_congr rfl hI_eval, Finset.sum_const, nsmul_eq_mul]
    _ = ∫ x in Set.Icc (0 : ℝ) 1, ∑ Q ∈ 𝒬, (I Q).indicator (fun _ ↦ (1 : ℝ)) x :=
        (integral_finsetSum 𝒬 hI_int).symm
    _ ≤ ∫ _x in Set.Icc (0 : ℝ) 1, (2 : ℝ) :=
        setIntegral_mono_on (integrable_finsetSum 𝒬 hI_int)
          (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
          measurableSet_Icc hpt
    _ = 2 := by rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc]; norm_num

/-- Scale-`(N, α)` specialization of `card_oneDim_rect_le_two_div_width`: if each `Q ∈ 𝒬` has an
`x`-projection containing an interval of length `c₁ N^{-2 + α}` inside `[0, 1]`, then
`#𝒬 ≤ (2 / c₁) N^{2 - α}` (which is already at most `(2 / c₁) N^{5(1 - α)}` for `α ≤ 3 / 4`). -/
theorem card_oneDim_rect_scale_trivial_le {N : ℕ} (hN : 1 ≤ N) {α c₁ : ℝ} (hc₁ : 0 < c₁)
    {𝒬 : Finset (Set (ℝ × ℝ))} (h𝒬 : IsOneDimRectCollection 𝒬)
    (hwidth : ∀ Q ∈ 𝒬, ∃ x₀ : ℝ,
      Set.Icc x₀ (x₀ + c₁ * (N : ℝ) ^ (-2 + α)) ⊆ Prod.fst '' Q ∧
        Set.Icc x₀ (x₀ + c₁ * (N : ℝ) ^ (-2 + α)) ⊆ Set.Icc 0 1) :
    (𝒬.card : ℝ) ≤ (2 / c₁) * (N : ℝ) ^ (2 - α) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine (card_oneDim_rect_le_two_div_width (by positivity) h𝒬 hwidth).trans_eq ?_
  rw [div_mul_eq_div_mul_one_div, one_div, ← Real.rpow_neg hN_pos.le,
    show -(-2 + α) = 2 - α by ring]

/-- Unconditional `N^{5(1 - α)}` counting bound in the trivial regime `α ≤ 3 / 4`: since
`2 - α ≤ 5(1 - α)`, any one-dimensional collection at scale `(N, α)` (`N ≥ 1`) satisfies
`#𝒬 ≤ (2 / c₁) N^{5(1 - α)}` without any Weyl-sum lower bound or `N^ε` factor. -/
theorem card_oneDim_rect_scale_le_of_le_three_quarters {N : ℕ} (hN : 1 ≤ N) {α c₁ : ℝ}
    (hα : α ≤ 3 / 4) (hc₁ : 0 < c₁) {𝒬 : Finset (Set (ℝ × ℝ))} (h𝒬 : IsOneDimRectCollection 𝒬)
    (hwidth : ∀ Q ∈ 𝒬, ∃ x₀ : ℝ,
      Set.Icc x₀ (x₀ + c₁ * (N : ℝ) ^ (-2 + α)) ⊆ Prod.fst '' Q ∧
        Set.Icc x₀ (x₀ + c₁ * (N : ℝ) ^ (-2 + α)) ⊆ Set.Icc 0 1) :
    (𝒬.card : ℝ) ≤ (2 / c₁) * (N : ℝ) ^ (5 * (1 - α)) :=
  (card_oneDim_rect_scale_trivial_le hN hc₁ h𝒬 hwidth).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)) (by positivity))

private lemma exists_sub_Icc_of_mem_Icc {a dx xp r : ℝ} (hx : xp ∈ Set.Icc a (a + dx))
    (hr : r ≤ dx / 2) :
    ∃ b : ℝ, Set.Icc b (b + r) ⊆ Set.Icc a (a + dx) ∧
      ∀ x ∈ Set.Icc b (b + r), |x - xp| ≤ r := by
  rcases le_or_gt xp (a + dx / 2) with hle | hgt
  · exact ⟨xp, fun x hx' ↦ ⟨by linarith [hx.1, hx'.1], by linarith [hx'.2]⟩,
      fun x hx' ↦ abs_le.mpr ⟨by linarith [hx'.1, hx'.2], by linarith [hx'.2]⟩⟩
  · exact ⟨xp - r, fun x hx' ↦ ⟨by linarith [hx'.1], by linarith [hx.2, hx'.2]⟩,
      fun x hx' ↦ abs_le.mpr ⟨by linarith [hx'.1], by linarith [hx'.1, hx'.2]⟩⟩

private lemma rect_integral_norm_pow_four_ge {N : ℕ} (hN : 1 ≤ N) {α A c₁ c₂ : ℝ}
    (hα : α ≤ 1) (hA : 0 < A) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {x₀ t₀ dx dt : ℝ} (hdx : c₁ * (N : ℝ) ^ (-2 + α) ≤ dx)
    (hdt : c₂ * (N : ℝ) ^ (-4 + 2 * α) ≤ dt)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Set.Icc x₀ (x₀ + dx) ×ˢ Set.Icc t₀ (t₀ + dt))
    (hlarge : A * (N : ℝ) ^ α ≤ ‖quadWeylSum N p₀.1 p₀.2‖) :
    min (c₁ / 2) (A / (16 * Real.pi)) * min (c₂ / 2) (A / (16 * Real.pi)) * (A / 2) ^ 4 *
        (N : ℝ) ^ (-6 + 7 * α) ≤
      ∫ p in Set.Icc x₀ (x₀ + dx) ×ˢ Set.Icc t₀ (t₀ + dt), ‖quadWeylSum N p.1 p.2‖ ^ 4 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let r_x : ℝ := min (dx / 2) ((A / (16 * Real.pi)) * (N : ℝ) ^ (-2 + α))
  let r_t : ℝ := min (dt / 2) ((A / (16 * Real.pi)) * (N : ℝ) ^ (-4 + 2 * α))
  have hdx_nn : 0 ≤ dx := (by positivity : 0 ≤ c₁ * (N : ℝ) ^ (-2 + α)).trans hdx
  have hdt_nn : 0 ≤ dt := (by positivity : 0 ≤ c₂ * (N : ℝ) ^ (-4 + 2 * α)).trans hdt
  have hrx_nn : 0 ≤ r_x := le_min (by positivity) (by positivity)
  have hrt_nn : 0 ≤ r_t := le_min (by positivity) (by positivity)
  obtain ⟨bx, hbx_sub, hbx_dist⟩ := exists_sub_Icc_of_mem_Icc hp₀.1 (min_le_left _ _)
  obtain ⟨bt, hbt_sub, hbt_dist⟩ := exists_sub_Icc_of_mem_Icc hp₀.2 (min_le_left _ _)
  let Q : Set (ℝ × ℝ) := Set.Icc x₀ (x₀ + dx) ×ˢ Set.Icc t₀ (t₀ + dt)
  let Q' : Set (ℝ × ℝ) := Set.Icc bx (bx + r_x) ×ˢ Set.Icc bt (bt + r_t)
  have hQ'_sub : Q' ⊆ Q := Set.prod_mono hbx_sub hbt_sub
  have hpt (p) (hp : p ∈ Q') : ((A / 2) * (N : ℝ) ^ α) ^ 4 ≤ ‖quadWeylSum N p.1 p.2‖ ^ 4 := by
    have hx_rad : |p.1 - p₀.1| ≤ (A / (16 * Real.pi)) * (N : ℝ) ^ (-2 + α) :=
      (hbx_dist p.1 hp.1).trans (min_le_right _ _)
    have ht_rad : |p.2 - p₀.2| ≤ (A / (16 * Real.pi)) * (N : ℝ) ^ (-3 + α) :=
      (hbt_dist p.2 hp.2).trans ((min_le_right _ _).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)) (by positivity)))
    have hhi : ‖quadWeylSum N p₀.1 p₀.2‖ ≤
        (‖quadWeylSum N p₀.1 p₀.2‖ / (N : ℝ) ^ α) * (N : ℝ) ^ α :=
      le_of_eq (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hN_pos α).ne').symm
    exact pow_le_pow_left₀ (by positivity)
      (norm_quadWeylSum_locally_const_of_radius hN hA.le hlarge hhi hx_rad ht_rad).1 4
  have hrx_ge : min (c₁ / 2) (A / (16 * Real.pi)) * (N : ℝ) ^ (-2 + α) ≤ r_x := by
    refine le_min ?_ (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
    have h1 := mul_le_mul_of_nonneg_right (min_le_left (c₁ / 2) (A / (16 * Real.pi)))
      (Real.rpow_nonneg hN_pos.le (-2 + α))
    linarith
  have hrt_ge : min (c₂ / 2) (A / (16 * Real.pi)) * (N : ℝ) ^ (-4 + 2 * α) ≤ r_t := by
    refine le_min ?_ (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
    have h1 := mul_le_mul_of_nonneg_right (min_le_left (c₂ / 2) (A / (16 * Real.pi)))
      (Real.rpow_nonneg hN_pos.le (-4 + 2 * α))
    linarith
  have hQ'_fin : volume Q' < ⊤ := by
    rw [(IsAxisParallelRect.volume_eq ⟨bx, bt, rfl⟩)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hQ_int : IntegrableOn (fun p : ℝ × ℝ ↦ ‖quadWeylSum N p.1 p.2‖ ^ 4) Q volume :=
    (((continuous_quadWeylSum N).norm).pow 4).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hstep1 :
      r_x * r_t * ((A / 2) * (N : ℝ) ^ α) ^ 4 ≤ ∫ p in Q', ‖quadWeylSum N p.1 p.2‖ ^ 4 := by
    have hm := setIntegral_mono_on (integrableOn_const hQ'_fin.ne) (hQ_int.mono_set hQ'_sub)
      (measurableSet_Icc.prod measurableSet_Icc) hpt
    rwa [setIntegral_const, smul_eq_mul, Measure.real, (IsAxisParallelRect.volume_eq ⟨bx, bt, rfl⟩),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hrx_nn, ENNReal.toReal_ofReal hrt_nn] at hm
  have hstep2 : ∫ p in Q', ‖quadWeylSum N p.1 p.2‖ ^ 4 ≤ ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 :=
    setIntegral_mono_set hQ_int (Filter.Eventually.of_forall fun _ ↦ by positivity)
      hQ'_sub.eventuallySubset
  have hrxt := mul_le_mul hrx_ge hrt_ge (by positivity) hrx_nn
  refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_right hrxt (by positivity)).trans
    (hstep1.trans hstep2))
  rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ α) 4, ← Real.rpow_mul hN_pos.le]
  have hexp : (N : ℝ) ^ (-2 + α) * (N : ℝ) ^ (-4 + 2 * α) * (N : ℝ) ^ (α * (4 : ℕ)) =
      (N : ℝ) ^ (-6 + 7 * α) := by
    rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; push_cast; ring
  rw [← hexp]; ring

/-- General discrete one-dimensional level-set bound at scale `(N, α)` (`α ≤ 1`): if `𝒬` is a
one-dimensional collection of axis-parallel rectangles in `[0, 1] × ℝ` with horizontal width at
least `c₁ N^{-2 + α}`, vertical height in `[c₂ N^{-4 + 2α}, C₂ N^{-4 + 2α}]`, and a point where
`‖W_N‖ ≥ A N^α`, then `#𝒬 ≤ C N^ε N^{5(1 - α)}`. -/
theorem card_oneDim_rect_le_of_large_weyl {α A c₁ c₂ C₂ ε : ℝ} (hα : α ≤ 1) (hA : 0 < A)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hC₂ : 0 < C₂) (hε : 0 < ε) :
    ∃ C > 0, ∀ (N : ℕ), 1 ≤ N → ∀ (𝒬 : Finset (Set (ℝ × ℝ))),
      IsOneDimRectCollection 𝒬 →
      (∀ Q ∈ 𝒬, ∃ x₀ t₀ dx dt,
        Q = Set.Icc x₀ (x₀ + dx) ×ˢ Set.Icc t₀ (t₀ + dt) ∧
        Set.Icc x₀ (x₀ + dx) ⊆ Set.Icc 0 1 ∧
        c₁ * (N : ℝ) ^ (-2 + α) ≤ dx ∧
        c₂ * (N : ℝ) ^ (-4 + 2 * α) ≤ dt ∧
        dt ≤ C₂ * (N : ℝ) ^ (-4 + 2 * α) ∧
        ∃ p ∈ Q, A * (N : ℝ) ^ α ≤ ‖quadWeylSum N p.1 p.2‖) →
      (𝒬.card : ℝ) ≤ C * (N : ℝ) ^ ε * (N : ℝ) ^ (5 * (1 - α)) := by
  obtain ⟨C₀, hC₀, hmax⟩ := weylMaximal_L4 (by linarith : 0 < ε / 4)
  let κ : ℝ :=
    min (c₁ / 2) (A / (16 * Real.pi)) * min (c₂ / 2) (A / (16 * Real.pi)) * (A / 2) ^ 4
  have hκ : 0 < κ := mul_pos (mul_pos (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))) (by positivity)
  refine ⟨2 * C₂ * C₀ ^ 4 / κ, by positivity, fun N hN 𝒬 h𝒬 hrect ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hint_max : ∫ x in (0 : ℝ)..1, (quadWeylMax N x) ^ 4 ≤ C₀ ^ 4 * (N : ℝ) ^ (3 + ε) := by
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, (quadWeylMax N x) ^ 4 :=
      intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ pow_nonneg (quadWeylMax_nonneg N x) 4
    have hp := pow_le_pow_left₀ (Real.rpow_nonneg hnn _) (hmax N) 4
    rwa [← Real.rpow_natCast (_ ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hnn,
      show ((1 : ℝ) / 4) * (4 : ℕ) = 1 by norm_num, Real.rpow_one, mul_pow,
      ← Real.rpow_natCast ((N : ℝ) ^ _) 4, ← Real.rpow_mul hN_pos.le,
      show ((3 : ℝ) / 4 + ε / 4) * (4 : ℕ) = 3 + ε by push_cast; ring] at hp
  have hsum_le : ∑ Q ∈ 𝒬, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 ≤
      2 * (C₂ * (N : ℝ) ^ (-4 + 2 * α)) * (C₀ ^ 4 * (N : ℝ) ^ (3 + ε)) := by
    refine (sum_setIntegral_le_two_mul_integral_sup (L_t := C₂ * (N : ℝ) ^ (-4 + 2 * α))
      (f := fun x t ↦ ‖quadWeylSum N x t‖ ^ 4) (g := fun x ↦ (quadWeylMax N x) ^ 4)
      (by positivity) h𝒬 (fun Q hQ ↦ ?_) (((continuous_quadWeylSum N).norm).pow 4) (by fun_prop)
      (fun x _ ↦ pow_nonneg (quadWeylMax_nonneg N x) 4)
      (fun _ _ p _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (norm_quadWeylSum_le_quadWeylMax N p.1 p.2) 4)).trans
      (mul_le_mul_of_nonneg_left hint_max (by positivity))
    rcases hrect Q hQ with ⟨x₀, t₀, dx, dt, hQeq, hIsub, hdx, hdt, hdt_hi, -⟩
    exact ⟨x₀, t₀, dx, dt, (by positivity : 0 ≤ c₁ * (N : ℝ) ^ (-2 + α)).trans hdx,
      (by positivity : 0 ≤ c₂ * (N : ℝ) ^ (-4 + 2 * α)).trans hdt, hdt_hi, hQeq, hIsub⟩
  have hsum_ge : (𝒬.card : ℝ) * (κ * (N : ℝ) ^ (-6 + 7 * α)) ≤
      ∑ Q ∈ 𝒬, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun Q hQ ↦ ?_
    rcases hrect Q hQ with ⟨x₀, t₀, dx, dt, rfl, -, hdx, hdt, -, p₀, hp₀, hlarge⟩
    exact rect_integral_norm_pow_four_ge hN hα hA hc₁ hc₂ hdx hdt hp₀ hlarge
  refine ((le_div_iff₀ (by positivity : 0 < κ * (N : ℝ) ^ (-6 + 7 * α))).mpr
    (hsum_ge.trans hsum_le)).trans_eq ?_
  have hexp : (N : ℝ) ^ (-4 + 2 * α) * (N : ℝ) ^ (3 + ε) =
      (N : ℝ) ^ ε * (N : ℝ) ^ (5 * (1 - α)) * (N : ℝ) ^ (-6 + 7 * α) := by
    simp only [← Real.rpow_add hN_pos]; congr 1; ring
  rw [show 2 * (C₂ * (N : ℝ) ^ (-4 + 2 * α)) * (C₀ ^ 4 * (N : ℝ) ^ (3 + ε)) =
    (2 * C₂ * C₀ ^ 4) * ((N : ℝ) ^ (-4 + 2 * α) * (N : ℝ) ^ (3 + ε)) by ring, hexp]
  field_simp [hκ.ne', (Real.rpow_pos_of_pos hN_pos (-6 + 7 * α)).ne']

/-- Canonical scale-`(N, α)` discrete level-set estimate: for `α ≤ 1`, `A > 0`, and `ε > 0`, any
one-dimensional collection `𝒬` of exact `N^{-2 + α} × N^{-4 + 2α}` axis-parallel rectangles
with `x`-projections in `[0, 1]` and `sup_{p ∈ Q} ‖W_N(p)‖ ≥ A N^α` satisfies
`#𝒬 ≤ C N^ε N^{5(1 - α)}`. -/
theorem mainWeylProp {α A ε : ℝ} (hα : α ≤ 1) (hA : 0 < A) (hε : 0 < ε) :
    ∃ C > 0, ∀ (N : ℕ), 1 ≤ N → ∀ (𝒬 : Finset (Set (ℝ × ℝ))),
      IsOneDimRectCollection 𝒬 →
      (∀ Q ∈ 𝒬,
        IsAxisParallelRect Q ((N : ℝ) ^ (-2 + α)) ((N : ℝ) ^ (-4 + 2 * α)) ∧
        Prod.fst '' Q ⊆ Set.Icc 0 1 ∧
        A * (N : ℝ) ^ α ≤ sSup ((fun p : ℝ × ℝ ↦ ‖quadWeylSum N p.1 p.2‖) '' Q)) →
      (𝒬.card : ℝ) ≤ C * (N : ℝ) ^ ε * (N : ℝ) ^ (5 * (1 - α)) := by
  obtain ⟨C, hC, hgen⟩ :=
    card_oneDim_rect_le_of_large_weyl hα hA zero_lt_one zero_lt_one zero_lt_one hε
  refine ⟨C, hC, fun N hN 𝒬 h𝒬 hrect ↦ hgen N hN 𝒬 h𝒬 fun Q hQ ↦ ?_⟩
  rcases hrect Q hQ with ⟨⟨x₀, t₀, rfl⟩, hfst, hsup⟩
  let dx : ℝ := (N : ℝ) ^ (-2 + α); let dt : ℝ := (N : ℝ) ^ (-4 + 2 * α)
  have hdx_nn : 0 ≤ dx := by dsimp [dx]; positivity
  have hdt_nn : 0 ≤ dt := by dsimp [dt]; positivity
  have hIsub : Set.Icc x₀ (x₀ + dx) ⊆ Set.Icc 0 1 := by
    rwa [Set.fst_image_prod _ (Set.nonempty_Icc.2 (by linarith))] at hfst
  have hQ_ne : (Set.Icc x₀ (x₀ + dx) ×ˢ Set.Icc t₀ (t₀ + dt)).Nonempty :=
    (Set.nonempty_Icc.2 (by linarith)).prod (Set.nonempty_Icc.2 (by linarith))
  obtain ⟨p₀, hp₀, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hQ_ne
    ((continuous_quadWeylSum N).norm).continuousOn
  exact ⟨x₀, t₀, dx, dt, rfl, hIsub, by dsimp [dx]; linarith, by dsimp [dt]; linarith,
    by dsimp [dt]; linarith, p₀, hp₀,
    hsup.trans (csSup_le (hQ_ne.image _) fun _ ⟨p, hp, heq⟩ ↦ heq ▸ hmax hp)⟩

/-! ### Part 2: Measure Bounds for Large-Value Sets -/

private lemma haar_weylLargeSet_toReal_eq_volume_Icc (α c : ℝ) (N : ℕ) :
    (AddCircle.haarAddCircle (weylLargeSet α c N)).toReal =
      volume.real {x ∈ Set.Icc (0 : ℝ) 1 | c * (N : ℝ) ^ α ≤ quadWeylMax N x} := by
  let E : Set ℝ := {x ∈ Set.Icc (0 : ℝ) 1 | c * (N : ℝ) ^ α ≤ quadWeylMax N x}
  have hE_meas : MeasurableSet E := measurableSet_Icc.inter
    (measurableSet_le measurable_const (continuous_quadWeylMax N).measurable)
  rw [← MeasureTheory.measureReal_def,
    ← MeasureTheory.integral_indicator_one (measurableSet_weylLargeSet α c N),
    AddCircle.integral_haarAddCircle_eq_intervalIntegral,
    intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hcongr : Set.EqOn
      (fun x : ℝ ↦ (weylLargeSet α c N).indicator (fun _ ↦ (1 : ℝ)) (x : UnitAddCircle))
      (E.indicator fun _ ↦ (1 : ℝ)) (Set.Icc (0 : ℝ) 1) := fun x hx ↦ by
    dsimp only
    by_cases hc_le : c * (N : ℝ) ^ α ≤ quadWeylMax N x
    · have hxS : (x : UnitAddCircle) ∈ weylLargeSet α c N := by
        simpa [mem_weylLargeSet, quadWeylMaxCircle_coe] using hc_le
      have hxE : x ∈ E := ⟨hx, hc_le⟩
      rw [Set.indicator_of_mem hxS, Set.indicator_of_mem hxE]
    · have hxS : (x : UnitAddCircle) ∉ weylLargeSet α c N := by
        simpa [mem_weylLargeSet, quadWeylMaxCircle_coe] using hc_le
      have hxE : x ∉ E := fun h ↦ hc_le h.2
      rw [Set.indicator_of_notMem hxS, Set.indicator_of_notMem hxE]
  have hsubE : E ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx ↦ hx.1
  change ∫ x in Set.Icc (0 : ℝ) 1,
      (weylLargeSet α c N).indicator (fun _ ↦ (1 : ℝ)) (x : UnitAddCircle) = volume.real E
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hcongr,
    setIntegral_indicator hE_meas, Set.inter_eq_self_of_subset_right hsubE,
    setIntegral_const, smul_eq_mul, mul_one]

/-- Grid-covering proof of the large-value set measure bound (`α ≤ 1`): covering `[0, 1]` by
intervals `[k / M, (k + 1) / M]` (`M = ⌈N^{2 - α}⌉₊`), lifting intersected intervals via
`isOneDimRectCollection_of_grid`, and applying `card_oneDim_rect_le_of_large_weyl` yields
`|{x ∈ 𝕋 : sup_{0 < t < 1} ‖W_N(x, t)‖ ≥ c N^α}| ≤ C N^{3 - 4α + ε}`. -/
theorem measure_weylLargeSet_le_of_mainWeylProp {α c ε : ℝ} (hα : α ≤ 1) (hc : 0 < c)
    (hε : 0 < ε) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      (AddCircle.haarAddCircle (weylLargeSet α c N)).toReal ≤
        C * (N : ℝ) ^ (3 - 4 * α + ε) := by
  classical
  obtain ⟨C, hC, hrect_bound⟩ := card_oneDim_rect_le_of_large_weyl hα hc
    (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one zero_lt_one hε
  refine ⟨C, hC, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let M : ℕ := Nat.ceil ((N : ℝ) ^ (2 - α))
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (2 - α) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by linarith)
  have hM1 : 1 ≤ M := Nat.ceil_pos.mpr (by positivity)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hM_hi : (M : ℝ) ≤ 2 * (N : ℝ) ^ (2 - α) := by
    linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (2 - α))]
  have hdx_hi : 1 / (M : ℝ) ≤ (N : ℝ) ^ (-2 + α) := by
    rw [div_le_iff₀ hM_pos]
    calc (1 : ℝ) = (N : ℝ) ^ (-2 + α) * (N : ℝ) ^ (2 - α) := by
          rw [← Real.rpow_add hN_pos]; norm_num
      _ ≤ (N : ℝ) ^ (-2 + α) * (M : ℝ) := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
  have hdx_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (-2 + α) ≤ 1 / (M : ℝ) := by
    rw [le_div_iff₀ hM_pos]
    calc (1 / 2 : ℝ) * (N : ℝ) ^ (-2 + α) * (M : ℝ)
        ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (-2 + α) * (2 * (N : ℝ) ^ (2 - α)) :=
          mul_le_mul_of_nonneg_left hM_hi (by positivity)
      _ = (N : ℝ) ^ (-2 + α) * (N : ℝ) ^ (2 - α) := by ring
      _ = 1 := by rw [← Real.rpow_add hN_pos]; norm_num
  let E : Set ℝ := {x ∈ Set.Icc (0 : ℝ) 1 | c * (N : ℝ) ^ α ≤ quadWeylMax N x}
  let gridI : ℕ → Set ℝ := fun k ↦ Set.Icc ((k : ℝ) / (M : ℝ)) (((k : ℝ) + 1) / (M : ℝ))
  let K : Finset ℕ := (Finset.range M).filter fun k ↦ (gridI k ∩ E).Nonempty
  have hcov : E ⊆ ⋃ k ∈ K, gridI k := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1.2 with rfl | hlt
    · have hx_mem : (1 : ℝ) ∈ gridI (M - 1) :=
        ⟨div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le M 1) hM_pos.le,
          by rw [Nat.cast_sub hM1, Nat.cast_one, sub_add_cancel, div_self hM_pos.ne']⟩
      exact Set.mem_biUnion
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨1, hx_mem, hx⟩⟩) hx_mem
    · let k : ℕ := Nat.floor ((M : ℝ) * x)
      have hMx_nn : 0 ≤ (M : ℝ) * x := mul_nonneg hM_pos.le hx.1.1
      have hk_lt : k < M := (Nat.floor_lt hMx_nn).mpr (by nlinarith)
      have hx_mem : x ∈ gridI k :=
        ⟨(div_le_iff₀ hM_pos).mpr (by rw [mul_comm]; exact Nat.floor_le hMx_nn),
          (le_div_iff₀ hM_pos).mpr (by rw [mul_comm]; exact (Nat.lt_floor_add_one _).le)⟩
      exact Set.mem_biUnion
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, ⟨x, hx_mem, hx⟩⟩) hx_mem
  have hvol_le : volume.real E ≤ (K.card : ℝ) * (N : ℝ) ^ (-2 + α) := by
    have h1 : volume E ≤ ∑ k ∈ K, volume (gridI k) :=
      (measure_mono hcov).trans (measure_biUnion_finset_le K gridI)
    have hgrid_vol (k : ℕ) : volume (gridI k) = ENNReal.ofReal (1 / (M : ℝ)) := by
      dsimp [gridI]
      rw [Real.volume_Icc, show ((k : ℝ) + 1) / (M : ℝ) - (k : ℝ) / (M : ℝ) = 1 / (M : ℝ) by ring]
    simp_rw [hgrid_vol, Finset.sum_const, nsmul_eq_mul] at h1
    have h2 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left hdx_hi (Nat.cast_nonneg _))
  let dt : ℝ := (N : ℝ) ^ (-4 + 2 * α)
  have hdt_nn : 0 ≤ dt := by dsimp [dt]; positivity
  let xk : ℕ → ℝ := fun k ↦ if hk : (gridI k ∩ E).Nonempty then Classical.choose hk else 0
  let tk : ℕ → ℝ := fun k ↦
    Classical.choose (exists_mem_Icc_norm_quadWeylSum_eq_quadWeylMax N (xk k))
  let Qk : ℕ → Set (ℝ × ℝ) := fun k ↦ gridI k ×ˢ Set.Icc (tk k) (tk k + dt)
  have hfst_Qk (k : ℕ) : Prod.fst '' Qk k = gridI k :=
    Set.fst_image_prod _ (Set.nonempty_Icc.2 (by linarith))
  have hgridI_inj : Function.Injective gridI := fun k₁ k₂ heq ↦ by
    have hinf := congrArg sInf heq
    rw [csInf_Icc (div_le_div_of_nonneg_right (by linarith) hM_pos.le),
      csInf_Icc (div_le_div_of_nonneg_right (by linarith) hM_pos.le),
      div_left_inj₀ hM_pos.ne'] at hinf
    exact Nat.cast_injective hinf
  have hQk_inj : Function.Injective Qk := fun k₁ k₂ h ↦
    hgridI_inj (by rw [← hfst_Qk k₁, ← hfst_Qk k₂, h])
  let 𝒬 : Finset (Set (ℝ × ℝ)) := K.image Qk
  have h𝒬_1d : IsOneDimRectCollection 𝒬 := by
    refine isOneDimRectCollection_of_grid hM1 (fun Q hQ ↦ ?_) (fun Q₁ h₁ Q₂ h₂ heq ↦ ?_)
    · rcases Finset.mem_image.mp hQ with ⟨k, -, rfl⟩; exact ⟨k, hfst_Qk k⟩
    · rcases Finset.mem_image.mp h₁ with ⟨k₁, -, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨k₂, -, rfl⟩
      dsimp only at heq; rw [hfst_Qk, hfst_Qk] at heq; rw [hgridI_inj heq]
  have h𝒬_card : (𝒬.card : ℝ) ≤ C * (N : ℝ) ^ ε * (N : ℝ) ^ (5 * (1 - α)) := by
    refine hrect_bound N hN 𝒬 h𝒬_1d fun Q hQ ↦ ?_
    rcases Finset.mem_image.mp hQ with ⟨k, hkK, rfl⟩
    rcases Finset.mem_filter.mp hkK with ⟨hk_range, hk_ne⟩
    have hxk_mem : xk k ∈ gridI k ∩ E := by
      dsimp only [xk]; split_ifs; exact Classical.choose_spec hk_ne
    have htk_spec := Classical.choose_spec (exists_mem_Icc_norm_quadWeylSum_eq_quadWeylMax N (xk k))
    refine ⟨(k : ℝ) / (M : ℝ), tk k, 1 / (M : ℝ), dt, ?_, ?_, hdx_lo,
      by dsimp [dt]; linarith, by dsimp [dt]; linarith, (xk k, tk k),
      ⟨hxk_mem.1, ⟨le_rfl, by linarith⟩⟩, by rw [htk_spec.2]; exact hxk_mem.2.2⟩
    · dsimp [Qk, gridI]
      rw [show (k : ℝ) / (M : ℝ) + 1 / (M : ℝ) = ((k : ℝ) + 1) / (M : ℝ) by ring]
    · have hk1 : (k : ℝ) + 1 ≤ (M : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk_range)
      intro x hx
      refine ⟨(div_nonneg (Nat.cast_nonneg k) hM_pos.le).trans hx.1, hx.2.trans ?_⟩
      rw [show (k : ℝ) / (M : ℝ) + 1 / (M : ℝ) = ((k : ℝ) + 1) / (M : ℝ) by ring]
      exact div_le_one_of_le₀ hk1 hM_pos.le
  rw [haar_weylLargeSet_toReal_eq_volume_Icc]
  calc volume.real E ≤ (K.card : ℝ) * (N : ℝ) ^ (-2 + α) := hvol_le
    _ = (𝒬.card : ℝ) * (N : ℝ) ^ (-2 + α) := by rw [Finset.card_image_of_injective K hQk_inj]
    _ ≤ C * (N : ℝ) ^ ε * (N : ℝ) ^ (5 * (1 - α)) * (N : ℝ) ^ (-2 + α) :=
        mul_le_mul_of_nonneg_right h𝒬_card (by positivity)
    _ = C * (N : ℝ) ^ (3 - 4 * α + ε) := by
        rw [mul_assoc, mul_assoc, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 2; ring

/-- Large-value set measure bound on `UnitAddCircle` in both `.toReal` and `ℝ≥0∞` forms: for all
`α : ℝ`, `c > 0`, and `ε > 0`, there exists `C > 0` such that for every `N ≥ 1`, the Haar measure
of `{x ∈ 𝕋 : sup_{0 < t < 1} ‖W_N(x, t)‖ ≥ c N^α}` is at most `C N^{3 - 4α + ε}`. -/
theorem measure_weylLargeSet_le (α : ℝ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      (AddCircle.haarAddCircle (weylLargeSet α c N)).toReal ≤
          C * (N : ℝ) ^ (3 - 4 * α + ε) ∧
        AddCircle.haarAddCircle (weylLargeSet α c N) ≤
          ENNReal.ofReal (C * (N : ℝ) ^ (3 - 4 * α + ε)) := by
  obtain ⟨C₀, hC₀, hL4⟩ := weylMaximal_L4_circle (by linarith : 0 < ε / 4)
  refine ⟨(C₀ / c) ^ 4, by positivity, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let S : Set UnitAddCircle := weylLargeSet α c N
  have hS_meas : MeasurableSet S := measurableSet_weylLargeSet α c N
  have hint_le : ∫ x : UnitAddCircle, (quadWeylMaxCircle N x) ^ 4 ∂AddCircle.haarAddCircle ≤
      C₀ ^ 4 * (N : ℝ) ^ (3 + ε) := by
    have hnn : 0 ≤ ∫ x : UnitAddCircle, (quadWeylMaxCircle N x) ^ 4 ∂AddCircle.haarAddCircle :=
      integral_nonneg fun x ↦ pow_nonneg (quadWeylMaxCircle_nonneg N x) 4
    have hp := pow_le_pow_left₀ (Real.rpow_nonneg hnn _) (hL4 N) 4
    rwa [← Real.rpow_natCast (_ ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hnn,
      show ((1 : ℝ) / 4) * (4 : ℕ) = 1 by norm_num, Real.rpow_one, mul_pow,
      ← Real.rpow_natCast ((N : ℝ) ^ _) 4, ← Real.rpow_mul hN_pos.le,
      show ((3 : ℝ) / 4 + ε / 4) * (4 : ℕ) = 3 + ε by push_cast; ring] at hp
  have hmarkov : (AddCircle.haarAddCircle S).toReal * (c * (N : ℝ) ^ α) ^ 4 ≤
      ∫ x : UnitAddCircle, (quadWeylMaxCircle N x) ^ 4 ∂AddCircle.haarAddCircle := by
    have hint := integral_mono
      ((integrable_const _ : Integrable _ AddCircle.haarAddCircle).indicator hS_meas)
      (((continuous_quadWeylMaxCircle N).pow 4).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun x ↦ by
        by_cases hx : x ∈ S
        · rw [Set.indicator_of_mem hx]
          exact pow_le_pow_left₀ (by positivity) ((mem_weylLargeSet α c N x).mp hx) 4
        · rw [Set.indicator_of_notMem hx]; exact pow_nonneg (quadWeylMaxCircle_nonneg N x) 4
    rwa [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, Measure.real] at hint
  have htoReal : (AddCircle.haarAddCircle S).toReal ≤
      (C₀ / c) ^ 4 * (N : ℝ) ^ (3 - 4 * α + ε) := by
    refine ((le_div_iff₀ (by positivity : 0 < (c * (N : ℝ) ^ α) ^ 4)).mpr
      (hmarkov.trans hint_le)).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ α) 4, ← Real.rpow_mul hN_pos.le]
    have hexp : (N : ℝ) ^ (3 + ε) = (N : ℝ) ^ (3 - 4 * α + ε) * (N : ℝ) ^ (α * (4 : ℕ)) := by
      rw [← Real.rpow_add hN_pos]; congr 1; push_cast; ring
    rw [hexp, div_pow]; field_simp [hc.ne', (Real.rpow_pos_of_pos hN_pos (α * (4 : ℕ))).ne']
  exact ⟨htoReal, by
    rw [← ENNReal.ofReal_toReal (measure_ne_top AddCircle.haarAddCircle S)]
    exact ENNReal.ofReal_le_ofReal htoReal⟩

/-- Unit-constant superlevel set measure bound on `UnitAddCircle`: for all `α : ℝ` and `ε > 0`,
there exists `C > 0` such that for all `N ≥ 1`, the Haar measure of `weylSuperlevelSet α N` is at
most `C N^{3 - 4α + ε}`. -/
theorem measure_weylSuperlevelSet_le (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      (AddCircle.haarAddCircle (weylSuperlevelSet α N)).toReal ≤
          C * (N : ℝ) ^ (3 - 4 * α + ε) ∧
        AddCircle.haarAddCircle (weylSuperlevelSet α N) ≤
          ENNReal.ofReal (C * (N : ℝ) ^ (3 - 4 * α + ε)) := by
  simpa only [weylSuperlevelSet_def] using measure_weylLargeSet_le α zero_lt_one hε

/-! ### Part 3: Refined Strichartz-Type $L^4$ Estimate at Scale `(N, 1)` and Sharpness -/

/-- Refined Strichartz-type $L^4$ estimate on one-dimensional collections of rectangles at scale
`(N, 1)`: if every `Q ∈ 𝒬` has vertical height `dt ≤ B N^{-2}` and `x`-projection inside `[0, 1]`,
both `(∑_{Q ∈ 𝒬} ∫_Q ‖W_N‖^4)^{1/4}` and `(∫_{⋃_{Q ∈ 𝒬} Q} ‖W_N‖^4)^{1/4}` are bounded by
`C N^{1/4 + ε}`. -/
theorem weylCor_L4_le {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∃ C > 0, ∀ (N : ℕ), 1 ≤ N → ∀ (𝒬 : Finset (Set (ℝ × ℝ))),
      IsOneDimRectCollection 𝒬 →
      (∀ Q ∈ 𝒬, ∃ x₀ t₀ dx dt,
        0 ≤ dx ∧ 0 ≤ dt ∧ dt ≤ B * ((N : ℝ) ^ 2)⁻¹ ∧
        Q = Set.Icc x₀ (x₀ + dx) ×ˢ Set.Icc t₀ (t₀ + dt) ∧
        Set.Icc x₀ (x₀ + dx) ⊆ Set.Icc 0 1) →
      (∑ Q ∈ 𝒬, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4) ^ ((1 : ℝ) / 4) ≤
          C * (N : ℝ) ^ ((1 : ℝ) / 4 + ε) ∧
        (∫ p in ⋃ Q ∈ 𝒬, Q, ‖quadWeylSum N p.1 p.2‖ ^ 4) ^ ((1 : ℝ) / 4) ≤
          C * (N : ℝ) ^ ((1 : ℝ) / 4 + ε) := by
  obtain ⟨C₀, hC₀, hmax⟩ := weylMaximal_L4 hε
  refine ⟨(2 * B) ^ ((1 : ℝ) / 4) * C₀, by positivity, fun N hN 𝒬 h𝒬 hrect ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hf_cont : Continuous (fun p : ℝ × ℝ ↦ ‖quadWeylSum N p.1 p.2‖ ^ 4) :=
    ((continuous_quadWeylSum N).norm).pow 4
  have hsum : ∑ Q ∈ 𝒬, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 ≤
      2 * (B * ((N : ℝ) ^ 2)⁻¹) * ∫ x in (0 : ℝ)..1, (quadWeylMax N x) ^ 4 :=
    sum_setIntegral_le_two_mul_integral_sup (L_t := B * ((N : ℝ) ^ 2)⁻¹)
      (f := fun x t ↦ ‖quadWeylSum N x t‖ ^ 4) (g := fun x ↦ (quadWeylMax N x) ^ 4)
      (by positivity) h𝒬 hrect hf_cont (by fun_prop)
      (fun x _ ↦ pow_nonneg (quadWeylMax_nonneg N x) 4)
      fun _ _ p _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (norm_quadWeylSum_le_quadWeylMax N p.1 p.2) 4
  have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..1, (quadWeylMax N x) ^ 4 :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ pow_nonneg (quadWeylMax_nonneg N x) 4
  have hsum_nn : 0 ≤ ∑ Q ∈ 𝒬, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 :=
    Finset.sum_nonneg fun Q hQ ↦ setIntegral_nonneg
      (by rcases hrect Q hQ with ⟨_, _, _, _, -, -, -, rfl, -⟩
          exact measurableSet_Icc.prod measurableSet_Icc) fun _ _ ↦ by positivity
  have hsum_rpow : (∑ Q ∈ 𝒬, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4) ^ ((1 : ℝ) / 4) ≤
      (2 * B) ^ ((1 : ℝ) / 4) * C₀ * (N : ℝ) ^ ((1 : ℝ) / 4 + ε) := by
    have h1 := Real.rpow_le_rpow hsum_nn hsum (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hNinv : (((N : ℝ) ^ 2)⁻¹) ^ ((1 : ℝ) / 4) = (N : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast (N : ℝ) 2,
        ← Real.rpow_mul hN_pos.le, ← Real.rpow_neg hN_pos.le]; congr 1; push_cast; ring
    rw [show 2 * (B * ((N : ℝ) ^ 2)⁻¹) = (2 * B) * ((N : ℝ) ^ 2)⁻¹ by ring,
      Real.mul_rpow (by positivity) hint_nn, Real.mul_rpow (by positivity) (by positivity),
      hNinv] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left (hmax N) (by positivity)).trans_eq ?_)
    rw [show (2 * B) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 2) *
        (C₀ * (N : ℝ) ^ ((3 : ℝ) / 4 + ε)) =
      (2 * B) ^ ((1 : ℝ) / 4) * C₀ *
        ((N : ℝ) ^ (-(1 : ℝ) / 2) * (N : ℝ) ^ ((3 : ℝ) / 4 + ε)) by ring, ← Real.rpow_add hN_pos]
    congr 2; ring
  have hQ_meas (Q) (hQ : Q ∈ 𝒬) : MeasurableSet Q := by
    rcases hrect Q hQ with ⟨_, _, _, _, -, -, -, rfl, -⟩
    exact measurableSet_Icc.prod measurableSet_Icc
  have hQ_int (Q) (hQ : Q ∈ 𝒬) :
      IntegrableOn (fun p : ℝ × ℝ ↦ ‖quadWeylSum N p.1 p.2‖ ^ 4) Q volume := by
    rcases hrect Q hQ with ⟨_, _, _, _, -, -, -, rfl, -⟩
    exact hf_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hU_meas : MeasurableSet (⋃ Q ∈ 𝒬, Q) :=
    MeasurableSet.biUnion 𝒬.countable_toSet hQ_meas
  have hunion_le : ∫ p in ⋃ Q ∈ 𝒬, Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 ≤
      ∑ Q ∈ 𝒬, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 := by
    rw [← integral_indicator hU_meas]
    have hsum_ind : ∑ Q ∈ 𝒬, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 =
        ∫ p, ∑ Q ∈ 𝒬, Q.indicator (fun p : ℝ × ℝ ↦ ‖quadWeylSum N p.1 p.2‖ ^ 4) p := by
      rw [integral_finsetSum 𝒬 fun Q hQ ↦
        (integrable_indicator_iff (hQ_meas Q hQ)).mpr (hQ_int Q hQ)]
      exact Finset.sum_congr rfl fun Q hQ ↦ (integral_indicator (hQ_meas Q hQ)).symm
    rw [hsum_ind]
    refine integral_mono ((integrable_indicator_iff hU_meas).mpr
      (integrableOn_finset_iUnion.mpr hQ_int))
      (integrable_finsetSum 𝒬 fun Q hQ ↦
        (integrable_indicator_iff (hQ_meas Q hQ)).mpr (hQ_int Q hQ)) fun p ↦ ?_
    by_cases hpU : p ∈ ⋃ Q ∈ 𝒬, Q
    · rw [Set.indicator_of_mem hpU]
      rcases Set.mem_iUnion₂.mp hpU with ⟨Q₀, hQ₀, hpQ₀⟩
      have hmem0 : Q₀.indicator (fun p : ℝ × ℝ ↦ ‖quadWeylSum N p.1 p.2‖ ^ 4) p =
          ‖quadWeylSum N p.1 p.2‖ ^ 4 := Set.indicator_of_mem hpQ₀ _
      rw [← hmem0]
      exact Finset.single_le_sum
        (f := fun Q : Set (ℝ × ℝ) ↦ Q.indicator (fun p : ℝ × ℝ ↦ ‖quadWeylSum N p.1 p.2‖ ^ 4) p)
        (fun Q _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) p) hQ₀
    · rw [Set.indicator_of_notMem hpU]
      exact Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) p
  have hunion_nn : 0 ≤ ∫ p in ⋃ Q ∈ 𝒬, Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 :=
    setIntegral_nonneg hU_meas fun _ _ ↦ by positivity
  exact ⟨hsum_rpow, (Real.rpow_le_rpow hunion_nn hunion_le (by norm_num)).trans hsum_rpow⟩

/-- Canonical scale-`(N, 1)` specialization of `weylCor_L4_le` for one-dimensional collections of
exact `N⁻¹ × N⁻²` axis-parallel rectangles contained in `[0, 1]²`. -/
theorem weylCor_scale_one_L4_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (N : ℕ), 1 ≤ N → ∀ (𝒬 : Finset (Set (ℝ × ℝ))),
      IsOneDimRectCollection 𝒬 →
      (∀ Q ∈ 𝒬, IsAxisParallelRect Q (N : ℝ)⁻¹ ((N : ℝ) ^ 2)⁻¹ ∧
        Q ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) →
      (∫ p in ⋃ Q ∈ 𝒬, Q, ‖quadWeylSum N p.1 p.2‖ ^ 4) ^ ((1 : ℝ) / 4) ≤
        C * (N : ℝ) ^ ((1 : ℝ) / 4 + ε) := by
  obtain ⟨C, hC, hbound⟩ := weylCor_L4_le zero_lt_one hε
  refine ⟨C, hC, fun N hN 𝒬 h𝒬 hrect ↦ (hbound N hN 𝒬 h𝒬 fun Q hQ ↦ ?_).2⟩
  rcases hrect Q hQ with ⟨⟨x₀, t₀, rfl⟩, hsub⟩
  refine ⟨x₀, t₀, (N : ℝ)⁻¹, ((N : ℝ) ^ 2)⁻¹, by positivity, by positivity,
    by rw [one_mul], rfl, fun x hx ↦ ?_⟩
  exact (@hsub (x, t₀) ⟨hx, ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩⟩).1

private lemma isOneDimRectCollection_singleton (Q : Set (ℝ × ℝ)) :
    IsOneDimRectCollection {Q} := fun _ _ ↦ by
  classical exact (Finset.card_filter_le _ _).trans (by simp)

/-- Sharpness lower bound for `weylCor_L4_le`: on the origin rectangle
`Q₀ = [0, 10⁻⁶ N⁻¹] × [0, 10⁻⁶ N⁻²]` (`N ≥ 1`), `{Q₀}` is a one-dimensional collection in
`[0, 1]²` and `(∫_{Q₀} ‖W_N‖^4)^{1/4} ≥ (2 · 10³)⁻¹ N^{1/4}`. -/
theorem weylCor_sharp_lower {N : ℕ} (hN : 1 ≤ N) :
    IsOneDimRectCollection
        {Set.Icc (0 : ℝ) (1 / (10 ^ 6 * (N : ℝ))) ×ˢ
          Set.Icc (0 : ℝ) (1 / (10 ^ 6 * (N : ℝ) ^ 2))} ∧
      Set.Icc (0 : ℝ) (1 / (10 ^ 6 * (N : ℝ))) ×ˢ
          Set.Icc (0 : ℝ) (1 / (10 ^ 6 * (N : ℝ) ^ 2)) ⊆
        Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧
      (1 / (2 * 10 ^ 3) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4) ≤
        (∫ p in Set.Icc (0 : ℝ) (1 / (10 ^ 6 * (N : ℝ))) ×ˢ
            Set.Icc (0 : ℝ) (1 / (10 ^ 6 * (N : ℝ) ^ 2)),
          ‖quadWeylSum N p.1 p.2‖ ^ 4) ^ ((1 : ℝ) / 4) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let dx : ℝ := 1 / (10 ^ 6 * (N : ℝ)); let dt : ℝ := 1 / (10 ^ 6 * (N : ℝ) ^ 2)
  let Q₀ : Set (ℝ × ℝ) := Set.Icc 0 dx ×ˢ Set.Icc 0 dt
  have hsub : Q₀ ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
    Set.prod_mono (Set.Icc_subset_Icc_right (div_le_one_of_le₀ (by nlinarith) (by positivity)))
      (Set.Icc_subset_Icc_right (div_le_one_of_le₀ (by nlinarith) (by positivity)))
  have hpt (p) (hp : p ∈ Q₀) : ((N : ℝ) / 2) ^ 4 ≤ ‖quadWeylSum N p.1 p.2‖ ^ 4 := by
    have hlip := norm_quadWeylSum_sub_le N p.1 p.2 0 0
    rw [quadWeylSum_zero_zero, sub_zero, sub_zero, abs_of_nonneg hp.1.1,
      abs_of_nonneg hp.2.1] at hlip
    have hdiff : ‖quadWeylSum N p.1 p.2 - (N : ℂ)‖ ≤ (4 * Real.pi / 10 ^ 6) * (N : ℝ) :=
      hlip.trans ((add_le_add (mul_le_mul_of_nonneg_left hp.1.2 (by positivity))
        (mul_le_mul_of_nonneg_left hp.2.2 (by positivity))).trans_eq
        (by dsimp [dx, dt]; field_simp [hN_pos.ne']; ring))
    have htri := norm_sub_norm_le (N : ℂ) (quadWeylSum N p.1 p.2)
    rw [Complex.norm_natCast, norm_sub_rev] at htri
    have hpi : Real.pi < 4 := Real.pi_lt_four
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) 4
  have hQ₀_rect : IsAxisParallelRect Q₀ dx dt := ⟨0, 0, by simp [Q₀]⟩
  have hQ₀_fin : volume Q₀ < ⊤ := by
    rw [hQ₀_rect.volume_eq]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hint_ge : dx * dt * ((N : ℝ) / 2) ^ 4 ≤ ∫ p in Q₀, ‖quadWeylSum N p.1 p.2‖ ^ 4 := by
    have hm := setIntegral_mono_on (integrableOn_const hQ₀_fin.ne)
      ((((continuous_quadWeylSum N).norm).pow 4).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)) (measurableSet_Icc.prod measurableSet_Icc) hpt
    rwa [setIntegral_const, smul_eq_mul, Measure.real, hQ₀_rect.volume_eq, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hm
  have hval : dx * dt * ((N : ℝ) / 2) ^ 4 =
      ((1 / (2 * 10 ^ 3) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := by
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hN_pos.le,
      show ((1 : ℝ) / 4) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
    dsimp [dx, dt]; field_simp [hN_pos.ne']
  rw [hval] at hint_ge
  have hrpow := Real.rpow_le_rpow (by positivity) hint_ge (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity),
    show (4 : ℕ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one] at hrpow
  exact ⟨isOneDimRectCollection_singleton Q₀, hsub, hrpow⟩

/-- Exact scale-`(N, 1)` sharpness witness for `weylCor_scale_one_L4_le`: there exists an exact
`N⁻¹ × N⁻²` axis-parallel rectangle `Q ⊆ [0, 1]²` (`N ≥ 1`) with
`(∫_Q ‖W_N‖^4)^{1/4} ≥ (2 · 10³)⁻¹ N^{1/4}`. -/
theorem weylCor_scale_one_sharp_lower {N : ℕ} (hN : 1 ≤ N) :
    ∃ Q : Set (ℝ × ℝ), IsOneDimRectCollection {Q} ∧
      IsAxisParallelRect Q (N : ℝ)⁻¹ ((N : ℝ) ^ 2)⁻¹ ∧
      Q ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧
      (1 / (2 * 10 ^ 3) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4) ≤
        (∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4) ^ ((1 : ℝ) / 4) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let Q₀ : Set (ℝ × ℝ) :=
    Set.Icc (0 : ℝ) (1 / (10 ^ 6 * (N : ℝ))) ×ˢ Set.Icc (0 : ℝ) (1 / (10 ^ 6 * (N : ℝ) ^ 2))
  let Q : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (N : ℝ)⁻¹ ×ˢ Set.Icc (0 : ℝ) ((N : ℝ) ^ 2)⁻¹
  have hQ₀_sub : Q₀ ⊆ Q := Set.prod_mono
    (Set.Icc_subset_Icc_right
      (by rw [← one_div]; exact one_div_le_one_div_of_le hN_pos (by linarith)))
    (Set.Icc_subset_Icc_right
      (by rw [← one_div]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)))
  have hmono : ∫ p in Q₀, ‖quadWeylSum N p.1 p.2‖ ^ 4 ≤ ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 :=
    setIntegral_mono_set
      ((((continuous_quadWeylSum N).norm).pow 4).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc))
      (Filter.Eventually.of_forall fun _ ↦ by positivity) hQ₀_sub.eventuallySubset
  have hnn : 0 ≤ ∫ p in Q₀, ‖quadWeylSum N p.1 p.2‖ ^ 4 :=
    setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun _ _ ↦ by positivity
  exact ⟨Q, isOneDimRectCollection_singleton Q, ⟨0, 0, by simp [Q]⟩,
    Set.prod_mono (Set.Icc_subset_Icc_right (inv_le_one_of_one_le₀ hN1))
      (Set.Icc_subset_Icc_right (inv_le_one_of_one_le₀ (by nlinarith))),
    (weylCor_sharp_lower hN).2.2.trans (Real.rpow_le_rpow hnn hmono (by norm_num))⟩

/-! ### Part 4: Arithmetic-Progression Weyl Sums -/

/-- Homogeneous arithmetic progression `{q, 2q, ..., kq}` of frequencies in `ℤ`. -/
def arithProgFreqs (q k : ℕ) : Finset ℤ :=
  (Finset.Icc 1 k).image (fun l : ℕ ↦ ((l * q : ℕ) : ℤ))

theorem arithProgFreqs_def (q k : ℕ) :
    arithProgFreqs q k = (Finset.Icc 1 k).image (fun l : ℕ ↦ ((l * q : ℕ) : ℤ)) := (rfl)

@[simp, grind =] theorem arithProgFreqs_zero_right (q : ℕ) : arithProgFreqs q 0 = ∅ := by
  simp [arithProgFreqs_def]

@[simp, grind =] theorem mem_arithProgFreqs {q k : ℕ} {n : ℤ} :
    n ∈ arithProgFreqs q k ↔ ∃ l ∈ Finset.Icc 1 k, ((l * q : ℕ) : ℤ) = n := by
  simp [arithProgFreqs_def]

private lemma mul_step_injective {q : ℕ} (hq : 1 ≤ q) :
    Function.Injective (fun l : ℕ ↦ ((l * q : ℕ) : ℤ)) := fun _ _ h ↦
  Nat.eq_of_mul_eq_mul_right hq (Int.ofNat.inj h)

/-- For `1 ≤ q`, `arithProgFreqs q k` has exact cardinality `k`. -/
theorem card_arithProgFreqs {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    (arithProgFreqs q k).card = k := by
  rw [arithProgFreqs_def, Finset.card_image_of_injective _ (mul_step_injective hq), Nat.card_Icc]
  omega

/-- When `1 ≤ q` and `k * q ≤ N`, `arithProgFreqs q k` is contained in `[1, N] ⊆ ℤ` and has
cardinality at most `N / q`. -/
theorem arithProgFreqs_subset_Icc {q k N : ℕ} (hq : 1 ≤ q) (hkq : k * q ≤ N) :
    arithProgFreqs q k ⊆ Finset.Icc (1 : ℤ) (N : ℤ) ∧
      (arithProgFreqs q k).card ≤ N / q := by
  refine ⟨fun n hn ↦ ?_, by rw [card_arithProgFreqs hq k]; exact (Nat.le_div_iff_mul_le hq).mpr hkq⟩
  rcases mem_arithProgFreqs.mp hn with ⟨l, hl, rfl⟩
  rw [Finset.mem_Icc] at hl ⊢
  exact ⟨by exact_mod_cast Nat.mul_pos hl.1 hq,
    by exact_mod_cast (Nat.mul_le_mul_right q hl.2).trans hkq⟩

/-- Pointwise space-time rescaling of the periodic Schrödinger sum over `arithProgFreqs q k`:
for `1 ≤ q`, `∑_{n ∈ {q, ..., kq}} e^{2πi (nx + n²t)} = W_k(q x, q² t)`. -/
theorem periodicSchrodingerSum_arithProgFreqs {q : ℕ} (hq : 1 ≤ q) (k : ℕ) (x t : ℝ) :
    AddCircle.periodicSchrodingerSum (fun _ ↦ 1) (arithProgFreqs q k) x t =
      quadWeylSum k ((q : ℝ) * x) ((q : ℝ) ^ 2 * t) := by
  rw [arithProgFreqs_def, AddCircle.periodicSchrodingerSum_def,
    Finset.sum_image fun _ _ _ _ h ↦ mul_step_injective hq h]
  simp only [one_mul, Int.cast_natCast]
  exact quadWeylSum_mul_step k q x t

/-- Pointwise rescaling of the unit-time maximal function over `arithProgFreqs q k`: for `1 ≤ q`,
`sup_{0 < t < 1} ‖∑_{n ∈ {q, ..., kq}} e^{2πi (nx + n²t)}‖ = quadWeylMax k (q x)`, and coincides
with the restricted supremum over `0 < t < q⁻²`. -/
theorem periodicSchrodingerMax_arithProgFreqs {q : ℕ} (hq : 1 ≤ q) (k : ℕ) (x : ℝ) :
    AddCircle.periodicSchrodingerMax (fun _ ↦ 1) (arithProgFreqs q k) x =
        quadWeylMax k ((q : ℝ) * x) ∧
      AddCircle.periodicSchrodingerMaxOn (fun _ ↦ 1) (arithProgFreqs q k)
          (Set.Ioo 0 (((q : ℝ) ^ 2)⁻¹)) x =
        quadWeylMax k ((q : ℝ) * x) := by
  have hq2_pos : (0 : ℝ) < (q : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hq) 2
  refine ⟨?_, ?_⟩
  · rw [AddCircle.periodicSchrodingerMax_eq_univ, AddCircle.periodicSchrodingerMaxOn_def,
      quadWeylMax_eq_sSup_univ]
    congr 1; ext y
    simp only [Set.mem_image, Set.mem_univ, true_and,
      periodicSchrodingerSum_arithProgFreqs hq k x]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨(q : ℝ) ^ 2 * t, ht⟩,
      fun ⟨s, hs⟩ ↦ ⟨s / (q : ℝ) ^ 2, by rwa [mul_div_cancel₀ _ hq2_pos.ne']⟩⟩
  · rw [AddCircle.periodicSchrodingerMaxOn_def, quadWeylMax_eq_sSup_Ioo]
    congr 1; ext y
    simp only [Set.mem_image, Set.mem_Ioo, periodicSchrodingerSum_arithProgFreqs hq k x]
    exact ⟨fun ⟨t, ⟨ht0, ht1⟩, ht⟩ ↦ ⟨(q : ℝ) ^ 2 * t,
        ⟨by positivity, (mul_lt_mul_of_pos_left ht1 hq2_pos).trans_eq
          (mul_inv_cancel₀ hq2_pos.ne')⟩, ht⟩,
      fun ⟨s, ⟨hs0, hs1⟩, hs⟩ ↦ ⟨s / (q : ℝ) ^ 2, ⟨div_pos hs0 hq2_pos, by
        rwa [div_lt_iff₀ hq2_pos, inv_mul_cancel₀ hq2_pos.ne']⟩,
        by rwa [mul_div_cancel₀ _ hq2_pos.ne']⟩⟩

private lemma intervalIntegral_comp_nat_mul_of_periodic {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_per : Function.Periodic g 1) {q : ℕ} (hq : 1 ≤ q) :
    ∫ x in (0 : ℝ)..1, g ((q : ℝ) * x) = ∫ y in (0 : ℝ)..1, g y := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hnat (n : ℕ) : ∫ y in (0 : ℝ)..(n : ℝ), g y = (n : ℝ) * ∫ y in (0 : ℝ)..1, g y := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_add, Nat.cast_one,
        ← intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable 0 m)
          (hg_cont.intervalIntegrable m (m + 1)), ih]
      have hshift := hg_per.intervalIntegral_add_eq (m : ℝ) 0
      rw [zero_add] at hshift; rw [hshift]; ring
  rw [intervalIntegral.integral_comp_mul_left _ hq_pos.ne', mul_zero, mul_one, smul_eq_mul,
    hnat q, inv_mul_cancel_left₀ hq_pos.ne']

/-- Exact $L^4$ spatial rescaling identity for arithmetic-progression Weyl sums: for `1 ≤ q`,
`∫_0^1 (sup_{0 < t < 1} ‖∑_{n ∈ {q, ..., kq}} e^{2πi (nx + n²t)}‖)^4 dx =
 ∫_0^1 (quadWeylMax k y)^4 dy`. -/
theorem integral_periodicSchrodingerMax_arithProgFreqs_pow_four {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    ∫ x in (0 : ℝ)..1,
        (AddCircle.periodicSchrodingerMax (fun _ ↦ 1) (arithProgFreqs q k) x) ^ 4 =
      ∫ y in (0 : ℝ)..1, (quadWeylMax k y) ^ 4 := by
  simp_rw [(periodicSchrodingerMax_arithProgFreqs hq k _).1]
  exact intervalIntegral_comp_nat_mul_of_periodic (g := fun y ↦ (quadWeylMax k y) ^ 4)
    (by fun_prop) (fun y ↦ by dsimp only; rw [quadWeylMax_periodic k y]) hq

/-- $L^4([0, 1])$ maximal estimate for quadratic Weyl sums over homogeneous arithmetic progressions
`{q, 2q, ..., kq} ⊆ [1, N]`: for every `ε > 0`, there exists `C > 0` such that whenever `1 ≤ q`
and `k * q ≤ N`,
`‖sup_{0 < t < 1} |∑_{n ∈ {q, ..., kq}} e^{2πi (n · + n² t)}|‖_{L^4([0, 1])} ≤
  C q^{-3/4} N^{3/4 + ε}`. -/
theorem arithProg_weylMaximal_L4 {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (N q k : ℕ), 1 ≤ q → k * q ≤ N →
      (∫ x in (0 : ℝ)..1,
        (AddCircle.periodicSchrodingerMax (fun _ ↦ 1) (arithProgFreqs q k) x) ^ 4) ^
          ((1 : ℝ) / 4) ≤
        C * (q : ℝ) ^ (-(3 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4 + ε) := by
  obtain ⟨C, hC, hmax⟩ := weylMaximal_L4 hε
  refine ⟨C, hC, fun N q k hq hkq ↦ ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [integral_periodicSchrodingerMax_arithProgFreqs_pow_four hq k]
  have hk_le : (k : ℝ) ≤ (N : ℝ) / (q : ℝ) := (le_div_iff₀ hq_pos).mpr (by exact_mod_cast hkq)
  have hpow : (k : ℝ) ^ ((3 : ℝ) / 4 + ε) ≤
      (q : ℝ) ^ (-(3 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4 + ε) := by
    refine (Real.rpow_le_rpow (Nat.cast_nonneg k) hk_le (by linarith)).trans ?_
    rw [Real.div_rpow (Nat.cast_nonneg N) hq_pos.le, div_eq_inv_mul, ← Real.rpow_neg hq_pos.le]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) (by linarith))
      (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  rw [mul_assoc]; exact (hmax k).trans (mul_le_mul_of_nonneg_left hpow hC.le)

/-- Circle formulation on `UnitAddCircle` of the arithmetic-progression $L^4$ maximal estimate. -/
theorem arithProg_weylMaximal_L4_circle {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (N q k : ℕ), 1 ≤ q → k * q ≤ N →
      (∫ x : UnitAddCircle,
        (AddCircle.periodicSchrodingerMaxCircle (fun _ ↦ 1) (arithProgFreqs q k)
          (Set.Ioo 0 1) x) ^ 4 ∂AddCircle.haarAddCircle) ^ ((1 : ℝ) / 4) ≤
        C * (q : ℝ) ^ (-(3 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4 + ε) := by
  obtain ⟨C, hC, hbound⟩ := arithProg_weylMaximal_L4 hε
  refine ⟨C, hC, fun N q k hq hkq ↦ ?_⟩
  rw [AddCircle.integral_haarAddCircle_eq_intervalIntegral]
  simp_rw [AddCircle.periodicSchrodingerMaxCircle_coe, ← AddCircle.periodicSchrodingerMax_def]
  exact hbound N q k hq hkq

/-- $L^2$-normalized maximal estimate for quadratic Weyl sums over `{q, 2q, ..., kq} ⊆ [1, N]`:
since `‖u(·, 0)‖_{L^2([0, 1])} = √k ≤ (N / q)^{1/2}`, the $L^4$ maximal norm satisfies
`‖sup_{0 < t < 1} |u(·, t)|‖_{L^4([0, 1])} ≤ C q^{-1/4} N^{1/4 + ε} ‖u(·, 0)‖_{L^2([0, 1])}`. -/
theorem arithProg_weylMaximal_L4_l2_normalized {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (N q k : ℕ), 1 ≤ q → k * q ≤ N →
      (∫ x in (0 : ℝ)..1,
        (AddCircle.periodicSchrodingerMax (fun _ ↦ 1) (arithProgFreqs q k) x) ^ 4) ^
          ((1 : ℝ) / 4) ≤
        C * (q : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4 + ε) *
          (∫ x in (0 : ℝ)..1,
            ‖AddCircle.periodicSchrodingerSum (fun _ ↦ 1) (arithProgFreqs q k) x 0‖ ^ 2) ^
              ((1 : ℝ) / 2) := by
  obtain ⟨C, hC, hmax⟩ := weylMaximal_L4 hε
  refine ⟨C, hC, fun N q k hq hkq ↦ ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [integral_periodicSchrodingerMax_arithProgFreqs_pow_four hq k,
    AddCircle.integral_norm_sq_periodicSchrodingerSum,
    show ∑ _n ∈ arithProgFreqs q k, ‖(1 : ℂ)‖ ^ 2 = (k : ℝ) by simp [card_arithProgFreqs hq k]]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [quadWeylMax_zero]
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
    have hsplit : (k : ℝ) ^ ((3 : ℝ) / 4 + ε) =
        (k : ℝ) ^ ((1 : ℝ) / 4 + ε) * (k : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hk_pos]; congr 1; ring
    have hk_le : (k : ℝ) ≤ (N : ℝ) / (q : ℝ) := (le_div_iff₀ hq_pos).mpr (by exact_mod_cast hkq)
    have hpow : (k : ℝ) ^ ((1 : ℝ) / 4 + ε) ≤
        (q : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4 + ε) := by
      refine (Real.rpow_le_rpow hk_pos.le hk_le (by linarith)).trans ?_
      rw [Real.div_rpow (Nat.cast_nonneg N) hq_pos.le, div_eq_inv_mul, ← Real.rpow_neg hq_pos.le]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) (by linarith))
        (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    refine (hmax k).trans ?_
    rw [hsplit, show C * (q : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4 + ε) *
        (k : ℝ) ^ ((1 : ℝ) / 2) =
      C * ((q : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4 + ε) *
        (k : ℝ) ^ ((1 : ℝ) / 2)) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (by positivity)) hC.le

end Papers.arxiv_2011_09885
end
end
