module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuxin Lin, Ning Hong, Baochang Shi, and Zhenhua Chai, "A multiple-relaxation-time lattice
Boltzmann model based four-level finite-difference scheme for one-dimensional diffusion equation",
arXiv:2012.10678 (v1), https://arxiv.org/abs/2012.10678v1, DOI: 10.1103/PhysRevE.104.015312.
Original paper copyright (c) 2020 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2012_10678.Accuracy

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sixth-Order Parameter Elimination and Exact Admissibility Threshold (`arXiv:2012.10678v1`)

Formalization of the parameter elimination and root-existence analysis in Section 3 (line 336 and
Figure 1) of Yuxin Lin, Ning Hong, Baochang Shi, and Zhenhua Chai, *A multiple-relaxation-time
lattice Boltzmann model based four-level finite-difference scheme for one-dimensional diffusion
equation* (`arXiv:2012.10678v1`, `manuscript.tex`):

1. Exact cubic elimination polynomial `sixthOrderCubic` obtained by eliminating `ω₀` and `s₂` from
   `meshFourier ω₀ s₁ = ε`, `fourthOrderResidual ω₀ s₁ s₂ ε = 0`, and
   `sixthOrderResidual ω₀ s₁ s₂ ε = 0`.
2. Sharp existence and necessity characterization `exists_sixthOrder_params_iff` showing that
   physical sixth-order parameters `(ω₀, s₁, s₂) ∈ (0, 1) × (0, 2) × (0, 2)` exist if and only
   if $0 < \epsilon < 1 / \sqrt{12}$ (with $4 / 5 \le \omega_0 < 1$).
3. Verified counterexample `erratum_epsMax_counterexample` at $\epsilon = 7 / 25 = 0.28 > 0.262$
   witnessing physical sixth-order roots above the paper's approximate bound $\epsilon_{\max}
   \approx 0.262$.

## Main declarations

* `Papers.arxiv_2012_10678.sixthOrderCubic`,
  `Papers.arxiv_2012_10678.sixthOrderCubic_def`,
  `Papers.arxiv_2012_10678.sixthOrderCubic_zero`,
  `Papers.arxiv_2012_10678.exists_sixthOrder_params_tight`,
  `Papers.arxiv_2012_10678.exists_sixthOrder_params`,
  `Papers.arxiv_2012_10678.exists_sixthOrder_params_of_lt_inv_sqrt`,
  `Papers.arxiv_2012_10678.lt_inv_twelve_of_sixthOrder_params`,
  `Papers.arxiv_2012_10678.exists_sixthOrder_params_iff`,
  `Papers.arxiv_2012_10678.erratum_epsMax_counterexample`.

## Source correspondence

`manuscript.tex` (, line 336, and Figure 1
):
* Equations,, and root-existence bound:
  `sixthOrderCubic`, `exists_sixthOrder_params_tight`, `exists_sixthOrder_params`,
  `exists_sixthOrder_params_of_lt_inv_sqrt`, `lt_inv_twelve_of_sixthOrder_params`,
  `exists_sixthOrder_params_iff`, `erratum_epsMax_counterexample`.

## Formalization Notes

Line 336 of `manuscript.tex` (`arXiv:2012.10678v1`) states that real roots of `\eqref{eq3-5}` and
`\eqref{eq3-6}` exist only under $0 < \epsilon \le \epsilon_{\max}$ with $\epsilon_{\max}$ about
$0.262$. In fact, positive physical solutions $(\omega_0, s_1, s_2) \in (0, 1) \times (0, 2) \times
(0, 2)$ exist if and only if $0 < \epsilon < 1 / \sqrt{12} \approx 0.288675$, witnessed above
$0.262$ at $\epsilon = 7 / 25 = 0.28$ by `erratum_epsMax_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2012_10678

section SixthOrderExistence

/-- Cubic elimination polynomial in `s₁` obtained by eliminating `ω₀` and `s₂` from
`meshFourier ω₀ s₁ = ε`, `fourthOrderResidual ω₀ s₁ s₂ ε = 0`, and
`sixthOrderResidual ω₀ s₁ s₂ ε = 0`. -/
noncomputable def sixthOrderCubic (ε s₁ : ℝ) : ℝ :=
  ((2 - s₁) * s₁ - 6 * (2 - s₁ - 2 * s₁ * ε) + (2 - s₁) * (6 * s₁ - 12) * ε) *
      (20 * ε * (1 + 6 * ε) * s₁ - 240 * ε ^ 2) +
    (2 - s₁) * (12 - 6 * s₁ - 12 * s₁ * ε) *
      ((1 + 10 * ε) ^ 2 * s₁ - 20 * ε * (1 + 6 * ε))

theorem sixthOrderCubic_def (ε s₁ : ℝ) :
    sixthOrderCubic ε s₁ =
      ((2 - s₁) * s₁ - 6 * (2 - s₁ - 2 * s₁ * ε) + (2 - s₁) * (6 * s₁ - 12) * ε) *
          (20 * ε * (1 + 6 * ε) * s₁ - 240 * ε ^ 2) +
        (2 - s₁) * (12 - 6 * s₁ - 12 * s₁ * ε) *
          ((1 + 10 * ε) ^ 2 * s₁ - 20 * ε * (1 + 6 * ε)) := rfl

@[simp, grind =]
theorem sixthOrderCubic_zero (ε : ℝ) : sixthOrderCubic ε 0 = 480 * ε * (12 * ε ^ 2 - 1) := by
  rw [sixthOrderCubic_def]; ring

private lemma sixthOrder_linear_combo (ω₀ s₁ s₂ ε : ℝ) :
    240 * sixthOrderResidual ω₀ s₁ s₂ ε + 20 * (6 * ε - 1) * fourthOrderResidual ω₀ s₁ s₂ ε =
      (20 * ε * (1 + 6 * ε) * s₁ - 240 * ε ^ 2) -
        ((1 + 10 * ε) ^ 2 * s₁ - 20 * ε * (1 + 6 * ε)) * s₂ := by
  rw [sixthOrderResidual_def, fourthOrderResidual_def]; ring

private lemma fourthOrder_cleared_eq {ω₀ s₁ s₂ ε : ℝ} (hs₁ : s₁ ≠ 0) (hs₁₂ : s₁ ≠ 2)
    (hε : meshFourier ω₀ s₁ = ε) :
    12 * (2 - s₁) * fourthOrderResidual ω₀ s₁ s₂ ε =
      ((2 - s₁) * s₁ - 6 * (2 - s₁ - 2 * s₁ * ε) + (2 - s₁) * (6 * s₁ - 12) * ε) * s₂ +
        (2 - s₁) * (12 - 6 * s₁ - 12 * s₁ * ε) := by
  rw [fourthOrderResidual_def, eq_of_meshFourier_eq hs₁ hs₁₂ hε]
  have h2s₁ : 2 - s₁ ≠ 0 := sub_ne_zero.mpr hs₁₂.symm
  field_simp [h2s₁]; ring

private lemma sixthOrder_of_cubic_eq {ε s₁ : ℝ} (hs₁_pos : 0 < s₁) (hs₁_lt : s₁ < 2)
    (hden : (1 + 10 * ε) ^ 2 * s₁ - 20 * ε * (1 + 6 * ε) ≠ 0)
    (hcub : sixthOrderCubic ε s₁ = 0) :
    let ω₀ := 1 - 2 * s₁ * ε / (2 - s₁)
    let s₂ := (20 * ε * (1 + 6 * ε) * s₁ - 240 * ε ^ 2) /
      ((1 + 10 * ε) ^ 2 * s₁ - 20 * ε * (1 + 6 * ε))
    meshFourier ω₀ s₁ = ε ∧
    fourthOrderResidual ω₀ s₁ s₂ ε = 0 ∧
    sixthOrderResidual ω₀ s₁ s₂ ε = 0 := by
  dsimp only
  set ω₀ : ℝ := 1 - 2 * s₁ * ε / (2 - s₁)
  set num_s₂ : ℝ := 20 * ε * (1 + 6 * ε) * s₁ - 240 * ε ^ 2
  set den_s₂ : ℝ := (1 + 10 * ε) ^ 2 * s₁ - 20 * ε * (1 + 6 * ε)
  set s₂ : ℝ := num_s₂ / den_s₂
  have h2s₁ : 2 - s₁ ≠ 0 := sub_ne_zero.mpr hs₁_lt.ne'
  have hm : meshFourier ω₀ s₁ = ε := by
    rw [meshFourier_def]; simp only [ω₀]; field_simp [hs₁_pos.ne', h2s₁]; ring
  have hr4 : fourthOrderResidual ω₀ s₁ s₂ ε = 0 := by
    have h4 := fourthOrder_cleared_eq hs₁_pos.ne' hs₁_lt.ne hm (s₂ := s₂)
    have hlin : 12 * (2 - s₁) * den_s₂ * fourthOrderResidual ω₀ s₁ s₂ ε = sixthOrderCubic ε s₁ := by
      rw [mul_assoc, mul_comm den_s₂, ← mul_assoc, h4, sixthOrderCubic_def]
      change (((2 - s₁) * s₁ - 6 * (2 - s₁ - 2 * s₁ * ε) + (2 - s₁) * (6 * s₁ - 12) * ε) *
          (num_s₂ / den_s₂) + (2 - s₁) * (12 - 6 * s₁ - 12 * s₁ * ε)) * den_s₂ = _
      field_simp [hden]; ring
    rw [hcub] at hlin
    exact (mul_eq_zero.mp hlin).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) h2s₁) hden)
  have hr6 : sixthOrderResidual ω₀ s₁ s₂ ε = 0 := by
    have hcomb := sixthOrder_linear_combo ω₀ s₁ s₂ ε
    rw [hr4, mul_zero, add_zero] at hcomb
    have hnum_zero : num_s₂ - den_s₂ * s₂ = 0 := by
      simp only [s₂, mul_div_cancel₀ _ hden, sub_self]
    change 240 * sixthOrderResidual ω₀ s₁ s₂ ε = num_s₂ - den_s₂ * s₂ at hcomb
    rw [hnum_zero] at hcomb; linarith
  exact ⟨hm, hr4, hr6⟩

private lemma sixthOrderCubic_scaled_frac {ε a d : ℝ} (hd : d ≠ 0) :
    d ^ 3 * sixthOrderCubic ε (a / d) =
      ((2 * d - a) * a - 6 * (2 * d - a - 2 * a * ε) * d +
          (2 * d - a) * (6 * a - 12 * d) * ε) *
        (20 * ε * (1 + 6 * ε) * a - 240 * ε ^ 2 * d) +
      (2 * d - a) * (12 * d - 6 * a - 12 * a * ε) *
        ((1 + 10 * ε) ^ 2 * a - 20 * ε * (1 + 6 * ε) * d) := by
  rw [sixthOrderCubic_def]; field_simp [hd]

private lemma sixthOrderCubic_two_div_pos {ε : ℝ} (hε_pos : 0 < ε) (h60 : 60 * ε ^ 2 ≠ 1) :
    0 < sixthOrderCubic ε (2 / (1 + 10 * ε)) := by
  have h110_pos : 0 < 1 + 10 * ε := by positivity
  have hval := sixthOrderCubic_scaled_frac (ε := ε) (a := 2) (d := 1 + 10 * ε) h110_pos.ne'
  have hsimp : ((2 * (1 + 10 * ε) - 2) * 2 - 6 * (2 * (1 + 10 * ε) - 2 - 2 * 2 * ε) * (1 + 10 * ε) +
        (2 * (1 + 10 * ε) - 2) * (6 * 2 - 12 * (1 + 10 * ε)) * ε) *
      (20 * ε * (1 + 6 * ε) * 2 - 240 * ε ^ 2 * (1 + 10 * ε)) +
      (2 * (1 + 10 * ε) - 2) * (12 * (1 + 10 * ε) - 6 * 2 - 12 * 2 * ε) *
      ((1 + 10 * ε) ^ 2 * 2 - 20 * ε * (1 + 6 * ε) * (1 + 10 * ε)) =
      1600 * ε ^ 2 * (1 - 60 * ε ^ 2) ^ 2 := by ring
  rw [hsimp] at hval
  have hrhs : 0 < 1600 * ε ^ 2 * (1 - 60 * ε ^ 2) ^ 2 :=
    mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr h60.symm))
  have hpow : 0 < (1 + 10 * ε) ^ 3 := pow_pos h110_pos 3
  nlinarith

private lemma sixthOrderCubic_s1_s2two_neg {ε : ℝ} (hε_pos : 0 < ε) (h60 : 60 * ε ^ 2 < 1) :
    sixthOrderCubic ε (20 * ε / (1 + 10 * ε + 40 * ε ^ 2)) < 0 := by
  have hpoly_pos : 0 < 1 + 10 * ε + 40 * ε ^ 2 := by positivity
  have hval := sixthOrderCubic_scaled_frac (ε := ε) (a := 20 * ε)
    (d := 1 + 10 * ε + 40 * ε ^ 2) hpoly_pos.ne'
  have hsimp : ((2 * (1 + 10 * ε + 40 * ε ^ 2) - 20 * ε) * (20 * ε) -
        6 * (2 * (1 + 10 * ε + 40 * ε ^ 2) - 20 * ε - 2 * (20 * ε) * ε) *
          (1 + 10 * ε + 40 * ε ^ 2) +
        (2 * (1 + 10 * ε + 40 * ε ^ 2) - 20 * ε) *
          (6 * (20 * ε) - 12 * (1 + 10 * ε + 40 * ε ^ 2)) * ε) *
      (20 * ε * (1 + 6 * ε) * (20 * ε) - 240 * ε ^ 2 * (1 + 10 * ε + 40 * ε ^ 2)) +
      (2 * (1 + 10 * ε + 40 * ε ^ 2) - 20 * ε) *
        (12 * (1 + 10 * ε + 40 * ε ^ 2) - 6 * (20 * ε) - 12 * (20 * ε) * ε) *
      ((1 + 10 * ε) ^ 2 * (20 * ε) - 20 * ε * (1 + 6 * ε) * (1 + 10 * ε + 40 * ε ^ 2)) =
      -(208 * ε + 5440 * ε ^ 3 + 76800 * ε ^ 5) * (80 * ε ^ 2 * (1 - 60 * ε ^ 2)) := by ring
  rw [hsimp] at hval
  have hp1 : 0 < 208 * ε + 5440 * ε ^ 3 + 76800 * ε ^ 5 := by positivity
  have hp2 : 0 < 80 * ε ^ 2 * (1 - 60 * ε ^ 2) := mul_pos (by positivity) (sub_pos.mpr h60)
  have hpow : 0 < (1 + 10 * ε + 40 * ε ^ 2) ^ 3 := pow_pos hpoly_pos 3
  nlinarith

private lemma s1_hi_lt_two {ε : ℝ} (hε : 0 < ε) : 2 / (1 + 10 * ε) < 2 :=
  div_lt_self (by norm_num) (by linarith)

private lemma omega0_bounds_of_s1_lt {ε s₁ : ℝ} (hε : 0 < ε) (hs₁_pos : 0 < s₁)
    (hs₁_hi : s₁ ≤ 2 / (1 + 10 * ε)) :
    let ω₀ := 1 - 2 * s₁ * ε / (2 - s₁)
    4 / 5 ≤ ω₀ ∧ ω₀ < 1 ∧ 0 < s₁ ∧ s₁ < 2 := by
  have hden1 : 0 < 1 + 10 * ε := by positivity
  have hs₁_lt2 : s₁ < 2 := hs₁_hi.trans_lt (s1_hi_lt_two hε)
  have h2s₁ : 0 < 2 - s₁ := sub_pos.mpr hs₁_lt2
  have hmul : s₁ * (1 + 10 * ε) ≤ 2 := (le_div_iff₀ hden1).mp hs₁_hi
  have hdiv_le : 2 * s₁ * ε / (2 - s₁) ≤ 1 / 5 := by rw [div_le_iff₀ h2s₁]; linarith
  have hlt1 : 1 - 2 * s₁ * ε / (2 - s₁) < 1 := by
    rw [sub_lt_self_iff]; exact div_pos (mul_pos (mul_pos (by norm_num) hs₁_pos) hε) h2s₁
  exact ⟨by linarith, hlt1, hs₁_pos, hs₁_lt2⟩

/-- Existence of sixth-order parameters `(ω₀, s₁, s₂)` with `4 / 5 ≤ ω₀ < 1`, `0 < s₁ < 2`, and
`0 < s₂ < 2` for every `ε > 0` with `12 * ε ^ 2 < 1`. -/
theorem exists_sixthOrder_params_tight {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : 12 * ε ^ 2 < 1) :
    ∃ ω₀ s₁ s₂ : ℝ,
      4 / 5 ≤ ω₀ ∧ ω₀ < 1 ∧ 0 < s₁ ∧ s₁ < 2 ∧ 0 < s₂ ∧ s₂ < 2 ∧
      meshFourier ω₀ s₁ = ε ∧
      fourthOrderResidual ω₀ s₁ s₂ ε = 0 ∧
      sixthOrderResidual ω₀ s₁ s₂ ε = 0 := by
  have h110_pos : 0 < 1 + 10 * ε := by positivity
  have hpoly_pos : 0 < 1 + 10 * ε + 40 * ε ^ 2 := by positivity
  set s1_hi : ℝ := 2 / (1 + 10 * ε)
  set s1_two : ℝ := 20 * ε / (1 + 10 * ε + 40 * ε ^ 2)
  have hs1_hi_pos : 0 < s1_hi := div_pos (by norm_num) h110_pos
  have hcont : Continuous (fun s₁ : ℝ ↦ sixthOrderCubic ε s₁) := by
    dsimp only [sixthOrderCubic]; fun_prop
  rcases lt_trichotomy (60 * ε ^ 2) 1 with h60_lt | h60_eq | h60_gt
  · have hs1_two_pos : 0 < s1_two := div_pos (mul_pos (by norm_num) hε_pos) hpoly_pos
    have h1_sub_60 : 0 < 1 - 60 * ε ^ 2 := sub_pos.mpr h60_lt
    have hs1_two_lt_hi : s1_two < s1_hi := by
      rw [← sub_pos]
      have hdiff : s1_hi - s1_two =
          2 * (1 - 60 * ε ^ 2) / ((1 + 10 * ε) * (1 + 10 * ε + 40 * ε ^ 2)) := by
        simp only [s1_hi, s1_two]; field_simp [h110_pos.ne', hpoly_pos.ne']; ring
      rw [hdiff]; positivity
    obtain ⟨s₁, hs₁_mem, hcub⟩ := intermediate_value_Ioo hs1_two_lt_hi.le hcont.continuousOn
      ⟨sixthOrderCubic_s1_s2two_neg hε_pos h60_lt, sixthOrderCubic_two_div_pos hε_pos h60_lt.ne⟩
    have hs₁_gt_two : s1_two < s₁ := hs₁_mem.1
    have hs₁_pos : 0 < s₁ := hs1_two_pos.trans hs₁_gt_two
    have hden_pos : 0 < (1 + 10 * ε) ^ 2 * s₁ - 20 * ε * (1 + 6 * ε) := by
      have h0 : (1 + 10 * ε) ^ 2 * s1_two - 20 * ε * (1 + 6 * ε) =
          80 * ε ^ 2 * (1 - 60 * ε ^ 2) / (1 + 10 * ε + 40 * ε ^ 2) := by
        simp only [s1_two]; field_simp [hpoly_pos.ne']; ring
      have h0p : 0 < (1 + 10 * ε) ^ 2 * s1_two - 20 * ε * (1 + 6 * ε) := by rw [h0]; positivity
      have hslope : 0 < (1 + 10 * ε) ^ 2 := sq_pos_of_pos h110_pos
      nlinarith
    have hnum_sub_two_den_neg : (20 * ε * (1 + 6 * ε) * s₁ - 240 * ε ^ 2) -
        2 * ((1 + 10 * ε) ^ 2 * s₁ - 20 * ε * (1 + 6 * ε)) < 0 := by
      have hid : (20 * ε * (1 + 6 * ε) * s₁ - 240 * ε ^ 2) -
            2 * ((1 + 10 * ε) ^ 2 * s₁ - 20 * ε * (1 + 6 * ε)) =
          -2 * (1 + 10 * ε + 40 * ε ^ 2) * (s₁ - s1_two) := by
        simp only [s1_two]; field_simp [hpoly_pos.ne']; ring
      rw [hid]; have hdiff_pos : 0 < s₁ - s1_two := sub_pos.mpr hs₁_gt_two; nlinarith
    have hnum_pos : 0 < 20 * ε * (1 + 6 * ε) * s₁ - 240 * ε ^ 2 := by
      have h0 : 20 * ε * (1 + 6 * ε) * s1_two - 240 * ε ^ 2 =
          160 * ε ^ 2 * (1 - 60 * ε ^ 2) / (1 + 10 * ε + 40 * ε ^ 2) := by
        simp only [s1_two]; field_simp [hpoly_pos.ne']; ring
      have h0p : 0 < 20 * ε * (1 + 6 * ε) * s1_two - 240 * ε ^ 2 := by rw [h0]; positivity
      have hslope : 0 < 20 * ε * (1 + 6 * ε) := by positivity
      nlinarith
    obtain ⟨hω₀_ge, hω₀_lt, _, hs₁_lt2⟩ := omega0_bounds_of_s1_lt hε_pos hs₁_pos hs₁_mem.2.le
    obtain ⟨hm, hr4, hr6⟩ := sixthOrder_of_cubic_eq hs₁_pos hs₁_lt2 hden_pos.ne' hcub
    exact ⟨_, s₁, _, hω₀_ge, hω₀_lt, hs₁_pos, hs₁_lt2,
      div_pos hnum_pos hden_pos, (div_lt_iff₀ hden_pos).mpr (by linarith), hm, hr4, hr6⟩
  · have hε2 : ε ^ 2 = 1 / 60 := by linarith
    refine ⟨4 / 5, s1_hi, 2 - s1_hi, le_rfl, by norm_num, hs1_hi_pos, s1_hi_lt_two hε_pos,
      sub_pos.mpr (s1_hi_lt_two hε_pos), by linarith, ?_, ?_, ?_⟩
    · rw [meshFourier_def]; simp only [s1_hi]; field_simp [h110_pos.ne']; ring
    · rw [fourthOrderResidual_def]; simp only [s1_hi]; field_simp [h110_pos.ne']
      ring_nf; rw [show ε ^ 3 = ε * ε ^ 2 by ring, hε2]; ring
    · rw [sixthOrderResidual_def]; simp only [s1_hi]; field_simp [h110_pos.ne']
      ring_nf; rw [show ε ^ 4 = (ε ^ 2) ^ 2 by ring, show ε ^ 3 = ε * ε ^ 2 by ring, hε2]; ring
  · have hcub_zero_neg : sixthOrderCubic ε 0 < 0 := by
      rw [sixthOrderCubic_zero]; have h12_sub : 12 * ε ^ 2 - 1 < 0 := sub_neg.mpr hε_lt; nlinarith
    obtain ⟨s₁, hs₁_mem, hcub⟩ := intermediate_value_Ioo hs1_hi_pos.le hcont.continuousOn
      ⟨hcub_zero_neg, sixthOrderCubic_two_div_pos hε_pos h60_gt.ne'⟩
    have hs₁_pos : 0 < s₁ := hs₁_mem.1
    have hs₁_lt_hi : s₁ < s1_hi := hs₁_mem.2
    have hden_neg : (1 + 10 * ε) ^ 2 * s₁ - 20 * ε * (1 + 6 * ε) < 0 := by
      have h0 : (1 + 10 * ε) ^ 2 * s1_hi - 20 * ε * (1 + 6 * ε) = 2 * (1 - 60 * ε ^ 2) := by
        simp only [s1_hi]; field_simp [h110_pos.ne']; ring
      have hhi : (1 + 10 * ε) ^ 2 * s1_hi - 20 * ε * (1 + 6 * ε) < 0 := by rw [h0]; linarith
      have hslope : 0 < (1 + 10 * ε) ^ 2 := sq_pos_of_pos h110_pos
      nlinarith
    have hnum_neg : 20 * ε * (1 + 6 * ε) * s₁ - 240 * ε ^ 2 < 0 := by
      have h0 : 20 * ε * (1 + 6 * ε) * s1_hi - 240 * ε ^ 2 =
          40 * ε * (1 - 60 * ε ^ 2) / (1 + 10 * ε) := by
        simp only [s1_hi]; field_simp [h110_pos.ne']; ring
      have hhi : 20 * ε * (1 + 6 * ε) * s1_hi - 240 * ε ^ 2 < 0 := by
        rw [h0]; exact div_neg_of_neg_of_pos (by nlinarith) h110_pos
      have hslope : 0 < 20 * ε * (1 + 6 * ε) := by positivity
      nlinarith
    have hs1_hi_lt_two : s1_hi < s1_two := by
      rw [← sub_pos]
      have hdiff : s1_two - s1_hi =
          2 * (60 * ε ^ 2 - 1) / ((1 + 10 * ε) * (1 + 10 * ε + 40 * ε ^ 2)) := by
        simp only [s1_hi, s1_two]; field_simp [h110_pos.ne', hpoly_pos.ne']; ring
      rw [hdiff]; exact div_pos (by linarith) (mul_pos h110_pos hpoly_pos)
    have hnum_sub_two_den_pos : 0 < (20 * ε * (1 + 6 * ε) * s₁ - 240 * ε ^ 2) -
        2 * ((1 + 10 * ε) ^ 2 * s₁ - 20 * ε * (1 + 6 * ε)) := by
      have hid : (20 * ε * (1 + 6 * ε) * s₁ - 240 * ε ^ 2) -
            2 * ((1 + 10 * ε) ^ 2 * s₁ - 20 * ε * (1 + 6 * ε)) =
          2 * (1 + 10 * ε + 40 * ε ^ 2) * (s1_two - s₁) := by
        simp only [s1_two]; field_simp [hpoly_pos.ne']; ring
      rw [hid]; have hdiff_pos : 0 < s1_two - s₁ := sub_pos.mpr (hs₁_lt_hi.trans hs1_hi_lt_two)
      nlinarith
    obtain ⟨hω₀_ge, hω₀_lt, _, hs₁_lt2⟩ := omega0_bounds_of_s1_lt hε_pos hs₁_pos hs₁_lt_hi.le
    obtain ⟨hm, hr4, hr6⟩ := sixthOrder_of_cubic_eq hs₁_pos hs₁_lt2 hden_neg.ne hcub
    exact ⟨_, s₁, _, hω₀_ge, hω₀_lt, hs₁_pos, hs₁_lt2,
      div_pos_of_neg_of_neg hnum_neg hden_neg, (div_lt_iff_of_neg hden_neg).mpr (by linarith),
      hm, hr4, hr6⟩

/-- Existence of sixth-order parameters `(ω₀, s₁, s₂)` in `(0, 1) × (0, 2) × (0, 2)` for every
`ε > 0` with `12 * ε ^ 2 < 1`. -/
theorem exists_sixthOrder_params {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : 12 * ε ^ 2 < 1) :
    ∃ ω₀ s₁ s₂ : ℝ,
      0 < ω₀ ∧ ω₀ < 1 ∧ 0 < s₁ ∧ s₁ < 2 ∧ 0 < s₂ ∧ s₂ < 2 ∧
      meshFourier ω₀ s₁ = ε ∧
      fourthOrderResidual ω₀ s₁ s₂ ε = 0 ∧
      sixthOrderResidual ω₀ s₁ s₂ ε = 0 := by
  obtain ⟨ω₀, s₁, s₂, hω₀_ge, hω₀_lt, hs₁_pos, hs₁_lt, hs₂_pos, hs₂_lt, hε, h4, h6⟩ :=
    exists_sixthOrder_params_tight hε_pos hε_lt
  exact ⟨ω₀, s₁, s₂, by linarith, hω₀_lt, hs₁_pos, hs₁_lt, hs₂_pos, hs₂_lt, hε, h4, h6⟩

/-- Existence of sixth-order parameters `(ω₀, s₁, s₂)` in `(0, 1) × (0, 2) × (0, 2)` for every
`0 < ε < 1 / √12`. -/
theorem exists_sixthOrder_params_of_lt_inv_sqrt {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt : ε < 1 / Real.sqrt 12) :
    ∃ ω₀ s₁ s₂ : ℝ,
      0 < ω₀ ∧ ω₀ < 1 ∧ 0 < s₁ ∧ s₁ < 2 ∧ 0 < s₂ ∧ s₂ < 2 ∧
      meshFourier ω₀ s₁ = ε ∧
      fourthOrderResidual ω₀ s₁ s₂ ε = 0 ∧
      sixthOrderResidual ω₀ s₁ s₂ ε = 0 := by
  have hsq12 : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 12 := Real.sqrt_pos.mpr (by norm_num)
  have hmul : ε * Real.sqrt 12 < 1 := (lt_div_iff₀ hsqrt_pos).mp hε_lt
  have hmul_nonneg : 0 ≤ ε * Real.sqrt 12 := mul_nonneg hε_pos.le hsqrt_pos.le
  have hsq : (ε * Real.sqrt 12) ^ 2 < 1 ^ 2 := by nlinarith
  have h12 : 12 * ε ^ 2 < 1 := by nlinarith [hsq12]
  exact exists_sixthOrder_params hε_pos h12

/-- Necessity of the exact threshold `12 * ε ^ 2 < 1` (`ε < 1 / √12`) for sixth-order parameters
with `0 < ω₀ < 1` and `0 < s₁ < 2`. -/
theorem lt_inv_twelve_of_sixthOrder_params {ω₀ s₁ s₂ ε : ℝ}
    (hω₀_pos : 0 < ω₀) (hω₀_lt : ω₀ < 1) (hs₁_pos : 0 < s₁) (hs₁_lt : s₁ < 2)
    (hε : meshFourier ω₀ s₁ = ε) (h4 : fourthOrderResidual ω₀ s₁ s₂ ε = 0)
    (h6 : sixthOrderResidual ω₀ s₁ s₂ ε = 0) :
    12 * ε ^ 2 < 1 := by
  by_contra hge
  push Not at hge
  have hε_pos : 0 < ε := hε ▸ meshFourier_pos hω₀_lt hs₁_pos hs₁_lt
  have h60_gt : 1 < 60 * ε ^ 2 := by nlinarith
  have h12_pos : 0 < 1 + 2 * ε := by positivity
  set num_s₂ : ℝ := 20 * ε * (1 + 6 * ε) * s₁ - 240 * ε ^ 2
  set den_s₂ : ℝ := (1 + 10 * ε) ^ 2 * s₁ - 20 * ε * (1 + 6 * ε)
  have hcomb := sixthOrder_linear_combo ω₀ s₁ s₂ ε
  rw [h4, h6, mul_zero, mul_zero, add_zero] at hcomb
  change 0 = num_s₂ - den_s₂ * s₂ at hcomb
  have hden_ne : den_s₂ ≠ 0 := by
    intro hden0
    rw [hden0, zero_mul, sub_zero] at hcomb
    have hnum0 : num_s₂ = 0 := hcomb.symm
    have hid : (1 + 10 * ε) ^ 2 * num_s₂ - 20 * ε * (1 + 6 * ε) * den_s₂ =
        160 * ε ^ 2 * (1 - 60 * ε ^ 2) := by simp only [num_s₂, den_s₂]; ring
    rw [hnum0, hden0, mul_zero, mul_zero, sub_zero] at hid
    nlinarith
  have hs₂_eq : s₂ = num_s₂ / den_s₂ := (eq_div_iff hden_ne).mpr (by linarith)
  have hcub0 : sixthOrderCubic ε s₁ = 0 := by
    have hcl := fourthOrder_cleared_eq hs₁_pos.ne' hs₁_lt.ne hε (s₂ := s₂)
    rw [h4, mul_zero, hs₂_eq] at hcl
    have hmul := congrArg (· * den_s₂) hcl
    rw [sixthOrderCubic_def]
    calc
      ((2 - s₁) * s₁ - 6 * (2 - s₁ - 2 * s₁ * ε) + (2 - s₁) * (6 * s₁ - 12) * ε) * num_s₂ +
          (2 - s₁) * (12 - 6 * s₁ - 12 * s₁ * ε) * den_s₂
        = (((2 - s₁) * s₁ - 6 * (2 - s₁ - 2 * s₁ * ε) + (2 - s₁) * (6 * s₁ - 12) * ε) *
            (num_s₂ / den_s₂) + (2 - s₁) * (12 - 6 * s₁ - 12 * s₁ * ε)) * den_s₂ := by
          field_simp [hden_ne]
      _ = 0 * den_s₂ := hmul.symm
      _ = 0 := zero_mul den_s₂
  set t : ℝ := s₁ * (1 + 2 * ε) / 2
  have ht_pos : 0 < t := div_pos (mul_pos hs₁_pos h12_pos) (by norm_num)
  have hω₀_eq := eq_of_meshFourier_eq hs₁_pos.ne' hs₁_lt.ne hε
  have h2s₁ : 0 < 2 - s₁ := sub_pos.mpr hs₁_lt
  have hs₁_bound : s₁ * (1 + 2 * ε) < 2 := by
    have hpos_mul : 0 < 1 - 2 * s₁ * ε / (2 - s₁) := hω₀_eq ▸ hω₀_pos
    have hdiv_lt : 2 * s₁ * ε < 2 - s₁ := (div_lt_one h2s₁).mp (sub_pos.mp hpos_mul)
    linarith
  have ht_lt : t < 1 := (div_lt_one (by norm_num)).mpr hs₁_bound
  have hs₁_eq : s₁ = 2 * t / (1 + 2 * ε) := by simp only [t]; field_simp [h12_pos.ne']
  have hbern : (1 + 2 * ε) ^ 3 * sixthOrderCubic ε s₁ =
      (480 * ε * (1 + 2 * ε) ^ 3 * (12 * ε ^ 2 - 1)) * (1 - t) ^ 3 +
      (48 + 192 * ε + 1152 * ε ^ 2 + 3840 * ε ^ 3 + 38400 * ε ^ 4 +
        138240 * ε ^ 5 + 138240 * ε ^ 6) * t * (1 - t) ^ 2 +
      (ε * (1 + 2 * ε) * (69120 * ε ^ 4 - 224)) * t ^ 2 * (1 - t) +
      (320 * ε ^ 2 * (12 * ε ^ 2 - 1) ^ 2) * t ^ 3 := by
    have hscaled := sixthOrderCubic_scaled_frac (ε := ε) (a := 2 * t) (d := 1 + 2 * ε) h12_pos.ne'
    rw [hs₁_eq, hscaled]; ring
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt
  have hc0 : 0 ≤ (480 * ε * (1 + 2 * ε) ^ 3 * (12 * ε ^ 2 - 1)) * (1 - t) ^ 3 := by
    have h12_nonneg : 0 ≤ 12 * ε ^ 2 - 1 := sub_nonneg.mpr hge
    positivity
  have hc1 : 0 < (48 + 192 * ε + 1152 * ε ^ 2 + 3840 * ε ^ 3 + 38400 * ε ^ 4 +
      138240 * ε ^ 5 + 138240 * ε ^ 6) * t * (1 - t) ^ 2 := by positivity
  have hc2 : 0 ≤ (ε * (1 + 2 * ε) * (69120 * ε ^ 4 - 224)) * t ^ 2 * (1 - t) := by
    have h144 : 1 ≤ 144 * ε ^ 4 := by nlinarith
    have h69120 : 0 ≤ 69120 * ε ^ 4 - 224 := by linarith
    positivity
  have hc3 : 0 ≤ (320 * ε ^ 2 * (12 * ε ^ 2 - 1) ^ 2) * t ^ 3 := by positivity
  rw [hcub0, mul_zero] at hbern
  linarith

/-- Necessary and sufficient characterization for sixth-order parameters in
`(0, 1) × (0, 2) × (0, 2)`: `0 < ε` and `12 * ε ^ 2 < 1`. -/
theorem exists_sixthOrder_params_iff {ε : ℝ} :
    (∃ ω₀ s₁ s₂ : ℝ,
      0 < ω₀ ∧ ω₀ < 1 ∧ 0 < s₁ ∧ s₁ < 2 ∧ 0 < s₂ ∧ s₂ < 2 ∧
      meshFourier ω₀ s₁ = ε ∧
      fourthOrderResidual ω₀ s₁ s₂ ε = 0 ∧
      sixthOrderResidual ω₀ s₁ s₂ ε = 0) ↔ 0 < ε ∧ 12 * ε ^ 2 < 1 := by
  constructor
  · rintro ⟨ω₀, s₁, _, hω₀_pos, hω₀_lt, hs₁_pos, hs₁_lt, _, _, hε, h4, h6⟩
    exact ⟨hε ▸ meshFourier_pos hω₀_lt hs₁_pos hs₁_lt,
      lt_inv_twelve_of_sixthOrder_params hω₀_pos hω₀_lt hs₁_pos hs₁_lt hε h4 h6⟩
  · rintro ⟨hε_pos, hε_lt⟩
    exact exists_sixthOrder_params hε_pos hε_lt

/-- Explicit counterexample to the paper's approximate bound `ε_max ≈ 0.262`: at
`ε = 7 / 25 = 0.28 > 0.262`, genuine physical sixth-order parameters exist in
`(0, 1) × (0, 2) × (0, 2)`. -/
theorem erratum_epsMax_counterexample :
    (0.262 : ℝ) < (7 / 25 : ℝ) ∧
    ∃ ω₀ s₁ s₂ : ℝ,
      0 < ω₀ ∧ ω₀ < 1 ∧ 0 < s₁ ∧ s₁ < 2 ∧ 0 < s₂ ∧ s₂ < 2 ∧
      meshFourier ω₀ s₁ = 7 / 25 ∧
      fourthOrderResidual ω₀ s₁ s₂ (7 / 25) = 0 ∧
      sixthOrderResidual ω₀ s₁ s₂ (7 / 25) = 0 :=
  ⟨by norm_num, exists_sixthOrder_params (by norm_num) (by norm_num)⟩

end SixthOrderExistence

end Papers.arxiv_2012_10678
