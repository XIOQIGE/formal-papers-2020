module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh J. Bagul, Ramkrishna M. Dhaigude,
   Barkat A. Bhayo, Vinay M. Raut, "Wilker and Huygens type inequalities for mixed
   trigonometric-hyperbolic functions", arXiv:2009.10527 (v1), https://arxiv.org/abs/2009.10527v1,
   DOI: https://doi.org/10.32513/tmj/19322008134. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Elementary Trigonometric and Hyperbolic Inequalities

Formalization of the preliminary trigonometric and hyperbolic inequalities from
Yogesh J. Bagul, Ramkrishna M. Dhaigude, Barkat A. Bhayo, and Vinay M. Raut,
*Wilker and Huygens type inequalities for mixed trigonometric-hyperbolic functions*
(`arXiv:2009.10527v1`):

- Klen–Visuri–Vuorinen bounds: `1 - x ^ 2 / 6 < sin x / x < x / sinh x` for `x ∈ (0, π / 2)`.
- Bercu–Wu lower bound: `1 + 5 * x ^ 2 / (x ^ 2 + 15) < x / tanh x` for `x ≠ 0`.
- Adamović–Mitrinović inequality: `cos x < (sin x / x) ^ 3` and `(x / sin x) ^ 2 < tan x / x`
  for `x ∈ (0, π / 2)`.
- Bagul–Chesneau inequality: `x / tanh x < (x / sin x) ^ 2` for `x ∈ (0, π / 2)`.
- Combined comparison: `x / tanh x < tan x / x` for `x ∈ (0, π / 2)`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2009_10527

private lemma strictMonoOn_Ici_of_hasDerivAt_pos {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ici 0))
    (hderiv : ∀ x ∈ Set.Ioi 0, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Set.Ioi 0, 0 < f' x) :
    StrictMonoOn f (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont ?_
  intro x hx
  rw [interior_Ici] at hx
  rw [(hderiv x hx).deriv]
  exact hpos x hx

private lemma strictMonoOn_Ico_of_hasDerivAt_pos {b : ℝ} {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ico 0 b))
    (hderiv : ∀ x ∈ Set.Ioo 0 b, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Set.Ioo 0 b, 0 < f' x) :
    StrictMonoOn f (Set.Ico 0 b) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 b) hcont ?_
  intro x hx
  rw [interior_Ico] at hx
  rw [(hderiv x hx).deriv]
  exact hpos x hx

/-- Lower cubic Taylor bound for `sin x / x` on `(0, ∞)`: `1 - x ^ 2 / 6 < sin x / x`. -/
theorem one_sub_sq_div_six_lt_sin_div_self {x : ℝ} (hx : 0 < x) :
    1 - x ^ 2 / 6 < Real.sin x / x := by
  let g : ℝ → ℝ := fun t ↦ Real.sin t - t + t ^ 3 / 6
  let g₁ : ℝ → ℝ := fun t ↦ Real.cos t - 1 + t ^ 2 / 2
  let g₂ : ℝ → ℝ := fun t ↦ t - Real.sin t
  have hsq : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := fun t ↦ by
    have hd := (hasDerivAt_id t).fun_mul (hasDerivAt_id t)
    simp only [sq, id_eq] at hd ⊢
    exact hd.congr_deriv (by ring)
  have hcube : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t := fun t ↦ by
    have hpow3 : (fun s : ℝ ↦ s ^ 3) = fun s ↦ s * (s * s) := by ext s; ring
    rw [hpow3]
    have hd := (hasDerivAt_id t).fun_mul ((hasDerivAt_id t).fun_mul (hasDerivAt_id t))
    simp only [id_eq] at hd
    exact hd.congr_deriv (by ring)
  have hg₁_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g₁ (g₂ t) t := by
    intro t _
    refine (((Real.hasDerivAt_cos t).sub_const 1).fun_add
      ((hsq t).div_const 2)).congr_deriv ?_
    dsimp [g₂]
    ring
  have hg₁_mono : StrictMonoOn g₁ (Set.Ici 0) :=
    strictMonoOn_Ici_of_hasDerivAt_pos (by fun_prop) hg₁_deriv fun t ht ↦
      sub_pos.mpr (Real.sin_lt ht)
  have hg_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g₁ t) t := by
    intro t _
    refine (((Real.hasDerivAt_sin t).fun_sub (hasDerivAt_id t)).fun_add
      ((hcube t).div_const 6)).congr_deriv ?_
    dsimp [g₁]
    ring
  have hg_mono : StrictMonoOn g (Set.Ici 0) :=
    strictMonoOn_Ici_of_hasDerivAt_pos (by fun_prop) hg_deriv fun t ht ↦ by
      have h0 : g₁ 0 = 0 := by simp [g₁]
      simpa [h0] using hg₁_mono le_rfl (le_of_lt ht) ht
  have hgx : 0 < g x := by
    have h0 : g 0 = 0 := by simp [g]
    simpa [h0] using hg_mono le_rfl (le_of_lt hx) hx
  rw [lt_div_iff₀ hx]
  dsimp [g] at hgx
  linarith

/-- Upper bound `sin x / x < x / sinh x` on `(0, π / 2)` via fourth-order differentiation of
`t ^ 2 - sin t * sinh t`. -/
theorem sin_div_self_lt_self_div_sinh {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.sin x / x < x / Real.sinh x := by
  let h : ℝ → ℝ := fun t ↦ t ^ 2 - Real.sin t * Real.sinh t
  let h₁ : ℝ → ℝ := fun t ↦ 2 * t - Real.cos t * Real.sinh t - Real.sin t * Real.cosh t
  let h₂ : ℝ → ℝ := fun t ↦ 2 - 2 * Real.cos t * Real.cosh t
  let h₃ : ℝ → ℝ := fun t ↦ 2 * Real.sin t * Real.cosh t - 2 * Real.cos t * Real.sinh t
  let h₄ : ℝ → ℝ := fun t ↦ 4 * Real.sin t * Real.sinh t
  have hh₃_deriv : ∀ t ∈ Set.Ioo 0 (Real.pi / 2), HasDerivAt h₃ (h₄ t) t := by
    intro t _
    refine ((((Real.hasDerivAt_sin t).const_mul 2).fun_mul (Real.hasDerivAt_cosh t)).fun_sub
      (((Real.hasDerivAt_cos t).const_mul 2).fun_mul (Real.hasDerivAt_sinh t))).congr_deriv ?_
    dsimp [h₄]
    ring
  have hh₃_mono : StrictMonoOn h₃ (Set.Ico 0 (Real.pi / 2)) :=
    strictMonoOn_Ico_of_hasDerivAt_pos (by fun_prop) hh₃_deriv fun t ht ↦ by
      have hsin : 0 < Real.sin t :=
        Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
      have hsinh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht.1
      dsimp [h₄]
      positivity
  have hh₂_deriv : ∀ t ∈ Set.Ioo 0 (Real.pi / 2), HasDerivAt h₂ (h₃ t) t := by
    intro t _
    refine ((hasDerivAt_const t (2 : ℝ)).fun_sub
      (((Real.hasDerivAt_cos t).const_mul 2).fun_mul (Real.hasDerivAt_cosh t))).congr_deriv ?_
    dsimp [h₃]
    ring
  have hh₂_mono : StrictMonoOn h₂ (Set.Ico 0 (Real.pi / 2)) :=
    strictMonoOn_Ico_of_hasDerivAt_pos (by fun_prop) hh₂_deriv fun t ht ↦ by
      have h0 : h₃ 0 = 0 := by simp [h₃]
      simpa [h0] using hh₃_mono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨ht.1.le, ht.2⟩ ht.1
  have hh₁_deriv : ∀ t ∈ Set.Ioo 0 (Real.pi / 2), HasDerivAt h₁ (h₂ t) t := by
    intro t _
    refine ((((hasDerivAt_id t).const_mul 2).fun_sub
      ((Real.hasDerivAt_cos t).fun_mul (Real.hasDerivAt_sinh t))).fun_sub
      ((Real.hasDerivAt_sin t).fun_mul (Real.hasDerivAt_cosh t))).congr_deriv ?_
    dsimp [h₂]
    ring
  have hh₁_mono : StrictMonoOn h₁ (Set.Ico 0 (Real.pi / 2)) :=
    strictMonoOn_Ico_of_hasDerivAt_pos (by fun_prop) hh₁_deriv fun t ht ↦ by
      have h0 : h₂ 0 = 0 := by simp [h₂]
      simpa [h0] using hh₂_mono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨ht.1.le, ht.2⟩ ht.1
  have hh_deriv : ∀ t ∈ Set.Ioo 0 (Real.pi / 2), HasDerivAt h (h₁ t) t := by
    intro t _
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      have hd := (hasDerivAt_id t).fun_mul (hasDerivAt_id t)
      simp only [sq, id_eq] at hd ⊢
      exact hd.congr_deriv (by ring)
    refine (hsq.fun_sub
      ((Real.hasDerivAt_sin t).fun_mul (Real.hasDerivAt_sinh t))).congr_deriv ?_
    dsimp [h₁]
    ring
  have hh_mono : StrictMonoOn h (Set.Ico 0 (Real.pi / 2)) :=
    strictMonoOn_Ico_of_hasDerivAt_pos (by fun_prop) hh_deriv fun t ht ↦ by
      have h0 : h₁ 0 = 0 := by simp [h₁]
      simpa [h0] using hh₁_mono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨ht.1.le, ht.2⟩ ht.1
  have hhx : 0 < h x := by
    have h0 : h 0 = 0 := by simp [h]
    simpa [h0] using hh_mono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hx.1.le, hx.2⟩ hx.1
  have hsinh : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx.1
  rw [div_lt_div_iff₀ hx.1 hsinh]
  dsimp [h] at hhx
  linarith

/-- Klen–Visuri–Vuorinen two-sided bounds on `sin x / x` for `x ∈ (0, π / 2)`. -/
theorem klen_visuri_vuorinen_lem1 {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    1 - x ^ 2 / 6 < Real.sin x / x ∧ Real.sin x / x < x / Real.sinh x :=
  ⟨one_sub_sq_div_six_lt_sin_div_self hx.1, sin_div_self_lt_self_div_sinh hx⟩

private lemma hasSum_of_zero_of_succ {f : ℕ → ℝ} {S : ℝ} (h0 : f 0 = 0)
    (hsucc : HasSum (fun n ↦ f (n + 1)) S) : HasSum f S := by
  have h1 := (hasSum_nat_add_iff 1).mp hsucc
  simp only [Finset.range_one, Finset.sum_singleton, h0, add_zero] at h1
  exact h1

/-- Bercu–Wu lower bound `1 + 5 * x ^ 2 / (x ^ 2 + 15) < x / tanh x` for every `x ≠ 0`, proved by
power-series coefficient comparison of `(6 * x ^ 2 + 15) * sinh x` and
`x * (x ^ 2 + 15) * cosh x`. -/
theorem bercu_wu_lem2 {x : ℝ} (hx : x ≠ 0) :
    1 + 5 * x ^ 2 / (x ^ 2 + 15) < x / Real.tanh x := by
  wlog hx_pos : 0 < x generalizing x
  · have hx_neg_pos : 0 < -x := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hx_pos) hx)
    have hneg := this (neg_ne_zero.mpr hx) hx_neg_pos
    simpa [Real.tanh_neg, neg_div_neg_eq] using hneg
  have hsinh : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx_pos
  have hcosh : 0 < Real.cosh x := Real.cosh_pos x
  have htanh : 0 < Real.tanh x := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos hsinh hcosh
  have hden : 0 < x ^ 2 + 15 := by positivity
  let f1 : ℕ → ℝ := fun k ↦
    if k = 0 then 0 else 6 * x ^ (2 * k + 1) / (Nat.factorial (2 * k - 1) : ℝ)
  let g1 : ℕ → ℝ := fun k ↦
    if k = 0 then 0 else x ^ (2 * k + 1) / (Nat.factorial (2 * k - 2) : ℝ)
  let a : ℕ → ℝ := fun k ↦ f1 k + 15 * (x ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ))
  let b : ℕ → ℝ := fun k ↦ g1 k + 15 * x * (x ^ (2 * k) / (Nat.factorial (2 * k) : ℝ))
  have ha_sum : HasSum a ((6 * x ^ 2 + 15) * Real.sinh x) := by
    have hs1 : HasSum f1 ((6 * x ^ 2) * Real.sinh x) := by
      refine hasSum_of_zero_of_succ (by simp [f1]) ?_
      convert (Real.hasSum_sinh x).mul_left (6 * x ^ 2) using 1
      ext n
      have hidx : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
      simp only [f1, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hidx]
      ring
    have hs2 :
        HasSum (fun k ↦ 15 * (x ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)))
          (15 * Real.sinh x) :=
      (Real.hasSum_sinh x).mul_left 15
    convert hs1.add hs2 using 1
    ring
  have hb_sum : HasSum b (x * (x ^ 2 + 15) * Real.cosh x) := by
    have hc1 : HasSum g1 (x ^ 3 * Real.cosh x) := by
      refine hasSum_of_zero_of_succ (by simp [g1]) ?_
      convert (Real.hasSum_cosh x).mul_left (x ^ 3) using 1
      ext n
      have hidx : 2 * (n + 1) - 2 = 2 * n := by omega
      simp only [g1, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hidx]
      ring
    have hc2 :
        HasSum (fun k ↦ 15 * x * (x ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)))
          ((15 * x) * Real.cosh x) :=
      (Real.hasSum_cosh x).mul_left (15 * x)
    convert hc1.add hc2 using 1
    ring
  have hab_le : ∀ k : ℕ, a k ≤ b k := by
    intro k
    rcases k with _ | _ | _ | m
    · simp [a, b, f1, g1]
    · simp only [a, b, f1, g1, Nat.reduceEqDiff, ↓reduceIte, Nat.reduceMul, Nat.reduceAdd,
        Nat.reduceSub, Nat.factorial_one, Nat.cast_one, div_one, Nat.factorial_zero]
      have hf2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
      have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [hf2, hf3]
      linarith
    · simp only [a, b, f1, g1, Nat.reduceEqDiff, ↓reduceIte, Nat.reduceMul, Nat.reduceAdd,
        Nat.reduceSub]
      have hf2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
      have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
      have hf4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
      have hf5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
      rw [hf2, hf3, hf4, hf5]
      linarith
    · simp only [a, b, f1, g1, Nat.succ_ne_zero, ↓reduceIte]
      have hi1 : 2 * (m + 3) - 1 = (2 * m + 4) + 1 := by omega
      have hi2 : 2 * (m + 3) - 2 = 2 * m + 4 := by omega
      have hi3 : 2 * (m + 3) = (2 * m + 5) + 1 := by omega
      have hi4 : 2 * (m + 3) + 1 = (2 * m + 6) + 1 := by omega
      have hf1 :
          (Nat.factorial (2 * (m + 3) - 1) : ℝ) =
            (2 * (m : ℝ) + 5) * (Nat.factorial (2 * m + 4) : ℝ) := by
        rw [hi1, Nat.factorial_succ, Nat.cast_mul]
        push_cast
        ring
      have hf2 : (Nat.factorial (2 * (m + 3) - 2) : ℝ) = (Nat.factorial (2 * m + 4) : ℝ) := by
        rw [hi2]
      have hf3 :
          (Nat.factorial (2 * (m + 3)) : ℝ) =
            (2 * (m : ℝ) + 6) * (2 * (m : ℝ) + 5) * (Nat.factorial (2 * m + 4) : ℝ) := by
        have hi1' : 2 * m + 5 = 2 * (m + 3) - 1 := by omega
        calc (Nat.factorial (2 * (m + 3)) : ℝ)
            = (Nat.factorial ((2 * m + 5) + 1) : ℝ) := by rw [hi3]
          _ = ((2 * m + 5 + 1 : ℕ) : ℝ) * (Nat.factorial (2 * (m + 3) - 1) : ℝ) := by
              rw [Nat.factorial_succ, Nat.cast_mul, hi1']
          _ = (2 * (m : ℝ) + 6) * (2 * (m : ℝ) + 5) * (Nat.factorial (2 * m + 4) : ℝ) := by
              rw [hf1]
              push_cast
              ring
      have hf4 :
          (Nat.factorial (2 * (m + 3) + 1) : ℝ) =
            (2 * (m : ℝ) + 7) * (2 * (m : ℝ) + 6) * (2 * (m : ℝ) + 5) *
              (Nat.factorial (2 * m + 4) : ℝ) := by
        have hi3' : 2 * m + 6 = 2 * (m + 3) := by omega
        calc (Nat.factorial (2 * (m + 3) + 1) : ℝ)
            = (Nat.factorial ((2 * m + 6) + 1) : ℝ) := by rw [hi4]
          _ = ((2 * m + 6 + 1 : ℕ) : ℝ) * (Nat.factorial (2 * (m + 3)) : ℝ) := by
              rw [Nat.factorial_succ, Nat.cast_mul, hi3']
          _ = (2 * (m : ℝ) + 7) * (2 * (m : ℝ) + 6) * (2 * (m : ℝ) + 5) *
                (Nat.factorial (2 * m + 4) : ℝ) := by
              rw [hf3]
              push_cast
              ring
      rw [hf1, hf2, hf3, hf4, hi4]
      have hfac : (0 : ℝ) < (Nat.factorial (2 * m + 4) : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hxp : 0 < x ^ ((2 * m + 6) + 1) := pow_pos hx_pos _
      have hm1 : (0 : ℝ) < 2 * (m : ℝ) + 5 := by positivity
      have hm2 : (0 : ℝ) < 2 * (m : ℝ) + 6 := by positivity
      have hm3 : (0 : ℝ) < 2 * (m : ℝ) + 7 := by positivity
      have hdiff : 0 < x ^ ((2 * m + 6) + 1) / (Nat.factorial (2 * m + 4) : ℝ) *
          (8 * ((m : ℝ) + 3) * ((m : ℝ) + 2) * ((m : ℝ) + 1) /
            ((2 * (m : ℝ) + 7) * (2 * (m : ℝ) + 6) * (2 * (m : ℝ) + 5))) := by
        positivity
      have hid : x ^ ((2 * m + 6) + 1) / (Nat.factorial (2 * m + 4) : ℝ) *
          (8 * ((m : ℝ) + 3) * ((m : ℝ) + 2) * ((m : ℝ) + 1) /
            ((2 * (m : ℝ) + 7) * (2 * (m : ℝ) + 6) * (2 * (m : ℝ) + 5))) =
          (x ^ ((2 * m + 6) + 1) / (Nat.factorial (2 * m + 4) : ℝ) +
            15 * x * (x ^ (2 * (m + 3)) / ((2 * (m : ℝ) + 6) * (2 * (m : ℝ) + 5) *
              (Nat.factorial (2 * m + 4) : ℝ)))) -
          (6 * x ^ ((2 * m + 6) + 1) / ((2 * (m : ℝ) + 5) * (Nat.factorial (2 * m + 4) : ℝ)) +
            15 * (x ^ ((2 * m + 6) + 1) / ((2 * (m : ℝ) + 7) * (2 * (m : ℝ) + 6) *
              (2 * (m : ℝ) + 5) * (Nat.factorial (2 * m + 4) : ℝ)))) := by
        have hpow : x * x ^ (2 * (m + 3)) = x ^ ((2 * m + 6) + 1) := by
          rw [← pow_succ', hi4]
        have hterm :
            15 * x * (x ^ (2 * (m + 3)) / ((2 * (m : ℝ) + 6) * (2 * (m : ℝ) + 5) *
              (Nat.factorial (2 * m + 4) : ℝ))) =
            15 * x ^ ((2 * m + 6) + 1) / ((2 * (m : ℝ) + 6) * (2 * (m : ℝ) + 5) *
              (Nat.factorial (2 * m + 4) : ℝ)) := by
          rw [mul_div_assoc', mul_assoc (15 : ℝ) x, hpow]
        rw [hterm]
        field_simp
        ring
      linarith
  have hab_lt3 : a 3 < b 3 := by
    simp only [a, b, f1, g1, Nat.reduceEqDiff, ↓reduceIte, Nat.reduceMul, Nat.reduceAdd,
      Nat.reduceSub]
    have hf4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    have hf5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
    have hf6 : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
    have hf7 : (Nat.factorial 7 : ℝ) = 5040 := by norm_num [Nat.factorial]
    rw [hf4, hf5, hf6, hf7]
    have hx7 : 0 < x ^ 7 := pow_pos hx_pos 7
    linarith
  have hsum_lt : (6 * x ^ 2 + 15) * Real.sinh x < x * (x ^ 2 + 15) * Real.cosh x := by
    rw [← ha_sum.tsum_eq, ← hb_sum.tsum_eq]
    exact Summable.tsum_lt_tsum hab_le hab_lt3 ha_sum.summable hb_sum.summable
  rw [Real.tanh_eq_sinh_div_cosh, div_div_eq_mul_div, one_add_div hden.ne',
    div_lt_div_iff₀ hden hsinh]
  linarith

/-- Adamović–Mitrinović inequality `cos x < (sin x / x) ^ 3` on `(0, π / 2)`. -/
theorem adamovic_mitrinovic_cos_lt_sin_div_cube {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.cos x < (Real.sin x / x) ^ 3 := by
  let r : ℝ → ℝ := fun t ↦ Real.sin t * Real.cos t ^ (-(1 / 3 : ℝ)) - t
  let r' : ℝ → ℝ := fun t ↦
    Real.cos t * Real.cos t ^ (-(1 / 3 : ℝ)) +
      Real.sin t * ((1 / 3 : ℝ) * Real.sin t * Real.cos t ^ (-(4 / 3 : ℝ))) - 1
  have hr_cont : ContinuousOn r (Set.Ico 0 (Real.pi / 2)) := by
    refine ((Real.continuous_sin.continuousOn).mul ?_).sub continuousOn_id
    refine ContinuousOn.rpow_const Real.continuous_cos.continuousOn ?_
    intro t ht
    left
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩).ne'
  have hr_deriv : ∀ t ∈ Set.Ioo 0 (Real.pi / 2), HasDerivAt r (r' t) t := by
    intro t ht
    have hcos_ne : Real.cos t ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩).ne'
    have hpow0 : HasDerivAt (fun s ↦ Real.cos s ^ (-(1 / 3 : ℝ)))
        (-Real.sin t * (-(1 / 3 : ℝ)) * Real.cos t ^ (-(1 / 3 : ℝ) - 1)) t :=
      (Real.hasDerivAt_cos t).rpow_const (Or.inl hcos_ne)
    have hpow : HasDerivAt (fun s ↦ Real.cos s ^ (-(1 / 3 : ℝ)))
        ((1 / 3 : ℝ) * Real.sin t * Real.cos t ^ (-(4 / 3 : ℝ))) t := by
      refine hpow0.congr_deriv ?_
      norm_num
      left
      ring
    exact ((Real.hasDerivAt_sin t).fun_mul hpow).fun_sub (hasDerivAt_id t)
  have hr_mono : StrictMonoOn r (Set.Ico 0 (Real.pi / 2)) := by
    refine strictMonoOn_Ico_of_hasDerivAt_pos hr_cont hr_deriv fun t ht ↦ ?_
    have hc : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    have hc_lt : Real.cos t < 1 := by
      simpa only [Real.cos_zero] using
        Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
          ⟨ht.1.le, by linarith [ht.2, Real.pi_pos]⟩ ht.1
    let u : ℝ := Real.cos t ^ (2 / 3 : ℝ)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hc _
    have hu_lt : u < 1 := Real.rpow_lt_one hc.le hc_lt (by norm_num)
    have hu2 : u ^ 2 = Real.cos t ^ (4 / 3 : ℝ) := by
      dsimp [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
      norm_num
    have hu3 : u ^ 3 = Real.cos t ^ 2 := by
      dsimp [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
      norm_num
    have hcu : Real.cos t * Real.cos t ^ (-(1 / 3 : ℝ)) = u := by
      calc Real.cos t * Real.cos t ^ (-(1 / 3 : ℝ))
          = Real.cos t ^ (1 : ℝ) * Real.cos t ^ (-(1 / 3 : ℝ)) := by rw [Real.rpow_one]
        _ = Real.cos t ^ ((1 : ℝ) + -(1 / 3 : ℝ)) := by rw [← Real.rpow_add hc]
        _ = u := by
            dsimp [u]
            norm_num
    have hcm4 : Real.cos t ^ (-(4 / 3 : ℝ)) = (u ^ 2)⁻¹ := by
      rw [hu2, ← Real.rpow_neg hc.le]
    have hsin2 : Real.sin t ^ 2 = 1 - u ^ 3 := by
      linarith [Real.sin_sq_add_cos_sq t, hu3]
    have hr'_eq : r' t = (1 - u) ^ 2 * (1 + 2 * u) / (3 * u ^ 2) := by
      dsimp [r']
      rw [hcu, hcm4]
      have h1 : Real.sin t * ((1 / 3 : ℝ) * Real.sin t * (u ^ 2)⁻¹) =
          (1 / 3 : ℝ) * Real.sin t ^ 2 * (u ^ 2)⁻¹ := by ring
      rw [h1, hsin2]
      field_simp
      ring
    rw [hr'_eq]
    have h1u : 0 < 1 - u := sub_pos.mpr hu_lt
    positivity
  have hrx : 0 < r x := by
    have h0 : r 0 = 0 := by simp [r]
    simpa [h0] using hr_mono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hx.1.le, hx.2⟩ hx.1
  have hcos_pos : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have hc13_pos : 0 < Real.cos x ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hcos_pos _
  have hlt1 : x * Real.cos x ^ (1 / 3 : ℝ) < Real.sin x := by
    have h1 : x < Real.sin x * Real.cos x ^ (-(1 / 3 : ℝ)) := by
      dsimp [r] at hrx
      linarith
    have h2 : x * Real.cos x ^ (1 / 3 : ℝ) <
        Real.sin x * (Real.cos x ^ (-(1 / 3 : ℝ)) * Real.cos x ^ (1 / 3 : ℝ)) := by
      simpa only [mul_assoc] using mul_lt_mul_of_pos_right h1 hc13_pos
    have hcancel : Real.cos x ^ (-(1 / 3 : ℝ)) * Real.cos x ^ (1 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hcos_pos]
      norm_num
    rwa [hcancel, mul_one] at h2
  have hlt3 : (x * Real.cos x ^ (1 / 3 : ℝ)) ^ 3 < Real.sin x ^ 3 :=
    pow_lt_pow_left₀ hlt1 (mul_nonneg hx.1.le hc13_pos.le) (by decide)
  have hcube : (Real.cos x ^ (1 / 3 : ℝ)) ^ 3 = Real.cos x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hcos_pos.le]
    norm_num
  have hlt3' : Real.cos x * x ^ 3 < Real.sin x ^ 3 := by
    have : (x * Real.cos x ^ (1 / 3 : ℝ)) ^ 3 = Real.cos x * x ^ 3 := by
      calc (x * Real.cos x ^ (1 / 3 : ℝ)) ^ 3
          = x ^ 3 * (Real.cos x ^ (1 / 3 : ℝ)) ^ 3 := by ring
        _ = Real.cos x * x ^ 3 := by rw [hcube]; ring
    linarith
  rw [div_pow, lt_div_iff₀ (pow_pos hx.1 3)]
  exact hlt3'

/-- Equivalent form `(x / sin x) ^ 2 < tan x / x` of the Adamović–Mitrinović inequality on
`(0, π / 2)`. -/
theorem sq_self_div_sin_lt_tan_div_self {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    (x / Real.sin x) ^ 2 < Real.tan x / x := by
  have ham := adamovic_mitrinovic_cos_lt_sin_div_cube hx
  have hsin : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
  have hcos : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  rw [div_pow] at ham
  rw [lt_div_iff₀ (pow_pos hx.1 3)] at ham
  rw [Real.tan_eq_sin_div_cos, div_pow, div_div,
    div_lt_div_iff₀ (pow_pos hsin 2) (mul_pos hcos hx.1)]
  have h1 : x ^ 2 * (Real.cos x * x) = Real.cos x * x ^ 3 := by ring
  have h2 : Real.sin x * Real.sin x ^ 2 = Real.sin x ^ 3 := by ring
  linarith

/-- Bagul–Chesneau inequality `x / tanh x < (x / sin x) ^ 2` on `(0, π / 2)`, proved via
fourth-order differentiation of `t * sinh t - sin t ^ 2 * cosh t`. -/
theorem bagul_chesneau_self_div_tanh_lt_sq_self_div_sin {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    x / Real.tanh x < (x / Real.sin x) ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ t * Real.sinh t - Real.sin t ^ 2 * Real.cosh t
  let f₁ : ℝ → ℝ := fun t ↦
    Real.sinh t + t * Real.cosh t - Real.sin (2 * t) * Real.cosh t - Real.sin t ^ 2 * Real.sinh t
  let f₂ : ℝ → ℝ := fun t ↦
    2 * Real.cosh t + t * Real.sinh t - 2 * Real.cos (2 * t) * Real.cosh t -
      2 * Real.sin (2 * t) * Real.sinh t - Real.sin t ^ 2 * Real.cosh t
  let f₃ : ℝ → ℝ := fun t ↦
    3 * Real.sinh t + t * Real.cosh t + Real.sin (2 * t) * Real.cosh t -
      6 * Real.cos (2 * t) * Real.sinh t - Real.sin t ^ 2 * Real.sinh t
  let f₄ : ℝ → ℝ := fun t ↦
    7 * Real.sin t ^ 2 * Real.cosh t + (t + 12 * Real.sin (2 * t)) * Real.sinh t
  have hsin2_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.sin s ^ 2) (Real.sin (2 * t)) t := by
    intro t
    have hsq : HasDerivAt (fun s ↦ Real.sin s * Real.sin s)
        (Real.cos t * Real.sin t + Real.sin t * Real.cos t) t :=
      (Real.hasDerivAt_sin t).fun_mul (Real.hasDerivAt_sin t)
    simpa only [sq, Real.sin_two_mul] using hsq.congr_deriv (by ring)
  have hsin2t_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.sin (2 * s)) (2 * Real.cos (2 * t)) t := by
    intro t
    refine ((Real.hasDerivAt_sin (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).congr_deriv ?_
    ring
  have hcos2t_deriv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ Real.cos (2 * s)) (-2 * Real.sin (2 * t)) t := by
    intro t
    refine ((Real.hasDerivAt_cos (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).congr_deriv ?_
    ring
  have hf₃_deriv : ∀ t ∈ Set.Ioo 0 (Real.pi / 2), HasDerivAt f₃ (f₄ t) t := by
    intro t _
    have d1 := (Real.hasDerivAt_sinh t).const_mul 3
    have d2 := (hasDerivAt_id t).fun_mul (Real.hasDerivAt_cosh t)
    have d3 := (hsin2t_deriv t).fun_mul (Real.hasDerivAt_cosh t)
    have d4 := ((hcos2t_deriv t).const_mul 6).fun_mul (Real.hasDerivAt_sinh t)
    have d5 := (hsin2_deriv t).fun_mul (Real.hasDerivAt_sinh t)
    refine ((((d1.fun_add d2).fun_add d3).fun_sub d4).fun_sub d5).congr_deriv ?_
    have hcos2 : Real.cos (2 * t) = 1 - 2 * Real.sin t ^ 2 := by
      linear_combination Real.cos_two_mul' t + Real.sin_sq_add_cos_sq t
    dsimp [f₄]
    linear_combination -4 * Real.cosh t * hcos2
  have hf₃_mono : StrictMonoOn f₃ (Set.Ico 0 (Real.pi / 2)) :=
    strictMonoOn_Ico_of_hasDerivAt_pos (by fun_prop) hf₃_deriv fun t ht ↦ by
      have ht0 : 0 < t := ht.1
      have hsin : 0 < Real.sin t :=
        Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
      have hsin2t : 0 < Real.sin (2 * t) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
      have hsinh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht.1
      have hcosh : 0 < Real.cosh t := Real.cosh_pos t
      dsimp [f₄]
      positivity
  have hf₂_deriv : ∀ t ∈ Set.Ioo 0 (Real.pi / 2), HasDerivAt f₂ (f₃ t) t := by
    intro t _
    have d1 := (Real.hasDerivAt_cosh t).const_mul 2
    have d2 := (hasDerivAt_id t).fun_mul (Real.hasDerivAt_sinh t)
    have d3 := ((hcos2t_deriv t).const_mul 2).fun_mul (Real.hasDerivAt_cosh t)
    have d4 := ((hsin2t_deriv t).const_mul 2).fun_mul (Real.hasDerivAt_sinh t)
    have d5 := (hsin2_deriv t).fun_mul (Real.hasDerivAt_cosh t)
    refine ((((d1.fun_add d2).fun_sub d3).fun_sub d4).fun_sub d5).congr_deriv ?_
    dsimp [f₃]
    ring
  have hf₂_mono : StrictMonoOn f₂ (Set.Ico 0 (Real.pi / 2)) :=
    strictMonoOn_Ico_of_hasDerivAt_pos (by fun_prop) hf₂_deriv fun t ht ↦ by
      have h0 : f₃ 0 = 0 := by simp [f₃]
      simpa [h0] using hf₃_mono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨ht.1.le, ht.2⟩ ht.1
  have hf₁_deriv : ∀ t ∈ Set.Ioo 0 (Real.pi / 2), HasDerivAt f₁ (f₂ t) t := by
    intro t _
    have d1 := Real.hasDerivAt_sinh t
    have d2 := (hasDerivAt_id t).fun_mul (Real.hasDerivAt_cosh t)
    have d3 := (hsin2t_deriv t).fun_mul (Real.hasDerivAt_cosh t)
    have d4 := (hsin2_deriv t).fun_mul (Real.hasDerivAt_sinh t)
    refine (((d1.fun_add d2).fun_sub d3).fun_sub d4).congr_deriv ?_
    dsimp [f₂]
    ring
  have hf₁_mono : StrictMonoOn f₁ (Set.Ico 0 (Real.pi / 2)) :=
    strictMonoOn_Ico_of_hasDerivAt_pos (by fun_prop) hf₁_deriv fun t ht ↦ by
      have h0 : f₂ 0 = 0 := by simp [f₂]
      simpa [h0] using hf₂_mono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨ht.1.le, ht.2⟩ ht.1
  have hf_deriv : ∀ t ∈ Set.Ioo 0 (Real.pi / 2), HasDerivAt f (f₁ t) t := by
    intro t _
    have d1 := (hasDerivAt_id t).fun_mul (Real.hasDerivAt_sinh t)
    have d2 := (hsin2_deriv t).fun_mul (Real.hasDerivAt_cosh t)
    refine (d1.fun_sub d2).congr_deriv ?_
    dsimp [f₁]
    ring
  have hf_mono : StrictMonoOn f (Set.Ico 0 (Real.pi / 2)) :=
    strictMonoOn_Ico_of_hasDerivAt_pos (by fun_prop) hf_deriv fun t ht ↦ by
      have h0 : f₁ 0 = 0 := by simp [f₁]
      simpa [h0] using hf₁_mono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨ht.1.le, ht.2⟩ ht.1
  have hfx : 0 < f x := by
    have h0 : f 0 = 0 := by simp [f]
    simpa [h0] using hf_mono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hx.1.le, hx.2⟩ hx.1
  have hx0 : 0 < x := hx.1
  have hsin : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
  have hsinh : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx.1
  rw [Real.tanh_eq_sinh_div_cosh, div_div_eq_mul_div, div_pow,
    div_lt_div_iff₀ hsinh (pow_pos hsin 2)]
  dsimp [f] at hfx
  have h1 : x * Real.cosh x * Real.sin x ^ 2 = Real.sin x ^ 2 * Real.cosh x * x := by ring
  have h2 : x ^ 2 * Real.sinh x = x * Real.sinh x * x := by ring
  nlinarith

/-- Comparison `x / tanh x < tan x / x` on `(0, π / 2)` by transitivity of the Bagul–Chesneau and
Adamović–Mitrinović inequalities. -/
theorem self_div_tanh_lt_tan_div_self {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    x / Real.tanh x < Real.tan x / x :=
  (bagul_chesneau_self_div_tanh_lt_sq_self_div_sin hx).trans (sq_self_div_sin_lt_tan_div_self hx)

end Papers.arxiv_2009_10527
