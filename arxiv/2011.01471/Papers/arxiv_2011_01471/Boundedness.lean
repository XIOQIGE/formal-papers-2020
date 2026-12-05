module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prakash Kumar Das, "New multi-hump exact
   solitons of a coupled Korteweg-de-Vries system with conformable derivative describing shallow
   water waves via RCAM", arXiv:2011.01471, https://arxiv.org/abs/2011.01471v1, DOI:
   https://doi.org/10.1088/1402-4896/abb738. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_01471.Defs
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Boundedness and Homoclinic Tail Decay of Multi-Hump Solitons (`arXiv:2011.01471`)

Establishes the boundedness and exponential homoclinic decay properties of the exact multi-hump
soliton solutions `(solU, solV)` and `(solUWave, solVWave)` under the twelve parameter regimes of
Section 5 ( and ), using standard Lean axioms only:

1. Sign analysis, strict non-vanishing, and four-term exponential lower bounds for the common
   denominator `solQ` across Cases I, II, and III.
2. Continuity, explicit two-sided exponential decay `|solU ξ|, |solV ξ| ≤ M * exp (-γ * |ξ|)`,
   homoclinic vanishing as `ξ → ±∞`, and global boundedness on `ℝ`.
3. Radical inequalities connecting `lambda1` and `lambda2` to the parameter `a`, transferring the
   ODE boundedness regimes to global boundedness of `(solUWave, solVWave)` on `ℝ × ℝ`.
4. Explicit non-vacuity witnesses for Cases I.(a), II.(a), and III.(a) from Tables 1 and 2.
-/

namespace Papers.arxiv_2011_01471

public section

open Filter Set Topology

/-! ### 1. Sign Analysis and Exponential Lower Bounds for `solQ` -/

private lemma quad_sub_factor (l1 l2 : ℝ) :
    l1 ^ 2 - 3 * l2 * l1 + 2 * l2 ^ 2 = (l1 - l2) * (l1 - 2 * l2) := by ring

private lemma quad_add_factor (l1 l2 : ℝ) :
    l1 ^ 2 + 3 * l2 * l1 + 2 * l2 ^ 2 = (l1 + l2) * (l1 + 2 * l2) := by ring

private lemma solQ_expand (a b k c1 c2 l1 l2 ξ : ℝ) :
    solQ a b k c1 c2 l1 l2 ξ =
      16 * a * k ^ 6 * l1 ^ 2 * l2 ^ 2 * (l1 - 2 * l2) * (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 3 +
      8 * a * c1 * k ^ 4 * l2 ^ 2 * (l1 - 2 * l2) * (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 3 *
        Real.exp (l1 * ξ) -
      2 * b * c2 ^ 2 * k ^ 2 * l1 ^ 2 * (l1 ^ 2 + 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2 *
        Real.exp (2 * l2 * ξ) -
      b * c1 * c2 ^ 2 * (l1 ^ 2 - 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2 *
        Real.exp ((l1 + 2 * l2) * ξ) := by
  rw [solQ_def]
  have hexp : Real.exp ((l1 + 2 * l2) * ξ) = Real.exp (2 * l2 * ξ) * Real.exp (l1 * ξ) := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp]; ring

private lemma solQ_neg_aux {a b k c1 c2 l1 l2 : ℝ}
    (hl1 : 0 < l1) (hl2 : 0 < l2) (h12 : l1 < 2 * l2) (hne : l1 ≠ l2)
    (hc1 : 0 < c1) (hc2 : c2 ≠ 0) (ha : 0 < a) (hb : 0 < b) (hk : k ≠ 0) (ξ : ℝ) :
    solQ a b k c1 c2 l1 l2 ξ < 0 := by
  rw [solQ_expand, quad_sub_factor, quad_add_factor]
  have hsub : 0 < 2 * l2 - l1 := by linarith
  have hne1 : l1 - l2 ≠ 0 := sub_ne_zero.mpr hne
  have hne2 : l1 - 2 * l2 ≠ 0 := by linarith
  have h0 : 0 < 16 * a * k ^ 6 * l1 ^ 2 * l2 ^ 2 * (2 * l2 - l1) *
      (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 3 := by positivity
  have h1 : 0 < 8 * a * c1 * k ^ 4 * l2 ^ 2 * (2 * l2 - l1) *
      (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 3 * Real.exp (l1 * ξ) := by positivity
  have h2 : 0 < 2 * b * c2 ^ 2 * k ^ 2 * l1 ^ 2 * ((l1 + l2) * (l1 + 2 * l2)) ^ 2 *
      Real.exp (2 * l2 * ξ) := by positivity
  have h3 : 0 < b * c1 * c2 ^ 2 * ((l1 - l2) * (l1 - 2 * l2)) ^ 2 *
      Real.exp ((l1 + 2 * l2) * ξ) := by positivity
  linarith

/-- Under `0 < (1/2) * l1 < l2 < l1`, `c1 > 0`, `c2 ≠ 0`, `a > 0`, `b > 0`, `k ≠ 0`,
the denominator `solQ` is strictly negative everywhere on `ℝ`. -/
theorem solQ_neg_of_caseI {a b k c1 c2 l1 l2 : ℝ}
    (hl1_half : 0 < (1 / 2 : ℝ) * l1) (hl2_low : (1 / 2 : ℝ) * l1 < l2) (hl2_high : l2 < l1)
    (hc1 : 0 < c1) (hc2 : c2 ≠ 0) (ha : 0 < a) (hb : 0 < b) (hk : k ≠ 0) (ξ : ℝ) :
    solQ a b k c1 c2 l1 l2 ξ < 0 :=
  solQ_neg_aux (by linarith [hl1_half]) (lt_trans hl1_half hl2_low) (by linarith) (by linarith)
    hc1 hc2 ha hb hk ξ

/-- Under `0 < l1 < l2`, `c1 > 0`, `c2 ≠ 0`, `a > 0`, `b > 0`, `k ≠ 0`, the denominator
`solQ` is strictly negative everywhere on `ℝ`. -/
theorem solQ_neg_of_caseII {a b k c1 c2 l1 l2 : ℝ}
    (hl1 : 0 < l1) (hl12 : l1 < l2)
    (hc1 : 0 < c1) (hc2 : c2 ≠ 0) (ha : 0 < a) (hb : 0 < b) (hk : k ≠ 0) (ξ : ℝ) :
    solQ a b k c1 c2 l1 l2 ξ < 0 :=
  solQ_neg_aux hl1 (by linarith) (by linarith) (by linarith) hc1 hc2 ha hb hk ξ

/-- Under `0 < l2 < (1/2) * l1`, `c1 > 0`, `c2 ≠ 0`, `a > 0`, `b < 0`, `k ≠ 0`, the denominator
`solQ` is strictly positive everywhere on `ℝ`. -/
theorem solQ_pos_of_caseIII {a b k c1 c2 l1 l2 : ℝ}
    (hl2 : 0 < l2) (hl2_high : l2 < (1 / 2 : ℝ) * l1)
    (hc1 : 0 < c1) (hc2 : c2 ≠ 0) (ha : 0 < a) (hb : b < 0) (hk : k ≠ 0) (ξ : ℝ) :
    0 < solQ a b k c1 c2 l1 l2 ξ := by
  rw [solQ_expand, quad_sub_factor, quad_add_factor]
  have hl1 : 0 < l1 := by linarith
  have hsub : 0 < l1 - 2 * l2 := by linarith
  have hne1 : l1 - l2 ≠ 0 := by linarith
  have hne2 : l1 - 2 * l2 ≠ 0 := by linarith
  have hnb : 0 < -b := by linarith
  have h0 : 0 < 16 * a * k ^ 6 * l1 ^ 2 * l2 ^ 2 * (l1 - 2 * l2) *
      (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 3 := by positivity
  have h1 : 0 < 8 * a * c1 * k ^ 4 * l2 ^ 2 * (l1 - 2 * l2) *
      (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 3 * Real.exp (l1 * ξ) := by positivity
  have h2 : 0 < 2 * (-b) * c2 ^ 2 * k ^ 2 * l1 ^ 2 * ((l1 + l2) * (l1 + 2 * l2)) ^ 2 *
      Real.exp (2 * l2 * ξ) := by positivity
  have h3 : 0 < (-b) * c1 * c2 ^ 2 * ((l1 - l2) * (l1 - 2 * l2)) ^ 2 *
      Real.exp ((l1 + 2 * l2) * ξ) := by positivity
  linarith

private lemma odeBoundedCondition_unpack {a b k c1 c2 l1 l2 : ℝ}
    (h : ODEBoundedCondition a b k c1 c2 l1 l2) :
    0 < l1 ∧ 0 < l2 ∧ l1 ≠ l2 ∧ 0 < c1 ∧ c2 ≠ 0 ∧ 0 < a ∧ k ≠ 0 ∧
      ((l1 < 2 * l2 ∧ 0 < b) ∨ (2 * l2 < l1 ∧ b < 0)) := by
  rw [odeBoundedCondition_iff] at h
  rcases h with ⟨h1, h2, h3, hs⟩ | ⟨h1, h2, hs⟩ | ⟨h1, h2, hs⟩ <;>
    rcases hs with ⟨hc1, hc2, ha, hb, hk⟩ | ⟨hc1, hc2, ha, hb, hk⟩ |
      ⟨hc1, hc2, ha, hb, hk⟩ | ⟨hc1, hc2, ha, hb, hk⟩
  all_goals first
    | exact ⟨by linarith, by linarith, by linarith, hc1, by linarith, ha, by linarith,
        Or.inl ⟨by linarith, hb⟩⟩
    | exact ⟨by linarith, by linarith, by linarith, hc1, by linarith, ha, by linarith,
        Or.inr ⟨by linarith, hb⟩⟩

/-- Under `ODEBoundedCondition`, the common denominator `solQ` never vanishes on `ℝ`. -/
theorem solQ_ne_zero_of_odeBoundedCondition {a b k c1 c2 l1 l2 : ℝ}
    (h : ODEBoundedCondition a b k c1 c2 l1 l2) (ξ : ℝ) :
    solQ a b k c1 c2 l1 l2 ξ ≠ 0 := by
  obtain ⟨hl1, hl2, hne, hc1, hc2, ha, hk, hsign⟩ := odeBoundedCondition_unpack h
  rcases hsign with ⟨h12, hb⟩ | ⟨h21, hb⟩
  · exact ne_of_lt (solQ_neg_aux hl1 hl2 h12 hne hc1 hc2 ha hb hk ξ)
  · exact ne_of_gt (solQ_pos_of_caseIII hl2 (by linarith) hc1 hc2 ha hb hk ξ)

/-- Under `ODEBoundedCondition`, `|solQ|` dominates a strictly positive linear combination of
`1`, `exp (l1 * ξ)`, `exp (2 * l2 * ξ)`, and `exp ((l1 + 2 * l2) * ξ)` uniformly on `ℝ`. -/
theorem abs_solQ_ge_sum_exps {a b k c1 c2 l1 l2 : ℝ}
    (h : ODEBoundedCondition a b k c1 c2 l1 l2) :
    ∃ A0 A1 A2 A3 : ℝ, 0 < A0 ∧ 0 < A1 ∧ 0 < A2 ∧ 0 < A3 ∧ ∀ ξ : ℝ,
      A0 + A1 * Real.exp (l1 * ξ) + A2 * Real.exp (2 * l2 * ξ) +
        A3 * Real.exp ((l1 + 2 * l2) * ξ) ≤ |solQ a b k c1 c2 l1 l2 ξ| := by
  obtain ⟨hl1, hl2, hne, hc1, hc2, ha, hk, hsign⟩ := odeBoundedCondition_unpack h
  have hne1 : l1 - l2 ≠ 0 := sub_ne_zero.mpr hne
  have hne2 : l1 - 2 * l2 ≠ 0 := by rcases hsign with ⟨h12, _⟩ | ⟨h21, _⟩ <;> linarith
  have hbne : b ≠ 0 := by rcases hsign with ⟨_, hb⟩ | ⟨_, hb⟩ <;> linarith
  refine ⟨16 * a * k ^ 6 * l1 ^ 2 * l2 ^ 2 * |l1 - 2 * l2| * (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 3,
    8 * a * c1 * k ^ 4 * l2 ^ 2 * |l1 - 2 * l2| * (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 3,
    2 * |b| * c2 ^ 2 * k ^ 2 * l1 ^ 2 * (l1 ^ 2 + 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2,
    |b| * c1 * c2 ^ 2 * (l1 ^ 2 - 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2,
    by positivity, by positivity, by rw [quad_add_factor]; positivity,
    by rw [quad_sub_factor]; positivity, fun ξ ↦ ?_⟩
  rcases hsign with ⟨h12, hb⟩ | ⟨h21, hb⟩
  · have hq := solQ_neg_aux hl1 hl2 h12 hne hc1 hc2 ha hb hk ξ
    rw [abs_of_neg hq, abs_of_neg (by linarith : l1 - 2 * l2 < 0), abs_of_pos hb, solQ_expand]
    linarith
  · have hq : 0 < solQ a b k c1 c2 l1 l2 ξ :=
      solQ_pos_of_caseIII hl2 (by linarith) hc1 hc2 ha hb hk ξ
    rw [abs_of_pos hq, abs_of_pos (by linarith : 0 < l1 - 2 * l2), abs_of_neg hb, solQ_expand]
    linarith

/-! ### 2. Continuity, Homoclinic Tail Decay, and Boundedness on `ℝ` -/

private lemma continuous_solQ (a b k c1 c2 l1 l2 : ℝ) :
    Continuous (solQ a b k c1 c2 l1 l2) := by
  have hEq : solQ a b k c1 c2 l1 l2 = fun ξ ↦
      8 * a * k ^ 4 * l2 ^ 2 * (l1 - 2 * l2) * (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 3 *
          (c1 * Real.exp (l1 * ξ) + 2 * k ^ 2 * l1 ^ 2) -
        b * c2 ^ 2 * Real.exp (2 * l2 * ξ) *
          (c1 * (l1 ^ 2 - 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2 * Real.exp (l1 * ξ) +
            2 * k ^ 2 * l1 ^ 2 * (l1 ^ 2 + 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2) :=
    funext (fun ξ ↦ solQ_def a b k c1 c2 l1 l2 ξ)
  rw [hEq]; fun_prop

/-- Under `ODEBoundedCondition`, the exact solution `solU` is continuous on `ℝ`. -/
theorem continuous_solU_of_odeBoundedCondition {a b k c1 c2 l1 l2 : ℝ}
    (h : ODEBoundedCondition a b k c1 c2 l1 l2) :
    Continuous (solU a b k c1 c2 l1 l2) := by
  rw [show solU a b k c1 c2 l1 l2 =
      fun ξ ↦ solUNum a b k c1 c2 l1 l2 ξ / (solQ a b k c1 c2 l1 l2 ξ) ^ 2 from
    funext (solU_apply a b k c1 c2 l1 l2)]
  have hnum : Continuous (solUNum a b k c1 c2 l1 l2) := by
    rw [show solUNum a b k c1 c2 l1 l2 = fun ξ ↦
        4 * k ^ 4 * (l1 - 2 * l2) * (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 2 *
          (64 * c1 * a ^ 2 * k ^ 8 * l1 ^ 4 * l2 ^ 4 * (l1 - 2 * l2) * (l1 + l2) ^ 2 *
              (l1 + 2 * l2) ^ 4 * Real.exp (l1 * ξ) -
            16 * a * b * k ^ 2 * c2 ^ 2 * l2 ^ 2 * (l1 + 2 * l2) *
              (c1 * k ^ 2 * l1 ^ 2 * (l1 ^ 2 - 4 * l2 ^ 2) ^ 2 * (l1 ^ 2 + l2 ^ 2) *
                  Real.exp ((l1 + 2 * l2) * ξ) +
                c1 ^ 2 * l2 ^ 2 * (l1 ^ 2 - 3 * l1 * l2 + 2 * l2 ^ 2) ^ 2 *
                  Real.exp (2 * (l1 + l2) * ξ) +
                4 * k ^ 4 * l1 ^ 4 * l2 ^ 2 * (l1 ^ 2 + 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2 *
                  Real.exp (2 * l2 * ξ)) +
            b ^ 2 * c1 * c2 ^ 4 * l1 ^ 4 * (l1 - 2 * l2) * (l1 - l2) ^ 2 *
              Real.exp ((l1 + 4 * l2) * ξ)) from funext (solUNum_def a b k c1 c2 l1 l2)]
    fun_prop
  exact hnum.div ((continuous_solQ a b k c1 c2 l1 l2).pow 2)
    (fun ξ ↦ pow_ne_zero 2 (solQ_ne_zero_of_odeBoundedCondition h ξ))

/-- Under `ODEBoundedCondition`, the exact solution `solV` is continuous on `ℝ`. -/
theorem continuous_solV_of_odeBoundedCondition {a b k c1 c2 l1 l2 : ℝ}
    (h : ODEBoundedCondition a b k c1 c2 l1 l2) :
    Continuous (solV a b k c1 c2 l1 l2) := by
  rw [show solV a b k c1 c2 l1 l2 =
      fun ξ ↦ solVNum a k c1 c2 l1 l2 ξ / solQ a b k c1 c2 l1 l2 ξ from
    funext (solV_apply a b k c1 c2 l1 l2)]
  have hnum : Continuous (solVNum a k c1 c2 l1 l2) := by
    rw [show solVNum a k c1 c2 l1 l2 = fun ξ ↦
        8 * a * c2 * k ^ 4 * l2 ^ 2 * (l1 - 2 * l2) * (l1 + l2) * (l1 + 2 * l2) ^ 2 *
          Real.exp (l2 * ξ) *
          (c1 * (l1 ^ 2 - 3 * l2 * l1 + 2 * l2 ^ 2) * Real.exp (l1 * ξ) +
            2 * k ^ 2 * l1 ^ 2 * (l1 ^ 2 + 3 * l2 * l1 + 2 * l2 ^ 2)) from
      funext (solVNum_def a k c1 c2 l1 l2)]
    fun_prop
  exact hnum.div (continuous_solQ a b k c1 c2 l1 l2) (solQ_ne_zero_of_odeBoundedCondition h)

private lemma exp_div_bound {D A B μ E γ ξ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hD_low : A ≤ D) (hD_high : B * Real.exp (E * ξ) ≤ D)
    (hμ_low : γ ≤ μ) (hμ_high : γ ≤ E - μ) :
    Real.exp (μ * ξ) / D ≤ max (1 / A) (1 / B) * Real.exp (-γ * |ξ|) := by
  by_cases hξ : ξ ≤ 0
  · rw [abs_of_nonpos hξ]
    have hdiv := div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos (μ * ξ))) hA hD_low
    have hinv : 1 / A ≤ max (1 / A) (1 / B) := le_max_left _ _
    calc
      Real.exp (μ * ξ) / D ≤ (1 / A) * Real.exp (μ * ξ) := by
        simpa [div_eq_mul_inv, mul_comm] using hdiv
      _ ≤ max (1 / A) (1 / B) * Real.exp (-γ * -ξ) :=
        mul_le_mul hinv (Real.exp_le_exp.mpr (by nlinarith))
          (le_of_lt (Real.exp_pos _)) (le_trans (by positivity) hinv)
  · push Not at hξ
    rw [abs_of_pos hξ]
    have hdiv := div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos (μ * ξ)))
      (mul_pos hB (Real.exp_pos (E * ξ))) hD_high
    have hratio : Real.exp (μ * ξ) / (B * Real.exp (E * ξ)) =
        (1 / B) * Real.exp ((μ - E) * ξ) := by
      rw [mul_comm B, div_mul_eq_div_div, ← Real.exp_sub,
        show μ * ξ - E * ξ = (μ - E) * ξ by ring]
      ring
    have hinv : 1 / B ≤ max (1 / A) (1 / B) := le_max_right _ _
    calc
      Real.exp (μ * ξ) / D ≤ (1 / B) * Real.exp ((μ - E) * ξ) := by rwa [← hratio]
      _ ≤ max (1 / A) (1 / B) * Real.exp (-γ * ξ) :=
        mul_le_mul hinv (Real.exp_le_exp.mpr (by nlinarith))
          (le_of_lt (Real.exp_pos _)) (le_trans (by positivity) hinv)

private lemma abs_solQ_two_bounds {a b k c1 c2 l1 l2 : ℝ}
    (h : ODEBoundedCondition a b k c1 c2 l1 l2) :
    ∃ A0 A3 : ℝ, 0 < A0 ∧ 0 < A3 ∧ ∀ ξ : ℝ,
      A0 ≤ |solQ a b k c1 c2 l1 l2 ξ| ∧
        A3 * Real.exp ((l1 + 2 * l2) * ξ) ≤ |solQ a b k c1 c2 l1 l2 ξ| := by
  obtain ⟨A0, A1, A2, A3, hA0, hA1, hA2, hA3, hQ⟩ := abs_solQ_ge_sum_exps h
  refine ⟨A0, A3, hA0, hA3, fun ξ ↦ ?_⟩
  have hQξ := hQ ξ
  have h1 : 0 ≤ A1 * Real.exp (l1 * ξ) := by positivity
  have h2 : 0 ≤ A2 * Real.exp (2 * l2 * ξ) := by positivity
  have h3 : 0 ≤ A3 * Real.exp ((l1 + 2 * l2) * ξ) := by positivity
  exact ⟨by linarith, by linarith⟩

private lemma five_term_decay_bound {N D B1 B2 B3 B4 B5 e1 e2 e3 e4 e5 K decay : ℝ}
    (hD : 0 < D) (hK : 0 ≤ K) (hdec : 0 ≤ decay)
    (he1 : 0 < e1) (he2 : 0 < e2) (he3 : 0 < e3) (he4 : 0 < e4) (he5 : 0 < e5)
    (hN : N = B1 * e1 + B2 * e2 + B3 * e3 + B4 * e4 + B5 * e5)
    (ht1 : e1 / D ≤ K * decay) (ht2 : e2 / D ≤ K * decay) (ht3 : e3 / D ≤ K * decay)
    (ht4 : e4 / D ≤ K * decay) (ht5 : e5 / D ≤ K * decay) :
    |N| / D ≤ (|B1| + |B2| + |B3| + |B4| + |B5| + 1) * K * decay := by
  have hnum_abs : |N| ≤ |B1| * e1 + |B2| * e2 + |B3| * e3 + |B4| * e4 + |B5| * e5 := by
    rw [hN]
    have h1 := abs_add_le (B1 * e1 + B2 * e2 + B3 * e3 + B4 * e4) (B5 * e5)
    have h2 := abs_add_le (B1 * e1 + B2 * e2 + B3 * e3) (B4 * e4)
    have h3 := abs_add_le (B1 * e1 + B2 * e2) (B3 * e3)
    have h4 := abs_add_le (B1 * e1) (B2 * e2)
    rw [abs_mul, abs_of_pos he1, abs_mul, abs_of_pos he2] at h4
    rw [abs_mul, abs_of_pos he3] at h3
    rw [abs_mul, abs_of_pos he4] at h2
    rw [abs_mul, abs_of_pos he5] at h1
    linarith
  have hstep := div_le_div_of_nonneg_right hnum_abs (le_of_lt hD)
  have hsplit : (|B1| * e1 + |B2| * e2 + |B3| * e3 + |B4| * e4 + |B5| * e5) / D =
      |B1| * (e1 / D) + |B2| * (e2 / D) + |B3| * (e3 / D) +
        |B4| * (e4 / D) + |B5| * (e5 / D) := by ring
  have h1 := mul_le_mul_of_nonneg_left ht1 (abs_nonneg B1)
  have h2 := mul_le_mul_of_nonneg_left ht2 (abs_nonneg B2)
  have h3 := mul_le_mul_of_nonneg_left ht3 (abs_nonneg B3)
  have h4 := mul_le_mul_of_nonneg_left ht4 (abs_nonneg B4)
  have h5 := mul_le_mul_of_nonneg_left ht5 (abs_nonneg B5)
  have hKd : 0 ≤ K * decay := mul_nonneg hK hdec
  calc
    |N| / D ≤ |B1| * (e1 / D) + |B2| * (e2 / D) + |B3| * (e3 / D) +
        |B4| * (e4 / D) + |B5| * (e5 / D) := hsplit ▸ hstep
    _ ≤ (|B1| + |B2| + |B3| + |B4| + |B5|) * (K * decay) := by linarith
    _ ≤ (|B1| + |B2| + |B3| + |B4| + |B5| + 1) * K * decay := by nlinarith

private lemma two_term_decay_bound {N D C1 C2 e1 e2 K decay : ℝ}
    (hD : 0 < D) (hK : 0 ≤ K) (hdec : 0 ≤ decay) (he1 : 0 < e1) (he2 : 0 < e2)
    (hN : N = C1 * e1 + C2 * e2) (ht1 : e1 / D ≤ K * decay) (ht2 : e2 / D ≤ K * decay) :
    |N| / D ≤ (|C1| + |C2| + 1) * K * decay := by
  have hnum_abs : |N| ≤ |C1| * e1 + |C2| * e2 := by
    rw [hN]
    have h1 := abs_add_le (C1 * e1) (C2 * e2)
    rw [abs_mul, abs_of_pos he1, abs_mul, abs_of_pos he2] at h1
    exact h1
  have hstep := div_le_div_of_nonneg_right hnum_abs (le_of_lt hD)
  have hsplit : (|C1| * e1 + |C2| * e2) / D = |C1| * (e1 / D) + |C2| * (e2 / D) := by ring
  have h1 := mul_le_mul_of_nonneg_left ht1 (abs_nonneg C1)
  have h2 := mul_le_mul_of_nonneg_left ht2 (abs_nonneg C2)
  have hKd : 0 ≤ K * decay := mul_nonneg hK hdec
  calc
    |N| / D ≤ |C1| * (e1 / D) + |C2| * (e2 / D) := hsplit ▸ hstep
    _ ≤ (|C1| + |C2|) * (K * decay) := by linarith
    _ ≤ (|C1| + |C2| + 1) * K * decay := by nlinarith

/-- Under `ODEBoundedCondition`, `solU` exhibits two-sided exponential homoclinic decay. -/
theorem solU_exp_decay_of_odeBoundedCondition {a b k c1 c2 l1 l2 : ℝ}
    (h : ODEBoundedCondition a b k c1 c2 l1 l2) :
    ∃ M > 0, ∃ γ > 0, ∀ ξ : ℝ, |solU a b k c1 c2 l1 l2 ξ| ≤ M * Real.exp (-γ * |ξ|) := by
  obtain ⟨hl1, hl2, -, -, -, -, -, -⟩ := odeBoundedCondition_unpack h
  obtain ⟨A0, A3, hA0, hA3, hQ⟩ := abs_solQ_two_bounds h
  set γ : ℝ := min l1 l2
  have hγ_pos : 0 < γ := lt_min hl1 hl2
  have hγ1 : γ ≤ l1 := min_le_left l1 l2
  have hγ2 : γ ≤ l2 := min_le_right l1 l2
  set P : ℝ := 4 * k ^ 4 * (l1 - 2 * l2) * (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 2
  set B1 : ℝ := P * (64 * c1 * a ^ 2 * k ^ 8 * l1 ^ 4 * l2 ^ 4 * (l1 - 2 * l2) *
    (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 4)
  set B2 : ℝ := -(P * (16 * a * b * k ^ 2 * c2 ^ 2 * l2 ^ 2 * (l1 + 2 * l2) *
    (c1 * k ^ 2 * l1 ^ 2 * (l1 ^ 2 - 4 * l2 ^ 2) ^ 2 * (l1 ^ 2 + l2 ^ 2))))
  set B3 : ℝ := -(P * (16 * a * b * k ^ 2 * c2 ^ 2 * l2 ^ 2 * (l1 + 2 * l2) *
    (c1 ^ 2 * l2 ^ 2 * (l1 ^ 2 - 3 * l1 * l2 + 2 * l2 ^ 2) ^ 2)))
  set B4 : ℝ := -(P * (16 * a * b * k ^ 2 * c2 ^ 2 * l2 ^ 2 * (l1 + 2 * l2) *
    (4 * k ^ 4 * l1 ^ 4 * l2 ^ 2 * (l1 ^ 2 + 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2)))
  set B5 : ℝ := P * (b ^ 2 * c1 * c2 ^ 4 * l1 ^ 4 * (l1 - 2 * l2) * (l1 - l2) ^ 2)
  set K : ℝ := max (1 / A0 ^ 2) (1 / A3 ^ 2)
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨(|B1| + |B2| + |B3| + |B4| + |B5| + 1) * K, by positivity, γ, hγ_pos, fun ξ ↦ ?_⟩
  obtain ⟨hQ_low, hQ_high⟩ := hQ ξ
  have hD_low : A0 ^ 2 ≤ (solQ a b k c1 c2 l1 l2 ξ) ^ 2 := by
    rw [← sq_abs (solQ a b k c1 c2 l1 l2 ξ)]
    exact pow_le_pow_left₀ (le_of_lt hA0) hQ_low 2
  have hD_high : A3 ^ 2 * Real.exp ((2 * l1 + 4 * l2) * ξ) ≤ (solQ a b k c1 c2 l1 l2 ξ) ^ 2 := by
    have hexp2 : (A3 * Real.exp ((l1 + 2 * l2) * ξ)) ^ 2 =
        A3 ^ 2 * Real.exp ((2 * l1 + 4 * l2) * ξ) := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    rw [← hexp2, ← sq_abs (solQ a b k c1 c2 l1 l2 ξ)]
    exact pow_le_pow_left₀ (by positivity) hQ_high 2
  have hnum_eq : solUNum a b k c1 c2 l1 l2 ξ =
      B1 * Real.exp (l1 * ξ) + B2 * Real.exp ((l1 + 2 * l2) * ξ) +
      B3 * Real.exp ((2 * l1 + 2 * l2) * ξ) + B4 * Real.exp (2 * l2 * ξ) +
      B5 * Real.exp ((l1 + 4 * l2) * ξ) := by
    rw [solUNum_def, show 2 * (l1 + l2) * ξ = (2 * l1 + 2 * l2) * ξ by ring]
    simp only [B1, B2, B3, B4, B5, P]; ring
  have hD_pos : 0 < (solQ a b k c1 c2 l1 l2 ξ) ^ 2 := lt_of_lt_of_le (by positivity) hD_low
  rw [solU_apply, abs_div, abs_of_pos hD_pos]
  exact five_term_decay_bound hD_pos (le_of_lt hK_pos) (le_of_lt (Real.exp_pos _))
    (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _) hnum_eq
    (exp_div_bound (by positivity) (by positivity) hD_low hD_high hγ1 (by linarith))
    (exp_div_bound (by positivity) (by positivity) hD_low hD_high (by linarith) (by linarith))
    (exp_div_bound (by positivity) (by positivity) hD_low hD_high (by linarith) (by linarith))
    (exp_div_bound (by positivity) (by positivity) hD_low hD_high (by linarith) (by linarith))
    (exp_div_bound (by positivity) (by positivity) hD_low hD_high (by linarith) (by linarith))

/-- Under `ODEBoundedCondition`, `solV` exhibits two-sided exponential homoclinic decay. -/
theorem solV_exp_decay_of_odeBoundedCondition {a b k c1 c2 l1 l2 : ℝ}
    (h : ODEBoundedCondition a b k c1 c2 l1 l2) :
    ∃ M > 0, ∃ γ > 0, ∀ ξ : ℝ, |solV a b k c1 c2 l1 l2 ξ| ≤ M * Real.exp (-γ * |ξ|) := by
  obtain ⟨hl1, hl2, -, -, -, -, -, -⟩ := odeBoundedCondition_unpack h
  obtain ⟨A0, A3, hA0, hA3, hQ⟩ := abs_solQ_two_bounds h
  set γ : ℝ := min l1 l2
  have hγ_pos : 0 < γ := lt_min hl1 hl2
  have hγ1 : γ ≤ l1 := min_le_left l1 l2
  have hγ2 : γ ≤ l2 := min_le_right l1 l2
  set P : ℝ := 8 * a * c2 * k ^ 4 * l2 ^ 2 * (l1 - 2 * l2) * (l1 + l2) * (l1 + 2 * l2) ^ 2
  set C1 : ℝ := P * (c1 * (l1 ^ 2 - 3 * l2 * l1 + 2 * l2 ^ 2))
  set C2 : ℝ := P * (2 * k ^ 2 * l1 ^ 2 * (l1 ^ 2 + 3 * l2 * l1 + 2 * l2 ^ 2))
  set K : ℝ := max (1 / A0) (1 / A3)
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨(|C1| + |C2| + 1) * K, by positivity, γ, hγ_pos, fun ξ ↦ ?_⟩
  obtain ⟨hD_low, hD_high⟩ := hQ ξ
  have hD_pos : 0 < |solQ a b k c1 c2 l1 l2 ξ| := lt_of_lt_of_le hA0 hD_low
  have hnum_eq : solVNum a k c1 c2 l1 l2 ξ =
      C1 * Real.exp ((l1 + l2) * ξ) + C2 * Real.exp (l2 * ξ) := by
    rw [solVNum_def]
    have hexp : Real.exp ((l1 + l2) * ξ) = Real.exp (l2 * ξ) * Real.exp (l1 * ξ) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp]; simp only [C1, C2, P]; ring
  rw [solV_apply, abs_div]
  exact two_term_decay_bound hD_pos (le_of_lt hK_pos) (le_of_lt (Real.exp_pos _))
    (Real.exp_pos _) (Real.exp_pos _) hnum_eq
    (exp_div_bound hA0 hA3 hD_low hD_high (by linarith) (by linarith))
    (exp_div_bound hA0 hA3 hD_low hD_high hγ2 (by linarith))

private lemma tendsto_zero_of_exp_decay {f : ℝ → ℝ} {l : Filter ℝ} {M γ : ℝ}
    (hγ : 0 < γ) (habs : Tendsto (fun ξ : ℝ ↦ |ξ|) l atTop)
    (hbound : ∀ ξ : ℝ, |f ξ| ≤ M * Real.exp (-γ * |ξ|)) :
    Tendsto f l (𝓝 0) := by
  refine squeeze_zero_norm hbound ?_
  have hneg : Tendsto (fun ξ : ℝ ↦ -γ * |ξ|) l atBot := by
    simpa [neg_mul] using habs.const_mul_atTop hγ
  simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul M

private lemma isBounded_range_of_exp_decay {f : ℝ → ℝ} {M γ : ℝ}
    (hM : 0 < M) (hγ : 0 < γ) (hbound : ∀ ξ : ℝ, |f ξ| ≤ M * Real.exp (-γ * |ξ|)) :
    Bornology.IsBounded (Set.range f) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨M, ?_⟩
  rintro y ⟨ξ, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  have hexp : Real.exp (-γ * |ξ|) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg ξ])
  calc
    |f ξ| ≤ M * Real.exp (-γ * |ξ|) := hbound ξ
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left hexp (le_of_lt hM)
    _ = M := mul_one M

/-- Under `ODEBoundedCondition`, `solU ξ → 0` as `ξ → +∞`. -/
theorem tendsto_solU_atTop_zero {a b k c1 c2 l1 l2 : ℝ}
    (h : ODEBoundedCondition a b k c1 c2 l1 l2) :
    Tendsto (solU a b k c1 c2 l1 l2) atTop (𝓝 0) := by
  obtain ⟨_, _, γ, hγ, hb⟩ := solU_exp_decay_of_odeBoundedCondition h
  exact tendsto_zero_of_exp_decay hγ (tendsto_atTop_mono (fun ξ ↦ le_abs_self ξ) tendsto_id) hb

/-- Under `ODEBoundedCondition`, `solU ξ → 0` as `ξ → -∞`. -/
theorem tendsto_solU_atBot_zero {a b k c1 c2 l1 l2 : ℝ}
    (h : ODEBoundedCondition a b k c1 c2 l1 l2) :
    Tendsto (solU a b k c1 c2 l1 l2) atBot (𝓝 0) := by
  obtain ⟨_, _, γ, hγ, hb⟩ := solU_exp_decay_of_odeBoundedCondition h
  exact tendsto_zero_of_exp_decay hγ
    (tendsto_atTop_mono (fun ξ ↦ neg_le_abs ξ) tendsto_neg_atBot_atTop) hb

/-- Under `ODEBoundedCondition`, `solV ξ → 0` as `ξ → +∞`. -/
theorem tendsto_solV_atTop_zero {a b k c1 c2 l1 l2 : ℝ}
    (h : ODEBoundedCondition a b k c1 c2 l1 l2) :
    Tendsto (solV a b k c1 c2 l1 l2) atTop (𝓝 0) := by
  obtain ⟨_, _, γ, hγ, hb⟩ := solV_exp_decay_of_odeBoundedCondition h
  exact tendsto_zero_of_exp_decay hγ (tendsto_atTop_mono (fun ξ ↦ le_abs_self ξ) tendsto_id) hb

/-- Under `ODEBoundedCondition`, `solV ξ → 0` as `ξ → -∞`. -/
theorem tendsto_solV_atBot_zero {a b k c1 c2 l1 l2 : ℝ}
    (h : ODEBoundedCondition a b k c1 c2 l1 l2) :
    Tendsto (solV a b k c1 c2 l1 l2) atBot (𝓝 0) := by
  obtain ⟨_, _, γ, hγ, hb⟩ := solV_exp_decay_of_odeBoundedCondition h
  exact tendsto_zero_of_exp_decay hγ
    (tendsto_atTop_mono (fun ξ ↦ neg_le_abs ξ) tendsto_neg_atBot_atTop) hb

/-- Under `ODEBoundedCondition`, the exact ODE solution `solU` is bounded on `ℝ`. -/
theorem isBounded_range_solU_of_odeBoundedCondition {a b k c1 c2 l1 l2 : ℝ}
    (h : ODEBoundedCondition a b k c1 c2 l1 l2) :
    Bornology.IsBounded (Set.range (solU a b k c1 c2 l1 l2)) := by
  obtain ⟨M, hM, γ, hγ, hb⟩ := solU_exp_decay_of_odeBoundedCondition h
  exact isBounded_range_of_exp_decay hM hγ hb

/-- Under `ODEBoundedCondition`, the exact ODE solution `solV` is bounded on `ℝ`. -/
theorem isBounded_range_solV_of_odeBoundedCondition {a b k c1 c2 l1 l2 : ℝ}
    (h : ODEBoundedCondition a b k c1 c2 l1 l2) :
    Bornology.IsBounded (Set.range (solV a b k c1 c2 l1 l2)) := by
  obtain ⟨M, hM, γ, hγ, hb⟩ := solV_exp_decay_of_odeBoundedCondition h
  exact isBounded_range_of_exp_decay hM hγ hb

/-! ### 3. Radical Equivalences and Global Boundedness on `ℝ × ℝ` -/

private lemma neg_div_k3_pos {c k : ℝ} (hck : c * k ^ 3 < 0) : 0 < -(c / k ^ 3) := by
  have hk3 : k ^ 3 ≠ 0 := fun h0 ↦ lt_irrefl (0 : ℝ) (by rwa [h0, mul_zero] at hck)
  rw [show -(c / k ^ 3) = -(c * k ^ 3) / (k ^ 3) ^ 2 by field_simp]
  exact div_pos (by linarith) (sq_pos_of_ne_zero hk3)

private lemma neg_div_ak3_pos {a c k : ℝ} (ha : 0 < a) (hck : c * k ^ 3 < 0) :
    0 < -(c / (a * k ^ 3)) := by
  rw [show -(c / (a * k ^ 3)) = -(c / k ^ 3) / a by ring]
  exact div_pos (neg_div_k3_pos hck) ha

private lemma lambda2_eq_sqrt_mul_lambda1 {a c k : ℝ} (ha : 0 < a) (hck : c * k ^ 3 < 0) :
    lambda2 c k = Real.sqrt a * lambda1 a c k := by
  have h1 : 0 < -(c / (a * k ^ 3)) := neg_div_ak3_pos ha hck
  rw [lambda1_apply, lambda2_apply, ← Real.sqrt_mul (le_of_lt ha)]
  congr 1
  field_simp

private lemma half_eq_sqrt_quarter : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
  rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Under `0 < a` and `c * k^3 < 0`, `(1 / 2) * lambda1 a c k < lambda2 c k` holds if and only if
`(1 / 4) < a`. -/
theorem half_lambda1_lt_lambda2_iff {a c k : ℝ} (ha : 0 < a) (hck : c * k ^ 3 < 0) :
    (1 / 2 : ℝ) * lambda1 a c k < lambda2 c k ↔ (1 / 4 : ℝ) < a := by
  have hl1 : 0 < lambda1 a c k := by
    rw [lambda1_apply]; exact Real.sqrt_pos.mpr (neg_div_ak3_pos ha hck)
  rw [lambda2_eq_sqrt_mul_lambda1 ha hck, mul_lt_mul_iff_left₀ hl1,
    half_eq_sqrt_quarter, Real.sqrt_lt_sqrt_iff (by norm_num)]

/-- Under `0 < a` and `c * k^3 < 0`, `lambda2 c k < lambda1 a c k` holds if and only if
`a < 1`. -/
theorem lambda2_lt_lambda1_iff {a c k : ℝ} (ha : 0 < a) (hck : c * k ^ 3 < 0) :
    lambda2 c k < lambda1 a c k ↔ a < 1 := by
  have hl1 : 0 < lambda1 a c k := by
    rw [lambda1_apply]; exact Real.sqrt_pos.mpr (neg_div_ak3_pos ha hck)
  rw [lambda2_eq_sqrt_mul_lambda1 ha hck, mul_lt_iff_lt_one_left hl1,
    ← Real.sqrt_one, Real.sqrt_lt_sqrt_iff (le_of_lt ha), Real.sqrt_one]

/-- Under `0 < a` and `c * k^3 < 0`, `lambda1 a c k < lambda2 c k` holds if and only if
`1 < a`. -/
theorem lambda1_lt_lambda2_iff {a c k : ℝ} (ha : 0 < a) (hck : c * k ^ 3 < 0) :
    lambda1 a c k < lambda2 c k ↔ 1 < a := by
  have hl1 : 0 < lambda1 a c k := by
    rw [lambda1_apply]; exact Real.sqrt_pos.mpr (neg_div_ak3_pos ha hck)
  rw [lambda2_eq_sqrt_mul_lambda1 ha hck, lt_mul_iff_one_lt_left hl1,
    ← Real.sqrt_one, Real.sqrt_lt_sqrt_iff (by norm_num), Real.sqrt_one]

/-- Under `0 < a` and `c * k^3 < 0`, `lambda2 c k < (1 / 2) * lambda1 a c k` holds if and only if
`a < 1 / 4`. -/
theorem lambda2_lt_half_lambda1_iff {a c k : ℝ} (ha : 0 < a) (hck : c * k ^ 3 < 0) :
    lambda2 c k < (1 / 2 : ℝ) * lambda1 a c k ↔ a < (1 / 4 : ℝ) := by
  have hl1 : 0 < lambda1 a c k := by
    rw [lambda1_apply]; exact Real.sqrt_pos.mpr (neg_div_ak3_pos ha hck)
  rw [lambda2_eq_sqrt_mul_lambda1 ha hck, mul_lt_mul_iff_left₀ hl1,
    half_eq_sqrt_quarter, Real.sqrt_lt_sqrt_iff (le_of_lt ha)]

/-- Extracts basic parameter signs and strict positivity of `lambda1` and `lambda2` from
`PDEBoundedCondition`. -/
theorem pdeBoundedCondition_params {a b c k c1 c2 : ℝ}
    (h : PDEBoundedCondition a b c k c1 c2) :
    0 < a ∧ c * k ^ 3 < 0 ∧ a ≠ 0 ∧ k ≠ 0 ∧ 0 < lambda1 a c k ∧ 0 < lambda2 c k := by
  have hcore : 0 < a ∧ ((k < 0 ∧ 0 < c) ∨ (0 < k ∧ c < 0)) := by
    rw [pdeBoundedCondition_iff] at h
    rcases h with ⟨-, -, hs⟩ | ⟨-, -, hs⟩ | ⟨-, -, hs⟩ <;>
      rcases hs with ⟨-, -, ha, -, hk, hc⟩ | ⟨-, -, ha, -, hk, hc⟩ |
        ⟨-, -, ha, -, hk, hc⟩ | ⟨-, -, ha, -, hk, hc⟩
    all_goals first | exact ⟨ha, Or.inl ⟨hk, hc⟩⟩ | exact ⟨ha, Or.inr ⟨hk, hc⟩⟩
  obtain ⟨ha, hkc⟩ := hcore
  have hck : c * k ^ 3 < 0 := by
    rcases hkc with ⟨hk, hc⟩ | ⟨hk, hc⟩
    · have : k ^ 3 < 0 := by nlinarith [sq_pos_of_neg hk]
      nlinarith
    · have : 0 < k ^ 3 := by positivity
      nlinarith
  have hk : k ≠ 0 := by rcases hkc with ⟨hk, _⟩ | ⟨hk, _⟩ <;> linarith
  exact ⟨ha, hck, ne_of_gt ha, hk,
    by rw [lambda1_apply]; exact Real.sqrt_pos.mpr (neg_div_ak3_pos ha hck),
    by rw [lambda2_apply]; exact Real.sqrt_pos.mpr (neg_div_k3_pos hck)⟩

private lemma forget_c_signs {P : Prop} {a c k c1 c2 : ℝ}
    (hs : (0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ P ∧ k < 0 ∧ 0 < c) ∨
      (0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ P ∧ 0 < k ∧ c < 0) ∨
      (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ P ∧ k < 0 ∧ 0 < c) ∨
      (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ P ∧ 0 < k ∧ c < 0)) :
    (0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ P ∧ k < 0) ∨
    (0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ P ∧ 0 < k) ∨
    (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ P ∧ k < 0) ∨
    (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ P ∧ 0 < k) := by
  rcases hs with ⟨h1, h2, h3, h4, h5, _⟩ | ⟨h1, h2, h3, h4, h5, _⟩ |
    ⟨h1, h2, h3, h4, h5, _⟩ | ⟨h1, h2, h3, h4, h5, _⟩
  · exact Or.inl ⟨h1, h2, h3, h4, h5⟩
  · exact Or.inr (Or.inl ⟨h1, h2, h3, h4, h5⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4, h5⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4, h5⟩))

/-- Every PDE boundedness regime induces the corresponding ODE boundedness regime at
`l1 = lambda1 a c k` and `l2 = lambda2 c k`. -/
theorem odeBoundedCondition_of_pdeBoundedCondition {a b c k c1 c2 : ℝ}
    (h : PDEBoundedCondition a b c k c1 c2) :
    ODEBoundedCondition a b k c1 c2 (lambda1 a c k) (lambda2 c k) := by
  obtain ⟨_, _, _, _, hl1, _⟩ := pdeBoundedCondition_params h
  rw [pdeBoundedCondition_iff] at h
  rw [odeBoundedCondition_iff]
  rcases h with ⟨h1, h2, hs⟩ | ⟨h1, h2, hs⟩ | ⟨h1, h2, hs⟩
  · exact Or.inl ⟨by linarith, h1, h2, forget_c_signs hs⟩
  · exact Or.inr (Or.inl ⟨h1, h2, forget_c_signs hs⟩)
  · exact Or.inr (Or.inr ⟨h1, h2, forget_c_signs hs⟩)

/-- Under `PDEBoundedCondition`, the exact traveling-wave solution `solUWave` is bounded on
`ℝ × ℝ` for arbitrary conformable orders `α, β` and phase shift `ξ₀`. -/
theorem isBounded_range_solUWave_of_pdeBoundedCondition {a b c k c1 c2 α β ξ₀ : ℝ}
    (h : PDEBoundedCondition a b c k c1 c2) :
    Bornology.IsBounded (Set.range (fun p : ℝ × ℝ ↦ solUWave a b c k c1 c2 α β ξ₀ p.1 p.2)) := by
  refine (isBounded_range_solU_of_odeBoundedCondition
    (odeBoundedCondition_of_pdeBoundedCondition h)).subset ?_
  rintro y ⟨⟨x, t⟩, rfl⟩
  exact ⟨travelingWaveCoord k c α β ξ₀ x t, (solUWave_apply a b c k c1 c2 α β ξ₀ x t).symm⟩

/-- Under `PDEBoundedCondition`, the exact traveling-wave solution `solVWave` is bounded on
`ℝ × ℝ` for arbitrary conformable orders `α, β` and phase shift `ξ₀`. -/
theorem isBounded_range_solVWave_of_pdeBoundedCondition {a b c k c1 c2 α β ξ₀ : ℝ}
    (h : PDEBoundedCondition a b c k c1 c2) :
    Bornology.IsBounded (Set.range (fun p : ℝ × ℝ ↦ solVWave a b c k c1 c2 α β ξ₀ p.1 p.2)) := by
  refine (isBounded_range_solV_of_odeBoundedCondition
    (odeBoundedCondition_of_pdeBoundedCondition h)).subset ?_
  rintro y ⟨⟨x, t⟩, rfl⟩
  exact ⟨travelingWaveCoord k c α β ξ₀ x t, (solVWave_apply a b c k c1 c2 α β ξ₀ x t).symm⟩

/-! ### 4. Concrete Non-Vacuity Witnesses (Tables 1 and 2) -/

/-- Non-vacuity witness for the first boundedness family of `ODEBoundedCondition`. -/
theorem table1_caseIa_satisfies_odeBoundedCondition :
    ODEBoundedCondition (16 / 10 : ℝ) (1 / 10 : ℝ) (-1 / 4 : ℝ) (19 / 10 : ℝ) (1 / 2 : ℝ)
      (4 / 10 : ℝ) (399 / 1000 : ℝ) := by
  rw [odeBoundedCondition_iff]
  exact Or.inl ⟨by norm_num, by norm_num, by norm_num,
    Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- Non-vacuity witness for the second boundedness family of `ODEBoundedCondition`. -/
theorem table1_caseIIa_satisfies_odeBoundedCondition :
    ODEBoundedCondition (21 / 10 : ℝ) (1 / 1000 : ℝ) (-2 / 100 : ℝ) (89 / 10 : ℝ) (94 / 10 : ℝ)
      (38888 / 100000 : ℝ) (3889 / 10000 : ℝ) := by
  rw [odeBoundedCondition_iff]
  exact Or.inr (Or.inl ⟨by norm_num, by norm_num,
    Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩)

/-- Non-vacuity witness for the third boundedness family of `ODEBoundedCondition`. -/
theorem table1_caseIIIa_satisfies_odeBoundedCondition :
    ODEBoundedCondition (12 / 10 : ℝ) (-31 / 10 : ℝ) (-11 / 10 : ℝ) (23 / 10 : ℝ) (3 / 10 : ℝ)
      (111 / 100 : ℝ) (42 / 100 : ℝ) := by
  rw [odeBoundedCondition_iff]
  exact Or.inr (Or.inr ⟨by norm_num, by norm_num,
    Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩)

/-- Non-vacuity witness for the first boundedness family of `PDEBoundedCondition`. -/
theorem table2_caseIa_satisfies_pdeBoundedCondition :
    PDEBoundedCondition (99 / 100 : ℝ) (9 / 100 : ℝ) (1 : ℝ) (-18 / 10 : ℝ) (46 / 10 : ℝ)
      (58 / 100 : ℝ) := by
  have ha : (0 : ℝ) < 99 / 100 := by norm_num
  have hck : (1 : ℝ) * (-18 / 10 : ℝ) ^ 3 < 0 := by norm_num
  rw [pdeBoundedCondition_iff]
  exact Or.inl ⟨(half_lambda1_lt_lambda2_iff ha hck).mpr (by norm_num),
    (lambda2_lt_lambda1_iff ha hck).mpr (by norm_num),
    Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- Non-vacuity witness for the second boundedness family of `PDEBoundedCondition`. -/
theorem table2_caseIIa_satisfies_pdeBoundedCondition :
    PDEBoundedCondition (1001 / 1000 : ℝ) (1 / 1000 : ℝ) (1 : ℝ) (-149 / 100 : ℝ) (69 / 10 : ℝ)
      (34 / 10 : ℝ) := by
  have ha : (0 : ℝ) < 1001 / 1000 := by norm_num
  have hck : (1 : ℝ) * (-149 / 100 : ℝ) ^ 3 < 0 := by norm_num
  rw [pdeBoundedCondition_iff]
  exact Or.inr (Or.inl ⟨by rw [lambda1_apply]; exact Real.sqrt_pos.mpr (neg_div_ak3_pos ha hck),
    (lambda1_lt_lambda2_iff ha hck).mpr (by norm_num),
    Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩)

/-- Non-vacuity witness for the third boundedness family of `PDEBoundedCondition`. -/
theorem table2_caseIIIa_satisfies_pdeBoundedCondition :
    PDEBoundedCondition (2 / 10 : ℝ) (-3 : ℝ) (21 / 10 : ℝ) (-2 : ℝ) (31 / 10 : ℝ)
      (3 / 10 : ℝ) := by
  have ha : (0 : ℝ) < 2 / 10 := by norm_num
  have hck : (21 / 10 : ℝ) * (-2 : ℝ) ^ 3 < 0 := by norm_num
  rw [pdeBoundedCondition_iff]
  exact Or.inr (Or.inr ⟨by rw [lambda2_apply]; exact Real.sqrt_pos.mpr (neg_div_k3_pos hck),
    (lambda2_lt_half_lambda1_iff ha hck).mpr (by norm_num),
    Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩)

end

end Papers.arxiv_2011_01471
