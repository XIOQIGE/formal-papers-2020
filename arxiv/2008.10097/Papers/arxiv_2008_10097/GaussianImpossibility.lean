module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihong Wu, Jiaming Xu, Sophie H. Yu,
   "Testing correlation of unlabeled random graphs", arXiv:2008.10097 (v4),
   https://arxiv.org/abs/2008.10097v4, DOI: https://doi.org/10.1214/22-aap1786. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2008_10097.Concentration

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2008_10097.GaussianConditioning
import Papers.arxiv_2008_10097.UnconditionalSecondMoment

/-!
# Gaussian Wigner Weak-Detection Impossibility up to the Sharp Threshold

This module completes the proof of the impossibility half of
Theorem 1 in *Testing Correlation of Unlabeled Random Graphs* (Wu, Xu, Yu,
`arXiv:2008.10097v4`, Section 4.1 ):

For any constant `ε > 0` and any sequence `ρ : ℕ → ℝ` satisfying
`(ρ n)^2 ≤ (4 - ε) * log n / n` eventually:
1. Total variation distance converges to `0` (`gaussian_probTvDist_tendsto_zero`,
   `gaussian_unlabeled_probTvDist_tendsto_zero`).
2. Weak detection is impossible (`gaussian_weak_impossibility`,
   `gaussian_unlabeled_weak_impossibility`).

The proof reduces general `ρ` to `ρ₀ n = √((4 - min ε 1) * log n / n)` by Gaussian noise
monotonicity (`probTvDist_gaussianPlanted_mono`), then applies `gaussianCondSecondMoment_le`
together with `exists_integral_exp_n1n2_indicator_le_one_add` for `nodeOrbitCount σ 1 ≤ n / 2`
and `gaussian_truncated_fixedPoint_integral_le_exp_sq` plus
`tendsto_integral_exp_n1n2_indicator_zero` for `nodeOrbitCount σ 1 > n / 2`, concluding via
`conditional_secondMoment_weak_impossibility`.

## Main declarations

- `gaussian_probTvDist_tendsto_zero`
- `gaussian_unlabeled_probTvDist_tendsto_zero`
- `gaussian_weak_impossibility`
- `gaussian_unlabeled_weak_impossibility`

## Source correspondence

Source file: `main.tex`:
- ,  (lines 955–973):
  `gaussian_probTvDist_tendsto_zero`, `gaussian_unlabeled_probTvDist_tendsto_zero`,
  `gaussian_weak_impossibility`, `gaussian_unlabeled_weak_impossibility`.
- Section 4.1 (, lines 4403–4512): conditioned second-moment
  bounds via Case 1 (`n₁ ≤ n / 2`) and Case 2 (`n₁ > n / 2`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology Finset BigOperators

namespace Papers.arxiv_2008_10097

section Helpers

private lemma one_le_integral_rnDeriv_sq {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hL2 : Integrable (fun x ↦ (P.rnDeriv Q x).toReal ^ 2) Q) :
    1 ≤ ∫ x, (P.rnDeriv Q x).toReal ^ 2 ∂Q := by
  set L : Ω → ℝ := fun x ↦ (P.rnDeriv Q x).toReal
  have hL_int : Integrable L Q := Measure.integrable_toReal_rnDeriv
  have hL1 : ∫ x, L x ∂Q = 1 := by rw [Measure.integral_toReal_rnDeriv hPQ, probReal_univ]
  have h0 : 0 ≤ ∫ x, (L x - 1) ^ 2 ∂Q := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub_int : Integrable (fun x ↦ L x ^ 2 - 2 * L x) Q := hL2.sub (hL_int.const_mul 2)
  rw [show (fun x ↦ (L x - 1) ^ 2) = fun x ↦ (L x ^ 2 - 2 * L x) + 1 from funext fun _ ↦ by ring,
    integral_add hsub_int (integrable_const 1), integral_sub hL2 (hL_int.const_mul 2),
    integral_const_mul, integral_const, probReal_univ, one_smul] at h0
  linarith

private lemma not_achievesWeakDetection_of_probTvDist_tendsto_zero
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P Q : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
    (htv : Tendsto (fun n ↦ probTvDist (P n) (Q n)) atTop (𝓝 0)) :
    ¬ ∃ (T : ∀ n, Ω n → ℝ) (τ : ℕ → ℝ),
      (∀ n, Measurable (T n)) ∧ AchievesWeakDetection P Q T τ := by
  rintro ⟨T, τ, hT, hweak⟩; rw [achievesWeakDetection_iff] at hweak
  have hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun n ↦ (P n).real {ω | T n ω < τ n} + (Q n).real {ω | τ n ≤ T n ω}) :=
    isBoundedUnder_of ⟨(2 : ℝ), fun n ↦
      (add_le_add measureReal_le_one measureReal_le_one).trans (by norm_num)⟩
  set L := limsup (fun n ↦ (P n).real {ω | T n ω < τ n} + (Q n).real {ω | τ n ≤ T n ω}) atTop
  set c := (1 - L) / 2; have hc : 0 < c := by dsimp [c]; linarith
  obtain ⟨n, hlt, htvn⟩ := ((eventually_lt_of_limsup_lt (by dsimp [c]; linarith : L < 1 - c)
    hbdd).and (htv.eventually (gt_mem_nhds hc))).exists
  linarith [one_sub_probTvDist_le_testingError (P n) (Q n) (hT n) (τ n)]

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * √x := by
  have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.sqrt_eq_rpow, Real.log_rpow hx, ← Real.sqrt_eq_rpow] at this; linarith

private lemma tendsto_log_pow_div_id_zero :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 3 / (n : ℝ)) atTop (𝓝 0) := by
  have h3 : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 3 / (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' ((eventually_ge_atTop 1).mono fun n hn ↦ by
      have := Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n); positivity) ?_
      ((tendsto_const_nhds (x := (64 : ℝ))).div_atTop
        (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlog_le : Real.log (n : ℝ) ≤ 4 * √(√(n : ℝ)) := by
      have h1 := log_le_two_mul_sqrt (Real.sqrt_pos.mpr hn_pos)
      have h2 : Real.log (n : ℝ) = 2 * Real.log (√(n : ℝ)) := by
        rw [← Real.sq_sqrt hn_pos.le, Real.log_pow]; norm_num
      linarith
    set s := √(√(n : ℝ)); have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos)
    have hs4 : (n : ℝ) = s ^ 4 := by
      calc (n : ℝ) = (√(n : ℝ)) ^ 2 := (Real.sq_sqrt hn_pos.le).symm
        _ = (s ^ 2) ^ 2 := by rw [(Real.sq_sqrt (Real.sqrt_pos.mpr hn_pos).le).symm]
        _ = s ^ 4 := by ring
    exact (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hn)) hlog_le 3) hn_pos.le).trans_eq
      (by rw [hs4]; change (4 * s) ^ 3 / s ^ 4 = 64 / s; field_simp [hs_pos.ne']; ring)
  refine ⟨squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ h3, h3⟩
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with n hlog1
  dsimp at hlog1
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (Real.log (n : ℝ))]) (by positivity)

private lemma choose_two_le_sq_div_two (m : ℕ) : (m.choose 2 : ℝ) ≤ (m : ℝ) ^ 2 / 2 := by
  have : (2 : ℝ) * (m.choose 2 : ℝ) ≤ (m : ℝ) ^ 2 := by
    rw [sq]; exact_mod_cast two_mul_choose_two m ▸ Nat.mul_le_mul_left m (Nat.sub_le m 1)
  linarith

private lemma nodeOrbitCount_one_le_card {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) : nodeOrbitCount σ 1 ≤ Fintype.card V := by
  rw [nodeOrbitCount_def, ← Equiv.Perm.cycleCount_eq_card_cycleOrbit_filter]
  have := σ.mul_cycleCount_eq_card_filter 1
  have := Finset.card_le_univ (Finset.univ.filter fun v : V ↦ σ.cycleLength v = 1)
  omega

private lemma inv_one_sub_sq_le_exp_tau {ρ : ℝ} (hρ : |ρ| < 1) :
    (1 - ρ ^ 2)⁻¹ ≤ Real.exp (ρ ^ 2 / (1 - ρ ^ 2)) := by
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  rw [show (1 - ρ ^ 2)⁻¹ = ρ ^ 2 / (1 - ρ ^ 2) + 1 by field_simp [h1.ne']; ring]
  exact Real.add_one_le_exp _

private lemma inv_one_sub_fourth_le_exp_tau_sq {ρ : ℝ} (hρ : |ρ| < 1) :
    (1 - ρ ^ 4)⁻¹ ≤ Real.exp ((ρ ^ 2 / (1 - ρ ^ 2)) ^ 2) := by
  have h12 : 0 < 1 - ρ ^ 2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  have h14 : 0 < 1 - ρ ^ 4 := (show 1 - ρ ^ 4 = (1 - ρ ^ 2) * (1 + ρ ^ 2) by ring) ▸ by positivity
  have heq : (1 - ρ ^ 4)⁻¹ = ρ ^ 4 / (1 - ρ ^ 4) + 1 := by field_simp [h14.ne']; ring
  have hdiv : ρ ^ 4 / (1 - ρ ^ 4) ≤ (ρ ^ 2 / (1 - ρ ^ 2)) ^ 2 :=
    (show (ρ ^ 2 / (1 - ρ ^ 2)) ^ 2 = ρ ^ 4 / (1 - ρ ^ 2) ^ 2 by rw [div_pow]; ring) ▸
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h12)
        (by nlinarith [sq_nonneg ρ, sq_nonneg (ρ ^ 2)])
  exact (by linarith : (1 - ρ ^ 4)⁻¹ ≤ (ρ ^ 2 / (1 - ρ ^ 2)) ^ 2 + 1).trans (Real.add_one_le_exp _)

private lemma rho0_asymptotics {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let ρ₀ : ℕ → ℝ := fun n ↦ √((4 - δ) * Real.log (n : ℝ) / (n : ℝ))
    let τ₀ : ℕ → ℝ := fun n ↦ if |ρ₀ n| < 1 then (ρ₀ n) ^ 2 / (1 - (ρ₀ n) ^ 2) else 0
    (∀ n, 0 ≤ ρ₀ n) ∧
    (∀ n, 0 ≤ τ₀ n) ∧
    (∀ᶠ n in atTop, (ρ₀ n) ^ 2 = (4 - δ) * Real.log (n : ℝ) / (n : ℝ)) ∧
    Tendsto (fun n ↦ (ρ₀ n) ^ 2) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, (ρ₀ n) ^ 2 ≤ 1 / 2) ∧
    (∀ᶠ n in atTop, |ρ₀ n| < 1) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (ρ₀ n) ^ 6) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (τ₀ n) ^ 2) atTop (𝓝 0) := by
  intro ρ₀ τ₀
  have hρ₀_nn : ∀ n, 0 ≤ ρ₀ n := fun n ↦ Real.sqrt_nonneg _
  have hτ₀_nn : ∀ n, 0 ≤ τ₀ n := fun n ↦ by
    dsimp [τ₀]; split_ifs with h
    · have : 0 < 1 - (ρ₀ n) ^ 2 := by nlinarith [sq_abs (ρ₀ n), abs_nonneg (ρ₀ n)]
      positivity
    · exact le_rfl
  have hsq_eq : ∀ᶠ n in atTop, (ρ₀ n) ^ 2 = (4 - δ) * Real.log (n : ℝ) / (n : ℝ) := by
    have h4δ : 0 ≤ 4 - δ := by linarith
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    exact Real.sq_sqrt (by positivity)
  have hρ2_zero : Tendsto (fun n ↦ (ρ₀ n) ^ 2) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ (4 - δ) * Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      simpa [mul_div_assoc] using
        (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
          tendsto_natCast_atTop_atTop).const_mul (4 - δ)
    exact hlim.congr' (hsq_eq.mono fun _ h ↦ h.symm)
  have hρ2_half : ∀ᶠ n in atTop, (ρ₀ n) ^ 2 ≤ 1 / 2 :=
    hρ2_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hρ1 : ∀ᶠ n in atTop, |ρ₀ n| < 1 :=
    hρ2_half.mono fun n h ↦ by
      rw [abs_of_nonneg (hρ₀_nn n)]; nlinarith [hρ₀_nn n]
  have hn2ρ6 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (ρ₀ n) ^ 6) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      (by simpa using tendsto_log_pow_div_id_zero.2.const_mul 64)
    filter_upwards [eventually_ge_atTop 1, hsq_eq] with n hn1 hsq
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hle : (ρ₀ n) ^ 2 ≤ 4 * Real.log (n : ℝ) / (n : ℝ) :=
      hsq ▸ div_le_div_of_nonneg_right (by nlinarith) hn_pos.le
    have h6 : (ρ₀ n) ^ 6 ≤ (4 * Real.log (n : ℝ) / (n : ℝ)) ^ 3 :=
      (show (ρ₀ n) ^ 6 = ((ρ₀ n) ^ 2) ^ 3 by ring) ▸ pow_le_pow_left₀ (sq_nonneg _) hle 3
    exact (mul_le_mul_of_nonneg_left h6 (by positivity)).trans_eq
      (by field_simp [hn_pos.ne']; ring)
  have hnτ2 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (τ₀ n) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      (by simpa using tendsto_log_pow_div_id_zero.1.const_mul 64)
    filter_upwards [eventually_ge_atTop 1, hsq_eq, hρ2_half, hρ1] with n hn1 hsq hhalf hlt1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hτ_eq : τ₀ n = (ρ₀ n) ^ 2 / (1 - (ρ₀ n) ^ 2) :=
      ite_eq_left_iff.mpr fun h ↦ absurd hlt1 h
    have hτ_le : τ₀ n ≤ 8 * Real.log (n : ℝ) / (n : ℝ) := by
      rw [hτ_eq]
      have h12 : (1 / 2 : ℝ) ≤ 1 - (ρ₀ n) ^ 2 := by linarith
      have hdiv : (ρ₀ n) ^ 2 / (1 - (ρ₀ n) ^ 2) ≤ 2 * (ρ₀ n) ^ 2 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      exact hdiv.trans (hsq ▸ (by
        rw [show 2 * ((4 - δ) * Real.log (n : ℝ) / (n : ℝ)) =
          2 * (4 - δ) * Real.log (n : ℝ) / (n : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by nlinarith) hn_pos.le))
    have hsq_le : (τ₀ n) ^ 2 ≤ (8 * Real.log (n : ℝ) / (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (hτ₀_nn n) hτ_le 2
    exact (mul_le_mul_of_nonneg_left hsq_le hn_pos.le).trans_eq
      (by field_simp [hn_pos.ne']; ring)
  exact ⟨hρ₀_nn, hτ₀_nn, hsq_eq, hρ2_zero, hρ2_half, hρ1, hn2ρ6, hnτ2⟩

end Helpers

section ConditionedImpossibility

private lemma gaussian_cond_case1_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let ρ₀ : ℕ → ℝ := fun n ↦ √((4 - δ) * Real.log (n : ℝ) / (n : ℝ))
    ∃ o₁ : ℕ → ℝ, Tendsto o₁ atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      (∫ σ : Equiv.Perm (Fin n),
        (if nodeOrbitCount σ 1 ≤ n / 2 then
          ∏ O ∈ allEdgeOrbits σ, (1 - (ρ₀ n) ^ (2 * #O))⁻¹
         else 0) ∂Equiv.Perm.uniformMeasure (Fin n)) ≤ 1 + o₁ n := by
  intro ρ₀
  let τ₀ : ℕ → ℝ := fun n ↦ if |ρ₀ n| < 1 then (ρ₀ n) ^ 2 / (1 - (ρ₀ n) ^ 2) else 0
  obtain ⟨_, hτ₀_nn, hsq_eq, hρ2_zero, _, hρ1, hn2ρ6, hnτ2⟩ := rho0_asymptotics hδ0 hδ1
  have h1_lim : Tendsto (fun n ↦ 1 - (ρ₀ n) ^ 2) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hρ2_zero
  have hratio : (4 - δ) / (4 - δ / 2) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hb_cond : ∀ᶠ n : ℕ in atTop,
      (τ₀ n / 2) * ((n / 2 : ℕ) : ℝ) + 0 + 2 - Real.log ((n / 2 : ℕ) : ℝ) ≤ 0 := by
    filter_upwards [eventually_ge_atTop 6, hsq_eq, hρ1,
      h1_lim.eventually (Ioi_mem_nhds hratio),
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
        ((16 + 8 * Real.log 3) / δ)] with n hn6 hsq hlt1 h1n hlogn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have h1_pos : 0 < 1 - (ρ₀ n) ^ 2 := by nlinarith [sq_abs (ρ₀ n), abs_nonneg (ρ₀ n)]
    have hτ_eq : τ₀ n = (ρ₀ n) ^ 2 / (1 - (ρ₀ n) ^ 2) :=
      ite_eq_left_iff.mpr fun h ↦ absurd hlt1 h
    have hcoef : (4 - δ) / (1 - (ρ₀ n) ^ 2) ≤ 4 - δ / 2 :=
      (div_le_iff₀ h1_pos).mpr (by linarith [(div_lt_iff₀ (by linarith : 0 < 4 - δ / 2)).mp h1n])
    have hτn : τ₀ n * (n : ℝ) ≤ (4 - δ / 2) * Real.log (n : ℝ) := by
      have hnum : (ρ₀ n) ^ 2 * (n : ℝ) = (4 - δ) * Real.log (n : ℝ) := by
        rw [hsq, div_mul_cancel₀ _ hn_pos.ne']
      rw [hτ_eq, div_mul_eq_mul_div, hnum, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hcoef hlog0
    have hdiv2_le : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      have : ((n / 2 : ℕ) : ℝ) * 2 ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n 2
      linarith
    have hdiv3_le : (n : ℝ) / 3 ≤ ((n / 2 : ℕ) : ℝ) := by
      have : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * (n / 2))
      linarith
    have hlog_half : Real.log (n : ℝ) - Real.log 3 ≤ Real.log ((n / 2 : ℕ) : ℝ) := by
      rw [← Real.log_div hn_pos.ne' (by norm_num : (3 : ℝ) ≠ 0)]
      exact Real.log_le_log (by positivity) hdiv3_le
    have hfirst : (τ₀ n / 2) * ((n / 2 : ℕ) : ℝ) ≤ (1 - δ / 8) * Real.log (n : ℝ) := by
      have h1 : (τ₀ n / 2) * ((n / 2 : ℕ) : ℝ) ≤ (τ₀ n * (n : ℝ)) / 4 := by
        have := mul_le_mul_of_nonneg_left hdiv2_le (div_nonneg (hτ₀_nn n) zero_le_two)
        linarith
      linarith
    have hlast : 2 + Real.log 3 ≤ (δ / 8) * Real.log (n : ℝ) := by
      change (16 + 8 * Real.log 3) / δ ≤ Real.log (n : ℝ) at hlogn
      have := (div_le_iff₀ hδ0).mp hlogn; linarith
    linarith
  have hb_top : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
    tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ⟨2 * B, fun n hn ↦ by omega⟩
  obtain ⟨o, ho, hbd⟩ := exists_integral_exp_n1n2_indicator_le_one_add
    (μ := fun n ↦ τ₀ n / 2) (ν := fun _ ↦ (0 : ℝ)) (τ := τ₀) (b := fun n ↦ n / 2)
    (Eventually.of_forall fun n ↦ div_nonneg (hτ₀_nn n) zero_le_two)
    (Eventually.of_forall fun _ ↦ le_rfl)
    (Eventually.of_forall hτ₀_nn) hnτ2
    (eventually_ge_atTop 2 |>.mono fun n hn ↦ ⟨by omega, Nat.div_le_self n 2⟩)
    hb_top hb_cond tendsto_const_nhds
  let e₃ : ℕ → ℝ := fun n ↦ Real.exp ((n : ℝ) ^ 2 * (ρ₀ n) ^ 6 / (2 * (1 - (ρ₀ n) ^ 6)))
  have he₃ : Tendsto e₃ atTop (𝓝 1) := tendsto_gaussian_exp_ge_three_one hn2ρ6
  refine ⟨fun n ↦ e₃ n * (1 + o n) - 1, ?_, ?_⟩
  · simpa using (he₃.mul ((tendsto_const_nhds (x := (1 : ℝ))).add ho)).sub_const 1
  · filter_upwards [eventually_ge_atTop 3, hρ1, hbd] with n hn3 hlt1 hbdn
    have hτ_eq : τ₀ n = (ρ₀ n) ^ 2 / (1 - (ρ₀ n) ^ 2) :=
      ite_eq_left_iff.mpr fun h ↦ absurd hlt1 h
    have h1ρ2 : 0 < 1 - (ρ₀ n) ^ 2 := by nlinarith [sq_abs (ρ₀ n), abs_nonneg (ρ₀ n)]
    have h1ρ4 : 0 < 1 - (ρ₀ n) ^ 4 :=
      (show 1 - (ρ₀ n) ^ 4 = (1 - (ρ₀ n) ^ 2) * (1 + (ρ₀ n) ^ 2) by ring) ▸ by positivity
    have hchoose2 : 2 ≤ n.choose 2 := by
      have h2c := two_mul_choose_two n
      have h3 : 3 * 2 ≤ n * (n - 1) := Nat.mul_le_mul hn3 (by omega)
      omega
    have hint_le :
        (∫ σ : Equiv.Perm (Fin n),
          (if nodeOrbitCount σ 1 ≤ n / 2 then
            ∏ O ∈ allEdgeOrbits σ, (1 - (ρ₀ n) ^ (2 * #O))⁻¹
           else 0) ∂Equiv.Perm.uniformMeasure (Fin n)) ≤
        e₃ n * ∫ σ : Equiv.Perm (Fin n),
          (if nodeOrbitCount σ 1 ≤ n / 2 then
            Real.exp ((τ₀ n / 2) * (nodeOrbitCount σ 1 : ℝ) ^ 2 +
              0 * (nodeOrbitCount σ 1 : ℝ) + τ₀ n * (nodeOrbitCount σ 2 : ℝ) +
              (τ₀ n) ^ 2 * (edgeOrbitCount σ 2 : ℝ))
           else 0) ∂Equiv.Perm.uniformMeasure (Fin n) := by
      rw [← integral_const_mul]
      refine integral_mono (Equiv.Perm.integrable_uniformMeasure _)
        (Equiv.Perm.integrable_uniformMeasure _) fun σ ↦ ?_
      split_ifs with hcase
      · have hsplit : Finset.Icc 1 ((Fintype.card (Fin n)).choose 2) =
            insert 1 (insert 2 (Finset.Icc 3 ((Fintype.card (Fin n)).choose 2))) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Fintype.card_fin]; omega
        rw [prod_allEdgeOrbits_eq_prod_Icc σ (fun k ↦ (1 - (ρ₀ n) ^ (2 * k))⁻¹), hsplit,
          Finset.prod_insert (by simp), Finset.prod_insert (by simp),
          show 2 * 1 = 2 by norm_num, show 2 * 2 = 4 by norm_num, mul_comm (e₃ n), ← mul_assoc]
        have h1_bd : ((1 - (ρ₀ n) ^ 2)⁻¹) ^ (edgeOrbitCount σ 1) ≤
            Real.exp (τ₀ n * (edgeOrbitCount σ 1 : ℝ)) := by
          have hle := pow_le_pow_left₀ (inv_nonneg.mpr h1ρ2.le)
            (hτ_eq ▸ inv_one_sub_sq_le_exp_tau hlt1) (edgeOrbitCount σ 1)
          exact hle.trans_eq (by rw [← Real.exp_nat_mul, mul_comm])
        have h2_bd : ((1 - (ρ₀ n) ^ 4)⁻¹) ^ (edgeOrbitCount σ 2) ≤
            Real.exp ((τ₀ n) ^ 2 * (edgeOrbitCount σ 2 : ℝ)) := by
          have hle := pow_le_pow_left₀ (inv_nonneg.mpr h1ρ4.le)
            (hτ_eq ▸ inv_one_sub_fourth_le_exp_tau_sq hlt1) (edgeOrbitCount σ 2)
          exact hle.trans_eq (by rw [← Real.exp_nat_mul, mul_comm])
        have h3_bd : ∏ k ∈ Finset.Icc 3 ((Fintype.card (Fin n)).choose 2),
            ((1 - (ρ₀ n) ^ (2 * k))⁻¹) ^ (edgeOrbitCount σ k) ≤ e₃ n := by
          refine (gaussian_prod_ge_three_le (V := Fin n) hlt1 σ).trans_eq ?_
          simp only [Fintype.card_fin]; rfl
        have h12_prod : ((1 - (ρ₀ n) ^ 2)⁻¹) ^ (edgeOrbitCount σ 1) *
            ((1 - (ρ₀ n) ^ 4)⁻¹) ^ (edgeOrbitCount σ 2) ≤
            Real.exp ((τ₀ n / 2) * (nodeOrbitCount σ 1 : ℝ) ^ 2 + 0 * (nodeOrbitCount σ 1 : ℝ) +
              τ₀ n * (nodeOrbitCount σ 2 : ℝ) + (τ₀ n) ^ 2 * (edgeOrbitCount σ 2 : ℝ)) := by
          refine (mul_le_mul h1_bd h2_bd (pow_nonneg (inv_nonneg.mpr h1ρ4.le) _)
            (Real.exp_pos _).le).trans ?_
          rw [← Real.exp_add, Real.exp_le_exp]
          have hN1 : (edgeOrbitCount σ 1 : ℝ) ≤
              (nodeOrbitCount σ 1 : ℝ) ^ 2 / 2 + (nodeOrbitCount σ 2 : ℝ) := by
            rw [edgeOrbitCount_one, Nat.cast_add]
            linarith [choose_two_le_sq_div_two (nodeOrbitCount σ 1)]
          linarith [mul_le_mul_of_nonneg_left hN1 (hτ₀_nn n)]
        have h3_nn : 0 ≤ ∏ k ∈ Finset.Icc 3 ((Fintype.card (Fin n)).choose 2),
            ((1 - (ρ₀ n) ^ (2 * k))⁻¹) ^ (edgeOrbitCount σ k) := by
          refine Finset.prod_nonneg fun k hk ↦ pow_nonneg (inv_nonneg.mpr ?_) _
          have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
          have hρ2 : (ρ₀ n) ^ 2 < 1 := by nlinarith [sq_abs (ρ₀ n), abs_nonneg (ρ₀ n)]
          have hpow : (ρ₀ n) ^ (2 * k) < 1 :=
            (pow_mul (ρ₀ n) 2 k).symm ▸ pow_lt_one₀ (sq_nonneg _) hρ2 (by omega)
          linarith
        exact mul_le_mul h12_prod h3_bd h3_nn (Real.exp_pos _).le
      · rw [mul_zero]
    have he₃_nn : 0 ≤ e₃ n := (Real.exp_pos _).le
    linarith [mul_le_mul_of_nonneg_left hbdn he₃_nn]

private lemma gaussian_cond_case2_tendsto_zero {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let ρ₀ : ℕ → ℝ := fun n ↦ √((4 - δ) * Real.log (n : ℝ) / (n : ℝ))
    Tendsto (fun n ↦ ∫ σ : Equiv.Perm (Fin n),
      (if n / 2 < nodeOrbitCount σ 1 then
        (∏ O ∈ allEdgeOrbits σ \ fixedPointEdgeOrbits σ, (1 - (ρ₀ n) ^ (2 * #O))⁻¹) *
          ∫ q, (∏ e ∈ subEdges (fixedPointFinset σ),
              gaussianEdgeLR (ρ₀ n) (q.1 e) (q.2 e) ^ 2) *
            (gaussianGoodSubsetEventId (Fin n) (ρ₀ n) gaussianGoodConst
              (fixedPointFinset σ)).indicator (fun _ ↦ (1 : ℝ)) q ∂gaussianNullMeasure (Fin n)
       else 0) ∂Equiv.Perm.uniformMeasure (Fin n)) atTop (𝓝 0) := by
  intro ρ₀
  let τ₀ : ℕ → ℝ := fun n ↦ if |ρ₀ n| < 1 then (ρ₀ n) ^ 2 / (1 - (ρ₀ n) ^ 2) else 0
  let μ₂ : ℕ → ℝ := fun n ↦
    (ρ₀ n) ^ 2 / 4 + (3 / 2 : ℝ) * (ρ₀ n) ^ 4 + 28 * gaussianGoodConst * (ρ₀ n) / √(n : ℝ)
  obtain ⟨hρ₀_nn, hτ₀_nn, hsq_eq, _, hρ2_half, hρ1, hn2ρ6, hnτ2⟩ := rho0_asymptotics hδ0 hδ1
  have hμ₂_nn : ∀ᶠ n in atTop, 0 ≤ μ₂ n := Eventually.of_forall fun n ↦ by
    dsimp [μ₂]; have := hρ₀_nn n
    have : 0 ≤ gaussianGoodConst := by rw [gaussianGoodConst_def]; norm_num
    positivity
  have hρ4_n_zero : Tendsto (fun n : ℕ ↦ (3 / 2 : ℝ) * (ρ₀ n) ^ 4 * (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      (by simpa using tendsto_log_pow_div_id_zero.1.const_mul 24)
    filter_upwards [eventually_ge_atTop 1, hsq_eq] with n hn1 hsq
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hle : (ρ₀ n) ^ 2 ≤ 4 * Real.log (n : ℝ) / (n : ℝ) :=
      hsq ▸ div_le_div_of_nonneg_right (by nlinarith) hn_pos.le
    have h4 : (ρ₀ n) ^ 4 ≤ (4 * Real.log (n : ℝ) / (n : ℝ)) ^ 2 :=
      (show (ρ₀ n) ^ 4 = ((ρ₀ n) ^ 2) ^ 2 by ring) ▸ pow_le_pow_left₀ (sq_nonneg _) hle 2
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by positivity))
      hn_pos.le).trans_eq (by field_simp [hn_pos.ne']; ring)
  have ha_top : Tendsto (fun n : ℕ ↦ n / 2 + 1) atTop atTop :=
    tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ⟨2 * B, fun n hn ↦ by omega⟩
  have hlog_a : Tendsto (fun n : ℕ ↦ Real.log ((n / 2 + 1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ha_top)
  have hlog_n : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let K : ℝ := 16 * 28 * gaussianGoodConst / δ
  have hK_pos : 0 < K := by dsimp [K]; rw [gaussianGoodConst_def]; positivity
  have hb_cond : ∀ᶠ n : ℕ in atTop, μ₂ n * (n : ℝ) + 0 + 2 - Real.log (n : ℝ) ≤ 0 := by
    filter_upwards [eventually_ge_atTop 2, hsq_eq,
      hρ4_n_zero.eventually (ge_mem_nhds zero_lt_one),
      hlog_n.eventually_ge_atTop (max (K ^ 2) (24 / δ))] with n hn2 hsq hρ4n hlogn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hterm1 : (ρ₀ n) ^ 2 / 4 * (n : ℝ) = (1 - δ / 4) * Real.log (n : ℝ) := by
      rw [hsq]; field_simp [hn_pos.ne']
    have hsqrt_bd : ρ₀ n * √(n : ℝ) ≤ 2 * √(Real.log (n : ℝ)) := by
      have hprod : (ρ₀ n * √(n : ℝ)) ^ 2 = (4 - δ) * Real.log (n : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hn_pos.le, hsq]; field_simp [hn_pos.ne']
      have hle : (ρ₀ n * √(n : ℝ)) ^ 2 ≤ (2 * √(Real.log (n : ℝ))) ^ 2 := by
        rw [hprod, mul_pow, Real.sq_sqrt hlog0]; nlinarith
      exact le_of_sq_le_sq hle (by positivity)
    set s := √(Real.log (n : ℝ))
    have hK_le : K ≤ s :=
      (Real.sqrt_sq hK_pos.le) ▸ Real.sqrt_le_sqrt ((le_max_left _ _).trans hlogn)
    have hsqrt_log : 2 * s ≤ (δ / (8 * 28 * gaussianGoodConst)) * Real.log (n : ℝ) := by
      have hden_pos : 0 < 8 * 28 * gaussianGoodConst := by rw [gaussianGoodConst_def]; positivity
      have hs_sq : s ^ 2 = Real.log (n : ℝ) := Real.sq_sqrt hlog0
      have hmul : 2 * (8 * 28 * gaussianGoodConst) * s ≤ δ * s ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right hK_le (Real.sqrt_nonneg (Real.log (n : ℝ)))
        have h2 : K * s = 2 * (8 * 28 * gaussianGoodConst) / δ * s := by dsimp [K]; ring
        rw [h2, div_mul_eq_mul_div, div_le_iff₀ hδ0] at h1
        linarith [show s * s = s ^ 2 from (sq s).symm]
      rw [← hs_sq, div_mul_eq_mul_div, le_div_iff₀ hden_pos]; linarith
    have hterm3 : 28 * gaussianGoodConst * (ρ₀ n) / √(n : ℝ) * (n : ℝ) ≤
        (δ / 8) * Real.log (n : ℝ) := by
      have hs_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have heq : 28 * gaussianGoodConst * (ρ₀ n) / √(n : ℝ) * (n : ℝ) =
          28 * gaussianGoodConst * (ρ₀ n * √(n : ℝ)) := by
        calc 28 * gaussianGoodConst * (ρ₀ n) / √(n : ℝ) * (n : ℝ)
            = 28 * gaussianGoodConst * (ρ₀ n) / √(n : ℝ) * (√(n : ℝ) * √(n : ℝ)) := by
              rw [Real.mul_self_sqrt hn_pos.le]
          _ = 28 * gaussianGoodConst * (ρ₀ n * √(n : ℝ)) := by field_simp [hs_pos.ne']
      rw [heq]
      have hC_nn : 0 ≤ 28 * gaussianGoodConst := by rw [gaussianGoodConst_def]; norm_num
      have h1 := mul_le_mul_of_nonneg_left (hsqrt_bd.trans hsqrt_log) hC_nn
      have hne : gaussianGoodConst ≠ 0 := by rw [gaussianGoodConst_def]; norm_num
      exact h1.trans_eq (by field_simp [hne])
    have hsplit : μ₂ n * (n : ℝ) = (ρ₀ n) ^ 2 / 4 * (n : ℝ) +
        (3 / 2 : ℝ) * (ρ₀ n) ^ 4 * (n : ℝ) +
        28 * gaussianGoodConst * (ρ₀ n) / √(n : ℝ) * (n : ℝ) := by dsimp [μ₂]; ring
    have hlog24 : 24 / δ ≤ Real.log (n : ℝ) := (le_max_right _ _).trans hlogn
    have hδlog : 3 ≤ (δ / 8) * Real.log (n : ℝ) := by
      have := (div_le_iff₀ hδ0).mp hlog24; linarith
    linarith
  have hinner_lim := tendsto_integral_exp_n1n2_indicator_zero
    (μ := μ₂) (ν := fun _ ↦ (0 : ℝ)) (τ := τ₀) (a := fun n ↦ n / 2 + 1) (b := id)
    hμ₂_nn (Eventually.of_forall fun _ ↦ le_rfl) (Eventually.of_forall hτ₀_nn) hnτ2
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ ⟨hn, le_rfl⟩)
    tendsto_id hb_cond ha_top
    (hlog_a.eventually_ge_atTop 3 |>.mono fun _ h ↦ by linarith)
  let e₃ : ℕ → ℝ := fun n ↦ Real.exp ((n : ℝ) ^ 2 * (ρ₀ n) ^ 6 / (2 * (1 - (ρ₀ n) ^ 6)))
  have hprod_lim : Tendsto (fun n ↦ e₃ n * ∫ σ : Equiv.Perm (Fin n),
      (if n / 2 + 1 ≤ nodeOrbitCount σ 1 ∧ nodeOrbitCount σ 1 ≤ n then
        Real.exp (μ₂ n * (nodeOrbitCount σ 1 : ℝ) ^ 2 + 0 * (nodeOrbitCount σ 1 : ℝ) +
          τ₀ n * (nodeOrbitCount σ 2 : ℝ) + (τ₀ n) ^ 2 * (edgeOrbitCount σ 2 : ℝ))
       else 0) ∂Equiv.Perm.uniformMeasure (Fin n)) atTop (𝓝 0) := by
    simpa only [mul_zero, id_eq] using (tendsto_gaussian_exp_ge_three_one hn2ρ6).mul hinner_lim
  refine squeeze_zero' ?_ ?_ hprod_lim
  · filter_upwards [hρ1] with n hlt1
    refine integral_nonneg fun σ ↦ ?_
    split_ifs
    · refine mul_nonneg (Finset.prod_nonneg fun O hO ↦ inv_nonneg.mpr ?_)
        (integral_nonneg fun q ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
      have hO1 : 1 ≤ #O := by
        obtain ⟨e₀, -, rfl⟩ := Finset.mem_image.mp
          (allEdgeOrbits_def σ ▸ (Finset.mem_sdiff.mp hO).1)
        rw [card_edgeOrbit]; exact (graphEdgePerm σ).cycleLength_pos e₀
      have hρ2 : (ρ₀ n) ^ 2 < 1 := by nlinarith [sq_abs (ρ₀ n), abs_nonneg (ρ₀ n)]
      have hpow : (ρ₀ n) ^ (2 * #O) < 1 :=
        (pow_mul (ρ₀ n) 2 #O).symm ▸ pow_lt_one₀ (sq_nonneg _) hρ2 (by omega)
      linarith
    · exact le_rfl
  · filter_upwards [eventually_ge_atTop 1, hρ2_half, hρ1] with n hn1 hhalf hlt1
    have hτ_eq : τ₀ n = (ρ₀ n) ^ 2 / (1 - (ρ₀ n) ^ 2) :=
      ite_eq_left_iff.mpr fun h ↦ absurd hlt1 h
    have h1ρ2 : 0 < 1 - (ρ₀ n) ^ 2 := by nlinarith [sq_abs (ρ₀ n), abs_nonneg (ρ₀ n)]
    have h1ρ4 : 0 < 1 - (ρ₀ n) ^ 4 :=
      (show 1 - (ρ₀ n) ^ 4 = (1 - (ρ₀ n) ^ 2) * (1 + (ρ₀ n) ^ 2) by ring) ▸ by positivity
    rw [← integral_const_mul]
    refine integral_mono (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _) fun σ ↦ ?_
    have hcard_le : nodeOrbitCount σ 1 ≤ n := by
      simpa [Fintype.card_fin] using nodeOrbitCount_one_le_card σ
    by_cases hcase : n / 2 < nodeOrbitCount σ 1
    · have hcond_r : n / 2 + 1 ≤ nodeOrbitCount σ 1 ∧ nodeOrbitCount σ 1 ≤ n :=
        ⟨by omega, hcard_le⟩
      simp only [hcase, ↓reduceIte, hcond_r, and_self, zero_mul, add_zero]
      have hsdiff_eq := prod_allEdgeOrbits_sdiff_fixedPointEdgeOrbits_eq hlt1 σ
      have h1_bd : ((1 - (ρ₀ n) ^ 2)⁻¹) ^ (nodeOrbitCount σ 2) ≤
          Real.exp (τ₀ n * (nodeOrbitCount σ 2 : ℝ)) :=
        (pow_le_pow_left₀ (inv_nonneg.mpr h1ρ2.le)
          (hτ_eq ▸ inv_one_sub_sq_le_exp_tau hlt1) _).trans_eq
          (by rw [← Real.exp_nat_mul, mul_comm])
      have h2_bd : ((1 - (ρ₀ n) ^ 4)⁻¹) ^ (edgeOrbitCount σ 2) ≤
          Real.exp ((τ₀ n) ^ 2 * (edgeOrbitCount σ 2 : ℝ)) :=
        (pow_le_pow_left₀ (inv_nonneg.mpr h1ρ4.le)
          (hτ_eq ▸ inv_one_sub_fourth_le_exp_tau_sq hlt1) _).trans_eq
          (by rw [← Real.exp_nat_mul, mul_comm])
      have h3_bd : ∏ k ∈ Finset.Icc 3 ((Fintype.card (Fin n)).choose 2),
          ((1 - (ρ₀ n) ^ (2 * k))⁻¹) ^ (edgeOrbitCount σ k) ≤ e₃ n := by
        refine (gaussian_prod_ge_three_le (V := Fin n) hlt1 σ).trans_eq ?_
        simp only [Fintype.card_fin]; rfl
      have hfac1 : (∏ O ∈ allEdgeOrbits σ \ fixedPointEdgeOrbits σ, (1 - (ρ₀ n) ^ (2 * #O))⁻¹) ≤
          e₃ n * Real.exp (τ₀ n * (nodeOrbitCount σ 2 : ℝ) +
            (τ₀ n) ^ 2 * (edgeOrbitCount σ 2 : ℝ)) := by
        rw [hsdiff_eq, mul_comm (e₃ n)]
        have h3_nn : 0 ≤ ∏ k ∈ Finset.Icc 3 ((Fintype.card (Fin n)).choose 2),
            ((1 - (ρ₀ n) ^ (2 * k))⁻¹) ^ (edgeOrbitCount σ k) := by
          refine Finset.prod_nonneg fun k hk ↦ pow_nonneg (inv_nonneg.mpr ?_) _
          have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
          have hρ2 : (ρ₀ n) ^ 2 < 1 := by nlinarith [sq_abs (ρ₀ n), abs_nonneg (ρ₀ n)]
          have hpow : (ρ₀ n) ^ (2 * k) < 1 :=
            (pow_mul (ρ₀ n) 2 k).symm ▸ pow_lt_one₀ (sq_nonneg _) hρ2 (by omega)
          linarith
        refine mul_le_mul ?_ h3_bd h3_nn (Real.exp_pos _).le
        exact (mul_le_mul h1_bd h2_bd (pow_nonneg (inv_nonneg.mpr h1ρ4.le) _)
          (Real.exp_pos _).le).trans_eq (Real.exp_add _ _).symm
      have hC_nn : 0 ≤ gaussianGoodConst := by rw [gaussianGoodConst_def]; norm_num
      have hF_gt : Fintype.card (Fin n) / 2 < #(fixedPointFinset σ) := by
        rw [Fintype.card_fin, card_fixedPointFinset]; exact hcase
      have hfac2 := gaussian_truncated_fixedPoint_integral_le_exp_sq
        (V := Fin n) (by simpa using hn1) (hρ₀_nn n) hhalf hC_nn hF_gt
      rw [Fintype.card_fin, card_fixedPointFinset] at hfac2
      have hfac2_nn : 0 ≤ ∫ q, (∏ e ∈ subEdges (fixedPointFinset σ),
            gaussianEdgeLR (ρ₀ n) (q.1 e) (q.2 e) ^ 2) *
          (gaussianGoodSubsetEventId (Fin n) (ρ₀ n) gaussianGoodConst
            (fixedPointFinset σ)).indicator (fun _ ↦ (1 : ℝ)) q ∂gaussianNullMeasure (Fin n) :=
        integral_nonneg fun _ ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      refine (mul_le_mul hfac1 hfac2 hfac2_nn (by positivity)).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [μ₂]; ring
    · simp [hcase]

private lemma gaussian_rho0_probTvDist_tendsto_zero {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let ρ₀ : ℕ → ℝ := fun n ↦ √((4 - δ) * Real.log (n : ℝ) / (n : ℝ))
    Tendsto
      (fun n ↦ probTvDist (gaussianPlantedMeasure (Fin n) (ρ₀ n)) (gaussianNullMeasure (Fin n)))
      atTop (𝓝 0) := by
  intro ρ₀
  obtain ⟨_, _, _, _, _, hρ1, _, _⟩ := rho0_asymptotics hδ0 hδ1
  let P_joint : ∀ n, Measure (((OffDiagSym2 (Fin n) → ℝ) × (OffDiagSym2 (Fin n) → ℝ)) ×
      Equiv.Perm (Fin n)) :=
    fun n ↦ gaussianPlantedJointMeasure (Fin n) (ρ₀ n)
  let Q : ∀ n, Measure ((OffDiagSym2 (Fin n) → ℝ) × (OffDiagSym2 (Fin n) → ℝ)) :=
    fun n ↦ gaussianNullMeasure (Fin n)
  let E : ∀ n, Set (((OffDiagSym2 (Fin n) → ℝ) × (OffDiagSym2 (Fin n) → ℝ)) ×
      Equiv.Perm (Fin n)) :=
    fun n ↦ gaussianGoodEvent (Fin n) (ρ₀ n) gaussianGoodConst
  have hE_meas : ∀ n, MeasurableSet (E n) :=
    fun n ↦ measurableSet_gaussianGoodEvent (Fin n) (ρ₀ n) gaussianGoodConst
  have hE_lim : Tendsto (fun n ↦ (P_joint n).real (E n)) atTop (𝓝 1) :=
    tendsto_gaussianPlantedJointMeasure_real_gaussianGoodEvent_one
      (hρ1.mono fun _ h ↦ h.le)
  have hcond_data : ∀ᶠ n in atTop,
      ((P_joint n)[|E n]).map Prod.fst ≪ Q n ∧
      Integrable (fun q ↦ ((((P_joint n)[|E n]).map Prod.fst).rnDeriv (Q n) q).toReal ^ 2)
        (Q n) ∧
      ∫ q, ((((P_joint n)[|E n]).map Prod.fst).rnDeriv (Q n) q).toReal ^ 2 ∂(Q n) ≤
        ((P_joint n).real (E n))⁻¹ ^ 2 *
          ((∫ σ : Equiv.Perm (Fin n),
              (if nodeOrbitCount σ 1 ≤ n / 2 then
                ∏ O ∈ allEdgeOrbits σ, (1 - (ρ₀ n) ^ (2 * #O))⁻¹
               else 0) ∂Equiv.Perm.uniformMeasure (Fin n)) +
           (∫ σ : Equiv.Perm (Fin n),
              (if n / 2 < nodeOrbitCount σ 1 then
                (∏ O ∈ allEdgeOrbits σ \ fixedPointEdgeOrbits σ, (1 - (ρ₀ n) ^ (2 * #O))⁻¹) *
                  ∫ q, (∏ e ∈ subEdges (fixedPointFinset σ),
                      gaussianEdgeLR (ρ₀ n) (q.1 e) (q.2 e) ^ 2) *
                    (gaussianGoodSubsetEventId (Fin n) (ρ₀ n) gaussianGoodConst
                      (fixedPointFinset σ)).indicator (fun _ ↦ (1 : ℝ)) q ∂Q n
               else 0) ∂Equiv.Perm.uniformMeasure (Fin n))) := by
    filter_upwards [hρ1, hE_lim.eventually (Ioi_mem_nhds zero_lt_one)] with n hlt1 hpos
    have hE0 : P_joint n (E n) ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hpos
    obtain ⟨hac, hint, hsm⟩ := gaussianCondSecondMoment_le (V := Fin n) hlt1 gaussianGoodConst hE0
    refine ⟨hac, hint, hsm.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))⟩
    rw [← integral_add (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _)]
    refine integral_mono (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _) fun σ ↦ ?_
    rw [Fintype.card_fin]
    by_cases hcase : nodeOrbitCount σ 1 ≤ n / 2
    · simp only [hcase, ↓reduceIte, not_lt.mpr hcase, add_zero]; exact le_rfl
    · have hgt : n / 2 < nodeOrbitCount σ 1 := Nat.lt_of_not_le hcase
      simp only [hcase, ↓reduceIte, hgt, zero_add]; exact le_rfl
  have hP'_ac : ∀ᶠ n in atTop, ((P_joint n)[|E n]).map Prod.fst ≪ Q n :=
    hcond_data.mono fun _ h ↦ h.1
  have hP'_L2 : ∀ᶠ n in atTop,
      Integrable (fun q ↦ ((((P_joint n)[|E n]).map Prod.fst).rnDeriv (Q n) q).toReal ^ 2)
        (Q n) :=
    hcond_data.mono fun _ h ↦ h.2.1
  obtain ⟨o₁, ho₁, hbd₁⟩ := gaussian_cond_case1_bound hδ0 hδ1
  have hbd₂ := gaussian_cond_case2_tendsto_zero hδ0 hδ1
  have hP'_lb : ∀ᶠ n in atTop, 1 ≤
      ∫ q, ((((P_joint n)[|E n]).map Prod.fst).rnDeriv (Q n) q).toReal ^ 2 ∂(Q n) := by
    filter_upwards [hE_lim.eventually (Ioi_mem_nhds zero_lt_one), hP'_ac, hP'_L2] with
      n hpos hac hL2
    have hE0 : P_joint n (E n) ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hpos
    have _ : IsProbabilityMeasure ((P_joint n)[|E n]) := cond_isProbabilityMeasure hE0
    have _ : IsProbabilityMeasure (((P_joint n)[|E n]).map Prod.fst) :=
      (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
    exact one_le_integral_rnDeriv_sq _ _ hac hL2
  have hinv_lim : Tendsto (fun n ↦ ((P_joint n).real (E n))⁻¹ ^ 2) atTop (𝓝 1) := by
    simpa using (hE_lim.inv₀ one_ne_zero).pow 2
  have hrhs_lim : Tendsto (fun n ↦ ((P_joint n).real (E n))⁻¹ ^ 2 * ((1 + o₁ n) +
      ∫ σ : Equiv.Perm (Fin n),
        (if n / 2 < nodeOrbitCount σ 1 then
          (∏ O ∈ allEdgeOrbits σ \ fixedPointEdgeOrbits σ, (1 - (ρ₀ n) ^ (2 * #O))⁻¹) *
            ∫ q, (∏ e ∈ subEdges (fixedPointFinset σ),
                gaussianEdgeLR (ρ₀ n) (q.1 e) (q.2 e) ^ 2) *
              (gaussianGoodSubsetEventId (Fin n) (ρ₀ n) gaussianGoodConst
                (fixedPointFinset σ)).indicator (fun _ ↦ (1 : ℝ)) q ∂Q n
         else 0) ∂Equiv.Perm.uniformMeasure (Fin n))) atTop (𝓝 1) := by
    simpa only [add_zero, mul_one] using
      hinv_lim.mul (((tendsto_const_nhds (x := (1 : ℝ))).add ho₁).add hbd₂)
  have hP'_ub : ∀ᶠ n in atTop,
      ∫ q, ((((P_joint n)[|E n]).map Prod.fst).rnDeriv (Q n) q).toReal ^ 2 ∂(Q n) ≤
      ((P_joint n).real (E n))⁻¹ ^ 2 * ((1 + o₁ n) +
        ∫ σ : Equiv.Perm (Fin n),
          (if n / 2 < nodeOrbitCount σ 1 then
            (∏ O ∈ allEdgeOrbits σ \ fixedPointEdgeOrbits σ, (1 - (ρ₀ n) ^ (2 * #O))⁻¹) *
              ∫ q, (∏ e ∈ subEdges (fixedPointFinset σ),
                  gaussianEdgeLR (ρ₀ n) (q.1 e) (q.2 e) ^ 2) *
                (gaussianGoodSubsetEventId (Fin n) (ρ₀ n) gaussianGoodConst
                  (fixedPointFinset σ)).indicator (fun _ ↦ (1 : ℝ)) q ∂Q n
           else 0) ∂Equiv.Perm.uniformMeasure (Fin n)) := by
    filter_upwards [hcond_data, hbd₁] with n ⟨_, _, hsm⟩ h1
    exact hsm.trans (mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) (sq_nonneg _))
  have hP'_lim := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_lim
    hP'_lb hP'_ub
  have htv := conditional_secondMoment_weak_impossibility P_joint Q E hE_meas hE_lim
    hP'_ac hP'_L2 hP'_lim
  simpa only [P_joint, Q, ← gaussianPlantedMeasure_eq_map_fst] using htv

end ConditionedImpossibility

/-! ### Main Impossibility Theorems (`thm:gw`, `eq:1lowerbound`) -/

/-- **Theorem 1 converse**:
for any constant `ε > 0`, if `ρ n ^ 2 ≤ (4 - ε) * log n / n` eventually, then
`probTvDist (gaussianPlantedMeasure (Fin n) (ρ n)) (gaussianNullMeasure (Fin n)) → 0`. -/
theorem gaussian_probTvDist_tendsto_zero {ε : ℝ} (hε : 0 < ε) {ρ : ℕ → ℝ}
    (hρ : ∀ᶠ n : ℕ in atTop, (ρ n) ^ 2 ≤ (4 - ε) * Real.log (n : ℝ) / (n : ℝ)) :
    Tendsto
      (fun n ↦ probTvDist (gaussianPlantedMeasure (Fin n) (ρ n)) (gaussianNullMeasure (Fin n)))
      atTop (𝓝 0) := by
  set δ := min ε 1
  have hδ0 : 0 < δ := lt_min hε zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδ_le : δ ≤ ε := min_le_left _ _
  let ρ₀ : ℕ → ℝ := fun n ↦ √((4 - δ) * Real.log (n : ℝ) / (n : ℝ))
  obtain ⟨hρ₀_nn, _, hsq_eq, _, _, hρ1, _, _⟩ := rho0_asymptotics hδ0 hδ1
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ probTvDist_nonneg _ _) ?_
    (gaussian_rho0_probTvDist_tendsto_zero hδ0 hδ1)
  filter_upwards [eventually_ge_atTop 1, hρ, hsq_eq, hρ1] with n hn1 hρn hsq hlt1
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hle_sq : (ρ n) ^ 2 ≤ (ρ₀ n) ^ 2 := hsq ▸ hρn.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hlog0) (by positivity))
  have habs_le : |ρ n| ≤ |ρ₀ n| := by
    rw [abs_of_nonneg (hρ₀_nn n)]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hle_sq (hρ₀_nn n))
  exact probTvDist_gaussianPlanted_mono (Fin n) habs_le hlt1.le

/-- **Unlabeled Gaussian Wigner TV vanishing**:
for any `ε > 0`, if `ρ n ^ 2 ≤ (4 - ε) * log n / n` eventually, then
`probTvDist (gaussianUnlabeledPlantedMeasure (Fin n) (ρ n))`
`(gaussianUnlabeledNullMeasure (Fin n)) → 0`. -/
theorem gaussian_unlabeled_probTvDist_tendsto_zero {ε : ℝ} (hε : 0 < ε) {ρ : ℕ → ℝ}
    (hρ : ∀ᶠ n : ℕ in atTop, (ρ n) ^ 2 ≤ (4 - ε) * Real.log (n : ℝ) / (n : ℝ)) :
    Tendsto (fun n ↦ probTvDist (gaussianUnlabeledPlantedMeasure (Fin n) (ρ n))
        (gaussianUnlabeledNullMeasure (Fin n))) atTop (𝓝 0) := by
  simpa only [probTvDist_gaussianUnlabeled_eq] using gaussian_probTvDist_tendsto_zero hε hρ

/-- **Impossibility of weak detection for Gaussian Wigner**: if `ρ n ^ 2 ≤ (4 - ε) * log n / n`
eventually for some `ε > 0`,
no sequence of measurable tests achieves weak detection between `gaussianPlantedMeasure` and
`gaussianNullMeasure`. -/
theorem gaussian_weak_impossibility {ε : ℝ} (hε : 0 < ε) {ρ : ℕ → ℝ}
    (hρ : ∀ᶠ n : ℕ in atTop, (ρ n) ^ 2 ≤ (4 - ε) * Real.log (n : ℝ) / (n : ℝ)) :
    ¬ ∃ (T : ∀ n, ((OffDiagSym2 (Fin n) → ℝ) × (OffDiagSym2 (Fin n) → ℝ)) → ℝ) (τ : ℕ → ℝ),
      (∀ n, Measurable (T n)) ∧
      AchievesWeakDetection (fun n ↦ gaussianPlantedMeasure (Fin n) (ρ n))
        (fun n ↦ gaussianNullMeasure (Fin n)) T τ :=
  not_achievesWeakDetection_of_probTvDist_tendsto_zero _ _
    (gaussian_probTvDist_tendsto_zero hε hρ)

/-- **Unlabeled Gaussian Wigner weak-detection impossibility**: no sequence of measurable
unlabeled tests achieves weak detection when
`ρ n ^ 2 ≤ (4 - ε) * log n / n` eventually for some `ε > 0`. -/
theorem gaussian_unlabeled_weak_impossibility {ε : ℝ} (hε : 0 < ε) {ρ : ℕ → ℝ}
    (hρ : ∀ᶠ n : ℕ in atTop, (ρ n) ^ 2 ≤ (4 - ε) * Real.log (n : ℝ) / (n : ℝ)) :
    ¬ ∃ (T : ∀ n, (UnlabeledGraph (Fin n) ℝ × UnlabeledGraph (Fin n) ℝ) → ℝ) (τ : ℕ → ℝ),
      (∀ n, Measurable (T n)) ∧
      AchievesWeakDetection (fun n ↦ gaussianUnlabeledPlantedMeasure (Fin n) (ρ n))
        (fun n ↦ gaussianUnlabeledNullMeasure (Fin n)) T τ :=
  not_achievesWeakDetection_of_probTvDist_tendsto_zero _ _
    (gaussian_unlabeled_probTvDist_tendsto_zero hε hρ)

end Papers.arxiv_2008_10097
