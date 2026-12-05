module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Gallo, G. Iacobelli, G. Ost, D.Y.
   Takahashi, "Self-Switching Markov Chains: Emerging dominance phenomena", arXiv:2010.13279,
   https://arxiv.org/abs/2010.13279, DOI: https://doi.org/10.1016/j.spa.2021.10.001. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2010_13279.LaplaceDominance
public import Papers.arxiv_2010_13279.FlatPotentialHitting
public import TauCeti.Probability.MarkovChain.Simulation
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.MarkovChain.RandomWalk
import TauCeti.Probability.StrongLaw

/-!
# Flat-Potential SSERW Dominance, Optimality (`Remark 4`), and Hitting-Time Cut-Off

This module formalizes all asymptotic dominance, non-dominance, optimality (`Remark 4`), and
hitting-time cut-off results for the **flat-potential SSERW** (Section 3.3, `\label{sec:gr}`) of
Gallo, Iacobelli, Ost, and Takahashi, *Self-Switching Markov Chains: emerging dominance phenomena*
(`arXiv:2010.13279v2`, SPA 2022), together with the reusable Bernoulli-coupling hitting-time cut-off
infrastructure used in both Section 3.3 and Section 3.4, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2010_13279.flatMean`, `Papers.arxiv_2010_13279.flatLimitDensity`,
  `Papers.arxiv_2010_13279.flatLimitDensityENNReal`,
  `Papers.arxiv_2010_13279.monotone_flatMean_div`,
  `Papers.arxiv_2010_13279.tendsto_flatMean_div`
* `Papers.arxiv_2010_13279.flatPotential_emergingDominance_of_finite_support`,
  `Papers.arxiv_2010_13279.flatPotential_tendsto_occupationMeasure_of_integrable`,
  `Papers.arxiv_2010_13279.flatPotential_tendsto_occupationProbMeasure_of_integrable`,
  `Papers.arxiv_2010_13279.flatPotential_not_isEmergingDominance_of_integrable`,
  `Papers.arxiv_2010_13279.flatPotential_emergingDominance_of_lintegral_top`
* `Papers.arxiv_2010_13279.flatPotential_remark4_ratio_tendsto`,
  `Papers.arxiv_2010_13279.flatPotential_remark4_not_isEmergingDominance`
* `Papers.arxiv_2010_13279.biasedWalkZKernel`,
  `Papers.arxiv_2010_13279.hasHittingCutoffSeq_of_bernoulliCoupling`,
  `Papers.arxiv_2010_13279.tendsto_hittingAfter_div_of_unit_drift`,
  `Papers.arxiv_2010_13279.flatPotential_ae_hittingAfter_div_tendsto_one`,
  `Papers.arxiv_2010_13279.flatPotential_hasCutoffState`

## Source correspondence

* Section 3.3 (`\label{sec:gr}`, `\label{def:limit_density_GR}`, `\label{rem:opt}`,
  `\label{thm:metastability_GR}`) and Section 5.3 (lines 2186–2190) in `SSCM_Revised_version.tex`
  (`arXiv:2010.13279v2`).
-/

public section

namespace Papers.arxiv_2010_13279

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology unitInterval

/-! ### Section 3.3: Flat-Potential SSERW Dominance, Non-Dominance, and Remark 4 -/

section FlatPotentialDominance

/-- Mean switching time `m_N(θ)` of the flat-potential SSERW at scale `N` (`0` at `N = 0`). -/
noncomputable def flatMean (N : ℕ) (θ : unitInterval) : ℝ :=
  if hN : 1 ≤ N then
    meanSwitchingTime (flatPotentialKernel hN) (sserwOrigin N) (sserwBoundary N) θ
  else 0

theorem flatMean_def (N : ℕ) (θ : unitInterval) :
    flatMean N θ = if hN : 1 ≤ N then
      meanSwitchingTime (flatPotentialKernel hN) (sserwOrigin N) (sserwBoundary N) θ
    else 0 := by rfl

@[simp, grind =]
theorem flatMean_zero (θ : unitInterval) : flatMean 0 θ = 0 := by simp [flatMean_def]

@[simp, grind =]
theorem flatMean_of_one_le {N : ℕ} (hN : 1 ≤ N) (θ : unitInterval) :
    flatMean N θ =
      meanSwitchingTime (flatPotentialKernel hN) (sserwOrigin N) (sserwBoundary N) θ := by
  simp [flatMean_def, hN]

/-- Real-valued limiting rescaled density `m̄(θ) = |1 - 2θ|⁻¹` for `θ ≠ 1 / 2` (`0` at `1 / 2`,
`\label{def:limit_density_GR}`). -/
noncomputable def flatLimitDensity (θ : unitInterval) : ℝ :=
  if (θ : ℝ) = 1 / 2 then 0 else (|1 - 2 * (θ : ℝ)|)⁻¹

theorem flatLimitDensity_def (θ : unitInterval) :
    flatLimitDensity θ = if (θ : ℝ) = 1 / 2 then 0 else (|1 - 2 * (θ : ℝ)|)⁻¹ := by rfl

@[simp, grind =]
theorem flatLimitDensity_of_eq_half {θ : unitInterval} (hθ : (θ : ℝ) = 1 / 2) :
    flatLimitDensity θ = 0 := ite_eq_left_iff.mpr fun h ↦ absurd hθ h

@[grind =]
theorem flatLimitDensity_of_ne_half {θ : unitInterval} (hθ : (θ : ℝ) ≠ 1 / 2) :
    flatLimitDensity θ = (|1 - 2 * (θ : ℝ)|)⁻¹ := ite_eq_right_iff.mpr fun h ↦ absurd h hθ

/-- Extended-nonnegative limiting rescaled density `m̄(θ) ∈ ℝ≥0∞` (`⊤` at `θ = 1 / 2` and
`ENNReal.ofReal (|1 - 2θ|⁻¹)` for `θ ≠ 1 / 2`, `\label{def:limit_density_GR}`). -/
noncomputable def flatLimitDensityENNReal (θ : unitInterval) : ℝ≥0∞ :=
  if (θ : ℝ) = 1 / 2 then ⊤ else ENNReal.ofReal ((|1 - 2 * (θ : ℝ)|)⁻¹)

theorem flatLimitDensityENNReal_def (θ : unitInterval) :
    flatLimitDensityENNReal θ =
      if (θ : ℝ) = 1 / 2 then ⊤ else ENNReal.ofReal ((|1 - 2 * (θ : ℝ)|)⁻¹) := by rfl

@[simp, grind =]
theorem flatLimitDensityENNReal_of_eq_half {θ : unitInterval} (hθ : (θ : ℝ) = 1 / 2) :
    flatLimitDensityENNReal θ = ⊤ := ite_eq_left_iff.mpr fun h ↦ absurd hθ h

@[grind =]
theorem flatLimitDensityENNReal_of_ne_half {θ : unitInterval} (hθ : (θ : ℝ) ≠ 1 / 2) :
    flatLimitDensityENNReal θ = ENNReal.ofReal ((|1 - 2 * (θ : ℝ)|)⁻¹) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hθ

private lemma pow_diff_div_pow_add_le_mul {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a)
    (hab : a + b = 1) (N : ℕ) :
    (a ^ N - b ^ N) / (a ^ N + b ^ N) ≤ (N : ℝ) * (a - b) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have ha_pos : 0 < a := by linarith
    have hsum_pos : ∀ k : ℕ, 0 < a ^ k + b ^ k := fun k ↦ by
      linarith [pow_pos ha_pos k, pow_nonneg hb0 k]
    have hstep : (a ^ (N + 1) - b ^ (N + 1)) / (a ^ (N + 1) + b ^ (N + 1)) -
        (a ^ N - b ^ N) / (a ^ N + b ^ N) =
        2 * a ^ N * b ^ N * (a - b) / ((a ^ (N + 1) + b ^ (N + 1)) * (a ^ N + b ^ N)) := by
      rw [div_sub_div _ _ (hsum_pos (N + 1)).ne' (hsum_pos N).ne',
        mul_comm (a ^ (N + 1) + b ^ (N + 1)) (a ^ N - b ^ N)]
      congr 1; conv_lhs => rw [pow_succ, pow_succ]
      ring
    have hprod_le : 2 * a ^ N * b ^ N ≤ (a ^ (N + 1) + b ^ (N + 1)) * (a ^ N + b ^ N) := by
      have hexp : (a ^ (N + 1) + b ^ (N + 1)) * (a ^ N + b ^ N) - 2 * a ^ N * b ^ N * (a + b) =
          a * (a ^ N - b ^ N) ^ 2 + (a - b) * b ^ N * (a ^ N - b ^ N) := by
        conv_lhs => rw [pow_succ, pow_succ]
        ring
      rw [hab, mul_one] at hexp
      linarith [mul_nonneg ha_pos.le (sq_nonneg (a ^ N - b ^ N)),
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hba) (pow_nonneg hb0 N))
          (sub_nonneg.mpr (pow_le_pow_left₀ hb0 hba N))]
    have hdiff_le :
        2 * a ^ N * b ^ N * (a - b) / ((a ^ (N + 1) + b ^ (N + 1)) * (a ^ N + b ^ N)) ≤ a - b := by
      rw [div_le_iff₀ (mul_pos (hsum_pos (N + 1)) (hsum_pos N))]
      linarith [mul_le_mul_of_nonneg_right hprod_le (sub_nonneg.mpr hba)]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; linarith [hstep]

private lemma flatMean_div_nat_of_ne_half {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval}
    (hθ : (θ : ℝ) ≠ 1 / 2) :
    flatMean N θ / (N : ℝ) = (|1 - 2 * (θ : ℝ)|)⁻¹ *
      (|(θ : ℝ) ^ N - (1 - (θ : ℝ)) ^ N| / ((θ : ℝ) ^ N + (1 - (θ : ℝ)) ^ N)) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [flatMean_of_one_le hN, flatPotential_meanSwitchingTime_eq hN θ,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hθ)]
  set p : ℝ := (θ : ℝ); set q : ℝ := 1 - p
  have hp_nn : 0 ≤ p := θ.2.1; have hq_nn : 0 ≤ q := sub_nonneg.mpr θ.2.2
  have hsum_pos : 0 < p ^ N + q ^ N := by
    by_cases hp0 : p = 0
    · rw [show q = 1 by dsimp [q]; rw [hp0]; ring, one_pow]; linarith [pow_nonneg hp_nn N]
    · linarith [pow_pos (lt_of_le_of_ne hp_nn (Ne.symm hp0)) N, pow_nonneg hq_nn N]
  rcases lt_or_gt_of_ne hθ with hlt | hgt
  · have h1 : 0 < 1 - 2 * p := by linarith
    have hpq : p ≤ q := by dsimp [q]; linarith
    rw [abs_of_pos h1, abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hp_nn hpq N))]
    field_simp [hN_ne, h1.ne', (show 2 * p - 1 ≠ 0 by linarith), hsum_pos.ne']; ring
  · have h1 : 0 < 2 * p - 1 := by linarith
    rw [abs_of_neg (by linarith), neg_sub,
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hq_nn (by dsimp [q]; linarith) N))]
    field_simp [hN_ne, h1.ne', hsum_pos.ne']

private lemma flatMean_nonneg (N : ℕ) (θ : unitInterval) : 0 ≤ flatMean N θ := by
  by_cases hN : 1 ≤ N
  · rw [flatMean_of_one_le hN, meanSwitchingTime_apply]; exact ENNReal.toReal_nonneg
  · simp [show N = 0 by omega]

private lemma one_le_flatMean {N : ℕ} (hN : 1 ≤ N) (θ : unitInterval) :
    1 ≤ flatMean N θ := by
  rw [flatMean_of_one_le hN, meanSwitchingTime_apply, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono (flatPotential_meanSetHittingTime_ne_top hN θ (sserwOrigin N))
    (((envKernel (flatPotentialKernel hN) θ).meanSetHittingTime_eq_one_add_lintegral
      MeasurableSet.of_discrete (notMem_sserwOrigin_sserwBoundary hN)).symm ▸ le_self_add)

private lemma flatMean_le_sq (N : ℕ) (θ : unitInterval) : flatMean N θ ≤ (N : ℝ) ^ 2 := by
  by_cases hN : 1 ≤ N
  · by_cases hθ : (θ : ℝ) = 1 / 2
    · rw [flatMean_of_one_le hN, flatPotential_meanSwitchingTime_eq hN θ,
        ite_eq_left_iff.mpr (fun h ↦ absurd hθ h)]
    · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiv_le : flatMean N θ / (N : ℝ) ≤ (N : ℝ) := by
        rw [flatMean_div_nat_of_ne_half hN hθ]
        rcases lt_or_gt_of_ne hθ with hlt | hgt
        · have h1 : 0 < 1 - 2 * (θ : ℝ) := by linarith
          have hpq : (θ : ℝ) ≤ 1 - (θ : ℝ) := by linarith
          rw [abs_of_pos h1, abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ θ.2.1 hpq N)),
            neg_sub, add_comm]
          have hbnd := pow_diff_div_pow_add_le_mul θ.2.1 hpq (by ring) N
          rw [show 1 - (θ : ℝ) - (θ : ℝ) = 1 - 2 * (θ : ℝ) by ring] at hbnd
          exact (mul_le_mul_of_nonneg_left hbnd (inv_nonneg.mpr h1.le)).trans_eq
            (by field_simp [h1.ne'])
        · have h1 : 0 < 2 * (θ : ℝ) - 1 := by linarith
          have hqp : 1 - (θ : ℝ) ≤ (θ : ℝ) := by linarith
          rw [abs_of_neg (by linarith), neg_sub,
            abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (sub_nonneg.mpr θ.2.2) hqp N))]
          have hbnd := pow_diff_div_pow_add_le_mul (sub_nonneg.mpr θ.2.2) hqp (by ring) N
          rw [show (θ : ℝ) - (1 - (θ : ℝ)) = 2 * (θ : ℝ) - 1 by ring] at hbnd
          exact (mul_le_mul_of_nonneg_left hbnd (inv_nonneg.mpr h1.le)).trans_eq
            (by field_simp [h1.ne'])
      linarith [(div_le_iff₀ hN_pos).mp hdiv_le, show (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 by ring]
  · simp [show N = 0 by omega]

private lemma measurable_flatMean (N : ℕ) : Measurable (flatMean N) := by
  by_cases hN : 1 ≤ N
  · rw [show flatMean N = fun θ : unitInterval ↦ if (θ : ℝ) = 1 / 2 then (N : ℝ) ^ 2
        else (N : ℝ) * ((θ : ℝ) ^ N - (1 - (θ : ℝ)) ^ N) /
          ((2 * (θ : ℝ) - 1) * ((θ : ℝ) ^ N + (1 - (θ : ℝ)) ^ N)) by
      ext θ; rw [flatMean_of_one_le hN, flatPotential_meanSwitchingTime_eq hN θ]]
    exact Measurable.ite
      ((measurableSet_singleton (1 / 2 : ℝ)).preimage continuous_subtype_val.measurable)
      measurable_const (by fun_prop)
  · rw [show flatMean N = fun _ ↦ 0 by ext θ; simp [show N = 0 by omega]]; exact measurable_const

private lemma integrable_flatMean (μ : Measure unitInterval) [IsProbabilityMeasure μ] (N : ℕ) :
    Integrable (flatMean N) μ :=
  Integrable.of_bound (measurable_flatMean N).aestronglyMeasurable ((N : ℝ) ^ 2)
    (Eventually.of_forall fun θ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (flatMean_nonneg N θ)]; exact flatMean_le_sq N θ)

/-- Pointwise monotonicity of the rescaled mean switching time `N⁻¹ m_N(θ)` in `ℝ≥0∞` for the
flat-potential SSERW across all `θ ∈ [0, 1]` (`\label{def:limit_density_GR}`, lines 691–696). -/
theorem monotone_flatMean_div (θ : unitInterval) :
    Monotone (fun N : ℕ ↦ ENNReal.ofReal (flatMean N θ / (N : ℝ))) := by
  refine monotone_nat_of_le_succ fun N ↦ ENNReal.ofReal_le_ofReal ?_
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
    have hN1' : 1 ≤ N + 1 := by omega
    by_cases hθ : (θ : ℝ) = 1 / 2
    · rw [flatMean_of_one_le hN1, flatPotential_meanSwitchingTime_eq hN1 θ,
        ite_eq_left_iff.mpr (fun h ↦ absurd hθ h),
        flatMean_of_one_le hN1', flatPotential_meanSwitchingTime_eq hN1' θ,
        ite_eq_left_iff.mpr (fun h ↦ absurd hθ h),
        sq, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hN0),
        sq, mul_div_cancel_right₀ _ (by positivity)]
      exact_mod_cast Nat.le_succ N
    · rw [flatMean_div_nat_of_ne_half hN1 hθ, flatMean_div_nat_of_ne_half hN1' hθ]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg _))
      have hstep_le : ∀ {a b : ℝ}, 0 ≤ b → b ≤ a →
          (a ^ N - b ^ N) / (a ^ N + b ^ N) ≤
            (a ^ (N + 1) - b ^ (N + 1)) / (a ^ (N + 1) + b ^ (N + 1)) := fun {a b} hb0 hba ↦ by
        by_cases ha0 : a = 0
        · subst ha0; rw [le_antisymm hba hb0]; simp [zero_pow hN0]
        · have ha_pos : 0 < a := lt_of_le_of_ne (hb0.trans hba) (Ne.symm ha0)
          rw [div_le_div_iff₀ (by linarith [pow_pos ha_pos N, pow_nonneg hb0 N])
            (by linarith [pow_pos ha_pos (N + 1), pow_nonneg hb0 (N + 1)])]
          have hdiff : (a ^ (N + 1) - b ^ (N + 1)) * (a ^ N + b ^ N) -
              (a ^ N - b ^ N) * (a ^ (N + 1) + b ^ (N + 1)) = 2 * a ^ N * b ^ N * (a - b) := by
            rw [pow_succ, pow_succ]; ring
          linarith [mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (pow_nonneg ha_pos.le N))
            (pow_nonneg hb0 N)) (sub_nonneg.mpr hba)]
      rcases lt_or_gt_of_ne hθ with hlt | hgt
      · have hpq : (θ : ℝ) ≤ 1 - (θ : ℝ) := by linarith
        rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ θ.2.1 hpq N)),
          abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ θ.2.1 hpq (N + 1))),
          neg_sub, neg_sub, add_comm ((θ : ℝ) ^ N), add_comm ((θ : ℝ) ^ (N + 1))]
        exact hstep_le θ.2.1 hpq
      · have hqp : 1 - (θ : ℝ) ≤ (θ : ℝ) := by linarith
        rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (sub_nonneg.mpr θ.2.2) hqp N)),
          abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (sub_nonneg.mpr θ.2.2) hqp (N + 1)))]
        exact hstep_le (sub_nonneg.mpr θ.2.2) hqp

private lemma tendsto_flatMean_div_real_of_ne_half {θ : unitInterval} (hθ : (θ : ℝ) ≠ 1 / 2) :
    Tendsto (fun N : ℕ ↦ flatMean N θ / (N : ℝ)) atTop (𝓝 (flatLimitDensity θ)) := by
  rw [flatLimitDensity_of_ne_half hθ]
  have hpow_ratio : ∀ {a b : ℝ}, 0 ≤ b → b < a →
      Tendsto (fun N : ℕ ↦ (a ^ N - b ^ N) / (a ^ N + b ^ N)) atTop (𝓝 1) :=
    fun {a b} hb0 hba ↦ by
      have ha_pos : 0 < a := lt_of_le_of_lt hb0 hba
      have hr_lim := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb0 ha_pos.le)
        ((div_lt_one ha_pos).mpr hba)
      have hnum : Tendsto (fun N : ℕ ↦ 1 - (b / a) ^ N) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hr_lim
      have hden : Tendsto (fun N : ℕ ↦ 1 + (b / a) ^ N) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hr_lim
      have hdiv : Tendsto (fun N : ℕ ↦ (1 - (b / a) ^ N) / (1 + (b / a) ^ N)) atTop (𝓝 1) := by
        convert hnum.div hden one_ne_zero using 2; norm_num
      refine hdiv.congr' ((eventually_ge_atTop 1).mono fun N _ ↦ ?_)
      dsimp only; rw [div_pow]; field_simp [pow_ne_zero N ha_pos.ne']
  have hinner : Tendsto
      (fun N : ℕ ↦ |(θ : ℝ) ^ N - (1 - (θ : ℝ)) ^ N| / ((θ : ℝ) ^ N + (1 - (θ : ℝ)) ^ N))
      atTop (𝓝 1) := by
    rcases lt_or_gt_of_ne hθ with hlt | hgt
    · have hpq : (θ : ℝ) < 1 - (θ : ℝ) := by linarith
      exact (hpow_ratio θ.2.1 hpq).congr fun N ↦ by
        rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ θ.2.1 hpq.le N)), neg_sub, add_comm]
    · have hqp : 1 - (θ : ℝ) < (θ : ℝ) := by linarith
      exact (hpow_ratio (sub_nonneg.mpr θ.2.2) hqp).congr fun N ↦ by
        rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (sub_nonneg.mpr θ.2.2) hqp.le N))]
  exact (by simpa using hinner.const_mul ((|1 - 2 * (θ : ℝ)|)⁻¹) :
    Tendsto (fun N : ℕ ↦ (|1 - 2 * (θ : ℝ)|)⁻¹ *
      (|(θ : ℝ) ^ N - (1 - (θ : ℝ)) ^ N| / ((θ : ℝ) ^ N + (1 - (θ : ℝ)) ^ N)))
      atTop (𝓝 ((|1 - 2 * (θ : ℝ)|)⁻¹))).congr'
    ((eventually_ge_atTop 1).mono fun N hN ↦ (flatMean_div_nat_of_ne_half hN hθ).symm)

/-- Pointwise convergence of `ENNReal.ofReal (flatMean N θ / N)` to `flatLimitDensityENNReal θ`
for every `θ ∈ [0, 1]` (`\label{def:limit_density_GR}`, lines 691–696). -/
theorem tendsto_flatMean_div (θ : unitInterval) :
    Tendsto (fun N : ℕ ↦ ENNReal.ofReal (flatMean N θ / (N : ℝ)))
      atTop (𝓝 (flatLimitDensityENNReal θ)) := by
  by_cases hθ : (θ : ℝ) = 1 / 2
  · rw [flatLimitDensityENNReal_of_eq_half hθ]
    refine (by simpa [ENNReal.ofReal_natCast] using ENNReal.tendsto_nat_nhds_top :
      Tendsto (fun N : ℕ ↦ ENNReal.ofReal (N : ℝ)) atTop (𝓝 ⊤)).congr'
      ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    dsimp only; rw [flatMean_of_one_le hN, flatPotential_meanSwitchingTime_eq hN θ,
      ite_eq_left_iff.mpr (fun h ↦ absurd hθ h), sq,
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  · rw [flatLimitDensityENNReal_of_ne_half hθ, ← flatLimitDensity_of_ne_half hθ]
    exact (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_flatMean_div_real_of_ne_half hθ)

/-- **Finite-support emerging dominance at `1 / 2` for the flat-potential SSERW** (Section 3.3,
line 683): when `μ` has finite nontrivial support containing `1 / 2`, the asymptotic occupation
measures concentrate on `δ_{1/2}`. -/
theorem flatPotential_emergingDominance_of_finite_support (μ : Measure unitInterval)
    [IsProbabilityMeasure μ] (hsupp : (Measure.support μ).Finite)
    (hnontriv : (Measure.support μ).Nontrivial)
    (hhalf : (⟨1 / 2, by norm_num⟩ : unitInterval) ∈ Measure.support μ) :
    IsEmergingDominance μ flatMean
      (fun _ : Fin 1 ↦ (⟨1 / 2, by norm_num⟩ : unitInterval)) (fun _ ↦ 1) := by
  let θHalf : unitInterval := ⟨1 / 2, by norm_num⟩
  have hsub : Set.range (fun _ : Fin 1 ↦ θHalf) ⊂ Measure.support μ := by
    refine ⟨by rintro _ ⟨i, rfl⟩; fin_cases i; exact hhalf, Set.not_subset.mpr ?_⟩
    obtain ⟨θ', hθ'_supp, hθ'_ne⟩ := hnontriv.exists_ne θHalf
    exact ⟨θ', hθ'_supp, by rintro ⟨i, rfl⟩; fin_cases i; exact hθ'_ne rfl⟩
  have h1 : ∃ i : Fin 1, ∀ θ ∈ Measure.support μ \ Set.range (fun _ : Fin 1 ↦ θHalf),
      Tendsto (fun N ↦ flatMean N θ / flatMean N ((fun _ : Fin 1 ↦ θHalf) i)) atTop (𝓝 0) := by
    refine ⟨0, fun θ hθ ↦ ?_⟩
    have hne : (θ : ℝ) ≠ 1 / 2 := fun h ↦ hθ.2 ⟨0, Subtype.ext h.symm⟩
    have hprod : Tendsto (fun N : ℕ ↦ (flatMean N θ / (N : ℝ)) * (N : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_flatMean_div_real_of_ne_half hne).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine hprod.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    dsimp only; rw [flatMean_of_one_le hN θHalf, flatPotential_meanSwitchingTime_eq hN θHalf,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; ring
  convert emergingDominance_of_finite_support μ hsupp flatMean
    (fun _ : Fin 1 ↦ θHalf) (fun _ _ _ ↦ Subsingleton.elim _ _) hsub
    ((eventually_ge_atTop 1).mono fun N hN θ _ ↦ zero_lt_one.trans_le (one_le_flatMean hN θ)) h1
    (fun _ _ ↦ 1) (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
    (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) using 1
  ext i; fin_cases i; simp

private lemma ae_flatMean_div_monotone_and_pos (μ : Measure unitInterval)
    (hhalf0 : μ {⟨1 / 2, by norm_num⟩} = 0) :
    (∀ᵐ θ ∂μ, Monotone (fun N : ℕ ↦ flatMean N θ / (N : ℝ))) ∧
      (∀ᵐ θ ∂μ, Tendsto (fun N : ℕ ↦ flatMean N θ / (N : ℝ)) atTop (𝓝 (flatLimitDensity θ))) ∧
      (∀ᵐ θ ∂μ, 0 < flatLimitDensity θ) := by
  have hae_ne : ∀ᵐ (θ : unitInterval) ∂μ, (θ : ℝ) ≠ 1 / 2 := by
    filter_upwards [compl_mem_ae_iff.mpr hhalf0] with θ hθ hval
    exact hθ (Subtype.ext hval)
  exact ⟨hae_ne.mono fun θ _ j k hjk ↦
      (ENNReal.ofReal_le_ofReal_iff (div_nonneg (flatMean_nonneg k θ) (Nat.cast_nonneg k))).mp
        (monotone_flatMean_div θ hjk),
    hae_ne.mono fun _ hθ ↦ tendsto_flatMean_div_real_of_ne_half hθ,
    hae_ne.mono fun θ hθ ↦ by
      rw [flatLimitDensity_of_ne_half hθ]
      exact inv_pos.mpr (abs_pos.mpr (by intro h; apply hθ; linarith))⟩

/-- **Setwise occupation convergence in the integrable flat-potential regime** (Section 3.3, lines
699–704): when `μ {1 / 2} = 0` and `flatLimitDensity` is `μ`-integrable, `(occupationMeasure μ
(flatMean N)).real A` converges to `(occupationMeasure μ flatLimitDensity).real A` for every
measurable set `A`. -/
theorem flatPotential_tendsto_occupationMeasure_of_integrable (μ : Measure unitInterval)
    [IsProbabilityMeasure μ] (hhalf0 : μ ({⟨1 / 2, by norm_num⟩} : Set unitInterval) = 0)
    (hint : Integrable flatLimitDensity μ) {A : Set unitInterval} (hA : MeasurableSet A) :
    Tendsto (fun N ↦ (occupationMeasure μ (flatMean N)).real A) atTop
      (𝓝 ((occupationMeasure μ flatLimitDensity).real A)) := by
  obtain ⟨hmono, htend, hpos⟩ := ae_flatMean_div_monotone_and_pos μ hhalf0
  exact tendsto_occupationMeasure_of_monotone_div μ flatMean (fun N ↦ (N : ℝ)) flatLimitDensity
    ((eventually_ge_atTop 1).mono fun N hN ↦ Nat.cast_pos.mpr hN)
    (fun N ↦ (measurable_flatMean N).aemeasurable)
    (fun N ↦ Eventually.of_forall (flatMean_nonneg N)) hmono htend hpos hint hA

/-- **Weak occupation convergence in the integrable flat-potential regime** (Section 3.3, lines
699–704): when `μ {1 / 2} = 0` and `flatLimitDensity` is `μ`-integrable, `occupationProbMeasure μ
(flatMean N)` converges weakly to `occupationProbMeasure μ flatLimitDensity`. -/
theorem flatPotential_tendsto_occupationProbMeasure_of_integrable (μ : Measure unitInterval)
    [IsProbabilityMeasure μ] (hhalf0 : μ ({⟨1 / 2, by norm_num⟩} : Set unitInterval) = 0)
    (hint : Integrable flatLimitDensity μ) :
    Tendsto (fun N ↦ occupationProbMeasure μ (flatMean N)) atTop
      (𝓝 (occupationProbMeasure μ flatLimitDensity)) := by
  obtain ⟨hmono, htend, hpos⟩ := ae_flatMean_div_monotone_and_pos μ hhalf0
  exact tendsto_occupationProbMeasure_of_monotone_div μ flatMean (fun N ↦ (N : ℝ))
    flatLimitDensity ((eventually_ge_atTop 1).mono fun N hN ↦ Nat.cast_pos.mpr hN)
    (fun N ↦ (measurable_flatMean N).aemeasurable)
    (fun N ↦ Eventually.of_forall (flatMean_nonneg N)) hmono htend hpos hint

/-- **Absence of emerging dominance in the integrable flat-potential regime** (Section 3.3, line
705): when `μ` has infinite support, `μ {1 / 2} = 0`, and `flatLimitDensity` is `μ`-integrable,
no finite set of states can emerge as dominant. -/
theorem flatPotential_not_isEmergingDominance_of_integrable (μ : Measure unitInterval)
    [IsProbabilityMeasure μ] (hsupp_inf : (Measure.support μ).Infinite)
    (hhalf0 : μ ({⟨1 / 2, by norm_num⟩} : Set unitInterval) = 0)
    (hint : Integrable flatLimitDensity μ)
    {K : ℕ} (θStar : Fin K → unitInterval) (w : Fin K → ℝ) :
    ¬ IsEmergingDominance μ flatMean θStar w := by
  obtain ⟨hmono, htend, hpos⟩ := ae_flatMean_div_monotone_and_pos μ hhalf0
  exact not_isEmergingDominance_of_monotone_div μ hsupp_inf flatMean (fun N ↦ (N : ℝ))
    flatLimitDensity ((eventually_ge_atTop 1).mono fun N hN ↦ Nat.cast_pos.mpr hN)
    (fun N ↦ (measurable_flatMean N).aemeasurable)
    (fun N ↦ Eventually.of_forall (flatMean_nonneg N)) hmono htend hpos hint θStar w

/-- **Emerging dominance at `1 / 2` under divergent limit integral** (Section 3.3, line 706): when
`supp(μ)` is nontrivial, `1 / 2 ∈ supp(μ)`, and `∫⁻ θ, flatLimitDensityENNReal θ ∂μ = ⊤`, there is
emerging dominance at `θ = 1 / 2`. -/
theorem flatPotential_emergingDominance_of_lintegral_top (μ : Measure unitInterval)
    [IsProbabilityMeasure μ] (hnontriv : (Measure.support μ).Nontrivial)
    (hhalf : (⟨1 / 2, by norm_num⟩ : unitInterval) ∈ Measure.support μ)
    (htop : ∫⁻ θ, flatLimitDensityENNReal θ ∂μ = ⊤) :
    IsEmergingDominance μ flatMean
      (fun _ : Fin 1 ↦ (⟨1 / 2, by norm_num⟩ : unitInterval)) (fun _ ↦ 1) := by
  let θHalf : unitInterval := ⟨1 / 2, by norm_num⟩
  have hcont : ContinuousOn flatLimitDensityENNReal (Measure.support μ \ {θHalf}) := by
    refine (ContinuousOn.congr (s := {θ : unitInterval | (θ : ℝ) ≠ 1 / 2})
      (ENNReal.continuous_ofReal.comp_continuousOn
        (ContinuousOn.inv₀
          (continuous_const.sub (continuous_const.mul continuous_subtype_val)).abs.continuousOn
          fun θ (hθ : (θ : ℝ) ≠ 1 / 2) ↦
            abs_ne_zero.mpr (by intro (h : 1 - 2 * (θ : ℝ) = 0); apply hθ; linarith)))
      fun θ hθ ↦ flatLimitDensityENNReal_of_ne_half hθ).mono
      fun θ ⟨_, hne⟩ (hval : (θ : ℝ) = 1 / 2) ↦ hne (Subtype.ext hval)
  exact emergingDominance_of_monotone_div_lintegral_top μ flatMean (fun N ↦ (N : ℝ))
    flatLimitDensityENNReal ((eventually_ge_atTop 1).mono fun N hN ↦ Nat.cast_pos.mpr hN)
    (Eventually.of_forall fun N ↦
      ⟨integrable_flatMean μ N, Eventually.of_forall (flatMean_nonneg N)⟩)
    θHalf hhalf hnontriv (fun θ _ ↦ monotone_flatMean_div θ)
    (fun θ _ ↦ tendsto_flatMean_div θ) hcont
    (fun θ _ hne ↦ by
      rw [flatLimitDensityENNReal_of_ne_half fun h ↦ hne (Subtype.ext h)]
      exact ENNReal.ofReal_lt_top) htop

/-- **Remark 4 pairwise ratio limit (`\label{rem:opt}`, lines 708–712)**: for any
`θ₁, θ₂ ∈ (0, 1 / 2)`, `flatMean N θ₁ / flatMean N θ₂ → (1 - 2 * θ₂) / (1 - 2 * θ₁) > 0` (so
Condition (2) of `Theorem 1` holds on any finite subset of `(0, 1 / 2)` while Condition (1)
fails). -/
theorem flatPotential_remark4_ratio_tendsto {θ₁ θ₂ : unitInterval}
    (hθ₁ : (θ₁ : ℝ) < 1 / 2) (hθ₂ : (θ₂ : ℝ) < 1 / 2) :
    0 < (1 - 2 * (θ₂ : ℝ)) / (1 - 2 * (θ₁ : ℝ)) ∧
      Tendsto (fun N : ℕ ↦ flatMean N θ₁ / flatMean N θ₂) atTop
        (𝓝 ((1 - 2 * (θ₂ : ℝ)) / (1 - 2 * (θ₁ : ℝ)))) := by
  have hd1 : 0 < 1 - 2 * (θ₁ : ℝ) := by linarith
  have hd2 : 0 < 1 - 2 * (θ₂ : ℝ) := by linarith
  refine ⟨div_pos hd2 hd1, ?_⟩
  have hlim1 := tendsto_flatMean_div_real_of_ne_half hθ₁.ne
  have hlim2 := tendsto_flatMean_div_real_of_ne_half hθ₂.ne
  rw [flatLimitDensity_of_ne_half hθ₁.ne, abs_of_pos hd1] at hlim1
  rw [flatLimitDensity_of_ne_half hθ₂.ne, abs_of_pos hd2] at hlim2
  have hdiv := hlim1.div hlim2 (inv_ne_zero hd2.ne')
  rw [show (1 - 2 * (θ₁ : ℝ))⁻¹ / (1 - 2 * (θ₂ : ℝ))⁻¹ =
      (1 - 2 * (θ₂ : ℝ)) / (1 - 2 * (θ₁ : ℝ)) by field_simp [hd1.ne', hd2.ne']] at hdiv
  exact hdiv.congr' ((eventually_ge_atTop 1).mono fun N hN ↦
    div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr (by omega)) _ _)

/-- **Remark 4 non-dominance (`\label{rem:opt}`, lines 708–715)**: when `μ` is a probability measure
whose finite support lies inside `(0, 1 / 2)`, there is no emerging dominance at any proper subset
`{θ*_1, …, θ*_K}` (demonstrating that Condition (1) of `Theorem 1` cannot be omitted even when
Condition (2) holds). -/
theorem flatPotential_remark4_not_isEmergingDominance (μ : Measure unitInterval)
    [IsProbabilityMeasure μ] (hsupp_fin : (Measure.support μ).Finite)
    (hsupp_sub : Measure.support μ ⊆ {θ : unitInterval | 0 < (θ : ℝ) ∧ (θ : ℝ) < 1 / 2})
    {K : ℕ} (θStar : Fin K → unitInterval) (w : Fin K → ℝ) :
    ¬ IsEmergingDominance μ flatMean θStar w := by
  rw [isEmergingDominance_iff]
  rintro ⟨_, hsub, hw_pos, hw_sum, _, hlim⟩
  have hhalf0 : μ ({⟨1 / 2, by norm_num⟩} : Set unitInterval) = 0 :=
    measure_mono_null (singleton_subset_iff.mpr fun h ↦ by
      have hlt : (1 / 2 : ℝ) < 1 / 2 := (hsupp_sub h).2; norm_num at hlt)
      (Measure.support_mem_ae (μ := μ))
  have hint : Integrable flatLimitDensity μ := by
    classical
    have hae : flatLimitDensity =ᵐ[μ] fun θ ↦
        ∑ x ∈ hsupp_fin.toFinset, ({x} : Set unitInterval).indicator
          (fun _ ↦ flatLimitDensity x) θ := by
      filter_upwards [Measure.support_mem_ae (μ := μ)] with θ hθ
      rw [Finset.sum_eq_single θ (fun x _ hx ↦ by simp [hx.symm])
        (fun h ↦ absurd (hsupp_fin.mem_toFinset.mpr hθ) h)]; simp
    rw [integrable_congr hae]
    induction hsupp_fin.toFinset using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((integrableOn_const (hs := measure_ne_top μ {a})).integrable_indicator
        (measurableSet_singleton a)).add ih
  obtain ⟨_, _, hmBar_pos⟩ := ae_flatMean_div_monotone_and_pos μ hhalf0
  have hmBar_nn : 0 ≤ᵐ[μ] flatLimitDensity := hmBar_pos.mono fun _ h ↦ h.le
  obtain ⟨θ₀, hθ₀_supp, hθ₀_notMem⟩ := Set.exists_of_ssubset hsub
  have hlt₀ : (θ₀ : ℝ) < 1 / 2 := (hsupp_sub hθ₀_supp).2
  have hμ_sing_pos : 0 < μ {θ₀} := by
    classical
    let V : Set unitInterval := (hsupp_fin.toFinset.erase θ₀ : Set unitInterval)ᶜ
    have hposV : 0 < μ V := (Measure.support_eq_forall_isOpen (μ := μ) ▸ hθ₀_supp) V
      (by simp [V]) (Finset.finite_toSet _).isClosed.isOpen_compl
    refine lt_of_lt_of_le hposV ((measure_mono fun θ hVθ ↦ ?_).trans
      ((measure_union_le {θ₀} (Measure.support μ)ᶜ).trans_eq
        (by rw [Measure.support_mem_ae (μ := μ), add_zero])))
    exact (em (θ ∈ Measure.support μ)).imp
      (fun hS ↦ by by_contra hne; exact hVθ (Finset.mem_coe.mpr
        (Finset.mem_erase.mpr ⟨hne, hsupp_fin.mem_toFinset.mpr hS⟩))) id
  have hmBar_pos_int : 0 < ∫ θ, flatLimitDensity θ ∂μ :=
    (integral_pos_iff_support_of_nonneg_ae hmBar_nn hint).mpr <|
      lt_of_lt_of_le hμ_sing_pos <| measure_mono <| singleton_subset_iff.mpr <|
        Function.mem_support.mpr <| by
          rw [flatLimitDensity_of_ne_half hlt₀.ne]
          exact inv_ne_zero (abs_ne_zero.mpr (by linarith))
  have heq_meas : occupationMeasure μ flatLimitDensity = diracMixtureMeasure θStar w := by
    have hcoe := congrArg (fun P : ProbabilityMeasure unitInterval ↦ (P : Measure unitInterval))
      (tendsto_nhds_unique (flatPotential_tendsto_occupationProbMeasure_of_integrable μ hhalf0 hint)
        hlim)
    simpa [coe_occupationProbMeasure_of_pos μ hint hmBar_nn hmBar_pos_int] using hcoe
  let U : Set unitInterval := (Set.range θStar)ᶜ
  have hU_m : MeasurableSet U := (Set.finite_range θStar).isClosed.isOpen_compl.measurableSet
  have hdirac_U : diracMixtureMeasure θStar w U = 0 := by
    rw [diracMixtureMeasure_def]
    have hsum : ∀ s : Finset (Fin K),
        (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (θStar i)) U = 0 := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi, add_apply, ih, add_zero, smul_apply, Measure.dirac_apply' _ hU_m]
        simp [show θStar i ∉ U from fun h ↦ h ⟨i, rfl⟩]
    exact hsum Finset.univ
  have hocc_U : 0 < occupationMeasure μ flatLimitDensity U := by
    refine lt_of_lt_of_le ?_ (measure_mono (singleton_subset_iff.mpr hθ₀_notMem))
    rw [occupationMeasure_def, smul_apply, smul_eq_mul,
      withDensity_apply _ (measurableSet_singleton θ₀),
      lintegral_singleton (fun θ ↦ ENNReal.ofReal (flatLimitDensity θ)) θ₀,
      flatLimitDensity_of_ne_half hlt₀.ne]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr (abs_pos.mpr (by linarith)))).ne'
        hμ_sing_pos.ne').ne'
  rw [heq_meas, hdirac_U] at hocc_U; exact lt_irrefl 0 hocc_U

end FlatPotentialDominance

/-! ### Bernoulli-Coupling Hitting-Time Cut-Off Infrastructure and Flat-Potential Cut-Off -/

section FlatPotentialCutoff

/-- Infinite-lattice **flat-potential (biased simple) random walk** transition kernel on `ℤ` at
parameter `θ : unitInterval` (used for the shared-space almost-sure limit in `Proposition 2`,
`\label{thm:metastability_GR}`). -/
noncomputable def biasedWalkZKernel (θ : unitInterval) : Kernel ℤ ℤ :=
  Kernel.ofFunOfCountable fun x ↦ bernoulliMeasure (x + 1) (x - 1) θ

@[simp, grind =]
theorem biasedWalkZKernel_apply (θ : unitInterval) (x : ℤ) :
    biasedWalkZKernel θ x = bernoulliMeasure (x + 1) (x - 1) θ := by rfl

/-- `biasedWalkZKernel θ` is a Markov kernel. -/
instance instIsMarkovKernelBiasedWalkZKernel (θ : unitInterval) :
    IsMarkovKernel (biasedWalkZKernel θ) :=
  ⟨fun x ↦ by rw [biasedWalkZKernel_apply]; infer_instance⟩

/-- Measurability of the `ℝ≥0∞`-valued first hitting time of a measurable set `A` on path space
`ℕ → α`. -/
theorem measurable_toENNReal_hittingAfter_zero {α : Type*} [MeasurableSpace α] {A : Set α}
    (hA : MeasurableSet A) :
    Measurable fun ω : ℕ → α ↦ ENat.toENNReal (hittingAfter (fun k w ↦ w k) A 0 ω) :=
  (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hA).measurable'

/-- Swapping the two atoms of `bernoulliMeasure` corresponds to `unitInterval.symm θ`. -/
theorem bernoulliMeasure_swap_eq {X : Type*} [MeasurableSpace X] (x y : X)
    (θ : unitInterval) :
    bernoulliMeasure y x θ = bernoulliMeasure x y (unitInterval.symm θ) := by
  ext s hs; classical
  simp only [bernoulliMeasure_apply _ hs]
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;> simp [hx, hy]

/-- Pushing an i.i.d. `bernoulliMeasure true false θ` sequence through `randomizedChain` yields
the Markov chain law with initial state `x₀` and transition kernel `κ`. -/
theorem hasLaw_bernoulliChain_of_map {S : Type*} [MeasurableSpace S] (θ : unitInterval)
    (x₀ : S) (step : S → Bool → S) (hstep_m : Measurable (Function.uncurry step))
    (κ : Kernel S S) [IsMarkovKernel κ]
    (hstep_map : ∀ x : S, (bernoulliMeasure true false θ).map (step x) = κ x) :
    HasLaw (randomizedChain (fun _ : Bool ↦ x₀) step) (markovChainLaw (Measure.dirac x₀) κ)
      (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false θ) :=
  hasLaw_randomizedChain measurable_const hstep_m (fun i ↦ measurable_pi_apply i)
    (iIndepFun_eval_infinitePi _) (fun i ↦ (measurePreserving_eval_infinitePi _ i).hasLaw)
    (Measure.dirac x₀) κ (by simp) hstep_map

/-- Coupling the first boundary hitting time of a box walk on `sserwBox M` with the hitting time of
`{-M, M}` on `ℤ` whenever their step functions agree on interior points. -/
theorem hittingAfter_box_eq_Z_of_step {M : ℕ}
    (stepB : sserwBox M → Bool → sserwBox M) (stepZ : ℤ → Bool → ℤ)
    (hagree : ∀ (x : sserwBox M) (b : Bool), x ∉ sserwBoundary M →
      ((stepB x b : sserwBox M) : ℤ) = stepZ (x : ℤ) b) (u : ℕ → Bool) :
    hittingAfter (fun k w ↦ w k) (sserwBoundary M) 0
        (randomizedChain (fun _ : Bool ↦ sserwOrigin M) stepB u) =
      hittingAfter (fun k w ↦ w k) {x : ℤ | x = -(M : ℤ) ∨ x = (M : ℤ)} 0
        (randomizedChain (fun _ : Bool ↦ (0 : ℤ)) stepZ u) := by
  let wB := randomizedChain (fun _ : Bool ↦ sserwOrigin M) stepB u
  let wZ := randomizedChain (fun _ : Bool ↦ (0 : ℤ)) stepZ u
  let TB : Set (sserwBox M) := sserwBoundary M
  let TZ : Set ℤ := {x : ℤ | x = -(M : ℤ) ∨ x = (M : ℤ)}
  have hmem_iff : ∀ x : sserwBox M, x ∈ TB ↔ (x : ℤ) ∈ TZ := fun _ ↦ mem_sserwBoundary_iff
  have hval_eq : ∀ s : ℕ, (∀ j < s, wB j ∉ TB) → ((wB s : sserwBox M) : ℤ) = wZ s := by
    intro s
    induction s with
    | zero => intro _; rw [show wB 0 = sserwOrigin M from randomizedChain_zero _ _ u,
        show wZ 0 = (0 : ℤ) from randomizedChain_zero _ _ u, coe_sserwOrigin]
    | succ s ih =>
      intro hs
      rw [show wB (s + 1) = stepB (wB s) (u (s + 1)) from randomizedChain_succ _ _ u s,
        show wZ (s + 1) = stepZ (wZ s) (u (s + 1)) from randomizedChain_succ _ _ u s,
        hagree (wB s) (u (s + 1)) (hs s (Nat.lt_succ_self s)),
        ih (fun j hj ↦ hs j (Nat.lt_succ_of_lt hj))]
  apply le_antisymm
  · induction hZ : hittingAfter (fun k w ↦ w k) TZ 0 wZ using WithTop.recTopCoe with
    | top => exact le_top
    | coe s =>
      obtain ⟨j, ⟨_, hjs⟩, hjZ⟩ := (hittingAfter_le_iff (i := s)).mp hZ.le
      by_contra hlt
      have hallB : ∀ i ≤ s, wB i ∉ TB := fun i hi hiB ↦ (not_le.mp hlt).not_ge
        ((hittingAfter_le_of_mem (Nat.zero_le i) hiB).trans (WithTop.coe_le_coe.mpr hi))
      exact hallB j hjs
        ((hmem_iff (wB j)).mpr (hval_eq j (fun i hi ↦ hallB i (hi.le.trans hjs)) ▸ hjZ))
  · induction hB : hittingAfter (fun k w ↦ w k) TB 0 wB using WithTop.recTopCoe with
    | top => exact le_top
    | coe s =>
      obtain ⟨j, ⟨_, hjs⟩, hjB⟩ := (hittingAfter_le_iff (i := s)).mp hB.le
      by_contra hlt
      have hallZ : ∀ i ≤ s, wZ i ∉ TZ := fun i hi hiZ ↦ (not_le.mp hlt).not_ge
        ((hittingAfter_le_of_mem (Nat.zero_le i) hiZ).trans (WithTop.coe_le_coe.mpr hi))
      classical
      have hk := Nat.find_spec (⟨j, hjB⟩ : ∃ k, wB k ∈ TB)
      have hkj : Nat.find (⟨j, hjB⟩ : ∃ k, wB k ∈ TB) ≤ j := Nat.find_min' _ hjB
      have heq_k := hval_eq _ fun i hi ↦ Nat.find_min (⟨j, hjB⟩ : ∃ k, wB k ∈ TB) hi
      exact hallZ _ (hkj.trans hjs) (heq_k ▸ (hmem_iff _).mp hk)

/-- Deriving `HasHittingCutoffSeq` on `(sserwBox (N + 1))_{N ≥ 0}` from a Bernoulli coupling with an
infinite-lattice kernel `κZ` on `ℤ` whose boundary hitting times concentrate around their mean. -/
theorem hasHittingCutoffSeq_of_bernoulliCoupling (θ : unitInterval)
    (κB : ∀ N, Kernel (sserwBox (N + 1)) (sserwBox (N + 1))) [∀ N, IsMarkovKernel (κB N)]
    (κZ : Kernel ℤ ℤ) [IsMarkovKernel κZ]
    (stepB : ∀ N, sserwBox (N + 1) → Bool → sserwBox (N + 1)) (stepZ : ℤ → Bool → ℤ)
    (hmapB : ∀ N x, (bernoulliMeasure true false θ).map (stepB N x) = κB N x)
    (hmapZ : ∀ x, (bernoulliMeasure true false θ).map (stepZ x) = κZ x)
    (hagree : ∀ (N : ℕ) (x : sserwBox (N + 1)) (b : Bool), x ∉ sserwBoundary (N + 1) →
      ((stepB N x b : sserwBox (N + 1)) : ℤ) = stepZ (x : ℤ) b)
    (hm : ∀ᶠ N in atTop,
      0 < ((κB N).meanSetHittingTime (sserwBoundary (N + 1)) (sserwOrigin (N + 1))).toReal)
    (hae : ∀ᵐ w ∂markovChainLaw (Measure.dirac (0 : ℤ)) κZ,
      Tendsto (fun N : ℕ ↦
        (ENat.toENNReal
          (hittingAfter (fun k v ↦ v k)
            {x : ℤ | x = -((N + 1 : ℕ) : ℤ) ∨ x = ((N + 1 : ℕ) : ℤ)} 0 w)).toReal /
          ((κB N).meanSetHittingTime (sserwBoundary (N + 1)) (sserwOrigin (N + 1))).toReal)
        atTop (𝓝 1)) :
    ProbabilityTheory.Kernel.HasHittingCutoffSeq κB (fun N ↦ sserwOrigin (N + 1))
      (fun N ↦ sserwBoundary (N + 1)) := by
  let m : ℕ → ℝ := fun N ↦
    ((κB N).meanSetHittingTime (sserwBoundary (N + 1)) (sserwOrigin (N + 1))).toReal
  let τZ : ℕ → (ℕ → ℤ) → ℝ≥0∞ := fun N w ↦
    ENat.toENNReal (hittingAfter (fun k v ↦ v k)
      {x : ℤ | x = -((N + 1 : ℕ) : ℤ) ∨ x = ((N + 1 : ℕ) : ℤ)} 0 w)
  have hτZ : ∀ᶠ N in atTop, AEMeasurable (τZ N) (markovChainLaw (Measure.dirac (0 : ℤ)) κZ) :=
    Eventually.of_forall fun _ ↦
      (measurable_toENNReal_hittingAfter_zero MeasurableSet.of_discrete).aemeasurable
  have hcut := hasAsymptoticCutoff_of_ae_tendsto_div_one hτZ hm hae
  rw [hasAsymptoticCutoff_iff] at hcut
  rcases hcut with ⟨c₁, hc₁, c₂, hc₁₂, hlimZ⟩
  rw [ProbabilityTheory.Kernel.hasHittingCutoffSeq_iff]
  refine ⟨c₁, hc₁, c₂, hc₁₂, hlimZ.congr fun N ↦ ?_⟩
  have hlawB := hasLaw_bernoulliChain_of_map θ (sserwOrigin (N + 1)) (stepB N)
    Measurable.of_discrete (κB N) (hmapB N)
  have hlawZ := hasLaw_bernoulliChain_of_map θ (0 : ℤ) stepZ
    Measurable.of_discrete κZ hmapZ
  have hB_m := measurable_toENNReal_hittingAfter_zero
    (MeasurableSet.of_discrete : MeasurableSet (sserwBoundary (N + 1)))
  have hZ_m := measurable_toENNReal_hittingAfter_zero
    (MeasurableSet.of_discrete :
      MeasurableSet {x : ℤ | x = -((N + 1 : ℕ) : ℤ) ∨ x = ((N + 1 : ℕ) : ℤ)})
  have hmap_eq : (markovChainLaw (Measure.dirac (sserwOrigin (N + 1))) (κB N)).map
        (fun ω ↦ ENat.toENNReal (hittingAfter (fun k w ↦ w k) (sserwBoundary (N + 1)) 0 ω)) =
      (markovChainLaw (Measure.dirac (0 : ℤ)) κZ).map (τZ N) := by
    rw [← hlawB.map_eq, ← hlawZ.map_eq,
      Measure.map_map hB_m (measurable_randomizedChain measurable_const Measurable.of_discrete),
      Measure.map_map hZ_m (measurable_randomizedChain measurable_const Measurable.of_discrete)]
    congr 1; ext u
    exact congrArg ENat.toENNReal (hittingAfter_box_eq_Z_of_step (stepB N) stepZ (hagree N) u)
  let J : Set ℝ≥0∞ := Ioo (ENNReal.ofReal (c₁ * m N)) (ENNReal.ofReal (c₂ * m N))
  have heq_enn := congrArg (fun ν : Measure ℝ≥0∞ ↦ ν.real J) hmap_eq
  rw [Measure.real, Measure.real, Measure.map_apply hZ_m measurableSet_Ioo,
    Measure.map_apply hB_m measurableSet_Ioo] at heq_enn
  exact heq_enn.symm

/-- A sequence `g : ℕ → ℝ` with positive linear growth rate `g n / n → c > 0` tends to `+∞`. -/
theorem tendsto_atTop_of_div_pos {g : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hg : Tendsto (fun n : ℕ ↦ g n / (n : ℝ)) atTop (𝓝 c)) :
    Tendsto g atTop atTop := by
  rw [Filter.tendsto_atTop]; intro B
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ((tendsto_order.mp hg).1 (c / 2) (half_lt_self hc))
  refine eventually_atTop.mpr ⟨max n₀ (⌈max B 0 / (c / 2)⌉₊ + 1), fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (c / 2) * (n : ℝ) < g n :=
    (lt_div_iff₀ hn_pos).mp (hn₀ n (le_trans (le_max_left _ _) hn))
  have hn_ge : max B 0 / (c / 2) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈max B 0 / (c / 2)⌉₊ ≤ n by
      have := le_trans (le_max_right n₀ _) hn; omega))
  have h2 : max B 0 ≤ (c / 2) * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hn_ge (half_pos hc).le
    rwa [mul_div_cancel₀ _ (half_pos hc).ne'] at this
  exact (le_max_left B 0).trans (h2.trans h1.le)

/-- Strong law of large numbers for the shifted `±1` step increments of an i.i.d.
`bernoulliMeasure true false θ` sequence. -/
theorem ae_bernoulli_step_average (θ : unitInterval) :
    ∀ᵐ u ∂(Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false θ),
      Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (if u (i + 1) then (1 : ℝ) else -1))
        atTop (𝓝 (2 * (θ : ℝ) - 1)) := by
  let Q : Measure Bool := bernoulliMeasure true false θ
  let f : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hmean : ∫ b, f b ∂Q = 2 * (θ : ℝ) - 1 := by
    rw [integral_bernoulliMeasure]; simp [f, smul_eq_mul]; ring
  filter_upwards [strong_law_ae_infinitePi Q (integrable_bernoulliMeasure true false θ f)] with u hu
  rw [hmean] at hu
  have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (u i))
      atTop (𝓝 (2 * (θ : ℝ) - 1)) :=
    (hu.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by simp [smul_eq_mul]
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hrat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) :=
    ((by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 1))).congr'
      ((eventually_ge_atTop 1).mono fun n hn ↦ by
        dsimp only; have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [hn0])
  have h0 : Tendsto (fun n : ℕ ↦ f (u 0) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using hinv.const_mul (f (u 0))
  refine (by simpa using (h1.mul hrat).sub h0 :
      Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (u i)) *
        (((n + 1 : ℕ) : ℝ) / (n : ℝ)) - f (u 0) * (n : ℝ)⁻¹)
        atTop (𝓝 (2 * (θ : ℝ) - 1))).congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  dsimp only [f]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_range_succ']; field_simp [hn0, hn1]; ring

/-- Deterministic hitting-time ratio convergence `τ_N / m(N) → 1` for any nearest-neighbor path
`w : ℕ → ℤ` with `w 0 = 0` whose radial speed `|w n| / n` converges to `c > 0` while
`m(N) / N → c⁻¹`. -/
theorem tendsto_hittingAfter_div_of_unit_drift {w : ℕ → ℤ} (hw0 : w 0 = 0)
    (hstep : ∀ n : ℕ, |w (n + 1) - w n| = 1) {c : ℝ} (hc : 0 < c)
    (hdrift : Tendsto (fun n : ℕ ↦ |(w n : ℝ)| / (n : ℝ)) atTop (𝓝 c))
    {m : ℕ → ℝ} (hm : Tendsto (fun N : ℕ ↦ m N / (N : ℝ)) atTop (𝓝 c⁻¹)) :
    Tendsto (fun N : ℕ ↦
      (ENat.toENNReal (hittingAfter (fun k v ↦ v k)
        {x : ℤ | x = -(N : ℤ) ∨ x = (N : ℤ)} 0 w)).toReal / m N) atTop (𝓝 1) := by
  have hw_le : ∀ n : ℕ, |w n| ≤ (n : ℤ) := fun n ↦ by
    induction n with
    | zero => simp [hw0]
    | succ n ih =>
      have htri := abs_add_le (w n) (w (n + 1) - w n)
      rw [add_sub_cancel, hstep n] at htri; push_cast; omega
  have habs_top := tendsto_atTop_of_div_pos hc hdrift
  have hhit : ∀ N : ℕ, 1 ≤ N →
      ∃ t : ℕ, N ≤ t ∧
        hittingAfter (fun k v ↦ v k) {x : ℤ | x = -(N : ℤ) ∨ x = (N : ℤ)} 0 w = (t : WithTop ℕ) ∧
        |(w t : ℝ)| = (N : ℝ) := by
    intro N _
    obtain ⟨K, hK⟩ := (habs_top.eventually_ge_atTop (N : ℝ)).exists
    have hwK : (N : ℤ) ≤ |w K| := by exact_mod_cast hK
    have hex_visit : ∃ j ≤ K, w j = -(N : ℤ) ∨ w j = (N : ℤ) := by
      by_contra hall; push Not at hall
      have hlt_all : ∀ j ≤ K, |w j| < (N : ℤ) := fun j ↦ by
        induction j with
        | zero => intro _; rw [hw0]; simp; omega
        | succ j ih =>
          intro hj1; have hj_lt : |w j| < (N : ℤ) := ih (by omega)
          have htri := abs_add_le (w j) (w (j + 1) - w j)
          rw [add_sub_cancel, hstep j] at htri
          have hne := hall (j + 1) hj1
          rcases abs_cases (w (j + 1)) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      exact (hlt_all K le_rfl).not_ge hwK
    obtain ⟨j₀, _, hj₀⟩ := hex_visit
    have hle_j₀ := hittingAfter_le_of_mem (u := fun k (v : ℕ → ℤ) ↦ v k)
      (s := {x : ℤ | x = -(N : ℤ) ∨ x = (N : ℤ)}) (Nat.zero_le j₀) hj₀
    induction hτ : hittingAfter (fun k v ↦ v k)
        {x : ℤ | x = -(N : ℤ) ∨ x = (N : ℤ)} 0 w using WithTop.recTopCoe with
    | top => exact absurd (hτ ▸ hle_j₀) (WithTop.coe_lt_top j₀).not_ge
    | coe t =>
      obtain ⟨j, ⟨_, hjt⟩, hj_mem⟩ := (hittingAfter_le_iff (i := t)).mp hτ.le
      have hjt_eq : j = t := by
        by_contra hne
        exact (hτ ▸ hittingAfter_le_of_mem (Nat.zero_le j) hj_mem).not_gt
          (WithTop.coe_lt_coe.mpr (Nat.lt_of_le_of_ne hjt hne))
      subst hjt_eq
      have habs_t : |w j| = (N : ℤ) := by rcases hj_mem with h | h <;> rw [h] <;> simp
      exact ⟨j, by have := hw_le j; omega, rfl, by exact_mod_cast habs_t⟩
  choose t ht_ge ht_eq ht_abs using fun N : {N : ℕ // 1 ≤ N} ↦ hhit N.1 N.2
  let τNat : ℕ → ℕ := fun N ↦ if hN : 1 ≤ N then t ⟨N, hN⟩ else 0
  have hτ_atTop : Tendsto τNat atTop atTop :=
    tendsto_atTop_mono (fun N ↦ by
      by_cases hN : 1 ≤ N
      · simp only [τNat, hN, ↓reduceDIte]; exact ht_ge ⟨N, hN⟩
      · simp [τNat, show N = 0 by omega]) tendsto_id
  have hN_div_τ : Tendsto (fun N : ℕ ↦ (N : ℝ) / (τNat N : ℝ)) atTop (𝓝 c) :=
    (hdrift.comp hτ_atTop).congr' ((eventually_ge_atTop 1).mono fun N hN ↦ by
      dsimp only [Function.comp_def, τNat]; simp only [hN, ↓reduceDIte, ht_abs ⟨N, hN⟩])
  have hprod : Tendsto (fun N : ℕ ↦ ((N : ℝ) / (τNat N : ℝ)) * (m N / (N : ℝ))) atTop (𝓝 1) := by
    have hmul := hN_div_τ.mul hm; rwa [mul_inv_cancel₀ hc.ne'] at hmul
  refine (by simpa using hprod.inv₀ one_ne_zero :
      Tendsto (fun N : ℕ ↦ (((N : ℝ) / (τNat N : ℝ)) * (m N / (N : ℝ)))⁻¹)
        atTop (𝓝 1)).congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  dsimp only [τNat]; simp only [hN, ↓reduceDIte]; rw [ht_eq ⟨N, hN⟩]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht_ne : (t ⟨N, hN⟩ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith [ht_ge ⟨N, hN⟩])
  have hcast : (ENat.toENNReal ((t ⟨N, hN⟩ : ℕ) : WithTop ℕ)).toReal = (t ⟨N, hN⟩ : ℝ) := by
    change (ENat.toENNReal (t ⟨N, hN⟩ : ENat)).toReal = (t ⟨N, hN⟩ : ℝ); simp
  rw [hcast]; field_simp [hN_ne, ht_ne]

/-- **Proposition 2 almost-sure hitting-time concentration (`\label{thm:metastability_GR}`, Section
3.3 lines 721–728, proof Section 5.3 lines 2186–2190)**: for every `θ : unitInterval` with
`(θ : ℝ) ≠ 1 / 2`, under the flat-potential random walk `biasedWalkZKernel θ` on `ℤ` started at
`0`, the first hitting time `τ_N` of `{-N, N}` satisfies `τ_N / flatMean N θ → 1` almost surely as
`N → ∞`. -/
theorem flatPotential_ae_hittingAfter_div_tendsto_one {θ : unitInterval} (hθ : (θ : ℝ) ≠ 1 / 2) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac (0 : ℤ)) (biasedWalkZKernel θ),
      Tendsto (fun N : ℕ ↦
        (ENat.toENNReal
          (hittingAfter (fun k w ↦ w k)
            {x : ℤ | x = -(N : ℤ) ∨ x = (N : ℤ)} 0 ω)).toReal / flatMean N θ)
        atTop (𝓝 1) := by
  let stepZ : ℤ → Bool → ℤ := fun x b ↦ if b then x + 1 else x - 1
  have hlaw := hasLaw_bernoulliChain_of_map θ (0 : ℤ) stepZ Measurable.of_discrete
    (biasedWalkZKernel θ) fun x ↦ by rw [map_bernoulliMeasure, biasedWalkZKernel_apply]; rfl
  let p : (ℕ → ℤ) → Prop := fun ω ↦
    Tendsto (fun N : ℕ ↦
      (ENat.toENNReal (hittingAfter (fun k w ↦ w k)
        {x : ℤ | x = -(N : ℤ) ∨ x = (N : ℤ)} 0 ω)).toReal / flatMean N θ) atTop (𝓝 1)
  have hp : Measurable p := measurable_mem.mpr (measurableSet_tendsto (𝓝 1) fun _ ↦
    (ENNReal.measurable_toReal.comp
      (measurable_toENNReal_hittingAfter_zero MeasurableSet.of_discrete)).div_const _)
  rw [← hlaw.ae_iff hp]
  filter_upwards [ae_bernoulli_step_average θ] with u hu
  let w := randomizedChain (fun _ : Bool ↦ (0 : ℤ)) stepZ u
  have hw0 : w 0 = 0 := randomizedChain_zero _ _ u
  have hw_step : ∀ n : ℕ, |w (n + 1) - w n| = 1 := fun n ↦ by
    rw [show w (n + 1) = stepZ (w n) (u (n + 1)) from randomizedChain_succ _ _ u n]
    dsimp only [stepZ]; split_ifs <;> simp
  have hw_sum : ∀ n : ℕ, (w n : ℝ) =
      ∑ i ∈ Finset.range n, (if u (i + 1) then (1 : ℝ) else -1) := fun n ↦ by
    induction n with
    | zero => simp [hw0]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih,
        show w (n + 1) = stepZ (w n) (u (n + 1)) from randomizedChain_succ _ _ u n]
      dsimp only [stepZ]; split_ifs <;> push_cast <;> ring
  have hc : 0 < |1 - 2 * (θ : ℝ)| := abs_pos.mpr (by intro h; apply hθ; linarith)
  have hdrift : Tendsto (fun n : ℕ ↦ |(w n : ℝ)| / (n : ℝ)) atTop (𝓝 |1 - 2 * (θ : ℝ)|) := by
    have h1 : Tendsto (fun n : ℕ ↦ |(n : ℝ)⁻¹ * (w n : ℝ)|) atTop (𝓝 |2 * (θ : ℝ) - 1|) :=
      (continuous_abs.tendsto _).comp (hu.congr fun n ↦ by rw [hw_sum n])
    rw [show |2 * (θ : ℝ) - 1| = |1 - 2 * (θ : ℝ)| by rw [← abs_neg]; ring_nf] at h1
    exact h1.congr fun n ↦ by
      rw [abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg n), inv_mul_eq_div]
  have hm := tendsto_flatMean_div_real_of_ne_half hθ
  rw [flatLimitDensity_of_ne_half hθ] at hm
  exact tendsto_hittingAfter_div_of_unit_drift hw0 hw_step hc hdrift hm

/-- **Proposition 2 hitting-time cut-off (`\label{thm:metastability_GR}`, Section 3.3 lines
717–728)**: for every `θ : unitInterval` with `(θ : ℝ) ≠ 1 / 2`, the state `θ` exhibits asymptotic
cut-off (`HasCutoffState`) for the flat-potential SSERW sequence `(N + 1)_{N ≥ 0}`. -/
theorem flatPotential_hasCutoffState {θ : unitInterval} (hθ : (θ : ℝ) ≠ 1 / 2) :
    HasCutoffState (fun N ↦ flatPotentialKernel (Nat.succ_le_succ (Nat.zero_le N)))
      (fun N ↦ sserwOrigin (N + 1)) (fun N ↦ sserwBoundary (N + 1)) θ := by
  rw [hasCutoffState_iff]
  refine hasHittingCutoffSeq_of_bernoulliCoupling θ
    (fun N ↦ envKernel (flatPotentialKernel (Nat.succ_le_succ (Nat.zero_le N))) θ)
    (biasedWalkZKernel θ)
    (fun N x b ↦
      if b then sserwStepRight (Nat.succ_le_succ (Nat.zero_le N)) x
      else sserwStepLeft (Nat.succ_le_succ (Nat.zero_le N)) x)
    (fun x b ↦ if b then x + 1 else x - 1)
    (fun N x ↦ by rw [map_bernoulliMeasure, envKernel_apply, flatPotentialKernel_apply]; rfl)
    (fun x ↦ by rw [map_bernoulliMeasure, biasedWalkZKernel_apply]; rfl)
    (fun N x b hx ↦ by
      obtain ⟨hlo, hhi⟩ := box_interior_bounds hx
      split_ifs
      · exact coe_sserwStepRight_of_lt (Nat.succ_le_succ (Nat.zero_le N)) hhi
      · exact coe_sserwStepLeft_of_gt (Nat.succ_le_succ (Nat.zero_le N)) hlo)
    (Eventually.of_forall fun N ↦ zero_lt_one.trans_le (by
      simpa [flatMean_of_one_le (Nat.succ_le_succ (Nat.zero_le N)), meanSwitchingTime_apply]
        using one_le_flatMean (Nat.succ_le_succ (Nat.zero_le N)) θ)) ?_
  filter_upwards [flatPotential_ae_hittingAfter_div_tendsto_one hθ] with ω hω
  refine (hω.comp (tendsto_add_atTop_nat 1)).congr fun N ↦ ?_
  dsimp only [Function.comp_def]
  rw [flatMean_of_one_le (Nat.succ_le_succ (Nat.zero_le N)), meanSwitchingTime_apply]

end FlatPotentialCutoff

end Papers.arxiv_2010_13279
