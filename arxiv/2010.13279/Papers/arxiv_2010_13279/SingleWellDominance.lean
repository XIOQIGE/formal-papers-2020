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

public import Papers.arxiv_2010_13279.FlatPotentialDominance
public import Papers.arxiv_2010_13279.SingleWellHitting
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.MarkovChain.Simulation

/-!
# Single-Well SSERW Dominance, Metastability, and Hitting-Time Cut-Off

This module formalizes all asymptotic dominance, non-dominance, metastability, and hitting-time
cut-off results for the **single-well potential SSERW** (Section 3.4, `\label{sec:sw}`,
`\label{thm:metastabilitySW}`, and Section 5.3 lines 2140–2183) of Gallo, Iacobelli, Ost, and
Takahashi, *Self-Switching Markov Chains: emerging dominance phenomena* (`arXiv:2010.13279`, SPA
2022) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2010_13279.swMean`, `Papers.arxiv_2010_13279.swLimitDensity`,
  `Papers.arxiv_2010_13279.swLimitDensityENNReal`,
  `Papers.arxiv_2010_13279.monotone_swMean_div_of_ge_half`,
  `Papers.arxiv_2010_13279.tendsto_swMean_div_of_ge_half`
* `Papers.arxiv_2010_13279.singleWell_emergingDominance_of_inf_support_lt_half`,
  `Papers.arxiv_2010_13279.singleWell_tendsto_occupationMeasure_of_integrable`,
  `Papers.arxiv_2010_13279.singleWell_tendsto_occupationProbMeasure_of_integrable`,
  `Papers.arxiv_2010_13279.singleWell_not_isEmergingDominance_of_integrable`,
  `Papers.arxiv_2010_13279.singleWell_not_isEmergingDominance_of_inf_support_gt_half`,
  `Papers.arxiv_2010_13279.singleWell_emergingDominance_of_lintegral_top`
* `Papers.arxiv_2010_13279.singleWell_isMetastableState`,
  `Papers.arxiv_2010_13279.singleWell_ae_hittingAfter_div_tendsto_one`,
  `Papers.arxiv_2010_13279.singleWell_hasCutoffState`

## Source correspondence

* Section 3.4 (`\label{sec:sw}`, `\label{thm:metastabilitySW}`) and Section 5.3 (lines 2140–2183)
  in `SSCM_Revised_version.tex` (`arXiv:2010.13279v2`).
-/

public section

namespace Papers.arxiv_2010_13279

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology unitInterval

/-! ### Section 3.4: Single-Well SSERW Dominance and Non-Dominance -/

section SingleWellDominance

/-- Mean switching time `m_N(θ)` of the single-well SSERW at scale `N` (`0` at `N = 0`). -/
noncomputable def swMean (N : ℕ) (θ : unitInterval) : ℝ :=
  if hN : 1 ≤ N then
    meanSwitchingTime (singleWellKernel hN) (sserwOrigin N) (sserwBoundary N) θ
  else 0

theorem swMean_def (N : ℕ) (θ : unitInterval) :
    swMean N θ = if hN : 1 ≤ N then
      meanSwitchingTime (singleWellKernel hN) (sserwOrigin N) (sserwBoundary N) θ else 0 := by rfl

@[simp, grind =]
theorem swMean_zero (θ : unitInterval) : swMean 0 θ = 0 := by simp [swMean_def]

@[simp, grind =]
theorem swMean_of_one_le {N : ℕ} (hN : 1 ≤ N) (θ : unitInterval) :
    swMean N θ =
      meanSwitchingTime (singleWellKernel hN) (sserwOrigin N) (sserwBoundary N) θ := by
  simp [swMean_def, hN]

private lemma swMean_nonneg (N : ℕ) (θ : unitInterval) : 0 ≤ swMean N θ := by
  by_cases hN : 1 ≤ N
  · rw [swMean_of_one_le hN, meanSwitchingTime_apply]; exact ENNReal.toReal_nonneg
  · simp [show N = 0 by omega]

private lemma nat_le_swMean {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval} (hθ0 : 0 < (θ : ℝ)) :
    (N : ℝ) ≤ swMean N θ := by
  rw [swMean_of_one_le hN, singleWell_meanSwitchingTime_eq_sum hN hθ0]
  have hnn : 0 ≤ ∑ k ∈ Finset.Ico 1 N, ∑ j ∈ Finset.Icc 1 k, ((1 - (θ : ℝ)) / (θ : ℝ)) ^ j :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun j _ ↦
      pow_nonneg (div_nonneg (sub_nonneg.mpr θ.2.2) hθ0.le) j
  linarith

private lemma swMean_le_sq_of_ge_half (N : ℕ) {θ : unitInterval} (hθ : 1 / 2 ≤ (θ : ℝ)) :
    swMean N θ ≤ (N : ℝ) ^ 2 := by
  by_cases hN : 1 ≤ N
  · have hθ0 : 0 < (θ : ℝ) := by linarith
    have hhalf : (0 : ℝ) < ((⟨1 / 2, by norm_num⟩ : unitInterval) : ℝ) := by norm_num
    rw [swMean_of_one_le hN]
    refine (antitoneOn_singleWell_meanSwitchingTime hN hhalf hθ0 hθ).trans ?_
    rw [singleWell_meanSwitchingTime_eq hN hhalf, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  · simp [show N = 0 by omega]

private lemma aemeasurable_swMean_of_support_pos {μ : Measure unitInterval}
    (hsupp : Measure.support μ ⊆ {θ : unitInterval | 0 < (θ : ℝ)}) (N : ℕ) :
    AEMeasurable (swMean N) μ := by
  by_cases hN : 1 ≤ N
  · have hg : Measurable fun θ : unitInterval ↦ (N : ℝ) +
        2 * ∑ k ∈ Finset.Ico 1 N, ∑ j ∈ Finset.Icc 1 k, ((1 - (θ : ℝ)) / (θ : ℝ)) ^ j := by
      fun_prop
    refine hg.aemeasurable.congr ?_
    filter_upwards [Measure.support_mem_ae (μ := μ)] with θ hθ
    rw [swMean_of_one_le hN, singleWell_meanSwitchingTime_eq_sum hN (hsupp hθ)]
  · rw [show swMean N = fun _ ↦ 0 by ext θ; simp [show N = 0 by omega]]
    exact measurable_const.aemeasurable

/-- **Emerging dominance at `a* = inf supp(μ) ∈ (0, 1 / 2)` for the single-well SSERW**
(Section 3.4, line 917): when `supp(μ)` is nontrivial, bounded below by `aStar ∈ supp(μ)`, and
`0 < aStar < 1 / 2`, the asymptotic occupation measures concentrate on `δ_{a*}`. -/
theorem singleWell_emergingDominance_of_inf_support_lt_half (μ : Measure unitInterval)
    [IsProbabilityMeasure μ] (aStar : unitInterval)
    (ha0 : 0 < (aStar : ℝ)) (ha_half : (aStar : ℝ) < 1 / 2)
    (hmem : aStar ∈ Measure.support μ)
    (hsub : Measure.support μ ⊆ {θ : unitInterval | (aStar : ℝ) ≤ (θ : ℝ)})
    (hnontriv : (Measure.support μ).Nontrivial) :
    IsEmergingDominance μ swMean (fun _ : Fin 1 ↦ aStar) (fun _ ↦ 1) := by
  have hsupp_pos : Measure.support μ ⊆ {θ : unitInterval | 0 < (θ : ℝ)} :=
    fun θ hθ ↦ lt_of_lt_of_le ha0 (hsub hθ)
  have hm : ∀ᶠ N in atTop,
      AEMeasurable (swMean N) μ ∧ ∀ θ ∈ Measure.support μ, 0 < swMean N θ :=
    (eventually_ge_atTop 1).mono fun N hN ↦
      ⟨aemeasurable_swMean_of_support_pos hsupp_pos N,
        fun θ hθ ↦ lt_of_lt_of_le (Nat.cast_pos.mpr hN) (nat_le_swMean hN (hsupp_pos hθ))⟩
  have hunif : TendstoUniformlyOn (fun N ↦ scaledLogMean N (swMean N))
      singleWellLimitPotential atTop (Measure.support μ) := by
    refine ((tendstoUniformlyOn_singleWell_scaledLogMean ha0
      (ha_half.trans (by norm_num : (1 / 2 : ℝ) < 1))).mono hsub).congr ?_
    filter_upwards [eventually_ge_atTop 1] with N hN θ _
    split_ifs with h
    · congr 1; ext x; exact (swMean_of_one_le hN x).symm
    · exact absurd hN h
  refine emergingDominance_of_unique_max_on_support μ swMean singleWellLimitPotential
    hm hunif (continuousOn_singleWellLimitPotential.mono hsupp_pos) aStar hmem hnontriv ?_
  intro θ hθ hne
  have hlt_val : (aStar : ℝ) < (θ : ℝ) :=
    lt_of_le_of_ne (hsub hθ) (fun h ↦ hne (Subtype.ext h.symm))
  rw [singleWellLimitPotential_of_lt ha_half]
  by_cases hθ_lt : (θ : ℝ) < 1 / 2
  · rw [singleWellLimitPotential_of_lt hθ_lt]
    refine Real.log_lt_log (div_pos (by linarith) (hsupp_pos hθ)) ?_
    rw [div_lt_div_iff₀ (hsupp_pos hθ) ha0]; linarith
  · rw [singleWellLimitPotential_of_ge (not_lt.mp hθ_lt)]
    exact Real.log_pos ((one_lt_div ha0).mpr (by linarith))

/-- Real-valued limiting rescaled density `m̄(θ) = (2θ - 1)⁻¹` for `θ > 1 / 2` in the single-well
linear regime (defaulting to `0` on `θ ≤ 1 / 2`, Section 3.4 lines 921–925). -/
noncomputable def swLimitDensity (θ : unitInterval) : ℝ :=
  if (θ : ℝ) ≤ 1 / 2 then 0 else (2 * (θ : ℝ) - 1)⁻¹

theorem swLimitDensity_def (θ : unitInterval) :
    swLimitDensity θ = if (θ : ℝ) ≤ 1 / 2 then 0 else (2 * (θ : ℝ) - 1)⁻¹ := by rfl

@[grind =]
theorem swLimitDensity_of_le_half {θ : unitInterval} (hθ : (θ : ℝ) ≤ 1 / 2) :
    swLimitDensity θ = 0 := ite_eq_left_iff.mpr fun h ↦ absurd hθ h

@[grind =]
theorem swLimitDensity_of_gt_half {θ : unitInterval} (hθ : 1 / 2 < (θ : ℝ)) :
    swLimitDensity θ = (2 * (θ : ℝ) - 1)⁻¹ := ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hθ)

/-- Extended-nonnegative limiting rescaled density `m̄(θ) ∈ ℝ≥0∞` for the single-well SSERW (`⊤` on
`θ ≤ 1 / 2` and `ENNReal.ofReal ((2θ - 1)⁻¹)` on `θ > 1 / 2`, Section 3.4 lines 921–925). -/
noncomputable def swLimitDensityENNReal (θ : unitInterval) : ℝ≥0∞ :=
  if (θ : ℝ) < 1 / 2 then ⊤ else if (θ : ℝ) = 1 / 2 then ⊤
  else ENNReal.ofReal ((2 * (θ : ℝ) - 1)⁻¹)

theorem swLimitDensityENNReal_def (θ : unitInterval) :
    swLimitDensityENNReal θ = if (θ : ℝ) < 1 / 2 then ⊤
      else if (θ : ℝ) = 1 / 2 then ⊤ else ENNReal.ofReal ((2 * (θ : ℝ) - 1)⁻¹) := by rfl

@[grind =]
theorem swLimitDensityENNReal_of_le_half {θ : unitInterval} (hθ : (θ : ℝ) ≤ 1 / 2) :
    swLimitDensityENNReal θ = ⊤ := by
  rw [swLimitDensityENNReal_def]
  rcases lt_or_eq_of_le hθ with hlt | heq
  · exact ite_eq_left_iff.mpr fun h ↦ absurd hlt h
  · rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]

@[grind =]
theorem swLimitDensityENNReal_of_gt_half {θ : unitInterval} (hθ : 1 / 2 < (θ : ℝ)) :
    swLimitDensityENNReal θ = ENNReal.ofReal ((2 * (θ : ℝ) - 1)⁻¹) := by
  rw [swLimitDensityENNReal_def, ite_eq_right_iff.mpr (fun h ↦ by linarith),
    ite_eq_right_iff.mpr (fun h ↦ by linarith)]

private lemma swMean_div_nat_eq_sum {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval}
    (hθ0 : 0 < (θ : ℝ)) :
    swMean N θ / (N : ℝ) = 1 + 2 * ∑ j ∈ Finset.Ico 1 N,
      (1 - (j : ℝ) / (N : ℝ)) * ((1 - (θ : ℝ)) / (θ : ℝ)) ^ j := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set r : ℝ := (1 - (θ : ℝ)) / (θ : ℝ)
  have hdouble : ∀ M : ℕ, 1 ≤ M → ∑ k ∈ Finset.Ico 1 M, ∑ j ∈ Finset.Icc 1 k, r ^ j =
      ∑ j ∈ Finset.Ico 1 M, ((M : ℝ) - (j : ℝ)) * r ^ j := fun M hM ↦ by
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, ih, Finset.sum_Ico_succ_top (by omega : 1 ≤ m),
        show Finset.Icc 1 m = insert m (Finset.Ico 1 m) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega,
        Finset.sum_insert (by simp)]
      push_cast
      have hcomb : (∑ j ∈ Finset.Ico 1 m, ((m : ℝ) - (j : ℝ)) * r ^ j) +
          ∑ j ∈ Finset.Ico 1 m, r ^ j =
          ∑ j ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - (j : ℝ)) * r ^ j := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith [show ((m : ℝ) + 1 - (m : ℝ)) * r ^ m = r ^ m by ring]
  rw [swMean_of_one_le hN, singleWell_meanSwitchingTime_eq_sum hN hθ0, hdouble N hN,
    add_div, div_self hN_ne, mul_div_assoc, Finset.sum_div]
  congr 2; exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hN_ne]

/-- Monotonicity of `ENNReal.ofReal (swMean N θ / N)` for all `θ ∈ [1 / 2, 1]` (Section 3.4,
lines 921–925). -/
theorem monotone_swMean_div_of_ge_half {θ : unitInterval} (hθ : 1 / 2 ≤ (θ : ℝ)) :
    Monotone (fun N : ℕ ↦ ENNReal.ofReal (swMean N θ / (N : ℝ))) := by
  have hθ0 : 0 < (θ : ℝ) := by linarith
  refine monotone_nat_of_le_succ fun N ↦ ENNReal.ofReal_le_ofReal ?_
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
    rw [swMean_div_nat_eq_sum hN1 hθ0, swMean_div_nat_eq_sum (by omega : 1 ≤ N + 1) hθ0,
      Finset.sum_Ico_succ_top hN1]
    have hr_nn : 0 ≤ (1 - (θ : ℝ)) / (θ : ℝ) := div_nonneg (sub_nonneg.mpr θ.2.2) hθ0.le
    have hlast_nn : 0 ≤ (1 - (N : ℝ) / ((N + 1 : ℕ) : ℝ)) * ((1 - (θ : ℝ)) / (θ : ℝ)) ^ N :=
      mul_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr
        (by exact_mod_cast Nat.le_succ N))) (pow_nonneg hr_nn N)
    have hsum_le : ∑ j ∈ Finset.Ico 1 N,
        (1 - (j : ℝ) / (N : ℝ)) * ((1 - (θ : ℝ)) / (θ : ℝ)) ^ j ≤
        ∑ j ∈ Finset.Ico 1 N,
          (1 - (j : ℝ) / ((N + 1 : ℕ) : ℝ)) * ((1 - (θ : ℝ)) / (θ : ℝ)) ^ j :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
        (sub_le_sub_left (div_le_div_of_nonneg_left (Nat.cast_nonneg j)
          (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.le_succ N)) 1) (pow_nonneg hr_nn j)
    linarith

private lemma tendsto_swMean_div_real_of_gt_half {θ : unitInterval} (hθ : 1 / 2 < (θ : ℝ)) :
    Tendsto (fun N : ℕ ↦ swMean N θ / (N : ℝ)) atTop (𝓝 (swLimitDensity θ)) := by
  rw [swLimitDensity_of_gt_half hθ]
  have hθ0 : 0 < (θ : ℝ) := by linarith
  set r : ℝ := (1 - (θ : ℝ)) / (θ : ℝ)
  set c : ℝ := 2 * (θ : ℝ) * (1 - (θ : ℝ)) / (1 - 2 * (θ : ℝ)) ^ 2
  have hr_lim : Tendsto (fun N : ℕ ↦ r ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (sub_nonneg.mpr θ.2.2) hθ0.le)
      ((div_lt_one hθ0).mpr (by linarith))
  have hinv_lim : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun N : ℕ ↦ r ^ N - 1) atTop (𝓝 (-1)) := by
    simpa using hr_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have h2 : Tendsto (fun N : ℕ ↦ c * ((r ^ N - 1) * (N : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa using (h1.mul hinv_lim).const_mul c
  refine (by simpa using (tendsto_const_nhds (x := (2 * (θ : ℝ) - 1)⁻¹)).add h2 :
      Tendsto (fun N : ℕ ↦ (2 * (θ : ℝ) - 1)⁻¹ + c * ((r ^ N - 1) * (N : ℝ)⁻¹))
        atTop (𝓝 ((2 * (θ : ℝ) - 1)⁻¹))).congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  dsimp only
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [swMean_of_one_le hN, singleWell_meanSwitchingTime_eq_pow hN hθ0,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_gt hθ))]
  dsimp only [c, r]
  field_simp [hN_ne, (show 1 - 2 * (θ : ℝ) ≠ 0 by linarith),
    (show 2 * (θ : ℝ) - 1 ≠ 0 by linarith)]; ring

/-- Pointwise convergence of `ENNReal.ofReal (swMean N θ / N)` to `swLimitDensityENNReal θ` for
all `θ ∈ [1 / 2, 1]` (Section 3.4, lines 921–925). -/
theorem tendsto_swMean_div_of_ge_half {θ : unitInterval} (hθ : 1 / 2 ≤ (θ : ℝ)) :
    Tendsto (fun N : ℕ ↦ ENNReal.ofReal (swMean N θ / (N : ℝ)))
      atTop (𝓝 (swLimitDensityENNReal θ)) := by
  rcases eq_or_lt_of_le hθ with heq | hgt
  · rw [swLimitDensityENNReal_of_le_half (le_of_eq heq.symm)]
    refine (by simpa [ENNReal.ofReal_natCast] using ENNReal.tendsto_nat_nhds_top :
      Tendsto (fun N : ℕ ↦ ENNReal.ofReal (N : ℝ)) atTop (𝓝 ⊤)).congr'
      ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    dsimp only; rw [swMean_of_one_le hN, singleWell_meanSwitchingTime_eq hN (by linarith),
      ite_eq_left_iff.mpr (fun h ↦ absurd heq.symm h), sq,
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  · rw [swLimitDensityENNReal_of_gt_half hgt, ← swLimitDensity_of_gt_half hgt]
    exact (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_swMean_div_real_of_gt_half hgt)

private lemma ae_swMean_div_monotone_and_pos (μ : Measure unitInterval)
    (hsupp : Measure.support μ ⊆ {θ : unitInterval | 1 / 2 ≤ (θ : ℝ)})
    (hhalf0 : μ {⟨1 / 2, by norm_num⟩} = 0) :
    (∀ᵐ θ ∂μ, Monotone (fun N : ℕ ↦ swMean N θ / (N : ℝ))) ∧
      (∀ᵐ θ ∂μ, Tendsto (fun N : ℕ ↦ swMean N θ / (N : ℝ)) atTop (𝓝 (swLimitDensity θ))) ∧
      (∀ᵐ θ ∂μ, 0 < swLimitDensity θ) := by
  have hae_gt : ∀ᵐ (θ : unitInterval) ∂μ, 1 / 2 < (θ : ℝ) := by
    filter_upwards [Measure.support_mem_ae (μ := μ), compl_mem_ae_iff.mpr hhalf0] with θ hS hne
    exact lt_of_le_of_ne (hsupp hS) fun h ↦ hne (Subtype.ext h.symm)
  exact ⟨hae_gt.mono fun θ hgt j k hjk ↦
      (ENNReal.ofReal_le_ofReal_iff (div_nonneg (swMean_nonneg k θ) (Nat.cast_nonneg k))).mp
        (monotone_swMean_div_of_ge_half hgt.le hjk),
    hae_gt.mono fun _ hgt ↦ tendsto_swMean_div_real_of_gt_half hgt,
    hae_gt.mono fun θ hgt ↦ by rw [swLimitDensity_of_gt_half hgt]; exact inv_pos.mpr (by linarith)⟩

private lemma support_pos_of_support_ge_half {μ : Measure unitInterval}
    (hsupp : Measure.support μ ⊆ {θ : unitInterval | 1 / 2 ≤ (θ : ℝ)}) :
    Measure.support μ ⊆ {θ : unitInterval | 0 < (θ : ℝ)} :=
  fun θ hθ ↦ lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (hsupp hθ)

private lemma integrable_swMean_of_support_ge_half (μ : Measure unitInterval)
    [IsProbabilityMeasure μ]
    (hsupp : Measure.support μ ⊆ {θ : unitInterval | 1 / 2 ≤ (θ : ℝ)}) (N : ℕ) :
    Integrable (swMean N) μ := by
  have hm := aemeasurable_swMean_of_support_pos (support_pos_of_support_ge_half hsupp) N
  refine Integrable.of_bound hm.aestronglyMeasurable ((N : ℝ) ^ 2) ?_
  filter_upwards [Measure.support_mem_ae (μ := μ)] with θ hθ
  rw [Real.norm_eq_abs, abs_of_nonneg (swMean_nonneg N θ)]
  exact swMean_le_sq_of_ge_half N (hsupp hθ)

/-- **Setwise occupation convergence in the linear single-well regime** (Section 3.4, lines
928–938): when `supp(μ) ⊆ [1 / 2, 1]`, `μ {1 / 2} = 0`, and `swLimitDensity` is `μ`-integrable,
`(occupationMeasure μ (swMean N)).real A` converges to `(occupationMeasure μ swLimitDensity).real A`
for every measurable set `A`. -/
theorem singleWell_tendsto_occupationMeasure_of_integrable (μ : Measure unitInterval)
    [IsProbabilityMeasure μ]
    (hsupp : Measure.support μ ⊆ {θ : unitInterval | 1 / 2 ≤ (θ : ℝ)})
    (hhalf0 : μ {⟨1 / 2, by norm_num⟩} = 0)
    (hint : Integrable swLimitDensity μ) {A : Set unitInterval} (hA : MeasurableSet A) :
    Tendsto (fun N ↦ (occupationMeasure μ (swMean N)).real A) atTop
      (𝓝 ((occupationMeasure μ swLimitDensity).real A)) := by
  obtain ⟨hmono, htend, hpos⟩ := ae_swMean_div_monotone_and_pos μ hsupp hhalf0
  exact tendsto_occupationMeasure_of_monotone_div μ swMean (fun N ↦ (N : ℝ)) swLimitDensity
    ((eventually_ge_atTop 1).mono fun N hN ↦ Nat.cast_pos.mpr hN)
    (aemeasurable_swMean_of_support_pos (support_pos_of_support_ge_half hsupp))
    (fun N ↦ Eventually.of_forall (swMean_nonneg N)) hmono htend hpos hint hA

/-- **Weak occupation convergence in the linear single-well regime** (Section 3.4, lines 928–938):
when `supp(μ) ⊆ [1 / 2, 1]`, `μ {1 / 2} = 0`, and `swLimitDensity` is `μ`-integrable,
`occupationProbMeasure μ (swMean N)` converges weakly to
`occupationProbMeasure μ swLimitDensity`. -/
theorem singleWell_tendsto_occupationProbMeasure_of_integrable (μ : Measure unitInterval)
    [IsProbabilityMeasure μ]
    (hsupp : Measure.support μ ⊆ {θ : unitInterval | 1 / 2 ≤ (θ : ℝ)})
    (hhalf0 : μ {⟨1 / 2, by norm_num⟩} = 0)
    (hint : Integrable swLimitDensity μ) :
    Tendsto (fun N ↦ occupationProbMeasure μ (swMean N)) atTop
      (𝓝 (occupationProbMeasure μ swLimitDensity)) := by
  obtain ⟨hmono, htend, hpos⟩ := ae_swMean_div_monotone_and_pos μ hsupp hhalf0
  exact tendsto_occupationProbMeasure_of_monotone_div μ swMean (fun N ↦ (N : ℝ)) swLimitDensity
    ((eventually_ge_atTop 1).mono fun N hN ↦ Nat.cast_pos.mpr hN)
    (aemeasurable_swMean_of_support_pos (support_pos_of_support_ge_half hsupp))
    (fun N ↦ Eventually.of_forall (swMean_nonneg N)) hmono htend hpos hint

/-- **Absence of emerging dominance in the integrable linear single-well regime** (Section 3.4,
lines 934 & 938): when `supp(μ) ⊆ [1 / 2, 1]` is infinite, `μ {1 / 2} = 0`, and `swLimitDensity`
is `μ`-integrable, there is no emerging dominance. -/
theorem singleWell_not_isEmergingDominance_of_integrable (μ : Measure unitInterval)
    [IsProbabilityMeasure μ] (hsupp_inf : (Measure.support μ).Infinite)
    (hsupp : Measure.support μ ⊆ {θ : unitInterval | 1 / 2 ≤ (θ : ℝ)})
    (hhalf0 : μ ({⟨1 / 2, by norm_num⟩} : Set unitInterval) = 0)
    (hint : Integrable swLimitDensity μ)
    {K : ℕ} (θStar : Fin K → unitInterval) (w : Fin K → ℝ) :
    ¬ IsEmergingDominance μ swMean θStar w := by
  obtain ⟨hmono, htend, hpos⟩ := ae_swMean_div_monotone_and_pos μ hsupp hhalf0
  exact not_isEmergingDominance_of_monotone_div μ hsupp_inf swMean (fun N ↦ (N : ℝ))
    swLimitDensity ((eventually_ge_atTop 1).mono fun N hN ↦ Nat.cast_pos.mpr hN)
    (aemeasurable_swMean_of_support_pos (support_pos_of_support_ge_half hsupp))
    (fun N ↦ Eventually.of_forall (swMean_nonneg N)) hmono htend hpos hint θStar w

/-- **Automatic integrability and non-dominance when `a* = inf supp(μ) > 1 / 2`** (Section 3.4,
lines 928–934): when `supp(μ) ⊆ [a*, 1]` with `a* > 1 / 2`, `swLimitDensity` is automatically
`μ`-integrable and `μ {1 / 2} = 0`, so `occupationProbMeasure μ (swMean N)` converges weakly to
`occupationProbMeasure μ swLimitDensity` and (for infinite support) no emerging dominance occurs. -/
theorem singleWell_not_isEmergingDominance_of_inf_support_gt_half (μ : Measure unitInterval)
    [IsProbabilityMeasure μ] {aStar : ℝ} (ha : 1 / 2 < aStar)
    (hsupp : Measure.support μ ⊆ {θ : unitInterval | aStar ≤ (θ : ℝ)}) :
    Integrable swLimitDensity μ ∧
      Tendsto (fun N ↦ occupationProbMeasure μ (swMean N)) atTop
        (𝓝 (occupationProbMeasure μ swLimitDensity)) ∧
      ((Measure.support μ).Infinite →
        ∀ {K : ℕ} (θStar : Fin K → unitInterval) (w : Fin K → ℝ),
          ¬ IsEmergingDominance μ swMean θStar w) := by
  have hsupp_ge : Measure.support μ ⊆ {θ : unitInterval | 1 / 2 ≤ (θ : ℝ)} :=
    fun θ hθ ↦ ha.le.trans (hsupp hθ)
  have hhalf0 : μ ({⟨1 / 2, by norm_num⟩} : Set unitInterval) = 0 :=
    measure_mono_null (singleton_subset_iff.mpr fun h ↦ by
      have hle : aStar ≤ (1 / 2 : ℝ) := hsupp h; linarith)
      (Measure.support_mem_ae (μ := μ))
  have hm_meas : Measurable swLimitDensity := by
    rw [show swLimitDensity = fun θ : unitInterval ↦
        if (θ : ℝ) ≤ 1 / 2 then 0 else (2 * (θ : ℝ) - 1)⁻¹ from rfl]
    exact Measurable.ite (measurableSet_Iic.preimage continuous_subtype_val.measurable)
      measurable_const (by fun_prop)
  have hint : Integrable swLimitDensity μ := by
    refine Integrable.of_bound hm_meas.aestronglyMeasurable ((2 * aStar - 1)⁻¹) ?_
    filter_upwards [Measure.support_mem_ae (μ := μ)] with θ hθ
    have ha_le : aStar ≤ (θ : ℝ) := hsupp hθ
    have hgt : 1 / 2 < (θ : ℝ) := lt_of_lt_of_le ha ha_le
    rw [swLimitDensity_of_gt_half hgt, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
    exact inv_anti₀ (by linarith) (by linarith)
  refine ⟨hint, singleWell_tendsto_occupationProbMeasure_of_integrable μ hsupp_ge hhalf0 hint,
    fun hinf _ θStar w ↦
      singleWell_not_isEmergingDominance_of_integrable μ hinf hsupp_ge hhalf0 hint θStar w⟩

/-- **Emerging dominance at `1 / 2` in the single-well critical regime (`a* = 1 / 2`,
`∫⁻ m̄ dμ = ⊤`)** (Section 3.4, line 939): when `supp(μ) ⊆ [1 / 2, 1]` is nontrivial, `1 / 2 ∈
supp(μ)`, and `∫⁻ θ, swLimitDensityENNReal θ ∂μ = ⊤`, there is emerging dominance at `θ = 1 / 2`. -/
theorem singleWell_emergingDominance_of_lintegral_top (μ : Measure unitInterval)
    [IsProbabilityMeasure μ]
    (hsupp : Measure.support μ ⊆ {θ : unitInterval | 1 / 2 ≤ (θ : ℝ)})
    (hnontriv : (Measure.support μ).Nontrivial)
    (hhalf : (⟨1 / 2, by norm_num⟩ : unitInterval) ∈ Measure.support μ)
    (htop : ∫⁻ θ, swLimitDensityENNReal θ ∂μ = ⊤) :
    IsEmergingDominance μ swMean
      (fun _ : Fin 1 ↦ (⟨1 / 2, by norm_num⟩ : unitInterval)) (fun _ ↦ 1) := by
  let θHalf : unitInterval := ⟨1 / 2, by norm_num⟩
  have hcont : ContinuousOn swLimitDensityENNReal (Measure.support μ \ {θHalf}) := by
    refine (ContinuousOn.congr (s := {θ : unitInterval | 1 / 2 < (θ : ℝ)})
      (ENNReal.continuous_ofReal.comp_continuousOn
        (ContinuousOn.inv₀
          ((continuous_const.mul continuous_subtype_val).sub continuous_const).continuousOn
          fun θ (hθ : 1 / 2 < (θ : ℝ)) (h : 2 * (θ : ℝ) - 1 = 0) ↦ by linarith))
      fun θ hθ ↦ swLimitDensityENNReal_of_gt_half hθ).mono
      fun θ ⟨hS, hne⟩ ↦ lt_of_le_of_ne (hsupp hS) fun h ↦ hne (Subtype.ext h.symm)
  exact emergingDominance_of_monotone_div_lintegral_top μ swMean (fun N ↦ (N : ℝ))
    swLimitDensityENNReal ((eventually_ge_atTop 1).mono fun N hN ↦ Nat.cast_pos.mpr hN)
    (Eventually.of_forall fun N ↦ ⟨integrable_swMean_of_support_ge_half μ hsupp N,
      Eventually.of_forall (swMean_nonneg N)⟩)
    θHalf hhalf hnontriv (fun θ hθ ↦ monotone_swMean_div_of_ge_half (hsupp hθ))
    (fun θ hθ ↦ tendsto_swMean_div_of_ge_half (hsupp hθ)) hcont
    (fun θ hθ hne ↦ by
      rw [swLimitDensityENNReal_of_gt_half
        (lt_of_le_of_ne (hsupp hθ) fun h ↦ hne (Subtype.ext h.symm))]
      exact ENNReal.ofReal_lt_top) htop

end SingleWellDominance

/-! ### Section 3.4 & Section 5.3: Single-Well Metastability and Hitting-Time Cut-Off -/

section SingleWellMetastabilityAndCutoff

/-- **Theorem 6(i) single-well metastability (`\label{thm:metastabilitySW}`, Section 3.4 lines
949–952, proof Section 5.3 lines 2140–2173)**: for every `θ : unitInterval` with
`0 < (θ : ℝ) < 1 / 2`, the state `θ` is metastable (`IsMetastableState`) for the single-well SSERW
sequence `(N + 1)_{N ≥ 0}`. -/
theorem singleWell_isMetastableState {θ : unitInterval} (hθ0 : 0 < (θ : ℝ))
    (hθ_half : (θ : ℝ) < 1 / 2) :
    IsMetastableState (fun N ↦ singleWellKernel (Nat.succ_le_succ (Nat.zero_le N)))
      (fun N ↦ sserwOrigin (N + 1)) (fun N ↦ sserwBoundary (N + 1)) θ := by
  rw [isMetastableState_iff]
  have hd : 0 < 1 - 2 * (θ : ℝ) := by linarith
  set r : ℝ := (1 - (θ : ℝ)) / (θ : ℝ)
  have hr1 : 1 < r := (one_lt_div hθ0).mpr (by linarith)
  let κ : ∀ N, Kernel (sserwBox (N + 1)) (sserwBox (N + 1)) :=
    fun N ↦ envKernel (singleWellKernel (Nat.succ_le_succ (Nat.zero_le N))) θ
  let m : ℕ → ℝ := fun N ↦
    ((κ N).meanSetHittingTime (sserwBoundary (N + 1)) (sserwOrigin (N + 1))).toReal
  have hm_ge_pow : ∀ N : ℕ, 1 ≤ N → r ^ N ≤ m N := fun N hN1 ↦ by
    have hM : 1 ≤ N + 1 := Nat.succ_le_succ (Nat.zero_le N)
    rw [show m N = meanSwitchingTime (singleWellKernel hM)
          (sserwOrigin (N + 1)) (sserwBoundary (N + 1)) θ from
        (meanSwitchingTime_apply _ _ _ _).symm, singleWell_meanSwitchingTime_eq_sum hM hθ0]
    have h1 : r ^ N ≤ ∑ j ∈ Finset.Icc 1 N, r ^ j :=
      Finset.single_le_sum (fun j _ ↦ pow_nonneg (zero_le_one.trans hr1.le) j)
        (Finset.mem_Icc.mpr ⟨hN1, le_rfl⟩)
    have h2 : ∑ j ∈ Finset.Icc 1 N, r ^ j ≤
        ∑ k ∈ Finset.Ico 1 (N + 1), ∑ j ∈ Finset.Icc 1 k, r ^ j :=
      Finset.single_le_sum
        (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ pow_nonneg (zero_le_one.trans hr1.le) j)
        (Finset.mem_Ico.mpr ⟨hN1, Nat.lt_succ_self N⟩)
    linarith [Nat.cast_nonneg (α := ℝ) (N + 1), pow_nonneg (zero_le_one.trans hr1.le) N]
  have hm_top : Tendsto m atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop 1).mono hm_ge_pow)
      (tendsto_pow_atTop_atTop_of_one_lt hr1)
  have hBm : Tendsto (fun N : ℕ ↦ ((N : ℝ) / (1 - 2 * (θ : ℝ))) / m N) atTop (𝓝 0) := by
    have hdom : Tendsto (fun N : ℕ ↦ (1 - 2 * (θ : ℝ))⁻¹ * ((N : ℝ) ^ 1 / r ^ N)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_const_div_const_pow_of_one_lt 1 hr1).const_mul (1 - 2 * (θ : ℝ))⁻¹
    refine squeeze_zero' ((eventually_ge_atTop 1).mono fun N hN1 ↦
        div_nonneg (div_nonneg (Nat.cast_nonneg N) hd.le)
          ((pow_pos (zero_lt_one.trans hr1) N).le.trans (hm_ge_pow N hN1)))
      ((eventually_ge_atTop 1).mono fun N hN1 ↦ ?_) hdom
    rw [pow_one, div_eq_mul_inv (N : ℝ), mul_comm (N : ℝ), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (pow_pos (zero_lt_one.trans hr1) N)
        (hm_ge_pow N hN1)) (inv_nonneg.mpr hd.le)
  refine ProbabilityTheory.Kernel.isMetastableSeq_of_sup_meanSetHittingTime_div_tendsto_zero
    κ (fun N ↦ sserwOrigin (N + 1)) (fun N ↦ sserwBoundary (N + 1))
    (fun N ↦ notMem_sserwOrigin_sserwBoundary (Nat.succ_le_succ (Nat.zero_le N)))
    (fun _ ↦ MeasurableSet.of_discrete) (fun _ ↦ MeasurableSet.of_discrete) hm_top hBm
    (Eventually.of_forall fun N x hx ↦ ?_)
  let hM : 1 ≤ N + 1 := Nat.succ_le_succ (Nat.zero_le N)
  let U : Set (sserwBox (N + 1)) := sserwBoundary (N + 1) ∪ {sserwOrigin (N + 1)}
  let u : sserwBox (N + 1) → ℝ := fun y ↦ |((y : ℤ) : ℝ)| / (1 - 2 * (θ : ℝ))
  have hu_nn : ∀ y : sserwBox (N + 1), 0 ≤ u y := fun y ↦ div_nonneg (abs_nonneg _) hd.le
  have hstep : ∀ y ∉ U, 1 + ∫ z, u z ∂(κ N y) ≤ u y := fun y hy ↦ by
    have hy0 : (y : ℤ) ≠ 0 := fun h ↦
      hy (Or.inr (mem_singleton_iff.mpr (Subtype.ext (h.trans (coe_sserwOrigin (N + 1)).symm))))
    obtain ⟨hlo, hhi⟩ := box_interior_bounds (fun h ↦ hy (Or.inl h))
    change 1 + ∫ z, u z ∂(envKernel (singleWellKernel hM) θ y) ≤ u y
    rw [envKernel_apply, singleWellKernel_apply, integral_bernoulliMeasure]
    simp only [u, smul_eq_mul, coe_sserwStepRight_of_lt hM hhi, coe_sserwStepLeft_of_gt hM hlo,
      Int.cast_add, Int.cast_sub, Int.cast_one]
    have hd' : 1 - (θ : ℝ) * 2 ≠ 0 := by linarith
    rcases lt_or_gt_of_ne hy0 with hy_neg | hy_pos
    · rw [singleWellRightProb_of_le_zero hy_neg.le, unitInterval.coe_symm_eq,
        abs_of_nonpos
          (by linarith [show ((y : ℤ) : ℝ) ≤ -1 by exact_mod_cast (by omega : (y : ℤ) ≤ -1)]),
        abs_of_neg (by linarith [show ((y : ℤ) : ℝ) < 0 by exact_mod_cast hy_neg]),
        abs_of_neg (show ((y : ℤ) : ℝ) < 0 by exact_mod_cast hy_neg)]
      apply le_of_eq; field_simp [hd']; ring
    · rw [singleWellRightProb_of_one_le (by omega : 1 ≤ (y : ℤ)),
        abs_of_pos (by linarith [show (0 : ℝ) < (y : ℤ) by exact_mod_cast hy_pos]),
        abs_of_nonneg
          (by linarith [show (1 : ℝ) ≤ (y : ℤ) by exact_mod_cast (by omega : 1 ≤ (y : ℤ))]),
        abs_of_pos (show (0 : ℝ) < ((y : ℤ) : ℝ) by exact_mod_cast hy_pos)]
      apply le_of_eq; field_simp [hd']; ring
  rw [← ENNReal.ofReal_toReal (meanSetHittingTime_ne_top_of_superharmonic (κ N) hu_nn hstep x)]
  apply ENNReal.ofReal_le_ofReal
  refine (toReal_meanSetHittingTime_le_of_superharmonic (κ N) hu_nn hstep x).trans ?_
  obtain ⟨hlo, hhi⟩ := box_interior_bounds (fun h ↦ hx (Or.inl h))
  exact div_le_div_of_nonneg_right (abs_le.mpr
    ⟨by exact_mod_cast (by omega : -(N : ℤ) ≤ (x : ℤ)),
      by exact_mod_cast (by omega : (x : ℤ) ≤ (N : ℤ))⟩) hd.le

/-- **Theorem 6(ii) almost-sure hitting-time concentration (`\label{thm:metastabilitySW}`, Section
3.4 lines 953–956, proof Section 5.3 lines 2175–2183)**: for every `θ : unitInterval` with
`1 / 2 < (θ : ℝ)`, under the single-well random walk `singleWellZKernel θ` on `ℤ` started at `0`,
the first hitting time `τ_N` of `{-N, N}` satisfies `τ_N / swMean N θ → 1` almost surely as
`N → ∞`. -/
theorem singleWell_ae_hittingAfter_div_tendsto_one {θ : unitInterval} (hθ : 1 / 2 < (θ : ℝ)) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac (0 : ℤ)) (singleWellZKernel θ),
      Tendsto (fun N : ℕ ↦
        (ENat.toENNReal
          (hittingAfter (fun k w ↦ w k)
            {x : ℤ | x = -(N : ℤ) ∨ x = (N : ℤ)} 0 ω)).toReal / swMean N θ)
        atTop (𝓝 1) := by
  let stepZ : ℤ → Bool → ℤ := fun x b ↦
    if 1 ≤ x then (if b then x + 1 else x - 1) else (if b then x - 1 else x + 1)
  have hstep_map : ∀ x : ℤ,
      (bernoulliMeasure true false θ).map (stepZ x) = singleWellZKernel θ x := fun x ↦ by
    rw [map_bernoulliMeasure, singleWellZKernel_apply]
    by_cases hx : 1 ≤ x
    · simp [stepZ, hx]
    · simp only [stepZ, hx, ↓reduceIte, singleWellRightProb_of_le_zero (by omega : x ≤ 0)]
      exact bernoulliMeasure_swap_eq (x + 1) (x - 1) θ
  have hlaw := hasLaw_bernoulliChain_of_map θ (0 : ℤ) stepZ Measurable.of_discrete
    (singleWellZKernel θ) hstep_map
  let p : (ℕ → ℤ) → Prop := fun ω ↦
    Tendsto (fun N : ℕ ↦
      (ENat.toENNReal (hittingAfter (fun k w ↦ w k)
        {x : ℤ | x = -(N : ℤ) ∨ x = (N : ℤ)} 0 ω)).toReal / swMean N θ) atTop (𝓝 1)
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
  let ξ : ℕ → ℝ := fun k ↦ if u k then 1 else -1
  let Psum : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range n, ξ (i + 1)
  have hrad_step : ∀ n : ℕ, |(w (n + 1) : ℝ)| - |(w n : ℝ)| =
      if w n = 0 then 1 else ξ (n + 1) := fun n ↦ by
    rw [show w (n + 1) = stepZ (w n) (u (n + 1)) from randomizedChain_succ _ _ u n]
    dsimp only [stepZ, ξ]
    rcases lt_trichotomy (w n) 0 with hneg | hzero | hpos
    · simp only [show ¬ (1 ≤ w n) by omega, hneg.ne, ↓reduceIte]
      split_ifs
      · rw [Int.cast_sub, Int.cast_one, abs_of_neg (by exact_mod_cast (by omega : w n - 1 < 0)),
          abs_of_neg (by exact_mod_cast hneg)]; ring
      · rw [Int.cast_add, Int.cast_one, abs_of_nonpos (by exact_mod_cast (by omega : w n + 1 ≤ 0)),
          abs_of_neg (by exact_mod_cast hneg)]; ring
    · rw [hzero]; split_ifs <;> first | omega | simp
    · simp only [show 1 ≤ w n by omega, hpos.ne', ↓reduceIte]
      split_ifs
      · rw [Int.cast_add, Int.cast_one, abs_of_pos (by exact_mod_cast (by omega : 0 < w n + 1)),
          abs_of_pos (by exact_mod_cast hpos)]; ring
      · rw [Int.cast_sub, Int.cast_one, abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ w n - 1)),
          abs_of_pos (by exact_mod_cast hpos)]; ring
  have hlo_all : ∀ n : ℕ, Psum n ≤ |(w n : ℝ)| := fun n ↦ by
    induction n with
    | zero => simp [Psum, hw0]
    | succ n ih =>
      have hξ_le : ξ (n + 1) ≤ if w n = 0 then (1 : ℝ) else ξ (n + 1) := by
        split_ifs
        · dsimp only [ξ]; split_ifs <;> norm_num
        · exact le_rfl
      linarith [hrad_step n, Finset.sum_range_succ (fun i ↦ ξ (i + 1)) n]
  have hc : 0 < 2 * (θ : ℝ) - 1 := by linarith
  have hlo_lim : Tendsto (fun n : ℕ ↦ Psum n / (n : ℝ)) atTop (𝓝 (2 * (θ : ℝ) - 1)) :=
    hu.congr fun n ↦ inv_mul_eq_div (n : ℝ) (Psum n)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((tendsto_atTop_of_div_pos hc hlo_lim).eventually_ge_atTop 0)
  let C : ℝ := ∑ k ∈ Finset.range (N₀ + 1), |Psum k|
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ abs_nonneg (Psum i)
  have hP_lb : ∀ k : ℕ, -C ≤ Psum k := fun k ↦ by
    by_cases hk : N₀ ≤ k
    · linarith [hN₀ k hk]
    · linarith [Finset.single_le_sum (fun i _ ↦ abs_nonneg (Psum i))
        (Finset.mem_range.mpr (by omega : k < N₀ + 1)), neg_abs_le (Psum k)]
  have hhi_all : ∀ n : ℕ, |(w n : ℝ)| ≤ Psum n + C + 2 := fun n ↦ by
    induction n with
    | zero =>
      simp only [Psum, Finset.range_zero, Finset.sum_empty, hw0, Int.cast_zero, abs_zero]
      linarith
    | succ n ih =>
      have hst := hrad_step n
      have hsum : Psum (n + 1) = Psum n + ξ (n + 1) := Finset.sum_range_succ _ n
      by_cases hz : w n = 0
      · simp only [hz, Int.cast_zero, abs_zero, sub_zero, ↓reduceIte] at hst
        linarith [hP_lb (n + 1)]
      · simp only [hz, ↓reduceIte] at hst; linarith
  have hdrift : Tendsto (fun n : ℕ ↦ |(w n : ℝ)| / (n : ℝ)) atTop (𝓝 (2 * (θ : ℝ) - 1)) := by
    have hinv : Tendsto (fun n : ℕ ↦ (C + 2) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (C + 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim (by simpa using hlo_lim.add hinv)
      (Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right (hlo_all n) (Nat.cast_nonneg n))
      ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
    calc |(w n : ℝ)| / (n : ℝ) ≤ (Psum n + (C + 2)) / (n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith [hhi_all n]) (Nat.cast_nonneg n)
      _ = Psum n / (n : ℝ) + (C + 2) * (n : ℝ)⁻¹ := by rw [add_div, div_eq_mul_inv (C + 2)]
  have hm := tendsto_swMean_div_real_of_gt_half hθ
  rw [swLimitDensity_of_gt_half hθ] at hm
  exact tendsto_hittingAfter_div_of_unit_drift hw0 hw_step hc hdrift hm

/-- **Theorem 6(ii) hitting-time cut-off (`\label{thm:metastabilitySW}`, Section 3.4 lines
953–960)**: for every `θ : unitInterval` with `1 / 2 < (θ : ℝ)`, the state `θ` exhibits asymptotic
cut-off (`HasCutoffState`) for the single-well SSERW sequence `(N + 1)_{N ≥ 0}`. -/
theorem singleWell_hasCutoffState {θ : unitInterval} (hθ : 1 / 2 < (θ : ℝ)) :
    HasCutoffState (fun N ↦ singleWellKernel (Nat.succ_le_succ (Nat.zero_le N)))
      (fun N ↦ sserwOrigin (N + 1)) (fun N ↦ sserwBoundary (N + 1)) θ := by
  have hθ0 : 0 < (θ : ℝ) := by linarith
  rw [hasCutoffState_iff]
  refine hasHittingCutoffSeq_of_bernoulliCoupling θ
    (fun N ↦ envKernel (singleWellKernel (Nat.succ_le_succ (Nat.zero_le N))) θ)
    (singleWellZKernel θ)
    (fun N x b ↦ if 1 ≤ (x : ℤ) then
      if b then sserwStepRight (Nat.succ_le_succ (Nat.zero_le N)) x
      else sserwStepLeft (Nat.succ_le_succ (Nat.zero_le N)) x
    else
      if b then sserwStepLeft (Nat.succ_le_succ (Nat.zero_le N)) x
      else sserwStepRight (Nat.succ_le_succ (Nat.zero_le N)) x)
    (fun x b ↦ if 1 ≤ x then (if b then x + 1 else x - 1) else (if b then x - 1 else x + 1))
    (fun N x ↦ by
      rw [map_bernoulliMeasure, envKernel_apply, singleWellKernel_apply]
      by_cases hx : 1 ≤ (x : ℤ)
      · simp [hx]
      · simp only [hx, ↓reduceIte, singleWellRightProb_of_le_zero (by omega : (x : ℤ) ≤ 0)]
        exact bernoulliMeasure_swap_eq _ _ θ)
    (fun x ↦ by
      rw [map_bernoulliMeasure, singleWellZKernel_apply]
      by_cases hx : 1 ≤ x
      · simp [hx]
      · simp only [hx, ↓reduceIte, singleWellRightProb_of_le_zero (by omega : x ≤ 0)]
        exact bernoulliMeasure_swap_eq _ _ θ)
    (fun N x b hx ↦ by
      obtain ⟨hlo, hhi⟩ := box_interior_bounds hx
      split_ifs <;> simp [coe_sserwStepRight_of_lt (Nat.succ_le_succ (Nat.zero_le N)) hhi,
        coe_sserwStepLeft_of_gt (Nat.succ_le_succ (Nat.zero_le N)) hlo])
    (Eventually.of_forall fun N ↦ by
      have hM : 1 ≤ N + 1 := Nat.succ_le_succ (Nat.zero_le N)
      have hge := nat_le_swMean hM hθ0
      rw [swMean_of_one_le hM, meanSwitchingTime_apply] at hge
      exact lt_of_lt_of_le (by positivity) hge) ?_
  filter_upwards [singleWell_ae_hittingAfter_div_tendsto_one hθ] with ω hω
  refine (hω.comp (tendsto_add_atTop_nat 1)).congr fun N ↦ ?_
  dsimp only [Function.comp_def]
  rw [swMean_of_one_le (Nat.succ_le_succ (Nat.zero_le N)), meanSwitchingTime_apply]

end SingleWellMetastabilityAndCutoff

end Papers.arxiv_2010_13279
