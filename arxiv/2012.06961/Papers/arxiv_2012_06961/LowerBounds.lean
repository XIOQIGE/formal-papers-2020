module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashuo Jiang, Xiaocheng Li, Jiawei Zhang,
   "Online Stochastic Optimization with Wasserstein Based Non-stationarity", arXiv:2012.06961,
   https://arxiv.org/abs/2012.06961. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_06961.DualAndWasserstein
public import Papers.arxiv_2012_06961.InfiniteSupportLower

import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.OptimalTransport.Coupling

/-!
# Minimax Lower Bounds (`worstCase`, `prop:infinitesupportlower`, `newlowertheorem`, `lowertheorem`)

Establishes the two-scenario linear minimax lower bounds under full adversity, prior-estimate
Wasserstein deviation ambiguity (`ambiguitySetPrior`), and uninformative Wasserstein
non-stationarity ambiguity (`ambiguitySetUninf`), together with the stationary 3-point `Ω(√T)`
lower bound (`exists_stationary_sqrt_lower`), yielding the exact `Ω(max(√T, min(W_T, T)))`
minimax lower bounds for `arXiv:2012.06961`.

## Main declarations

* Two-scenario linear construction: `scenarioDelta`, `thetaMid`, `thetaHi`, `thetaLo`,
  `scenarioPrior`, `scenarioOne`, `scenarioTwo`, `scenarioOne_mem_ambiguitySetPrior`,
  `scenarioTwo_mem_ambiguitySetPrior`, `scenarioOne_mem_ambiguitySetUninf`,
  `scenarioTwo_mem_ambiguitySetUninf`, `max_expectedRegret_scenarios_ge`,
  `worstCaseRegret_ambiguitySetPrior_ge_min`, `worstCaseRegret_ambiguitySetUninf_ge_min`.
* Adversarial lower bound: `allProbProfiles`, `prop_worstCase`, `prop_worstCase_exists`.
* Stationary `Ω(√T)` lower bound and ambiguity-set minimax lower bounds:
  `stationary_mem_ambiguitySetPrior`, `stationary_mem_ambiguitySetUninf`,
  `exists_stationary_sqrt_lower`, `thm_newlowertheorem`, `thm_newlowertheorem_of_le`,
  `thm_lowertheorem`, `thm_lowertheorem_of_le`.

## Source correspondence

Formalizes Proposition `\ref{worstCase}` (Section 5.1 / Appendix C, lines 728–731 and 1686–1711),
Theorem `\ref{newlowertheorem}` (Section 4.1 / Appendix B, lines 586–589 and 1481–1512), and
Theorem `\ref{lowertheorem}` (Section 5.1 / Appendix C, lines 756–759 and 1713–1715) of
`arXiv:2012.06961`, re-exporting Proposition `\ref{prop:infinitesupportlower}` from
`Papers.arxiv_2012_06961.InfiniteSupportLower`.

## Formalization Notes

Under Assumption 1 (`|f| ≤ 1`), every policy has expected regret at most `2 T`
(`expectedRegret_le_two_mul`), so the `Ω(W_T)` lower bound in Theorems `\ref{newlowertheorem}` and
`\ref{lowertheorem}` holds unconditionally with `min W_T T` (and hence with `W_T` whenever
`W_T ≤ T`).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2012_06961

/-! ### 1. Two-Scenario Linear Construction and Budget Membership -/

/-- Clamped perturbation radius `δ = min W_T T / (2 T) ∈ [0, 1/2]` for the two-scenario
lower bound. -/
noncomputable def scenarioDelta (T : ℕ) (WT : ℝ) : ℝ :=
  max 0 (min (1 / 2) (min WT (T : ℝ) / (2 * (T : ℝ))))

lemma scenarioDelta_def (T : ℕ) (WT : ℝ) :
    scenarioDelta T WT = max 0 (min (1 / 2) (min WT (T : ℝ) / (2 * (T : ℝ)))) := by rfl

lemma scenarioDelta_nonneg (T : ℕ) (WT : ℝ) : 0 ≤ scenarioDelta T WT :=
  le_max_left _ _

lemma scenarioDelta_le_half (T : ℕ) (WT : ℝ) : scenarioDelta T WT ≤ 1 / 2 :=
  max_le (by norm_num) (min_le_left _ _)

lemma scenarioDelta_eq {T : ℕ} (hT : 2 ≤ T) {WT : ℝ} (hW : 0 ≤ WT) :
    scenarioDelta T WT = min WT (T : ℝ) / (2 * (T : ℝ)) := by
  have hT_pos : (0 : ℝ) < T := by positivity
  have hnn : 0 ≤ min WT (T : ℝ) / (2 * (T : ℝ)) :=
    div_nonneg (le_min hW hT_pos.le) (by positivity)
  have hle : min WT (T : ℝ) / (2 * (T : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [min_le_right WT (T : ℝ)]
  rw [scenarioDelta_def, min_eq_right hle, max_eq_right hnn]

/-- Midpoint parameter `θ_mid = 1/2 ∈ [0, 1]`. -/
noncomputable def thetaMid : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩

@[simp] lemma thetaMid_coe : (thetaMid : ℝ) = 1 / 2 := by rfl

/-- Upper-branch parameter `θ_hi = 1/2 + δ ∈ [0, 1]`. -/
noncomputable def thetaHi (T : ℕ) (WT : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨1 / 2 + scenarioDelta T WT, by
    constructor <;> linarith [scenarioDelta_nonneg T WT, scenarioDelta_le_half T WT]⟩

@[simp] lemma thetaHi_coe (T : ℕ) (WT : ℝ) :
    (thetaHi T WT : ℝ) = 1 / 2 + scenarioDelta T WT := by rfl

/-- Lower-branch parameter `θ_lo = 1/2 - δ ∈ [0, 1]`. -/
noncomputable def thetaLo (T : ℕ) (WT : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨1 / 2 - scenarioDelta T WT, by
    constructor <;> linarith [scenarioDelta_nonneg T WT, scenarioDelta_le_half T WT]⟩

@[simp] lemma thetaLo_coe (T : ℕ) (WT : ℝ) :
    (thetaLo T WT : ℝ) = 1 / 2 - scenarioDelta T WT := by rfl

private lemma dist_thetaHi_thetaMid (T : ℕ) (WT : ℝ) :
    dist (thetaHi T WT) thetaMid = scenarioDelta T WT := by
  rw [Subtype.dist_eq, Real.dist_eq, thetaHi_coe, thetaMid_coe, add_sub_cancel_left]
  exact abs_of_nonneg (scenarioDelta_nonneg T WT)

private lemma dist_thetaLo_thetaMid (T : ℕ) (WT : ℝ) :
    dist (thetaLo T WT) thetaMid = scenarioDelta T WT := by
  rw [Subtype.dist_eq, Real.dist_eq, thetaLo_coe, thetaMid_coe, sub_sub_cancel_left, abs_neg]
  exact abs_of_nonneg (scenarioDelta_nonneg T WT)

/-- Deterministic parameter trajectory for Scenario 1 (`θ_mid` then `θ_hi`). -/
noncomputable def scenarioPathOne (T : ℕ) (WT : ℝ) (t : Fin T) : Set.Icc (0 : ℝ) 1 :=
  if t.1 < T / 2 then thetaMid else thetaHi T WT

lemma scenarioPathOne_def (T : ℕ) (WT : ℝ) (t : Fin T) :
    scenarioPathOne T WT t = if t.1 < T / 2 then thetaMid else thetaHi T WT := by rfl

/-- Deterministic parameter trajectory for Scenario 2 (`θ_mid` then `θ_lo`). -/
noncomputable def scenarioPathTwo (T : ℕ) (WT : ℝ) (t : Fin T) : Set.Icc (0 : ℝ) 1 :=
  if t.1 < T / 2 then thetaMid else thetaLo T WT

lemma scenarioPathTwo_def (T : ℕ) (WT : ℝ) (t : Fin T) :
    scenarioPathTwo T WT t = if t.1 < T / 2 then thetaMid else thetaLo T WT := by rfl

/-- Constant point-mass prior `P̂_t = δ_{1/2}`. -/
noncomputable def scenarioPrior (T : ℕ) : Fin T → Measure (Set.Icc (0 : ℝ) 1) :=
  fun _ ↦ Measure.dirac thetaMid

lemma scenarioPrior_def (T : ℕ) :
    scenarioPrior T = fun _ ↦ Measure.dirac thetaMid := by rfl

/-- Point-mass distribution profile for Scenario 1. -/
noncomputable def scenarioOne (T : ℕ) (WT : ℝ) : Fin T → Measure (Set.Icc (0 : ℝ) 1) :=
  fun t ↦ Measure.dirac (scenarioPathOne T WT t)

lemma scenarioOne_def (T : ℕ) (WT : ℝ) :
    scenarioOne T WT = fun t ↦ Measure.dirac (scenarioPathOne T WT t) := by rfl

/-- Point-mass distribution profile for Scenario 2. -/
noncomputable def scenarioTwo (T : ℕ) (WT : ℝ) : Fin T → Measure (Set.Icc (0 : ℝ) 1) :=
  fun t ↦ Measure.dirac (scenarioPathTwo T WT t)

lemma scenarioTwo_def (T : ℕ) (WT : ℝ) :
    scenarioTwo T WT = fun t ↦ Measure.dirac (scenarioPathTwo T WT t) := by rfl

lemma isProbabilityMeasure_scenarioPrior (T : ℕ) (t : Fin T) :
    IsProbabilityMeasure (scenarioPrior T t) :=
  Measure.dirac.isProbabilityMeasure

lemma isProbabilityMeasure_scenarioOne (T : ℕ) (WT : ℝ) (t : Fin T) :
    IsProbabilityMeasure (scenarioOne T WT t) :=
  Measure.dirac.isProbabilityMeasure

lemma isProbabilityMeasure_scenarioTwo (T : ℕ) (WT : ℝ) (t : Fin T) :
    IsProbabilityMeasure (scenarioTwo T WT t) :=
  Measure.dirac.isProbabilityMeasure

private lemma card_fin_lt_half (T : ℕ) :
    (Finset.univ.filter fun t : Fin T ↦ t.1 < T / 2).card = T / 2 := by
  let f : Fin (T / 2) → Fin T := fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 (Nat.div_le_self T 2)⟩
  have hf_inj : Function.Injective f := fun a b hab ↦
    Fin.ext (by simpa [f] using congrArg Fin.val hab)
  have himg : Finset.univ.image f = Finset.univ.filter fun t : Fin T ↦ t.1 < T / 2 := by
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, f]
    constructor
    · rintro ⟨i, rfl⟩; exact i.2
    · intro ht; exact ⟨⟨t.1, ht⟩, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

private lemma card_fin_not_lt_half (T : ℕ) :
    (Finset.univ.filter fun t : Fin T ↦ ¬ (t.1 < T / 2)).card = T - T / 2 := by
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (p := fun t : Fin T ↦ t.1 < T / 2)
  rw [card_fin_lt_half, Finset.card_univ, Fintype.card_fin] at hpart
  omega

private lemma wbdb_twoPhase_le {T : ℕ} (hT : 2 ≤ T) {WT : ℝ} (hW : 0 ≤ WT)
    {θ₂ : Set.Icc (0 : ℝ) 1} (hdist : dist θ₂ thetaMid = scenarioDelta T WT) :
    wbdb (fun t : Fin T ↦ Measure.dirac (if t.1 < T / 2 then thetaMid else θ₂))
      (scenarioPrior T) ≤ WT := by
  rw [wbdb_def]
  have hterm : ∀ t : Fin T,
      wDist (Measure.dirac (if t.1 < T / 2 then thetaMid else θ₂)) (scenarioPrior T t) =
        if t.1 < T / 2 then 0 else scenarioDelta T WT := fun t ↦ by
    rw [scenarioPrior_def, wDist_dirac_dirac]
    split_ifs
    · exact dist_self _
    · exact hdist
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
    card_fin_not_lt_half, scenarioDelta_eq hT hW]
  have hT_pos : (0 : ℝ) < T := by positivity
  have hle_T : ((T - T / 2 : ℕ) : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr (Nat.sub_le T (T / 2))
  have hmin_nn : 0 ≤ min WT (T : ℝ) := le_min hW hT_pos.le
  calc ((T - T / 2 : ℕ) : ℝ) * (min WT (T : ℝ) / (2 * (T : ℝ)))
      ≤ (T : ℝ) * (min WT (T : ℝ) / (2 * (T : ℝ))) :=
        mul_le_mul_of_nonneg_right hle_T (div_nonneg hmin_nn (by positivity))
    _ = min WT (T : ℝ) / 2 := by field_simp [hT_pos.ne']
    _ ≤ WT := by linarith [min_le_left WT (T : ℝ)]

/-- Scenario 1 belongs to the prior-estimate ambiguity set `Ξ_P(W_T)`. -/
theorem scenarioOne_mem_ambiguitySetPrior {T : ℕ} (hT : 2 ≤ T) {WT : ℝ} (hW : 0 ≤ WT) :
    scenarioOne T WT ∈ ambiguitySetPrior (scenarioPrior T) WT :=
  mem_ambiguitySetPrior_iff.mpr ⟨isProbabilityMeasure_scenarioOne T WT,
    by rw [scenarioOne_def]; exact wbdb_twoPhase_le hT hW (dist_thetaHi_thetaMid T WT)⟩

/-- Scenario 2 belongs to the prior-estimate ambiguity set `Ξ_P(W_T)`. -/
theorem scenarioTwo_mem_ambiguitySetPrior {T : ℕ} (hT : 2 ≤ T) {WT : ℝ} (hW : 0 ≤ WT) :
    scenarioTwo T WT ∈ ambiguitySetPrior (scenarioPrior T) WT :=
  mem_ambiguitySetPrior_iff.mpr ⟨isProbabilityMeasure_scenarioTwo T WT,
    by rw [scenarioTwo_def]; exact wbdb_twoPhase_le hT hW (dist_thetaLo_thetaMid T WT)⟩

private lemma wDist_dirac_uniformMixture_dirac_le {T : ℕ} (hT : 0 < T)
    (H : Fin T → Set.Icc (0 : ℝ) 1) (a : Set.Icc (0 : ℝ) 1) :
    wDist (Measure.dirac a) (uniformMixture fun t ↦ Measure.dirac (H t)) ≤
      (T : ℝ)⁻¹ * ∑ s : Fin T, dist a (H s) := by
  let Q : Measure (Set.Icc (0 : ℝ) 1) := uniformMixture fun t ↦ Measure.dirac (H t)
  have : ∀ t : Fin T, IsProbabilityMeasure (Measure.dirac (H t)) :=
    fun _ ↦ Measure.dirac.isProbabilityMeasure
  have : IsProbabilityMeasure Q := isProbabilityMeasure_uniformMixture hT _
  have hprod : TauCeti.IsCoupling ((Measure.dirac a).prod Q) (Measure.dirac a) Q :=
    ⟨by simp [Measure.fst], by simp [Measure.snd]⟩
  have hd : Measurable fun z : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ edist z.1 z.2 :=
    lowerBound_assumptionOne.measurable_edist
  have hed : TauCeti.wassersteinEDist 1 (Measure.dirac a) Q ≤
      ENNReal.ofReal ((T : ℝ)⁻¹ * ∑ s : Fin T, dist a (H s)) := by
    calc TauCeti.wassersteinEDist 1 (Measure.dirac a) Q
        ≤ eLpNorm (fun z : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ edist z.1 z.2) 1
            ((Measure.dirac a).prod Q) := TauCeti.wassersteinEDist_le hprod 1
      _ = ∫⁻ z, edist z.1 z.2 ∂((Measure.dirac a).prod Q) := by
            simp [eLpNorm, eLpNorm', hd.aestronglyMeasurable]
      _ = ∫⁻ θ₁, ∫⁻ θ₂, edist θ₁ θ₂ ∂Q ∂(Measure.dirac a) :=
            lintegral_prod _ hd.aemeasurable
      _ = ∫⁻ θ₂, edist a θ₂ ∂Q :=
            lintegral_dirac' a hd.lintegral_prod_right'
      _ = (T : ℝ≥0∞)⁻¹ * ∑ s : Fin T, edist a (H s) := by
            dsimp only [Q]
            rw [uniformMixture_def, lintegral_smul_measure, lintegral_finsetSum_measure]
            congr 1
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            exact lintegral_dirac' (H s) (hd.comp (measurable_const.prodMk measurable_id))
      _ = ENNReal.ofReal ((T : ℝ)⁻¹ * ∑ s : Fin T, dist a (H s)) := by
            have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
            simp_rw [edist_dist]
            rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ dist_nonneg),
              ENNReal.ofReal_mul (inv_nonneg.mpr hT_pos.le),
              ENNReal.ofReal_inv_of_pos hT_pos, ENNReal.ofReal_natCast]
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
  rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
    (Finset.sum_nonneg fun _ _ ↦ dist_nonneg))] at htr
  rw [wDist_def]
  exact htr

private lemma wbnb_twoPhase_le {T : ℕ} (hT : 2 ≤ T) {WT : ℝ} (hW : 0 ≤ WT)
    {θ₂ : Set.Icc (0 : ℝ) 1} (hdist : dist θ₂ thetaMid = scenarioDelta T WT) :
    wbnb (fun t : Fin T ↦ Measure.dirac (if t.1 < T / 2 then thetaMid else θ₂)) ≤ WT := by
  let H : Fin T → Set.Icc (0 : ℝ) 1 := fun t ↦ if t.1 < T / 2 then thetaMid else θ₂
  let n₁ : ℕ := T / 2
  let n₂ : ℕ := T - T / 2
  have hn12 : (n₁ : ℝ) + (n₂ : ℝ) = (T : ℝ) := by
    have : n₁ + n₂ = T := Nat.add_sub_of_le (Nat.div_le_self T 2)
    exact_mod_cast this
  have hT_pos : (0 : ℝ) < T := by positivity
  have hterm : ∀ t : Fin T,
      wDist (Measure.dirac (H t)) (uniformMixture fun s ↦ Measure.dirac (H s)) ≤
        (T : ℝ)⁻¹ * (if t.1 < T / 2 then (n₂ : ℝ) * scenarioDelta T WT
          else (n₁ : ℝ) * scenarioDelta T WT) := fun t ↦ by
    refine (wDist_dirac_uniformMixture_dirac_le (by omega) H (H t)).trans_eq ?_
    congr 1
    dsimp only [H]
    split_ifs with ht
    · have hsum : ∑ s : Fin T, dist thetaMid (if s.1 < T / 2 then thetaMid else θ₂) =
          ∑ s : Fin T, if s.1 < T / 2 then (0 : ℝ) else scenarioDelta T WT := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        split_ifs
        · exact dist_self _
        · rw [dist_comm, hdist]
      rw [hsum, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
        card_fin_not_lt_half]
    · have hsum : ∑ s : Fin T, dist θ₂ (if s.1 < T / 2 then thetaMid else θ₂) =
          ∑ s : Fin T, if s.1 < T / 2 then scenarioDelta T WT else (0 : ℝ) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        split_ifs
        · exact hdist
        · exact dist_self _
      rw [hsum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        card_fin_lt_half]
  rw [wbnb_def]
  have hsum_le : ∑ t : Fin T,
      wDist (Measure.dirac (H t)) (uniformMixture fun s ↦ Measure.dirac (H s)) ≤
      (2 * (n₁ : ℝ) * (n₂ : ℝ) / (T : ℝ)) * scenarioDelta T WT := by
    calc ∑ t : Fin T,
          wDist (Measure.dirac (H t)) (uniformMixture fun s ↦ Measure.dirac (H s))
        ≤ ∑ t : Fin T, (T : ℝ)⁻¹ * (if t.1 < T / 2 then (n₂ : ℝ) * scenarioDelta T WT
            else (n₁ : ℝ) * scenarioDelta T WT) := Finset.sum_le_sum fun t _ ↦ hterm t
      _ = (T : ℝ)⁻¹ * ((n₁ : ℝ) * ((n₂ : ℝ) * scenarioDelta T WT) +
            (n₂ : ℝ) * ((n₁ : ℝ) * scenarioDelta T WT)) := by
          rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
            card_fin_lt_half, card_fin_not_lt_half, nsmul_eq_mul, nsmul_eq_mul]
      _ = (2 * (n₁ : ℝ) * (n₂ : ℝ) / (T : ℝ)) * scenarioDelta T WT := by ring
  have hquad : 2 * (n₁ : ℝ) * (n₂ : ℝ) / (T : ℝ) ≤ (T : ℝ) / 2 := by
    rw [div_le_div_iff₀ hT_pos (by norm_num)]
    nlinarith [sq_nonneg ((n₁ : ℝ) - (n₂ : ℝ))]
  calc ∑ t : Fin T, wDist (Measure.dirac (H t)) (uniformMixture fun s ↦ Measure.dirac (H s))
      ≤ (2 * (n₁ : ℝ) * (n₂ : ℝ) / (T : ℝ)) * scenarioDelta T WT := hsum_le
    _ ≤ ((T : ℝ) / 2) * scenarioDelta T WT :=
        mul_le_mul_of_nonneg_right hquad (scenarioDelta_nonneg T WT)
    _ = ((T : ℝ) / 2) * (min WT (T : ℝ) / (2 * (T : ℝ))) := by rw [scenarioDelta_eq hT hW]
    _ = min WT (T : ℝ) / 4 := by field_simp [hT_pos.ne']; ring
    _ ≤ WT := by linarith [min_le_left WT (T : ℝ), le_min hW hT_pos.le]

/-- Scenario 1 belongs to the uninformative ambiguity set `Ξ_U(W_T)`. -/
theorem scenarioOne_mem_ambiguitySetUninf {T : ℕ} (hT : 2 ≤ T) {WT : ℝ} (hW : 0 ≤ WT) :
    scenarioOne T WT ∈ ambiguitySetUninf WT :=
  mem_ambiguitySetUninf_iff.mpr ⟨isProbabilityMeasure_scenarioOne T WT,
    by rw [scenarioOne_def]; exact wbnb_twoPhase_le hT hW (dist_thetaHi_thetaMid T WT)⟩

/-- Scenario 2 belongs to the uninformative ambiguity set `Ξ_U(W_T)`. -/
theorem scenarioTwo_mem_ambiguitySetUninf {T : ℕ} (hT : 2 ≤ T) {WT : ℝ} (hW : 0 ≤ WT) :
    scenarioTwo T WT ∈ ambiguitySetUninf WT :=
  mem_ambiguitySetUninf_iff.mpr ⟨isProbabilityMeasure_scenarioTwo T WT,
    by rw [scenarioTwo_def]; exact wbnb_twoPhase_le hT hW (dist_thetaLo_thetaMid T WT)⟩

/-! ### 2. Two-Scenario Causal Regret Lower Bound and Proposition `worstCase` -/

private lemma measure_pi_dirac {T : ℕ} {Θ : Type*} [MeasurableSpace Θ] (H : Fin T → Θ) :
    Measure.pi (fun t : Fin T ↦ Measure.dirac (H t)) = Measure.dirac H := by
  classical
  have : ∀ t : Fin T, IsProbabilityMeasure (Measure.dirac (H t)) :=
    fun _ ↦ Measure.dirac.isProbabilityMeasure
  refine Measure.pi_eq (μ := fun t : Fin T ↦ Measure.dirac (H t)) fun s hs ↦ ?_
  rw [Measure.dirac_apply' H (MeasurableSet.univ_pi hs)]
  by_cases hmem : H ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem hmem, Pi.one_apply]
    symm
    refine Finset.prod_eq_one fun t _ ↦ ?_
    rw [Measure.dirac_apply' (H t) (hs t), Set.indicator_of_mem (hmem t (mem_univ t)), Pi.one_apply]
  · rw [Set.indicator_of_notMem hmem]
    simp only [Set.mem_pi, mem_univ, forall_true_left, not_forall] at hmem
    obtain ⟨t₀, ht₀⟩ := hmem
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ t₀) ?_
    rw [Measure.dirac_apply' (H t₀) (hs t₀), Set.indicator_of_notMem ht₀]

private lemma expectedRegret_dirac {T : ℕ} (H : Fin T → Set.Icc (0 : ℝ) 1)
    (π : CausalPolicy lowerX lowerG (halfCap T) (T := T)) :
    expectedRegret lowerX lowerF lowerG (halfCap T) (fun t ↦ Measure.dirac (H t)) π =
      offlineOptVal lowerX lowerF lowerG (halfCap T) H - policyReward lowerF H (π.act H) := by
  rw [expectedRegret_def, measure_pi_dirac]
  have hmeas : StronglyMeasurable fun H' : Fin T → Set.Icc (0 : ℝ) 1 ↦
      offlineOptVal lowerX lowerF lowerG (halfCap T) H' - policyReward lowerF H' (π.act H') :=
    ((measurable_offlineOptVal lowerBound_assumptionOne (halfCap_nonneg T)).sub
      (π.measurable_policyReward lowerBound_assumptionOne)).stronglyMeasurable
  exact integral_dirac' _ H hmeas

/-- **Two-scenario causal regret lower bound**: for every horizon `T ≥ 2`, budget `W_T ≥ 0`, and
causal online policy `π`, the larger of the expected regrets on `scenarioOne T WT` and
`scenarioTwo T WT` is at least `min W_T T / 12`. -/
theorem max_expectedRegret_scenarios_ge {T : ℕ} (hT : 2 ≤ T) {WT : ℝ} (hW : 0 ≤ WT)
    (π : CausalPolicy lowerX lowerG (halfCap T) (T := T)) :
    min WT (T : ℝ) / 12 ≤
      max (expectedRegret lowerX lowerF lowerG (halfCap T) (scenarioOne T WT) π)
        (expectedRegret lowerX lowerF lowerG (halfCap T) (scenarioTwo T WT) π) := by
  classical
  let cVal : ℕ := T / 2
  let δ : ℝ := scenarioDelta T WT
  have hδ_nn : 0 ≤ δ := scenarioDelta_nonneg T WT
  have hδ_le : δ ≤ 1 / 2 := scenarioDelta_le_half T WT
  have hδ_eq : δ = min WT (T : ℝ) / (2 * (T : ℝ)) := scenarioDelta_eq hT hW
  let H₁ := scenarioPathOne T WT
  let H₂ := scenarioPathTwo T WT
  let xs₁ := π.act H₁
  let xs₂ := π.act H₂
  have hcausal : ∀ t : Fin T, t.1 < cVal → xs₁ t = xs₂ t := fun t ht ↦
    π.causal t H₁ H₂ fun s hs ↦ by
      have hs' : s.1 < T / 2 := Nat.lt_of_le_of_lt hs ht
      simp only [H₁, H₂, scenarioPathOne_def, scenarioPathTwo_def, hs', ↓reduceIte]
  let A : Finset (Fin T) := Finset.univ.filter fun t : Fin T ↦ t.1 < cVal
  let B : Finset (Fin T) := Finset.univ.filter fun t : Fin T ↦ ¬ (t.1 < cVal)
  have hAB_disj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hAB_union : A ∪ B = Finset.univ := Finset.filter_union_filter_not_eq _ _
  have hA_card : A.card = cVal := card_fin_lt_half T
  let S : ℝ := ∑ t ∈ A, xs₁ t 0
  have hS_eq2 : ∑ t ∈ A, xs₂ t 0 = S :=
    Finset.sum_congr rfl fun t ht ↦ by rw [hcausal t (Finset.mem_filter.mp ht).2]
  let U₁ : ℝ := ∑ t ∈ B, xs₁ t 0
  let U₂ : ℝ := ∑ t ∈ B, xs₂ t 0
  have hS_nn : 0 ≤ S :=
    Finset.sum_nonneg fun t _ ↦ (mem_lowerX_iff.mp ((π.feasible H₁).mem_X t)).1
  have hU1_nn : 0 ≤ U₁ :=
    Finset.sum_nonneg fun t _ ↦ (mem_lowerX_iff.mp ((π.feasible H₁).mem_X t)).1
  have hU2_nn : 0 ≤ U₂ :=
    Finset.sum_nonneg fun t _ ↦ (mem_lowerX_iff.mp ((π.feasible H₂).mem_X t)).1
  have hcap1 : S + U₁ ≤ (cVal : ℝ) := by
    have h := (π.feasible H₁).sum_g_le 0
    simp only [lowerG_def, halfCap_def] at h
    rwa [← hAB_union, Finset.sum_union hAB_disj] at h
  have hcap2 : S + U₂ ≤ (cVal : ℝ) := by
    have h := (π.feasible H₂).sum_g_le 0
    simp only [lowerG_def, halfCap_def] at h
    rw [← hAB_union, Finset.sum_union hAB_disj, hS_eq2] at h
    exact h
  have hrew1 : policyReward lowerF H₁ xs₁ = (1 / 2) * S + (1 / 2 + δ) * U₁ := by
    rw [policyReward_def, ← hAB_union, Finset.sum_union hAB_disj]
    have h1 : ∑ t ∈ A, lowerF (xs₁ t) (H₁ t) = (1 / 2) * S := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht' : t.1 < T / 2 := (Finset.mem_filter.mp ht).2
      simp only [lowerF_def, H₁, scenarioPathOne_def, ht', ↓reduceIte, thetaMid_coe]
    have h2 : ∑ t ∈ B, lowerF (xs₁ t) (H₁ t) = (1 / 2 + δ) * U₁ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht' : ¬ (t.1 < T / 2) := (Finset.mem_filter.mp ht).2
      simp only [lowerF_def, H₁, scenarioPathOne_def, ht', ↓reduceIte, thetaHi_coe, δ]
    rw [h1, h2]
  have hrew2 : policyReward lowerF H₂ xs₂ = (1 / 2) * S + (1 / 2 - δ) * U₂ := by
    rw [policyReward_def, ← hAB_union, Finset.sum_union hAB_disj]
    have h1 : ∑ t ∈ A, lowerF (xs₂ t) (H₂ t) = (1 / 2) * S := by
      rw [← hS_eq2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht' : t.1 < T / 2 := (Finset.mem_filter.mp ht).2
      simp only [lowerF_def, H₂, scenarioPathTwo_def, ht', ↓reduceIte, thetaMid_coe]
    have h2 : ∑ t ∈ B, lowerF (xs₂ t) (H₂ t) = (1 / 2 - δ) * U₂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht' : ¬ (t.1 < T / 2) := (Finset.mem_filter.mp ht).2
      simp only [lowerF_def, H₂, scenarioPathTwo_def, ht', ↓reduceIte, thetaLo_coe, δ]
    rw [h1, h2]
  let B' : Finset (Fin T) := Finset.univ.filter fun t : Fin T ↦ cVal ≤ t.1 ∧ t.1 < 2 * cVal
  have hB'_card : B'.card = cVal := by
    let f : Fin cVal → Fin T := fun i ↦ ⟨cVal + i.1, by omega⟩
    have hf_inj : Function.Injective f := fun a b hab ↦ by
      have : cVal + a.1 = cVal + b.1 := congrArg Fin.val hab
      exact Fin.ext (by omega)
    have himg : Finset.univ.image f = B' := by
      ext t
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, B', f]
      constructor
      · rintro ⟨i, rfl⟩; dsimp; omega
      · rintro ⟨h1, h2⟩; exact ⟨⟨t.1 - cVal, by omega⟩, Fin.ext (by dsimp; omega)⟩
    rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  let y₁ : Fin T → Fin 1 → ℝ := fun t _ ↦ if t ∈ B' then 1 else 0
  have hfilt_B' : (Finset.univ.filter fun t : Fin T ↦ t ∈ B') = B' := by ext t; simp
  have hy1_feas : offlineFeasible lowerX lowerG (halfCap T) H₁ y₁ := by
    refine offlineFeasible_iff.mpr ⟨fun t ↦ ?_, fun _ ↦ ?_⟩
    · dsimp only [y₁]; split_ifs <;> simp
    · simp only [lowerG_def, halfCap_def, y₁, Finset.sum_boole, hfilt_B', hB'_card, cVal, le_rfl]
  have hopt1 : (1 / 2 + δ) * (cVal : ℝ) ≤ offlineOptVal lowerX lowerF lowerG (halfCap T) H₁ := by
    refine le_trans ?_ (offlineOptVal_ge_of_feasible lowerBound_assumptionOne hy1_feas)
    rw [policyReward_def]
    have hsum_full : ∑ t : Fin T, lowerF (y₁ t) (H₁ t) =
        ∑ t : Fin T, if t ∈ B' then (1 / 2 + δ) else 0 := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases ht : t ∈ B'
      · have hnot : ¬ (t.1 < T / 2) := by have := (Finset.mem_filter.mp ht).2.1; omega
        simp only [lowerF_def, y₁, ht, ↓reduceIte, H₁, scenarioPathOne_def, hnot, thetaHi_coe, δ,
          mul_one]
      · simp only [lowerF_def, y₁, ht, ↓reduceIte, mul_zero]
    rw [hsum_full, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      hfilt_B', hB'_card, mul_comm]
  let y₂ : Fin T → Fin 1 → ℝ := fun t _ ↦ if t ∈ A then 1 else 0
  have hfilt_A : (Finset.univ.filter fun t : Fin T ↦ t ∈ A) = A := by ext t; simp
  have hy2_feas : offlineFeasible lowerX lowerG (halfCap T) H₂ y₂ := by
    refine offlineFeasible_iff.mpr ⟨fun t ↦ ?_, fun _ ↦ ?_⟩
    · dsimp only [y₂]; split_ifs <;> simp
    · simp only [lowerG_def, halfCap_def, y₂, Finset.sum_boole, hfilt_A, hA_card, cVal, le_rfl]
  have hopt2 : (1 / 2) * (cVal : ℝ) ≤ offlineOptVal lowerX lowerF lowerG (halfCap T) H₂ := by
    refine le_trans ?_ (offlineOptVal_ge_of_feasible lowerBound_assumptionOne hy2_feas)
    rw [policyReward_def]
    have hsum_full : ∑ t : Fin T, lowerF (y₂ t) (H₂ t) =
        ∑ t : Fin T, if t ∈ A then (1 / 2 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases ht : t ∈ A
      · have ht' : t.1 < T / 2 := (Finset.mem_filter.mp ht).2
        simp only [lowerF_def, y₂, ht, ↓reduceIte, H₂, scenarioPathTwo_def, ht', thetaMid_coe,
          mul_one]
      · simp only [lowerF_def, y₂, ht, ↓reduceIte, mul_zero]
    rw [hsum_full, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      hfilt_A, hA_card, mul_comm]
  have hreg1 : δ * S ≤ expectedRegret lowerX lowerF lowerG (halfCap T) (scenarioOne T WT) π := by
    rw [scenarioOne_def, expectedRegret_dirac, hrew1]
    nlinarith
  have hreg2 :
      δ * ((cVal : ℝ) - S) ≤
        expectedRegret lowerX lowerF lowerG (halfCap T) (scenarioTwo T WT) π := by
    rw [scenarioTwo_def, expectedRegret_dirac, hrew2]
    nlinarith
  have hmax_ge : δ * (cVal : ℝ) / 2 ≤
      max (expectedRegret lowerX lowerF lowerG (halfCap T) (scenarioOne T WT) π)
        (expectedRegret lowerX lowerF lowerG (halfCap T) (scenarioTwo T WT) π) := by
    rcases le_total (δ * S) (δ * ((cVal : ℝ) - S)) with hle | hge
    · exact (by linarith : δ * (cVal : ℝ) / 2 ≤ δ * ((cVal : ℝ) - S)).trans
        (hreg2.trans (le_max_right _ _))
    · exact (by linarith : δ * (cVal : ℝ) / 2 ≤ δ * S).trans
        (hreg1.trans (le_max_left _ _))
  have hcVal_ge : (T : ℝ) / 3 ≤ (cVal : ℝ) := by
    have : T ≤ 3 * cVal := by omega
    have : (T : ℝ) ≤ 3 * (cVal : ℝ) := by exact_mod_cast this
    linarith
  have hT_pos : (0 : ℝ) < T := by positivity
  have hlb : min WT (T : ℝ) / 12 ≤ δ * (cVal : ℝ) / 2 := by
    calc min WT (T : ℝ) / 12
        = (min WT (T : ℝ) / (2 * (T : ℝ))) * ((T : ℝ) / 3) / 2 := by
          field_simp [hT_pos.ne']; ring
      _ = δ * ((T : ℝ) / 3) / 2 := by rw [hδ_eq]
      _ ≤ δ * (cVal : ℝ) / 2 := by
          have := mul_le_mul_of_nonneg_left hcVal_ge hδ_nn
          linarith
  exact hlb.trans hmax_ge

/-- Lower bound `min W_T T / 12` on worst-case regret over the prior ambiguity set `Ξ_P(W_T)`. -/
theorem worstCaseRegret_ambiguitySetPrior_ge_min {T : ℕ} (hT : 2 ≤ T) {WT : ℝ} (hW : 0 ≤ WT)
    (π : CausalPolicy lowerX lowerG (halfCap T) (T := T)) :
    min WT (T : ℝ) / 12 ≤
      worstCaseRegret lowerX lowerF lowerG (halfCap T)
        (ambiguitySetPrior (scenarioPrior T) WT) π := by
  have h1 := le_worstCaseRegret lowerBound_assumptionOne (halfCap_nonneg T)
    (fun _ hP ↦ (mem_ambiguitySetPrior_iff.mp hP).1)
    (scenarioOne_mem_ambiguitySetPrior hT hW) (π := π)
  have h2 := le_worstCaseRegret lowerBound_assumptionOne (halfCap_nonneg T)
    (fun _ hP ↦ (mem_ambiguitySetPrior_iff.mp hP).1)
    (scenarioTwo_mem_ambiguitySetPrior hT hW) (π := π)
  exact (max_expectedRegret_scenarios_ge hT hW π).trans (max_le h1 h2)

/-- Lower bound `min W_T T / 12` on worst-case regret over the uninformative ambiguity set
`Ξ_U(W_T)`. -/
theorem worstCaseRegret_ambiguitySetUninf_ge_min {T : ℕ} (hT : 2 ≤ T) {WT : ℝ} (hW : 0 ≤ WT)
    (π : CausalPolicy lowerX lowerG (halfCap T) (T := T)) :
    min WT (T : ℝ) / 12 ≤
      worstCaseRegret lowerX lowerF lowerG (halfCap T) (ambiguitySetUninf WT) π := by
  have h1 := le_worstCaseRegret lowerBound_assumptionOne (halfCap_nonneg T)
    (fun _ hP ↦ (mem_ambiguitySetUninf_iff.mp hP).1)
    (scenarioOne_mem_ambiguitySetUninf hT hW) (π := π)
  have h2 := le_worstCaseRegret lowerBound_assumptionOne (halfCap_nonneg T)
    (fun _ hP ↦ (mem_ambiguitySetUninf_iff.mp hP).1)
    (scenarioTwo_mem_ambiguitySetUninf hT hW) (π := π)
  exact (max_expectedRegret_scenarios_ge hT hW π).trans (max_le h1 h2)

/-- The fully adversarial ambiguity set consisting of all sequences of probability measures
`P_1, ..., P_T` on `Θ`. -/
def allProbProfiles (T : ℕ) (Θ : Type*) [MeasurableSpace Θ] : Set (Fin T → Measure Θ) :=
  {P | ∀ t, IsProbabilityMeasure (P t)}

lemma allProbProfiles_def (T : ℕ) (Θ : Type*) [MeasurableSpace Θ] :
    allProbProfiles T Θ = {P | ∀ t, IsProbabilityMeasure (P t)} := by rfl

@[simp]
lemma mem_allProbProfiles_iff {T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {P : Fin T → Measure Θ} :
    P ∈ allProbProfiles T Θ ↔ ∀ t, IsProbabilityMeasure (P t) := Iff.rfl

/-- **Proposition `worstCase`** (Section 5.1 / Appendix C): in the fully adversarial setting over
all sequences of probability distributions, every causal online policy incurs worst-case regret
at least `T / 12 = Ω(T)` on the 1-resource linear instance `(lowerX, lowerF, lowerG, halfCap T)`. -/
theorem prop_worstCase {T : ℕ} (hT : 2 ≤ T)
    (π : CausalPolicy lowerX lowerG (halfCap T) (T := T)) :
    (T : ℝ) / 12 ≤
      worstCaseRegret lowerX lowerF lowerG (halfCap T)
        (allProbProfiles T (Set.Icc (0 : ℝ) 1)) π := by
  have h1 := le_worstCaseRegret lowerBound_assumptionOne (halfCap_nonneg T)
    (fun _ hP ↦ mem_allProbProfiles_iff.mp hP)
    (mem_allProbProfiles_iff.mpr (isProbabilityMeasure_scenarioOne T (T : ℝ))) (π := π)
  have h2 := le_worstCaseRegret lowerBound_assumptionOne (halfCap_nonneg T)
    (fun _ hP ↦ mem_allProbProfiles_iff.mp hP)
    (mem_allProbProfiles_iff.mpr (isProbabilityMeasure_scenarioTwo T (T : ℝ))) (π := π)
  have hmax := max_expectedRegret_scenarios_ge hT (Nat.cast_nonneg T) π
  rw [min_self] at hmax
  exact hmax.trans (max_le h1 h2)

/-- Direct existential witness form of **Proposition `worstCase`**: for every `T ≥ 2` and every
causal policy `π`, there exists a sequence of probability distributions `P` achieving expected
regret at least `T / 12`. -/
theorem prop_worstCase_exists {T : ℕ} (hT : 2 ≤ T)
    (π : CausalPolicy lowerX lowerG (halfCap T) (T := T)) :
    ∃ P : Fin T → Measure (Set.Icc (0 : ℝ) 1),
      (∀ t, IsProbabilityMeasure (P t)) ∧
      (T : ℝ) / 12 ≤ expectedRegret lowerX lowerF lowerG (halfCap T) P π := by
  have hmax := max_expectedRegret_scenarios_ge hT (Nat.cast_nonneg T) π
  rw [min_self] at hmax
  rcases le_max_iff.mp hmax with h1 | h2
  · exact ⟨scenarioOne T (T : ℝ), isProbabilityMeasure_scenarioOne T (T : ℝ), h1⟩
  · exact ⟨scenarioTwo T (T : ℝ), isProbabilityMeasure_scenarioTwo T (T : ℝ), h2⟩

/-! ### 3. Stationary Membership and Theorems `newlowertheorem` and `lowertheorem` -/

/-- Any stationary distribution profile `(Q, ..., Q)` belongs to `Ξ_P(W_T)` centered at itself for
every `W_T ≥ 0`. -/
theorem stationary_mem_ambiguitySetPrior {T : ℕ} (Q : Measure (Set.Icc (0 : ℝ) 1))
    [IsProbabilityMeasure Q] {WT : ℝ} (hW : 0 ≤ WT) :
    (fun _ : Fin T ↦ Q) ∈ ambiguitySetPrior (fun _ : Fin T ↦ Q) WT := by
  refine mem_ambiguitySetPrior_iff.mpr ⟨fun _ ↦ inferInstance, ?_⟩
  rw [wbdb_def]
  simp [wDist_self lowerBound_assumptionOne, hW]

/-- Any stationary distribution profile `(Q, ..., Q)` with `T > 0` has zero WBNB and belongs to
`Ξ_U(W_T)` for every `W_T ≥ 0`. -/
theorem stationary_mem_ambiguitySetUninf {T : ℕ} (hT : 0 < T) (Q : Measure (Set.Icc (0 : ℝ) 1))
    [IsProbabilityMeasure Q] {WT : ℝ} (hW : 0 ≤ WT) :
    (fun _ : Fin T ↦ Q) ∈ ambiguitySetUninf WT := by
  refine mem_ambiguitySetUninf_iff.mpr ⟨fun _ ↦ inferInstance, ?_⟩
  have hmix : uniformMixture (fun _ : Fin T ↦ Q) = Q := by
    ext s _
    rw [uniformMixture_def]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, ← mul_assoc,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hT.ne') (ENNReal.natCast_ne_top T), one_mul]
  rw [wbnb_def]
  simp [hmix, wDist_self lowerBound_assumptionOne, hW]

/-! ### 4. Stationary 3-Point `Ω(√T)` Lower Bound -/

private noncomputable def threePtHi : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
private noncomputable def threePtLo : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩

private lemma threePtHi_ne_mid : threePtHi ≠ thetaMid := by
  intro h; have := congrArg Subtype.val h; norm_num [threePtHi, thetaMid_coe] at this

private lemma threePtHi_ne_lo : threePtHi ≠ threePtLo := by
  intro h; have := congrArg Subtype.val h; norm_num [threePtHi, threePtLo] at this

private lemma thetaMid_ne_lo : thetaMid ≠ threePtLo := by
  intro h; have := congrArg Subtype.val h; norm_num [thetaMid_coe, threePtLo] at this

private noncomputable def threePtMeasure (p₂ : ℝ) : Measure (Set.Icc (0 : ℝ) 1) :=
  ENNReal.ofReal (1 / 2 - 2 * p₂) • Measure.dirac threePtHi +
    ENNReal.ofReal p₂ • Measure.dirac thetaMid +
    ENNReal.ofReal (1 / 2 + p₂) • Measure.dirac threePtLo

private lemma isProbabilityMeasure_threePtMeasure {p₂ : ℝ} (hp0 : 0 ≤ p₂) (hp1 : p₂ ≤ 1 / 4) :
    IsProbabilityMeasure (threePtMeasure p₂) := by
  constructor
  simp only [threePtMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) hp0, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  have hsum : 1 / 2 - 2 * p₂ + p₂ + (1 / 2 + p₂) = 1 := by ring
  rw [hsum, ENNReal.ofReal_one]

private lemma threePtMeasure_real_hi {p₂ : ℝ} (hp1 : p₂ ≤ 1 / 4) :
    (threePtMeasure p₂).real {threePtHi} = 1 / 2 - 2 * p₂ := by
  simp only [threePtMeasure, Measure.real, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.singleton _)]
  rw [Set.indicator_of_mem rfl, Set.indicator_of_notMem threePtHi_ne_mid.symm,
    Set.indicator_of_notMem threePtHi_ne_lo.symm, Pi.one_apply, mul_one, mul_zero, mul_zero,
    add_zero, add_zero, ENNReal.toReal_ofReal (by linarith)]

private lemma threePtMeasure_real_mid {p₂ : ℝ} (hp0 : 0 ≤ p₂) :
    (threePtMeasure p₂).real {thetaMid} = p₂ := by
  simp only [threePtMeasure, Measure.real, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.singleton _)]
  rw [Set.indicator_of_notMem threePtHi_ne_mid, Set.indicator_of_mem rfl,
    Set.indicator_of_notMem thetaMid_ne_lo.symm, Pi.one_apply, mul_zero, mul_one, mul_zero,
    zero_add, add_zero, ENNReal.toReal_ofReal hp0]

private lemma threePtMeasure_real_hi_union_mid {p₂ : ℝ} (hp0 : 0 ≤ p₂) (hp1 : p₂ ≤ 1 / 4) :
    (threePtMeasure p₂).real ({threePtHi} ∪ {thetaMid}) = 1 / 2 - p₂ := by
  have : IsProbabilityMeasure (threePtMeasure p₂) := isProbabilityMeasure_threePtMeasure hp0 hp1
  rw [measureReal_union (Set.disjoint_singleton.mpr threePtHi_ne_mid) (MeasurableSet.singleton _),
    threePtMeasure_real_hi hp1, threePtMeasure_real_mid hp0]
  ring

private noncomputable def threePtSupp : Set (Set.Icc (0 : ℝ) 1) :=
  {threePtHi} ∪ {thetaMid} ∪ {threePtLo}

private lemma measurableSet_threePtSupp : MeasurableSet threePtSupp :=
  ((MeasurableSet.singleton _).union (MeasurableSet.singleton _)).union (MeasurableSet.singleton _)

private lemma threePtMeasure_supp {p₂ : ℝ} (hp0 : 0 ≤ p₂) (hp1 : p₂ ≤ 1 / 4) :
    threePtMeasure p₂ threePtSupp = 1 := by
  simp only [threePtMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ measurableSet_threePtSupp]
  have h1 : threePtHi ∈ threePtSupp := Or.inl (Or.inl rfl)
  have h2 : thetaMid ∈ threePtSupp := Or.inl (Or.inr rfl)
  have h3 : threePtLo ∈ threePtSupp := Or.inr rfl
  rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_mem h3]
  simp only [Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) hp0, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  have hsum : 1 / 2 - 2 * p₂ + p₂ + (1 / 2 + p₂) = 1 := by ring
  rw [hsum, ENNReal.ofReal_one]

private noncomputable def threePtGood (M : ℕ) (p₂ : ℝ) : Set (Fin M → Set.Icc (0 : ℝ) 1) :=
  (Set.univ.pi fun _ : Fin M ↦ threePtSupp) ∩
    ({h₁ | |∑ i : Fin M, ({threePtHi} : Set (Set.Icc (0 : ℝ) 1)).indicator
        (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i) - (M : ℝ) * (threePtMeasure p₂).real {threePtHi}| ≤
        √(M : ℝ)} ∩
      {h₁ | |∑ i : Fin M, ({thetaMid} : Set (Set.Icc (0 : ℝ) 1)).indicator
        (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i) - (M : ℝ) * (threePtMeasure p₂).real {thetaMid}| ≤
        (1 / 2) * (M : ℝ) * (threePtMeasure p₂).real {thetaMid}})

private lemma measurableSet_threePtGood (M : ℕ) (p₂ : ℝ) : MeasurableSet (threePtGood M p₂) :=
  (MeasurableSet.univ_pi fun _ ↦ measurableSet_threePtSupp).inter
    ((measurableSet_le (continuous_abs.measurable.comp ((Finset.measurable_sum Finset.univ
      fun i _ ↦ (measurable_const.indicator (MeasurableSet.singleton _)).comp
        (measurable_pi_apply i)).sub measurable_const)) measurable_const).inter
      (measurableSet_le (continuous_abs.measurable.comp ((Finset.measurable_sum Finset.univ
        fun i _ ↦ (measurable_const.indicator (MeasurableSet.singleton _)).comp
          (measurable_pi_apply i)).sub measurable_const)) measurable_const))

private noncomputable def threePtTail (N₂ : ℕ) (p₂ : ℝ) (S : Set (Set.Icc (0 : ℝ) 1)) (s : ℝ) :
    Set (Fin N₂ → Set.Icc (0 : ℝ) 1) :=
  (Set.univ.pi fun _ : Fin N₂ ↦ threePtSupp) ∩
    {h₂ | (√((N₂ : ℝ) * ((threePtMeasure p₂).real S * (1 - (threePtMeasure p₂).real S))))⁻¹ *
      ∑ j : Fin N₂, s * (S.indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₂ j) -
        (threePtMeasure p₂).real S) ≤ -20}

private lemma measurableSet_threePtTail (N₂ : ℕ) (p₂ : ℝ) {S : Set (Set.Icc (0 : ℝ) 1)}
    (hS : MeasurableSet S) (s : ℝ) : MeasurableSet (threePtTail N₂ p₂ S s) :=
  (MeasurableSet.univ_pi fun _ ↦ measurableSet_threePtSupp).inter
    (measurableSet_le (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (((measurable_const.indicator hS).comp
        (measurable_pi_apply j)).sub measurable_const))) measurable_const)

private noncomputable def threePtFirstAct {T M N₂ : ℕ} (hMN : M + N₂ = T)
    (π : CausalPolicy lowerX lowerG (halfCap T) (T := T)) (h₁ : Fin M → Set.Icc (0 : ℝ) 1) : ℝ :=
  ∑ i : Fin M, ({thetaMid} : Set (Set.Icc (0 : ℝ) 1)).indicator
      (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i) *
    (π.act (splitMerge hMN (h₁, fun _ ↦ infSuppAtom 0)) ⟨i.1, by omega⟩) 0

private lemma measurable_threePtFirstAct {T M N₂ : ℕ} (hMN : M + N₂ = T)
    (π : CausalPolicy lowerX lowerG (halfCap T) (T := T)) :
    Measurable (threePtFirstAct hMN π) :=
  Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_const.indicator (MeasurableSet.singleton _)).comp (measurable_pi_apply i)).mul
      ((measurable_pi_apply 0).comp ((π.measurable_act ⟨i.1, by omega⟩).comp
        ((measurable_splitMerge hMN).comp (measurable_id.prodMk measurable_const))))

private lemma threePtGood_prob_ge {M : ℕ} (hM : 0 < M) {p₂ : ℝ} (hp0 : 0 < p₂) (hp1 : p₂ ≤ 1 / 4)
    (hMp2 : (16 : ℝ) ≤ (M : ℝ) * p₂) :
    (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin M ↦ threePtMeasure p₂).real (threePtGood M p₂) := by
  have : IsProbabilityMeasure (threePtMeasure p₂) := isProbabilityMeasure_threePtMeasure hp0.le hp1
  let Q := threePtMeasure p₂
  let μ₁ : Measure (Fin M → Set.Icc (0 : ℝ) 1) := Measure.pi fun _ ↦ Q
  let p₁ : ℝ := Q.real {threePtHi}
  let G_s : Set (Fin M → Set.Icc (0 : ℝ) 1) := Set.univ.pi fun _ ↦ threePtSupp
  let G_1 : Set (Fin M → Set.Icc (0 : ℝ) 1) :=
    {h₁ | |∑ i : Fin M, ({threePtHi} : Set (Set.Icc (0 : ℝ) 1)).indicator
      (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i) - (M : ℝ) * p₁| ≤ √(M : ℝ)}
  let G_2 : Set (Fin M → Set.Icc (0 : ℝ) 1) :=
    {h₁ | |∑ i : Fin M, ({thetaMid} : Set (Set.Icc (0 : ℝ) 1)).indicator
      (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i) - (M : ℝ) * Q.real {thetaMid}| ≤
      (1 / 2) * (M : ℝ) * Q.real {thetaMid}}
  have hGs_m : MeasurableSet G_s := MeasurableSet.univ_pi fun _ ↦ measurableSet_threePtSupp
  have hsupp : μ₁.real G_sᶜ = 0 := by
    rw [probReal_compl_eq_one_sub hGs_m, Measure.real, Measure.pi_pi]
    simp [Q, threePtMeasure_supp hp0.le hp1]
  have hz1 : μ₁.real G_1ᶜ ≤ 1 / 4 := by
    have hsub : G_1ᶜ ⊆ {h₁ | √(M : ℝ) ≤ |∑ i : Fin M,
        ({threePtHi} : Set (Set.Icc (0 : ℝ) 1)).indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i) -
          (M : ℝ) * p₁|} := fun h₁ hh₁ ↦ by
      simp only [G_1, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hh₁ ⊢; exact hh₁.le
    have hcheb := binomial_chebyshev_bound Q (MeasurableSet.singleton threePtHi) M
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM))
    refine (measureReal_mono hsub).trans (hcheb.trans ?_)
    rw [Real.sq_sqrt (Nat.cast_nonneg M), mul_assoc,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hM.ne')]
    nlinarith [sq_nonneg (p₁ - 1 / 2)]
  have hz2 : μ₁.real G_2ᶜ ≤ 1 / 4 := by
    have hp2_eq : Q.real {thetaMid} = p₂ := threePtMeasure_real_mid hp0.le
    have hsub : G_2ᶜ ⊆ {h₁ | (1 / 2) * (M : ℝ) * Q.real {thetaMid} ≤ |∑ i : Fin M,
        ({thetaMid} : Set (Set.Icc (0 : ℝ) 1)).indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i) -
          (M : ℝ) * Q.real {thetaMid}|} := fun h₁ hh₁ ↦ by
      simp only [G_2, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hh₁ ⊢; exact hh₁.le
    have hcheb := binomial_chebyshev_bound Q (MeasurableSet.singleton thetaMid) M
      (show 0 < (1 / 2) * (M : ℝ) * Q.real {thetaMid} by rw [hp2_eq]; positivity)
    refine (measureReal_mono hsub).trans (hcheb.trans ?_)
    rw [hp2_eq]
    have hnum : (M : ℝ) * p₂ * (1 - p₂) ≤ (M : ℝ) * p₂ := by nlinarith
    have hdiv : (M : ℝ) * p₂ / ((1 / 2 : ℝ) * (M : ℝ) * p₂) ^ 2 = 4 / ((M : ℝ) * p₂) := by
      have hne : (M : ℝ) * p₂ ≠ 0 := by positivity
      field_simp [hne]; ring
    calc (M : ℝ) * p₂ * (1 - p₂) / ((1 / 2 : ℝ) * (M : ℝ) * p₂) ^ 2
        ≤ (M : ℝ) * p₂ / ((1 / 2 : ℝ) * (M : ℝ) * p₂) ^ 2 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = 4 / ((M : ℝ) * p₂) := hdiv
      _ ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hcompl : (threePtGood M p₂)ᶜ = G_sᶜ ∪ (G_1ᶜ ∪ G_2ᶜ) := by
    simp [threePtGood, G_s, G_1, G_2, Q, p₁]
  have hu : μ₁.real (threePtGood M p₂)ᶜ ≤ μ₁.real G_sᶜ + (μ₁.real G_1ᶜ + μ₁.real G_2ᶜ) := by
    rw [hcompl]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))
  linarith [probReal_compl_eq_one_sub (measurableSet_threePtGood M p₂) (μ := μ₁)]

private lemma threePtTail_prob_ge {N₂ : ℕ} (hN2 : 1 ≤ N₂) {p₂ : ℝ} (hp0 : 0 ≤ p₂) (hp1 : p₂ ≤ 1 / 4)
    {S : Set (Set.Icc (0 : ℝ) 1)} (hS : MeasurableSet S)
    (hp_lo : (1 / 4 : ℝ) ≤ (threePtMeasure p₂).real S)
    (hp_hi : (threePtMeasure p₂).real S ≤ 1 / 2) {s : ℝ} (hs : |s| = 1)
    {α : ℝ} (hα : α = cdf (gaussianReal 0 1) (-20)) (herr : 729 / √(N₂ : ℝ) ≤ α / 2) :
    α / 2 ≤ (Measure.pi fun _ : Fin N₂ ↦ threePtMeasure p₂).real (threePtTail N₂ p₂ S s) := by
  classical
  have : IsProbabilityMeasure (threePtMeasure p₂) := isProbabilityMeasure_threePtMeasure hp0 hp1
  let Q := threePtMeasure p₂
  let μ₂ : Measure (Fin N₂ → Set.Icc (0 : ℝ) 1) := Measure.pi fun _ ↦ Q
  let G_s : Set (Fin N₂ → Set.Icc (0 : ℝ) 1) := Set.univ.pi fun _ ↦ threePtSupp
  let E_raw : Set (Fin N₂ → Set.Icc (0 : ℝ) 1) :=
    {h₂ | (√((N₂ : ℝ) * (Q.real S * (1 - Q.real S))))⁻¹ *
      ∑ j : Fin N₂, s * (S.indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₂ j) - Q.real S) ≤ -20}
  have hGs_m : MeasurableSet G_s := MeasurableSet.univ_pi fun _ ↦ measurableSet_threePtSupp
  have hsupp : μ₂.real G_sᶜ = 0 := by
    rw [probReal_compl_eq_one_sub hGs_m, Measure.real, Measure.pi_pi]
    simp [Q, threePtMeasure_supp hp0 hp1]
  have hbe := bernoulli_berryEsseen_tail Q hS hp_lo hp_hi hN2 hs (-20)
  have hsub : E_raw ⊆ threePtTail N₂ p₂ S s ∪ G_sᶜ := fun h₂ hh₂ ↦
    if hg : h₂ ∈ G_s then Or.inl ⟨hg, hh₂⟩ else Or.inr hg
  have hdiff := (measureReal_mono (μ := μ₂) hsub).trans (measureReal_union_le _ _)
  linarith

private lemma threePt_partition {T : ℕ} {H : Fin T → Set.Icc (0 : ℝ) 1}
    (hsupp : ∀ t, H t ∈ threePtSupp)
    [DecidablePred fun t : Fin T ↦ H t ∈ ({threePtHi} : Set (Set.Icc (0 : ℝ) 1))]
    [DecidablePred fun t : Fin T ↦ H t ∈ ({thetaMid} : Set (Set.Icc (0 : ℝ) 1))]
    [DecidablePred fun t : Fin T ↦ H t ∈ ({threePtLo} : Set (Set.Icc (0 : ℝ) 1))] :
    let T₁ := Finset.univ.filter fun t : Fin T ↦ H t ∈ ({threePtHi} : Set (Set.Icc (0 : ℝ) 1))
    let T₂ := Finset.univ.filter fun t : Fin T ↦ H t ∈ ({thetaMid} : Set (Set.Icc (0 : ℝ) 1))
    let T₃ := Finset.univ.filter fun t : Fin T ↦ H t ∈ ({threePtLo} : Set (Set.Icc (0 : ℝ) 1))
    T₁ ∪ T₂ ∪ T₃ = Finset.univ ∧ Disjoint T₁ T₂ ∧ Disjoint T₁ T₃ ∧ Disjoint T₂ T₃ ∧
      (∀ t ∈ T₁, (1 : ℝ) ≤ (H t).1) ∧ (∀ t ∈ T₂, (H t).1 = 1 / 2) ∧
      (∀ t ∈ T₃, (H t).1 ≤ 0) := by
  intro T₁ T₂ T₃
  have hd12 : Disjoint T₁ T₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
    threePtHi_ne_mid ((Set.mem_singleton_iff.mp h1).symm.trans (Set.mem_singleton_iff.mp h2))
  have hd13 : Disjoint T₁ T₃ := Finset.disjoint_filter.mpr fun _ _ h1 h3 ↦
    threePtHi_ne_lo ((Set.mem_singleton_iff.mp h1).symm.trans (Set.mem_singleton_iff.mp h3))
  have hd23 : Disjoint T₂ T₃ := Finset.disjoint_filter.mpr fun _ _ h2 h3 ↦
    thetaMid_ne_lo ((Set.mem_singleton_iff.mp h2).symm.trans (Set.mem_singleton_iff.mp h3))
  have hcov : T₁ ∪ T₂ ∪ T₃ = Finset.univ := by
    ext t
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, T₁, T₂, T₃]
    exact hsupp t
  refine ⟨hcov, hd12, hd13, hd23, ?_, ?_, ?_⟩
  · intro t ht; rw [Set.mem_singleton_iff.mp (Finset.mem_filter.mp ht).2]; rfl
  · intro t ht; rw [Set.mem_singleton_iff.mp (Finset.mem_filter.mp ht).2]; exact thetaMid_coe
  · intro t ht; rw [Set.mem_singleton_iff.mp (Finset.mem_filter.mp ht).2]; rfl

private lemma threePt_regret_high {T M N₂ : ℕ} (hM_eq : M = T / 2) (hMN : M + N₂ = T)
    (hT : 64 ≤ T) (π : CausalPolicy lowerX lowerG (halfCap T) (T := T))
    {h₁ : Fin M → Set.Icc (0 : ℝ) 1} {h₂ : Fin N₂ → Set.Icc (0 : ℝ) 1}
    (hh1 : h₁ ∈ threePtGood M (1 / √(T : ℝ)))
    (hh4 : (∑ i : Fin M, ({thetaMid} : Set (Set.Icc (0 : ℝ) 1)).indicator
        (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i)) / 2 ≤ threePtFirstAct hMN π h₁)
    (hh2 : h₂ ∈ threePtTail N₂ (1 / √(T : ℝ)) {threePtHi} (-1)) :
    (1 / 8 : ℝ) * (M : ℝ) * (1 / √(T : ℝ)) ≤
      offlineOptVal lowerX lowerF lowerG (halfCap T) (splitMerge hMN (h₁, h₂)) -
        policyReward lowerF (splitMerge hMN (h₁, h₂)) (π.act (splitMerge hMN (h₁, h₂))) := by
  classical
  let p₂ : ℝ := 1 / √(T : ℝ)
  have hT_pos : (0 : ℝ) < T := by positivity
  have hsqrtT_ge : (8 : ℝ) ≤ √(T : ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hT)
  have hsqrtT_pos : 0 < √(T : ℝ) := by linarith
  have hp2_pos : 0 < p₂ := by positivity
  have hp2_le : p₂ ≤ 1 / 8 := by
    dsimp only [p₂]; rw [div_le_div_iff₀ hsqrtT_pos (by norm_num)]; linarith
  rcases hh1 with ⟨hsupp1, hz1, hz2⟩
  rcases hh2 with ⟨hsupp2, hhigh⟩
  simp only [Set.mem_ofPred_eq] at hz1 hz2 hhigh
  let H := splitMerge hMN (h₁, h₂)
  have hH_supp (t : Fin T) : H t ∈ threePtSupp := by
    dsimp only [H]
    by_cases ht : t.1 < M
    · rw [splitMerge_lt hMN (h₁, h₂) ht]; exact hsupp1 ⟨t.1, ht⟩ (mem_univ _)
    · rw [splitMerge_ge hMN (h₁, h₂) ht]; exact hsupp2 ⟨t.1 - M, by omega⟩ (mem_univ _)
  obtain ⟨hcov, hd12, hd13, hd23, hH1, hH2, hH3⟩ := threePt_partition hH_supp
  have hMN_r : (M : ℝ) + (N₂ : ℝ) = (T : ℝ) := by exact_mod_cast hMN
  have hM_le_half : (M : ℝ) ≤ (T : ℝ) / 2 := by
    have : 2 * (M : ℝ) ≤ (T : ℝ) := by exact_mod_cast (hM_eq ▸ Nat.mul_div_le T 2)
    linarith
  have hN2_ge_half : (T : ℝ) / 2 ≤ (N₂ : ℝ) := by linarith
  let p₁ : ℝ := (threePtMeasure p₂).real {threePtHi}
  have hp1_eq : p₁ = 1 / 2 - 2 * p₂ := threePtMeasure_real_hi (by linarith)
  have hp2_eq : (threePtMeasure p₂).real {thetaMid} = p₂ := threePtMeasure_real_mid hp2_pos.le
  have hsqrtB1 := sqrt_half_var_ge hT_pos hN2_ge_half (by linarith : (1 / 4 : ℝ) ≤ p₁)
    (by linarith : p₁ ≤ 1 / 2)
  have hB1_pos : 0 < √((N₂ : ℝ) * (p₁ * (1 - p₁))) := by linarith
  have hsum2 : (N₂ : ℝ) * p₁ + 5 * √(T : ℝ) ≤
      ∑ j : Fin N₂, ({threePtHi} : Set (Set.Icc (0 : ℝ) 1)).indicator
        (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₂ j) := by
    have hle := mul_le_mul_of_nonneg_left hhigh hB1_pos.le
    rw [mul_inv_cancel_left₀ hB1_pos.ne'] at hle
    have hrew : ∑ j : Fin N₂, (-1 : ℝ) *
          (({threePtHi} : Set (Set.Icc (0 : ℝ) 1)).indicator
            (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₂ j) - p₁) =
        (N₂ : ℝ) * p₁ - ∑ j : Fin N₂, ({threePtHi} : Set (Set.Icc (0 : ℝ) 1)).indicator
          (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₂ j) := by
      simp only [neg_one_mul, neg_sub, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hrew] at hle; linarith
  have hTp2 : (T : ℝ) * p₂ = √(T : ℝ) := by
    have := Real.mul_self_sqrt hT_pos.le; dsimp only [p₂]; field_simp [hsqrtT_pos.ne']; linarith
  have hcard_ge : (M : ℝ) ≤
      ((Finset.univ.filter fun t : Fin T ↦ H t ∈ ({threePtHi} : Set (Set.Icc (0 : ℝ) 1))).card :
        ℝ) := by
    rw [card_filter_splitMerge hMN (h₁, h₂) {threePtHi}]
    have hz1_lo : (M : ℝ) * p₁ - √(M : ℝ) ≤
        ∑ i : Fin M, ({threePtHi} : Set (Set.Icc (0 : ℝ) 1)).indicator
          (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i) := by linarith [(abs_le.mp hz1).1]
    have hsqrtM : √(M : ℝ) ≤ √(T : ℝ) := Real.sqrt_le_sqrt (by linarith)
    nlinarith [hp1_eq]
  have hu2_ge : (1 / 4) * (M : ℝ) * p₂ ≤
      ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ H t ∈ ({thetaMid} : Set (Set.Icc (0 : ℝ) 1))),
        (π.act H t) 0 := by
    have hact_eq : threePtFirstAct hMN π h₁ =
        ∑ i : Fin M, ({thetaMid} : Set (Set.Icc (0 : ℝ) 1)).indicator
          (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i) * (π.act H ⟨i.1, by omega⟩) 0 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [causal_splitMerge_firstHalf hMN π h₁ h₂ i]
    have hfirst_le := hact_eq ▸ firstHalf_tierTwo_sum_le hMN {thetaMid} h₁ h₂
      (g := fun t ↦ (π.act H t) 0) (fun t ↦ (mem_lowerX_iff.mp ((π.feasible H).mem_X t)).1)
    have hz2_lo : (1 / 2) * (M : ℝ) * p₂ ≤
        ∑ i : Fin M, ({thetaMid} : Set (Set.Icc (0 : ℝ) 1)).indicator
          (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i) := by
      rw [hp2_eq] at hz2; linarith [(abs_le.mp hz2).1]
    linarith
  have hcap_eq : halfCap T = fun _ ↦ (M : ℝ) := by rw [halfCap_def, hM_eq]
  have hfeas : offlineFeasible lowerX lowerG (fun _ ↦ (M : ℝ)) H (π.act H) := by
    rw [← hcap_eq]; exact π.feasible H
  have hopt_eq : offlineOptVal lowerX lowerF lowerG (halfCap T) H =
      offlineOptVal lowerX lowerF lowerG (fun _ ↦ (M : ℝ)) H := by rw [hcap_eq]
  rw [show splitMerge hMN (h₁, h₂) = H from rfl, hopt_eq]
  have hex := offlineRegret_ge_of_high_demand hfeas
    hcov hd12 hd13 hd23 (le_rfl : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hH1 hH2 hH3 hcard_ge
  nlinarith

private lemma threePt_regret_low {T M N₂ : ℕ} (hM_eq : M = T / 2) (hMN : M + N₂ = T)
    (hT : 64 ≤ T) (π : CausalPolicy lowerX lowerG (halfCap T) (T := T))
    {h₁ : Fin M → Set.Icc (0 : ℝ) 1} {h₂ : Fin N₂ → Set.Icc (0 : ℝ) 1}
    (hh1 : h₁ ∈ threePtGood M (1 / √(T : ℝ)))
    (hh4 : ¬ (∑ i : Fin M, ({thetaMid} : Set (Set.Icc (0 : ℝ) 1)).indicator
        (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i)) / 2 ≤ threePtFirstAct hMN π h₁)
    (hh2 : h₂ ∈ threePtTail N₂ (1 / √(T : ℝ)) ({threePtHi} ∪ {thetaMid}) 1) :
    (1 / 8 : ℝ) * (M : ℝ) * (1 / √(T : ℝ)) ≤
      offlineOptVal lowerX lowerF lowerG (halfCap T) (splitMerge hMN (h₁, h₂)) -
        policyReward lowerF (splitMerge hMN (h₁, h₂)) (π.act (splitMerge hMN (h₁, h₂))) := by
  classical
  let p₂ : ℝ := 1 / √(T : ℝ)
  have hT_pos : (0 : ℝ) < T := by positivity
  have hsqrtT_ge : (8 : ℝ) ≤ √(T : ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hT)
  have hsqrtT_pos : 0 < √(T : ℝ) := by linarith
  have hp2_pos : 0 < p₂ := by positivity
  have hp2_le : p₂ ≤ 1 / 8 := by
    dsimp only [p₂]; rw [div_le_div_iff₀ hsqrtT_pos (by norm_num)]; linarith
  rcases hh1 with ⟨hsupp1, hz1, hz2⟩
  rcases hh2 with ⟨hsupp2, hlow⟩
  simp only [Set.mem_ofPred_eq] at hz1 hz2 hlow
  let H := splitMerge hMN (h₁, h₂)
  have hH_supp (t : Fin T) : H t ∈ threePtSupp := by
    dsimp only [H]
    by_cases ht : t.1 < M
    · rw [splitMerge_lt hMN (h₁, h₂) ht]; exact hsupp1 ⟨t.1, ht⟩ (mem_univ _)
    · rw [splitMerge_ge hMN (h₁, h₂) ht]; exact hsupp2 ⟨t.1 - M, by omega⟩ (mem_univ _)
  obtain ⟨hcov, hd12, hd13, hd23, hH1, hH2, hH3⟩ := threePt_partition hH_supp
  have hMN_r : (M : ℝ) + (N₂ : ℝ) = (T : ℝ) := by exact_mod_cast hMN
  have hM_le_half : (M : ℝ) ≤ (T : ℝ) / 2 := by
    have : 2 * (M : ℝ) ≤ (T : ℝ) := by exact_mod_cast (hM_eq ▸ Nat.mul_div_le T 2)
    linarith
  have hM_ge_half_sub : (T : ℝ) / 2 - 1 / 2 ≤ (M : ℝ) := by
    have : (T : ℝ) ≤ 2 * (M : ℝ) + 1 := by exact_mod_cast (show T ≤ 2 * M + 1 by omega)
    linarith
  have hN2_ge_half : (T : ℝ) / 2 ≤ (N₂ : ℝ) := by linarith
  let p₁ : ℝ := (threePtMeasure p₂).real {threePtHi}
  let p₁₂ : ℝ := (threePtMeasure p₂).real ({threePtHi} ∪ {thetaMid})
  have hp1_eq : p₁ = 1 / 2 - 2 * p₂ := threePtMeasure_real_hi (by linarith)
  have hp2_eq : (threePtMeasure p₂).real {thetaMid} = p₂ := threePtMeasure_real_mid hp2_pos.le
  have hp12_eq : p₁₂ = 1 / 2 - p₂ := threePtMeasure_real_hi_union_mid hp2_pos.le (by linarith)
  have hsqrtB12 := sqrt_half_var_ge hT_pos hN2_ge_half (by linarith : (1 / 4 : ℝ) ≤ p₁₂)
    (by linarith : p₁₂ ≤ 1 / 2)
  have hB12_pos : 0 < √((N₂ : ℝ) * (p₁₂ * (1 - p₁₂))) := by linarith
  have hsum2 : ∑ j : Fin N₂,
        (({threePtHi} ∪ {thetaMid}) : Set (Set.Icc (0 : ℝ) 1)).indicator
          (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₂ j) ≤
      (N₂ : ℝ) * p₁₂ - 5 * √(T : ℝ) := by
    have hle := mul_le_mul_of_nonneg_left hlow hB12_pos.le
    rw [mul_inv_cancel_left₀ hB12_pos.ne'] at hle
    have hrew : ∑ j : Fin N₂, (1 : ℝ) *
          ((({threePtHi} ∪ {thetaMid}) : Set (Set.Icc (0 : ℝ) 1)).indicator
            (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₂ j) - p₁₂) =
        (∑ j : Fin N₂, (({threePtHi} ∪ {thetaMid}) : Set (Set.Icc (0 : ℝ) 1)).indicator
          (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₂ j)) - (N₂ : ℝ) * p₁₂ := by
      simp only [one_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hrew] at hle; linarith
  have hTp2 : (T : ℝ) * p₂ = √(T : ℝ) := by
    have := Real.mul_self_sqrt hT_pos.le; dsimp only [p₂]; field_simp [hsqrtT_pos.ne']; linarith
  have hcard_le :
      ((Finset.univ.filter fun t : Fin T ↦ H t ∈ ({threePtHi} : Set (Set.Icc (0 : ℝ) 1))).card :
        ℝ) +
      ((Finset.univ.filter fun t : Fin T ↦ H t ∈ ({thetaMid} : Set (Set.Icc (0 : ℝ) 1))).card :
        ℝ) ≤ (M : ℝ) := by
    have hunion_card :
        ((Finset.univ.filter fun t : Fin T ↦ H t ∈ ({threePtHi} : Set (Set.Icc (0 : ℝ) 1))).card :
          ℝ) +
        ((Finset.univ.filter fun t : Fin T ↦ H t ∈ ({thetaMid} : Set (Set.Icc (0 : ℝ) 1))).card :
          ℝ) =
        ((Finset.univ.filter fun t : Fin T ↦
          H t ∈ (({threePtHi} ∪ {thetaMid}) : Set (Set.Icc (0 : ℝ) 1))).card : ℝ) := by
      have heq : (Finset.univ.filter fun t : Fin T ↦ H t ∈ ({threePtHi} : Set (Set.Icc (0 : ℝ) 1)))
          ∪ (Finset.univ.filter fun t : Fin T ↦ H t ∈ ({thetaMid} : Set (Set.Icc (0 : ℝ) 1))) =
          Finset.univ.filter fun t : Fin T ↦
            H t ∈ (({threePtHi} ∪ {thetaMid}) : Set (Set.Icc (0 : ℝ) 1)) := by
        ext t; simp [or_comm]
      rw [← heq, Finset.card_union_of_disjoint hd12, Nat.cast_add]
    rw [hunion_card, card_filter_splitMerge hMN (h₁, h₂) ({threePtHi} ∪ {thetaMid})]
    have hfirst_add : ∑ i : Fin M,
          (({threePtHi} ∪ {thetaMid}) : Set (Set.Icc (0 : ℝ) 1)).indicator
            (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i) =
        (∑ i : Fin M, ({threePtHi} : Set (Set.Icc (0 : ℝ) 1)).indicator
          (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i)) +
        ∑ i : Fin M, ({thetaMid} : Set (Set.Icc (0 : ℝ) 1)).indicator
          (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦
        congrFun (Set.indicator_union_of_disjoint (Set.disjoint_singleton.mpr threePtHi_ne_mid) _)
          (h₁ i)
    rw [hfirst_add]
    have hz1_hi : ∑ i : Fin M, ({threePtHi} : Set (Set.Icc (0 : ℝ) 1)).indicator
        (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i) ≤ (M : ℝ) * p₁ + √(M : ℝ) := by
      linarith [(abs_le.mp hz1).2]
    have hz2_hi : ∑ i : Fin M, ({thetaMid} : Set (Set.Icc (0 : ℝ) 1)).indicator
        (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i) ≤ (3 / 2) * (M : ℝ) * p₂ := by
      rw [hp2_eq] at hz2; linarith [(abs_le.mp hz2).2]
    have hsqrtM : √(M : ℝ) ≤ √(T : ℝ) := Real.sqrt_le_sqrt (by linarith)
    have hp12_sum : p₁ + p₂ = p₁₂ := by rw [hp1_eq, hp12_eq]; ring
    nlinarith
  have hrem2_ge : (1 / 4) * (M : ℝ) * p₂ ≤
      ((Finset.univ.filter fun t : Fin T ↦ H t ∈ ({thetaMid} : Set (Set.Icc (0 : ℝ) 1))).card : ℝ) -
        ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ H t ∈ ({thetaMid} : Set (Set.Icc (0 : ℝ) 1))),
          (π.act H t) 0 := by
    have hdiff_eq :
        (∑ i : Fin M, ({thetaMid} : Set (Set.Icc (0 : ℝ) 1)).indicator
          (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i)) - threePtFirstAct hMN π h₁ =
        ∑ i : Fin M, ({thetaMid} : Set (Set.Icc (0 : ℝ) 1)).indicator
          (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i) * (1 - (π.act H ⟨i.1, by omega⟩) 0) := by
      dsimp only [threePtFirstAct]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← causal_splitMerge_firstHalf hMN π h₁ h₂ i]; ring
    have hrhs_eq :
        ((Finset.univ.filter fun t : Fin T ↦ H t ∈ ({thetaMid} : Set (Set.Icc (0 : ℝ) 1))).card :
          ℝ) -
        ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ H t ∈ ({thetaMid} : Set (Set.Icc (0 : ℝ) 1))),
          (π.act H t) 0 =
        ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ H t ∈ ({thetaMid} : Set (Set.Icc (0 : ℝ) 1))),
          (1 - (π.act H t) 0) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfirst_le :
        (∑ i : Fin M, ({thetaMid} : Set (Set.Icc (0 : ℝ) 1)).indicator
          (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i)) - threePtFirstAct hMN π h₁ ≤
        ((Finset.univ.filter fun t : Fin T ↦ H t ∈ ({thetaMid} : Set (Set.Icc (0 : ℝ) 1))).card :
          ℝ) -
        ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ H t ∈ ({thetaMid} : Set (Set.Icc (0 : ℝ) 1))),
          (π.act H t) 0 := by
      rw [hdiff_eq, hrhs_eq]
      exact firstHalf_tierTwo_sum_le hMN {thetaMid} h₁ h₂ (g := fun t ↦ 1 - (π.act H t) 0)
        (fun t ↦ sub_nonneg.mpr (mem_lowerX_iff.mp ((π.feasible H).mem_X t)).2)
    have hz2_lo : (1 / 2) * (M : ℝ) * p₂ ≤
        ∑ i : Fin M, ({thetaMid} : Set (Set.Icc (0 : ℝ) 1)).indicator
          (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i) := by
      rw [hp2_eq] at hz2; linarith [(abs_le.mp hz2).1]
    linarith [not_le.mp hh4]
  have hcap_eq : halfCap T = fun _ ↦ (M : ℝ) := by rw [halfCap_def, hM_eq]
  have hfeas : offlineFeasible lowerX lowerG (fun _ ↦ (M : ℝ)) H (π.act H) := by
    rw [← hcap_eq]; exact π.feasible H
  have hopt_eq : offlineOptVal lowerX lowerF lowerG (halfCap T) H =
      offlineOptVal lowerX lowerF lowerG (fun _ ↦ (M : ℝ)) H := by rw [hcap_eq]
  rw [show splitMerge hMN (h₁, h₂) = H from rfl, hopt_eq]
  have hex := offlineRegret_ge_of_low_demand hfeas
    hcov hd12 hd13 hd23 (le_rfl : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hH1 hH2 hH3 hcard_le
  nlinarith

/-- Stationary 3-point `Ω(√T)` lower bound: for all sufficiently large `T`, there exists a
stationary probability distribution `Q` on `[0, 1]` such that every causal online policy incurs
expected regret at least `C * √T` on `(lowerX, lowerF, lowerG, halfCap T)`. -/
theorem exists_stationary_sqrt_lower :
    ∃ C > 0, ∃ T₀ : ℕ, ∀ T ≥ T₀,
      ∃ Q : Measure (Set.Icc (0 : ℝ) 1), IsProbabilityMeasure Q ∧
        ∀ π : CausalPolicy lowerX lowerG (halfCap T) (T := T),
          C * √(T : ℝ) ≤ expectedRegret lowerX lowerF lowerG (halfCap T) (fun _ ↦ Q) π := by
  let α : ℝ := cdf (gaussianReal 0 1) (-20)
  have hα_pos : 0 < α := cdf_gaussianReal_pos (-20)
  let T₀ : ℕ := max 2500 (Nat.ceil ((2 * 1458 / α) ^ 2) + 1)
  refine ⟨α / 96, by positivity, T₀, fun T hT ↦ ?_⟩
  have hT_2500 : 2500 ≤ T := (le_max_left _ _).trans hT
  have hT_64 : 64 ≤ T := by omega
  have hT_pos : (0 : ℝ) < T := by positivity
  have hsqrtT_ge : (50 : ℝ) ≤ √(T : ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hT_2500)
  have hsqrtT_pos : 0 < √(T : ℝ) := by linarith
  let p₂ : ℝ := 1 / √(T : ℝ)
  have hp2_pos : 0 < p₂ := by positivity
  have hp2_le : p₂ ≤ 1 / 8 := by
    dsimp only [p₂]; rw [div_le_div_iff₀ hsqrtT_pos (by norm_num)]; linarith
  let Q : Measure (Set.Icc (0 : ℝ) 1) := threePtMeasure p₂
  have hQ_prob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_threePtMeasure hp2_pos.le (by linarith)
  refine ⟨Q, hQ_prob, fun π ↦ ?_⟩
  have herr_half : 1458 / √(T : ℝ) ≤ α / 2 := by
    have hT_ceil : (2 * 1458 / α) ^ 2 ≤ (T : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (by have := (le_max_right 2500 _).trans hT; omega))
    have hsqrt_ge : 2 * 1458 / α ≤ √(T : ℝ) := Real.le_sqrt_of_sq_le hT_ceil
    rw [div_le_iff₀ hsqrtT_pos]
    have hmul := mul_le_mul_of_nonneg_left hsqrt_ge (show (0 : ℝ) ≤ α / 2 by positivity)
    have hsimp : α / 2 * (2 * 1458 / α) = 1458 := by field_simp [hα_pos.ne']
    linarith
  let M : ℕ := T / 2
  let N₂ : ℕ := T - M
  have hMN : M + N₂ = T := Nat.add_sub_of_le (Nat.div_le_self T 2)
  have hM_ge_third : (T : ℝ) / 3 ≤ (M : ℝ) := by
    have : (T : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast (show T ≤ 3 * M by omega)
    linarith
  have hN2_ge_half : (T : ℝ) / 2 ≤ (N₂ : ℝ) := by
    have h1 : 2 * (M : ℝ) ≤ (T : ℝ) := by exact_mod_cast (Nat.mul_div_le T 2)
    have h2 : (M : ℝ) + (N₂ : ℝ) = (T : ℝ) := by exact_mod_cast hMN
    linarith
  have hMp2_ge : √(T : ℝ) / 3 ≤ (M : ℝ) * p₂ := by
    calc √(T : ℝ) / 3 = ((T : ℝ) / 3) * p₂ := by
          have := Real.mul_self_sqrt hT_pos.le
          dsimp only [p₂]; field_simp [hsqrtT_pos.ne']; linarith
      _ ≤ (M : ℝ) * p₂ := mul_le_mul_of_nonneg_right hM_ge_third hp2_pos.le
  have h729_le : 729 / √(N₂ : ℝ) ≤ α / 2 := by
    have hsqrtN2 : √(T : ℝ) / 2 ≤ √(N₂ : ℝ) := by
      calc √(T : ℝ) / 2 = √((T : ℝ) / 4) := by
            rw [Real.sqrt_div hT_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
        _ ≤ √(N₂ : ℝ) := Real.sqrt_le_sqrt (by linarith)
    calc 729 / √(N₂ : ℝ) ≤ 729 / (√(T : ℝ) / 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrtN2
      _ = 1458 / √(T : ℝ) := by ring
      _ ≤ α / 2 := herr_half
  let μ₁ : Measure (Fin M → Set.Icc (0 : ℝ) 1) := Measure.pi fun _ ↦ Q
  let μ₂ : Measure (Fin N₂ → Set.Icc (0 : ℝ) 1) := Measure.pi fun _ ↦ Q
  let G₁ := threePtGood M p₂
  let H₄' : Set (Fin M → Set.Icc (0 : ℝ) 1) :=
    {h₁ | (∑ i : Fin M, ({thetaMid} : Set (Set.Icc (0 : ℝ) 1)).indicator
      (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i)) / 2 ≤ threePtFirstAct hMN π h₁}
  let E_high := threePtTail N₂ p₂ {threePtHi} (-1)
  let E_low := threePtTail N₂ p₂ ({threePtHi} ∪ {thetaMid}) 1
  have hG1_meas : MeasurableSet G₁ := measurableSet_threePtGood M p₂
  have hH4_meas : MeasurableSet H₄' :=
    measurableSet_le ((Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_const.indicator (MeasurableSet.singleton _)).comp
        (measurable_pi_apply i)).div_const 2) (measurable_threePtFirstAct hMN π)
  have hE_high_meas : MeasurableSet E_high :=
    measurableSet_threePtTail N₂ p₂ (MeasurableSet.singleton _) (-1)
  have hE_low_meas : MeasurableSet E_low :=
    measurableSet_threePtTail N₂ p₂
      ((MeasurableSet.singleton _).union (MeasurableSet.singleton _)) 1
  have hμ1_G1 : (1 / 2 : ℝ) ≤ μ₁.real G₁ :=
    threePtGood_prob_ge (by omega) hp2_pos (by linarith) (by linarith)
  have hp1_eq : Q.real {threePtHi} = 1 / 2 - 2 * p₂ := threePtMeasure_real_hi (by linarith)
  have hp12_eq : Q.real ({threePtHi} ∪ {thetaMid}) = 1 / 2 - p₂ :=
    threePtMeasure_real_hi_union_mid hp2_pos.le (by linarith)
  have hμ2_high : α / 2 ≤ μ₂.real E_high :=
    threePtTail_prob_ge (by omega) hp2_pos.le (by linarith) (MeasurableSet.singleton _)
      (by linarith) (by linarith) (s := -1) (by norm_num) rfl h729_le
  have hμ2_low : α / 2 ≤ μ₂.real E_low :=
    threePtTail_prob_ge (by omega) hp2_pos.le (by linarith)
      ((MeasurableSet.singleton _).union (MeasurableSet.singleton _))
      (by linarith) (by linarith) (s := 1) (by norm_num) rfl h729_le
  let v : ℝ := (1 / 8 : ℝ) * (M : ℝ) * p₂
  have hv_nn : 0 ≤ v := by positivity
  let R : (Fin T → Set.Icc (0 : ℝ) 1) → ℝ := fun H ↦
    offlineOptVal lowerX lowerF lowerG (halfCap T) H - policyReward lowerF H (π.act H)
  let D₁ := (G₁ ∩ H₄') ×ˢ E_high; let D₂ := (G₁ \ H₄') ×ˢ E_low
  have hD1_meas : MeasurableSet D₁ := (hG1_meas.inter hH4_meas).prod hE_high_meas
  have hD2_meas : MeasurableSet D₂ := (hG1_meas.diff hH4_meas).prod hE_low_meas
  have hD_disj : Disjoint D₁ D₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.2 h1.1.2
  have hR_meas : Measurable R :=
    (measurable_offlineOptVal lowerBound_assumptionOne (halfCap_nonneg T)).sub
      (π.measurable_policyReward lowerBound_assumptionOne)
  have hR_int : Integrable R (Measure.pi fun _ : Fin T ↦ Q) :=
    (integrable_offlineOptVal lowerBound_assumptionOne (halfCap_nonneg T) _).sub
      (π.integrable_policyReward lowerBound_assumptionOne _)
  have hmp := measurePreserving_splitMerge Q hMN
  have hR_comp_int : Integrable (fun p ↦ R (splitMerge hMN p)) (μ₁.prod μ₂) :=
    (integrable_map_measure hR_meas.aestronglyMeasurable
      (measurable_splitMerge hMN).aemeasurable).mp (hmp.map_eq.symm ▸ hR_int)
  have hreg_eq : expectedRegret lowerX lowerF lowerG (halfCap T) (fun _ ↦ Q) π =
      ∫ p, R (splitMerge hMN p) ∂(μ₁.prod μ₂) := by
    rw [expectedRegret_def]
    have h := integral_map (μ := μ₁.prod μ₂) (measurable_splitMerge hMN).aemeasurable
      (f := R) (by rw [hmp.map_eq]; exact hR_meas.aestronglyMeasurable)
    rw [hmp.map_eq] at h; exact h
  have hD_mass : α / 4 ≤ (μ₁.prod μ₂).real (D₁ ∪ D₂) := by
    rw [measureReal_union hD_disj hD2_meas]
    have hm1 : (μ₁.prod μ₂).real D₁ = μ₁.real (G₁ ∩ H₄') * μ₂.real E_high := by
      simp [D₁, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
    have hm2 : (μ₁.prod μ₂).real D₂ = μ₁.real (G₁ \ H₄') * μ₂.real E_low := by
      simp [D₂, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
    have hdisj_G1 : Disjoint (G₁ ∩ H₄') (G₁ \ H₄') := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    have hsplit : μ₁.real (G₁ ∩ H₄') + μ₁.real (G₁ \ H₄') = μ₁.real G₁ := by
      rw [← measureReal_union (μ := μ₁) hdisj_G1 (hG1_meas.diff hH4_meas), Set.inter_union_sdiff]
    rw [hm1, hm2]
    calc α / 4 = (1 / 2) * (α / 2) := by ring
      _ ≤ μ₁.real G₁ * (α / 2) := mul_le_mul_of_nonneg_right hμ1_G1 (by positivity)
      _ = μ₁.real (G₁ ∩ H₄') * (α / 2) + μ₁.real (G₁ \ H₄') * (α / 2) := by rw [← add_mul, hsplit]
      _ ≤ μ₁.real (G₁ ∩ H₄') * μ₂.real E_high + μ₁.real (G₁ \ H₄') * μ₂.real E_low :=
          add_le_add (mul_le_mul_of_nonneg_left hμ2_high ENNReal.toReal_nonneg)
            (mul_le_mul_of_nonneg_left hμ2_low ENNReal.toReal_nonneg)
  have hint_ge : v * (α / 4) ≤ ∫ p, R (splitMerge hMN p) ∂(μ₁.prod μ₂) := by
    calc v * (α / 4) ≤ v * (μ₁.prod μ₂).real (D₁ ∪ D₂) := mul_le_mul_of_nonneg_left hD_mass hv_nn
      _ = ∫ _p in D₁ ∪ D₂, v ∂(μ₁.prod μ₂) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ p in D₁ ∪ D₂, R (splitMerge hMN p) ∂(μ₁.prod μ₂) :=
          setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hR_comp_int.integrableOn
            (hD1_meas.union hD2_meas) fun ⟨h₁, h₂⟩ hp ↦ hp.elim
              (fun h ↦ threePt_regret_high rfl hMN hT_64 π h.1.1 h.1.2 h.2)
              (fun h ↦ threePt_regret_low rfl hMN hT_64 π h.1.1 h.1.2 h.2)
      _ ≤ ∫ p, R (splitMerge hMN p) ∂(μ₁.prod μ₂) :=
          setIntegral_le_integral hR_comp_int (Eventually.of_forall fun p ↦
            sub_nonneg.mpr (offlineOptVal_ge_of_feasible lowerBound_assumptionOne (π.feasible _)))
  rw [hreg_eq]
  have hv_ge : √(T : ℝ) / 24 ≤ v := by dsimp only [v]; linarith
  calc α / 96 * √(T : ℝ) = (√(T : ℝ) / 24) * (α / 4) := by ring
    _ ≤ v * (α / 4) := mul_le_mul_of_nonneg_right hv_ge (by positivity)
    _ ≤ ∫ p, R (splitMerge hMN p) ∂(μ₁.prod μ₂) := hint_ge

/-- **Theorem `newlowertheorem`** (Section 4.1 / Appendix B): under `AssumptionOne` (witnessed by
`(lowerX, lowerF, lowerG, halfCap T)` with `q = 1`), for all sufficiently large `T` and every
deviation budget `W_T ≥ 0`, there exists a prior estimate `P̂` such that every causal online policy
incurs worst-case regret `Ω(max(√T, min(W_T, T)))` over `Ξ_P(W_T)`. -/
theorem thm_newlowertheorem :
    ∃ C > 0, ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ WT ≥ 0,
      ∃ Phat : Fin T → Measure (Set.Icc (0 : ℝ) 1),
        (∀ t, IsProbabilityMeasure (Phat t)) ∧
        ∀ π : CausalPolicy lowerX lowerG (halfCap T) (T := T),
          C * max (√(T : ℝ)) (min WT (T : ℝ)) ≤
            worstCaseRegret lowerX lowerF lowerG (halfCap T) (ambiguitySetPrior Phat WT) π := by
  obtain ⟨C₁, hC₁_pos, T₁, hstat⟩ := exists_stationary_sqrt_lower
  let C : ℝ := min C₁ (1 / 12)
  have hC_pos : 0 < C := lt_min hC₁_pos (by norm_num)
  refine ⟨C, hC_pos, max T₁ 2, fun T hT WT hW ↦ ?_⟩
  have hT₁ : T₁ ≤ T := (le_max_left _ _).trans hT
  have hT₂ : 2 ≤ T := (le_max_right _ _).trans hT
  by_cases hcmp : min WT (T : ℝ) ≤ √(T : ℝ)
  · obtain ⟨Q, hQ_prob, hQ_reg⟩ := hstat T hT₁
    refine ⟨fun _ ↦ Q, fun _ ↦ hQ_prob, fun π ↦ ?_⟩
    rw [max_eq_left hcmp]
    have hmem := stationary_mem_ambiguitySetPrior (T := T) Q hW
    have hwc := le_worstCaseRegret lowerBound_assumptionOne (halfCap_nonneg T)
      (fun _ hP ↦ (mem_ambiguitySetPrior_iff.mp hP).1) hmem (π := π)
    calc C * √(T : ℝ) ≤ C₁ * √(T : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)
      _ ≤ expectedRegret lowerX lowerF lowerG (halfCap T) (fun _ ↦ Q) π := hQ_reg π
      _ ≤ worstCaseRegret lowerX lowerF lowerG (halfCap T)
            (ambiguitySetPrior (fun _ ↦ Q) WT) π := hwc
  · refine ⟨scenarioPrior T, isProbabilityMeasure_scenarioPrior T, fun π ↦ ?_⟩
    rw [max_eq_right (le_of_not_ge hcmp)]
    have hnn : 0 ≤ min WT (T : ℝ) := le_min hW (Nat.cast_nonneg T)
    calc C * min WT (T : ℝ) ≤ (1 / 12) * min WT (T : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hnn
      _ = min WT (T : ℝ) / 12 := by ring
      _ ≤ worstCaseRegret lowerX lowerF lowerG (halfCap T)
            (ambiguitySetPrior (scenarioPrior T) WT) π :=
          worstCaseRegret_ambiguitySetPrior_ge_min hT₂ hW π

/-- Corollary of **Theorem `newlowertheorem`** in the non-trivial regime `0 ≤ W_T ≤ T`, where
`min(W_T, T) = W_T`. -/
theorem thm_newlowertheorem_of_le :
    ∃ C > 0, ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ WT ≥ 0, WT ≤ (T : ℝ) →
      ∃ Phat : Fin T → Measure (Set.Icc (0 : ℝ) 1),
        (∀ t, IsProbabilityMeasure (Phat t)) ∧
        ∀ π : CausalPolicy lowerX lowerG (halfCap T) (T := T),
          C * max (√(T : ℝ)) WT ≤
            worstCaseRegret lowerX lowerF lowerG (halfCap T) (ambiguitySetPrior Phat WT) π := by
  obtain ⟨C, hC, T₀, hmain⟩ := thm_newlowertheorem
  refine ⟨C, hC, T₀, fun T hT WT hW hWT ↦ ?_⟩
  simpa [min_eq_left hWT] using hmain T hT WT hW

/-- **Theorem `lowertheorem`** (Section 5.1 / Appendix C): under `AssumptionOne` (witnessed by
the single instance `(lowerX, lowerF, lowerG, halfCap T)` with `q = 1`), for all sufficiently large
`T` and every non-stationarity budget `W_T ≥ 0`, every causal online policy incurs worst-case
regret `Ω(max(√T, min(W_T, T)))` over `Ξ_U(W_T)`. -/
theorem thm_lowertheorem :
    ∃ C > 0, ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ WT ≥ 0,
      ∀ π : CausalPolicy lowerX lowerG (halfCap T) (T := T),
        C * max (√(T : ℝ)) (min WT (T : ℝ)) ≤
          worstCaseRegret lowerX lowerF lowerG (halfCap T) (ambiguitySetUninf WT) π := by
  obtain ⟨C₁, hC₁_pos, T₁, hstat⟩ := exists_stationary_sqrt_lower
  let C : ℝ := min C₁ (1 / 12)
  have hC_pos : 0 < C := lt_min hC₁_pos (by norm_num)
  refine ⟨C, hC_pos, max T₁ 2, fun T hT WT hW π ↦ ?_⟩
  have hT₁ : T₁ ≤ T := (le_max_left _ _).trans hT
  have hT₂ : 2 ≤ T := (le_max_right _ _).trans hT
  have hstat_bound :
      C * √(T : ℝ) ≤
        worstCaseRegret lowerX lowerF lowerG (halfCap T) (ambiguitySetUninf WT) π := by
    obtain ⟨Q, hQ_prob, hQ_reg⟩ := hstat T hT₁
    have hmem := stationary_mem_ambiguitySetUninf (T := T) (by omega) Q hW
    have hwc := le_worstCaseRegret lowerBound_assumptionOne (halfCap_nonneg T)
      (fun _ hP ↦ (mem_ambiguitySetUninf_iff.mp hP).1) hmem (π := π)
    calc C * √(T : ℝ) ≤ C₁ * √(T : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)
      _ ≤ expectedRegret lowerX lowerF lowerG (halfCap T) (fun _ ↦ Q) π := hQ_reg π
      _ ≤ worstCaseRegret lowerX lowerF lowerG (halfCap T) (ambiguitySetUninf WT) π := hwc
  have hwt_bound :
      C * min WT (T : ℝ) ≤
        worstCaseRegret lowerX lowerF lowerG (halfCap T) (ambiguitySetUninf WT) π := by
    have hnn : 0 ≤ min WT (T : ℝ) := le_min hW (Nat.cast_nonneg T)
    calc C * min WT (T : ℝ) ≤ (1 / 12) * min WT (T : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hnn
      _ = min WT (T : ℝ) / 12 := by ring
      _ ≤ worstCaseRegret lowerX lowerF lowerG (halfCap T) (ambiguitySetUninf WT) π :=
          worstCaseRegret_ambiguitySetUninf_ge_min hT₂ hW π
  rcases le_total (min WT (T : ℝ)) (√(T : ℝ)) with hle | hge
  · rwa [max_eq_left hle]
  · rwa [max_eq_right hge]

/-- Corollary of **Theorem `lowertheorem`** in the non-trivial regime `0 ≤ W_T ≤ T`, where
`min(W_T, T) = W_T`. -/
theorem thm_lowertheorem_of_le :
    ∃ C > 0, ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ WT ≥ 0, WT ≤ (T : ℝ) →
      ∀ π : CausalPolicy lowerX lowerG (halfCap T) (T := T),
        C * max (√(T : ℝ)) WT ≤
          worstCaseRegret lowerX lowerF lowerG (halfCap T) (ambiguitySetUninf WT) π := by
  obtain ⟨C, hC, T₀, hmain⟩ := thm_lowertheorem
  refine ⟨C, hC, T₀, fun T hT WT hW hWT π ↦ ?_⟩
  simpa [min_eq_left hWT] using hmain T hT WT hW π

/-- Existential-instance form of **Theorem `newlowertheorem`**: there exists an instance
satisfying `AssumptionOne` and `ZeroActionNonneg` achieving the `Ω(max(√T, min(W_T, T)))`
prior-deviation minimax lower bound. -/
theorem thm_newlowertheorem_exists :
    ∃ (k m : ℕ) (Θ : Type) (_ : MetricSpace Θ) (_ : MeasurableSpace Θ) (_ : BorelSpace Θ)
      (X : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → Θ → ℝ) (g : (Fin k → ℝ) → Θ → Fin m → ℝ)
      (q : ℝ) (c : ℕ → Fin m → ℝ),
      AssumptionOne X f g q ∧ ZeroActionNonneg f ∧ (∀ T i, 0 ≤ c T i) ∧
      ∃ C > 0, ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ WT ≥ 0,
        ∃ Phat : Fin T → Measure Θ,
          (∀ t, IsProbabilityMeasure (Phat t)) ∧
          ∀ π : CausalPolicy X g (c T) (T := T),
            C * max (√(T : ℝ)) (min WT (T : ℝ)) ≤
              worstCaseRegret X f g (c T) (ambiguitySetPrior Phat WT) π :=
  ⟨1, 1, Set.Icc (0 : ℝ) 1, inferInstance, inferInstance, inferInstance,
    lowerX, lowerF, lowerG, 1, halfCap,
    lowerBound_assumptionOne, lowerBound_zeroActionNonneg, halfCap_nonneg,
    thm_newlowertheorem⟩

/-- Existential-instance form of **Theorem `newlowertheorem`** in the regime `0 ≤ W_T ≤ T`. -/
theorem thm_newlowertheorem_of_le_exists :
    ∃ (k m : ℕ) (Θ : Type) (_ : MetricSpace Θ) (_ : MeasurableSpace Θ) (_ : BorelSpace Θ)
      (X : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → Θ → ℝ) (g : (Fin k → ℝ) → Θ → Fin m → ℝ)
      (q : ℝ) (c : ℕ → Fin m → ℝ),
      AssumptionOne X f g q ∧ ZeroActionNonneg f ∧ (∀ T i, 0 ≤ c T i) ∧
      ∃ C > 0, ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ WT ≥ 0, WT ≤ (T : ℝ) →
        ∃ Phat : Fin T → Measure Θ,
          (∀ t, IsProbabilityMeasure (Phat t)) ∧
          ∀ π : CausalPolicy X g (c T) (T := T),
            C * max (√(T : ℝ)) WT ≤
              worstCaseRegret X f g (c T) (ambiguitySetPrior Phat WT) π :=
  ⟨1, 1, Set.Icc (0 : ℝ) 1, inferInstance, inferInstance, inferInstance,
    lowerX, lowerF, lowerG, 1, halfCap,
    lowerBound_assumptionOne, lowerBound_zeroActionNonneg, halfCap_nonneg,
    thm_newlowertheorem_of_le⟩

/-- Existential-instance form of **Theorem `lowertheorem`**: there exists an instance
satisfying `AssumptionOne` and `ZeroActionNonneg` achieving the `Ω(max(√T, min(W_T, T)))`
uninformative Wasserstein minimax lower bound. -/
theorem thm_lowertheorem_exists :
    ∃ (k m : ℕ) (Θ : Type) (_ : MetricSpace Θ) (_ : MeasurableSpace Θ) (_ : BorelSpace Θ)
      (X : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → Θ → ℝ) (g : (Fin k → ℝ) → Θ → Fin m → ℝ)
      (q : ℝ) (c : ℕ → Fin m → ℝ),
      AssumptionOne X f g q ∧ ZeroActionNonneg f ∧ (∀ T i, 0 ≤ c T i) ∧
      ∃ C > 0, ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ WT ≥ 0,
        ∀ π : CausalPolicy X g (c T) (T := T),
          C * max (√(T : ℝ)) (min WT (T : ℝ)) ≤
            worstCaseRegret X f g (c T) (ambiguitySetUninf WT) π :=
  ⟨1, 1, Set.Icc (0 : ℝ) 1, inferInstance, inferInstance, inferInstance,
    lowerX, lowerF, lowerG, 1, halfCap,
    lowerBound_assumptionOne, lowerBound_zeroActionNonneg, halfCap_nonneg,
    thm_lowertheorem⟩

/-- Existential-instance form of **Theorem `lowertheorem`** in the regime `0 ≤ W_T ≤ T`. -/
theorem thm_lowertheorem_of_le_exists :
    ∃ (k m : ℕ) (Θ : Type) (_ : MetricSpace Θ) (_ : MeasurableSpace Θ) (_ : BorelSpace Θ)
      (X : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → Θ → ℝ) (g : (Fin k → ℝ) → Θ → Fin m → ℝ)
      (q : ℝ) (c : ℕ → Fin m → ℝ),
      AssumptionOne X f g q ∧ ZeroActionNonneg f ∧ (∀ T i, 0 ≤ c T i) ∧
      ∃ C > 0, ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ WT ≥ 0, WT ≤ (T : ℝ) →
        ∀ π : CausalPolicy X g (c T) (T := T),
          C * max (√(T : ℝ)) WT ≤
            worstCaseRegret X f g (c T) (ambiguitySetUninf WT) π :=
  ⟨1, 1, Set.Icc (0 : ℝ) 1, inferInstance, inferInstance, inferInstance,
    lowerX, lowerF, lowerG, 1, halfCap,
    lowerBound_assumptionOne, lowerBound_zeroActionNonneg, halfCap_nonneg,
    thm_lowertheorem_of_le⟩

end Papers.arxiv_2012_06961
