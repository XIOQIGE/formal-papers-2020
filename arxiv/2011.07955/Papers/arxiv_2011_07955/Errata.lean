module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hieu Tran-Dinh, Sumit Gautam, Symeon
   Chatzinotas, Bjorn Ottersten, "Throughput Maximization for Wireless Communication systems
   with Backscatter- and Cache-assisted UAV Technology", arXiv:2011.07955 (v1),
   https://arxiv.org/abs/2011.07955. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_07955.LinearEHDTS
public import Papers.arxiv_2011_07955.NonLinearEH

/-!
# Errata Counterexamples for DTS Selection and Appendix B Equal Cache Splitting

Formal counterexamples and structural theorems documenting Formalization Notes Items 1–2 for
Theorem 1 (Eq. (34)), Proposition 2 (Eq. (59)), and Appendix B (Eq. (B.1)) of `arXiv:2011.07955v1`
(`Main_Arxiv.tex`), proved under standard Lean axioms.

## Main declarations

- **Item 1 (candidate selection)**: `erratum1a_max_candidate_violates_constraint`,
  `erratum1a_p1_witness`, `erratum1a_p2_witness`.
- **Item 2 (Appendix B equal cache split & cumulative-vs-slotwise LEH)**:
  `erratum1b_equal_cache_split_suboptimal_two_slots`, `twoSlot_cumulative_leh_beats_slotwise`.

## Source correspondence

Anchored to `Main_Arxiv.tex` (`arXiv:2011.07955v1`):
- Theorem 1 (lines 400–412, Eqs. (34a)–(34b)) and
  Proposition 2 (lines 644–651 and 656–660, Eqs. (59a)–(59b)):
  `erratum1a_max_candidate_violates_constraint`, `erratum1a_p1_witness`, `erratum1a_p2_witness`.
- Appendix B (line 968 Eq. (B.1), lines 975 and 998 Eq. (B.3)):
  `erratum1b_equal_cache_split_suboptimal_two_slots`, `twoSlot_cumulative_leh_beats_slotwise`.

## Formalization notes

1. Theorem 1 and Proposition 2 report two closed-form DTS ratio candidates and instruct selecting
   the one maximizing the objective `B * δ_t * ∑ τ_n * R_d^n`; when `R_u^n < R_d^n` and the two
   candidates differ, their maximum violates either caching or energy feasibility, whereas their
   minimum (`optimalDTSLEHSlot` / `optimalDTSNLEHSlot`) is the unique feasible maximizer.
2. Appendix B (Eq. (B.1)) divides `σ * S` equally across `N` slots via
   `τ_n = [σ * S / (N * δ_t * (R_d^n - R_u^n))]_0^1`, which is strictly suboptimal whenever
   `R_d^n - R_u^n` varies across slots; furthermore, when `R_d^n < R_u^n`, the slot-wise energy
   formula Eq. (34b) (Eq. (B.3)) is strictly suboptimal on heterogeneous multi-slot
   trajectories under the cumulative energy constraint Eq. (21d).
-/

public section

namespace Papers.arxiv_2011_07955

section ErrataDTSAndCacheSplit

private lemma forall_fin_two {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (n : Fin 2) : P n :=
  Fin.cases h0 (fun k ↦ by rw [Fin.eq_zero k]; exact h1) n

private lemma log_two_bounds : 2 / 3 < Real.log 2 ∧ Real.log 2 < 1 := by
  have h1 : (14 : ℝ) / 15 < Real.exp (-1 / 15) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 15 : ℝ) ≠ 0)]
  have hpow : ((14 : ℝ) / 15) ^ 10 < Real.exp (-(2 / 3)) := by
    have hexp : Real.exp (-1 / 15) ^ 10 = Real.exp (-(2 / 3)) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [← hexp]
    exact pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have hhalf : (1 : ℝ) / 2 < Real.exp (-(2 / 3)) := lt_trans (by norm_num) hpow
  have hexp23 : Real.exp (2 / 3) < 2 := by
    rw [Real.exp_neg] at hhalf
    have hpos : 0 < Real.exp (2 / 3) := Real.exp_pos _
    have hmul := mul_lt_mul_of_pos_right hhalf hpos
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  have hlo : 2 / 3 < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp23
  have hhi : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  exact ⟨hlo, hhi⟩

private lemma exp_neg_half_lt_two_thirds : Real.exp (-(1 / 2)) < 2 / 3 := by
  have h1 : (3 : ℝ) / 2 < Real.exp (1 / 2) := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  rw [Real.exp_neg]
  exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)

private lemma thetaFactor_one_one_sixteenth_bounds :
    8 < thetaFactor 1 (1 / 16) ∧ thetaFactor 1 (1 / 16) < 32 / 3 := by
  rw [thetaFactor_def]
  have hE_lo : 1 / 2 < Real.eulerMascheroniConstant := Real.one_half_lt_eulerMascheroniConstant
  have hE_hi : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
  have hexp_lo : 1 / 2 < Real.exp (-Real.eulerMascheroniConstant) := by
    have h23 : Real.exp (2 / 3) < 2 :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mp log_two_bounds.1
    have hinv : 1 / 2 < Real.exp (-(2 / 3)) := by
      rw [Real.exp_neg]
      exact lt_inv_of_lt_inv₀ (Real.exp_pos _) (by linarith)
    exact hinv.trans (Real.exp_lt_exp.mpr (by linarith))
  have hexp_hi : Real.exp (-Real.eulerMascheroniConstant) < 2 / 3 :=
    (Real.exp_lt_exp.mpr (by linarith)).trans exp_neg_half_lt_two_thirds
  have hpow : (1 : ℝ) ^ 2 = 1 := one_pow 2
  rw [hpow, mul_one]
  constructor <;> linarith

private lemma logb_two_three_halves_bounds :
    1 / 2 < Real.logb 2 (3 / 2) ∧ Real.logb 2 (3 / 2) < 1 := by
  have h1 : 1 / 2 < Real.logb 2 (3 / 2) := by
    have hlog : Real.logb 2 2 < Real.logb 2 ((3 / 2 : ℝ) ^ 2) :=
      Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
    rw [Real.logb_self_eq_one one_lt_two, Real.logb_pow] at hlog
    push_cast at hlog
    linarith
  have h2 : Real.logb 2 (3 / 2) < 1 := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
  exact ⟨h1, h2⟩

private lemma erratum1_logb_rate_bounds :
    let Θ := thetaFactor 1 (1 / 16)
    3 / 2 < Real.logb 2 (1 + Θ / 4) ∧ Real.logb 2 (1 + Θ / 4) < 2 := by
  intro Θ
  have hΘ := thetaFactor_one_one_sixteenth_bounds
  have hlo : 3 / 2 < Real.logb 2 (1 + Θ / 4) := by
    have hlog3 : Real.logb 2 ((2 : ℝ) ^ 3) < Real.logb 2 (3 ^ 2) :=
      Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two] at hlog3
    push_cast at hlog3
    have h3 : Real.logb 2 3 < Real.logb 2 (1 + Θ / 4) :=
      Real.logb_lt_logb one_lt_two (by norm_num) (by linarith [hΘ.1])
    linarith
  have hhi : Real.logb 2 (1 + Θ / 4) < 2 := by
    have hlog4 : Real.logb 2 (1 + Θ / 4) < Real.logb 2 ((2 : ℝ) ^ 2) := by
      refine Real.logb_lt_logb one_lt_two (by linarith [hΘ.1]) ?_
      calc 1 + Θ / 4 < 1 + (32 / 3) / 4 := by linarith [hΘ.2]
        _ < (2 : ℝ) ^ 2 := by norm_num
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two] at hlog4
    push_cast at hlog4
    linarith
  exact ⟨hlo, hhi⟩

private lemma erratum1a_chi2_gt :
    3 / 50 < chi2 1 1 1 1 1 1 2 1 (vec2 1 0) (vec2 0 0) := by
  have hns : ‖vec2 1 0 - vec2 0 0‖ ^ 2 = 1 :=
    (norm_sq_vec2_sub 1 0 0 0).trans (by norm_num)
  have hpow2 : (2 : ℝ) / 2 = 1 := by norm_num
  have hexp_neg : 3 / 4 < Real.exp (-1 / 4) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 4 : ℝ) ≠ 0)]
  have hexp_half_inv : 9 / 16 < Real.exp (-(1 / 2)) := by
    have hsq : Real.exp (-1 / 4) ^ 2 = Real.exp (-(1 / 2)) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [← hsq]
    exact lt_of_eq_of_lt (by norm_num) (pow_lt_pow_left₀ hexp_neg (by norm_num) (by norm_num))
  have hexp_half_lt : Real.exp (1 / 2) < 16 / 9 := by
    rw [Real.exp_neg] at hexp_half_inv
    nlinarith [mul_inv_cancel₀ (Real.exp_pos (1 / 2 : ℝ)).ne']
  have hsig_gt : (9 : ℝ) / 25 < 1 / (1 + Real.exp (1 / 2)) := by
    have hden_pos : 0 < 1 + Real.exp (1 / 2) := by positivity
    calc (9 : ℝ) / 25 = 1 / (1 + 16 / 9) := by norm_num
      _ < 1 / (1 + Real.exp (1 / 2)) := one_div_lt_one_div_of_lt hden_pos (by linarith)
  have hexp_quarter : 5 / 4 < Real.exp (1 / 4) := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 / 4 : ℝ) ≠ 0)]
  have hexp1_gt : (625 : ℝ) / 256 < Real.exp 1 := by
    have h4 : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [← h4]
    exact lt_of_eq_of_lt (by norm_num) (pow_lt_pow_left₀ hexp_quarter (by norm_num) (by norm_num))
  have hphi_lt : nlehOffset 1 1 < 256 / 881 := by
    rw [nlehOffset_def, one_mul]
    calc 1 / (1 + Real.exp 1) < 1 / (1 + 625 / 256) :=
          one_div_lt_one_div_of_lt (by norm_num) (by linarith)
      _ = 256 / 881 := by norm_num
  have hcoeff_gt : 1 < 1 / (1 - nlehOffset 1 1) :=
    one_lt_one_div (one_sub_nlehOffset_pos 1 1) (by linarith [nlehOffset_pos 1 1])
  have hdiff_gt : (3 : ℝ) / 50 < 1 / (1 + Real.exp (1 / 2)) - nlehOffset 1 1 := by linarith
  rw [chi2_def, hns, hpow2, Real.rpow_one]
  have hexp_arg : -1 * 1 * 1 / (1 ^ 2 + 1) + 1 * 1 = (1 / 2 : ℝ) := by norm_num
  rw [hexp_arg, one_mul]
  nlinarith

/-- For any single-slot instance with `0 < δt`, `0 < Rd`, `Ru < Rd`, `0 < Pc`, `0 < χ`,
`0 ≤ σ`, and `0 ≤ S` where the caching candidate `τCache = min 1 (σ * S / (δt * (Rd - Ru)))`
differs from the energy candidate `τEnergy = χ / (χ + δt * Pc)`, selecting the candidate that
maximizes the objective `τ * δt * Rd` chooses `max τCache τEnergy`, which strictly violates one of
the two constraints, whereas `min τCache τEnergy` equals both `optimalDTSLEHSlot` and
`optimalDTSNLEHSlot`, is feasible, and is the unique feasible maximizer. -/
theorem erratum1a_max_candidate_violates_constraint
    {δt Rd Ru Pc χ σ S : ℝ}
    (hδt : 0 < δt) (hRd : 0 < Rd) (hRu : Ru < Rd)
    (hPc : 0 < Pc) (hχ : 0 < χ) (hσ : 0 ≤ σ) (hS : 0 ≤ S)
    (hne : min 1 (σ * S / (δt * (Rd - Ru))) ≠ χ / (χ + δt * Pc)) :
    let τCache : ℝ := min 1 (σ * S / (δt * (Rd - Ru)))
    let τEnergy : ℝ := χ / (χ + δt * Pc)
    let τMax : ℝ := max τCache τEnergy
    let τMin : ℝ := min τCache τEnergy
    (τCache * δt * Rd < τEnergy * δt * Rd ∨ τEnergy * δt * Rd < τCache * δt * Rd) ∧
      max (τCache * δt * Rd) (τEnergy * δt * Rd) = τMax * δt * Rd ∧
      (τCache < τEnergy → σ * S < τMax * δt * (Rd - Ru)) ∧
      (τEnergy < τCache → χ * (1 - τMax) < τMax * δt * Pc) ∧
      ¬ (τMax * δt * (Rd - Ru) ≤ σ * S ∧ τMax * δt * Pc ≤ χ * (1 - τMax)) ∧
      (0 ≤ τMin ∧ τMin ≤ 1 ∧ τMin * δt * (Rd - Ru) ≤ σ * S ∧
        τMin * δt * Pc ≤ χ * (1 - τMin)) ∧
      (∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → τ * δt * (Rd - Ru) ≤ σ * S → τ * δt * Pc ≤ χ * (1 - τ) →
        τ * δt * Rd ≤ τMin * δt * Rd ∧
          (τ * δt * Rd = τMin * δt * Rd → τ = τMin)) ∧
      τMin = optimalDTSLEHSlot σ S 1 δt Pc χ Rd Ru ∧
      τMin = optimalDTSNLEHSlot σ S 1 δt Pc χ Rd Ru := by
  intro τCache τEnergy τMax τMin
  have hδRd : 0 < δt * Rd := mul_pos hδt hRd
  have hdiff : 0 < Rd - Ru := sub_pos.mpr hRu
  have hden1 : 0 < δt * (Rd - Ru) := mul_pos hδt hdiff
  have hden2 : 0 < χ + δt * Pc := by linarith [mul_pos hδt hPc]
  have hτE_pos : 0 < τEnergy := div_pos hχ hden2
  have hτE_lt1 : τEnergy < 1 := (div_lt_one hden2).mpr (by linarith [mul_pos hδt hPc])
  have hraw_nn : 0 ≤ σ * S / (δt * (Rd - Ru)) := div_nonneg (mul_nonneg hσ hS) hden1.le
  have hτC_nonneg : 0 ≤ τCache := le_min zero_le_one hraw_nn
  have hτC_le1 : τCache ≤ 1 := min_le_left _ _
  have hmax_obj : max (τCache * δt * Rd) (τEnergy * δt * Rd) = τMax * δt * Rd := by
    have hmul : ∀ a b : ℝ, max (a * (δt * Rd)) (b * (δt * Rd)) = max a b * (δt * Rd) := by
      intro a b
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab, max_eq_right (mul_le_mul_of_nonneg_right hab hδRd.le)]
      · rw [max_eq_left hba, max_eq_left (mul_le_mul_of_nonneg_right hba hδRd.le)]
    simpa only [mul_assoc] using hmul τCache τEnergy
  have hord : τCache * δt * Rd < τEnergy * δt * Rd ∨ τEnergy * δt * Rd < τCache * δt * Rd := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left; nlinarith
    · right; nlinarith
  have hcache_fail : τCache < τEnergy → σ * S < τMax * δt * (Rd - Ru) := by
    intro hlt
    have hmax_eq : τMax = τEnergy := max_eq_right hlt.le
    have hlt1 : τCache < 1 := hlt.trans hτE_lt1
    have hτC_eq : τCache = σ * S / (δt * (Rd - Ru)) := by
      rcases min_cases 1 (σ * S / (δt * (Rd - Ru))) with ⟨heq, _⟩ | ⟨heq, _⟩
      · exfalso; linarith
      · exact heq
    rw [hmax_eq]
    have hmul := mul_lt_mul_of_pos_right (hτC_eq ▸ hlt) hden1
    rw [div_mul_cancel₀ _ hden1.ne'] at hmul
    linarith
  have henergy_fail : τEnergy < τCache → χ * (1 - τMax) < τMax * δt * Pc := by
    intro hlt
    have hmax_eq : τMax = τCache := max_eq_left hlt.le
    rw [hmax_eq]
    have hmul := mul_lt_mul_of_pos_right hlt hden2
    rw [div_mul_cancel₀ _ hden2.ne'] at hmul
    linarith
  have hboth_fail : ¬ (τMax * δt * (Rd - Ru) ≤ σ * S ∧ τMax * δt * Pc ≤ χ * (1 - τMax)) := by
    rintro ⟨hc, he⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hcache_fail hlt]
    · linarith [henergy_fail hgt]
  have hmin_feas :
      0 ≤ τMin ∧ τMin ≤ 1 ∧ τMin * δt * (Rd - Ru) ≤ σ * S ∧
        τMin * δt * Pc ≤ χ * (1 - τMin) := by
    refine ⟨le_min hτC_nonneg hτE_pos.le, (min_le_left _ _).trans hτC_le1, ?_, ?_⟩
    · have hle : τMin ≤ σ * S / (δt * (Rd - Ru)) := (min_le_left _ _).trans (min_le_right _ _)
      have hmul := mul_le_mul_of_nonneg_right hle hden1.le
      rw [div_mul_cancel₀ _ hden1.ne'] at hmul
      linarith
    · have hle : τMin ≤ τEnergy := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_right hle hden2.le
      rw [div_mul_cancel₀ _ hden2.ne'] at hmul
      linarith
  have hmin_opt :
      ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → τ * δt * (Rd - Ru) ≤ σ * S → τ * δt * Pc ≤ χ * (1 - τ) →
        τ * δt * Rd ≤ τMin * δt * Rd ∧ (τ * δt * Rd = τMin * δt * Rd → τ = τMin) := by
    intro τ _ hτ1 hc he
    have hleC : τ ≤ τCache := le_min hτ1 ((le_div_iff₀ hden1).mpr (by linarith))
    have hleE : τ ≤ τEnergy := (le_div_iff₀ hden2).mpr (by linarith)
    have hleMin : τ ≤ τMin := le_min hleC hleE
    refine ⟨by nlinarith, fun heq ↦ ?_⟩
    have hprod : τ * (δt * Rd) = τMin * (δt * Rd) := by linarith
    exact mul_right_cancel₀ hδRd.ne' hprod
  have hclipC : clipInterval 0 1 (σ * S / (((1 : ℕ) : ℝ) * δt * (Rd - Ru))) = τCache := by
    rw [clipInterval_def, Nat.cast_one, one_mul, max_eq_right hτC_nonneg]
  have hopt_leh : τMin = optimalDTSLEHSlot σ S 1 δt Pc χ Rd Ru := by
    rw [optimalDTSLEHSlot_def, ite_eq_left_iff.mpr fun h ↦ absurd hRu h,
      dtsCacheCandidate_def, dtsCacheRaw_def, hclipC,
      dtsLEHCandidate_eq_raw hχ.le (mul_pos hδt hPc).le, dtsLEHRaw_def]
  have hopt_nleh : τMin = optimalDTSNLEHSlot σ S 1 δt Pc χ Rd Ru := by
    rw [optimalDTSNLEHSlot_def, ite_eq_left_iff.mpr fun h ↦ absurd hRu h,
      dtsNLEHCacheCandidate_def, hclipC,
      dtsNLEHEnergyCandidate_eq_raw hχ.le (mul_pos hδt hPc).le, dtsNLEHEnergyRaw_def]
  exact ⟨hord, hmax_obj, hcache_fail, henergy_fail, hboth_fail, hmin_feas, hmin_opt,
    hopt_leh, hopt_nleh⟩

private lemma erratum1a_shared_witness :
    0 < thetaFactor 1 (1 / 16) ∧
      (1 / 2 < approxRateUB 1 1 1 2 1 (activeSlotPos ![vec2 0 0, vec2 1 0] 0) (vec2 0 0) ∧
        approxRateUB 1 1 1 2 1 (activeSlotPos ![vec2 0 0, vec2 1 0] 0) (vec2 0 0) < 1) ∧
      (3 / 2 < approxRateDest 1 (thetaFactor 1 (1 / 16)) ((fun _ : Fin 1 ↦ (1 / 2 : ℝ)) 0)
          1 2 1 (activeSlotPos ![vec2 0 0, vec2 1 0] 0) (vec2 0 0) (vec2 1 0) ∧
        approxRateDest 1 (thetaFactor 1 (1 / 16)) ((fun _ : Fin 1 ↦ (1 / 2 : ℝ)) 0)
          1 2 1 (activeSlotPos ![vec2 0 0, vec2 1 0] 0) (vec2 0 0) (vec2 1 0) < 2) ∧
      ‖activeSlotPos ![vec2 0 0, vec2 1 0] 0 - vec2 0 0‖ ^ 2 = 1 ∧
      (0 < min 1 ((3 / 4) * (1 / 4) / (1 *
          (approxRateDest 1 (thetaFactor 1 (1 / 16)) ((fun _ : Fin 1 ↦ (1 / 2 : ℝ)) 0)
            1 2 1 (activeSlotPos ![vec2 0 0, vec2 1 0] 0) (vec2 0 0) (vec2 1 0) -
          approxRateUB 1 1 1 2 1 (activeSlotPos ![vec2 0 0, vec2 1 0] 0) (vec2 0 0)))) ∧
        min 1 ((3 / 4) * (1 / 4) / (1 *
          (approxRateDest 1 (thetaFactor 1 (1 / 16)) ((fun _ : Fin 1 ↦ (1 / 2 : ℝ)) 0)
            1 2 1 (activeSlotPos ![vec2 0 0, vec2 1 0] 0) (vec2 0 0) (vec2 1 0) -
          approxRateUB 1 1 1 2 1 (activeSlotPos ![vec2 0 0, vec2 1 0] 0) (vec2 0 0)))) < 3 / 8) ∧
      IsCacheFeasible 1 1 1 (thetaFactor 1 (1 / 16)) 1 2 1 (3 / 4) (1 / 4) (vec2 0 0)
        (vec2 1 0) (fun _ : Fin 1 ↦ min 1 ((3 / 4) * (1 / 4) / (1 *
          (approxRateDest 1 (thetaFactor 1 (1 / 16)) ((fun _ : Fin 1 ↦ (1 / 2 : ℝ)) 0)
            1 2 1 (activeSlotPos ![vec2 0 0, vec2 1 0] 0) (vec2 0 0) (vec2 1 0) -
          approxRateUB 1 1 1 2 1 (activeSlotPos ![vec2 0 0, vec2 1 0] 0) (vec2 0 0)))))
        (fun _ ↦ 1 / 2) (activeSlotPos ![vec2 0 0, vec2 1 0]) ∧
      IsDemandFeasible 1 1 (thetaFactor 1 (1 / 16)) 1 2 1 (1 / 4) (vec2 0 0) (vec2 1 0)
        (fun _ : Fin 1 ↦ min 1 ((3 / 4) * (1 / 4) / (1 *
          (approxRateDest 1 (thetaFactor 1 (1 / 16)) ((fun _ : Fin 1 ↦ (1 / 2 : ℝ)) 0)
            1 2 1 (activeSlotPos ![vec2 0 0, vec2 1 0] 0) (vec2 0 0) (vec2 1 0) -
          approxRateUB 1 1 1 2 1 (activeSlotPos ![vec2 0 0, vec2 1 0] 0) (vec2 0 0)))))
        (fun _ ↦ 1 / 2) (activeSlotPos ![vec2 0 0, vec2 1 0]) ∧
      IsTrajectoryFeasible ![vec2 0 0, vec2 1 0] (vec2 0 0) (vec2 1 0) 2 1 ∧
      IsDTSBoxFeasible (fun _ : Fin 1 ↦ min 1 ((3 / 4) * (1 / 4) / (1 *
        (approxRateDest 1 (thetaFactor 1 (1 / 16)) ((fun _ : Fin 1 ↦ (1 / 2 : ℝ)) 0)
          1 2 1 (activeSlotPos ![vec2 0 0, vec2 1 0] 0) (vec2 0 0) (vec2 1 0) -
        approxRateUB 1 1 1 2 1 (activeSlotPos ![vec2 0 0, vec2 1 0] 0) (vec2 0 0))))) ∧
      IsBackscatterBoxFeasible (3 / 4) (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) ∧
      ∀ τ : Fin 1 → ℝ, 3 / 8 < τ 0 →
        ¬ IsCacheFeasible 1 1 1 (thetaFactor 1 (1 / 16)) 1 2 1 (3 / 4) (1 / 4) (vec2 0 0)
          (vec2 1 0) τ (fun _ ↦ 1 / 2) (activeSlotPos ![vec2 0 0, vec2 1 0]) := by
  set ws : HorizPos := vec2 0 0
  set wd : HorizPos := vec2 1 0
  set qI : HorizPos := vec2 0 0
  set qF : HorizPos := vec2 1 0
  set q : Fin 2 → HorizPos := ![vec2 0 0, vec2 1 0]
  set Θ : ℝ := thetaFactor 1 (1 / 16)
  set η : Fin 1 → ℝ := fun _ ↦ 1 / 2
  set Ru : ℝ := approxRateUB 1 1 1 2 1 (activeSlotPos q 0) ws
  set Rd : ℝ := approxRateDest 1 Θ (η 0) 1 2 1 (activeSlotPos q 0) ws wd
  set τCache : Fin 1 → ℝ := fun _ ↦ min 1 ((3 / 4) * (1 / 4) / (1 * (Rd - Ru)))
  have hΘ_pos : 0 < Θ := thetaFactor_pos one_ne_zero (by norm_num)
  have hpow2 : (2 : ℝ) / 2 = 1 := by norm_num
  have hns : ‖activeSlotPos q 0 - ws‖ ^ 2 = 1 := by
    rw [activeSlotPos_apply]
    change ‖vec2 1 0 - vec2 0 0‖ ^ 2 = 1
    exact (norm_sq_vec2_sub 1 0 0 0).trans (by norm_num)
  have hnd : ‖activeSlotPos q 0 - wd‖ ^ 2 = 0 := by
    rw [activeSlotPos_apply]
    change ‖vec2 1 0 - vec2 1 0‖ ^ 2 = 0
    exact (norm_sq_vec2_sub 1 0 1 0).trans (by norm_num)
  have hRu_eq : Ru = Real.logb 2 (3 / 2) := by
    dsimp [Ru]; rw [approxRateUB_def, hns, hpow2, Real.rpow_one]
    norm_num
  have hRu_bounds : 1 / 2 < Ru ∧ Ru < 1 := by rw [hRu_eq]; exact logb_two_three_halves_bounds
  have hRd_eq : Rd = Real.logb 2 (1 + Θ / 4) := by
    dsimp [Rd]
    rw [approxRateDest_def, hns, hnd, hpow2, Real.rpow_one, Real.rpow_one]
    have hη0 : η 0 = 1 / 2 := rfl
    rw [hη0]; ring_nf
  have hRd_bounds : 3 / 2 < Rd ∧ Rd < 2 := by rw [hRd_eq]; exact erratum1_logb_rate_bounds
  have hdiff_gt : 1 / 2 < Rd - Ru := by linarith
  have hτC_lt : τCache 0 < 3 / 8 := by
    dsimp [τCache]
    refine lt_of_le_of_lt (min_le_right _ _) ?_
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hτC_eq : τCache 0 = (3 / 16) / (Rd - Ru) := by
    dsimp [τCache]
    rw [min_eq_right (by rw [div_le_iff₀ (by linarith)]; linarith)]
    ring
  have hτC_pos : 0 < τCache 0 := by rw [hτC_eq]; positivity
  have hcache :
      IsCacheFeasible 1 1 1 Θ 1 2 1 (3 / 4) (1 / 4) ws wd τCache η (activeSlotPos q) := by
    rw [isCacheFeasible_iff, totalThroughput_eq_sum_approxRateDest,
      totalUplinkData_eq_sum_approxRateUB]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, mul_one]
    change τCache 0 * Rd ≤ τCache 0 * Ru + (3 / 4) * (1 / 4)
    rw [hτC_eq]
    have hmul : (3 / 16 : ℝ) / (Rd - Ru) * (Rd - Ru) = 3 / 16 :=
      div_mul_cancel₀ _ (by linarith)
    linarith
  have hdemand : IsDemandFeasible 1 1 Θ 1 2 1 (1 / 4) ws wd τCache η (activeSlotPos q) := by
    rw [isDemandFeasible_iff, totalThroughput_eq_sum_approxRateDest]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, mul_one]
    change (1 / 4 : ℝ) ≤ τCache 0 * Rd
    rw [hτC_eq, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith
  have htraj : IsTrajectoryFeasible q qI qF 2 1 := by
    rw [isTrajectoryFeasible_iff]
    refine ⟨fun n ↦ ?_, rfl, rfl⟩
    rw [Fin.eq_zero n, maxStepDist_def]
    have hstep : ‖q 1 - q 0‖ ^ 2 = 1 := by
      have h := norm_sq_vec2_sub 1 0 0 0
      change ‖vec2 1 0 - vec2 0 0‖ ^ 2 = 1
      exact h.trans (by norm_num)
    have hnorm : ‖q 1 - q 0‖ ≤ 2 := by nlinarith [norm_nonneg (q 1 - q 0)]
    simpa using hnorm
  have hbox : IsDTSBoxFeasible τCache := by
    rw [isDTSBoxFeasible_iff]
    intro n
    rw [Fin.eq_zero n]
    exact ⟨hτC_pos.le, by linarith⟩
  have hηbox : IsBackscatterBoxFeasible (3 / 4) η := by
    rw [isBackscatterBoxFeasible_iff]
    exact ⟨⟨by norm_num, by norm_num⟩, fun n ↦ by rw [Fin.eq_zero n]; norm_num [η]⟩
  have hfail : ∀ τ : Fin 1 → ℝ, 3 / 8 < τ 0 →
      ¬ IsCacheFeasible 1 1 1 Θ 1 2 1 (3 / 4) (1 / 4) ws wd τ η (activeSlotPos q) := by
    intro τ hτ
    rw [isCacheFeasible_iff, totalThroughput_eq_sum_approxRateDest,
      totalUplinkData_eq_sum_approxRateUB]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, mul_one]
    change ¬ (τ 0 * Rd ≤ τ 0 * Ru + (3 / 4) * (1 / 4))
    nlinarith
  exact ⟨hΘ_pos, hRu_bounds, hRd_bounds, hns, ⟨hτC_pos, hτC_lt⟩, hcache, hdemand, htraj,
    hbox, hηbox, hfail⟩

/-- Concrete `N = 1` instance on genuine `Defs.lean` and `Formulation.lean` carriers satisfying
all standing assumptions where `τCache < τEnergy`, the objective-maximizing candidate `τEnergy`
violates `IsCacheFeasible`, and `τCache` equals `optimalDTSLEHSlot` and is `IsP1Feasible`. -/
theorem erratum1a_p1_witness :
    let ws : HorizPos := vec2 0 0
    let wd : HorizPos := vec2 1 0
    let qI : HorizPos := vec2 0 0
    let qF : HorizPos := vec2 1 0
    let q : Fin 2 → HorizPos := ![vec2 0 0, vec2 1 0]
    let Θ : ℝ := thetaFactor 1 (1 / 16)
    let η : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let Ru : ℝ := approxRateUB 1 1 1 2 1 (activeSlotPos q 0) ws
    let Rd : ℝ := approxRateDest 1 Θ (η 0) 1 2 1 (activeSlotPos q 0) ws wd
    let χ₁ : ℝ := chi1 1 1 1 1 2 1 (activeSlotPos q 0) ws
    let τCache : Fin 1 → ℝ := fun _ ↦ min 1 ((3 / 4) * (1 / 4) / (1 * (Rd - Ru)))
    let τEnergy : Fin 1 → ℝ := fun _ ↦ χ₁ / (χ₁ + 1 * (1 / 10))
    0 < Θ ∧ 0 < Ru ∧ Ru < Rd ∧ 0 < χ₁ ∧ τCache 0 < τEnergy 0 ∧
      τCache 0 = optimalDTSLEHSlot (3 / 4) (1 / 4) 1 1 (1 / 10) χ₁ Rd Ru ∧
      ¬ IsCacheFeasible 1 1 1 Θ 1 2 1 (3 / 4) (1 / 4) ws wd τEnergy η (activeSlotPos q) ∧
      IsP1Feasible 1 1 1 Θ 1 (1 / 10) 1 2 1 (3 / 4) (1 / 4) 2 (3 / 4) ws wd qI qF q η τCache := by
  intro ws wd qI qF q Θ η Ru Rd χ₁ τCache τEnergy
  obtain ⟨hΘ_pos, hRu_b, hRd_b, hns, ⟨hτC_pos, hτC_lt⟩, hcache, hdemand, htraj, hbox, hηbox,
    hfail⟩ := erratum1a_shared_witness
  change ‖activeSlotPos q 0 - ws‖ ^ 2 = 1 at hns
  change 0 < τCache 0 at hτC_pos
  change τCache 0 < 3 / 8 at hτC_lt
  have hpow2 : (2 : ℝ) / 2 = 1 := by norm_num
  have hχ₁_eq : χ₁ = 1 / 2 := by
    dsimp [χ₁]; rw [chi1_def, hns, hpow2, Real.rpow_one]; norm_num
  have hτE_eq : τEnergy 0 = 5 / 6 := by dsimp [τEnergy]; rw [hχ₁_eq]; norm_num
  have hτC_lt_E : τCache 0 < τEnergy 0 := by linarith
  have hopt : τCache 0 = optimalDTSLEHSlot (3 / 4) (1 / 4) 1 1 (1 / 10) χ₁ Rd Ru := by
    have hRu_lt_Rd : Ru < Rd := by linarith [hRu_b.2, hRd_b.1]
    have hclip : clipInterval 0 1 ((3 / 4) * (1 / 4) / (((1 : ℕ) : ℝ) * 1 * (Rd - Ru))) =
        τCache 0 := by
      rw [clipInterval_def, Nat.cast_one, one_mul, max_eq_right hτC_pos.le]
    rw [optimalDTSLEHSlot_def, ite_eq_left_iff.mpr fun h ↦ absurd hRu_lt_Rd h,
      dtsCacheCandidate_def, dtsCacheRaw_def, hclip,
      dtsLEHCandidate_eq_raw (by rw [hχ₁_eq]; norm_num) (by norm_num), dtsLEHRaw_def]
    exact (min_eq_left hτC_lt_E.le).symm
  have hleh :
      IsCumulativeLEHEnergyFeasible τCache (activeSlotPos q) 1 (1 / 10) 1 1 1 2 1 ws := by
    refine IsSlotLEHEnergyFeasible.isCumulativeLEHEnergyFeasible
      ((isSlotLEHEnergyFeasible_iff ..).mpr fun n ↦ ?_)
    rw [Fin.eq_zero n, backcomEnergyConsumption_def, lehHarvestedEnergy_def,
      hns, hpow2, Real.rpow_one]
    linarith
  have hP1 : IsP1Feasible 1 1 1 Θ 1 (1 / 10) 1 2 1 (3 / 4) (1 / 4) 2 (3 / 4) ws wd qI qF q η
      τCache :=
    (isP1Feasible_iff ..).mpr ⟨hcache, hdemand, hleh, htraj, hbox, hηbox⟩
  exact ⟨hΘ_pos, by linarith [hRu_b.1], by linarith [hRu_b.2, hRd_b.1],
    by rw [hχ₁_eq]; norm_num, hτC_lt_E, hopt, hfail τEnergy (by rw [hτE_eq]; norm_num), hP1⟩

/-- Concrete `N = 1` instance on genuine `Defs.lean`, `Formulation.lean`, and `NonLinearEH.lean`
carriers satisfying all standing assumptions where `τCache < τEnergy`, the objective-maximizing
candidate `τEnergy` violates `IsCacheFeasible`, and `τCache` equals `optimalDTSNLEHSlot` and is
`IsP2Feasible`. -/
theorem erratum1a_p2_witness :
    let ws : HorizPos := vec2 0 0
    let wd : HorizPos := vec2 1 0
    let qI : HorizPos := vec2 0 0
    let qF : HorizPos := vec2 1 0
    let q : Fin 2 → HorizPos := ![vec2 0 0, vec2 1 0]
    let Θ : ℝ := thetaFactor 1 (1 / 16)
    let η : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let Ru : ℝ := approxRateUB 1 1 1 2 1 (activeSlotPos q 0) ws
    let Rd : ℝ := approxRateDest 1 Θ (η 0) 1 2 1 (activeSlotPos q 0) ws wd
    let χ₂ : ℝ := chi2 1 1 1 1 1 1 2 1 (activeSlotPos q 0) ws
    let τCache : Fin 1 → ℝ := fun _ ↦ min 1 ((3 / 4) * (1 / 4) / (1 * (Rd - Ru)))
    let τEnergy : Fin 1 → ℝ := fun _ ↦ χ₂ / (χ₂ + 1 * (1 / 10))
    0 < Θ ∧ 0 < Ru ∧ Ru < Rd ∧ 0 < χ₂ ∧ τCache 0 < τEnergy 0 ∧
      τCache 0 = optimalDTSNLEHSlot (3 / 4) (1 / 4) 1 1 (1 / 10) χ₂ Rd Ru ∧
      ¬ IsCacheFeasible 1 1 1 Θ 1 2 1 (3 / 4) (1 / 4) ws wd τEnergy η (activeSlotPos q) ∧
      IsP2Feasible 1 1 1 Θ 1 (1 / 10) 1 1 1 2 1 (3 / 4) (1 / 4) 2 (3 / 4) ws wd qI qF q η
        τCache := by
  intro ws wd qI qF q Θ η Ru Rd χ₂ τCache τEnergy
  obtain ⟨hΘ_pos, hRu_b, hRd_b, _, ⟨hτC_pos, hτC_lt⟩, hcache, hdemand, htraj, hbox, hηbox,
    hfail⟩ := erratum1a_shared_witness
  change 0 < τCache 0 at hτC_pos
  change τCache 0 < 3 / 8 at hτC_lt
  have hχ₂_gt : 3 / 50 < χ₂ := by
    dsimp [χ₂]
    rw [activeSlotPos_apply]
    exact erratum1a_chi2_gt
  have hχ₂_pos : 0 < χ₂ := by linarith
  have hsum_pos : 0 < χ₂ + 1 * (1 / 10) := by linarith
  have hτE_gt : 3 / 8 < τEnergy 0 := by
    dsimp [τEnergy]
    rw [lt_div_iff₀ hsum_pos]
    linarith
  have hτC_lt_E : τCache 0 < τEnergy 0 := hτC_lt.trans hτE_gt
  have hopt : τCache 0 = optimalDTSNLEHSlot (3 / 4) (1 / 4) 1 1 (1 / 10) χ₂ Rd Ru := by
    have hRu_lt_Rd : Ru < Rd := by linarith [hRu_b.2, hRd_b.1]
    have hclip : clipInterval 0 1 ((3 / 4) * (1 / 4) / (((1 : ℕ) : ℝ) * 1 * (Rd - Ru))) =
        τCache 0 := by
      rw [clipInterval_def, Nat.cast_one, one_mul, max_eq_right hτC_pos.le]
    rw [optimalDTSNLEHSlot_def, ite_eq_left_iff.mpr fun h ↦ absurd hRu_lt_Rd h,
      dtsNLEHCacheCandidate_def, hclip,
      dtsNLEHEnergyCandidate_eq_raw hχ₂_pos.le (by norm_num), dtsNLEHEnergyRaw_def]
    exact (min_eq_left hτC_lt_E.le).symm
  have hnleh :
      IsCumulativeNLEHEnergyFeasible τCache (activeSlotPos q) 1 (1 / 10) 1 1 1 1 1 2 1 ws := by
    refine IsSlotNLEHEnergyFeasible.isCumulativeNLEHEnergyFeasible
      ((isSlotNLEHEnergyFeasible_iff ..).mpr fun n ↦ ?_)
    rw [Fin.eq_zero n, backcomEnergyConsumption_def, nlehHarvestedEnergy_eq_chi2_mul]
    have hle : τCache 0 ≤ dtsNLEHEnergyRaw χ₂ 1 (1 / 10) := by
      rw [dtsNLEHEnergyRaw_def]
      exact hτC_lt_E.le
    have hslot := (le_dtsNLEHEnergyRaw_iff_slot_energy hsum_pos).mpr hle
    change τCache 0 * 1 * (1 / 10) ≤ (1 - τCache 0) * χ₂
    linarith
  have hP2 : IsP2Feasible 1 1 1 Θ 1 (1 / 10) 1 1 1 2 1 (3 / 4) (1 / 4) 2 (3 / 4) ws wd qI qF q η
      τCache :=
    (isP2Feasible_iff ..).mpr ⟨hcache, hdemand, hnleh, htraj, hbox, hηbox⟩
  exact ⟨hΘ_pos, by linarith [hRu_b.1], by linarith [hRu_b.2, hRd_b.1], hχ₂_pos, hτC_lt_E, hopt,
    hfail τEnergy hτE_gt, hP2⟩

/-- Explicit two-slot (`N = 2`) counterexample on genuine `Defs.lean` and `Formulation.lean`
carriers showing that the Appendix B equal-split formula (Eq. (B.1))
`τEq n = min 1 (max 0 (σ * S / (2 * δt * (Rd n - Ru n))))` is strictly suboptimal for
`\mathcal{P}_1^{\boldsymbol{\tau}}` when `Rd n - Ru n` varies across slots: both `τEq` and a
non-equal split `τOpt` are `IsP1Feasible`, yet `τOpt` achieves strictly higher `totalThroughput`.
-/
theorem erratum1b_equal_cache_split_suboptimal_two_slots :
    let ws : HorizPos := vec2 0 0
    let wd : HorizPos := vec2 1 0
    let qI : HorizPos := vec2 0 0
    let qF : HorizPos := vec2 1 0
    let q : Fin 3 → HorizPos := ![vec2 0 0, vec2 0 0, vec2 1 0]
    let Θ : ℝ := thetaFactor 1 (1 / 16)
    let η : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let Ru : Fin 2 → ℝ := fun n ↦ approxRateUB 1 1 1 2 1 (activeSlotPos q n) ws
    let Rd : Fin 2 → ℝ := fun n ↦ approxRateDest 1 Θ (η n) 1 2 1 (activeSlotPos q n) ws wd
    let τEq : Fin 2 → ℝ := fun n ↦ min 1 (max 0 ((3 / 4) * (1 / 4) / (2 * 1 * (Rd n - Ru n))))
    let τOpt : Fin 2 → ℝ :=
      ![(3 / 4) * ((3 / 4) * (1 / 4)) / (1 * (Rd 0 - Ru 0)),
        (1 / 4) * ((3 / 4) * (1 / 4)) / (1 * (Rd 1 - Ru 1))]
    (∀ n : Fin 2, 0 < Ru n ∧ Ru n < Rd n) ∧
      Rd 0 - Ru 0 < Rd 1 - Ru 1 ∧
      (∀ n : Fin 2, τEq n = (3 / 4) * (1 / 4) / (2 * 1 * (Rd n - Ru n))) ∧
      (∀ n : Fin 2, τEq n = dtsCacheCandidate (3 / 4) (1 / 4) 2 1 (Rd n) (Ru n)) ∧
      IsP1Feasible 1 1 1 Θ 1 (1 / 10) 1 2 1 (3 / 4) (1 / 4) 2 (3 / 4) ws wd qI qF q η τEq ∧
      IsP1Feasible 1 1 1 Θ 1 (1 / 10) 1 2 1 (3 / 4) (1 / 4) 2 (3 / 4) ws wd qI qF q η τOpt ∧
      totalThroughput 1 1 Θ 1 2 1 ws wd τEq η (activeSlotPos q) <
        totalThroughput 1 1 Θ 1 2 1 ws wd τOpt η (activeSlotPos q) := by
  intro ws wd qI qF q Θ η Ru Rd τEq τOpt
  have hpow2 : (2 : ℝ) / 2 = 1 := by norm_num
  have hns0 : ‖activeSlotPos q 0 - ws‖ ^ 2 = 0 := by
    rw [activeSlotPos_apply]
    change ‖vec2 0 0 - vec2 0 0‖ ^ 2 = 0
    exact (norm_sq_vec2_sub 0 0 0 0).trans (by norm_num)
  have hnd0 : ‖activeSlotPos q 0 - wd‖ ^ 2 = 1 := by
    rw [activeSlotPos_apply]
    change ‖vec2 0 0 - vec2 1 0‖ ^ 2 = 1
    exact (norm_sq_vec2_sub 0 0 1 0).trans (by norm_num)
  have hns1 : ‖activeSlotPos q 1 - ws‖ ^ 2 = 1 := by
    rw [activeSlotPos_apply]
    change ‖vec2 1 0 - vec2 0 0‖ ^ 2 = 1
    exact (norm_sq_vec2_sub 1 0 0 0).trans (by norm_num)
  have hnd1 : ‖activeSlotPos q 1 - wd‖ ^ 2 = 0 := by
    rw [activeSlotPos_apply]
    change ‖vec2 1 0 - vec2 1 0‖ ^ 2 = 0
    exact (norm_sq_vec2_sub 1 0 1 0).trans (by norm_num)
  have hRu0 : Ru 0 = 1 := by
    dsimp [Ru]; rw [approxRateUB_def, hns0, hpow2, Real.rpow_one]
    norm_num [Real.logb_self_eq_one one_lt_two]
  have hRu1 : Ru 1 = Real.logb 2 (3 / 2) := by
    dsimp [Ru]; rw [approxRateUB_def, hns1, hpow2, Real.rpow_one]
    norm_num
  have hRu1_bounds : 1 / 2 < Ru 1 ∧ Ru 1 < 1 := by rw [hRu1]; exact logb_two_three_halves_bounds
  have hRd_eq : ∀ n : Fin 2, Rd n = Real.logb 2 (1 + Θ / 4) := by
    refine forall_fin_two ?_ ?_
    · dsimp [Rd]
      rw [approxRateDest_def, hns0, hnd0, hpow2, Real.rpow_one, Real.rpow_one]
      have hη0 : η 0 = 1 / 2 := rfl; rw [hη0]; ring_nf
    · dsimp [Rd]
      rw [approxRateDest_def, hns1, hnd1, hpow2, Real.rpow_one, Real.rpow_one]
      have hη1 : η 1 = 1 / 2 := rfl; rw [hη1]; ring_nf
  have hRd0_eq : Rd 0 = Rd 1 := by rw [hRd_eq 0, hRd_eq 1]
  have hRd_bounds : 3 / 2 < Rd 0 ∧ Rd 0 < 2 := by rw [hRd_eq 0]; exact erratum1_logb_rate_bounds
  have hd0_gt : 1 / 2 < Rd 0 - Ru 0 := by linarith
  have hd1_gt : 1 / 2 < Rd 1 - Ru 1 := by linarith
  have hd0_lt_d1 : Rd 0 - Ru 0 < Rd 1 - Ru 1 := by linarith [hRu1_bounds.2]
  have hτEq_unclipped : ∀ n : Fin 2, τEq n = (3 / 4) * (1 / 4) / (2 * 1 * (Rd n - Ru n)) := by
    refine forall_fin_two ?_ ?_
    · have hpos : 0 ≤ (3 / 4 : ℝ) * (1 / 4) / (2 * 1 * (Rd 0 - Ru 0)) :=
        div_nonneg (by norm_num) (by linarith)
      have hle1 : (3 / 4 : ℝ) * (1 / 4) / (2 * 1 * (Rd 0 - Ru 0)) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      dsimp [τEq]; rw [max_eq_right hpos, min_eq_right hle1]
    · have hpos : 0 ≤ (3 / 4 : ℝ) * (1 / 4) / (2 * 1 * (Rd 1 - Ru 1)) :=
        div_nonneg (by norm_num) (by linarith)
      have hle1 : (3 / 4 : ℝ) * (1 / 4) / (2 * 1 * (Rd 1 - Ru 1)) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      dsimp [τEq]; rw [max_eq_right hpos, min_eq_right hle1]
  have hτEq_box : IsDTSBoxFeasible τEq := by
    rw [isDTSBoxFeasible_iff]
    refine forall_fin_two ?_ ?_
    · rw [hτEq_unclipped 0]
      exact ⟨div_nonneg (by norm_num) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
    · rw [hτEq_unclipped 1]
      exact ⟨div_nonneg (by norm_num) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  have hτEq_cand : ∀ n : Fin 2, τEq n = dtsCacheCandidate (3 / 4) (1 / 4) 2 1 (Rd n) (Ru n) := by
    intro n
    have hbox := (isDTSBoxFeasible_iff ..).mp hτEq_box n
    rw [hτEq_unclipped n] at hbox ⊢
    rw [dtsCacheCandidate_def, dtsCacheRaw_def]
    norm_num at hbox ⊢
    exact (clipInterval_eq_self hbox.1 hbox.2).symm
  have hτEq_le_half : ∀ n : Fin 2, τEq n ≤ 1 / 2 := by
    refine forall_fin_two ?_ ?_
    · rw [hτEq_unclipped 0, div_le_iff₀ (by linarith)]; linarith
    · rw [hτEq_unclipped 1, div_le_iff₀ (by linarith)]; linarith
  have hτOpt_box : IsDTSBoxFeasible τOpt := by
    rw [isDTSBoxFeasible_iff]
    refine forall_fin_two ?_ ?_
    · change 0 ≤ (3 / 4 : ℝ) * ((3 / 4) * (1 / 4)) / (1 * (Rd 0 - Ru 0)) ∧
          (3 / 4 : ℝ) * ((3 / 4) * (1 / 4)) / (1 * (Rd 0 - Ru 0)) ≤ 1
      exact ⟨div_nonneg (by norm_num) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
    · change 0 ≤ (1 / 4 : ℝ) * ((3 / 4) * (1 / 4)) / (1 * (Rd 1 - Ru 1)) ∧
          (1 / 4 : ℝ) * ((3 / 4) * (1 / 4)) / (1 * (Rd 1 - Ru 1)) ≤ 1
      exact ⟨div_nonneg (by norm_num) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  have hτOpt_le_half : ∀ n : Fin 2, τOpt n ≤ 1 / 2 := by
    refine forall_fin_two ?_ ?_
    · change (3 / 4 : ℝ) * ((3 / 4) * (1 / 4)) / (1 * (Rd 0 - Ru 0)) ≤ 1 / 2
      rw [div_le_iff₀ (by linarith)]; linarith
    · change (1 / 4 : ℝ) * ((3 / 4) * (1 / 4)) / (1 * (Rd 1 - Ru 1)) ≤ 1 / 2
      rw [div_le_iff₀ (by linarith)]; linarith
  have htraj : IsTrajectoryFeasible q qI qF 2 1 := by
    rw [isTrajectoryFeasible_iff]
    refine ⟨forall_fin_two ?_ ?_, rfl, rfl⟩
    · rw [maxStepDist_def]
      have hstep : ‖q 1 - q 0‖ ^ 2 = 0 := by
        have h := norm_sq_vec2_sub 0 0 0 0
        change ‖vec2 0 0 - vec2 0 0‖ ^ 2 = 0
        exact h.trans (by norm_num)
      have hnorm : ‖q 1 - q 0‖ ≤ 2 := by nlinarith [norm_nonneg (q 1 - q 0)]
      simpa using hnorm
    · rw [maxStepDist_def]
      have hstep : ‖q 2 - q 1‖ ^ 2 = 1 := by
        have h := norm_sq_vec2_sub 1 0 0 0
        change ‖vec2 1 0 - vec2 0 0‖ ^ 2 = 1
        exact h.trans (by norm_num)
      have hnorm : ‖q 2 - q 1‖ ≤ 2 := by nlinarith [norm_nonneg (q 2 - q 1)]
      simpa using hnorm
  have hηbox : IsBackscatterBoxFeasible (3 / 4) η := by
    rw [isBackscatterBoxFeasible_iff]
    exact ⟨⟨by norm_num, by norm_num⟩, fun _ ↦ by norm_num [η]⟩
  have hns_slot_le : ∀ n : Fin 2, ‖activeSlotPos q n - ws‖ ^ 2 ≤ 1 :=
    forall_fin_two (by linarith [hns0]) (by linarith [hns1])
  have hleh_of_le_half : ∀ τ' : Fin 2 → ℝ, (∀ n, τ' n ≤ 1 / 2) →
      IsCumulativeLEHEnergyFeasible τ' (activeSlotPos q) 1 (1 / 10) 1 1 1 2 1 ws := by
    intro τ' hhalf
    refine IsSlotLEHEnergyFeasible.isCumulativeLEHEnergyFeasible
      ((isSlotLEHEnergyFeasible_iff ..).mpr fun n ↦ ?_)
    rw [backcomEnergyConsumption_def, lehHarvestedEnergy_def, hpow2, Real.rpow_one]
    have hden_le : 1 ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2 ≤ 2 := by linarith [hns_slot_le n]
    have hden_pos : 0 < 1 ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2 := by positivity
    have hτn := hhalf n
    have hdiv : (1 : ℝ) / 4 ≤
        1 * (1 - τ' n) * 1 * 1 * 1 / (1 ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2) := by
      calc (1 : ℝ) / 4 = (1 / 2) / 2 := by norm_num
        _ ≤ (1 - τ' n) / 2 := div_le_div_of_nonneg_right (by linarith) (by norm_num)
        _ ≤ (1 - τ' n) / (1 ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2) :=
          div_le_div_of_nonneg_left (by linarith) hden_pos hden_le
        _ = 1 * (1 - τ' n) * 1 * 1 * 1 / (1 ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2) := by ring
    linarith
  have hτEq_cache :
      IsCacheFeasible 1 1 1 Θ 1 2 1 (3 / 4) (1 / 4) ws wd τEq η (activeSlotPos q) := by
    rw [isCacheFeasible_iff, totalThroughput_eq_sum_approxRateDest,
      totalUplinkData_eq_sum_approxRateUB]
    simp_rw [Fin.sum_univ_two]
    change τEq 0 * 1 * Rd 0 + τEq 1 * 1 * Rd 1 ≤
      τEq 0 * 1 * Ru 0 + τEq 1 * 1 * Ru 1 + (3 / 4) * (1 / 4)
    rw [hτEq_unclipped 0, hτEq_unclipped 1]
    have h0 : (3 / 4 : ℝ) * (1 / 4) / (2 * 1 * (Rd 0 - Ru 0)) * (Rd 0 - Ru 0) = 3 / 32 := by
      have hne : Rd 0 - Ru 0 ≠ 0 := by linarith
      field_simp; norm_num
    have h1 : (3 / 4 : ℝ) * (1 / 4) / (2 * 1 * (Rd 1 - Ru 1)) * (Rd 1 - Ru 1) = 3 / 32 := by
      have hne : Rd 1 - Ru 1 ≠ 0 := by linarith
      field_simp; norm_num
    linarith
  have hτOpt_cache :
      IsCacheFeasible 1 1 1 Θ 1 2 1 (3 / 4) (1 / 4) ws wd τOpt η (activeSlotPos q) := by
    rw [isCacheFeasible_iff, totalThroughput_eq_sum_approxRateDest,
      totalUplinkData_eq_sum_approxRateUB]
    simp_rw [Fin.sum_univ_two]
    change τOpt 0 * 1 * Rd 0 + τOpt 1 * 1 * Rd 1 ≤
      τOpt 0 * 1 * Ru 0 + τOpt 1 * 1 * Ru 1 + (3 / 4) * (1 / 4)
    have h0 : τOpt 0 * (Rd 0 - Ru 0) = (3 / 4) * ((3 / 4) * (1 / 4)) := by
      change (3 / 4 : ℝ) * ((3 / 4) * (1 / 4)) / (1 * (Rd 0 - Ru 0)) * (Rd 0 - Ru 0) = _
      have hne : Rd 0 - Ru 0 ≠ 0 := by linarith
      field_simp
    have h1 : τOpt 1 * (Rd 1 - Ru 1) = (1 / 4) * ((3 / 4) * (1 / 4)) := by
      change (1 / 4 : ℝ) * ((3 / 4) * (1 / 4)) / (1 * (Rd 1 - Ru 1)) * (Rd 1 - Ru 1) = _
      have hne : Rd 1 - Ru 1 ≠ 0 := by linarith
      field_simp
    linarith
  have hτEq_demand : IsDemandFeasible 1 1 Θ 1 2 1 (1 / 4) ws wd τEq η (activeSlotPos q) := by
    rw [isDemandFeasible_iff, totalThroughput_eq_sum_approxRateDest, Fin.sum_univ_two]
    change (1 / 4 : ℝ) ≤ τEq 0 * 1 * Rd 0 + τEq 1 * 1 * Rd 1
    rw [hτEq_unclipped 0, hτEq_unclipped 1]
    have hm0 : (3 / 16 : ℝ) < (3 / 4) * (1 / 4) / (2 * 1 * (Rd 0 - Ru 0)) * Rd 0 := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]
      linarith
    have hm1 : (1 / 8 : ℝ) < (3 / 4) * (1 / 4) / (2 * 1 * (Rd 1 - Ru 1)) * Rd 1 := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]
      linarith [hRu1_bounds.1]
    linarith
  have hstrict_tp :
      totalThroughput 1 1 Θ 1 2 1 ws wd τEq η (activeSlotPos q) <
        totalThroughput 1 1 Θ 1 2 1 ws wd τOpt η (activeSlotPos q) := by
    rw [totalThroughput_eq_sum_approxRateDest, totalThroughput_eq_sum_approxRateDest]
    simp_rw [Fin.sum_univ_two]
    change τEq 0 * 1 * Rd 0 + τEq 1 * 1 * Rd 1 < τOpt 0 * 1 * Rd 0 + τOpt 1 * 1 * Rd 1
    have hinv_lt : 1 / (Rd 1 - Ru 1) < 1 / (Rd 0 - Ru 0) :=
      one_div_lt_one_div_of_lt (by linarith) hd0_lt_d1
    have hdiff_sum : τEq 0 + τEq 1 < τOpt 0 + τOpt 1 := by
      rw [hτEq_unclipped 0, hτEq_unclipped 1]
      have h0 : τOpt 0 = (3 / 4) * ((3 / 4) * (1 / 4)) * (1 / (Rd 0 - Ru 0)) := by
        change (3 / 4 : ℝ) * ((3 / 4) * (1 / 4)) / (1 * (Rd 0 - Ru 0)) = _
        ring
      have h1 : τOpt 1 = (1 / 4) * ((3 / 4) * (1 / 4)) * (1 / (Rd 1 - Ru 1)) := by
        change (1 / 4 : ℝ) * ((3 / 4) * (1 / 4)) / (1 * (Rd 1 - Ru 1)) = _
        ring
      have he0 : (3 / 4 : ℝ) * (1 / 4) / (2 * 1 * (Rd 0 - Ru 0)) =
          (1 / 2) * ((3 / 4) * (1 / 4)) * (1 / (Rd 0 - Ru 0)) := by
        have hne : Rd 0 - Ru 0 ≠ 0 := by linarith
        field_simp
      have he1 : (3 / 4 : ℝ) * (1 / 4) / (2 * 1 * (Rd 1 - Ru 1)) =
          (1 / 2) * ((3 / 4) * (1 / 4)) * (1 / (Rd 1 - Ru 1)) := by
        have hne : Rd 1 - Ru 1 ≠ 0 := by linarith
        field_simp
      rw [h0, h1, he0, he1]
      linarith
    have h_lhs : τEq 0 * 1 * Rd 0 + τEq 1 * 1 * Rd 1 = (τEq 0 + τEq 1) * Rd 0 := by
      rw [← hRd0_eq]; ring
    have h_rhs : τOpt 0 * 1 * Rd 0 + τOpt 1 * 1 * Rd 1 = (τOpt 0 + τOpt 1) * Rd 0 := by
      rw [← hRd0_eq]; ring
    rw [h_lhs, h_rhs]
    exact mul_lt_mul_of_pos_right hdiff_sum (by linarith [hRd_bounds.1])
  have hτOpt_demand : IsDemandFeasible 1 1 Θ 1 2 1 (1 / 4) ws wd τOpt η (activeSlotPos q) := by
    rw [isDemandFeasible_iff] at hτEq_demand ⊢
    linarith
  have hrates : ∀ n : Fin 2, 0 < Ru n ∧ Ru n < Rd n :=
    forall_fin_two ⟨by linarith, by linarith⟩ ⟨by linarith [hRu1_bounds.1], by linarith⟩
  exact ⟨hrates, hd0_lt_d1, hτEq_unclipped, hτEq_cand,
    (isP1Feasible_iff ..).mpr
      ⟨hτEq_cache, hτEq_demand, hleh_of_le_half τEq hτEq_le_half, htraj, hτEq_box, hηbox⟩,
    (isP1Feasible_iff ..).mpr
      ⟨hτOpt_cache, hτOpt_demand, hleh_of_le_half τOpt hτOpt_le_half, htraj, hτOpt_box, hηbox⟩,
    hstrict_tp⟩

/-- Explicit two-slot (`N = 2`) witness showing cumulative LEH feasibility (`IsP1Feasible`)
strictly outperforms every slot-wise LEH energy-feasible schedule—and in particular the
slot-wise Eq. (34b) formula—even when `Rd n < Ru n` in every slot so Eq. (34a) does not apply. -/
theorem twoSlot_cumulative_leh_beats_slotwise :
    ∃ (B δt ω0 σdSq Ps Pc μ α H σ S Vmax ηmax : ℝ)
      (ws wd qI qF : HorizPos) (q : Fin 3 → HorizPos) (η τCum : Fin 2 → ℝ),
      0 < B ∧ 0 < δt ∧ 0 < ω0 ∧ 0 < σdSq ∧ 0 < Ps ∧ 0 < Pc ∧ 0 < μ ∧ 0 < α ∧ 0 < H ∧
        0 < σ ∧ σ ≤ 1 ∧ 0 < S ∧ 0 < Vmax ∧ 0 < ηmax ∧ ηmax < 1 ∧ ws ≠ wd ∧ qI ≠ qF ∧
        (let Θ := thetaFactor ω0 σdSq
         let Ru : Fin 2 → ℝ := fun n ↦ approxRateUB B ω0 Ps α H (activeSlotPos q n) ws
         let Rd : Fin 2 → ℝ := fun n ↦ approxRateDest B Θ (η n) Ps α H (activeSlotPos q n) ws wd
         let χ₁ : Fin 2 → ℝ := fun n ↦ chi1 μ δt ω0 Ps α H (activeSlotPos q n) ws
         let τ23b : Fin 2 → ℝ := fun n ↦ optimalDTSLEHSlot σ S 2 δt Pc (χ₁ n) (Rd n) (Ru n)
         (∀ n : Fin 2, Rd n < Ru n) ∧
           IsP1Feasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF q η τCum ∧
           IsP1Feasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF q η τ23b ∧
           IsSlotLEHEnergyFeasible τ23b (activeSlotPos q) δt Pc μ Ps ω0 α H ws ∧
           ∀ τSlot : Fin 2 → ℝ, IsDTSBoxFeasible τSlot →
             IsSlotLEHEnergyFeasible τSlot (activeSlotPos q) δt Pc μ Ps ω0 α H ws →
             totalThroughput B δt Θ Ps α H ws wd τSlot η (activeSlotPos q) <
               totalThroughput B δt Θ Ps α H ws wd τCum η (activeSlotPos q)) := by
  let Θ : ℝ := thetaFactor 1 1
  let ws : HorizPos := vec2 0 0
  let wd : HorizPos := vec2 2 0
  let qI : HorizPos := vec2 0 0
  let qF : HorizPos := vec2 1 0
  let q : Fin 3 → HorizPos := ![vec2 0 0, vec2 0 0, vec2 1 0]
  let η : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let τCum : Fin 2 → ℝ := ![0, 1]
  let Ru : Fin 2 → ℝ := fun n ↦ approxRateUB 1 1 12 2 1 (activeSlotPos q n) ws
  let Rd : Fin 2 → ℝ := fun n ↦ approxRateDest 1 Θ (η n) 12 2 1 (activeSlotPos q n) ws wd
  let χ₁ : Fin 2 → ℝ := fun n ↦ chi1 1 1 1 12 2 1 (activeSlotPos q n) ws
  let τ23b : Fin 2 → ℝ := fun n ↦ optimalDTSLEHSlot (1 / 2) (1 / 4) 2 1 12 (χ₁ n) (Rd n) (Ru n)
  have hΘ_b : 1 / 2 < Θ ∧ Θ < 2 / 3 := by
    have h16 := thetaFactor_one_one_sixteenth_bounds
    have h_eq : thetaFactor 1 (1 / 16) = 16 * Θ := by
      dsimp [Θ]; rw [thetaFactor_def, thetaFactor_def]; ring
    rw [h_eq] at h16; constructor <;> linarith
  have hpow2 : (2 : ℝ) / 2 = 1 := by norm_num
  have hns0 : ‖activeSlotPos q 0 - ws‖ ^ 2 = 0 := by
    rw [activeSlotPos_apply]; change ‖vec2 0 0 - vec2 0 0‖ ^ 2 = 0
    exact (norm_sq_vec2_sub 0 0 0 0).trans (by norm_num)
  have hnd0 : ‖activeSlotPos q 0 - wd‖ ^ 2 = 4 := by
    rw [activeSlotPos_apply]; change ‖vec2 0 0 - vec2 2 0‖ ^ 2 = 4
    exact (norm_sq_vec2_sub 0 0 2 0).trans (by norm_num)
  have hns1 : ‖activeSlotPos q 1 - ws‖ ^ 2 = 1 := by
    rw [activeSlotPos_apply]; change ‖vec2 1 0 - vec2 0 0‖ ^ 2 = 1
    exact (norm_sq_vec2_sub 1 0 0 0).trans (by norm_num)
  have hnd1 : ‖activeSlotPos q 1 - wd‖ ^ 2 = 1 := by
    rw [activeSlotPos_apply]; change ‖vec2 1 0 - vec2 2 0‖ ^ 2 = 1
    exact (norm_sq_vec2_sub 1 0 2 0).trans (by norm_num)
  have hws_wd : ws ≠ wd := fun h ↦ by
    have h0 := congrArg (fun v : HorizPos ↦ v 0) h; norm_num [ws, wd] at h0
  have hqI_qF : qI ≠ qF := fun h ↦ by
    have h0 := congrArg (fun v : HorizPos ↦ v 0) h; norm_num [qI, qF] at h0
  have hχ0 : χ₁ 0 = 12 := by
    dsimp [χ₁]; rw [chi1_def, hns0, hpow2, Real.rpow_one]; norm_num
  have hχ1 : χ₁ 1 = 6 := by
    dsimp [χ₁]; rw [chi1_def, hns1, hpow2, Real.rpow_one]; norm_num
  have hRu0 : Ru 0 = Real.logb 2 13 := by
    dsimp [Ru]; rw [approxRateUB_def, hns0, hpow2, Real.rpow_one]; norm_num
  have hRu1 : Ru 1 = Real.logb 2 7 := by
    dsimp [Ru]; rw [approxRateUB_def, hns1, hpow2, Real.rpow_one]; norm_num
  have hRd0 : Rd 0 = Real.logb 2 (1 + 6 * Θ / 5) := by
    dsimp [Rd]; rw [approxRateDest_def, hns0, hnd0, hpow2, Real.rpow_one, Real.rpow_one]
    have hη0 : η 0 = 1 / 2 := rfl; rw [hη0]; ring_nf
  have hRd1 : Rd 1 = Real.logb 2 (1 + 3 * Θ / 2) := by
    dsimp [Rd]; rw [approxRateDest_def, hns1, hnd1, hpow2, Real.rpow_one]
    have hη1 : η 1 = 1 / 2 := rfl; rw [hη1]; ring_nf
  have hRd0_lo : 1 / 2 < Rd 0 := by
    have hpow : Real.logb 2 2 < Real.logb 2 ((8 / 5 : ℝ) ^ 2) :=
      Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
    rw [Real.logb_self_eq_one one_lt_two, Real.logb_pow] at hpow; push_cast at hpow
    have hlt : Real.logb 2 (8 / 5) < Rd 0 := by
      rw [hRd0]; exact Real.logb_lt_logb one_lt_two (by norm_num) (by linarith [hΘ_b.1])
    linarith
  have hRd0_lt_Rd1 : Rd 0 < Rd 1 := by
    rw [hRd0, hRd1]
    exact Real.logb_lt_logb one_lt_two (by linarith [hΘ_b.1]) (by linarith [hΘ_b.1])
  have hRd_lt_Ru : ∀ n : Fin 2, Rd n < Ru n := by
    refine forall_fin_two ?_ ?_
    · rw [hRd0, hRu0]
      exact Real.logb_lt_logb one_lt_two (by linarith [hΘ_b.1]) (by linarith [hΘ_b.2])
    · rw [hRd1, hRu1]
      exact Real.logb_lt_logb one_lt_two (by linarith [hΘ_b.1]) (by linarith [hΘ_b.2])
  have hτ23b_0 : τ23b 0 = 1 / 2 := by
    dsimp [τ23b]; rw [optimalDTSLEHSlot_def, ite_eq_right (not_lt.mpr (hRd_lt_Ru 0).le),
      dtsLEHCandidate_eq_raw (by rw [hχ0]; norm_num) (by norm_num), dtsLEHRaw_def, hχ0]
    norm_num
  have hτ23b_1 : τ23b 1 = 1 / 3 := by
    dsimp [τ23b]; rw [optimalDTSLEHSlot_def, ite_eq_right (not_lt.mpr (hRd_lt_Ru 1).le),
      dtsLEHCandidate_eq_raw (by rw [hχ1]; norm_num) (by norm_num), dtsLEHRaw_def, hχ1]
    norm_num
  have htraj : IsTrajectoryFeasible q qI qF 2 1 :=
    (isTrajectoryFeasible_iff ..).mpr ⟨forall_fin_two
      (by rw [maxStepDist_def]; change ‖vec2 0 0 - vec2 0 0‖ ≤ 2 * 1; simp)
      (by rw [maxStepDist_def]; change ‖vec2 1 0 - vec2 0 0‖ ≤ 2 * 1
          have hsq : ‖vec2 1 0 - vec2 0 0‖ ^ 2 = 1 :=
            (norm_sq_vec2_sub 1 0 0 0).trans (by norm_num)
          have hn : ‖vec2 1 0 - vec2 0 0‖ ≤ 2 := by nlinarith [norm_nonneg (vec2 1 0 - vec2 0 0)]
          linarith), rfl, rfl⟩
  have hηbox : IsBackscatterBoxFeasible (1 / 2) η :=
    (isBackscatterBoxFeasible_iff ..).mpr ⟨⟨by norm_num, by norm_num⟩, fun _ ↦ by norm_num [η]⟩
  have hCum_box : IsDTSBoxFeasible τCum :=
    (isDTSBoxFeasible_iff ..).mpr (forall_fin_two (by norm_num [τCum]) (by norm_num [τCum]))
  have h23b_box : IsDTSBoxFeasible τ23b :=
    (isDTSBoxFeasible_iff ..).mpr (forall_fin_two (by rw [hτ23b_0]; norm_num)
      (by rw [hτ23b_1]; norm_num))
  have hCum_cache :
      IsCacheFeasible 1 1 1 Θ 12 2 1 (1 / 2) (1 / 4) ws wd τCum η (activeSlotPos q) := by
    rw [isCacheFeasible_iff, totalThroughput_eq_sum_approxRateDest,
      totalUplinkData_eq_sum_approxRateUB, Fin.sum_univ_two, Fin.sum_univ_two]
    change τCum 0 * 1 * Rd 0 + τCum 1 * 1 * Rd 1 ≤
      τCum 0 * 1 * Ru 0 + τCum 1 * 1 * Ru 1 + (1 / 2) * (1 / 4)
    norm_num [τCum]; linarith [hRd_lt_Ru 1]
  have hCum_dem : IsDemandFeasible 1 1 Θ 12 2 1 (1 / 4) ws wd τCum η (activeSlotPos q) := by
    rw [isDemandFeasible_iff, totalThroughput_eq_sum_approxRateDest, Fin.sum_univ_two]
    change (1 / 4 : ℝ) ≤ τCum 0 * 1 * Rd 0 + τCum 1 * 1 * Rd 1
    norm_num [τCum]; linarith [hRd0_lo, hRd0_lt_Rd1]
  have hCum_eng : IsCumulativeLEHEnergyFeasible τCum (activeSlotPos q) 1 12 1 12 1 2 1 ws := by
    rw [isCumulativeLEHEnergyFeasible_iff]
    refine forall_fin_two ?_ ?_
    · have hIic0 : Finset.Iic (0 : Fin 2) = {0} := by decide
      rw [hIic0, Finset.sum_singleton, Finset.sum_singleton, backcomEnergyConsumption_def,
        lehHarvestedEnergy_eq_chi1_mul]
      change τCum 0 * 1 * 12 ≤ χ₁ 0 * (1 - τCum 0)
      rw [hχ0]; norm_num [τCum]
    · have hIic1 : Finset.Iic (1 : Fin 2) = Finset.univ := by decide
      rw [hIic1, Fin.sum_univ_two, Fin.sum_univ_two, backcomEnergyConsumption_def,
        backcomEnergyConsumption_def, lehHarvestedEnergy_eq_chi1_mul,
        lehHarvestedEnergy_eq_chi1_mul]
      change τCum 0 * 1 * 12 + τCum 1 * 1 * 12 ≤ χ₁ 0 * (1 - τCum 0) + χ₁ 1 * (1 - τCum 1)
      rw [hχ0, hχ1]; norm_num [τCum]
  have h23b_cache :
      IsCacheFeasible 1 1 1 Θ 12 2 1 (1 / 2) (1 / 4) ws wd τ23b η (activeSlotPos q) := by
    rw [isCacheFeasible_iff, totalThroughput_eq_sum_approxRateDest,
      totalUplinkData_eq_sum_approxRateUB, Fin.sum_univ_two, Fin.sum_univ_two]
    change τ23b 0 * 1 * Rd 0 + τ23b 1 * 1 * Rd 1 ≤
      τ23b 0 * 1 * Ru 0 + τ23b 1 * 1 * Ru 1 + (1 / 2) * (1 / 4)
    rw [hτ23b_0, hτ23b_1]; linarith [hRd_lt_Ru 0, hRd_lt_Ru 1]
  have h23b_dem : IsDemandFeasible 1 1 Θ 12 2 1 (1 / 4) ws wd τ23b η (activeSlotPos q) := by
    rw [isDemandFeasible_iff, totalThroughput_eq_sum_approxRateDest, Fin.sum_univ_two]
    change (1 / 4 : ℝ) ≤ τ23b 0 * 1 * Rd 0 + τ23b 1 * 1 * Rd 1
    rw [hτ23b_0, hτ23b_1]; linarith [hRd0_lo, hRd0_lt_Rd1]
  have h23b_slot : IsSlotLEHEnergyFeasible τ23b (activeSlotPos q) 1 12 1 12 1 2 1 ws := by
    rw [isSlotLEHEnergyFeasible_iff]
    refine forall_fin_two ?_ ?_
    · rw [backcomEnergyConsumption_def, lehHarvestedEnergy_eq_chi1_mul]
      change τ23b 0 * 1 * 12 ≤ χ₁ 0 * (1 - τ23b 0)
      rw [hτ23b_0, hχ0]; norm_num
    · rw [backcomEnergyConsumption_def, lehHarvestedEnergy_eq_chi1_mul]
      change τ23b 1 * 1 * 12 ≤ χ₁ 1 * (1 - τ23b 1)
      rw [hτ23b_1, hχ1]; norm_num
  refine ⟨1, 1, 1, 1, 12, 12, 1, 2, 1, 1 / 2, 1 / 4, 2, 1 / 2, ws, wd, qI, qF, q, η, τCum,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hws_wd, hqI_qF, hRd_lt_Ru,
    (isP1Feasible_iff ..).mpr ⟨hCum_cache, hCum_dem, hCum_eng, htraj, hCum_box, hηbox⟩,
    (isP1Feasible_iff ..).mpr
      ⟨h23b_cache, h23b_dem, h23b_slot.isCumulativeLEHEnergyFeasible, htraj, h23b_box, hηbox⟩,
    h23b_slot, fun τSlot hBox hSlot ↦ ?_⟩
  rw [isSlotLEHEnergyFeasible_iff] at hSlot
  rw [isDTSBoxFeasible_iff] at hBox
  have hs0 := hSlot 0; have hs1 := hSlot 1
  rw [backcomEnergyConsumption_def, lehHarvestedEnergy_eq_chi1_mul] at hs0 hs1
  change τSlot 0 * 1 * 12 ≤ χ₁ 0 * (1 - τSlot 0) at hs0
  change τSlot 1 * 1 * 12 ≤ χ₁ 1 * (1 - τSlot 1) at hs1
  rw [hχ0] at hs0; rw [hχ1] at hs1
  have hτ0_le : τSlot 0 ≤ 1 / 2 := by linarith
  have hτ1_le : τSlot 1 ≤ 1 / 3 := by linarith
  rw [totalThroughput_eq_sum_approxRateDest, totalThroughput_eq_sum_approxRateDest,
    Fin.sum_univ_two, Fin.sum_univ_two]
  change τSlot 0 * 1 * Rd 0 + τSlot 1 * 1 * Rd 1 < τCum 0 * 1 * Rd 0 + τCum 1 * 1 * Rd 1
  have h0_nn : 0 ≤ τSlot 0 := (hBox 0).1
  have h1_nn : 0 ≤ τSlot 1 := (hBox 1).1
  have hRd0_pos : 0 < Rd 0 := by linarith [hRd0_lo]
  have hRd1_pos : 0 < Rd 1 := hRd0_pos.trans hRd0_lt_Rd1
  have htp_slot_le : τSlot 0 * 1 * Rd 0 + τSlot 1 * 1 * Rd 1 ≤ 5 / 6 * Rd 1 := by
    nlinarith [hτ0_le, hτ1_le, hRd0_lt_Rd1, hRd0_pos, hRd1_pos, h0_nn, h1_nn]
  have hCum_val : τCum 0 * 1 * Rd 0 + τCum 1 * 1 * Rd 1 = Rd 1 := by norm_num [τCum]
  linarith

end ErrataDTSAndCacheSplit

end Papers.arxiv_2011_07955
