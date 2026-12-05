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

public import Papers.arxiv_2010_13279.RenewalOccupation

import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Kernel.Reachability

/-!
# Almost-Sure Occupation Law of Large Numbers and Delayed-Reset Counterexample

This module formalizes Proposition 1 (`\label{Prop:P_hat_N_n_convto_P_hat_N}`) from Section 2.1 of
Gallo, Iacobelli, Ost, and Takahashi, *Self-Switching Markov Chains: emerging dominance phenomena*
(`arXiv:2010.13279`, SPA 2022) under standard Lean axioms, together with a minimal 3-state
irreducible counterexample establishing the 1-step reset timing discrepancy between the literal
delayed-reset kernel `ssmcDelayedKernel` and the instantaneous-reset kernel `ssmcKernel`.

## Main declarations

* `Papers.arxiv_2010_13279.ssmc_ae_tendsto_empiricalOccupation`: general almost-sure strong law
  `empiricalOccupation A n ω → (occupationMeasure μ (meanSwitchingTime Q x₀ T)).real A` under
  `ssmcLaw μ Q x₀ hT` whenever `envKernel Q θ` hits `T` from `x₀` in finite mean time
  `μ`-almost surely and `meanSwitchingTime Q x₀ T` is `μ`-integrable.
* `Papers.arxiv_2010_13279.ssmc_ae_tendsto_empiricalOccupation_of_continuous`: specialization of
  Proposition 1 to finite state spaces `𝒳` and compact environment spaces `Ξ` under
  `Assumption 1` (`Continuous (meanSwitchingTime Q x₀ T)`) and irreducibility of every
  `envKernel Q θ`.
* `Papers.arxiv_2010_13279.erratum1_ssmcDelayedKernel_not_identDistrib`: concrete 3-state,
  2-environment irreducible continuous-mean example proving that under `ssmcDelayedLaw` the second
  inter-switching time `τ_2` fails to share the distribution or mean of `τ_1`.

## Source correspondence

* Section 2.1 (`\label{Prop:P_hat_N_n_convto_P_hat_N}`, proof lines 1221–1239) in
  `SSCM_Revised_version.tex` (`arXiv:2010.13279`).
-/

public section

namespace Papers.arxiv_2010_13279

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Section 2.1: Almost-Sure Occupation Law of Large Numbers (Proposition 1) -/

section OccupationLLN

private lemma tendsto_div_nat_zero_of_tendsto_sum_div {a : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun k : ℕ ↦ (∑ i ∈ Finset.range k, a i) / k) atTop (𝓝 L)) :
    Tendsto (fun k : ℕ ↦ a k / k) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / k) atTop (𝓝 1) := by
    have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) + (k : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at hinv
    refine hinv.congr' (eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩)
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp [hk0]
  have h2 := (tendsto_add_atTop_iff_nat 1).2 h
  have hdiff : Tendsto (fun k : ℕ ↦
      (((k : ℝ) + 1) / k) * ((∑ i ∈ Finset.range (k + 1), a i) / ((k + 1 : ℕ) : ℝ)) -
        (∑ i ∈ Finset.range k, a i) / k) atTop (𝓝 (1 * L - L)) := (h1.mul h2).sub h
  rw [one_mul, sub_self] at hdiff
  refine hdiff.congr' (eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
  field_simp [hk0, hk1]
  ring

private lemma tendsto_div_sum_self_of_tendsto_sum_div {a b : ℕ → ℝ} {La Lb : ℝ}
    (ha : Tendsto (fun k : ℕ ↦ (∑ i ∈ Finset.range k, a i) / k) atTop (𝓝 La))
    (hb : Tendsto (fun k : ℕ ↦ (∑ i ∈ Finset.range k, b i) / k) atTop (𝓝 Lb))
    (hb0 : Lb ≠ 0) :
    Tendsto (fun k : ℕ ↦ (∑ i ∈ Finset.range k, a i) / (∑ i ∈ Finset.range k, b i))
      atTop (𝓝 (La / Lb)) := by
  refine (ha.div hb hb0).congr' (eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [Pi.div_apply]; field_simp [hk0]

private lemma tendsto_div_sum_succ_of_tendsto_sum_div {a b : ℕ → ℝ} {La Lb : ℝ}
    (ha : Tendsto (fun k : ℕ ↦ (∑ i ∈ Finset.range k, a i) / k) atTop (𝓝 La))
    (hb : Tendsto (fun k : ℕ ↦ (∑ i ∈ Finset.range k, b i) / k) atTop (𝓝 Lb))
    (hb0 : Lb ≠ 0) :
    Tendsto (fun k : ℕ ↦ (∑ i ∈ Finset.range k, a i) / (∑ i ∈ Finset.range (k + 1), b i))
      atTop (𝓝 (La / Lb)) := by
  have hrat : Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((1 : ℝ) + (k : ℝ)⁻¹)⁻¹) atTop (𝓝 (((1 : ℝ) + 0)⁻¹)) :=
      (tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).inv₀
        (by norm_num)
    rw [add_zero, inv_one] at hinv
    refine hinv.congr' (eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩)
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    dsimp only; rw [Nat.cast_add, Nat.cast_one]; field_simp [hk0]
  have hlim : Tendsto (fun k : ℕ ↦ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) *
      (((∑ i ∈ Finset.range k, a i) / k) /
        ((∑ i ∈ Finset.range (k + 1), b i) / ((k + 1 : ℕ) : ℝ))))
      atTop (𝓝 (1 * (La / Lb))) :=
    hrat.mul (ha.div ((tendsto_add_atTop_iff_nat 1).2 hb) hb0)
  rw [one_mul] at hlim
  refine hlim.congr' (eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)
  dsimp only; field_simp [hk0, hk1]

/-- **Proposition 1** (`\label{Prop:P_hat_N_n_convto_P_hat_N}`): for any measurable set `A ⊆ Ξ`,
the empirical occupation measure `empiricalOccupation A n` converges `ssmcLaw`-almost surely as
`n → ∞` to `(occupationMeasure μ (meanSwitchingTime Q x₀ T)).real A` whenever `envKernel Q θ` hits
`T` from `x₀` in finite expected time for `μ`-a.e. `θ` and `meanSwitchingTime Q x₀ T` is
`μ`-integrable. -/
theorem ssmc_ae_tendsto_empiricalOccupation {𝒳 Ξ : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q] (x₀ : 𝒳) {T : Set 𝒳}
    (hT : MeasurableSet T) (hx₀ : x₀ ∉ T)
    (hfin : ∀ᵐ θ ∂μ, (envKernel Q θ).meanSetHittingTime T x₀ ≠ ⊤)
    (hm_int : Integrable (meanSwitchingTime Q x₀ T) μ)
    {A : Set Ξ} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂(ssmcLaw μ Q x₀ hT),
      Tendsto (fun n : ℕ ↦ empiricalOccupation A n ω) atTop
        (𝓝 ((occupationMeasure μ (meanSwitchingTime Q x₀ T)).real A)) := by
  set P := ssmcLaw μ Q x₀ hT
  set m := meanSwitchingTime Q x₀ T
  have hm_nn : (0 : Ξ → ℝ) ≤ᵐ[μ] m := Filter.Eventually.of_forall fun θ ↦ by
    change 0 ≤ meanSwitchingTime Q x₀ T θ
    rw [meanSwitchingTime_apply]
    exact ENNReal.toReal_nonneg
  have hm_ge1 : 1 ≤ ∫ θ, m θ ∂μ :=
    one_le_integral_meanSwitchingTime μ Q x₀ hT hx₀ hm_int hfin
  have hm_pos : 0 < ∫ θ, m θ ∂μ := zero_lt_one.trans_le hm_ge1
  have hm_ne0 : ∫ θ, m θ ∂μ ≠ 0 := hm_pos.ne'
  have hfin_ae : ∀ᵐ θ ∂μ, ∀ᵐ w ∂markovChainLaw (Measure.dirac x₀) (envKernel Q θ),
      hittingAfter (fun n u ↦ u n) T 0 w ≠ ⊤ := by
    filter_upwards [hfin] with θ hθ
    have hprob := ProbabilityTheory.Kernel.hittingAfter_ne_top_of_meanSetHittingTime_ne_top
      (κ := envKernel Q θ) hT hθ
    have hm_set : MeasurableSet {w : ℕ → 𝒳 | hittingAfter (fun n u ↦ u n) T 0 w ≠ ⊤} :=
      ((Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hT).measurable')
        (measurableSet_singleton ⊤).compl
    rw [ae_iff]
    simpa [Set.compl_ofPred] using (prob_compl_eq_zero_iff hm_set).2 hprob
  let f₁ : Ξ × ℝ≥0∞ → ℝ := fun p ↦ p.2.toReal
  let f₂ : Ξ × ℝ≥0∞ → ℝ := fun p ↦ A.indicator (fun _ ↦ (1 : ℝ)) p.1 * p.2.toReal
  let gA : Ξ × ℝ≥0∞ → ℝ≥0∞ := fun p ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 * p.2
  have hf₁ : Measurable f₁ := measurable_snd.ennreal_toReal
  have hf₂ : Measurable f₂ :=
    (((measurable_indicator_const_iff (1 : ℝ)).2 hA).comp measurable_fst).mul
      measurable_snd.ennreal_toReal
  have hgA : Measurable gA :=
    (((measurable_indicator_const_iff (1 : ℝ≥0∞)).2 hA).comp measurable_fst).mul measurable_snd
  let τRV : ℕ → (ℕ → 𝒳 × Ξ) → ℝ := fun k ↦ f₁ ∘ blockPair T k
  let τIndRV : ℕ → (ℕ → 𝒳 × Ξ) → ℝ := fun k ↦ f₂ ∘ blockPair T k
  have hbp_ne_top : ∀ᵐ ω ∂P, (blockPair T 0 ω).2 ≠ ⊤ := by
    filter_upwards [ae_switchingTime_lt_succ_and_ne_top μ Q x₀ hT hx₀ hfin_ae] with ω hω
    rw [blockPair_apply, interSwitchingTime_one]
    have hs1 : switchingTime T 1 ω ≠ ⊤ := (hω 0).2
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hs1
    rw [← switchingTime_one, ← hr]
    exact ENNReal.natCast_ne_top r
  have hl_τ : ∫⁻ ω, (blockPair T 0 ω).2 ∂P = ENNReal.ofReal (∫ θ, m θ ∂μ) := by
    simp_rw [blockPair_apply]
    rw [lintegral_interSwitchingTime_one μ Q x₀ hT hx₀,
      ofReal_integral_eq_lintegral_ofReal hm_int hm_nn]
    refine lintegral_congr_ae (hfin.mono fun θ hθ ↦ ?_)
    dsimp only [m]
    rw [meanSwitchingTime_apply, ENNReal.ofReal_toReal hθ]
  have hτ_int : Integrable (τRV 0) P := by
    refine ⟨(hf₁.comp (measurable_blockPair hT 0)).aestronglyMeasurable, ?_⟩
    have hae : (fun ω ↦ ‖τRV 0 ω‖ₑ) =ᵐ[P] fun ω ↦ (blockPair T 0 ω).2 := by
      filter_upwards [hbp_ne_top] with ω hω
      dsimp only [τRV, Function.comp_def, f₁]
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal hω
    rw [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae hae, hl_τ]
    exact ENNReal.ofReal_lt_top
  have hτ_exp : ∫ ω, τRV 0 ω ∂P = ∫ θ, m θ ∂μ := by
    have hnn : (0 : (ℕ → 𝒳 × Ξ) → ℝ) ≤ᵐ[P] τRV 0 :=
      Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg
    have hofReal : ENNReal.ofReal (∫ ω, τRV 0 ω ∂P) = ENNReal.ofReal (∫ θ, m θ ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hτ_int hnn, ← hl_τ]
      exact lintegral_congr_ae (hbp_ne_top.mono fun ω hω ↦ ENNReal.ofReal_toReal hω)
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn) hm_pos.le).1 hofReal
  have hl_gA : ∫⁻ ω, gA (blockPair T 0 ω) ∂P = ENNReal.ofReal (∫ θ in A, m θ ∂μ) := by
    rw [lintegral_blockPair_zero μ Q x₀ hT hx₀ hgA]
    have hhit_meas : Measurable (fun w : ℕ → 𝒳 ↦
        ENat.toENNReal (hittingAfter (fun n u ↦ u n) T 0 w)) :=
      (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
        (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hT).measurable'
    have hinner : ∀ θ : Ξ, ∫⁻ w, gA (θ, ENat.toENNReal (hittingAfter (fun n u ↦ u n) T 0 w))
          ∂markovChainLaw (Measure.dirac x₀) (envKernel Q θ) =
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) θ * (envKernel Q θ).meanSetHittingTime T x₀ := by
      intro θ
      dsimp only [gA]
      rw [lintegral_const_mul _ hhit_meas, (envKernel Q θ).meanSetHittingTime_def T x₀]
    simp_rw [hinner]
    have hA_int : Integrable (A.indicator m) μ := hm_int.indicator hA
    have hA_nn : (0 : Ξ → ℝ) ≤ᵐ[μ] A.indicator m :=
      hm_nn.mono fun θ hθ ↦ Set.indicator_nonneg (fun _ _ ↦ hθ) θ
    rw [← integral_indicator hA, ofReal_integral_eq_lintegral_ofReal hA_int hA_nn]
    refine lintegral_congr_ae (hfin.mono fun θ hθ ↦ ?_)
    by_cases hθA : θ ∈ A
    · simp [hθA, m, meanSwitchingTime_apply, ENNReal.ofReal_toReal hθ]
    · simp [hθA]
  have hτInd_int : Integrable (τIndRV 0) P := by
    refine ⟨(hf₂.comp (measurable_blockPair hT 0)).aestronglyMeasurable, ?_⟩
    have hae : (fun ω ↦ ‖τIndRV 0 ω‖ₑ) =ᵐ[P] fun ω ↦ gA (blockPair T 0 ω) := by
      filter_upwards [hbp_ne_top] with ω hω
      dsimp only [τIndRV, Function.comp_def, f₂, gA]
      by_cases hωA : (blockPair T 0 ω).1 ∈ A
      · simp only [hωA, Set.indicator_of_mem, one_mul]
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hω]
      · simp only [Set.indicator_of_notMem hωA, zero_mul, eNorm_zero]
    rw [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae hae, hl_gA]
    exact ENNReal.ofReal_lt_top
  have hτInd_exp : ∫ ω, τIndRV 0 ω ∂P = ∫ θ in A, m θ ∂μ := by
    have hnn : (0 : (ℕ → 𝒳 × Ξ) → ℝ) ≤ᵐ[P] τIndRV 0 :=
      Filter.Eventually.of_forall fun ω ↦
        mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) ENNReal.toReal_nonneg
    have hofReal : ENNReal.ofReal (∫ ω, τIndRV 0 ω ∂P) = ENNReal.ofReal (∫ θ in A, m θ ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hτInd_int hnn, ← hl_gA]
      refine lintegral_congr_ae (hbp_ne_top.mono fun ω hω ↦ ?_)
      dsimp only [τIndRV, Function.comp_def, f₂, gA]
      by_cases hωA : (blockPair T 0 ω).1 ∈ A
      · simp only [hωA, Set.indicator_of_mem, one_mul]
        exact ENNReal.ofReal_toReal hω
      · simp only [Set.indicator_of_notMem hωA, zero_mul, ENNReal.ofReal_zero]
    have hIA_nn : 0 ≤ ∫ θ in A, m θ ∂μ := integral_nonneg_of_ae (ae_restrict_of_ae hm_nn)
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn) hIA_nn).1 hofReal
  have hindep_bp := iIndepFun_blockPair_ssmcLaw μ Q x₀ hT hx₀ hfin_ae
  have hident_bp := identDistrib_blockPair_ssmcLaw μ Q x₀ hT hx₀ hfin_ae
  have hSLLN_τ : ∀ᵐ ω ∂P,
      Tendsto (fun k : ℕ ↦ (∑ i ∈ Finset.range k, τRV i ω) / k) atTop (𝓝 (∫ θ, m θ ∂μ)) := by
    rw [← hτ_exp]
    exact ProbabilityTheory.strong_law_ae_real τRV hτ_int
      (fun i j hij ↦ (hindep_bp.indepFun hij).comp hf₁ hf₁) (fun i ↦ (hident_bp i).comp hf₁)
  have hSLLN_ind : ∀ᵐ ω ∂P,
      Tendsto (fun k : ℕ ↦ (∑ i ∈ Finset.range k, τIndRV i ω) / k) atTop
        (𝓝 (∫ θ in A, m θ ∂μ)) := by
    rw [← hτInd_exp]
    exact ProbabilityTheory.strong_law_ae_real τIndRV hτInd_int
      (fun i j hij ↦ (hindep_bp.indepFun hij).comp hf₂ hf₂) (fun i ↦ (hident_bp i).comp hf₂)
  filter_upwards [ae_switchingTime_lt_succ_and_ne_top μ Q x₀ hT hx₀ hfin_ae,
    ae_snd_mem_iff_cycleEnv_mem_of_mem_Icc μ Q x₀ hT hA, hSLLN_τ, hSLLN_ind]
    with ω hω_time hω_mem hω_τ hω_ind
  let s : ℕ → ℕ := fun k ↦ WithTop.untopD 0 (switchingTime T k ω)
  have hs_eq : ∀ k : ℕ, switchingTime T k ω = (s k : WithTop ℕ) := fun k ↦ by
    cases k with
    | zero => simp [s]
    | succ k =>
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (hω_time k).2
      dsimp only [s]; rw [← hr]; rfl
  have hs0 : s 0 = 0 := by simp [s]
  have hs_lt : ∀ k : ℕ, s k < s (k + 1) := fun k ↦ by
    have hlt := (hω_time k).1; rw [hs_eq k, hs_eq (k + 1)] at hlt
    exact WithTop.coe_lt_coe.1 hlt
  have hs_id_le : ∀ k : ℕ, k ≤ s k := (strictMono_nat_of_lt_succ hs_lt).id_le
  have hτ_eq : ∀ k : ℕ, τRV k ω = ((s (k + 1) - s k : ℕ) : ℝ) := fun k ↦ by
    dsimp only [τRV, Function.comp_def, f₁]
    rw [blockPair_apply, interSwitchingTime_def, Nat.add_sub_cancel, hs_eq (k + 1), hs_eq k]
    change (ENat.toENNReal (s (k + 1) : ℕ∞) - ENat.toENNReal (s k : ℕ∞)).toReal = _
    rw [ENat.toENNReal_coe, ENat.toENNReal_coe, ← ENNReal.natCast_sub, ENNReal.toReal_natCast]
  have hsum_τ : ∀ m : ℕ, ∑ k ∈ Finset.range m, τRV k ω = (s m : ℝ) := fun m ↦ by
    induction m with
    | zero => simp [hs0]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, hτ_eq m, ← Nat.cast_add, Nat.add_sub_of_le (hs_lt m).le]
  have hτInd_block : ∀ k : ℕ,
      τIndRV k ω = ∑ j ∈ Finset.Icc (s k + 1) (s (k + 1)),
        A.indicator (fun _ ↦ (1 : ℝ)) (ω j).2 := fun k ↦ by
    have hcon : ∀ j ∈ Finset.Icc (s k + 1) (s (k + 1)),
        A.indicator (fun _ ↦ (1 : ℝ)) (ω j).2 =
          A.indicator (fun _ ↦ (1 : ℝ)) (cycleEnv T k ω) := fun j hj ↦ by
      have hiff := hω_mem k (s k) (s (k + 1)) (hs_eq k) (hs_eq (k + 1)) j hj
      by_cases hc : cycleEnv T k ω ∈ A
      · simp [hc, hiff.2 hc]
      · simp [hc, mt hiff.1 hc]
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      show s (k + 1) + 1 - (s k + 1) = s (k + 1) - s k by omega, ← hτ_eq k]
    dsimp only [τRV, τIndRV, Function.comp_def, f₁, f₂]
    simp only [blockPair_apply]; exact mul_comm _ _
  have hsum_τInd : ∀ m : ℕ,
      ∑ k ∈ Finset.range m, τIndRV k ω =
        ∑ j ∈ Finset.Icc 1 (s m), A.indicator (fun _ ↦ (1 : ℝ)) (ω j).2 := fun m ↦ by
    induction m with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty, hs0, Finset.Icc_eq_empty (by omega),
        Finset.sum_empty]
    | succ m ih =>
      have hdisj : Disjoint (Finset.Icc 1 (s m)) (Finset.Icc (s m + 1) (s (m + 1))) :=
        Finset.disjoint_left.2 fun j hj1 hj2 ↦ by rw [Finset.mem_Icc] at hj1 hj2; omega
      have hunion : Finset.Icc 1 (s (m + 1)) =
          Finset.Icc 1 (s m) ∪ Finset.Icc (s m + 1) (s (m + 1)) := by
        ext j; simp only [Finset.mem_union, Finset.mem_Icc]; have := (hs_lt m).le; omega
      rw [Finset.sum_range_succ, ih, hτInd_block m, hunion, Finset.sum_union hdisj]
  let M : ℕ → ℕ := fun n ↦ Nat.findGreatest (fun k ↦ s k ≤ n) n
  have hMs_le : ∀ n : ℕ, s (M n) ≤ n := fun n ↦
    Nat.findGreatest_spec (P := fun k ↦ s k ≤ n) (Nat.zero_le n)
      (by rw [hs0]; exact Nat.zero_le n)
  have hMn_lt : ∀ n : ℕ, n < s (M n + 1) := fun n ↦ by
    by_contra hle
    have hle' : s (M n + 1) ≤ n := not_lt.1 hle
    exact Nat.lt_irrefl (M n)
      (Nat.lt_of_succ_le (Nat.le_findGreatest ((hs_id_le (M n + 1)).trans hle') hle'))
  have hM_top : Tendsto M atTop atTop :=
    tendsto_atTop_atTop.2 fun K ↦ ⟨s K, fun n hn ↦ Nat.le_findGreatest ((hs_id_le K).trans hn) hn⟩
  rw [occupationMeasure_real_apply hm_int hm_nn hm_pos hA]
  have hL_tend : Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.range (M n), τIndRV k ω) / (∑ k ∈ Finset.range (M n + 1), τRV k ω))
      atTop (𝓝 ((∫ θ in A, m θ ∂μ) / (∫ θ, m θ ∂μ))) :=
    (tendsto_div_sum_succ_of_tendsto_sum_div hω_ind hω_τ hm_ne0).comp hM_top
  have hR_tend : Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.range (M n), τIndRV k ω) / (∑ k ∈ Finset.range (M n), τRV k ω) +
        τRV (M n) ω / (M n : ℝ))
      atTop (𝓝 ((∫ θ in A, m θ ∂μ) / (∫ θ, m θ ∂μ))) := by
    simpa only [add_zero, Function.comp_def] using
      ((tendsto_div_sum_self_of_tendsto_sum_div hω_ind hω_τ hm_ne0).add
        (tendsto_div_nat_zero_of_tendsto_sum_div hω_τ)).comp hM_top
  have hsum_num_nn : ∀ n : ℕ, 0 ≤ ∑ k ∈ Finset.range (M n), τIndRV k ω := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) ENNReal.toReal_nonneg
  have hle_low : ∀ᶠ n in atTop,
      (∑ k ∈ Finset.range (M n), τIndRV k ω) / (∑ k ∈ Finset.range (M n + 1), τRV k ω) ≤
        empiricalOccupation A n ω := by
    refine eventually_atTop.2 ⟨s 1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 ((hs_id_le 1).trans hn)
    have hle_den : (n : ℝ) ≤ ∑ k ∈ Finset.range (M n + 1), τRV k ω := by
      rw [hsum_τ (M n + 1)]; exact_mod_cast (hMn_lt n).le
    have hle_sum : ∑ k ∈ Finset.range (M n), τIndRV k ω ≤
        ∑ j ∈ Finset.Icc 1 n, A.indicator (fun _ ↦ (1 : ℝ)) (ω j).2 := by
      rw [hsum_τInd (M n)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (hMs_le n))
        fun _ _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    calc (∑ k ∈ Finset.range (M n), τIndRV k ω) / (∑ k ∈ Finset.range (M n + 1), τRV k ω)
        ≤ (∑ k ∈ Finset.range (M n), τIndRV k ω) / (n : ℝ) :=
          div_le_div_of_nonneg_left (hsum_num_nn n) hn_pos hle_den
      _ ≤ (∑ j ∈ Finset.Icc 1 n, A.indicator (fun _ ↦ (1 : ℝ)) (ω j).2) / (n : ℝ) :=
          div_le_div_of_nonneg_right hle_sum hn_pos.le
      _ = empiricalOccupation A n ω := by rw [empiricalOccupation_apply, div_eq_inv_mul]
  have hle_high : ∀ᶠ n in atTop,
      empiricalOccupation A n ω ≤
        (∑ k ∈ Finset.range (M n), τIndRV k ω) / (∑ k ∈ Finset.range (M n), τRV k ω) +
          τRV (M n) ω / (M n : ℝ) := by
    refine eventually_atTop.2 ⟨s 1, fun n hn ↦ ?_⟩
    have hM1 : 1 ≤ M n := Nat.le_findGreatest ((hs_id_le 1).trans hn) hn
    have hM_pos : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.2 hM1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 ((hs_id_le 1).trans hn)
    have hMs_pos : (0 : ℝ) < ∑ k ∈ Finset.range (M n), τRV k ω := by
      rw [hsum_τ (M n)]; exact Nat.cast_pos.2 (hM1.trans (hs_id_le (M n)))
    have hMs_le_n : ∑ k ∈ Finset.range (M n), τRV k ω ≤ (n : ℝ) := by
      rw [hsum_τ (M n)]; exact_mod_cast hMs_le n
    have hM_le_n : (M n : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (hs_id_le (M n)).trans (hMs_le n)
    have hdisj : Disjoint (Finset.Icc 1 (s (M n))) (Finset.Icc (s (M n) + 1) n) :=
      Finset.disjoint_left.2 fun j hj1 hj2 ↦ by rw [Finset.mem_Icc] at hj1 hj2; omega
    have hunion : Finset.Icc 1 n =
        Finset.Icc 1 (s (M n)) ∪ Finset.Icc (s (M n) + 1) n := by
      ext j; simp only [Finset.mem_union, Finset.mem_Icc]; have := hMs_le n; omega
    have hrem : ∑ j ∈ Finset.Icc (s (M n) + 1) n,
        A.indicator (fun _ ↦ (1 : ℝ)) (ω j).2 ≤ τRV (M n) ω := by
      calc ∑ j ∈ Finset.Icc (s (M n) + 1) n, A.indicator (fun _ ↦ (1 : ℝ)) (ω j).2
          ≤ ∑ _ ∈ Finset.Icc (s (M n) + 1) n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            by_cases hjA : (ω j).2 ∈ A <;> simp [hjA]
        _ = ((n - s (M n) : ℕ) : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; congr 1; omega
        _ ≤ ((s (M n + 1) - s (M n) : ℕ) : ℝ) := by
            exact_mod_cast Nat.sub_le_sub_right (hMn_lt n).le (s (M n))
        _ = τRV (M n) ω := (hτ_eq (M n)).symm
    calc empiricalOccupation A n ω
        = (∑ j ∈ Finset.Icc 1 n, A.indicator (fun _ ↦ (1 : ℝ)) (ω j).2) / (n : ℝ) := by
          rw [empiricalOccupation_apply, div_eq_inv_mul]
      _ = ((∑ k ∈ Finset.range (M n), τIndRV k ω) + ∑ j ∈ Finset.Icc (s (M n) + 1) n,
            A.indicator (fun _ ↦ (1 : ℝ)) (ω j).2) / (n : ℝ) := by
          rw [hunion, Finset.sum_union hdisj, hsum_τInd (M n)]
      _ ≤ ((∑ k ∈ Finset.range (M n), τIndRV k ω) + τRV (M n) ω) / (n : ℝ) :=
          div_le_div_of_nonneg_right (add_le_add_right hrem _) hn_pos.le
      _ = (∑ k ∈ Finset.range (M n), τIndRV k ω) / (n : ℝ) + τRV (M n) ω / (n : ℝ) :=
          add_div _ _ _
      _ ≤ (∑ k ∈ Finset.range (M n), τIndRV k ω) / (∑ k ∈ Finset.range (M n), τRV k ω) +
            τRV (M n) ω / (M n : ℝ) :=
          add_le_add (div_le_div_of_nonneg_left (hsum_num_nn n) hMs_pos hMs_le_n)
            (div_le_div_of_nonneg_left ENNReal.toReal_nonneg hM_pos hM_le_n)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_tend hR_tend hle_low hle_high

/-- Standing-assumption specialization of Proposition 1 (`\label{Prop:P_hat_N_n_convto_P_hat_N}`):
when `𝒳` is finite, `Ξ` is compact, each `envKernel Q θ` is irreducible, and `Assumption 1`
(`Continuous (meanSwitchingTime Q x₀ T)`) holds, the empirical occupation measure converges
`ssmcLaw`-almost surely to `(occupationMeasure μ (meanSwitchingTime Q x₀ T)).real A`. -/
theorem ssmc_ae_tendsto_empiricalOccupation_of_continuous {𝒳 Ξ : Type*} [Finite 𝒳]
    [MeasurableSpace 𝒳] [MeasurableSpace Ξ] [TopologicalSpace Ξ] [CompactSpace Ξ]
    [OpensMeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q] (x₀ : 𝒳) {T : Set 𝒳}
    (hT_ne : T.Nonempty) (hT : MeasurableSet T) (hx₀ : x₀ ∉ T)
    (hirr : ∀ θ : Ξ, ProbabilityTheory.Kernel.IsIrreducible Measure.count (envKernel Q θ))
    (hcont : Continuous (meanSwitchingTime Q x₀ T))
    {A : Set Ξ} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂(ssmcLaw μ Q x₀ hT),
      Tendsto (fun n : ℕ ↦ empiricalOccupation A n ω) atTop
        (𝓝 ((occupationMeasure μ (meanSwitchingTime Q x₀ T)).real A)) :=
  ssmc_ae_tendsto_empiricalOccupation μ Q x₀ hT hx₀
    (Filter.Eventually.of_forall fun θ ↦ by
      have := hirr θ; exact meanSetHittingTime_envKernel_ne_top_of_finite Q x₀ hT_ne hT θ)
    (integrable_meanSwitchingTime_of_continuous μ Q x₀ T hcont) hA

end OccupationLLN

/-! ### Erratum 1: 1-Step Reset Timing Counterexample for `ssmcDelayedKernel` -/

section DelayedKernelCounterexample

private def step3 (p : Fin 3 × Bool) : Fin 3 :=
  if p.2 then p.1 + 1 else p.1 - 1

private lemma ae_pair_notMem_ssmcDelayedLaw {𝒳 Ξ : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ] (Q : Kernel (𝒳 × Ξ) 𝒳)
    [IsMarkovKernel Q] (x₀ : 𝒳) {T : Set 𝒳} (hT : MeasurableSet T)
    {S_bad : Set ((𝒳 × Ξ) × (𝒳 × Ξ))} (hS_bad : MeasurableSet S_bad)
    (hker0 : ∀ p : 𝒳 × Ξ, ssmcDelayedKernel μ Q x₀ hT p (Prod.mk p ⁻¹' S_bad) = 0) (n : ℕ) :
    ∀ᵐ ω ∂(ssmcDelayedLaw μ Q x₀ hT), (ω n, ω (n + 1)) ∉ S_bad := by
  let pair : (ℕ → 𝒳 × Ξ) → (𝒳 × Ξ) × (𝒳 × Ξ) := fun ω ↦ (ω n, ω (n + 1))
  let P_n : Measure (𝒳 × Ξ) :=
    (markovChainLaw ((Measure.dirac x₀).prod μ) (ssmcDelayedKernel μ Q x₀ hT)).map
      (fun ω ↦ ω n)
  have hPn_fin : IsFiniteMeasure P_n := by dsimp only [P_n]; infer_instance
  have hzero : ssmcDelayedLaw μ Q x₀ hT (pair ⁻¹' S_bad) = 0 := by
    rw [ssmcDelayedLaw_def, ← Measure.map_apply
      ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))) hS_bad,
      markovChainLaw_map_pair_succ]
    change (P_n.compProd (ssmcDelayedKernel μ Q x₀ hT)) S_bad = 0
    rw [Measure.compProd_apply hS_bad]; simp [hker0]
  rw [ae_iff]; convert hzero using 2; ext ω; simp [pair]

/-- **Erratum 1 Counterexample**: under the literal delayed-reset kernel `ssmcDelayedKernel`
from Section 2.1, even on a finite irreducible family with continuous mean switching time
`meanSwitchingTime Q 0 {2}`, the second inter-switching duration `τ_2 = interSwitchingTime {2} 2`
need not have the same law or expectation as `τ_1 = interSwitchingTime {2} 1`. Concretely, on
`Fin 3 × Bool` with deterministic 3-cycles `0 → 1 → 2 → 0` (`true`) and `0 → 2 → 1 → 0` (`false`),
`x₀ = 0`, `T = {2}`, and `μ = Ber(true, false, 1/2)`, we have `ℙ(τ_1 = 1) = 1/2` and
`𝔼[τ_1] = 3/2`, whereas `τ_2 ≥ 2` almost surely so `ℙ(τ_2 = 1) = 0` and `𝔼[τ_2] ≥ 2`. -/
theorem erratum1_ssmcDelayedKernel_not_identDistrib :
    ∃ (Q : Kernel (Fin 3 × Bool) (Fin 3)) (_ : IsMarkovKernel Q)
      (μ : Measure Bool) (_ : IsProbabilityMeasure μ),
      (∀ θ : Bool, ProbabilityTheory.Kernel.IsIrreducible Measure.count (envKernel Q θ)) ∧
      Continuous (meanSwitchingTime Q 0 ({2} : Set (Fin 3))) ∧
      ¬ IdentDistrib (interSwitchingTime ({2} : Set (Fin 3)) 2)
        (interSwitchingTime ({2} : Set (Fin 3)) 1)
        (ssmcDelayedLaw μ Q 0 (T := ({2} : Set (Fin 3))) MeasurableSet.of_discrete)
        (ssmcDelayedLaw μ Q 0 (T := ({2} : Set (Fin 3))) MeasurableSet.of_discrete) ∧
      ∫⁻ ω, interSwitchingTime ({2} : Set (Fin 3)) 2 ω
          ∂(ssmcDelayedLaw μ Q 0 (T := ({2} : Set (Fin 3))) MeasurableSet.of_discrete) ≠
        ∫⁻ ω, interSwitchingTime ({2} : Set (Fin 3)) 1 ω
          ∂(ssmcDelayedLaw μ Q 0 (T := ({2} : Set (Fin 3))) MeasurableSet.of_discrete) := by
  let Q : Kernel (Fin 3 × Bool) (Fin 3) :=
    Kernel.deterministic step3 (measurable_of_countable step3)
  let μ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
  let hT : MeasurableSet ({2} : Set (Fin 3)) := MeasurableSet.of_discrete
  let P_del := ssmcDelayedLaw μ Q 0 hT
  have hreset : ∀ᵐ ω ∂P_del, ∀ n : ℕ, (ω n).1 = 2 → (ω (n + 1)).1 = 0 := by
    rw [ae_all_iff]
    intro n
    let S_reset : Set ((Fin 3 × Bool) × (Fin 3 × Bool)) := {q | q.1.1 = 2 ∧ q.2.1 ≠ 0}
    have hae := ae_pair_notMem_ssmcDelayedLaw μ Q 0 hT (S_bad := S_reset)
      MeasurableSet.of_discrete (fun ⟨x, θ⟩ ↦ by
        by_cases hx : x = 2
        · subst hx
          rw [ssmcDelayedKernel_apply_of_mem μ Q 0 hT (Set.mem_singleton 2) θ,
            show Prod.mk ((2 : Fin 3), θ) ⁻¹' S_reset =
              ({0}ᶜ : Set (Fin 3)) ×ˢ (Set.univ : Set Bool) by ext ⟨y, b⟩; simp [S_reset],
            Measure.prod_prod]
          simp
        · rw [show Prod.mk (x, θ) ⁻¹' S_reset = ∅ by ext ⟨y, b⟩; simp [S_reset, hx],
            measure_empty]) n
    filter_upwards [hae] with ω hω hx2; exact by_contradiction fun hx0 ↦ hω ⟨hx2, hx0⟩
  have hdet : ∀ n : ℕ, ∀ᵐ ω ∂P_del,
      (ω n).1 ≠ 2 → ω (n + 1) = (step3 (ω n), (ω n).2) := fun n ↦ by
    let S_det : Set ((Fin 3 × Bool) × (Fin 3 × Bool)) :=
      {q | q.1.1 ≠ 2 ∧ q.2 ≠ (step3 q.1, q.1.2)}
    have hae := ae_pair_notMem_ssmcDelayedLaw μ Q 0 hT (S_bad := S_det)
      MeasurableSet.of_discrete (fun ⟨x, θ⟩ ↦ by
        by_cases hx : x = 2
        · subst hx
          rw [show Prod.mk ((2 : Fin 3), θ) ⁻¹' S_det = ∅ by ext ⟨y, b⟩; simp [S_det],
            measure_empty]
        · have hxT : x ∉ ({2} : Set (Fin 3)) := by simpa using hx
          rw [ssmcDelayedKernel_apply_of_notMem μ Q 0 hT hxT θ]
          change ((Measure.dirac (step3 (x, θ))).prod (Measure.dirac θ))
              (Prod.mk (x, θ) ⁻¹' S_det) = 0
          rw [Measure.dirac_prod_dirac, Measure.dirac_apply' _ MeasurableSet.of_discrete]
          simp [S_det]) n
    filter_upwards [hae] with ω hω hx2; exact by_contradiction fun hne ↦ hω ⟨hx2, hne⟩
  have hm0 : P_del.map (fun ω ↦ ω 0) = (Measure.dirac (0 : Fin 3)).prod μ := by
    simp [P_del, ssmcDelayedLaw_def]
  have h0_zero : ∀ᵐ ω ∂P_del, (ω 0).1 = 0 := by
    have hpre : {ω : ℕ → Fin 3 × Bool | ¬(ω 0).1 = 0} =
        (fun ω ↦ ω 0) ⁻¹' (({0}ᶜ : Set (Fin 3)) ×ˢ (Set.univ : Set Bool)) := by ext ω; simp
    rw [ae_iff, hpre, ← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete,
      hm0, Measure.prod_prod]
    simp
  have h_ae_tau : ∀ᵐ ω ∂P_del,
      interSwitchingTime ({2} : Set (Fin 3)) 1 ω =
        (if (ω 0).2 then (2 : ℝ≥0∞) else 1) ∧
      (2 : ℝ≥0∞) ≤ interSwitchingTime ({2} : Set (Fin 3)) 2 ω := by
    filter_upwards [h0_zero, hdet 0, hdet 1, hreset] with ω h0 hd0 hd1 hres
    have h0_ne : (ω 0).1 ≠ 2 := by rw [h0]; decide
    have hω1 : ω 1 = (step3 (0, (ω 0).2), (ω 0).2) := by
      have := hd0 h0_ne; rwa [show ω 0 = (0, (ω 0).2) from Prod.ext h0 rfl] at this
    have hhit_mem : ∀ {m k : ℕ},
        hittingAfter (fun n (v : ℕ → Fin 3 × Bool) ↦ (v n).1) ({2} : Set (Fin 3)) m ω =
          (k : WithTop ℕ) → (ω k).1 = 2 := fun {_ k} hk ↦ by
      have hmem := hittingAfter_mem_set_of_ne_top
        (u := fun n (v : ℕ → Fin 3 × Bool) ↦ (v n).1) (s := {2}) (ω := ω)
        (by rw [hk]; exact WithTop.coe_ne_top)
      rw [hk] at hmem
      have huntop : (k : WithTop ℕ).untopA = k := rfl
      rw [huntop] at hmem
      simpa using hmem
    have hS1_mem_2 : ∀ {s₁ : ℕ},
        switchingTime ({2} : Set (Fin 3)) 1 ω = (s₁ : WithTop ℕ) →
        (2 : ℝ≥0∞) ≤ interSwitchingTime ({2} : Set (Fin 3)) 2 ω := fun {s₁} hs₁ ↦ by
      have hs1_reset : (ω (s₁ + 1)).1 = 0 :=
        hres s₁ (hhit_mem (by simpa [switchingTime_one] using hs₁))
      rw [interSwitchingTime_def, show (2 - 1 : ℕ) = 1 by rfl, hs₁,
        switchingTime_succ_of_coe ({2} : Set (Fin 3)) 1 s₁ hs₁]
      cases hS2 : hittingAfter (fun n v ↦ (v n).1) ({2} : Set (Fin 3)) (s₁ + 1) ω
          using WithTop.recTopCoe with
      | top =>
        change ENat.toENNReal (⊤ : ℕ∞) - ENat.toENNReal (s₁ : ℕ∞) ≥ 2
        rw [ENat.toENNReal_top, ENat.toENNReal_coe, ENNReal.top_sub (ENNReal.natCast_ne_top s₁)]
        exact le_top
      | coe s₂ =>
        obtain ⟨j, ⟨hj1, _⟩, _⟩ := (hittingAfter_le_iff
          (u := fun n (v : ℕ → Fin 3 × Bool) ↦ (v n).1) (s := {2})
          (n := s₁ + 1) (i := s₂) (ω := ω)).1 hS2.le
        have hs2_ne : s₂ ≠ s₁ + 1 := fun heq ↦
          absurd (hs1_reset ▸ hhit_mem (heq ▸ hS2)) (by decide)
        change (2 : ℝ≥0∞) ≤ ENat.toENNReal (s₂ : ℕ∞) - ENat.toENNReal (s₁ : ℕ∞)
        rw [ENat.toENNReal_coe, ENat.toENNReal_coe, ← ENNReal.natCast_sub]
        exact_mod_cast (by omega : 2 ≤ s₂ - s₁)
    cases hb : (ω 0).2
    · have hω1_eq : ω 1 = (2, false) := by rw [hω1, hb]; decide
      have hS1 : switchingTime ({2} : Set (Fin 3)) 1 ω = (1 : WithTop ℕ) := by
        rw [switchingTime_one]
        exact le_antisymm (hittingAfter_le_of_mem le_rfl (by simp [hω1_eq])) (le_hittingAfter ω)
      have hτ1 : interSwitchingTime ({2} : Set (Fin 3)) 1 ω = 1 := by
        rw [interSwitchingTime_one, ← switchingTime_one, hS1]
        change ENat.toENNReal (1 : ℕ∞) = 1; rw [ENat.toENNReal_one]
      exact ⟨by simp [hτ1], hS1_mem_2 hS1⟩
    · have hω1_eq : ω 1 = (1, true) := by rw [hω1, hb]; decide
      have h1_ne : (ω 1).1 ≠ 2 := by simp [hω1_eq]
      have hω2_eq : ω 2 = (2, true) := by rw [hd1 h1_ne, hω1_eq]; decide
      have hS1_le : switchingTime ({2} : Set (Fin 3)) 1 ω ≤ (2 : WithTop ℕ) := by
        rw [switchingTime_one]
        exact hittingAfter_le_of_mem (i := 2) (by omega) (by simp [hω2_eq])
      have hS1_ge : (2 : WithTop ℕ) ≤ switchingTime ({2} : Set (Fin 3)) 1 ω := by
        by_contra! hlt
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hlt.ne_top
        have hr2 : r < 2 := WithTop.coe_lt_coe.1 (by rwa [hr])
        obtain ⟨j, ⟨hj1, hjr⟩, hjT⟩ := (hittingAfter_le_iff
          (u := fun n (v : ℕ → Fin 3 × Bool) ↦ (v n).1) (s := {2})
          (n := 1) (i := r) (ω := ω)).1 (by rw [← switchingTime_one, ← hr])
        have hj_eq : j = 1 := by omega
        subst hj_eq; exact h1_ne (by simpa using hjT)
      have hS1 := le_antisymm hS1_le hS1_ge
      have hτ1 : interSwitchingTime ({2} : Set (Fin 3)) 1 ω = 2 := by
        rw [interSwitchingTime_one, ← switchingTime_one, hS1]
        change ENat.toENNReal ((2 : ℕ) : ℕ∞) = 2; rw [ENat.toENNReal_coe]; rfl
      exact ⟨by simp [hτ1], hS1_mem_2 hS1⟩
  have hmeas0 : Measurable (fun ω : ℕ → Fin 3 × Bool ↦ (ω 0).2) :=
    measurable_snd.comp (measurable_pi_apply 0)
  have hm_snd : P_del.map (fun ω ↦ (ω 0).2) = μ := by
    rw [show (fun ω : ℕ → Fin 3 × Bool ↦ (ω 0).2) = Prod.snd ∘ (fun ω ↦ ω 0) from rfl,
      ← Measure.map_map measurable_snd (measurable_pi_apply 0), hm0]
    exact Measure.snd_prod
  have hprob_b : ∀ b : Bool, P_del {ω | (ω 0).2 = b} = 1 / 2 := fun b ↦ by
    rw [show {ω : ℕ → Fin 3 × Bool | (ω 0).2 = b} = (fun ω ↦ (ω 0).2) ⁻¹' {b} from rfl,
      ← Measure.map_apply hmeas0 MeasurableSet.of_discrete, hm_snd]
    dsimp only [μ]
    cases b
    · rw [bernoulliMeasure_apply_of_notMem_of_mem _ MeasurableSet.of_discrete
        (by decide) (Set.mem_singleton false),
        show (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by norm_num]
      congr 1; ext; simp [unitInterval.symm]; norm_num
    · rw [bernoulliMeasure_apply_of_mem_of_notMem _ MeasurableSet.of_discrete
        (Set.mem_singleton true) (by decide),
        show (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by norm_num]
      congr 1
  refine ⟨Q, inferInstance, μ, inferInstance, ?_, continuous_of_discreteTopology, ?_, ?_⟩
  · intro θ
    have henv : envKernel Q θ = Kernel.deterministic (fun x ↦ step3 (x, θ))
        (measurable_of_countable (fun x ↦ step3 (x, θ))) := by
      ext x s hs; rw [envKernel_apply, Kernel.deterministic_apply, Kernel.deterministic_apply]
    rw [henv, ProbabilityTheory.Kernel.isIrreducible_count_iff_forall_reaches]
    intro x y
    rw [ProbabilityTheory.Kernel.reaches_deterministic
      (measurable_of_countable (fun x ↦ step3 (x, θ)))]
    cases θ <;> fin_cases x <;> fin_cases y <;>
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
  · intro hId
    have hset : P_del (interSwitchingTime ({2} : Set (Fin 3)) 2 ⁻¹' ({1} : Set ℝ≥0∞)) =
        P_del (interSwitchingTime ({2} : Set (Fin 3)) 1 ⁻¹' ({1} : Set ℝ≥0∞)) := by
      rw [← Measure.map_apply (measurable_interSwitchingTime hT 2) (measurableSet_singleton 1),
        ← Measure.map_apply (measurable_interSwitchingTime hT 1) (measurableSet_singleton 1),
        hId.map_eq]
    have h2_zero : P_del (interSwitchingTime ({2} : Set (Fin 3)) 2 ⁻¹' ({1} : Set ℝ≥0∞)) = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 h_ae_tau)
      intro hpair
      exact absurd ((hω : interSwitchingTime ({2} : Set (Fin 3)) 2 ω = 1) ▸ hpair.2 :
        (2 : ℝ≥0∞) ≤ 1) (by norm_num)
    have h1_eq : P_del (interSwitchingTime ({2} : Set (Fin 3)) 1 ⁻¹' ({1} : Set ℝ≥0∞)) =
        P_del {ω | (ω 0).2 = false} := by
      refine measure_congr (h_ae_tau.mono fun ω hω ↦ ?_)
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, hω.1]
      cases (ω 0).2 <;> simp
    rw [h2_zero, h1_eq, hprob_b false, one_div] at hset
    exact (ENNReal.inv_ne_zero.2 (by norm_num)) hset.symm
  · have hl2 : (2 : ℝ≥0∞) ≤ ∫⁻ ω, interSwitchingTime ({2} : Set (Fin 3)) 2 ω ∂P_del := by
      simpa using lintegral_mono_ae (h_ae_tau.mono fun ω hω ↦ hω.2)
    have hl1 : ∫⁻ ω, interSwitchingTime ({2} : Set (Fin 3)) 1 ω ∂P_del = 3 / 2 := by
      have hae1 : interSwitchingTime ({2} : Set (Fin 3)) 1 =ᵐ[P_del] fun ω ↦ (1 : ℝ≥0∞) +
          ((fun ω' : ℕ → Fin 3 × Bool ↦ (ω' 0).2) ⁻¹' ({true} : Set Bool)).indicator 1 ω := by
        filter_upwards [h_ae_tau] with ω hω
        rw [hω.1]; cases hb : (ω 0).2 <;> simp [hb, one_add_one_eq_two]
      rw [lintegral_congr_ae hae1, lintegral_add_left measurable_const, lintegral_const,
        measure_univ, mul_one, lintegral_indicator_one (hmeas0 (measurableSet_singleton true))]
      change (1 : ℝ≥0∞) + P_del {ω : ℕ → Fin 3 × Bool | (ω 0).2 = true} = 3 / 2
      rw [hprob_b true]
      have hhalf_ne : (1 / 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)
      refine (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hhalf_ne⟩)
        (ENNReal.div_ne_top (by norm_num) (by norm_num))).1 ?_
      rw [ENNReal.toReal_add ENNReal.one_ne_top hhalf_ne, ENNReal.toReal_one,
        ENNReal.toReal_div, ENNReal.toReal_div]
      norm_num
    intro heq
    rw [heq, hl1] at hl2
    have h4le3 : (2 : ℝ≥0∞) * 2 ≤ 3 :=
      (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).1 hl2
    norm_num at h4le3

end DelayedKernelCounterexample

end Papers.arxiv_2010_13279
