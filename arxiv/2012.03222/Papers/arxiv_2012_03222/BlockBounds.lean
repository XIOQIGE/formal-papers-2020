module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Karagodin, Mikhail Lifshits, "On the
   distribution of the last exit time over a slowly growing linear boundary for a Gaussian
   process", arXiv:2012.03222 (v1), https://arxiv.org/abs/2012.03222. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ExtremeValue.PickandsConstant
public import PaperLib.Probability.ExtremeValue.PickandsPiterbarg
public import PaperLib.Probability.ExtremeValue.PickandsSubexp
public import PaperLib.Probability.ExtremeValue.StationaryGaussian
public import PaperLib.Probability.Gaussian.Slepian
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Topology.Metrizable.Basic
public import Papers.arxiv_2012_03222.Defs
public import Papers.arxiv_2012_03222.LaplaceSum

import PaperLib.Probability.ExtremeValue.PickandsGridWindow
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.IntermediateValue

/-! # Pickands Prefactor, Paper Tools, Last-Exit Finiteness, and Negligible Block Bounds

This module provides the probability-theoretic building blocks for Section 2.1 of Karagodin and
Lifshits (arXiv:2012.03222):

- `pickandsPrefactor` $c = Q^{1/\alpha} \mathcal{H}_\alpha / \sqrt{2\pi}$ and its basic API.
- Paper-level formulations of the Pickands–Piterbarg extreme-value lemma
  (`pickands_piterbarg_lemma`, `pickands_piterbarg_lemma_subexp`) and Slepian's comparison
  inequality (`slepian_vector_lemma`, `slepian_vector_nonneg_lemma`, `slepian_process_lemma`),
  delegating to canonical `PaperLib` theorems.
- `eventually_pickands_uniform_bound`: reusable uniform Pickands–Piterbarg ratio bound over all
  shifted intervals $[a, a + L(\varepsilon)]$ and all thresholds $x \ge x_{\min}(\varepsilon)$.
- Almost-sure boundedness of $\{t : Y(t) \ge \varepsilon t\}$, almost-sure attainment of
  `lastExitTime Y ε`, null-measurability, `P.real` identities, and the event-sandwich bounds.
- Asymptotic negligibility of the three error terms in Section 2.1:
  `tendsto_eventE1_sub_eventE2`, `tendsto_eventE3_zero`, and `tendsto_eventE4_zero`.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2012_03222

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal

public section

/-! ## Pickands Prefactor -/

/-- The Pickands prefactor $c = Q^{1/\alpha} \mathcal{H}_\alpha / \sqrt{2\pi}$. -/
@[expose] noncomputable def pickandsPrefactor (Q α : ℝ) : ℝ :=
  Q ^ (1 / α) * pickandsConst α / Real.sqrt (2 * Real.pi)

/-- Unapplied definitional equation for `pickandsPrefactor`. -/
theorem pickandsPrefactor_def :
    pickandsPrefactor =
      fun Q α ↦ Q ^ (1 / α) * pickandsConst α / Real.sqrt (2 * Real.pi) := rfl

/-- Applied formula for `pickandsPrefactor`. -/
@[simp, grind =]
theorem pickandsPrefactor_apply (Q α : ℝ) :
    pickandsPrefactor Q α = Q ^ (1 / α) * pickandsConst α / Real.sqrt (2 * Real.pi) := rfl

/-- Positivity of `pickandsPrefactor Q α` for `0 < Q` and `0 < α ≤ 2`. -/
theorem pickandsPrefactor_pos {Q α : ℝ} (hQ : 0 < Q) (hα0 : 0 < α) (hα2 : α ≤ 2) :
    0 < pickandsPrefactor Q α := by
  rw [pickandsPrefactor_apply]
  have hH : 0 < pickandsConst α := zero_lt_pickandsConst hα0 hα2
  have hQpow : 0 < Q ^ (1 / α) := Real.rpow_pos_of_pos hQ (1 / α)
  positivity

/-- Unit-scale evaluation `pickandsPrefactor 1 α = pickandsConst α / √(2π)`. -/
theorem pickandsPrefactor_one (α : ℝ) :
    pickandsPrefactor 1 α = pickandsConst α / Real.sqrt (2 * Real.pi) := by
  simp [pickandsPrefactor_apply]

/-- Factorization of `pickandsPiterbargRHS` in terms of `pickandsPrefactor`. -/
theorem pickandsPiterbargRHS_eq_pickandsPrefactor (v Q α t x : ℝ) :
    pickandsPiterbargRHS v Q α t x =
      pickandsPrefactor Q α * t * (x / v) ^ (2 / α - 1) * Real.exp (-(x ^ 2) / (2 * v ^ 2)) := by
  rw [pickandsPiterbargRHS_apply, pickandsPrefactor_apply]

/-! ## Paper Tool Lemmas: Pickands–Piterbarg and Slepian -/

/-- Repaired variable-interval Pickands–Piterbarg asymptotic under `HasLocalCovExpansion` and
Berman's logarithmic correlation decay condition `HasLogCovDecay`. -/
theorem pickands_piterbarg_lemma
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    {v Q α : ℝ} {l : Filter ι} {t x : ι → ℝ}
    (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    (hv : 0 < v) (hQ : 0 < Q) (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hloc : HasLocalCovExpansion ρ v Q α) (hdec : HasLogCovDecay ρ)
    (hpos : ∀ᶠ i in l, 0 < t i ∧ 0 < x i)
    (h_scale : Tendsto (fun i ↦ t i * (x i) ^ (2 / α)) l atTop)
    (h_rhs : Tendsto (fun i ↦ pickandsPiterbargRHS v Q α (t i) (x i)) l (𝓝 0)) :
    Tendsto
      (fun i ↦ P.real {ω | x i ≤ sSup ((Y · ω) '' Set.Icc 0 (t i))} /
        pickandsPiterbargRHS v Q α (t i) (x i))
      l (𝓝 1) :=
  pickands_piterbarg_tendsto hY hv hQ hα0 hα2 (hloc.cov_zero hα0) hloc hdec hpos h_scale h_rhs

/-- Sub-exponential Pickands–Piterbarg lemma under `HasLocalCovExpansion` and the weaker
correlation condition `limsup ρ atTop < v ^ 2`. -/
theorem pickands_piterbarg_lemma_subexp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    {v Q α γ : ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    (hv : 0 < v) (hQ : 0 < Q) (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hloc : HasLocalCovExpansion ρ v Q α)
    (hlim : limsup ρ atTop < v ^ 2)
    (hγ_lt : γ < (1 - max (limsup ρ atTop / v ^ 2) 0) /
        (2 * (1 + max (limsup ρ atTop / v ^ 2) 0))) :
    ∀ ε > 0, ∃ M > 0, ∃ x₀ > 0, ∀ (t x : ℝ),
      0 < t → x₀ ≤ x → M ≤ t * x ^ (2 / α) → t ≤ Real.exp (γ * (x / v) ^ 2) →
      |P.real {ω | x ≤ sSup ((Y · ω) '' Set.Icc 0 t)} /
          pickandsPiterbargRHS v Q α t x - 1| < ε :=
  pickands_piterbarg_subexp hY hv hQ hα0 hα2 (hloc.cov_zero hα0) hloc hlim hγ_lt

/-- Slepian's comparison inequality for maxima of centered Gaussian vectors. -/
theorem slepian_vector_lemma
    {I Ω₁ Ω₂ : Type*} [Fintype I] [Nonempty I]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P : Measure Ω₁} {Q : Measure Ω₂} {U : I → Ω₁ → ℝ} {V : I → Ω₂ → ℝ}
    (hU : IsGaussianProcess U P) (hV : IsGaussianProcess V Q)
    (hU_mean : ∀ i : I, ∫ ω, U i ω ∂P = 0) (hV_mean : ∀ i : I, ∫ ω, V i ω ∂Q = 0)
    (hvar : ∀ i : I, cov[U i, U i; P] = cov[V i, V i; Q])
    (hcov : ∀ i j : I, cov[U i, U j; P] ≤ cov[V i, V j; Q])
    (r : ℝ) :
    Q.real {ω | r ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ V i ω)} ≤
      P.real {ω | r ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ U i ω)} :=
  slepian_measure_sup'_ge hU hV hU_mean hV_mean hvar hcov r

/-- Vector-threshold form of Slepian's comparison inequality for arbitrary real thresholds
`r : I → ℝ`. -/
theorem slepian_vector_nonneg_lemma
    {I Ω₁ Ω₂ : Type*} [Finite I]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P : Measure Ω₁} {Q : Measure Ω₂} {U : I → Ω₁ → ℝ} {V : I → Ω₂ → ℝ}
    (hU : IsGaussianProcess U P) (hV : IsGaussianProcess V Q)
    (hU_mean : ∀ i : I, ∫ ω, U i ω ∂P = 0) (hV_mean : ∀ i : I, ∫ ω, V i ω ∂Q = 0)
    (hvar : ∀ i : I, cov[U i, U i; P] = cov[V i, V i; Q])
    (hcov : ∀ i j : I, cov[U i, U j; P] ≤ cov[V i, V j; Q])
    (r : I → ℝ) :
    Q.real {ω | ∃ i : I, r i ≤ V i ω} ≤ P.real {ω | ∃ i : I, r i ≤ U i ω} :=
  slepian_measure_exists_ge hU hV hU_mean hV_mean hvar hcov r

/-- Process-level Slepian comparison inequality for suprema of continuous-trajectory Gaussian
processes over finitely many nonempty compact sets. -/
theorem slepian_process_lemma
    {τ ι Ω₁ Ω₂ : Type*} [TopologicalSpace τ] [TopologicalSpace.PseudoMetrizableSpace τ]
    [Finite ι] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P : Measure Ω₁} {Q : Measure Ω₂} {U : τ → Ω₁ → ℝ} {V : τ → Ω₂ → ℝ} {T : ι → Set τ}
    (hU : IsGaussianProcess U P) (hV : IsGaussianProcess V Q)
    (hT_comp : ∀ j, IsCompact (T j)) (hT_ne : ∀ j, (T j).Nonempty)
    (hU_cont : ∀ j, ∀ᵐ ω ∂P, ContinuousOn (U · ω) (T j))
    (hV_cont : ∀ j, ∀ᵐ ω ∂Q, ContinuousOn (V · ω) (T j))
    (hU_mean : ∀ t ∈ ⋃ j, T j, ∫ ω, U t ω ∂P = 0)
    (hV_mean : ∀ t ∈ ⋃ j, T j, ∫ ω, V t ω ∂Q = 0)
    (hvar : ∀ t ∈ ⋃ j, T j, cov[U t, U t; P] = cov[V t, V t; Q])
    (hcov : ∀ s ∈ ⋃ j, T j, ∀ t ∈ ⋃ j, T j, cov[U s, U t; P] ≤ cov[V s, V t; Q])
    (r : ι → ℝ) :
    Q.real {ω | ∃ j : ι, r j ≤ sSup ((V · ω) '' T j)} ≤
      P.real {ω | ∃ j : ι, r j ≤ sSup ((U · ω) '' T j)} :=
  slepian_process_exists_sSup_ge hU hV hT_comp hT_ne hU_cont hV_cont
    hU_mean hV_mean hvar hcov r

/-! ## Uniform Pickands–Piterbarg Ratio Bound -/

private lemma pickandsPiterbargRHS_unit_eq_laplaceTailFun (α t x : ℝ) :
    pickandsPiterbargRHS 1 1 α t x =
      pickandsPrefactor 1 α * t * laplaceTailFun (2 / α - 1) x := by
  rw [pickandsPiterbargRHS_eq_pickandsPrefactor, laplaceTailFun_apply]
  simp [neg_div, mul_assoc]

/-- Reusable uniform Pickands–Piterbarg ratio bound for unit-scale processes: whenever
`L ε > 0` eventually, `xMin ε → ∞`, `L ε * (xMin ε) ^ (2 / α) → ∞`, and
`pickandsPiterbargRHS 1 1 α (L ε) (xMin ε) → 0` as `ε → 0⁺`, for every `η > 0` the ratio
`P(sup_{s ∈ [a, a + L ε]} Y(s) ≥ x) / pickandsPiterbargRHS 1 1 α (L ε) x` stays within `η`
of `1` simultaneously for all shifts `a : ℝ` and all thresholds `x ≥ xMin ε`. -/
theorem eventually_pickands_uniform_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    {α : ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    (hloc : HasLocalCovExpansion ρ 1 1 α) (hdec : HasLogCovDecay ρ)
    (hα0 : 0 < α) (hα2 : α ≤ 2)
    {L xMin : ℝ → ℝ}
    (hL_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < L ε)
    (hxMin : Tendsto xMin (𝓝[>] 0) atTop)
    (h_scale : Tendsto (fun ε ↦ L ε * (xMin ε) ^ (2 / α)) (𝓝[>] 0) atTop)
    (h_rhs : Tendsto (fun ε ↦ pickandsPiterbargRHS 1 1 α (L ε) (xMin ε)) (𝓝[>] 0) (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (a x : ℝ), xMin ε ≤ x →
      |P.real {ω | x ≤ sSup ((Y · ω) '' Set.Icc a (a + L ε))} /
          pickandsPiterbargRHS 1 1 α (L ε) x - 1| < η := by
  obtain ⟨δ, hδ, hunif⟩ :=
    pickands_piterbarg_uniform hY zero_lt_one zero_lt_one hα0 hα2 (hloc.cov_zero hα0) hloc hdec
      η hη
  obtain ⟨x₀, hx₀_pos, hanti⟩ := antitoneOn_laplaceTailFun (2 / α - 1)
  have hc_pos : 0 < pickandsPrefactor 1 α := pickandsPrefactor_pos zero_lt_one hα0 hα2
  filter_upwards [hL_pos, hxMin.eventually (eventually_ge_atTop x₀),
    h_scale.eventually (eventually_gt_atTop δ⁻¹),
    h_rhs.eventually (gt_mem_nhds hδ)] with ε hL hxMin_ge hsc hrhs
  intro a x hx
  have hxMin_pos : 0 < xMin ε := lt_of_lt_of_le hx₀_pos hxMin_ge
  have hx_pos : 0 < x := lt_of_lt_of_le hxMin_pos hx
  have hpow_le : (xMin ε) ^ (2 / α) ≤ x ^ (2 / α) :=
    Real.rpow_le_rpow hxMin_pos.le hx (by positivity)
  have hsc_x : δ⁻¹ < L ε * x ^ (2 / α) :=
    lt_of_lt_of_le hsc (mul_le_mul_of_nonneg_left hpow_le hL.le)
  have hinv : (L ε * x ^ (2 / α))⁻¹ < δ :=
    (inv_lt_comm₀ (mul_pos hL (Real.rpow_pos_of_pos hx_pos _)) hδ).mpr hsc_x
  have hrhs_le :
      pickandsPiterbargRHS 1 1 α (L ε) x ≤ pickandsPiterbargRHS 1 1 α (L ε) (xMin ε) := by
    rw [pickandsPiterbargRHS_unit_eq_laplaceTailFun, pickandsPiterbargRHS_unit_eq_laplaceTailFun]
    exact mul_le_mul_of_nonneg_left (hanti hxMin_ge (le_trans hxMin_ge hx) hx)
      (mul_nonneg hc_pos.le hL.le)
  have hrhs_x : pickandsPiterbargRHS 1 1 α (L ε) x < δ := lt_of_le_of_lt hrhs_le hrhs
  have hshift :
      P.real {ω | x ≤ sSup ((Y · ω) '' Set.Icc a (a + L ε))} =
        P.real {ω | x ≤ sSup ((Y · ω) '' Set.Icc 0 (L ε))} := by
    have h := hY.measureReal_sSup_Icc_shift_eq a hL.le x
    simpa only [zero_add, add_comm (L ε) a] using h
  rw [hshift]
  exact hunif (L ε) x hL hx_pos hinv hrhs_x

/-! ## Almost-Sure Finiteness, Attainment, and Measure Identities for `lastExitTime` -/

private lemma measureReal_mono_ae_of_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {s t : Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ s → ω ∈ t) :
    P.real s ≤ P.real t :=
  ENNReal.toReal_mono (measure_ne_top P t) (measure_mono_ae h)

private lemma measureReal_iUnion_nat_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A : ℕ → Set Ω} (hsum : Summable (fun k : ℕ ↦ P.real (A k))) :
    P.real (⋃ k : ℕ, A k) ≤ ∑' k : ℕ, P.real (A k) := by
  have h1 : P (⋃ k : ℕ, A k) ≤ ∑' k : ℕ, P (A k) := measure_iUnion_le A
  have h2 : (∑' k : ℕ, P (A k)) = ENNReal.ofReal (∑' k : ℕ, P.real (A k)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum]
    exact tsum_congr fun k ↦ (ENNReal.ofReal_toReal (measure_ne_top P (A k))).symm
  rw [h2] at h1
  have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rwa [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ measureReal_nonneg)] at h3

private lemma summable_laplaceTailFun_nat (p : ℝ) {b ε : ℝ} (hε : 0 < ε) :
    Summable fun k : ℕ ↦ laplaceTailFun p ((b + (k : ℝ)) * ε) := by
  have hZ := summable_laplace_sum p (θ := b) (a := 1) (b := b) hε zero_lt_one
  have hNat :
      Summable fun k : ℕ ↦
        if b ≤ 1 * ((k : ℤ) : ℝ) + b then
          ((1 * ((k : ℤ) : ℝ) + b) * ε) ^ p *
            Real.exp (-((1 * ((k : ℤ) : ℝ) + b) * ε) ^ 2 / 2)
        else 0 :=
    hZ.comp_injective Int.ofNat_injective
  refine hNat.congr fun k ↦ ?_
  have hge : b ≤ 1 * ((k : ℤ) : ℝ) + b := by
    simp only [one_mul, Int.cast_natCast, le_add_iff_nonneg_left]
    exact Nat.cast_nonneg k
  simp only [hge, ↓reduceIte]
  simp only [one_mul, Int.cast_natCast, add_comm (k : ℝ) b, laplaceTailFun_apply, neg_div]

private lemma tsum_laplaceTailFun_nat_eq_int (p σ ε : ℝ) :
    (∑' j : ℕ, laplaceTailFun p ((σ + (j : ℝ)) * ε)) =
      ∑' i : ℤ,
        if σ ≤ 1 * (i : ℝ) + σ then
          ((1 * (i : ℝ) + σ) * ε) ^ p * Real.exp (-((1 * (i : ℝ) + σ) * ε) ^ 2 / 2)
        else 0 := by
  have hsupp :
      Function.support
        (fun i : ℤ ↦
          if σ ≤ 1 * (i : ℝ) + σ then
            ((1 * (i : ℝ) + σ) * ε) ^ p * Real.exp (-((1 * (i : ℝ) + σ) * ε) ^ 2 / 2)
          else 0) ⊆ Set.range ((↑) : ℕ → ℤ) := by
    intro i hi
    rw [Function.mem_support] at hi
    by_cases h0 : (0 : ℤ) ≤ i
    · exact ⟨i.toNat, Int.toNat_of_nonneg h0⟩
    · have hnot : ¬ (σ ≤ 1 * (i : ℝ) + σ) := by
        have hlt : (i : ℝ) < 0 := by exact_mod_cast (not_le.mp h0)
        linarith
      simp only [hnot, ↓reduceIte] at hi
      exact (hi rfl).elim
  rw [← Int.ofNat_injective.tsum_eq hsupp]
  refine tsum_congr fun j ↦ ?_
  have hge : σ ≤ 1 * ((Int.ofNat j : ℤ) : ℝ) + σ := by
    simp only [Int.ofNat_eq_natCast, one_mul, Int.cast_natCast, le_add_iff_nonneg_left]
    exact Nat.cast_nonneg j
  simp only [hge, ↓reduceIte]
  simp only [Int.ofNat_eq_natCast, one_mul, Int.cast_natCast, add_comm (j : ℝ) σ,
    laplaceTailFun_apply, neg_div]

/-- Almost-sure boundedness above of the excursion set `{t : ℝ | ε * t ≤ Y t ω}` for every
`ε > 0`. -/
theorem ae_bddAbove_exitSet
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    {α ε : ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    (hloc : HasLocalCovExpansion ρ 1 1 α) (hdec : HasLogCovDecay ρ)
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, BddAbove {t : ℝ | ε * t ≤ Y t ω} := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  let A : ℕ → Set Ω :=
    fun k ↦ {ω | ε * (k : ℝ) ≤ sSup ((Y · ω) '' Set.Icc (k : ℝ) ((k : ℝ) + 1))}
  obtain ⟨δ, hδ, hunif⟩ :=
    pickands_piterbarg_uniform hY zero_lt_one zero_lt_one hα0 hα2 (hloc.cov_zero hα0) hloc hdec
      1 zero_lt_one
  have hεk : Tendsto (fun k : ℕ ↦ ε * (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hε
  have hsc : Tendsto (fun k : ℕ ↦ (1 : ℝ) * (ε * (k : ℝ)) ^ (2 / α)) atTop atTop := by
    simpa [one_mul, Function.comp_def] using
      (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 2 / α)).comp hεk
  have hrhs : Tendsto (fun k : ℕ ↦ pickandsPiterbargRHS 1 1 α 1 (ε * (k : ℝ))) atTop (𝓝 0) := by
    have h0 :=
      ((tendsto_laplaceTailFun_atTop (2 / α - 1)).comp hεk).const_mul (pickandsPrefactor 1 α)
    rw [mul_zero] at h0
    refine h0.congr fun k ↦ ?_
    rw [pickandsPiterbargRHS_unit_eq_laplaceTailFun, mul_one]; rfl
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hεk.eventually (eventually_gt_atTop (0 : ℝ))).and
      ((hsc.eventually (eventually_gt_atTop δ⁻¹)).and (hrhs.eventually (gt_mem_nhds hδ))))
  have hbound : ∀ k ≥ N,
      P.real (A k) ≤
        2 * pickandsPrefactor 1 α * laplaceTailFun (2 / α - 1) ((0 + (k : ℝ)) * ε) := by
    intro k hk
    obtain ⟨hx_pos, hsc_k, hrhs_k⟩ := hN k hk
    have hinv : ((1 : ℝ) * (ε * (k : ℝ)) ^ (2 / α))⁻¹ < δ :=
      (inv_lt_comm₀ (by positivity) hδ).mpr hsc_k
    have hrat := hunif 1 (ε * (k : ℝ)) zero_lt_one hx_pos hinv hrhs_k
    have hrhs_pos := pickandsPiterbargRHS_pos zero_lt_one zero_lt_one hα0 hα2 zero_lt_one hx_pos
    have hshift : P.real (A k) = P.real {ω | ε * (k : ℝ) ≤ sSup ((Y · ω) '' Set.Icc 0 1)} := by
      have h := hY.measureReal_sSup_Icc_shift_eq (k : ℝ) zero_le_one (ε * (k : ℝ))
      simpa only [A, zero_add, add_comm (1 : ℝ) (k : ℝ)] using h
    have hle : P.real (A k) ≤ 2 * pickandsPiterbargRHS 1 1 α 1 (ε * (k : ℝ)) := by
      rw [hshift]
      have h1 : P.real {ω | ε * (k : ℝ) ≤ sSup ((Y · ω) '' Set.Icc 0 1)} /
          pickandsPiterbargRHS 1 1 α 1 (ε * (k : ℝ)) < 2 := by linarith [(abs_lt.mp hrat).2]
      exact ((div_lt_iff₀ hrhs_pos).mp h1).le
    refine hle.trans_eq ?_
    rw [pickandsPiterbargRHS_unit_eq_laplaceTailFun, mul_one, zero_add, mul_comm (k : ℝ) ε]
    ring
  have hsum_real : Summable (fun k : ℕ ↦ P.real (A k)) := by
    rw [← summable_nat_add_iff N]
    have hdom := ((summable_laplaceTailFun_nat (2 / α - 1) (b := 0) hε).mul_left
      (2 * pickandsPrefactor 1 α)).comp_injective (add_left_injective N)
    refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hdom
    simpa [Function.comp_def, add_comm n N] using hbound (n + N) (Nat.le_add_left N n)
  have hsum_ne_top : (∑' k : ℕ, P (A k)) ≠ ∞ := by
    have heq : (∑' k : ℕ, P (A k)) = ENNReal.ofReal (∑' k : ℕ, P.real (A k)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_real]
      exact tsum_congr fun k ↦ (ENNReal.ofReal_toReal (measure_ne_top P (A k))).symm
    rw [heq]
    exact ENNReal.ofReal_ne_top
  filter_upwards [hY.ae_continuous, ae_eventually_notMem hsum_ne_top] with ω hcont hev
  obtain ⟨M, hM⟩ := eventually_atTop.mp hev
  refine ⟨(M : ℝ), fun t ht ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  have ht_nn : 0 ≤ t := le_trans (Nat.cast_nonneg M) hgt.le
  set k : ℕ := ⌊t⌋₊
  have hk_ge : M ≤ k := Nat.le_floor hgt.le
  have ht_mem : t ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) :=
    ⟨Nat.floor_le ht_nn, (Nat.lt_floor_add_one t).le⟩
  have hbdd : BddAbove ((Y · ω) '' Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
    (isCompact_Icc.image_of_continuousOn hcont.continuousOn).bddAbove
  have hmem : ω ∈ A k := by
    have h1 : ε * (k : ℝ) ≤ ε * t := mul_le_mul_of_nonneg_left ht_mem.1 hε.le
    exact le_trans (le_trans h1 ht) (le_csSup hbdd ⟨t, ht_mem, rfl⟩)
  exact hM k hk_ge hmem

/-- Almost-sure nonemptiness of the level-crossing set `{t : ℝ | Y t ω = ε * t}` for every
`ε > 0`. -/
theorem ae_nonempty_hitSet
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    {α ε : ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    (hloc : HasLocalCovExpansion ρ 1 1 α) (hdec : HasLogCovDecay ρ)
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, {t : ℝ | Y t ω = ε * t}.Nonempty := by
  filter_upwards [hY.ae_continuous,
    ae_bddAbove_exitSet hY hloc hdec hα0 hα2 hε,
    ae_bddAbove_exitSet hY.neg_time_neg hloc hdec hα0 hα2 hε] with ω hcont hbdd₁ hbdd₂
  obtain ⟨M₁, hM₁⟩ := hbdd₁
  obtain ⟨M₂, hM₂⟩ := hbdd₂
  set t₁ : ℝ := -(max M₂ 0 + 1)
  set t₂ : ℝ := max M₁ 0 + 1
  have ht₁₂ : t₁ ≤ t₂ := by
    dsimp only [t₁, t₂]
    linarith [le_max_right M₁ 0, le_max_right M₂ 0]
  have ht₂_lt : Y t₂ ω < ε * t₂ := by
    by_contra h
    push Not at h
    have hle := hM₁ h
    dsimp only [t₂] at hle
    linarith [le_max_left M₁ 0]
  have ht₁_gt : ε * t₁ < Y t₁ ω := by
    by_contra h
    push Not at h
    have hmem : ε * (-t₁) ≤ -Y (-(-t₁)) ω := by simp only [neg_neg, mul_neg]; linarith
    have hle := hM₂ hmem
    dsimp only [t₁] at hle
    linarith [le_max_left M₂ 0]
  let g : ℝ → ℝ := fun t ↦ Y t ω - ε * t
  have hg_cont : ContinuousOn g (Set.Icc t₁ t₂) :=
    (hcont.sub (continuous_const.mul continuous_id)).continuousOn
  have h0_mem : (0 : ℝ) ∈ Set.Icc (g t₂) (g t₁) :=
    ⟨sub_nonpos.mpr ht₂_lt.le, sub_nonneg.mpr ht₁_gt.le⟩
  obtain ⟨t₀, _, ht₀_eq⟩ := intermediate_value_Icc' ht₁₂ hg_cont h0_mem
  exact ⟨t₀, sub_eq_zero.mp ht₀_eq⟩

/-- Null-measurability of the excursion event `{ω | ∃ t > τ, ε * t ≤ Y t ω}` for any
continuous-path stationary Gaussian process `Y` and arbitrary `τ, ε : ℝ`. -/
theorem nullMeasurableSet_exists_gt_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    (hY : IsCenteredStationaryGaussianProcess Y P ρ) (τ ε : ℝ) :
    NullMeasurableSet {ω | ∃ t > τ, ε * t ≤ Y t ω} P := by
  let a : ℕ → ℝ := fun n ↦ τ + ((n : ℝ) + 1)⁻¹
  let b : ℕ → ℝ := fun n ↦ τ + (n : ℝ) + 1
  have hab (n : ℕ) : a n ≤ b n := by
    dsimp only [a, b]
    have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let S : Set Ω :=
    ⋃ n : ℕ, ⋂ k : ℕ, ⋃ m : ℕ, ⋃ j : Fin (2 ^ m + 1),
      {ω | ε * dyadicGridPoint (a n) (b n) m j - ((k : ℝ) + 1)⁻¹ <
        Y (dyadicGridPoint (a n) (b n) m j) ω}
  have hS_meas : NullMeasurableSet S P :=
    NullMeasurableSet.iUnion fun n ↦ NullMeasurableSet.iInter fun k ↦
      NullMeasurableSet.iUnion fun m ↦ NullMeasurableSet.iUnion fun j ↦
        (hY.aemeasurable _).nullMeasurableSet_preimage measurableSet_Ioi
  refine hS_meas.congr (hY.ae_continuous.mono fun ω hcont ↦ ?_)
  simp only [S, mem_iUnion, mem_iInter, mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn⟩
    let g : ℝ → ℝ := fun t ↦ Y t ω - ε * t
    have hg_cont : Continuous g := hcont.sub (continuous_const.mul continuous_id)
    have hne : (Set.Icc (a n) (b n)).Nonempty := nonempty_Icc.mpr (hab n)
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn hne hg_cont.continuousOn
    have h0_le : 0 ≤ g t₀ := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
      have hk' : ((k : ℝ) + 1)⁻¹ < δ := by simpa [one_div] using hk
      obtain ⟨m, j, hlt⟩ := hn k
      have hmem := dyadicGridPoint_mem_Icc (hab n) m j
      have hle : g (dyadicGridPoint (a n) (b n) m j) ≤ g t₀ := ht₀_max hmem
      dsimp only [g] at hle
      linarith
    have ht₀_gt : τ < t₀ := by
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      have := ht₀_mem.1
      dsimp only [a] at this
      linarith
    exact ⟨t₀, ht₀_gt, sub_nonneg.mp h0_le⟩
  · rintro ⟨t, ht_gt, hYt⟩
    obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (sub_pos.mpr ht_gt)
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt (t - τ)
    set n : ℕ := max n₁ n₂
    have ht_mem : t ∈ Set.Icc (a n) (b n) := by
      have h1 : ((n : ℝ) + 1)⁻¹ ≤ ((n₁ : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_max_left n₁ n₂) 1)
      have hn₁' : ((n₁ : ℝ) + 1)⁻¹ < t - τ := by simpa [one_div] using hn₁
      have h2 : (n₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right n₁ n₂
      exact ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
    refine ⟨n, fun k ↦ ?_⟩
    let g : ℝ → ℝ := fun s ↦ Y s ω - ε * s
    have hg_cont : Continuous g := hcont.sub (continuous_const.mul continuous_id)
    have hbdd : BddAbove (g '' Set.Icc (a n) (b n)) :=
      (isCompact_Icc.image_of_continuousOn hg_cont.continuousOn).bddAbove
    have hbdd_m : BddAbove (Set.range fun m : ℕ ↦
        Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (2 ^ m + 1) ↦
          g (dyadicGridPoint (a n) (b n) m j))) := by
      refine ⟨sSup (g '' Set.Icc (a n) (b n)), ?_⟩
      rintro _ ⟨m, rfl⟩
      exact Finset.sup'_le _ _ fun j _ ↦
        le_csSup hbdd ⟨dyadicGridPoint (a n) (b n) m j, dyadicGridPoint_mem_Icc (hab n) m j, rfl⟩
    have hsup_nn : 0 ≤ sSup (g '' Set.Icc (a n) (b n)) :=
      le_trans (sub_nonneg.mpr hYt) (le_csSup hbdd ⟨t, ht_mem, rfl⟩)
    have hlt : -((k : ℝ) + 1)⁻¹ <
        ⨆ m : ℕ, Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (2 ^ m + 1) ↦
          g (dyadicGridPoint (a n) (b n) m j)) := by
      rw [← sSup_image_Icc_eq_iSup_dyadicGridPoint (hab n) hg_cont.continuousOn]
      have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      linarith
    obtain ⟨m, hm⟩ := (lt_ciSup_iff hbdd_m).mp hlt
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin (2 ^ m + 1) ↦ g (dyadicGridPoint (a n) (b n) m j))
    refine ⟨m, j, ?_⟩
    have hgt : -((k : ℝ) + 1)⁻¹ < g (dyadicGridPoint (a n) (b n) m j) := hj ▸ hm
    dsimp only [g] at hgt
    linarith

/-- Null-measurability of `{ω | τ < lastExitTime Y ε ω}` for `0 ≤ τ` and `0 < ε`. -/
theorem nullMeasurableSet_lastExitTime_gt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    {α ε τ : ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    (hloc : HasLocalCovExpansion ρ 1 1 α) (hdec : HasLogCovDecay ρ)
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hε : 0 < ε) (hτ : 0 ≤ τ) :
    NullMeasurableSet {ω | τ < lastExitTime Y ε ω} P := by
  refine (nullMeasurableSet_exists_gt_ge hY τ ε).congr ?_
  filter_upwards [hY.ae_continuous, ae_bddAbove_exitSet hY hloc hdec hα0 hα2 hε] with ω hcont hbdd
  exact (lastExitTime_gt_iff hcont hτ hbdd).symm

/-- Probability identity `P(T(ε) > τ) = P(∃ t > τ, Y(t) ≥ ε t)` for `0 ≤ τ` and `0 < ε`. -/
theorem measureReal_lastExitTime_gt_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    {α ε τ : ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    (hloc : HasLocalCovExpansion ρ 1 1 α) (hdec : HasLogCovDecay ρ)
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hε : 0 < ε) (hτ : 0 ≤ τ) :
    P.real {ω | τ < lastExitTime Y ε ω} = P.real {ω | ∃ t > τ, ε * t ≤ Y t ω} := by
  refine measureReal_congr ?_
  filter_upwards [hY.ae_continuous, ae_bddAbove_exitSet hY hloc hdec hα0 hα2 hε] with ω hcont hbdd
  exact lastExitTime_gt_iff hcont hτ hbdd

/-- Complementary probability identity `P(T(ε) ≤ τ) = 1 - P(∃ t > τ, Y(t) ≥ ε t)` for `0 ≤ τ`
and `0 < ε`. -/
theorem measureReal_lastExitTime_le_eq_one_sub
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    {α ε τ : ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    (hloc : HasLocalCovExpansion ρ 1 1 α) (hdec : HasLogCovDecay ρ)
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hε : 0 < ε) (hτ : 0 ≤ τ) :
    P.real {ω | lastExitTime Y ε ω ≤ τ} = 1 - P.real {ω | ∃ t > τ, ε * t ≤ Y t ω} := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hcompl : {ω | lastExitTime Y ε ω ≤ τ} = {ω | τ < lastExitTime Y ε ω}ᶜ := by
    ext ω; simp [not_lt]
  rw [hcompl, probReal_compl_eq_one_sub₀
      (nullMeasurableSet_lastExitTime_gt hY hloc hdec hα0 hα2 hε hτ),
    measureReal_lastExitTime_gt_eq hY hloc hdec hα0 hα2 hε hτ]

/-- Lower event-sandwich probability bound `P(E_2) ≤ P(T(ε) > τ)`. -/
theorem measureReal_eventE2_le_lastExitTime_gt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    {α ℓ s τ σ ε : ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    (hloc : HasLocalCovExpansion ρ 1 1 α) (hdec : HasLogCovDecay ρ)
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hε : 0 < ε) (hτ : 0 ≤ τ) (hℓ : 0 < ℓ) (hs : 0 < s) :
    P.real (eventE2 Y ℓ s τ σ ε) ≤ P.real {ω | τ < lastExitTime Y ε ω} := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  rw [measureReal_lastExitTime_gt_eq hY hloc hdec hα0 hα2 hε hτ]
  exact measureReal_mono_ae_of_prob (hY.ae_continuous.mono fun ω hcont hω ↦
    exists_gt_ge_of_mem_eventE2 hcont hε hℓ hs hω)

/-- Upper event-sandwich probability bound `P(T(ε) > τ) ≤ P(E_1) + P(E_3) + P(E_4)`. -/
theorem measureReal_lastExitTime_gt_le_E1_E3_E4
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    {α ℓ s τ σ ε : ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    (hloc : HasLocalCovExpansion ρ 1 1 α) (hdec : HasLogCovDecay ρ)
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hε : 0 < ε) (hτ : 0 ≤ τ)
    (hℓ : 0 < ℓ) (hs : 0 < s) (hτσ : τ < σ) :
    P.real {ω | τ < lastExitTime Y ε ω} ≤
      P.real (eventE1 Y ℓ s τ σ ε) + P.real (eventE3 Y ℓ s τ σ ε) +
        P.real (eventE4 Y σ ε) := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  rw [measureReal_lastExitTime_gt_eq hY hloc hdec hα0 hα2 hε hτ]
  have h1 :
      P.real {ω | ∃ t > τ, ε * t ≤ Y t ω} ≤
        P.real (eventE1 Y ℓ s τ σ ε ∪ eventE3 Y ℓ s τ σ ε ∪ eventE4 Y σ ε) :=
    measureReal_mono_ae_of_prob (hY.ae_continuous.mono fun ω hcont hex ↦
      mem_E1_union_E3_union_E4_of_exists_gt_ge hcont hε hℓ hs hτσ hex)
  have h2 := measureReal_union_le (μ := P)
    (eventE1 Y ℓ s τ σ ε ∪ eventE3 Y ℓ s τ σ ε) (eventE4 Y σ ε)
  have h3 := measureReal_union_le (μ := P) (eventE1 Y ℓ s τ σ ε) (eventE3 Y ℓ s τ σ ε)
  linarith

/-! ## Negligible-Event Asymptotics of Section 2.1 -/

private lemma tendsto_neg_log_nhdsGT_zero_bb :
    Tendsto (fun ε : ℝ ↦ -Real.log ε) (𝓝[>] (0 : ℝ)) atTop :=
  tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

private lemma tendsto_mul_sqrt_neg_two_log_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ ε * Real.sqrt (-2 * Real.log ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 2)).tendsto_div_nhds_zero.comp
    tendsto_inv_nhdsGT_zero
  have h1' : Tendsto (fun ε : ℝ ↦ 2 * (Real.log ε⁻¹ / (ε⁻¹) ^ (2 : ℝ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := h1.const_mul 2
    rw [mul_zero] at h
    exact h
  have h2 : Tendsto (fun ε : ℝ ↦ Real.sqrt (2 * (Real.log ε⁻¹ / (ε⁻¹) ^ (2 : ℝ))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp h1'
    rw [Real.sqrt_zero] at h
    exact h
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    tendsto_neg_log_nhdsGT_zero_bb.eventually (eventually_gt_atTop (0 : ℝ))] with ε hε hL
  have hε0 : 0 < ε := hε
  have hsq : Real.sqrt (ε ^ 2) = ε := Real.sqrt_sq hε0.le
  rw [Real.log_inv, Real.rpow_two, inv_pow, div_inv_eq_mul,
    show 2 * (-Real.log ε * ε ^ 2) = ε ^ 2 * (-2 * Real.log ε) by ring,
    Real.sqrt_mul (sq_nonneg ε), hsq]

private lemma tendsto_ℓParam_div_tau {ρ : ℝ → ℝ} (hdec : HasLogCovDecay ρ)
    (hbd : ∀ t : ℝ, |ρ t| ≤ 1) (α r : ℝ) :
    Tendsto (fun ε : ℝ ↦ ℓParam ρ ε / thresholdTau α 1 r ε) (𝓝[>] 0) (𝓝 0) := by
  have hnum : Tendsto
      (fun ε : ℝ ↦ (ε * Real.sqrt (-Real.log ε) * ℓParam ρ ε) * (-Real.log ε)⁻¹)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_mul_sqrt_neg_log_mul_ℓParam hdec hbd).mul
      (tendsto_inv_atTop_zero.comp tendsto_neg_log_nhdsGT_zero_bb)
  have hden : Tendsto
      (fun ε : ℝ ↦
        (thresholdTau α 1 r ε / (ε⁻¹ * Real.sqrt (-2 * Real.log ε))) * Real.sqrt 2)
      (𝓝[>] 0) (𝓝 (Real.sqrt 2)) := by
    simpa using (tau_asymp_one α r).mul_const (Real.sqrt 2)
  have hq := hnum.div hden (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  rw [zero_div] at hq
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    tendsto_neg_log_nhdsGT_zero_bb.eventually (eventually_gt_atTop (0 : ℝ)),
    eventually_thresholdTau_pos α zero_lt_one r] with ε hε hL hτ
  have hε0 : 0 < ε := hε
  have hlog_ne : Real.log ε ≠ 0 := by linarith
  have hsqL : Real.sqrt (-Real.log ε) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have h2L : Real.sqrt (-2 * Real.log ε) = Real.sqrt 2 * Real.sqrt (-Real.log ε) := by
    rw [show -2 * Real.log ε = 2 * (-Real.log ε) by ring, Real.sqrt_mul (by norm_num)]
  dsimp only [Pi.div_apply]
  rw [h2L]
  have hsqL2 : (Real.sqrt (-Real.log ε)) ^ 2 = -Real.log ε := Real.sq_sqrt hL.le
  field_simp [hε0.ne', hL.ne', hlog_ne, hτ.ne', hsqL, hsq2]
  rw [hsqL2]
  ring

private lemma tendsto_tau_mul_ℓParam_mul_sq {ρ : ℝ → ℝ} (hdec : HasLogCovDecay ρ)
    (hbd : ∀ t : ℝ, |ρ t| ≤ 1) (α r : ℝ) :
    Tendsto (fun ε : ℝ ↦ thresholdTau α 1 r ε * ℓParam ρ ε * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hprod : Tendsto
      (fun ε : ℝ ↦
        (ε * Real.sqrt (-Real.log ε) * ℓParam ρ ε) *
          (thresholdTau α 1 r ε / (ε⁻¹ * Real.sqrt (-2 * Real.log ε))) * Real.sqrt 2)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_mul_sqrt_neg_log_mul_ℓParam hdec hbd).mul (tau_asymp_one α r)).mul_const
      (Real.sqrt 2)
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    tendsto_neg_log_nhdsGT_zero_bb.eventually (eventually_gt_atTop (0 : ℝ))] with ε hε hL
  have hsqL : Real.sqrt (-Real.log ε) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have h2L : Real.sqrt (-2 * Real.log ε) = Real.sqrt 2 * Real.sqrt (-Real.log ε) := by
    rw [show -2 * Real.log ε = 2 * (-Real.log ε) by ring, Real.sqrt_mul (by norm_num)]
  rw [h2L]
  field_simp [hε.ne', hsqL, hsq2]

private lemma tendsto_ℓParam_atTop (ρ : ℝ → ℝ) :
    Tendsto (ℓParam ρ) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_sParam_atTop
  filter_upwards [eventually_ℓParam_pos ρ,
    (tendsto_sParam_div_ℓParam ρ).eventually (Iio_mem_nhds zero_lt_one)] with ε hℓ hrat
  exact ((div_lt_one hℓ).mp hrat).le

private lemma tendsto_add_div_ℓParam (ρ : ℝ → ℝ) :
    Tendsto (fun ε : ℝ ↦ (ℓParam ρ ε + sParam ε) / ℓParam ρ ε) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun ε : ℝ ↦ 1 + sParam ε / ℓParam ρ ε) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_sParam_div_ℓParam ρ)
  refine h1.congr' ?_
  filter_upwards [eventually_ℓParam_pos ρ] with ε hℓ
  rw [add_div, div_self hℓ.ne']

private lemma tendsto_rhs_shift_zero {a : ℝ → ℝ} (α r : ℝ)
    (ha_o : Tendsto (fun ε : ℝ ↦ a ε / thresholdTau α 1 r ε) (𝓝[>] 0) (𝓝 0))
    (hτa : Tendsto (fun ε : ℝ ↦ thresholdTau α 1 r ε * a ε * ε ^ 2) (𝓝[>] 0) (𝓝 0)) :
    Tendsto
      (fun ε : ℝ ↦
        pickandsPiterbargRHS 1 1 α (a ε) ((thresholdTau α 1 r ε - a ε) * ε))
      (𝓝[>] 0) (𝓝 0) := by
  have hsh := laplaceTailFun_shift_asymp (2 / α - 1) (-1) (tendsto_thresholdTau_mul α r) ha_o hτa
  have hprod : Tendsto
      (fun ε : ℝ ↦
        pickandsPrefactor 1 α * (thresholdTau α 1 r ε * a ε * ε ^ 2) *
          (laplaceTailFun (2 / α - 1) ((thresholdTau α 1 r ε + (-1) * a ε) * ε) /
            laplaceTailFun (2 / α - 1) (thresholdTau α 1 r ε * ε)) *
          (ε⁻¹ * (thresholdTau α 1 r ε * ε) ^ (2 / α - 2) *
            Real.exp (-(thresholdTau α 1 r ε * ε) ^ 2 / 2)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (((hτa.const_mul (pickandsPrefactor 1 α)).mul hsh).mul (tau_laplace_asymp α r))
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_thresholdTau_mul α r).eventually (eventually_gt_atTop (0 : ℝ))] with ε hε hτε
  rw [pickandsPiterbargRHS_unit_eq_laplaceTailFun, neg_one_mul, ← sub_eq_add_neg]
  have hlap_pos : 0 < laplaceTailFun (2 / α - 1) (thresholdTau α 1 r ε * ε) :=
    laplaceTailFun_pos (2 / α - 1) hτε
  have hpow :
      (thresholdTau α 1 r ε * ε) ^ (2 / α - 1) =
        (thresholdTau α 1 r ε * ε) ^ (2 / α - 2) * (thresholdTau α 1 r ε * ε) := by
    rw [← Real.rpow_add_one hτε.ne']
    congr 1; ring
  have hcancel :
      (thresholdTau α 1 r ε * a ε * ε ^ 2) *
          (ε⁻¹ * (thresholdTau α 1 r ε * ε) ^ (2 / α - 2) *
            Real.exp (-(thresholdTau α 1 r ε * ε) ^ 2 / 2)) =
        a ε * laplaceTailFun (2 / α - 1) (thresholdTau α 1 r ε * ε) := by
    rw [laplaceTailFun_apply, hpow, neg_div]
    field_simp [hε.ne']
  calc
    pickandsPrefactor 1 α * (thresholdTau α 1 r ε * a ε * ε ^ 2) *
        (laplaceTailFun (2 / α - 1) ((thresholdTau α 1 r ε - a ε) * ε) /
          laplaceTailFun (2 / α - 1) (thresholdTau α 1 r ε * ε)) *
        (ε⁻¹ * (thresholdTau α 1 r ε * ε) ^ (2 / α - 2) *
          Real.exp (-(thresholdTau α 1 r ε * ε) ^ 2 / 2))
      = pickandsPrefactor 1 α *
          ((thresholdTau α 1 r ε * a ε * ε ^ 2) *
            (ε⁻¹ * (thresholdTau α 1 r ε * ε) ^ (2 / α - 2) *
              Real.exp (-(thresholdTau α 1 r ε * ε) ^ 2 / 2))) *
          (laplaceTailFun (2 / α - 1) ((thresholdTau α 1 r ε - a ε) * ε) /
            laplaceTailFun (2 / α - 1) (thresholdTau α 1 r ε * ε)) := by ring
    _ = pickandsPrefactor 1 α *
          (a ε * laplaceTailFun (2 / α - 1) (thresholdTau α 1 r ε * ε)) *
          (laplaceTailFun (2 / α - 1) ((thresholdTau α 1 r ε - a ε) * ε) /
            laplaceTailFun (2 / α - 1) (thresholdTau α 1 r ε * ε)) := by rw [hcancel]
    _ = pickandsPrefactor 1 α * a ε *
          laplaceTailFun (2 / α - 1) ((thresholdTau α 1 r ε - a ε) * ε) := by
        field_simp [hlap_pos.ne']

/-- Negligibility of `P(E_1) - P(E_2)` as `ε → 0⁺`. -/
theorem tendsto_eventE1_sub_eventE2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    {α : ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    (hloc : HasLocalCovExpansion ρ 1 1 α) (hdec : HasLogCovDecay ρ)
    (hα0 : 0 < α) (hα2 : α ≤ 2) (r : ℝ) :
    Tendsto (fun ε ↦
      P.real (eventE1 Y (ℓParam ρ ε) (sParam ε) (thresholdTau α 1 r ε)
        (cutoffSigma α 1 (RParam ρ) ε) ε) -
      P.real (eventE2 Y (ℓParam ρ ε) (sParam ε) (thresholdTau α 1 r ε)
        (cutoffSigma α 1 (RParam ρ) ε) ε)) (𝓝[>] 0) (𝓝 0) := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hbd : ∀ t : ℝ, |ρ t| ≤ 1 := fun t ↦
    (hY.abs_cov_le_cov_zero t).trans_eq (by simpa using hloc.cov_zero hα0)
  have hℓ_o := tendsto_ℓParam_div_tau hdec hbd α r
  have hτℓ := tendsto_tau_mul_ℓParam_mul_sq hdec hbd α r
  have hxMin : Tendsto (fun ε ↦ (thresholdTau α 1 r ε - ℓParam ρ ε) * ε) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun ε ↦ 1 - ℓParam ρ ε / thresholdTau α 1 r ε) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hℓ_o
    refine (h1.pos_mul_atTop zero_lt_one (tendsto_thresholdTau_mul α r)).congr' ?_
    filter_upwards [eventually_thresholdTau_pos α zero_lt_one r] with ε hτ
    field_simp [hτ.ne']
  have h_scale :
      Tendsto (fun ε ↦ ℓParam ρ ε * ((thresholdTau α 1 r ε - ℓParam ρ ε) * ε) ^ (2 / α))
        (𝓝[>] 0) atTop :=
    (tendsto_ℓParam_atTop ρ).atTop_mul_atTop₀
      ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 2 / α)).comp hxMin)
  have h_rhs := tendsto_rhs_shift_zero α r hℓ_o hτℓ
  have h_unif := eventually_pickands_uniform_bound hY hloc hdec hα0 hα2
    (eventually_ℓParam_pos ρ) hxMin h_scale h_rhs zero_lt_one
  have h4 := h_rhs.const_mul 4
  rw [mul_zero] at h4
  refine squeeze_zero' ?_ ?_ h4
  · filter_upwards [self_mem_nhdsWithin, eventually_ℓParam_pos ρ, eventually_sParam_pos] with
      ε hε hℓ hs
    exact sub_nonneg.mpr (measureReal_eventE2_le_eventE1 hε hℓ hs)
  · filter_upwards [self_mem_nhdsWithin, eventually_ℓParam_pos ρ, eventually_sParam_pos,
      hxMin.eventually (eventually_gt_atTop (0 : ℝ)), h_unif] with ε hε hℓ hs hx_pos hunif
    have hdiff := measureReal_eventE1_le_add_eventE2 hY hε hℓ hs
      (τ := thresholdTau α 1 r ε) (σ := cutoffSigma α 1 (RParam ρ) ε)
    have hrat := hunif 0 ((thresholdTau α 1 r ε - ℓParam ρ ε) * ε) le_rfl
    have hrhs_pos := pickandsPiterbargRHS_pos zero_lt_one zero_lt_one hα0 hα2 hℓ hx_pos
    have hsingle :
        P.real {ω | (thresholdTau α 1 r ε - ℓParam ρ ε) * ε ≤ blockMaxLong Y (ℓParam ρ ε)
          (sParam ε) 0 ω} ≤
        2 * pickandsPiterbargRHS 1 1 α (ℓParam ρ ε)
          ((thresholdTau α 1 r ε - ℓParam ρ ε) * ε) := by
      have heq :
          {ω | (thresholdTau α 1 r ε - ℓParam ρ ε) * ε ≤
              blockMaxLong Y (ℓParam ρ ε) (sParam ε) 0 ω} =
            {ω | (thresholdTau α 1 r ε - ℓParam ρ ε) * ε ≤
              sSup ((Y · ω) '' Set.Icc 0 (0 + ℓParam ρ ε))} := by
        ext ω; simp [blockMaxLong_apply, longInterval_def]
      rw [heq]
      have hlt : P.real {ω | (thresholdTau α 1 r ε - ℓParam ρ ε) * ε ≤
            sSup ((Y · ω) '' Set.Icc 0 (0 + ℓParam ρ ε))} /
          pickandsPiterbargRHS 1 1 α (ℓParam ρ ε)
            ((thresholdTau α 1 r ε - ℓParam ρ ε) * ε) < 2 := by
        linarith [(abs_lt.mp hrat).2]
      exact ((div_lt_iff₀ hrhs_pos).mp hlt).le
    linarith

/-- Negligibility of the short-separator event `P(E_3) → 0` as `ε → 0⁺`. -/
theorem tendsto_eventE3_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    {α : ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    (hloc : HasLocalCovExpansion ρ 1 1 α) (hdec : HasLogCovDecay ρ)
    (hα0 : 0 < α) (hα2 : α ≤ 2) (r : ℝ) :
    Tendsto (fun ε ↦
      P.real (eventE3 Y (ℓParam ρ ε) (sParam ε) (thresholdTau α 1 r ε)
        (cutoffSigma α 1 (RParam ρ) ε) ε)) (𝓝[>] 0) (𝓝 0) := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hbd : ∀ t : ℝ, |ρ t| ≤ 1 := fun t ↦
    (hY.abs_cov_le_cov_zero t).trans_eq (by simpa using hloc.cov_zero hα0)
  let a : ℝ → ℝ := fun ε ↦ ℓParam ρ ε + sParam ε
  let θ : ℝ → ℝ := fun ε ↦ thresholdTau α 1 r ε - a ε
  have ha_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < a ε := by
    filter_upwards [eventually_ℓParam_pos ρ, eventually_sParam_pos] with ε hℓ hs
    exact add_pos hℓ hs
  have ha_div_ℓ := tendsto_add_div_ℓParam ρ
  have ha_o_tau : Tendsto (fun ε ↦ a ε / thresholdTau α 1 r ε) (𝓝[>] 0) (𝓝 0) := by
    have hq := ha_div_ℓ.mul (tendsto_ℓParam_div_tau hdec hbd α r)
    rw [mul_zero] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_ℓParam_pos ρ] with ε hℓ
    exact div_mul_div_cancel₀ hℓ.ne'
  have hτa : Tendsto (fun ε ↦ thresholdTau α 1 r ε * a ε * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hq := ha_div_ℓ.mul (tendsto_tau_mul_ℓParam_mul_sq hdec hbd α r)
    rw [mul_zero] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_ℓParam_pos ρ] with ε hℓ
    dsimp only [a]
    field_simp [hℓ.ne']
  have hs_div_a : Tendsto (fun ε ↦ sParam ε / a ε) (𝓝[>] 0) (𝓝 0) := by
    have hq := (tendsto_sParam_div_ℓParam ρ).div ha_div_ℓ one_ne_zero
    rw [zero_div] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_ℓParam_pos ρ] with ε hℓ
    exact div_div_div_cancel_right₀ hℓ.ne' _ _
  have hθε : Tendsto (fun ε ↦ θ ε * ε) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun ε ↦ 1 - a ε / thresholdTau α 1 r ε) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ha_o_tau
    refine (h1.pos_mul_atTop zero_lt_one (tendsto_thresholdTau_mul α r)).congr' ?_
    filter_upwards [eventually_thresholdTau_pos α zero_lt_one r] with ε hτ
    dsimp only [θ]
    field_simp [hτ.ne']
  have h_scale : Tendsto (fun ε ↦ sParam ε * (θ ε * ε) ^ (2 / α)) (𝓝[>] 0) atTop :=
    tendsto_sParam_atTop.atTop_mul_atTop₀
      ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 2 / α)).comp hθε)
  have h_rhs :
      Tendsto (fun ε ↦ pickandsPiterbargRHS 1 1 α (sParam ε) (θ ε * ε)) (𝓝[>] 0) (𝓝 0) := by
    have ha_rhs := tendsto_rhs_shift_zero α r ha_o_tau hτa
    have hq := hs_div_a.mul ha_rhs
    rw [mul_zero] at hq
    refine hq.congr' ?_
    filter_upwards [ha_pos] with ε haε
    rw [pickandsPiterbargRHS_unit_eq_laplaceTailFun, pickandsPiterbargRHS_unit_eq_laplaceTailFun]
    dsimp only [θ]
    field_simp [haε.ne']
  have h_unif := eventually_pickands_uniform_bound hY hloc hdec hα0 hα2
    eventually_sParam_pos hθε h_scale h_rhs zero_lt_one
  have ha_o_θ : Tendsto (fun ε ↦ a ε / θ ε) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε ↦ 1 - a ε / thresholdTau α 1 r ε) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ha_o_tau
    have hq := ha_o_tau.div h1 one_ne_zero
    rw [zero_div] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_thresholdTau_pos α zero_lt_one r] with ε hτ
    dsimp only [Pi.div_apply, θ]
    field_simp [hτ.ne']
  have hθa : Tendsto (fun ε ↦ θ ε * a ε * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε ↦ 1 - a ε / thresholdTau α 1 r ε) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ha_o_tau
    have hq := h1.mul hτa
    rw [mul_zero] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_thresholdTau_pos α zero_lt_one r] with ε hτ
    dsimp only [θ]
    field_simp [hτ.ne']
  have hsum_asymp := laplace_sum_asymp α (θ := θ) (a := a) (b := fun _ ↦ 0) ha_pos hθε ha_o_θ hθa
  have hsh2 := laplaceTailFun_shift_asymp (2 / α - 2) (-1)
    (tendsto_thresholdTau_mul α r) ha_o_tau hτa
  let S_sum : ℝ → ℝ := fun ε ↦
    ∑' i : ℤ, if θ ε ≤ a ε * (i : ℝ) + 0 then
      ((a ε * (i : ℝ) + 0) * ε) ^ (2 / α - 1) *
        Real.exp (-((a ε * (i : ℝ) + 0) * ε) ^ 2 / 2)
    else 0
  have hupper_lim :
      Tendsto (fun ε ↦ 2 * pickandsPrefactor 1 α * sParam ε * S_sum ε) (𝓝[>] 0) (𝓝 0) := by
    have hprod := ((((hs_div_a.const_mul (2 * pickandsPrefactor 1 α)).mul hsum_asymp).mul
      hsh2).mul (tau_laplace_asymp α r))
    have hzero : 2 * pickandsPrefactor 1 α * 0 * 1 * 1 * Real.exp (-r) = 0 := by ring
    rw [hzero] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin, ha_pos, hθε.eventually (eventually_gt_atTop (0 : ℝ)),
      (tendsto_thresholdTau_mul α r).eventually (eventually_gt_atTop (0 : ℝ))] with
      ε hε haε hθε_pos hτε_pos
    have hε0 : 0 < ε := hε
    have hθlap : laplaceTailFun (2 / α - 2) (θ ε * ε) ≠ 0 :=
      (laplaceTailFun_pos (2 / α - 2) hθε_pos).ne'
    have hτlap : laplaceTailFun (2 / α - 2) (thresholdTau α 1 r ε * ε) ≠ 0 :=
      (laplaceTailFun_pos (2 / α - 2) hτε_pos).ne'
    have hθ_rew : (thresholdTau α 1 r ε + (-1) * a ε) * ε = θ ε * ε := by dsimp only [θ]; ring
    have h1 :
        (a ε * ε)⁻¹ * (θ ε * ε) ^ (2 / α - 2) * Real.exp (-(θ ε * ε) ^ 2 / 2) =
          (a ε * ε)⁻¹ * laplaceTailFun (2 / α - 2) (θ ε * ε) := by
      rw [laplaceTailFun_apply, neg_div, mul_assoc]
    have h2 :
        ε⁻¹ * (thresholdTau α 1 r ε * ε) ^ (2 / α - 2) *
            Real.exp (-(thresholdTau α 1 r ε * ε) ^ 2 / 2) =
          ε⁻¹ * laplaceTailFun (2 / α - 2) (thresholdTau α 1 r ε * ε) := by
      rw [laplaceTailFun_apply, neg_div, mul_assoc]
    dsimp only [S_sum]
    rw [hθ_rew, h1, h2]
    set L1 : ℝ := laplaceTailFun (2 / α - 2) (θ ε * ε)
    set L2 : ℝ := laplaceTailFun (2 / α - 2) (thresholdTau α 1 r ε * ε)
    set S0 : ℝ :=
      ∑' i : ℤ, if θ ε ≤ a ε * (i : ℝ) + 0 then
        ((a ε * (i : ℝ) + 0) * ε) ^ (2 / α - 1) *
          Real.exp (-((a ε * (i : ℝ) + 0) * ε) ^ 2 / 2)
      else 0
    field_simp [hε0.ne', haε.ne', hθlap, hτlap]
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hupper_lim
  filter_upwards [self_mem_nhdsWithin, eventually_ℓParam_pos ρ, eventually_sParam_pos,
    hθε.eventually (eventually_gt_atTop (0 : ℝ)), h_unif] with ε hε hℓ hs hθε_pos hunif
  have hℓs : 0 < a ε := add_pos hℓ hs
  have hfin_le :
      P.real (eventE3 Y (ℓParam ρ ε) (sParam ε) (thresholdTau α 1 r ε)
        (cutoffSigma α 1 (RParam ρ) ε) ε) ≤
        ∑ i ∈ finsetI3 (ℓParam ρ ε) (sParam ε) (thresholdTau α 1 r ε)
            (cutoffSigma α 1 (RParam ρ) ε),
          P.real {ω | a ε * (i : ℝ) * ε ≤ blockMaxShort Y (ℓParam ρ ε) (sParam ε) i ω} := by
    rw [eventE3_def]
    exact measureReal_biUnion_finset_le _ _
  have hterm : ∀ i ∈ finsetI3 (ℓParam ρ ε) (sParam ε) (thresholdTau α 1 r ε)
      (cutoffSigma α 1 (RParam ρ) ε),
      P.real {ω | a ε * (i : ℝ) * ε ≤ blockMaxShort Y (ℓParam ρ ε) (sParam ε) i ω} ≤
        2 * pickandsPrefactor 1 α * sParam ε *
          (if θ ε ≤ a ε * (i : ℝ) + 0 then
            ((a ε * (i : ℝ) + 0) * ε) ^ (2 / α - 1) *
              Real.exp (-((a ε * (i : ℝ) + 0) * ε) ^ 2 / 2)
          else 0) := by
    intro i hi
    have hi_mem := (mem_finsetI3_iff hℓs).mp hi
    have hge_θ : θ ε ≤ a ε * (i : ℝ) := by dsimp only [θ, a]; linarith [hi_mem.1]
    have hx_ge : θ ε * ε ≤ a ε * (i : ℝ) * ε := mul_le_mul_of_nonneg_right hge_θ hε.le
    have hx_pos : 0 < a ε * (i : ℝ) * ε := lt_of_lt_of_le hθε_pos hx_ge
    have hrat := hunif (a ε * (i : ℝ) + ℓParam ρ ε) (a ε * (i : ℝ) * ε) hx_ge
    have hrhs_pos := pickandsPiterbargRHS_pos zero_lt_one zero_lt_one hα0 hα2 hs hx_pos
    have hset :
        {ω | a ε * (i : ℝ) * ε ≤ blockMaxShort Y (ℓParam ρ ε) (sParam ε) i ω} =
          {ω | a ε * (i : ℝ) * ε ≤
            sSup ((Y · ω) '' Set.Icc (a ε * (i : ℝ) + ℓParam ρ ε)
              (a ε * (i : ℝ) + ℓParam ρ ε + sParam ε))} := by
      ext ω
      simp only [mem_ofPred_eq, blockMaxShort_apply, shortInterval_def]
      have hend : (ℓParam ρ ε + sParam ε) * ((i : ℝ) + 1) =
          a ε * (i : ℝ) + ℓParam ρ ε + sParam ε := by dsimp only [a]; ring
      rw [hend]
    rw [hset]
    have hlt : P.real {ω | a ε * (i : ℝ) * ε ≤
          sSup ((Y · ω) '' Set.Icc (a ε * (i : ℝ) + ℓParam ρ ε)
            (a ε * (i : ℝ) + ℓParam ρ ε + sParam ε))} /
        pickandsPiterbargRHS 1 1 α (sParam ε) (a ε * (i : ℝ) * ε) < 2 := by
      linarith [(abs_lt.mp hrat).2]
    refine ((div_lt_iff₀ hrhs_pos).mp hlt).le.trans_eq ?_
    rw [add_zero, pickandsPiterbargRHS_unit_eq_laplaceTailFun, laplaceTailFun_apply, neg_div]
    simp only [hge_θ, ↓reduceIte]
    ring
  have hsum_le :
      (∑ i ∈ finsetI3 (ℓParam ρ ε) (sParam ε) (thresholdTau α 1 r ε)
          (cutoffSigma α 1 (RParam ρ) ε),
        (if θ ε ≤ a ε * (i : ℝ) + 0 then
          ((a ε * (i : ℝ) + 0) * ε) ^ (2 / α - 1) *
            Real.exp (-((a ε * (i : ℝ) + 0) * ε) ^ 2 / 2)
        else 0)) ≤ S_sum ε := by
    refine (summable_laplace_sum (2 / α - 1) (θ := θ ε) (a := a ε) (b := 0) hε hℓs).sum_le_tsum
      _ fun i _ ↦ ?_
    split_ifs with hcond
    · have hpos : 0 < (a ε * (i : ℝ) + 0) * ε :=
        lt_of_lt_of_le hθε_pos (mul_le_mul_of_nonneg_right hcond hε.le)
      exact mul_nonneg (Real.rpow_nonneg hpos.le _) (Real.exp_nonneg _)
    · exact le_rfl
  calc
    P.real (eventE3 Y (ℓParam ρ ε) (sParam ε) (thresholdTau α 1 r ε)
        (cutoffSigma α 1 (RParam ρ) ε) ε)
      ≤ ∑ i ∈ finsetI3 (ℓParam ρ ε) (sParam ε) (thresholdTau α 1 r ε)
          (cutoffSigma α 1 (RParam ρ) ε),
        2 * pickandsPrefactor 1 α * sParam ε *
          (if θ ε ≤ a ε * (i : ℝ) + 0 then
            ((a ε * (i : ℝ) + 0) * ε) ^ (2 / α - 1) *
              Real.exp (-((a ε * (i : ℝ) + 0) * ε) ^ 2 / 2)
          else 0) := hfin_le.trans (Finset.sum_le_sum hterm)
    _ = 2 * pickandsPrefactor 1 α * sParam ε *
        ∑ i ∈ finsetI3 (ℓParam ρ ε) (sParam ε) (thresholdTau α 1 r ε)
          (cutoffSigma α 1 (RParam ρ) ε),
        (if θ ε ≤ a ε * (i : ℝ) + 0 then
          ((a ε * (i : ℝ) + 0) * ε) ^ (2 / α - 1) *
            Real.exp (-((a ε * (i : ℝ) + 0) * ε) ^ 2 / 2)
        else 0) := by rw [← Finset.mul_sum]
    _ ≤ 2 * pickandsPrefactor 1 α * sParam ε * S_sum ε :=
        mul_le_mul_of_nonneg_left hsum_le
          (mul_nonneg (mul_nonneg (by norm_num) (pickandsPrefactor_pos zero_lt_one hα0 hα2).le)
            hs.le)

/-- Negligibility of the tail exit event `P(E_4) → 0` as `ε → 0⁺`. -/
theorem tendsto_eventE4_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    {α : ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    (hloc : HasLocalCovExpansion ρ 1 1 α) (hdec : HasLogCovDecay ρ)
    (hα0 : 0 < α) (hα2 : α ≤ 2) :
    Tendsto (fun ε ↦ P.real (eventE4 Y (cutoffSigma α 1 (RParam ρ) ε) ε)) (𝓝[>] 0) (𝓝 0) := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hbd : ∀ t : ℝ, |ρ t| ≤ 1 := fun t ↦
    (hY.abs_cov_le_cov_zero t).trans_eq (by simpa using hloc.cov_zero hα0)
  let σ : ℝ → ℝ := cutoffSigma α 1 (RParam ρ)
  have hR_top : Tendsto (RParam ρ) (𝓝[>] 0) atTop := tendsto_RParam_atTop hdec hbd
  have hσε : Tendsto (fun ε ↦ σ ε * ε) (𝓝[>] 0) atTop := tendsto_cutoffSigma_mul α hR_top
  have hσ_top : Tendsto σ (𝓝[>] 0) atTop := by
    refine ((sigma_asymp_tau_RParam α 0 ρ).pos_mul_atTop zero_lt_one
      (tendsto_thresholdTau_atTop α zero_lt_one 0)).congr' ?_
    filter_upwards [eventually_thresholdTau_pos α zero_lt_one 0] with ε hτ
    exact div_mul_cancel₀ _ hτ.ne'
  have h_scale : Tendsto (fun ε ↦ (1 : ℝ) * (σ ε * ε) ^ (2 / α)) (𝓝[>] 0) atTop := by
    simpa [one_mul, Function.comp_def] using
      (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 2 / α)).comp hσε
  have h_rhs : Tendsto (fun ε ↦ pickandsPiterbargRHS 1 1 α 1 (σ ε * ε)) (𝓝[>] 0) (𝓝 0) := by
    have h0 :=
      ((tendsto_laplaceTailFun_atTop (2 / α - 1)).comp hσε).const_mul (pickandsPrefactor 1 α)
    rw [mul_zero] at h0
    refine h0.congr fun ε ↦ ?_
    rw [pickandsPiterbargRHS_unit_eq_laplaceTailFun, mul_one]; rfl
  have h_unif := eventually_pickands_uniform_bound hY hloc hdec hα0 hα2
    (.of_forall fun _ ↦ zero_lt_one) hσε h_scale h_rhs zero_lt_one
  have ha_o : Tendsto (fun ε ↦ (1 : ℝ) / σ ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hσ_top
  have hθa : Tendsto (fun ε ↦ σ ε * 1 * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hprod := ((sigma_asymp_tau_RParam α 0 ρ).mul (tau_asymp_one α 0)).mul
      tendsto_mul_sqrt_neg_two_log_nhdsGT_zero
    have hzero : (1 : ℝ) * 1 * 0 = 0 := by norm_num
    rw [hzero] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin, eventually_thresholdTau_pos α zero_lt_one 0,
      tendsto_neg_log_nhdsGT_zero_bb.eventually (eventually_gt_atTop (0 : ℝ))] with ε hε hτ hL
    have hsq : Real.sqrt (-2 * Real.log ε) ≠ 0 :=
      (Real.sqrt_pos.mpr (by linarith)).ne'
    dsimp only [σ]
    rw [div_mul_div_cancel₀ hτ.ne', div_eq_mul_inv, mul_inv, inv_inv, mul_assoc,
      mul_assoc (ε : ℝ), mul_comm (ε : ℝ) (Real.sqrt (-2 * Real.log ε)),
      inv_mul_cancel_left₀ hsq]
    ring
  have hsum_asymp := laplace_sum_asymp α (θ := σ) (a := fun _ ↦ 1) (b := σ)
    (.of_forall fun _ ↦ zero_lt_one) hσε ha_o hθa
  let S_tail : ℝ → ℝ := fun ε ↦ ∑' j : ℕ, laplaceTailFun (2 / α - 1) ((σ ε + (j : ℝ)) * ε)
  have hupper_lim :
      Tendsto (fun ε ↦ 2 * pickandsPrefactor 1 α * S_tail ε) (𝓝[>] 0) (𝓝 0) := by
    have hprod := (hsum_asymp.const_mul (2 * pickandsPrefactor 1 α)).mul
      (sigma_laplace_tendsto_zero α hR_top)
    have hzero : 2 * pickandsPrefactor 1 α * 1 * 0 = 0 := by ring
    rw [hzero] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hσε.eventually (eventually_gt_atTop (0 : ℝ))] with
      ε hε hσε_pos
    have hε0 : 0 < ε := hε
    have hden : (ε⁻¹ * (σ ε * ε) ^ (2 / α - 2) * Real.exp (-(σ ε * ε) ^ 2 / 2)) ≠ 0 := by
      have hp : 0 < (σ ε * ε) ^ (2 / α - 2) := Real.rpow_pos_of_pos hσε_pos (2 / α - 2)
      positivity
    dsimp only [S_tail, σ]
    rw [tsum_laplaceTailFun_nat_eq_int, one_mul]
    exact mul_assoc (2 * pickandsPrefactor 1 α) _ _ |>.trans (congrArg _ (div_mul_cancel₀ _ hden))
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hupper_lim
  filter_upwards [self_mem_nhdsWithin, hσε.eventually (eventually_gt_atTop (0 : ℝ)), h_unif] with
    ε hε hσε_pos hunif
  have hε0 : 0 < ε := hε
  let B : ℕ → Set Ω :=
    fun j ↦ {ω | (σ ε + (j : ℝ)) * ε ≤ sSup ((Y · ω) '' Set.Icc (σ ε + (j : ℝ))
      (σ ε + (j : ℝ) + 1))}
  have hB_le : ∀ j : ℕ,
      P.real (B j) ≤
        2 * pickandsPrefactor 1 α * laplaceTailFun (2 / α - 1) ((σ ε + (j : ℝ)) * ε) := by
    intro j
    have hx_ge : σ ε * ε ≤ (σ ε + (j : ℝ)) * ε := by
      have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      nlinarith
    have hx_pos : 0 < (σ ε + (j : ℝ)) * ε := lt_of_lt_of_le hσε_pos hx_ge
    have hrat := hunif (σ ε + (j : ℝ)) ((σ ε + (j : ℝ)) * ε) hx_ge
    have hrhs_pos := pickandsPiterbargRHS_pos zero_lt_one zero_lt_one hα0 hα2 zero_lt_one hx_pos
    have hlt : P.real (B j) / pickandsPiterbargRHS 1 1 α 1 ((σ ε + (j : ℝ)) * ε) < 2 := by
      linarith [(abs_lt.mp hrat).2]
    refine ((div_lt_iff₀ hrhs_pos).mp hlt).le.trans_eq ?_
    rw [pickandsPiterbargRHS_unit_eq_laplaceTailFun, mul_one]
    ring
  have hdom_sum : Summable (fun j : ℕ ↦
      2 * pickandsPrefactor 1 α * laplaceTailFun (2 / α - 1) ((σ ε + (j : ℝ)) * ε)) :=
    (summable_laplaceTailFun_nat (2 / α - 1) (b := σ ε) hε0).mul_left (2 * pickandsPrefactor 1 α)
  have hB_sum : Summable (fun j : ℕ ↦ P.real (B j)) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hB_le hdom_sum
  have hsub : P.real (eventE4 Y (σ ε) ε) ≤ P.real (⋃ j : ℕ, B j) := by
    refine measureReal_mono_ae_of_prob (hY.ae_continuous.mono fun ω hcont hex ↦ ?_)
    obtain ⟨t, ht_gt, hYt⟩ := hex
    set j : ℕ := ⌊t - σ ε⌋₊
    have ht_mem : t ∈ Set.Icc (σ ε + (j : ℝ)) (σ ε + (j : ℝ) + 1) := by
      have h1 : (j : ℝ) ≤ t - σ ε := Nat.floor_le (sub_pos.mpr ht_gt).le
      have h2 : t - σ ε < (j : ℝ) + 1 := Nat.lt_floor_add_one (t - σ ε)
      exact ⟨by linarith, by linarith⟩
    have hbdd : BddAbove ((Y · ω) '' Set.Icc (σ ε + (j : ℝ)) (σ ε + (j : ℝ) + 1)) :=
      (isCompact_Icc.image_of_continuousOn hcont.continuousOn).bddAbove
    refine mem_iUnion.mpr ⟨j, ?_⟩
    have h1 : (σ ε + (j : ℝ)) * ε ≤ ε * t := by nlinarith [ht_mem.1]
    exact le_trans (le_trans h1 hYt) (le_csSup hbdd ⟨t, ht_mem, rfl⟩)
  calc
    P.real (eventE4 Y (σ ε) ε) ≤ P.real (⋃ j : ℕ, B j) := hsub
    _ ≤ ∑' j : ℕ, P.real (B j) := measureReal_iUnion_nat_le hB_sum
    _ ≤ ∑' j : ℕ, 2 * pickandsPrefactor 1 α *
          laplaceTailFun (2 / α - 1) ((σ ε + (j : ℝ)) * ε) :=
        hB_sum.tsum_le_tsum hB_le hdom_sum
    _ = 2 * pickandsPrefactor 1 α * S_tail ε := tsum_mul_left

end

end Papers.arxiv_2012_03222
