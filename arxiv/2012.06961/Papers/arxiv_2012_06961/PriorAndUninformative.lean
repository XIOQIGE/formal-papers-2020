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

public import Papers.arxiv_2012_06961.KnownDistribution
public import Papers.arxiv_2012_06961.LowerBounds

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.OptimalTransport.Coupling

/-!
# Prior-Estimate (`IGD(γ̂)`), Uninformative (`UGD`), and Wasserstein Deviation Analysis

Formalizes the data-driven prior-estimate setting (`WBNB_P`, `IGD(γ̂)`), the uninformative
non-stationary setting (`WBNB`, `UGD`), and the comparative and empirical Wasserstein deviation
properties for `arXiv:2012.06961`.

## Main declarations

* Prior-estimate `IGD(γ̂)`: `igdpDualStar`, `igdpAllocation`, `igdpDualStar_mem_box`,
  `isMinOn_dualL_igdpDualStar`, `isOptimalAllocation_igdpAllocation`, `igdpPolicy`,
  `prop_upperlemmawp1`, `igdp_upperlemmawp1`, `lemma_upperlemmawp2`, `norm_igdpPrice_le`,
  `expectedRegret_igdp_le`, `thm_uppertheorem1`, and `thm_uppertheorem1_O_max`.
* Uninformative `UGD`: `ugdGamma`, `ugdPolicy`, `lemma_upperlemma`, `expectedRegret_ugd_le`,
  `thm_uppertheorem`, and `thm_uppertheorem_O_max`.
* Wasserstein comparisons and empirical union bound: `psiDeviation`, `egOneDist`, `egTwoDist`,
  `egOne`, `egTwo`, `wbnb_egOne_le`, `tvDist_egOne_first_second`, `tv_wbnb_egOne_eq`,
  `psiDeviation_egOne_egTwo_ge`, and `prob_wbdb_le_sqrt_of_pointwise`.

## Source correspondence

Formalizes Section 4 (Algorithm `IGD(γ̂)`, Lemma `\ref{upperlemmawp2}`, Theorem
`\ref{uppertheorem1}`), Appendix B (Lemma `\ref{upperlemmawp1}` and proofs of Section 4),
Section 5 (`UGD` / Algorithm `\ref{alg:SOAWOP}`, Theorem `\ref{uppertheorem}`), Appendix C (Lemma
`\ref{upperlemma}` and proof of Theorem `\ref{uppertheorem}`), and Section 6.3 of
`arXiv:2012.06961`.

## Formalization Notes

Inherits `ZeroActionNonneg f` (`f(0; θ) ≥ 0`) from `Model` and `KnownDistribution`, and selects the
prior-estimate optimal budget allocation via `exists_dualL_minimizer_and_optimalAllocation`
(handling non-differentiable points of the prior dual objective).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2012_06961

/-! ### 1. Section 4 (`WBNB_P`): Prior-Estimate `IGD(γ̂)` Policy and Regret Bounds -/

section PriorIGD

variable {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  {X : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Θ → ℝ}
  {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {q : ℝ} {c : Fin m → ℝ}

/-- Dual optimal multiplier `p̂* ∈ [0, q]^m` minimizing the prior-estimate dual objective
`dualL X f g c Phat` over the nonnegative orthant. -/
noncomputable def igdpDualStar (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f)
    (hc : ∀ i, 0 ≤ c i) (Phat : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (Phat t)] :
    Fin m → ℝ :=
  Classical.choose (exists_dualL_minimizer_and_optimalAllocation h hf0 hc Phat)

/-- Prior-estimate optimal budget allocation `γ̂ : Fin T → Fin m → ℝ` corresponding to
`igdpDualStar`. -/
noncomputable def igdpAllocation (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f)
    (hc : ∀ i, 0 ≤ c i) (Phat : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (Phat t)] :
    Fin T → Fin m → ℝ :=
  Classical.choose
    (Classical.choose_spec (exists_dualL_minimizer_and_optimalAllocation h hf0 hc Phat))

/-- Every coordinate of `igdpDualStar` lies in `[0, q]`. -/
theorem igdpDualStar_mem_box (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f)
    (hc : ∀ i, 0 ≤ c i) (Phat : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (Phat t)]
    (i : Fin m) :
    igdpDualStar h hf0 hc Phat i ∈ Icc 0 q :=
  (Classical.choose_spec
    (Classical.choose_spec (exists_dualL_minimizer_and_optimalAllocation h hf0 hc Phat))).1 i

/-- `igdpDualStar` globally minimizes `dualL X f g c Phat` over the nonnegative orthant. -/
theorem isMinOn_dualL_igdpDualStar (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f)
    (hc : ∀ i, 0 ≤ c i) (Phat : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (Phat t)] :
    IsMinOn (dualL X f g c Phat) {p | ∀ i, 0 ≤ p i} (igdpDualStar h hf0 hc Phat) :=
  (Classical.choose_spec
    (Classical.choose_spec (exists_dualL_minimizer_and_optimalAllocation h hf0 hc Phat))).2.1

/-- `igdpAllocation` satisfies `IsOptimalAllocation` relative to `Phat` and `igdpDualStar`. -/
theorem isOptimalAllocation_igdpAllocation (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f)
    (hc : ∀ i, 0 ≤ c i) (Phat : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (Phat t)] :
    IsOptimalAllocation X f g c Phat
      (igdpDualStar h hf0 hc Phat) (igdpAllocation h hf0 hc Phat) :=
  (Classical.choose_spec
    (Classical.choose_spec (exists_dualL_minimizer_and_optimalAllocation h hf0 hc Phat))).2.2

/-- Prior-estimate causal policy `IGD(γ̂)` driven by `igdpAllocation`. -/
noncomputable def igdpPolicy (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f)
    (hc : ∀ i, 0 ≤ c i) (Phat : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (Phat t)] :
    CausalPolicy X g c (T := T) :=
  igdPolicy h hc (igdpAllocation h hf0 hc Phat)

lemma igdpPolicy_def (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f)
    (hc : ∀ i, 0 ≤ c i) (Phat : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (Phat t)] :
    igdpPolicy h hf0 hc Phat = igdPolicy h hc (igdpAllocation h hf0 hc Phat) := by rfl

omit [MetricSpace Θ] [BorelSpace Θ] in
/-- **Lemma `upperlemmawp1`** (general form): for any optimal prior budget allocation `γHat`
relative to `pHatStar`, `pHatStar` minimizes every decomposed prior dual function `L̂_t` over
`ℝ^m_{\ge 0}`, and `L̂(pHatStar) = ∑ t, L̂_t(pHatStar)`. -/
theorem prop_upperlemmawp1 {Phat : Fin T → Measure Θ} {pHatStar : Fin m → ℝ}
    {γHat : Fin T → Fin m → ℝ}
    (hγHat : IsOptimalAllocation X f g c Phat pHatStar γHat) :
    (∀ t : Fin T, IsMinOn (dualLt X f g (γHat t) (Phat t)) {p | ∀ i, 0 ≤ p i} pHatStar) ∧
    dualL X f g c Phat pHatStar = ∑ t : Fin T, dualLt X f g (γHat t) (Phat t) pHatStar :=
  ⟨hγHat.isMinOn_dualLt, hγHat.dualL_eq_sum_dualLt⟩

/-- **Lemma `upperlemmawp1`** specialized to the canonical pair `igdpDualStar` and
`igdpAllocation`. -/
theorem igdp_upperlemmawp1 (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f)
    (hc : ∀ i, 0 ≤ c i) (Phat : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (Phat t)] :
    (∀ t : Fin T, IsMinOn (dualLt X f g (igdpAllocation h hf0 hc Phat t) (Phat t))
      {p | ∀ i, 0 ≤ p i} (igdpDualStar h hf0 hc Phat)) ∧
    dualL X f g c Phat (igdpDualStar h hf0 hc Phat) =
      ∑ t : Fin T, dualLt X f g (igdpAllocation h hf0 hc Phat t) (Phat t)
        (igdpDualStar h hf0 hc Phat) :=
  prop_upperlemmawp1 (isOptimalAllocation_igdpAllocation h hf0 hc Phat)

omit [BorelSpace Θ] in
/-- **Lemma `upperlemmawp2`**: for any optimal prior allocation `γHat`, the dual prices
generated by `IGD(γHat)` satisfy `‖p_n‖_∞ ≤ q + 1` at every step. -/
theorem lemma_upperlemmawp2 (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f)
    (c : Fin m → ℝ) (hT : 1 ≤ T)
    {Phat : Fin T → Measure Θ} {pHatStar : Fin m → ℝ} {γHat : Fin T → Fin m → ℝ}
    (hγHat : IsOptimalAllocation X f g c Phat pHatStar γHat)
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (hxSel_opt : ∀ p θ, f (xSel p θ) θ - ∑ i : Fin m, p i * g (xSel p θ) θ i = dualH X f g p θ)
    (n : ℕ) (H : Fin T → Θ) :
    ‖igdPrice g c γHat xSel n H‖ ≤ q + 1 :=
  norm_igdPrice_le h hf0 c hγHat.gamma_nonneg hT hxSel_mem hxSel_opt n H

/-- Dual price `ℓ_∞` norm bound `‖p_n‖_∞ ≤ q + 1` specialized to `igdpAllocation` and
`canonicalArgmaxSel`. -/
theorem norm_igdpPrice_le (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f)
    (hc : ∀ i, 0 ≤ c i) (hT : 1 ≤ T)
    (Phat : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (Phat t)]
    (n : ℕ) (H : Fin T → Θ) :
    ‖igdPrice g c (igdpAllocation h hf0 hc Phat) (canonicalArgmaxSel h) n H‖ ≤ q + 1 :=
  lemma_upperlemmawp2 h hf0 c hT (isOptimalAllocation_igdpAllocation h hf0 hc Phat)
    (canonicalArgmaxSel_mem_X h) (canonicalArgmaxSel_opt h) n H

private lemma wbdb_nonneg {T : ℕ} {Θ' : Type*} [MetricSpace Θ'] [MeasurableSpace Θ']
    (P Phat : Fin T → Measure Θ') : 0 ≤ wbdb P Phat := by
  rw [wbdb_def]
  exact Finset.sum_nonneg fun t _ ↦ wDist_nonneg (P t) (Phat t)

/-- Explicit expected regret bound for `IGD(γHat)` under any `pHatStar ∈ [0, q]^m` and optimal
prior allocation `γHat`. -/
theorem expectedRegret_igdPolicy_prior_le (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f)
    (hc : ∀ i, 0 ≤ c i) (P Phat : Fin T → Measure Θ)
    [∀ t, IsProbabilityMeasure (P t)] [∀ t, IsProbabilityMeasure (Phat t)]
    {pHatStar : Fin m → ℝ} (hpHatStar_box : ∀ i, pHatStar i ∈ Icc 0 q)
    {γHat : Fin T → Fin m → ℝ} (hγHat : IsOptimalAllocation X f g c Phat pHatStar γHat) :
    expectedRegret X f g c P (igdPolicy h hc γHat) ≤
      ((m : ℝ) / 2 + (m : ℝ) * q * (q + 1)) * Real.sqrt (T : ℝ) + q * (m : ℝ) +
        2 * (q + 1) * ((m : ℝ) + 1) * wbdb P Phat := by
  rcases Nat.eq_zero_or_pos T with rfl | hT_pos
  · rw [expectedRegret_eq_zero_of_T_eq_zero h hc P]
    have hq_nn : 0 ≤ q := h.q_pos.le
    have hwb_nn : 0 ≤ wbdb P Phat := wbdb_nonneg P Phat
    positivity
  · rw [expectedRegret_eq_sub h hc P, igdPolicy_act]
    have hq_nn : 0 ≤ q := h.q_pos.le
    have hm1_nn : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    have hmax_q : max 1 q ≤ q + 1 := max_le (by linarith) (by linarith)
    have hmax_q1 : max 1 (q + 1) = q + 1 := max_eq_right (by linarith)
    have hopt_le : ∫ H, offlineOptVal X f g c H ∂(Measure.pi P) ≤
        dualL X f g c Phat pHatStar + (q + 1) * ((m : ℝ) + 1) * wbdb P Phat := by
      have hweak := expected_offlineOptVal_le_dualL h hc P (fun i ↦ (hpHatStar_box i).1)
      have hdiff : dualL X f g c P pHatStar - dualL X f g c Phat pHatStar ≤
          (q + 1) * ((m : ℝ) + 1) * wbdb P Phat := by
        rw [dualL_def, dualL_def, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        calc ∑ t : Fin T, (dualLQ X f g (P t) pHatStar - dualLQ X f g (Phat t) pHatStar)
            ≤ ∑ t : Fin T, max 1 q * ((m : ℝ) + 1) * wDist (P t) (Phat t) :=
              Finset.sum_le_sum fun t _ ↦
                (le_abs_self _).trans (abs_dualLQ_sub_le_wDist h (P t) (Phat t) hpHatStar_box)
          _ ≤ ∑ t : Fin T, (q + 1) * ((m : ℝ) + 1) * wDist (P t) (Phat t) :=
              Finset.sum_le_sum fun t _ ↦ by
                gcongr
                exact wDist_nonneg (P t) (Phat t)
          _ = (q + 1) * ((m : ℝ) + 1) * wbdb P Phat := by
              rw [← Finset.mul_sum, wbdb_def]
      linarith
    obtain ⟨hmin_t, hdec⟩ := prop_upperlemmawp1 hγHat
    have hper_t : ∀ t : Fin T,
        dualLt X f g (γHat t) (Phat t) pHatStar ≤
          (∫ H, dualLt X f g (γHat t) (P t)
            (igdPrice g c γHat (canonicalArgmaxSel h) t.1 H) ∂(Measure.pi P)) +
            (q + 1) * ((m : ℝ) + 1) * wDist (P t) (Phat t) := fun t ↦ by
      have hpt : ∀ H : Fin T → Θ,
          dualLt X f g (γHat t) (Phat t) pHatStar ≤
            dualLt X f g (γHat t) (P t) (igdPrice g c γHat (canonicalArgmaxSel h) t.1 H) +
              (q + 1) * ((m : ℝ) + 1) * wDist (P t) (Phat t) := fun H ↦ by
        let p : Fin m → ℝ := igdPrice g c γHat (canonicalArgmaxSel h) t.1 H
        have hp_box : ∀ i : Fin m, p i ∈ Icc 0 (q + 1) := fun i ↦
          ⟨igdPrice_nonneg t.1 H i,
           igd_price_bound h hf0 c hγHat.gamma_nonneg hT_pos
             (canonicalArgmaxSel_mem_X h) (canonicalArgmaxSel_opt h) t.1 H i⟩
        have h1 : dualLt X f g (γHat t) (Phat t) pHatStar ≤
            dualLt X f g (γHat t) (Phat t) p :=
          hmin_t t (fun i ↦ (hp_box i).1)
        have h2 := abs_dualLQ_sub_le_wDist h (Phat t) (P t) hp_box
        rw [hmax_q1, wDist_comm h (Phat t) (P t)] at h2
        have h2' : dualLt X f g (γHat t) (Phat t) p - dualLt X f g (γHat t) (P t) p ≤
            (q + 1) * ((m : ℝ) + 1) * wDist (P t) (Phat t) := by
          have hsub : dualLt X f g (γHat t) (Phat t) p - dualLt X f g (γHat t) (P t) p =
              dualLQ X f g (Phat t) p - dualLQ X f g (P t) p := by
            rw [dualLt_def, dualLt_def]; ring
          rw [hsub]
          exact (le_abs_self _).trans h2
        change dualLt X f g (γHat t) (Phat t) pHatStar ≤
          dualLt X f g (γHat t) (P t) p + (q + 1) * ((m : ℝ) + 1) * wDist (P t) (Phat t)
        linarith
      have hint := integral_mono (integrable_const _)
        ((integrable_dualLt_igdPrice h c P γHat
          (measurable_canonicalArgmaxSel h) (canonicalArgmaxSel_mem_X h) t).add
          (integrable_const ((q + 1) * ((m : ℝ) + 1) * wDist (P t) (Phat t))))
        hpt
      dsimp only [Pi.add_apply] at hint
      rw [integral_add
        (integrable_dualLt_igdPrice h c P γHat
          (measurable_canonicalArgmaxSel h) (canonicalArgmaxSel_mem_X h) t)
        (integrable_const _)] at hint
      simpa using hint
    have hsum_t : dualL X f g c Phat pHatStar ≤
        (∑ t : Fin T, ∫ H, dualLt X f g (γHat t) (P t)
          (igdPrice g c γHat (canonicalArgmaxSel h) t.1 H) ∂(Measure.pi P)) +
          (q + 1) * ((m : ℝ) + 1) * wbdb P Phat := by
      rw [hdec]
      calc ∑ t : Fin T, dualLt X f g (γHat t) (Phat t) pHatStar
          ≤ ∑ t : Fin T,
              ((∫ H, dualLt X f g (γHat t) (P t)
                (igdPrice g c γHat (canonicalArgmaxSel h) t.1 H) ∂(Measure.pi P)) +
                (q + 1) * ((m : ℝ) + 1) * wDist (P t) (Phat t)) :=
            Finset.sum_le_sum fun t _ ↦ hper_t t
        _ = (∑ t : Fin T, ∫ H, dualLt X f g (γHat t) (P t)
              (igdPrice g c γHat (canonicalArgmaxSel h) t.1 H) ∂(Measure.pi P)) +
              (q + 1) * ((m : ℝ) + 1) * wbdb P Phat := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, wbdb_def]
    have hmaster := igd_expected_sub_dualLt_le_of_le_one h hf0 hc hT_pos P
      hγHat.gamma_nonneg hγHat.gamma_le_one hγHat.sum_gamma_le
      (measurable_canonicalArgmaxSel h) (canonicalArgmaxSel_mem_X h) (canonicalArgmaxSel_opt h)
    linarith

/-- Explicit expected regret bound for `igdpPolicy` in terms of the Wasserstein deviation
`wbdb P Phat`. -/
theorem expectedRegret_igdp_le (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f)
    (hc : ∀ i, 0 ≤ c i) (P Phat : Fin T → Measure Θ)
    [∀ t, IsProbabilityMeasure (P t)] [∀ t, IsProbabilityMeasure (Phat t)] :
    expectedRegret X f g c P (igdpPolicy h hf0 hc Phat) ≤
      ((m : ℝ) / 2 + (m : ℝ) * q * (q + 1)) * Real.sqrt (T : ℝ) + q * (m : ℝ) +
        2 * (q + 1) * ((m : ℝ) + 1) * wbdb P Phat := by
  rw [igdpPolicy_def]
  exact expectedRegret_igdPolicy_prior_le h hf0 hc P Phat
    (igdpDualStar_mem_box h hf0 hc Phat) (isOptimalAllocation_igdpAllocation h hf0 hc Phat)

/-- **Theorem `uppertheorem1`** (explicit worst-case bound over `Ξ_P(W_T)`): for every `W_T ≥ 0`,
`igdpPolicy` achieves worst-case regret over `ambiguitySetPrior Phat W_T` at most
`(m / 2 + m q (q + 1)) √T + q m + 2 (q + 1) (m + 1) W_T`. -/
theorem thm_uppertheorem1 (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f)
    (hc : ∀ i, 0 ≤ c i) (Phat : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (Phat t)]
    {WT : ℝ} (hWT : 0 ≤ WT) :
    worstCaseRegret X f g c (ambiguitySetPrior Phat WT) (igdpPolicy h hf0 hc Phat) ≤
      ((m : ℝ) / 2 + (m : ℝ) * q * (q + 1)) * Real.sqrt (T : ℝ) + q * (m : ℝ) +
        2 * (q + 1) * ((m : ℝ) + 1) * WT := by
  have hne : (ambiguitySetPrior Phat WT).Nonempty := by
    refine ⟨Phat, mem_ambiguitySetPrior_iff.mpr ⟨fun _ ↦ inferInstance, ?_⟩⟩
    rw [wbdb_def]
    simpa [wDist_self h] using hWT
  refine worstCaseRegret_le hne fun P hP ↦ ?_
  rcases mem_ambiguitySetPrior_iff.mp hP with ⟨hP_prob, hP_wbdb⟩
  have hreg := expectedRegret_igdp_le h hf0 hc P Phat
  have hcoef : 0 ≤ 2 * (q + 1) * ((m : ℝ) + 1) := by
    have := h.q_pos.le
    positivity
  exact hreg.trans (by gcongr)

/-- **Theorem `uppertheorem1`** (asymptotic `O(max(√T, W_T))` form): there exists `C > 0`
depending only on `(m, q)` such that for all `T ≥ 1`, `c ≥ 0`, `Phat`, and `W_T ≥ 0`, the
worst-case regret of `igdpPolicy` over `ambiguitySetPrior Phat W_T` is at most
`C * max (√T) W_T`. -/
theorem thm_uppertheorem1_O_max (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : ℕ), 1 ≤ T →
        ∀ (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i)
          (Phat : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (Phat t)]
          (WT : ℝ), 0 ≤ WT →
          worstCaseRegret X f g c (ambiguitySetPrior Phat WT) (igdpPolicy h hf0 hc Phat) ≤
            C * max (Real.sqrt (T : ℝ)) WT := by
  let C₁ : ℝ := (m : ℝ) / 2 + (m : ℝ) * q * (q + 1) + q * (m : ℝ)
  let C₂ : ℝ := 2 * (q + 1) * ((m : ℝ) + 1)
  have hC₁_nn : 0 ≤ C₁ := by
    have := h.q_pos.le
    positivity
  have hC₂_pos : 0 < C₂ := by
    have := h.q_pos
    positivity
  refine ⟨C₁ + C₂, by linarith, fun T hT c hc Phat _ WT hWT ↦ ?_⟩
  have hwc := thm_uppertheorem1 h hf0 hc Phat hWT
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (T : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hT)
  have hqm : q * (m : ℝ) ≤ q * (m : ℝ) * Real.sqrt (T : ℝ) := by
    have hnn : 0 ≤ q * (m : ℝ) := mul_nonneg h.q_pos.le (Nat.cast_nonneg m)
    nlinarith
  have hle1 : ((m : ℝ) / 2 + (m : ℝ) * q * (q + 1)) * Real.sqrt (T : ℝ) + q * (m : ℝ) +
      2 * (q + 1) * ((m : ℝ) + 1) * WT ≤
      C₁ * Real.sqrt (T : ℝ) + C₂ * WT := by
    dsimp only [C₁, C₂]
    linarith
  have hle2 : C₁ * Real.sqrt (T : ℝ) + C₂ * WT ≤
      (C₁ + C₂) * max (Real.sqrt (T : ℝ)) WT := by
    have h1 := mul_le_mul_of_nonneg_left (le_max_left (Real.sqrt (T : ℝ)) WT) hC₁_nn
    have h2 := mul_le_mul_of_nonneg_left (le_max_right (Real.sqrt (T : ℝ)) WT) hC₂_pos.le
    linarith
  exact hwc.trans (hle1.trans hle2)

end PriorIGD

/-! ### 2. Section 5 (`WBNB`): Uninformative Gradient Descent (`UGD`) and Regret Bounds -/

section UninformativeUGD

variable {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  {X : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Θ → ℝ}
  {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {q : ℝ} {c : Fin m → ℝ}

/-- Uniform per-period budget allocation `γ_t = c / T` used by Uninformative Gradient Descent
(`UGD`, Algorithm `\ref{alg:SOAWOP}`). -/
noncomputable def ugdGamma {m : ℕ} (c : Fin m → ℝ) (T : ℕ) : Fin T → Fin m → ℝ :=
  fun _ i ↦ c i / (T : ℝ)

lemma ugdGamma_def {m : ℕ} (c : Fin m → ℝ) (T : ℕ) :
    ugdGamma c T = fun _ i ↦ c i / (T : ℝ) := by rfl

@[simp]
lemma ugdGamma_apply {m : ℕ} (c : Fin m → ℝ) (T : ℕ) (t : Fin T) (i : Fin m) :
    ugdGamma c T t i = c i / (T : ℝ) := by rfl

/-- Uninformative Gradient Descent causal online policy `UGD := IGD(c / T)`. -/
noncomputable def ugdPolicy (h : AssumptionOne X f g q) (hc : ∀ i, 0 ≤ c i) :
    CausalPolicy X g c (T := T) :=
  igdPolicy h hc (ugdGamma c T)

lemma ugdPolicy_def (h : AssumptionOne X f g q) (hc : ∀ i, 0 ≤ c i) :
    ugdPolicy (T := T) h hc = igdPolicy h hc (ugdGamma c T) := by rfl

omit [MeasurableSpace Θ] [BorelSpace Θ] in
/-- **Lemma `upperlemma`** (Appendix C): for every `n : ℕ` and trajectory `H`, the dual price
maintained by `UGD` satisfies `‖p_n‖_∞ ≤ q + 1`. -/
theorem lemma_upperlemma (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f)
    (hc : ∀ i, 0 ≤ c i) (hT : 1 ≤ T)
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (hxSel_opt : ∀ p θ, f (xSel p θ) θ - ∑ i : Fin m, p i * g (xSel p θ) θ i = dualH X f g p θ)
    (n : ℕ) (H : Fin T → Θ) :
    ‖igdPrice g c (ugdGamma c T) xSel n H‖ ≤ q + 1 :=
  norm_igdPrice_le h hf0 c (fun _ i ↦ div_nonneg (hc i) (Nat.cast_nonneg T)) hT
    hxSel_mem hxSel_opt n H

private lemma dualL_eq_dualL_uniformMixture (h : AssumptionOne X f g q) (hT : 1 ≤ T)
    (c : Fin m → ℝ) (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)] (p : Fin m → ℝ) :
    dualL X f g c P p = dualL X f g c (fun _ : Fin T ↦ uniformMixture P) p := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [dualL_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    dualLQ_uniformMixture h P p]
  rw [← mul_assoc, mul_inv_cancel₀ hT_ne, one_mul]

omit [MetricSpace Θ] [BorelSpace Θ] in
private lemma dualL_const_eq_sum_dualLt_ugd (hT : 1 ≤ T) (c : Fin m → ℝ)
    (Q : Measure Θ) (p : Fin m → ℝ) :
    dualL X f g c (fun _ : Fin T ↦ Q) p = ∑ t : Fin T, dualLt X f g (ugdGamma c T t) Q p := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [dualL_def, dualLt_def, ugdGamma_apply, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hT_ne]

private lemma wbnb_nonneg {T : ℕ} {Θ' : Type*} [MetricSpace Θ'] [MeasurableSpace Θ']
    (P : Fin T → Measure Θ') : 0 ≤ wbnb P := by
  rw [wbnb_def]
  exact Finset.sum_nonneg fun t _ ↦ wDist_nonneg (P t) (uniformMixture P)

/-- Explicit expected regret bound for `ugdPolicy` in terms of the Wasserstein-based
non-stationarity budget `wbnb P`. -/
theorem expectedRegret_ugd_le (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f)
    (hc : ∀ i, 0 ≤ c i) (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)] :
    expectedRegret X f g c P (ugdPolicy h hc) ≤
      ((m : ℝ) / 2 + (m : ℝ) * q * (q + 1)) * Real.sqrt (T : ℝ) + q * (m : ℝ) +
        (q + 1) * ((m : ℝ) + 1) * wbnb P := by
  rcases Nat.eq_zero_or_pos T with rfl | hT_pos
  · rw [expectedRegret_eq_zero_of_T_eq_zero h hc P]
    have hq_nn : 0 ≤ q := h.q_pos.le
    have hwb_nn : 0 ≤ wbnb P := wbnb_nonneg P
    positivity
  · rw [ugdPolicy_def, expectedRegret_eq_sub h hc P, igdPolicy_act]
    let Pbar : Measure Θ := uniformMixture P
    have hPbar : IsProbabilityMeasure Pbar := isProbabilityMeasure_uniformMixture hT_pos P
    obtain ⟨pBarStar, hpBar_box, hpBar_min⟩ :=
      exists_dualL_minimizer_in_box h hf0 hc (fun _ : Fin T ↦ Pbar)
    have hT_pos_real : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
    have hT_ne : (T : ℝ) ≠ 0 := hT_pos_real.ne'
    have hopt_le : ∫ H, offlineOptVal X f g c H ∂(Measure.pi P) ≤
        ∑ t : Fin T, dualLt X f g (ugdGamma c T t) Pbar pBarStar := by
      calc ∫ H, offlineOptVal X f g c H ∂(Measure.pi P)
          ≤ dualL X f g c P pBarStar :=
            expected_offlineOptVal_le_dualL h hc P (fun i ↦ (hpBar_box i).1)
        _ = dualL X f g c (fun _ : Fin T ↦ Pbar) pBarStar :=
            dualL_eq_dualL_uniformMixture h hT_pos c P pBarStar
        _ = ∑ t : Fin T, dualLt X f g (ugdGamma c T t) Pbar pBarStar :=
            dualL_const_eq_sum_dualLt_ugd hT_pos c Pbar pBarStar
    have hmin_lt : ∀ (t : Fin T) {p : Fin m → ℝ}, (∀ i, 0 ≤ p i) →
        dualLt X f g (ugdGamma c T t) Pbar pBarStar ≤
          dualLt X f g (ugdGamma c T t) Pbar p := fun t p hp ↦ by
      have hconst : ∀ s : Fin T, dualLt X f g (ugdGamma c T s) Pbar pBarStar =
          dualLt X f g (ugdGamma c T t) Pbar pBarStar := fun s ↦ by
        simp only [dualLt_def, ugdGamma_apply]
      have hconst' : ∀ s : Fin T, dualLt X f g (ugdGamma c T s) Pbar p =
          dualLt X f g (ugdGamma c T t) Pbar p := fun s ↦ by
        simp only [dualLt_def, ugdGamma_apply]
      have hmul : (T : ℝ) * dualLt X f g (ugdGamma c T t) Pbar pBarStar ≤
          (T : ℝ) * dualLt X f g (ugdGamma c T t) Pbar p := by
        calc (T : ℝ) * dualLt X f g (ugdGamma c T t) Pbar pBarStar
            = ∑ s : Fin T, dualLt X f g (ugdGamma c T s) Pbar pBarStar := by
              simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = dualL X f g c (fun _ : Fin T ↦ Pbar) pBarStar :=
              (dualL_const_eq_sum_dualLt_ugd hT_pos c Pbar pBarStar).symm
          _ ≤ dualL X f g c (fun _ : Fin T ↦ Pbar) p := hpBar_min p hp
          _ = ∑ s : Fin T, dualLt X f g (ugdGamma c T s) Pbar p :=
              dualL_const_eq_sum_dualLt_ugd hT_pos c Pbar p
          _ = (T : ℝ) * dualLt X f g (ugdGamma c T t) Pbar p := by
              simp_rw [hconst', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_mul_le_mul_left hmul hT_pos_real
    have hmax_q1 : max 1 (q + 1) = q + 1 := max_eq_right (by linarith [h.q_pos])
    have hper_t : ∀ t : Fin T,
        dualLt X f g (ugdGamma c T t) Pbar pBarStar ≤
          (∫ H, dualLt X f g (ugdGamma c T t) (P t)
            (igdPrice g c (ugdGamma c T) (canonicalArgmaxSel h) t.1 H) ∂(Measure.pi P)) +
            (q + 1) * ((m : ℝ) + 1) * wDist (P t) Pbar := fun t ↦ by
      have hpt : ∀ H : Fin T → Θ,
          dualLt X f g (ugdGamma c T t) Pbar pBarStar ≤
            dualLt X f g (ugdGamma c T t) (P t)
              (igdPrice g c (ugdGamma c T) (canonicalArgmaxSel h) t.1 H) +
              (q + 1) * ((m : ℝ) + 1) * wDist (P t) Pbar := fun H ↦ by
        let p : Fin m → ℝ := igdPrice g c (ugdGamma c T) (canonicalArgmaxSel h) t.1 H
        have hp_box : ∀ i : Fin m, p i ∈ Icc 0 (q + 1) := fun i ↦
          ⟨igdPrice_nonneg t.1 H i,
           igd_price_bound h hf0 c (fun _ j ↦ div_nonneg (hc j) (Nat.cast_nonneg T)) hT_pos
             (canonicalArgmaxSel_mem_X h) (canonicalArgmaxSel_opt h) t.1 H i⟩
        have h1 := hmin_lt t (fun i ↦ (hp_box i).1)
        have h2 := abs_dualLQ_sub_le_wDist h Pbar (P t) hp_box
        rw [hmax_q1, wDist_comm h Pbar (P t)] at h2
        have h2' : dualLt X f g (ugdGamma c T t) Pbar p -
              dualLt X f g (ugdGamma c T t) (P t) p ≤
            (q + 1) * ((m : ℝ) + 1) * wDist (P t) Pbar := by
          have hsub : dualLt X f g (ugdGamma c T t) Pbar p -
                dualLt X f g (ugdGamma c T t) (P t) p =
              dualLQ X f g Pbar p - dualLQ X f g (P t) p := by
            rw [dualLt_def, dualLt_def]; ring
          rw [hsub]
          exact (le_abs_self _).trans h2
        change dualLt X f g (ugdGamma c T t) Pbar pBarStar ≤
          dualLt X f g (ugdGamma c T t) (P t) p + (q + 1) * ((m : ℝ) + 1) * wDist (P t) Pbar
        linarith
      have hint := integral_mono (integrable_const _)
        ((integrable_dualLt_igdPrice h c P (ugdGamma c T)
          (measurable_canonicalArgmaxSel h) (canonicalArgmaxSel_mem_X h) t).add
          (integrable_const ((q + 1) * ((m : ℝ) + 1) * wDist (P t) Pbar)))
        hpt
      dsimp only [Pi.add_apply] at hint
      rw [integral_add
        (integrable_dualLt_igdPrice h c P (ugdGamma c T)
          (measurable_canonicalArgmaxSel h) (canonicalArgmaxSel_mem_X h) t)
        (integrable_const _)] at hint
      simpa using hint
    have hsum_t : ∑ t : Fin T, dualLt X f g (ugdGamma c T t) Pbar pBarStar ≤
        (∑ t : Fin T, ∫ H, dualLt X f g (ugdGamma c T t) (P t)
          (igdPrice g c (ugdGamma c T) (canonicalArgmaxSel h) t.1 H) ∂(Measure.pi P)) +
          (q + 1) * ((m : ℝ) + 1) * wbnb P := by
      calc ∑ t : Fin T, dualLt X f g (ugdGamma c T t) Pbar pBarStar
          ≤ ∑ t : Fin T,
              ((∫ H, dualLt X f g (ugdGamma c T t) (P t)
                (igdPrice g c (ugdGamma c T) (canonicalArgmaxSel h) t.1 H) ∂(Measure.pi P)) +
                (q + 1) * ((m : ℝ) + 1) * wDist (P t) Pbar) :=
            Finset.sum_le_sum fun t _ ↦ hper_t t
        _ = (∑ t : Fin T, ∫ H, dualLt X f g (ugdGamma c T t) (P t)
              (igdPrice g c (ugdGamma c T) (canonicalArgmaxSel h) t.1 H) ∂(Measure.pi P)) +
              (q + 1) * ((m : ℝ) + 1) * wbnb P := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, wbnb_def]
    have hγ_nn : ∀ t i, 0 ≤ ugdGamma c T t i := fun _ i ↦
      div_nonneg (hc i) (Nat.cast_nonneg T)
    have hγ_cap : ∀ i : Fin m, ∑ t : Fin T, ugdGamma c T t i ≤ c i := fun i ↦ by
      simp only [ugdGamma_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [mul_div_cancel₀ _ hT_ne]
    have hγ_bound : ∀ i : Fin m,
        (∀ t : Fin T, ugdGamma c T t i ≤ 1) ∨ (∀ t : Fin T, 1 ≤ ugdGamma c T t i) := fun i ↦ by
      rcases le_total (c i / (T : ℝ)) 1 with hle | hge
      · exact Or.inl fun _ ↦ hle
      · exact Or.inr fun _ ↦ hge
    have hmaster := igd_expected_sub_dualLt_le h hf0 hc hT_pos P hγ_nn hγ_cap hγ_bound
      (measurable_canonicalArgmaxSel h) (canonicalArgmaxSel_mem_X h) (canonicalArgmaxSel_opt h)
    linarith

/-- **Theorem `uppertheorem`** (explicit worst-case bound over `Ξ_U(W_T)`): for every `W_T ≥ 0`,
`ugdPolicy` achieves worst-case regret over `ambiguitySetUninf W_T` at most
`(m / 2 + m q (q + 1)) √T + q m + (q + 1) (m + 1) W_T`. -/
theorem thm_uppertheorem (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f)
    (hc : ∀ i, 0 ≤ c i) {WT : ℝ} (hWT : 0 ≤ WT) :
    worstCaseRegret X f g c (ambiguitySetUninf (T := T) (Θ := Θ) WT) (ugdPolicy h hc) ≤
      ((m : ℝ) / 2 + (m : ℝ) * q * (q + 1)) * Real.sqrt (T : ℝ) + q * (m : ℝ) +
        (q + 1) * ((m : ℝ) + 1) * WT := by
  by_cases hne : (ambiguitySetUninf (T := T) (Θ := Θ) WT).Nonempty
  · refine worstCaseRegret_le hne fun P hP ↦ ?_
    rcases mem_ambiguitySetUninf_iff.mp hP with ⟨hP_prob, hP_wbnb⟩
    have hreg := expectedRegret_ugd_le h hf0 hc P
    have hcoef : 0 ≤ (q + 1) * ((m : ℝ) + 1) := by
      have := h.q_pos.le
      positivity
    exact hreg.trans (by gcongr)
  · have hempty : ambiguitySetUninf (T := T) (Θ := Θ) WT = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hne
    rw [worstCaseRegret_def, hempty, Set.image_empty, Real.sSup_empty]
    have hq_nn : 0 ≤ q := h.q_pos.le
    positivity

/-- **Theorem `uppertheorem`** (asymptotic `O(max(√T, W_T))` form): there exists `C > 0`
depending only on `(m, q)` such that for all `T ≥ 1`, `c ≥ 0`, and `W_T ≥ 0`, the worst-case
regret of `ugdPolicy` over `ambiguitySetUninf W_T` is at most `C * max (√T) W_T`. -/
theorem thm_uppertheorem_O_max (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : ℕ), 1 ≤ T →
        ∀ (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i) (WT : ℝ), 0 ≤ WT →
          worstCaseRegret X f g c (ambiguitySetUninf (T := T) (Θ := Θ) WT) (ugdPolicy h hc) ≤
            C * max (Real.sqrt (T : ℝ)) WT := by
  let C₁ : ℝ := (m : ℝ) / 2 + (m : ℝ) * q * (q + 1) + q * (m : ℝ)
  let C₂ : ℝ := (q + 1) * ((m : ℝ) + 1)
  have hC₁_nn : 0 ≤ C₁ := by
    have := h.q_pos.le
    positivity
  have hC₂_pos : 0 < C₂ := by
    have := h.q_pos
    positivity
  refine ⟨C₁ + C₂, by linarith, fun T hT c hc WT hWT ↦ ?_⟩
  have hwc := thm_uppertheorem (T := T) (Θ := Θ) h hf0 hc hWT
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (T : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hT)
  have hqm : q * (m : ℝ) ≤ q * (m : ℝ) * Real.sqrt (T : ℝ) := by
    have hnn : 0 ≤ q * (m : ℝ) := mul_nonneg h.q_pos.le (Nat.cast_nonneg m)
    nlinarith
  have hle1 : ((m : ℝ) / 2 + (m : ℝ) * q * (q + 1)) * Real.sqrt (T : ℝ) + q * (m : ℝ) +
      (q + 1) * ((m : ℝ) + 1) * WT ≤
      C₁ * Real.sqrt (T : ℝ) + C₂ * WT := by
    dsimp only [C₁, C₂]
    linarith
  have hle2 : C₁ * Real.sqrt (T : ℝ) + C₂ * WT ≤
      (C₁ + C₂) * max (Real.sqrt (T : ℝ)) WT := by
    have h1 := mul_le_mul_of_nonneg_left (le_max_left (Real.sqrt (T : ℝ)) WT) hC₁_nn
    have h2 := mul_le_mul_of_nonneg_left (le_max_right (Real.sqrt (T : ℝ)) WT) hC₂_pos.le
    linarith
  exact hwc.trans (hle1.trans hle2)

end UninformativeUGD

/-! ### 3. Section 6.3 (`sec:WassersteinWBNB`): Wasserstein Deviation vs. TV and `Ψ`,
and Empirical Union Bound -/

section WassersteinComparison

/-- Expectation-discrepancy deviation measure `Ψ(P, Phat)` comparing two distribution profiles
across measurable decision rules `x : Θ → X` in Euclidean norm, scaled by `1 / (m + 1)`. -/
noncomputable def psiDeviation {k m T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (X : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → Θ → ℝ)
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ)
    (P Phat : Fin T → Measure Θ) : ℝ :=
  (1 / ((m : ℝ) + 1)) *
    sSup {r : ℝ | ∃ x : Θ → Fin k → ℝ, Measurable x ∧ (∀ θ, x θ ∈ X) ∧
      r = Real.sqrt
        ((∑ t : Fin T, ((∫ θ, f (x θ) θ ∂(P t)) - ∫ θ, f (x θ) θ ∂(Phat t))) ^ 2 +
          ∑ i : Fin m, (∑ t : Fin T,
            ((∫ θ, g (x θ) θ i ∂(P t)) - ∫ θ, g (x θ) θ i ∂(Phat t))) ^ 2)}

lemma psiDeviation_def {k m T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (X : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → Θ → ℝ)
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ)
    (P Phat : Fin T → Measure Θ) :
    psiDeviation X f g P Phat =
      (1 / ((m : ℝ) + 1)) *
        sSup {r : ℝ | ∃ x : Θ → Fin k → ℝ, Measurable x ∧ (∀ θ, x θ ∈ X) ∧
          r = Real.sqrt
            ((∑ t : Fin T, ((∫ θ, f (x θ) θ ∂(P t)) - ∫ θ, f (x θ) θ ∂(Phat t))) ^ 2 +
              ∑ i : Fin m, (∑ t : Fin T,
                ((∫ θ, g (x θ) θ i ∂(P t)) - ∫ θ, g (x θ) θ i ∂(Phat t))) ^ 2)} := by rfl

/-- `psiDeviation` is always nonnegative. -/
theorem psiDeviation_nonneg {k m T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (X : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → Θ → ℝ)
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ)
    (P Phat : Fin T → Measure Θ) :
    0 ≤ psiDeviation X f g P Phat := by
  rw [psiDeviation_def]
  refine mul_nonneg (by positivity) (Real.sSup_nonneg ?_)
  rintro r ⟨_, _, _, rfl⟩
  exact Real.sqrt_nonneg _

private lemma abs_integral_f_le_one {k m : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    {X : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Θ → ℝ} {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {q : ℝ}
    (h : AssumptionOne X f g q) (Q : Measure Θ) [IsProbabilityMeasure Q]
    {x : Θ → Fin k → ℝ} (hx_mem : ∀ θ, x θ ∈ X) :
    |∫ θ, f (x θ) θ ∂Q| ≤ 1 := by
  by_cases hint : Integrable (fun θ ↦ f (x θ) θ) Q
  · calc |∫ θ, f (x θ) θ ∂Q| ≤ ∫ θ, |f (x θ) θ| ∂Q := abs_integral_le_integral_abs
      _ ≤ ∫ _θ, (1 : ℝ) ∂Q :=
          integral_mono hint.abs (integrable_const (1 : ℝ)) fun θ ↦ h.abs_f_le_one _ (hx_mem θ) θ
      _ = 1 := by simp
  · rw [integral_undef hint, abs_zero]
    exact zero_le_one

private lemma abs_integral_g_le_one {k m : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    {X : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Θ → ℝ} {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {q : ℝ}
    (h : AssumptionOne X f g q) (Q : Measure Θ) [IsProbabilityMeasure Q]
    {x : Θ → Fin k → ℝ} (hx_mem : ∀ θ, x θ ∈ X) (i : Fin m) :
    |∫ θ, g (x θ) θ i ∂Q| ≤ 1 := by
  by_cases hint : Integrable (fun θ ↦ g (x θ) θ i) Q
  · calc |∫ θ, g (x θ) θ i ∂Q| ≤ ∫ θ, |g (x θ) θ i| ∂Q := abs_integral_le_integral_abs
      _ ≤ ∫ _θ, (1 : ℝ) ∂Q :=
          integral_mono hint.abs (integrable_const (1 : ℝ)) fun θ ↦ by
            rw [abs_of_nonneg (h.g_nonneg _ (hx_mem θ) θ i)]
            exact h.g_le_one _ (hx_mem θ) θ i
      _ = 1 := by simp
  · rw [integral_undef hint, abs_zero]
    exact zero_le_one

/-- Any measurable map `x : Θ → X` yields a lower bound on `psiDeviation`. -/
theorem le_psiDeviation {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    {X : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Θ → ℝ}
    {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {q : ℝ}
    (h : AssumptionOne X f g q) (P Phat : Fin T → Measure Θ)
    [∀ t, IsProbabilityMeasure (P t)] [∀ t, IsProbabilityMeasure (Phat t)]
    {x : Θ → Fin k → ℝ} (hx_meas : Measurable x) (hx_mem : ∀ θ, x θ ∈ X) :
    (1 / ((m : ℝ) + 1)) *
      Real.sqrt
        ((∑ t : Fin T, ((∫ θ, f (x θ) θ ∂(P t)) - ∫ θ, f (x θ) θ ∂(Phat t))) ^ 2 +
          ∑ i : Fin m, (∑ t : Fin T,
            ((∫ θ, g (x θ) θ i ∂(P t)) - ∫ θ, g (x θ) θ i ∂(Phat t))) ^ 2) ≤
      psiDeviation X f g P Phat := by
  have hbdd : BddAbove {r : ℝ | ∃ y : Θ → Fin k → ℝ, Measurable y ∧ (∀ θ, y θ ∈ X) ∧
      r = Real.sqrt
        ((∑ t : Fin T, ((∫ θ, f (y θ) θ ∂(P t)) - ∫ θ, f (y θ) θ ∂(Phat t))) ^ 2 +
          ∑ i : Fin m, (∑ t : Fin T,
            ((∫ θ, g (y θ) θ i ∂(P t)) - ∫ θ, g (y θ) θ i ∂(Phat t))) ^ 2)} := by
    refine ⟨Real.sqrt (((m : ℝ) + 1) * (2 * (T : ℝ)) ^ 2), ?_⟩
    rintro _ ⟨y, _, hy_mem, rfl⟩
    refine Real.sqrt_le_sqrt ?_
    have hdf : (∑ t : Fin T, ((∫ θ, f (y θ) θ ∂(P t)) - ∫ θ, f (y θ) θ ∂(Phat t))) ^ 2 ≤
        (2 * (T : ℝ)) ^ 2 := by
      have habs : |∑ t : Fin T, ((∫ θ, f (y θ) θ ∂(P t)) - ∫ θ, f (y θ) θ ∂(Phat t))| ≤
          2 * (T : ℝ) := by
        calc |∑ t : Fin T, ((∫ θ, f (y θ) θ ∂(P t)) - ∫ θ, f (y θ) θ ∂(Phat t))|
            ≤ ∑ t : Fin T, |(∫ θ, f (y θ) θ ∂(P t)) - ∫ θ, f (y θ) θ ∂(Phat t)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ t : Fin T, (|∫ θ, f (y θ) θ ∂(P t)| + |∫ θ, f (y θ) θ ∂(Phat t)|) :=
              Finset.sum_le_sum fun t _ ↦ abs_sub _ _
          _ ≤ ∑ _t : Fin T, ((1 : ℝ) + 1) :=
              Finset.sum_le_sum fun t _ ↦
                add_le_add (abs_integral_f_le_one h (P t) hy_mem)
                  (abs_integral_f_le_one h (Phat t) hy_mem)
          _ = 2 * (T : ℝ) := by simp; ring
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hdg : ∀ i : Fin m,
        (∑ t : Fin T, ((∫ θ, g (y θ) θ i ∂(P t)) - ∫ θ, g (y θ) θ i ∂(Phat t))) ^ 2 ≤
          (2 * (T : ℝ)) ^ 2 := fun i ↦ by
      have habs : |∑ t : Fin T, ((∫ θ, g (y θ) θ i ∂(P t)) - ∫ θ, g (y θ) θ i ∂(Phat t))| ≤
          2 * (T : ℝ) := by
        calc |∑ t : Fin T, ((∫ θ, g (y θ) θ i ∂(P t)) - ∫ θ, g (y θ) θ i ∂(Phat t))|
            ≤ ∑ t : Fin T, |(∫ θ, g (y θ) θ i ∂(P t)) - ∫ θ, g (y θ) θ i ∂(Phat t)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ t : Fin T, (|∫ θ, g (y θ) θ i ∂(P t)| + |∫ θ, g (y θ) θ i ∂(Phat t)|) :=
              Finset.sum_le_sum fun t _ ↦ abs_sub _ _
          _ ≤ ∑ _t : Fin T, ((1 : ℝ) + 1) :=
              Finset.sum_le_sum fun t _ ↦
                add_le_add (abs_integral_g_le_one h (P t) hy_mem i)
                  (abs_integral_g_le_one h (Phat t) hy_mem i)
          _ = 2 * (T : ℝ) := by simp; ring
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsum : ∑ i : Fin m,
        (∑ t : Fin T, ((∫ θ, g (y θ) θ i ∂(P t)) - ∫ θ, g (y θ) θ i ∂(Phat t))) ^ 2 ≤
        (m : ℝ) * (2 * (T : ℝ)) ^ 2 := by
      calc ∑ i : Fin m,
            (∑ t : Fin T, ((∫ θ, g (y θ) θ i ∂(P t)) - ∫ θ, g (y θ) θ i ∂(Phat t))) ^ 2
          ≤ ∑ _i : Fin m, (2 * (T : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ ↦ hdg i
        _ = (m : ℝ) * (2 * (T : ℝ)) ^ 2 := by simp
    linarith
  rw [psiDeviation_def]
  exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨x, hx_meas, hx_mem, rfl⟩) (by positivity)

/-! #### Example `(eg1)` and `(eg2)`: Sensitivity of `WBNB` vs. Total Variation and `Ψ` -/

private lemma egClamp_bounds (κ : ℝ) :
    0 ≤ max (0 : ℝ) (min (1 / 2) (κ / 2)) ∧ max (0 : ℝ) (min (1 / 2) (κ / 2)) ≤ 1 / 2 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Second-half Dirac distribution `δ_{1/2 + κ/2}` (clamped to `[0, 1]`) for example `(eg1)`. -/
noncomputable def egOneDist (κ : ℝ) : Measure (Set.Icc (0 : ℝ) 1) :=
  Measure.dirac ⟨1 / 2 + max (0 : ℝ) (min (1 / 2) (κ / 2)),
    by constructor <;> linarith [egClamp_bounds κ]⟩

lemma egOneDist_def (κ : ℝ) :
    egOneDist κ = Measure.dirac ⟨1 / 2 + max (0 : ℝ) (min (1 / 2) (κ / 2)),
      by constructor <;> linarith [egClamp_bounds κ]⟩ := by rfl

/-- Second-half Dirac distribution `δ_{1/2 - κ/2}` (clamped to `[0, 1]`) for example `(eg2)`. -/
noncomputable def egTwoDist (κ : ℝ) : Measure (Set.Icc (0 : ℝ) 1) :=
  Measure.dirac ⟨1 / 2 - max (0 : ℝ) (min (1 / 2) (κ / 2)),
    by constructor <;> linarith [egClamp_bounds κ]⟩

lemma egTwoDist_def (κ : ℝ) :
    egTwoDist κ = Measure.dirac ⟨1 / 2 - max (0 : ℝ) (min (1 / 2) (κ / 2)),
      by constructor <;> linarith [egClamp_bounds κ]⟩ := by rfl

/-- Distribution profile for example `(eg1)`: `δ_{1/2}` on the first half `t < ⌊T / 2⌋` and
`egOneDist κ` (`δ_{1/2 + κ/2}`) on the second half. -/
noncomputable def egOne (T : ℕ) (κ : ℝ) : Fin T → Measure (Set.Icc (0 : ℝ) 1) :=
  fun t ↦ if t.1 < T / 2 then Measure.dirac thetaMid else egOneDist κ

lemma egOne_def (T : ℕ) (κ : ℝ) :
    egOne T κ = fun t ↦ if t.1 < T / 2 then Measure.dirac thetaMid else egOneDist κ := by rfl

@[simp]
lemma egOne_apply (T : ℕ) (κ : ℝ) (t : Fin T) :
    egOne T κ t = if t.1 < T / 2 then Measure.dirac thetaMid else egOneDist κ := by rfl

/-- Distribution profile for example `(eg2)`: `δ_{1/2}` on the first half `t < ⌊T / 2⌋` and
`egTwoDist κ` (`δ_{1/2 - κ/2}`) on the second half. -/
noncomputable def egTwo (T : ℕ) (κ : ℝ) : Fin T → Measure (Set.Icc (0 : ℝ) 1) :=
  fun t ↦ if t.1 < T / 2 then Measure.dirac thetaMid else egTwoDist κ

lemma egTwo_def (T : ℕ) (κ : ℝ) :
    egTwo T κ = fun t ↦ if t.1 < T / 2 then Measure.dirac thetaMid else egTwoDist κ := by rfl

@[simp]
lemma egTwo_apply (T : ℕ) (κ : ℝ) (t : Fin T) :
    egTwo T κ t = if t.1 < T / 2 then Measure.dirac thetaMid else egTwoDist κ := by rfl

lemma isProbabilityMeasure_egOneDist (κ : ℝ) : IsProbabilityMeasure (egOneDist κ) := by
  rw [egOneDist_def]; exact Measure.dirac.isProbabilityMeasure

lemma isProbabilityMeasure_egTwoDist (κ : ℝ) : IsProbabilityMeasure (egTwoDist κ) := by
  rw [egTwoDist_def]; exact Measure.dirac.isProbabilityMeasure

lemma isProbabilityMeasure_egOne (T : ℕ) (κ : ℝ) (t : Fin T) :
    IsProbabilityMeasure (egOne T κ t) := by
  rw [egOne_apply]
  split_ifs
  · exact Measure.dirac.isProbabilityMeasure
  · exact isProbabilityMeasure_egOneDist κ

lemma isProbabilityMeasure_egTwo (T : ℕ) (κ : ℝ) (t : Fin T) :
    IsProbabilityMeasure (egTwo T κ t) := by
  rw [egTwo_apply]
  split_ifs
  · exact Measure.dirac.isProbabilityMeasure
  · exact isProbabilityMeasure_egTwoDist κ

private lemma egOneDist_eq_dirac {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 1) :
    egOneDist κ = Measure.dirac ⟨1 / 2 + κ / 2, by constructor <;> linarith [hκ.1, hκ.2]⟩ := by
  rw [egOneDist_def]
  congr 1
  ext
  simp only
  have h1 : min (1 / 2 : ℝ) (κ / 2) = κ / 2 := min_eq_right (by linarith [hκ.2])
  have h2 : max (0 : ℝ) (κ / 2) = κ / 2 := max_eq_right (by linarith [hκ.1])
  rw [h1, h2]

private lemma egTwoDist_eq_dirac {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 1) :
    egTwoDist κ = Measure.dirac ⟨1 / 2 - κ / 2, by constructor <;> linarith [hκ.1, hκ.2]⟩ := by
  rw [egTwoDist_def]
  congr 1
  ext
  simp only
  have h1 : min (1 / 2 : ℝ) (κ / 2) = κ / 2 := min_eq_right (by linarith [hκ.2])
  have h2 : max (0 : ℝ) (κ / 2) = κ / 2 := max_eq_right (by linarith [hκ.1])
  rw [h1, h2]

private lemma card_fin_lt_half_eq (T : ℕ) :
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

private lemma card_fin_not_lt_half_eq (T : ℕ) :
    (Finset.univ.filter fun t : Fin T ↦ ¬ (t.1 < T / 2)).card = T - T / 2 := by
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (p := fun t : Fin T ↦ t.1 < T / 2)
  rw [card_fin_lt_half_eq, Finset.card_univ, Fintype.card_fin] at hpart
  omega

private lemma wDist_dirac_uniformMixture_dirac_le' {T : ℕ} (hT : 0 < T)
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

/-- For example `(eg1)` with `κ ∈ (0, 1)` and `2 ≤ T`, the Wasserstein non-stationarity budget
scales linearly in `κ`: `wbnb (egOne T κ) ≤ κ * T / 4`. -/
theorem wbnb_egOne_le {T : ℕ} (hT : 2 ≤ T) {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 1) :
    wbnb (egOne T κ) ≤ κ * (T : ℝ) / 4 := by
  let θ₁ : Set.Icc (0 : ℝ) 1 :=
    ⟨1 / 2 + κ / 2, by constructor <;> linarith [hκ.1, hκ.2]⟩
  let H : Fin T → Set.Icc (0 : ℝ) 1 := fun t ↦ if t.1 < T / 2 then thetaMid else θ₁
  have hpath : egOne T κ = fun t ↦ Measure.dirac (H t) := by
    ext t s hs
    simp only [egOne_apply, H]
    split_ifs
    · rfl
    · rw [egOneDist_eq_dirac hκ]
  have hdist : dist θ₁ thetaMid = κ / 2 := by
    rw [Subtype.dist_eq, Real.dist_eq, thetaMid_coe]
    have hsub : (1 / 2 + κ / 2) - 1 / 2 = κ / 2 := by ring
    change |(1 / 2 + κ / 2) - 1 / 2| = κ / 2
    rw [hsub, abs_of_nonneg (by linarith [hκ.1])]
  let n₁ : ℕ := T / 2
  let n₂ : ℕ := T - T / 2
  have hn12 : (n₁ : ℝ) + (n₂ : ℝ) = (T : ℝ) := by
    have : n₁ + n₂ = T := Nat.add_sub_of_le (Nat.div_le_self T 2)
    exact_mod_cast this
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hterm : ∀ t : Fin T,
      wDist (Measure.dirac (H t)) (uniformMixture fun s ↦ Measure.dirac (H s)) ≤
        (T : ℝ)⁻¹ * (if t.1 < T / 2 then (n₂ : ℝ) * (κ / 2) else (n₁ : ℝ) * (κ / 2)) := fun t ↦ by
    refine (wDist_dirac_uniformMixture_dirac_le' (by omega) H (H t)).trans_eq ?_
    congr 1
    dsimp only [H]
    split_ifs
    · have hsum : ∑ s : Fin T, dist thetaMid (if s.1 < T / 2 then thetaMid else θ₁) =
          ∑ s : Fin T, if s.1 < T / 2 then (0 : ℝ) else κ / 2 := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        split_ifs
        · exact dist_self _
        · rw [dist_comm, hdist]
      rw [hsum, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
        card_fin_not_lt_half_eq]
    · have hsum : ∑ s : Fin T, dist θ₁ (if s.1 < T / 2 then thetaMid else θ₁) =
          ∑ s : Fin T, if s.1 < T / 2 then κ / 2 else (0 : ℝ) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        split_ifs
        · exact hdist
        · exact dist_self _
      rw [hsum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        card_fin_lt_half_eq]
  rw [hpath, wbnb_def]
  have hsum_le : ∑ t : Fin T,
      wDist (Measure.dirac (H t)) (uniformMixture fun s ↦ Measure.dirac (H s)) ≤
      (2 * (n₁ : ℝ) * (n₂ : ℝ) / (T : ℝ)) * (κ / 2) := by
    calc ∑ t : Fin T,
          wDist (Measure.dirac (H t)) (uniformMixture fun s ↦ Measure.dirac (H s))
        ≤ ∑ t : Fin T, (T : ℝ)⁻¹ *
            (if t.1 < T / 2 then (n₂ : ℝ) * (κ / 2) else (n₁ : ℝ) * (κ / 2)) :=
          Finset.sum_le_sum fun t _ ↦ hterm t
      _ = (T : ℝ)⁻¹ * ((n₁ : ℝ) * ((n₂ : ℝ) * (κ / 2)) +
            (n₂ : ℝ) * ((n₁ : ℝ) * (κ / 2))) := by
          rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
            card_fin_lt_half_eq, card_fin_not_lt_half_eq, nsmul_eq_mul, nsmul_eq_mul]
      _ = (2 * (n₁ : ℝ) * (n₂ : ℝ) / (T : ℝ)) * (κ / 2) := by ring
  have hquad : 2 * (n₁ : ℝ) * (n₂ : ℝ) / (T : ℝ) ≤ (T : ℝ) / 2 := by
    rw [div_le_div_iff₀ hT_pos (by norm_num)]
    nlinarith [sq_nonneg ((n₁ : ℝ) - (n₂ : ℝ))]
  calc ∑ t : Fin T, wDist (Measure.dirac (H t)) (uniformMixture fun s ↦ Measure.dirac (H s))
      ≤ (2 * (n₁ : ℝ) * (n₂ : ℝ) / (T : ℝ)) * (κ / 2) := hsum_le
    _ ≤ ((T : ℝ) / 2) * (κ / 2) :=
        mul_le_mul_of_nonneg_right hquad (by linarith [hκ.1])
    _ = κ * (T : ℝ) / 4 := by ring

/-- In example `(eg1)`, for any `κ ∈ (0, 1)`, the total variation distance between any first-half
distribution (`t₁ < ⌊T / 2⌋`) and second-half distribution (`⌊T / 2⌋ ≤ t₂`) equals `2`
(corresponding to probabilistic `TV = 1`), independent of `κ`. -/
theorem tvDist_egOne_first_second {T : ℕ} {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 1)
    {t₁ t₂ : Fin T} (ht₁ : t₁.1 < T / 2) (ht₂ : T / 2 ≤ t₂.1) :
    MeasureTheory.tvDist (egOne T κ t₁) (egOne T κ t₂) = 2 := by
  have ht₂' : ¬ t₂.1 < T / 2 := not_lt.mpr ht₂
  simp only [egOne_apply, ht₁, ht₂', ↓reduceIte, egOneDist_eq_dirac hκ]
  let θ₁ : Set.Icc (0 : ℝ) 1 :=
    ⟨1 / 2 + κ / 2, by constructor <;> linarith [hκ.1, hκ.2]⟩
  have hne : thetaMid ≠ θ₁ := by
    intro heq
    have hval : (thetaMid : ℝ) = (θ₁ : ℝ) := congrArg Subtype.val heq
    rw [thetaMid_coe] at hval
    change (1 / 2 : ℝ) = 1 / 2 + κ / 2 at hval
    linarith [hκ.1]
  have hmut : Measure.dirac thetaMid ⟂ₘ Measure.dirac θ₁ :=
    ⟨{θ₁}, MeasurableSet.singleton θ₁, by simp [hne], by simp⟩
  rw [MeasureTheory.tvDist_of_mutuallySingular hmut]
  norm_num

private lemma tvDist_dirac_half_mix {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {a b : α} (hab : a ≠ b) :
    MeasureTheory.tvDist (Measure.dirac a)
        ((2 : ℝ≥0∞)⁻¹ • Measure.dirac a + (2 : ℝ≥0∞)⁻¹ • Measure.dirac b) = 1 := by
  let μ : Measure α := Measure.dirac a
  let ν : Measure α := (2 : ℝ≥0∞)⁻¹ • Measure.dirac a + (2 : ℝ≥0∞)⁻¹ • Measure.dirac b
  have : IsFiniteMeasure μ := inferInstance
  have : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.inv_lt_top.mpr (by norm_num),
      ENNReal.inv_lt_top.mpr (by norm_num)⟩
  have h_hahn : IsHahnDecomposition μ ν ({a}ᶜ) := by
    refine ⟨(MeasurableSet.singleton a).compl, ?_, ?_⟩
    · rw [Measure.le_iff]
      intro s hs
      rw [Measure.restrict_apply hs,
        Measure.dirac_apply' a (hs.inter (MeasurableSet.singleton a).compl)]
      have hnot : a ∉ s ∩ ({a} : Set α)ᶜ := fun h ↦ h.2 rfl
      simp [hnot]
    · rw [compl_compl, Measure.le_iff]
      intro s hs
      rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
      simp only [μ, ν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases ha : a ∈ s
      · have ha1 : a ∈ s ∩ {a} := ⟨ha, rfl⟩
        have hb0 : b ∉ s ∩ {a} := fun h ↦ hab.symm h.2
        rw [Measure.dirac_apply' a (hs.inter (MeasurableSet.singleton a)),
          Measure.dirac_apply' b (hs.inter (MeasurableSet.singleton a)),
          Set.indicator_of_mem ha1, Set.indicator_of_notMem hb0, Pi.one_apply, mul_one, mul_zero,
          add_zero]
        exact ENNReal.inv_le_one.mpr (by norm_num)
      · have ha0 : a ∉ s ∩ {a} := fun h ↦ ha h.1
        have hb0 : b ∉ s ∩ {a} := fun h ↦ ha (h.2 ▸ h.1)
        rw [Measure.dirac_apply' a (hs.inter (MeasurableSet.singleton a)),
          Measure.dirac_apply' b (hs.inter (MeasurableSet.singleton a)),
          Set.indicator_of_notMem ha0, Set.indicator_of_notMem hb0, mul_zero, add_zero]
  rw [h_hahn.tvDist_eq, compl_compl]
  have hμ1 : μ.real ({a}ᶜ) = 0 := by
    simp [μ, Measure.real, Measure.dirac_apply' a (MeasurableSet.singleton a).compl]
  have hμ2 : μ.real {a} = 1 := by
    simp [μ, Measure.real]
  have hν1 : ν.real ({a}ᶜ) = 1 / 2 := by
    simp only [ν, Measure.real, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.singleton a).compl]
    have ha : a ∉ ({a} : Set α)ᶜ := fun h ↦ h rfl
    have hb : b ∈ ({a} : Set α)ᶜ := hab.symm
    rw [Set.indicator_of_notMem ha, Set.indicator_of_mem hb, Pi.one_apply, mul_zero, mul_one,
      zero_add, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  have hν2 : ν.real {a} = 1 / 2 := by
    simp only [ν, Measure.real, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.singleton a)]
    have ha : a ∈ ({a} : Set α) := rfl
    have hb : b ∉ ({a} : Set α) := hab.symm
    rw [Set.indicator_of_mem ha, Set.indicator_of_notMem hb, Pi.one_apply, mul_one, mul_zero,
      add_zero, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  rw [hν1, hμ1, hμ2, hν2]
  norm_num

/-- Replacing Wasserstein distance by probabilistic total variation distance `TV = (1/2) * tvDist`
in the WBNB sum yields `T / 2` for every `κ ∈ (0, 1)` when `T ≥ 2` is even. -/
theorem tv_wbnb_egOne_eq {T : ℕ} (hT : 2 ≤ T) (heven : Even T) {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 1) :
    ∑ t : Fin T, (1 / 2 : ℝ) * MeasureTheory.tvDist (egOne T κ t) (uniformMixture (egOne T κ)) =
      (T : ℝ) / 2 := by
  obtain ⟨k, hk_eq⟩ := heven
  have hk_half : T / 2 = k := by omega
  have hk_pos : 0 < k := by omega
  let θ₁ : Set.Icc (0 : ℝ) 1 :=
    ⟨1 / 2 + κ / 2, by constructor <;> linarith [hκ.1, hκ.2]⟩
  have hne : thetaMid ≠ θ₁ := by
    intro heq
    have hval : (thetaMid : ℝ) = (θ₁ : ℝ) := congrArg Subtype.val heq
    rw [thetaMid_coe] at hval
    change (1 / 2 : ℝ) = 1 / 2 + κ / 2 at hval
    linarith [hκ.1]
  have hmix : uniformMixture (egOne T κ) =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac thetaMid + (2 : ℝ≥0∞)⁻¹ • Measure.dirac θ₁ := by
    ext s hs
    rw [uniformMixture_def]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, FunLike.coe_add, Pi.add_apply]
    have hsum' : (∑ t : Fin T, egOne T κ t) s = ∑ t : Fin T, egOne T κ t s := by simp
    have hsum : ∑ t : Fin T, egOne T κ t s =
        (k : ℝ≥0∞) * Measure.dirac thetaMid s + (k : ℝ≥0∞) * Measure.dirac θ₁ s := by
      have hterm : ∀ t : Fin T, egOne T κ t s =
          if t.1 < T / 2 then Measure.dirac thetaMid s else Measure.dirac θ₁ s := fun t ↦ by
        simp only [egOne_apply]
        split_ifs
        · rfl
        · rw [egOneDist_eq_dirac hκ]
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const, card_fin_lt_half_eq,
        card_fin_not_lt_half_eq, hk_half, nsmul_eq_mul]
      have hsub : T - k = k := by omega
      rw [hsub]
    rw [hsum', hsum, mul_add]
    have hT_eq : (T : ℝ≥0∞) = (2 : ℝ≥0∞) * (k : ℝ≥0∞) := by
      have : T = 2 * k := by omega
      rw [this, Nat.cast_mul, Nat.cast_ofNat]
    have hcoef : (T : ℝ≥0∞)⁻¹ * (k : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by
      rw [hT_eq, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hk_pos.ne')
          (ENNReal.natCast_ne_top k), mul_one]
    rw [← mul_assoc, hcoef, ← mul_assoc, hcoef]
  have hterm : ∀ t : Fin T,
      MeasureTheory.tvDist (egOne T κ t) (uniformMixture (egOne T κ)) = 1 := fun t ↦ by
    rw [hmix, egOne_apply]
    split_ifs
    · exact tvDist_dirac_half_mix hne
    · rw [egOneDist_eq_dirac hκ]
      rw [add_comm ((2 : ℝ≥0∞)⁻¹ • Measure.dirac thetaMid)]
      exact tvDist_dirac_half_mix hne.symm
  simp_rw [hterm, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- For examples `(eg1)` and `(eg2)`, `psiDeviation lowerX lowerF lowerG (egOne T κ) (egTwo T κ)`
is bounded below by `(T - ⌊T / 2⌋) / 2` independently of `κ ∈ (0, 1)`. -/
theorem psiDeviation_egOne_egTwo_ge (T : ℕ) {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 1) :
    ((T - T / 2 : ℕ) : ℝ) / 2 ≤
      psiDeviation lowerX lowerF lowerG (egOne T κ) (egTwo T κ) := by
  have : ∀ t : Fin T, IsProbabilityMeasure (egOne T κ t) := isProbabilityMeasure_egOne T κ
  have : ∀ t : Fin T, IsProbabilityMeasure (egTwo T κ t) := isProbabilityMeasure_egTwo T κ
  let x : Set.Icc (0 : ℝ) 1 → Fin 1 → ℝ := fun θ _ ↦ if (1 / 2 : ℝ) < θ.1 then 1 else 0
  have hset_meas : MeasurableSet {θ : Set.Icc (0 : ℝ) 1 | (1 / 2 : ℝ) < θ.1} :=
    (isOpen_lt continuous_const continuous_subtype_val).measurableSet
  have hx_meas : Measurable x := by
    refine Measurable.of_eval fun _ ↦ ?_
    exact Measurable.ite hset_meas measurable_const measurable_const
  have hx_mem : ∀ θ, x θ ∈ lowerX := fun θ ↦ by
    rw [mem_lowerX_iff]
    dsimp only [x]
    split_ifs <;> norm_num
  have hle := le_psiDeviation lowerBound_assumptionOne (egOne T κ) (egTwo T κ) hx_meas hx_mem
  let θ₁ : Set.Icc (0 : ℝ) 1 :=
    ⟨1 / 2 + κ / 2, by constructor <;> linarith [hκ.1, hκ.2]⟩
  let θ₂ : Set.Icc (0 : ℝ) 1 :=
    ⟨1 / 2 - κ / 2, by constructor <;> linarith [hκ.1, hκ.2]⟩
  have hx_hi : x θ₁ = fun _ ↦ 1 := by
    ext _; dsimp only [x, θ₁]
    split_ifs
    · rfl
    · linarith [hκ.1]
  have hx_lo : x θ₂ = 0 := by
    ext _; dsimp only [x, θ₂]
    split_ifs
    · linarith [hκ.1]
    · rfl
  have hsum_g : ∑ t : Fin T,
      ((∫ θ, lowerG (x θ) θ 0 ∂(egOne T κ t)) - ∫ θ, lowerG (x θ) θ 0 ∂(egTwo T κ t)) =
      ((T - T / 2 : ℕ) : ℝ) := by
    have hterm : ∀ t : Fin T,
        (∫ θ, lowerG (x θ) θ 0 ∂(egOne T κ t)) - ∫ θ, lowerG (x θ) θ 0 ∂(egTwo T κ t) =
          if t.1 < T / 2 then 0 else 1 := fun t ↦ by
      have hmeas_g : StronglyMeasurable (fun θ : Set.Icc (0 : ℝ) 1 ↦ lowerG (x θ) θ 0) := by
        have heq : (fun θ : Set.Icc (0 : ℝ) 1 ↦ lowerG (x θ) θ 0) = fun θ ↦ x θ 0 := by
          ext θ; rw [lowerG_def]
        rw [heq]
        exact ((measurable_pi_apply 0).comp hx_meas).stronglyMeasurable
      simp only [egOne_apply, egTwo_apply]
      split_ifs
      · rw [sub_self]
      · rw [egOneDist_eq_dirac hκ, egTwoDist_eq_dirac hκ]
        change (∫ θ, lowerG (x θ) θ 0 ∂Measure.dirac θ₁) -
            ∫ θ, lowerG (x θ) θ 0 ∂Measure.dirac θ₂ = 1
        rw [integral_dirac' _ θ₁ hmeas_g, integral_dirac' _ θ₂ hmeas_g,
          lowerG_def, lowerG_def, hx_hi, hx_lo]
        norm_num
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
      mul_one, card_fin_not_lt_half_eq]
  have hsqrt_ge : ((T - T / 2 : ℕ) : ℝ) ≤
      Real.sqrt
        ((∑ t : Fin T, ((∫ θ, lowerF (x θ) θ ∂(egOne T κ t)) -
            ∫ θ, lowerF (x θ) θ ∂(egTwo T κ t))) ^ 2 +
          ∑ i : Fin 1, (∑ t : Fin T,
            ((∫ θ, lowerG (x θ) θ i ∂(egOne T κ t)) -
              ∫ θ, lowerG (x θ) θ i ∂(egTwo T κ t))) ^ 2) := by
    rw [Fin.sum_univ_one, hsum_g]
    have hnn : 0 ≤ ((T - T / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hsq_nn : 0 ≤ (∑ t : Fin T, ((∫ θ, lowerF (x θ) θ ∂(egOne T κ t)) -
        ∫ θ, lowerF (x θ) θ ∂(egTwo T κ t))) ^ 2 := sq_nonneg _
    calc ((T - T / 2 : ℕ) : ℝ) = Real.sqrt (((T - T / 2 : ℕ) : ℝ) ^ 2) :=
          (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt (_ + ((T - T / 2 : ℕ) : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hmul : ((T - T / 2 : ℕ) : ℝ) / 2 ≤
      (1 / (((1 : ℕ) : ℝ) + 1)) *
        Real.sqrt
          ((∑ t : Fin T, ((∫ θ, lowerF (x θ) θ ∂(egOne T κ t)) -
              ∫ θ, lowerF (x θ) θ ∂(egTwo T κ t))) ^ 2 +
            ∑ i : Fin 1, (∑ t : Fin T,
              ((∫ θ, lowerG (x θ) θ i ∂(egOne T κ t)) -
                ∫ θ, lowerG (x θ) θ i ∂(egTwo T κ t))) ^ 2) := by
    have hnorm : (1 / (((1 : ℕ) : ℝ) + 1)) = (1 / 2 : ℝ) := by norm_num
    rw [hnorm]
    linarith
  exact hmul.trans hle

/-- **Empirical Wasserstein deviation union bound** (Section 6.3): if for each period `t`, the
empirical estimate `PhatEmp t ω` satisfies `W(P_t, PhatEmp_t) ≤ 1 / √T` with probability at least
`1 - c₂ * δ / T`, then `wbdb P PhatEmp ≤ √T` holds with probability at least `1 - c₂ * δ`. -/
theorem prob_wbdb_le_sqrt_of_pointwise {T : ℕ} (hT : 1 ≤ T)
    {Θ Ω : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Fin T → Measure Θ) (PhatEmp : Fin T → Ω → Measure Θ)
    {c₂ δ : ℝ}
    (hpt : ∀ t : Fin T,
      μ.real {ω | 1 / Real.sqrt (T : ℝ) < wDist (P t) (PhatEmp t ω)} ≤ c₂ * δ / (T : ℝ)) :
    1 - c₂ * δ ≤ μ.real {ω | wbdb P (fun t ↦ PhatEmp t ω) ≤ Real.sqrt (T : ℝ)} := by
  let A : Fin T → Set Ω := fun t ↦ {ω | 1 / Real.sqrt (T : ℝ) < wDist (P t) (PhatEmp t ω)}
  let S : Set Ω := ⋃ t : Fin T, A t
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hsub : Sᶜ ⊆ {ω | wbdb P (fun t ↦ PhatEmp t ω) ≤ Real.sqrt (T : ℝ)} := by
    intro ω hω
    have hle : ∀ t : Fin T, wDist (P t) (PhatEmp t ω) ≤ 1 / Real.sqrt (T : ℝ) := fun t ↦
      le_of_not_gt fun hgt ↦ hω (Set.mem_iUnion.mpr ⟨t, hgt⟩)
    rw [mem_ofPred_eq, wbdb_def]
    calc ∑ t : Fin T, wDist (P t) (PhatEmp t ω)
        ≤ ∑ _t : Fin T, (1 / Real.sqrt (T : ℝ)) := Finset.sum_le_sum fun t _ ↦ hle t
      _ = (T : ℝ) * (1 / Real.sqrt (T : ℝ)) := by simp
      _ = Real.sqrt (T : ℝ) := by
          have hsq : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
          field_simp [hsqrt_pos.ne']
          linarith
  have hS_le : μ.real S ≤ c₂ * δ := by
    calc μ.real S ≤ ∑ t : Fin T, μ.real (A t) := measureReal_iUnion_fintype_le A
      _ ≤ ∑ _t : Fin T, (c₂ * δ / (T : ℝ)) := Finset.sum_le_sum fun t _ ↦ hpt t
      _ = (T : ℝ) * (c₂ * δ / (T : ℝ)) := by simp
      _ = c₂ * δ := mul_div_cancel₀ _ hT_pos.ne'
  have hcompl_add : 1 ≤ μ.real Sᶜ + μ.real S := by
    have h1 : (1 : ℝ≥0∞) ≤ μ Sᶜ + μ S := by
      have huniv : μ Set.univ = 1 := measure_univ
      rw [← huniv, ← Set.compl_union_self S]
      exact measure_union_le Sᶜ S
    have h2 : (1 : ℝ) ≤ (μ Sᶜ + μ S).toReal := by
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩)
        h1
      simpa using this
    rwa [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at h2
  have hmono : μ.real Sᶜ ≤ μ.real {ω | wbdb P (fun t ↦ PhatEmp t ω) ≤ Real.sqrt (T : ℝ)} :=
    measureReal_mono hsub
  linarith

end WassersteinComparison

end Papers.arxiv_2012_06961
