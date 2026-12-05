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

public import Papers.arxiv_2012_06961.BatchedIGDBounds

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Infrequent-Update Batched IGD Algorithm (Section 6.5)

Formalizes Theorem `\ref{thm:batch}`, Corollary `\ref{coro:batch}`, and the uninformative
batched remark from Section 6.5 and Appendix D of `arXiv:2012.06961`, building on the
`B-IGD(γ, K, α)` algorithm and bounds in `BatchedIGDBase` and `BatchedIGDBounds`.

## Main declarations

* Theorem `\ref{thm:batch}` and Corollary `\ref{coro:batch}`: `thm_batch`, `thm_batch_O`,
  `thm_batch_sqrt_TK`, `coro_batch`, `coro_batch_O`, `coro_batch_optimal_step`, and
  `coro_batch_ugd`.

## Source correspondence

Formalizes Section 6.5 (Algorithm `\ref{alg:BatchSOA}`, `\eqref{batch003}`, Theorem
`\ref{thm:batch}`, Corollary `\ref{coro:batch}`, and the uninformative remark) and Appendix D
(Lemma `\ref{lem:batch}` and proof of Theorem `\ref{thm:batch}`) of `arXiv:2012.06961`.

## Formalization Notes

Inherits `ZeroActionNonneg f` (`f(0; θ) ≥ 0`) from `Model` and `KnownDistribution`, and selects
optimal budget allocations via `exists_dualL_minimizer_and_optimalAllocation` to cover
non-differentiable dual minimizers.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2012_06961

/-! ### Theorem `thm:batch`, Corollary `coro:batch`, and Uninformative Batched Remark -/

section BatchedMainTheorems

variable {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  {X : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Θ → ℝ}
  {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {q : ℝ} {c : Fin m → ℝ}

/-- Explicit expected regret bound for `bigdPolicy` under any optimal budget allocation `γ`. -/
theorem expectedRegret_bigdPolicy_le_of_isOptimalAllocation
    (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f) (hc : ∀ i, 0 ≤ c i)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    {pStar : Fin m → ℝ} (hpStar : ∀ i, 0 ≤ pStar i)
    {γ : Fin T → Fin m → ℝ} (hγ : IsOptimalAllocation X f g c P pStar γ)
    {K : ℕ} (hK : 1 ≤ K) {α : ℝ} (hα : 0 < α) :
    expectedRegret X f g c P (bigdPolicy h hc γ K hK α) ≤
      ((m : ℝ) / 2) * (T : ℝ) * (K : ℝ) * α + (m : ℝ) * q ^ 2 / α +
        (m : ℝ) * q * (K : ℝ) + q * (m : ℝ) := by
  rw [expectedRegret_eq_sub h hc P, bigdPolicy_act]
  have hopt_le : ∫ H, offlineOptVal X f g c H ∂(Measure.pi P) ≤
      ∑ t : Fin T, dualLt X f g (γ t) (P t) pStar := by
    have hprop := prop_uppernew2 h hc P hpStar hγ
    exact hprop.2.2.1.trans (hprop.2.2.2.1.trans hprop.2.2.2.2).le
  have hmin_le : ∀ t : Fin T,
      dualLt X f g (γ t) (P t) pStar ≤
        ∫ H, dualLt X f g (γ t) (P t)
          (bigdPrice g γ (canonicalArgmaxSel h) K α (t.1 / K) H) ∂(Measure.pi P) := fun t ↦ by
    have hint := integral_mono
      (integrable_const (μ := Measure.pi P) (dualLt X f g (γ t) (P t) pStar))
      (integrable_dualLt_bigdPrice h P γ (measurable_canonicalArgmaxSel h)
        (canonicalArgmaxSel_mem_X h) K hα.le t)
      fun H ↦ hγ.isMinOn_dualLt t (bigdPrice_nonneg (g := g) (γ := γ)
        (xSel := canonicalArgmaxSel h) (K := K) (α := α) (t.1 / K) H)
    simpa using hint
  have hsum_le := hopt_le.trans (Finset.sum_le_sum fun t _ ↦ hmin_le t)
  have hmaster := bigd_expected_sub_dualLt_le h hf0 hc P hγ.gamma_nonneg hγ.sum_gamma_le
    (fun i ↦ Or.inl fun t ↦ hγ.gamma_le_one t i) (measurable_canonicalArgmaxSel h)
    (canonicalArgmaxSel_mem_X h) (canonicalArgmaxSel_opt h) hK hα
  linarith

/-- **Theorem `thm:batch`** (Section 6.5, Appendix D): under known non-stationary distributions
`P`, `B-IGD(γ, K, α)` achieves expected and singleton worst-case regret at most
`(m / 2) T K α + m q^2 / α + m q K + q m`. -/
theorem thm_batch (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f) (hc : ∀ i, 0 ≤ c i)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    {K : ℕ} (hK : 1 ≤ K) {α : ℝ} (hα : 0 < α) :
    ∃ (pStar : Fin m → ℝ) (γ : Fin T → Fin m → ℝ),
      (∀ i, pStar i ∈ Icc 0 q) ∧
      IsMinOn (dualL X f g c P) {p | ∀ i, 0 ≤ p i} pStar ∧
      IsOptimalAllocation X f g c P pStar γ ∧
      expectedRegret X f g c P (bigdPolicy h hc γ K hK α) ≤
        ((m : ℝ) / 2) * (T : ℝ) * (K : ℝ) * α + (m : ℝ) * q ^ 2 / α +
          (m : ℝ) * q * (K : ℝ) + q * (m : ℝ) ∧
      worstCaseRegret X f g c {P} (bigdPolicy h hc γ K hK α) ≤
        ((m : ℝ) / 2) * (T : ℝ) * (K : ℝ) * α + (m : ℝ) * q ^ 2 / α +
          (m : ℝ) * q * (K : ℝ) + q * (m : ℝ) := by
  obtain ⟨pStar, γ, hpStar_box, hmin, hγ⟩ :=
    exists_dualL_minimizer_and_optimalAllocation h hf0 hc P
  have hreg := expectedRegret_bigdPolicy_le_of_isOptimalAllocation h hf0 hc P
    (fun i ↦ (hpStar_box i).1) hγ hK hα
  have hwc : worstCaseRegret X f g c {P} (bigdPolicy h hc γ K hK α) ≤
      ((m : ℝ) / 2) * (T : ℝ) * (K : ℝ) * α + (m : ℝ) * q ^ 2 / α +
        (m : ℝ) * q * (K : ℝ) + q * (m : ℝ) := by
    refine worstCaseRegret_le (Set.singleton_nonempty P) fun P' hP' ↦ ?_
    rcases Set.mem_singleton_iff.mp hP' with rfl
    exact hreg
  exact ⟨pStar, γ, hpStar_box, hmin, hγ, hreg, hwc⟩

/-- Asymptotic `O(T K α + 1 / α + K)` form of **Theorem `thm:batch`**. -/
theorem thm_batch_O (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : ℕ), 1 ≤ T →
        ∀ (K : ℕ) (hK : 1 ≤ K) (α : ℝ), 0 < α →
          ∀ (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i)
            (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)],
            ∃ (pStar : Fin m → ℝ) (γ : Fin T → Fin m → ℝ),
              IsOptimalAllocation X f g c P pStar γ ∧
              expectedRegret X f g c P (bigdPolicy h hc γ K hK α) ≤
                C * ((T : ℝ) * (K : ℝ) * α + 1 / α + (K : ℝ)) ∧
              worstCaseRegret X f g c {P} (bigdPolicy h hc γ K hK α) ≤
                C * ((T : ℝ) * (K : ℝ) * α + 1 / α + (K : ℝ)) := by
  let C : ℝ := max ((m : ℝ) / 2) (max ((m : ℝ) * q ^ 2) (2 * (m : ℝ) * q)) + 1
  have hq_nn : 0 ≤ q := h.q_pos.le
  have hC_pos : 0 < C := by
    have h1 : (0 : ℝ) ≤ max ((m : ℝ) / 2) (max ((m : ℝ) * q ^ 2) (2 * (m : ℝ) * q)) :=
      le_trans (by positivity) (le_max_left _ _)
    linarith
  refine ⟨C, hC_pos, fun T _ K hK α hα c hc P _ ↦ ?_⟩
  obtain ⟨pStar, γ, _, _, hγ, hreg, hwc⟩ := thm_batch h hf0 hc P hK hα
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hC1 : (m : ℝ) / 2 ≤ C := by
    dsimp only [C]
    linarith [le_max_left ((m : ℝ) / 2) (max ((m : ℝ) * q ^ 2) (2 * (m : ℝ) * q))]
  have hC2 : (m : ℝ) * q ^ 2 ≤ C := by
    dsimp only [C]
    have := le_trans (le_max_left ((m : ℝ) * q ^ 2) (2 * (m : ℝ) * q))
      (le_max_right ((m : ℝ) / 2) _)
    linarith
  have hC3 : 2 * (m : ℝ) * q ≤ C := by
    dsimp only [C]
    have := le_trans (le_max_right ((m : ℝ) * q ^ 2) (2 * (m : ℝ) * q))
      (le_max_right ((m : ℝ) / 2) _)
    linarith
  have hqm : q * (m : ℝ) ≤ (m : ℝ) * q * (K : ℝ) := by
    have hnn : 0 ≤ (m : ℝ) * q := mul_nonneg (Nat.cast_nonneg m) hq_nn
    nlinarith
  have hbd : ((m : ℝ) / 2) * (T : ℝ) * (K : ℝ) * α + (m : ℝ) * q ^ 2 / α +
        (m : ℝ) * q * (K : ℝ) + q * (m : ℝ) ≤
      C * ((T : ℝ) * (K : ℝ) * α + 1 / α + (K : ℝ)) := by
    have ht1 : ((m : ℝ) / 2) * ((T : ℝ) * (K : ℝ) * α) ≤ C * ((T : ℝ) * (K : ℝ) * α) :=
      mul_le_mul_of_nonneg_right hC1 (by positivity)
    have ht2 : (m : ℝ) * q ^ 2 * (1 / α) ≤ C * (1 / α) :=
      mul_le_mul_of_nonneg_right hC2 (by positivity)
    have ht3 : (2 * (m : ℝ) * q) * (K : ℝ) ≤ C * (K : ℝ) :=
      mul_le_mul_of_nonneg_right hC3 (by positivity)
    rw [mul_one_div] at ht2
    linarith
  exact ⟨pStar, γ, hγ, hreg.trans hbd, hwc.trans hbd⟩

/-- Optimal step size `α = 1 / √(T K)` in **Theorem `thm:batch`** yields `O(√(T K))` regret for
all `T ≥ 1` and `K ≥ 1`. -/
theorem thm_batch_sqrt_TK (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : ℕ), 1 ≤ T →
        ∀ (K : ℕ) (hK : 1 ≤ K) (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i)
          (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)],
          ∃ (pStar : Fin m → ℝ) (γ : Fin T → Fin m → ℝ),
            IsOptimalAllocation X f g c P pStar γ ∧
            expectedRegret X f g c P
              (bigdPolicy h hc γ K hK (1 / Real.sqrt ((T : ℝ) * (K : ℝ)))) ≤
              C * Real.sqrt ((T : ℝ) * (K : ℝ)) ∧
            worstCaseRegret X f g c {P}
              (bigdPolicy h hc γ K hK (1 / Real.sqrt ((T : ℝ) * (K : ℝ)))) ≤
              C * Real.sqrt ((T : ℝ) * (K : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hO⟩ := thm_batch_O h hf0
  refine ⟨max (3 * C₀) 2, by positivity, fun T hT K hK c hc P _ ↦ ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hT
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hK
  have hTK_pos : (0 : ℝ) < (T : ℝ) * (K : ℝ) := mul_pos hT_pos hK_pos
  have hsqrt_pos : 0 < Real.sqrt ((T : ℝ) * (K : ℝ)) := Real.sqrt_pos.mpr hTK_pos
  have hα_pos : 0 < 1 / Real.sqrt ((T : ℝ) * (K : ℝ)) := one_div_pos.mpr hsqrt_pos
  obtain ⟨pStar, γ, hγ, hreg, hwc⟩ := hO T hT K hK _ hα_pos c hc P
  refine ⟨pStar, γ, hγ, ?_, ?_⟩
  · by_cases hKT : K ≤ T
    · have hK_le_sqrt : (K : ℝ) ≤ Real.sqrt ((T : ℝ) * (K : ℝ)) :=
        Real.le_sqrt_of_sq_le
          (by rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hKT) hK_pos.le)
      have hterm1 : (T : ℝ) * (K : ℝ) * (1 / Real.sqrt ((T : ℝ) * (K : ℝ))) =
          Real.sqrt ((T : ℝ) * (K : ℝ)) := by
        have hsq := Real.sq_sqrt hTK_pos.le
        field_simp [hsqrt_pos.ne']; linarith
      have hterm2 : 1 / (1 / Real.sqrt ((T : ℝ) * (K : ℝ))) = Real.sqrt ((T : ℝ) * (K : ℝ)) := by
        field_simp [hsqrt_pos.ne']
      rw [hterm1, hterm2] at hreg
      have hle : C₀ * (Real.sqrt ((T : ℝ) * (K : ℝ)) + Real.sqrt ((T : ℝ) * (K : ℝ)) + (K : ℝ)) ≤
          max (3 * C₀) 2 * Real.sqrt ((T : ℝ) * (K : ℝ)) := by
        have h1 : 3 * C₀ ≤ max (3 * C₀) 2 := le_max_left _ _
        nlinarith
      exact hreg.trans hle
    · push Not at hKT
      have hT_le_sqrt : (T : ℝ) ≤ Real.sqrt ((T : ℝ) * (K : ℝ)) :=
        Real.le_sqrt_of_sq_le
          (by rw [sq]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hKT.le) hT_pos.le)
      have h2T := expectedRegret_le_two_mul h hc P
        (bigdPolicy h hc γ K hK (1 / Real.sqrt ((T : ℝ) * (K : ℝ))))
      have h2le : (2 : ℝ) ≤ max (3 * C₀) 2 := le_max_right _ _
      exact h2T.trans (by nlinarith)
  · by_cases hKT : K ≤ T
    · have hK_le_sqrt : (K : ℝ) ≤ Real.sqrt ((T : ℝ) * (K : ℝ)) :=
        Real.le_sqrt_of_sq_le
          (by rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hKT) hK_pos.le)
      have hterm1 : (T : ℝ) * (K : ℝ) * (1 / Real.sqrt ((T : ℝ) * (K : ℝ))) =
          Real.sqrt ((T : ℝ) * (K : ℝ)) := by
        have hsq := Real.sq_sqrt hTK_pos.le
        field_simp [hsqrt_pos.ne']; linarith
      have hterm2 : 1 / (1 / Real.sqrt ((T : ℝ) * (K : ℝ))) = Real.sqrt ((T : ℝ) * (K : ℝ)) := by
        field_simp [hsqrt_pos.ne']
      rw [hterm1, hterm2] at hwc
      have h1 : 3 * C₀ ≤ max (3 * C₀) 2 := le_max_left _ _
      exact hwc.trans (by nlinarith)
    · push Not at hKT
      have hT_le_sqrt : (T : ℝ) ≤ Real.sqrt ((T : ℝ) * (K : ℝ)) :=
        Real.le_sqrt_of_sq_le
          (by rw [sq]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hKT.le) hT_pos.le)
      have h2T := expectedRegret_le_two_mul h hc P
        (bigdPolicy h hc γ K hK (1 / Real.sqrt ((T : ℝ) * (K : ℝ))))
      have h2le : (2 : ℝ) ≤ max (3 * C₀) 2 := le_max_right _ _
      refine worstCaseRegret_le (Set.singleton_nonempty P) fun P' hP' ↦ ?_
      rw [Set.mem_singleton_iff.mp hP']
      exact h2T.trans (by nlinarith)

private lemma expectedRegret_bigdPolicy_prior_le_of_mul_le_one
    (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f) (hc : ∀ i, 0 ≤ c i)
    (P Phat : Fin T → Measure Θ)
    [∀ t, IsProbabilityMeasure (P t)] [∀ t, IsProbabilityMeasure (Phat t)]
    {pHatStar : Fin m → ℝ} (hpHat_box : ∀ i, pHatStar i ∈ Icc 0 q)
    {γHat : Fin T → Fin m → ℝ} (hγHat : IsOptimalAllocation X f g c Phat pHatStar γHat)
    {K : ℕ} (hK : 1 ≤ K) {α : ℝ} (hα : 0 < α) (hαK : α * (K : ℝ) ≤ 1) :
    expectedRegret X f g c P (bigdPolicy h hc γHat K hK α) ≤
      ((m : ℝ) / 2) * (T : ℝ) * (K : ℝ) * α + (m : ℝ) * q ^ 2 / α +
        (m : ℝ) * q * (K : ℝ) + q * (m : ℝ) +
        2 * (q + 1) * ((m : ℝ) + 1) * wbdb P Phat := by
  rw [expectedRegret_eq_sub h hc P, bigdPolicy_act]
  have hq_nn : 0 ≤ q := h.q_pos.le
  have hmax_q : max 1 q ≤ q + 1 := max_le (by linarith) (by linarith)
  have hmax_q1 : max 1 (q + 1) = q + 1 := max_eq_right (by linarith)
  have hopt_le : ∫ H, offlineOptVal X f g c H ∂(Measure.pi P) ≤
      dualL X f g c Phat pHatStar + (q + 1) * ((m : ℝ) + 1) * wbdb P Phat := by
    have hweak := expected_offlineOptVal_le_dualL h hc P (fun i ↦ (hpHat_box i).1)
    have hdiff : dualL X f g c P pHatStar - dualL X f g c Phat pHatStar ≤
        (q + 1) * ((m : ℝ) + 1) * wbdb P Phat := by
      rw [dualL_def, dualL_def, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      calc ∑ t : Fin T, (dualLQ X f g (P t) pHatStar - dualLQ X f g (Phat t) pHatStar)
          ≤ ∑ t : Fin T, max 1 q * ((m : ℝ) + 1) * wDist (P t) (Phat t) :=
            Finset.sum_le_sum fun t _ ↦
              (le_abs_self _).trans (abs_dualLQ_sub_le_wDist h (P t) (Phat t) hpHat_box)
        _ ≤ ∑ t : Fin T, (q + 1) * ((m : ℝ) + 1) * wDist (P t) (Phat t) :=
            Finset.sum_le_sum fun t _ ↦ by gcongr; exact wDist_nonneg (P t) (Phat t)
        _ = (q + 1) * ((m : ℝ) + 1) * wbdb P Phat := by rw [← Finset.mul_sum, wbdb_def]
    linarith
  have hper_t : ∀ t : Fin T,
      dualLt X f g (γHat t) (Phat t) pHatStar ≤
        (∫ H, dualLt X f g (γHat t) (P t)
          (bigdPrice g γHat (canonicalArgmaxSel h) K α (t.1 / K) H) ∂(Measure.pi P)) +
          (q + 1) * ((m : ℝ) + 1) * wDist (P t) (Phat t) := fun t ↦ by
    have hpt : ∀ H : Fin T → Θ,
        dualLt X f g (γHat t) (Phat t) pHatStar ≤
          dualLt X f g (γHat t) (P t) (bigdPrice g γHat (canonicalArgmaxSel h) K α (t.1 / K) H) +
            (q + 1) * ((m : ℝ) + 1) * wDist (P t) (Phat t) := fun H ↦ by
      let p := bigdPrice g γHat (canonicalArgmaxSel h) K α (t.1 / K) H
      have hp_box : ∀ i : Fin m, p i ∈ Icc 0 (q + 1) := fun i ↦
        ⟨bigdPrice_nonneg (t.1 / K) H i,
         (lem_batch h hf0 hγHat.gamma_nonneg hK hα.le (canonicalArgmaxSel_mem_X h)
           (canonicalArgmaxSel_opt h) (t.1 / K) H i).trans (by linarith)⟩
      have h1 : dualLt X f g (γHat t) (Phat t) pHatStar ≤ dualLt X f g (γHat t) (Phat t) p :=
        hγHat.isMinOn_dualLt t (bigdPrice_nonneg (g := g) (γ := γHat)
          (xSel := canonicalArgmaxSel h) (K := K) (α := α) (t.1 / K) H)
      have h2 := abs_dualLQ_sub_le_wDist h (Phat t) (P t) hp_box
      rw [hmax_q1, wDist_comm h (Phat t) (P t)] at h2
      have hsub : dualLt X f g (γHat t) (Phat t) p - dualLt X f g (γHat t) (P t) p =
          dualLQ X f g (Phat t) p - dualLQ X f g (P t) p := by
        rw [dualLt_def, dualLt_def]; ring
      have h2' : dualLt X f g (γHat t) (Phat t) p - dualLt X f g (γHat t) (P t) p ≤
          (q + 1) * ((m : ℝ) + 1) * wDist (P t) (Phat t) := by
        rw [hsub]; exact (le_abs_self _).trans h2
      change dualLt X f g (γHat t) (Phat t) pHatStar ≤
        dualLt X f g (γHat t) (P t) p + (q + 1) * ((m : ℝ) + 1) * wDist (P t) (Phat t)
      linarith
    have hint := integral_mono (integrable_const _)
      ((integrable_dualLt_bigdPrice h P γHat (measurable_canonicalArgmaxSel h)
        (canonicalArgmaxSel_mem_X h) K hα.le t).add
        (integrable_const ((q + 1) * ((m : ℝ) + 1) * wDist (P t) (Phat t))))
      hpt
    dsimp only [Pi.add_apply] at hint
    rw [integral_add
      (integrable_dualLt_bigdPrice h P γHat (measurable_canonicalArgmaxSel h)
        (canonicalArgmaxSel_mem_X h) K hα.le t)
      (integrable_const _)] at hint
    simpa using hint
  have hsum_t : dualL X f g c Phat pHatStar ≤
      (∑ t : Fin T, ∫ H, dualLt X f g (γHat t) (P t)
        (bigdPrice g γHat (canonicalArgmaxSel h) K α (t.1 / K) H) ∂(Measure.pi P)) +
        (q + 1) * ((m : ℝ) + 1) * wbdb P Phat := by
    rw [hγHat.dualL_eq_sum_dualLt]
    calc ∑ t : Fin T, dualLt X f g (γHat t) (Phat t) pHatStar
        ≤ ∑ t : Fin T,
            ((∫ H, dualLt X f g (γHat t) (P t)
              (bigdPrice g γHat (canonicalArgmaxSel h) K α (t.1 / K) H) ∂(Measure.pi P)) +
              (q + 1) * ((m : ℝ) + 1) * wDist (P t) (Phat t)) :=
          Finset.sum_le_sum fun t _ ↦ hper_t t
      _ = (∑ t : Fin T, ∫ H, dualLt X f g (γHat t) (P t)
            (bigdPrice g γHat (canonicalArgmaxSel h) K α (t.1 / K) H) ∂(Measure.pi P)) +
            (q + 1) * ((m : ℝ) + 1) * wbdb P Phat := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, wbdb_def]
  have hmaster := bigd_expected_sub_dualLt_le h hf0 hc P hγHat.gamma_nonneg hγHat.sum_gamma_le
    (fun i ↦ Or.inl fun t ↦ hγHat.gamma_le_one t i) (measurable_canonicalArgmaxSel h)
    (canonicalArgmaxSel_mem_X h) (canonicalArgmaxSel_opt h) hK hα
  linarith

/-- **Corollary `coro:batch`** (explicit unconditional bound for all `T ≥ 1`, `K ≥ 1`, `α > 0`,
`W_T ≥ 0`): given a prior estimate `Phat`, there exist `pHatStar ∈ [0, q]^m` and an optimal prior
allocation `γHat` such that `B-IGD(γHat, K, α)` achieves worst-case regret over
`ambiguitySetPrior Phat W_T` at most
`((m / 2) + 2) T K α + m q^2 / α + m q K + q m + 2 (q + 1) (m + 1) W_T`. -/
theorem coro_batch (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f) (hc : ∀ i, 0 ≤ c i)
    (Phat : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (Phat t)]
    {K : ℕ} (hK : 1 ≤ K) {α : ℝ} (hα : 0 < α) :
    ∃ (pHatStar : Fin m → ℝ) (γHat : Fin T → Fin m → ℝ),
      (∀ i, pHatStar i ∈ Icc 0 q) ∧
      IsOptimalAllocation X f g c Phat pHatStar γHat ∧
      ∀ {WT : ℝ}, 0 ≤ WT →
        worstCaseRegret X f g c (ambiguitySetPrior Phat WT) (bigdPolicy h hc γHat K hK α) ≤
          ((m : ℝ) / 2 + 2) * (T : ℝ) * (K : ℝ) * α + (m : ℝ) * q ^ 2 / α +
            (m : ℝ) * q * (K : ℝ) + q * (m : ℝ) +
            2 * (q + 1) * ((m : ℝ) + 1) * WT := by
  obtain ⟨pHatStar, γHat, hpHat_box, _, hγHat⟩ :=
    exists_dualL_minimizer_and_optimalAllocation h hf0 hc Phat
  refine ⟨pHatStar, γHat, hpHat_box, hγHat, fun {WT} hWT ↦ ?_⟩
  have hne : (ambiguitySetPrior Phat WT).Nonempty := by
    refine ⟨Phat, mem_ambiguitySetPrior_iff.mpr ⟨fun _ ↦ inferInstance, ?_⟩⟩
    rw [wbdb_def]; simpa [wDist_self h] using hWT
  have hq_nn : 0 ≤ q := h.q_pos.le
  refine worstCaseRegret_le hne fun P hP ↦ ?_
  rcases mem_ambiguitySetPrior_iff.mp hP with ⟨hP_prob, hP_wbdb⟩
  by_cases hαK : α * (K : ℝ) ≤ 1
  · have hreg := expectedRegret_bigdPolicy_prior_le_of_mul_le_one h hf0 hc P Phat hpHat_box
      hγHat hK hα hαK
    have hwb : 2 * (q + 1) * ((m : ℝ) + 1) * wbdb P Phat ≤
        2 * (q + 1) * ((m : ℝ) + 1) * WT :=
      mul_le_mul_of_nonneg_left hP_wbdb (by positivity)
    have h2 : 0 ≤ 2 * (T : ℝ) * (K : ℝ) * α := by positivity
    linarith
  · push Not at hαK
    have h2T := expectedRegret_le_two_mul h hc P (bigdPolicy h hc γHat K hK α)
    have h2T_le : 2 * (T : ℝ) ≤ 2 * (T : ℝ) * (K : ℝ) * α := by
      have : (T : ℝ) ≤ (T : ℝ) * (α * (K : ℝ)) :=
        le_mul_of_one_le_right (Nat.cast_nonneg T) hαK.le
      linarith
    have hrest : 0 ≤ ((m : ℝ) / 2) * (T : ℝ) * (K : ℝ) * α + (m : ℝ) * q ^ 2 / α +
        (m : ℝ) * q * (K : ℝ) + q * (m : ℝ) + 2 * (q + 1) * ((m : ℝ) + 1) * WT := by positivity
    linarith

/-- Asymptotic `O(T K α + 1 / α + K + W_T)` form of **Corollary `coro:batch`**. -/
theorem coro_batch_O (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : ℕ), 1 ≤ T →
        ∀ (K : ℕ) (hK : 1 ≤ K) (α : ℝ), 0 < α →
          ∀ (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i)
            (Phat : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (Phat t)],
            ∃ (pHatStar : Fin m → ℝ) (γHat : Fin T → Fin m → ℝ),
              IsOptimalAllocation X f g c Phat pHatStar γHat ∧
              ∀ (WT : ℝ), 0 ≤ WT →
                worstCaseRegret X f g c (ambiguitySetPrior Phat WT)
                  (bigdPolicy h hc γHat K hK α) ≤
                  C * ((T : ℝ) * (K : ℝ) * α + 1 / α + (K : ℝ) + WT) := by
  let C : ℝ := max ((m : ℝ) / 2 + 2)
    (max ((m : ℝ) * q ^ 2) (max (2 * (m : ℝ) * q) (2 * (q + 1) * ((m : ℝ) + 1))))
  have hq_nn : 0 ≤ q := h.q_pos.le
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun T _ K hK α hα c hc Phat _ ↦ ?_⟩
  obtain ⟨pHatStar, γHat, _, hγHat, hwc⟩ := coro_batch h hf0 hc Phat hK hα
  refine ⟨pHatStar, γHat, hγHat, fun WT hWT ↦ ?_⟩
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hC1 : (m : ℝ) / 2 + 2 ≤ C := le_max_left _ _
  have hC2 : (m : ℝ) * q ^ 2 ≤ C :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hC3 : 2 * (m : ℝ) * q ≤ C :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hC4 : 2 * (q + 1) * ((m : ℝ) + 1) ≤ C :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hqm : q * (m : ℝ) ≤ (m : ℝ) * q * (K : ℝ) := by
    have hnn : 0 ≤ (m : ℝ) * q := mul_nonneg (Nat.cast_nonneg m) hq_nn
    nlinarith
  have ht1 : ((m : ℝ) / 2 + 2) * ((T : ℝ) * (K : ℝ) * α) ≤ C * ((T : ℝ) * (K : ℝ) * α) :=
    mul_le_mul_of_nonneg_right hC1 (by positivity)
  have ht2 : (m : ℝ) * q ^ 2 * (1 / α) ≤ C * (1 / α) :=
    mul_le_mul_of_nonneg_right hC2 (by positivity)
  have ht3 : (2 * (m : ℝ) * q) * (K : ℝ) ≤ C * (K : ℝ) :=
    mul_le_mul_of_nonneg_right hC3 (by positivity)
  have ht4 : 2 * (q + 1) * ((m : ℝ) + 1) * WT ≤ C * WT :=
    mul_le_mul_of_nonneg_right hC4 hWT
  rw [mul_one_div] at ht2
  exact (hwc hWT).trans (by linarith)

/-- Optimal step size `α = 1 / √(T K)` in **Corollary `coro:batch`** achieves
`O(max(√(T K), W_T))` worst-case regret over `ambiguitySetPrior Phat W_T` for all `T ≥ 1`,
`K ≥ 1`, and `W_T ≥ 0`. -/
theorem coro_batch_optimal_step (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : ℕ), 1 ≤ T →
        ∀ (K : ℕ) (hK : 1 ≤ K) (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i)
          (Phat : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (Phat t)],
          ∃ (pHatStar : Fin m → ℝ) (γHat : Fin T → Fin m → ℝ),
            IsOptimalAllocation X f g c Phat pHatStar γHat ∧
            ∀ (WT : ℝ), 0 ≤ WT →
              worstCaseRegret X f g c (ambiguitySetPrior Phat WT)
                (bigdPolicy h hc γHat K hK (1 / Real.sqrt ((T : ℝ) * (K : ℝ)))) ≤
                C * max (Real.sqrt ((T : ℝ) * (K : ℝ))) WT := by
  obtain ⟨C₀, hC₀_pos, hO⟩ := coro_batch_O h hf0
  refine ⟨max (4 * C₀) 2, by positivity, fun T hT K hK c hc Phat _ ↦ ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hT
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hK
  have hTK_pos : (0 : ℝ) < (T : ℝ) * (K : ℝ) := mul_pos hT_pos hK_pos
  have hsqrt_pos : 0 < Real.sqrt ((T : ℝ) * (K : ℝ)) := Real.sqrt_pos.mpr hTK_pos
  have hα_pos : 0 < 1 / Real.sqrt ((T : ℝ) * (K : ℝ)) := one_div_pos.mpr hsqrt_pos
  obtain ⟨pHatStar, γHat, hγHat, hwc⟩ := hO T hT K hK _ hα_pos c hc Phat
  refine ⟨pHatStar, γHat, hγHat, fun WT hWT ↦ ?_⟩
  by_cases hKT : K ≤ T
  · have hK_le_sqrt : (K : ℝ) ≤ Real.sqrt ((T : ℝ) * (K : ℝ)) :=
      Real.le_sqrt_of_sq_le
        (by rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hKT) hK_pos.le)
    have hterm1 : (T : ℝ) * (K : ℝ) * (1 / Real.sqrt ((T : ℝ) * (K : ℝ))) =
        Real.sqrt ((T : ℝ) * (K : ℝ)) := by
      have hsq := Real.sq_sqrt hTK_pos.le
      field_simp [hsqrt_pos.ne']; linarith
    have hterm2 : 1 / (1 / Real.sqrt ((T : ℝ) * (K : ℝ))) = Real.sqrt ((T : ℝ) * (K : ℝ)) := by
      field_simp [hsqrt_pos.ne']
    have hwc' := hwc WT hWT
    rw [hterm1, hterm2] at hwc'
    have hml := le_max_left (Real.sqrt ((T : ℝ) * (K : ℝ))) WT
    have hmr := le_max_right (Real.sqrt ((T : ℝ) * (K : ℝ))) WT
    have h4C : 4 * C₀ ≤ max (4 * C₀) 2 := le_max_left _ _
    exact hwc'.trans (by nlinarith)
  · push Not at hKT
    have hne : (ambiguitySetPrior Phat WT).Nonempty := by
      refine ⟨Phat, mem_ambiguitySetPrior_iff.mpr ⟨fun _ ↦ inferInstance, ?_⟩⟩
      rw [wbdb_def]; simpa [wDist_self h] using hWT
    have hT_le_sqrt : (T : ℝ) ≤ Real.sqrt ((T : ℝ) * (K : ℝ)) :=
      Real.le_sqrt_of_sq_le
        (by rw [sq]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hKT.le) hT_pos.le)
    refine worstCaseRegret_le hne fun P hP ↦ ?_
    rcases mem_ambiguitySetPrior_iff.mp hP with ⟨hP_prob, _⟩
    have h2T := expectedRegret_le_two_mul h hc P
      (bigdPolicy h hc γHat K hK (1 / Real.sqrt ((T : ℝ) * (K : ℝ))))
    have h2le : (2 : ℝ) ≤ max (4 * C₀) 2 := le_max_right _ _
    have hml := le_max_left (Real.sqrt ((T : ℝ) * (K : ℝ))) WT
    exact h2T.trans (by nlinarith)

/-- **Uninformative batched remark** (Section 6.5): running `B-IGD(c / T, K, α)` without prior
estimates achieves expected regret at most
`((m / 2) + 2) T K α + m q^2 / α + m q K + q m + (q + 1) (m + 1) wbnb P` for all `T`, `K ≥ 1`,
and `α > 0`. -/
theorem coro_batch_ugd (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f) (hc : ∀ i, 0 ≤ c i)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    {K : ℕ} (hK : 1 ≤ K) {α : ℝ} (hα : 0 < α) :
    expectedRegret X f g c P (bigdPolicy h hc (fun _ i ↦ c i / (T : ℝ)) K hK α) ≤
      ((m : ℝ) / 2 + 2) * (T : ℝ) * (K : ℝ) * α + (m : ℝ) * q ^ 2 / α +
        (m : ℝ) * q * (K : ℝ) + q * (m : ℝ) +
        (q + 1) * ((m : ℝ) + 1) * wbnb P := by
  have hq_nn : 0 ≤ q := h.q_pos.le
  have hwb_nn : 0 ≤ wbnb P := by
    rw [wbnb_def]; exact Finset.sum_nonneg fun t _ ↦ wDist_nonneg (P t) (uniformMixture P)
  rcases Nat.eq_zero_or_pos T with rfl | hT_pos
  · rw [expectedRegret_eq_zero_of_T_eq_zero h hc P]
    positivity
  · by_cases hαK : α * (K : ℝ) ≤ 1
    · rw [expectedRegret_eq_sub h hc P, bigdPolicy_act]
      let γU : Fin T → Fin m → ℝ := fun _ i ↦ c i / (T : ℝ)
      let Pbar : Measure Θ := uniformMixture P
      have hPbar : IsProbabilityMeasure Pbar := isProbabilityMeasure_uniformMixture hT_pos P
      obtain ⟨pBarStar, hpBar_box, hpBar_min⟩ :=
        exists_dualL_minimizer_in_box h hf0 hc (fun _ : Fin T ↦ Pbar)
      have hT_pos_real : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
      have hT_ne : (T : ℝ) ≠ 0 := hT_pos_real.ne'
      have hdual_const : ∀ p : Fin m → ℝ,
          dualL X f g c (fun _ : Fin T ↦ Pbar) p =
            ∑ t : Fin T, dualLt X f g (γU t) Pbar p := fun p ↦ by
        simp only [dualL_def, dualLt_def, γU, Finset.sum_add_distrib]
        congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hT_ne]
      have hopt_le : ∫ H, offlineOptVal X f g c H ∂(Measure.pi P) ≤
          ∑ t : Fin T, dualLt X f g (γU t) Pbar pBarStar := by
        have hmix : dualL X f g c P pBarStar = dualL X f g c (fun _ : Fin T ↦ Pbar) pBarStar := by
          simp only [dualL_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Pbar, dualLQ_uniformMixture h P pBarStar]
          rw [← mul_assoc, mul_inv_cancel₀ hT_ne, one_mul]
        calc ∫ H, offlineOptVal X f g c H ∂(Measure.pi P)
            ≤ dualL X f g c P pBarStar :=
              expected_offlineOptVal_le_dualL h hc P (fun i ↦ (hpBar_box i).1)
          _ = dualL X f g c (fun _ : Fin T ↦ Pbar) pBarStar := hmix
          _ = ∑ t : Fin T, dualLt X f g (γU t) Pbar pBarStar := hdual_const pBarStar
      have hmin_lt : ∀ (t : Fin T) {p : Fin m → ℝ}, (∀ i, 0 ≤ p i) →
          dualLt X f g (γU t) Pbar pBarStar ≤ dualLt X f g (γU t) Pbar p := fun t p hp ↦ by
        have hmul : (T : ℝ) * dualLt X f g (γU t) Pbar pBarStar ≤
            (T : ℝ) * dualLt X f g (γU t) Pbar p := by
          calc (T : ℝ) * dualLt X f g (γU t) Pbar pBarStar
              = ∑ s : Fin T, dualLt X f g (γU s) Pbar pBarStar := by
                simp only [γU, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ = dualL X f g c (fun _ : Fin T ↦ Pbar) pBarStar := (hdual_const pBarStar).symm
            _ ≤ dualL X f g c (fun _ : Fin T ↦ Pbar) p := hpBar_min p hp
            _ = ∑ s : Fin T, dualLt X f g (γU s) Pbar p := hdual_const p
            _ = (T : ℝ) * dualLt X f g (γU t) Pbar p := by
                simp only [γU, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact le_of_mul_le_mul_left hmul hT_pos_real
      have hmax_q1 : max 1 (q + 1) = q + 1 := max_eq_right (by linarith [h.q_pos])
      have hγU_nn : ∀ t i, 0 ≤ γU t i := fun _ i ↦ div_nonneg (hc i) (Nat.cast_nonneg T)
      have hper_t : ∀ t : Fin T,
          dualLt X f g (γU t) Pbar pBarStar ≤
            (∫ H, dualLt X f g (γU t) (P t)
              (bigdPrice g γU (canonicalArgmaxSel h) K α (t.1 / K) H) ∂(Measure.pi P)) +
              (q + 1) * ((m : ℝ) + 1) * wDist (P t) Pbar := fun t ↦ by
        have hpt : ∀ H : Fin T → Θ,
            dualLt X f g (γU t) Pbar pBarStar ≤
              dualLt X f g (γU t) (P t)
                (bigdPrice g γU (canonicalArgmaxSel h) K α (t.1 / K) H) +
                (q + 1) * ((m : ℝ) + 1) * wDist (P t) Pbar := fun H ↦ by
          let p := bigdPrice g γU (canonicalArgmaxSel h) K α (t.1 / K) H
          have hp_box : ∀ i : Fin m, p i ∈ Icc 0 (q + 1) := fun i ↦
            ⟨bigdPrice_nonneg (t.1 / K) H i,
             (lem_batch h hf0 hγU_nn hK hα.le (canonicalArgmaxSel_mem_X h)
               (canonicalArgmaxSel_opt h) (t.1 / K) H i).trans (by linarith)⟩
          have h1 : dualLt X f g (γU t) Pbar pBarStar ≤ dualLt X f g (γU t) Pbar p :=
            hmin_lt t (bigdPrice_nonneg (g := g) (γ := γU)
              (xSel := canonicalArgmaxSel h) (K := K) (α := α) (t.1 / K) H)
          have h2 := abs_dualLQ_sub_le_wDist h Pbar (P t) hp_box
          rw [hmax_q1, wDist_comm h Pbar (P t)] at h2
          have hsub : dualLt X f g (γU t) Pbar p - dualLt X f g (γU t) (P t) p =
              dualLQ X f g Pbar p - dualLQ X f g (P t) p := by
            rw [dualLt_def, dualLt_def]; ring
          have h2' : dualLt X f g (γU t) Pbar p - dualLt X f g (γU t) (P t) p ≤
              (q + 1) * ((m : ℝ) + 1) * wDist (P t) Pbar := by
            rw [hsub]; exact (le_abs_self _).trans h2
          change dualLt X f g (γU t) Pbar pBarStar ≤
            dualLt X f g (γU t) (P t) p + (q + 1) * ((m : ℝ) + 1) * wDist (P t) Pbar
          linarith
        have hint := integral_mono (integrable_const _)
          ((integrable_dualLt_bigdPrice h P γU (measurable_canonicalArgmaxSel h)
            (canonicalArgmaxSel_mem_X h) K hα.le t).add
            (integrable_const ((q + 1) * ((m : ℝ) + 1) * wDist (P t) Pbar)))
          hpt
        dsimp only [Pi.add_apply] at hint
        rw [integral_add
          (integrable_dualLt_bigdPrice h P γU (measurable_canonicalArgmaxSel h)
            (canonicalArgmaxSel_mem_X h) K hα.le t)
          (integrable_const _)] at hint
        simpa using hint
      have hsum_t : ∑ t : Fin T, dualLt X f g (γU t) Pbar pBarStar ≤
          (∑ t : Fin T, ∫ H, dualLt X f g (γU t) (P t)
            (bigdPrice g γU (canonicalArgmaxSel h) K α (t.1 / K) H) ∂(Measure.pi P)) +
            (q + 1) * ((m : ℝ) + 1) * wbnb P := by
        calc ∑ t : Fin T, dualLt X f g (γU t) Pbar pBarStar
            ≤ ∑ t : Fin T,
                ((∫ H, dualLt X f g (γU t) (P t)
                  (bigdPrice g γU (canonicalArgmaxSel h) K α (t.1 / K) H) ∂(Measure.pi P)) +
                  (q + 1) * ((m : ℝ) + 1) * wDist (P t) Pbar) :=
              Finset.sum_le_sum fun t _ ↦ hper_t t
          _ = (∑ t : Fin T, ∫ H, dualLt X f g (γU t) (P t)
                (bigdPrice g γU (canonicalArgmaxSel h) K α (t.1 / K) H) ∂(Measure.pi P)) +
                (q + 1) * ((m : ℝ) + 1) * wbnb P := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, wbnb_def]
      have hγU_cap : ∀ i : Fin m, ∑ t : Fin T, γU t i ≤ c i := fun i ↦ by
        simp only [γU, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_div_cancel₀ _ hT_ne]
      have hγU_bd : ∀ i : Fin m, (∀ t : Fin T, γU t i ≤ 1) ∨ (∀ t : Fin T, 1 ≤ γU t i) := fun i ↦ by
        rcases le_total (c i / (T : ℝ)) 1 with hle | hge
        · exact Or.inl fun _ ↦ hle
        · exact Or.inr fun _ ↦ hge
      have hmaster := bigd_expected_sub_dualLt_le h hf0 hc P hγU_nn hγU_cap hγU_bd
        (measurable_canonicalArgmaxSel h) (canonicalArgmaxSel_mem_X h) (canonicalArgmaxSel_opt h)
        hK hα
      have h2 : 0 ≤ 2 * (T : ℝ) * (K : ℝ) * α := by positivity
      linarith
    · push Not at hαK
      have h2T := expectedRegret_le_two_mul h hc P
        (bigdPolicy h hc (fun _ i ↦ c i / (T : ℝ)) K hK α)
      have h2T_le : 2 * (T : ℝ) ≤ 2 * (T : ℝ) * (K : ℝ) * α := by
        have : (T : ℝ) ≤ (T : ℝ) * (α * (K : ℝ)) :=
          le_mul_of_one_le_right (Nat.cast_nonneg T) hαK.le
        linarith
      have hrest : 0 ≤ ((m : ℝ) / 2) * (T : ℝ) * (K : ℝ) * α + (m : ℝ) * q ^ 2 / α +
          (m : ℝ) * q * (K : ℝ) + q * (m : ℝ) + (q + 1) * ((m : ℝ) + 1) * wbnb P := by positivity
      linarith

end BatchedMainTheorems

end Papers.arxiv_2012_06961
