module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Griffiths, Christoph Koch, Matheus
   Secco, "Deviation probabilities for arithmetic progressions and irregular discrete
   structures", arXiv:2012.09280, https://arxiv.org/abs/2012.09280, DOI:
   https://doi.org/10.1214/23-ejp1012. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2012_09280.Approximation
public import Papers.arxiv_2012_09280.QuadraticVariation

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree-Process Moderate Deviations (`sec:main`, `prop:main`)

Formalization of Section 7 (`\label{sec:main}`, `\label{prop:main}`) of Griffiths–Koch–Secco
(`arXiv:2012.09280`):

1. **Signed exponential tail bounds**: `degreeProcess_signed_tail_bounds`, proved via Freedman's
   inequality, converse Freedman's inequality, a conditional stopped-event martingale drop bound,
   and quadratic-variation concentration (`degreeQuadVar_close`).
2. **Degree-process moderate deviations (`prop:main`)**: log-rate limits
   `degreeProcess_tail_upper_tendsto_log_div` / `degreeProcess_tail_lower_tendsto_log_div` and
   exponential asymptotics `degreeProcess_tail_upper`, `degreeProcess_tail_lower`, and
   `degreeProcess_tail`.

## Main declarations

- `Papers.«arxiv-2012.09280».PropMainAsymp`
- `Papers.«arxiv-2012.09280».prop_main_asymp`
- `Papers.«arxiv-2012.09280».degreeProcess_signed_tail_bounds`
- `Papers.«arxiv-2012.09280».degreeProcess_tail_upper_tendsto_log_div`
- `Papers.«arxiv-2012.09280».degreeProcess_tail_lower_tendsto_log_div`
- `Papers.«arxiv-2012.09280».degreeProcess_tail_upper`
- `Papers.«arxiv-2012.09280».degreeProcess_tail_lower`
- `Papers.«arxiv-2012.09280».degreeProcess_tail`

## Source correspondence

`irreg.tex`:
- Sec. 7 (`\label{sec:main}`, `\label{prop:main}`): `PropMainAsymp`, `prop_main_asymp`,
  `degreeProcess_signed_tail_bounds`, `degreeProcess_tail_upper_tendsto_log_div`,
  `degreeProcess_tail_lower_tendsto_log_div`, `degreeProcess_tail_upper`,
  `degreeProcess_tail_lower`, `degreeProcess_tail`.

## Formalization notes

None for this module.
-/

public section

namespace Papers.arxiv_2012_09280

open Filter MeasureTheory ProbabilityTheory TauCeti Asymptotics
open scoped ENNReal Finset NNReal Topology

/-! ### 1. Conditional Shifted Martingale and Asymptotic Rate Helpers -/

section Helpers

private lemma cond_setIntegral_eq {V : Type*} [Fintype V] {E A : Set (VertexOrdering V)}
    (f : VertexOrdering V → ℝ) :
    ∫ ω in A, f ω ∂((uniformOrderingMeasure V)[|E]) =
      ((uniformOrderingMeasure V E)⁻¹).toReal *
        ∫ ω in A ∩ E, f ω ∂(uniformOrderingMeasure V) := by
  let μ := uniformOrderingMeasure V
  have hres : (μ[|E]).restrict A = (μ E)⁻¹ • μ.restrict (A ∩ E) := by
    rw [ProbabilityTheory.cond, Measure.restrict_smul,
      Measure.restrict_restrict MeasurableSet.of_discrete]
  rw [hres, integral_smul_measure, smul_eq_mul]

private lemma cond_condExp_ae_eq {V : Type*} [Fintype V] {p : ℕ}
    {E : Set (VertexOrdering V)} (hEm : MeasurableSet[orderingFiltration V p] E)
    (hE : uniformOrderingMeasure V E ≠ 0) (k : ℕ) (f : VertexOrdering V → ℝ) :
    ((uniformOrderingMeasure V)[|E])[f | orderingFiltration V (p + k)] =ᵐ[
      (uniformOrderingMeasure V)[|E]]
      (uniformOrderingMeasure V)[f | orderingFiltration V (p + k)] := by
  let μ := uniformOrderingMeasure V
  let ν := μ[|E]
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure hE
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((orderingFiltration V).le (p + k))
    Integrable.of_finite (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun A hA _ ↦ ?_)
    (stronglyMeasurable_condExp.aestronglyMeasurable)).symm
  have hAE : MeasurableSet[orderingFiltration V (p + k)] (A ∩ E) :=
    hA.inter ((orderingFiltration V).mono (Nat.le_add_right p k) E hEm)
  rw [cond_setIntegral_eq, cond_setIntegral_eq]
  congr 1
  exact @MeasureTheory.setIntegral_condExp (VertexOrdering V) ℝ (orderingFiltration V (p + k)) ⊤
    μ f (A ∩ E) _ _ _ ((orderingFiltration V).le (p + k)) inferInstance Integrable.of_finite hAE

private lemma eq_of_ae_eq_cond_uniformOrderingMeasure {V : Type*} [Fintype V]
    {E : Set (VertexOrdering V)} (_hE : uniformOrderingMeasure V E ≠ 0)
    {f g : VertexOrdering V → ℝ} (h : f =ᵐ[(uniformOrderingMeasure V)[|E]] g)
    {ω : VertexOrdering V} (hω : ω ∈ E) : f ω = g ω := by
  let μ := uniformOrderingMeasure V
  by_contra hne
  have hsub : ({ω} : Set (VertexOrdering V)) ⊆ {ω' | f ω' ≠ g ω'} :=
    fun _ h' ↦ (Set.mem_singleton_iff.mp h') ▸ hne
  have hle : (μ[|E]) {ω} ≤ 0 := (ae_iff.mp h) ▸ measure_mono hsub
  have hEω : E ∩ {ω} = {ω} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hω)
  rw [nonpos_iff_eq_zero, ProbabilityTheory.cond_apply MeasurableSet.of_discrete, hEω,
    uniformOrderingMeasure_singleton] at hle
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top μ E))
    (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) hle

private lemma le_of_ae_le_uniformOrderingMeasure {V : Type*} [Fintype V]
    {f g : VertexOrdering V → ℝ} (h : f ≤ᵐ[uniformOrderingMeasure V] g)
    (ω : VertexOrdering V) : f ω ≤ g ω := by
  by_contra hlt
  have hle := measure_mono (μ := uniformOrderingMeasure V)
    (fun _ h' ↦ (Set.mem_singleton_iff.mp h') ▸ hlt : ({ω} : Set _) ⊆ {ω' | ¬ f ω' ≤ g ω'})
  rw [ae_iff.mp h, nonpos_iff_eq_zero, uniformOrderingMeasure_singleton] at hle
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _) hle

private def shiftedOrderingFiltration (V : Type*) [Fintype V] (p : ℕ) :
    Filtration ℕ (⊤ : MeasurableSpace (VertexOrdering V)) where
  seq n := orderingFiltration V (p + n)
  mono' _ _ h := (orderingFiltration V).mono (Nat.add_le_add_left h p)
  le' _ := le_top

private lemma cond_shifted_stopped_martingale {V : Type*} [Fintype V]
    {S : ℕ → VertexOrdering V → ℝ}
    (hS : Martingale S (orderingFiltration V) (uniformOrderingMeasure V))
    {p m : ℕ} (hpm : p ≤ m) {E : Set (VertexOrdering V)}
    (hEm : MeasurableSet[orderingFiltration V p] E)
    (hE : uniformOrderingMeasure V E ≠ 0) {R : ℝ}
    (hstep : ∀ i ∈ Finset.Icc 1 m, ∀ᵐ ω ∂uniformOrderingMeasure V, |S i ω - S (i - 1) ω| ≤ R) :
    let ν := (uniformOrderingMeasure V)[|E]
    let 𝒢 := shiftedOrderingFiltration V p
    let M : ℕ → VertexOrdering V → ℝ := fun n ω ↦ S (min (p + n) m) ω - S p ω
    IsProbabilityMeasure ν ∧
      Martingale M 𝒢 ν ∧
      (∀ i ∈ Finset.Icc 1 (m - p), ∀ᵐ ω ∂ν, |M i ω - M (i - 1) ω| ≤ R) ∧
      (∀ ω ∈ E, predictableQuadVariation M 𝒢 ν (m - p) ω ≤
        predictableQuadVariation S (orderingFiltration V) (uniformOrderingMeasure V) m ω) := by
  let μ := uniformOrderingMeasure V
  let ν := μ[|E]
  let 𝒢 := shiftedOrderingFiltration V p
  let M : ℕ → VertexOrdering V → ℝ := fun n ω ↦ S (min (p + n) m) ω - S p ω
  have hν : IsProbabilityMeasure ν := cond_isProbabilityMeasure hE
  have hadapt : StronglyAdapted 𝒢 M := fun n ↦
    ((hS.stronglyAdapted (min (p + n) m)).mono
      ((orderingFiltration V).mono (min_le_left (p + n) m))).sub
      ((hS.stronglyAdapted p).mono ((orderingFiltration V).mono (Nat.le_add_right p n)))
  have hM_mg : Martingale M 𝒢 ν := by
    refine martingale_of_condExp_sub_eq_zero_nat hadapt (fun _ ↦ Integrable.of_finite) fun j ↦ ?_
    by_cases hjm : p + j < m
    · have hdiff : M (j + 1) - M j = S (p + j + 1) - S (p + j) := by
        ext ω
        simp only [M, Pi.sub_apply, show min (p + (j + 1)) m = p + j + 1 by omega,
          show min (p + j) m = p + j by omega]
        ring
      rw [hdiff]
      refine (ae_eq_condExp_of_forall_setIntegral_eq (𝒢.le j) Integrable.of_finite
        (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun A hA _ ↦ ?_)
        stronglyMeasurable_zero.aestronglyMeasurable).symm
      have hAE : MeasurableSet[orderingFiltration V (p + j)] (A ∩ E) :=
        hA.inter ((orderingFiltration V).mono (Nat.le_add_right p j) E hEm)
      simp only [Pi.zero_apply, integral_zero]
      rw [cond_setIntegral_eq]
      have hint_eq : ∫ ω in A ∩ E, (S (p + j + 1) - S (p + j)) ω ∂μ = 0 := by
        simp only [Pi.sub_apply]
        rw [integral_sub Integrable.of_finite.integrableOn Integrable.of_finite.integrableOn]
        have hce : ∫ ω in A ∩ E, S (p + j + 1) ω ∂μ =
            ∫ ω in A ∩ E, μ[S (p + j + 1) | orderingFiltration V (p + j)] ω ∂μ :=
          (@MeasureTheory.setIntegral_condExp (VertexOrdering V) ℝ (orderingFiltration V (p + j)) ⊤
            μ (S (p + j + 1)) (A ∩ E) _ _ _ ((orderingFiltration V).le (p + j)) inferInstance
            Integrable.of_finite hAE).symm
        rw [hce, integral_congr_ae ((hS.2 (p + j) (p + j + 1) (Nat.le_succ _)).restrict), sub_self]
      rw [hint_eq, mul_zero]
    · have hdiff : M (j + 1) - M j = 0 := by
        ext ω
        simp only [M, Pi.sub_apply, Pi.zero_apply,
          Nat.min_eq_right (by omega : m ≤ p + (j + 1)),
          Nat.min_eq_right (by omega : m ≤ p + j), sub_self]
      rw [hdiff, condExp_zero]
  have hM_step : ∀ i ∈ Finset.Icc 1 (m - p), ∀ᵐ ω ∂ν, |M i ω - M (i - 1) ω| ≤ R := by
    intro i hi
    obtain ⟨hi1, him⟩ := Finset.mem_Icc.mp hi
    refine cond_absolutelyContinuous ?_
    filter_upwards [hstep (p + i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)] with ω hω
    have h1 : min (p + i) m = p + i := Nat.min_eq_left (by omega)
    have h2 : min (p + (i - 1)) m = p + i - 1 := by
      rw [Nat.min_eq_left (by omega)]; omega
    simpa only [M, h1, h2, sub_sub_sub_cancel_right] using hω
  have hM_qv : ∀ ω ∈ E, predictableQuadVariation M 𝒢 ν (m - p) ω ≤
      predictableQuadVariation S (orderingFiltration V) μ m ω := fun ω hω ↦ by
    rw [predictableQuadVariation_def, predictableQuadVariation_def]
    have hterm_eq : ∀ k ∈ Finset.range (m - p),
        ν[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | 𝒢 k] ω =
          μ[fun ω' ↦ ‖S (p + k + 1) ω' - S (p + k) ω'‖ ^ 2 | orderingFiltration V (p + k)] ω := by
      intro k hk
      have hk_lt : k < m - p := Finset.mem_range.mp hk
      have hfn : (fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2) =
          fun ω' ↦ ‖S (p + k + 1) ω' - S (p + k) ω'‖ ^ 2 := by
        ext ω'
        simp only [M, Nat.min_eq_left (by omega : p + (k + 1) ≤ m),
          Nat.min_eq_left (by omega : p + k ≤ m), sub_sub_sub_cancel_right, add_assoc]
      rw [hfn]
      exact eq_of_ae_eq_cond_uniformOrderingMeasure hE (cond_condExp_ae_eq hEm hE k _) hω
    have hS_nn : ∀ j : ℕ, 0 ≤ μ[fun ω' ↦ ‖S (j + 1) ω' - S j ω'‖ ^ 2 |
        orderingFiltration V j] ω := fun j ↦
      le_of_ae_le_uniformOrderingMeasure
        (condExp_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (m := orderingFiltration V j)) ω
    calc ∑ k ∈ Finset.range (m - p), ν[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | 𝒢 k] ω
        = ∑ k ∈ Finset.range (m - p),
            μ[fun ω' ↦ ‖S (p + k + 1) ω' - S (p + k) ω'‖ ^ 2 | orderingFiltration V (p + k)] ω :=
          Finset.sum_congr rfl hterm_eq
      _ = ∑ j ∈ (Finset.range (m - p)).map ⟨fun k ↦ p + k, add_right_injective p⟩,
            μ[fun ω' ↦ ‖S (j + 1) ω' - S j ω'‖ ^ 2 | orderingFiltration V j] ω := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑ j ∈ Finset.range m,
            μ[fun ω' ↦ ‖S (j + 1) ω' - S j ω'‖ ^ 2 | orderingFiltration V j] ω := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun j _ _ ↦ hS_nn j)
          obtain ⟨k, hk, hjk⟩ := Finset.mem_map.mp hj
          dsimp only [Function.Embedding.coeFn_mk] at hjk
          rw [Finset.mem_range] at hk ⊢; omega
  exact ⟨hν, hM_mg, hM_step, hM_qv⟩

private lemma real_log_le_inv_mul_rpow {x p : ℝ} (hx : 0 < x) (hp : 0 < p) :
    Real.log x ≤ (1 / p) * x ^ p := by
  have h1 : Real.log (x ^ p) ≤ x ^ p :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx p)).trans (by linarith)
  rw [Real.log_rpow hx] at h1
  rw [one_div_mul_eq_div, le_div_iff₀' hp]
  exact h1

private lemma log_const_mul_sq_isLittleO_tN (m : ℕ → ℕ)
    (ht_lb : (fun N : ℕ ↦ Real.log N / N) =o[atTop] fun N ↦ (m N : ℝ) / N) :
    ∀ B : ℝ, ∀ c > 0, ∀ᶠ N : ℕ in atTop,
      B + 2 * Real.log (N : ℝ) ≤ c * (((m N : ℝ) / N) * N) := by
  intro B c hc
  have hlog_ge1 : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    tendsto_atTop.mp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 1
  have hlog_tN : (fun N : ℕ ↦ Real.log N) =o[atTop] fun N ↦ ((m N : ℝ) / N) * N := by
    rw [Asymptotics.isLittleO_iff]
    intro δ hδ
    filter_upwards [Asymptotics.isLittleO_iff.mp ht_lb hδ, eventually_ge_atTop 1] with N hN _
    have hN_pos : (0 : ℝ) < N := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hN_pos,
      abs_of_nonneg (by positivity : 0 ≤ (m N : ℝ) / N), div_le_iff₀ hN_pos] at hN
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ ((m N : ℝ) / N) * N)]
    nlinarith
  have h1 : ∀ᶠ N : ℕ in atTop, 2 * Real.log (N : ℝ) ≤ (c / 2) * (((m N : ℝ) / N) * N) := by
    filter_upwards [Asymptotics.isLittleO_iff.mp hlog_tN (by positivity : 0 < c / 4),
      hlog_ge1] with N hN hlogN
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith), Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ ((m N : ℝ) / N) * N)] at hN
    linarith
  have hB : ∀ᶠ N : ℕ in atTop, B ≤ (c / 2) * (((m N : ℝ) / N) * N) := by
    have htN_top : Tendsto (fun N : ℕ ↦ ((m N : ℝ) / N) * N) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      filter_upwards [Asymptotics.isLittleO_iff.mp hlog_tN one_pos, hlog_ge1] with N hN hlogN
      simpa [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Real.log N),
        abs_of_nonneg (by positivity : 0 ≤ ((m N : ℝ) / N) * N)] using hN
    filter_upwards [tendsto_atTop.mp htN_top (B / (c / 2))] with N hN
    exact (div_le_iff₀' (by positivity : 0 < c / 2)).mp hN
  filter_upwards [h1, hB] with N hN1 hNB
  linarith

/-- Asymptotic rate and denominator bounds for `prop:main` and `thm:main`. -/
structure PropMainAsymp (k r : ℕ) (C : ℝ)
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N)) (m : ℕ → ℕ) (a : ℕ → ℝ) : Prop where
  /-- Eventually `0 < t_N ≤ 1 / 2`, `m_N ≤ N`, and `1 ≤ N`. -/
  t_pos : ∀ᶠ N : ℕ in atTop, 0 < (m N : ℝ) / N ∧ (m N : ℝ) / N ≤ 1 / 2 ∧ m N ≤ N ∧ 1 ≤ N
  /-- Eventually the variance denominator lies between `t^{2k-1} N^{2r-1} / (2C)` and
  `C^2 t^{2k-1} N^{2r-1}`. -/
  den_bounds : ∀ᶠ N : ℕ in atTop,
    ((m N : ℝ) / N) ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) / (2 * C) ≤
        ((m N : ℝ) / N) ^ (2 * k - 1) * (1 - (m N : ℝ) / N) * (H N).degreeVariance * N ∧
      ((m N : ℝ) / N) ^ (2 * k - 1) * (1 - (m N : ℝ) / N) * (H N).degreeVariance * N ≤
        C ^ 2 * ((m N : ℝ) / N) ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1)
  /-- Eventually the exponential rate is strictly positive. -/
  rate_pos : ∀ᶠ N : ℕ in atTop,
    0 < (a N) ^ 2 / (2 * (((m N : ℝ) / N) ^ (2 * k - 1) * (1 - (m N : ℝ) / N) *
      (H N).degreeVariance * N))
  /-- The exponential rate tends to `∞`. -/
  rate_top : Tendsto (fun N : ℕ ↦
    (a N) ^ 2 / (2 * (((m N : ℝ) / N) ^ (2 * k - 1) * (1 - (m N : ℝ) / N) *
      (H N).degreeVariance * N))) atTop atTop
  /-- The exponential rate is `o(m_N)`. -/
  rate_o_tN : (fun N : ℕ ↦
    (a N) ^ 2 / (2 * (((m N : ℝ) / N) ^ (2 * k - 1) * (1 - (m N : ℝ) / N) *
      (H N).degreeVariance * N))) =o[atTop] fun N ↦ ((m N : ℝ) / N) * N
  /-- Normalized squared deviation tends to `∞`. -/
  a_sq_div_top : Tendsto (fun N : ℕ ↦
    (a N) ^ 2 / (((m N : ℝ) / N) ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1))) atTop atTop
  /-- Jump-size product `R_N a_N` is `o(t^{2k-1} N^{2r-1})`. -/
  Ra_o : ∀ ε > 0, ∀ᶠ N : ℕ in atTop,
    C * ((m N : ℝ) / N) ^ (k - 1) * (N : ℝ) ^ (r - 1) * a N ≤
      ε * ((m N : ℝ) / N) ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1)

/-- Derives all asymptotic rate and variance bounds in `PropMainAsymp` from the `prop:main`
hypotheses. -/
theorem prop_main_asymp {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) {C : ℝ} (hC : 0 < C)
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (m : ℕ → ℕ) (ht_lb : (fun N : ℕ ↦ Real.log N / N) =o[atTop] fun N ↦ (m N : ℝ) / N)
    (ht_ub : ∀ᶠ N : ℕ in atTop, (m N : ℝ) / N ≤ 1 / 2)
    (a : ℕ → ℝ) (ha_pos : ∀ᶠ N : ℕ in atTop, 0 < a N)
    (ha_lb : (fun N : ℕ ↦ ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2))
      =o[atTop] a)
    (ha_ub : a =o[atTop] fun N : ℕ ↦ ((m N : ℝ) / N) ^ k * (N : ℝ) ^ r) :
    PropMainAsymp k r C H m a := by
  let t : ℕ → ℝ := fun N ↦ (m N : ℝ) / N
  let D : ℕ → ℝ := fun N ↦ t N ^ (2 * k - 1) * (1 - t N) * (H N).degreeVariance * N
  let rate : ℕ → ℝ := fun N ↦ (a N) ^ 2 / (2 * D N)
  have hlog_pos : ∀ᶠ N : ℕ in atTop, 0 < Real.log (N : ℝ) :=
    tendsto_atTop.mp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 1 |>.mono
      fun _ h ↦ lt_of_lt_of_le zero_lt_one h
  have ht_pos : ∀ᶠ N : ℕ in atTop, 0 < t N ∧ t N ≤ 1 / 2 ∧ m N ≤ N ∧ 1 ≤ N := by
    filter_upwards [Asymptotics.isLittleO_iff.mp ht_lb one_pos, ht_ub, hlog_pos,
      eventually_ge_atTop 1] with N hN htN hlog hN1
    have hN_pos : (0 : ℝ) < N := by positivity
    have hl_pos : 0 < Real.log N / N := div_pos hlog hN_pos
    rw [Real.norm_eq_abs, abs_of_pos hl_pos, Real.norm_eq_abs,
      abs_of_nonneg (by dsimp only [t]; positivity : 0 ≤ t N), one_mul] at hN
    have hmN : m N ≤ N := by
      have : (m N : ℝ) ≤ N := (div_le_iff₀ hN_pos).mp htN |>.trans (by linarith)
      exact Nat.cast_le.mp this
    exact ⟨lt_of_lt_of_le hl_pos hN, htN, hmN, hN1⟩
  have hden : ∀ᶠ N : ℕ in atTop,
      t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) / (2 * C) ≤ D N ∧
        D N ≤ C ^ 2 * t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) := by
    filter_upwards [ht_pos, hmax, hvar] with N ⟨ht0, ht12, _, hN1⟩ hmaxN hvarN
    have hN_pos : (0 : ℝ) < N := by positivity
    have h1mt_lb : 1 / 2 ≤ 1 - t N := by linarith
    have h1mt_ub : 1 - t N ≤ 1 := by linarith
    have hN_pow : (N : ℝ) ^ (2 * r - 2) * N = (N : ℝ) ^ (2 * r - 1) := by
      rw [← pow_succ, show 2 * r - 2 + 1 = 2 * r - 1 by omega]
    have hvar_ub : (H N).degreeVariance ≤ C ^ 2 * (N : ℝ) ^ (2 * r - 2) := by
      have h2m : (H N).degreeSecondMoment ≤ C ^ 2 * (N : ℝ) ^ (2 * r - 2) := by
        rw [(H N).degreeSecondMoment_def, Fintype.card_fin, div_le_iff₀ hN_pos]
        have h2r : (r - 1) * 2 = 2 * r - 2 := by omega
        calc ∑ x : Fin N, (H N).degree x ^ 2
            ≤ ∑ _x : Fin N, C ^ 2 * (N : ℝ) ^ (2 * r - 2) := Finset.sum_le_sum fun x _ ↦ by
              have hdx : (H N).degree x ≤ C * (N : ℝ) ^ (r - 1) := by
                have h1 := (H N).degree_le_pow_mul_maxSetDegree (by omega : 1 ≤ r) hrk x
                rw [Fintype.card_fin] at h1
                exact h1.trans ((mul_le_mul_of_nonneg_left hmaxN (by positivity)).trans_eq
                  (mul_comm _ _))
              have hsq := pow_le_pow_left₀ ((H N).degree_nonneg x) hdx 2
              rw [mul_pow, ← pow_mul, h2r] at hsq
              exact hsq
          _ = C ^ 2 * (N : ℝ) ^ (2 * r - 2) * N := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      exact ((H N).degreeVariance_eq_sub_sq ▸ sub_le_self _ (sq_nonneg _)).trans h2m
    refine ⟨?_, ?_⟩
    · calc t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) / (2 * C)
          = t N ^ (2 * k - 1) * (1 / 2) * ((N : ℝ) ^ (2 * r - 2) / C) * N := by
            rw [← hN_pow]; ring
        _ ≤ D N := by
            dsimp only [D]
            have htpow : 0 ≤ t N ^ (2 * k - 1) := by positivity
            gcongr
    · calc D N = t N ^ (2 * k - 1) * (1 - t N) * (H N).degreeVariance * N := rfl
        _ ≤ t N ^ (2 * k - 1) * 1 * (C ^ 2 * (N : ℝ) ^ (2 * r - 2)) * N := by
            have htpow : 0 ≤ t N ^ (2 * k - 1) := by positivity
            have hdn : 0 ≤ (H N).degreeVariance := (H N).degreeVariance_nonneg
            gcongr
        _ = C ^ 2 * t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) := by
            rw [← hN_pow]; ring
  have hrate_pos : ∀ᶠ N : ℕ in atTop, 0 < rate N := by
    filter_upwards [ht_pos, hden, ha_pos] with N ⟨ht0, _, _, hN1⟩ ⟨hD_lb, _⟩ ha0
    have hD_pos : 0 < D N := lt_of_lt_of_le (by positivity) hD_lb
    dsimp only [rate]; positivity
  have ha_sq_top : Tendsto (fun N : ℕ ↦
      (a N) ^ 2 / (t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1))) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    set M : ℝ := max B 1
    have hM : 0 < M := by positivity
    filter_upwards [Asymptotics.isLittleO_iff.mp ha_lb (by positivity : 0 < 1 / Real.sqrt M),
      ht_pos, ha_pos] with N hN ⟨ht0, _, _, hN1⟩ ha0
    have hN_pos : (0 : ℝ) < N := by positivity
    have hpow_nn : 0 ≤ t N ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hpow_nn, Real.norm_eq_abs, abs_of_pos ha0] at hN
    have hle : t N ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2) * Real.sqrt M ≤ a N :=
      calc t N ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2) * Real.sqrt M
          ≤ (1 / Real.sqrt M * a N) * Real.sqrt M :=
            mul_le_mul_of_nonneg_right hN (Real.sqrt_nonneg M)
        _ = a N := by field_simp [Real.sqrt_ne_zero'.mpr hM]
    have hsq := pow_le_pow_left₀ (by positivity) hle 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hM.le] at hsq
    have ht_sq : (t N ^ ((k : ℝ) - 1 / 2)) ^ 2 = t N ^ (2 * k - 1) := by
      rw [← Real.rpow_two, ← Real.rpow_mul ht0.le,
        show ((k : ℝ) - 1 / 2) * 2 = ((2 * k - 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
          ring,
        Real.rpow_natCast]
    have hN_sq : ((N : ℝ) ^ ((r : ℝ) - 1 / 2)) ^ 2 = (N : ℝ) ^ (2 * r - 1) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hN_pos.le,
        show ((r : ℝ) - 1 / 2) * 2 = ((2 * r - 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * r), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
          ring,
        Real.rpow_natCast]
    rw [ht_sq, hN_sq] at hsq
    exact (le_max_left B 1).trans ((le_div_iff₀ (by positivity)).mpr (by linarith))
  have hrate_top : Tendsto rate atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (ha_sq_top.const_mul_atTop (by positivity : (0 : ℝ) < 1 / (2 * C ^ 2)))
    filter_upwards [ht_pos, hden, ha_pos] with N ⟨ht0, _, _, hN1⟩ ⟨hD_lb, hD_ub⟩ ha0
    have hD_pos : 0 < D N := lt_of_lt_of_le (by positivity) hD_lb
    have hden_pos : 0 < t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) := by positivity
    dsimp only [rate]
    calc 1 / (2 * C ^ 2) * ((a N) ^ 2 / (t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1)))
        = (a N) ^ 2 / (2 * (C ^ 2 * t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1))) := by ring
      _ ≤ (a N) ^ 2 / (2 * D N) := by gcongr
  have hrate_o : rate =o[atTop] fun N ↦ t N * N := by
    rw [Asymptotics.isLittleO_iff]
    intro δ hδ
    filter_upwards [Asymptotics.isLittleO_iff.mp ha_ub (Real.sqrt_pos.mpr (div_pos hδ hC)),
      ht_pos, hden, ha_pos] with N hN ⟨ht0, _, _, hN1⟩ ⟨hD_lb, _⟩ ha0
    have hN_pos : (0 : ℝ) < N := by positivity
    have hD_pos : 0 < D N := lt_of_lt_of_le (by positivity) hD_lb
    rw [Real.norm_eq_abs, abs_of_pos ha0, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ t N ^ k * (N : ℝ) ^ r)] at hN
    have hsq := pow_le_pow_left₀ ha0.le hN 2
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, ← pow_mul, ← pow_mul,
      show k * 2 = (2 * k - 1) + 1 by omega, show r * 2 = (2 * r - 1) + 1 by omega,
      pow_add, pow_one, pow_add, pow_one] at hsq
    have hrat : rate N ≤ δ * (t N * N) := by
      dsimp only [rate]
      rw [div_le_iff₀ (by positivity)]
      calc (a N) ^ 2
          ≤ (δ / C) * (t N ^ (2 * k - 1) * t N * ((N : ℝ) ^ (2 * r - 1) * N)) := hsq
        _ = δ * (t N * N) * (2 * (t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) / (2 * C))) := by
            field_simp [hC.ne']
        _ ≤ δ * (t N * N) * (2 * D N) := by
            have : 0 ≤ δ * (t N * N) := by positivity
            gcongr
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [rate]; positivity),
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hrat
  have hRa_o : ∀ ε > 0, ∀ᶠ N : ℕ in atTop,
      C * t N ^ (k - 1) * (N : ℝ) ^ (r - 1) * a N ≤
        ε * t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) := by
    intro ε hε
    filter_upwards [Asymptotics.isLittleO_iff.mp ha_ub (div_pos hε hC),
      ht_pos, ha_pos] with N hN ⟨ht0, _, _, hN1⟩ ha0
    rw [Real.norm_eq_abs, abs_of_pos ha0, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ t N ^ k * (N : ℝ) ^ r)] at hN
    have hkt : t N ^ (k - 1) * t N ^ k = t N ^ (2 * k - 1) := by
      rw [← pow_add, show (k - 1) + k = 2 * k - 1 by omega]
    have hrN : (N : ℝ) ^ (r - 1) * (N : ℝ) ^ r = (N : ℝ) ^ (2 * r - 1) := by
      rw [← pow_add, show (r - 1) + r = 2 * r - 1 by omega]
    calc C * t N ^ (k - 1) * (N : ℝ) ^ (r - 1) * a N
        ≤ C * t N ^ (k - 1) * (N : ℝ) ^ (r - 1) * ((ε / C) * (t N ^ k * (N : ℝ) ^ r)) := by
          gcongr
      _ = ε * (t N ^ (k - 1) * t N ^ k) * ((N : ℝ) ^ (r - 1) * (N : ℝ) ^ r) := by
          field_simp [hC.ne']
      _ = ε * t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) := by rw [hkt, hrN]
  exact ⟨ht_pos, hden, hrate_pos, hrate_top, hrate_o, ha_sq_top, hRa_o⟩

end Helpers

/-! ### 2. Degree-Process Moderate Deviations (`prop:main`) -/

section PropMain

private lemma degreeProcess_signed_step_bound {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {C : ℝ} {N m : ℕ} (H : WeightedUniformHypergraph k (Fin N))
    (hmaxN : H.maxSetDegree r ≤ C) (htN_ub : (m : ℝ) / N ≤ 1 / 2) (hmN : m ≤ N)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∀ i ∈ Finset.Icc 1 m, ∀ᵐ σ ∂uniformOrderingMeasure (Fin N),
      |(s • degreeMartingale H m) i σ - (s • degreeMartingale H m) (i - 1) σ| ≤
        C * ((m : ℝ) / N) ^ (k - 1) * (N : ℝ) ^ (r - 1) := by
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  let tN : ℝ := (m : ℝ) / N
  intro i hi
  obtain ⟨hi1, him⟩ := Finset.mem_Icc.mp hi
  refine ae_of_all _ fun σ ↦ ?_
  have hdiff : (s • degreeMartingale H m) i σ - (s • degreeMartingale H m) (i - 1) σ =
      s * ((tN ^ (k - 1) * (1 - tN) / (1 - (i : ℝ) / N)) * H.centeredIncrement 1 i σ) := by
    have hsub := degreeMartingale_succ_sub H m (i - 1) σ
    rw [Nat.sub_add_cancel hi1, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : i - 1 < m) h)]
      at hsub
    simp only [Pi.smul_apply, smul_eq_mul, Fintype.card_fin] at hsub ⊢
    rw [← mul_sub, hsub]
  rw [hdiff, abs_mul, hs_abs, one_mul, abs_mul]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have ht_nn : 0 ≤ tN := by dsimp only [tN]; positivity
  have h1mt_nn : 0 ≤ 1 - tN := by linarith
  have hi_le : (i : ℝ) / N ≤ tN :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr him) hN_pos.le
  have h1mi_pos : 0 < 1 - (i : ℝ) / N := by linarith
  have hcoeff_nn : 0 ≤ tN ^ (k - 1) * (1 - tN) / (1 - (i : ℝ) / N) := by positivity
  have hcoeff_le : tN ^ (k - 1) * (1 - tN) / (1 - (i : ℝ) / N) ≤ tN ^ (k - 1) := by
    rw [div_le_iff₀ h1mi_pos]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hinc_le := H.abs_centeredIncrement_one_le (by omega) hrk hi1
    (by simpa only [Fintype.card_fin] using him.trans hmN) σ
  rw [Fintype.card_fin] at hinc_le
  have hinc_le' : |H.centeredIncrement 1 i σ| ≤ C * (N : ℝ) ^ (r - 1) :=
    hinc_le.trans ((mul_le_mul_of_nonneg_left hmaxN (by positivity)).trans_eq (mul_comm _ _))
  rw [abs_of_nonneg hcoeff_nn]
  calc (tN ^ (k - 1) * (1 - tN) / (1 - (i : ℝ) / N)) * |H.centeredIncrement 1 i σ|
      ≤ tN ^ (k - 1) * (C * (N : ℝ) ^ (r - 1)) :=
        mul_le_mul hcoeff_le hinc_le' (abs_nonneg _) (by positivity)
    _ = C * tN ^ (k - 1) * (N : ℝ) ^ (r - 1) := by ring

private lemma degreeProcess_signed_tail_upper {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {C : ℝ} (hC : 0 < C) (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (m : ℕ → ℕ) (ht_lb : (fun N : ℕ ↦ Real.log N / N) =o[atTop] fun N ↦ (m N : ℝ) / N)
    (a : ℕ → ℝ) (ha_pos : ∀ᶠ N : ℕ in atTop, 0 < a N)
    (hasymp : PropMainAsymp k r C H m a)
    {s : ℝ} (hs : s = 1 ∨ s = -1) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∀ᶠ N : ℕ in atTop,
      (uniformOrderingMeasure (Fin N)).real
        {σ : VertexOrdering (Fin N) | a N ≤ s * (H N).degreeProcess (m N) σ} ≤
        Real.exp (-(1 - η) * ((a N) ^ 2 / (2 * (((m N : ℝ) / N) ^ (2 * k - 1) *
          (1 - (m N : ℝ) / N) * (H N).degreeVariance * N)))) := by
  let t : ℕ → ℝ := fun N ↦ (m N : ℝ) / N
  let D : ℕ → ℝ := fun N ↦ t N ^ (2 * k - 1) * (1 - t N) * (H N).degreeVariance * N
  let rate : ℕ → ℝ := fun N ↦ (a N) ^ 2 / (2 * D N)
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  let ε₁ : ℝ := η / (8 * C)
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨c₁, hc₁, hqv₁⟩ := degreeQuadVar_close hr hrk hC hε₁
  have hlog_bd := log_const_mul_sq_isLittleO_tN m ht_lb (Real.log 8) (c₁ / 2) (by positivity)
  have hrate_ev : ∀ᶠ N : ℕ in atTop, rate N ≤ (c₁ / 2) * (t N * N) := by
    filter_upwards [Asymptotics.isLittleO_iff.mp hasymp.rate_o_tN (by positivity : 0 < c₁ / 2),
      hasymp.rate_pos, hasymp.t_pos] with N hN hrp _
    rw [Real.norm_eq_abs, abs_of_pos hrp, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ t N * N)] at hN
    exact hN
  have hhalf : ∀ᶠ N : ℕ in atTop,
      Real.exp (-(1 - η / 2) * rate N) ≤ (1 / 2) * Real.exp (-(1 - η) * rate N) := by
    filter_upwards [tendsto_atTop.mp hasymp.rate_top (Real.log 2 / (η / 2))] with N hN
    have h1 : Real.log 2 ≤ (η / 2) * rate N := (div_le_iff₀' (by positivity : 0 < η / 2)).mp hN
    rw [show (1 / 2 : ℝ) * Real.exp (-(1 - η) * rate N) =
        Real.exp (-Real.log 2) * Real.exp (-(1 - η) * rate N) by
        rw [Real.exp_neg, Real.exp_log (by norm_num), one_div], ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  filter_upwards [hasymp.t_pos, hasymp.den_bounds, hasymp.rate_pos, hmax, ha_pos,
    hasymp.Ra_o ε₁ hε₁, hlog_bd, hrate_ev, hhalf] with
    N ⟨ht0, ht12, hmN, hN1⟩ ⟨hD_lb, _⟩ hrp hmaxN ha0 hRa hlogN hrc hhalfN
  let μ := uniformOrderingMeasure (Fin N)
  let S := s • degreeMartingale (H N) (m N)
  have hS_mg : Martingale S (orderingFiltration (Fin N)) μ :=
    (martingale_degreeMartingale (H N) (m N)).smul s
  let R_N : ℝ := C * t N ^ (k - 1) * (N : ℝ) ^ (r - 1)
  let β_N : ℝ := D N + ε₁ * t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1)
  have hβ_pos : 0 < β_N := by
    have hD_pos : 0 < D N := lt_of_lt_of_le (by positivity) hD_lb
    have : 0 ≤ ε₁ * t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) := by positivity
    linarith
  have hV_eq : ∀ σ, predictableQuadVariation S (orderingFiltration (Fin N)) μ (m N) σ =
      (H N).degreeQuadVar (m N) σ := fun σ ↦ by
    have hae := predictableQuadVariation_smul_ae_eq s (degreeMartingale (H N) (m N))
      (orderingFiltration (Fin N)) μ (m N)
    rw [eq_of_ae_eq_uniformOrderingMeasure hae σ, hs_sq, one_mul,
      degreeQuadVar_eq_predictableQuadVariation_degreeProcess]
  have hcover : {σ : VertexOrdering (Fin N) | a N ≤ s * (H N).degreeProcess (m N) σ} ⊆
      {σ | ∃ j ≤ m N, a N ≤ S j σ - S 0 σ ∧
        predictableQuadVariation S (orderingFiltration (Fin N)) μ j σ ≤ β_N} ∪
      {σ | ε₁ * t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) <
        |(H N).degreeQuadVar (m N) σ - D N|} := by
    intro σ hσ
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hσ ⊢
    by_cases hV : (H N).degreeQuadVar (m N) σ ≤ β_N
    · left
      refine ⟨m N, le_rfl, ?_, by rw [hV_eq]; exact hV⟩
      simpa only [S, Pi.smul_apply, smul_eq_mul, degreeMartingale_self, degreeMartingale_zero,
        mul_zero, sub_zero] using hσ
    · right
      push Not at hV
      have hdiff : ε₁ * t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) <
          (H N).degreeQuadVar (m N) σ - D N := by dsimp only [β_N] at hV; linarith
      exact hdiff.trans_le (le_abs_self _)
  have hfr := freedman_upper hS_mg (m N) (by positivity) ha0 hβ_pos
    (degreeProcess_signed_step_bound hr hrk (H N) hmaxN ht12 hmN hs)
  have hqv := hqv₁ (H N) hmaxN (by simpa only [Fintype.card_fin] using ht12)
  simp only [Fintype.card_fin] at hqv
  have hterm1 : Real.exp (-(a N) ^ 2 / (2 * (β_N + R_N * a N))) ≤
      (1 / 2) * Real.exp (-(1 - η) * rate N) := by
    have hden_ub : β_N + R_N * a N ≤ (1 + η / 2) * D N := by
      have h1 : t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) ≤ 2 * C * D N := by
        have := (div_le_iff₀ (by positivity : 0 < 2 * C)).mp hD_lb; linarith
      calc β_N + R_N * a N
          ≤ D N + 2 * ε₁ * (t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1)) := by
            dsimp only [β_N, R_N]; linarith
        _ ≤ D N + 2 * ε₁ * (2 * C * D N) := by gcongr
        _ = (1 + η / 2) * D N := by dsimp only [ε₁]; field_simp [hC.ne']; ring
    have hexp : -(a N) ^ 2 / (2 * (β_N + R_N * a N)) ≤ -(1 - η / 2) * rate N := by
      have hD_pos : 0 < D N := lt_of_lt_of_le (by positivity) hD_lb
      have h1mη2 : 0 ≤ 1 - η / 2 := by linarith
      rw [neg_div, neg_mul, neg_le_neg_iff]
      dsimp only [rate]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul : (1 - η / 2) * (1 + η / 2) ≤ 1 := by nlinarith
      calc (1 - η / 2) * (a N) ^ 2 * (2 * (β_N + R_N * a N))
          ≤ (1 - η / 2) * (a N) ^ 2 * (2 * ((1 + η / 2) * D N)) := by gcongr
        _ = ((1 - η / 2) * (1 + η / 2)) * ((a N) ^ 2 * (2 * D N)) := by ring
        _ ≤ 1 * ((a N) ^ 2 * (2 * D N)) :=
            mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = (a N) ^ 2 * (2 * D N) := one_mul _
    exact (Real.exp_le_exp.mpr hexp).trans hhalfN
  have hterm2 : 4 * (N : ℝ) ^ 2 * Real.exp (-c₁ * t N * N) ≤
      (1 / 2) * Real.exp (-(1 - η) * rate N) := by
    have hN_pos : (0 : ℝ) < N := by positivity
    have hcoef : 8 * (N : ℝ) ^ 2 = Real.exp (Real.log 8 + 2 * Real.log N) := by
      rw [Real.exp_add, Real.exp_log (by norm_num),
        show (2 : ℝ) * Real.log N = ((2 : ℕ) : ℝ) * Real.log N by norm_num,
        Real.exp_nat_mul, Real.exp_log hN_pos]
    rw [show 4 * (N : ℝ) ^ 2 * Real.exp (-c₁ * t N * N) =
        (1 / 2) * (8 * (N : ℝ) ^ 2 * Real.exp (-c₁ * t N * N)) by ring, hcoef, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hrate_nn : 0 ≤ rate N := hrp.le
    nlinarith only [hlogN, hrc, hrate_nn, hη0]
  calc μ.real {σ | a N ≤ s * (H N).degreeProcess (m N) σ}
      ≤ μ.real ({σ | ∃ j ≤ m N, a N ≤ S j σ - S 0 σ ∧
            predictableQuadVariation S (orderingFiltration (Fin N)) μ j σ ≤ β_N} ∪
          {σ | ε₁ * t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) <
            |(H N).degreeQuadVar (m N) σ - D N|}) := measureReal_mono hcover
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ Real.exp (-(a N) ^ 2 / (2 * (β_N + R_N * a N))) +
          4 * (N : ℝ) ^ 2 * Real.exp (-c₁ * t N * N) := add_le_add hfr hqv
    _ ≤ Real.exp (-(1 - η) * rate N) := by linarith only [hterm1, hterm2]

private lemma degreeProcess_cond_drop_term {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {C : ℝ} {N m : ℕ} (H : WeightedUniformHypergraph k (Fin N))
    (hmaxN : H.maxSetDegree r ≤ C) (ht12 : (m : ℝ) / N ≤ 1 / 2) (hmN : m ≤ N)
    {s : ℝ} (hs : s = 1 ∨ s = -1) {aN DN R_N α_N β_plus ε₂ : ℝ}
    (hDN_pos : 0 < DN) (hR_nn : 0 ≤ R_N) (hε₂0 : 0 < ε₂) (ha0 : 0 < aN)
    (hR_eq : R_N = C * ((m : ℝ) / N) ^ (k - 1) * (N : ℝ) ^ (r - 1))
    (hβp_eq : β_plus = DN + ε₂ * ((m : ℝ) / N) ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1))
    (hVm_eq : ∀ σ, predictableQuadVariation (s • degreeMartingale H m)
      (orderingFiltration (Fin N)) (uniformOrderingMeasure (Fin N)) m σ =
      H.degreeQuadVar m σ)
    (E : ℕ → Set (VertexOrdering (Fin N)))
    (hE_meas : ∀ p, MeasurableSet[orderingFiltration (Fin N) p] (E p))
    (hE_lb : ∀ p σ, σ ∈ E p → α_N < (s • degreeMartingale H m) p σ)
    (hα_ge : α_N ≥ aN + ε₂ * aN) :
    ∀ p ∈ Finset.range (m + 1),
      (uniformOrderingMeasure (Fin N)).real
          (E p ∩ {σ | (s • degreeMartingale H m) m σ < aN} ∩
            {σ | H.degreeQuadVar m σ ≤ β_plus}) ≤
        (uniformOrderingMeasure (Fin N)).real (E p) *
          Real.exp (-(ε₂ * aN) ^ 2 / (2 * (β_plus + R_N * (ε₂ * aN)))) := by
  let μ := uniformOrderingMeasure (Fin N)
  let S := s • degreeMartingale H m
  have hS_mg : Martingale S (orderingFiltration (Fin N)) μ :=
    (martingale_degreeMartingale H m).smul s
  have hS_step := degreeProcess_signed_step_bound hr hrk H hmaxN ht12 hmN hs
  intro p hp
  have hpm : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  by_cases hEp : μ (E p) = 0
  · have hzero : μ (E p ∩ {σ | S m σ < aN} ∩ {σ | H.degreeQuadVar m σ ≤ β_plus}) = 0 :=
      measure_mono_null (Set.inter_subset_left.trans Set.inter_subset_left) hEp
    rw [measureReal_def, hzero, ENNReal.toReal_zero]
    exact mul_nonneg measureReal_nonneg (Real.exp_pos _).le
  · have hm_eq : μ.real (E p ∩ {σ | S m σ < aN} ∩ {σ | H.degreeQuadVar m σ ≤ β_plus}) =
        μ.real (E p) * (μ[|E p]).real (E p ∩ {σ | S m σ < aN} ∩
          {σ | H.degreeQuadVar m σ ≤ β_plus}) := by
      simp only [measureReal_def, ProbabilityTheory.cond_apply MeasurableSet.of_discrete]
      have hinter : E p ∩ (E p ∩ {σ | S m σ < aN} ∩
          {σ | H.degreeQuadVar m σ ≤ β_plus}) =
          E p ∩ {σ | S m σ < aN} ∩ {σ | H.degreeQuadVar m σ ≤ β_plus} := by
        ext σ; simp only [Set.mem_inter_iff]; tauto
      rw [hinter, ENNReal.toReal_mul, ENNReal.toReal_inv,
        mul_inv_cancel_left₀ (ENNReal.toReal_ne_zero.mpr ⟨hEp, measure_ne_top μ (E p)⟩)]
    rw [hm_eq]
    refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    obtain ⟨hν, hM_mg, hM_step, hM_qv⟩ :=
      cond_shifted_stopped_martingale hS_mg hpm (hE_meas p) hEp (hR_eq ▸ hS_step)
    let ν := μ[|E p]
    let 𝒢 := shiftedOrderingFiltration (Fin N) p
    let M : ℕ → VertexOrdering (Fin N) → ℝ := fun n σ ↦ S (min (p + n) m) σ - S p σ
    have hneg_step : ∀ i ∈ Finset.Icc 1 (m - p), ∀ᵐ σ ∂ν,
        |(-M) i σ - (-M) (i - 1) σ| ≤ R_N := fun i hi ↦
      (hM_step i hi).mono fun _ hσ ↦ by
        simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hσ
    have hβp_pos : 0 < β_plus := by
      have hadd : 0 ≤ ε₂ * ((m : ℝ) / N) ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) := by positivity
      rw [hβp_eq]; linarith only [hDN_pos, hadd]
    have hfr_drop := freedman_upper hM_mg.neg (m - p) hR_nn
      (by positivity : 0 < ε₂ * aN) hβp_pos hneg_step
    have hsub_drop : E p ∩ {σ | S m σ < aN} ∩ {σ | H.degreeQuadVar m σ ≤ β_plus} ⊆
        {σ | ∃ j ≤ m - p, ε₂ * aN ≤ (-M) j σ - (-M) 0 σ ∧
          predictableQuadVariation (-M) 𝒢 ν j σ ≤ β_plus} := by
      rintro σ ⟨⟨hσE, hσlt⟩, hσV⟩
      refine ⟨m - p, le_rfl, ?_, ?_⟩
      · have hMp : (-M) (m - p) σ - (-M) 0 σ = S p σ - S m σ := by
          simp only [M, Pi.neg_apply, Nat.add_sub_of_le hpm, min_self,
            Nat.add_zero, Nat.min_eq_left hpm, sub_self, neg_zero, sub_zero, neg_sub]
        rw [hMp]
        have hSp : α_N < S p σ := hE_lb p σ hσE
        have hlt : S m σ < aN := hσlt
        linarith only [hSp, hlt, hα_ge]
      · rw [predictableQuadVariation_neg]
        exact (hM_qv σ hσE).trans (by rw [hVm_eq]; exact hσV)
    exact (measureReal_mono hsub_drop).trans hfr_drop

private lemma degreeProcess_signed_tail_lower_at {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {C : ℝ} (hC : 0 < C) {N m : ℕ} (H : WeightedUniformHypergraph k (Fin N))
    (hmaxN : H.maxSetDegree r ≤ C) (ht0 : 0 < (m : ℝ) / N) (ht12 : (m : ℝ) / N ≤ 1 / 2)
    (hmN : m ≤ N) (hN1 : 1 ≤ N) {aN DN rateN : ℝ}
    (hD_lb : ((m : ℝ) / N) ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) / (2 * C) ≤ DN)
    (hD_ub : DN ≤ C ^ 2 * ((m : ℝ) / N) ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1))
    (hrate_eq : rateN = aN ^ 2 / (2 * DN)) (hrp : 0 < rateN) (ha0 : 0 < aN)
    {s : ℝ} (hs : s = 1 ∨ s = -1) {η δs ε₂ c₂ : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hδs0 : 0 < δs) (hδs1 : δs ≤ 1) (hε₂0 : 0 < ε₂)
    (hε₂_1 : 2 * C * ε₂ ≤ 1 / 2)
    (hcoeff_bd : (1 + ε₂) ^ 2 * (1 + 4 * δs) ≤ (1 + η / 2) * (1 - 2 * C * ε₂))
    (hlogN : Real.log 64 + 2 * Real.log (N : ℝ) ≤ (c₂ / 2) * (((m : ℝ) / N) * N))
    (hrc : 2 * rateN ≤ (c₂ / 2) * (((m : ℝ) / N) * N))
    (hlogδ : 16 / δs ^ 2 * Real.log (64 / δs ^ 2) ≤
      ((1 + ε₂) * aN) ^ 2 / (C ^ 2 * ((m : ℝ) / N) ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1)))
    (hRδ : 9 * (C * ((m : ℝ) / N) ^ (k - 1) * (N : ℝ) ^ (r - 1)) / δs ^ 2 ≤
      (1 / (4 * C) * ((m : ℝ) / N) ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1)) / ((1 + ε₂) * aN))
    (hdrop : Real.exp (-(ε₂ * aN) ^ 2 /
        (2 * (DN + ε₂ * ((m : ℝ) / N) ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) +
          C * ((m : ℝ) / N) ^ (k - 1) * (N : ℝ) ^ (r - 1) * (ε₂ * aN)))) ≤ 1 / 2)
    (hfin : Real.exp (-(1 + η) * rateN) ≤ (1 / 16) * Real.exp (-(1 + η / 2) * rateN))
    (hqv : (uniformOrderingMeasure (Fin N)).real
        {ω : VertexOrdering (Fin N) |
          (ε₂ / 2) * ((m : ℝ) / N) ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) <
            |H.degreeQuadVar m ω -
              ((m : ℝ) / N) ^ (2 * k - 1) * (1 - (m : ℝ) / N) * H.degreeVariance * N|} ≤
      4 * (N : ℝ) ^ 2 * Real.exp (-c₂ * ((m : ℝ) / N) * N))
    (hDN_eq : DN = ((m : ℝ) / N) ^ (2 * k - 1) * (1 - (m : ℝ) / N) * H.degreeVariance * N) :
    Real.exp (-(1 + η) * rateN) ≤
      (uniformOrderingMeasure (Fin N)).real
        {σ : VertexOrdering (Fin N) | aN ≤ s * H.degreeProcess m σ} := by
  let tN : ℝ := (m : ℝ) / N
  let μ := uniformOrderingMeasure (Fin N)
  let S := s • degreeMartingale H m
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hS_mg : Martingale S (orderingFiltration (Fin N)) μ :=
    (martingale_degreeMartingale H m).smul s
  let R_N : ℝ := C * tN ^ (k - 1) * (N : ℝ) ^ (r - 1)
  let α_N : ℝ := (1 + ε₂) * aN
  let β_minus : ℝ := DN - ε₂ * tN ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1)
  let β_plus : ℝ := DN + ε₂ * tN ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1)
  have hS_step := degreeProcess_signed_step_bound hr hrk H hmaxN ht12 hmN hs
  have hV_eq : ∀ j σ, predictableQuadVariation S (orderingFiltration (Fin N)) μ j σ =
      predictableQuadVariation (degreeMartingale H m)
        (orderingFiltration (Fin N)) μ j σ := fun j σ ↦ by
    have hae := predictableQuadVariation_smul_ae_eq s (degreeMartingale H m)
      (orderingFiltration (Fin N)) μ j
    rw [eq_of_ae_eq_uniformOrderingMeasure hae σ, hs_sq, one_mul]
  have hVm_eq : ∀ σ, predictableQuadVariation S (orderingFiltration (Fin N)) μ m σ =
      H.degreeQuadVar m σ := fun σ ↦ by
    rw [hV_eq, degreeQuadVar_eq_predictableQuadVariation_degreeProcess]
  have hDN_pos : 0 < DN := lt_of_lt_of_le (by positivity) hD_lb
  have hβm_lb : (1 - 2 * C * ε₂) * DN ≤ β_minus ∧
      1 / (4 * C) * tN ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) ≤ β_minus := by
    have h1 : tN ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) ≤ 2 * C * DN :=
      ((div_le_iff₀ (by positivity : 0 < 2 * C)).mp hD_lb).trans_eq (mul_comm _ _)
    have h2 : (1 - 2 * C * ε₂) * DN ≤ β_minus := by
      dsimp only [β_minus]
      have hmul := mul_le_mul_of_nonneg_left h1 hε₂0.le
      linarith only [hmul]
    refine ⟨h2, ?_⟩
    have h4 : (1 / 4 : ℝ) / C * (tN ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1)) ≤ (1 / 2) * DN := by
      dsimp only [tN]
      calc (1 / 4 : ℝ) / C * (((m : ℝ) / N) ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1))
          = (1 / 2) * (((m : ℝ) / N) ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) / (2 * C)) := by ring
        _ ≤ (1 / 2) * DN := mul_le_mul_of_nonneg_left hD_lb (by norm_num)
    have h5 : (1 / 2) * DN ≤ (1 - 2 * C * ε₂) * DN :=
      mul_le_mul_of_nonneg_right (by linarith only [hε₂_1]) hDN_pos.le
    calc 1 / (4 * C) * tN ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1)
        = (1 / 4 : ℝ) / C * (tN ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1)) := by ring
      _ ≤ (1 / 2) * DN := h4
      _ ≤ (1 - 2 * C * ε₂) * DN := h5
      _ ≤ β_minus := h2
  have hβm_pos : 0 < β_minus := lt_of_lt_of_le (by positivity) hβm_lb.2
  have hβm_ub : β_minus ≤ C ^ 2 * tN ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) := by
    dsimp only [β_minus]
    exact (sub_le_self _ (by positivity)).trans hD_ub
  have hcf := converse_freedman_finite_sub hS_mg m (by positivity)
    (by positivity) hβm_pos hδs0 hδs1 hS_step
    (hRδ.trans (div_le_div_of_nonneg_right hβm_lb.2 (by positivity)))
    (hlogδ.trans (div_le_div_of_nonneg_left (sq_nonneg _) hβm_pos hβm_ub))
  have hqv_err : 4 * (N : ℝ) ^ 2 * Real.exp (-c₂ * tN * N) ≤
      (1 / 16) * Real.exp (-(1 + η / 2) * rateN) := by
    have hN_pos : (0 : ℝ) < N := by positivity
    have hcoef : 64 * (N : ℝ) ^ 2 = Real.exp (Real.log 64 + 2 * Real.log N) := by
      rw [Real.exp_add, Real.exp_log (by norm_num),
        show (2 : ℝ) * Real.log N = ((2 : ℕ) : ℝ) * Real.log N by norm_num,
        Real.exp_nat_mul, Real.exp_log hN_pos]
    rw [show 4 * (N : ℝ) ^ 2 * Real.exp (-c₂ * tN * N) =
        (1 / 16) * (64 * (N : ℝ) ^ 2 * Real.exp (-c₂ * tN * N)) by ring, hcoef, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hrate_nn : 0 ≤ rateN := hrp.le
    have hmul : -c₂ * tN * (N : ℝ) = -2 * (c₂ / 2 * ((m : ℝ) / N * N)) := by
      dsimp only [tN]; ring
    nlinarith only [hlogN, hrc, hrate_nn, hη0, hη1, hmul]
  have hcf_main : (1 / 2) * Real.exp (-(1 + η / 2) * rateN) ≤
      (1 / 2) * Real.exp (-α_N ^ 2 * (1 + 4 * δs) / (2 * β_minus)) := by
    gcongr
    rw [neg_mul (α_N ^ 2), neg_div, neg_mul (1 + η / 2), neg_le_neg_iff, hrate_eq]
    dsimp only [α_N]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    calc ((1 + ε₂) * aN) ^ 2 * (1 + 4 * δs) * (2 * DN)
        = (1 + ε₂) ^ 2 * (1 + 4 * δs) * (2 * aN ^ 2 * DN) := by ring
      _ ≤ (1 + η / 2) * (1 - 2 * C * ε₂) * (2 * aN ^ 2 * DN) :=
          mul_le_mul_of_nonneg_right hcoeff_bd (by positivity)
      _ = (1 + η / 2) * aN ^ 2 * (2 * ((1 - 2 * C * ε₂) * DN)) := by ring
      _ ≤ (1 + η / 2) * aN ^ 2 * (2 * β_minus) := by
          have : 0 ≤ (1 + η / 2) * aN ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hβm_lb.1 (by norm_num)) this
  have hres_sub : {σ | predictableQuadVariation S (orderingFiltration (Fin N)) μ m σ ≤
        β_minus} ⊆
      {σ | (ε₂ / 2) * tN ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) <
        |H.degreeQuadVar m σ - DN|} := fun σ hσ ↦ by
    simp only [Set.mem_ofPred_eq, hVm_eq] at hσ ⊢
    have hpos_tN : 0 < tN ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) := by positivity
    have h1 : (ε₂ / 2) * tN ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) < DN -
        H.degreeQuadVar m σ := by
      dsimp only [β_minus] at hσ
      nlinarith only [hσ, hpos_tN, hε₂0]
    exact h1.trans_le (by rw [abs_sub_comm]; exact le_abs_self _)
  have hqv' : μ.real {σ | (ε₂ / 2) * tN ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) <
      |H.degreeQuadVar m σ - DN|} ≤ 4 * (N : ℝ) ^ 2 * Real.exp (-c₂ * tN * N) :=
    hDN_eq ▸ hqv
  have hres_le : μ.real {σ | predictableQuadVariation S (orderingFiltration (Fin N)) μ m σ ≤
      β_minus} ≤ (1 / 16) * Real.exp (-(1 + η / 2) * rateN) :=
    (measureReal_mono hres_sub).trans (hqv'.trans hqv_err)
  let E : ℕ → Set (VertexOrdering (Fin N)) := fun p ↦ {σ | α_N < S p σ ∧ ∀ q < p, S q σ ≤ α_N}
  let E_any : Set (VertexOrdering (Fin N)) := {σ | ∃ p ≤ m, α_N < S p σ}
  have hE_meas : ∀ p, MeasurableSet[orderingFiltration (Fin N) p] (E p) := fun p ↦ by
    have h1 : MeasurableSet[orderingFiltration (Fin N) p] {σ | α_N < S p σ} :=
      ((hS_mg.stronglyAdapted p).measurable measurableSet_Ioi)
    have h2 : MeasurableSet[orderingFiltration (Fin N) p] {σ | ∀ q < p, S q σ ≤ α_N} := by
      rw [show {σ : VertexOrdering (Fin N) | ∀ q < p, S q σ ≤ α_N} =
          ⋂ q ∈ Finset.range p, {σ | S q σ ≤ α_N} by ext σ; simp]
      refine Finset.measurableSet_biInter (Finset.range p) fun q hq ↦ ?_
      have hqp : q ≤ p := (Finset.mem_range.mp hq).le
      exact (((hS_mg.stronglyAdapted q).mono ((orderingFiltration (Fin N)).mono hqp)).measurable
        measurableSet_Iic)
    exact h1.inter h2
  have hE_disj : Pairwise (fun p₁ p₂ ↦ Disjoint (E p₁) (E p₂)) := fun p₁ p₂ hne ↦ by
    dsimp only
    rw [Set.disjoint_left]
    intro σ h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact not_lt_of_ge (h2.2 p₁ hlt) h1.1
    · exact not_lt_of_ge (h1.2 p₂ hgt) h2.1
  have hE_union : E_any = ⋃ p ∈ Finset.range (m + 1), E p := by
    classical
    ext σ
    simp only [E_any, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff]
    refine ⟨fun h ↦ ?_, fun ⟨p, hp, hEp⟩ ↦ ⟨p, hp, hEp.1⟩⟩
    exact ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2,
      fun q hq ↦ not_lt.mp fun hlt ↦ Nat.find_min h hq ⟨hq.le.trans (Nat.find_spec h).1, hlt⟩⟩
  have hhit_sub : {σ | ∃ j ≤ m, α_N < S j σ - S 0 σ ∧
        predictableQuadVariation S (orderingFiltration (Fin N)) μ j σ ≤ β_minus} ⊆ E_any := by
    rintro σ ⟨j, hj, hSj, _⟩
    have hS0 : S 0 σ = 0 := by simp [S]
    exact ⟨j, hj, by linarith only [hSj, hS0]⟩
  have hEany_lb : (1 / 4) * Real.exp (-(1 + η / 2) * rateN) ≤ μ.real E_any := by
    have h1 := measureReal_mono hhit_sub (measure_ne_top μ _)
    dsimp only [α_N] at h1
    have hcf'' : (1 / 2) * Real.exp (-((1 + ε₂) * aN) ^ 2 * (1 + 4 * δs) / (2 * β_minus)) -
        μ.real {ω | predictableQuadVariation S (orderingFiltration (Fin N)) μ m ω ≤ β_minus} ≤
        μ.real E_any := hcf.trans h1
    have hcf_m : (1 / 2) * Real.exp (-(1 + η / 2) * rateN) ≤
        (1 / 2) * Real.exp (-((1 + ε₂) * aN) ^ 2 * (1 + 4 * δs) / (2 * β_minus)) := by
      simpa only [α_N] using hcf_main
    calc (1 / 4) * Real.exp (-(1 + η / 2) * rateN)
        ≤ (1 / 2) * Real.exp (-(1 + η / 2) * rateN) -
            (1 / 16) * Real.exp (-(1 + η / 2) * rateN) := by
          have : 0 ≤ Real.exp (-(1 + η / 2) * rateN) := (Real.exp_pos _).le
          linarith only [this]
      _ ≤ (1 / 2) * Real.exp (-((1 + ε₂) * aN) ^ 2 * (1 + 4 * δs) / (2 * β_minus)) -
            μ.real {ω | predictableQuadVariation S (orderingFiltration (Fin N)) μ m ω ≤ β_minus} :=
          sub_le_sub hcf_m hres_le
      _ ≤ μ.real E_any := hcf''
  let q_N : ℝ := Real.exp (-(ε₂ * aN) ^ 2 / (2 * (β_plus + R_N * (ε₂ * aN))))
  have hqv_plus : μ.real {σ | β_plus < H.degreeQuadVar m σ} ≤
      (1 / 16) * Real.exp (-(1 + η / 2) * rateN) := by
    have hsub : {σ | β_plus < H.degreeQuadVar m σ} ⊆
        {σ | (ε₂ / 2) * tN ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) <
          |H.degreeQuadVar m σ - DN|} := fun σ hσ ↦ by
      simp only [Set.mem_ofPred_eq] at hσ ⊢
      have hpos_tN : 0 < tN ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) := by positivity
      have h1 : (ε₂ / 2) * tN ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) <
          H.degreeQuadVar m σ - DN := by
        dsimp only [β_plus] at hσ
        nlinarith only [hσ, hpos_tN, hε₂0]
      exact h1.trans_le (le_abs_self _)
    exact (measureReal_mono hsub).trans (hqv'.trans hqv_err)
  have hdrop_term := degreeProcess_cond_drop_term hr hrk H hmaxN ht12 hmN hs hDN_pos
    (by positivity) hε₂0 ha0 rfl rfl hVm_eq E hE_meas (fun _ _ h ↦ h.1)
    (by dsimp only [α_N]; nlinarith only [ha0, hε₂0])
  have hdrop_cov : E_any ∩ {σ | S m σ < aN} ⊆
      (⋃ p ∈ Finset.range (m + 1),
        (E p ∩ {σ | S m σ < aN} ∩ {σ | H.degreeQuadVar m σ ≤ β_plus})) ∪
      {σ | β_plus < H.degreeQuadVar m σ} := by
    rintro σ ⟨hσE, hσlt⟩
    by_cases hV : β_plus < H.degreeQuadVar m σ
    · exact Or.inr hV
    · left
      rw [hE_union] at hσE
      obtain ⟨p, hp, hσp⟩ := Set.mem_iUnion₂.mp hσE
      exact Set.mem_iUnion₂.mpr ⟨p, hp, ⟨⟨hσp, hσlt⟩, not_lt.mp hV⟩⟩
  have hEany_sum : μ.real E_any = ∑ p ∈ Finset.range (m + 1), μ.real (E p) := by
    rw [hE_union, measureReal_biUnion_finset (fun p₁ _ p₂ _ hne ↦ hE_disj hne)
      (fun _ _ ↦ MeasurableSet.of_discrete)]
  have hdrop_tot : μ.real (E_any ∩ {σ | S m σ < aN}) ≤
      μ.real E_any * q_N + (1 / 16) * Real.exp (-(1 + η / 2) * rateN) := by
    calc μ.real (E_any ∩ {σ | S m σ < aN})
        ≤ μ.real ((⋃ p ∈ Finset.range (m + 1),
            (E p ∩ {σ | S m σ < aN} ∩ {σ | H.degreeQuadVar m σ ≤ β_plus})) ∪
            {σ | β_plus < H.degreeQuadVar m σ}) := measureReal_mono hdrop_cov
      _ ≤ μ.real (⋃ p ∈ Finset.range (m + 1),
            (E p ∩ {σ | S m σ < aN} ∩ {σ | H.degreeQuadVar m σ ≤ β_plus})) +
            μ.real {σ | β_plus < H.degreeQuadVar m σ} := measureReal_union_le _ _
      _ ≤ (∑ p ∈ Finset.range (m + 1), μ.real (E p ∩ {σ | S m σ < aN} ∩
            {σ | H.degreeQuadVar m σ ≤ β_plus})) +
            (1 / 16) * Real.exp (-(1 + η / 2) * rateN) :=
          add_le_add (MeasureTheory.measureReal_biUnion_finset_le _ _) hqv_plus
      _ ≤ (∑ p ∈ Finset.range (m + 1), μ.real (E p) * q_N) +
            (1 / 16) * Real.exp (-(1 + η / 2) * rateN) :=
          add_le_add (Finset.sum_le_sum hdrop_term) le_rfl
      _ = μ.real E_any * q_N + (1 / 16) * Real.exp (-(1 + η / 2) * rateN) := by
          rw [← Finset.sum_mul, hEany_sum]
  have hsplit_any : μ.real E_any =
      μ.real (E_any ∩ {σ | aN ≤ S m σ}) + μ.real (E_any ∩ {σ | S m σ < aN}) := by
    have hdisj : Disjoint (E_any ∩ {σ | aN ≤ S m σ}) (E_any ∩ {σ | S m σ < aN}) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦
        not_le_of_gt (show S m _ < aN from h2.2) h1.2
    have hun : (E_any ∩ {σ | aN ≤ S m σ}) ∪ (E_any ∩ {σ | S m σ < aN}) = E_any := by
      ext σ; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦
        (le_or_gt aN (S m σ)).elim (fun hle ↦ Or.inl ⟨h, hle⟩) (fun hlt ↦ Or.inr ⟨h, hlt⟩)⟩
    exact (congrArg μ.real hun).symm.trans (measureReal_union hdisj MeasurableSet.of_discrete)
  have hsub_final : E_any ∩ {σ | aN ≤ S m σ} ⊆
      {σ : VertexOrdering (Fin N) | aN ≤ s * H.degreeProcess m σ} := by
    rintro σ ⟨_, hσ⟩
    simpa only [S, Pi.smul_apply, smul_eq_mul, degreeMartingale_self] using hσ
  have hhalf_any : (1 / 8) * Real.exp (-(1 + η / 2) * rateN) ≤ (1 - q_N) * μ.real E_any := by
    have h1mq : 1 / 2 ≤ 1 - q_N := by dsimp only [q_N]; linarith only [hdrop]
    calc (1 / 8) * Real.exp (-(1 + η / 2) * rateN)
        = (1 / 2) * ((1 / 4) * Real.exp (-(1 + η / 2) * rateN)) := by ring
      _ ≤ (1 - q_N) * μ.real E_any :=
          mul_le_mul h1mq hEany_lb (by positivity) (by linarith only [h1mq])
  calc Real.exp (-(1 + η) * rateN)
      ≤ (1 / 16) * Real.exp (-(1 + η / 2) * rateN) := hfin
    _ ≤ μ.real E_any - μ.real (E_any ∩ {σ | S m σ < aN}) := by
        linarith only [hhalf_any, hdrop_tot]
    _ = μ.real (E_any ∩ {σ | aN ≤ S m σ}) := by linarith only [hsplit_any]
    _ ≤ μ.real {σ : VertexOrdering (Fin N) | aN ≤ s * H.degreeProcess m σ} :=
        measureReal_mono hsub_final

private lemma degreeProcess_signed_tail_lower {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {C : ℝ} (hC : 0 < C) (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (m : ℕ → ℕ) (ht_lb : (fun N : ℕ ↦ Real.log N / N) =o[atTop] fun N ↦ (m N : ℝ) / N)
    (a : ℕ → ℝ) (ha_pos : ∀ᶠ N : ℕ in atTop, 0 < a N)
    (hasymp : PropMainAsymp k r C H m a)
    {s : ℝ} (hs : s = 1 ∨ s = -1) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∀ᶠ N : ℕ in atTop,
      Real.exp (-(1 + η) * ((a N) ^ 2 / (2 * (((m N : ℝ) / N) ^ (2 * k - 1) *
          (1 - (m N : ℝ) / N) * (H N).degreeVariance * N)))) ≤
        (uniformOrderingMeasure (Fin N)).real
          {σ : VertexOrdering (Fin N) | a N ≤ s * (H N).degreeProcess (m N) σ} := by
  let t : ℕ → ℝ := fun N ↦ (m N : ℝ) / N
  let D : ℕ → ℝ := fun N ↦ t N ^ (2 * k - 1) * (1 - t N) * (H N).degreeVariance * N
  let rate : ℕ → ℝ := fun N ↦ (a N) ^ 2 / (2 * D N)
  let δs : ℝ := min 1 (η / 32)
  let ε₂ : ℝ := min (1 / (4 * C)) (min (1 / 4) (η / (32 * (1 + C))))
  have hδs0 : 0 < δs := lt_min zero_lt_one (by positivity)
  have hδs1 : δs ≤ 1 := min_le_left _ _
  have hε₂0 : 0 < ε₂ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hε₂_1 : 2 * C * ε₂ ≤ 1 / 2 := by
    have h : 2 * C * ε₂ ≤ 2 * C * (1 / (4 * C)) :=
      mul_le_mul_of_nonneg_left (min_le_left (1 / (4 * C)) _) (by positivity)
    exact h.trans_eq (by field_simp [hC.ne']; norm_num)
  have hε₂_2 : 2 * C * ε₂ ≤ η / 16 := by
    have h1 : ε₂ ≤ η / (32 * (1 + C)) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : 2 * C * (η / (32 * (1 + C))) ≤ η / 16 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2
  have hε₂_3 : ε₂ ≤ η / 32 := by
    have h1 : ε₂ ≤ η / (32 * (1 + C)) := (min_le_right _ _).trans (min_le_right _ _)
    refine h1.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hε₂_4 : ε₂ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_4 : 4 * δs ≤ η / 8 := by linarith [min_le_right (1 : ℝ) (η / 32)]
  have hcoeff_bd : (1 + ε₂) ^ 2 * (1 + 4 * δs) ≤ (1 + η / 2) * (1 - 2 * C * ε₂) := by
    have hsq : (1 + ε₂) ^ 2 ≤ 1 + 3 * ε₂ := by nlinarith only [hε₂0, hε₂_4]
    have hlhs : (1 + ε₂) ^ 2 * (1 + 4 * δs) ≤ 1 + 10 / 32 * η := by
      calc (1 + ε₂) ^ 2 * (1 + 4 * δs) ≤ (1 + 3 * ε₂) * (1 + 4 * δs) :=
            mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = 1 + 3 * ε₂ + 4 * δs + 3 * ε₂ * (4 * δs) := by ring
        _ ≤ 1 + 3 * (η / 32) + η / 8 + 3 * (1 / 4) * (η / 8) := by
            nlinarith only [hε₂0, hε₂_3, hε₂_4, hδs0, hδ_4]
        _ = 1 + 10 / 32 * η := by ring
    have hrhs : 1 + 13 / 32 * η ≤ (1 + η / 2) * (1 - 2 * C * ε₂) := by
      have hcross : (η / 2) * (2 * C * ε₂) ≤ 1 / 32 * η := by
        nlinarith only [hη0, hη1, hε₂_2, hC, hε₂0]
      nlinarith only [hε₂_2, hcross]
    linarith only [hlhs, hrhs, hη0]
  obtain ⟨c₂, hc₂, hqv₂⟩ := degreeQuadVar_close hr hrk hC (half_pos hε₂0)
  have hlog_bd := log_const_mul_sq_isLittleO_tN m ht_lb (Real.log 64) (c₂ / 2) (by positivity)
  have hrate_ev : ∀ᶠ N : ℕ in atTop, 2 * rate N ≤ (c₂ / 2) * (t N * N) := by
    filter_upwards [Asymptotics.isLittleO_iff.mp hasymp.rate_o_tN (by positivity : 0 < c₂ / 4),
      hasymp.rate_pos, hasymp.t_pos] with N hN hrp _
    rw [Real.norm_eq_abs, abs_of_pos hrp, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ t N * N)] at hN
    linarith
  have hlogδ_ev : ∀ᶠ N : ℕ in atTop,
      16 / δs ^ 2 * Real.log (64 / δs ^ 2) ≤
        ((1 + ε₂) * a N) ^ 2 / (C ^ 2 * t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1)) := by
    set K : ℝ := 16 / δs ^ 2 * Real.log (64 / δs ^ 2) * C ^ 2 / (1 + ε₂) ^ 2
    filter_upwards [tendsto_atTop.mp hasymp.a_sq_div_top K, hasymp.t_pos] with
      N hN ⟨ht0, _, _, hN1⟩
    have hden_pos : 0 < t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) := by positivity
    calc 16 / δs ^ 2 * Real.log (64 / δs ^ 2)
        = K * (1 + ε₂) ^ 2 / C ^ 2 := by dsimp only [K]; field_simp [hC.ne']
      _ ≤ ((a N) ^ 2 / (t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1))) * (1 + ε₂) ^ 2 / C ^ 2 := by
          gcongr
      _ = ((1 + ε₂) * a N) ^ 2 / (C ^ 2 * t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1)) := by
          ring
  have hRδ_ev : ∀ᶠ N : ℕ in atTop,
      9 * (C * t N ^ (k - 1) * (N : ℝ) ^ (r - 1)) / δs ^ 2 ≤
        (1 / (4 * C) * t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1)) / ((1 + ε₂) * a N) := by
    set ε_r : ℝ := δs ^ 2 / (36 * C * (1 + ε₂))
    filter_upwards [hasymp.Ra_o ε_r (by positivity), hasymp.t_pos, ha_pos] with
      N hN ⟨ht0, _, _, hN1⟩ ha0
    have hden_pos : 0 < t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) := by positivity
    rw [div_le_div_iff₀ (sq_pos_of_pos hδs0) (by positivity)]
    calc 9 * (C * t N ^ (k - 1) * (N : ℝ) ^ (r - 1)) * ((1 + ε₂) * a N)
        = 9 * (1 + ε₂) * (C * t N ^ (k - 1) * (N : ℝ) ^ (r - 1) * a N) := by ring
      _ ≤ 9 * (1 + ε₂) * (ε_r * t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1)) := by gcongr
      _ = (1 / (4 * C) * t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1)) * δs ^ 2 := by
          dsimp only [ε_r]; field_simp [hC.ne']; ring
  have hdrop_ev : ∀ᶠ N : ℕ in atTop,
      Real.exp (-(ε₂ * a N) ^ 2 / (2 * (D N + ε₂ * t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) +
          C * t N ^ (k - 1) * (N : ℝ) ^ (r - 1) * (ε₂ * a N)))) ≤ 1 / 2 := by
    set K : ℝ := Real.log 2 * 2 * (C ^ 2 + ε₂ + 1) / ε₂ ^ 2
    filter_upwards [tendsto_atTop.mp hasymp.a_sq_div_top K, hasymp.den_bounds,
      hasymp.Ra_o 1 zero_lt_one, hasymp.t_pos, ha_pos] with
      N hN ⟨_, hD_ub⟩ hRa ⟨ht0, ht12, _, hN1⟩ ha0
    have hden_pos : 0 < t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) := by positivity
    have hsum_ub : D N + ε₂ * t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) +
        C * t N ^ (k - 1) * (N : ℝ) ^ (r - 1) * (ε₂ * a N) ≤
        (C ^ 2 + ε₂ + 1) * (t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1)) := by
      have hRa' : C * t N ^ (k - 1) * (N : ℝ) ^ (r - 1) * (ε₂ * a N) ≤
          1 * (t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1)) := by
        calc C * t N ^ (k - 1) * (N : ℝ) ^ (r - 1) * (ε₂ * a N)
            = ε₂ * (C * t N ^ (k - 1) * (N : ℝ) ^ (r - 1) * a N) := by ring
          _ ≤ 1 * (1 * t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1)) :=
              mul_le_mul (hε₂_4.trans (by norm_num)) (by linarith) (by positivity) zero_le_one
          _ = _ := by ring
      linarith
    have hsum_pos : 0 < D N + ε₂ * t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) +
        C * t N ^ (k - 1) * (N : ℝ) ^ (r - 1) * (ε₂ * a N) := by
      have h1mt : 0 ≤ 1 - t N := by linarith
      have hdv : 0 ≤ (H N).degreeVariance := (H N).degreeVariance_nonneg
      have hD_nn : 0 ≤ D N := by dsimp only [D]; positivity
      have h1 : 0 < ε₂ * t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) := by positivity
      have h2 : 0 ≤ C * t N ^ (k - 1) * (N : ℝ) ^ (r - 1) * (ε₂ * a N) := by positivity
      linarith
    rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div], Real.exp_le_exp,
      neg_div, neg_le_neg_iff]
    rw [le_div_iff₀ (by positivity : 0 < 2 * (D N +
      ε₂ * t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) +
      C * t N ^ (k - 1) * (N : ℝ) ^ (r - 1) * (ε₂ * a N)))]
    calc Real.log 2 * (2 * (D N + ε₂ * t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) +
            C * t N ^ (k - 1) * (N : ℝ) ^ (r - 1) * (ε₂ * a N)))
        ≤ Real.log 2 * (2 * ((C ^ 2 + ε₂ + 1) *
            (t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1)))) := by gcongr
      _ = ε₂ ^ 2 * K * (t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1)) := by
          dsimp only [K]; field_simp [hε₂0.ne']
      _ ≤ ε₂ ^ 2 * ((a N) ^ 2 / (t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1))) *
            (t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1)) := by gcongr
      _ = (ε₂ * a N) ^ 2 := by
          rw [mul_assoc, div_mul_cancel₀ _ hden_pos.ne']; ring
  have hfinal : ∀ᶠ N : ℕ in atTop,
      Real.exp (-(1 + η) * rate N) ≤ (1 / 16) * Real.exp (-(1 + η / 2) * rate N) := by
    filter_upwards [tendsto_atTop.mp hasymp.rate_top (Real.log 16 / (η / 2))] with N hN
    have h1 : Real.log 16 ≤ (η / 2) * rate N := (div_le_iff₀' (by positivity : 0 < η / 2)).mp hN
    rw [show (1 / 16 : ℝ) * Real.exp (-(1 + η / 2) * rate N) =
        Real.exp (-Real.log 16) * Real.exp (-(1 + η / 2) * rate N) by
        rw [Real.exp_neg, Real.exp_log (by norm_num), one_div], ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  filter_upwards [hasymp.t_pos, hasymp.den_bounds, hasymp.rate_pos, hmax, ha_pos,
    hlog_bd, hrate_ev, hlogδ_ev, hRδ_ev, hdrop_ev, hfinal] with
    N ⟨ht0, ht12, hmN, hN1⟩ ⟨hD_lb, hD_ub⟩ hrp hmaxN ha0 hlogN hrc hlogδ hRδ hdrop hfin
  have hqv := hqv₂ (H N) hmaxN (by simpa only [Fintype.card_fin] using ht12)
  simp only [Fintype.card_fin] at hqv
  exact degreeProcess_signed_tail_lower_at hr hrk hC (H N) hmaxN ht0 ht12 hmN hN1 hD_lb hD_ub
    rfl hrp ha0 hs hη0 hη1 hδs0 hδs1 hε₂0 hε₂_1 hcoeff_bd hlogN hrc hlogδ hRδ hdrop hfin hqv rfl

/-- **Signed exponential tail bounds for the degree process (`prop:main`)**: for `s = ±1` and any
`η ∈ (0, 1)`, eventually the tail probability `ℙ(s · Λ(B_m) ≥ a_N)` lies between
`exp(-(1 + η) · rate_N)` and `exp(-(1 - η) · rate_N)`. -/
theorem degreeProcess_signed_tail_bounds {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {C : ℝ} (hC : 0 < C) (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (m : ℕ → ℕ) (ht_lb : (fun N : ℕ ↦ Real.log N / N) =o[atTop] fun N ↦ (m N : ℝ) / N)
    (ht_ub : ∀ᶠ N : ℕ in atTop, (m N : ℝ) / N ≤ 1 / 2)
    (a : ℕ → ℝ) (ha_pos : ∀ᶠ N : ℕ in atTop, 0 < a N)
    (ha_lb : (fun N : ℕ ↦ ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2))
      =o[atTop] a)
    (ha_ub : a =o[atTop] fun N : ℕ ↦ ((m N : ℝ) / N) ^ k * (N : ℝ) ^ r)
    {s : ℝ} (hs : s = 1 ∨ s = -1) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∀ᶠ N : ℕ in atTop,
      Real.exp (-(1 + η) * ((a N) ^ 2 / (2 * (((m N : ℝ) / N) ^ (2 * k - 1) *
          (1 - (m N : ℝ) / N) * (H N).degreeVariance * N)))) ≤
        (uniformOrderingMeasure (Fin N)).real
          {σ : VertexOrdering (Fin N) | a N ≤ s * (H N).degreeProcess (m N) σ} ∧
      (uniformOrderingMeasure (Fin N)).real
          {σ : VertexOrdering (Fin N) | a N ≤ s * (H N).degreeProcess (m N) σ} ≤
        Real.exp (-(1 - η) * ((a N) ^ 2 / (2 * (((m N : ℝ) / N) ^ (2 * k - 1) *
          (1 - (m N : ℝ) / N) * (H N).degreeVariance * N)))) := by
  have hasymp := prop_main_asymp hr hrk hC H hmax hvar m ht_lb ht_ub a ha_pos ha_lb ha_ub
  filter_upwards
    [degreeProcess_signed_tail_lower hr hrk hC H hmax m ht_lb a ha_pos hasymp hs hη0 hη1,
     degreeProcess_signed_tail_upper hr hrk hC H hmax m ht_lb a ha_pos hasymp hs hη0 hη1] with
    N h1 h2
  exact ⟨h1, h2⟩

private lemma degreeProcess_signed_tail_tendsto_log_div {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {C : ℝ} (hC : 0 < C) (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (m : ℕ → ℕ) (ht_lb : (fun N : ℕ ↦ Real.log N / N) =o[atTop] fun N ↦ (m N : ℝ) / N)
    (ht_ub : ∀ᶠ N : ℕ in atTop, (m N : ℝ) / N ≤ 1 / 2)
    (a : ℕ → ℝ) (ha_pos : ∀ᶠ N : ℕ in atTop, 0 < a N)
    (ha_lb : (fun N : ℕ ↦ ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2))
      =o[atTop] a)
    (ha_ub : a =o[atTop] fun N : ℕ ↦ ((m N : ℝ) / N) ^ k * (N : ℝ) ^ r)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Tendsto (fun N : ℕ ↦
      Real.log ((uniformOrderingMeasure (Fin N)).real
        {σ : VertexOrdering (Fin N) | a N ≤ s * (H N).degreeProcess (m N) σ}) /
        (-((a N) ^ 2 / (2 * (((m N : ℝ) / N) ^ (2 * k - 1) * (1 - (m N : ℝ) / N) *
          (H N).degreeVariance * N))))) atTop (𝓝 1) := by
  have hasymp := prop_main_asymp hr hrk hC H hmax hvar m ht_lb ht_ub a ha_pos ha_lb ha_ub
  rw [Metric.tendsto_atTop]
  intro η hη
  set η' : ℝ := min (1 / 2) (η / 2)
  have hη'0 : 0 < η' := lt_min (by norm_num) (by positivity)
  have hη'1 : η' < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hbds := degreeProcess_signed_tail_bounds hr hrk hC H hmax hvar m ht_lb ht_ub a ha_pos
    ha_lb ha_ub hs hη'0 hη'1
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hbds.and hasymp.rate_pos)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨⟨hlo, hhi⟩, hrp⟩ := hN₀ N hN
  set P := (uniformOrderingMeasure (Fin N)).real
    {σ : VertexOrdering (Fin N) | a N ≤ s * (H N).degreeProcess (m N) σ}
  set rate := (a N) ^ 2 / (2 * (((m N : ℝ) / N) ^ (2 * k - 1) * (1 - (m N : ℝ) / N) *
    (H N).degreeVariance * N))
  have hP_pos : 0 < P := lt_of_lt_of_le (Real.exp_pos _) hlo
  have hlog_lo : -(1 + η') * rate ≤ Real.log P :=
    (Real.le_log_iff_exp_le hP_pos).mpr hlo
  have hlog_hi : Real.log P ≤ -(1 - η') * rate :=
    (Real.log_le_iff_le_exp hP_pos).mpr hhi
  have hdiv_lo : 1 - η' ≤ Real.log P / (-rate) := by
    rw [le_div_iff_of_neg (neg_lt_zero.mpr hrp)]
    linarith
  have hdiv_hi : Real.log P / (-rate) ≤ 1 + η' := by
    rw [div_le_iff_of_neg (neg_lt_zero.mpr hrp)]
    linarith
  rw [Real.dist_eq, abs_lt]
  have hη'η : η' < η := (min_le_right _ _).trans_lt (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- **Log-rate asymptotic for upper tail of the degree process (`prop:main`)**. -/
theorem degreeProcess_tail_upper_tendsto_log_div {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {C : ℝ} (hC : 0 < C) (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (m : ℕ → ℕ) (ht_lb : (fun N : ℕ ↦ Real.log N / N) =o[atTop] fun N ↦ (m N : ℝ) / N)
    (ht_ub : ∀ᶠ N : ℕ in atTop, (m N : ℝ) / N ≤ 1 / 2)
    (a : ℕ → ℝ) (ha_pos : ∀ᶠ N : ℕ in atTop, 0 < a N)
    (ha_lb : (fun N : ℕ ↦ ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2))
      =o[atTop] a)
    (ha_ub : a =o[atTop] fun N : ℕ ↦ ((m N : ℝ) / N) ^ k * (N : ℝ) ^ r) :
    Tendsto (fun N : ℕ ↦
      Real.log ((uniformOrderingMeasure (Fin N)).real
        {σ : VertexOrdering (Fin N) | a N ≤ (H N).degreeProcess (m N) σ}) /
        (-((a N) ^ 2 / (2 * (((m N : ℝ) / N) ^ (2 * k - 1) * (1 - (m N : ℝ) / N) *
          (H N).degreeVariance * N))))) atTop (𝓝 1) := by
  simpa only [one_mul] using degreeProcess_signed_tail_tendsto_log_div hr hrk hC H hmax hvar m
    ht_lb ht_ub a ha_pos ha_lb ha_ub (Or.inl rfl)

/-- **Log-rate asymptotic for lower tail of the degree process (`prop:main`)**. -/
theorem degreeProcess_tail_lower_tendsto_log_div {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {C : ℝ} (hC : 0 < C) (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (m : ℕ → ℕ) (ht_lb : (fun N : ℕ ↦ Real.log N / N) =o[atTop] fun N ↦ (m N : ℝ) / N)
    (ht_ub : ∀ᶠ N : ℕ in atTop, (m N : ℝ) / N ≤ 1 / 2)
    (a : ℕ → ℝ) (ha_pos : ∀ᶠ N : ℕ in atTop, 0 < a N)
    (ha_lb : (fun N : ℕ ↦ ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2))
      =o[atTop] a)
    (ha_ub : a =o[atTop] fun N : ℕ ↦ ((m N : ℝ) / N) ^ k * (N : ℝ) ^ r) :
    Tendsto (fun N : ℕ ↦
      Real.log ((uniformOrderingMeasure (Fin N)).real
        {σ : VertexOrdering (Fin N) | (H N).degreeProcess (m N) σ ≤ -a N}) /
        (-((a N) ^ 2 / (2 * (((m N : ℝ) / N) ^ (2 * k - 1) * (1 - (m N : ℝ) / N) *
          (H N).degreeVariance * N))))) atTop (𝓝 1) := by
  simpa only [Set.mem_ofPred_eq, neg_mul, one_mul, le_neg] using
    degreeProcess_signed_tail_tendsto_log_div hr hrk hC H hmax hvar m ht_lb ht_ub a ha_pos ha_lb
      ha_ub (Or.inr rfl)

private lemma exp_form_of_tendsto_log_div {P rate : ℕ → ℝ}
    (htend : Tendsto (fun N ↦ Real.log (P N) / (-rate N)) atTop (𝓝 1))
    (hrate : ∀ᶠ N in atTop, 0 < rate N)
    (hP : ∀ᶠ N in atTop, 0 < P N) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N in atTop, P N = Real.exp (-(1 + o N) * rate N) := by
  refine ⟨fun N ↦ Real.log (P N) / (-rate N) - 1, ?_, ?_⟩
  · simpa only [sub_self] using htend.sub_const 1
  · filter_upwards [hrate, hP] with N hrp hPp
    have hne : (-rate N) ≠ 0 := neg_ne_zero.mpr hrp.ne'
    have harg : -(1 + (Real.log (P N) / (-rate N) - 1)) * rate N = Real.log (P N) := by
      field_simp [hne]; ring
    rw [harg, Real.exp_log hPp]

/-- **Upper tail moderate deviations for the degree process (`prop:main`)**. -/
theorem degreeProcess_tail_upper {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) {C : ℝ} (hC : 0 < C)
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (m : ℕ → ℕ) (ht_lb : (fun N : ℕ ↦ Real.log N / N) =o[atTop] fun N ↦ (m N : ℝ) / N)
    (ht_ub : ∀ᶠ N : ℕ in atTop, (m N : ℝ) / N ≤ 1 / 2)
    (a : ℕ → ℝ) (ha_pos : ∀ᶠ N : ℕ in atTop, 0 < a N)
    (ha_lb : (fun N : ℕ ↦ ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2))
      =o[atTop] a)
    (ha_ub : a =o[atTop] fun N : ℕ ↦ ((m N : ℝ) / N) ^ k * (N : ℝ) ^ r) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (uniformOrderingMeasure (Fin N)).real
          {σ : VertexOrdering (Fin N) | a N ≤ (H N).degreeProcess (m N) σ} =
          Real.exp (-(1 + o N) * (a N) ^ 2 / (2 * (1 - (m N : ℝ) / N) *
            ((m N : ℝ) / N) ^ (2 * k - 1) * (H N).degreeVariance * N)) := by
  have hasymp := prop_main_asymp hr hrk hC H hmax hvar m ht_lb ht_ub a ha_pos ha_lb ha_ub
  have hbds := degreeProcess_signed_tail_bounds hr hrk hC H hmax hvar m ht_lb ht_ub a ha_pos
    ha_lb ha_ub (Or.inl rfl) (η := 1 / 2) (by norm_num) (by norm_num)
  have hP : ∀ᶠ N : ℕ in atTop, 0 < (uniformOrderingMeasure (Fin N)).real
      {σ : VertexOrdering (Fin N) | a N ≤ (H N).degreeProcess (m N) σ} :=
    hbds.mono fun _ h ↦ by
      simpa only [one_mul] using lt_of_lt_of_le (Real.exp_pos _) h.1
  obtain ⟨o, ho, heq⟩ := exp_form_of_tendsto_log_div
    (degreeProcess_tail_upper_tendsto_log_div hr hrk hC H hmax hvar m ht_lb ht_ub a ha_pos
      ha_lb ha_ub) hasymp.rate_pos hP
  refine ⟨o, ho, heq.mono fun N hN ↦ ?_⟩
  rw [hN]; congr 1; ring

/-- **Lower tail moderate deviations for the degree process (`prop:main`)**. -/
theorem degreeProcess_tail_lower {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) {C : ℝ} (hC : 0 < C)
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (m : ℕ → ℕ) (ht_lb : (fun N : ℕ ↦ Real.log N / N) =o[atTop] fun N ↦ (m N : ℝ) / N)
    (ht_ub : ∀ᶠ N : ℕ in atTop, (m N : ℝ) / N ≤ 1 / 2)
    (a : ℕ → ℝ) (ha_pos : ∀ᶠ N : ℕ in atTop, 0 < a N)
    (ha_lb : (fun N : ℕ ↦ ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2))
      =o[atTop] a)
    (ha_ub : a =o[atTop] fun N : ℕ ↦ ((m N : ℝ) / N) ^ k * (N : ℝ) ^ r) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (uniformOrderingMeasure (Fin N)).real
          {σ : VertexOrdering (Fin N) | (H N).degreeProcess (m N) σ ≤ -a N} =
          Real.exp (-(1 + o N) * (a N) ^ 2 / (2 * (1 - (m N : ℝ) / N) *
            ((m N : ℝ) / N) ^ (2 * k - 1) * (H N).degreeVariance * N)) := by
  have hasymp := prop_main_asymp hr hrk hC H hmax hvar m ht_lb ht_ub a ha_pos ha_lb ha_ub
  have hbds := degreeProcess_signed_tail_bounds hr hrk hC H hmax hvar m ht_lb ht_ub a ha_pos
    ha_lb ha_ub (Or.inr rfl) (η := 1 / 2) (by norm_num) (by norm_num)
  have hP : ∀ᶠ N in atTop, 0 < (uniformOrderingMeasure (Fin N)).real
      {σ : VertexOrdering (Fin N) | (H N).degreeProcess (m N) σ ≤ -a N} :=
    hbds.mono fun N h ↦ by
      simpa only [Set.mem_ofPred_eq, neg_mul, one_mul, le_neg] using
        lt_of_lt_of_le (Real.exp_pos _) h.1
  obtain ⟨o, ho, heq⟩ := exp_form_of_tendsto_log_div
    (degreeProcess_tail_lower_tendsto_log_div hr hrk hC H hmax hvar m ht_lb ht_ub a ha_pos
      ha_lb ha_ub) hasymp.rate_pos hP
  refine ⟨o, ho, heq.mono fun N hN ↦ ?_⟩
  rw [hN]; congr 1; ring

/-- **Moderate deviations for the degree process (`prop:main`)**: both upper and lower tails. -/
theorem degreeProcess_tail {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) {C : ℝ} (hC : 0 < C)
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (m : ℕ → ℕ) (ht_lb : (fun N : ℕ ↦ Real.log N / N) =o[atTop] fun N ↦ (m N : ℝ) / N)
    (ht_ub : ∀ᶠ N : ℕ in atTop, (m N : ℝ) / N ≤ 1 / 2)
    (a : ℕ → ℝ) (ha_pos : ∀ᶠ N : ℕ in atTop, 0 < a N)
    (ha_lb : (fun N : ℕ ↦ ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2))
      =o[atTop] a)
    (ha_ub : a =o[atTop] fun N : ℕ ↦ ((m N : ℝ) / N) ^ k * (N : ℝ) ^ r) :
    (∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (uniformOrderingMeasure (Fin N)).real
          {σ : VertexOrdering (Fin N) | a N ≤ (H N).degreeProcess (m N) σ} =
          Real.exp (-(1 + o N) * (a N) ^ 2 / (2 * (1 - (m N : ℝ) / N) *
            ((m N : ℝ) / N) ^ (2 * k - 1) * (H N).degreeVariance * N))) ∧
    (∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (uniformOrderingMeasure (Fin N)).real
          {σ : VertexOrdering (Fin N) | (H N).degreeProcess (m N) σ ≤ -a N} =
          Real.exp (-(1 + o N) * (a N) ^ 2 / (2 * (1 - (m N : ℝ) / N) *
            ((m N : ℝ) / N) ^ (2 * k - 1) * (H N).degreeVariance * N))) :=
  ⟨degreeProcess_tail_upper hr hrk hC H hmax hvar m ht_lb ht_ub a ha_pos ha_lb ha_ub,
   degreeProcess_tail_lower hr hrk hC H hmax hvar m ht_lb ht_ub a ha_pos ha_lb ha_ub⟩

end PropMain

end Papers.arxiv_2012_09280
