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


public import Papers.arxiv_2012_09280.BinomialDeviationsBase

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2012_09280.ArithmeticHypergraphs

/-!
# Binomial Subset Moderate Deviations (`sec:pworld`, `thm:pworld`)

Formalization of Theorem 1.1 (`\label{thm:pworld}`) and Section 8 (`\label{sec:pworld}`) of
Griffiths–Koch–Secco (`arXiv:2012.09280`) for the binomial random subset model $B_p$:

1. **Three-regime decomposition (`eq:mtop`)**: splits the binomial mixture sum over $m \in [0, N]$
   into Regimes (i), (ii) (via the maximizer on $[m_0, m^\circ]$), and (iii) for the upper bound,
   and evaluates the optimal $m_{\eta^*}$ term for the lower bound.
2. **Theorem 1.1 (`\label{thm:pworld}`)**: `bernoulliDev_tail_upper_tendsto_log_div`,
   `bernoulliDev_tail_lower_tendsto_log_div`, `bernoulliDev_tail_upper`, `bernoulliDev_tail_lower`,
   and `bernoulliDev_tail`.
3. **Joint non-vacuity witness**: `bernoulliDev_tail_nonvacuous_witness` on `apHypergraph 3` with
   $p_N = 1/3$ and $\delta_N = N^{-1/4}$.

## Main declarations

- `Papers.«arxiv-2012.09280».bernoulliDev_tail_upper_tendsto_log_div`
- `Papers.«arxiv-2012.09280».bernoulliDev_tail_lower_tendsto_log_div`
- `Papers.«arxiv-2012.09280».bernoulliDev_tail_upper`
- `Papers.«arxiv-2012.09280».bernoulliDev_tail_lower`
- `Papers.«arxiv-2012.09280».bernoulliDev_tail`
- `Papers.«arxiv-2012.09280».bernoulliDev_tail_nonvacuous_witness`

## Source correspondence

`irreg.tex`:
- Sec. 1 (`\label{thm:pworld}`), Sec. 8 (`\label{sec:pworld}`, lines 1270–1333): all
  declarations above.
-/

public section

namespace Papers.arxiv_2012_09280

open Filter MeasureTheory ProbabilityTheory TauCeti Asymptotics
open scoped ENNReal Finset NNReal Topology

/-! ### 3. Three-Regime Decomposition and Log-Rate Convergence (`eq:mtop`) -/

section RegimeBounds

private noncomputable def m0Seq (p : ℕ → unitInterval) (s : ℝ) (N : ℕ) : ℕ :=
  if s = 1 then Nat.floor ((p N : ℝ) * N) else Nat.ceil ((p N : ℝ) * N)

private noncomputable def mStarSeq {k : ℕ}
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N)) (p : ℕ → unitInterval)
    (δ : ℕ → ℝ) (s : ℝ) (N : ℕ) : ℕ :=
  if s = 1 then Nat.floor ((1 + etaStar H N * δ N / k) * (p N : ℝ) * N)
  else Nat.ceil ((1 - etaStar H N * δ N / k) * (p N : ℝ) * N)

private noncomputable def mCircSeq {k : ℕ}
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N)) (p : ℕ → unitInterval)
    (δ : ℕ → ℝ) (s : ℝ) (N : ℕ) : ℕ :=
  if s = 1 then Nat.ceil ((1 + etaCirc H N * δ N / k) * (p N : ℝ) * N)
  else Nat.floor ((1 - etaCirc H N * δ N / k) * (p N : ℝ) * N)

private lemma exp_upper_of_log_add_cost_tendsto {f c r : ℕ → ℝ}
    (hf_pos : ∀ᶠ N in atTop, 0 < f N) (hr_pos : ∀ᶠ N in atTop, 0 < r N)
    (hcr : ∀ᶠ N in atTop, r N ≤ c N)
    (hlim : Tendsto (fun N ↦ (Real.log (f N) + c N) / r N) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, f N ≤ Real.exp (-(1 - ε) * r N) := by
  filter_upwards [hf_pos, hr_pos, hcr, hlim.eventually (Metric.ball_mem_nhds 0 hε)] with
    N hf hr hle hball
  rw [Real.dist_eq, sub_zero, abs_lt] at hball
  have h1 : Real.log (f N) + c N < ε * r N := (div_lt_iff₀ hr).mp hball.2
  exact (Real.log_le_iff_le_exp hf).mp (by linarith)

private lemma exp_lower_of_log_add_rate_tendsto {f r : ℕ → ℝ}
    (hf_pos : ∀ᶠ N in atTop, 0 < f N) (hr_pos : ∀ᶠ N in atTop, 0 < r N)
    (hlim : Tendsto (fun N ↦ (Real.log (f N) + r N) / r N) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, Real.exp (-(1 + ε) * r N) ≤ f N := by
  filter_upwards [hf_pos, hr_pos, hlim.eventually (Metric.ball_mem_nhds 0 hε)] with
    N hf hr hball
  rw [Real.dist_eq, sub_zero, abs_lt] at hball
  have h1 : -ε * r N < Real.log (f N) + r N := by
    have := (lt_div_iff₀ hr).mp hball.1; linarith
  exact (Real.le_log_iff_exp_le hf).mp (by linarith)

private lemma termMass_mEta_asymp {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) {C : ℝ} (hC : 0 < C)
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (p : ℕ → unitInterval) (hp_pos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ))
    (hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c)
    (δ : ℕ → ℝ) (hδ_pos : ∀ᶠ N : ℕ in atTop, 0 < δ N)
    (hδ_lb : (fun N : ℕ ↦ Real.sqrt (Real.log N / ((p N : ℝ) * N))) =o[atTop] δ)
    (hδ_ub : δ =o[atTop] fun N ↦ (p N : ℝ) ^ (((k : ℝ) - r) / (2 * ((r : ℝ) - 1))))
    {s : ℝ} (hs : s = 1 ∨ s = -1) (η : ℕ → ℝ)
    (hη_lo : ∀ᶠ N : ℕ in atTop, 0 ≤ η N) (hη_hi : ∀ᶠ N : ℕ in atTop, η N ≤ etaCirc H N)
    (m : ℕ → ℕ)
    (hm_approx : ∀ᶠ N : ℕ in atTop,
      |(m N : ℝ) - (1 + s * η N * δ N / k) * (p N : ℝ) * N| ≤ 1) :
    (∀ᶠ N : ℕ in atTop, 0 < termMass H p δ s N (m N)) ∧
      Tendsto (fun N : ℕ ↦
        (Real.log (termMass H p δ s N (m N)) + costB k H p δ N (η N)) / rateB k H p δ N)
        atTop (𝓝 0) := by
  have hb := hypergraph_param_bounds hr hrk hC H hmax hvar p hp_pos hp_ub δ hδ_pos
  have hη_abs : ∀ᶠ N : ℕ in atTop, |η N| ≤ 1 := by
    filter_upwards [hη_lo, hη_hi, hb.2] with N hlo hhi hpar
    have hcirc1 : etaCirc H N ≤ 1 := hpar.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by linarith [hb.1.1])
    rw [abs_of_nonneg hlo]; exact hhi.trans hcirc1
  obtain ⟨hb_pos, hb_lim⟩ := mEta_binomial_log_error hr hrk hC H hmax hvar p hp_pos hp_ub δ
    hδ_pos hδ_lb hδ_ub hs η hη_abs m hm_approx
  obtain ⟨hu_pos, hu_lim⟩ := mEta_uniformDev_tail_asymp hr hrk hC H hmax hvar p hp_pos hp_ub δ
    hδ_pos hδ_lb hδ_ub hs η hη_lo hη_hi m hm_approx
  refine ⟨by
    filter_upwards [hb_pos, hu_pos] with N hb0 hu0
    rw [termMass_def]; exact mul_pos hb0 hu0, ?_⟩
  have hsum := hb_lim.add hu_lim
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hb_pos, hu_pos] with N hb0 hu0
  rw [termMass_def, costB_def]
  rw [Real.log_mul hb0.ne' hu0.ne']; ring

private lemma mStar_lower_bound {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) {C : ℝ} (hC : 0 < C)
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (p : ℕ → unitInterval) (hp_pos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ))
    (hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c)
    (δ : ℕ → ℝ) (hδ_pos : ∀ᶠ N : ℕ in atTop, 0 < δ N)
    (hδ_lb : (fun N : ℕ ↦ Real.sqrt (Real.log N / ((p N : ℝ) * N))) =o[atTop] δ)
    (hδ_ub : δ =o[atTop] fun N ↦ (p N : ℝ) ^ (((k : ℝ) - r) / (2 * ((r : ℝ) - 1))))
    {s : ℝ} (hs : s = 1 ∨ s = -1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, mStarSeq H p δ s N ≤ N ∧
      Real.exp (-(1 + ε) * rateB k H p δ N) ≤ termMass H p δ s N (mStarSeq H p δ s N) := by
  have hk2 : 2 ≤ k := hr.trans hrk
  have hb := hypergraph_param_bounds hr hrk hC H hmax hvar p hp_pos hp_ub δ hδ_pos
  have hδ_zero := delta_tendsto_zero hr hrk p δ hδ_ub
  have hη_lo : ∀ᶠ N : ℕ in atTop, 0 ≤ etaStar H N :=
    hb.2.mono fun _ hpar ↦ hb.1.2.le.trans hpar.2.2.2.2.2.2.2.2.2.2.1
  have hη_hi : ∀ᶠ N : ℕ in atTop, etaStar H N ≤ etaCirc H N :=
    hb.2.mono fun _ hpar ↦ hpar.2.2.2.2.2.2.2.2.2.2.2.1
  have hη_abs : ∀ᶠ N : ℕ in atTop, |etaStar H N| ≤ 1 := by
    filter_upwards [hη_lo, hη_hi, hb.2] with N hlo hhi hpar
    rw [abs_of_nonneg hlo]
    exact hhi.trans (hpar.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by linarith [hb.1.1]))
  have hm_approx : ∀ᶠ N : ℕ in atTop,
      |(mStarSeq H p δ s N : ℝ) - (1 + s * etaStar H N * δ N / k) * (p N : ℝ) * N| ≤ 1 := by
    filter_upwards [hη_lo, hη_hi, hb.2, hp_pos, hδ_pos,
      hδ_zero.eventually (Iic_mem_nhds one_pos)] with N hlo hhi hpar hp0 hδ0 hδ1
    have hN1 := hpar.1
    have hcirc1 : etaCirc H N ≤ 1 := hpar.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by linarith [hb.1.1])
    have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    rcases hs with rfl | rfl
    · simp only [mStarSeq, ↓reduceIte, one_mul]
      exact Nat.abs_floor_sub_le (by positivity)
    · have h1m : (0 : ℝ) ≤ 1 - etaStar H N * δ N / k := by
        have h1 : etaStar H N * δ N ≤ 1 := by nlinarith [hhi.trans hcirc1]
        have h2 : etaStar H N * δ N / k ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      simp only [mStarSeq, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, neg_mul, one_mul,
        show (1 + -(etaStar H N * δ N) / k) = 1 - etaStar H N * δ N / k by ring]
      exact Nat.abs_ceil_sub_le (by positivity)
  have hseq := mEta_seq_bounds hr hrk p hp_pos hp_ub δ hδ_pos hδ_lb hδ_ub hs (etaStar H) hη_abs
    (mStarSeq H p δ s) hm_approx
  obtain ⟨ht_pos, ht_lim⟩ := termMass_mEta_asymp hr hrk hC H hmax hvar p hp_pos hp_ub δ hδ_pos
    hδ_lb hδ_ub hs (etaStar H) hη_lo hη_hi (mStarSeq H p δ s) hm_approx
  have ht_lim' : Tendsto (fun N : ℕ ↦
      (Real.log (termMass H p δ s N (mStarSeq H p δ s N)) + rateB k H p δ N) /
        rateB k H p δ N) atTop (𝓝 0) :=
    ht_lim.congr' (hb.2.mono fun _ hpar ↦ by rw [hpar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
  have hlo := exp_lower_of_log_add_rate_tendsto ht_pos
    (hb.2.mono fun _ hpar ↦ hpar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ht_lim' hε
  filter_upwards [hseq.2.2.1, hlo] with N hmN hlb
  exact ⟨hmN.1, hlb⟩

private lemma regimes_termMass_upper_bound {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {C : ℝ} (hC : 0 < C) (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (p : ℕ → unitInterval) (hp_pos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ))
    (hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c)
    (δ : ℕ → ℝ) (hδ_pos : ∀ᶠ N : ℕ in atTop, 0 < δ N)
    (hδ_lb : (fun N : ℕ ↦ Real.sqrt (Real.log N / ((p N : ℝ) * N))) =o[atTop] δ)
    (hδ_ub : δ =o[atTop] fun N ↦ (p N : ℝ) ^ (((k : ℝ) - r) / (2 * ((r : ℝ) - 1))))
    {s : ℝ} (hs : s = 1 ∨ s = -1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ m ≤ N,
      termMass H p δ s N m ≤ Real.exp (-(1 - ε) * rateB k H p δ N) := by
  have hk2 : 2 ≤ k := hr.trans hrk
  have hk_pos : (0 : ℝ) < k := by positivity
  have hb := hypergraph_param_bounds hr hrk hC H hmax hvar p hp_pos hp_ub δ hδ_pos
  have hrp_all : ∀ᶠ N : ℕ in atTop, 0 < rateB k H p δ N :=
    hb.2.mono fun _ hpar ↦ hpar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hδ_zero := delta_tendsto_zero hr hrk p δ hδ_ub
  have h1mc_pos : ∀ᶠ N : ℕ in atTop, 0 ≤ 1 - etaCirc H N * δ N / k := by
    filter_upwards [hb.2, hδ_pos, hδ_zero.eventually (Iic_mem_nhds one_pos)] with N hpar hδ0 hδ1
    have hcirc1 : etaCirc H N ≤ 1 := hpar.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by linarith [hb.1.1])
    have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have h1 : etaCirc H N * δ N ≤ 1 := by nlinarith [Real.sqrt_nonneg (etaStar H N)]
    have h2 : etaCirc H N * δ N / k ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hk_pos (by norm_num)]; linarith
    linarith
  have hm0_approx : ∀ᶠ N : ℕ in atTop,
      |(m0Seq p s N : ℝ) - (1 + s * (0 : ℝ) * δ N / k) * (p N : ℝ) * N| ≤ 1 := by
    filter_upwards [hp_pos] with N hp0
    simp only [mul_zero, zero_mul, zero_div, add_zero, one_mul]
    rcases hs with rfl | rfl
    · simp only [m0Seq, ↓reduceIte]; exact Nat.abs_floor_sub_le (by positivity)
    · simp only [m0Seq, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
      exact Nat.abs_ceil_sub_le (by positivity)
  have hm0_leN : ∀ᶠ N : ℕ in atTop, m0Seq p s N ≤ N :=
    (mEta_seq_bounds hr hrk p hp_pos hp_ub δ hδ_pos hδ_lb hδ_ub hs (fun _ ↦ 0)
      (Eventually.of_forall fun _ ↦ by norm_num) (m0Seq p s) hm0_approx).2.2.1.mono fun _ h ↦ h.1
  have hetaCirc_nn : ∀ᶠ N : ℕ in atTop, 0 ≤ etaCirc H N :=
    hb.2.mono fun _ hpar ↦ hb.1.2.le.trans (hpar.2.2.2.2.2.2.2.2.2.2.1.trans
      hpar.2.2.2.2.2.2.2.2.2.2.2.1)
  obtain ⟨hu0_pos, hu0_lim⟩ := mEta_uniformDev_tail_asymp hr hrk hC H hmax hvar p hp_pos hp_ub δ
    hδ_pos hδ_lb hδ_ub hs (fun _ ↦ 0) (Eventually.of_forall fun _ ↦ le_rfl)
    hetaCirc_nn (m0Seq p s) hm0_approx
  have hreg1_bd : ∀ᶠ N : ℕ in atTop,
      (uniformSubsetMeasure (Fin N) (m0Seq p s N)).real (tailEvent H p δ s N) ≤
        Real.exp (-(1 - ε) * rateB k H p δ N) :=
    exp_upper_of_log_add_cost_tendsto hu0_pos hrp_all (hb.2.mono fun N hpar ↦ by
      have h0 := hpar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0
      simpa [costB_def, costBin_def] using h0) hu0_lim hε
  have hcirc_abs : ∀ᶠ N : ℕ in atTop, |etaCirc H N| ≤ 1 := by
    filter_upwards [hb.2, hetaCirc_nn] with N hpar hnn
    rw [abs_of_nonneg hnn]
    exact hpar.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by linarith [hb.1.1])
  have hmc_approx : ∀ᶠ N : ℕ in atTop,
      |(mCircSeq H p δ s N : ℝ) - (1 + s * etaCirc H N * δ N / k) * (p N : ℝ) * N| ≤ 1 := by
    filter_upwards [hp_pos, hδ_pos, h1mc_pos, hetaCirc_nn] with N hp0 hδ0 h1mc hcirc_nn
    rcases hs with rfl | rfl
    · simp only [mCircSeq, ↓reduceIte, one_mul]; exact Nat.abs_ceil_sub_le (by positivity)
    · simp only [mCircSeq, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, neg_mul, one_mul,
        show (1 + -(etaCirc H N * δ N) / k) = 1 - etaCirc H N * δ N / k by ring]
      exact Nat.abs_floor_sub_le (by positivity)
  obtain ⟨hbc_pos, hbc_lim⟩ := mEta_binomial_log_error hr hrk hC H hmax hvar p hp_pos hp_ub δ
    hδ_pos hδ_lb hδ_ub hs (etaCirc H) hcirc_abs (mCircSeq H p δ s) hmc_approx
  have hreg3_bd : ∀ᶠ N : ℕ in atTop,
      (ProbabilityTheory.binomial N (p N)).real {mCircSeq H p δ s N} ≤
        Real.exp (-(1 - ε) * rateB k H p δ N) :=
    exp_upper_of_log_add_cost_tendsto hbc_pos hrp_all
      (hb.2.mono fun _ hpar ↦ hpar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.ge) hbc_lim hε
  have hord_both : ∀ᶠ N : ℕ in atTop,
      ((p N : ℝ) * N ≤ (1 + etaCirc H N * δ N / k) * (p N : ℝ) * N ∧
        m0Seq p 1 N ≤ mCircSeq H p δ 1 N) ∧
      ((1 - etaCirc H N * δ N / k) * (p N : ℝ) * N ≤ (p N : ℝ) * N ∧
        mCircSeq H p δ (-1) N ≤ m0Seq p (-1) N) := by
    filter_upwards [hb.2, hp_pos, hδ_pos, h1mc_pos, hetaCirc_nn] with N hpar hp0 hδ0 h1mc hcirc_nn
    have hN1 := hpar.1
    have hsh : 0 ≤ etaCirc H N * δ N / k * ((p N : ℝ) * N) := by positivity
    have hge : (p N : ℝ) * N ≤ (1 + etaCirc H N * δ N / k) * (p N : ℝ) * N := by
      linarith [show (1 + etaCirc H N * δ N / k) * (p N : ℝ) * N =
        (p N : ℝ) * N + etaCirc H N * δ N / k * ((p N : ℝ) * N) by ring]
    have hle : (1 - etaCirc H N * δ N / k) * (p N : ℝ) * N ≤ (p N : ℝ) * N := by
      linarith [show (1 - etaCirc H N * δ N / k) * (p N : ℝ) * N =
        (p N : ℝ) * N - etaCirc H N * δ N / k * ((p N : ℝ) * N) by ring]
    refine ⟨⟨hge, ?_⟩, ⟨hle, ?_⟩⟩
    · simp only [m0Seq, mCircSeq, ↓reduceIte]
      exact_mod_cast (Nat.floor_le (by positivity)).trans (hge.trans (Nat.le_ceil _))
    · simp only [m0Seq, mCircSeq, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
      exact_mod_cast (Nat.floor_le (by positivity)).trans (hle.trans (Nat.le_ceil _))
  let mLo : ℕ → ℕ := fun N ↦ min (m0Seq p s N) (mCircSeq H p δ s N)
  let mHi : ℕ → ℕ := fun N ↦ max (m0Seq p s N) (mCircSeq H p δ s N)
  have hex : ∀ N : ℕ, ∃ m ∈ Finset.Icc (mLo N) (mHi N),
      ∀ y ∈ Finset.Icc (mLo N) (mHi N), termMass H p δ s N y ≤ termMass H p δ s N m := fun N ↦
    Finset.exists_max_image (Finset.Icc (mLo N) (mHi N)) (termMass H p δ s N)
      ⟨mLo N, Finset.left_mem_Icc.mpr min_le_max⟩
  let mMax : ℕ → ℕ := fun N ↦ Classical.choose (hex N)
  have hmMax_mem : ∀ N : ℕ, mMax N ∈ Finset.Icc (mLo N) (mHi N) :=
    fun N ↦ (Classical.choose_spec (hex N)).1
  have hmMax_ge : ∀ N : ℕ, ∀ y ∈ Finset.Icc (mLo N) (mHi N),
      termMass H p δ s N y ≤ termMass H p δ s N (mMax N) :=
    fun N ↦ (Classical.choose_spec (hex N)).2
  let ηMax : ℕ → ℝ := fun N ↦
    max 0 (min (etaCirc H N) (s * ((mMax N : ℝ) / ((p N : ℝ) * N) - 1) * k / δ N))
  have hηMax_lo : ∀ᶠ N : ℕ in atTop, 0 ≤ ηMax N := Eventually.of_forall fun _ ↦ le_max_left _ _
  have hηMax_hi : ∀ᶠ N : ℕ in atTop, ηMax N ≤ etaCirc H N :=
    hetaCirc_nn.mono fun _ hnn ↦ max_le hnn (min_le_left _ _)
  have hmMax_approx : ∀ᶠ N : ℕ in atTop,
      |(mMax N : ℝ) - (1 + s * ηMax N * δ N / k) * (p N : ℝ) * N| ≤ 1 := by
    filter_upwards [hb.2, hp_pos, hδ_pos, h1mc_pos, hord_both, hetaCirc_nn] with N hpar hp0 hδ0
      h1mc ⟨⟨_, hord1⟩, ⟨_, hord2⟩⟩ hcirc_nn
    have hN1 := hpar.1
    have hP_pos : 0 < (p N : ℝ) * N := by positivity
    have hA_pos : 0 < δ N * ((p N : ℝ) * N) / k := by positivity
    have hmem := Finset.mem_Icc.mp (hmMax_mem N)
    let ηr : ℝ := s * ((mMax N : ℝ) / ((p N : ℝ) * N) - 1) * k / δ N
    have hηr_id : s * ηr * (δ N * ((p N : ℝ) * N) / k) = (mMax N : ℝ) - (p N : ℝ) * N := by
      dsimp only [ηr]; rcases hs with rfl | rfl <;> field_simp [hP_pos.ne', hδ0.ne', hk_pos.ne']
    rcases le_or_gt ηr 0 with hle0 | hgt0
    · have hη_eq : ηMax N = 0 := by
        dsimp only [ηMax]; rw [min_eq_right (hle0.trans hcirc_nn), max_eq_left hle0]
      rw [hη_eq, mul_zero, zero_mul, zero_div, add_zero, one_mul]
      have hmul_le : ηr * (δ N * ((p N : ℝ) * N) / k) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle0 hA_pos.le
      rcases hs with rfl | rfl
      · have hleP : (mMax N : ℝ) ≤ (p N : ℝ) * N := by linarith [one_mul ηr ▸ hηr_id]
        have hm0_le : m0Seq p 1 N ≤ mMax N := by simpa [mLo, min_eq_left hord1] using hmem.1
        have hlt : (p N : ℝ) * N < (mMax N : ℝ) + 1 :=
          (Nat.lt_floor_add_one _).trans_le (by
            have : (m0Seq p 1 N : ℝ) ≤ mMax N := by exact_mod_cast hm0_le
            simp only [m0Seq, ↓reduceIte] at this; linarith)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have hgeP : (p N : ℝ) * N ≤ (mMax N : ℝ) := by linarith [hηr_id]
        have hle_m0 : mMax N ≤ m0Seq p (-1) N := by simpa [mHi, max_eq_left hord2] using hmem.2
        have hlt : (mMax N : ℝ) < (p N : ℝ) * N + 1 :=
          (by exact_mod_cast hle_m0 : (mMax N : ℝ) ≤ m0Seq p (-1) N).trans_lt (by
            simp only [m0Seq, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
            exact Nat.ceil_lt_add_one hP_pos.le)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rcases le_or_gt ηr (etaCirc H N) with hle_c | hgt_c
      · have hη_eq : ηMax N = ηr := by
          dsimp only [ηMax]; rw [min_eq_right hle_c, max_eq_right hgt0.le]
        rw [hη_eq, show (1 + s * ηr * δ N / k) * (p N : ℝ) * N =
          (p N : ℝ) * N + s * ηr * (δ N * ((p N : ℝ) * N) / k) by ring,
          hηr_id, show (mMax N : ℝ) - ((p N : ℝ) * N + ((mMax N : ℝ) - (p N : ℝ) * N)) = 0 by ring,
          abs_zero]
        exact zero_le_one
      · have hη_eq : ηMax N = etaCirc H N := by
          dsimp only [ηMax]; rw [min_eq_left hgt_c.le, max_eq_right hcirc_nn]
        rw [hη_eq]
        have hmul_lt : etaCirc H N * (δ N * ((p N : ℝ) * N) / k) <
            ηr * (δ N * ((p N : ℝ) * N) / k) := mul_lt_mul_of_pos_right hgt_c hA_pos
        rcases hs with rfl | rfl
        · have hid : (1 + 1 * etaCirc H N * δ N / k) * (p N : ℝ) * N =
              (p N : ℝ) * N + etaCirc H N * (δ N * ((p N : ℝ) * N) / k) := by ring
          have hge_x1 : (1 + 1 * etaCirc H N * δ N / k) * (p N : ℝ) * N < (mMax N : ℝ) := by
            linarith [one_mul ηr ▸ hηr_id]
          have hle_mc : mMax N ≤ mCircSeq H p δ 1 N := by
            simpa [mHi, max_eq_right hord1] using hmem.2
          have hlt : (mMax N : ℝ) < (1 + etaCirc H N * δ N / k) * (p N : ℝ) * N + 1 :=
            (by exact_mod_cast hle_mc : (mMax N : ℝ) ≤ mCircSeq H p δ 1 N).trans_lt (by
              simp only [mCircSeq, ↓reduceIte]; exact Nat.ceil_lt_add_one (by positivity))
          rw [one_mul] at hge_x1 ⊢
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        · have hid : (1 + (-1) * etaCirc H N * δ N / k) * (p N : ℝ) * N =
              (p N : ℝ) * N - etaCirc H N * (δ N * ((p N : ℝ) * N) / k) := by ring
          have hηr' : -(ηr * (δ N * ((p N : ℝ) * N) / k)) = (mMax N : ℝ) - (p N : ℝ) * N := by
            linarith [hηr_id]
          have hle_x1 : (mMax N : ℝ) < (1 + (-1) * etaCirc H N * δ N / k) * (p N : ℝ) * N := by
            linarith
          have hmc_le : mCircSeq H p δ (-1) N ≤ mMax N := by
            simpa [mLo, min_eq_right hord2] using hmem.1
          have hlt : (1 - etaCirc H N * δ N / k) * (p N : ℝ) * N < (mMax N : ℝ) + 1 :=
            (Nat.lt_floor_add_one _).trans_le (by
              have : (mCircSeq H p δ (-1) N : ℝ) ≤ mMax N := by exact_mod_cast hmc_le
              simp only [mCircSeq, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at this; linarith)
          have hEq : (1 + (-1) * etaCirc H N * δ N / k) * (p N : ℝ) * N =
              (1 - etaCirc H N * δ N / k) * (p N : ℝ) * N := by ring
          rw [hEq] at hle_x1 ⊢
          exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨hmax_pos, hmax_lim⟩ := termMass_mEta_asymp hr hrk hC H hmax hvar p hp_pos hp_ub δ
    hδ_pos hδ_lb hδ_ub hs ηMax hηMax_lo hηMax_hi mMax hmMax_approx
  have hreg2_bd : ∀ᶠ N : ℕ in atTop,
      termMass H p δ s N (mMax N) ≤ Real.exp (-(1 - ε) * rateB k H p δ N) :=
    exp_upper_of_log_add_cost_tendsto hmax_pos hrp_all
      (hb.2.mono fun N hpar ↦ hpar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (ηMax N)) hmax_lim hε
  filter_upwards [hp_pos, h1mc_pos, hord_both, hm0_leN, hreg1_bd, hreg2_bd, hreg3_bd] with
    N hp0 h1mc ⟨⟨hge1, hord1⟩, ⟨hle2, hord2⟩⟩ hm0N hr1 hr2 hr3
  intro m hmN
  rcases hs with rfl | rfl
  · by_cases hm1 : m ≤ m0Seq p 1 N
    · have hb1 : (ProbabilityTheory.binomial N (p N)).real {m} ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      have hev : tailEvent H p δ 1 N =
          {B : Set (Fin N) | (1 + δ N) * (p N : ℝ) ^ k * (H N).edgeWeightSum ≤
            (H N).inducedCount B} := by
        ext B
        simp only [tailEvent_def, Set.mem_ofPred_eq, WeightedUniformHypergraph.bernoulliDev_def]
        constructor <;> intro h <;> linarith
      have hu_le : (uniformSubsetMeasure (Fin N) m).real (tailEvent H p δ 1 N) ≤
          (uniformSubsetMeasure (Fin N) (m0Seq p 1 N)).real (tailEvent H p δ 1 N) := by
        rw [hev]
        exact uniformSubsetMeasure_inducedCount_ge_mono (H N) hm1 (by simpa using hm0N) _
      rw [termMass_def]
      exact (mul_le_of_le_one_left measureReal_nonneg hb1).trans (hu_le.trans hr1)
    · by_cases hm3 : mCircSeq H p δ 1 N ≤ m
      · let _ := isProbabilityMeasure_uniformSubsetMeasure (V := Fin N)
          (by simpa only [Fintype.card_fin] using hmN)
        have hu1 : (uniformSubsetMeasure (Fin N) m).real (tailEvent H p δ 1 N) ≤ 1 :=
          (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        have hmc_ge : (p N : ℝ) * N ≤ (mCircSeq H p δ 1 N : ℝ) := by
          simp only [mCircSeq, ↓reduceIte]; exact hge1.trans (Nat.le_ceil _)
        rw [termMass_def]
        exact (mul_le_of_le_one_right measureReal_nonneg hu1).trans
          ((binomial_real_singleton_antitone_right hmc_ge hm3).trans hr3)
      · have hmem : m ∈ Finset.Icc (mLo N) (mHi N) := by
          rw [Finset.mem_Icc]; dsimp only [mLo, mHi]
          rw [min_eq_left hord1, max_eq_right hord1]; omega
        exact (hmMax_ge N m hmem).trans hr2
  · by_cases hm1 : m0Seq p (-1) N ≤ m
    · have hb1 : (ProbabilityTheory.binomial N (p N)).real {m} ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      have hev : tailEvent H p δ (-1) N =
          {B : Set (Fin N) | (H N).inducedCount B ≤
            (1 - δ N) * (p N : ℝ) ^ k * (H N).edgeWeightSum} := by
        ext B
        simp only [tailEvent_def, Set.mem_ofPred_eq, WeightedUniformHypergraph.bernoulliDev_def]
        constructor <;> intro h <;> linarith
      have hu_le : (uniformSubsetMeasure (Fin N) m).real (tailEvent H p δ (-1) N) ≤
          (uniformSubsetMeasure (Fin N) (m0Seq p (-1) N)).real (tailEvent H p δ (-1) N) := by
        rw [hev]
        exact uniformSubsetMeasure_inducedCount_le_antitone (H N) hm1 (by simpa using hmN) _
      rw [termMass_def]
      exact (mul_le_of_le_one_left measureReal_nonneg hb1).trans (hu_le.trans hr1)
    · by_cases hm3 : m ≤ mCircSeq H p δ (-1) N
      · let _ := isProbabilityMeasure_uniformSubsetMeasure (V := Fin N)
          (by simpa only [Fintype.card_fin] using hmN)
        have hu1 : (uniformSubsetMeasure (Fin N) m).real (tailEvent H p δ (-1) N) ≤ 1 :=
          (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        have hmc_le : (mCircSeq H p δ (-1) N : ℝ) ≤ (p N : ℝ) * N := by
          simp only [mCircSeq, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
          exact (Nat.floor_le (by positivity)).trans hle2
        rw [termMass_def]
        exact (mul_le_of_le_one_right measureReal_nonneg hu1).trans
          ((binomial_real_singleton_mono_left hm3 hmc_le).trans hr3)
      · have hmem : m ∈ Finset.Icc (mLo N) (mHi N) := by
          rw [Finset.mem_Icc]; dsimp only [mLo, mHi]
          rw [min_eq_right hord2, max_eq_left hord2]; omega
        exact (hmMax_ge N m hmem).trans hr2

private lemma bernoulliDev_signed_tail_tendsto_log_div {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {C : ℝ} (hC : 0 < C) (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (p : ℕ → unitInterval) (hp_pos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ))
    (hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c)
    (δ : ℕ → ℝ) (hδ_pos : ∀ᶠ N : ℕ in atTop, 0 < δ N)
    (hδ_lb : (fun N : ℕ ↦ Real.sqrt (Real.log N / ((p N : ℝ) * N))) =o[atTop] δ)
    (hδ_ub : δ =o[atTop] fun N ↦ (p N : ℝ) ^ (((k : ℝ) - r) / (2 * ((r : ℝ) - 1))))
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (∀ᶠ N : ℕ in atTop, 0 < (setBer((Set.univ : Set (Fin N)), p N)).real (tailEvent H p δ s N)) ∧
      Tendsto (fun N : ℕ ↦
        Real.log ((setBer((Set.univ : Set (Fin N)), p N)).real (tailEvent H p δ s N)) /
          (-rateB k H p δ N)) atTop (𝓝 1) := by
  have hb := hypergraph_param_bounds hr hrk hC H hmax hvar p hp_pos hp_ub δ hδ_pos
  have hrp_all : ∀ᶠ N : ℕ in atTop, 0 < rateB k H p δ N :=
    hb.2.mono fun _ hpar ↦ hpar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlog_o := log_isLittleO_rateB hr hrk hC H hmax hvar p hp_pos hp_ub δ hδ_pos hδ_lb
  have hrate_top := rateB_tendsto_atTop hr hrk hC H hmax hvar p hp_pos hp_ub δ hδ_pos hδ_lb
  have hP_eq : ∀ N : ℕ, (setBer((Set.univ : Set (Fin N)), p N)).real (tailEvent H p δ s N) =
      ∑ m ∈ Finset.range (N + 1), termMass H p δ s N m := fun N ↦ by
    simpa only [Fintype.card_fin, ← termMass_def] using
      setBernoulli_univ_real_eq_sum_binomial_mul_uniformSubsetMeasure (p N) (tailEvent H p δ s N)
  have hbounds : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ N : ℕ in atTop,
      Real.exp (-(1 + ε) * rateB k H p δ N) ≤
        (setBer((Set.univ : Set (Fin N)), p N)).real (tailEvent H p δ s N) ∧
      (setBer((Set.univ : Set (Fin N)), p N)).real (tailEvent H p δ s N) ≤
        Real.exp (-(1 - ε) * rateB k H p δ N) := by
    intro ε hε
    have hlo := mStar_lower_bound hr hrk hC H hmax hvar p hp_pos hp_ub δ hδ_pos hδ_lb hδ_ub hs hε
    have hhi := regimes_termMass_upper_bound hr hrk hC H hmax hvar p hp_pos hp_ub δ hδ_pos hδ_lb
      hδ_ub hs (half_pos hε)
    filter_upwards [hlo, hhi, hrp_all, eventually_ge_atTop 2,
      Asymptotics.isLittleO_iff.mp hlog_o (by positivity : 0 < ε / 4),
      tendsto_atTop.mp hrate_top (Real.log 2 / (ε / 4))] with
      N ⟨hmS_le, hS_lo⟩ hreg hrp hN2 hlogN hlog2
    rw [hP_eq N]
    refine ⟨hS_lo.trans (Finset.single_le_sum
      (fun m _ ↦ by rw [termMass_def]; exact mul_nonneg measureReal_nonneg measureReal_nonneg)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hmS_le))), ?_⟩
    have hsum_le : ∑ m ∈ Finset.range (N + 1), termMass H p δ s N m ≤
        ((N + 1 : ℕ) : ℝ) * Real.exp (-(1 - ε / 2) * rateB k H p δ N) :=
      (Finset.sum_le_sum fun m hm ↦ hreg m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have hN_pos : (0 : ℝ) < N := by positivity
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hN2' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have hlog_add : Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log 2 + Real.log (N : ℝ) := by
      rw [← Real.log_mul (by norm_num) hN_pos.ne']
      exact Real.log_le_log hN1_pos (by push_cast; linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))),
      Real.norm_eq_abs, abs_of_pos hrp] at hlogN
    have hlog2' : Real.log 2 ≤ (ε / 4) * rateB k H p δ N :=
      (div_le_iff₀' (by positivity : 0 < ε / 4)).mp hlog2
    have hlogN1 : Real.log ((N + 1 : ℕ) : ℝ) ≤ (ε / 2) * rateB k H p δ N := by linarith
    calc ∑ m ∈ Finset.range (N + 1), termMass H p δ s N m
        ≤ Real.exp (Real.log ((N + 1 : ℕ) : ℝ)) * Real.exp (-(1 - ε / 2) * rateB k H p δ N) := by
          rwa [Real.exp_log hN1_pos]
      _ = Real.exp (Real.log ((N + 1 : ℕ) : ℝ) + -(1 - ε / 2) * rateB k H p δ N) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(1 - ε) * rateB k H p δ N) := Real.exp_le_exp.mpr (by linarith)
  refine ⟨(hbounds one_pos).mono fun _ h ↦ lt_of_lt_of_le (Real.exp_pos _) h.1, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((hbounds (half_pos hε)).and hrp_all)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨⟨hlo, hhi⟩, hrp⟩ := hN₀ N hN
  set P := (setBer((Set.univ : Set (Fin N)), p N)).real (tailEvent H p δ s N)
  have hP0 : 0 < P := lt_of_lt_of_le (Real.exp_pos _) hlo
  have hlog_lo : -(1 + ε / 2) * rateB k H p δ N ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr hlo
  have hlog_hi : Real.log P ≤ -(1 - ε / 2) * rateB k H p δ N := (Real.log_le_iff_le_exp hP0).mpr hhi
  have hdiv_lo : 1 - ε / 2 ≤ Real.log P / (-rateB k H p δ N) := by
    rw [le_div_iff_of_neg (neg_lt_zero.mpr hrp)]; linarith
  have hdiv_hi : Real.log P / (-rateB k H p δ N) ≤ 1 + ε / 2 := by
    rw [div_le_iff_of_neg (neg_lt_zero.mpr hrp)]; linarith
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

end RegimeBounds

/-! ### 4. Theorem 1.1 (`thm:pworld`) and Joint Non-Vacuity Witness -/

section ThmPWorld

private lemma exp_form_of_tendsto_log_div_bd {P rate : ℕ → ℝ}
    (htend : Tendsto (fun N ↦ Real.log (P N) / (-rate N)) atTop (𝓝 1))
    (hrate : ∀ᶠ N in atTop, 0 < rate N) (hP : ∀ᶠ N in atTop, 0 < P N) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N in atTop, P N = Real.exp (-(1 + o N) * rate N) := by
  refine ⟨fun N ↦ Real.log (P N) / (-rate N) - 1,
    by simpa only [sub_self] using htend.sub_const 1, ?_⟩
  filter_upwards [hrate, hP] with N hrp hPp
  have hne : (-rate N) ≠ 0 := neg_ne_zero.mpr hrp.ne'
  rw [show -(1 + (Real.log (P N) / (-rate N) - 1)) * rate N = Real.log (P N) by
    field_simp [hne]; ring, Real.exp_log hPp]

/-- **Log-rate asymptotic for upper tail of `D^{H_N}(B_p)` (`thm:pworld`)**. -/
theorem bernoulliDev_tail_upper_tendsto_log_div {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {C : ℝ} (hC : 0 < C) (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (p : ℕ → unitInterval) (hp_pos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ))
    (hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c)
    (δ : ℕ → ℝ) (hδ_pos : ∀ᶠ N : ℕ in atTop, 0 < δ N)
    (hδ_lb : (fun N : ℕ ↦ Real.sqrt (Real.log N / ((p N : ℝ) * N))) =o[atTop] δ)
    (hδ_ub : δ =o[atTop] fun N ↦ (p N : ℝ) ^ (((k : ℝ) - r) / (2 * ((r : ℝ) - 1)))) :
    Tendsto (fun N : ℕ ↦
      Real.log ((setBer((Set.univ : Set (Fin N)), p N)).real
        {B : Set (Fin N) | δ N * (p N : ℝ) ^ k * (H N).edgeWeightSum ≤
          (H N).bernoulliDev (p N) B}) /
        (-((δ N) ^ 2 * (p N : ℝ) * (H N).edgeWeightSum ^ 2 /
          (2 * (1 - (p N : ℝ)) * ((H N).avgDegree ^ 2 + (H N).degreeVariance) * N))))
      atTop (𝓝 1) := by
  have h := (bernoulliDev_signed_tail_tendsto_log_div hr hrk hC H hmax hvar p hp_pos hp_ub δ
    hδ_pos hδ_lb hδ_ub (Or.inl rfl)).2
  exact h.congr fun N ↦ by simp only [tailEvent_def, rateB_def, one_mul]

/-- **Log-rate asymptotic for lower tail of `D^{H_N}(B_p)` (`thm:pworld`)**. -/
theorem bernoulliDev_tail_lower_tendsto_log_div {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {C : ℝ} (hC : 0 < C) (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (p : ℕ → unitInterval) (hp_pos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ))
    (hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c)
    (δ : ℕ → ℝ) (hδ_pos : ∀ᶠ N : ℕ in atTop, 0 < δ N)
    (hδ_lb : (fun N : ℕ ↦ Real.sqrt (Real.log N / ((p N : ℝ) * N))) =o[atTop] δ)
    (hδ_ub : δ =o[atTop] fun N ↦ (p N : ℝ) ^ (((k : ℝ) - r) / (2 * ((r : ℝ) - 1)))) :
    Tendsto (fun N : ℕ ↦
      Real.log ((setBer((Set.univ : Set (Fin N)), p N)).real
        {B : Set (Fin N) | (H N).bernoulliDev (p N) B ≤
          -(δ N * (p N : ℝ) ^ k * (H N).edgeWeightSum)}) /
        (-((δ N) ^ 2 * (p N : ℝ) * (H N).edgeWeightSum ^ 2 /
          (2 * (1 - (p N : ℝ)) * ((H N).avgDegree ^ 2 + (H N).degreeVariance) * N))))
      atTop (𝓝 1) := by
  have h := (bernoulliDev_signed_tail_tendsto_log_div hr hrk hC H hmax hvar p hp_pos hp_ub δ
    hδ_pos hδ_lb hδ_ub (Or.inr rfl)).2
  refine h.congr fun N ↦ ?_
  have hev : tailEvent H p δ (-1) N = {B : Set (Fin N) | (H N).bernoulliDev (p N) B ≤
      -(δ N * (p N : ℝ) ^ k * (H N).edgeWeightSum)} := by
    ext B; simp only [tailEvent_def, Set.mem_ofPred_eq]; constructor <;> intro h' <;> linarith
  rw [hev, rateB_def]

/-- **Upper tail moderate deviations for `D^{H_N}(B_p)` (`thm:pworld`)**. -/
theorem bernoulliDev_tail_upper {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) {C : ℝ} (hC : 0 < C)
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (p : ℕ → unitInterval)
    (hp_pos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ))
    (hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c)
    (δ : ℕ → ℝ) (hδ_pos : ∀ᶠ N : ℕ in atTop, 0 < δ N)
    (hδ_lb : (fun N : ℕ ↦ Real.sqrt (Real.log N / ((p N : ℝ) * N))) =o[atTop] δ)
    (hδ_ub : δ =o[atTop] fun N ↦ (p N : ℝ) ^ (((k : ℝ) - r) / (2 * ((r : ℝ) - 1)))) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (setBer((Set.univ : Set (Fin N)), p N)).real
          {B : Set (Fin N) | δ N * (p N : ℝ) ^ k * (H N).edgeWeightSum ≤
            (H N).bernoulliDev (p N) B} =
          Real.exp (-(1 + o N) * (δ N) ^ 2 * (p N : ℝ) * (H N).edgeWeightSum ^ 2 /
            (2 * (1 - (p N : ℝ)) * ((H N).avgDegree ^ 2 + (H N).degreeVariance) * N)) := by
  have hb := hypergraph_param_bounds hr hrk hC H hmax hvar p hp_pos hp_ub δ hδ_pos
  have hs := bernoulliDev_signed_tail_tendsto_log_div hr hrk hC H hmax hvar p hp_pos hp_ub δ
    hδ_pos hδ_lb hδ_ub (Or.inl rfl)
  obtain ⟨o, ho, heq⟩ := exp_form_of_tendsto_log_div_bd hs.2
    (hb.2.mono fun _ hpar ↦ hpar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hs.1
  refine ⟨o, ho, heq.mono fun N hN ↦ ?_⟩
  simpa only [tailEvent_def, one_mul] using hN.trans (by rw [rateB_def]; congr 1; ring)

/-- **Lower tail moderate deviations for `D^{H_N}(B_p)` (`thm:pworld`)**. -/
theorem bernoulliDev_tail_lower {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) {C : ℝ} (hC : 0 < C)
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (p : ℕ → unitInterval)
    (hp_pos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ))
    (hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c)
    (δ : ℕ → ℝ) (hδ_pos : ∀ᶠ N : ℕ in atTop, 0 < δ N)
    (hδ_lb : (fun N : ℕ ↦ Real.sqrt (Real.log N / ((p N : ℝ) * N))) =o[atTop] δ)
    (hδ_ub : δ =o[atTop] fun N ↦ (p N : ℝ) ^ (((k : ℝ) - r) / (2 * ((r : ℝ) - 1)))) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (setBer((Set.univ : Set (Fin N)), p N)).real
          {B : Set (Fin N) | (H N).bernoulliDev (p N) B ≤
            -(δ N * (p N : ℝ) ^ k * (H N).edgeWeightSum)} =
          Real.exp (-(1 + o N) * (δ N) ^ 2 * (p N : ℝ) * (H N).edgeWeightSum ^ 2 /
            (2 * (1 - (p N : ℝ)) * ((H N).avgDegree ^ 2 + (H N).degreeVariance) * N)) := by
  have hb := hypergraph_param_bounds hr hrk hC H hmax hvar p hp_pos hp_ub δ hδ_pos
  have hs := bernoulliDev_signed_tail_tendsto_log_div hr hrk hC H hmax hvar p hp_pos hp_ub δ
    hδ_pos hδ_lb hδ_ub (Or.inr rfl)
  obtain ⟨o, ho, heq⟩ := exp_form_of_tendsto_log_div_bd hs.2
    (hb.2.mono fun _ hpar ↦ hpar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hs.1
  refine ⟨o, ho, heq.mono fun N hN ↦ ?_⟩
  have hev : tailEvent H p δ (-1) N = {B : Set (Fin N) | (H N).bernoulliDev (p N) B ≤
      -(δ N * (p N : ℝ) ^ k * (H N).edgeWeightSum)} := by
    ext B; simp only [tailEvent_def, Set.mem_ofPred_eq]; constructor <;> intro h' <;> linarith
  rw [← hev]; exact hN.trans (by rw [rateB_def]; congr 1; ring)

/-- **Theorem 1.1 (`\label{thm:pworld}`, `irreg.tex:439–449`)**: moderate deviations for
`D^{H_N}(B_p)` (both upper and lower tails). -/
theorem bernoulliDev_tail {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) {C : ℝ} (hC : 0 < C)
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (p : ℕ → unitInterval)
    (hp_pos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ))
    (hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c)
    (δ : ℕ → ℝ) (hδ_pos : ∀ᶠ N : ℕ in atTop, 0 < δ N)
    (hδ_lb : (fun N : ℕ ↦ Real.sqrt (Real.log N / ((p N : ℝ) * N))) =o[atTop] δ)
    (hδ_ub : δ =o[atTop] fun N ↦ (p N : ℝ) ^ (((k : ℝ) - r) / (2 * ((r : ℝ) - 1)))) :
    (∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (setBer((Set.univ : Set (Fin N)), p N)).real
          {B : Set (Fin N) | δ N * (p N : ℝ) ^ k * (H N).edgeWeightSum ≤
            (H N).bernoulliDev (p N) B} =
          Real.exp (-(1 + o N) * (δ N) ^ 2 * (p N : ℝ) * (H N).edgeWeightSum ^ 2 /
            (2 * (1 - (p N : ℝ)) * ((H N).avgDegree ^ 2 + (H N).degreeVariance) * N))) ∧
    (∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (setBer((Set.univ : Set (Fin N)), p N)).real
          {B : Set (Fin N) | (H N).bernoulliDev (p N) B ≤
            -(δ N * (p N : ℝ) ^ k * (H N).edgeWeightSum)} =
          Real.exp (-(1 + o N) * (δ N) ^ 2 * (p N : ℝ) * (H N).edgeWeightSum ^ 2 /
            (2 * (1 - (p N : ℝ)) * ((H N).avgDegree ^ 2 + (H N).degreeVariance) * N))) :=
  ⟨bernoulliDev_tail_upper hr hrk hC H hmax hvar p hp_pos hp_ub δ hδ_pos hδ_lb hδ_ub,
   bernoulliDev_tail_lower hr hrk hC H hmax hvar p hp_pos hp_ub δ hδ_pos hδ_lb hδ_ub⟩

end ThmPWorld

section Witness

/-- **Joint non-vacuity witness**: the irregular $3$-uniform arithmetic-progression hypergraph
sequence `apHypergraph 3` on `Fin N` with `p N = 1 / 3`, `δ N = N ^ (-1 / 4 : ℝ)`, `k = 3`,
`r = 2`, and `C = 96` simultaneously satisfies all hypotheses and conclusions of
`bernoulliDev_tail`. -/
theorem bernoulliDev_tail_nonvacuous_witness :
    ∃ (H : ∀ N : ℕ, WeightedUniformHypergraph 3 (Fin N)) (p : ℕ → unitInterval) (δ : ℕ → ℝ),
      (∀ᶠ N : ℕ in atTop, (H N).maxSetDegree 2 ≤ (96 : ℝ)) ∧
      (∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * 2 - 2) / (96 : ℝ) ≤ (H N).degreeVariance) ∧
      (∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ)) ∧
      (∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c) ∧
      (∀ᶠ N : ℕ in atTop, 0 < δ N) ∧
      ((fun N : ℕ ↦ Real.sqrt (Real.log N / ((p N : ℝ) * N))) =o[atTop] δ) ∧
      (δ =o[atTop] fun N ↦ (p N : ℝ) ^ (((3 : ℝ) - 2) / (2 * ((2 : ℝ) - 1)))) ∧
      (∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
        ∀ᶠ N : ℕ in atTop,
          (setBer((Set.univ : Set (Fin N)), p N)).real
            {B : Set (Fin N) | δ N * (p N : ℝ) ^ 3 * (H N).edgeWeightSum ≤
              (H N).bernoulliDev (p N) B} =
            Real.exp (-(1 + o N) * (δ N) ^ 2 * (p N : ℝ) * (H N).edgeWeightSum ^ 2 /
              (2 * (1 - (p N : ℝ)) * ((H N).avgDegree ^ 2 + (H N).degreeVariance) * N))) ∧
      (∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
        ∀ᶠ N : ℕ in atTop,
          (setBer((Set.univ : Set (Fin N)), p N)).real
            {B : Set (Fin N) | (H N).bernoulliDev (p N) B ≤
              -(δ N * (p N : ℝ) ^ 3 * (H N).edgeWeightSum)} =
            Real.exp (-(1 + o N) * (δ N) ^ 2 * (p N : ℝ) * (H N).edgeWeightSum ^ 2 /
              (2 * (1 - (p N : ℝ)) * ((H N).avgDegree ^ 2 + (H N).degreeVariance) * N))) := by
  let H := apHypergraph 3
  let p : ℕ → unitInterval := fun _ ↦ ⟨1 / 3, by norm_num, by norm_num⟩
  let δ : ℕ → ℝ := fun N ↦ (N : ℝ) ^ (-1 / 4 : ℝ)
  have hq : ∀ c : ℝ, ∀ᶠ N : ℕ in atTop, c ≤ (N : ℝ) ^ (1 / 4 : ℝ) := fun c ↦ by
    simpa only [Function.comp_apply] using
      tendsto_atTop.mp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop) c
  have hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree 2 ≤ (96 : ℝ) :=
    Eventually.of_forall fun N ↦
      (apHypergraph_maxSetDegree_two_le (by norm_num : 2 ≤ 3) N).trans (by norm_num)
  have hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * 2 - 2) / (96 : ℝ) ≤ (H N).degreeVariance := by
    filter_upwards [(degreeVariance_apHypergraph_div_tendsto (by norm_num : 3 ≤ 3)).eventually
      (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)), eventually_ge_atTop 1] with N hdiv hN1
    rw [thetaAP_three] at hdiv
    have hden_pos : 0 < (1 / 48 : ℝ) * (N : ℝ) ^ 2 := by positivity
    have h1 := (le_div_iff₀ hden_pos).mp hdiv
    simpa only [show 2 * 2 - 2 = 2 by norm_num] using (by linarith : (N : ℝ) ^ 2 / 96 ≤ _)
  have hp_pos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ) := Eventually.of_forall fun _ ↦ by norm_num
  have hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c :=
    ⟨1 / 3, by norm_num, Eventually.of_forall fun _ ↦ le_rfl⟩
  have hδ_pos : ∀ᶠ N : ℕ in atTop, 0 < δ N :=
    (eventually_ge_atTop 1).mono fun N _ ↦ Real.rpow_pos_of_pos (by positivity) _
  have hδ_lb : (fun N : ℕ ↦ Real.sqrt (Real.log N / ((p N : ℝ) * N))) =o[atTop] δ := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [eventually_ge_atTop 1, hq (12 / ε ^ 2)] with N hN1 hN14
    have hN_pos : (0 : ℝ) < N := by positivity
    have hlog_le : Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : Real.log ((N : ℝ) ^ (1 / 4 : ℝ)) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos _)).trans (by linarith)
      rw [Real.log_rpow hN_pos] at h1; linarith
    have hδ0 : 0 < δ N := Real.rpow_pos_of_pos hN_pos _
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs, abs_of_pos hδ0]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hpN : (p N : ℝ) * N = N / 3 := by dsimp only [p]; ring
    have hmul : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-1 / 2 : ℝ) = (N : ℝ) ^ (-1 / 4 : ℝ) := by
      rw [← Real.rpow_add hN_pos]; norm_num
    have hdiv_eq : (N : ℝ) ^ (1 / 4 : ℝ) / N = (N : ℝ) ^ (-3 / 4 : ℝ) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_sub hN_pos]; norm_num
    have hpow2 : (δ N) ^ 2 = (N : ℝ) ^ (-1 / 2 : ℝ) := by
      dsimp only [δ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
    have h34 : (N : ℝ) ^ (-3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_add hN_pos]; norm_num
    calc Real.log N / ((p N : ℝ) * N) = 3 * (Real.log N / N) := by rw [hpN]; ring
      _ ≤ 3 * (4 * (N : ℝ) ^ (1 / 4 : ℝ) / N) := by gcongr
      _ = 12 * (N : ℝ) ^ (-3 / 4 : ℝ) := by rw [mul_div_assoc, hdiv_eq]; ring
      _ = ε ^ 2 * (12 / ε ^ 2) * (N : ℝ) ^ (-3 / 4 : ℝ) := by field_simp [hε.ne']
      _ ≤ ε ^ 2 * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-3 / 4 : ℝ) := by gcongr
      _ = (ε * δ N) ^ 2 := by
          rw [mul_pow, hpow2, ← h34]; ring
  have hδ_ub : δ =o[atTop] fun N ↦ (p N : ℝ) ^ (((3 : ℝ) - 2) / (2 * ((2 : ℝ) - 1))) := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    let c₀ : ℝ := (1 / 3 : ℝ) ^ (1 / 2 : ℝ)
    have hc₀ : 0 < c₀ := Real.rpow_pos_of_pos (by norm_num) _
    filter_upwards [eventually_ge_atTop 1, hq (1 / (ε * c₀))] with N hN1 hN14
    have hN_pos : (0 : ℝ) < N := by positivity
    have hδ0 : 0 < δ N := Real.rpow_pos_of_pos hN_pos _
    have hexp : ((3 : ℝ) - 2) / (2 * ((2 : ℝ) - 1)) = 1 / 2 := by norm_num
    rw [hexp, Real.norm_eq_abs, abs_of_pos hδ0, Real.norm_eq_abs,
      abs_of_pos (by dsimp only [p]; exact hc₀)]
    have hmul : δ N * (N : ℝ) ^ (1 / 4 : ℝ) = 1 := by
      dsimp only [δ]; rw [← Real.rpow_add hN_pos]; norm_num
    have h1 : 1 ≤ (ε * c₀) * (N : ℝ) ^ (1 / 4 : ℝ) := (div_le_iff₀' (by positivity)).mp hN14
    have h2 := mul_le_mul_of_nonneg_left h1 hδ0.le
    rw [mul_one, show δ N * (ε * c₀ * (N : ℝ) ^ (1 / 4 : ℝ)) =
      ε * c₀ * (δ N * (N : ℝ) ^ (1 / 4 : ℝ)) by ring, hmul, mul_one] at h2
    exact h2
  obtain ⟨ht_u, ht_l⟩ := bernoulliDev_tail (k := 3) (r := 2) le_rfl (by norm_num) (C := 96)
    (by norm_num) H hmax hvar p hp_pos hp_ub δ hδ_pos hδ_lb hδ_ub
  exact ⟨H, p, δ, hmax, hvar, hp_pos, hp_ub, hδ_pos, hδ_lb, hδ_ub, ht_u, ht_l⟩

end Witness

end Papers.arxiv_2012_09280
