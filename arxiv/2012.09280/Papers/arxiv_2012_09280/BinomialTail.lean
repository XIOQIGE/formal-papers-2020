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

public import PaperLib.Probability.CentralLimitTheorem.MgfConvergence
public import PaperLib.Probability.Concentration.Bennett
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2012_09280.ExposureDefs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.PoissonBinomial.Basic

/-!
# Binomial Tail Asymptotics, KL Bounds, Mean Expansions, and CLT

Binomial tail estimates, falling-factorial expectation expansions, standardized Binomial CLT, and
uniform subset-count monotonicity for Section 8 (`\label{sec:pworld}`) of Griffiths–Koch–Secco
(`arXiv:2012.09280`):

1. **PMF monotonicity & KL method-of-types bounds**: `binomial_real_singleton_antitone_right`,
   `binomial_real_singleton_mono_left`, `klBin`, `exp_kl_div_le_binomial_real_singleton`, and
   `binomial_real_singleton_le_exp_kl`.
2. **Quadratic `bennettRate` Taylor bounds**: `klBin_eq_bennettRate`,
   `bennettRate_two_sided_quadratic`, `exp_quad_div_le_binomial_real_singleton`, and
   `binomial_real_singleton_le_exp_quad`.
3. **Asymptotic binomial PMF (`eq:ourbin`)**: `binomial_singleton_asymp`.
4. **Expectation asymptotics (`eq:mdev`)**: `descFactorial_div_descFactorial_sub_pow_le`,
   `uniformMean_sub_pow_edgeWeightSum_le`, and `uniformMean_mEta_asymp`.
5. **Binomial CLT**: `tendstoInDistribution_binomial_std` via `poissonBinomialMeasure_const` and
   `tendstoInDistribution_poissonBinomialMeasure_of_tendsto_variance`.
6. **Uniform `m`-subset monotonicity**: `WeightedUniformHypergraph.inducedCount_mono`,
   `uniformSubsetMeasure_inducedCount_ge_mono`, and
   `uniformSubsetMeasure_inducedCount_le_antitone`.

## Main declarations

- `Papers.«arxiv-2012.09280».binomial_real_singleton_antitone_right`
- `Papers.«arxiv-2012.09280».binomial_real_singleton_mono_left`
- `Papers.«arxiv-2012.09280».klBin`
- `Papers.«arxiv-2012.09280».exp_kl_div_le_binomial_real_singleton`
- `Papers.«arxiv-2012.09280».binomial_real_singleton_le_exp_kl`
- `Papers.«arxiv-2012.09280».klBin_eq_bennettRate`
- `Papers.«arxiv-2012.09280».bennettRate_two_sided_quadratic`
- `Papers.«arxiv-2012.09280».exp_quad_div_le_binomial_real_singleton`
- `Papers.«arxiv-2012.09280».binomial_real_singleton_le_exp_quad`
- `Papers.«arxiv-2012.09280».binomial_singleton_asymp`
- `Papers.«arxiv-2012.09280».descFactorial_div_descFactorial_sub_pow_le`
- `Papers.«arxiv-2012.09280».uniformMean_sub_pow_edgeWeightSum_le`
- `Papers.«arxiv-2012.09280».uniformMean_mEta_asymp`
- `Papers.«arxiv-2012.09280».tendstoInDistribution_binomial_std`
- `Papers.«arxiv-2012.09280».WeightedUniformHypergraph.inducedCount_mono`
- `Papers.«arxiv-2012.09280».uniformSubsetMeasure_inducedCount_ge_mono`
- `Papers.«arxiv-2012.09280».uniformSubsetMeasure_inducedCount_le_antitone`

## Source correspondence

`irreg.tex`:
- Sec. 1 (`\label{thm:pworldclt}` ingredient): `tendstoInDistribution_binomial_std`.
- Sec. 8 (`\label{sec:pworld}`, `\label{eq:ourbin}`): `binomial_singleton_asymp` and its
  non-asymptotic KL/Bennett precursors.
- Sec. 8 (`\label{eq:mdev}`): `descFactorial_div_descFactorial_sub_pow_le`,
  `uniformMean_sub_pow_edgeWeightSum_le`, `uniformMean_mEta_asymp`.
- Sec. 8 (Regime (i) & Regime (iii) monotonicity): `binomial_real_singleton_antitone_right`,
  `binomial_real_singleton_mono_left`, `uniformSubsetMeasure_inducedCount_ge_mono`,
  `uniformSubsetMeasure_inducedCount_le_antitone`.

## Formalization notes

None for this module.
-/

public section

namespace Papers.arxiv_2012_09280

open Filter MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal Finset NNReal Topology

/-! ### 1. Binomial PMF Monotonicity and Method-of-Types KL Bounds -/

section BinomialKL

private lemma binomial_real_singleton_succ_le {N k : ℕ} {p : unitInterval}
    (hp : (p : ℝ) * N ≤ k) :
    (ProbabilityTheory.binomial N p).real {k + 1} ≤
      (ProbabilityTheory.binomial N p).real {k} := by
  rcases le_or_gt N k with hNk | hkN
  · rw [ProbabilityTheory.binomial_real_singleton, Nat.choose_eq_zero_of_lt (by omega)]
    simp [measureReal_nonneg]
  · have hp1 : (p : ℝ) < 1 := by
      by_contra h
      have hp_eq : (p : ℝ) = 1 := le_antisymm p.2.2 (not_lt.mp h)
      rw [hp_eq, one_mul] at hp
      have : N ≤ k := by exact_mod_cast hp
      omega
    have hpos : 0 < ((k : ℝ) + 1) * (1 - (p : ℝ)) := mul_pos (by positivity) (sub_pos.mpr hp1)
    have hrec := ProbabilityTheory.binomial_real_singleton_succ_mul hkN p
    have hcmp : ((N : ℝ) - k) * (p : ℝ) ≤ ((k : ℝ) + 1) * (1 - (p : ℝ)) := by
      linarith [p.2.2]
    refine le_of_mul_le_mul_left ?_ hpos
    rw [hrec]
    exact mul_le_mul_of_nonneg_right hcmp measureReal_nonneg

private lemma binomial_real_singleton_le_succ {N k : ℕ} {p : unitInterval}
    (hp : (k : ℝ) + 1 ≤ (p : ℝ) * N) :
    (ProbabilityTheory.binomial N p).real {k} ≤
      (ProbabilityTheory.binomial N p).real {k + 1} := by
  have hkN : k < N := by
    have hle : (k : ℝ) + 1 ≤ N := hp.trans (mul_le_of_le_one_left (Nat.cast_nonneg N) p.2.2)
    exact_mod_cast (by linarith : (k : ℝ) < N)
  have hp0 : 0 < (p : ℝ) := by
    rcases eq_or_lt_of_le p.2.1 with h0 | hpos
    · rw [← h0, zero_mul] at hp; linarith
    · exact hpos
  have hpos : 0 < ((N : ℝ) - k) * (p : ℝ) :=
    mul_pos (sub_pos.mpr (by exact_mod_cast hkN)) hp0
  have hrec := ProbabilityTheory.binomial_real_singleton_succ_mul hkN p
  have hcmp : ((k : ℝ) + 1) * (1 - (p : ℝ)) ≤ ((N : ℝ) - k) * (p : ℝ) := by
    linarith [p.2.1]
  refine le_of_mul_le_mul_left ?_ hpos
  rw [← hrec]
  exact mul_le_mul_of_nonneg_right hcmp measureReal_nonneg

/-- Right-tail antitonicity of the binomial PMF: for `(p : ℝ) * N ≤ m₁ ≤ m₂`,
`(binomial N p).real {m₂} ≤ (binomial N p).real {m₁}`. -/
theorem binomial_real_singleton_antitone_right {N m₁ m₂ : ℕ} {p : unitInterval}
    (hp : (p : ℝ) * N ≤ m₁) (hm : m₁ ≤ m₂) :
    (ProbabilityTheory.binomial N p).real {m₂} ≤
      (ProbabilityTheory.binomial N p).real {m₁} := by
  induction hm with
  | refl => exact le_rfl
  | @step m hm1 ih =>
    exact (binomial_real_singleton_succ_le (hp.trans (by exact_mod_cast hm1))).trans ih

/-- Left-tail monotonicity of the binomial PMF: for `m₂ ≤ m₁ ≤ (p : ℝ) * N`,
`(binomial N p).real {m₂} ≤ (binomial N p).real {m₁}`. -/
theorem binomial_real_singleton_mono_left {N m₁ m₂ : ℕ} {p : unitInterval}
    (hm : m₂ ≤ m₁) (hp : (m₁ : ℝ) ≤ (p : ℝ) * N) :
    (ProbabilityTheory.binomial N p).real {m₂} ≤
      (ProbabilityTheory.binomial N p).real {m₁} := by
  induction hm with
  | refl => exact le_rfl
  | @step m hm1 ih =>
    have hp' : (m : ℝ) + 1 ≤ (p : ℝ) * N := by simpa [Nat.cast_succ] using hp
    exact (ih (by linarith)).trans (binomial_real_singleton_le_succ hp')

/-- Binary Kullback–Leibler divergence
`klBin t p = t * log (t / p) + (1 - t) * log ((1 - t) / (1 - p))`, extending to `t ∈ {0, 1}`
with Lean's `0 * Real.log 0 = 0` convention. -/
noncomputable def klBin (t p : ℝ) : ℝ :=
  t * Real.log (t / p) + (1 - t) * Real.log ((1 - t) / (1 - p))

/-- Definitional unfolding of `klBin`. -/
theorem klBin_def (t p : ℝ) :
    klBin t p = t * Real.log (t / p) + (1 - t) * Real.log ((1 - t) / (1 - p)) := by
  dsimp only [klBin]

private lemma binomial_real_singleton_eq_mul_exp_kl {N m : ℕ} {p : unitInterval}
    (hN : 1 ≤ N) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hm0 : 0 < m) (hmN : m < N)
    (q : unitInterval) (hq : (q : ℝ) = (m : ℝ) / N) :
    (ProbabilityTheory.binomial N p).real {m} =
      (ProbabilityTheory.binomial N q).real {m} * Real.exp (-(N : ℝ) * klBin ((m : ℝ) / N) p) := by
  set t₀ : ℝ := (m : ℝ) / N
  have hN_pos : (0 : ℝ) < N := by positivity
  have ht0_pos : 0 < t₀ := div_pos (by positivity) hN_pos
  have ht0_lt1 : t₀ < 1 := (div_lt_one hN_pos).mpr (by exact_mod_cast hmN)
  have h1t_pos : 0 < 1 - t₀ := sub_pos.mpr ht0_lt1
  have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hNt : (N : ℝ) * t₀ = m := mul_div_cancel₀ (m : ℝ) hN_pos.ne'
  have hN1t : (N : ℝ) * (1 - t₀) = ((N - m : ℕ) : ℝ) := by
    rw [Nat.cast_sub hmN.le]; linarith [hNt]
  have hexp_eq : Real.exp (-(N : ℝ) * klBin t₀ p) =
      ((p : ℝ) / t₀) ^ m * ((1 - (p : ℝ)) / (1 - t₀)) ^ (N - m) := by
    have hlog1 : -Real.log (t₀ / (p : ℝ)) = Real.log ((p : ℝ) / t₀) := by
      rw [← Real.log_inv, inv_div]
    have hlog2 : -Real.log ((1 - t₀) / (1 - (p : ℝ))) =
        Real.log ((1 - (p : ℝ)) / (1 - t₀)) := by
      rw [← Real.log_inv, inv_div]
    rw [klBin_def, show -(N : ℝ) * (t₀ * Real.log (t₀ / (p : ℝ)) +
        (1 - t₀) * Real.log ((1 - t₀) / (1 - (p : ℝ)))) =
        (m : ℝ) * Real.log ((p : ℝ) / t₀) +
          ((N - m : ℕ) : ℝ) * Real.log ((1 - (p : ℝ)) / (1 - t₀)) by
      calc -(N : ℝ) * (t₀ * Real.log (t₀ / (p : ℝ)) +
            (1 - t₀) * Real.log ((1 - t₀) / (1 - (p : ℝ))))
          = ((N : ℝ) * t₀) * (-Real.log (t₀ / (p : ℝ))) +
              ((N : ℝ) * (1 - t₀)) * (-Real.log ((1 - t₀) / (1 - (p : ℝ)))) := by ring
        _ = (m : ℝ) * Real.log ((p : ℝ) / t₀) +
              ((N - m : ℕ) : ℝ) * Real.log ((1 - (p : ℝ)) / (1 - t₀)) := by
          rw [hNt, hN1t, hlog1, hlog2]]
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (div_pos hp0 ht0_pos), Real.exp_log (div_pos h1p_pos h1t_pos)]
  rw [hexp_eq, ProbabilityTheory.binomial_real_singleton,
    ProbabilityTheory.binomial_real_singleton]
  have hq_val : (q : ℝ) = t₀ := hq
  rw [hq_val]
  have h1 : t₀ ^ m * ((p : ℝ) / t₀) ^ m = (p : ℝ) ^ m := by
    rw [← mul_pow, mul_div_cancel₀ _ ht0_pos.ne']
  have h2 : (1 - t₀) ^ (N - m) * ((1 - (p : ℝ)) / (1 - t₀)) ^ (N - m) =
      (1 - (p : ℝ)) ^ (N - m) := by
    rw [← mul_pow, mul_div_cancel₀ _ h1t_pos.ne']
  calc (N.choose m : ℝ) * (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (N - m)
      = (N.choose m : ℝ) * (t₀ ^ m * ((p : ℝ) / t₀) ^ m) *
          ((1 - t₀) ^ (N - m) * ((1 - (p : ℝ)) / (1 - t₀)) ^ (N - m)) := by rw [h1, h2]
    _ = (N.choose m : ℝ) * t₀ ^ m * (1 - t₀) ^ (N - m) *
          (((p : ℝ) / t₀) ^ m * ((1 - (p : ℝ)) / (1 - t₀)) ^ (N - m)) := by ring

private lemma inv_add_one_le_binomial_mode {N m : ℕ} (hN : 1 ≤ N)
    (q : unitInterval) (hq : (q : ℝ) = (m : ℝ) / N) :
    (N + 1 : ℝ)⁻¹ ≤ (ProbabilityTheory.binomial N q).real {m} ∧
      (ProbabilityTheory.binomial N q).real {m} ≤ 1 := by
  have hN_pos : (0 : ℝ) < N := by positivity
  have hqN : (q : ℝ) * N = m := by rw [hq, div_mul_cancel₀ _ hN_pos.ne']
  refine ⟨?_, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  have hsum_one : (1 : ℝ) = ∑ k ∈ Finset.Iic N, (ProbabilityTheory.binomial N q).real {k} := by
    have hint := ProbabilityTheory.integral_binomial (n := N) (p := q) (fun _ ↦ (1 : ℝ))
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hint
    rw [hint]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ProbabilityTheory.binomial_real_singleton]
  have hle_mode : ∀ k ∈ Finset.Iic N,
      (ProbabilityTheory.binomial N q).real {k} ≤ (ProbabilityTheory.binomial N q).real {m} := by
    intro k _
    rcases le_total k m with hkm | hmk
    · exact binomial_real_singleton_mono_left hkm (by linarith)
    · exact binomial_real_singleton_antitone_right (by linarith) hmk
  have hbound : (1 : ℝ) ≤ (N + 1 : ℝ) * (ProbabilityTheory.binomial N q).real {m} := by
    calc (1 : ℝ) = ∑ k ∈ Finset.Iic N, (ProbabilityTheory.binomial N q).real {k} := hsum_one
      _ ≤ ∑ _ ∈ Finset.Iic N, (ProbabilityTheory.binomial N q).real {m} :=
          Finset.sum_le_sum hle_mode
      _ = (N + 1 : ℝ) * (ProbabilityTheory.binomial N q).real {m} := by
          rw [Finset.sum_const, Nat.card_Iic, nsmul_eq_mul]; push_cast; ring
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < N + 1)
  rw [mul_inv_cancel₀ (by positivity : (N + 1 : ℝ) ≠ 0)]
  exact hbound

/-- Non-asymptotic method-of-types lower bound: for `1 ≤ N`, `0 < p < 1`, and `m ≤ N`,
`(N + 1)⁻¹ * exp (-N * klBin (m / N) p) ≤ (binomial N p).real {m}`. -/
theorem exp_kl_div_le_binomial_real_singleton {N m : ℕ} {p : unitInterval}
    (hN : 1 ≤ N) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hm : m ≤ N) :
    (N + 1 : ℝ)⁻¹ * Real.exp (-(N : ℝ) * klBin ((m : ℝ) / N) (p : ℝ)) ≤
      (ProbabilityTheory.binomial N p).real {m} := by
  have hinv_le : (N + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm0
  · have hkl : Real.exp (-(N : ℝ) * klBin ((0 : ℕ) / (N : ℝ)) (p : ℝ)) =
        (1 - (p : ℝ)) ^ N := by
      simp only [Nat.cast_zero, zero_div, klBin_def, zero_mul, sub_zero, zero_add, one_div,
        Real.log_inv, mul_neg, neg_mul, neg_neg, one_mul, Real.exp_nat_mul,
        Real.exp_log (sub_pos.mpr hp1)]
    rw [hkl, ProbabilityTheory.binomial_real_zero]
    exact mul_le_of_le_one_left (pow_nonneg (sub_pos.mpr hp1).le N) hinv_le
  · rcases eq_or_lt_of_le hm with hEq | hmN
    · rw [hEq]
      have hN_ne : (N : ℝ) ≠ 0 := by positivity
      have hkl : Real.exp (-(N : ℝ) * klBin ((N : ℝ) / N) (p : ℝ)) = (p : ℝ) ^ N := by
        rw [div_self hN_ne]
        simp only [klBin_def, one_mul, sub_self, zero_div, Real.log_zero, mul_zero, add_zero,
          one_div, Real.log_inv, mul_neg, neg_mul, neg_neg, Real.exp_nat_mul, Real.exp_log hp0]
      rw [hkl, ProbabilityTheory.binomial_real_self]
      exact mul_le_of_le_one_left (pow_nonneg hp0.le N) hinv_le
    · let q : unitInterval := ⟨(m : ℝ) / N,
        ⟨by positivity, (div_le_one (by positivity : (0 : ℝ) < N)).mpr (by exact_mod_cast hm)⟩⟩
      rw [binomial_real_singleton_eq_mul_exp_kl hN hp0 hp1 hm0 hmN q rfl]
      have hmode := inv_add_one_le_binomial_mode hN q rfl
      exact mul_le_mul_of_nonneg_right hmode.1 (Real.exp_pos _).le

/-- Non-asymptotic method-of-types upper bound: for `1 ≤ N`, `0 < p < 1`, and `m ≤ N`,
`(binomial N p).real {m} ≤ exp (-N * klBin (m / N) p)`. -/
theorem binomial_real_singleton_le_exp_kl {N m : ℕ} {p : unitInterval}
    (hN : 1 ≤ N) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hm : m ≤ N) :
    (ProbabilityTheory.binomial N p).real {m} ≤
      Real.exp (-(N : ℝ) * klBin ((m : ℝ) / N) (p : ℝ)) := by
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm0
  · simp only [Nat.cast_zero, zero_div, klBin_def, zero_mul, sub_zero, zero_add, one_div,
      Real.log_inv, mul_neg, neg_mul, neg_neg, one_mul, Real.exp_nat_mul,
      Real.exp_log (sub_pos.mpr hp1), ProbabilityTheory.binomial_real_zero, le_rfl]
  · rcases eq_or_lt_of_le hm with hEq | hmN
    · rw [hEq]
      have hN_ne : (N : ℝ) ≠ 0 := by positivity
      rw [div_self hN_ne]
      simp only [klBin_def, one_mul, sub_self, zero_div, Real.log_zero, mul_zero, add_zero,
        one_div, Real.log_inv, mul_neg, neg_mul, neg_neg, Real.exp_nat_mul, Real.exp_log hp0,
        ProbabilityTheory.binomial_real_self, le_rfl]
    · let q : unitInterval := ⟨(m : ℝ) / N,
        ⟨by positivity, (div_le_one (by positivity : (0 : ℝ) < N)).mpr (by exact_mod_cast hm)⟩⟩
      rw [binomial_real_singleton_eq_mul_exp_kl hN hp0 hp1 hm0 hmN q rfl]
      have hmode := inv_add_one_le_binomial_mode hN q rfl
      exact mul_le_of_le_one_left (Real.exp_pos _).le hmode.2

end BinomialKL

/-! ### 2. Quadratic Taylor Bounds via `bennettRate` -/

section BennettQuadratic

/-- Exact decomposition of `klBin t p` via `ProbabilityTheory.bennettRate`. -/
theorem klBin_eq_bennettRate {t p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    klBin t p =
      p * bennettRate ((t - p) / p) + (1 - p) * bennettRate (-(t - p) / (1 - p)) := by
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  rw [klBin_def, bennettRate_def, bennettRate_def]
  have h1 : 1 + (t - p) / p = t / p := by field_simp [hp0.ne']; ring
  have h2 : 1 + -(t - p) / (1 - p) = (1 - t) / (1 - p) := by field_simp [h1p]; ring
  rw [h1, h2]
  field_simp [hp0.ne', h1p]
  ring

private lemma nonneg_of_second_deriv_nonneg_Icc {η : ℝ} (hη : 0 ≤ η) {F F' F'' : ℝ → ℝ}
    (hF0 : F 0 = 0) (hF'0 : F' 0 = 0)
    (hF : ∀ x ∈ Set.Icc 0 η, HasDerivAt F (F' x) x)
    (hF' : ∀ x ∈ Set.Icc 0 η, HasDerivAt F' (F'' x) x)
    (hF'' : ∀ x ∈ Set.Icc 0 η, 0 ≤ F'' x) {u : ℝ} (hu0 : 0 ≤ u) (huη : u ≤ η) :
    0 ≤ F u := by
  have hF'_cont : ContinuousOn F' (Set.Icc 0 η) :=
    fun x hx ↦ (hF' x hx).continuousAt.continuousWithinAt
  have hF'_diff : DifferentiableOn ℝ F' (interior (Set.Icc 0 η)) :=
    fun x hx ↦ (hF' x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hF'_mono : MonotoneOn F' (Set.Icc 0 η) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 η) hF'_cont hF'_diff fun x hx ↦ by
      rw [(hF' x (interior_subset hx)).deriv]; exact hF'' x (interior_subset hx)
  have hF_cont : ContinuousOn F (Set.Icc 0 η) :=
    fun x hx ↦ (hF x hx).continuousAt.continuousWithinAt
  have hF_diff : DifferentiableOn ℝ F (interior (Set.Icc 0 η)) :=
    fun x hx ↦ (hF x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hF_mono : MonotoneOn F (Set.Icc 0 η) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 η) hF_cont hF_diff fun x hx ↦ by
      rw [(hF x (interior_subset hx)).deriv]
      exact hF'0 ▸ hF'_mono ⟨le_rfl, hη⟩ (interior_subset hx) (interior_subset hx).1
  exact hF0 ▸ hF_mono ⟨le_rfl, hη⟩ ⟨hu0, huη⟩ hu0

private lemma nonneg_of_second_deriv_nonneg {η : ℝ} (hη : 0 ≤ η) {F F' F'' : ℝ → ℝ}
    (hF0 : F 0 = 0) (hF'0 : F' 0 = 0)
    (hF : ∀ x ∈ Set.Icc (-η) η, HasDerivAt F (F' x) x)
    (hF' : ∀ x ∈ Set.Icc (-η) η, HasDerivAt F' (F'' x) x)
    (hF'' : ∀ x ∈ Set.Icc (-η) η, 0 ≤ F'' x) {u : ℝ} (hu : |u| ≤ η) : 0 ≤ F u := by
  rcases le_total 0 u with hu0 | hu0
  · exact nonneg_of_second_deriv_nonneg_Icc hη hF0 hF'0
      (fun x hx ↦ hF x ⟨(neg_nonpos.mpr hη).trans hx.1, hx.2⟩)
      (fun x hx ↦ hF' x ⟨(neg_nonpos.mpr hη).trans hx.1, hx.2⟩)
      (fun x hx ↦ hF'' x ⟨(neg_nonpos.mpr hη).trans hx.1, hx.2⟩) hu0 (le_of_abs_le hu)
  · have hlow := nonneg_of_second_deriv_nonneg_Icc hη (F := fun x ↦ F (-x))
      (F' := fun x ↦ -F' (-x)) (F'' := fun x ↦ F'' (-x))
      (by simpa using hF0) (by simpa using hF'0)
      (fun x hx ↦ by
        convert (hF (-x) ⟨neg_le_neg hx.2, (neg_nonpos.mpr hx.1).trans hη⟩).comp x
          (hasDerivAt_id x).neg using 1 <;> [rfl; ring])
      (fun x hx ↦ by
        convert ((hF' (-x) ⟨neg_le_neg hx.2, (neg_nonpos.mpr hx.1).trans hη⟩).comp x
          (hasDerivAt_id x).neg).neg using 1 <;> [rfl; ring])
      (fun x hx ↦ hF'' (-x) ⟨neg_le_neg hx.2, (neg_nonpos.mpr hx.1).trans hη⟩)
      (neg_nonneg.mpr hu0) (by linarith [(abs_le.mp hu).1])
    simpa using hlow

private lemma hasDerivAt_bennettRate_local {x : ℝ} (hx : -1 < x) :
    HasDerivAt bennettRate (Real.log (1 + x)) x := by
  have h1x : 0 < 1 + x := by linarith
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := by simpa using (hasDerivAt_id x).const_add 1
  have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x := h1.log h1x.ne'
  have hsub := (h1.mul hlog).sub (hasDerivAt_id x)
  convert hsub using 1
  · exact funext bennettRate_def
  · field_simp [h1x.ne']; ring

/-- Two-sided quadratic Taylor bounds on `bennettRate u` for `|u| ≤ η ≤ 1 / 2`:
`(1 - 2 * η) * u ^ 2 / 2 ≤ bennettRate u ≤ (1 + 2 * η) * u ^ 2 / 2`. -/
theorem bennettRate_two_sided_quadratic {u η : ℝ} (hη1 : η ≤ 1 / 2) (hu : |u| ≤ η) :
    (1 - 2 * η) * u ^ 2 / 2 ≤ bennettRate u ∧ bennettRate u ≤ (1 + 2 * η) * u ^ 2 / 2 := by
  have hη0 : 0 ≤ η := (abs_nonneg u).trans hu
  have hlog_d : ∀ x ∈ Set.Icc (-η) η,
      HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x := fun x hx ↦ by
    have h1x : 1 + x ≠ 0 := by linarith [hx.1, hη1]
    simpa using ((hasDerivAt_id x).const_add 1).log h1x
  have hsq_d : ∀ c x : ℝ, HasDerivAt (fun y : ℝ ↦ c * y ^ 2 / 2) (c * x) x := fun c x ↦ by
    convert (((hasDerivAt_pow 2 x).const_mul c).div_const 2) using 1; ring
  have hlin_d : ∀ c x : ℝ, HasDerivAt (fun y : ℝ ↦ c * y) c x := fun c x ↦ by
    simpa using (hasDerivAt_id x).const_mul c
  have hlow : 0 ≤ bennettRate u - (1 - 2 * η) * u ^ 2 / 2 := by
    refine nonneg_of_second_deriv_nonneg hη0
      (F := fun x ↦ bennettRate x - (1 - 2 * η) * x ^ 2 / 2)
      (F' := fun x ↦ Real.log (1 + x) - (1 - 2 * η) * x)
      (F'' := fun x ↦ 1 / (1 + x) - (1 - 2 * η)) (by simp) (by simp)
      (fun x hx ↦ (hasDerivAt_bennettRate_local (by linarith [hx.1, hη1])).sub (hsq_d _ x))
      (fun x hx ↦ (hlog_d x hx).sub (hlin_d _ x)) (fun x hx ↦ ?_) hu
    have h1x : 0 < 1 + x := by linarith [hx.1, hη1]
    have hmul : (1 - 2 * η) * (1 + x) ≤ 1 := by
      have h1 : (1 - 2 * η) * (1 + x) ≤ (1 - 2 * η) * (1 + η) :=
        mul_le_mul_of_nonneg_left (by linarith [hx.2]) (by linarith)
      nlinarith [sq_nonneg η]
    rw [sub_nonneg, le_div_iff₀ h1x]; exact hmul
  have hupp : 0 ≤ (1 + 2 * η) * u ^ 2 / 2 - bennettRate u := by
    refine nonneg_of_second_deriv_nonneg hη0
      (F := fun x ↦ (1 + 2 * η) * x ^ 2 / 2 - bennettRate x)
      (F' := fun x ↦ (1 + 2 * η) * x - Real.log (1 + x))
      (F'' := fun x ↦ (1 + 2 * η) - 1 / (1 + x)) (by simp) (by simp)
      (fun x hx ↦ (hsq_d _ x).sub (hasDerivAt_bennettRate_local (by linarith [hx.1, hη1])))
      (fun x hx ↦ (hlin_d _ x).sub (hlog_d x hx)) (fun x hx ↦ ?_) hu
    have h1x : 0 < 1 + x := by linarith [hx.1, hη1]
    have hmul : 1 ≤ (1 + 2 * η) * (1 + x) := by
      have h1 : (1 + 2 * η) * (1 - η) ≤ (1 + 2 * η) * (1 + x) :=
        mul_le_mul_of_nonneg_left (by linarith [hx.1]) (by linarith)
      nlinarith [mul_nonneg hη0 (by linarith : 0 ≤ 1 - 2 * η)]
    rw [sub_nonneg, div_le_iff₀ h1x]; exact hmul
  exact ⟨sub_nonneg.mp hlow, sub_nonneg.mp hupp⟩

private lemma klBin_two_sided_quad {N m : ℕ} {p : unitInterval} {η : ℝ}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) ≤ 1 / 2) (hη : η ≤ 1 / 2)
    (hdev : |((m : ℝ) / N) - (p : ℝ)| ≤ η * (p : ℝ)) :
    1 ≤ N ∧
      (1 - 2 * η) * ((m : ℝ) - (p : ℝ) * N) ^ 2 / (2 * (p : ℝ) * (1 - (p : ℝ)) * N) ≤
        (N : ℝ) * klBin ((m : ℝ) / N) (p : ℝ) ∧
      (N : ℝ) * klBin ((m : ℝ) / N) (p : ℝ) ≤
        (1 + 2 * η) * ((m : ℝ) - (p : ℝ) * N) ^ 2 / (2 * (p : ℝ) * (1 - (p : ℝ)) * N) := by
  have hN1 : 1 ≤ N := by
    by_contra hN0
    have h0 : N = 0 := by omega
    subst h0
    simp only [Nat.cast_zero, div_zero, zero_sub, abs_neg, abs_of_pos hp0] at hdev
    have : η * (p : ℝ) ≤ (1 / 2) * (p : ℝ) := mul_le_mul_of_nonneg_right hη hp0.le
    linarith
  have hN_pos : (0 : ℝ) < N := by positivity
  have hp_lt1 : (p : ℝ) < 1 := by linarith
  have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp_lt1
  have hp_le_1p : (p : ℝ) ≤ 1 - (p : ℝ) := by linarith
  set t : ℝ := (m : ℝ) / N
  set u₁ : ℝ := (t - (p : ℝ)) / (p : ℝ)
  set u₂ : ℝ := -(t - (p : ℝ)) / (1 - (p : ℝ))
  have hu₁ : |u₁| ≤ η := by
    rw [abs_div, abs_of_pos hp0, div_le_iff₀ hp0]; exact hdev
  have hu₂ : |u₂| ≤ η := by
    rw [abs_div, abs_neg, abs_of_pos h1p_pos, div_le_iff₀ h1p_pos]
    exact hdev.trans (mul_le_mul_of_nonneg_left hp_le_1p ((abs_nonneg _).trans hu₁))
  obtain ⟨hl₁, hr₁⟩ := bennettRate_two_sided_quadratic hη hu₁
  obtain ⟨hl₂, hr₂⟩ := bennettRate_two_sided_quadratic hη hu₂
  have hid : (p : ℝ) * u₁ ^ 2 + (1 - (p : ℝ)) * u₂ ^ 2 =
      (t - (p : ℝ)) ^ 2 / ((p : ℝ) * (1 - (p : ℝ))) := by
    dsimp only [u₁, u₂]; field_simp [hp0.ne', h1p_pos.ne']; ring
  have hkl := klBin_eq_bennettRate (t := t) hp0 hp_lt1
  refine ⟨hN1, ?_, ?_⟩
  · have hsum : (1 - 2 * η) * (t - (p : ℝ)) ^ 2 / (2 * (p : ℝ) * (1 - (p : ℝ))) ≤ klBin t p := by
      rw [hkl]
      have hlow : (1 - 2 * η) * ((p : ℝ) * u₁ ^ 2 + (1 - (p : ℝ)) * u₂ ^ 2) / 2 ≤
          (p : ℝ) * bennettRate u₁ + (1 - (p : ℝ)) * bennettRate u₂ := by
        linarith [mul_le_mul_of_nonneg_left hl₁ hp0.le, mul_le_mul_of_nonneg_left hl₂ h1p_pos.le]
      rw [hid] at hlow
      linarith [show (1 - 2 * η) * ((t - (p : ℝ)) ^ 2 / ((p : ℝ) * (1 - (p : ℝ)))) / 2 =
          (1 - 2 * η) * (t - (p : ℝ)) ^ 2 / (2 * (p : ℝ) * (1 - (p : ℝ))) by
        field_simp [hp0.ne', h1p_pos.ne']]
    calc (1 - 2 * η) * ((m : ℝ) - (p : ℝ) * N) ^ 2 / (2 * (p : ℝ) * (1 - (p : ℝ)) * N)
        = (N : ℝ) * ((1 - 2 * η) * (t - (p : ℝ)) ^ 2 / (2 * (p : ℝ) * (1 - (p : ℝ)))) := by
            dsimp only [t]; field_simp [hp0.ne', h1p_pos.ne', hN_pos.ne']
      _ ≤ (N : ℝ) * klBin t p := mul_le_mul_of_nonneg_left hsum hN_pos.le
  · have hsum : klBin t p ≤ (1 + 2 * η) * (t - (p : ℝ)) ^ 2 / (2 * (p : ℝ) * (1 - (p : ℝ))) := by
      rw [hkl]
      have hupp : (p : ℝ) * bennettRate u₁ + (1 - (p : ℝ)) * bennettRate u₂ ≤
          (1 + 2 * η) * ((p : ℝ) * u₁ ^ 2 + (1 - (p : ℝ)) * u₂ ^ 2) / 2 := by
        linarith [mul_le_mul_of_nonneg_left hr₁ hp0.le, mul_le_mul_of_nonneg_left hr₂ h1p_pos.le]
      rw [hid] at hupp
      linarith [show (1 + 2 * η) * ((t - (p : ℝ)) ^ 2 / ((p : ℝ) * (1 - (p : ℝ)))) / 2 =
          (1 + 2 * η) * (t - (p : ℝ)) ^ 2 / (2 * (p : ℝ) * (1 - (p : ℝ))) by
        field_simp [hp0.ne', h1p_pos.ne']]
    calc (N : ℝ) * klBin t p
        ≤ (N : ℝ) * ((1 + 2 * η) * (t - (p : ℝ)) ^ 2 / (2 * (p : ℝ) * (1 - (p : ℝ)))) :=
            mul_le_mul_of_nonneg_left hsum hN_pos.le
      _ = (1 + 2 * η) * ((m : ℝ) - (p : ℝ) * N) ^ 2 / (2 * (p : ℝ) * (1 - (p : ℝ)) * N) := by
            dsimp only [t]; field_simp [hp0.ne', h1p_pos.ne', hN_pos.ne']

/-- Uniform quadratic lower bound on the binomial PMF for `|m / N - p| ≤ η * p`,
`0 < p ≤ 1 / 2`, `η ≤ 1 / 2`, and `m ≤ N`. -/
theorem exp_quad_div_le_binomial_real_singleton {N m : ℕ} {p : unitInterval} {η : ℝ}
    (hm : m ≤ N) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) ≤ 1 / 2) (hη : η ≤ 1 / 2)
    (hdev : |((m : ℝ) / N) - (p : ℝ)| ≤ η * (p : ℝ)) :
    (N + 1 : ℝ)⁻¹ *
        Real.exp (-(1 + 2 * η) * ((m : ℝ) - (p : ℝ) * N) ^ 2 /
          (2 * (p : ℝ) * (1 - (p : ℝ)) * N)) ≤
      (ProbabilityTheory.binomial N p).real {m} := by
  obtain ⟨hN1, _, hkl⟩ := klBin_two_sided_quad hp0 hp1 hη hdev
  refine le_trans ?_ (exp_kl_div_le_binomial_real_singleton hN1 hp0 (by linarith) hm)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  linarith [show -(1 + 2 * η) * ((m : ℝ) - (p : ℝ) * N) ^ 2 /
      (2 * (p : ℝ) * (1 - (p : ℝ)) * N) =
      -((1 + 2 * η) * ((m : ℝ) - (p : ℝ) * N) ^ 2 / (2 * (p : ℝ) * (1 - (p : ℝ)) * N)) by ring]

/-- Uniform quadratic upper bound on the binomial PMF for `|m / N - p| ≤ η * p`,
`0 < p ≤ 1 / 2`, `η ≤ 1 / 2`, and `m ≤ N`. -/
theorem binomial_real_singleton_le_exp_quad {N m : ℕ} {p : unitInterval} {η : ℝ}
    (hm : m ≤ N) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) ≤ 1 / 2) (hη : η ≤ 1 / 2)
    (hdev : |((m : ℝ) / N) - (p : ℝ)| ≤ η * (p : ℝ)) :
    (ProbabilityTheory.binomial N p).real {m} ≤
      Real.exp (-(1 - 2 * η) * ((m : ℝ) - (p : ℝ) * N) ^ 2 /
        (2 * (p : ℝ) * (1 - (p : ℝ)) * N)) := by
  obtain ⟨hN1, hkl, _⟩ := klBin_two_sided_quad hp0 hp1 hη hdev
  refine (binomial_real_singleton_le_exp_kl hN1 hp0 (by linarith) hm).trans (Real.exp_le_exp.mpr ?_)
  linarith [show -(1 - 2 * η) * ((m : ℝ) - (p : ℝ) * N) ^ 2 /
      (2 * (p : ℝ) * (1 - (p : ℝ)) * N) =
      -((1 - 2 * η) * ((m : ℝ) - (p : ℝ) * N) ^ 2 / (2 * (p : ℝ) * (1 - (p : ℝ)) * N)) by ring]

end BennettQuadratic

/-! ### 3. Asymptotic Binomial PMF (`eq:ourbin`) -/

section AsymptoticPMF

/-- **Asymptotic binomial PMF (`eq:ourbin`, `irreg.tex` lines 1244–1247)**: uniformly for
`N⁻¹ ≤ p N ≤ 1 / 2`, `m N ≤ N`, and `|m N - p N * N| = o(p N * N)`,
`(binomial N (p N)).real {m N} = exp (-(1 + η N) * x(m N)^2 / 2 + E N)` with `η N → 0` and
`E N = O(log N)` (strictly generalizing `eq:ourbin` beyond `√(p N * N) ≪ |m N - p N * N|`). -/
theorem binomial_singleton_asymp {p : ℕ → unitInterval} {m : ℕ → ℕ}
    (hp : ∀ᶠ N : ℕ in atTop, (N : ℝ)⁻¹ ≤ (p N : ℝ) ∧ (p N : ℝ) ≤ 1 / 2)
    (hm : ∀ᶠ N in atTop, m N ≤ N)
    (hdev : (fun N ↦ |(m N : ℝ) - (p N : ℝ) * N|) =o[atTop] fun N ↦ (p N : ℝ) * N) :
    ∃ η E : ℕ → ℝ,
      Tendsto η atTop (𝓝 0) ∧
      E =O[atTop] (fun N : ℕ ↦ Real.log (N : ℝ)) ∧
      ∀ᶠ N in atTop,
        (ProbabilityTheory.binomial N (p N)).real {m N} =
          Real.exp (-(1 + η N) * (((m N : ℝ) - (p N : ℝ) * N) /
            Real.sqrt ((p N : ℝ) * (1 - (p N : ℝ)) * N)) ^ 2 / 2 + E N) := by
  let η₀ : ℕ → ℝ := fun N ↦ |(m N : ℝ) - (p N : ℝ) * N| / ((p N : ℝ) * N)
  have hη₀_lim : Tendsto η₀ atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      ((Asymptotics.isLittleO_iff.mp hdev (half_pos hε)).and (hp.and (eventually_ge_atTop 1)))
    refine ⟨M, fun N hNM ↦ ?_⟩
    obtain ⟨h1, ⟨hpN_lo, _⟩, hN1⟩ := hM N hNM
    have hN_pos : (0 : ℝ) < N := by positivity
    have hpN_pos : 0 < (p N : ℝ) * N := by
      calc (0 : ℝ) < 1 := zero_lt_one
        _ = (N : ℝ)⁻¹ * N := (inv_mul_cancel₀ hN_pos.ne').symm
        _ ≤ (p N : ℝ) * N := mul_le_mul_of_nonneg_right hpN_lo hN_pos.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : 0 ≤ η₀ N)]
    dsimp only [η₀]
    rw [div_lt_iff₀ hpN_pos]
    simp only [Real.norm_eq_abs, abs_abs, abs_of_pos hpN_pos] at h1
    exact h1.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) hpN_pos)
  let b : ℕ → ℝ := fun N ↦ (ProbabilityTheory.binomial N (p N)).real {m N}
  let x : ℕ → ℝ := fun N ↦
    ((m N : ℝ) - (p N : ℝ) * N) / Real.sqrt ((p N : ℝ) * (1 - (p N : ℝ)) * N)
  let L : ℕ → ℝ := fun N ↦ -(1 + 2 * η₀ N) * x N ^ 2 / 2
  let E : ℕ → ℝ := fun N ↦ min 0 (Real.log (b N) - L N)
  let η : ℕ → ℝ := fun N ↦ if x N = 0 then 0 else -2 * (Real.log (b N) - E N) / x N ^ 2 - 1
  have hev : ∀ᶠ N : ℕ in atTop,
      3 ≤ N ∧ (N : ℝ)⁻¹ ≤ (p N : ℝ) ∧ (p N : ℝ) ≤ 1 / 2 ∧ m N ≤ N ∧ η₀ N ≤ 1 / 2 := by
    filter_upwards [eventually_ge_atTop 3, hp, hm,
      hη₀_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with N hN3 hpN hmN hηN
    exact ⟨hN3, hpN.1, hpN.2, hmN, hηN⟩
  have hmain : ∀ᶠ N in atTop,
      b N = Real.exp (-(1 + η N) * x N ^ 2 / 2 + E N) ∧
        |η N| ≤ 2 * η₀ N ∧ |E N| ≤ Real.log ((N : ℝ) + 1) := by
    filter_upwards [hev] with N ⟨hN3, hpN_lo, hpN_hi, hmN, hηN⟩
    have hN_pos : (0 : ℝ) < N := by positivity
    have hp0 : 0 < (p N : ℝ) := lt_of_lt_of_le (inv_pos.mpr hN_pos) hpN_lo
    have h1p : 0 < 1 - (p N : ℝ) := by linarith
    have hb_pos : 0 < b N := by
      dsimp only [b]; rw [ProbabilityTheory.binomial_real_singleton]
      exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hmN)) (pow_pos hp0 _))
        (pow_pos h1p _)
    have hdevN : |((m N : ℝ) / N) - (p N : ℝ)| ≤ η₀ N * (p N : ℝ) := by
      dsimp only [η₀]
      rw [show ((m N : ℝ) / N) - (p N : ℝ) = ((m N : ℝ) - (p N : ℝ) * N) / N by
        field_simp [hN_pos.ne'], abs_div, abs_of_pos hN_pos]
      have hEq : |(m N : ℝ) - (p N : ℝ) * N| / N =
          |(m N : ℝ) - (p N : ℝ) * N| / ((p N : ℝ) * N) * (p N : ℝ) := by
        field_simp [hN_pos.ne', hp0.ne']
      exact hEq.le
    have hx_sq : x N ^ 2 = ((m N : ℝ) - (p N : ℝ) * N) ^ 2 /
        ((p N : ℝ) * (1 - (p N : ℝ)) * N) := by
      dsimp only [x]; rw [div_pow, Real.sq_sqrt (by positivity)]
    have hlow := exp_quad_div_le_binomial_real_singleton hmN hp0 hpN_hi hηN hdevN
    have hupp := binomial_real_singleton_le_exp_quad hmN hp0 hpN_hi hηN hdevN
    have hL_eq : L N = -(1 + 2 * η₀ N) * ((m N : ℝ) - (p N : ℝ) * N) ^ 2 /
        (2 * (p N : ℝ) * (1 - (p N : ℝ)) * N) := by
      dsimp only [L]; rw [hx_sq]; field_simp [hp0.ne', h1p.ne', hN_pos.ne']
    have hR_eq : -(1 - 2 * η₀ N) * x N ^ 2 / 2 =
        -(1 - 2 * η₀ N) * ((m N : ℝ) - (p N : ℝ) * N) ^ 2 /
          (2 * (p N : ℝ) * (1 - (p N : ℝ)) * N) := by
      rw [hx_sq]; field_simp [hp0.ne', h1p.ne', hN_pos.ne']
    have hlog_low : L N - Real.log ((N : ℝ) + 1) ≤ Real.log (b N) := by
      have hpos_lhs : 0 < ((N : ℝ) + 1)⁻¹ * Real.exp (L N) := by positivity
      have hlow' : ((N : ℝ) + 1)⁻¹ * Real.exp (L N) ≤ b N := by rwa [hL_eq]
      have := Real.log_le_log hpos_lhs hlow'
      rwa [Real.log_mul (inv_ne_zero (by positivity)) (Real.exp_ne_zero _),
        Real.log_inv, Real.log_exp, add_comm, ← sub_eq_add_neg] at this
    have hlog_upp : Real.log (b N) ≤ -(1 - 2 * η₀ N) * x N ^ 2 / 2 := by
      have hupp' : b N ≤ Real.exp (-(1 - 2 * η₀ N) * x N ^ 2 / 2) := by rwa [hR_eq]
      simpa [Real.log_exp] using Real.log_le_log hb_pos hupp'
    have hE_abs : |E N| ≤ Real.log ((N : ℝ) + 1) := by
      dsimp only [E]
      rw [abs_le]
      refine ⟨?_, (min_le_left _ _).trans (Real.log_nonneg (by linarith))⟩
      exact le_min (neg_nonpos.mpr (Real.log_nonneg (by linarith))) (by linarith)
    have hmid_lo : L N ≤ Real.log (b N) - E N := by
      dsimp only [E]; linarith [min_le_right (0 : ℝ) (Real.log (b N) - L N)]
    have hmid_hi : Real.log (b N) - E N ≤ -(1 - 2 * η₀ N) * x N ^ 2 / 2 := by
      dsimp only [E]
      rcases le_total 0 (Real.log (b N) - L N) with h0 | h0
      · rw [min_eq_left h0, sub_zero]; exact hlog_upp
      · rw [min_eq_right h0, sub_sub_cancel]
        dsimp only [L]
        have hx0 : 0 ≤ x N ^ 2 := sq_nonneg _
        have hη0 : 0 ≤ η₀ N := by positivity
        nlinarith
    have hexp_eq : Real.exp (-(1 + η N) * x N ^ 2 / 2 + E N) = b N := by
      rw [← Real.exp_log hb_pos]; congr 1
      dsimp only [η]
      split_ifs with hx0
      · have hL0 : L N = 0 := by simp [L, hx0]
        have hR0 : -(1 - 2 * η₀ N) * x N ^ 2 / 2 = 0 := by simp [hx0]
        have hlog0 : Real.log (b N) ≤ 0 := hlog_upp.trans_eq hR0
        have hE_eq : E N = Real.log (b N) := by
          dsimp only [E]; rw [hL0, sub_zero, min_eq_right hlog0]
        simp [hx0, hE_eq]
      · have hx2 : x N ^ 2 ≠ 0 := pow_ne_zero 2 hx0
        field_simp [hx2]; ring
    have hη_abs : |η N| ≤ 2 * η₀ N := by
      dsimp only [η]
      split_ifs with hx0
      · rw [abs_zero]; positivity
      · have hx2_pos : 0 < x N ^ 2 := sq_pos_of_ne_zero hx0
        have hdiff_lo : -η₀ N * x N ^ 2 ≤ Real.log (b N) - E N + x N ^ 2 / 2 := by
          have : L N = -x N ^ 2 / 2 - η₀ N * x N ^ 2 := by dsimp only [L]; ring
          linarith
        have hdiff_hi : Real.log (b N) - E N + x N ^ 2 / 2 ≤ η₀ N * x N ^ 2 := by
          have : -(1 - 2 * η₀ N) * x N ^ 2 / 2 = -x N ^ 2 / 2 + η₀ N * x N ^ 2 := by ring
          linarith
        have h_rew : -2 * (Real.log (b N) - E N) / x N ^ 2 - 1 =
            (-2 * (Real.log (b N) - E N + x N ^ 2 / 2)) / x N ^ 2 := by
          field_simp [hx2_pos.ne']; ring
        rw [h_rew, abs_le, le_div_iff₀ hx2_pos, div_le_iff₀ hx2_pos]
        constructor <;> linarith
    exact ⟨hexp_eq.symm, hη_abs, hE_abs⟩
  refine ⟨η, E, ?_, ?_, hmain.mono fun _ h ↦ h.1⟩
  · refine squeeze_zero_norm' ?_ (by simpa using hη₀_lim.const_mul 2)
    exact hmain.mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h.2.1
  · rw [Asymptotics.isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [hev, hmain] with N ⟨hN3, _⟩ ⟨_, _, hE_abs⟩
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    have hlog_pos : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1.le
    have hsq : (N : ℝ) + 1 ≤ (N : ℝ) ^ 2 := by
      have : (3 : ℝ) ≤ N := by exact_mod_cast hN3
      nlinarith
    have hlog_le : Real.log ((N : ℝ) + 1) ≤ 2 * Real.log (N : ℝ) := by
      calc Real.log ((N : ℝ) + 1) ≤ Real.log ((N : ℝ) ^ 2) :=
            Real.log_le_log (by positivity) hsq
        _ = 2 * Real.log (N : ℝ) := by rw [Real.log_pow]; norm_num
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog_pos]
    exact hE_abs.trans hlog_le

end AsymptoticPMF

/-! ### 4. Expectation Asymptotics (`eq:mdev`) -/

section ExpectationAsymptotics

private lemma abs_pow_sub_prod_range_le {k N m : ℕ} {p : ℝ} (hN : 1 ≤ N) (hm : m ≤ N)
    (hp1 : p ≤ 1) (hk : 2 * (k : ℝ) ≤ p * N)
    (hdev : |((m : ℝ) / N) - p| ≤ p / 2) :
    ∀ i ≤ k,
      |((m : ℝ) / N) ^ i -
          ∏ j ∈ Finset.range i, (((m : ℝ) - j) / ((N : ℝ) - j))| ≤
        (i : ℝ) * (2 * (k : ℝ) / N) * ((m : ℝ) / N) ^ (i - 1) := by
  have hN_pos : (0 : ℝ) < N := by positivity
  have hkN : 2 * k ≤ N := by
    have : 2 * (k : ℝ) ≤ N := hk.trans (mul_le_of_le_one_left hN_pos.le hp1)
    exact_mod_cast this
  have hkm : k ≤ m := by
    have h1 : p / 2 ≤ (m : ℝ) / N := by linarith [(abs_le.mp hdev).1]
    have h2 : (k : ℝ) ≤ m := by
      have hmul := mul_le_mul_of_nonneg_right h1 hN_pos.le
      rw [div_mul_cancel₀ _ hN_pos.ne'] at hmul
      linarith
    exact_mod_cast h2
  set t : ℝ := (m : ℝ) / N
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hm)
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi0
    · simp only [zero_add, Finset.prod_range_one, Nat.cast_zero, sub_zero, pow_one, t,
        sub_self, abs_zero]
      positivity
    · have hi_le : i ≤ k := by omega
      have hstep := ih hi_le
      set P : ℝ := ∏ j ∈ Finset.range i, (((m : ℝ) - j) / ((N : ℝ) - j))
      set a : ℝ := ((m : ℝ) - i) / ((N : ℝ) - i)
      have hNi_pos : 0 < (N : ℝ) - i := by
        have : (i : ℝ) < N := by exact_mod_cast (by omega : i < N)
        linarith
      have ha_nonneg : ∀ j ∈ Finset.range i, 0 ≤ (((m : ℝ) - j) / ((N : ℝ) - j)) := by
        intro j hj
        have hjk : j < k := (Finset.mem_range.mp hj).trans (by omega)
        have hjm : (j : ℝ) ≤ m := by exact_mod_cast hjk.le.trans hkm
        have hjN : (j : ℝ) < N := by exact_mod_cast hjk.trans_le (by omega : k ≤ N)
        exact div_nonneg (by linarith) (by linarith)
      have ha_le_t : ∀ j ∈ Finset.range i, (((m : ℝ) - j) / ((N : ℝ) - j)) ≤ t := by
        intro j hj
        have hjk : j < k := (Finset.mem_range.mp hj).trans (by omega)
        have hjN : (j : ℝ) < N := by exact_mod_cast hjk.trans_le (by omega : k ≤ N)
        rw [div_le_iff₀ (by linarith : 0 < (N : ℝ) - j)]
        dsimp only [t]
        have hmN_r : (m : ℝ) ≤ N := by exact_mod_cast hm
        have hdiff : ((m : ℝ) - j) * N ≤ (m : ℝ) * ((N : ℝ) - j) := by
          nlinarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]
        calc (m : ℝ) - j = ((m : ℝ) - j) * N / N := by field_simp [hN_pos.ne']
          _ ≤ (m : ℝ) * ((N : ℝ) - j) / N := div_le_div_of_nonneg_right hdiff hN_pos.le
          _ = (m : ℝ) / N * ((N : ℝ) - j) := by ring
      have hP_nonneg : 0 ≤ P := Finset.prod_nonneg ha_nonneg
      have hP_le : P ≤ t ^ i := by
        have h : ∀ n ≤ i,
            ∏ j ∈ Finset.range n, (((m : ℝ) - j) / ((N : ℝ) - j)) ≤ t ^ n := by
          intro n hn
          induction n with
          | zero => simp
          | succ n ihn =>
            rw [Finset.prod_range_succ, pow_succ]
            exact mul_le_mul (ihn (by omega)) (ha_le_t n (Finset.mem_range.mpr (by omega)))
              (ha_nonneg n (Finset.mem_range.mpr (by omega))) (pow_nonneg ht0 _)
        exact h i le_rfl
      have hdiff_ta : |t - a| ≤ 2 * (k : ℝ) / N := by
        have hid : t - a = (i : ℝ) * (1 - t) / ((N : ℝ) - i) := by
          dsimp only [t, a]; field_simp [hN_pos.ne', hNi_pos.ne']; ring
        rw [hid, abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith))
            hNi_pos.le)]
        have hNi_half : (N : ℝ) / 2 ≤ (N : ℝ) - i := by
          have : (2 * i : ℝ) ≤ N := by exact_mod_cast (by omega : 2 * i ≤ N)
          linarith
        have hnum : (i : ℝ) * (1 - t) ≤ k := by
          have hik_r : (i : ℝ) ≤ k := by exact_mod_cast hi_le
          nlinarith
        calc (i : ℝ) * (1 - t) / ((N : ℝ) - i)
            ≤ (k : ℝ) / ((N : ℝ) / 2) :=
              div_le_div₀ (Nat.cast_nonneg k) hnum (by positivity) hNi_half
          _ = 2 * (k : ℝ) / N := by ring
      have hrec : t ^ (i + 1) - P * a = t * (t ^ i - P) + (t - a) * P := by ring
      rw [Finset.prod_range_succ]
      change |t ^ (i + 1) - P * a| ≤ ((i + 1 : ℕ) : ℝ) * (2 * (k : ℝ) / N) * t ^ ((i + 1) - 1)
      rw [hrec]
      have htri : |t * (t ^ i - P) + (t - a) * P| ≤ t * |t ^ i - P| + |t - a| * P := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg hP_nonneg]
      refine htri.trans ?_
      have hpow_i : t * t ^ (i - 1) = t ^ i := by
        rw [← pow_succ', Nat.sub_add_cancel hi0]
      calc t * |t ^ i - P| + |t - a| * P
          ≤ t * ((i : ℝ) * (2 * (k : ℝ) / N) * t ^ (i - 1)) + (2 * (k : ℝ) / N) * t ^ i := by
            gcongr
        _ = ((i : ℝ) + 1) * (2 * (k : ℝ) / N) * t ^ i := by
            calc t * ((i : ℝ) * (2 * (k : ℝ) / N) * t ^ (i - 1)) + (2 * (k : ℝ) / N) * t ^ i
                = (i : ℝ) * (2 * (k : ℝ) / N) * (t * t ^ (i - 1)) + (2 * (k : ℝ) / N) * t ^ i :=
                  by ring
              _ = ((i : ℝ) + 1) * (2 * (k : ℝ) / N) * t ^ i := by rw [hpow_i]; ring
        _ = ((i + 1 : ℕ) : ℝ) * (2 * (k : ℝ) / N) * t ^ ((i + 1) - 1) := by
            push_cast; simp

private lemma abs_pow_taylor_sub_le {t p : ℝ} (hp0 : 0 ≤ p) (hdev : |t - p| ≤ p / 2) :
    ∀ k : ℕ, 2 ≤ k →
      |t ^ k - p ^ k - (k : ℝ) * (t - p) * p ^ (k - 1)| ≤
        (k : ℝ) ^ 2 * (3 / 2 : ℝ) ^ k * ((t - p) ^ 2 * p ^ (k - 2)) := by
  have ht_abs : |t| ≤ (3 / 2 : ℝ) * p := by
    have := (abs_sub_abs_le_abs_sub t p).trans hdev
    have : |t| ≤ |p| + p / 2 := by linarith
    rwa [abs_of_nonneg hp0, show p + p / 2 = (3 / 2 : ℝ) * p by ring] at this
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Nat.sub_self, pow_zero, mul_one]
    have hid : t ^ 2 - p ^ 2 - 2 * (t - p) * p = (t - p) ^ 2 := by ring
    rw [hid, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (t - p)]
  | @succ k hk2 ih =>
    have hk1 : 1 ≤ k := by omega
    have hp_k : p ^ k = p * p ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
    have hp_k1 : p ^ (k - 1) = p * p ^ (k - 2) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k - 1),
        show k - 1 - 1 = k - 2 by omega, pow_succ']
    have hid : t ^ (k + 1) - p ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * (t - p) * p ^ k =
        t * (t ^ k - p ^ k - (k : ℝ) * (t - p) * p ^ (k - 1)) +
          (k : ℝ) * (t - p) ^ 2 * p ^ (k - 1) := by
      rw [pow_succ', pow_succ', hp_k]; push_cast; ring
    rw [Nat.add_sub_cancel, hid]
    have htri : |t * (t ^ k - p ^ k - (k : ℝ) * (t - p) * p ^ (k - 1)) +
        (k : ℝ) * (t - p) ^ 2 * p ^ (k - 1)| ≤
        |t| * |t ^ k - p ^ k - (k : ℝ) * (t - p) * p ^ (k - 1)| +
          (k : ℝ) * (t - p) ^ 2 * p ^ (k - 1) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) * (t - p) ^ 2 * p ^ (k - 1))]
    refine htri.trans ?_
    have h1 : |t| * |t ^ k - p ^ k - (k : ℝ) * (t - p) * p ^ (k - 1)| ≤
        (3 / 2 : ℝ) * p * ((k : ℝ) ^ 2 * (3 / 2 : ℝ) ^ k * ((t - p) ^ 2 * p ^ (k - 2))) :=
      mul_le_mul ht_abs ih (abs_nonneg _) (by positivity)
    have hrew : (3 / 2 : ℝ) * p * ((k : ℝ) ^ 2 * (3 / 2 : ℝ) ^ k * ((t - p) ^ 2 * p ^ (k - 2))) +
        (k : ℝ) * (t - p) ^ 2 * p ^ (k - 1) =
        ((k : ℝ) ^ 2 * (3 / 2 : ℝ) ^ (k + 1) + k) * ((t - p) ^ 2 * p ^ (k - 1)) := by
      rw [pow_succ', hp_k1]; ring
    have hcoeff : (k : ℝ) ^ 2 * (3 / 2 : ℝ) ^ (k + 1) + k ≤
        ((k + 1 : ℕ) : ℝ) ^ 2 * (3 / 2 : ℝ) ^ (k + 1) := by
      have hpow1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
      push_cast
      nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    calc |t| * |t ^ k - p ^ k - (k : ℝ) * (t - p) * p ^ (k - 1)| +
          (k : ℝ) * (t - p) ^ 2 * p ^ (k - 1)
        ≤ ((k : ℝ) ^ 2 * (3 / 2 : ℝ) ^ (k + 1) + k) * ((t - p) ^ 2 * p ^ (k - 1)) := by
          linarith [h1, hrew]
      _ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * (3 / 2 : ℝ) ^ (k + 1) * ((t - p) ^ 2 * p ^ (k + 1 - 2)) := by
          rw [show k + 1 - 2 = k - 1 by omega]
          exact mul_le_mul_of_nonneg_right hcoeff (by positivity)

/-- Non-asymptotic Taylor approximation for falling-factorial ratios `(m)_k / (N)_k`:
for `1 ≤ N`, `m ≤ N`, `0 ≤ p ≤ 1`, `2 * k ≤ p * N`, and `|m / N - p| ≤ p / 2`,
`|(m)_k / (N)_k - p^k - k * (m/N - p) * p^{k-1}| ≤
  2 * k^2 * (3/2)^k * (p^{k-1}/N + (m/N - p)^2 * p^{k-2})`. -/
theorem descFactorial_div_descFactorial_sub_pow_le {k N m : ℕ} {p : ℝ}
    (hN : 1 ≤ N) (hm : m ≤ N) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hk : 2 * (k : ℝ) ≤ p * N) (hdev : |((m : ℝ) / N) - p| ≤ p / 2) :
    |(m.descFactorial k : ℝ) / (N.descFactorial k : ℝ) - p ^ k -
        (k : ℝ) * ((m : ℝ) / N - p) * p ^ (k - 1)| ≤
      2 * (k : ℝ) ^ 2 * (3 / 2 : ℝ) ^ k *
        (p ^ (k - 1) / N + ((m : ℝ) / N - p) ^ 2 * p ^ (k - 2)) := by
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · interval_cases k
    · simp
    · simp only [Nat.descFactorial_one, Nat.cast_one, pow_one, Nat.sub_self, pow_zero, mul_one,
        one_mul]
      rw [show (m : ℝ) / N - p - ((m : ℝ) / N - p) = 0 by ring, abs_zero]
      positivity
  · have hN_pos : (0 : ℝ) < N := by positivity
    have hkN : 2 * k ≤ N := by
      have : 2 * (k : ℝ) ≤ N := hk.trans (mul_le_of_le_one_left hN_pos.le hp1)
      exact_mod_cast this
    have hkm : k ≤ m := by
      have h1 : p / 2 ≤ (m : ℝ) / N := by linarith [(abs_le.mp hdev).1]
      have hmul := mul_le_mul_of_nonneg_right h1 hN_pos.le
      rw [div_mul_cancel₀ _ hN_pos.ne'] at hmul
      exact_mod_cast (by linarith : (k : ℝ) ≤ m)
    have hprod_eq : (m.descFactorial k : ℝ) / (N.descFactorial k : ℝ) =
        ∏ j ∈ Finset.range k, (((m : ℝ) - j) / ((N : ℝ) - j)) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, Nat.cast_prod,
        Nat.cast_prod, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      rw [Nat.cast_sub (hjk.le.trans hkm), Nat.cast_sub (hjk.le.trans (by omega : k ≤ N))]
    set t : ℝ := (m : ℝ) / N
    have hp1_prod := abs_pow_sub_prod_range_le hN hm hp1 hk hdev k le_rfl
    have ht_le : t ≤ (3 / 2 : ℝ) * p := by
      have := (abs_le.mp hdev).2; dsimp only [t]; linarith
    have hp1_bound : |∏ j ∈ Finset.range k, (((m : ℝ) - j) / ((N : ℝ) - j)) - t ^ k| ≤
        2 * (k : ℝ) ^ 2 * (3 / 2 : ℝ) ^ k * (p ^ (k - 1) / N) := by
      rw [abs_sub_comm]
      refine hp1_prod.trans ?_
      have ht_pow : t ^ (k - 1) ≤ (3 / 2 : ℝ) ^ (k - 1) * p ^ (k - 1) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) ht_le _
      have hpow_le : (3 / 2 : ℝ) ^ (k - 1) ≤ (3 / 2 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      calc (k : ℝ) * (2 * (k : ℝ) / N) * t ^ (k - 1)
          = 2 * (k : ℝ) ^ 2 / N * t ^ (k - 1) := by ring
        _ ≤ 2 * (k : ℝ) ^ 2 / N * ((3 / 2 : ℝ) ^ (k - 1) * p ^ (k - 1)) :=
            mul_le_mul_of_nonneg_left ht_pow (by positivity)
        _ ≤ 2 * (k : ℝ) ^ 2 / N * ((3 / 2 : ℝ) ^ k * p ^ (k - 1)) := by gcongr
        _ = 2 * (k : ℝ) ^ 2 * (3 / 2 : ℝ) ^ k * (p ^ (k - 1) / N) := by ring
    have hp2_bound := abs_pow_taylor_sub_le hp0 hdev k hk2
    have htri : |∏ j ∈ Finset.range k, (((m : ℝ) - j) / ((N : ℝ) - j)) - p ^ k -
        (k : ℝ) * (t - p) * p ^ (k - 1)| ≤
        |∏ j ∈ Finset.range k, (((m : ℝ) - j) / ((N : ℝ) - j)) - t ^ k| +
          |t ^ k - p ^ k - (k : ℝ) * (t - p) * p ^ (k - 1)| := by
      rw [show (∏ j ∈ Finset.range k, (((m : ℝ) - j) / ((N : ℝ) - j)) - p ^ k -
          (k : ℝ) * (t - p) * p ^ (k - 1)) =
          (∏ j ∈ Finset.range k, (((m : ℝ) - j) / ((N : ℝ) - j)) - t ^ k) +
            (t ^ k - p ^ k - (k : ℝ) * (t - p) * p ^ (k - 1)) by ring]
      exact abs_add_le _ _
    rw [hprod_eq]
    refine htri.trans ?_
    have hp2_le : (k : ℝ) ^ 2 * (3 / 2 : ℝ) ^ k * ((t - p) ^ 2 * p ^ (k - 2)) ≤
        2 * (k : ℝ) ^ 2 * (3 / 2 : ℝ) ^ k * ((t - p) ^ 2 * p ^ (k - 2)) := by
      have hnn : 0 ≤ (k : ℝ) ^ 2 * (3 / 2 : ℝ) ^ k * ((t - p) ^ 2 * p ^ (k - 2)) := by positivity
      linarith
    linarith [hp1_bound, hp2_bound, hp2_le]

/-- Non-asymptotic Taylor estimate for `H.uniformMean m` around `p ^ k * H.edgeWeightSum`. -/
theorem uniformMean_sub_pow_edgeWeightSum_le {k m : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) {p : ℝ} (hV : 1 ≤ Fintype.card V)
    (hm : m ≤ Fintype.card V) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hk : 2 * (k : ℝ) ≤ p * Fintype.card V)
    (hdev : |((m : ℝ) / Fintype.card V) - p| ≤ p / 2) :
    |H.uniformMean m - p ^ k * H.edgeWeightSum -
        (k : ℝ) * ((m : ℝ) / Fintype.card V - p) * p ^ (k - 1) * H.edgeWeightSum| ≤
      2 * (k : ℝ) ^ 2 * (3 / 2 : ℝ) ^ k *
        (p ^ (k - 1) / Fintype.card V +
          ((m : ℝ) / Fintype.card V - p) ^ 2 * p ^ (k - 2)) *
        H.edgeWeightSum := by
  rw [H.uniformMean_eq hm]
  have hid : (m.descFactorial k : ℝ) / ((Fintype.card V).descFactorial k : ℝ) * H.edgeWeightSum -
      p ^ k * H.edgeWeightSum -
      (k : ℝ) * ((m : ℝ) / Fintype.card V - p) * p ^ (k - 1) * H.edgeWeightSum =
      ((m.descFactorial k : ℝ) / ((Fintype.card V).descFactorial k : ℝ) - p ^ k -
        (k : ℝ) * ((m : ℝ) / Fintype.card V - p) * p ^ (k - 1)) * H.edgeWeightSum := by ring
  rw [hid, abs_mul, abs_of_nonneg H.edgeWeightSum_nonneg]
  exact mul_le_mul_of_nonneg_right
    (descFactorial_div_descFactorial_sub_pow_le hV hm hp0 hp1 hk hdev) H.edgeWeightSum_nonneg

/-- **Expectation asymptotics for `m_η` (`eq:mdev`, `irreg.tex` lines 1258–1266)**: when
`m N` approximates `(1 + η N * δ N / k) * p N * N` within `± 1`, with `|η N| ≤ 1`,
`0 < p N ≤ 1 / 2`, `δ N → 0`, and `(p N * N)⁻¹ = o(δ N)`, we have
`L^{H_N}(m N) = (1 + η N * δ N) * p N ^ k * e(H_N) + o(δ N * p N ^ k * e(H_N))`. -/
theorem uniformMean_mEta_asymp {k : ℕ} (hk : 1 ≤ k) {V : ℕ → Type*}
    [∀ N, Fintype (V N)] (hcard : ∀ N, Fintype.card (V N) = N)
    (H : ∀ N, WeightedUniformHypergraph k (V N)) {p : ℕ → unitInterval}
    (hp_pos : ∀ᶠ N in atTop, 0 < (p N : ℝ))
    (hp_le : ∀ᶠ N in atTop, (p N : ℝ) ≤ 1 / 2)
    {δ η : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hpN : (fun N ↦ ((p N : ℝ) * N)⁻¹) =o[atTop] δ)
    (hη : ∀ᶠ N in atTop, |η N| ≤ 1) {m : ℕ → ℕ}
    (hm : ∀ᶠ N in atTop,
      |(m N : ℝ) - (1 + η N * δ N / k) * (p N : ℝ) * N| ≤ 1) :
    (fun N ↦ (H N).uniformMean (m N) -
        (1 + η N * δ N) * (p N : ℝ) ^ k * (H N).edgeWeightSum) =o[atTop]
      fun N ↦ δ N * (p N : ℝ) ^ k * (H N).edgeWeightSum := by
  have hpN_lim : Tendsto (fun N ↦ ((p N : ℝ) * N)⁻¹) atTop (𝓝 0) :=
    hpN.trans_tendsto hδ
  have hpN_big : ∀ᶠ N in atTop, 2 * (k : ℝ) ≤ (p N : ℝ) * N := by
    have h_inv_lt : ∀ᶠ N in atTop, ((p N : ℝ) * N)⁻¹ < (2 * (k : ℝ))⁻¹ :=
      hpN_lim.eventually (gt_mem_nhds (by positivity : 0 < (2 * (k : ℝ))⁻¹))
    filter_upwards [hp_pos, eventually_ge_atTop 1, h_inv_lt] with N hp0 hN1 hlt
    have hprod_pos : 0 < (p N : ℝ) * N := mul_pos hp0 (by positivity)
    exact (inv_lt_inv₀ hprod_pos (by positivity)).mp hlt |>.le
  let α : ℕ → ℝ := fun N ↦ |δ N| / k + ((p N : ℝ) * N)⁻¹
  have hα_lim : Tendsto α atTop (𝓝 0) := by
    have h1 : Tendsto (fun N ↦ |δ N| / k) atTop (𝓝 0) := by
      simpa using (hδ.abs.div_const (k : ℝ))
    simpa [α] using h1.add hpN_lim
  have hα_bigO : α =O[atTop] δ := by
    have h1 : (fun N ↦ |δ N| / k) =O[atTop] δ := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨(k : ℝ)⁻¹, Eventually.of_forall fun N ↦ ?_⟩
      simp only [Real.norm_eq_abs, abs_div, abs_abs, Nat.abs_cast]
      rw [div_eq_mul_inv, mul_comm]
    exact h1.add hpN.isBigO
  have hα2_o : (fun N ↦ α N ^ 2) =o[atTop] δ := by
    have := ((Asymptotics.isLittleO_one_iff ℝ).mpr hα_lim).mul_isBigO hα_bigO
    simpa only [sq, one_mul] using this
  let C : ℝ := 2 * (k : ℝ) ^ 2 * (3 / 2 : ℝ) ^ k
  let β : ℕ → ℝ := fun N ↦ (C + k) * ((p N : ℝ) * N)⁻¹ + C * α N ^ 2
  have hβ_o : β =o[atTop] δ :=
    (hpN.const_mul_left (C + k)).add (hα2_o.const_mul_left C)
  have hbound : ∀ᶠ N in atTop,
      |(H N).uniformMean (m N) - (1 + η N * δ N) * (p N : ℝ) ^ k * (H N).edgeWeightSum| ≤
        β N * ((p N : ℝ) ^ k * (H N).edgeWeightSum) := by
    filter_upwards [eventually_ge_atTop 4, hp_pos, hp_le, hpN_big, hη, hm,
      hα_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
      N hN4 hp0 hp_half h2k hηN hmN hα_half
    have hN_pos : (0 : ℝ) < N := by positivity
    have hV1 : 1 ≤ Fintype.card (V N) := by rw [hcard N]; omega
    have hdev_α : |((m N : ℝ) / N) - (p N : ℝ)| ≤ α N * (p N : ℝ) := by
      set err : ℝ := (m N : ℝ) - (1 + η N * δ N / k) * (p N : ℝ) * N
      have herr : |err| ≤ 1 := hmN
      have hrew : ((m N : ℝ) / N) - (p N : ℝ) =
          (η N * δ N / k) * (p N : ℝ) + err / N := by
        dsimp only [err]; field_simp [hN_pos.ne']; ring
      rw [hrew]
      refine (abs_add_le _ _).trans ?_
      have h1 : |(η N * δ N / k) * (p N : ℝ)| ≤ (|δ N| / k) * (p N : ℝ) := by
        rw [abs_mul, abs_of_pos hp0, abs_div, abs_mul, Nat.abs_cast]
        gcongr
        calc |η N| * |δ N| ≤ 1 * |δ N| := mul_le_mul_of_nonneg_right hηN (abs_nonneg _)
          _ = |δ N| := one_mul _
      have h2 : |err / N| ≤ ((p N : ℝ) * N)⁻¹ * (p N : ℝ) := by
        rw [abs_div, abs_of_pos hN_pos, show ((p N : ℝ) * N)⁻¹ * (p N : ℝ) = 1 / N by
          field_simp [hp0.ne', hN_pos.ne']]
        exact div_le_div_of_nonneg_right herr hN_pos.le
      dsimp only [α]; linarith
    have hdev_half : |((m N : ℝ) / N) - (p N : ℝ)| ≤ (p N : ℝ) / 2 :=
      hdev_α.trans (by nlinarith [hp0.le])
    have hm_le_V : m N ≤ Fintype.card (V N) := by
      rw [hcard N]
      have h1 : (m N : ℝ) / N ≤ (3 / 2 : ℝ) * (p N : ℝ) := by linarith [(abs_le.mp hdev_half).2]
      have h2 : (m N : ℝ) / N ≤ 1 := h1.trans (by linarith)
      exact_mod_cast (div_le_one hN_pos).mp h2
    have hlin_err : |(k : ℝ) * (((m N : ℝ) / N - (p N : ℝ)) -
        η N * δ N / k * (p N : ℝ)) * (p N : ℝ) ^ (k - 1) * (H N).edgeWeightSum| ≤
        (k : ℝ) * ((p N : ℝ) * N)⁻¹ * ((p N : ℝ) ^ k * (H N).edgeWeightSum) := by
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      have hid1 : (m N : ℝ) / N - (p N : ℝ) - η N * δ N / k * (p N : ℝ) =
          ((m N : ℝ) - (1 + η N * δ N / k) * (p N : ℝ) * N) / N := by
        field_simp [hN_pos.ne']; ring
      have hp_pow : (p N : ℝ) ^ k = (p N : ℝ) * (p N : ℝ) ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
      rw [hid1, abs_mul, abs_mul, abs_mul, abs_of_nonneg (H N).edgeWeightSum_nonneg,
        abs_of_nonneg (pow_nonneg hp0.le _), abs_of_nonneg (by positivity : (0 : ℝ) ≤ k),
        abs_div, abs_of_pos hN_pos]
      have hmul : |(m N : ℝ) - (1 + η N * δ N / k) * (p N : ℝ) * N| / N ≤ 1 / N :=
        div_le_div_of_nonneg_right hmN hN_pos.le
      calc (k : ℝ) * (|(m N : ℝ) - (1 + η N * δ N / k) * (p N : ℝ) * N| / N) *
            (p N : ℝ) ^ (k - 1) * (H N).edgeWeightSum
          ≤ (k : ℝ) * (1 / N) * (p N : ℝ) ^ (k - 1) * (H N).edgeWeightSum := by
            gcongr; exact (H N).edgeWeightSum_nonneg
        _ = (k : ℝ) * ((p N : ℝ) * N)⁻¹ * ((p N : ℝ) ^ k * (H N).edgeWeightSum) := by
            rw [hp_pow]; field_simp [hp0.ne', hN_pos.ne']
    have hmain_id :
        (H N).uniformMean (m N) - (1 + η N * δ N) * (p N : ℝ) ^ k * (H N).edgeWeightSum =
        ((H N).uniformMean (m N) - (p N : ℝ) ^ k * (H N).edgeWeightSum -
          (k : ℝ) * ((m N : ℝ) / N - (p N : ℝ)) * (p N : ℝ) ^ (k - 1) * (H N).edgeWeightSum) +
          (k : ℝ) * (((m N : ℝ) / N - (p N : ℝ)) - η N * δ N / k * (p N : ℝ)) *
            (p N : ℝ) ^ (k - 1) * (H N).edgeWeightSum := by
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      have hp_pow : (p N : ℝ) ^ k = (p N : ℝ) * (p N : ℝ) ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
      rw [hp_pow]; field_simp [hk_ne]; ring
    rw [hmain_id]
    refine (abs_add_le _ _).trans ?_
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have h1 : (H N).uniformMean (m N) - (p N : ℝ) ^ 1 * (H N).edgeWeightSum -
          (1 : ℕ) * ((m N : ℝ) / N - (p N : ℝ)) * (p N : ℝ) ^ (1 - 1) *
            (H N).edgeWeightSum = 0 := by
        rw [(H N).uniformMean_eq hm_le_V, hcard N]
        simp; ring
      rw [h1, abs_zero, zero_add]
      refine hlin_err.trans ?_
      have hle_b : (1 : ℝ) * ((p N : ℝ) * N)⁻¹ ≤ β N := by
        have hinv_nn : 0 ≤ ((p N : ℝ) * N)⁻¹ := by positivity
        dsimp only [β, C]; nlinarith [sq_nonneg (α N)]
      exact mul_le_mul_of_nonneg_right (by simpa using hle_b)
        (mul_nonneg (pow_nonneg hp0.le _) (H N).edgeWeightSum_nonneg)
    · have htaylor := uniformMean_sub_pow_edgeWeightSum_le (H N) hV1 hm_le_V hp0.le
        (hp_half.trans (by norm_num)) (by simpa [hcard N] using h2k)
        (by simpa [hcard N] using hdev_half)
      rw [hcard N] at htaylor
      have hp_k1 : (p N : ℝ) ^ (k - 1) / N = ((p N : ℝ) * N)⁻¹ * (p N : ℝ) ^ k := by
        have hp_pow : (p N : ℝ) ^ k = (p N : ℝ) * (p N : ℝ) ^ (k - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
        rw [hp_pow]; field_simp [hp0.ne', hN_pos.ne']
      have hp_k2 : ((m N : ℝ) / N - (p N : ℝ)) ^ 2 * (p N : ℝ) ^ (k - 2) ≤
          α N ^ 2 * (p N : ℝ) ^ k := by
        have hsq : ((m N : ℝ) / N - (p N : ℝ)) ^ 2 ≤ (α N * (p N : ℝ)) ^ 2 := by
          rw [← sq_abs ((m N : ℝ) / N - (p N : ℝ))]
          exact pow_le_pow_left₀ (abs_nonneg _) hdev_α 2
        have hp_pow2 : (p N : ℝ) ^ k = (p N : ℝ) ^ 2 * (p N : ℝ) ^ (k - 2) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 2 ≤ k), pow_add, mul_comm]
        calc ((m N : ℝ) / N - (p N : ℝ)) ^ 2 * (p N : ℝ) ^ (k - 2)
            ≤ (α N * (p N : ℝ)) ^ 2 * (p N : ℝ) ^ (k - 2) :=
              mul_le_mul_of_nonneg_right hsq (pow_nonneg hp0.le _)
          _ = α N ^ 2 * (p N : ℝ) ^ k := by rw [hp_pow2]; ring
      have hterm1 : C * ((p N : ℝ) ^ (k - 1) / N +
          ((m N : ℝ) / N - (p N : ℝ)) ^ 2 * (p N : ℝ) ^ (k - 2)) * (H N).edgeWeightSum ≤
          (C * ((p N : ℝ) * N)⁻¹ + C * α N ^ 2) * ((p N : ℝ) ^ k * (H N).edgeWeightSum) := by
        have hC_nn : 0 ≤ C := by positivity
        have hsum : (p N : ℝ) ^ (k - 1) / N +
            ((m N : ℝ) / N - (p N : ℝ)) ^ 2 * (p N : ℝ) ^ (k - 2) ≤
            (((p N : ℝ) * N)⁻¹ + α N ^ 2) * (p N : ℝ) ^ k := by
          rw [hp_k1]; linarith
        calc C * ((p N : ℝ) ^ (k - 1) / N +
              ((m N : ℝ) / N - (p N : ℝ)) ^ 2 * (p N : ℝ) ^ (k - 2)) * (H N).edgeWeightSum
            ≤ C * ((((p N : ℝ) * N)⁻¹ + α N ^ 2) * (p N : ℝ) ^ k) * (H N).edgeWeightSum :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hC_nn)
                (H N).edgeWeightSum_nonneg
          _ = (C * ((p N : ℝ) * N)⁻¹ + C * α N ^ 2) * ((p N : ℝ) ^ k * (H N).edgeWeightSum) := by
              ring
      calc |((H N).uniformMean (m N) - (p N : ℝ) ^ k * (H N).edgeWeightSum -
              (k : ℝ) * ((m N : ℝ) / N - (p N : ℝ)) * (p N : ℝ) ^ (k - 1) * (H N).edgeWeightSum)| +
            |(k : ℝ) * (((m N : ℝ) / N - (p N : ℝ)) - η N * δ N / k * (p N : ℝ)) *
              (p N : ℝ) ^ (k - 1) * (H N).edgeWeightSum|
          ≤ (C * ((p N : ℝ) * N)⁻¹ + C * α N ^ 2) * ((p N : ℝ) ^ k * (H N).edgeWeightSum) +
              (k : ℝ) * ((p N : ℝ) * N)⁻¹ * ((p N : ℝ) ^ k * (H N).edgeWeightSum) :=
            add_le_add (htaylor.trans hterm1) hlin_err
        _ = β N * ((p N : ℝ) ^ k * (H N).edgeWeightSum) := by dsimp only [β]; ring
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Asymptotics.isLittleO_iff.mp hβ_o hc, hbound, hp_pos] with N hβN hbN hp0
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hβN ⊢
  have hrew : |δ N * (p N : ℝ) ^ k * (H N).edgeWeightSum| =
      |δ N| * ((p N : ℝ) ^ k * (H N).edgeWeightSum) := by
    rw [mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hp0.le _)
      (H N).edgeWeightSum_nonneg)]
  rw [hrew, ← mul_assoc]
  exact hbN.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hβN)
    (mul_nonneg (pow_nonneg hp0.le _) (H N).edgeWeightSum_nonneg))

end ExpectationAsymptotics

/-! ### 5. Standardized Binomial Central Limit Theorem -/

section BinomialCLT

/-- **Binomial central limit theorem**: if `N * p N * (1 - p N) → ∞`, then the standardized
binomial distribution `(m - N * p N) / √(N * p N * (1 - p N))` converges in distribution to
`gaussianReal 0 1`. -/
theorem tendstoInDistribution_binomial_std {p : ℕ → unitInterval}
    (hv : Tendsto (fun N : ℕ ↦ (N : ℝ) * (p N : ℝ) * (1 - (p N : ℝ))) atTop atTop) :
    TendstoInDistribution
      (fun (N : ℕ) (m : ℕ) ↦ ((m : ℝ) - (N : ℝ) * (p N : ℝ)) /
        Real.sqrt ((N : ℝ) * (p N : ℝ) * (1 - (p N : ℝ))))
      atTop id (fun N : ℕ ↦ ProbabilityTheory.binomial N (p N)) (gaussianReal 0 1) := by
  let q : (N : ℕ) → Fin N → unitInterval := fun N _ ↦ p N
  have hv' : Tendsto (fun N ↦ ∑ i : Fin N, (q N i : ℝ) * (1 - (q N i : ℝ))) atTop atTop := by
    simpa [q, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc] using hv
  have hclt :=
    ProbabilityTheory.tendstoInDistribution_poissonBinomialMeasure_of_tendsto_variance hv'
  simpa [q, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc,
    TauCeti.Probability.poissonBinomialMeasure_const, Fintype.card_fin] using hclt

end BinomialCLT

/-! ### 6. Monotonicity of `inducedCount` in the Uniform `m`-Subset Model -/

section UniformSubsetMonotonicity

/-- Induced edge-weight count `H.inducedCount` is monotone with respect to subset inclusion. -/
theorem WeightedUniformHypergraph.inducedCount_mono {k : ℕ} {V : Type*} [Finite V]
    (H : WeightedUniformHypergraph k V) {S₁ S₂ : Set V} (hS : S₁ ⊆ S₂) :
    H.inducedCount S₁ ≤ H.inducedCount S₂ := by
  let _ := Fintype.ofFinite V
  rw [H.inducedCount_def, H.inducedCount_def]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  by_cases he : (e : Set V) ⊆ S₁
  · rw [Set.indicator_of_mem he, Set.indicator_of_mem (he.trans hS)]
  · rw [Set.indicator_of_notMem he]
    exact Set.indicator_nonneg (fun _ _ ↦ H.weight_nonneg e) S₂

private lemma orderingPrefix_subset_of_le {V : Type*} [Fintype V] (ω : VertexOrdering V)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    (orderingPrefix ω m₁ : Set V) ⊆ (orderingPrefix ω m₂ : Set V) := by
  intro x hx
  simp only [Finset.mem_coe, mem_orderingPrefix_iff] at hx ⊢
  obtain ⟨j, hj, rfl⟩ := hx
  exact ⟨j, hj.trans_le hm, rfl⟩

/-- Monotonicity of upper-tail probabilities for `inducedCount` under `uniformSubsetMeasure`:
for `m₁ ≤ m₂ ≤ |V|`,
`(uniformSubsetMeasure V m₁).real {S | c ≤ H.inducedCount S} ≤
  (uniformSubsetMeasure V m₂).real {S | c ≤ H.inducedCount S}`. -/
theorem uniformSubsetMeasure_inducedCount_ge_mono {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (hm₂ : m₂ ≤ Fintype.card V) (c : ℝ) :
    (uniformSubsetMeasure V m₁).real {S | c ≤ H.inducedCount S} ≤
      (uniformSubsetMeasure V m₂).real {S | c ≤ H.inducedCount S} := by
  let E : Set (Set V) := {S | c ≤ H.inducedCount S}
  have hE : MeasurableSet E := E.toFinite.measurableSet
  rw [← map_orderingPrefix_uniformOrderingMeasure (hm.trans hm₂),
    ← map_orderingPrefix_uniformOrderingMeasure hm₂,
    map_measureReal_apply Measurable.of_discrete hE,
    map_measureReal_apply Measurable.of_discrete hE]
  refine measureReal_mono (fun ω hω ↦ ?_)
  exact hω.trans (H.inducedCount_mono (orderingPrefix_subset_of_le ω hm))

/-- Antitonicity of lower-tail probabilities for `inducedCount` under `uniformSubsetMeasure`:
for `m₁ ≤ m₂ ≤ |V|`,
`(uniformSubsetMeasure V m₂).real {S | H.inducedCount S ≤ c} ≤
  (uniformSubsetMeasure V m₁).real {S | H.inducedCount S ≤ c}`. -/
theorem uniformSubsetMeasure_inducedCount_le_antitone {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (hm₂ : m₂ ≤ Fintype.card V) (c : ℝ) :
    (uniformSubsetMeasure V m₂).real {S | H.inducedCount S ≤ c} ≤
      (uniformSubsetMeasure V m₁).real {S | H.inducedCount S ≤ c} := by
  let E : Set (Set V) := {S | H.inducedCount S ≤ c}
  have hE : MeasurableSet E := E.toFinite.measurableSet
  rw [← map_orderingPrefix_uniformOrderingMeasure hm₂,
    ← map_orderingPrefix_uniformOrderingMeasure (hm.trans hm₂),
    map_measureReal_apply Measurable.of_discrete hE,
    map_measureReal_apply Measurable.of_discrete hE]
  refine measureReal_mono (fun ω hω ↦ ?_)
  exact (H.inducedCount_mono (orderingPrefix_subset_of_le ω hm)).trans hω

end UniformSubsetMonotonicity

end Papers.arxiv_2012_09280
