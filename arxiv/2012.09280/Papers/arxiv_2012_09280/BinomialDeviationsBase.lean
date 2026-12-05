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
public import Papers.arxiv_2012_09280.BinomialTail
public import Papers.arxiv_2012_09280.UniformMain

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binomial Subset Moderate Deviations: Asymptotic Bridges & Cost Helpers

Auxiliary definitions, hypergraph parameter bounds, cost-function identities, and unified
`m_η`-sequence asymptotics supporting Theorem 1.1 (`\label{thm:pworld}`, Section 8) of
Griffiths–Koch–Secco (`arXiv:2012.09280`).

## Main declarations

- `Papers.«arxiv-2012.09280».etaStar`, `etaCirc`, `rateB`, `costBin`, `costUnif`, `costB`
- `Papers.«arxiv-2012.09280».tailEvent`, `termMass`
- `Papers.«arxiv-2012.09280».delta_tendsto_zero`
- `Papers.«arxiv-2012.09280».hypergraph_param_bounds`
- `Papers.«arxiv-2012.09280».log_isLittleO_rateB`, `rateB_tendsto_atTop`
- `Papers.«arxiv-2012.09280».mEta_seq_bounds`
- `Papers.«arxiv-2012.09280».mEta_binomial_log_error`
- `Papers.«arxiv-2012.09280».mEta_uniformDev_tail_asymp`

## Source correspondence

`irreg.tex`:
- Sec. 8 (`\label{sec:pworld}`, lines 1237–1270): optimal shift `η*`, cutoff `η°`, and unified
  binomial + uniform-model log-probability estimates along sequences `m_η`.

## Formalization notes

None for this module.
-/

public section

namespace Papers.arxiv_2012_09280

open Filter MeasureTheory ProbabilityTheory TauCeti Asymptotics
open scoped ENNReal Finset NNReal Topology

/-! ### 1. Asymptotic Bridges, Hypergraph Parameter Bounds, and Cost Identities -/

section AsymptoticsAndParams

/-- Optimal variance-splitting shift $\eta^* = \bar{d}^2 / (\bar{d}^2 + \sigma^2)$ balancing the
binomial-size and uniform-model moderate-deviation costs in Section 8. -/
noncomputable def etaStar {k : ℕ}
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N)) (N : ℕ) : ℝ :=
  (H N).avgDegree ^ 2 / ((H N).avgDegree ^ 2 + (H N).degreeVariance)

/-- Regime-cutoff shift $\eta^\circ = \sqrt{\eta^*}$ where the binomial-size cost alone matches the
total rate `rateB`. -/
noncomputable def etaCirc {k : ℕ}
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N)) (N : ℕ) : ℝ :=
  Real.sqrt (etaStar H N)

/-- Binomial-model moderate-deviation rate exponent from Theorem 1.1 (`thm:pworld`). -/
noncomputable def rateB (k : ℕ)
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N)) (p : ℕ → unitInterval)
    (δ : ℕ → ℝ) (N : ℕ) : ℝ :=
  (δ N) ^ 2 * (p N : ℝ) * (H N).edgeWeightSum ^ 2 /
    (2 * (1 - (p N : ℝ)) * ((H N).avgDegree ^ 2 + (H N).degreeVariance) * N)

theorem rateB_def (k : ℕ) (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (p : ℕ → unitInterval) (δ : ℕ → ℝ) (N : ℕ) :
    rateB k H p δ N = (δ N) ^ 2 * (p N : ℝ) * (H N).edgeWeightSum ^ 2 /
      (2 * (1 - (p N : ℝ)) * ((H N).avgDegree ^ 2 + (H N).degreeVariance) * N) := by
  dsimp only [rateB]

/-- Binomial subset-size deviation cost at shift parameter $\eta$. -/
noncomputable def costBin (k : ℕ) (p : ℕ → unitInterval) (δ : ℕ → ℝ)
    (N : ℕ) (η : ℝ) : ℝ :=
  η ^ 2 * (δ N) ^ 2 * (p N : ℝ) * N / (2 * (1 - (p N : ℝ)) * (k : ℝ) ^ 2)

theorem costBin_def (k : ℕ) (p : ℕ → unitInterval) (δ : ℕ → ℝ) (N : ℕ) (η : ℝ) :
    costBin k p δ N η =
      η ^ 2 * (δ N) ^ 2 * (p N : ℝ) * N / (2 * (1 - (p N : ℝ)) * (k : ℝ) ^ 2) := by
  dsimp only [costBin]

/-- Conditional uniform-model deviation cost at shift parameter $\eta$. -/
noncomputable def costUnif (k : ℕ)
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N)) (p : ℕ → unitInterval)
    (δ : ℕ → ℝ) (N : ℕ) (η : ℝ) : ℝ :=
  (1 - η) ^ 2 * (δ N) ^ 2 * (p N : ℝ) * (H N).edgeWeightSum ^ 2 /
    (2 * (1 - (p N : ℝ)) * (H N).degreeVariance * N)

/-- Total moderate-deviation cost `costBin + costUnif` at shift parameter $\eta$. -/
noncomputable def costB (k : ℕ)
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N)) (p : ℕ → unitInterval)
    (δ : ℕ → ℝ) (N : ℕ) (η : ℝ) : ℝ :=
  costBin k p δ N η + costUnif k H p δ N η

theorem costB_def (k : ℕ) (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (p : ℕ → unitInterval) (δ : ℕ → ℝ) (N : ℕ) (η : ℝ) :
    costB k H p δ N η = costBin k p δ N η + costUnif k H p δ N η := by
  dsimp only [costB]

/-- Signed moderate-deviation tail event `{B | δ_N p^k e(H_N) ≤ s * D^{H_N}(B)}`. -/
noncomputable def tailEvent {k : ℕ}
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N)) (p : ℕ → unitInterval)
    (δ : ℕ → ℝ) (s : ℝ) (N : ℕ) : Set (Set (Fin N)) :=
  {B : Set (Fin N) | δ N * (p N : ℝ) ^ k * (H N).edgeWeightSum ≤ s * (H N).bernoulliDev (p N) B}

theorem tailEvent_def {k : ℕ} (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (p : ℕ → unitInterval) (δ : ℕ → ℝ) (s : ℝ) (N : ℕ) :
    tailEvent H p δ s N =
      {B : Set (Fin N) |
        δ N * (p N : ℝ) ^ k * (H N).edgeWeightSum ≤ s * (H N).bernoulliDev (p N) B} := by
  dsimp only [tailEvent]

/-- Summand `P(|B_p| = m) * P(B_m ∈ tailEvent)` in the binomial mixture decomposition (`eq:mtop`).
-/
noncomputable def termMass {k : ℕ}
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N)) (p : ℕ → unitInterval)
    (δ : ℕ → ℝ) (s : ℝ) (N m : ℕ) : ℝ :=
  (ProbabilityTheory.binomial N (p N)).real {m} *
    (uniformSubsetMeasure (Fin N) m).real (tailEvent H p δ s N)

theorem termMass_def {k : ℕ} (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (p : ℕ → unitInterval) (δ : ℕ → ℝ) (s : ℝ) (N m : ℕ) :
    termMass H p δ s N m =
      (ProbabilityTheory.binomial N (p N)).real {m} *
        (uniformSubsetMeasure (Fin N) m).real (tailEvent H p δ s N) := by
  dsimp only [termMass]

theorem delta_tendsto_zero {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    (p : ℕ → unitInterval) (δ : ℕ → ℝ)
    (hδ_ub : δ =o[atTop] fun N ↦ (p N : ℝ) ^ (((k : ℝ) - r) / (2 * ((r : ℝ) - 1)))) :
    Tendsto δ atTop (𝓝 0) := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hrk' : (r : ℝ) ≤ k := by exact_mod_cast hrk
  have hexp : 0 ≤ ((k : ℝ) - r) / (2 * ((r : ℝ) - 1)) := by
    exact div_nonneg (by linarith) (by linarith)
  have hO : (fun N : ℕ ↦ (p N : ℝ) ^ (((k : ℝ) - r) / (2 * ((r : ℝ) - 1)))) =O[atTop]
      fun _ ↦ (1 : ℝ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Eventually.of_forall fun N ↦ ?_⟩
    have hle : (p N : ℝ) ^ (((k : ℝ) - r) / (2 * ((r : ℝ) - 1))) ≤ 1 :=
      Real.rpow_le_one (p N).2.1 (p N).2.2 hexp
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (p N).2.1 _),
      Real.norm_eq_abs, abs_one, one_mul]
    exact hle
  exact (Asymptotics.isLittleO_one_iff ℝ).mp (hδ_ub.trans_isBigO hO)

private lemma log_div_N_rpow_isLittleO_p {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    (p : ℕ → unitInterval) (hp_pos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ)) (δ : ℕ → ℝ)
    (hδ_lb : (fun N : ℕ ↦ Real.sqrt (Real.log N / ((p N : ℝ) * N))) =o[atTop] δ)
    (hδ_ub : δ =o[atTop] fun N ↦ (p N : ℝ) ^ (((k : ℝ) - r) / (2 * ((r : ℝ) - 1)))) :
    (fun N : ℕ ↦ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1))) =o[atTop]
      fun N ↦ (p N : ℝ) := by
  have hk2 : 2 ≤ k := hr.trans hrk
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  let α : ℝ := ((r : ℝ) - 1) / ((k : ℝ) - 1)
  let β : ℝ := ((k : ℝ) - r) / (2 * ((r : ℝ) - 1))
  have hα_pos : 0 < α := div_pos hr1 hk1
  have hcomp := hδ_lb.trans hδ_ub
  have hlog_ge1 : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    tendsto_atTop.mp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 1
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let η : ℝ := ε ^ (1 / (2 * α))
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hε _
  filter_upwards [Asymptotics.isLittleO_iff.mp hcomp hη_pos, hp_pos, hlog_ge1,
    eventually_ge_atTop 1] with N hN hp0 hlog _
  have hN_pos : (0 : ℝ) < N := by positivity
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := by linarith
  have hp_β_nn : 0 ≤ (p N : ℝ) ^ β := Real.rpow_nonneg hp0.le _
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg hp_β_nn] at hN
  have hsq : Real.log (N : ℝ) / ((p N : ℝ) * N) ≤ η ^ 2 * (p N : ℝ) ^ (2 * β) := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hN 2
    rw [Real.sq_sqrt (by positivity), mul_pow, ← Real.rpow_natCast ((p N : ℝ) ^ β) 2,
      ← Real.rpow_mul hp0.le, mul_comm β] at h1
    exact h1
  have hmul : Real.log (N : ℝ) / N ≤ η ^ 2 * (p N : ℝ) ^ (α⁻¹) := by
    have h1 := mul_le_mul_of_nonneg_right hsq hp0.le
    have hlhs : Real.log (N : ℝ) / ((p N : ℝ) * N) * (p N : ℝ) = Real.log (N : ℝ) / N := by
      field_simp [hp0.ne', hN_pos.ne']
    have hrhs : η ^ 2 * (p N : ℝ) ^ (2 * β) * (p N : ℝ) = η ^ 2 * (p N : ℝ) ^ (α⁻¹) := by
      have hexp_eq : 2 * β + 1 = α⁻¹ := by
        dsimp only [α, β]; field_simp [hr1.ne', hk1.ne']; ring
      rw [mul_assoc, ← Real.rpow_add_one hp0.ne', hexp_eq]
    rw [hlhs, hrhs] at h1; exact h1
  have hrpow := Real.rpow_le_rpow (by positivity) hmul hα_pos.le
  have hη_eq : (η ^ 2) ^ α = ε := by
    dsimp only [η]
    rw [← Real.rpow_two, ← Real.rpow_mul hε.le, ← Real.rpow_mul hε.le,
      show 1 / (2 * α) * 2 * α = 1 by field_simp [hα_pos.ne'], Real.rpow_one]
  rw [Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg hp0.le _), hη_eq,
    ← Real.rpow_mul hp0.le, inv_mul_cancel₀ hα_pos.ne', Real.rpow_one] at hrpow
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
    Real.norm_eq_abs, abs_of_pos hp0]
  exact hrpow

private lemma inv_p_mul_N_isLittleO_delta {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    (p : ℕ → unitInterval) (hp_pos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ)) (δ : ℕ → ℝ)
    (hδ_pos : ∀ᶠ N : ℕ in atTop, 0 < δ N)
    (hδ_lb : (fun N : ℕ ↦ Real.sqrt (Real.log N / ((p N : ℝ) * N))) =o[atTop] δ)
    (hδ_ub : δ =o[atTop] fun N ↦ (p N : ℝ) ^ (((k : ℝ) - r) / (2 * ((r : ℝ) - 1)))) :
    (fun N : ℕ ↦ ((p N : ℝ) * N)⁻¹) =o[atTop] δ := by
  have hδ_zero := delta_tendsto_zero hr hrk p δ hδ_ub
  have hlog_ge1 : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    tendsto_atTop.mp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 1
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Asymptotics.isLittleO_iff.mp hδ_lb (Real.sqrt_pos.mpr hε), hp_pos, hδ_pos,
    hlog_ge1, eventually_ge_atTop 1,
    hδ_zero.eventually (Iic_mem_nhds one_pos)] with N hN hp0 hδ0 hlog _ hδ1
  have hN_pos : (0 : ℝ) < N := by positivity
  have hpN_pos : 0 < (p N : ℝ) * N := mul_pos hp0 hN_pos
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs,
    abs_of_pos hδ0] at hN
  have hsq : Real.log (N : ℝ) / ((p N : ℝ) * N) ≤ ε * (δ N) ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hN 2
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hε.le] at h1
    exact h1
  have hinv_le : ((p N : ℝ) * N)⁻¹ ≤ Real.log (N : ℝ) / ((p N : ℝ) * N) := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right hlog hpN_pos.le
  have hδ_sq : (δ N) ^ 2 ≤ δ N := by nlinarith
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpN_pos), Real.norm_eq_abs, abs_of_pos hδ0]
  exact hinv_le.trans (hsq.trans (mul_le_mul_of_nonneg_left hδ_sq hε.le))

private lemma p_mul_N_bounds {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    (p : ℕ → unitInterval) (hp_pos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ)) (δ : ℕ → ℝ)
    (hδ_pos : ∀ᶠ N : ℕ in atTop, 0 < δ N)
    (hδ_lb : (fun N : ℕ ↦ Real.sqrt (Real.log N / ((p N : ℝ) * N))) =o[atTop] δ)
    (hδ_ub : δ =o[atTop] fun N ↦ (p N : ℝ) ^ (((k : ℝ) - r) / (2 * ((r : ℝ) - 1)))) :
    Tendsto (fun N : ℕ ↦ ((p N : ℝ) * N)⁻¹) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ (p N : ℝ) * N) atTop atTop ∧
      (∀ᶠ N : ℕ in atTop, (N : ℝ)⁻¹ ≤ (p N : ℝ)) := by
  have hδ_zero := delta_tendsto_zero hr hrk p δ hδ_ub
  have hinv_o := inv_p_mul_N_isLittleO_delta hr hrk p hp_pos δ hδ_pos hδ_lb hδ_ub
  have hinv_zero : Tendsto (fun N : ℕ ↦ ((p N : ℝ) * N)⁻¹) atTop (𝓝 0) :=
    hinv_o.trans_tendsto hδ_zero
  refine ⟨hinv_zero, ?_, ?_⟩
  · rw [tendsto_atTop]
    intro B
    filter_upwards [hinv_zero.eventually (gt_mem_nhds (inv_pos.mpr (lt_max_of_lt_right zero_lt_one
      : 0 < max B 1))), hp_pos, eventually_ge_atTop 1] with N hlt hp0 _
    have hN_pos : (0 : ℝ) < N := by positivity
    have hM_pos : 0 < max B 1 := by positivity
    have h1 := (inv_lt_inv₀ (mul_pos hp0 hN_pos) hM_pos).mp hlt
    exact (le_max_left B 1).trans h1.le
  · filter_upwards [hinv_zero.eventually (Iic_mem_nhds one_pos), hp_pos,
      eventually_ge_atTop 1] with N hle hp0 _
    have hN_pos : (0 : ℝ) < N := by positivity
    have hpN : 1 ≤ (p N : ℝ) * N := (inv_le_one₀ (mul_pos hp0 hN_pos)).mp hle
    rw [inv_eq_one_div, div_le_iff₀ hN_pos]
    exact hpN

theorem hypergraph_param_bounds {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) {C : ℝ} (hC : 0 < C)
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (p : ℕ → unitInterval) (hp_pos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ))
    (hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c) (δ : ℕ → ℝ)
    (hδ_pos : ∀ᶠ N : ℕ in atTop, 0 < δ N) :
    let c₀ : ℝ := 1 - Real.sqrt (C ^ 3 / (C ^ 3 + 1))
    let c₁ : ℝ := 1 / (1 + C ^ 6)
    (0 < c₀ ∧ 0 < c₁) ∧
      ∀ᶠ N : ℕ in atTop,
        1 ≤ N ∧
        (N : ℝ) ^ (r - 1) / C ^ 2 ≤ (H N).avgDegree ∧
        (H N).avgDegree ≤ C * (N : ℝ) ^ (r - 1) ∧
        (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance ∧
        (H N).degreeVariance ≤ C ^ 2 * (N : ℝ) ^ (2 * r - 2) ∧
        (N : ℝ) ^ r / (k * C ^ 2) ≤ (H N).edgeWeightSum ∧
        (H N).edgeWeightSum ≤ C * (N : ℝ) ^ r ∧
        0 < (H N).avgDegree ∧ 0 < (H N).degreeVariance ∧ 0 < (H N).edgeWeightSum ∧
        c₁ ≤ etaStar H N ∧ etaStar H N ≤ etaCirc H N ∧ etaCirc H N ≤ 1 - c₀ ∧
        etaCirc H N ^ 2 = etaStar H N ∧
        (c₁ / (2 * (k : ℝ) ^ 2)) * (δ N) ^ 2 * (p N : ℝ) * N ≤ rateB k H p δ N ∧
        0 < rateB k H p δ N ∧
        (∀ η : ℝ, rateB k H p δ N ≤ costB k H p δ N η) ∧
        costB k H p δ N (etaStar H N) = rateB k H p δ N ∧
        costBin k p δ N (etaCirc H N) = rateB k H p δ N ∧
        (∀ η : ℝ, |η| ≤ 1 → costBin k p δ N η ≤ (1 + C ^ 6) * rateB k H p δ N) ∧
        (∀ η : ℝ, 0 ≤ η → η ≤ 1 → costUnif k H p δ N η ≤ (1 + C ^ 3) * rateB k H p δ N) := by
  let c₀ : ℝ := 1 - Real.sqrt (C ^ 3 / (C ^ 3 + 1))
  let c₁ : ℝ := 1 / (1 + C ^ 6)
  have hc₀_pos : 0 < c₀ := by
    have hlt1 : C ^ 3 / (C ^ 3 + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hsq : Real.sqrt (C ^ 3 / (C ^ 3 + 1)) < 1 := by
      conv_rhs => rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by positivity) hlt1
    dsimp only [c₀]; linarith
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  obtain ⟨c_p, hc_p, hpc⟩ := hp_ub
  refine ⟨⟨hc₀_pos, hc₁_pos⟩, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hmax, hvar, hp_pos, hpc, hδ_pos] with
    N hN1 hmaxN hvarN hp0 hp_c hδ0
  have hN_pos : (0 : ℝ) < N := by positivity
  have hk1 : 1 ≤ k := by omega
  have hr1 : 1 ≤ r := by omega
  have hp_half : (p N : ℝ) ≤ 1 / 2 := hp_c.trans hc_p.le
  have h1mp_pos : 0 < 1 - (p N : ℝ) := by linarith
  have havg_lb : (N : ℝ) ^ (r - 1) / C ^ 2 ≤ (H N).avgDegree := by
    simpa [Fintype.card_fin] using
      (H N).div_sq_le_avgDegree_of_le_degreeVariance hr1 hrk hC hmaxN
        (by simpa [Fintype.card_fin] using hvarN) (by simpa [Fintype.card_fin] using hN1)
  have hdeg_ub : ∀ x : Fin N, (H N).degree x ≤ C * (N : ℝ) ^ (r - 1) := fun x ↦ by
    have h1 := (H N).degree_le_pow_mul_maxSetDegree hr1 hrk x
    rw [Fintype.card_fin] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left hmaxN (by positivity)).trans_eq (mul_comm _ _))
  have havg_ub : (H N).avgDegree ≤ C * (N : ℝ) ^ (r - 1) := by
    rw [(H N).avgDegree_def, Fintype.card_fin, div_le_iff₀ hN_pos]
    calc ∑ x : Fin N, (H N).degree x
        ≤ ∑ _x : Fin N, C * (N : ℝ) ^ (r - 1) := Finset.sum_le_sum fun x _ ↦ hdeg_ub x
      _ = C * (N : ℝ) ^ (r - 1) * N := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hvar_ub : (H N).degreeVariance ≤ C ^ 2 * (N : ℝ) ^ (2 * r - 2) := by
    have h2m : (H N).degreeSecondMoment ≤ C ^ 2 * (N : ℝ) ^ (2 * r - 2) := by
      rw [(H N).degreeSecondMoment_def, Fintype.card_fin, div_le_iff₀ hN_pos]
      have h2r : (r - 1) * 2 = 2 * r - 2 := by omega
      calc ∑ x : Fin N, (H N).degree x ^ 2
          ≤ ∑ _x : Fin N, C ^ 2 * (N : ℝ) ^ (2 * r - 2) := Finset.sum_le_sum fun x _ ↦ by
            have hsq := pow_le_pow_left₀ ((H N).degree_nonneg x) (hdeg_ub x) 2
            rw [mul_pow, ← pow_mul, h2r] at hsq; exact hsq
        _ = C ^ 2 * (N : ℝ) ^ (2 * r - 2) * N := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    exact ((H N).degreeVariance_eq_sub_sq ▸ sub_le_self _ (sq_nonneg _)).trans h2m
  have he_lb : (N : ℝ) ^ r / (k * C ^ 2) ≤ (H N).edgeWeightSum := by
    simpa [Fintype.card_fin] using
      (H N).div_mul_sq_le_edgeWeightSum_of_le_degreeVariance hr1 hrk hC hmaxN
        (by simpa [Fintype.card_fin] using hvarN) (by simpa [Fintype.card_fin] using hN1)
  have he_ub : (H N).edgeWeightSum ≤ C * (N : ℝ) ^ r := by
    have h1 := (H N).edgeWeightSum_le_pow_mul_maxSetDegree hrk
    rw [Fintype.card_fin] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left hmaxN (by positivity)).trans_eq (mul_comm _ _))
  have havg_pos : 0 < (H N).avgDegree := lt_of_lt_of_le (by positivity) havg_lb
  have hvar_pos : 0 < (H N).degreeVariance := lt_of_lt_of_le (by positivity) hvarN
  have he_pos : 0 < (H N).edgeWeightSum := lt_of_lt_of_le (by positivity) he_lb
  have hden_pos : 0 < (H N).avgDegree ^ 2 + (H N).degreeVariance := by positivity
  have h2r : (r - 1) * 2 = 2 * r - 2 := by omega
  have havg_sq_lb : (N : ℝ) ^ (2 * r - 2) / C ^ 4 ≤ (H N).avgDegree ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) havg_lb 2
    rw [div_pow, ← pow_mul, h2r, ← pow_mul] at hsq
    exact hsq
  have havg_sq_ub : (H N).avgDegree ^ 2 ≤ C ^ 2 * (N : ℝ) ^ (2 * r - 2) := by
    have hsq := pow_le_pow_left₀ havg_pos.le havg_ub 2
    rw [mul_pow, ← pow_mul, h2r] at hsq
    exact hsq
  have heta_lb : c₁ ≤ etaStar H N := by
    have hvar_le : (H N).degreeVariance ≤ C ^ 6 * (H N).avgDegree ^ 2 := by
      calc (H N).degreeVariance ≤ C ^ 2 * (N : ℝ) ^ (2 * r - 2) := hvar_ub
        _ = C ^ 6 * ((N : ℝ) ^ (2 * r - 2) / C ^ 4) := by field_simp [hC.ne']
        _ ≤ C ^ 6 * (H N).avgDegree ^ 2 := by gcongr
    dsimp only [c₁, etaStar]
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    nlinarith
  have heta_ub : etaStar H N ≤ C ^ 3 / (C ^ 3 + 1) := by
    have havg_le : (H N).avgDegree ^ 2 ≤ C ^ 3 * (H N).degreeVariance := by
      calc (H N).avgDegree ^ 2 ≤ C ^ 2 * (N : ℝ) ^ (2 * r - 2) := havg_sq_ub
        _ = C ^ 3 * ((N : ℝ) ^ (2 * r - 2) / C) := by field_simp [hC.ne']
        _ ≤ C ^ 3 * (H N).degreeVariance := by gcongr
    dsimp only [etaStar]
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    nlinarith
  have heta_nn : 0 ≤ etaStar H N := by dsimp only [etaStar]; positivity
  have heta_le1 : etaStar H N ≤ 1 := by
    dsimp only [etaStar]; exact (div_le_one hden_pos).mpr (by linarith)
  have heta_le_circ : etaStar H N ≤ etaCirc H N := by
    dsimp only [etaCirc]
    have hsq_le : Real.sqrt (etaStar H N) ≤ 1 := Real.sqrt_le_one.mpr heta_le1
    calc etaStar H N = Real.sqrt (etaStar H N) * Real.sqrt (etaStar H N) :=
          (Real.mul_self_sqrt heta_nn).symm
      _ ≤ 1 * Real.sqrt (etaStar H N) := mul_le_mul_of_nonneg_right hsq_le (Real.sqrt_nonneg _)
      _ = Real.sqrt (etaStar H N) := one_mul _
  have hcirc_ub : etaCirc H N ≤ 1 - c₀ := by
    dsimp only [etaCirc, c₀]
    linarith [Real.sqrt_le_sqrt heta_ub]
  have hcirc_sq : etaCirc H N ^ 2 = etaStar H N := Real.sq_sqrt heta_nn
  have havg_eq : (H N).avgDegree = (k : ℝ) * (H N).edgeWeightSum / N := by
    simpa [Fintype.card_fin] using (H N).avgDegree_eq_mul_edgeWeightSum_div
  have hrate_eq_eta : rateB k H p δ N =
      etaStar H N * (δ N) ^ 2 * (p N : ℝ) * N / (2 * (1 - (p N : ℝ)) * (k : ℝ) ^ 2) := by
    dsimp only [rateB, etaStar]
    rw [havg_eq]
    field_simp [hN_pos.ne', h1mp_pos.ne', hden_pos.ne']
  have hrate_lb : (c₁ / (2 * (k : ℝ) ^ 2)) * (δ N) ^ 2 * (p N : ℝ) * N ≤ rateB k H p δ N := by
    rw [hrate_eq_eta]
    have h1mp_le1 : 1 - (p N : ℝ) ≤ 1 := by linarith [(p N).2.1]
    have hcoeff : c₁ / (2 * (k : ℝ) ^ 2) ≤
        etaStar H N / (2 * (1 - (p N : ℝ)) * (k : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc c₁ * (2 * (1 - (p N : ℝ)) * (k : ℝ) ^ 2) ≤ etaStar H N * (2 * 1 * (k : ℝ) ^ 2) := by
            gcongr
        _ = etaStar H N * (2 * (k : ℝ) ^ 2) := by ring
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      hcoeff (sq_nonneg _)) hp0.le) hN_pos.le).trans_eq (by ring)
  have hrate_pos : 0 < rateB k H p δ N := by dsimp only [rateB]; positivity
  have hcost_id : ∀ η : ℝ, costB k H p δ N η = rateB k H p δ N +
      ((δ N) ^ 2 * (p N : ℝ) * N / (2 * (1 - (p N : ℝ)) * (k : ℝ) ^ 2 * (H N).degreeVariance)) *
        ((H N).avgDegree ^ 2 + (H N).degreeVariance) * (η - etaStar H N) ^ 2 := fun η ↦ by
    dsimp only [costB, costBin, costUnif, rateB, etaStar]
    rw [havg_eq]; field_simp [hN_pos.ne', h1mp_pos.ne', hvar_pos.ne', hden_pos.ne']; ring
  refine ⟨hN1, havg_lb, havg_ub, hvarN, hvar_ub, he_lb, he_ub, havg_pos, hvar_pos, he_pos,
    heta_lb, heta_le_circ, hcirc_ub, hcirc_sq, hrate_lb, hrate_pos, fun η ↦ ?_, ?_, ?_,
    fun η hη ↦ ?_, fun η hη0 hη1 ↦ ?_⟩
  · rw [hcost_id η]; have : 0 ≤ ((δ N) ^ 2 * (p N : ℝ) * N /
        (2 * (1 - (p N : ℝ)) * (k : ℝ) ^ 2 * (H N).degreeVariance)) *
        ((H N).avgDegree ^ 2 + (H N).degreeVariance) * (η - etaStar H N) ^ 2 := by positivity
    linarith
  · rw [hcost_id, sub_self, zero_pow two_ne_zero, mul_zero, add_zero]
  · rw [costBin, hcirc_sq, hrate_eq_eta]
  · have hη2 : η ^ 2 ≤ 1 := by
      rw [← sq_abs η]; exact (pow_le_pow_left₀ (abs_nonneg _) hη 2).trans_eq (one_pow 2)
    have hc1_eq : (1 + C ^ 6) * c₁ = 1 := by
      dsimp only [c₁]; field_simp [(by positivity : (1 + C ^ 6) ≠ 0)]
    have hη_le : η ^ 2 ≤ (1 + C ^ 6) * etaStar H N := by nlinarith [hc1_eq, heta_lb]
    dsimp only [costBin]; rw [hrate_eq_eta]
    calc η ^ 2 * (δ N) ^ 2 * (p N : ℝ) * N / (2 * (1 - (p N : ℝ)) * (k : ℝ) ^ 2)
        ≤ ((1 + C ^ 6) * etaStar H N) * (δ N) ^ 2 * (p N : ℝ) * N /
            (2 * (1 - (p N : ℝ)) * (k : ℝ) ^ 2) := by gcongr
      _ = (1 + C ^ 6) *
            (etaStar H N * (δ N) ^ 2 * (p N : ℝ) * N / (2 * (1 - (p N : ℝ)) * (k : ℝ) ^ 2)) := by
          ring
  · have h1η2 : (1 - η) ^ 2 ≤ 1 := by nlinarith
    have havg_le : (H N).avgDegree ^ 2 ≤ C ^ 3 * (H N).degreeVariance := by
      calc (H N).avgDegree ^ 2 ≤ C ^ 2 * (N : ℝ) ^ (2 * r - 2) := havg_sq_ub
        _ = C ^ 3 * ((N : ℝ) ^ (2 * r - 2) / C) := by field_simp [hC.ne']
        _ ≤ C ^ 3 * (H N).degreeVariance := by gcongr
    have hden_le :
        (H N).avgDegree ^ 2 + (H N).degreeVariance ≤ (1 + C ^ 3) * (H N).degreeVariance := by
      linarith
    dsimp only [costUnif, rateB]
    have hnum_nn : 0 ≤ (δ N) ^ 2 * (p N : ℝ) * (H N).edgeWeightSum ^ 2 := by positivity
    calc (1 - η) ^ 2 * (δ N) ^ 2 * (p N : ℝ) * (H N).edgeWeightSum ^ 2 /
          (2 * (1 - (p N : ℝ)) * (H N).degreeVariance * N)
        ≤ 1 * (δ N) ^ 2 * (p N : ℝ) * (H N).edgeWeightSum ^ 2 /
            (2 * (1 - (p N : ℝ)) * (H N).degreeVariance * N) := by gcongr
      _ ≤ (1 + C ^ 3) * ((δ N) ^ 2 * (p N : ℝ) * (H N).edgeWeightSum ^ 2 /
            (2 * (1 - (p N : ℝ)) * ((H N).avgDegree ^ 2 + (H N).degreeVariance) * N)) := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          calc 1 * (δ N) ^ 2 * (p N : ℝ) * (H N).edgeWeightSum ^ 2 *
                (2 * (1 - (p N : ℝ)) * ((H N).avgDegree ^ 2 + (H N).degreeVariance) * N)
              ≤ 1 * (δ N) ^ 2 * (p N : ℝ) * (H N).edgeWeightSum ^ 2 *
                  (2 * (1 - (p N : ℝ)) * ((1 + C ^ 3) * (H N).degreeVariance) * N) := by gcongr
            _ = (1 + C ^ 3) * ((δ N) ^ 2 * (p N : ℝ) * (H N).edgeWeightSum ^ 2) *
                  (2 * (1 - (p N : ℝ)) * (H N).degreeVariance * N) := by ring

theorem log_isLittleO_rateB {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) {C : ℝ} (hC : 0 < C)
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (p : ℕ → unitInterval) (hp_pos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ))
    (hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c) (δ : ℕ → ℝ)
    (hδ_pos : ∀ᶠ N : ℕ in atTop, 0 < δ N)
    (hδ_lb : (fun N : ℕ ↦ Real.sqrt (Real.log N / ((p N : ℝ) * N))) =o[atTop] δ) :
    (fun N : ℕ ↦ Real.log (N : ℝ)) =o[atTop] rateB k H p δ := by
  have hb := hypergraph_param_bounds hr hrk hC H hmax hvar p hp_pos hp_ub δ hδ_pos
  have hc₁_pos : 0 < (1 : ℝ) / (1 + C ^ 6) := hb.1.2
  have hk1 : (0 : ℝ) < k := by
    have : 2 ≤ k := hr.trans hrk
    positivity
  have hlog_ge0 : ∀ᶠ N : ℕ in atTop, 0 ≤ Real.log (N : ℝ) :=
    (eventually_ge_atTop 1).mono fun N hN ↦ Real.log_nonneg (by exact_mod_cast hN)
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let γ : ℝ := Real.sqrt (ε * ((1 / (1 + C ^ 6)) / (2 * (k : ℝ) ^ 2)))
  have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (by positivity)
  filter_upwards [Asymptotics.isLittleO_iff.mp hδ_lb hγ_pos, hb.2, hp_pos, hδ_pos,
    hlog_ge0] with N hN hpar hp0 hδ0 hlog
  obtain ⟨hN1, _, _, _, _, _, _, _, _, _, _, _, _, _, hrate_lb, hrate_pos, _⟩ := hpar
  have hN_pos : (0 : ℝ) < N := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs,
    abs_of_pos hδ0] at hN
  have hsq : Real.log (N : ℝ) / ((p N : ℝ) * N) ≤ γ ^ 2 * (δ N) ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hN 2
    rw [Real.sq_sqrt (by positivity), mul_pow] at h1
    exact h1
  have hγ_sq : γ ^ 2 = ε * ((1 / (1 + C ^ 6)) / (2 * (k : ℝ) ^ 2)) :=
    Real.sq_sqrt (by positivity)
  have hpN_pos : 0 < (p N : ℝ) * N := mul_pos hp0 hN_pos
  have hlog_le : Real.log (N : ℝ) ≤
      ε * ((1 / (1 + C ^ 6)) / (2 * (k : ℝ) ^ 2)) * (δ N) ^ 2 * ((p N : ℝ) * N) := by
    rw [← div_le_iff₀ hpN_pos]
    calc Real.log (N : ℝ) / ((p N : ℝ) * N)
        ≤ γ ^ 2 * (δ N) ^ 2 := hsq
      _ = ε * ((1 / (1 + C ^ 6)) / (2 * (k : ℝ) ^ 2)) * (δ N) ^ 2 := by rw [hγ_sq]
  rw [Real.norm_eq_abs, abs_of_nonneg hlog, Real.norm_eq_abs, abs_of_pos hrate_pos]
  calc Real.log (N : ℝ)
      ≤ ε * ((1 / (1 + C ^ 6)) / (2 * (k : ℝ) ^ 2) * (δ N) ^ 2 * (p N : ℝ) * N) := by
          linarith
    _ ≤ ε * rateB k H p δ N := mul_le_mul_of_nonneg_left hrate_lb hε.le

theorem rateB_tendsto_atTop {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) {C : ℝ} (hC : 0 < C)
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (p : ℕ → unitInterval) (hp_pos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ))
    (hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c) (δ : ℕ → ℝ)
    (hδ_pos : ∀ᶠ N : ℕ in atTop, 0 < δ N)
    (hδ_lb : (fun N : ℕ ↦ Real.sqrt (Real.log N / ((p N : ℝ) * N))) =o[atTop] δ) :
    Tendsto (rateB k H p δ) atTop atTop := by
  have hlog_o := log_isLittleO_rateB hr hrk hC H hmax hvar p hp_pos hp_ub δ hδ_pos hδ_lb
  have hlog_top : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ?_ hlog_top
  filter_upwards [Asymptotics.isLittleO_iff.mp hlog_o one_pos,
    (hypergraph_param_bounds hr hrk hC H hmax hvar p hp_pos hp_ub δ hδ_pos).2,
    eventually_ge_atTop 1] with N hN hpar hN1
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hN1)),
    Real.norm_eq_abs, abs_of_pos hpar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, one_mul] at hN
  exact hN

end AsymptoticsAndParams

/-! ### 2. Unified `m_η` Sequence, Binomial PMF, and Uniform-Model Estimates -/

section UnifiedSeqHelpers

theorem mEta_seq_bounds {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    (p : ℕ → unitInterval) (hp_pos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ))
    (hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c)
    (δ : ℕ → ℝ) (hδ_pos : ∀ᶠ N : ℕ in atTop, 0 < δ N)
    (hδ_lb : (fun N : ℕ ↦ Real.sqrt (Real.log N / ((p N : ℝ) * N))) =o[atTop] δ)
    (hδ_ub : δ =o[atTop] fun N ↦ (p N : ℝ) ^ (((k : ℝ) - r) / (2 * ((r : ℝ) - 1))))
    {s : ℝ} (hs : s = 1 ∨ s = -1) (η : ℕ → ℝ) (hη_abs : ∀ᶠ N : ℕ in atTop, |η N| ≤ 1)
    (m : ℕ → ℕ)
    (hm_approx : ∀ᶠ N : ℕ in atTop,
      |(m N : ℝ) - (1 + s * η N * δ N / k) * (p N : ℝ) * N| ≤ 1) :
    Tendsto (fun N : ℕ ↦ ((m N : ℝ) / N) / (p N : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun N : ℕ ↦ (1 - (m N : ℝ) / N) / (1 - (p N : ℝ))) atTop (𝓝 1) ∧
      (∀ᶠ N : ℕ in atTop, m N ≤ N ∧ (m N : ℝ) / N ≤ 1 / 2) ∧
      ((fun N : ℕ ↦ |(m N : ℝ) - (p N : ℝ) * N|) =o[atTop] fun N ↦ (p N : ℝ) * N) ∧
      ((fun N : ℕ ↦ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1))) =o[atTop]
        fun N ↦ (m N : ℝ) / N) := by
  have hk2 : 2 ≤ k := hr.trans hrk
  have hk_pos : (0 : ℝ) < k := by positivity
  have hδ_zero := delta_tendsto_zero hr hrk p δ hδ_ub
  obtain ⟨hinv_zero, _, _⟩ := p_mul_N_bounds hr hrk p hp_pos δ hδ_pos hδ_lb hδ_ub
  obtain ⟨c_p, hc_p, hpc⟩ := hp_ub
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hratio_err : Tendsto (fun N : ℕ ↦ ((m N : ℝ) / N) / (p N : ℝ) - 1) atTop (𝓝 0) := by
    have hsum_zero : Tendsto (fun N : ℕ ↦ |δ N| / k + ((p N : ℝ) * N)⁻¹) atTop (𝓝 0) := by
      simpa using (hδ_zero.abs.div_const (k : ℝ)).add hinv_zero
    refine squeeze_zero_norm' ?_ hsum_zero
    filter_upwards [eventually_ge_atTop 1, hp_pos, hη_abs, hm_approx] with N hN1 hp0 hηN hmN
    have hN_pos : (0 : ℝ) < N := by positivity
    have hrew : ((m N : ℝ) / N) / (p N : ℝ) - 1 = s * η N * δ N / k +
        ((m N : ℝ) - (1 + s * η N * δ N / k) * (p N : ℝ) * N) / ((p N : ℝ) * N) := by
      field_simp [hN_pos.ne', hp0.ne']; ring
    rw [Real.norm_eq_abs, hrew]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_mul, abs_mul, hs_abs, one_mul, Nat.abs_cast]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) hηN) hk_pos.le
    · rw [abs_div, abs_of_pos (mul_pos hp0 hN_pos), ← one_div]
      exact div_le_div_of_nonneg_right hmN (mul_pos hp0 hN_pos).le
  have hratio : Tendsto (fun N : ℕ ↦ ((m N : ℝ) / N) / (p N : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_add_cancel, zero_add] using hratio_err.add_const 1
  have hq_ratio : Tendsto (fun N : ℕ ↦ (1 - (m N : ℝ) / N) / (1 - (p N : ℝ))) atTop (𝓝 1) := by
    have hsub_zero :
        Tendsto (fun N : ℕ ↦ (1 - (m N : ℝ) / N) / (1 - (p N : ℝ)) - 1) atTop (𝓝 0) := by
      have hnorm : ∀ᶠ N : ℕ in atTop,
          ‖(1 - (m N : ℝ) / N) / (1 - (p N : ℝ)) - 1‖ ≤
            2 * ‖((m N : ℝ) / N) / (p N : ℝ) - 1‖ := by
        filter_upwards [hpc, hp_pos] with N hpcN hp0
        have hp_half : (p N : ℝ) ≤ 1 / 2 := hpcN.trans hc_p.le
        have h1mp : (1 / 2 : ℝ) ≤ 1 - (p N : ℝ) := by linarith
        have hid : (1 - (m N : ℝ) / N) / (1 - (p N : ℝ)) - 1 =
            -((p N : ℝ) / (1 - (p N : ℝ))) * (((m N : ℝ) / N) / (p N : ℝ) - 1) := by
          field_simp [hp0.ne', (by linarith : (1 - (p N : ℝ)) ≠ 0)]; ring
        rw [Real.norm_eq_abs, Real.norm_eq_abs, hid, abs_mul, abs_neg,
          abs_of_nonneg (div_nonneg hp0.le (by linarith))]
        have hfac : (p N : ℝ) / (1 - (p N : ℝ)) ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]; linarith [(p N).2.2]
        exact mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
      exact squeeze_zero_norm' hnorm
        (by simpa only [norm_zero, mul_zero] using hratio_err.norm.const_mul 2)
    simpa only [sub_add_cancel, zero_add] using hsub_zero.add_const 1
  have hm_bounds : ∀ᶠ N : ℕ in atTop, m N ≤ N ∧ (m N : ℝ) / N ≤ 1 / 2 := by
    have hdiff_zero : Tendsto (fun N : ℕ ↦ ((m N : ℝ) / N) - (p N : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa only [norm_zero] using hratio_err.norm)
      filter_upwards [hp_pos] with N hp0
      have hid : ((m N : ℝ) / N) - (p N : ℝ) = (p N : ℝ) * (((m N : ℝ) / N) / (p N : ℝ) - 1) := by
        field_simp [hp0.ne']
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hid, abs_mul, abs_of_pos hp0]
      exact mul_le_of_le_one_left (abs_nonneg _) (p N).2.2
    have hgap : (0 : ℝ) < 1 / 2 - c_p := sub_pos.mpr hc_p
    filter_upwards [eventually_ge_atTop 1, hpc,
      hdiff_zero.eventually (Metric.ball_mem_nhds 0 hgap)] with N hN1 hpcN hball
    rw [Real.dist_eq, sub_zero, abs_lt] at hball
    have hle12 : (m N : ℝ) / N ≤ 1 / 2 := by linarith
    have hN_pos : (0 : ℝ) < N := by positivity
    have hmN : (m N : ℝ) ≤ N := (div_le_one hN_pos).mp (hle12.trans (by norm_num))
    exact ⟨by exact_mod_cast hmN, hle12⟩
  have hdev_o : (fun N : ℕ ↦ |(m N : ℝ) - (p N : ℝ) * N|) =o[atTop] fun N ↦ (p N : ℝ) * N := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [eventually_ge_atTop 1, hp_pos,
      hratio_err.eventually (Metric.ball_mem_nhds 0 hε)] with N hN1 hp0 hball
    rw [Real.dist_eq, sub_zero] at hball
    have hN_pos : (0 : ℝ) < N := by positivity
    have hpN_pos : 0 < (p N : ℝ) * N := mul_pos hp0 hN_pos
    have hid : |(m N : ℝ) - (p N : ℝ) * N| =
        |((m N : ℝ) / N) / (p N : ℝ) - 1| * ((p N : ℝ) * N) := by
      have h1 : (m N : ℝ) - (p N : ℝ) * N =
          (((m N : ℝ) / N) / (p N : ℝ) - 1) * ((p N : ℝ) * N) := by
        field_simp [hN_pos.ne', hp0.ne']
      rw [h1, abs_mul, abs_of_pos hpN_pos]
    rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs, abs_of_pos hpN_pos, hid]
    exact mul_le_mul_of_nonneg_right hball.le hpN_pos.le
  have hlog_o : (fun N : ℕ ↦ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1))) =o[atTop]
      fun N ↦ (m N : ℝ) / N := by
    have hp_o := log_div_N_rpow_isLittleO_p hr hrk p hp_pos δ hδ_lb hδ_ub
    have hle_m : (fun N : ℕ ↦ (p N : ℝ)) =O[atTop] fun N ↦ (m N : ℝ) / N := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨2, ?_⟩
      filter_upwards [hp_pos,
        hratio.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with N hp0 hr12
      rw [Real.norm_eq_abs, abs_of_pos hp0, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ (m N : ℝ) / N)]
      have h1 := (le_div_iff₀ hp0).mp hr12
      linarith
    exact hp_o.trans_isBigO hle_m
  exact ⟨hratio, hq_ratio, hm_bounds, hdev_o, hlog_o⟩

theorem mEta_binomial_log_error {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) {C : ℝ} (hC : 0 < C)
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (p : ℕ → unitInterval) (hp_pos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ))
    (hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c)
    (δ : ℕ → ℝ) (hδ_pos : ∀ᶠ N : ℕ in atTop, 0 < δ N)
    (hδ_lb : (fun N : ℕ ↦ Real.sqrt (Real.log N / ((p N : ℝ) * N))) =o[atTop] δ)
    (hδ_ub : δ =o[atTop] fun N ↦ (p N : ℝ) ^ (((k : ℝ) - r) / (2 * ((r : ℝ) - 1))))
    {s : ℝ} (hs : s = 1 ∨ s = -1) (η : ℕ → ℝ) (hη_abs : ∀ᶠ N : ℕ in atTop, |η N| ≤ 1)
    (m : ℕ → ℕ)
    (hm_approx : ∀ᶠ N : ℕ in atTop,
      |(m N : ℝ) - (1 + s * η N * δ N / k) * (p N : ℝ) * N| ≤ 1) :
    (∀ᶠ N : ℕ in atTop, 0 < (ProbabilityTheory.binomial N (p N)).real {m N}) ∧
      Tendsto (fun N : ℕ ↦
        (Real.log ((ProbabilityTheory.binomial N (p N)).real {m N}) + costBin k p δ N (η N)) /
          rateB k H p δ N) atTop (𝓝 0) := by
  have hk2 : 2 ≤ k := hr.trans hrk
  have hk_pos : (0 : ℝ) < k := by positivity
  obtain ⟨c_p, hc_p, hpc⟩ := hp_ub
  obtain ⟨hinv_zero, _, hpN_lo⟩ := p_mul_N_bounds hr hrk p hp_pos δ hδ_pos hδ_lb hδ_ub
  obtain ⟨_, _, hm_bounds, hdev_o, _⟩ :=
    mEta_seq_bounds hr hrk p hp_pos ⟨c_p, hc_p, hpc⟩ δ hδ_pos hδ_lb hδ_ub hs η hη_abs m hm_approx
  have hp_bds : ∀ᶠ N : ℕ in atTop, (N : ℝ)⁻¹ ≤ (p N : ℝ) ∧ (p N : ℝ) ≤ 1 / 2 := by
    filter_upwards [hpN_lo, hpc] with N hlo hc
    exact ⟨hlo, hc.trans hc_p.le⟩
  obtain ⟨ε_b, E_b, hεb_lim, hEb_O, hb_eq⟩ :=
    binomial_singleton_asymp hp_bds (hm_bounds.mono fun _ h ↦ h.1) hdev_o
  have hb_pos : ∀ᶠ N : ℕ in atTop, 0 < (ProbabilityTheory.binomial N (p N)).real {m N} :=
    hb_eq.mono fun N hN ↦ by rw [hN]; exact Real.exp_pos _
  refine ⟨hb_pos, ?_⟩
  let x : ℕ → ℝ := fun N ↦
    ((m N : ℝ) - (p N : ℝ) * N) / Real.sqrt ((p N : ℝ) * (1 - (p N : ℝ)) * N)
  have hδ_zero := delta_tendsto_zero hr hrk p δ hδ_ub
  have hdiff_zero : Tendsto (fun N : ℕ ↦ |x N ^ 2 / 2 - costBin k p δ N (η N)|) atTop (𝓝 0) := by
    have hbound_lim : Tendsto (fun N : ℕ ↦ ((p N : ℝ) * N)⁻¹ + 2 * δ N) atTop (𝓝 0) := by
      simpa using hinv_zero.add (hδ_zero.const_mul 2)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hbound_lim
    filter_upwards [eventually_ge_atTop 1, hp_pos, hpc, hδ_pos, hη_abs, hm_approx] with
      N hN1 hp0 hpcN hδ0 hηN hmN
    have hN_pos : (0 : ℝ) < N := by positivity
    have hp_half : (p N : ℝ) ≤ 1 / 2 := hpcN.trans hc_p.le
    have h1mp_pos : 0 < 1 - (p N : ℝ) := by linarith
    have hden_pos : 0 < 2 * (p N : ℝ) * (1 - (p N : ℝ)) * N := by positivity
    have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    let A : ℝ := (s * η N * δ N / k) * (p N : ℝ) * N
    let B : ℝ := (m N : ℝ) - (p N : ℝ) * N
    have hx_eq : x N ^ 2 / 2 = B ^ 2 / (2 * (p N : ℝ) * (1 - (p N : ℝ)) * N) := by
      dsimp only [x, B]
      rw [div_pow, Real.sq_sqrt (by positivity), div_div]
      ring
    have hc_eq : costBin k p δ N (η N) = A ^ 2 / (2 * (p N : ℝ) * (1 - (p N : ℝ)) * N) := by
      dsimp only [costBin, A]
      have hA2 : ((s * η N * δ N / k) * (p N : ℝ) * N) ^ 2 =
          s ^ 2 * (η N ^ 2 * (δ N) ^ 2 * (p N : ℝ) ^ 2 * N ^ 2 / (k : ℝ) ^ 2) := by ring
      rw [hA2, hs_sq, one_mul]
      field_simp [hp0.ne', h1mp_pos.ne', hN_pos.ne', hk_pos.ne']
    have hBA : |B - A| ≤ 1 := by
      dsimp only [B, A]
      simpa [show (m N : ℝ) - (p N : ℝ) * N - (s * η N * δ N / k) * (p N : ℝ) * N =
        (m N : ℝ) - (1 + s * η N * δ N / k) * (p N : ℝ) * N by ring] using hmN
    have hA_bd : |A| ≤ δ N * ((p N : ℝ) * N) := by
      dsimp only [A]
      rw [mul_assoc _ (p N : ℝ) N, abs_mul, abs_of_pos (mul_pos hp0 hN_pos), abs_div,
        abs_mul, abs_mul, hs_abs, one_mul, Nat.abs_cast, abs_of_pos hδ0]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      have hηδ : |η N| * δ N / k ≤ δ N := by
        rw [div_le_iff₀ hk_pos]
        nlinarith [hηN, hδ0]
      exact mul_le_mul_of_nonneg_right hηδ (mul_pos hp0 hN_pos).le
    have hsum_bd : |B + A| ≤ 1 + 2 * δ N * ((p N : ℝ) * N) := by
      calc |B + A| = |(B - A) + 2 * A| := by ring_nf
        _ ≤ |B - A| + |2 * A| := abs_add_le _ _
        _ = |B - A| + 2 * |A| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 1 + 2 * (δ N * ((p N : ℝ) * N)) :=
            add_le_add hBA (mul_le_mul_of_nonneg_left hA_bd (by norm_num))
        _ = 1 + 2 * δ N * ((p N : ℝ) * N) := by ring
    have hden_lb : (p N : ℝ) * N ≤ 2 * (p N : ℝ) * (1 - (p N : ℝ)) * N := by
      have h12 : (1 / 2 : ℝ) ≤ 1 - (p N : ℝ) := by linarith
      nlinarith [mul_pos hp0 hN_pos]
    rw [hx_eq, hc_eq, ← sub_div, abs_div, abs_of_pos hden_pos,
      show B ^ 2 - A ^ 2 = (B - A) * (B + A) by ring, abs_mul]
    calc |B - A| * |B + A| / (2 * (p N : ℝ) * (1 - (p N : ℝ)) * N)
        ≤ 1 * (1 + 2 * δ N * ((p N : ℝ) * N)) / ((p N : ℝ) * N) :=
          div_le_div₀ (by positivity) (mul_le_mul hBA hsum_bd (abs_nonneg _) zero_le_one)
            (mul_pos hp0 hN_pos) hden_lb
      _ = ((p N : ℝ) * N)⁻¹ + 2 * δ N := by
          field_simp [(mul_pos hp0 hN_pos).ne']
  have hlog_o := log_isLittleO_rateB hr hrk hC H hmax hvar p hp_pos ⟨c_p, hc_p, hpc⟩ δ hδ_pos hδ_lb
  have hrate_top := rateB_tendsto_atTop hr hrk hC H hmax hvar p hp_pos ⟨c_p, hc_p, hpc⟩ δ hδ_pos
    hδ_lb
  have hrate_inv_zero : Tendsto (fun N : ℕ ↦ (rateB k H p δ N)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hrate_top
  have hEb_div_zero : Tendsto (fun N : ℕ ↦ |E_b N| / rateB k H p δ N) atTop (𝓝 0) := by
    have hEo : E_b =o[atTop] rateB k H p δ := hEb_O.trans_isLittleO hlog_o
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      ((Asymptotics.isLittleO_iff.mp hEo (half_pos hε)).and
        (hypergraph_param_bounds hr hrk hC H hmax hvar p hp_pos ⟨c_p, hc_p, hpc⟩ δ hδ_pos).2)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    obtain ⟨hN', hpar⟩ := hN₀ N hN
    have hrp := hpar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hrp] at hN'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) hrp.le), div_lt_iff₀ hrp]
    nlinarith
  have hcomb_lim : Tendsto (fun N : ℕ ↦
      |ε_b N| * (1 + C ^ 6) + |1 + ε_b N| * |x N ^ 2 / 2 - costBin k p δ N (η N)| *
        (rateB k H p δ N)⁻¹ + |E_b N| / rateB k H p δ N) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ |ε_b N| * (1 + C ^ 6)) atTop (𝓝 0) := by
      simpa using hεb_lim.abs.mul_const (1 + C ^ 6)
    have h2 : Tendsto (fun N : ℕ ↦
        |1 + ε_b N| * |x N ^ 2 / 2 - costBin k p δ N (η N)| * (rateB k H p δ N)⁻¹)
        atTop (𝓝 0) := by
      have h1eps : Tendsto (fun N : ℕ ↦ |1 + ε_b N|) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hεb_lim).abs
      simpa using (h1eps.mul hdiff_zero).mul hrate_inv_zero
    simpa using (h1.add h2).add hEb_div_zero
  refine squeeze_zero_norm' ?_ hcomb_lim
  filter_upwards [hb_eq,
    (hypergraph_param_bounds hr hrk hC H hmax hvar p hp_pos ⟨c_p, hc_p, hpc⟩ δ hδ_pos).2,
    hη_abs] with N hbN hpar hηN
  have hrp := hpar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcb_le := hpar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (η N) hηN
  have hlogb : Real.log ((ProbabilityTheory.binomial N (p N)).real {m N}) =
      -(1 + ε_b N) * (x N ^ 2 / 2) + E_b N := by
    rw [hbN, Real.log_exp]; dsimp only [x]; ring
  have hid : Real.log ((ProbabilityTheory.binomial N (p N)).real {m N}) + costBin k p δ N (η N) =
      -ε_b N * costBin k p δ N (η N) -
        (1 + ε_b N) * (x N ^ 2 / 2 - costBin k p δ N (η N)) + E_b N := by
    rw [hlogb]; ring
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hrp, hid]
  have hnum : |-ε_b N * costBin k p δ N (η N) -
      (1 + ε_b N) * (x N ^ 2 / 2 - costBin k p δ N (η N)) + E_b N| ≤
      |ε_b N| * ((1 + C ^ 6) * rateB k H p δ N) +
        |1 + ε_b N| * |x N ^ 2 / 2 - costBin k p δ N (η N)| + |E_b N| := by
    calc |-ε_b N * costBin k p δ N (η N) -
            (1 + ε_b N) * (x N ^ 2 / 2 - costBin k p δ N (η N)) + E_b N|
        ≤ |-ε_b N * costBin k p δ N (η N) -
            (1 + ε_b N) * (x N ^ 2 / 2 - costBin k p δ N (η N))| + |E_b N| := abs_add_le _ _
      _ ≤ (|-ε_b N * costBin k p δ N (η N)| +
            |(1 + ε_b N) * (x N ^ 2 / 2 - costBin k p δ N (η N))|) + |E_b N| :=
          add_le_add (abs_sub _ _) le_rfl
      _ = |ε_b N| * |costBin k p δ N (η N)| +
            |1 + ε_b N| * |x N ^ 2 / 2 - costBin k p δ N (η N)| + |E_b N| := by
          rw [abs_mul, abs_neg, abs_mul]
      _ ≤ |ε_b N| * ((1 + C ^ 6) * rateB k H p δ N) +
            |1 + ε_b N| * |x N ^ 2 / 2 - costBin k p δ N (η N)| + |E_b N| := by
          have hcb_nn : 0 ≤ costBin k p δ N (η N) := by
            have hp_nn : 0 ≤ (p N : ℝ) := (p N).2.1
            have h1mp : 0 ≤ 1 - (p N : ℝ) := sub_nonneg.mpr (p N).2.2
            dsimp only [costBin]; positivity
          gcongr
          rw [abs_of_nonneg hcb_nn]
          exact hcb_le
  calc |-ε_b N * costBin k p δ N (η N) -
          (1 + ε_b N) * (x N ^ 2 / 2 - costBin k p δ N (η N)) + E_b N| / rateB k H p δ N
      ≤ (|ε_b N| * ((1 + C ^ 6) * rateB k H p δ N) +
          |1 + ε_b N| * |x N ^ 2 / 2 - costBin k p δ N (η N)| + |E_b N|) / rateB k H p δ N :=
        div_le_div_of_nonneg_right hnum hrp.le
    _ = |ε_b N| * (1 + C ^ 6) +
          |1 + ε_b N| * |x N ^ 2 / 2 - costBin k p δ N (η N)| * (rateB k H p δ N)⁻¹ +
          |E_b N| / rateB k H p δ N := by
        field_simp [hrp.ne']

private lemma tailEvent_eq_uniformDev {k : ℕ}
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N)) (p : ℕ → unitInterval) (δ : ℕ → ℝ)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (m : ℕ → ℕ) (N : ℕ) :
    tailEvent H p δ s N =
      {B : Set (Fin N) |
        s * ((1 + s * δ N) * (p N : ℝ) ^ k * (H N).edgeWeightSum - (H N).uniformMean (m N)) ≤
          s * (H N).uniformDev (m N) B} := by
  ext B
  simp only [tailEvent, Set.mem_ofPred_eq, WeightedUniformHypergraph.bernoulliDev_def,
    WeightedUniformHypergraph.uniformDev_def]
  rcases hs with rfl | rfl <;> constructor <;> intro h <;> linarith

theorem mEta_uniformDev_tail_asymp {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) {C : ℝ} (hC : 0 < C)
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
    (∀ᶠ N : ℕ in atTop, 0 < (uniformSubsetMeasure (Fin N) (m N)).real (tailEvent H p δ s N)) ∧
      Tendsto (fun N : ℕ ↦
        (Real.log ((uniformSubsetMeasure (Fin N) (m N)).real (tailEvent H p δ s N)) +
          costUnif k H p δ N (η N)) / rateB k H p δ N) atTop (𝓝 0) := by
  have hk2 : 2 ≤ k := hr.trans hrk
  have hk1 : 1 ≤ k := by omega
  have hb := hypergraph_param_bounds hr hrk hC H hmax hvar p hp_pos hp_ub δ hδ_pos
  let c₀ : ℝ := 1 - Real.sqrt (C ^ 3 / (C ^ 3 + 1))
  have hc₀_pos : 0 < c₀ := hb.1.1
  obtain ⟨c_p, hc_p, hpc⟩ := hp_ub
  have hδ_zero := delta_tendsto_zero hr hrk p δ hδ_ub
  have hpN_o := inv_p_mul_N_isLittleO_delta hr hrk p hp_pos δ hδ_pos hδ_lb hδ_ub
  have hη_abs : ∀ᶠ N : ℕ in atTop, |η N| ≤ 1 := by
    filter_upwards [hη_lo, hη_hi, hb.2] with N hlo hhi hpar
    have hcirc1 : etaCirc H N ≤ 1 := hpar.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by linarith)
    rw [abs_of_nonneg hlo]
    exact hhi.trans hcirc1
  obtain ⟨hratio, hq_ratio, hm_bounds, _, ht_lb⟩ :=
    mEta_seq_bounds hr hrk p hp_pos ⟨c_p, hc_p, hpc⟩ δ hδ_pos hδ_lb hδ_ub hs η hη_abs m hm_approx
  have ht_ub : ∀ᶠ N : ℕ in atTop, (m N : ℝ) / N ≤ 1 / 2 := hm_bounds.mono fun _ h ↦ h.2
  let a : ℕ → ℝ := fun N ↦
    s * ((1 + s * δ N) * (p N : ℝ) ^ k * (H N).edgeWeightSum - (H N).uniformMean (m N))
  have hp_le12 : ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ 1 / 2 := hpc.mono fun _ h ↦ h.trans hc_p.le
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hum_err := uniformMean_mEta_asymp hk1 (fun _ ↦ Fintype.card_fin _) H hp_pos hp_le12
    hδ_zero hpN_o (η := fun N ↦ s * η N)
    (hη_abs.mono fun N h ↦ by rw [abs_mul, hs_abs, one_mul]; exact h)
    (hm_approx.mono fun N h ↦ by simpa [mul_assoc] using h)
  let errU : ℕ → ℝ := fun N ↦
    (H N).uniformMean (m N) - (1 + (s * η N) * δ N) * (p N : ℝ) ^ k * (H N).edgeWeightSum
  have ha_eq : ∀ N : ℕ, a N =
      (1 - η N) * δ N * (p N : ℝ) ^ k * (H N).edgeWeightSum - s * errU N := fun N ↦ by
    dsimp only [a, errU]; rcases hs with rfl | rfl <;> ring
  have h1m_all : ∀ᶠ N : ℕ in atTop, c₀ ≤ 1 - η N ∧ 0 < 1 - η N := by
    filter_upwards [hη_hi, hb.2] with N hhi hpar
    have h1m : c₀ ≤ 1 - η N := by linarith [hpar.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact ⟨h1m, lt_of_lt_of_le hc₀_pos h1m⟩
  have ha_bounds :
      (∀ᶠ N : ℕ in atTop, (c₀ / 2) * δ N * (p N : ℝ) ^ k * (H N).edgeWeightSum ≤ a N ∧
        a N ≤ 2 * δ N * (p N : ℝ) ^ k * (H N).edgeWeightSum) ∧
      Tendsto (fun N : ℕ ↦ a N / ((1 - η N) * δ N * (p N : ℝ) ^ k * (H N).edgeWeightSum))
        atTop (𝓝 1) := by
    have herr_lim : Tendsto (fun N : ℕ ↦
        (-s * errU N) / ((1 - η N) * δ N * (p N : ℝ) ^ k * (H N).edgeWeightSum))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
        ((Asymptotics.isLittleO_iff.mp hum_err (mul_pos (half_pos hε) hc₀_pos)).and
          (h1m_all.and (hb.2.and (hp_pos.and hδ_pos))))
      refine ⟨N₀, fun N hN ↦ ?_⟩
      obtain ⟨hN', ⟨h1m_lb, h1m_pos⟩, hpar, hp0, hδ0⟩ := hN₀ N hN
      have he_pos := hpar.2.2.2.2.2.2.2.2.2.1
      have hX_pos : 0 < δ N * (p N : ℝ) ^ k * (H N).edgeWeightSum := by positivity
      have hden_pos : 0 < (1 - η N) * δ N * (p N : ℝ) ^ k * (H N).edgeWeightSum := by positivity
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hX_pos] at hN'
      rw [Real.dist_eq, sub_zero, abs_div, abs_mul, abs_neg, hs_abs, one_mul,
        abs_of_pos hden_pos, div_lt_iff₀ hden_pos]
      have hN'' : |errU N| ≤ (ε / 2) * c₀ * (δ N * (p N : ℝ) ^ k * (H N).edgeWeightSum) := by
        dsimp only [errU]; simpa [mul_assoc] using hN'
      calc |errU N| ≤ (ε / 2) * c₀ * (δ N * (p N : ℝ) ^ k * (H N).edgeWeightSum) := hN''
        _ ≤ (ε / 2) * (1 - η N) * (δ N * (p N : ℝ) ^ k * (H N).edgeWeightSum) := by gcongr
        _ < ε * ((1 - η N) * δ N * (p N : ℝ) ^ k * (H N).edgeWeightSum) := by
            nlinarith [mul_pos h1m_pos hX_pos]
    have ha_ratio : Tendsto (fun N : ℕ ↦
        a N / ((1 - η N) * δ N * (p N : ℝ) ^ k * (H N).edgeWeightSum)) atTop (𝓝 1) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add herr_lim
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [h1m_all, hb.2, hp_pos, hδ_pos] with N ⟨_, h1m_pos⟩ hpar hp0 hδ0
      have he_pos := hpar.2.2.2.2.2.2.2.2.2.1
      rw [ha_eq N]; field_simp [h1m_pos.ne', hδ0.ne', hp0.ne', he_pos.ne']; ring
    refine ⟨?_, ha_ratio⟩
    filter_upwards [Asymptotics.isLittleO_iff.mp hum_err
      (lt_min (half_pos hc₀_pos) (by norm_num : (0 : ℝ) < 1 / 2)),
      hη_lo, h1m_all, hb.2, hp_pos, hδ_pos] with N hN hlo ⟨h1m_lb, _⟩ hpar hp0 hδ0
    have he_pos := hpar.2.2.2.2.2.2.2.2.2.1
    have hX_nn : 0 ≤ δ N * (p N : ℝ) ^ k * (H N).edgeWeightSum := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hX_nn] at hN
    have herr_bd : |s * errU N| ≤ min (c₀ / 2) (1 / 2) *
        (δ N * (p N : ℝ) ^ k * (H N).edgeWeightSum) := by
      rw [abs_mul, hs_abs, one_mul]; exact hN
    have hlo_err :=
      (abs_le.mp (herr_bd.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hX_nn))).2
    have hhi_err :=
      (abs_le.mp (herr_bd.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hX_nn))).1
    have h2 : c₀ * (δ N * (p N : ℝ) ^ k * (H N).edgeWeightSum) ≤
        (1 - η N) * δ N * (p N : ℝ) ^ k * (H N).edgeWeightSum :=
      (mul_le_mul_of_nonneg_right h1m_lb hX_nn).trans_eq (by ring)
    have h3 : (1 - η N) * δ N * (p N : ℝ) ^ k * (H N).edgeWeightSum ≤
        1 * (δ N * (p N : ℝ) ^ k * (H N).edgeWeightSum) := by
      have := mul_le_mul_of_nonneg_right (sub_le_self (1 : ℝ) hlo) hX_nn; linarith
    rw [ha_eq N]; exact ⟨by linarith, by linarith⟩
  have ha_pos : ∀ᶠ N : ℕ in atTop, 0 < a N := by
    filter_upwards [ha_bounds.1, hb.2, hp_pos, hδ_pos] with N ⟨hlo, _⟩ hpar hp0 hδ0
    have he_pos := hpar.2.2.2.2.2.2.2.2.2.1; exact lt_of_lt_of_le (by positivity) hlo
  have ha_lb :
      (fun N : ℕ ↦ ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2) *
        Real.sqrt (Real.log N)) =o[atTop] a := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    let ε₁ : ℝ := ε * c₀ / (2 * (k : ℝ) * C ^ 2 * (2 : ℝ) ^ k)
    have hε₁_pos : 0 < ε₁ := by positivity
    filter_upwards [Asymptotics.isLittleO_iff.mp hδ_lb hε₁_pos, ha_bounds.1, hb.2,
      hratio.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2)), hp_pos, hδ_pos,
      eventually_ge_atTop 1] with N hδN ⟨ha_lo, _⟩ hpar hr_le2 hp0 hδ0 hN1
    have hN_pos : (0 : ℝ) < N := by positivity
    have he_lb := hpar.2.2.2.2.2.1
    have he_pos := hpar.2.2.2.2.2.2.2.2.2.1
    have ha0 : 0 < a N := lt_of_lt_of_le (by positivity) ha_lo
    have hrpow_t : ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) ≤
        (2 : ℝ) ^ k * (p N : ℝ) ^ ((k : ℝ) - 1 / 2) := by
      have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      calc ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2)
          ≤ (2 * (p N : ℝ)) ^ ((k : ℝ) - 1 / 2) :=
            Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hp0).mp hr_le2) (by linarith)
        _ = (2 : ℝ) ^ ((k : ℝ) - 1 / 2) * (p N : ℝ) ^ ((k : ℝ) - 1 / 2) :=
            Real.mul_rpow (by norm_num) hp0.le
        _ ≤ (2 : ℝ) ^ (k : ℝ) * (p N : ℝ) ^ ((k : ℝ) - 1 / 2) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity)
        _ = (2 : ℝ) ^ k * (p N : ℝ) ^ ((k : ℝ) - 1 / 2) := by rw [Real.rpow_natCast]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs,
      abs_of_pos hδ0] at hδN
    have hlog_eq : Real.sqrt (Real.log N) =
        Real.sqrt (Real.log N / ((p N : ℝ) * N)) * (p N : ℝ) ^ (1 / 2 : ℝ) *
          (N : ℝ) ^ (1 / 2 : ℝ) := by
      rcases le_total (Real.log N) 0 with hln | hln
      · rw [Real.sqrt_eq_zero'.mpr hln,
          Real.sqrt_eq_zero'.mpr (div_nonpos_of_nonpos_of_nonneg hln (by positivity)),
          zero_mul, zero_mul]
      · have h1 : Real.log N = (Real.log N / ((p N : ℝ) * N)) * ((p N : ℝ) * N) := by
          field_simp [hp0.ne', hN_pos.ne']
        conv_lhs => rw [h1]
        rw [Real.sqrt_mul (div_nonneg hln (by positivity)), Real.sqrt_mul hp0.le]
        simp only [Real.sqrt_eq_rpow]; ring
    have hp_pow : (p N : ℝ) ^ ((k : ℝ) - 1 / 2) * (p N : ℝ) ^ (1 / 2 : ℝ) = (p N : ℝ) ^ k := by
      rw [← Real.rpow_add hp0, show (k : ℝ) - 1 / 2 + 1 / 2 = (k : ℝ) by ring, Real.rpow_natCast]
    have hN_pow : (N : ℝ) ^ ((r : ℝ) - 1 / 2) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ r := by
      rw [← Real.rpow_add hN_pos, show (r : ℝ) - 1 / 2 + 1 / 2 = (r : ℝ) by ring, Real.rpow_natCast]
    have hNr_le : (N : ℝ) ^ r ≤ (k : ℝ) * C ^ 2 * (H N).edgeWeightSum := by
      calc (N : ℝ) ^ r = (k : ℝ) * C ^ 2 * ((N : ℝ) ^ r / (k * C ^ 2)) := by
            field_simp [hC.ne', (by positivity : (k : ℝ) ≠ 0)]
        _ ≤ (k : ℝ) * C ^ 2 * (H N).edgeWeightSum := by gcongr
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs, abs_of_pos ha0]
    calc ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2) *
          Real.sqrt (Real.log N)
        ≤ ((2 : ℝ) ^ k * (p N : ℝ) ^ ((k : ℝ) - 1 / 2)) * (N : ℝ) ^ ((r : ℝ) - 1 / 2) *
            (Real.sqrt (Real.log N / ((p N : ℝ) * N)) * (p N : ℝ) ^ (1 / 2 : ℝ) *
              (N : ℝ) ^ (1 / 2 : ℝ)) := by rw [← hlog_eq]; gcongr
      _ = (2 : ℝ) ^ k * Real.sqrt (Real.log N / ((p N : ℝ) * N)) * (p N : ℝ) ^ k * (N : ℝ) ^ r := by
          rw [← hp_pow, ← hN_pow]; ring
      _ ≤ (2 : ℝ) ^ k * (ε₁ * δ N) * (p N : ℝ) ^ k * ((k : ℝ) * C ^ 2 * (H N).edgeWeightSum) := by
          gcongr
      _ = ε * ((c₀ / 2) * δ N * (p N : ℝ) ^ k * (H N).edgeWeightSum) := by
          dsimp only [ε₁]; field_simp [hC.ne', (by positivity : (k : ℝ) ≠ 0)]
      _ ≤ ε * a N := mul_le_mul_of_nonneg_left ha_lo hε.le
  have ha_ub : a =o[atTop] fun N : ℕ ↦
      ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2 + ((k : ℝ) - 1) / (2 * ((r : ℝ) - 1))) *
        (N : ℝ) ^ r := by
    let α : ℝ := (k : ℝ) - 1 / 2 + ((k : ℝ) - 1) / (2 * ((r : ℝ) - 1))
    have hα_nn : 0 ≤ α := by
      have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      have hr2' : (2 : ℝ) ≤ r := by exact_mod_cast hr
      have : (0 : ℝ) ≤ (k : ℝ) - 1 / 2 := by linarith
      have : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
      have : (0 : ℝ) < (r : ℝ) - 1 := by linarith
      dsimp only [α]; positivity
    have hα_eq : α = (k : ℝ) + ((k : ℝ) - r) / (2 * ((r : ℝ) - 1)) := by
      have hr2' : (2 : ℝ) ≤ r := by exact_mod_cast hr
      have hr1 : (r : ℝ) - 1 ≠ 0 := by linarith
      dsimp only [α]; field_simp [hr1]; ring
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    let ε₁ : ℝ := ε / (2 * C * (2 : ℝ) ^ α)
    have hε₁_pos : 0 < ε₁ := by positivity
    filter_upwards [Asymptotics.isLittleO_iff.mp hδ_ub hε₁_pos, ha_bounds.1, ha_pos, hb.2,
      hratio.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)), hp_pos, hδ_pos] with
      N hδN ⟨_, ha_hi⟩ ha0 hpar hr_ge hp0 hδ0
    have he_ub := hpar.2.2.2.2.2.2.1
    have hp_le_2m : (p N : ℝ) ≤ 2 * ((m N : ℝ) / N) := by
      have h1 := (le_div_iff₀ hp0).mp hr_ge; linarith
    have hrpow_p : (p N : ℝ) ^ α ≤ (2 : ℝ) ^ α * ((m N : ℝ) / N) ^ α :=
      (Real.rpow_le_rpow hp0.le hp_le_2m hα_nn).trans_eq
        (Real.mul_rpow (by norm_num) (by positivity))
    rw [Real.norm_eq_abs, abs_of_pos hδ0, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hp0.le _)] at hδN
    have hp_mul : (p N : ℝ) ^ (((k : ℝ) - r) / (2 * ((r : ℝ) - 1))) * (p N : ℝ) ^ k =
        (p N : ℝ) ^ α := by
      rw [← Real.rpow_natCast (p N : ℝ) k, ← Real.rpow_add hp0, add_comm, ← hα_eq]
    rw [Real.norm_eq_abs, abs_of_pos ha0, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc a N ≤ 2 * δ N * (p N : ℝ) ^ k * (H N).edgeWeightSum := ha_hi
      _ ≤ 2 * (ε₁ * (p N : ℝ) ^ (((k : ℝ) - r) / (2 * ((r : ℝ) - 1)))) * (p N : ℝ) ^ k *
            (C * (N : ℝ) ^ r) := by gcongr; exact (H N).edgeWeightSum_nonneg
      _ = 2 * C * ε₁ * (p N : ℝ) ^ α * (N : ℝ) ^ r := by rw [← hp_mul]; ring
      _ ≤ 2 * C * ε₁ * ((2 : ℝ) ^ α * ((m N : ℝ) / N) ^ α) * (N : ℝ) ^ r := by gcongr
      _ = ε * (((m N : ℝ) / N) ^ α * (N : ℝ) ^ r) := by
          dsimp only [ε₁]; field_simp [hC.ne', (Real.rpow_pos_of_pos two_pos _).ne']
  have hlog_div_tend : Tendsto (fun N : ℕ ↦
      Real.log ((uniformSubsetMeasure (Fin N) (m N)).real (tailEvent H p δ s N)) /
        (-((a N) ^ 2 / (2 * (((m N : ℝ) / N) ^ (2 * k - 1) * (1 - (m N : ℝ) / N) *
          (H N).degreeVariance * N))))) atTop (𝓝 1) := by
    rcases hs with rfl | rfl
    · refine (uniformDev_tail_upper_tendsto_log_div hr hrk hC H hmax hvar m ht_lb ht_ub
        a ha_pos ha_lb ha_ub).congr fun N ↦ ?_
      rw [tailEvent_eq_uniformDev H p δ (Or.inl rfl) m N]; dsimp only [a]; simp only [one_mul]
    · refine (uniformDev_tail_lower_tendsto_log_div hr hrk hC H hmax hvar m ht_lb ht_ub
        a ha_pos ha_lb ha_ub).congr fun N ↦ ?_
      have hev' :
          tailEvent H p δ (-1) N = {B : Set (Fin N) | (H N).uniformDev (m N) B ≤ -a N} := by
        rw [tailEvent_eq_uniformDev H p δ (Or.inr rfl) m N]; ext B
        simp only [Set.mem_ofPred_eq, a]; constructor <;> intro h <;> linarith
      rw [hev']
  let rateU : ℕ → ℝ := fun N ↦ (a N) ^ 2 /
    (2 * (((m N : ℝ) / N) ^ (2 * k - 1) * (1 - (m N : ℝ) / N) * (H N).degreeVariance * N))
  have ht_pos : ∀ᶠ N : ℕ in atTop, 0 < (m N : ℝ) / N := by
    filter_upwards [hratio.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hp_pos] with N hr_ge hp0
    exact lt_of_lt_of_le (by positivity) ((le_div_iff₀ hp0).mp hr_ge)
  have hrateU_pos : ∀ᶠ N : ℕ in atTop, 0 < rateU N := by
    filter_upwards [ha_pos, hb.2, ht_ub, ht_pos] with N ha0 hpar ht12 ht0
    have hN1 := hpar.1; have hvar_pos := hpar.2.2.2.2.2.2.2.2.1
    have h1mt : 0 < 1 - (m N : ℝ) / N := by linarith
    dsimp only [rateU]; positivity
  have hcostU_pos : ∀ᶠ N : ℕ in atTop, 0 < costUnif k H p δ N (η N) := by
    filter_upwards [h1m_all, hb.2, hp_pos, hp_le12, hδ_pos] with N ⟨_, h1m_pos⟩ hpar hp0 hp12 hδ0
    have hN1 := hpar.1; have hvar_pos := hpar.2.2.2.2.2.2.2.2.1
    have he_pos := hpar.2.2.2.2.2.2.2.2.2.1; have h1mp_pos : 0 < 1 - (p N : ℝ) := by linarith
    dsimp only [costUnif]; positivity
  have hrateU_ratio : Tendsto (fun N : ℕ ↦ rateU N / costUnif k H p δ N (η N)) atTop (𝓝 1) := by
    have hnum : Tendsto (fun N : ℕ ↦
        (a N / ((1 - η N) * δ N * (p N : ℝ) ^ k * (H N).edgeWeightSum)) ^ 2) atTop (𝓝 1) := by
      simpa only [one_pow] using ha_bounds.2.pow 2
    have hden : Tendsto (fun N : ℕ ↦ (((m N : ℝ) / N) / (p N : ℝ)) ^ (2 * k - 1) *
        ((1 - (m N : ℝ) / N) / (1 - (p N : ℝ)))) atTop (𝓝 1) := by
      simpa only [one_pow, mul_one] using (hratio.pow (2 * k - 1)).mul hq_ratio
    have hdiv := hnum.div hden one_ne_zero
    rw [div_one] at hdiv
    refine (hdiv.congr fun _ ↦ rfl).congr' ?_
    filter_upwards [h1m_all, hb.2, hp_pos, hp_le12, hδ_pos, ht_pos, ht_ub] with
      N ⟨_, h1m_pos⟩ hpar hp0 hp12 hδ0 ht0 ht12
    have hN1 := hpar.1; have hvar_pos := hpar.2.2.2.2.2.2.2.2.1
    have he_pos := hpar.2.2.2.2.2.2.2.2.2.1
    have h1mp_pos : 0 < 1 - (p N : ℝ) := by linarith
    have h1mt_pos : 0 < 1 - (m N : ℝ) / N := by linarith
    have h2k_eq : ((p N : ℝ) ^ k) ^ 2 = (p N : ℝ) * (p N : ℝ) ^ (2 * k - 1) := by
      conv_lhs =>
        rw [← pow_mul, mul_comm k 2, show 2 * k = 1 + (2 * k - 1) by omega, pow_add, pow_one]
    dsimp only [Pi.div_apply, rateU, costUnif]; rw [div_pow, div_pow]
    field_simp [hp0.ne', h1mp_pos.ne', hvar_pos.ne', (by positivity : (N : ℝ) ≠ 0),
      hδ0.ne', he_pos.ne', h1m_pos.ne', ht0.ne', h1mt_pos.ne']
    rw [h2k_eq]; ring
  have hPu_pos :
      ∀ᶠ N : ℕ in atTop, 0 < (uniformSubsetMeasure (Fin N) (m N)).real (tailEvent H p δ s N) := by
    filter_upwards [hlog_div_tend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hrateU_pos] with N hlog hru
    have hlog_neg :
        Real.log ((uniformSubsetMeasure (Fin N) (m N)).real (tailEvent H p δ s N)) < 0 := by
      have := (lt_div_iff_of_neg (neg_lt_zero.mpr hru)).mp hlog; linarith
    have hne : (uniformSubsetMeasure (Fin N) (m N)).real (tailEvent H p δ s N) ≠ 0 := fun h0 ↦ by
      rw [h0, Real.log_zero] at hlog_neg; exact lt_irrefl 0 hlog_neg
    exact lt_of_le_of_ne measureReal_nonneg hne.symm
  refine ⟨hPu_pos, squeeze_zero_norm' (a := fun N ↦
    |1 - (Real.log ((uniformSubsetMeasure (Fin N) (m N)).real (tailEvent H p δ s N)) /
      (-rateU N)) * (rateU N / costUnif k H p δ N (η N))| * (1 + C ^ 3)) ?_ ?_⟩
  · filter_upwards [hη_lo, hη_hi, hb.2, hrateU_pos, hcostU_pos] with N hlo hhi hpar hru hcu
    have hrp := hpar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hcirc1 : etaCirc H N ≤ 1 := hpar.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by linarith)
    have hcu_le := hpar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (η N) hlo (hhi.trans hcirc1)
    have hid : (Real.log ((uniformSubsetMeasure (Fin N) (m N)).real (tailEvent H p δ s N)) +
        costUnif k H p δ N (η N)) / rateB k H p δ N =
        (1 - (Real.log ((uniformSubsetMeasure (Fin N) (m N)).real (tailEvent H p δ s N)) /
          (-rateU N)) * (rateU N / costUnif k H p δ N (η N))) *
          (costUnif k H p δ N (η N) / rateB k H p δ N) := by
      field_simp [hrp.ne', hru.ne', hcu.ne']; ring
    rw [Real.norm_eq_abs, hid, abs_mul, abs_of_nonneg (div_nonneg hcu.le hrp.le)]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hrp).mpr hcu_le) (abs_nonneg _)
  · have hprod := hlog_div_tend.mul hrateU_ratio
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hprod
    simpa using hsub.abs.mul_const (1 + C ^ 3)

end UnifiedSeqHelpers


end Papers.arxiv_2012_09280
