module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihong Wu, Jiaming Xu, Sophie H. Yu,
   "Testing correlation of unlabeled random graphs", arXiv:2008.10097 (v4),
   https://arxiv.org/abs/2008.10097v4, DOI: https://doi.org/10.1214/22-aap1786. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2008_10097.DenseERMGF

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Sym.Card
import Papers.arxiv_2008_10097.UnconditionalSecondMoment

/-!
# Dense Erdős–Rényi Impossibility (`thm:er`, `eq:2lowerbound`, `sec:er_dense`)

This module completes the proof of the dense impossibility half of Theorem 2 in Appendix A.3 of
*Testing Correlation of Unlabeled Random Graphs* (Wu, Xu, Yu, `arXiv:2008.10097v4`):

1. **Monotonicity threshold and asymptotics**: `erDenseThresholdS` achieving
   `n * erAlpha (p n) * (s₀ n)^2 = (2 - δ) * log n` with `δ = min ε 1`, `(s₀ n)^2 ≤ n^(-3/4)`,
   `M_nps = n * p * s₀^2 → ∞`, and `β`, `β'` threshold asymptotics.
2. **Orbit-product bounds**: fixed/non-fixed edge-orbit splitting via `er_prod_ge_three_le`.
3. **Case 1 (`n₁ ≤ ⌊α n⌋₊`)**: conditioned second-moment contribution bounded by `1 + o(1)` via
   `exists_integral_exp_n1n2_indicator_le_one_add`.
4. **Case 2 (`⌊α n⌋₊ < n₁ ≤ n`)**: split at `β n = (log M_nps)^2 / M_nps` and
   `β' n = log M_nps / (100 * M_nps)` into Cases 2(a), 2(b) (proved here), and Case 2(c) + main
   converse theorems (completed in `DenseERImpossibilityFinal`).

## Source correspondence

Source file: `main.tex`:
-  (, `main.tex:1009-1018`) and
  (`main.tex:9228-9506`): `er_dense_case1_bound`, `er_dense_case2a_tendsto_zero`,
  `er_dense_case2b_tendsto_zero` (continued in `DenseERImpossibilityFinal`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology Finset BigOperators

namespace Papers.arxiv_2008_10097

/-- Discrete measurable space on `Equiv.Perm (Fin n)`. -/
local instance instMeasurableSpacePermFinDenseImp (n : ℕ) :
    MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-- Measurable singletons on `Equiv.Perm (Fin n)`. -/
local instance instMeasurableSingletonClassPermFinDenseImp (n : ℕ) :
    MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩

/-! ### 1. Monotonicity Threshold `s₀` and Asymptotics -/

section ThresholdSetup

/-- Threshold correlation parameter `s₀(n) = min (√((2 - δ) log n / (n α(p n)))) 1`. -/
noncomputable def erDenseThresholdS (δ : ℝ) (p : ℕ → unitInterval) (n : ℕ) : unitInterval :=
  ⟨min √((2 - δ) * Real.log (n : ℝ) / ((n : ℝ) * erAlpha (p n : ℝ))) 1,
    le_min (Real.sqrt_nonneg _) zero_le_one, min_le_right _ _⟩

/-- Definitional unfolding of `erDenseThresholdS`. -/
theorem erDenseThresholdS_def (δ : ℝ) (p : ℕ → unitInterval) (n : ℕ) :
    (erDenseThresholdS δ p n : ℝ) =
      min √((2 - δ) * Real.log (n : ℝ) / ((n : ℝ) * erAlpha (p n : ℝ))) 1 := by
  unfold erDenseThresholdS; rfl

lemma one_le_integral_rnDeriv_sq {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hL2 : Integrable (fun x ↦ (P.rnDeriv Q x).toReal ^ 2) Q) :
    1 ≤ ∫ x, (P.rnDeriv Q x).toReal ^ 2 ∂Q := by
  set L : Ω → ℝ := fun x ↦ (P.rnDeriv Q x).toReal
  have hL_int : Integrable L Q := Measure.integrable_toReal_rnDeriv
  have hL1 : ∫ x, L x ∂Q = 1 := by rw [Measure.integral_toReal_rnDeriv hPQ, probReal_univ]
  have h0 : 0 ≤ ∫ x, (L x - 1) ^ 2 ∂Q := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub_int : Integrable (fun x ↦ L x ^ 2 - 2 * L x) Q := hL2.sub (hL_int.const_mul 2)
  rw [show (fun x ↦ (L x - 1) ^ 2) = fun x ↦ (L x ^ 2 - 2 * L x) + 1 from funext fun _ ↦ by ring,
    integral_add hsub_int (integrable_const 1), integral_sub hL2 (hL_int.const_mul 2),
    integral_const_mul, integral_const, probReal_univ, one_smul] at h0
  linarith

lemma not_achievesWeakDetection_of_probTvDist_tendsto_zero
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P Q : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
    (htv : Tendsto (fun n ↦ probTvDist (P n) (Q n)) atTop (𝓝 0)) :
    ¬ ∃ (T : ∀ n, Ω n → ℝ) (τ : ℕ → ℝ),
      (∀ n, Measurable (T n)) ∧ AchievesWeakDetection P Q T τ := by
  rintro ⟨T, τ, hT, hweak⟩; rw [achievesWeakDetection_iff] at hweak
  have hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun n ↦ (P n).real {ω | T n ω < τ n} + (Q n).real {ω | τ n ≤ T n ω}) :=
    isBoundedUnder_of ⟨(2 : ℝ), fun n ↦
      (add_le_add measureReal_le_one measureReal_le_one).trans (by norm_num)⟩
  set L := limsup (fun n ↦ (P n).real {ω | T n ω < τ n} + (Q n).real {ω | τ n ≤ T n ω}) atTop
  set c := (1 - L) / 2; have hc : 0 < c := by dsimp [c]; linarith
  obtain ⟨n, hlt, htvn⟩ := ((eventually_lt_of_limsup_lt (by dsimp [c]; linarith : L < 1 - c)
    hbdd).and (htv.eventually (gt_mem_nhds hc))).exists
  linarith [one_sub_probTvDist_le_testingError (P n) (Q n) (hT n) (τ n)]

lemma choose_two_le_sq_div_two (m : ℕ) : (m.choose 2 : ℝ) ≤ (m : ℝ) ^ 2 / 2 := by
  have : (2 : ℝ) * (m.choose 2 : ℝ) ≤ (m : ℝ) ^ 2 := by
    rw [sq]; exact_mod_cast two_mul_choose_two m ▸ Nat.mul_le_mul_left m (Nat.sub_le m 1)
  linarith

private lemma sq_le_four_mul_choose_two {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ^ 2 ≤ 4 * (k.choose 2 : ℝ) := by
  have h1 : k ≤ 2 * (k - 1) := by omega
  have h2 : k * k ≤ 2 * (k * (k - 1)) := by nlinarith
  have h3 : 2 * k.choose 2 = k * (k - 1) := two_mul_choose_two k
  rw [sq]; exact_mod_cast (by linarith [h2, h3] : k * k ≤ 4 * k.choose 2)

lemma nodeOrbitCount_one_le_card {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) : nodeOrbitCount σ 1 ≤ Fintype.card V := by
  rw [nodeOrbitCount_def, ← Equiv.Perm.cycleCount_eq_card_cycleOrbit_filter]
  have := σ.mul_cycleCount_eq_card_filter 1
  have := Finset.card_le_univ (Finset.univ.filter fun v : V ↦ σ.cycleLength v = 1)
  omega

private lemma erCorr_le_s (p s : unitInterval) (hps : (p : ℝ) * (s : ℝ) < 1) :
    erCorr p s ≤ (s : ℝ) := by
  rw [erCorr_def, div_le_iff₀ (sub_pos.mpr hps)]
  have h1 : 0 ≤ (p : ℝ) * (s : ℝ) * (1 - (s : ℝ)) :=
    mul_nonneg (mul_nonneg p.2.1 s.2.1) (sub_nonneg.mpr s.2.2)
  linarith

lemma erKL_bounds {p c : ℝ} (hc : 0 < c) (hp0 : 0 < p) (hpc : p ≤ 1 - c) :
    c ^ 2 / 2 ≤ Real.log (1 / p) - 1 + p ∧
    Real.log (1 / p) - 1 + p ≤ Real.log (1 / p) ∧
    p * c ^ 2 / 2 ≤ erAlpha p ∧
    0 < Real.log (1 / p) ∧
    1 + Real.log (1 / p) ≤ (4 + 6 / c ^ 2) * (Real.log (1 / p) - 1 + p) := by
  have hp1 : p < 1 := by linarith
  have hK_ge : c ^ 2 / 2 ≤ Real.log (1 / p) - 1 + p := by
    have hsq : c ^ 2 ≤ (1 - p) ^ 2 := pow_le_pow_left₀ hc.le (by linarith) 2
    have hmul := mul_one_sub_sq_div_two_le_erAlpha hp0 hp1.le
    rw [erAlpha_def] at hmul
    exact (div_le_div_of_nonneg_right hsq zero_le_two).trans
      (le_of_mul_le_mul_left (by linarith) hp0)
  have hα_ge : p * c ^ 2 / 2 ≤ erAlpha p := by rw [erAlpha_def]; nlinarith
  have hlog_pos : 0 < Real.log (1 / p) := Real.log_pos ((one_lt_div hp0).mpr hp1)
  refine ⟨hK_ge, by linarith, hα_ge, hlog_pos, ?_⟩
  have hpos_K : 0 ≤ Real.log (1 / p) - 1 + p := le_trans (by positivity) hK_ge
  by_cases hlog2 : 2 ≤ Real.log (1 / p)
  · have : Real.log (1 / p) ≤ 2 * (Real.log (1 / p) - 1 + p) := by linarith
    nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 6) (sq_nonneg c)]
  · have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
    have h2 : (3 : ℝ) ≤ (6 / c ^ 2) * (Real.log (1 / p) - 1 + p) :=
      calc (3 : ℝ) = (6 / c ^ 2) * (c ^ 2 / 2) := by field_simp [hc2.ne']; ring
        _ ≤ (6 / c ^ 2) * (Real.log (1 / p) - 1 + p) :=
            mul_le_mul_of_nonneg_left hK_ge (by positivity)
    nlinarith [not_le.mp hlog2]

private lemma tendsto_log_div_rpow_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ r) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

private lemma tendsto_rpow_neg_nat_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-r)) atTop (𝓝 0) :=
  (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hr).comp
    tendsto_natCast_atTop_atTop)).congr' ((eventually_ge_atTop 1).mono fun n hn ↦
      (Real.rpow_neg (by positivity : (0 : ℝ) ≤ n) r).symm)

private lemma tendsto_log_sq_div_id_real :
    Tendsto (fun x : ℝ ↦ Real.log x ^ 2 / x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ (Real.log x / x ^ (1 / 2 : ℝ)) ^ 2) atTop (𝓝 0) := by
    simpa using ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      ).tendsto_div_nhds_zero).pow 2
  refine h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  dsimp only; rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hx.le]; norm_num

lemma erDenseThresholdS_asymptotics {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c)
    {p : ℕ → unitInterval} (hp0 : ∀ᶠ n : ℕ in atTop, 0 < (p n : ℝ))
    (hpc : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ 1 - c)
    (hp_dense : Tendsto (fun n : ℕ ↦ Real.log (1 / (p n : ℝ)) / Real.log (n : ℝ))
      atTop (𝓝 0)) :
    let δ := min ε 1
    let s₀ := erDenseThresholdS δ p
    let M := fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) * (s₀ n : ℝ) ^ 2
    (∀ᶠ n : ℕ in atTop, 0 < (s₀ n : ℝ) ∧ (s₀ n : ℝ) < 1 / 8 ∧ (p n : ℝ) * (s₀ n : ℝ) < 1) ∧
    (∀ᶠ n : ℕ in atTop, (n : ℝ) * erAlpha (p n : ℝ) * (s₀ n : ℝ) ^ 2 =
      (2 - δ) * Real.log (n : ℝ)) ∧
    (∀ᶠ n : ℕ in atTop, (s₀ n : ℝ) ^ 2 ≤ (n : ℝ) ^ (-(3 / 4 : ℝ))) ∧
    Tendsto (fun n : ℕ ↦ (s₀ n : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (s₀ n : ℝ) ^ 4) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (s₀ n : ℝ) ^ 6) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ erAlpha (p n : ℝ) * (n : ℝ)) atTop atTop ∧
    Tendsto (fun n : ℕ ↦ Real.log (erAlpha (p n : ℝ) * (n : ℝ)) / Real.log (n : ℝ))
      atTop (𝓝 1) ∧
    Tendsto M atTop atTop ∧
    (∀ᶠ n : ℕ in atTop, M n ≤ (4 / c ^ 2) * Real.log (n : ℝ)) ∧
    Tendsto (fun n : ℕ ↦ Real.log (M n) / Real.log (n : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.log (1 / (p n : ℝ))) atTop atTop := by
  intro δ s₀ M
  have hδ0 : 0 < δ := lt_min hε zero_lt_one; have hδ1 : δ ≤ 1 := min_le_right _ _
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_pow_zero := tendsto_log_div_rpow_zero (by norm_num : (0 : ℝ) < 1 / 8)
  have hinv_p_ub : ∀ᶠ n : ℕ in atTop, 1 / (p n : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, hp0,
      hp_dense.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))] with n hn2 hp0n hden
    have hn_pos : (0 : ℝ) < n := by positivity
    have hmul := (div_le_iff₀ (Real.log_pos (by exact_mod_cast hn2))).mp hden
    calc 1 / (p n : ℝ) = Real.exp (Real.log (1 / (p n : ℝ))) :=
          (Real.exp_log (one_div_pos.mpr hp0n)).symm
      _ ≤ Real.exp ((1 / 8 : ℝ) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (n : ℝ) ^ (1 / 8 : ℝ) := by rw [Real.rpow_def_of_pos hn_pos, mul_comm]
  have hp_lb : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ (p n : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, hp0, hinv_p_ub] with n hn2 hp0n hinv
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [Real.rpow_neg hn_pos.le, ← one_div]
    exact (one_div_le_one_div_of_le (one_div_pos.mpr hp0n) hinv).trans_eq (one_div_one_div _)
  have hαn_lb : ∀ᶠ n : ℕ in atTop, (c ^ 2 / 2) * (n : ℝ) ^ (7 / 8 : ℝ) ≤
      (n : ℝ) * erAlpha (p n : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, hp0, hpc, hp_lb] with n hn2 hp0n hpcn hplb
    have hn_pos : (0 : ℝ) < n := by positivity
    have ⟨_, _, hα_ge, _, _⟩ := erKL_bounds hc hp0n hpcn
    calc (c ^ 2 / 2) * (n : ℝ) ^ (7 / 8 : ℝ)
        = (n : ℝ) * ((n : ℝ) ^ (-(1 / 8 : ℝ)) * c ^ 2 / 2) := by
          rw [show (7 / 8 : ℝ) = 1 + (-(1 / 8 : ℝ)) by norm_num, Real.rpow_add hn_pos,
            Real.rpow_one]; ring
      _ ≤ (n : ℝ) * ((p n : ℝ) * c ^ 2 / 2) := by gcongr
      _ ≤ (n : ℝ) * erAlpha (p n : ℝ) := by gcongr
  have harg_rpow : ∀ᶠ n : ℕ in atTop,
      (2 - δ) * Real.log (n : ℝ) / ((n : ℝ) * erAlpha (p n : ℝ)) ≤ (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 2, hαn_lb,
      hlog_pow_zero.eventually (ge_mem_nhds (by positivity : 0 < c ^ 2 / 4))] with
      n hn2 hlb hlogn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hdiv : Real.log (n : ℝ) ≤ (c ^ 2 / 4) * (n : ℝ) ^ (1 / 8 : ℝ) :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp hlogn
    calc (2 - δ) * Real.log (n : ℝ) / ((n : ℝ) * erAlpha (p n : ℝ))
        ≤ 2 * ((c ^ 2 / 4) * (n : ℝ) ^ (1 / 8 : ℝ)) /
            ((c ^ 2 / 2) * (n : ℝ) ^ (7 / 8 : ℝ)) := by gcongr; linarith
      _ = (n : ℝ) ^ (1 / 8 : ℝ) / (n : ℝ) ^ (7 / 8 : ℝ) := by field_simp [hc.ne']; ring
      _ = (n : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [← Real.rpow_sub hn_pos]; norm_num
  have hs0_lt_one : ∀ᶠ n : ℕ in atTop,
      (2 - δ) * Real.log (n : ℝ) / ((n : ℝ) * erAlpha (p n : ℝ)) < 1 / 64 := by
    filter_upwards [eventually_ge_atTop 5000, harg_rpow] with n hn5000 harg
    have hn_pos : (0 : ℝ) < n := by positivity
    have h1 : (64 : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.lt_sqrt (by norm_num)]; exact_mod_cast (by omega : 4096 < n)
    have h64 : (64 : ℝ) < (n : ℝ) ^ (3 / 4 : ℝ) :=
      h1.trans_le (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
        (by norm_num))
    refine harg.trans_lt ?_
    rw [Real.rpow_neg hn_pos.le, inv_lt_comm₀ (by positivity) (by norm_num)]; linarith
  have hs0_eq : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * erAlpha (p n : ℝ) * (s₀ n : ℝ) ^ 2 = (2 - δ) * Real.log (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, hαn_lb, hs0_lt_one] with n hn2 hlb hlt
    have hden_pos : 0 < (n : ℝ) * erAlpha (p n : ℝ) := lt_of_lt_of_le (by positivity) hlb
    have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hsqrt_le : √((2 - δ) * Real.log (n : ℝ) / ((n : ℝ) * erAlpha (p n : ℝ))) ≤ 1 := by
      rw [Real.sqrt_le_one]; linarith
    rw [erDenseThresholdS_def, min_eq_left hsqrt_le,
      Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith) hlog0) hden_pos.le)]
    exact mul_div_cancel₀ _ hden_pos.ne'
  have hs0_bounds : ∀ᶠ n : ℕ in atTop,
      0 < (s₀ n : ℝ) ∧ (s₀ n : ℝ) < 1 / 8 ∧ (p n : ℝ) * (s₀ n : ℝ) < 1 := by
    filter_upwards [eventually_ge_atTop 2, hαn_lb, hs0_lt_one] with n hn2 hlb hlt
    have hden_pos : 0 < (n : ℝ) * erAlpha (p n : ℝ) := lt_of_lt_of_le (by positivity) hlb
    have harg_pos : 0 < (2 - δ) * Real.log (n : ℝ) / ((n : ℝ) * erAlpha (p n : ℝ)) :=
      div_pos (mul_pos (by linarith) (Real.log_pos (by exact_mod_cast hn2))) hden_pos
    have hsqrt_lt : √((2 - δ) * Real.log (n : ℝ) / ((n : ℝ) * erAlpha (p n : ℝ))) < 1 / 8 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    have hs_eq : (s₀ n : ℝ) = √((2 - δ) * Real.log (n : ℝ) / ((n : ℝ) * erAlpha (p n : ℝ))) := by
      rw [erDenseThresholdS_def]; exact min_eq_left (hsqrt_lt.le.trans (by norm_num))
    exact ⟨hs_eq ▸ Real.sqrt_pos.mpr harg_pos, hs_eq ▸ hsqrt_lt,
      by nlinarith [(p n).2.2, (s₀ n).2.1]⟩
  have hs0_rpow : ∀ᶠ n : ℕ in atTop, (s₀ n : ℝ) ^ 2 ≤ (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 2, hαn_lb, harg_rpow] with n hn2 hlb harg
    have hden_pos : 0 < (n : ℝ) * erAlpha (p n : ℝ) := lt_of_lt_of_le (by positivity) hlb
    have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hmin_le : (s₀ n : ℝ) ≤ √((2 - δ) * Real.log (n : ℝ) / ((n : ℝ) * erAlpha (p n : ℝ))) :=
      (erDenseThresholdS_def δ p n).symm ▸ min_le_left _ _
    exact ((pow_le_pow_left₀ (s₀ n).2.1 hmin_le 2).trans_eq (Real.sq_sqrt
      (div_nonneg (mul_nonneg (by linarith) hlog0) hden_pos.le))).trans harg
  have hs0_lim : Tendsto (fun n : ℕ ↦ (s₀ n : ℝ)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun n ↦ (s₀ n).2.1)
      (Eventually.of_forall fun n ↦ (Real.sqrt_sq (s₀ n).2.1).symm.le) (by
        simpa using (squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) hs0_rpow
          (tendsto_rpow_neg_nat_zero (by norm_num : (0 : ℝ) < 3 / 4))).sqrt)
  have hns4 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (s₀ n : ℝ) ^ 4) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      (tendsto_rpow_neg_nat_zero (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [eventually_ge_atTop 1, hs0_rpow] with n hn1 hsq
    have hn_pos : (0 : ℝ) < n := by positivity
    calc (n : ℝ) * (s₀ n : ℝ) ^ 4 = (n : ℝ) * ((s₀ n : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ (n : ℝ) * ((n : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 := by gcongr
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [Real.rpow_one, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; norm_num
      _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
  have hn2s6 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (s₀ n : ℝ) ^ 6) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      (tendsto_rpow_neg_nat_zero (by norm_num : (0 : ℝ) < 1 / 4))
    filter_upwards [eventually_ge_atTop 1, hs0_rpow] with n hn1 hsq
    have hn_pos : (0 : ℝ) < n := by positivity
    calc (n : ℝ) ^ 2 * (s₀ n : ℝ) ^ 6 = (n : ℝ) ^ 2 * ((s₀ n : ℝ) ^ 2) ^ 3 := by ring
      _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ (-(3 / 4 : ℝ))) ^ 3 := by gcongr
      _ = (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-(9 / 4 : ℝ)) := by
          rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_natCast _ 3,
            ← Real.rpow_mul hn_pos.le]; norm_num
      _ = (n : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
  have hαn_top : Tendsto (fun n : ℕ ↦ erAlpha (p n : ℝ) * (n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop (hαn_lb.mono fun n h ↦ by simpa [mul_comm] using h)
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 8)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity))
  have hlog_αn :
      Tendsto (fun n : ℕ ↦ Real.log (erAlpha (p n : ℝ) * (n : ℝ)) / Real.log (n : ℝ))
        atTop (𝓝 1) := by
    have hlo : Tendsto (fun n : ℕ ↦ 1 - Real.log (1 / (p n : ℝ)) / Real.log (n : ℝ) +
        Real.log (c ^ 2 / 2) / Real.log (n : ℝ)) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hp_dense).add
        (tendsto_const_nhds.div_atTop hlog_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 2, hp0, hpc] with n hn2 hp0n hpcn
      have hn_pos : (0 : ℝ) < n := by positivity
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
      have ⟨_, _, hα_ge, _, _⟩ := erKL_bounds hc hp0n hpcn
      have h1 := Real.log_le_log (by positivity)
        (by nlinarith : (n : ℝ) * (p n : ℝ) * (c ^ 2 / 2) ≤ erAlpha (p n : ℝ) * (n : ℝ))
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hn_pos.ne' hp0n.ne',
        show Real.log (p n : ℝ) = -Real.log (1 / (p n : ℝ)) by
          rw [one_div, Real.log_inv, neg_neg]] at h1
      calc _ = (Real.log (n : ℝ) - Real.log (1 / (p n : ℝ)) + Real.log (c ^ 2 / 2)) /
              Real.log (n : ℝ) := by field_simp [hlog_pos.ne']
        _ ≤ Real.log (erAlpha (p n : ℝ) * (n : ℝ)) / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hlog_pos.le
    · filter_upwards [eventually_ge_atTop 2, hp0, hpc] with n hn2 hp0n hpcn
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
      have hα_pos : 0 < erAlpha (p n : ℝ) := erAlpha_pos hp0n (by linarith)
      have hα_le := erAlpha_le_half hp0n.le (p n).2.2
      exact (div_le_one hlog_pos).mpr
        (Real.log_le_log (mul_pos hα_pos (by positivity)) (by nlinarith))
  have hinv_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.log (1 / (p n : ℝ)))
      atTop atTop := by
    refine tendsto_atTop.mpr fun B ↦ ?_
    set R : ℝ := max B 1
    filter_upwards [eventually_ge_atTop 2, hp0, hpc,
      hp_dense.eventually (ge_mem_nhds (inv_pos.mpr (by positivity : 0 < R)))] with
      n hn2 hp0n hpcn hden
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have ⟨_, _, _, hlogp_pos, _⟩ := erKL_bounds hc hp0n hpcn
    have h2 : R * Real.log (1 / (p n : ℝ)) ≤ Real.log (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left ((div_le_iff₀ hlogn_pos).mp hden) (by positivity : 0 ≤ R)
      rwa [← mul_assoc, mul_inv_cancel₀ (by positivity : R ≠ 0), one_mul] at this
    exact (le_max_left B 1).trans ((le_div_iff₀ hlogp_pos).mpr h2)
  have hM_bounds : ∀ᶠ n : ℕ in atTop,
      (2 - δ) * (Real.log (n : ℝ) / Real.log (1 / (p n : ℝ))) ≤ M n ∧
      M n ≤ (4 / c ^ 2) * Real.log (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, hp0, hpc, hs0_eq] with n hn2 hp0n hpcn heq
    have ⟨hK_ge, hK_le, _, hlogp_pos, _⟩ := erKL_bounds hc hp0n hpcn
    have hMK : M n * (Real.log (1 / (p n : ℝ)) - 1 + (p n : ℝ)) =
        (2 - δ) * Real.log (n : ℝ) := by dsimp [M]; rw [erAlpha_def] at heq; linarith
    have hM_nn : 0 ≤ M n := by dsimp [M]; positivity
    constructor
    · calc (2 - δ) * (Real.log (n : ℝ) / Real.log (1 / (p n : ℝ)))
          = (M n * (Real.log (1 / (p n : ℝ)) - 1 + (p n : ℝ))) / Real.log (1 / (p n : ℝ)) := by
            rw [← mul_div_assoc, ← hMK]
        _ ≤ (M n * Real.log (1 / (p n : ℝ))) / Real.log (1 / (p n : ℝ)) := by gcongr
        _ = M n := mul_div_cancel_right₀ _ hlogp_pos.ne'
    · have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hM_le1 : M n * (c ^ 2 / 2) ≤ (2 - δ) * Real.log (n : ℝ) :=
        (mul_le_mul_of_nonneg_left hK_ge hM_nn).trans_eq hMK
      calc M n ≤ (2 - δ) * Real.log (n : ℝ) / (c ^ 2 / 2) :=
            (le_div_iff₀ (by positivity)).mpr hM_le1
        _ ≤ (2 * Real.log (n : ℝ)) / (c ^ 2 / 2) := by gcongr; linarith
        _ = (4 / c ^ 2) * Real.log (n : ℝ) := by ring
  have hM_top : Tendsto M atTop atTop :=
    tendsto_atTop_mono' atTop (hM_bounds.mono fun _ h ↦ h.1)
      (hinv_top.const_mul_atTop (by linarith))
  have hM_ub : ∀ᶠ n : ℕ in atTop, M n ≤ (4 / c ^ 2) * Real.log (n : ℝ) :=
    hM_bounds.mono fun _ h ↦ h.2
  have hlog_M : Tendsto (fun n : ℕ ↦ Real.log (M n) / Real.log (n : ℝ)) atTop (𝓝 0) := by
    have hup : Tendsto (fun n : ℕ ↦ Real.log (4 / c ^ 2) / Real.log (n : ℝ) +
        Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop hlog_top).add
        ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hlog_top)
    refine squeeze_zero' ?_ ?_ hup
    · filter_upwards [eventually_ge_atTop 2, hM_top.eventually_ge_atTop 1] with n hn2 hM1
      exact div_nonneg (Real.log_nonneg hM1)
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
    · filter_upwards [eventually_ge_atTop 2, hM_top.eventually_ge_atTop 1, hM_ub] with
        n hn2 hM1 hMle
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
      have hlogM_le := Real.log_le_log (by linarith) hMle
      rw [Real.log_mul (by positivity) hlogn_pos.ne'] at hlogM_le
      calc Real.log (M n) / Real.log (n : ℝ)
          ≤ (Real.log (4 / c ^ 2) + Real.log (Real.log (n : ℝ))) / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_right hlogM_le hlogn_pos.le
        _ = Real.log (4 / c ^ 2) / Real.log (n : ℝ) +
            Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := by ring
  exact ⟨hs0_bounds, hs0_eq, hs0_rpow, hs0_lim, hns4, hn2s6, hαn_top, hlog_αn,
    hM_top, hM_ub, hlog_M, hinv_top⟩

/-- Upper split threshold `β_n = (log M_n)^2 / M_n` separating Case 2(a) and Case 2(b). -/
@[expose] noncomputable def erBeta (M : ℕ → ℝ) (n : ℕ) : ℝ := Real.log (M n) ^ 2 / M n

/-- Lower split threshold `β'_n = log M_n / (100 M_n)` separating Case 2(b) and Case 2(c). -/
@[expose] noncomputable def erBetaPrime (M : ℕ → ℝ) (n : ℕ) : ℝ := Real.log (M n) / (100 * M n)

/-- Definitional unfolding of `erBetaPrime`. -/
theorem erBetaPrime_def (M : ℕ → ℝ) (n : ℕ) :
    erBetaPrime M n = Real.log (M n) / (100 * M n) := rfl

lemma erBeta_asymptotics {c : ℝ} (hc : 0 < c) {M : ℕ → ℝ}
    (hM_top : Tendsto M atTop atTop)
    (hM_ub : ∀ᶠ n : ℕ in atTop, M n ≤ (4 / c ^ 2) * Real.log (n : ℝ)) :
    Tendsto (erBeta M) atTop (𝓝 0) ∧
    Tendsto (erBetaPrime M) atTop (𝓝 0) ∧
    (∀ᶠ n : ℕ in atTop, 0 < erBetaPrime M n ∧ erBetaPrime M n ≤ erBeta M n ∧ erBeta M n ≤ 1) ∧
    Tendsto (fun n : ℕ ↦ erBetaPrime M n * (n : ℝ)) atTop atTop ∧
    Tendsto (fun n : ℕ ↦ erBeta M n * (n : ℝ)) atTop atTop ∧
    (∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) * Real.log (n : ℝ) ≤
      Real.log (erBetaPrime M n * (n : ℝ))) := by
  have hβ_lim : Tendsto (erBeta M) atTop (𝓝 0) := tendsto_log_sq_div_id_real.comp hM_top
  have hβ'_lim : Tendsto (erBetaPrime M) atTop (𝓝 0) := by
    have h : Tendsto (fun n ↦ (Real.log (M n) / M n) / 100) atTop (𝓝 0) := by
      simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hM_top).div_const 100
    exact h.congr fun n ↦ by dsimp [erBetaPrime]; ring
  have hrel : ∀ᶠ n : ℕ in atTop,
      0 < erBetaPrime M n ∧ erBetaPrime M n ≤ erBeta M n ∧ erBeta M n ≤ 1 := by
    filter_upwards [hM_top.eventually_ge_atTop (Real.exp 1),
      hβ_lim.eventually (ge_mem_nhds zero_lt_one)] with n hMe hβ1
    have hM_pos : 0 < M n := lt_of_lt_of_le (Real.exp_pos 1) hMe
    have hlog1 : 1 ≤ Real.log (M n) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hMe
    refine ⟨by dsimp [erBetaPrime]; positivity, ?_, hβ1⟩
    dsimp [erBetaPrime, erBeta]
    exact (div_le_div_of_nonneg_left (by positivity) hM_pos (by linarith)).trans
      (div_le_div_of_nonneg_right (by nlinarith) hM_pos.le)
  have hlog_pow_zero := tendsto_log_div_rpow_zero (by norm_num : (0 : ℝ) < 1 / 8)
  have hβ'n_lb : ∀ᶠ n : ℕ in atTop,
      (c ^ 2 / 400) * (n : ℝ) ^ (7 / 8 : ℝ) ≤ erBetaPrime M n * (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, hM_top.eventually_ge_atTop (Real.exp 1), hM_ub,
      hlog_pow_zero.eventually (ge_mem_nhds zero_lt_one)] with n hn2 hMe hMle hlogn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hM_pos : 0 < M n := lt_of_lt_of_le (Real.exp_pos 1) hMe
    have hlogM1 : 1 ≤ Real.log (M n) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hMe
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have hlog_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
      simpa only [one_mul] using (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp hlogn
    calc (c ^ 2 / 400) * (n : ℝ) ^ (7 / 8 : ℝ)
        = (n : ℝ) / (100 * ((4 / c ^ 2) * (n : ℝ) ^ (1 / 8 : ℝ))) := by
          rw [show (7 / 8 : ℝ) = 1 - 1 / 8 by norm_num, Real.rpow_sub hn_pos, Real.rpow_one]
          field_simp [hc.ne']; ring
      _ ≤ (n : ℝ) / (100 * ((4 / c ^ 2) * Real.log (n : ℝ))) := by gcongr
      _ ≤ (n : ℝ) / (100 * M n) := by gcongr
      _ ≤ Real.log (M n) * (n : ℝ) / (100 * M n) :=
          div_le_div_of_nonneg_right (le_mul_of_one_le_left hn_pos.le hlogM1) (by positivity)
      _ = erBetaPrime M n * (n : ℝ) := by dsimp [erBetaPrime]; ring
  have hβ'n_top : Tendsto (fun n : ℕ ↦ erBetaPrime M n * (n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop hβ'n_lb (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 8)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity))
  have hβn_top : Tendsto (fun n : ℕ ↦ erBeta M n * (n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop (hrel.mono fun n ⟨_, hle, _⟩ ↦
      mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n)) hβ'n_top
  have hlog_β'n : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log (erBetaPrime M n * (n : ℝ)) := by
    have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 2, hβ'n_lb,
      hlog_top.eventually_ge_atTop (-(8 / 3) * Real.log (c ^ 2 / 400))] with n hn2 hlb hlogn
    have hn_pos : (0 : ℝ) < n := by positivity
    have h1 := Real.log_le_log (by positivity : 0 < (c ^ 2 / 400) * (n : ℝ) ^ (7 / 8 : ℝ)) hlb
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hn_pos _).ne',
      Real.log_rpow hn_pos] at h1
    linarith
  exact ⟨hβ_lim, hβ'_lim, hrel, hβ'n_top, hβn_top, hlog_β'n⟩

end ThresholdSetup

/-! ### 2. Orbit-Product Splitting Bounds -/

section OrbitProductSplit

private lemma prod_Icc_one_split {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (φ : ℕ → ℝ) :
    (∏ k ∈ Finset.Icc 1 ((Fintype.card V).choose 2), (φ k) ^ (edgeOrbitCount σ k)) =
      (φ 1) ^ (edgeOrbitCount σ 1) * (φ 2) ^ (edgeOrbitCount σ 2) *
        ∏ k ∈ Finset.Icc 3 ((Fintype.card V).choose 2), (φ k) ^ (edgeOrbitCount σ k) := by
  set m := max 2 ((Fintype.card V).choose 2)
  have hzero : ∀ k, (Fintype.card V).choose 2 < k → edgeOrbitCount σ k = 0 := by
    intro k hk
    rw [edgeOrbitCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro O hO _
    rw [allEdgeOrbits_def] at hO
    obtain ⟨e₀, -, rfl⟩ := Finset.mem_image.mp hO
    have hc : #(edgeOrbit σ e₀) ≤ (Fintype.card V).choose 2 := by
      rw [card_edgeOrbit]
      exact ((graphEdgePerm σ).cycleLength_le_card e₀).trans_eq
        (Sym2.card_subtype_not_diag (α := V))
    omega
  have hext (a : ℕ) : (∏ k ∈ Finset.Icc a ((Fintype.card V).choose 2),
      (φ k) ^ (edgeOrbitCount σ k)) = ∏ k ∈ Finset.Icc a m, (φ k) ^ (edgeOrbitCount σ k) :=
    Finset.prod_subset (Finset.Icc_subset_Icc_right (le_max_right _ _)) fun k hk hnot ↦ by
      simp only [Finset.mem_Icc] at hk hnot
      rw [hzero k (by omega), pow_zero]
  rw [hext 1, hext 3, show Finset.Icc 1 m = insert 1 (insert 2 (Finset.Icc 3 m)) by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.prod_insert (by simp), Finset.prod_insert (by simp), ← mul_assoc]

private lemma er_prod_ge_three_s_le {n : ℕ} {p s : unitInterval}
    (hps : (p : ℝ) * (s : ℝ) < 1) (σ : Equiv.Perm (Fin n)) :
    (∏ k ∈ Finset.Icc 3 ((Fintype.card (Fin n)).choose 2),
      (1 + erCorr p s ^ (2 * k)) ^ (edgeOrbitCount σ k)) ≤
      Real.exp ((n : ℝ) ^ 2 * (s : ℝ) ^ 6 / 2) := by
  refine (er_prod_ge_three_le p s σ).trans (Real.exp_le_exp.mpr ?_)
  rw [Fintype.card_fin]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (erCorr_nonneg p s) (erCorr_le_s p s hps) 6) (sq_nonneg _)) zero_le_two

private lemma er_prod_allEdgeOrbits_le {n : ℕ} {p s : unitInterval}
    (hps : (p : ℝ) * (s : ℝ) < 1) (σ : Equiv.Perm (Fin n)) :
    (∏ O ∈ allEdgeOrbits σ, (1 + erCorr p s ^ (2 * #O))) ≤
      Real.exp ((n : ℝ) ^ 2 * (s : ℝ) ^ 6 / 2) *
        Real.exp ((s : ℝ) ^ 2 / 2 * (nodeOrbitCount σ 1 : ℝ) ^ 2 +
          (s : ℝ) ^ 2 * (nodeOrbitCount σ 2 : ℝ) +
          (s : ℝ) ^ 4 * (edgeOrbitCount σ 2 : ℝ)) := by
  set ρ := erCorr p s
  have hρ0 : 0 ≤ ρ := erCorr_nonneg p s; have hρs : ρ ≤ (s : ℝ) := erCorr_le_s p s hps
  rw [prod_allEdgeOrbits_eq_prod_Icc σ (fun k ↦ 1 + ρ ^ (2 * k)),
    prod_Icc_one_split σ (fun k ↦ 1 + ρ ^ (2 * k)), mul_comm _ (∏ k ∈ Finset.Icc 3 _, _)]
  have h1 : (1 + ρ ^ (2 * 1)) ^ (edgeOrbitCount σ 1) ≤
      Real.exp ((s : ℝ) ^ 2 / 2 * (nodeOrbitCount σ 1 : ℝ) ^ 2 +
        (s : ℝ) ^ 2 * (nodeOrbitCount σ 2 : ℝ)) := by
    have hbase : 1 + ρ ^ (2 * 1) ≤ Real.exp ((s : ℝ) ^ 2) := by
      have hsq : ρ ^ (2 * 1) ≤ (s : ℝ) ^ 2 := by rw [mul_one]; exact pow_le_pow_left₀ hρ0 hρs 2
      exact (by linarith : 1 + ρ ^ (2 * 1) ≤ (s : ℝ) ^ 2 + 1).trans (Real.add_one_le_exp _)
    refine (pow_le_pow_left₀ (by positivity) hbase _).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp, edgeOrbitCount_one, Nat.cast_add]
    nlinarith [choose_two_le_sq_div_two (nodeOrbitCount σ 1), sq_nonneg (s : ℝ)]
  have h2 : (1 + ρ ^ (2 * 2)) ^ (edgeOrbitCount σ 2) ≤
      Real.exp ((s : ℝ) ^ 4 * (edgeOrbitCount σ 2 : ℝ)) :=
    (pow_le_pow_left₀ (by positivity)
      ((by rw [show 2 * 2 = 4 by norm_num]; linarith [pow_le_pow_left₀ hρ0 hρs 4] :
        1 + ρ ^ (2 * 2) ≤ (s : ℝ) ^ 4 + 1).trans (Real.add_one_le_exp _)) _).trans_eq
      (by rw [← Real.exp_nat_mul]; ring_nf)
  exact (mul_le_mul (er_prod_ge_three_s_le hps σ) (mul_le_mul h1 h2 (by positivity) (by positivity))
    (by positivity) (by positivity)).trans_eq (by rw [← Real.exp_add, add_assoc])

lemma er_prod_nonFixed_le {n : ℕ} {p s : unitInterval}
    (hps : (p : ℝ) * (s : ℝ) < 1) (σ : Equiv.Perm (Fin n)) :
    (∏ O ∈ allEdgeOrbits σ \ erFixedEdgeOrbits σ, (1 + erCorr p s ^ (2 * #O))) ≤
      Real.exp ((n : ℝ) ^ 2 * (s : ℝ) ^ 6 / 2) *
        Real.exp ((s : ℝ) ^ 2 * (nodeOrbitCount σ 2 : ℝ) +
          (s : ℝ) ^ 4 * (edgeOrbitCount σ 2 : ℝ)) := by
  set ρ := erCorr p s
  have hρ0 : 0 ≤ ρ := erCorr_nonneg p s; have hρs : ρ ≤ (s : ℝ) := erCorr_le_s p s hps
  have hfix : (∏ O ∈ erFixedEdgeOrbits σ, (1 + ρ ^ (2 * #O))) =
      (1 + ρ ^ 2) ^ ((nodeOrbitCount σ 1).choose 2) := by
    have hcard1 : ∀ O ∈ erFixedEdgeOrbits σ, #O = 1 := fun O hO ↦ by
      rw [erFixedEdgeOrbits_def] at hO
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hO; exact Finset.card_singleton e
    rw [Finset.prod_congr rfl (fun O hO ↦ by rw [hcard1 O hO, mul_one]), Finset.prod_const,
      card_erFixedEdgeOrbits]
  have hsdiff : (∏ O ∈ allEdgeOrbits σ \ erFixedEdgeOrbits σ, (1 + ρ ^ (2 * #O))) *
      (1 + ρ ^ 2) ^ ((nodeOrbitCount σ 1).choose 2) =
      ∏ O ∈ allEdgeOrbits σ, (1 + ρ ^ (2 * #O)) := by
    rw [← hfix, Finset.prod_sdiff (erFixedEdgeOrbits_subset_allEdgeOrbits σ)]
  have hrhs : (∏ O ∈ allEdgeOrbits σ, (1 + ρ ^ (2 * #O))) =
      ((1 + ρ ^ 2) ^ (nodeOrbitCount σ 2) * (1 + ρ ^ 4) ^ (edgeOrbitCount σ 2) *
        ∏ k ∈ Finset.Icc 3 ((Fintype.card (Fin n)).choose 2),
          (1 + ρ ^ (2 * k)) ^ (edgeOrbitCount σ k)) *
        (1 + ρ ^ 2) ^ ((nodeOrbitCount σ 1).choose 2) := by
    rw [prod_allEdgeOrbits_eq_prod_Icc σ (fun k ↦ 1 + ρ ^ (2 * k)),
      prod_Icc_one_split σ (fun k ↦ 1 + ρ ^ (2 * k)), edgeOrbitCount_one, pow_add]
    simp only [mul_one, show 2 * 2 = 4 by norm_num]; ring
  have hexact : (∏ O ∈ allEdgeOrbits σ \ erFixedEdgeOrbits σ, (1 + ρ ^ (2 * #O))) =
      (∏ k ∈ Finset.Icc 3 ((Fintype.card (Fin n)).choose 2),
        (1 + ρ ^ (2 * k)) ^ (edgeOrbitCount σ k)) *
      ((1 + ρ ^ 2) ^ (nodeOrbitCount σ 2) * (1 + ρ ^ 4) ^ (edgeOrbitCount σ 2)) := by
    rw [mul_right_cancel₀ (by positivity : (0 : ℝ) < (1 + ρ ^ 2) ^ ((nodeOrbitCount σ 1).choose 2)
      ).ne' (hsdiff.trans hrhs)]; ring
  rw [hexact]
  have h1 : (1 + ρ ^ 2) ^ (nodeOrbitCount σ 2) ≤
      Real.exp ((s : ℝ) ^ 2 * (nodeOrbitCount σ 2 : ℝ)) :=
    (pow_le_pow_left₀ (by positivity)
      ((by linarith [pow_le_pow_left₀ hρ0 hρs 2] : 1 + ρ ^ 2 ≤ (s : ℝ) ^ 2 + 1).trans
        (Real.add_one_le_exp _)) _).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
  have h2 : (1 + ρ ^ 4) ^ (edgeOrbitCount σ 2) ≤
      Real.exp ((s : ℝ) ^ 4 * (edgeOrbitCount σ 2 : ℝ)) :=
    (pow_le_pow_left₀ (by positivity)
      ((by linarith [pow_le_pow_left₀ hρ0 hρs 4] : 1 + ρ ^ 4 ≤ (s : ℝ) ^ 4 + 1).trans
        (Real.add_one_le_exp _)) _).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
  exact (mul_le_mul (er_prod_ge_three_s_le hps σ) (mul_le_mul h1 h2 (by positivity) (by positivity))
    (by positivity) (by positivity)).trans_eq (by rw [← Real.exp_add])

end OrbitProductSplit

/-! ### 3. Case 1 and Case 2 Fixed-Point Envelope + Case 2(a) -/

section Case1And2a

lemma er_dense_case1_bound {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) {p : ℕ → unitInterval}
    (hp0 : ∀ᶠ n : ℕ in atTop, 0 < (p n : ℝ))
    (hpc : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ 1 - c)
    (hp_dense : Tendsto (fun n : ℕ ↦ Real.log (1 / (p n : ℝ)) / Real.log (n : ℝ))
      atTop (𝓝 0)) :
    let δ := min ε 1
    let s₀ := erDenseThresholdS δ p
    ∃ o₁ : ℕ → ℝ, Tendsto o₁ atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
      (∫ σ : Equiv.Perm (Fin n),
        (if nodeOrbitCount σ 1 ≤ ⌊erAlpha (p n : ℝ) * (n : ℝ)⌋₊ then
          ∏ O ∈ allEdgeOrbits σ, (1 + erCorr (p n) (s₀ n) ^ (2 * #O))
         else 0) ∂Equiv.Perm.uniformMeasure (Fin n)) ≤ 1 + o₁ n := by
  intro δ s₀
  have hδ0 : 0 < δ := lt_min hε zero_lt_one; have hδ1 : δ ≤ 1 := min_le_right _ _
  obtain ⟨hs0_bounds, hs0_eq, _, _, hns4, hn2s6, hαn_top, hlog_αn, _, _, _, _⟩ :=
    erDenseThresholdS_asymptotics hε hc hp0 hpc hp_dense
  let b : ℕ → ℕ := fun n ↦ ⌊erAlpha (p n : ℝ) * (n : ℝ)⌋₊
  have hb_le : ∀ᶠ n : ℕ in atTop, 1 ≤ b n ∧ b n ≤ n := by
    filter_upwards [hαn_top.eventually_ge_atTop 2, hp0, hpc] with n hα2 hp0n hpcn
    have hα_le : erAlpha (p n : ℝ) ≤ 1 / 2 := erAlpha_le_half hp0n.le (p n).2.2
    exact ⟨Nat.le_floor (by norm_num; linarith), Nat.floor_le_of_le (by nlinarith)⟩
  have hb_top : Tendsto b atTop atTop := tendsto_atTop.mpr fun B ↦
    (hαn_top.eventually_ge_atTop ((B : ℝ) + 1)).mono fun n hn ↦ Nat.le_floor (by linarith)
  have hlog_b_lb : ∀ᶠ n : ℕ in atTop, (1 - δ / 4) * Real.log (n : ℝ) ≤ Real.log (b n : ℝ) := by
    have hlog_top := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hcomb : Tendsto (fun n : ℕ ↦ Real.log (erAlpha (p n : ℝ) * (n : ℝ)) / Real.log (n : ℝ) +
        Real.log (1 / 2) / Real.log (n : ℝ)) atTop (𝓝 1) := by
      simpa using hlog_αn.add (tendsto_const_nhds.div_atTop hlog_top)
    filter_upwards [eventually_ge_atTop 2, hαn_top.eventually_ge_atTop 2,
      hcomb.eventually (Ioi_mem_nhds (by linarith : 1 - δ / 4 < 1))] with n hn2 hα2 hgt
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have hbn_ge : (1 / 2 : ℝ) * (erAlpha (p n : ℝ) * (n : ℝ)) ≤ (b n : ℝ) := by
      have := Nat.lt_floor_add_one (erAlpha (p n : ℝ) * (n : ℝ))
      dsimp [b]; linarith
    have h1 := Real.log_le_log (by linarith) hbn_ge
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    rw [← add_div, lt_div_iff₀ hlog_pos] at hgt; linarith
  have hb_cond : ∀ᶠ n : ℕ in atTop,
      ((s₀ n : ℝ) ^ 2 / 2) * (b n : ℝ) + 0 + 2 - Real.log (b n : ℝ) ≤ 0 := by
    have hlog_top := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hs0_eq, hlog_b_lb, hαn_top.eventually_ge_atTop 0,
      hlog_top.eventually_ge_atTop (8 / δ)] with n heq hlogb hα0 hlogn
    have hb_le_αn : (b n : ℝ) ≤ erAlpha (p n : ℝ) * (n : ℝ) := Nat.floor_le hα0
    have hmu_le : ((s₀ n : ℝ) ^ 2 / 2) * (b n : ℝ) ≤ (1 - δ / 2) * Real.log (n : ℝ) :=
      calc ((s₀ n : ℝ) ^ 2 / 2) * (b n : ℝ)
          ≤ ((s₀ n : ℝ) ^ 2 / 2) * (erAlpha (p n : ℝ) * (n : ℝ)) := by gcongr
        _ = ((n : ℝ) * erAlpha (p n : ℝ) * (s₀ n : ℝ) ^ 2) / 2 := by ring
        _ = (1 - δ / 2) * Real.log (n : ℝ) := by rw [heq]; ring
    have hδlog : 2 ≤ (δ / 4) * Real.log (n : ℝ) := by
      have hlogn' : 8 / δ ≤ Real.log (n : ℝ) := hlogn
      linarith [(div_le_iff₀ hδ0).mp hlogn']
    linarith
  obtain ⟨o₀, ho₀, hbd₀⟩ := exists_integral_exp_n1n2_indicator_le_one_add
    (μ := fun n ↦ (s₀ n : ℝ) ^ 2 / 2) (ν := fun _ ↦ 0) (τ := fun n ↦ (s₀ n : ℝ) ^ 2) (b := b)
    (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun _ ↦ le_rfl)
    (Eventually.of_forall fun _ ↦ sq_nonneg _) (hns4.congr fun n ↦ by ring) hb_le hb_top hb_cond
    tendsto_const_nhds
  let E : ℕ → ℝ := fun n ↦ Real.exp ((n : ℝ) ^ 2 * (s₀ n : ℝ) ^ 6 / 2)
  have hE_lim : Tendsto E atTop (𝓝 1) := tendsto_er_exp_ge_three_one hn2s6
  refine ⟨fun n ↦ E n * (1 + o₀ n) - 1,
    by simpa using (hE_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).add ho₀)).sub_const 1, ?_⟩
  filter_upwards [hs0_bounds, hbd₀] with n ⟨_, _, hps⟩ h0
  have hstep : (∫ σ : Equiv.Perm (Fin n),
      (if nodeOrbitCount σ 1 ≤ b n then
        ∏ O ∈ allEdgeOrbits σ, (1 + erCorr (p n) (s₀ n) ^ (2 * #O))
       else 0) ∂Equiv.Perm.uniformMeasure (Fin n)) ≤
      E n * ∫ σ : Equiv.Perm (Fin n),
        (if nodeOrbitCount σ 1 ≤ b n then
          Real.exp (((s₀ n : ℝ) ^ 2 / 2) * (nodeOrbitCount σ 1 : ℝ) ^ 2 +
            0 * (nodeOrbitCount σ 1 : ℝ) + (s₀ n : ℝ) ^ 2 * (nodeOrbitCount σ 2 : ℝ) +
            ((s₀ n : ℝ) ^ 2) ^ 2 * (edgeOrbitCount σ 2 : ℝ))
         else 0) ∂Equiv.Perm.uniformMeasure (Fin n) := by
    rw [← integral_const_mul]
    refine integral_mono (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _) fun σ ↦ ?_
    split_ifs
    · exact (er_prod_allEdgeOrbits_le hps σ).trans_eq (by dsimp [E]; congr 2; ring)
    · rw [mul_zero]
  linarith [hstep.trans (mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le)]

private lemma erDenseFixedPointIntegral_of_zeta_le {V : Type*} [Fintype V] [DecidableEq V]
    {p s : unitInterval} {c : ℝ} (hc : 0 < c) (hp0 : 0 < (p : ℝ)) (hpc : (p : ℝ) ≤ 1 - c)
    (hs0 : 0 < (s : ℝ)) (hs1 : (s : ℝ) < 1 / 8) (hs2_c : (s : ℝ) ^ 2 ≤ c / 2)
    {S : Finset V} (hS2 : 2 ≤ #S)
    (hζ_ub : erDenseZeta (p : ℝ) (s : ℝ) (Fintype.card V) (#S) ≤
      (1 - c / 2) * ((#S).choose 2 : ℝ) * (s : ℝ) ^ 2) :
    let m : ℝ := ((#S).choose 2 : ℝ)
    let ζ : ℝ := erDenseZeta (p : ℝ) (s : ℝ) (Fintype.card V) (#S)
    let t : ℝ := √(2 * m * (p : ℝ) * (s : ℝ) * (#S : ℝ) *
      Real.log (2 * Real.exp 1 * (Fintype.card V : ℝ) / (#S : ℝ)))
    ∫ q, (∏ e ∈ erSubEdges S, erEdgeLR p s (q.1 e) (q.2 e) ^ 2) *
        ({q | (q, (1 : Equiv.Perm V)) ∈ erDenseGoodSubsetEvent V p s S}.indicator
          (fun _ ↦ (1 : ℝ)) q) ∂(erNullMeasure V p s) ≤
      Real.exp (-(m * (p : ℝ) * (s : ℝ) ^ 2 * (2 - (p : ℝ)))
        + 2 * m * (p : ℝ) * (s : ℝ) ^ 2 * (1 - (p : ℝ)) *
            ((1 - (p : ℝ) * (s : ℝ))⁻¹ ^ 2 - 1)
        + 4 * (s : ℝ) * (1 - (p : ℝ)) * t
        + ζ * Real.log (Real.exp 1 * m * (s : ℝ) ^ 2 / ζ)
        + ζ * ((p : ℝ) ^ 2 * (s : ℝ) ^ 2 + 4 * (s : ℝ) / (1 - (s : ℝ)))) := by
  have hp1 : (p : ℝ) < 1 := by linarith
  have hc1 : c < 1 := by linarith
  have hs1' : (s : ℝ) < 1 := by linarith
  have hm_pos : (0 : ℝ) < ((#S).choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hS2)
  have h1c2 : 0 < 1 - c / 2 := by linarith
  have hζ_lt : erDenseZeta (p : ℝ) (s : ℝ) (Fintype.card V) (#S) < ((#S).choose 2 : ℝ) := by
    have : (1 - c / 2) * (s : ℝ) ^ 2 < 1 := by nlinarith
    calc erDenseZeta (p : ℝ) (s : ℝ) (Fintype.card V) (#S)
        ≤ ((#S).choose 2 : ℝ) * ((1 - c / 2) * (s : ℝ) ^ 2) := by linarith
      _ < ((#S).choose 2 : ℝ) * 1 := mul_lt_mul_of_pos_left this hm_pos
      _ = ((#S).choose 2 : ℝ) := mul_one _
  have hystar_ge : ((#S).choose 2 : ℝ) * (p : ℝ) ^ 2 * (s : ℝ) ^ 2 ≤
      erDenseZeta (p : ℝ) (s : ℝ) (Fintype.card V) (#S) := by
    have h1 := choose_two_mul_p_sq_le_erDenseZeta (s := (s : ℝ)) hp0.le (Fintype.card V) (#S) hS2
      (Finset.card_le_univ S)
    have hp2 : (p : ℝ) ^ 2 ≤ (p : ℝ) := by nlinarith
    exact (by nlinarith [sq_nonneg (s : ℝ)] :
      ((#S).choose 2 : ℝ) * (p : ℝ) ^ 2 * (s : ℝ) ^ 2 ≤
      ((#S).choose 2 : ℝ) * (p : ℝ) * (s : ℝ) ^ 2).trans h1
  have hystar_le : let η := (p : ℝ) * (s : ℝ) * (1 - (s : ℝ)) / (1 - (p : ℝ) * (s : ℝ))
      let u := ((s : ℝ) * (1 - η) / ((1 - (s : ℝ)) * η)) ^ 2
      erDenseZeta (p : ℝ) (s : ℝ) (Fintype.card V) (#S) * (1 - (p : ℝ) ^ 2 * (s : ℝ) ^ 2) ≤
        u * (p : ℝ) ^ 2 * (s : ℝ) ^ 2 *
          (((#S).choose 2 : ℝ) - erDenseZeta (p : ℝ) (s : ℝ) (Fintype.card V) (#S)) := by
    intro η u
    have h1ps : 1 - (p : ℝ) * (s : ℝ) ≠ 0 := by nlinarith
    have h1sp : 1 - (s : ℝ) * (p : ℝ) ≠ 0 := by rw [mul_comm]; exact h1ps
    have h1s : 1 - (s : ℝ) ≠ 0 := by linarith
    set P00 : ℝ := 1 - 2 * (p : ℝ) * (s : ℝ) + (p : ℝ) * (s : ℝ) ^ 2
    have h1η : 1 - η = P00 / (1 - (p : ℝ) * (s : ℝ)) := by
      dsimp [η, P00]; field_simp [h1ps]; ring
    have hu_p2 : u * (p : ℝ) ^ 2 = (P00 / (1 - (s : ℝ)) ^ 2) ^ 2 := by
      dsimp [u]; rw [h1η]; dsimp [η]; field_simp [hp0.ne', hs0.ne', h1ps, h1sp, h1s]
    have hP00_ge : (1 - (s : ℝ)) ^ 2 ≤ P00 := by
      have hdiff : P00 - (1 - (s : ℝ)) ^ 2 = (1 - (p : ℝ)) * (s : ℝ) * (2 - (s : ℝ)) := by
        dsimp [P00]; ring
      have hnn : 0 ≤ (1 - (p : ℝ)) * (s : ℝ) * (2 - (s : ℝ)) :=
        mul_nonneg (mul_nonneg (by linarith) hs0.le) (by linarith)
      linarith
    have hup2_ge1 : 1 ≤ u * (p : ℝ) ^ 2 := by
      rw [hu_p2]; exact one_le_pow₀ ((one_le_div (sq_pos_of_pos (sub_pos.mpr hs1'))).mpr hP00_ge)
    have h1 : erDenseZeta (p : ℝ) (s : ℝ) (Fintype.card V) (#S) *
        (1 - (p : ℝ) ^ 2 * (s : ℝ) ^ 2) ≤
        (1 - c / 2) * ((#S).choose 2 : ℝ) * (s : ℝ) ^ 2 := by
      refine (mul_le_of_le_one_right (erDenseZeta_nonneg hp0.le _ _) ?_).trans hζ_ub
      linarith [mul_nonneg (sq_nonneg (p : ℝ)) (sq_nonneg (s : ℝ))]
    have h2 : (1 - c / 2) * ((#S).choose 2 : ℝ) * (s : ℝ) ^ 2 ≤
        (s : ℝ) ^ 2 *
          (((#S).choose 2 : ℝ) - erDenseZeta (p : ℝ) (s : ℝ) (Fintype.card V) (#S)) := by
      have hcs : (1 - c / 2) * (s : ℝ) ^ 2 ≤ c / 2 :=
        calc (1 - c / 2) * (s : ℝ) ^ 2 ≤ 1 * (s : ℝ) ^ 2 := by gcongr; linarith
          _ ≤ c / 2 := by linarith
      have hζ_c : erDenseZeta (p : ℝ) (s : ℝ) (Fintype.card V) (#S) ≤
          ((#S).choose 2 : ℝ) * (c / 2) :=
        hζ_ub.trans (by nlinarith [mul_le_mul_of_nonneg_left hcs hm_pos.le])
      have hsub : (1 - c / 2) * ((#S).choose 2 : ℝ) ≤
          ((#S).choose 2 : ℝ) - erDenseZeta (p : ℝ) (s : ℝ) (Fintype.card V) (#S) := by linarith
      exact (mul_le_mul_of_nonneg_right hsub (sq_nonneg (s : ℝ))).trans_eq (by ring)
    have h3 : (s : ℝ) ^ 2 * (((#S).choose 2 : ℝ) -
          erDenseZeta (p : ℝ) (s : ℝ) (Fintype.card V) (#S)) ≤
        u * (p : ℝ) ^ 2 * (s : ℝ) ^ 2 *
          (((#S).choose 2 : ℝ) - erDenseZeta (p : ℝ) (s : ℝ) (Fintype.card V) (#S)) := by
      have hmζ_nn : 0 ≤ (#S).choose 2 - erDenseZeta (p : ℝ) (s : ℝ) (Fintype.card V) (#S) :=
        sub_nonneg.mpr hζ_lt.le
      nlinarith [mul_le_mul_of_nonneg_right hup2_ge1 (sq_nonneg (s : ℝ))]
    exact h1.trans (h2.trans h3)
  exact erDenseFixedPointIntegral_le hp0 hp1 hs0 hs1' hS2 hζ_lt hystar_ge hystar_le

private lemma four_mul_s_mul_t_le {p s : unitInterval} {n k : ℕ} {G : ℝ}
    (hp0 : 0 < (p : ℝ)) (hs0 : 0 < (s : ℝ)) (hk2 : 2 ≤ k) (hkn : k ≤ n) (hG0 : 0 ≤ G)
    (hγ : erDenseGamma (p : ℝ) (s : ℝ) n k ≤ G) :
    let m : ℝ := (k.choose 2 : ℝ)
    let t : ℝ := √(2 * m * (p : ℝ) * (s : ℝ) * (k : ℝ) *
      Real.log (2 * Real.exp 1 * (n : ℝ) / (k : ℝ)))
    4 * (s : ℝ) * (1 - (p : ℝ)) * t ≤ 8 * √((s : ℝ) * G) * (m * (p : ℝ) * (s : ℝ) ^ 2) := by
  intro m t
  have hm_nn : 0 ≤ m := Nat.cast_nonneg _
  have hlog_nn : 0 ≤ Real.log (2 * Real.exp 1 * (n : ℝ) / (k : ℝ)) := by
    refine Real.log_nonneg ?_
    have hk_pos : (0 : ℝ) < k := by positivity
    have hkn' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    rw [le_div_iff₀ hk_pos]; nlinarith [Real.exp_one_gt_d9]
  have hlog_le : 2 * Real.log (2 * Real.exp 1 * (n : ℝ) / (k : ℝ)) ≤
      G * ((k : ℝ) * (p : ℝ) * (s : ℝ) ^ 2) := by
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      linarith
    have h1 : 2 * Real.log (2 * Real.exp 1 * (n : ℝ) / (k : ℝ)) =
        erDenseGamma (p : ℝ) (s : ℝ) n k * (((k : ℝ) - 1) * (p : ℝ) * (s : ℝ) ^ 2) := by
      rw [erDenseGamma_def, div_mul_cancel₀ _ (by positivity)]
    have h2 : ((k : ℝ) - 1) * (p : ℝ) * (s : ℝ) ^ 2 ≤ (k : ℝ) * (p : ℝ) * (s : ℝ) ^ 2 := by
      gcongr; linarith
    exact h1 ▸ (mul_le_mul hγ h2 (by positivity) hG0)
  have ht_sq : t ^ 2 ≤ (2 * m * (p : ℝ) * (s : ℝ) * √((s : ℝ) * G)) ^ 2 := by
    dsimp [t]; rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    have hkm : (k : ℝ) ^ 2 ≤ 4 * m := sq_le_four_mul_choose_two hk2
    calc _ = m * (p : ℝ) * (s : ℝ) * (k : ℝ) *
            (2 * Real.log (2 * Real.exp 1 * (n : ℝ) / (k : ℝ))) := by ring
      _ ≤ m * (p : ℝ) * (s : ℝ) * (k : ℝ) * (G * ((k : ℝ) * (p : ℝ) * (s : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = (k : ℝ) ^ 2 * m * (p : ℝ) ^ 2 * (s : ℝ) ^ 3 * G := by ring
      _ ≤ (4 * m) * m * (p : ℝ) ^ 2 * (s : ℝ) ^ 3 * G := by gcongr
      _ = (2 * m * (p : ℝ) * (s : ℝ)) ^ 2 * ((s : ℝ) * G) := by ring
  have ht_le := le_of_sq_le_sq ht_sq (by positivity)
  have h1p_le : 1 - (p : ℝ) ≤ 1 := by linarith [hp0.le]
  calc 4 * (s : ℝ) * (1 - (p : ℝ)) * t
      ≤ 4 * (s : ℝ) * 1 * (2 * m * (p : ℝ) * (s : ℝ) * √((s : ℝ) * G)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1p_le (by positivity)) ht_le
          (Real.sqrt_nonneg _) (by positivity)
    _ = 8 * √((s : ℝ) * G) * (m * (p : ℝ) * (s : ℝ) ^ 2) := by ring

lemma erDenseFixedPointIntegral_drop_neg_le {n : ℕ} {p s : unitInterval} {c G : ℝ}
    (hc : 0 < c) (hp0 : 0 < (p : ℝ)) (hpc : (p : ℝ) ≤ 1 - c)
    (hs0 : 0 < (s : ℝ)) (hs_small : (s : ℝ) ≤ 1 / 100) (hs2_c : (s : ℝ) ^ 2 ≤ c / 2)
    (hG0 : 0 ≤ G) (hsG : (s : ℝ) * G ≤ 1 / 64) {S : Finset (Fin n)} (hS2 : 2 ≤ #S)
    (hγ : erDenseGamma (p : ℝ) (s : ℝ) n (#S) ≤ G)
    (hζ_ub : erDenseZeta (p : ℝ) (s : ℝ) n (#S) ≤ (1 - c / 2) * ((#S).choose 2 : ℝ) * (s : ℝ) ^ 2) :
    let m : ℝ := ((#S).choose 2 : ℝ)
    let ζ : ℝ := erDenseZeta (p : ℝ) (s : ℝ) n (#S)
    ∫ q, (∏ e ∈ erSubEdges S, erEdgeLR p s (q.1 e) (q.2 e) ^ 2) *
        ({q | (q, (1 : Equiv.Perm (Fin n))) ∈ erDenseGoodSubsetEvent (Fin n) p s S}.indicator
          (fun _ ↦ (1 : ℝ)) q) ∂(erNullMeasure (Fin n) p s) ≤
      Real.exp (ζ * Real.log (Real.exp 1 * m * (s : ℝ) ^ 2 / ζ) + 3 * ζ) := by
  intro m ζ
  have hkn : #S ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
  have hfp := erDenseFixedPointIntegral_of_zeta_le hc hp0 hpc hs0 (by linarith) hs2_c hS2
    (by simpa [Fintype.card_fin] using hζ_ub)
  simp only [Fintype.card_fin] at hfp
  refine hfp.trans (Real.exp_le_exp.mpr ?_)
  have hζ_lb : m * (p : ℝ) * (s : ℝ) ^ 2 ≤ ζ :=
    choose_two_mul_p_sq_le_erDenseZeta hp0.le n (#S) hS2 hkn
  have h1ps_ge : 1 / 2 ≤ 1 - (p : ℝ) * (s : ℝ) := by nlinarith [(p).2.2]
  have hinv_bd : 2 * m * (p : ℝ) * (s : ℝ) ^ 2 * (1 - (p : ℝ)) *
      ((1 - (p : ℝ) * (s : ℝ))⁻¹ ^ 2 - 1) ≤ ζ := by
    have hinv_le : (1 - (p : ℝ) * (s : ℝ))⁻¹ ^ 2 - 1 ≤ 4 * (p : ℝ) * (s : ℝ) := by
      have h1ps_pos : 0 < 1 - (p : ℝ) * (s : ℝ) := by linarith
      have hdiff : (1 - (p : ℝ) * (s : ℝ))⁻¹ ^ 2 - 1 =
          ((p : ℝ) * (s : ℝ) * (2 - (p : ℝ) * (s : ℝ))) / (1 - (p : ℝ) * (s : ℝ)) ^ 2 := by
        field_simp [h1ps_pos.ne']; ring
      have hden : 1 ≤ 2 * (1 - (p : ℝ) * (s : ℝ)) ^ 2 := by
        nlinarith [hp0.le, p.2.2, hs0.le, hs_small]
      have hnum : (p : ℝ) * (s : ℝ) * (2 - (p : ℝ) * (s : ℝ)) ≤ 2 * (p : ℝ) * (s : ℝ) := by
        nlinarith [mul_nonneg hp0.le hs0.le]
      have h4 : 2 * (p : ℝ) * (s : ℝ) ≤ 4 * (p : ℝ) * (s : ℝ) * (1 - (p : ℝ) * (s : ℝ)) ^ 2 := by
        nlinarith [mul_nonneg hp0.le hs0.le]
      rw [hdiff, div_le_iff₀ (by positivity)]; linarith
    have h4ps : 2 * (1 - (p : ℝ)) * ((1 - (p : ℝ) * (s : ℝ))⁻¹ ^ 2 - 1) ≤ 1 := by
      have h1p_le : 1 - (p : ℝ) ≤ 1 := by linarith [hp0.le]
      have hps_small : 4 * (p : ℝ) * (s : ℝ) ≤ 1 / 2 := by nlinarith [(p).2.2]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left h4ps (by positivity : 0 ≤ m * (p : ℝ) * (s : ℝ) ^ 2)
    nlinarith
  have ht_bd : 4 * (s : ℝ) * (1 - (p : ℝ)) * √(2 * m * (p : ℝ) * (s : ℝ) * (#S : ℝ) *
      Real.log (2 * Real.exp 1 * (n : ℝ) / (#S : ℝ))) ≤ ζ := by
    have ht1 := four_mul_s_mul_t_le hp0 hs0 hS2 hkn hG0 hγ
    have hsqrt : √((s : ℝ) * G) ≤ 1 / 8 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
    calc _ ≤ 8 * √((s : ℝ) * G) * (m * (p : ℝ) * (s : ℝ) ^ 2) := ht1
      _ ≤ 1 * (m * (p : ℝ) * (s : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ ζ := by linarith
  have htail_bd : ζ * ((p : ℝ) ^ 2 * (s : ℝ) ^ 2 + 4 * (s : ℝ) / (1 - (s : ℝ))) ≤ ζ := by
    have hsmall : (p : ℝ) ^ 2 * (s : ℝ) ^ 2 + 4 * (s : ℝ) / (1 - (s : ℝ)) ≤ 1 := by
      have hp_le1 : (p : ℝ) ^ 2 ≤ 1 := pow_le_one₀ hp0.le (p).2.2
      have h1 : 4 * (s : ℝ) / (1 - (s : ℝ)) ≤ 8 * (s : ℝ) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [hs0.le, hs_small]
      nlinarith [sq_nonneg (s : ℝ)]
    have hζ_nn : 0 ≤ ζ := erDenseZeta_nonneg hp0.le n (#S)
    nlinarith
  have hdrop : -(m * (p : ℝ) * (s : ℝ) ^ 2 * (2 - (p : ℝ))) ≤ 0 := by
    have : 0 ≤ 2 - (p : ℝ) := by linarith [(p).2.2]
    exact neg_nonpos.mpr (by positivity)
  linarith

lemma log_sub_three_nonneg_of_ge_21 {k : ℕ} (hk : 21 ≤ k) :
    (0 : ℝ) ≤ Real.log (k : ℝ) - 3 := by
  have h1 : (21 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2 : Real.exp 3 ≤ 21 := by
    have he3 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have hpow : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [pow_le_pow_left₀ (Real.exp_pos 1).le he3.le 3]
  linarith [Real.log_le_log (Real.exp_pos 3) (h2.trans h1), Real.log_exp 3]

lemma log_exp_mul_div_le_one_add_log_inv {m p s ζ : ℝ}
    (hm : 0 < m) (hp : 0 < p) (hs : 0 < s) (hζ_lb : m * p * s ^ 2 ≤ ζ) :
    Real.log (Real.exp 1 * m * s ^ 2 / ζ) ≤ 1 + Real.log (1 / p) := by
  have hζ_pos : 0 < ζ := lt_of_lt_of_le (by positivity) hζ_lb
  have hdiv : Real.exp 1 * m * s ^ 2 / ζ ≤ Real.exp 1 / p := by
    rw [div_le_div_iff₀ hζ_pos hp]
    calc Real.exp 1 * m * s ^ 2 * p = Real.exp 1 * (m * p * s ^ 2) := by ring
      _ ≤ Real.exp 1 * ζ := mul_le_mul_of_nonneg_left hζ_lb (Real.exp_pos 1).le
  have h1 := Real.log_le_log (by positivity) hdiv
  rw [Real.log_div (Real.exp_pos 1).ne' hp.ne', Real.log_exp] at h1
  rw [one_div, Real.log_inv]; linarith

/-- Conditioned second-moment integrand on `⌊α n⌋₊ < n₁` after factoring out non-fixed orbits. -/
noncomputable def erDenseCase2Integrand (p s : unitInterval) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  (∏ O ∈ allEdgeOrbits σ \ erFixedEdgeOrbits σ, (1 + erCorr p s ^ (2 * #O))) *
    ∫ q, (∏ e ∈ erSubEdges (erFixedPoints σ), erEdgeLR p s (q.1 e) (q.2 e) ^ 2) *
      ({q | (q, (1 : Equiv.Perm (Fin n))) ∈
        erDenseGoodSubsetEvent (Fin n) p s (erFixedPoints σ)}.indicator
        (fun _ ↦ (1 : ℝ)) q) ∂(erNullMeasure (Fin n) p s)

lemma erDenseCase2Integrand_def (p s : unitInterval) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    erDenseCase2Integrand p s n σ =
      (∏ O ∈ allEdgeOrbits σ \ erFixedEdgeOrbits σ, (1 + erCorr p s ^ (2 * #O))) *
        ∫ q, (∏ e ∈ erSubEdges (erFixedPoints σ), erEdgeLR p s (q.1 e) (q.2 e) ^ 2) *
          ({q | (q, (1 : Equiv.Perm (Fin n))) ∈
            erDenseGoodSubsetEvent (Fin n) p s (erFixedPoints σ)}.indicator
            (fun _ ↦ (1 : ℝ)) q) ∂(erNullMeasure (Fin n) p s) := by
  unfold erDenseCase2Integrand; rfl

lemma erDenseCase2Integrand_nonneg (p s : unitInterval) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) : 0 ≤ erDenseCase2Integrand p s n σ :=
  mul_nonneg (Finset.prod_nonneg fun _ _ ↦ add_nonneg zero_le_one
    (pow_nonneg (erCorr_nonneg _ _) _)) (integral_nonneg fun _ ↦ mul_nonneg
      (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))

private lemma er_dense_case2a_aux {δ c : ℝ} (hδ0 : 0 < δ) (hc : 0 < c)
    {p s₀ : ℕ → unitInterval} (hp0 : ∀ᶠ n : ℕ in atTop, 0 < (p n : ℝ))
    (hpc : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ 1 - c)
    (hs0_bounds : ∀ᶠ n : ℕ in atTop,
      0 < (s₀ n : ℝ) ∧ (s₀ n : ℝ) < 1 / 8 ∧ (p n : ℝ) * (s₀ n : ℝ) < 1)
    (hs0_eq : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * erAlpha (p n : ℝ) * (s₀ n : ℝ) ^ 2 = (2 - δ) * Real.log (n : ℝ))
    (hs0_lim : Tendsto (fun n : ℕ ↦ (s₀ n : ℝ)) atTop (𝓝 0))
    (hns4 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (s₀ n : ℝ) ^ 4) atTop (𝓝 0))
    (hn2s6 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (s₀ n : ℝ) ^ 6) atTop (𝓝 0))
    (hM_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) * (s₀ n : ℝ) ^ 2) atTop atTop)
    (hM_ub : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (p n : ℝ) * (s₀ n : ℝ) ^ 2 ≤ (4 / c ^ 2) * Real.log (n : ℝ)) :
    let M := fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) * (s₀ n : ℝ) ^ 2
    let a_a := fun n : ℕ ↦
      max (⌊erAlpha (p n : ℝ) * (n : ℝ)⌋₊ + 1) ⌈erBeta M n * (n : ℝ)⌉₊
    Tendsto (fun n : ℕ ↦ ∫ σ : Equiv.Perm (Fin n),
      (if a_a n ≤ nodeOrbitCount σ 1 ∧ nodeOrbitCount σ 1 ≤ n then
        erDenseCase2Integrand (p n) (s₀ n) n σ else 0)
      ∂Equiv.Perm.uniformMeasure (Fin n)) atTop (𝓝 0) := by
  intro M a_a
  obtain ⟨_, _, _, _, hβn_top, _⟩ := erBeta_asymptotics hc hM_top hM_ub
  let γ_a : ℕ → ℝ := fun n ↦
    4 * (Real.log (2 * Real.exp 1) + Real.log (M n)) / Real.log (M n) ^ 2
  have hγa_lim : Tendsto γ_a atTop (𝓝 0) := by
    have hlogM_top := Real.tendsto_log_atTop.comp hM_top
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.log (M n) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hlogM_top)
    have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.log (M n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlogM_top
    have hsum := (h1.const_mul (4 * Real.log (2 * Real.exp 1))).add (h2.const_mul 4)
    simp only [mul_zero, add_zero] at hsum
    refine hsum.congr' (hM_top.eventually_ge_atTop (Real.exp 1) |>.mono fun n hMe ↦ ?_)
    have hlogM1 : 1 ≤ Real.log (M n) := Real.log_exp 1 ▸ Real.log_le_log (Real.exp_pos 1) hMe
    dsimp [γ_a]; field_simp [(zero_lt_one.trans_le hlogM1).ne']
  let q_a : ℕ → ℝ := fun n ↦ Real.exp (√(2 * γ_a n))
  have hqa_lim : Tendsto q_a atTop (𝓝 1) := by
    simpa [q_a, Function.comp_def] using
      (Real.continuous_exp.tendsto 0).comp (by simpa using (hγa_lim.const_mul 2).sqrt)
  let err_a : ℕ → ℝ := fun n ↦
    (q_a n - 1) * (4 + 6 / c ^ 2) + (4 / c ^ 2) * ((1 - (s₀ n : ℝ))⁻¹ ^ 2 - 1) +
    (16 / c ^ 2) * √((s₀ n : ℝ) * max (γ_a n) 0) +
    q_a n * (2 / c ^ 2) * ((p n : ℝ) ^ 2 * (s₀ n : ℝ) ^ 2 + 4 * (s₀ n : ℝ) / (1 - (s₀ n : ℝ)))
  have herr_a_lim : Tendsto err_a atTop (𝓝 0) := by
    have hsub1 : Tendsto (fun n ↦ 1 - (s₀ n : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hs0_lim
    have h1 : Tendsto (fun n ↦ (q_a n - 1) * (4 + 6 / c ^ 2)) atTop (𝓝 0) := by
      simpa using (hqa_lim.sub_const 1).mul_const (4 + 6 / c ^ 2)
    have h2 : Tendsto (fun n ↦ (4 / c ^ 2) * ((1 - (s₀ n : ℝ))⁻¹ ^ 2 - 1)) atTop (𝓝 0) := by
      simpa using (((hsub1.inv₀ one_ne_zero).pow 2).sub_const 1).const_mul (4 / c ^ 2)
    have h3 : Tendsto (fun n ↦ (16 / c ^ 2) * √((s₀ n : ℝ) * max (γ_a n) 0)) atTop (𝓝 0) := by
      simpa using ((hs0_lim.mul (hγa_lim.max (tendsto_const_nhds (x := (0 : ℝ))))).sqrt).const_mul
        (16 / c ^ 2)
    have ht1 := squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (Eventually.of_forall fun n ↦ mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ (p n).2.1 (p n).2.2)) (by simpa using hs0_lim.pow 2)
    have ht2 : Tendsto (fun n ↦ 4 * (s₀ n : ℝ) / (1 - (s₀ n : ℝ))) atTop (𝓝 0) := by
      simpa [Pi.div_def] using (hs0_lim.const_mul 4).div hsub1 one_ne_zero
    have htail : Tendsto (fun n ↦ (p n : ℝ) ^ 2 * (s₀ n : ℝ) ^ 2 +
        4 * (s₀ n : ℝ) / (1 - (s₀ n : ℝ))) atTop (𝓝 0) := by simpa using ht1.add ht2
    simpa [err_a] using ((h1.add h2).add h3).add ((hqa_lim.mul_const (2 / c ^ 2)).mul htail)
  let μ_a : ℕ → ℝ := fun n ↦ ((1 + err_a n) / 2) * erAlpha (p n : ℝ) * (s₀ n : ℝ) ^ 2
  have hμ_a : ∀ᶠ n : ℕ in atTop, 0 ≤ μ_a n := by
    filter_upwards [hp0, herr_a_lim.eventually (Ioi_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0))]
      with n hp0n herr
    have hα_nn : 0 ≤ erAlpha (p n : ℝ) := erAlpha_nonneg hp0n.le (p n).2.2
    have h1err : 0 ≤ 1 + err_a n := by linarith
    dsimp [μ_a]; positivity
  have ha_top : Tendsto a_a atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ le_max_right _ _) (tendsto_atTop.mpr fun B ↦
      (hβn_top.eventually_ge_atTop (B : ℝ)).mono fun n hn ↦
        Nat.cast_le.mp (hn.trans (Nat.le_ceil _)))
  have ha_cond : ∀ᶠ n : ℕ in atTop, (0 : ℝ) ≤ Real.log (a_a n : ℝ) - 3 :=
    (ha_top.eventually_ge_atTop 21).mono fun _ h ↦ log_sub_three_nonneg_of_ge_21 h
  have hb_cond : ∀ᶠ n : ℕ in atTop, μ_a n * (n : ℝ) + 0 + 2 - Real.log (n : ℝ) ≤ 0 := by
    have hlog_top := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hcoef_lim : Tendsto (fun n : ℕ ↦ (1 + err_a n) * (1 - δ / 2)) atTop (𝓝 (1 - δ / 2)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add herr_a_lim).mul_const (1 - δ / 2)
    filter_upwards [eventually_ge_atTop 1, hs0_eq,
      hcoef_lim.eventually (Iio_mem_nhds (by linarith : 1 - δ / 2 < 1 - δ / 4)),
      hlog_top.eventually_ge_atTop (8 / δ)] with n hn1 heq hcoef hlogn
    dsimp only [Function.comp_apply] at hlogn
    have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hμn : μ_a n * (n : ℝ) = ((1 + err_a n) * (1 - δ / 2)) * Real.log (n : ℝ) := by
      dsimp [μ_a]
      rw [show (1 + err_a n) / 2 * erAlpha (p n : ℝ) * (s₀ n : ℝ) ^ 2 * (n : ℝ) =
        ((1 + err_a n) / 2) * ((n : ℝ) * erAlpha (p n : ℝ) * (s₀ n : ℝ) ^ 2) by ring, heq]; ring
    have hδlog : 2 ≤ (δ / 4) * Real.log (n : ℝ) := by linarith [(div_le_iff₀ hδ0).mp hlogn]
    nlinarith
  have hmain_zero := tendsto_integral_exp_n1n2_indicator_zero (μ := μ_a) (ν := fun _ ↦ 0)
    (τ := fun n ↦ (s₀ n : ℝ) ^ 2) (a := a_a) (b := id) hμ_a
    (Eventually.of_forall fun _ ↦ le_rfl) (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (hns4.congr fun n ↦ by ring) ((eventually_ge_atTop 1).mono fun n hn ↦ ⟨hn, le_rfl⟩)
    tendsto_id hb_cond ha_top ha_cond
  have hE_lim := tendsto_er_exp_ge_three_one hn2s6
  refine squeeze_zero' (Eventually.of_forall fun n ↦ integral_nonneg fun σ ↦ by
    split_ifs
    · exact erDenseCase2Integrand_nonneg (p n) (s₀ n) n σ
    · exact le_rfl) ?_ (by simpa using hE_lim.mul hmain_zero)
  filter_upwards [eventually_ge_atTop 2, hp0, hpc, hs0_bounds,
    hM_top.eventually_ge_atTop (Real.exp 1), hβn_top.eventually_ge_atTop 4,
    hqa_lim.eventually (Iio_mem_nhds (by linarith : 1 < 1 + c / 2)),
    hs0_lim.eventually (Iic_mem_nhds (Real.sqrt_pos.mpr (half_pos hc))),
    herr_a_lim.eventually (Ioi_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0))] with
    n hn2 hp0n hpcn ⟨hs0n, hs1n, hpsn⟩ hMe hβn4 hqa_lt hs0_sq_le herr_gt
  rw [← integral_const_mul]
  refine integral_mono (Equiv.Perm.integrable_uniformMeasure _)
    (Equiv.Perm.integrable_uniformMeasure _) fun σ ↦ ?_
  dsimp only [id_eq]
  by_cases hcond : a_a n ≤ nodeOrbitCount σ 1 ∧ nodeOrbitCount σ 1 ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
    dsimp only [erDenseCase2Integrand]
    set k := nodeOrbitCount σ 1; have hkn : k ≤ n := hcond.2
    have hk_ge_βn : erBeta M n * (n : ℝ) ≤ (k : ℝ) :=
      Nat.ceil_le.mp ((le_max_right _ _).trans hcond.1)
    have hk2 : 2 ≤ k := by exact_mod_cast (by linarith [hβn4.trans hk_ge_βn] : (2 : ℝ) ≤ k)
    have hk_eq : #(erFixedPoints σ) = k := card_erFixedPoints_eq_nodeOrbitCount_one σ
    have hM_pos : 0 < M n := lt_of_lt_of_le (Real.exp_pos 1) hMe
    have hlogM1 : 1 ≤ Real.log (M n) := Real.log_exp 1 ▸ Real.log_le_log (Real.exp_pos 1) hMe
    have hk1_ge_half : (k : ℝ) / 2 ≤ (k : ℝ) - 1 := by
      linarith [(by exact_mod_cast hk2 : (2 : ℝ) ≤ k)]
    have hγ_nonneg : 0 ≤ erDenseGamma (p n : ℝ) (s₀ n : ℝ) n k :=
      erDenseGamma_nonneg hp0n.le hk2 hkn
    have hγ_le : erDenseGamma (p n : ℝ) (s₀ n : ℝ) n k ≤ γ_a n := by
      rw [erDenseGamma_def]
      have hn_le_kM : (n : ℝ) ≤ (k : ℝ) * M n := by
        have h1 : (n : ℝ) / M n ≤ erBeta M n * (n : ℝ) := by
          dsimp [erBeta]; rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right
            (le_mul_of_one_le_left (by positivity) (by nlinarith only [hlogM1])) hM_pos.le
        exact (div_le_iff₀ hM_pos).mp (h1.trans hk_ge_βn)
      have hratio_le : 2 * Real.exp 1 * (n : ℝ) / (k : ℝ) ≤ 2 * Real.exp 1 * M n := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < k)]
        calc 2 * Real.exp 1 * (n : ℝ) ≤ 2 * Real.exp 1 * ((k : ℝ) * M n) :=
              mul_le_mul_of_nonneg_left hn_le_kM (by positivity)
          _ = 2 * Real.exp 1 * M n * (k : ℝ) := by ring
      have hnum_le : 2 * Real.log (2 * Real.exp 1 * (n : ℝ) / (k : ℝ)) ≤
          2 * (Real.log (2 * Real.exp 1) + Real.log (M n)) := by
        have h1 := Real.log_le_log (by positivity) hratio_le
        rw [Real.log_mul (by positivity) hM_pos.ne'] at h1; linarith
      have hnum_ub_nn : 0 ≤ 2 * (Real.log (2 * Real.exp 1) + Real.log (M n)) :=
        mul_nonneg zero_le_two (add_nonneg (Real.log_nonneg (by linarith [Real.exp_one_gt_d9]))
          (by linarith))
      have hden_ge : Real.log (M n) ^ 2 / 2 ≤ ((k : ℝ) - 1) * (p n : ℝ) * (s₀ n : ℝ) ^ 2 := by
        have h1 : Real.log (M n) ^ 2 ≤ (k : ℝ) * (p n : ℝ) * (s₀ n : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hk_ge_βn
            (by positivity : 0 ≤ (p n : ℝ) * (s₀ n : ℝ) ^ 2)
          have h2 : erBeta M n * (n : ℝ) * ((p n : ℝ) * (s₀ n : ℝ) ^ 2) = Real.log (M n) ^ 2 := by
            rw [show erBeta M n * (n : ℝ) * ((p n : ℝ) * (s₀ n : ℝ) ^ 2) =
                (Real.log (M n) ^ 2 / M n) * M n by dsimp [erBeta, M]; ring,
              div_mul_cancel₀ _ hM_pos.ne']
          linarith
        have := mul_le_mul_of_nonneg_right hk1_ge_half
          (by positivity : 0 ≤ (p n : ℝ) * (s₀ n : ℝ) ^ 2)
        linarith
      calc 2 * Real.log (2 * Real.exp 1 * (n : ℝ) / (k : ℝ)) /
            (((k : ℝ) - 1) * (p n : ℝ) * (s₀ n : ℝ) ^ 2)
          ≤ (2 * (Real.log (2 * Real.exp 1) + Real.log (M n))) / (Real.log (M n) ^ 2 / 2) :=
            div_le_div₀ hnum_ub_nn hnum_le (by positivity) hden_ge
        _ = γ_a n := by dsimp [γ_a]; ring
    have hexpW_le : Real.exp (1 + Real.lambertW
        ((erDenseGamma (p n : ℝ) (s₀ n : ℝ) n k - 1) / Real.exp 1)) ≤ q_a n :=
      (exp_one_add_lambertW_div_exp_le_exp_sqrt hγ_nonneg).trans
        (Real.exp_le_exp.mpr (Real.sqrt_le_sqrt (by linarith)))
    set m : ℝ := (k.choose 2 : ℝ); set ζ : ℝ := erDenseZeta (p n : ℝ) (s₀ n : ℝ) n k
    have hm_pos : 0 < m := Nat.cast_pos.mpr (Nat.choose_pos hk2)
    have hζ_lb : m * (p n : ℝ) * (s₀ n : ℝ) ^ 2 ≤ ζ :=
      choose_two_mul_p_sq_le_erDenseZeta hp0n.le n k hk2 hkn
    have hζ_ub_qa : ζ ≤ q_a n * (m * (p n : ℝ) * (s₀ n : ℝ) ^ 2) := by
      dsimp [ζ]; rw [erDenseZeta_def]
      exact (mul_le_mul_of_nonneg_left hexpW_le (by positivity)).trans_eq (by ring)
    have hζ_ub_c : ζ ≤ (1 - c / 2) * m * (s₀ n : ℝ) ^ 2 := by
      have h1 : (p n : ℝ) * q_a n ≤ 1 - c / 2 := by
        have hmul := mul_le_mul hpcn hqa_lt.le (Real.exp_pos _).le (by linarith only [hpcn, hp0n])
        linarith only [hmul, sq_nonneg c]
      calc ζ ≤ m * ((p n : ℝ) * q_a n) * (s₀ n : ℝ) ^ 2 := by linarith only [hζ_ub_qa]
        _ ≤ m * (1 - c / 2) * (s₀ n : ℝ) ^ 2 := by gcongr
        _ = (1 - c / 2) * m * (s₀ n : ℝ) ^ 2 := by ring
    have hs2_c : (s₀ n : ℝ) ^ 2 ≤ c / 2 :=
      (pow_le_pow_left₀ (s₀ n).2.1 hs0_sq_le 2).trans_eq (Real.sq_sqrt (by positivity))
    have hfp := erDenseFixedPointIntegral_of_zeta_le hc hp0n hpcn hs0n hs1n hs2_c
      (by omega : 2 ≤ #(erFixedPoints σ)) (by rw [hk_eq, Fintype.card_fin]; exact hζ_ub_c)
    simp only [hk_eq, Fintype.card_fin] at hfp
    refine (mul_le_mul (er_prod_nonFixed_le hpsn σ) hfp (integral_nonneg fun _ ↦ mul_nonneg
      (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)) (by positivity)).trans ?_
    rw [mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    set t : ℝ := √(2 * m * (p n : ℝ) * (s₀ n : ℝ) * (k : ℝ) *
      Real.log (2 * Real.exp 1 * (n : ℝ) / (k : ℝ)))
    have hKL := erKL_bounds hc hp0n hpcn
    have hα_pos : 0 < erAlpha (p n : ℝ) := erAlpha_pos hp0n (by linarith)
    have hp_le_α : (p n : ℝ) ≤ (2 / c ^ 2) * erAlpha (p n : ℝ) :=
      calc (p n : ℝ) = (2 / c ^ 2) * ((p n : ℝ) * c ^ 2 / 2) := by
            field_simp [(sq_pos_of_pos hc).ne']
        _ ≤ (2 / c ^ 2) * erAlpha (p n : ℝ) := mul_le_mul_of_nonneg_left hKL.2.2.1 (by positivity)
    set B := m * erAlpha (p n : ℝ) * (s₀ n : ℝ) ^ 2; have hB_nn : 0 ≤ B := by positivity
    have hterm_inv : 2 * m * (p n : ℝ) * (s₀ n : ℝ) ^ 2 * (1 - (p n : ℝ)) *
        ((1 - (p n : ℝ) * (s₀ n : ℝ))⁻¹ ^ 2 - 1) ≤
        ((4 / c ^ 2) * ((1 - (s₀ n : ℝ))⁻¹ ^ 2 - 1)) * B := by
      have hinv_le : (1 - (p n : ℝ) * (s₀ n : ℝ))⁻¹ ^ 2 ≤ (1 - (s₀ n : ℝ))⁻¹ ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (inv_anti₀ (by linarith) (by nlinarith only [(p n).2.2, hs0n.le])) 2
      have hinv_nn1 : 0 ≤ (1 - (p n : ℝ) * (s₀ n : ℝ))⁻¹ ^ 2 - 1 := sub_nonneg.mpr <|
        one_le_pow₀ ((one_le_inv₀ (by linarith)).mpr (by nlinarith only [hp0n.le, hs0n.le]))
      have hinv_nn : 0 ≤ (1 - (s₀ n : ℝ))⁻¹ ^ 2 - 1 := by linarith
      calc _ ≤ (2 * m * (p n : ℝ) * (s₀ n : ℝ) ^ 2) * 1 * ((1 - (s₀ n : ℝ))⁻¹ ^ 2 - 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hp0n.le]) (by positivity))
              (by linarith) hinv_nn1 (by positivity)
        _ ≤ (2 * m * ((2 / c ^ 2) * erAlpha (p n : ℝ)) * (s₀ n : ℝ) ^ 2) *
              ((1 - (s₀ n : ℝ))⁻¹ ^ 2 - 1) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hp_le_α (by positivity)) (sq_nonneg _)) hinv_nn
        _ = ((4 / c ^ 2) * ((1 - (s₀ n : ℝ))⁻¹ ^ 2 - 1)) * B := by dsimp [B]; ring
    have hterm_t : 4 * (s₀ n : ℝ) * (1 - (p n : ℝ)) * t ≤
        ((16 / c ^ 2) * √((s₀ n : ℝ) * max (γ_a n) 0)) * B := by
      have ht1 := four_mul_s_mul_t_le hp0n hs0n hk2 hkn (le_max_right (γ_a n) 0)
        (hγ_le.trans (le_max_left _ _))
      calc _ ≤ 8 * √((s₀ n : ℝ) * max (γ_a n) 0) * (m * (p n : ℝ) * (s₀ n : ℝ) ^ 2) := ht1
        _ ≤ 8 * √((s₀ n : ℝ) * max (γ_a n) 0) *
              (m * ((2 / c ^ 2) * erAlpha (p n : ℝ)) * (s₀ n : ℝ) ^ 2) := by gcongr
        _ = ((16 / c ^ 2) * √((s₀ n : ℝ) * max (γ_a n) 0)) * B := by dsimp [B]; ring
    have hterm_log : -(m * (p n : ℝ) * (s₀ n : ℝ) ^ 2 * (2 - (p n : ℝ))) +
        ζ * Real.log (Real.exp 1 * m * (s₀ n : ℝ) ^ 2 / ζ) ≤
        (1 + (q_a n - 1) * (4 + 6 / c ^ 2)) * B := by
      have hζ_pos : 0 < ζ := lt_of_lt_of_le (by positivity) hζ_lb
      have hlog_ratio := log_exp_mul_div_le_one_add_log_inv hm_pos hp0n hs0n hζ_lb
      have hmul1 : ζ * Real.log (Real.exp 1 * m * (s₀ n : ℝ) ^ 2 / ζ) ≤
          q_a n * (m * (p n : ℝ) * (s₀ n : ℝ) ^ 2) * (1 + Real.log (1 / (p n : ℝ))) :=
        (mul_le_mul_of_nonneg_left hlog_ratio hζ_pos.le).trans
          (mul_le_mul_of_nonneg_right hζ_ub_qa (by linarith [hKL.2.2.2.1]))
      have hid : -(m * (p n : ℝ) * (s₀ n : ℝ) ^ 2 * (2 - (p n : ℝ))) +
          m * (p n : ℝ) * (s₀ n : ℝ) ^ 2 * (1 + Real.log (1 / (p n : ℝ))) = B := by
        dsimp [B]; rw [erAlpha_def]; ring
      have hrem : (q_a n - 1) * (m * (p n : ℝ) * (s₀ n : ℝ) ^ 2) *
          (1 + Real.log (1 / (p n : ℝ))) ≤ ((q_a n - 1) * (4 + 6 / c ^ 2)) * B := by
        have hqa_ge1 : 0 ≤ q_a n - 1 := sub_nonneg.mpr (Real.one_le_exp (Real.sqrt_nonneg _))
        have hmul_KL : (p n : ℝ) * (1 + Real.log (1 / (p n : ℝ))) ≤
            (4 + 6 / c ^ 2) * erAlpha (p n : ℝ) := by
          rw [erAlpha_def]; linarith [mul_le_mul_of_nonneg_left hKL.2.2.2.2 hp0n.le]
        calc _ = (q_a n - 1) * m * (s₀ n : ℝ) ^ 2 * ((p n : ℝ) * (1 + Real.log (1 / (p n : ℝ)))) :=
              by ring
          _ ≤ (q_a n - 1) * m * (s₀ n : ℝ) ^ 2 * ((4 + 6 / c ^ 2) * erAlpha (p n : ℝ)) :=
              mul_le_mul_of_nonneg_left hmul_KL (by positivity)
          _ = ((q_a n - 1) * (4 + 6 / c ^ 2)) * B := by dsimp [B]; ring
      linarith
    have hterm_tail : ζ * ((p n : ℝ) ^ 2 * (s₀ n : ℝ) ^ 2 + 4 * (s₀ n : ℝ) / (1 - (s₀ n : ℝ))) ≤
        (q_a n * (2 / c ^ 2) * ((p n : ℝ) ^ 2 * (s₀ n : ℝ) ^ 2 +
          4 * (s₀ n : ℝ) / (1 - (s₀ n : ℝ)))) * B := by
      have hfac_nn : 0 ≤ (p n : ℝ) ^ 2 * (s₀ n : ℝ) ^ 2 + 4 * (s₀ n : ℝ) / (1 - (s₀ n : ℝ)) := by
        have : 0 < 1 - (s₀ n : ℝ) := by linarith
        positivity
      have h1 : ζ ≤ q_a n * (2 / c ^ 2) * B :=
        calc ζ ≤ q_a n * (m * (p n : ℝ) * (s₀ n : ℝ) ^ 2) := hζ_ub_qa
          _ ≤ q_a n * (m * ((2 / c ^ 2) * erAlpha (p n : ℝ)) * (s₀ n : ℝ) ^ 2) := by gcongr
          _ = q_a n * (2 / c ^ 2) * B := by dsimp [B]; ring
      exact (mul_le_mul_of_nonneg_right h1 hfac_nn).trans_eq (by ring)
    have hsum_bd : -(m * (p n : ℝ) * (s₀ n : ℝ) ^ 2 * (2 - (p n : ℝ)))
        + 2 * m * (p n : ℝ) * (s₀ n : ℝ) ^ 2 * (1 - (p n : ℝ)) *
            ((1 - (p n : ℝ) * (s₀ n : ℝ))⁻¹ ^ 2 - 1)
        + 4 * (s₀ n : ℝ) * (1 - (p n : ℝ)) * t
        + ζ * Real.log (Real.exp 1 * m * (s₀ n : ℝ) ^ 2 / ζ)
        + ζ * ((p n : ℝ) ^ 2 * (s₀ n : ℝ) ^ 2 + 4 * (s₀ n : ℝ) / (1 - (s₀ n : ℝ))) ≤
        μ_a n * (k : ℝ) ^ 2 := by
      have h1 := add_le_add (add_le_add (add_le_add hterm_log hterm_inv) hterm_t) hterm_tail
      have hcomb : (1 + err_a n) * B = (1 + (q_a n - 1) * (4 + 6 / c ^ 2)) * B +
          ((4 / c ^ 2) * ((1 - (s₀ n : ℝ))⁻¹ ^ 2 - 1)) * B +
          ((16 / c ^ 2) * √((s₀ n : ℝ) * max (γ_a n) 0)) * B +
          (q_a n * (2 / c ^ 2) * ((p n : ℝ) ^ 2 * (s₀ n : ℝ) ^ 2 +
            4 * (s₀ n : ℝ) / (1 - (s₀ n : ℝ)))) * B := by dsimp [err_a]; ring
      have hpos_coeff : 0 ≤ (1 + err_a n) * erAlpha (p n : ℝ) * (s₀ n : ℝ) ^ 2 := by
        have : 0 ≤ 1 + err_a n := by linarith
        positivity
      calc _ ≤ (1 + err_a n) * B := by linarith only [h1, hcomb]
        _ = (1 + err_a n) * erAlpha (p n : ℝ) * (s₀ n : ℝ) ^ 2 * m := by dsimp [B]; ring
        _ ≤ (1 + err_a n) * erAlpha (p n : ℝ) * (s₀ n : ℝ) ^ 2 * ((k : ℝ) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left (choose_two_le_sq_div_two k) hpos_coeff
        _ = μ_a n * (k : ℝ) ^ 2 := by dsimp [μ_a]; ring
    dsimp [k] at hsum_bd ⊢; linarith only [hsum_bd]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hcond), mul_zero]

lemma er_dense_case2a_tendsto_zero {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c)
    {p : ℕ → unitInterval} (hp0 : ∀ᶠ n : ℕ in atTop, 0 < (p n : ℝ))
    (hpc : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ 1 - c)
    (hp_dense : Tendsto (fun n : ℕ ↦ Real.log (1 / (p n : ℝ)) / Real.log (n : ℝ))
      atTop (𝓝 0)) :
    let δ := min ε 1
    let s₀ := erDenseThresholdS δ p
    let M := fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) * (s₀ n : ℝ) ^ 2
    let a_a := fun n : ℕ ↦
      max (⌊erAlpha (p n : ℝ) * (n : ℝ)⌋₊ + 1) ⌈erBeta M n * (n : ℝ)⌉₊
    Tendsto (fun n : ℕ ↦ ∫ σ : Equiv.Perm (Fin n),
      (if a_a n ≤ nodeOrbitCount σ 1 ∧ nodeOrbitCount σ 1 ≤ n then
        erDenseCase2Integrand (p n) (s₀ n) n σ else 0)
      ∂Equiv.Perm.uniformMeasure (Fin n)) atTop (𝓝 0) := by
  obtain ⟨hs0_b, hs0_e, _, hs0_l, hns4, hn2s6, _, _, hM_top, hM_ub, _, _⟩ :=
    erDenseThresholdS_asymptotics hε hc hp0 hpc hp_dense
  exact er_dense_case2a_aux (lt_min hε zero_lt_one) hc hp0 hpc
    hs0_b hs0_e hs0_l hns4 hn2s6 hM_top hM_ub

end Case1And2a

/-! ### 4. Case 2(b) -/

section Case2b

private lemma er_dense_case2b_aux {δ c : ℝ} (hδ0 : 0 < δ) (hc : 0 < c)
    {p s₀ : ℕ → unitInterval} (hp0 : ∀ᶠ n : ℕ in atTop, 0 < (p n : ℝ))
    (hpc : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ 1 - c)
    (hs0_bounds : ∀ᶠ n : ℕ in atTop,
      0 < (s₀ n : ℝ) ∧ (s₀ n : ℝ) < 1 / 8 ∧ (p n : ℝ) * (s₀ n : ℝ) < 1)
    (hs0_eq : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * erAlpha (p n : ℝ) * (s₀ n : ℝ) ^ 2 = (2 - δ) * Real.log (n : ℝ))
    (hs0_lim : Tendsto (fun n : ℕ ↦ (s₀ n : ℝ)) atTop (𝓝 0))
    (hns4 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (s₀ n : ℝ) ^ 4) atTop (𝓝 0))
    (hn2s6 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (s₀ n : ℝ) ^ 6) atTop (𝓝 0))
    (hM_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) * (s₀ n : ℝ) ^ 2) atTop atTop)
    (hM_ub : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (p n : ℝ) * (s₀ n : ℝ) ^ 2 ≤ (4 / c ^ 2) * Real.log (n : ℝ)) :
    let M := fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) * (s₀ n : ℝ) ^ 2
    let a_b := fun n : ℕ ↦
      max (⌊erAlpha (p n : ℝ) * (n : ℝ)⌋₊ + 1) ⌈erBetaPrime M n * (n : ℝ)⌉₊
    Tendsto (fun n : ℕ ↦ ∫ σ : Equiv.Perm (Fin n),
      (if a_b n ≤ nodeOrbitCount σ 1 ∧ nodeOrbitCount σ 1 < ⌈erBeta M n * (n : ℝ)⌉₊ then
        erDenseCase2Integrand (p n) (s₀ n) n σ else 0)
      ∂Equiv.Perm.uniformMeasure (Fin n)) atTop (𝓝 0) := by
  intro M a_b
  have hc1 : c < 1 := by obtain ⟨n₀, hn0, hnc⟩ := (hp0.and hpc).exists; linarith
  obtain ⟨hβ_lim, _, hβ_rel, hβ'n_top, hβn_top, hlog_β'n⟩ := erBeta_asymptotics hc hM_top hM_ub
  let C_b : ℝ := 2 * Real.exp 40
  let μ_b : ℕ → ℝ := fun n ↦
    if erAlpha (p n : ℝ) < erBeta M n then
      C_b * (p n : ℝ) * (s₀ n : ℝ) ^ 2 * Real.log (1 / (p n : ℝ))
    else 0
  let a'_b : ℕ → ℕ := fun n ↦ ⌈erBetaPrime M n * (n : ℝ)⌉₊
  let b_b : ℕ → ℕ := fun n ↦ min n ⌈erBeta M n * (n : ℝ)⌉₊
  have hμ_b : ∀ᶠ n : ℕ in atTop, 0 ≤ μ_b n := by
    filter_upwards [hp0, hpc] with n hp0n hpcn
    dsimp [μ_b]; split_ifs
    · have := (erKL_bounds hc hp0n hpcn).2.2.2.1; positivity
    · exact le_rfl
  have ha_top : Tendsto a'_b atTop atTop := tendsto_atTop.mpr fun B ↦
    (hβ'n_top.eventually_ge_atTop (B : ℝ)).mono fun n hn ↦ Nat.cast_le.mp (hn.trans (Nat.le_ceil _))
  have hb_top : Tendsto b_b atTop atTop := tendsto_atTop.mpr fun B ↦
    ((eventually_ge_atTop B).and (hβn_top.eventually_ge_atTop (B : ℝ))).mono fun n ⟨hn1, hn2⟩ ↦
      le_min hn1 (Nat.cast_le.mp (hn2.trans (Nat.le_ceil _)))
  have hb_le : ∀ᶠ n : ℕ in atTop, 1 ≤ b_b n ∧ b_b n ≤ n :=
    (hb_top.eventually_ge_atTop 1).mono fun n hn ↦ ⟨hn, min_le_left _ _⟩
  have ha_cond : ∀ᶠ n : ℕ in atTop, (0 : ℝ) ≤ Real.log (a'_b n : ℝ) - 3 :=
    (ha_top.eventually_ge_atTop 21).mono fun _ h ↦ log_sub_three_nonneg_of_ge_21 h
  have hb_cond : ∀ᶠ n : ℕ in atTop, μ_b n * (b_b n : ℝ) + 0 + 2 - Real.log (b_b n : ℝ) ≤ 0 := by
    let K_b : ℝ := 4 * C_b * (4 + 6 / c ^ 2)
    have hlog_top := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 2, hp0, hpc, hs0_eq, hβ_rel, hβn_top.eventually_ge_atTop 1,
      hlog_β'n, hβ_lim.eventually (Iic_mem_nhds (by positivity : 0 < 1 / (4 * K_b))),
      hlog_top.eventually_ge_atTop 8] with
      n hn2 hp0n hpcn heq ⟨hβ'pos, hβ'le, hβ1⟩ hβn1 hlog_lb hβ_small hlogn8
    dsimp only [Function.comp_apply] at hlogn8
    have hb_ge_β'n : erBetaPrime M n * (n : ℝ) ≤ (b_b n : ℝ) := by
      have hle_n : erBetaPrime M n * (n : ℝ) ≤ (n : ℝ) := by nlinarith [hβ'le.trans hβ1]
      have hle_ceil : erBetaPrime M n * (n : ℝ) ≤ (⌈erBeta M n * (n : ℝ)⌉₊ : ℝ) :=
        (mul_le_mul_of_nonneg_right hβ'le (Nat.cast_nonneg n)).trans (Nat.le_ceil _)
      dsimp [b_b]; rw [Nat.cast_min]; exact le_min hle_n hle_ceil
    have hlog_b_lb : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log (b_b n : ℝ) :=
      hlog_lb.trans (Real.log_le_log (mul_pos hβ'pos (by positivity)) hb_ge_β'n)
    have hμb_ub : μ_b n * (b_b n : ℝ) ≤ (1 / 4 : ℝ) * Real.log (n : ℝ) := by
      dsimp [μ_b]; split_ifs
      · have hb_le_2βn : (b_b n : ℝ) ≤ 2 * (erBeta M n * (n : ℝ)) := by
          have h1 : (b_b n : ℝ) ≤ (⌈erBeta M n * (n : ℝ)⌉₊ : ℝ) := by
            exact_mod_cast min_le_right n ⌈erBeta M n * (n : ℝ)⌉₊
          linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ erBeta M n * (n : ℝ))]
        have hKL := erKL_bounds hc hp0n hpcn
        have hlogp_nn : 0 ≤ Real.log (1 / (p n : ℝ)) := hKL.2.2.2.1.le
        have hn_p_log : (n : ℝ) * (p n : ℝ) * (s₀ n : ℝ) ^ 2 * Real.log (1 / (p n : ℝ)) ≤
            2 * (4 + 6 / c ^ 2) * Real.log (n : ℝ) := by
          have hp_log_le : (p n : ℝ) * Real.log (1 / (p n : ℝ)) ≤
              (4 + 6 / c ^ 2) * erAlpha (p n : ℝ) := by
            rw [erAlpha_def]; linarith [mul_le_mul_of_nonneg_left hKL.2.2.2.2 hp0n.le]
          calc _ = (n : ℝ) * (s₀ n : ℝ) ^ 2 * ((p n : ℝ) * Real.log (1 / (p n : ℝ))) := by ring
            _ ≤ (n : ℝ) * (s₀ n : ℝ) ^ 2 * ((4 + 6 / c ^ 2) * erAlpha (p n : ℝ)) :=
                mul_le_mul_of_nonneg_left hp_log_le (by positivity)
            _ = (4 + 6 / c ^ 2) * ((n : ℝ) * erAlpha (p n : ℝ) * (s₀ n : ℝ) ^ 2) := by ring
            _ = (4 + 6 / c ^ 2) * ((2 - δ) * Real.log (n : ℝ)) := by rw [heq]
            _ ≤ (4 + 6 / c ^ 2) * (2 * Real.log (n : ℝ)) := by gcongr; linarith
            _ = 2 * (4 + 6 / c ^ 2) * Real.log (n : ℝ) := by ring
        have hβ_nn : 0 ≤ erBeta M n := hβ'pos.le.trans hβ'le
        have hK_prod : K_b * erBeta M n ≤ 1 / 4 := by
          have h1 : erBeta M n ≤ (1 / 4) / K_b := hβ_small.trans_eq (by ring)
          linarith [(le_div_iff₀ (by positivity : 0 < K_b)).mp h1]
        calc C_b * (p n : ℝ) * (s₀ n : ℝ) ^ 2 * Real.log (1 / (p n : ℝ)) * (b_b n : ℝ)
            ≤ C_b * (p n : ℝ) * (s₀ n : ℝ) ^ 2 * Real.log (1 / (p n : ℝ)) *
                (2 * (erBeta M n * (n : ℝ))) := mul_le_mul_of_nonneg_left hb_le_2βn (by positivity)
          _ = 2 * C_b * erBeta M n *
                ((n : ℝ) * (p n : ℝ) * (s₀ n : ℝ) ^ 2 * Real.log (1 / (p n : ℝ))) := by ring
          _ ≤ 2 * C_b * erBeta M n * (2 * (4 + 6 / c ^ 2) * Real.log (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hn_p_log (by positivity)
          _ = (K_b * erBeta M n) * Real.log (n : ℝ) := by dsimp [K_b]; ring
          _ ≤ (1 / 4 : ℝ) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right hK_prod (by linarith)
      · rw [zero_mul]; positivity
    linarith
  have hmain_zero := tendsto_integral_exp_n1n2_indicator_zero (μ := μ_b) (ν := fun _ ↦ 0)
    (τ := fun n ↦ (s₀ n : ℝ) ^ 2) (a := a'_b) (b := b_b) hμ_b
    (Eventually.of_forall fun _ ↦ le_rfl) (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (hns4.congr fun n ↦ by ring) hb_le hb_top hb_cond ha_top ha_cond
  have hE_lim := tendsto_er_exp_ge_three_one hn2s6
  refine squeeze_zero' (Eventually.of_forall fun n ↦ integral_nonneg fun σ ↦ by
    split_ifs
    · exact erDenseCase2Integrand_nonneg (p n) (s₀ n) n σ
    · exact le_rfl) ?_ (by simpa using hE_lim.mul hmain_zero)
  have h_log200e_le : ∀ᶠ n : ℕ in atTop, Real.log (200 * Real.exp 1) ≤ Real.log (M n) :=
    (hM_top.eventually_ge_atTop (200 * Real.exp 1)).mono fun _ h ↦ Real.log_le_log (by positivity) h
  have hβ_thr_pos : 0 < min ((c ^ 2 / 2) * Real.exp (-2))
      ((c ^ 2 / 2) * ((1 - c / 2) / Real.exp 40)) := by
    have : 0 < 1 - c / 2 := by linarith
    positivity
  filter_upwards [eventually_ge_atTop 2, hp0, hpc, hs0_bounds,
    hM_top.eventually_ge_atTop (Real.exp 1), h_log200e_le, hβ_rel,
    hβ'n_top.eventually_ge_atTop 4, hβ_lim.eventually (Iio_mem_nhds hβ_thr_pos),
    hs0_lim.eventually (Iic_mem_nhds (Real.sqrt_pos.mpr (half_pos hc))),
    hs0_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100000))] with
    n hn2 hp0n hpcn ⟨hs0n, hs1n, hpsn⟩ hMe hlog200 ⟨hβ'pos, _, _⟩ hβ'n4 hβ_small hs0_sq_c
    hs0_small
  rw [← integral_const_mul]
  refine integral_mono (Equiv.Perm.integrable_uniformMeasure _)
    (Equiv.Perm.integrable_uniformMeasure _) fun σ ↦ ?_
  by_cases hcond : a_b n ≤ nodeOrbitCount σ 1 ∧ nodeOrbitCount σ 1 < ⌈erBeta M n * (n : ℝ)⌉₊
  · set k := nodeOrbitCount σ 1
    have hkn : k ≤ n := by simpa [Fintype.card_fin] using nodeOrbitCount_one_le_card σ
    have hα_lt_k : erAlpha (p n : ℝ) * (n : ℝ) < (k : ℝ) :=
      Nat.lt_of_floor_lt (le_trans (le_max_left _ _) hcond.1)
    have hk_lt_βn : (k : ℝ) < erBeta M n * (n : ℝ) := Nat.lt_ceil.mp hcond.2
    have hα_lt_β : erAlpha (p n : ℝ) < erBeta M n :=
      lt_of_mul_lt_mul_right (hα_lt_k.trans hk_lt_βn) (by positivity)
    have hμ_eq : μ_b n = C_b * (p n : ℝ) * (s₀ n : ℝ) ^ 2 * Real.log (1 / (p n : ℝ)) :=
      ite_eq_left_iff.mpr fun h ↦ absurd hα_lt_β h
    have ha'_le_k : a'_b n ≤ k := (le_max_right _ _).trans hcond.1
    have hk_le_b : k ≤ b_b n := le_min hkn hcond.2.le
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ha'_le_k, hk_le_b⟩ h)]
    dsimp only [erDenseCase2Integrand]
    have hKL := erKL_bounds hc hp0n hpcn
    have hp_ub_β : (p n : ℝ) < (2 / c ^ 2) * erBeta M n := by
      have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
      calc (p n : ℝ) = (2 / c ^ 2) * ((p n : ℝ) * c ^ 2 / 2) := by field_simp [hc2.ne']
        _ < (2 / c ^ 2) * erBeta M n := mul_lt_mul_of_pos_left (hKL.2.2.1.trans_lt hα_lt_β)
          (by positivity)
    have hp_exp2 : (p n : ℝ) ≤ Real.exp (-2) :=
      (hp_ub_β.trans (mul_lt_mul_of_pos_left (hβ_small.trans_le (min_le_left _ _))
        (by positivity))).le.trans_eq (by field_simp [(sq_pos_of_pos hc).ne'])
    have hlogp_ge2 : 2 ≤ Real.log (1 / (p n : ℝ)) := by
      have h1 : Real.exp 2 ≤ 1 / (p n : ℝ) := (le_div_iff₀ hp0n).mpr <|
        (mul_le_mul_of_nonneg_left hp_exp2 (Real.exp_pos 2).le).trans_eq
          (by rw [← Real.exp_add]; simp)
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) h1
    have hp_exp40 : (p n : ℝ) * Real.exp 40 ≤ 1 - c / 2 :=
      ((lt_div_iff₀ (Real.exp_pos 40)).mp ((hp_ub_β.trans (mul_lt_mul_of_pos_left
        (hβ_small.trans_le (min_le_right _ _)) (by positivity))).trans_eq
          (by field_simp [(sq_pos_of_pos hc).ne']))).le
    have hk_ge_β'n : erBetaPrime M n * (n : ℝ) ≤ (k : ℝ) := Nat.ceil_le.mp ha'_le_k
    have hk2 : 2 ≤ k := by exact_mod_cast (by linarith [hβ'n4.trans hk_ge_β'n] : (2 : ℝ) ≤ k)
    have hk_eq : #(erFixedPoints σ) = k := card_erFixedPoints_eq_nodeOrbitCount_one σ
    have hM_pos : 0 < M n := lt_of_lt_of_le (Real.exp_pos 1) hMe
    have hlogM1 : 1 ≤ Real.log (M n) := Real.log_exp 1 ▸ Real.log_le_log (Real.exp_pos 1) hMe
    have hk1_ge_half : (k : ℝ) / 2 ≤ (k : ℝ) - 1 := by
      linarith [(by exact_mod_cast hk2 : (2 : ℝ) ≤ k)]
    have hγ_nonneg : 0 ≤ erDenseGamma (p n : ℝ) (s₀ n : ℝ) n k :=
      erDenseGamma_nonneg hp0n.le hk2 hkn
    have hγ_le_800 : erDenseGamma (p n : ℝ) (s₀ n : ℝ) n k ≤ 800 := by
      rw [erDenseGamma_def]
      have hn_le_100kM : (n : ℝ) ≤ 100 * (k : ℝ) * M n := by
        have h1 : (n : ℝ) / (100 * M n) ≤ erBetaPrime M n * (n : ℝ) := by
          dsimp [erBetaPrime]; rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) hlogM1)
            (by positivity)
        exact (div_le_iff₀ (by positivity)).mp (h1.trans hk_ge_β'n) |>.trans_eq (by ring)
      have hratio_le : 2 * Real.exp 1 * (n : ℝ) / (k : ℝ) ≤ 200 * Real.exp 1 * M n := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < k)]
        calc 2 * Real.exp 1 * (n : ℝ) ≤ 2 * Real.exp 1 * (100 * (k : ℝ) * M n) :=
              mul_le_mul_of_nonneg_left hn_le_100kM (by positivity)
          _ = 200 * Real.exp 1 * M n * (k : ℝ) := by ring
      have hnum_le : 2 * Real.log (2 * Real.exp 1 * (n : ℝ) / (k : ℝ)) ≤ 4 * Real.log (M n) := by
        have h1 := Real.log_le_log (by positivity) hratio_le
        rw [Real.log_mul (by positivity) hM_pos.ne'] at h1; linarith
      have hden_ge : Real.log (M n) / 200 ≤ ((k : ℝ) - 1) * (p n : ℝ) * (s₀ n : ℝ) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right hk_ge_β'n
          (by positivity : 0 ≤ (p n : ℝ) * (s₀ n : ℝ) ^ 2)
        have heq : erBetaPrime M n * (n : ℝ) * ((p n : ℝ) * (s₀ n : ℝ) ^ 2) =
            Real.log (M n) / 100 := by
          rw [show erBetaPrime M n * (n : ℝ) * ((p n : ℝ) * (s₀ n : ℝ) ^ 2) =
              (Real.log (M n) / 100) / M n * M n by dsimp [erBetaPrime, M]; ring,
            div_mul_cancel₀ _ hM_pos.ne']
        have h2 := mul_le_mul_of_nonneg_right hk1_ge_half
          (by positivity : 0 ≤ (p n : ℝ) * (s₀ n : ℝ) ^ 2)
        linarith
      calc 2 * Real.log (2 * Real.exp 1 * (n : ℝ) / (k : ℝ)) /
            (((k : ℝ) - 1) * (p n : ℝ) * (s₀ n : ℝ) ^ 2)
          ≤ (4 * Real.log (M n)) / (Real.log (M n) / 200) :=
            div_le_div₀ (by linarith) hnum_le (by positivity) hden_ge
        _ = 800 := by field_simp [(zero_lt_one.trans_le hlogM1).ne']; ring
    have hexpW_le : Real.exp (1 + Real.lambertW
        ((erDenseGamma (p n : ℝ) (s₀ n : ℝ) n k - 1) / Real.exp 1)) ≤ Real.exp 40 := by
      have h2 : √(2 * erDenseGamma (p n : ℝ) (s₀ n : ℝ) n k) ≤ 40 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith
      exact (exp_one_add_lambertW_div_exp_le_exp_sqrt hγ_nonneg).trans (Real.exp_le_exp.mpr h2)
    set m : ℝ := (k.choose 2 : ℝ); set ζ : ℝ := erDenseZeta (p n : ℝ) (s₀ n : ℝ) n k
    have hm_pos : 0 < m := Nat.cast_pos.mpr (Nat.choose_pos hk2)
    have hζ_lb : m * (p n : ℝ) * (s₀ n : ℝ) ^ 2 ≤ ζ :=
      choose_two_mul_p_sq_le_erDenseZeta hp0n.le n k hk2 hkn
    have hζ_pos : 0 < ζ := lt_of_lt_of_le (by positivity) hζ_lb
    have hζ_ub_exp : ζ ≤ Real.exp 40 * (m * (p n : ℝ) * (s₀ n : ℝ) ^ 2) := by
      dsimp [ζ]; rw [erDenseZeta_def]
      exact (mul_le_mul_of_nonneg_left hexpW_le (by positivity)).trans_eq (by ring)
    have hζ_ub_c : ζ ≤ (1 - c / 2) * m * (s₀ n : ℝ) ^ 2 :=
      calc ζ ≤ m * ((p n : ℝ) * Real.exp 40) * (s₀ n : ℝ) ^ 2 := by linarith
        _ ≤ m * (1 - c / 2) * (s₀ n : ℝ) ^ 2 := by gcongr
        _ = (1 - c / 2) * m * (s₀ n : ℝ) ^ 2 := by ring
    have hs2_c : (s₀ n : ℝ) ^ 2 ≤ c / 2 :=
      (pow_le_pow_left₀ (s₀ n).2.1 hs0_sq_c 2).trans_eq (Real.sq_sqrt (by positivity))
    have hfp := erDenseFixedPointIntegral_drop_neg_le hc hp0n hpcn hs0n
      (by linarith : (s₀ n : ℝ) ≤ 1 / 100) hs2_c (by norm_num : (0 : ℝ) ≤ 800)
      (by linarith : (s₀ n : ℝ) * 800 ≤ 1 / 64) (by omega : 2 ≤ #(erFixedPoints σ))
      (by rw [hk_eq]; exact hγ_le_800) (by rw [hk_eq]; exact hζ_ub_c)
    simp only [hk_eq] at hfp
    refine (mul_le_mul (er_prod_nonFixed_le hpsn σ) hfp (integral_nonneg fun _ ↦ mul_nonneg
      (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)) (by positivity)).trans ?_
    rw [mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hlog_le := (log_exp_mul_div_le_one_add_log_inv hm_pos hp0n hs0n hζ_lb).trans
      (by linarith : 1 + Real.log (1 / (p n : ℝ)) ≤ 2 * Real.log (1 / (p n : ℝ)))
    have hcomb : ζ * Real.log (Real.exp 1 * m * (s₀ n : ℝ) ^ 2 / ζ) + 3 * ζ ≤
        μ_b n * (k : ℝ) ^ 2 := by
      rw [hμ_eq]
      calc ζ * Real.log (Real.exp 1 * m * (s₀ n : ℝ) ^ 2 / ζ) + 3 * ζ
          ≤ ζ * (2 * Real.log (1 / (p n : ℝ))) + (2 * Real.log (1 / (p n : ℝ))) * ζ := by
            gcongr; linarith
        _ = 4 * ζ * Real.log (1 / (p n : ℝ)) := by ring
        _ ≤ 4 * (Real.exp 40 * (((k : ℝ) ^ 2 / 2) * (p n : ℝ) * (s₀ n : ℝ) ^ 2)) *
              Real.log (1 / (p n : ℝ)) := by
            gcongr; exact hζ_ub_exp.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (choose_two_le_sq_div_two k)
                hp0n.le) (sq_nonneg _)) (Real.exp_pos 40).le)
        _ = C_b * (p n : ℝ) * (s₀ n : ℝ) ^ 2 * Real.log (1 / (p n : ℝ)) * (k : ℝ) ^ 2 := by
            dsimp [C_b]; ring
    dsimp [k] at hcomb ⊢; linarith only [hcomb]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]; split_ifs <;> positivity

lemma er_dense_case2b_tendsto_zero {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c)
    {p : ℕ → unitInterval} (hp0 : ∀ᶠ n : ℕ in atTop, 0 < (p n : ℝ))
    (hpc : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ 1 - c)
    (hp_dense : Tendsto (fun n : ℕ ↦ Real.log (1 / (p n : ℝ)) / Real.log (n : ℝ))
      atTop (𝓝 0)) :
    let δ := min ε 1
    let s₀ := erDenseThresholdS δ p
    let M := fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) * (s₀ n : ℝ) ^ 2
    let a_b := fun n : ℕ ↦
      max (⌊erAlpha (p n : ℝ) * (n : ℝ)⌋₊ + 1) ⌈erBetaPrime M n * (n : ℝ)⌉₊
    Tendsto (fun n : ℕ ↦ ∫ σ : Equiv.Perm (Fin n),
      (if a_b n ≤ nodeOrbitCount σ 1 ∧ nodeOrbitCount σ 1 < ⌈erBeta M n * (n : ℝ)⌉₊ then
        erDenseCase2Integrand (p n) (s₀ n) n σ else 0)
      ∂Equiv.Perm.uniformMeasure (Fin n)) atTop (𝓝 0) := by
  obtain ⟨hs0_b, hs0_e, _, hs0_l, hns4, hn2s6, _, _, hM_top, hM_ub, _, _⟩ :=
    erDenseThresholdS_asymptotics hε hc hp0 hpc hp_dense
  exact er_dense_case2b_aux (lt_min hε zero_lt_one) hc hp0 hpc
    hs0_b hs0_e hs0_l hns4 hn2s6 hM_top hM_ub

end Case2b

end Papers.arxiv_2008_10097
