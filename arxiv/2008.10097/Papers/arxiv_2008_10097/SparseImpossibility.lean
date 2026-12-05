module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihong Wu, Jiaming Xu, Sophie H. Yu,
   "Testing correlation of unlabeled random graphs", arXiv:2008.10097,
   https://arxiv.org/abs/2008.10097v4, DOI: https://doi.org/10.1214/22-aap1786. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2008_10097.Concentration
public import Papers.arxiv_2008_10097.SparseConditioning

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2008_10097.PoissonCyclePeelingBridge
import Papers.arxiv_2008_10097.SparseOrbits

/-!
# Sparse Erdős–Rényi Impossibility (`thm:er`, `sec:lb-sparse`)

Formalization of the sparse-regime lower bounds of Theorem 2 (`thm:er`,
`eq:2lowerbound_sparse_strong`) in *Testing Correlation of Unlabeled Random Graphs*
(Wu, Xu, Yu, `arXiv:2008.10097`):

1. **Analytic estimates for `k_n = ⌊3 log n⌋`**: `erCorr_le_s`,
   `tendsto_three_log_mul_log_pow_four_div_id_zero` (`k_n (log k_n)^4 / n → 0`), and
   `tendsto_one_add_rpow_three_log_one` (`(1 + ρ_n^{k_n})^{n^2 / k_n} → 1` for `s_n ≤ 1/2`).
2. **Conditioned second moment (`main.tex:5094-5096`)**: `erCondSecondMoment_sparse_isBigO`
   (`O(1)` when `s_n^2 ≤ 1/100`) and `erCondSecondMoment_sparse_tendsto_one` (`1 + o(1)` when
   `s_n → 0`).
3. **Impossibility theorems (`thm:er` sparse regime, labeled and unlabeled)**:
   - Strong impossibility (`s_n^2 ≤ min ((1 - ω(n^{-1/3})) / (n p_n)) (1/100)`):
     `probTvDist ≤ 1 - c` and nonexistence of strong-detection tests.
   - Weak impossibility (additionally `s_n → 0`):
     `probTvDist → 0` and nonexistence of weak-detection tests.
   Provided both for general `p_n ≤ 1/2` and for `p_n = n^{-Ω(1)}`.

## Main declarations

- `erCorr_le_s`, `tendsto_three_log_mul_log_pow_four_div_id_zero`,
  `tendsto_one_add_rpow_three_log_one`.
- `erCondSecondMoment_sparse_isBigO`, `erCondSecondMoment_sparse_tendsto_one`.
- `probTvDist_erPlanted_le_one_sub_of_sparse`,
  `probTvDist_erUnlabeledPlanted_le_one_sub_of_sparse`,
  `not_exists_achievesStrongDetection_er_of_sparse`,
  `not_exists_achievesStrongDetection_erUnlabeled_of_sparse`,
  `tendsto_probTvDist_erPlanted_zero_of_sparse`,
  `tendsto_probTvDist_erUnlabeledPlanted_zero_of_sparse`,
  `not_exists_achievesWeakDetection_er_of_sparse`,
  `not_exists_achievesWeakDetection_erUnlabeled_of_sparse`.
- `probTvDist_erPlanted_le_one_sub_sparse`,
  `probTvDist_erUnlabeledPlanted_le_one_sub_sparse`,
  `not_exists_achievesStrongDetection_er_sparse`,
  `not_exists_achievesStrongDetection_erUnlabeled_sparse`,
  `tendsto_probTvDist_erPlanted_zero_sparse`,
  `tendsto_probTvDist_erUnlabeledPlanted_zero_sparse`,
  `not_exists_achievesWeakDetection_er_sparse`,
  `not_exists_achievesWeakDetection_erUnlabeled_sparse`.

## Source correspondence

Source file: `main.tex`:
- ,  (lines 1019–1034).
- Proof of  sparse impossibility (`sec:lb-sparse`, lines 5040–5098).

## Formalization Notes

None in this module (the `1 - o(1 / n ^ 3)` error rate of `lmm:cond_high_prob_sparse_ER` is
logged in `SparseConditioning.lean`; only `P(ℰ) → 1` is needed here).
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped Asymptotics ENNReal NNReal Finset BigOperators

namespace Papers.arxiv_2008_10097

/-! ### 1. Correlation Upper Bound and `k_n = ⌊3 log n⌋` Asymptotics -/

section SparseAsymptotics

/-- For any `p s : unitInterval`, the edge correlation satisfies `erCorr p s ≤ s`. -/
theorem erCorr_le_s (p s : unitInterval) : erCorr p s ≤ (s : ℝ) := by
  rw [erCorr_def]
  have h1ps : 0 ≤ 1 - (p : ℝ) * (s : ℝ) := sub_nonneg.mpr (unitIntervalMul p s).2.2
  rcases h1ps.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; exact s.2.1
  · rw [div_le_iff₀ hpos]
    have hdiff : (s : ℝ) * (1 - (p : ℝ) * (s : ℝ)) - (s : ℝ) * (1 - (p : ℝ)) =
        (p : ℝ) * (s : ℝ) * (1 - (s : ℝ)) := by ring
    have hnn : 0 ≤ (p : ℝ) * (s : ℝ) * (1 - (s : ℝ)) :=
      mul_nonneg (mul_nonneg p.2.1 s.2.1) (sub_nonneg.mpr s.2.2)
    linarith

/-- With `k_n = ⌊3 log n⌋`, `k_n (log k_n)^4 / n → 0`. -/
theorem tendsto_three_log_mul_log_pow_four_div_id_zero :
    Tendsto (fun n : ℕ ↦
        (⌊3 * Real.log (n : ℝ)⌋₊ : ℝ) * (Real.log (⌊3 * Real.log (n : ℝ)⌋₊ : ℝ)) ^ 4 /
          (n : ℝ))
      atTop (𝓝 0) := by
  have hlo : (fun x : ℝ ↦ Real.log x ^ (5 : ℝ)) =o[atTop] fun x : ℝ ↦ x ^ (1 : ℝ) :=
    isLittleO_log_rpow_rpow_atTop (5 : ℝ) one_pos
  have hdiv_real : Tendsto (fun x : ℝ ↦ Real.log x ^ (5 : ℝ) / x ^ (1 : ℝ)) atTop (𝓝 0) :=
    hlo.tendsto_div_nhds_zero
  have hlog5_nat : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 5 / (n : ℝ)) atTop (𝓝 0) := by
    refine (hdiv_real.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards with n
    simp only [Function.comp_apply, Real.rpow_one]
    rw [← Real.rpow_natCast (Real.log (n : ℝ)) 5]
    norm_num
  refine squeeze_zero' (Eventually.of_forall fun n ↦ ?_) ?_ (by
    simpa only [mul_zero] using hlog5_nat.const_mul (243 : ℝ))
  · rcases eq_or_ne ⌊3 * Real.log (n : ℝ)⌋₊ 0 with h0 | hne
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ (⌊3 * Real.log (n : ℝ)⌋₊ : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hne
      exact div_nonneg (mul_nonneg (by positivity) (pow_nonneg (Real.log_nonneg h1) 4))
        (Nat.cast_nonneg n)
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog1 : 1 ≤ Real.log (n : ℝ) :=
      (Real.le_log_iff_exp_le hn_pos).mpr
        (by linarith [Real.exp_one_lt_d9, show (3 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn])
    have hk_le : (⌊3 * Real.log (n : ℝ)⌋₊ : ℝ) ≤ 3 * Real.log (n : ℝ) :=
      Nat.floor_le (by linarith)
    have hk_ge1_nat : 1 ≤ ⌊3 * Real.log (n : ℝ)⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hk_ge1 : (1 : ℝ) ≤ (⌊3 * Real.log (n : ℝ)⌋₊ : ℝ) := by exact_mod_cast hk_ge1_nat
    have hlog_k_le : Real.log (⌊3 * Real.log (n : ℝ)⌋₊ : ℝ) ≤ 3 * Real.log (n : ℝ) :=
      (Real.log_le_log (by linarith) hk_le).trans
        (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 3 * Real.log (n : ℝ))])
    have hlog_k_nn : 0 ≤ Real.log (⌊3 * Real.log (n : ℝ)⌋₊ : ℝ) := Real.log_nonneg hk_ge1
    calc (⌊3 * Real.log (n : ℝ)⌋₊ : ℝ) *
          (Real.log (⌊3 * Real.log (n : ℝ)⌋₊ : ℝ)) ^ 4 / (n : ℝ)
        ≤ (3 * Real.log (n : ℝ)) * (3 * Real.log (n : ℝ)) ^ 4 / (n : ℝ) := by gcongr
      _ = 243 * ((Real.log (n : ℝ)) ^ 5 / (n : ℝ)) := by ring

/-- Long-orbit factor convergence (`main.tex:5081-5083`): if eventually `s_n ≤ 1 / 2` and
`k_n = ⌊3 log n⌋`, then `(1 + (erCorr (p_n) (s_n)) ^ k_n) ^ (n ^ 2 / k_n) → 1`. -/
theorem tendsto_one_add_rpow_three_log_one {p s : ℕ → unitInterval}
    (hs : ∀ᶠ n in atTop, (s n : ℝ) ≤ 1 / 2) :
    Tendsto (fun n : ℕ ↦
        (1 + erCorr (p n) (s n) ^ ⌊3 * Real.log (n : ℝ)⌋₊) ^
          ((n : ℝ) ^ 2 / (⌊3 * Real.log (n : ℝ)⌋₊ : ℝ)))
      atTop (𝓝 1) := by
  let k : ℕ → ℕ := fun n ↦ ⌊3 * Real.log (n : ℝ)⌋₊
  have hdiff_pos : 0 < 3 * Real.log 2 - 2 := by linarith [Real.log_two_gt_d9]
  have hexp_arg_zero : Tendsto (fun n : ℕ ↦
      (1 / 2 : ℝ) ^ k n * ((n : ℝ) ^ 2 / (k n : ℝ))) atTop (𝓝 0) := by
    have hupper_zero : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (-(3 * Real.log 2 - 2))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop hdiff_pos).comp tendsto_natCast_atTop_atTop).const_mul (2 : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ hupper_zero
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog1 : 1 ≤ Real.log (n : ℝ) :=
      (Real.le_log_iff_exp_le hn_pos).mpr
        (by linarith [Real.exp_one_lt_d9, show (3 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn])
    have hk_ge1_nat : 1 ≤ k n := Nat.le_floor (by norm_num; linarith)
    have hk_ge1 : (1 : ℝ) ≤ (k n : ℝ) := by exact_mod_cast hk_ge1_nat
    have hk_gt : 3 * Real.log (n : ℝ) - 1 < (k n : ℝ) := by
      have := Nat.lt_floor_add_one (3 * Real.log (n : ℝ))
      dsimp [k]; linarith
    have hhalf_eq : (1 / 2 : ℝ) ^ k n = Real.exp (-(k n : ℝ) * Real.log 2) := by
      rw [one_div, inv_pow, ← Real.exp_log (pow_pos two_pos _), ← Real.exp_neg, Real.log_pow]
      ring_nf
    have hexp_le : (1 / 2 : ℝ) ^ k n ≤ 2 * (n : ℝ) ^ (-(3 * Real.log 2)) := by
      rw [hhalf_eq]
      have harg_le : -(k n : ℝ) * Real.log 2 ≤ Real.log 2 - 3 * Real.log 2 * Real.log (n : ℝ) := by
        nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      calc Real.exp (-(k n : ℝ) * Real.log 2)
          ≤ Real.exp (Real.log 2 - 3 * Real.log 2 * Real.log (n : ℝ)) :=
            Real.exp_le_exp.mpr harg_le
        _ = Real.exp (Real.log 2) * Real.exp (-(3 * Real.log 2) * Real.log (n : ℝ)) := by
            rw [sub_eq_add_neg, Real.exp_add]; ring_nf
        _ = 2 * (n : ℝ) ^ (-(3 * Real.log 2)) := by
            rw [Real.exp_log two_pos, Real.rpow_def_of_pos hn_pos, mul_comm (-(3 * Real.log 2))]
    have hdiv_le : (n : ℝ) ^ 2 / (k n : ℝ) ≤ (n : ℝ) ^ 2 := div_le_self (sq_nonneg _) hk_ge1
    calc (1 / 2 : ℝ) ^ k n * ((n : ℝ) ^ 2 / (k n : ℝ))
        ≤ 2 * (n : ℝ) ^ (-(3 * Real.log 2)) * (n : ℝ) ^ 2 := by gcongr
      _ = 2 * ((n : ℝ) ^ (-(3 * Real.log 2)) * (n : ℝ) ^ (2 : ℝ)) := by
          rw [mul_assoc, Real.rpow_two]
      _ = 2 * (n : ℝ) ^ (-(3 * Real.log 2 - 2)) := by
          rw [← Real.rpow_add hn_pos]; congr 2; ring
  have hexp_one : Tendsto (fun n : ℕ ↦
      Real.exp ((1 / 2 : ℝ) ^ k n * ((n : ℝ) ^ 2 / (k n : ℝ)))) atTop (𝓝 1) :=
    Real.tendsto_exp_nhds_zero_nhds_one.comp hexp_arg_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_one ?_ ?_
  · refine Eventually.of_forall fun n ↦ Real.one_le_rpow ?_ (by positivity)
    linarith [pow_nonneg (erCorr_nonneg (p n) (s n)) (k n)]
  · filter_upwards [hs] with n hsn
    have hcorr_le : erCorr (p n) (s n) ≤ 1 / 2 := (erCorr_le_s (p n) (s n)).trans hsn
    have hpow_le : erCorr (p n) (s n) ^ k n ≤ (1 / 2 : ℝ) ^ k n :=
      pow_le_pow_left₀ (erCorr_nonneg (p n) (s n)) hcorr_le (k n)
    have hbase_nn : 0 ≤ 1 + erCorr (p n) (s n) ^ k n := by
      linarith [pow_nonneg (erCorr_nonneg (p n) (s n)) (k n)]
    have hbase_le : 1 + erCorr (p n) (s n) ^ k n ≤ Real.exp ((1 / 2 : ℝ) ^ k n) := by
      linarith [Real.add_one_le_exp ((1 / 2 : ℝ) ^ k n)]
    calc (1 + erCorr (p n) (s n) ^ k n) ^ ((n : ℝ) ^ 2 / (k n : ℝ))
        ≤ (Real.exp ((1 / 2 : ℝ) ^ k n)) ^ ((n : ℝ) ^ 2 / (k n : ℝ)) :=
          Real.rpow_le_rpow hbase_nn hbase_le (by positivity)
      _ = Real.exp ((1 / 2 : ℝ) ^ k n * ((n : ℝ) ^ 2 / (k n : ℝ))) := by
          rw [← Real.exp_mul]

end SparseAsymptotics

/-! ### 2. Conditional Second Moment in the Sparse Regime (`main.tex:5094-5096`) -/

section SparseSecondMoment

private lemma erCondSecondMoment_le_three_log {n : ℕ} (hn3 : 3 ≤ n) {p s : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) ≤ 1 / 2) (hs1 : (s : ℝ) ≤ 1 / 2)
    (hE0 : erPlantedJointMeasure (Fin n) p s (sparsePseudoforestEvent (Fin n)) ≠ 0) :
    let P_joint := erPlantedJointMeasure (Fin n) p s
    let P' := (P_joint[|sparsePseudoforestEvent (Fin n)]).map Prod.fst
    let Q := erNullMeasure (Fin n) p s
    let k : ℕ := ⌊3 * Real.log (n : ℝ)⌋₊
    P' ≪ Q ∧
    Integrable (fun q ↦ (P'.rnDeriv Q q).toReal ^ 2) Q ∧
    ∫ q, (P'.rnDeriv Q q).toReal ^ 2 ∂Q ≤
      ((P_joint.real (sparsePseudoforestEvent (Fin n)))⁻¹) ^ 2 *
        ((1 + erCorr p s ^ k) ^ ((n : ℝ) ^ 2 / (k : ℝ)) *
          ∫ σ : Equiv.Perm (Fin n),
            orbitPseudoforestProduct σ k (s : ℝ) ∂(Equiv.Perm.uniformMeasure (Fin n))) := by
  intro P_joint P' Q k
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog1 : 1 ≤ Real.log (n : ℝ) :=
    (Real.le_log_iff_exp_le hn_pos).mpr
      (by linarith [Real.exp_one_lt_d9, show (3 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn3])
  have hk1 : 1 ≤ k := Nat.le_floor (by norm_num; linarith)
  have hps : (p : ℝ) * (s : ℝ) < 1 := by nlinarith [s.2.1]
  obtain ⟨hac, hint, hcond_le⟩ := erCondSecondMoment_le_pseudoforest (Fin n) hp0 hps hE0 k
  refine ⟨hac, hint, hcond_le.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))⟩
  have hpt : ∀ σ : Equiv.Perm (Fin n),
      (∫ q, (∏ O ∈ allEdgeOrbits σ, orbitFactor (erEdgeLR p s) σ O q) *
          {q | (erShortOrbitGraphId σ k q).HasPseudoforestDensity}.indicator (fun _ ↦ (1 : ℝ)) q
          ∂Q) ≤
        (1 + erCorr p s ^ k) ^ ((n : ℝ) ^ 2 / (k : ℝ)) * orbitPseudoforestProduct σ k (s : ℝ) := by
    intro σ
    have hbd := er_integral_prod_orbitFactor_pseudoforest_le (V := Fin n) hp0 hp1 hs1 σ hk1
    rw [Fintype.card_fin] at hbd
    simpa only [← orbitPseudoforestProduct_def] using hbd
  calc ∫ σ : Equiv.Perm (Fin n),
          ∫ q, (∏ O ∈ allEdgeOrbits σ, orbitFactor (erEdgeLR p s) σ O q) *
            {q | (erShortOrbitGraphId σ k q).HasPseudoforestDensity}.indicator
              (fun _ ↦ (1 : ℝ)) q ∂Q
          ∂(Equiv.Perm.uniformMeasure (Fin n))
      ≤ ∫ σ : Equiv.Perm (Fin n),
          (1 + erCorr p s ^ k) ^ ((n : ℝ) ^ 2 / (k : ℝ)) *
            orbitPseudoforestProduct σ k (s : ℝ) ∂(Equiv.Perm.uniformMeasure (Fin n)) :=
        integral_mono (Equiv.Perm.integrable_uniformMeasure _)
          (Equiv.Perm.integrable_uniformMeasure _) hpt
    _ = (1 + erCorr p s ^ k) ^ ((n : ℝ) ^ 2 / (k : ℝ)) *
          ∫ σ : Equiv.Perm (Fin n), orbitPseudoforestProduct σ k (s : ℝ)
            ∂(Equiv.Perm.uniformMeasure (Fin n)) :=
        integral_const_mul _ _

private lemma one_le_integral_sq_rnDeriv {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hL2 : Integrable (fun x ↦ (P.rnDeriv Q x).toReal ^ 2) Q) :
    1 ≤ ∫ x, (P.rnDeriv Q x).toReal ^ 2 ∂Q := by
  let L : α → ℝ := fun x ↦ (P.rnDeriv Q x).toReal
  have hL_int : Integrable L Q := Measure.integrable_toReal_rnDeriv
  have hL1 : ∫ x, L x ∂Q = 1 := by rw [Measure.integral_toReal_rnDeriv hPQ, probReal_univ]
  have h0 : 0 ≤ ∫ x, (L x - 1) ^ 2 ∂Q := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun x ↦ (L x - 1) ^ 2) = fun x ↦ L x ^ 2 - 2 * L x + 1 := by ext x; ring
  have hsub : Integrable (fun x ↦ L x ^ 2 - 2 * L x) Q := hL2.sub (hL_int.const_mul 2)
  rw [hexp, integral_add hsub (integrable_const 1), integral_sub hL2 (hL_int.const_mul 2),
    integral_const_mul, hL1, integral_const, probReal_univ, smul_eq_mul] at h0
  linarith

/-- **Bounded sparse conditional second moment (`main.tex:5095`)**: if eventually
`0 < p_n ≤ 1 / 2`, `s_n ^ 2 ≤ 1 / 100`, and `(1 - n p_n s_n ^ 2) ^ 3 * n → ∞`, then the
conditional second moment `E_Q[(dP'/dQ)^2]` is eventually bounded by a constant `M > 0`. -/
theorem erCondSecondMoment_sparse_isBigO {p s : ℕ → unitInterval}
    (hp0 : ∀ᶠ n in atTop, 0 < (p n : ℝ)) (hp1 : ∀ᶠ n in atTop, (p n : ℝ) ≤ 1 / 2)
    (hs : ∀ᶠ n in atTop, (s n : ℝ) ^ 2 ≤ (1 / 100 : ℝ))
    (hq : Tendsto (fun n : ℕ ↦
      (1 - (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 * (n : ℝ)) atTop atTop) :
    ∃ M > 0,
      (∀ᶠ n in atTop,
        ((erPlantedJointMeasure (Fin n) (p n) (s n))[|sparsePseudoforestEvent (Fin n)]).map
            Prod.fst ≪ erNullMeasure (Fin n) (p n) (s n)) ∧
      (∀ᶠ n in atTop, Integrable (fun q ↦
        ((((erPlantedJointMeasure (Fin n) (p n) (s n))[|sparsePseudoforestEvent (Fin n)]).map
            Prod.fst).rnDeriv (erNullMeasure (Fin n) (p n) (s n)) q).toReal ^ 2)
          (erNullMeasure (Fin n) (p n) (s n))) ∧
      (∀ᶠ n in atTop,
        (∫ q, ((((erPlantedJointMeasure (Fin n) (p n) (s n))[|
            sparsePseudoforestEvent (Fin n)]).map Prod.fst).rnDeriv
              (erNullMeasure (Fin n) (p n) (s n)) q).toReal ^ 2
            ∂(erNullMeasure (Fin n) (p n) (s n))) ≤ M) := by
  let k : ℕ → ℕ := fun n ↦ ⌊3 * Real.log (n : ℝ)⌋₊
  have hs_tenth : ∀ᶠ n in atTop, (s n : ℝ) ≤ 1 / 10 :=
    hs.mono fun n hsn ↦ by nlinarith [(s n).2.1]
  have hs_half : ∀ᶠ n in atTop, (s n : ℝ) ≤ 1 / 2 := hs_tenth.mono fun _ h ↦ by linarith
  have hE_lim : Tendsto (fun n : ℕ ↦
      (erPlantedJointMeasure (Fin n) (p n) (s n)).real (sparsePseudoforestEvent (Fin n)))
      atTop (𝓝 1) :=
    tendsto_erPlantedJointMeasure_real_sparsePseudoforestEvent_one Fin Fintype.card_fin hq
  have hE_inv_lim : Tendsto (fun n : ℕ ↦
      ((erPlantedJointMeasure (Fin n) (p n) (s n)).real
        (sparsePseudoforestEvent (Fin n)))⁻¹ ^ 2)
      atTop (𝓝 1) := by
    simpa using (hE_lim.inv₀ one_ne_zero).pow 2
  have hlong_lim := tendsto_one_add_rpow_three_log_one (p := p) hs_half
  have hjk_O := isBigO_integral_orbitPseudoforestProduct Fin Fintype.card_fin
    (s := fun n ↦ (s n : ℝ)) tendsto_three_log_mul_log_pow_four_div_id_zero
    (Eventually.of_forall fun n ↦ (s n).2.1) hs_tenth
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hjk_O
  let M : ℝ := 4 * max C 1
  have hM_pos : 0 < M := by positivity
  have hcore : ∀ᶠ n in atTop,
      ((erPlantedJointMeasure (Fin n) (p n) (s n))[|sparsePseudoforestEvent (Fin n)]).map
          Prod.fst ≪ erNullMeasure (Fin n) (p n) (s n) ∧
      Integrable (fun q ↦
        ((((erPlantedJointMeasure (Fin n) (p n) (s n))[|sparsePseudoforestEvent (Fin n)]).map
            Prod.fst).rnDeriv (erNullMeasure (Fin n) (p n) (s n)) q).toReal ^ 2)
          (erNullMeasure (Fin n) (p n) (s n)) ∧
      (∫ q, ((((erPlantedJointMeasure (Fin n) (p n) (s n))[|
          sparsePseudoforestEvent (Fin n)]).map Prod.fst).rnDeriv
            (erNullMeasure (Fin n) (p n) (s n)) q).toReal ^ 2
          ∂(erNullMeasure (Fin n) (p n) (s n))) ≤ M := by
    filter_upwards [eventually_ge_atTop 3, hp0, hp1, hs_half,
      hE_lim.eventually (lt_mem_nhds zero_lt_one),
      hE_inv_lim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      hlong_lim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)), hC] with
      n hn3 hp0n hp1n hshn hEpos hEinv hlong hCn
    have hE0 : erPlantedJointMeasure (Fin n) (p n) (s n) (sparsePseudoforestEvent (Fin n)) ≠ 0 :=
      fun h0 ↦ by simp [measureReal_def, h0] at hEpos
    obtain ⟨hac, hint, hbd⟩ := erCondSecondMoment_le_three_log hn3 hp0n hp1n hshn hE0
    refine ⟨hac, hint, hbd.trans ?_⟩
    simp only [Pi.one_apply, norm_one, mul_one] at hCn
    have hjk_le : ∫ σ : Equiv.Perm (Fin n),
        orbitPseudoforestProduct σ (k n) (s n : ℝ) ∂(Equiv.Perm.uniformMeasure (Fin n)) ≤
        max C 1 := (le_abs_self _).trans (hCn.trans (le_max_left C 1))
    have hjk_nn : 0 ≤ ∫ σ : Equiv.Perm (Fin n),
        orbitPseudoforestProduct σ (k n) (s n : ℝ) ∂(Equiv.Perm.uniformMeasure (Fin n)) :=
      integral_nonneg fun σ ↦ zero_le_one.trans (one_le_orbitPseudoforestProduct σ (k n) (s n).2.1)
    have hlong_nn : 0 ≤ (1 + erCorr (p n) (s n) ^ k n) ^ ((n : ℝ) ^ 2 / (k n : ℝ)) :=
      Real.rpow_nonneg (by linarith [pow_nonneg (erCorr_nonneg (p n) (s n)) (k n)]) _
    calc ((erPlantedJointMeasure (Fin n) (p n) (s n)).real
            (sparsePseudoforestEvent (Fin n)))⁻¹ ^ 2 *
          ((1 + erCorr (p n) (s n) ^ k n) ^ ((n : ℝ) ^ 2 / (k n : ℝ)) *
            ∫ σ : Equiv.Perm (Fin n),
              orbitPseudoforestProduct σ (k n) (s n : ℝ) ∂(Equiv.Perm.uniformMeasure (Fin n)))
        ≤ 2 * (2 * max C 1) := by gcongr
      _ = M := by dsimp [M]; ring
  exact ⟨M, hM_pos, hcore.mono fun _ h ↦ h.1, hcore.mono fun _ h ↦ h.2.1,
    hcore.mono fun _ h ↦ h.2.2⟩

/-- **Sparse conditional second moment convergence (`main.tex:5096`)**: if eventually
`0 < p_n ≤ 1 / 2`, `s_n → 0`, and `(1 - n p_n s_n ^ 2) ^ 3 * n → ∞`, then the conditional
second moment `E_Q[(dP'/dQ)^2]` converges to `1`. -/
theorem erCondSecondMoment_sparse_tendsto_one {p s : ℕ → unitInterval}
    (hp0 : ∀ᶠ n in atTop, 0 < (p n : ℝ)) (hp1 : ∀ᶠ n in atTop, (p n : ℝ) ≤ 1 / 2)
    (hs_zero : Tendsto (fun n ↦ (s n : ℝ)) atTop (𝓝 0))
    (hq : Tendsto (fun n : ℕ ↦
      (1 - (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 * (n : ℝ)) atTop atTop) :
    (∀ᶠ n in atTop,
      ((erPlantedJointMeasure (Fin n) (p n) (s n))[|sparsePseudoforestEvent (Fin n)]).map
          Prod.fst ≪ erNullMeasure (Fin n) (p n) (s n)) ∧
    (∀ᶠ n in atTop, Integrable (fun q ↦
      ((((erPlantedJointMeasure (Fin n) (p n) (s n))[|sparsePseudoforestEvent (Fin n)]).map
          Prod.fst).rnDeriv (erNullMeasure (Fin n) (p n) (s n)) q).toReal ^ 2)
        (erNullMeasure (Fin n) (p n) (s n))) ∧
    Tendsto (fun n ↦
      ∫ q, ((((erPlantedJointMeasure (Fin n) (p n) (s n))[|
          sparsePseudoforestEvent (Fin n)]).map Prod.fst).rnDeriv
            (erNullMeasure (Fin n) (p n) (s n)) q).toReal ^ 2
        ∂(erNullMeasure (Fin n) (p n) (s n))) atTop (𝓝 1) := by
  let k : ℕ → ℕ := fun n ↦ ⌊3 * Real.log (n : ℝ)⌋₊
  have hs_half : ∀ᶠ n in atTop, (s n : ℝ) ≤ 1 / 2 :=
    (hs_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
  have hE_lim : Tendsto (fun n : ℕ ↦
      (erPlantedJointMeasure (Fin n) (p n) (s n)).real (sparsePseudoforestEvent (Fin n)))
      atTop (𝓝 1) :=
    tendsto_erPlantedJointMeasure_real_sparsePseudoforestEvent_one Fin Fintype.card_fin hq
  have hE_inv_lim : Tendsto (fun n : ℕ ↦
      ((erPlantedJointMeasure (Fin n) (p n) (s n)).real
        (sparsePseudoforestEvent (Fin n)))⁻¹ ^ 2)
      atTop (𝓝 1) := by
    simpa using (hE_lim.inv₀ one_ne_zero).pow 2
  have hlong_lim := tendsto_one_add_rpow_three_log_one (p := p) hs_half
  have hjk_lim := tendsto_integral_orbitPseudoforestProduct_one Fin Fintype.card_fin
    (s := fun n ↦ (s n : ℝ)) tendsto_three_log_mul_log_pow_four_div_id_zero
    (Eventually.of_forall fun n ↦ (s n).2.1) hs_zero
  have hupper_lim : Tendsto (fun n : ℕ ↦
      ((erPlantedJointMeasure (Fin n) (p n) (s n)).real
          (sparsePseudoforestEvent (Fin n)))⁻¹ ^ 2 *
        ((1 + erCorr (p n) (s n) ^ k n) ^ ((n : ℝ) ^ 2 / (k n : ℝ)) *
          ∫ σ : Equiv.Perm (Fin n),
            orbitPseudoforestProduct σ (k n) (s n : ℝ) ∂(Equiv.Perm.uniformMeasure (Fin n))))
      atTop (𝓝 1) := by
    simpa only [mul_one] using hE_inv_lim.mul (hlong_lim.mul hjk_lim)
  have hcore : ∀ᶠ n in atTop,
      ((erPlantedJointMeasure (Fin n) (p n) (s n))[|sparsePseudoforestEvent (Fin n)]).map
          Prod.fst ≪ erNullMeasure (Fin n) (p n) (s n) ∧
      Integrable (fun q ↦
        ((((erPlantedJointMeasure (Fin n) (p n) (s n))[|sparsePseudoforestEvent (Fin n)]).map
            Prod.fst).rnDeriv (erNullMeasure (Fin n) (p n) (s n)) q).toReal ^ 2)
          (erNullMeasure (Fin n) (p n) (s n)) := by
    filter_upwards [eventually_ge_atTop 3, hp0, hp1, hs_half,
      hE_lim.eventually (lt_mem_nhds zero_lt_one)] with n hn3 hp0n hp1n hshn hEpos
    have hE0 : erPlantedJointMeasure (Fin n) (p n) (s n) (sparsePseudoforestEvent (Fin n)) ≠ 0 :=
      fun h0 ↦ by simp [measureReal_def, h0] at hEpos
    obtain ⟨hac, hint, _⟩ := erCondSecondMoment_le_three_log hn3 hp0n hp1n hshn hE0
    exact ⟨hac, hint⟩
  refine ⟨hcore.mono fun _ h ↦ h.1, hcore.mono fun _ h ↦ h.2, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · filter_upwards [hcore, hE_lim.eventually (lt_mem_nhds zero_lt_one)] with n ⟨hac, hint⟩ hEpos
    have hE0 : erPlantedJointMeasure (Fin n) (p n) (s n) (sparsePseudoforestEvent (Fin n)) ≠ 0 :=
      fun h0 ↦ by simp [measureReal_def, h0] at hEpos
    have _ : IsProbabilityMeasure
        ((erPlantedJointMeasure (Fin n) (p n) (s n))[|sparsePseudoforestEvent (Fin n)]) :=
      cond_isProbabilityMeasure hE0
    have _ : IsProbabilityMeasure
        (((erPlantedJointMeasure (Fin n) (p n) (s n))[|sparsePseudoforestEvent (Fin n)]).map
          Prod.fst) :=
      (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
    exact one_le_integral_sq_rnDeriv _ _ hac hint
  · filter_upwards [eventually_ge_atTop 3, hp0, hp1, hs_half,
      hE_lim.eventually (lt_mem_nhds zero_lt_one)] with n hn3 hp0n hp1n hshn hEpos
    have hE0 : erPlantedJointMeasure (Fin n) (p n) (s n) (sparsePseudoforestEvent (Fin n)) ≠ 0 :=
      fun h0 ↦ by simp [measureReal_def, h0] at hEpos
    exact (erCondSecondMoment_le_three_log hn3 hp0n hp1n hshn hE0).2.2

end SparseSecondMoment

/-! ### 3. Sparse Erdős–Rényi Impossibility (`thm:er`, `eq:2lowerbound_sparse_strong`) -/

section SparseImpossibilityMain

private lemma pi_dirac_const {ι α : Type*} [Fintype ι] [MeasurableSpace α] (a : α) :
    (Measure.pi fun _ : ι ↦ Measure.dirac a) = Measure.dirac (fun _ ↦ a) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  by_cases h : ∀ i : ι, a ∈ s i
  · have hmem : (fun _ : ι ↦ a) ∈ Set.univ.pi s := fun i _ ↦ h i
    rw [Set.indicator_of_mem hmem, Pi.one_apply]
    symm
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_mem (h i), Pi.one_apply]
  · have hnmem : (fun _ : ι ↦ a) ∉ Set.univ.pi s := fun hm ↦ h fun i ↦ hm i trivial
    rw [Set.indicator_of_notMem hnmem]
    push Not at h
    obtain ⟨i, hi⟩ := h
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_notMem hi]

private lemma prod_dirac_pair {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (a : α) (b : β) : (Measure.dirac a).prod (Measure.dirac b) = Measure.dirac (a, b) := by
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [Measure.dirac_apply' _ (hs.prod ht), Measure.dirac_apply' _ hs, Measure.dirac_apply' _ ht]
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ t <;> simp [ha, hb]

private lemma erPlantedMeasure_eq_erNullMeasure_of_p_eq_zero (V : Type*) [Fintype V] [DecidableEq V]
    {p s : unitInterval} (hp : (p : ℝ) = 0) :
    erPlantedMeasure V p s = erNullMeasure V p s := by
  have hcb : correlatedBernoulli p s = Measure.dirac (false, false) := by
    rw [correlatedBernoulli_def, hp]
    simp
  have hmul : unitIntervalMul p s = 0 := Subtype.ext (by simp [hp])
  have hbern : bernoulliMeasure true false (unitIntervalMul p s) = Measure.dirac false := by
    rw [hmul]
    refine Measure.ext_of_singleton fun b ↦ ?_
    cases b
    · rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl,
        Measure.dirac_apply' _ (measurableSet_singleton false)]
      simp
    · rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp),
        Measure.dirac_apply' _ (measurableSet_singleton true)]
      simp
  have hpi_cb : (Measure.pi fun _ : OffDiagSym2 V ↦ correlatedBernoulli p s) =
      Measure.dirac (fun _ ↦ (false, false)) := by
    simp_rw [hcb]
    exact pi_dirac_const (false, false)
  have hpi_bern : (Measure.pi fun _ : OffDiagSym2 V ↦
        bernoulliMeasure true false (unitIntervalMul p s)) =
      Measure.dirac (fun _ ↦ false) := by
    simp_rw [hbern]
    exact pi_dirac_const false
  have hnull : erNullMeasure V p s = Measure.dirac ((fun _ ↦ false), (fun _ ↦ false)) := by
    rw [erNullMeasure_def, hpi_bern, prod_dirac_pair]
  have hcond : erPlantedCondMeasure V p s =
      fun _ : Equiv.Perm V ↦ Measure.dirac ((fun _ ↦ false), (fun _ ↦ false)) := by
    funext π
    rw [erPlantedCondMeasure_def, hpi_cb, Measure.map_dirac' (by fun_prop)]
  rw [erPlantedMeasure_def, hcond, Measure.bind_const, measure_univ, one_smul, ← hnull]

private lemma probTvDist_erPlanted_le_one_sub_of_pos {p s : ℕ → unitInterval}
    (hp0 : ∀ᶠ n in atTop, 0 < (p n : ℝ)) (hp1 : ∀ᶠ n in atTop, (p n : ℝ) ≤ 1 / 2)
    (hs : ∀ᶠ n in atTop, (s n : ℝ) ^ 2 ≤ (1 / 100 : ℝ))
    (hq : Tendsto (fun n : ℕ ↦
      (1 - (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 * (n : ℝ)) atTop atTop) :
    ∃ c > 0, ∀ᶠ n in atTop,
      probTvDist (erPlantedMeasure (Fin n) (p n) (s n)) (erNullMeasure (Fin n) (p n) (s n)) ≤
        1 - c := by
  obtain ⟨M, hM_pos, hP'_ac, hP'_L2, hP'_bd⟩ := erCondSecondMoment_sparse_isBigO hp0 hp1 hs hq
  have hE_lim : Tendsto (fun n : ℕ ↦
      (erPlantedJointMeasure (Fin n) (p n) (s n)).real (sparsePseudoforestEvent (Fin n)))
      atTop (𝓝 1) :=
    tendsto_erPlantedJointMeasure_real_sparsePseudoforestEvent_one Fin Fintype.card_fin hq
  obtain ⟨c, hc_pos, htv⟩ := conditional_secondMoment_strong_impossibility
    (fun n ↦ erPlantedJointMeasure (Fin n) (p n) (s n))
    (fun n ↦ erNullMeasure (Fin n) (p n) (s n))
    (fun n ↦ sparsePseudoforestEvent (Fin n))
    (fun n ↦ measurableSet_sparsePseudoforestEvent (Fin n))
    hE_lim hM_pos hP'_ac hP'_L2 hP'_bd
  refine ⟨c, hc_pos, htv.mono fun n hn ↦ ?_⟩
  simpa only [← erPlantedMeasure_eq_map_fst] using hn

private lemma tendsto_probTvDist_erPlanted_zero_of_pos {p s : ℕ → unitInterval}
    (hp0 : ∀ᶠ n in atTop, 0 < (p n : ℝ)) (hp1 : ∀ᶠ n in atTop, (p n : ℝ) ≤ 1 / 2)
    (hs_zero : Tendsto (fun n ↦ (s n : ℝ)) atTop (𝓝 0))
    (hq : Tendsto (fun n : ℕ ↦
      (1 - (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 * (n : ℝ)) atTop atTop) :
    Tendsto (fun n ↦
      probTvDist (erPlantedMeasure (Fin n) (p n) (s n)) (erNullMeasure (Fin n) (p n) (s n)))
      atTop (𝓝 0) := by
  obtain ⟨hP'_ac, hP'_L2, hP'_lim⟩ := erCondSecondMoment_sparse_tendsto_one hp0 hp1 hs_zero hq
  have hE_lim : Tendsto (fun n : ℕ ↦
      (erPlantedJointMeasure (Fin n) (p n) (s n)).real (sparsePseudoforestEvent (Fin n)))
      atTop (𝓝 1) :=
    tendsto_erPlantedJointMeasure_real_sparsePseudoforestEvent_one Fin Fintype.card_fin hq
  have htv := conditional_secondMoment_weak_impossibility
    (fun n ↦ erPlantedJointMeasure (Fin n) (p n) (s n))
    (fun n ↦ erNullMeasure (Fin n) (p n) (s n))
    (fun n ↦ sparsePseudoforestEvent (Fin n))
    (fun n ↦ measurableSet_sparsePseudoforestEvent (Fin n))
    hE_lim hP'_ac hP'_L2 hP'_lim
  simpa only [← erPlantedMeasure_eq_map_fst] using htv

private noncomputable def sparseLiftP (p : ℕ → unitInterval) (n : ℕ) : unitInterval :=
  if 0 < (p n : ℝ) then p n
  else ⟨min (1 / 2 : ℝ) (1 / (2 * ((n : ℝ) + 1))), by positivity,
    (min_le_left _ _).trans (by norm_num)⟩

private lemma sparseLiftP_eq_self {p : ℕ → unitInterval} {n : ℕ} (hpos : 0 < (p n : ℝ)) :
    sparseLiftP p n = p n := by
  simp [sparseLiftP, hpos]

private lemma sparse_pos_lift_props {p s : ℕ → unitInterval}
    (hp1 : ∀ᶠ n in atTop, (p n : ℝ) ≤ 1 / 2)
    (hq : Tendsto (fun n : ℕ ↦
      (1 - (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 * (n : ℝ)) atTop atTop) :
    (∀ᶠ n in atTop, 0 < (sparseLiftP p n : ℝ)) ∧
    (∀ᶠ n in atTop, (sparseLiftP p n : ℝ) ≤ 1 / 2) ∧
    Tendsto (fun n : ℕ ↦
      (1 - (n : ℝ) * (sparseLiftP p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 * (n : ℝ)) atTop atTop := by
  refine ⟨Eventually.of_forall fun n ↦ ?_, ?_, ?_⟩
  · by_cases hpos : 0 < (p n : ℝ)
    · simpa [sparseLiftP_eq_self hpos] using hpos
    · have heq : (sparseLiftP p n : ℝ) = min (1 / 2 : ℝ) (1 / (2 * ((n : ℝ) + 1))) := by
        simp [sparseLiftP, hpos]
      rw [heq]
      exact lt_min (by norm_num) (by positivity)
  · filter_upwards [hp1] with n hp1n
    by_cases hpos : 0 < (p n : ℝ)
    · simpa [sparseLiftP_eq_self hpos] using hp1n
    · have heq : (sparseLiftP p n : ℝ) = min (1 / 2 : ℝ) (1 / (2 * ((n : ℝ) + 1))) := by
        simp [sparseLiftP, hpos]
      rw [heq]
      exact min_le_left _ _
  · rw [tendsto_atTop_atTop] at hq ⊢
    intro B
    obtain ⟨N₁, hN₁⟩ := hq B
    obtain ⟨N₂, hN₂⟩ := tendsto_atTop_atTop.mp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 8)) B
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    by_cases hpos : 0 < (p n : ℝ)
    · rw [sparseLiftP_eq_self hpos]
      exact hN₁ n ((le_max_left N₁ N₂).trans hn)
    · have hp_le : (sparseLiftP p n : ℝ) ≤ 1 / (2 * ((n : ℝ) + 1)) := by
        have heq : (sparseLiftP p n : ℝ) = min (1 / 2 : ℝ) (1 / (2 * ((n : ℝ) + 1))) := by
          simp [sparseLiftP, hpos]
        rw [heq]
        exact min_le_right _ _
      have hs2_le : (s n : ℝ) ^ 2 ≤ 1 := by nlinarith [(s n).2.1, (s n).2.2]
      have hn_lt : (n : ℝ) / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hprod_le : (n : ℝ) * (sparseLiftP p n : ℝ) * (s n : ℝ) ^ 2 ≤ 1 / 2 := by
        calc (n : ℝ) * (sparseLiftP p n : ℝ) * (s n : ℝ) ^ 2
            ≤ (n : ℝ) * (1 / (2 * ((n : ℝ) + 1))) * 1 := by gcongr
          _ = (n : ℝ) / (2 * ((n : ℝ) + 1)) := by ring
          _ ≤ 1 / 2 := hn_lt
      have hpow_ge : (1 / 8 : ℝ) ≤ (1 - (n : ℝ) * (sparseLiftP p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 := by
        calc (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 := by norm_num
          _ ≤ (1 - (n : ℝ) * (sparseLiftP p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 := by gcongr; linarith
      calc B ≤ (1 / 8 : ℝ) * (n : ℝ) := hN₂ n ((le_max_right N₁ N₂).trans hn)
        _ ≤ (1 - (n : ℝ) * (sparseLiftP p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 * (n : ℝ) := by gcongr

private lemma not_achievesStrongDetection_of_probTvDist_le_one_sub
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P Q : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
    {c : ℝ} (hc : 0 < c) (htv : ∀ᶠ n in atTop, probTvDist (P n) (Q n) ≤ 1 - c) :
    ¬ ∃ (T : ∀ n, Ω n → ℝ) (τ : ℕ → ℝ),
        (∀ n, Measurable (T n)) ∧ AchievesStrongDetection P Q T τ := by
  rintro ⟨T, τ, hT, hstrong⟩
  rw [achievesStrongDetection_iff] at hstrong
  have hev := (hstrong.eventually (gt_mem_nhds hc)).and htv
  obtain ⟨n, hn_err, hn_tv⟩ := hev.exists
  linarith [one_sub_probTvDist_le_testingError (P n) (Q n) (hT n) (τ n)]

private lemma not_achievesWeakDetection_of_probTvDist_tendsto_zero
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P Q : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
    (htv : Tendsto (fun n ↦ probTvDist (P n) (Q n)) atTop (𝓝 0)) :
    ¬ ∃ (T : ∀ n, Ω n → ℝ) (τ : ℕ → ℝ),
        (∀ n, Measurable (T n)) ∧ AchievesWeakDetection P Q T τ := by
  rintro ⟨T, τ, hT, hweak⟩
  rw [achievesWeakDetection_iff] at hweak
  set L := limsup (fun n ↦ (P n).real {ω | T n ω < τ n} + (Q n).real {ω | τ n ≤ T n ω}) atTop
  set ε := (1 - L) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun n ↦ (P n).real {ω | T n ω < τ n} + (Q n).real {ω | τ n ≤ T n ω}) :=
    isBoundedUnder_of ⟨2, fun n ↦ by
      have h1 : (P n).real {ω | T n ω < τ n} ≤ 1 := by
        simpa only [probReal_univ] using measureReal_mono (μ := P n) (Set.subset_univ _)
      have h2 : (Q n).real {ω | τ n ≤ T n ω} ≤ 1 := by
        simpa only [probReal_univ] using measureReal_mono (μ := Q n) (Set.subset_univ _)
      linarith⟩
  have hlt1 := eventually_lt_of_limsup_lt (by dsimp [ε]; linarith : L < 1 - ε) hbdd
  have hlt2 := htv.eventually (gt_mem_nhds hε)
  obtain ⟨n, hn1, hn2⟩ := (hlt1.and hlt2).exists
  linarith [one_sub_probTvDist_le_testingError (P n) (Q n) (hT n) (τ n)]

/-- **Sparse Erdős–Rényi strong impossibility (`eq:2lowerbound_sparse_strong`)**:
if eventually `p_n ≤ 1 / 2`, `s_n ^ 2 ≤ 1 / 100`, and `(1 - n p_n s_n ^ 2) ^ 3 * n → ∞`, then
`probTvDist (erPlantedMeasure (Fin n) (p n) (s n)) (erNullMeasure (Fin n) (p n) (s n)) = 1 - Ω(1)`.
-/
theorem probTvDist_erPlanted_le_one_sub_of_sparse {p s : ℕ → unitInterval}
    (hp1 : ∀ᶠ n in atTop, (p n : ℝ) ≤ 1 / 2)
    (hs : ∀ᶠ n in atTop, (s n : ℝ) ^ 2 ≤ (1 / 100 : ℝ))
    (hq : Tendsto (fun n : ℕ ↦
      (1 - (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 * (n : ℝ)) atTop atTop) :
    ∃ c > 0, ∀ᶠ n in atTop,
      probTvDist (erPlantedMeasure (Fin n) (p n) (s n)) (erNullMeasure (Fin n) (p n) (s n)) ≤
        1 - c := by
  obtain ⟨hp'0, hp'1, hq'⟩ := sparse_pos_lift_props hp1 hq
  obtain ⟨c, hc_pos, htv'⟩ := probTvDist_erPlanted_le_one_sub_of_pos hp'0 hp'1 hs hq'
  refine ⟨min c (1 / 2), lt_min hc_pos (by norm_num), htv'.mono fun n hn ↦ ?_⟩
  by_cases hpos : 0 < (p n : ℝ)
  · rw [sparseLiftP_eq_self hpos] at hn
    exact hn.trans (by linarith [min_le_left c (1 / 2 : ℝ)])
  · have hp_zero : (p n : ℝ) = 0 := le_antisymm (le_of_not_gt hpos) (p n).2.1
    rw [erPlantedMeasure_eq_erNullMeasure_of_p_eq_zero (Fin n) hp_zero, probTvDist_self]
    linarith [min_le_right c (1 / 2 : ℝ)]

/-- **Unlabeled sparse Erdős–Rényi strong impossibility (`prob:HypTesting`, `thm:er`)**:
under the hypotheses of `probTvDist_erPlanted_le_one_sub_of_sparse`,
`probTvDist (erUnlabeledPlantedMeasure (Fin n) (p n) (s n))
  (erUnlabeledNullMeasure (Fin n) (p n) (s n)) = 1 - Ω(1)`. -/
theorem probTvDist_erUnlabeledPlanted_le_one_sub_of_sparse {p s : ℕ → unitInterval}
    (hp1 : ∀ᶠ n in atTop, (p n : ℝ) ≤ 1 / 2)
    (hs : ∀ᶠ n in atTop, (s n : ℝ) ^ 2 ≤ (1 / 100 : ℝ))
    (hq : Tendsto (fun n : ℕ ↦
      (1 - (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 * (n : ℝ)) atTop atTop) :
    ∃ c > 0, ∀ᶠ n in atTop,
      probTvDist (erUnlabeledPlantedMeasure (Fin n) (p n) (s n))
        (erUnlabeledNullMeasure (Fin n) (p n) (s n)) ≤ 1 - c := by
  simp_rw [probTvDist_erUnlabeled_eq]
  exact probTvDist_erPlanted_le_one_sub_of_sparse hp1 hs hq

/-- **Impossibility of strong detection in the sparse Erdős–Rényi regime (labeled)**. -/
theorem not_exists_achievesStrongDetection_er_of_sparse {p s : ℕ → unitInterval}
    (hp1 : ∀ᶠ n in atTop, (p n : ℝ) ≤ 1 / 2)
    (hs : ∀ᶠ n in atTop, (s n : ℝ) ^ 2 ≤ (1 / 100 : ℝ))
    (hq : Tendsto (fun n : ℕ ↦
      (1 - (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 * (n : ℝ)) atTop atTop) :
    ¬ ∃ (T : ∀ n, (OffDiagSym2 (Fin n) → Bool) × (OffDiagSym2 (Fin n) → Bool) → ℝ) (τ : ℕ → ℝ),
        (∀ n, Measurable (T n)) ∧
        AchievesStrongDetection (fun n ↦ erPlantedMeasure (Fin n) (p n) (s n))
          (fun n ↦ erNullMeasure (Fin n) (p n) (s n)) T τ := by
  obtain ⟨c, hc, htv⟩ := probTvDist_erPlanted_le_one_sub_of_sparse hp1 hs hq
  exact not_achievesStrongDetection_of_probTvDist_le_one_sub hc htv

/-- **Impossibility of strong detection in the sparse Erdős–Rényi regime (unlabeled)**. -/
theorem not_exists_achievesStrongDetection_erUnlabeled_of_sparse {p s : ℕ → unitInterval}
    (hp1 : ∀ᶠ n in atTop, (p n : ℝ) ≤ 1 / 2)
    (hs : ∀ᶠ n in atTop, (s n : ℝ) ^ 2 ≤ (1 / 100 : ℝ))
    (hq : Tendsto (fun n : ℕ ↦
      (1 - (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 * (n : ℝ)) atTop atTop) :
    ¬ ∃ (T : ∀ n, UnlabeledGraph (Fin n) Bool × UnlabeledGraph (Fin n) Bool → ℝ) (τ : ℕ → ℝ),
        (∀ n, Measurable (T n)) ∧
        AchievesStrongDetection (fun n ↦ erUnlabeledPlantedMeasure (Fin n) (p n) (s n))
          (fun n ↦ erUnlabeledNullMeasure (Fin n) (p n) (s n)) T τ := by
  obtain ⟨c, hc, htv⟩ := probTvDist_erUnlabeledPlanted_le_one_sub_of_sparse hp1 hs hq
  exact not_achievesStrongDetection_of_probTvDist_le_one_sub hc htv

/-- **Sparse Erdős–Rényi weak impossibility (`thm:er`)**: if eventually `p_n ≤ 1 / 2`,
`s_n → 0`, and `(1 - n p_n s_n ^ 2) ^ 3 * n → ∞`, then
`probTvDist (erPlantedMeasure (Fin n) (p n) (s n)) (erNullMeasure (Fin n) (p n) (s n)) → 0`. -/
theorem tendsto_probTvDist_erPlanted_zero_of_sparse {p s : ℕ → unitInterval}
    (hp1 : ∀ᶠ n in atTop, (p n : ℝ) ≤ 1 / 2)
    (hs_zero : Tendsto (fun n ↦ (s n : ℝ)) atTop (𝓝 0))
    (hq : Tendsto (fun n : ℕ ↦
      (1 - (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 * (n : ℝ)) atTop atTop) :
    Tendsto (fun n ↦
      probTvDist (erPlantedMeasure (Fin n) (p n) (s n)) (erNullMeasure (Fin n) (p n) (s n)))
      atTop (𝓝 0) := by
  obtain ⟨hp'0, hp'1, hq'⟩ := sparse_pos_lift_props hp1 hq
  have htv' := tendsto_probTvDist_erPlanted_zero_of_pos hp'0 hp'1 hs_zero hq'
  refine squeeze_zero (fun n ↦ probTvDist_nonneg _ _) (fun n ↦ ?_) htv'
  by_cases hpos : 0 < (p n : ℝ)
  · rw [sparseLiftP_eq_self hpos]
  · have hp_zero : (p n : ℝ) = 0 := le_antisymm (le_of_not_gt hpos) (p n).2.1
    rw [erPlantedMeasure_eq_erNullMeasure_of_p_eq_zero (Fin n) hp_zero, probTvDist_self]
    exact probTvDist_nonneg _ _

/-- **Unlabeled sparse Erdős–Rényi weak impossibility (`prob:HypTesting`, `thm:er`)**:
`probTvDist (erUnlabeledPlantedMeasure (Fin n) (p n) (s n))
  (erUnlabeledNullMeasure (Fin n) (p n) (s n)) → 0`. -/
theorem tendsto_probTvDist_erUnlabeledPlanted_zero_of_sparse {p s : ℕ → unitInterval}
    (hp1 : ∀ᶠ n in atTop, (p n : ℝ) ≤ 1 / 2)
    (hs_zero : Tendsto (fun n ↦ (s n : ℝ)) atTop (𝓝 0))
    (hq : Tendsto (fun n : ℕ ↦
      (1 - (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 * (n : ℝ)) atTop atTop) :
    Tendsto (fun n ↦
      probTvDist (erUnlabeledPlantedMeasure (Fin n) (p n) (s n))
        (erUnlabeledNullMeasure (Fin n) (p n) (s n)))
      atTop (𝓝 0) := by
  simp_rw [probTvDist_erUnlabeled_eq]
  exact tendsto_probTvDist_erPlanted_zero_of_sparse hp1 hs_zero hq

/-- **Impossibility of weak detection in the sparse Erdős–Rényi regime (labeled)**. -/
theorem not_exists_achievesWeakDetection_er_of_sparse {p s : ℕ → unitInterval}
    (hp1 : ∀ᶠ n in atTop, (p n : ℝ) ≤ 1 / 2)
    (hs_zero : Tendsto (fun n ↦ (s n : ℝ)) atTop (𝓝 0))
    (hq : Tendsto (fun n : ℕ ↦
      (1 - (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 * (n : ℝ)) atTop atTop) :
    ¬ ∃ (T : ∀ n, (OffDiagSym2 (Fin n) → Bool) × (OffDiagSym2 (Fin n) → Bool) → ℝ) (τ : ℕ → ℝ),
        (∀ n, Measurable (T n)) ∧
        AchievesWeakDetection (fun n ↦ erPlantedMeasure (Fin n) (p n) (s n))
          (fun n ↦ erNullMeasure (Fin n) (p n) (s n)) T τ :=
  not_achievesWeakDetection_of_probTvDist_tendsto_zero
    (tendsto_probTvDist_erPlanted_zero_of_sparse hp1 hs_zero hq)

/-- **Impossibility of weak detection in the sparse Erdős–Rényi regime (unlabeled)**. -/
theorem not_exists_achievesWeakDetection_erUnlabeled_of_sparse {p s : ℕ → unitInterval}
    (hp1 : ∀ᶠ n in atTop, (p n : ℝ) ≤ 1 / 2)
    (hs_zero : Tendsto (fun n ↦ (s n : ℝ)) atTop (𝓝 0))
    (hq : Tendsto (fun n : ℕ ↦
      (1 - (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 * (n : ℝ)) atTop atTop) :
    ¬ ∃ (T : ∀ n, UnlabeledGraph (Fin n) Bool × UnlabeledGraph (Fin n) Bool → ℝ) (τ : ℕ → ℝ),
        (∀ n, Measurable (T n)) ∧
        AchievesWeakDetection (fun n ↦ erUnlabeledPlantedMeasure (Fin n) (p n) (s n))
          (fun n ↦ erUnlabeledNullMeasure (Fin n) (p n) (s n)) T τ :=
  not_achievesWeakDetection_of_probTvDist_tendsto_zero
    (tendsto_probTvDist_erUnlabeledPlanted_zero_of_sparse hp1 hs_zero hq)

private lemma eventually_le_half_of_le_rpow_neg {p : ℕ → unitInterval}
    (hp : ∃ α : ℝ, 0 < α ∧ ∀ᶠ n in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-α)) :
    ∀ᶠ n in atTop, (p n : ℝ) ≤ 1 / 2 := by
  obtain ⟨α, hα, hpα⟩ := hp
  have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-α)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpα, hrpow.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
    n hpn hrn
  exact hpn.trans hrn.le

/-- **Theorem 2 sparse strong impossibility (`thm:er`, `eq:2lowerbound_sparse_strong`)**:
if `p_n ≤ n ^ (-α)` eventually for some `α > 0`, `s_n ^ 2 ≤ 1 / 100` eventually, and
`(1 - n p_n s_n ^ 2) ^ 3 * n → ∞`, then `probTvDist (erPlantedMeasure (Fin n) (p n) (s n))
(erNullMeasure (Fin n) (p n) (s n)) = 1 - Ω(1)`. -/
theorem probTvDist_erPlanted_le_one_sub_sparse {p s : ℕ → unitInterval}
    (hp : ∃ α : ℝ, 0 < α ∧ ∀ᶠ n in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-α))
    (hs : ∀ᶠ n in atTop, (s n : ℝ) ^ 2 ≤ (1 / 100 : ℝ))
    (hq : Tendsto (fun n : ℕ ↦
      (1 - (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 * (n : ℝ)) atTop atTop) :
    ∃ c > 0, ∀ᶠ n in atTop,
      probTvDist (erPlantedMeasure (Fin n) (p n) (s n)) (erNullMeasure (Fin n) (p n) (s n)) ≤
        1 - c :=
  probTvDist_erPlanted_le_one_sub_of_sparse (eventually_le_half_of_le_rpow_neg hp) hs hq

/-- **Unlabeled Theorem 2 sparse strong impossibility (`thm:er`, `prob:HypTesting`)**. -/
theorem probTvDist_erUnlabeledPlanted_le_one_sub_sparse {p s : ℕ → unitInterval}
    (hp : ∃ α : ℝ, 0 < α ∧ ∀ᶠ n in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-α))
    (hs : ∀ᶠ n in atTop, (s n : ℝ) ^ 2 ≤ (1 / 100 : ℝ))
    (hq : Tendsto (fun n : ℕ ↦
      (1 - (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 * (n : ℝ)) atTop atTop) :
    ∃ c > 0, ∀ᶠ n in atTop,
      probTvDist (erUnlabeledPlantedMeasure (Fin n) (p n) (s n))
        (erUnlabeledNullMeasure (Fin n) (p n) (s n)) ≤ 1 - c :=
  probTvDist_erUnlabeledPlanted_le_one_sub_of_sparse (eventually_le_half_of_le_rpow_neg hp) hs hq

/-- **Theorem 2 sparse strong-detection impossibility (`thm:er`, labeled)**. -/
theorem not_exists_achievesStrongDetection_er_sparse {p s : ℕ → unitInterval}
    (hp : ∃ α : ℝ, 0 < α ∧ ∀ᶠ n in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-α))
    (hs : ∀ᶠ n in atTop, (s n : ℝ) ^ 2 ≤ (1 / 100 : ℝ))
    (hq : Tendsto (fun n : ℕ ↦
      (1 - (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 * (n : ℝ)) atTop atTop) :
    ¬ ∃ (T : ∀ n, (OffDiagSym2 (Fin n) → Bool) × (OffDiagSym2 (Fin n) → Bool) → ℝ) (τ : ℕ → ℝ),
        (∀ n, Measurable (T n)) ∧
        AchievesStrongDetection (fun n ↦ erPlantedMeasure (Fin n) (p n) (s n))
          (fun n ↦ erNullMeasure (Fin n) (p n) (s n)) T τ :=
  not_exists_achievesStrongDetection_er_of_sparse (eventually_le_half_of_le_rpow_neg hp) hs hq

/-- **Theorem 2 sparse strong-detection impossibility (`thm:er`, unlabeled)**. -/
theorem not_exists_achievesStrongDetection_erUnlabeled_sparse {p s : ℕ → unitInterval}
    (hp : ∃ α : ℝ, 0 < α ∧ ∀ᶠ n in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-α))
    (hs : ∀ᶠ n in atTop, (s n : ℝ) ^ 2 ≤ (1 / 100 : ℝ))
    (hq : Tendsto (fun n : ℕ ↦
      (1 - (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 * (n : ℝ)) atTop atTop) :
    ¬ ∃ (T : ∀ n, UnlabeledGraph (Fin n) Bool × UnlabeledGraph (Fin n) Bool → ℝ) (τ : ℕ → ℝ),
        (∀ n, Measurable (T n)) ∧
        AchievesStrongDetection (fun n ↦ erUnlabeledPlantedMeasure (Fin n) (p n) (s n))
          (fun n ↦ erUnlabeledNullMeasure (Fin n) (p n) (s n)) T τ :=
  not_exists_achievesStrongDetection_erUnlabeled_of_sparse
    (eventually_le_half_of_le_rpow_neg hp) hs hq

/-- **Theorem 2 sparse weak impossibility (`thm:er`, labeled)**:
if `p_n ≤ n ^ (-α)` eventually for some `α > 0`, `s_n → 0`, and `(1 - n p_n s_n ^ 2) ^ 3 * n → ∞`,
then `probTvDist (erPlantedMeasure (Fin n) (p n) (s n)) (erNullMeasure (Fin n) (p n) (s n)) → 0`.
-/
theorem tendsto_probTvDist_erPlanted_zero_sparse {p s : ℕ → unitInterval}
    (hp : ∃ α : ℝ, 0 < α ∧ ∀ᶠ n in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-α))
    (hs_zero : Tendsto (fun n ↦ (s n : ℝ)) atTop (𝓝 0))
    (hq : Tendsto (fun n : ℕ ↦
      (1 - (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 * (n : ℝ)) atTop atTop) :
    Tendsto (fun n ↦
      probTvDist (erPlantedMeasure (Fin n) (p n) (s n)) (erNullMeasure (Fin n) (p n) (s n)))
      atTop (𝓝 0) :=
  tendsto_probTvDist_erPlanted_zero_of_sparse (eventually_le_half_of_le_rpow_neg hp) hs_zero hq

/-- **Theorem 2 sparse weak impossibility (`thm:er`, unlabeled)**. -/
theorem tendsto_probTvDist_erUnlabeledPlanted_zero_sparse {p s : ℕ → unitInterval}
    (hp : ∃ α : ℝ, 0 < α ∧ ∀ᶠ n in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-α))
    (hs_zero : Tendsto (fun n ↦ (s n : ℝ)) atTop (𝓝 0))
    (hq : Tendsto (fun n : ℕ ↦
      (1 - (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 * (n : ℝ)) atTop atTop) :
    Tendsto (fun n ↦
      probTvDist (erUnlabeledPlantedMeasure (Fin n) (p n) (s n))
        (erUnlabeledNullMeasure (Fin n) (p n) (s n)))
      atTop (𝓝 0) :=
  tendsto_probTvDist_erUnlabeledPlanted_zero_of_sparse (eventually_le_half_of_le_rpow_neg hp)
    hs_zero hq

/-- **Theorem 2 sparse weak-detection impossibility (`thm:er`, labeled)**. -/
theorem not_exists_achievesWeakDetection_er_sparse {p s : ℕ → unitInterval}
    (hp : ∃ α : ℝ, 0 < α ∧ ∀ᶠ n in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-α))
    (hs_zero : Tendsto (fun n ↦ (s n : ℝ)) atTop (𝓝 0))
    (hq : Tendsto (fun n : ℕ ↦
      (1 - (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 * (n : ℝ)) atTop atTop) :
    ¬ ∃ (T : ∀ n, (OffDiagSym2 (Fin n) → Bool) × (OffDiagSym2 (Fin n) → Bool) → ℝ) (τ : ℕ → ℝ),
        (∀ n, Measurable (T n)) ∧
        AchievesWeakDetection (fun n ↦ erPlantedMeasure (Fin n) (p n) (s n))
          (fun n ↦ erNullMeasure (Fin n) (p n) (s n)) T τ :=
  not_exists_achievesWeakDetection_er_of_sparse (eventually_le_half_of_le_rpow_neg hp) hs_zero hq

/-- **Theorem 2 sparse weak-detection impossibility (`thm:er`, unlabeled)**. -/
theorem not_exists_achievesWeakDetection_erUnlabeled_sparse {p s : ℕ → unitInterval}
    (hp : ∃ α : ℝ, 0 < α ∧ ∀ᶠ n in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-α))
    (hs_zero : Tendsto (fun n ↦ (s n : ℝ)) atTop (𝓝 0))
    (hq : Tendsto (fun n : ℕ ↦
      (1 - (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 * (n : ℝ)) atTop atTop) :
    ¬ ∃ (T : ∀ n, UnlabeledGraph (Fin n) Bool × UnlabeledGraph (Fin n) Bool → ℝ) (τ : ℕ → ℝ),
        (∀ n, Measurable (T n)) ∧
        AchievesWeakDetection (fun n ↦ erUnlabeledPlantedMeasure (Fin n) (p n) (s n))
          (fun n ↦ erUnlabeledNullMeasure (Fin n) (p n) (s n)) T τ :=
  not_exists_achievesWeakDetection_erUnlabeled_of_sparse (eventually_le_half_of_le_rpow_neg hp)
    hs_zero hq

end SparseImpossibilityMain

end Papers.arxiv_2008_10097
