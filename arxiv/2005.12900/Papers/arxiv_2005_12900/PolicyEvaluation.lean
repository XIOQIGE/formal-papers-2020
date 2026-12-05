module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Yuting Wei, Yuejie Chi, Yuxin Chen,
   "Breaking the Sample Size Barrier in Model-Based Reinforcement Learning with a Generative
   Model", arXiv:2005.12900 (v8), https://arxiv.org/abs/2005.12900. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2005_12900.ResolventBounds

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Model-Based Policy Evaluation Guarantees

Formalization under standard Lean axioms of the higher-order recursive policy-evaluation bounds
and sample complexity guarantee from Li, Wei, Chi, and Chen (`arXiv:2005.12900v8`):

- `vecInfNorm_valueFn_sub_le_instance`: instance-dependent value error bound under the recursive
  Bernstein condition on `iterValue` up to `logCutoff γ`.
- `lemma_dependent_policy_error_of_bound`, `lemma_dependent_policy_error_vecInfNorm`, and
  `lemma_dependent_policy_error`: dependent-policy estimation bounds (Lemma 2).
- `measurable_valueFn_empKernel`: measurability of the empirical policy value function on
  `GenSample S A N`.
- `lemma_fixed_policy_error`: high-probability fixed-policy evaluation guarantees (Lemma 1).
- `thm_very_wise_evaluation`: minimax-optimal sample complexity theorem for model-based policy
  evaluation across the full closed range `0 < ε ≤ 1 / (1 - γ)` (Theorem 3).

## Source correspondence

`vhat-bound.tex`, `analysis-fixed-policy.tex` (Lemma 1), `analysis_planning.tex:54-90` (Lemma 2),
and `main-results.tex:157-175` (Theorem 3) in `arXiv:2005.12900v8`.
-/

public section
noncomputable section

namespace Papers.arxiv_2005_12900

open Finset Matrix MeasureTheory ProbabilityTheory ProbabilityTheory.MarkovDecisionProcess

section RecursiveErrorAnalysis

private lemma sum_half_pow_le_two (k : ℕ) :
    ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring

private lemma geom_sum_le_two {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (k : ℕ) :
    ∑ i ∈ Finset.range k, r ^ i ≤ 2 := by
  calc
    ∑ i ∈ Finset.range k, r ^ i
      ≤ ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ i :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ hr0 hr1 i
    _ = 2 - 2 * (1 / 2 : ℝ) ^ k := sum_half_pow_le_two k
    _ ≤ 2 := by
          have hnn : 0 ≤ 2 * (1 / 2 : ℝ) ^ k := by positivity
          linarith

private lemma vecInfNorm_of_isEmpty {ι : Type*} [IsEmpty ι] (v : ι → ℝ) :
    vecInfNorm v = 0 :=
  Real.iSup_of_isEmpty _

private lemma one_le_log_exp_div_one_sub {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    1 ≤ Real.log (Real.exp 1 / (1 - γ)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have harg : Real.exp 1 ≤ Real.exp 1 / (1 - γ) :=
    le_div_self (Real.exp_pos 1).le h1γ (sub_le_self 1 hγ0)
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 / (1 - γ)) := Real.log_le_log (Real.exp_pos 1) harg

/-- Instance-dependent policy-evaluation error bound (`vhat-bound.tex:56-266`):
if `iterValue kernel r γ π l` satisfies the Bernstein inequality for every `0 ≤ l ≤ logCutoff γ`
with `N ≥ 16 e² β₁ / (1 - γ)`, then `‖Vhat^π - V^π‖_∞` is bounded by
`(γ β₁ / ((1 - γ) N)) ‖V^π‖_∞ + 4 γ √(β₁ / N) ‖(I - γ P_π)⁻¹ √(Var_{P_π}(V^π))‖_∞`. -/
theorem vecInfNorm_valueFn_sub_le_instance {S A : Type*} [Fintype S] [DecidableEq S]
    (kernel kernelHat : S × A → PMF S) {r : S × A → ℝ} (hr : ∀ p, 0 ≤ r p)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (π : S → A) {β₁ : ℝ} (hβ₁ : 0 < β₁)
    {N : ℝ} (hN : 16 * Real.exp 2 * β₁ / (1 - γ) ≤ N)
    (hbern : ∀ l ≤ logCutoff γ, ∀ s : S,
      |((stateMatrix kernelHat π - stateMatrix kernel π) *ᵥ iterValue kernel r γ π l) s| ≤
        Real.sqrt (β₁ / N) * Real.sqrt (varVec (stateMatrix kernel π)
          (iterValue kernel r γ π l) s) +
        β₁ * vecInfNorm (iterValue kernel r γ π l) / N) :
    vecInfNorm (valueFn kernelHat r γ π - valueFn kernel r γ π) ≤
      (γ * β₁ / ((1 - γ) * N)) * vecInfNorm (valueFn kernel r γ π) +
      4 * γ * Real.sqrt (β₁ / N) * vecInfNorm (neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ
        fun s ↦ Real.sqrt (varVec (stateMatrix kernel π) (valueFn kernel r γ π) s)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hN_pos : 0 < N := lt_of_lt_of_le (by positivity) hN
  rcases isEmpty_or_nonempty S with hEmpty | hNe
  · rw [vecInfNorm_of_isEmpty, vecInfNorm_of_isEmpty, vecInfNorm_of_isEmpty]
    simp only [mul_zero, add_zero]
    positivity
  let Pπ := stateMatrix kernel π
  let Phatπ := stateMatrix kernelHat π
  have hPπ := isStochasticMatrix_stateMatrix kernel π
  have hPhatπ := isStochasticMatrix_stateMatrix kernelHat π
  have hst := hPπ.isSubstochastic
  have hstHat := hPhatπ.isSubstochastic
  let m : ℕ := logCutoff γ
  have hm1 : 1 ≤ m := logCutoff_pos hγ0.le hγ1
  let V : ℕ → S → ℝ := fun l ↦ iterValue kernel r γ π l
  let Vhat : ℕ → S → ℝ := fun l ↦ neumannSeriesMatrix Phatπ γ *ᵥ iterReward kernel r γ π l
  have hV_nonneg : ∀ l : ℕ, ∀ s : S, 0 ≤ V l s := fun l s ↦
    iterValue_nonneg kernel hr hγ0.le π l s
  have hVhat_nonneg : ∀ l : ℕ, ∀ s : S, 0 ≤ Vhat l s := fun l s ↦
    neumannSeriesMatrix_mulVec_nonneg hstHat hγ0.le (iterReward_nonneg kernel hr γ π l) s
  have hpert : ∀ l : ℕ, Vhat l - V l =
      γ • (neumannSeriesMatrix Phatπ γ *ᵥ ((Phatπ - Pπ) *ᵥ V l)) := by
    intro l
    have hsub : neumannSeriesMatrix Phatπ γ - neumannSeriesMatrix Pπ γ =
        γ • (neumannSeriesMatrix Phatπ γ * (Phatπ - Pπ) * neumannSeriesMatrix Pπ γ) :=
      neumannSeriesMatrix_sub_neumannSeriesMatrix hstHat hst hγ0.le hγ1
    have hVl_eq : V l = neumannSeriesMatrix Pπ γ *ᵥ iterReward kernel r γ π l := rfl
    calc
      Vhat l - V l
        = (neumannSeriesMatrix Phatπ γ - neumannSeriesMatrix Pπ γ) *ᵥ
            iterReward kernel r γ π l := by
            simp only [Vhat, hVl_eq, sub_mulVec]
      _ = (γ • (neumannSeriesMatrix Phatπ γ * (Phatπ - Pπ) * neumannSeriesMatrix Pπ γ)) *ᵥ
            iterReward kernel r γ π l := by rw [hsub]
      _ = γ • (neumannSeriesMatrix Phatπ γ *ᵥ ((Phatπ - Pπ) *ᵥ V l)) := by
            simp only [smul_mulVec, Matrix.mul_assoc, ← mulVec_mulVec, hVl_eq]
  have hstep_raw : ∀ l ≤ m,
      vecInfNorm (Vhat l - V l) ≤
        γ * Real.sqrt (β₁ / N) * vecInfNorm (Vhat (l + 1)) +
        (γ * β₁ / ((1 - γ) * N)) * vecInfNorm (V l) := by
    intro l hl
    refine vecInfNorm_le fun s ↦ ?_
    rw [hpert l, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hγ0.le]
    have habs_res :
        |(neumannSeriesMatrix Phatπ γ *ᵥ ((Phatπ - Pπ) *ᵥ V l)) s| ≤
          (neumannSeriesMatrix Phatπ γ *ᵥ fun s' ↦ |((Phatπ - Pπ) *ᵥ V l) s'|) s := by
      calc
        |(neumannSeriesMatrix Phatπ γ *ᵥ ((Phatπ - Pπ) *ᵥ V l)) s|
          = |∑ s' : S, neumannSeriesMatrix Phatπ γ s s' * ((Phatπ - Pπ) *ᵥ V l) s'| := rfl
        _ ≤ ∑ s' : S, |neumannSeriesMatrix Phatπ γ s s' * ((Phatπ - Pπ) *ᵥ V l) s'| :=
              abs_sum_le_sum_abs _ _
        _ = ∑ s' : S, neumannSeriesMatrix Phatπ γ s s' * |((Phatπ - Pπ) *ᵥ V l) s'| := by
              refine Finset.sum_congr rfl fun s' _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (neumannSeriesMatrix_nonneg hstHat hγ0.le s s')]
    have hmono :
        (neumannSeriesMatrix Phatπ γ *ᵥ fun s' ↦ |((Phatπ - Pπ) *ᵥ V l) s'|) s ≤
          (neumannSeriesMatrix Phatπ γ *ᵥ fun s' ↦
            Real.sqrt (β₁ / N) * iterReward kernel r γ π (l + 1) s' +
            β₁ * vecInfNorm (V l) / N) s := by
      refine neumannSeriesMatrix_mulVec_mono hstHat hγ0.le (fun s' ↦ ?_) s
      rw [iterReward_succ]
      exact hbern l hl s'
    have hlin :
        (neumannSeriesMatrix Phatπ γ *ᵥ fun s' ↦
            Real.sqrt (β₁ / N) * iterReward kernel r γ π (l + 1) s' +
            β₁ * vecInfNorm (V l) / N) s =
          Real.sqrt (β₁ / N) * Vhat (l + 1) s +
            (β₁ * vecInfNorm (V l) / N) * (1 - γ)⁻¹ := by
      simp only [mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Vhat]
      have h1 : (∑ s' : S, neumannSeriesMatrix Phatπ γ s s' *
            (Real.sqrt (β₁ / N) * iterReward kernel r γ π (l + 1) s')) =
          Real.sqrt (β₁ / N) *
            ∑ s' : S, neumannSeriesMatrix Phatπ γ s s' * iterReward kernel r γ π (l + 1) s' := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ ↦ by ring
      have h2 : (∑ s' : S, neumannSeriesMatrix Phatπ γ s s' * (β₁ * vecInfNorm (V l) / N)) =
          (β₁ * vecInfNorm (V l) / N) * (1 - γ)⁻¹ := by
        rw [← Finset.sum_mul, rowSum_neumannSeriesMatrix_eq hPhatπ hγ0.le hγ1 s, mul_comm]
      rw [h1, h2]
    have hVhat_le : Vhat (l + 1) s ≤ vecInfNorm (Vhat (l + 1)) :=
      (le_abs_self _).trans (abs_apply_le_vecInfNorm (Vhat (l + 1)) s)
    calc
      γ * |(neumannSeriesMatrix Phatπ γ *ᵥ ((Phatπ - Pπ) *ᵥ V l)) s|
        ≤ γ * (neumannSeriesMatrix Phatπ γ *ᵥ fun s' ↦ |((Phatπ - Pπ) *ᵥ V l) s'|) s :=
            mul_le_mul_of_nonneg_left habs_res hγ0.le
      _ ≤ γ * (neumannSeriesMatrix Phatπ γ *ᵥ fun s' ↦
            Real.sqrt (β₁ / N) * iterReward kernel r γ π (l + 1) s' +
            β₁ * vecInfNorm (V l) / N) s := mul_le_mul_of_nonneg_left hmono hγ0.le
      _ = γ * (Real.sqrt (β₁ / N) * Vhat (l + 1) s +
            (β₁ * vecInfNorm (V l) / N) * (1 - γ)⁻¹) := by rw [hlin]
      _ ≤ γ * (Real.sqrt (β₁ / N) * vecInfNorm (Vhat (l + 1)) +
            (β₁ * vecInfNorm (V l) / N) * (1 - γ)⁻¹) := by
            gcongr
      _ = γ * Real.sqrt (β₁ / N) * vecInfNorm (Vhat (l + 1)) +
            (γ * β₁ / ((1 - γ) * N)) * vecInfNorm (V l) := by
            field_simp [h1γ.ne', hN_pos.ne']
  let b₁ : ℝ := γ * Real.sqrt (β₁ / N)
  let b₂ : ℝ := 4 * Real.sqrt (β₁ / ((1 - γ) * N)) + γ * β₁ / ((1 - γ) * N)
  let b₃ : ℝ := 4 / (γ * Real.sqrt (1 - γ))
  have hb₁_nn : 0 ≤ b₁ := by positivity
  have hb₃_nn : 0 ≤ b₃ := by positivity
  have hstep : ∀ l ≤ m,
      vecInfNorm (Vhat l - V l) ≤
        b₁ * vecInfNorm (Vhat (l + 1) - V (l + 1)) +
        b₁ * vecInfNorm (V (l + 1)) +
        (γ * β₁ / ((1 - γ) * N)) * vecInfNorm (V l) := by
    intro l hl
    have hraw := hstep_raw l hl
    have htri : vecInfNorm (Vhat (l + 1)) ≤
        vecInfNorm (Vhat (l + 1) - V (l + 1)) + vecInfNorm (V (l + 1)) := by
      have heq : Vhat (l + 1) = (Vhat (l + 1) - V (l + 1)) + V (l + 1) := by ext s; simp
      conv_lhs => rw [heq]
      exact vecInfNorm_add_le _ _
    have hmul : b₁ * vecInfNorm (Vhat (l + 1)) ≤
        b₁ * (vecInfNorm (Vhat (l + 1) - V (l + 1)) + vecInfNorm (V (l + 1))) :=
      mul_le_mul_of_nonneg_left htri hb₁_nn
    linarith
  have hV_step : ∀ l : ℕ, vecInfNorm (V (l + 1)) ≤ b₃ * vecInfNorm (V l) := by
    intro l
    have heq : V (l + 1) = neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ
        fun s ↦ Real.sqrt (varVec (stateMatrix kernel π) (V l) s) := rfl
    rw [heq]
    exact lemma_varP_V_bound kernel π (iterReward_nonneg kernel hr γ π l) hγ0 hγ1 rfl
  have hV_pow : ∀ d : ℕ, vecInfNorm (V (1 + d)) ≤ b₃ ^ d * vecInfNorm (V 1) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
        calc
          vecInfNorm (V (1 + (d + 1)))
            = vecInfNorm (V ((1 + d) + 1)) := by ring_nf
          _ ≤ b₃ * vecInfNorm (V (1 + d)) := hV_step (1 + d)
          _ ≤ b₃ * (b₃ ^ d * vecInfNorm (V 1)) := mul_le_mul_of_nonneg_left ih hb₃_nn
          _ = b₃ ^ (d + 1) * vecInfNorm (V 1) := by rw [pow_succ']; ring
  have hb₁b₃ : b₁ * b₃ = 4 * Real.sqrt (β₁ / ((1 - γ) * N)) := by
    simp only [b₁, b₃]
    have hsq : Real.sqrt (β₁ / N) / Real.sqrt (1 - γ) = Real.sqrt (β₁ / ((1 - γ) * N)) := by
      rw [← Real.sqrt_div (by positivity), div_div]
      ring_nf
    calc
      γ * Real.sqrt (β₁ / N) * (4 / (γ * Real.sqrt (1 - γ)))
        = 4 * (Real.sqrt (β₁ / N) / Real.sqrt (1 - γ)) := by field_simp [hγ0.ne']
      _ = 4 * Real.sqrt (β₁ / ((1 - γ) * N)) := by rw [hsq]
  have hstep_succ : ∀ d : ℕ, 1 + d < m →
      vecInfNorm (Vhat (1 + d) - V (1 + d)) ≤
        b₁ * vecInfNorm (Vhat (1 + (d + 1)) - V (1 + (d + 1))) +
        b₂ * b₃ ^ d * vecInfNorm (V 1) := by
    intro d hd
    have hs := hstep (1 + d) hd.le
    have hidx : 1 + d + 1 = 1 + (d + 1) := by ring
    rw [hidx] at hs
    have h1 : b₁ * vecInfNorm (V (1 + (d + 1))) ≤ b₁ * (b₃ * vecInfNorm (V (1 + d))) := by
      rw [← hidx]
      exact mul_le_mul_of_nonneg_left (hV_step (1 + d)) hb₁_nn
    have h2 : b₁ * (b₃ * vecInfNorm (V (1 + d))) +
          (γ * β₁ / ((1 - γ) * N)) * vecInfNorm (V (1 + d)) =
        b₂ * vecInfNorm (V (1 + d)) := by
      have hsum : b₁ * b₃ + γ * β₁ / ((1 - γ) * N) = b₂ := by
        rw [hb₁b₃]
      calc
        b₁ * (b₃ * vecInfNorm (V (1 + d))) +
            (γ * β₁ / ((1 - γ) * N)) * vecInfNorm (V (1 + d))
          = (b₁ * b₃ + γ * β₁ / ((1 - γ) * N)) * vecInfNorm (V (1 + d)) := by ring
        _ = b₂ * vecInfNorm (V (1 + d)) := by rw [hsum]
    have h3 : b₂ * vecInfNorm (V (1 + d)) ≤ b₂ * (b₃ ^ d * vecInfNorm (V 1)) :=
      mul_le_mul_of_nonneg_left (hV_pow d) (by positivity)
    linarith
  have htele : ∀ d : ℕ, 1 + d ≤ m →
      vecInfNorm (Vhat 1 - V 1) ≤
        b₁ ^ d * vecInfNorm (Vhat (1 + d) - V (1 + d)) +
        b₂ * (∑ l ∈ Finset.range d, (b₁ * b₃) ^ l) * vecInfNorm (V 1) := by
    intro d
    induction d with
    | zero =>
        intro _
        simp
    | succ d ih =>
        intro hd
        have hd_lt : 1 + d < m := by omega
        have hih := ih hd_lt.le
        have hs := hstep_succ d hd_lt
        have hmul := mul_le_mul_of_nonneg_left hs (pow_nonneg hb₁_nn d)
        have hpow_mul : b₁ ^ d * (b₂ * b₃ ^ d * vecInfNorm (V 1)) =
            b₂ * (b₁ * b₃) ^ d * vecInfNorm (V 1) := by
          rw [mul_pow]
          ring
        rw [mul_add, ← mul_assoc, ← pow_succ, hpow_mul] at hmul
        rw [Finset.sum_range_succ]
        linarith
  have htele_m :
      vecInfNorm (Vhat 1 - V 1) ≤
        b₁ ^ (m - 1) * vecInfNorm (Vhat m - V m) +
        b₂ * (∑ l ∈ Finset.range (m - 1), (b₁ * b₃) ^ l) * vecInfNorm (V 1) := by
    have hm_eq : 1 + (m - 1) = m := by omega
    have h := htele (m - 1) hm_eq.le
    rwa [hm_eq] at h
  have hzero := hstep 0 (Nat.zero_le m)
  rw [zero_add] at hzero
  have hChopin :
      vecInfNorm (Vhat 0 - V 0) ≤
        b₁ ^ m * vecInfNorm (Vhat m - V m) +
        (b₁ * b₂ * ∑ l ∈ Finset.range (m - 1), (b₁ * b₃) ^ l + b₁) * vecInfNorm (V 1) +
        (γ * β₁ / ((1 - γ) * N)) * vecInfNorm (V 0) := by
    have hmul := mul_le_mul_of_nonneg_left htele_m hb₁_nn
    rw [mul_add, ← mul_assoc, ← pow_succ'] at hmul
    have hpow_m : m - 1 + 1 = m := Nat.sub_add_cancel hm1
    rw [hpow_m] at hmul
    linarith
  have hexp2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have hexp_sq : Real.exp 2 = Real.exp 1 ^ 2 := by
    have h := Real.exp_nat_mul 1 2
    rw [Nat.cast_ofNat, mul_one] at h
    exact h
  have hβN_le : β₁ / ((1 - γ) * N) ≤ 1 / (16 * Real.exp 2) := by
    rw [div_le_div_iff₀ (mul_pos h1γ hN_pos) (by positivity)]
    have hmul : 16 * Real.exp 2 * β₁ ≤ N * (1 - γ) := by
      have h := (div_le_iff₀ h1γ).mp hN
      linarith
    linarith
  have hβN_64 : β₁ / ((1 - γ) * N) ≤ 1 / 64 := by
    have hexp2_gt : (4 : ℝ) < Real.exp 2 := by
      rw [hexp_sq]
      nlinarith
    refine hβN_le.trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hb₁b₃_exp : b₁ * b₃ ≤ 1 / Real.exp 1 := by
    rw [hb₁b₃]
    have hle16 : 16 * (β₁ / ((1 - γ) * N)) ≤ (1 / Real.exp 1) ^ 2 := by
      calc
        16 * (β₁ / ((1 - γ) * N))
          ≤ 16 * (1 / (16 * Real.exp 2)) := mul_le_mul_of_nonneg_left hβN_le (by norm_num)
        _ = (1 / Real.exp 1) ^ 2 := by
              rw [hexp_sq]
              field_simp [(Real.exp_pos 1).ne']
    have hsqrt_le : Real.sqrt (16 * (β₁ / ((1 - γ) * N))) ≤ 1 / Real.exp 1 := by
      calc
        Real.sqrt (16 * (β₁ / ((1 - γ) * N)))
          ≤ Real.sqrt ((1 / Real.exp 1) ^ 2) := Real.sqrt_le_sqrt hle16
        _ = 1 / Real.exp 1 := Real.sqrt_sq (by positivity)
    have heq4 : 4 * Real.sqrt (β₁ / ((1 - γ) * N)) =
        Real.sqrt (16 * (β₁ / ((1 - γ) * N))) := by
      have h16 : (16 : ℝ) = 4 ^ 2 := by norm_num
      rw [h16, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    rw [heq4]
    exact hsqrt_le
  have hb₁b₃_half : b₁ * b₃ ≤ 1 / 2 := by
    refine hb₁b₃_exp.trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hexp2.le
  have hb₂_le_one : b₂ ≤ 1 := by
    have hsqrt_le : Real.sqrt (β₁ / ((1 - γ) * N)) ≤ 1 / 8 := by
      calc
        Real.sqrt (β₁ / ((1 - γ) * N))
          ≤ Real.sqrt ((1 / 8 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = 1 / 8 := Real.sqrt_sq (by norm_num)
    have hγ_term : γ * (β₁ / ((1 - γ) * N)) ≤ 1 * (1 / 64) :=
      mul_le_mul hγ1.le hβN_64 (by positivity) (by norm_num)
    have hb₂_eq : b₂ = 4 * Real.sqrt (β₁ / ((1 - γ) * N)) + γ * (β₁ / ((1 - γ) * N)) := by
      simp only [b₂]
      ring
    linarith
  have hα₂ : b₁ * b₂ * ∑ l ∈ Finset.range (m - 1), (b₁ * b₃) ^ l + b₁ ≤ 3 * b₁ := by
    have hgeom : ∑ l ∈ Finset.range (m - 1), (b₁ * b₃) ^ l ≤ 2 :=
      geom_sum_le_two (mul_nonneg hb₁_nn hb₃_nn) hb₁b₃_half (m - 1)
    have hgeom_nn : 0 ≤ ∑ l ∈ Finset.range (m - 1), (b₁ * b₃) ^ l :=
      Finset.sum_nonneg fun l _ ↦ pow_nonneg (mul_nonneg hb₁_nn hb₃_nn) l
    have hb₂_nn : 0 ≤ b₂ := by positivity
    have hprod : b₁ * b₂ * ∑ l ∈ Finset.range (m - 1), (b₁ * b₃) ^ l ≤ b₁ * 1 * 2 := by
      gcongr
    linarith
  have hVm_diff :
      vecInfNorm (Vhat m - V m) ≤
        (γ / (1 - γ)) * (Real.sqrt (β₁ / N) + β₁ / N) * vecInfNorm (V m) := by
    refine vecInfNorm_le fun s ↦ ?_
    rw [hpert m, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hγ0.le]
    have hbound : ∀ s' : S, |((Phatπ - Pπ) *ᵥ V m) s'| ≤
        (Real.sqrt (β₁ / N) + β₁ / N) * vecInfNorm (V m) := by
      intro s'
      have hb := hbern m le_rfl s'
      have hsq : Real.sqrt (varVec Pπ (V m) s') ≤ vecInfNorm (V m) :=
        sqrt_varVec_le_vecInfNorm kernel π (V m) s'
      have h1 : Real.sqrt (β₁ / N) * Real.sqrt (varVec Pπ (V m) s') ≤
          Real.sqrt (β₁ / N) * vecInfNorm (V m) :=
        mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      have h2 : β₁ * vecInfNorm (V m) / N = (β₁ / N) * vecInfNorm (V m) := by ring
      have hb' : |((Phatπ - Pπ) *ᵥ V m) s'| ≤
          Real.sqrt (β₁ / N) * Real.sqrt (varVec Pπ (V m) s') +
          (β₁ / N) * vecInfNorm (V m) := by
        linarith
      calc
        |((Phatπ - Pπ) *ᵥ V m) s'|
          ≤ Real.sqrt (β₁ / N) * Real.sqrt (varVec Pπ (V m) s') +
              (β₁ / N) * vecInfNorm (V m) := hb'
        _ ≤ Real.sqrt (β₁ / N) * vecInfNorm (V m) + (β₁ / N) * vecInfNorm (V m) := by linarith
        _ = (Real.sqrt (β₁ / N) + β₁ / N) * vecInfNorm (V m) := by ring
    have hres := abs_neumannSeriesMatrix_mulVec_le hstHat hγ0.le hγ1
      (mul_nonneg (by positivity) (vecInfNorm_nonneg (V m))) hbound s
    calc
      γ * |(neumannSeriesMatrix Phatπ γ *ᵥ ((Phatπ - Pπ) *ᵥ V m)) s|
        ≤ γ * ((Real.sqrt (β₁ / N) + β₁ / N) * vecInfNorm (V m) / (1 - γ)) :=
            mul_le_mul_of_nonneg_left hres hγ0.le
      _ = (γ / (1 - γ)) * (Real.sqrt (β₁ / N) + β₁ / N) * vecInfNorm (V m) := by ring
  have hexp_tail : (1 / Real.exp 1) ^ (m - 1) ≤ Real.exp 1 * (1 - γ) := by
    have hm_lt : Real.log (Real.exp 1 / (1 - γ)) < (m : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hlog_eq : Real.log (Real.exp 1 / (1 - γ)) = 1 - Real.log (1 - γ) := by
      rw [Real.log_div (Real.exp_pos 1).ne' h1γ.ne', Real.log_exp]
    rw [hlog_eq] at hm_lt
    have hneg_lt : -Real.log (1 - γ) < (m : ℝ) := by linarith
    have hexp_lt : (1 - γ)⁻¹ < Real.exp 1 ^ m := by
      have h1 := Real.exp_lt_exp.mpr hneg_lt
      rw [Real.exp_neg, Real.exp_log h1γ] at h1
      have h2 : Real.exp (m : ℝ) = Real.exp 1 ^ m := by
        have h := Real.exp_nat_mul 1 m
        rw [mul_one] at h
        exact h
      rwa [h2] at h1
    have hpow_pos : 0 < Real.exp 1 ^ m := pow_pos (Real.exp_pos 1) m
    have hinv_lt : (Real.exp 1 ^ m)⁻¹ < 1 - γ := by
      rw [← inv_inv (1 - γ)]
      exact inv_strictAnti₀ (inv_pos.mpr h1γ) hexp_lt
    have hmul_lt : Real.exp 1 * (Real.exp 1 ^ m)⁻¹ < Real.exp 1 * (1 - γ) :=
      mul_lt_mul_of_pos_left hinv_lt (Real.exp_pos 1)
    have hpow_eq : (1 / Real.exp 1) ^ (m - 1) = Real.exp 1 * (Real.exp 1 ^ m)⁻¹ := by
      have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm1).symm
      conv_rhs => rw [hm_eq, pow_succ]
      rw [one_div, inv_pow]
      field_simp [(Real.exp_pos 1).ne']
    exact hpow_eq.trans_lt hmul_lt |>.le
  have hα₁ : b₁ ^ m * vecInfNorm (Vhat m - V m) ≤ b₁ * vecInfNorm (V 1) := by
    have hVm_le : vecInfNorm (V m) ≤ b₃ ^ (m - 1) * vecInfNorm (V 1) := by
      have hm_eq : 1 + (m - 1) = m := by omega
      have h := hV_pow (m - 1)
      rwa [hm_eq] at h
    have hstep1 :
        b₁ ^ m * vecInfNorm (Vhat m - V m) ≤
          b₁ ^ m * ((γ / (1 - γ)) * (Real.sqrt (β₁ / N) + β₁ / N) *
            (b₃ ^ (m - 1) * vecInfNorm (V 1))) := by
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hb₁_nn m)
      refine hVm_diff.trans ?_
      exact mul_le_mul_of_nonneg_left hVm_le (by positivity)
    have hprod_eq :
        b₁ ^ m * ((γ / (1 - γ)) * (Real.sqrt (β₁ / N) + β₁ / N) *
            (b₃ ^ (m - 1) * vecInfNorm (V 1))) =
          (b₁ * b₃) ^ (m - 1) *
            ((γ ^ 2 * (β₁ / N)) / (1 - γ) * (Real.sqrt (β₁ / N) + 1)) * vecInfNorm (V 1) := by
      have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm1).symm
      have hfactor : Real.sqrt (β₁ / N) + β₁ / N =
          Real.sqrt (β₁ / N) * (1 + Real.sqrt (β₁ / N)) := by
        calc
          Real.sqrt (β₁ / N) + β₁ / N
            = Real.sqrt (β₁ / N) + Real.sqrt (β₁ / N) * Real.sqrt (β₁ / N) := by
                rw [Real.mul_self_sqrt (by positivity)]
          _ = Real.sqrt (β₁ / N) * (1 + Real.sqrt (β₁ / N)) := by ring
      have hmul_sq : γ ^ 2 * (β₁ / N) =
          (γ * Real.sqrt (β₁ / N)) * (γ * Real.sqrt (β₁ / N)) := by
        calc
          γ ^ 2 * (β₁ / N)
            = γ ^ 2 * (Real.sqrt (β₁ / N) * Real.sqrt (β₁ / N)) := by
                rw [Real.mul_self_sqrt (by positivity)]
          _ = (γ * Real.sqrt (β₁ / N)) * (γ * Real.sqrt (β₁ / N)) := by ring
      have hbm : b₁ ^ m = b₁ ^ (m - 1) * b₁ := by
        conv_lhs => rw [hm_eq, pow_succ]
      rw [hbm, hfactor, hmul_sq, mul_pow]
      simp only [b₁]
      ring
    have hpow_le : (b₁ * b₃) ^ (m - 1) ≤ Real.exp 1 * (1 - γ) :=
      (pow_le_pow_left₀ (mul_nonneg hb₁_nn hb₃_nn) hb₁b₃_exp (m - 1)).trans hexp_tail
    have hβN_plain : β₁ / N ≤ 1 / (16 * Real.exp 2) := by
      have h1 : β₁ / N ≤ β₁ / ((1 - γ) * N) := by
        refine div_le_div_of_nonneg_left hβ₁.le (mul_pos h1γ hN_pos) ?_
        nlinarith [sub_le_self 1 hγ0.le]
      exact h1.trans hβN_le
    have hsqrt_plain : Real.sqrt (β₁ / N) ≤ 1 / (4 * Real.exp 1) := by
      have hsq : 1 / (16 * Real.exp 2) = (1 / (4 * Real.exp 1)) ^ 2 := by
        rw [hexp_sq]
        field_simp [(Real.exp_pos 1).ne']
        ring
      calc
        Real.sqrt (β₁ / N) ≤ Real.sqrt ((1 / (4 * Real.exp 1)) ^ 2) :=
            Real.sqrt_le_sqrt (hβN_plain.trans_eq hsq)
        _ = 1 / (4 * Real.exp 1) := Real.sqrt_sq (by positivity)
    have hsmall : Real.exp 1 * (Real.sqrt (β₁ / N) + 1) * γ * Real.sqrt (β₁ / N) ≤ 1 := by
      have h1 : Real.sqrt (β₁ / N) + 1 ≤ 1 / 8 + 1 := by
        have h : 1 / (4 * Real.exp 1) ≤ 1 / 8 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        linarith
      have h2 : γ * Real.sqrt (β₁ / N) ≤ 1 * (1 / (4 * Real.exp 1)) :=
        mul_le_mul hγ1.le hsqrt_plain (Real.sqrt_nonneg _) (by norm_num)
      calc
        Real.exp 1 * (Real.sqrt (β₁ / N) + 1) * γ * Real.sqrt (β₁ / N)
          = Real.exp 1 * (Real.sqrt (β₁ / N) + 1) * (γ * Real.sqrt (β₁ / N)) := by ring
        _ ≤ Real.exp 1 * (1 / 8 + 1) * (1 * (1 / (4 * Real.exp 1))) := by
              gcongr
        _ = 9 / 32 := by
              field_simp [(Real.exp_pos 1).ne']
              norm_num
        _ ≤ 1 := by norm_num
    have hcoeff :
        (b₁ * b₃) ^ (m - 1) * ((γ ^ 2 * (β₁ / N)) / (1 - γ) * (Real.sqrt (β₁ / N) + 1)) ≤ b₁ := by
      have hmul_sq : γ ^ 2 * (β₁ / N) =
          (γ * Real.sqrt (β₁ / N)) * (γ * Real.sqrt (β₁ / N)) := by
        calc
          γ ^ 2 * (β₁ / N)
            = γ ^ 2 * (Real.sqrt (β₁ / N) * Real.sqrt (β₁ / N)) := by
                rw [Real.mul_self_sqrt (by positivity)]
          _ = (γ * Real.sqrt (β₁ / N)) * (γ * Real.sqrt (β₁ / N)) := by ring
      calc
        (b₁ * b₃) ^ (m - 1) * ((γ ^ 2 * (β₁ / N)) / (1 - γ) * (Real.sqrt (β₁ / N) + 1))
          ≤ (Real.exp 1 * (1 - γ)) *
              ((γ ^ 2 * (β₁ / N)) / (1 - γ) * (Real.sqrt (β₁ / N) + 1)) := by
                gcongr
        _ = (Real.exp 1 * (Real.sqrt (β₁ / N) + 1) * γ * Real.sqrt (β₁ / N)) * b₁ := by
              rw [hmul_sq]
              simp only [b₁]
              field_simp [h1γ.ne']
        _ ≤ 1 * b₁ := mul_le_mul_of_nonneg_right hsmall hb₁_nn
        _ = b₁ := one_mul _
    calc
      b₁ ^ m * vecInfNorm (Vhat m - V m)
        ≤ (b₁ * b₃) ^ (m - 1) *
            ((γ ^ 2 * (β₁ / N)) / (1 - γ) * (Real.sqrt (β₁ / N) + 1)) * vecInfNorm (V 1) :=
            hstep1.trans_eq hprod_eq
      _ ≤ b₁ * vecInfNorm (V 1) :=
            mul_le_mul_of_nonneg_right hcoeff (vecInfNorm_nonneg (V 1))
  have hV0_eq : V 0 = valueFn kernel r γ π := iterValue_zero kernel r γ π
  have hVhat0_eq : Vhat 0 = valueFn kernelHat r γ π := rfl
  have hV1_eq : V 1 = neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ
      fun s ↦ Real.sqrt (varVec (stateMatrix kernel π) (valueFn kernel r γ π) s) := rfl
  have hV1_nn : 0 ≤ vecInfNorm (V 1) := vecInfNorm_nonneg (V 1)
  rw [← hVhat0_eq, ← hV0_eq]
  calc
    vecInfNorm (Vhat 0 - V 0)
      ≤ b₁ ^ m * vecInfNorm (Vhat m - V m) +
          (b₁ * b₂ * ∑ l ∈ Finset.range (m - 1), (b₁ * b₃) ^ l + b₁) * vecInfNorm (V 1) +
          (γ * β₁ / ((1 - γ) * N)) * vecInfNorm (V 0) := hChopin
    _ ≤ b₁ * vecInfNorm (V 1) + (3 * b₁) * vecInfNorm (V 1) +
          (γ * β₁ / ((1 - γ) * N)) * vecInfNorm (V 0) := by
          gcongr
    _ = (γ * β₁ / ((1 - γ) * N)) * vecInfNorm (V 0) + 4 * b₁ * vecInfNorm (V 1) := by ring
    _ = (γ * β₁ / ((1 - γ) * N)) * vecInfNorm (V 0) +
          4 * γ * Real.sqrt (β₁ / N) * vecInfNorm (V 1) := by
          simp only [b₁]
          ring
    _ = (γ * β₁ / ((1 - γ) * N)) * vecInfNorm (V 0) +
          4 * γ * Real.sqrt (β₁ / N) * vecInfNorm (neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ
            fun s ↦ Real.sqrt (varVec (stateMatrix kernel π) (valueFn kernel r γ π) s)) := by
          rw [hV1_eq]

private lemma fixed_policy_inst_le_minimax {S A : Type*} [Fintype S] [DecidableEq S]
    (kernel : S × A → PMF S) {r : S × A → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hr0 : ∀ p, 0 ≤ r p) (hrM : ∀ p, r p ≤ M) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (π : S → A) {β₁ N : ℝ} (hβ₁ : 0 < β₁) (hN : 16 * Real.exp 2 * β₁ / (1 - γ) ≤ N) :
    (γ * β₁ / ((1 - γ) * N)) * vecInfNorm (valueFn kernel r γ π) +
      4 * γ * Real.sqrt (β₁ / N) * vecInfNorm (neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ
        fun s ↦ Real.sqrt (varVec (stateMatrix kernel π) (valueFn kernel r γ π) s)) ≤
      3 * M * Real.sqrt (β₁ / (N * (1 - γ) ^ 3)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hN_pos : 0 < N := lt_of_lt_of_le (by positivity) hN
  rcases isEmpty_or_nonempty S with hEmpty | hNe
  · rw [vecInfNorm_of_isEmpty, vecInfNorm_of_isEmpty]
    simp only [mul_zero, add_zero]
    positivity
  have hV_le : vecInfNorm (valueFn kernel r γ π) ≤ M / (1 - γ) := by
    refine vecInfNorm_le fun s ↦ ?_
    refine abs_valueFn_le kernel r hγ0.le hγ1 hM (fun p ↦ ?_) π s
    rw [abs_of_nonneg (hr0 p)]
    exact hrM p
  have hvar_le :
      vecInfNorm (neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ
          fun s ↦ Real.sqrt (varVec (stateMatrix kernel π) (valueFn kernel r γ π) s)) ≤
        M / (Real.sqrt 2 * γ * ((1 - γ) * Real.sqrt (1 - γ))) :=
    neumannSeriesMatrix_sqrt_varVec_le kernel π (fun s ↦ hr0 (s, π s)) hM
      (fun s ↦ hrM (s, π s)) hγ0 hγ1 rfl
  have hexp2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have hexp_sq : Real.exp 2 = Real.exp 1 ^ 2 := by
    have h := Real.exp_nat_mul 1 2
    rw [Nat.cast_ofNat, mul_one] at h
    exact h
  have hβN_le : β₁ / ((1 - γ) * N) ≤ 1 / 64 := by
    have hexp2_gt : (4 : ℝ) < Real.exp 2 := by
      rw [hexp_sq]
      nlinarith
    rw [div_le_div_iff₀ (mul_pos h1γ hN_pos) (by norm_num)]
    have h := (div_le_iff₀ h1γ).mp hN
    nlinarith
  have hsqrt_le : Real.sqrt (β₁ / ((1 - γ) * N)) ≤ 1 / 8 := by
    calc
      Real.sqrt (β₁ / ((1 - γ) * N))
        ≤ Real.sqrt ((1 / 8 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 1 / 8 := Real.sqrt_sq (by norm_num)
  have hterm1 :
      (γ * β₁ / ((1 - γ) * N)) * vecInfNorm (valueFn kernel r γ π) ≤
        (1 / 8 : ℝ) * M * Real.sqrt (β₁ / (N * (1 - γ) ^ 3)) := by
    have hfac : β₁ / ((1 - γ) ^ 2 * N) =
        Real.sqrt (β₁ / ((1 - γ) * N)) * Real.sqrt (β₁ / (N * (1 - γ) ^ 3)) := by
      rw [← Real.sqrt_mul (by positivity)]
      have heq : (β₁ / ((1 - γ) * N)) * (β₁ / (N * (1 - γ) ^ 3)) =
          (β₁ / ((1 - γ) ^ 2 * N)) ^ 2 := by
        field_simp [h1γ.ne', hN_pos.ne']
      rw [heq, Real.sqrt_sq (by positivity)]
    calc
      (γ * β₁ / ((1 - γ) * N)) * vecInfNorm (valueFn kernel r γ π)
        ≤ (γ * β₁ / ((1 - γ) * N)) * (M / (1 - γ)) := by gcongr
      _ = γ * M * (β₁ / ((1 - γ) ^ 2 * N)) := by
            field_simp [h1γ.ne', hN_pos.ne']
      _ = γ * M * (Real.sqrt (β₁ / ((1 - γ) * N)) * Real.sqrt (β₁ / (N * (1 - γ) ^ 3))) := by
            rw [hfac]
      _ ≤ 1 * M * ((1 / 8 : ℝ) * Real.sqrt (β₁ / (N * (1 - γ) ^ 3))) := by
            gcongr
      _ = (1 / 8 : ℝ) * M * Real.sqrt (β₁ / (N * (1 - γ) ^ 3)) := by ring
  have hterm2 :
      4 * γ * Real.sqrt (β₁ / N) * vecInfNorm (neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ
          fun s ↦ Real.sqrt (varVec (stateMatrix kernel π) (valueFn kernel r γ π) s)) ≤
        (23 / 8 : ℝ) * M * Real.sqrt (β₁ / (N * (1 - γ) ^ 3)) := by
    have hsqrt_rel :
        Real.sqrt (β₁ / N) / ((1 - γ) * Real.sqrt (1 - γ)) =
          Real.sqrt (β₁ / (N * (1 - γ) ^ 3)) := by
      have hcube : (1 - γ) * Real.sqrt (1 - γ) = Real.sqrt ((1 - γ) ^ 3) := by
        have heq : (1 - γ) ^ 3 = (1 - γ) ^ 2 * (1 - γ) := by ring
        rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1γ.le]
      rw [hcube, ← Real.sqrt_div (by positivity), div_div]
    have hsqrt2_le : Real.sqrt 2 ≤ 23 / 16 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h4_div : 4 / Real.sqrt 2 ≤ (23 / 8 : ℝ) := by
      have hsq : 4 / Real.sqrt 2 = 2 * Real.sqrt 2 := by
        have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        rw [div_eq_iff hpos.ne']
        calc
          (4 : ℝ) = 2 * 2 := by norm_num
          _ = 2 * (Real.sqrt 2 * Real.sqrt 2) := by rw [Real.mul_self_sqrt (by norm_num)]
          _ = 2 * Real.sqrt 2 * Real.sqrt 2 := by ring
      linarith
    calc
      4 * γ * Real.sqrt (β₁ / N) * vecInfNorm (neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ
          fun s ↦ Real.sqrt (varVec (stateMatrix kernel π) (valueFn kernel r γ π) s))
        ≤ 4 * γ * Real.sqrt (β₁ / N) *
            (M / (Real.sqrt 2 * γ * ((1 - γ) * Real.sqrt (1 - γ)))) := by
              gcongr
      _ = (4 / Real.sqrt 2) * M * (Real.sqrt (β₁ / N) / ((1 - γ) * Real.sqrt (1 - γ))) := by
            field_simp [hγ0.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
              h1γ.ne', (Real.sqrt_pos.mpr h1γ).ne']
      _ = (4 / Real.sqrt 2) * M * Real.sqrt (β₁ / (N * (1 - γ) ^ 3)) := by rw [hsqrt_rel]
      _ ≤ (23 / 8 : ℝ) * M * Real.sqrt (β₁ / (N * (1 - γ) ^ 3)) := by
            gcongr
  linarith

/-- Dependent-policy evaluation error bound for general bounded nonnegative rewards `0 ≤ r ≤ M`. -/
theorem lemma_dependent_policy_error_of_bound {S A : Type*} [Fintype S] [DecidableEq S]
    (kernel kernelHat : S × A → PMF S) {r : S × A → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hr0 : ∀ p, 0 ≤ r p) (hrM : ∀ p, r p ≤ M) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (π : S → A) {β₁ : ℝ} (hβ₁ : 0 < β₁) {N : ℝ}
    (hN : 16 * Real.exp 2 * β₁ / (1 - γ) ≤ N)
    (hbern : ∀ l ≤ logCutoff γ, ∀ s : S,
      |((stateMatrix kernelHat π - stateMatrix kernel π) *ᵥ iterValue kernel r γ π l) s| ≤
        Real.sqrt (β₁ / N) * Real.sqrt (varVec (stateMatrix kernel π)
          (iterValue kernel r γ π l) s) +
        β₁ * vecInfNorm (iterValue kernel r γ π l) / N) :
    vecInfNorm (valueFn kernelHat r γ π - valueFn kernel r γ π) ≤
      3 * M * Real.sqrt (β₁ / (N * (1 - γ) ^ 3)) :=
  (vecInfNorm_valueFn_sub_le_instance kernel kernelHat hr0 hγ0 hγ1 π hβ₁ hN hbern).trans
    (fixed_policy_inst_le_minimax kernel hM hr0 hrM hγ0 hγ1 π hβ₁ hN)

/-- Dependent-policy error bound (`vhat-bound.tex:279`) in terms of `‖r‖_∞`. -/
theorem lemma_dependent_policy_error_vecInfNorm {S A : Type*} [Fintype S] [DecidableEq S]
    [Finite A] (kernel kernelHat : S × A → PMF S) {r : S × A → ℝ} (hr : ∀ p, 0 ≤ r p)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (π : S → A) {β₁ : ℝ} (hβ₁ : 0 < β₁)
    {N : ℝ} (hN : 16 * Real.exp 2 * β₁ / (1 - γ) ≤ N)
    (hbern : ∀ l ≤ logCutoff γ, ∀ s : S,
      |((stateMatrix kernelHat π - stateMatrix kernel π) *ᵥ iterValue kernel r γ π l) s| ≤
        Real.sqrt (β₁ / N) * Real.sqrt (varVec (stateMatrix kernel π)
          (iterValue kernel r γ π l) s) +
        β₁ * vecInfNorm (iterValue kernel r γ π l) / N) :
    vecInfNorm (valueFn kernelHat r γ π - valueFn kernel r γ π) ≤
      6 * Real.sqrt (β₁ / (N * (1 - γ) ^ 3)) * vecInfNorm r := by
  have _ : Finite S := Finite.of_fintype S
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hbound := lemma_dependent_policy_error_of_bound kernel kernelHat (vecInfNorm_nonneg r) hr
    (fun p ↦ (le_abs_self _).trans (abs_apply_le_vecInfNorm r p)) hγ0 hγ1 π hβ₁ hN hbern
  have hsq : 0 ≤ Real.sqrt (β₁ / (N * (1 - γ) ^ 3)) := Real.sqrt_nonneg _
  calc
    vecInfNorm (valueFn kernelHat r γ π - valueFn kernel r γ π)
      ≤ 3 * vecInfNorm r * Real.sqrt (β₁ / (N * (1 - γ) ^ 3)) := hbound
    _ ≤ 6 * vecInfNorm r * Real.sqrt (β₁ / (N * (1 - γ) ^ 3)) := by
          have hnn : 0 ≤ vecInfNorm r * Real.sqrt (β₁ / (N * (1 - γ) ^ 3)) :=
            mul_nonneg (vecInfNorm_nonneg r) hsq
          linarith
    _ = 6 * Real.sqrt (β₁ / (N * (1 - γ) ^ 3)) * vecInfNorm r := by ring

/-- Lemma `lemma:dependent-policy-error` (`analysis_planning.tex:71-87`) for normalized rewards
`0 ≤ r ≤ 1`: `‖Vhat^π - V^π‖_∞ ≤ (6 / (1 - γ)) √(β₁ / (N (1 - γ)))`. -/
theorem lemma_dependent_policy_error {S A : Type*} [Fintype S] [DecidableEq S]
    (kernel kernelHat : S × A → PMF S) {r : S × A → ℝ} (hr : ∀ p, 0 ≤ r p ∧ r p ≤ 1)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (π : S → A) {β₁ : ℝ} (hβ₁ : 0 < β₁)
    {N : ℝ} (hN : 16 * Real.exp 2 * β₁ / (1 - γ) ≤ N)
    (hbern : ∀ l ≤ logCutoff γ, ∀ s : S,
      |((stateMatrix kernelHat π - stateMatrix kernel π) *ᵥ iterValue kernel r γ π l) s| ≤
        Real.sqrt (β₁ / N) * Real.sqrt (varVec (stateMatrix kernel π)
          (iterValue kernel r γ π l) s) +
        β₁ * vecInfNorm (iterValue kernel r γ π l) / N) :
    vecInfNorm (valueFn kernelHat r γ π - valueFn kernel r γ π) ≤
      6 / (1 - γ) * Real.sqrt (β₁ / (N * (1 - γ))) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hN_pos : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hbound := lemma_dependent_policy_error_of_bound kernel kernelHat zero_le_one
    (fun p ↦ (hr p).1) (fun p ↦ (hr p).2) hγ0 hγ1 π hβ₁ hN hbern
  have heq : Real.sqrt (β₁ / (N * (1 - γ) ^ 3)) =
      (1 / (1 - γ)) * Real.sqrt (β₁ / (N * (1 - γ))) := by
    have hpow : N * (1 - γ) ^ 3 = (1 - γ) ^ 2 * (N * (1 - γ)) := by ring
    have hdiv : β₁ / (N * (1 - γ) ^ 3) = (β₁ / (N * (1 - γ))) / (1 - γ) ^ 2 := by
      rw [hpow, div_div, mul_comm ((1 - γ) ^ 2)]
    rw [hdiv, Real.sqrt_div (by positivity), Real.sqrt_sq h1γ.le]
    ring
  rw [heq] at hbound
  have hsq : 0 ≤ Real.sqrt (β₁ / (N * (1 - γ))) := Real.sqrt_nonneg _
  have hnn : 0 ≤ (1 / (1 - γ)) * Real.sqrt (β₁ / (N * (1 - γ))) :=
    mul_nonneg (by positivity) hsq
  calc
    vecInfNorm (valueFn kernelHat r γ π - valueFn kernel r γ π)
      ≤ 3 * 1 * ((1 / (1 - γ)) * Real.sqrt (β₁ / (N * (1 - γ)))) := hbound
    _ ≤ 6 * ((1 / (1 - γ)) * Real.sqrt (β₁ / (N * (1 - γ)))) := by linarith
    _ = 6 / (1 - γ) * Real.sqrt (β₁ / (N * (1 - γ))) := by ring

end RecursiveErrorAnalysis

section FixedPolicyAndSampleComplexity

/-- Any coordinate evaluation of `valueFn (empKernel hN ω) r γ π` on the finite discrete
sample space `GenSample S A N` is measurable. -/
lemma measurable_valueFn_empKernel {S A : Type*} [Fintype S] [Finite A] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] {N : ℕ} (hN : 0 < N)
    (r : S × A → ℝ) (γ : ℝ) (π : S → A) (s : S) :
    Measurable (fun ω : GenSample S A N ↦ valueFn (empKernel hN ω) r γ π s) := by
  have _ : Finite S := Finite.of_fintype S
  exact measurable_of_finite _

private lemma measureReal_biUnion_le {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (f : ι → Set Ω) :
    μ.real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ.real (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (measureReal_union_le _ _).trans (add_le_add_right ih _)

private lemma measureReal_iUnion_fintype_le {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] (μ : Measure Ω) (f : ι → Set Ω) :
    μ.real (⋃ i : ι, f i) ≤ ∑ i : ι, μ.real (f i) := by
  have heq : (⋃ i : ι, f i) = ⋃ i ∈ (Finset.univ : Finset ι), f i := by simp
  rw [heq]
  exact measureReal_biUnion_le μ Finset.univ f

/-- Automatic sample-size positivity inferred from the logarithmic lower bound in
`lemma_fixed_policy_error` whenever `S` is nonempty and `0 < γ, δ < 1`. -/
lemma nat_pos_of_fixed_policy_sample_bound {S : Type*} [Fintype S] [Nonempty S]
    {γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) {N : ℕ}
    (hN : 32 * Real.exp 2 / (1 - γ) *
      Real.log (4 * (Fintype.card S : ℝ) * Real.log (Real.exp 1 / (1 - γ)) / δ) ≤ (N : ℝ)) :
    0 < N := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hlog_ge := one_le_log_exp_div_one_sub hγ0.le hγ1
  have hcard : (1 : ℝ) ≤ (Fintype.card S : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have h4_le : 4 ≤ 4 * (Fintype.card S : ℝ) * Real.log (Real.exp 1 / (1 - γ)) / δ := by
    have hnum : 4 ≤ 4 * (Fintype.card S : ℝ) * Real.log (Real.exp 1 / (1 - γ)) := by nlinarith
    exact (le_div_iff₀ hδ0).mpr (by nlinarith)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog_pos : 0 < Real.log (4 * (Fintype.card S : ℝ) * Real.log (Real.exp 1 / (1 - γ)) / δ) :=
    hlog4_pos.trans_le (Real.log_le_log (by norm_num) h4_le)
  have hcoeff_pos : 0 < 32 * Real.exp 2 / (1 - γ) := by positivity
  have hN_real : (0 : ℝ) < (N : ℝ) := (mul_pos hcoeff_pos hlog_pos).trans_le hN
  exact Nat.cast_pos.mp hN_real

/-- Lemma `lemma:fixed-policy-error` (`analysis-fixed-policy.tex:15-32`, `vhat-bound.tex:285-311`):
for any fixed policy `π`, `0 < γ < 1`, `0 < δ < 1`, normalized rewards `0 ≤ r ≤ 1`, and
`N ≥ (32 e² / (1 - γ)) log(4 |S| log(e / (1 - γ)) / δ)`, with `genModelMeasure` probability at
least `1 - δ` the chained bound `‖Vhat^π - V^π‖_∞ ≤ B_inst ≤ B_minimax` holds, where
`B_minimax = 6 √(2 log(4 |S| log(e / (1 - γ)) / δ) / (N (1 - γ)³))`. -/
theorem lemma_fixed_policy_error {S A : Type*} [Fintype S] [Fintype A] [Nonempty S]
    [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (kernel : S × A → PMF S) {r : S × A → ℝ} (hr : ∀ p, 0 ≤ r p ∧ r p ≤ 1)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (π : S → A)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {N : ℕ}
    (hN : 32 * Real.exp 2 / (1 - γ) *
      Real.log (4 * (Fintype.card S : ℝ) * Real.log (Real.exp 1 / (1 - γ)) / δ) ≤ (N : ℝ)) :
    1 - δ ≤ (genModelMeasure kernel N).real
      {ω : GenSample S A N |
        let B_inst :=
          4 * γ * Real.sqrt (2 * Real.log (4 * (Fintype.card S : ℝ) *
            Real.log (Real.exp 1 / (1 - γ)) / δ) / (N : ℝ)) *
            vecInfNorm (neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ
              fun s ↦ Real.sqrt (varVec (stateMatrix kernel π) (valueFn kernel r γ π) s)) +
          2 * γ * Real.log (4 * (Fintype.card S : ℝ) *
            Real.log (Real.exp 1 / (1 - γ)) / δ) / ((1 - γ) * (N : ℝ)) *
            vecInfNorm (valueFn kernel r γ π)
        let B_minimax :=
          6 * Real.sqrt (2 * Real.log (4 * (Fintype.card S : ℝ) *
            Real.log (Real.exp 1 / (1 - γ)) / δ) / ((N : ℝ) * (1 - γ) ^ 3))
        vecInfNorm (valueFn (empKernel
          (nat_pos_of_fixed_policy_sample_bound hγ0 hγ1 hδ0 hδ1 hN) ω) r γ π -
          valueFn kernel r γ π) ≤ B_inst ∧
        B_inst ≤ B_minimax} := by
  have hN_pos : 0 < N := nat_pos_of_fixed_policy_sample_bound hγ0 hγ1 hδ0 hδ1 hN
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  let m : ℕ := logCutoff γ
  have hm1 : 1 ≤ m := logCutoff_pos hγ0.le hγ1
  have hm_le_log : (m : ℝ) ≤ Real.log (Real.exp 1 / (1 - γ)) := by
    have hlog_nn : 0 ≤ Real.log (Real.exp 1 / (1 - γ)) := by
      have harg : 1 ≤ Real.exp 1 / (1 - γ) := by
        have h1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
        exact h1.trans (le_div_self (Real.exp_pos 1).le h1γ (sub_le_self 1 hγ0.le))
      exact Real.log_nonneg harg
    exact Nat.floor_le hlog_nn
  let t : ℝ := Real.log (4 * (Fintype.card S : ℝ) * Real.log (Real.exp 1 / (1 - γ)) / δ)
  let β₁ : ℝ := 2 * t
  have hlog_ge := one_le_log_exp_div_one_sub hγ0.le hγ1
  have hcard : (1 : ℝ) ≤ (Fintype.card S : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have h4_le : 4 ≤ 4 * (Fintype.card S : ℝ) * Real.log (Real.exp 1 / (1 - γ)) / δ := by
    have hnum : 4 ≤ 4 * (Fintype.card S : ℝ) * Real.log (Real.exp 1 / (1 - γ)) := by nlinarith
    exact (le_div_iff₀ hδ0).mpr (by nlinarith)
  have ht_pos : 0 < t := (Real.log_pos (by norm_num)).trans_le (Real.log_le_log (by norm_num) h4_le)
  have hβ₁_pos : 0 < β₁ := by positivity
  have hN_beta : 16 * Real.exp 2 * β₁ / (1 - γ) ≤ (N : ℝ) := by
    have heq : 16 * Real.exp 2 * β₁ / (1 - γ) = 32 * Real.exp 2 / (1 - γ) * t := by
      simp only [β₁]
      ring
    rwa [heq]
  let P := genModelMeasure kernel N
  have hprob : IsProbabilityMeasure P := isProbabilityMeasure_genModelMeasure kernel N
  let V : ℕ → S → ℝ := fun l ↦ iterValue kernel r γ π l
  let bad : ℕ → S → Set (GenSample S A N) := fun l s ↦
    {ω : GenSample S A N |
      Real.sqrt (2 * pmfVar (kernel (s, π s)) (V l) * t / (N : ℝ)) +
        vecInfNorm (V l) * t / (N : ℝ) <
        |((stateMatrix (empKernel hN_pos ω) π - stateMatrix kernel π) *ᵥ V l) s|}
  let Bad : Set (GenSample S A N) := ⋃ l ∈ Finset.range (m + 1), ⋃ s : S, bad l s
  have hbad_le : ∀ l : ℕ, ∀ s : S, P.real (bad l s) ≤ 2 * Real.exp (-t) := by
    intro l s
    have hdiff_eq : ∀ ω : GenSample S A N,
        ((stateMatrix (empKernel hN_pos ω) π - stateMatrix kernel π) *ᵥ V l) s =
          ∑ s' : S, (empiricalProb (fun i (_ : Unit) ↦ ω (s, π s) i) () s' -
            (kernel (s, π s) s').toReal) * V l s' := by
      intro ω
      simp only [mulVec, dotProduct, Matrix.sub_apply, stateMatrix_apply, empKernel_toReal]
    have hbern := measureReal_abs_empiricalExpect_sub_gt_le_of_nonneg hN_pos (kernel (s, π s))
      (iIndepFun_genModelMeasure_row kernel N (s, π s))
      (fun i ↦ (measurable_pi_apply i).comp (measurable_pi_apply (s, π s)))
      (fun i ↦ genModelMeasure_eval_law kernel N (s, π s) i)
      (vecInfNorm_nonneg (V l))
      (fun s' ↦ iterValue_nonneg kernel (fun p ↦ (hr p).1) hγ0.le π l s')
      (fun s' ↦ (le_abs_self _).trans (abs_apply_le_vecInfNorm (V l) s'))
      ht_pos.le
    refine (measureReal_mono fun ω hω ↦ ?_).trans hbern
    have hω' :
        Real.sqrt (2 * pmfVar (kernel (s, π s)) (V l) * t / (N : ℝ)) +
          vecInfNorm (V l) * t / (N : ℝ) <
          |((stateMatrix (empKernel hN_pos ω) π - stateMatrix kernel π) *ᵥ V l) s| := hω
    rw [hdiff_eq ω] at hω'
    exact hω'
  have hexp_t : Real.exp (-t) =
      δ / (4 * (Fintype.card S : ℝ) * Real.log (Real.exp 1 / (1 - γ))) := by
    have harg_pos : 0 < 4 * (Fintype.card S : ℝ) * Real.log (Real.exp 1 / (1 - γ)) / δ := by
      linarith
    rw [Real.exp_neg, Real.exp_log harg_pos, inv_div]
  have hBad_le : P.real Bad ≤ δ := by
    calc
      P.real Bad
        ≤ ∑ l ∈ Finset.range (m + 1), P.real (⋃ s : S, bad l s) :=
            measureReal_biUnion_le P (Finset.range (m + 1)) (fun l ↦ ⋃ s : S, bad l s)
      _ ≤ ∑ l ∈ Finset.range (m + 1), ∑ s : S, P.real (bad l s) :=
            Finset.sum_le_sum fun l _ ↦ measureReal_iUnion_fintype_le P (bad l)
      _ ≤ ∑ _l ∈ Finset.range (m + 1), ∑ _s : S, 2 * Real.exp (-t) :=
            Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun s _ ↦ hbad_le l s
      _ = ((m : ℝ) + 1) * (Fintype.card S : ℝ) * (2 * Real.exp (-t)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
            ring
      _ ≤ 2 * (m : ℝ) * (Fintype.card S : ℝ) * (2 * Real.exp (-t)) := by
            have hm_cast : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by
              have h1m : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
              linarith
            gcongr
      _ ≤ 4 * (Fintype.card S : ℝ) * Real.log (Real.exp 1 / (1 - γ)) * Real.exp (-t) := by
            have hle : 2 * (m : ℝ) * (Fintype.card S : ℝ) * (2 * Real.exp (-t)) =
                4 * (Fintype.card S : ℝ) * (m : ℝ) * Real.exp (-t) := by ring
            rw [hle]
            gcongr
      _ = δ := by
            rw [hexp_t]
            have hcard_ne : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
            field_simp [hcard_ne, (zero_lt_one.trans_le hlog_ge).ne', hδ0.ne']
  let B_inst_val : ℝ :=
    4 * γ * Real.sqrt (β₁ / (N : ℝ)) *
      vecInfNorm (neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ
        fun s ↦ Real.sqrt (varVec (stateMatrix kernel π) (valueFn kernel r γ π) s)) +
    γ * β₁ / ((1 - γ) * (N : ℝ)) * vecInfNorm (valueFn kernel r γ π)
  let B_minimax_val : ℝ := 6 * Real.sqrt (β₁ / ((N : ℝ) * (1 - γ) ^ 3))
  have hInst_le : B_inst_val ≤ B_minimax_val := by
    have hdet := fixed_policy_inst_le_minimax kernel zero_le_one (fun p ↦ (hr p).1)
      (fun p ↦ (hr p).2) hγ0 hγ1 π hβ₁_pos hN_beta
    have hsq : 0 ≤ Real.sqrt (β₁ / ((N : ℝ) * (1 - γ) ^ 3)) := Real.sqrt_nonneg _
    dsimp only [B_inst_val, B_minimax_val]
    linarith
  let Good : Set (GenSample S A N) :=
    {ω : GenSample S A N |
      vecInfNorm (valueFn (empKernel hN_pos ω) r γ π - valueFn kernel r γ π) ≤ B_inst_val ∧
      B_inst_val ≤ B_minimax_val}
  have hsub : Badᶜ ⊆ Good := by
    intro ω hω
    have hbern_ω : ∀ l ≤ m, ∀ s : S,
        |((stateMatrix (empKernel hN_pos ω) π - stateMatrix kernel π) *ᵥ V l) s| ≤
          Real.sqrt (β₁ / (N : ℝ)) * Real.sqrt (varVec (stateMatrix kernel π) (V l) s) +
          β₁ * vecInfNorm (V l) / (N : ℝ) := by
      intro l hl s
      have hnot : ω ∉ bad l s := fun hmem ↦ hω (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hl), Set.mem_iUnion.mpr ⟨s, hmem⟩⟩⟩)
      simp only [bad, Set.mem_ofPred_eq, not_lt] at hnot
      have hvar_eq : pmfVar (kernel (s, π s)) (V l) =
          varVec (stateMatrix kernel π) (V l) s := by
        rw [varVec_stateMatrix_eq, varVec_eq_pmfVar]
      have hsqrt_eq :
          Real.sqrt (2 * pmfVar (kernel (s, π s)) (V l) * t / (N : ℝ)) =
            Real.sqrt (β₁ / (N : ℝ)) *
              Real.sqrt (varVec (stateMatrix kernel π) (V l) s) := by
        rw [hvar_eq, ← Real.sqrt_mul (by positivity)]
        congr 1
        simp only [β₁]
        ring
      have hlin_le : vecInfNorm (V l) * t / (N : ℝ) ≤ β₁ * vecInfNorm (V l) / (N : ℝ) := by
        have ht_le : t ≤ β₁ := by
          simp only [β₁]
          linarith
        have h1 : vecInfNorm (V l) * t ≤ vecInfNorm (V l) * β₁ :=
          mul_le_mul_of_nonneg_left ht_le (vecInfNorm_nonneg (V l))
        rw [mul_comm (vecInfNorm (V l)) β₁] at h1
        exact div_le_div_of_nonneg_right h1 hN_real_pos.le
      linarith
    have h1 := vecInfNorm_valueFn_sub_le_instance kernel (empKernel hN_pos ω)
      (fun p ↦ (hr p).1) hγ0 hγ1 π hβ₁_pos hN_beta hbern_ω
    refine ⟨?_, hInst_le⟩
    dsimp only [B_inst_val]
    linarith
  have hBad_meas : MeasurableSet Bad := Set.Finite.measurableSet (Set.toFinite Bad)
  have hcomp : P.real Badᶜ = 1 - P.real Bad := by
    rw [measureReal_compl hBad_meas]
    simp
  have hgood_ge : 1 - δ ≤ P.real Good := by
    have hmono : P.real Badᶜ ≤ P.real Good := measureReal_mono hsub
    linarith
  have hGood_eq : Good =
      {ω : GenSample S A N |
        let B_inst :=
          4 * γ * Real.sqrt (2 * Real.log (4 * (Fintype.card S : ℝ) *
            Real.log (Real.exp 1 / (1 - γ)) / δ) / (N : ℝ)) *
            vecInfNorm (neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ
              fun s ↦ Real.sqrt (varVec (stateMatrix kernel π) (valueFn kernel r γ π) s)) +
          2 * γ * Real.log (4 * (Fintype.card S : ℝ) *
            Real.log (Real.exp 1 / (1 - γ)) / δ) / ((1 - γ) * (N : ℝ)) *
            vecInfNorm (valueFn kernel r γ π)
        let B_minimax :=
          6 * Real.sqrt (2 * Real.log (4 * (Fintype.card S : ℝ) *
            Real.log (Real.exp 1 / (1 - γ)) / δ) / ((N : ℝ) * (1 - γ) ^ 3))
        vecInfNorm (valueFn (empKernel
          (nat_pos_of_fixed_policy_sample_bound hγ0 hγ1 hδ0 hδ1 hN) ω) r γ π -
          valueFn kernel r γ π) ≤ B_inst ∧
        B_inst ≤ B_minimax} := by
    ext ω
    simp only [Good, B_inst_val, B_minimax_val, Set.mem_ofPred_eq, β₁, t]
    have hcoeff :
        γ * (2 * Real.log (4 * (Fintype.card S : ℝ) * Real.log (Real.exp 1 / (1 - γ)) / δ)) /
            ((1 - γ) * (N : ℝ)) =
          2 * γ * Real.log (4 * (Fintype.card S : ℝ) * Real.log (Real.exp 1 / (1 - γ)) / δ) /
            ((1 - γ) * (N : ℝ)) := by ring
    rw [hcoeff]
  rwa [← hGood_eq]

/-- Theorem 3 (`main-results.tex:157-175`, `arXiv:2005.12900v8`): there exists a universal
constant `c₀ > 0` (`c₀ = 720`) such that for any finite MDP `(S, A, kernel, r, γ)` with
normalized rewards `0 ≤ r ≤ 1`, `0 < γ < 1`, fixed policy `π`, `0 < δ < 1`,
`0 < ε ≤ 1 / (1 - γ)`, and `N > 0` satisfying
`N ≥ c₀ log(|S| log(e / (1 - γ)) / δ) / ((1 - γ)³ ε²)`, we have
`|Vhat^π(s) - V^π(s)| ≤ ε` for all `s ∈ S` with `genModelMeasure` probability at least `1 - δ`. -/
theorem thm_very_wise_evaluation.{u, v} :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {S : Type u} {A : Type v} [Fintype S] [Fintype A] [Nonempty S]
        [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
        (kernel : S × A → PMF S) {r : S × A → ℝ}, (∀ p, 0 ≤ r p ∧ r p ≤ 1) →
        ∀ {γ : ℝ}, 0 < γ → γ < 1 → ∀ (π : S → A) {δ ε : ℝ},
          0 < δ → δ < 1 → 0 < ε → ε ≤ 1 / (1 - γ) →
          ∀ {N : ℕ} (hN_pos : 0 < N),
            c₀ * Real.log ((Fintype.card S : ℝ) * Real.log (Real.exp 1 / (1 - γ)) / δ) /
              ((1 - γ) ^ 3 * ε ^ 2) ≤ (N : ℝ) →
            1 - δ ≤ (genModelMeasure kernel N).real
              {ω : GenSample S A N | ∀ s : S,
                |valueFn (empKernel hN_pos ω) r γ π s - valueFn kernel r γ π s| ≤ ε} := by
  refine ⟨720, by norm_num, ?_⟩
  intro S A _ _ _ _ _ _ kernel r hr γ hγ0 hγ1 π δ ε hδ0 hδ1 hε0 hε1 N hN_pos hN
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have _ : IsProbabilityMeasure (genModelMeasure kernel N) :=
    isProbabilityMeasure_genModelMeasure kernel N
  rcases Nat.eq_or_lt_of_le (Fintype.card_pos (α := S)) with hcard1 | hcard2
  · have hsub : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp hcard1.symm.le
    have heq_univ :
        {ω : GenSample S A N | ∀ s : S,
          |valueFn (empKernel hN_pos ω) r γ π s - valueFn kernel r γ π s| ≤ ε} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro s
      have hmat : stateMatrix (empKernel hN_pos ω) π = stateMatrix kernel π := by
        apply Matrix.ext
        intro u v'
        rw [Subsingleton.elim v' u]
        simp only [stateMatrix_apply]
        have hpmf1 : ((empKernel hN_pos ω (u, π u)) u).toReal = 1 := by
          have hs := sum_pmf_toReal (empKernel hN_pos ω (u, π u))
          have hsum : ∑ w : S, ((empKernel hN_pos ω (u, π u)) w).toReal =
              ((empKernel hN_pos ω (u, π u)) u).toReal :=
            Finset.sum_eq_single u (fun w _ hwu ↦ absurd (Subsingleton.elim w u) hwu)
              (fun hu ↦ absurd (Finset.mem_univ u) hu)
          linarith
        have hpmf2 : ((kernel (u, π u)) u).toReal = 1 := by
          have hs := sum_pmf_toReal (kernel (u, π u))
          have hsum : ∑ w : S, ((kernel (u, π u)) w).toReal =
              ((kernel (u, π u)) u).toReal :=
            Finset.sum_eq_single u (fun w _ hwu ↦ absurd (Subsingleton.elim w u) hwu)
              (fun hu ↦ absurd (Finset.mem_univ u) hu)
          linarith
        rw [hpmf1, hpmf2]
      have hval : valueFn (empKernel hN_pos ω) r γ π = valueFn kernel r γ π := by
        change neumannSeriesMatrix (stateMatrix (empKernel hN_pos ω) π) γ *ᵥ policyReward r π =
          neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ policyReward r π
        rw [hmat]
      rw [hval, sub_self, abs_zero]
      exact hε0.le
    rw [heq_univ]
    simp
    linarith
  · have hcard2' : (2 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast hcard2
    have hlog_ge := one_le_log_exp_div_one_sub hγ0.le hγ1
    let L₀ : ℝ := Real.log ((Fintype.card S : ℝ) * Real.log (Real.exp 1 / (1 - γ)) / δ)
    let L₁ : ℝ := Real.log (4 * (Fintype.card S : ℝ) * Real.log (Real.exp 1 / (1 - γ)) / δ)
    have harg0_ge : 2 ≤ (Fintype.card S : ℝ) * Real.log (Real.exp 1 / (1 - γ)) / δ := by
      have hnum : 2 ≤ (Fintype.card S : ℝ) * Real.log (Real.exp 1 / (1 - γ)) := by nlinarith
      exact (le_div_iff₀ hδ0).mpr (by nlinarith)
    have hL₀_ge : Real.log 2 ≤ L₀ := Real.log_le_log (by norm_num) harg0_ge
    have hL₀_pos : 0 < L₀ := (Real.log_pos (by norm_num)).trans_le hL₀_ge
    have hL₁_eq : L₁ = 2 * Real.log 2 + L₀ := by
      have harg0_pos : 0 < (Fintype.card S : ℝ) * Real.log (Real.exp 1 / (1 - γ)) / δ := by
        linarith
      have hmul : 4 * (Fintype.card S : ℝ) * Real.log (Real.exp 1 / (1 - γ)) / δ =
          4 * ((Fintype.card S : ℝ) * Real.log (Real.exp 1 / (1 - γ)) / δ) := by ring
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        have h22 : (4 : ℝ) = 2 ^ 2 := by norm_num
        rw [h22, Real.log_pow]
        norm_num
      simp only [L₁, L₀]
      rw [hmul, Real.log_mul (by norm_num) harg0_pos.ne', h4]
    have hL₁_le : L₁ ≤ 3 * L₀ := by
      rw [hL₁_eq]
      linarith
    have h1γε : (1 - γ) * ε ≤ 1 := by
      calc
        (1 - γ) * ε ≤ (1 - γ) * (1 / (1 - γ)) := mul_le_mul_of_nonneg_left hε1 h1γ.le
        _ = 1 := mul_one_div_cancel h1γ.ne'
    have h1γε_sq : (1 - γ) ^ 2 * ε ^ 2 ≤ 1 := by
      have hprod : ((1 - γ) * ε) ^ 2 ≤ 1 ^ 2 :=
        sq_le_sq' (by linarith [mul_pos h1γ hε0]) h1γε
      linarith
    have hexp_lt : Real.exp 2 < 7.5 := by
      have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by
        have h := Real.exp_nat_mul 1 2
        rw [Nat.cast_ofNat, mul_one] at h
        exact h
      rw [hsq]
      nlinarith [Real.exp_pos 1]
    have hN_fixed : 32 * Real.exp 2 / (1 - γ) * L₁ ≤ (N : ℝ) := by
      have h1 : 32 * Real.exp 2 / (1 - γ) * L₁ ≤
          (96 * Real.exp 2) * L₀ / (1 - γ) := by
        calc
          32 * Real.exp 2 / (1 - γ) * L₁
            ≤ 32 * Real.exp 2 / (1 - γ) * (3 * L₀) :=
                mul_le_mul_of_nonneg_left hL₁_le (by positivity)
          _ = (96 * Real.exp 2) * L₀ / (1 - γ) := by ring
      have h2 : (96 * Real.exp 2) * L₀ / (1 - γ) ≤ 720 * L₀ / (1 - γ) := by
        refine div_le_div_of_nonneg_right ?_ h1γ.le
        refine mul_le_mul_of_nonneg_right (by linarith) hL₀_pos.le
      have h3 : 720 * L₀ / (1 - γ) ≤ 720 * L₀ / ((1 - γ) ^ 3 * ε ^ 2) := by
        have heq : (1 - γ) ^ 3 * ε ^ 2 = (1 - γ) * ((1 - γ) ^ 2 * ε ^ 2) := by ring
        rw [heq]
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        calc
          (1 - γ) * ((1 - γ) ^ 2 * ε ^ 2) ≤ (1 - γ) * 1 :=
              mul_le_mul_of_nonneg_left h1γε_sq h1γ.le
          _ = 1 - γ := mul_one _
      exact h1.trans (h2.trans (h3.trans hN))
    have hfixed := lemma_fixed_policy_error kernel hr hγ0 hγ1 π hδ0 hδ1 hN_fixed
    have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have herr_le : 6 * Real.sqrt (2 * L₁ / ((N : ℝ) * (1 - γ) ^ 3)) ≤ ε := by
      have hinner : 2 * L₁ / ((N : ℝ) * (1 - γ) ^ 3) ≤ (ε / 6) ^ 2 := by
        have hN_mul : 720 * L₀ ≤ (N : ℝ) * ((1 - γ) ^ 3 * ε ^ 2) :=
          (div_le_iff₀ (by positivity)).mp hN
        have hL1_6 : 2 * L₁ ≤ 6 * L₀ := by linarith
        rw [div_le_iff₀ (by positivity)]
        calc
          2 * L₁ ≤ 6 * L₀ := hL1_6
          _ = (1 / 120 : ℝ) * (720 * L₀) := by ring
          _ ≤ (1 / 120 : ℝ) * ((N : ℝ) * ((1 - γ) ^ 3 * ε ^ 2)) :=
                mul_le_mul_of_nonneg_left hN_mul (by norm_num)
          _ ≤ (1 / 36 : ℝ) * ((N : ℝ) * ((1 - γ) ^ 3 * ε ^ 2)) :=
                mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = (ε / 6) ^ 2 * ((N : ℝ) * (1 - γ) ^ 3) := by ring
      calc
        6 * Real.sqrt (2 * L₁ / ((N : ℝ) * (1 - γ) ^ 3))
          ≤ 6 * Real.sqrt ((ε / 6) ^ 2) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hinner) (by norm_num)
        _ = 6 * (ε / 6) := by rw [Real.sqrt_sq (by positivity)]
        _ = ε := by ring
    refine hfixed.trans (measureReal_mono fun ω hω s ↦ ?_)
    have habs : |valueFn (empKernel hN_pos ω) r γ π s - valueFn kernel r γ π s| ≤
        vecInfNorm (valueFn (empKernel hN_pos ω) r γ π - valueFn kernel r γ π) :=
      abs_apply_le_vecInfNorm (valueFn (empKernel hN_pos ω) r γ π - valueFn kernel r γ π) s
    exact habs.trans ((hω.1.trans hω.2).trans herr_le)

end FixedPolicyAndSampleComplexity

end Papers.arxiv_2005_12900
end
