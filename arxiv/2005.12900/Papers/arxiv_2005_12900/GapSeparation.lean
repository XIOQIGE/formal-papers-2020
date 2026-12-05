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

public import Papers.arxiv_2005_12900.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2005_12900.AbsorbingMDP
import Papers.arxiv_2005_12900.PolicyEvaluation

/-!
# Model-Based Planning Error Bounds Under Optimal-Action Gap Separation

Formalization under standard Lean axioms of the planning error bounds under the empirical
optimal-action gap separation event from Li, Wei, Chi, and Chen (`arXiv:2005.12900v8`):

- `optValueFn_sub_valueFn_optPolicy_le`: elementary planning suboptimality decomposition bounding
  `V^*(s) - V^{\hat\pi^*}(s)` by `‖\hat V^{\hat\pi^*} - V^{\hat\pi^*}‖_∞ +
  ‖\hat V^{\pi^*} - V^{\pi^*}‖_∞`.
- `genModelMeasure_gap_bad_le_of_bound`: generative-model probability bound (`≤ 2 δ`) on the
  intersection of `separationEvent` with the failure of the minimax planning error bounds for
  general bounded rewards `0 ≤ r ≤ M` (`1 ≤ M ≤ 4 / 3`).
- `lem_gap_separation_condition_of_bound`: explicit-constant (`c₀ = 3360`) high-probability
  planning guarantee (`≥ 1 - 3 δ`) under `separationEvent` for bounded rewards `0 ≤ r ≤ M`
  (`1 ≤ M ≤ 4 / 3`).
- `lem_gap_separation_condition`: high-probability planning guarantee (`≥ 1 - 3 δ`) under
  `separationEvent` for normalized rewards `0 ≤ r ≤ 1` with a universal constant `c₀ > 0`
  (Lemma 5).

## Source correspondence

`analysis_planning.tex:11-28`, `analysis_planning.tex:212-231` (Lemma 5), and
`unique.tex:129-208` in `arXiv:2005.12900v8`.
-/

public section
noncomputable section

namespace Papers.arxiv_2005_12900

open Finset Matrix MeasureTheory ProbabilityTheory ProbabilityTheory.MarkovDecisionProcess

section Helpers

/-- Elementary planning error decomposition: for any true kernel `kernel` and empirical kernel
`kernelHat` with discount `0 ≤ γ < 1`, letting `πstar := optPolicy kernel r γ` and
`πhat := optPolicy kernelHat r γ`, the suboptimality `V^*(s) - V^{πhat}(s)` at every state `s` is
at most `‖Vhat^{πhat} - V^{πhat}‖_∞ + ‖Vhat^{πstar} - V^{πstar}‖_∞`. -/
lemma optValueFn_sub_valueFn_optPolicy_le {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [DecidableEq S] (kernel kernelHat : S × A → PMF S) (r : S × A → ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s : S) :
    let πstar := optPolicy kernel r γ
    let πhat := optPolicy kernelHat r γ
    optValueFn kernel r γ s - valueFn kernel r γ πhat s ≤
      vecInfNorm (valueFn kernelHat r γ πhat - valueFn kernel r γ πhat) +
        vecInfNorm (valueFn kernelHat r γ πstar - valueFn kernel r γ πstar) := by
  intro πstar πhat
  have _ : Finite S := Finite.of_fintype S
  have hopt_true : optValueFn kernel r γ s = valueFn kernel r γ πstar s :=
    congr_fun (valueFn_optPolicy_eq_optValueFn kernel r hγ0 hγ1).symm s
  have hopt_hat : valueFn kernelHat r γ πstar s ≤ valueFn kernelHat r γ πhat s :=
    (valueFn_le_optValueFn kernelHat r hγ0 hγ1 πstar s).trans_eq
      (congr_fun (valueFn_optPolicy_eq_optValueFn kernelHat r hγ0 hγ1).symm s)
  have h1 : valueFn kernelHat r γ πhat s - valueFn kernel r γ πhat s ≤
      vecInfNorm (valueFn kernelHat r γ πhat - valueFn kernel r γ πhat) :=
    (le_abs_self _).trans
      (abs_apply_le_vecInfNorm (valueFn kernelHat r γ πhat - valueFn kernel r γ πhat) s)
  have h2 : valueFn kernel r γ πstar s - valueFn kernelHat r γ πstar s ≤
      vecInfNorm (valueFn kernelHat r γ πstar - valueFn kernel r γ πstar) := by
    have hneg : valueFn kernel r γ πstar s - valueFn kernelHat r γ πstar s ≤
        |valueFn kernelHat r γ πstar s - valueFn kernel r γ πstar s| := by
      rw [abs_sub_comm]; exact le_abs_self _
    exact hneg.trans
      (abs_apply_le_vecInfNorm (valueFn kernelHat r γ πstar - valueFn kernel r γ πstar) s)
  rw [hopt_true]; linarith

private lemma genModelMeasure_univ_real {S A : Type*} [Fintype S] [Fintype A]
    [MeasurableSpace S] (kernel : S × A → PMF S) (N : ℕ) :
    (genModelMeasure kernel N).real Set.univ = 1 := by
  rw [measureReal_def,
    @IsProbabilityMeasure.measure_univ _ _ _ (isProbabilityMeasure_genModelMeasure kernel N),
    ENNReal.toReal_one]

private lemma genModelMeasure_ne_top {S A : Type*} [Fintype S] [Fintype A]
    [MeasurableSpace S] (kernel : S × A → PMF S) (N : ℕ) (E : Set (GenSample S A N)) :
    genModelMeasure kernel N E ≠ ⊤ := by
  have huniv : genModelMeasure kernel N Set.univ = 1 :=
    @IsProbabilityMeasure.measure_univ _ _ _ (isProbabilityMeasure_genModelMeasure kernel N)
  exact (((measure_mono (Set.subset_univ E)).trans_eq huniv).trans_lt ENNReal.one_lt_top).ne

private lemma logCutoff_add_one_le_two_div {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ((logCutoff γ : ℝ) + 1) ≤ 2 / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hm1 : (1 : ℝ) ≤ (logCutoff γ : ℝ) := Nat.one_le_cast.mpr (logCutoff_pos hγ0 hγ1)
  have hlog_le_inv : Real.log (Real.exp 1 / (1 - γ)) ≤ 1 / (1 - γ) := by
    rw [div_eq_mul_one_div, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
    linarith [Real.log_le_sub_one_of_pos (one_div_pos.mpr h1γ)]
  have hm_le : (logCutoff γ : ℝ) ≤ Real.log (Real.exp 1 / (1 - γ)) := by
    have h1_le_e : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    exact Nat.floor_le
      (Real.log_nonneg (h1_le_e.trans (le_div_self (Real.exp_pos 1).le h1γ (sub_le_self 1 hγ0))))
  linarith [show 2 * (1 / (1 - γ)) = 2 / (1 - γ) by ring]

private lemma exp_two_lt_seven_point_five : Real.exp 2 < 7.5 := by
  have h := Real.exp_nat_mul 1 2; rw [Nat.cast_ofNat, mul_one] at h; rw [h]
  exact (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le two_ne_zero).trans (by norm_num)

private lemma measureReal_biUnion_le_sum {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (f : ι → Set Ω) :
    μ.real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ.real (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (measureReal_union_le _ _).trans (add_le_add_right ih _)

/-- Fixed-policy failure probability bound (`≤ δ`) for bounded nonnegative rewards `0 ≤ r ≤ M`
using the `3 * M` dependent-policy recursive error bound. -/
private lemma genModelMeasure_fixed_policy_bad_le_of_bound {S A : Type*}
    [Fintype S] [Fintype A] [Nonempty S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (kernel : S × A → PMF S) {r : S × A → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hr0 : ∀ p, 0 ≤ r p) (hrM : ∀ p, r p ≤ M) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (π : S → A)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {N : ℕ} (hN_pos : 0 < N) {β_fix : ℝ}
    (hβ_def : β_fix = 2 * Real.log (4 * ((logCutoff γ : ℝ) + 1) * (Fintype.card S : ℝ) / δ))
    (hN : 16 * Real.exp 2 * β_fix / (1 - γ) ≤ (N : ℝ)) :
    (genModelMeasure kernel N).real
      {ω_s : GenSample S A N |
        3 * M * Real.sqrt (β_fix / ((N : ℝ) * (1 - γ) ^ 3)) <
          vecInfNorm (valueFn (empKernel hN_pos ω_s) r γ π - valueFn kernel r γ π)} ≤ δ := by
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let m : ℕ := logCutoff γ
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (logCutoff_pos hγ0.le hγ1)
  have hS1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  let K : ℝ := ((m : ℝ) + 1) * (Fintype.card S : ℝ)
  have hK_ge : 2 ≤ K := by
    simpa only [mul_one] using
      mul_le_mul (by linarith : (2 : ℝ) ≤ (m : ℝ) + 1) hS1 zero_le_one (by positivity)
  have hK_pos : 0 < K := by positivity
  let t : ℝ := Real.log (4 * K / δ)
  have h4K : 8 ≤ 4 * K / δ := (le_div_iff₀ hδ0).mpr
    ((mul_le_mul_of_nonneg_left hδ1 (by norm_num : (0 : ℝ) ≤ 8)).trans (by linarith))
  have ht_pos : 0 < t := (Real.log_pos (by norm_num)).trans_le (Real.log_le_log (by norm_num) h4K)
  have hβ_eq : β_fix = 2 * t := by rw [hβ_def]; dsimp only [t, K, m]; congr 2; ring
  have hβ_pos : 0 < β_fix := by rw [hβ_eq]; positivity
  let V : ℕ → S → ℝ := fun l ↦ iterValue kernel r γ π l
  let bad : ℕ × S → Set (GenSample S A N) := fun ⟨l, s⟩ ↦
    {ω_s : GenSample S A N |
      Real.sqrt (2 * pmfVar (kernel (s, π s)) (V l) * t / (N : ℝ)) +
        vecInfNorm (V l) * t / (N : ℝ) <
        |((stateMatrix (empKernel hN_pos ω_s) π - stateMatrix kernel π) *ᵥ V l) s|}
  have hbad_le : ∀ x : ℕ × S, (genModelMeasure kernel N).real (bad x) ≤ δ / (2 * K) := by
    rintro ⟨l, s⟩
    have hdiff_eq : ∀ ω_s : GenSample S A N,
        ((stateMatrix (empKernel hN_pos ω_s) π - stateMatrix kernel π) *ᵥ V l) s =
          ∑ s' : S, (empiricalProb (fun i (_ : Unit) ↦ ω_s (s, π s) i) () s' -
            (kernel (s, π s) s').toReal) * V l s' := fun ω_s ↦ by
      simp only [mulVec, dotProduct, Matrix.sub_apply, stateMatrix_apply, empKernel_toReal]
    have hbern := measureReal_abs_empiricalExpect_sub_gt_le_of_nonneg hN_pos (kernel (s, π s))
      (iIndepFun_genModelMeasure_row kernel N (s, π s))
      (fun i ↦ (measurable_pi_apply i).comp (measurable_pi_apply (s, π s)))
      (fun i ↦ genModelMeasure_eval_law kernel N (s, π s) i) (vecInfNorm_nonneg (V l))
      (fun s' ↦ iterValue_nonneg kernel hr0 hγ0.le π l s')
      (fun s' ↦ (le_abs_self _).trans (abs_apply_le_vecInfNorm (V l) s')) ht_pos.le
    have hexp : 2 * Real.exp (-t) = δ / (2 * K) := by
      rw [show -t = -Real.log (4 * K / δ) from rfl, Real.exp_neg, Real.exp_log (by positivity)]
      field_simp [hK_pos.ne', hδ0.ne']; ring
    refine ((measureReal_mono (fun ω_s hω ↦ ?_)
      (genModelMeasure_ne_top kernel N _)).trans hbern).trans_eq hexp
    simp only [bad, Set.mem_ofPred_eq] at hω; rwa [hdiff_eq ω_s] at hω
  let idx : Finset (ℕ × S) := Finset.range (m + 1) ×ˢ (Finset.univ : Finset S)
  let BadTarget : Set (GenSample S A N) :=
    {ω_s : GenSample S A N |
      3 * M * Real.sqrt (β_fix / ((N : ℝ) * (1 - γ) ^ 3)) <
        vecInfNorm (valueFn (empKernel hN_pos ω_s) r γ π - valueFn kernel r γ π)}
  have hsub : BadTarget ⊆ ⋃ x ∈ idx, bad x := by
    intro ω_s hω; by_contra hnot
    have hbern_ω : ∀ l ≤ m, ∀ s : S,
        |((stateMatrix (empKernel hN_pos ω_s) π - stateMatrix kernel π) *ᵥ V l) s| ≤
          Real.sqrt (β_fix / (N : ℝ)) * Real.sqrt (varVec (stateMatrix kernel π) (V l) s) +
          β_fix * vecInfNorm (V l) / (N : ℝ) := by
      intro l hl s
      have hx_mem : (l, s) ∈ idx :=
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hl), Finset.mem_univ s⟩
      have hnot_ls : ω_s ∉ bad (l, s) := fun hb ↦ hnot (Set.mem_iUnion₂.mpr ⟨(l, s), hx_mem, hb⟩)
      simp only [bad, Set.mem_ofPred_eq, not_lt] at hnot_ls
      have hvar_eq : pmfVar (kernel (s, π s)) (V l) = varVec (stateMatrix kernel π) (V l) s := by
        rw [varVec_stateMatrix_eq, varVec_eq_pmfVar]
      have hsqrt_eq : Real.sqrt (2 * pmfVar (kernel (s, π s)) (V l) * t / (N : ℝ)) =
          Real.sqrt (β_fix / (N : ℝ)) * Real.sqrt (varVec (stateMatrix kernel π) (V l) s) := by
        rw [hvar_eq, hβ_eq, ← Real.sqrt_mul (by positivity)]; congr 1; ring
      have hlin_le : vecInfNorm (V l) * t / (N : ℝ) ≤ β_fix * vecInfNorm (V l) / (N : ℝ) := by
        rw [hβ_eq, div_le_div_iff_of_pos_right hN_real]
        linarith [mul_le_mul_of_nonneg_left (by linarith : t ≤ 2 * t) (vecInfNorm_nonneg (V l))]
      linarith
    have hval_le := lemma_dependent_policy_error_of_bound kernel (empKernel hN_pos ω_s) hM hr0 hrM
      hγ0 hγ1 π hβ_pos hN hbern_ω
    simp only [BadTarget, Set.mem_ofPred_eq] at hω; linarith
  have hcard : (idx.card : ℝ) = K := by
    simp only [idx, Finset.card_product, Finset.card_range, Finset.card_univ, K]; push_cast; ring
  calc
    (genModelMeasure kernel N).real BadTarget
      ≤ (genModelMeasure kernel N).real (⋃ x ∈ idx, bad x) :=
          measureReal_mono hsub (genModelMeasure_ne_top kernel N _)
    _ ≤ ∑ x ∈ idx, (genModelMeasure kernel N).real (bad x) :=
          measureReal_biUnion_le_sum (genModelMeasure kernel N) idx bad
    _ ≤ ∑ _x ∈ idx, (δ / (2 * K)) := Finset.sum_le_sum fun x _ ↦ hbad_le x
    _ = K * (δ / (2 * K)) := by simp [Finset.sum_const, nsmul_eq_mul, hcard]
    _ = δ / 2 := by field_simp [hK_pos.ne']
    _ ≤ δ := by linarith

/-- Algebraic parameter inequalities comparing the absorbing-net and fixed-policy logarithmic
factors `β₁` and `β_fix` against the sample-size threshold and minimax error bound `B`. -/
private lemma gap_separation_param_bounds {sCard aCard M γ ω δ N_real mCard uCard : ℝ}
    (hs : 1 ≤ sCard) (ha : 1 ≤ aCard) (hM1 : 1 ≤ M) (hM2 : M ≤ 4 / 3)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hω0 : 0 < ω) (hω1 : ω < 1)
    (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2) (hN_pos : 0 < N_real)
    (hm2 : 2 ≤ mCard) (hm_le : mCard ≤ 2 / (1 - γ))
    (hu1 : 1 ≤ uCard) (hu_le : uCard ≤ 9 * M / ((1 - γ) ^ 2 * ω))
    (hN : 3360 * Real.log (sCard * aCard / ((1 - γ) * δ * ω)) / (1 - γ) ≤ N_real) :
    let β₁ := 2 * Real.log (4 * mCard * uCard * sCard * aCard / δ)
    let β_fix := 2 * Real.log (4 * mCard * sCard / δ)
    let B := 6 * Real.sqrt (2 * Real.log (32 * sCard * aCard / ((1 - γ) ^ 3 * ω * δ)) /
      (N_real * (1 - γ) ^ 3))
    0 < β₁ ∧ 16 * Real.exp 2 * β₁ / (1 - γ) ≤ N_real ∧
    16 * Real.exp 2 * β_fix / (1 - γ) ≤ N_real ∧
    3 * M * Real.sqrt (β₁ / (N_real * (1 - γ) ^ 3)) ≤ B ∧
    3 * M * Real.sqrt (β_fix / (N_real * (1 - γ) ^ 3)) ≤ B := by
  intro β₁ β_fix B
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1γ_lt : 1 - γ < 1 := sub_lt_self 1 hγ0
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hSA : 1 ≤ sCard * aCard := one_le_mul_of_one_le_of_one_le hs ha
  let Y : ℝ := sCard * aCard / ((1 - γ) * δ * ω)
  let X : ℝ := sCard * aCard / ((1 - γ) ^ 3 * ω * δ)
  have hY_gt2 : 2 < Y := by
    have hd1 : (1 - γ) * δ < 1 / 2 := by
      simpa only [one_mul] using mul_lt_mul'' h1γ_lt hδ_half h1γ.le hδ0.le
    have hd2 : (1 - γ) * δ * ω < 1 / 2 := by
      simpa only [mul_one] using mul_lt_mul'' hd1 hω1 (by positivity) hω0.le
    exact (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have hY_pos : 0 < Y := by linarith
  have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith)
  have hinv_le_Y : 1 / (1 - γ) ≤ Y := by
    have hδω_le : δ * ω ≤ 1 :=
      (mul_le_mul hδ_half.le hω1.le hω0.le (by norm_num)).trans (by norm_num)
    have hden_le : (1 - γ) * δ * ω ≤ 1 - γ := by
      simpa only [mul_assoc, mul_one] using mul_le_mul_of_nonneg_left hδω_le h1γ.le
    exact (one_div_le_one_div_of_le (by positivity) hden_le).trans
      (div_le_div_of_nonneg_right hSA (by positivity))
  have hX_le_Y3 : X ≤ Y ^ 3 := by
    have hX_eq : X = Y * (1 / (1 - γ)) ^ 2 := by
      dsimp only [X, Y]; field_simp [h1γ.ne', hδ0.ne', hω0.ne']
    have hsq : (1 / (1 - γ)) ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ (by positivity) hinv_le_Y 2
    calc
      X = Y * (1 / (1 - γ)) ^ 2 := hX_eq
      _ ≤ Y * Y ^ 2 := mul_le_mul_of_nonneg_left hsq hY_pos.le
      _ = Y ^ 3 := by ring
  have hY_le_X : Y ≤ X := by
    have h1γ2_le : (1 - γ) ^ 2 ≤ 1 := pow_le_one₀ h1γ.le h1γ_lt.le
    have hden_le : (1 - γ) ^ 3 * ω * δ ≤ (1 - γ) * δ * ω := by
      calc
        (1 - γ) ^ 3 * ω * δ = ((1 - γ) * δ * ω) * (1 - γ) ^ 2 := by ring
        _ ≤ ((1 - γ) * δ * ω) * 1 := mul_le_mul_of_nonneg_left h1γ2_le (by positivity)
        _ = (1 - γ) * δ * ω := mul_one _
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
  have hX_gt2 : 2 < X := hY_gt2.trans_le hY_le_X
  let L_main : ℝ := Real.log (32 * X)
  have hL_main_eq : L_main = Real.log (32 * sCard * aCard / ((1 - γ) ^ 3 * ω * δ)) := by
    dsimp only [L_main, X]; congr 1; ring
  have hL_main_pos : 0 < L_main := Real.log_pos (by linarith)
  let A₁ : ℝ := 4 * mCard * uCard * sCard * aCard / δ
  have hA₁_gt1 : 1 < A₁ := by
    have hmu : 2 ≤ mCard * uCard := by
      simpa only [mul_one] using mul_le_mul hm2 hu1 zero_le_one (by positivity)
    have hnum : 8 ≤ 4 * mCard * uCard * sCard * aCard := by
      have h8 := mul_le_mul (mul_le_mul_of_nonneg_left hmu (by norm_num : (0 : ℝ) ≤ 4)) hSA
        zero_le_one (by positivity)
      linarith [show 4 * (mCard * uCard) * (sCard * aCard) =
        4 * mCard * uCard * sCard * aCard by ring]
    exact (one_lt_div hδ0).mpr (by linarith)
  have hβ₁_pos : 0 < β₁ := mul_pos two_pos (Real.log_pos hA₁_gt1)
  have hA₁_le_96X : A₁ ≤ 96 * X := by
    have hprod_le : mCard * uCard ≤ (2 / (1 - γ)) * (9 * M / ((1 - γ) ^ 2 * ω)) :=
      mul_le_mul hm_le hu_le (by positivity) (by positivity)
    calc
      A₁ = (4 * (mCard * uCard)) * (sCard * aCard) / δ := by dsimp only [A₁]; ring
      _ ≤ (4 * ((2 / (1 - γ)) * (9 * M / ((1 - γ) ^ 2 * ω)))) * (sCard * aCard) / δ := by gcongr
      _ = 72 * M * X := by dsimp only [X]; field_simp [h1γ.ne', hω0.ne', hδ0.ne']; ring
      _ ≤ 72 * (4 / 3) * X := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 96 * X := by ring
  have hβ₁_le_4L : β₁ ≤ 4 * L_main := by
    have h96_sq : 96 * X ≤ (32 * X) ^ 2 := by
      have h1 : 96 * X ≤ 96 * X * X := le_mul_of_one_le_right (by positivity) (by linarith)
      linarith [show (32 * X) ^ 2 - 96 * X * X = 928 * X ^ 2 by ring, sq_nonneg X]
    have hlog_le := (Real.log_le_log (by linarith) (hA₁_le_96X.trans h96_sq)).trans_eq
      (Real.log_pow (32 * X) 2)
    change 2 * Real.log A₁ ≤ 4 * L_main; dsimp only [L_main]; norm_num at hlog_le; linarith
  have h96X_le_Y10 : 96 * X ≤ Y ^ 10 := by
    have h2_7 : (96 : ℝ) ≤ Y ^ 7 :=
      (by norm_num : (96 : ℝ) ≤ 2 ^ 7).trans (pow_le_pow_left₀ (by norm_num) hY_gt2.le 7)
    simpa only [show Y ^ 7 * Y ^ 3 = Y ^ 10 by ring] using
      mul_le_mul h2_7 hX_le_Y3 (by positivity) (by positivity)
  have hβ₁_le_20logY : β₁ ≤ 20 * Real.log Y := by
    have hlog_le := (Real.log_le_log (by linarith) (hA₁_le_96X.trans h96X_le_Y10)).trans_eq
      (Real.log_pow Y 10)
    change 2 * Real.log A₁ ≤ 20 * Real.log Y; norm_num at hlog_le; linarith
  have hN_β₁ : 16 * Real.exp 2 * β₁ / (1 - γ) ≤ N_real := by
    have h1 : 16 * Real.exp 2 * β₁ ≤ (16 * 7.5) * (20 * Real.log Y) :=
      mul_le_mul (mul_le_mul_of_nonneg_left exp_two_lt_seven_point_five.le (by norm_num))
        hβ₁_le_20logY hβ₁_pos.le (by norm_num)
    exact (div_le_div_of_nonneg_right (by linarith : 16 * Real.exp 2 * β₁ ≤ 3360 * Real.log Y)
      h1γ.le).trans hN
  let A_fix : ℝ := 4 * mCard * sCard / δ
  have hA_fix_le_A₁ : A_fix ≤ A₁ := by
    have hUA : 1 ≤ uCard * aCard := one_le_mul_of_one_le_of_one_le hu1 ha
    have hnum := mul_le_mul_of_nonneg_left hUA (by positivity : 0 ≤ 4 * mCard * sCard)
    refine div_le_div_of_nonneg_right ?_ hδ0.le
    linarith [show (4 * mCard * sCard) * (uCard * aCard) = 4 * mCard * uCard * sCard * aCard by
      ring]
  have hβ_fix_le_β₁ : β_fix ≤ β₁ := by
    have hlog := Real.log_le_log (by positivity) hA_fix_le_A₁
    change 2 * Real.log A_fix ≤ 2 * Real.log A₁; linarith
  have hN_β_fix : 16 * Real.exp 2 * β_fix / (1 - γ) ≤ N_real :=
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hβ_fix_le_β₁ (by positivity)) h1γ.le).trans hN_β₁
  have h3M_β₁_le_B : 3 * M * Real.sqrt (β₁ / (N_real * (1 - γ) ^ 3)) ≤ B := by
    have hB_eq : B = 6 * Real.sqrt (2 * L_main / (N_real * (1 - γ) ^ 3)) := by
      dsimp only [B]; rw [← hL_main_eq]
    rw [hB_eq, ← Real.sqrt_sq (by positivity : 0 ≤ 3 * M), ← Real.sqrt_mul (sq_nonneg _)]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6), ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have hsqM : (3 * M) ^ 2 ≤ 16 :=
      (pow_le_pow_left₀ (by positivity) (by linarith : 3 * M ≤ 4) 2).trans (by norm_num)
    have hmul1 : (3 * M) ^ 2 * β₁ ≤ 16 * (4 * L_main) :=
      mul_le_mul hsqM hβ₁_le_4L hβ₁_pos.le (by norm_num)
    have hmul : (3 * M) ^ 2 * β₁ ≤ 6 ^ 2 * (2 * L_main) := by linarith
    simpa only [mul_div_assoc'] using
      div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ N_real * (1 - γ) ^ 3)
  have h3M_β_fix_le_B : 3 * M * Real.sqrt (β_fix / (N_real * (1 - γ) ^ 3)) ≤ B := by
    have hle := Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right hβ_fix_le_β₁ (by positivity : 0 ≤ N_real * (1 - γ) ^ 3))
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans h3M_β₁_le_B
  exact ⟨hβ₁_pos, hN_β₁, hN_β_fix, h3M_β₁_le_B, h3M_β_fix_le_B⟩

end Helpers

section GapSeparationGuarantees

/-- Generative-model probability bound on the joint occurrence of `separationEvent` and a large
planning error for bounded nonnegative rewards `0 ≤ r ≤ M` with `1 ≤ M ≤ 4 / 3`: when
`0 < γ < 1`, `0 < ω < 1`, `0 < δ`, `0 < N`, and
`N ≥ 3360 log(|S| |A| / ((1 - γ) δ ω)) / (1 - γ)`, the event that `separationEvent` holds while
either `‖Vhat^{πhat} - V^{πhat}‖_∞ > B` or `∃ s, V^*(s) - V^{πhat}(s) > 2 B` has
`genModelMeasure kernel N`-probability at most `2 δ`. -/
theorem genModelMeasure_gap_bad_le_of_bound {S A : Type*}
    [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (kernel : S × A → PMF S) {r : S × A → ℝ} {M : ℝ} (hM1 : 1 ≤ M) (hM2 : M ≤ 4 / 3)
    (hr0 : ∀ p, 0 ≤ r p) (hrM : ∀ p, r p ≤ M) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {ω δ : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) (hδ0 : 0 < δ) {N : ℕ} (hN_pos : 0 < N)
    (hN : 3360 * Real.log ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) /
      ((1 - γ) * δ * ω)) / (1 - γ) ≤ (N : ℝ)) :
    (genModelMeasure kernel N).real
      {ω_s : GenSample S A N |
        separationEvent (empKernel hN_pos ω_s) r γ ω ∧
        ¬ (let πhat := optPolicy (empKernel hN_pos ω_s) r γ
           let B := 6 * Real.sqrt (2 * Real.log (32 * (Fintype.card S : ℝ) *
             (Fintype.card A : ℝ) / ((1 - γ) ^ 3 * ω * δ)) / ((N : ℝ) * (1 - γ) ^ 3))
           vecInfNorm (valueFn (empKernel hN_pos ω_s) r γ πhat -
             valueFn kernel r γ πhat) ≤ B ∧
           ∀ s : S, optValueFn kernel r γ s - valueFn kernel r γ πhat s ≤ 2 * B)} ≤
      2 * δ := by
  by_cases hδ_half : 1 / 2 ≤ δ
  · exact ((measureReal_mono (Set.subset_univ _)
      (genModelMeasure_ne_top kernel N _)).trans_eq
      (genModelMeasure_univ_real kernel N)).trans (by linarith)
  push Not at hδ_half; classical
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1γ_lt : 1 - γ < 1 := sub_lt_self 1 hγ0
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hS_ge : (1 : ℝ) ≤ (Fintype.card S : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hA_ge : (1 : ℝ) ≤ (Fintype.card A : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  let m : ℕ := logCutoff γ
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (logCutoff_pos hγ0.le hγ1)
  have hm_div : (m : ℝ) + 1 ≤ 2 / (1 - γ) := logCutoff_add_one_le_two_div hγ0.le hγ1
  let ε_net : ℝ := (1 - γ) * ω / (4 * M)
  have hε_net : 0 < ε_net := by positivity
  let U : Finset ℝ := (coverNet ε_net γ).image (fun x ↦ M * x)
  have hU_ge1 : (1 : ℝ) ≤ (U.card : ℝ) :=
    Nat.one_le_cast.mpr ((coverNet_nonempty ε_net γ).image _).card_pos
  have hU_le : (U.card : ℝ) ≤ 9 * M / ((1 - γ) ^ 2 * ω) := by
    have himg : (U.card : ℝ) ≤ ((coverNet ε_net γ).card : ℝ) :=
      Nat.cast_le.mpr Finset.card_image_le
    have hcov := coverNet_card_le hε_net hγ1
    have hdiv_eq : 2 / ((1 - γ) * ε_net) = 8 * M / ((1 - γ) ^ 2 * ω) := by
      dsimp only [ε_net]; field_simp [h1γ.ne', hω0.ne', hM_pos.ne']; ring
    have h1_le_frac : 1 ≤ M / ((1 - γ) ^ 2 * ω) := by
      rw [one_le_div (by positivity)]
      have hprod : (1 - γ) ^ 2 * ω ≤ 1 := by
        simpa only [one_mul] using
          mul_le_mul (pow_le_one₀ h1γ.le h1γ_lt.le) hω1.le hω0.le zero_le_one
      exact hprod.trans hM1
    linarith [show 8 * M / ((1 - γ) ^ 2 * ω) + M / ((1 - γ) ^ 2 * ω) =
      9 * M / ((1 - γ) ^ 2 * ω) by ring]
  rcases gap_separation_param_bounds hS_ge hA_ge hM1 hM2 hγ0 hγ1 hω0 hω1 hδ0 hδ_half hN_real
      (by linarith : 2 ≤ (m : ℝ) + 1) hm_div hU_ge1 hU_le hN with
    ⟨hβ₁_pos, hN_β₁, hN_β_fix, h3M_β₁_le_B, h3M_β_fix_le_B⟩
  let β₁ : ℝ := 2 * Real.log (4 * ((m : ℝ) + 1) * (U.card : ℝ) *
    (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / δ)
  let β_fix : ℝ := 2 * Real.log (4 * ((m : ℝ) + 1) * (Fintype.card S : ℝ) / δ)
  let B : ℝ := 6 * Real.sqrt (2 * Real.log (32 * (Fintype.card S : ℝ) *
    (Fintype.card A : ℝ) / ((1 - γ) ^ 3 * ω * δ)) / ((N : ℝ) * (1 - γ) ^ 3))
  let Good_bern : Set (GenSample S A N) :=
    {ω_s : GenSample S A N |
      ∀ s₀ : S, ∀ a₀ : A, ∀ u ∈ U, ∀ l ≤ m,
        let π := optPolicy (absKernel (empKernel hN_pos ω_s) s₀ a₀) (absReward r s₀ a₀ u) γ
        let V := iterValue kernel r γ π l
        |∑ s' : S, ((empKernel hN_pos ω_s (s₀, a₀) s').toReal -
          (kernel (s₀, a₀) s').toReal) * V s'| ≤
          Real.sqrt (β₁ / (N : ℝ)) * Real.sqrt (varVec (kernelMatrix kernel) V (s₀, a₀)) +
            β₁ * vecInfNorm V / (N : ℝ)}
  have hGood_bern_ge : 1 - δ ≤ (genModelMeasure kernel N).real Good_bern :=
    genModelMeasure_absNet_bernstein_bound kernel hr0 hγ0.le hN_pos hδ0 U
  have hBad_bern_le : (genModelMeasure kernel N).real Good_bernᶜ ≤ δ := by
    have _ : IsProbabilityMeasure (genModelMeasure kernel N) :=
      isProbabilityMeasure_genModelMeasure kernel N
    have hcompl : (genModelMeasure kernel N).real Good_bernᶜ =
        1 - (genModelMeasure kernel N).real Good_bern := by
      rw [measureReal_compl MeasurableSet.of_discrete, genModelMeasure_univ_real]
    linarith
  let πstar : S → A := optPolicy kernel r γ
  let Bad_fix : Set (GenSample S A N) :=
    {ω_s : GenSample S A N |
      3 * M * Real.sqrt (β_fix / ((N : ℝ) * (1 - γ) ^ 3)) <
        vecInfNorm (valueFn (empKernel hN_pos ω_s) r γ πstar - valueFn kernel r γ πstar)}
  have hBad_fix_le : (genModelMeasure kernel N).real Bad_fix ≤ δ :=
    genModelMeasure_fixed_policy_bad_le_of_bound kernel hM_pos.le hr0 hrM hγ0 hγ1 πstar
      hδ0 (by linarith) hN_pos rfl hN_β_fix
  let Bad_gap : Set (GenSample S A N) :=
    {ω_s : GenSample S A N |
      separationEvent (empKernel hN_pos ω_s) r γ ω ∧
      ¬ (let πhat := optPolicy (empKernel hN_pos ω_s) r γ
         vecInfNorm (valueFn (empKernel hN_pos ω_s) r γ πhat -
           valueFn kernel r γ πhat) ≤ B ∧
         ∀ s : S, optValueFn kernel r γ s - valueFn kernel r γ πhat s ≤ 2 * B)}
  have hsub : Bad_gap ⊆ Good_bernᶜ ∪ Bad_fix := by
    intro ω_s ⟨hsep_ω, hfail⟩; by_contra hnot_union
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, Classical.not_not] at hnot_union
    rcases hnot_union with ⟨hbern_mem, hnot_fix⟩
    simp only [Bad_fix, Set.mem_ofPred_eq, not_lt] at hnot_fix
    let πhat := optPolicy (empKernel hN_pos ω_s) r γ
    have hbern_πhat : ∀ l ≤ m, ∀ s₀ : S,
        |((stateMatrix (empKernel hN_pos ω_s) πhat - stateMatrix kernel πhat) *ᵥ
          iterValue kernel r γ πhat l) s₀| ≤
          Real.sqrt (β₁ / (N : ℝ)) * Real.sqrt (varVec (stateMatrix kernel πhat)
            (iterValue kernel r γ πhat l) s₀) +
          β₁ * vecInfNorm (iterValue kernel r γ πhat l) / (N : ℝ) := fun l hl s₀ ↦
      abs_stateMatrix_sub_mulVec_iterValue_le_of_separation kernel hM_pos hr0 hrM
        hγ0.le hγ1 hN_pos hω0 ω_s hsep_ω hbern_mem s₀ hl
    have hpihat_le :
        vecInfNorm (valueFn (empKernel hN_pos ω_s) r γ πhat - valueFn kernel r γ πhat) ≤ B :=
      (lemma_dependent_policy_error_of_bound kernel (empKernel hN_pos ω_s) hM_pos.le hr0 hrM
        hγ0 hγ1 πhat hβ₁_pos hN_β₁ hbern_πhat).trans h3M_β₁_le_B
    have hpistar_le :
        vecInfNorm (valueFn (empKernel hN_pos ω_s) r γ πstar - valueFn kernel r γ πstar) ≤ B :=
      hnot_fix.trans h3M_β_fix_le_B
    refine hfail ⟨hpihat_le, fun s ↦ ?_⟩
    have hdecomp := optValueFn_sub_valueFn_optPolicy_le kernel (empKernel hN_pos ω_s) r
      hγ0.le hγ1 s
    dsimp only at hdecomp; linarith
  calc
    (genModelMeasure kernel N).real Bad_gap
      ≤ (genModelMeasure kernel N).real (Good_bernᶜ ∪ Bad_fix) :=
          measureReal_mono hsub (genModelMeasure_ne_top kernel N _)
    _ ≤ (genModelMeasure kernel N).real Good_bernᶜ +
          (genModelMeasure kernel N).real Bad_fix := measureReal_union_le _ _
    _ ≤ δ + δ := add_le_add hBad_bern_le hBad_fix_le
    _ = 2 * δ := by ring

/-- Explicit-constant (`c₀ = 3360`) planning error bound under the optimal-action gap separation
condition for general bounded rewards `0 ≤ r ≤ M` with `1 ≤ M ≤ 4 / 3`: if `separationEvent`
holds with `genModelMeasure kernel N`-probability at least `1 - δ` and
`N ≥ 3360 log(|S| |A| / ((1 - γ) δ ω)) / (1 - γ)`, then with probability at least `1 - 3 δ`
both `‖Vhat^{πhat} - V^{πhat}‖_∞ ≤ B` and `∀ s, V^*(s) - V^{πhat}(s) ≤ 2 B` hold. -/
theorem lem_gap_separation_condition_of_bound {S A : Type*}
    [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (kernel : S × A → PMF S) {r : S × A → ℝ} {M : ℝ} (hM1 : 1 ≤ M) (hM2 : M ≤ 4 / 3)
    (hr0 : ∀ p, 0 ≤ r p) (hrM : ∀ p, r p ≤ M) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {ω δ : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) (hδ0 : 0 < δ) {N : ℕ} (hN_pos : 0 < N)
    (hN : 3360 * Real.log ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) /
      ((1 - γ) * δ * ω)) / (1 - γ) ≤ (N : ℝ))
    (hsep : 1 - δ ≤ (genModelMeasure kernel N).real
      {ω_s : GenSample S A N | separationEvent (empKernel hN_pos ω_s) r γ ω}) :
    1 - 3 * δ ≤ (genModelMeasure kernel N).real
      {ω_s : GenSample S A N |
        let πhat := optPolicy (empKernel hN_pos ω_s) r γ
        let B := 6 * Real.sqrt (2 * Real.log (32 * (Fintype.card S : ℝ) *
          (Fintype.card A : ℝ) / ((1 - γ) ^ 3 * ω * δ)) / ((N : ℝ) * (1 - γ) ^ 3))
        vecInfNorm (valueFn (empKernel hN_pos ω_s) r γ πhat -
          valueFn kernel r γ πhat) ≤ B ∧
        ∀ s : S, optValueFn kernel r γ s - valueFn kernel r γ πhat s ≤ 2 * B} := by
  have hbad := genModelMeasure_gap_bad_le_of_bound kernel hM1 hM2 hr0 hrM hγ0 hγ1 hω0 hω1
    hδ0 hN_pos hN
  let E_sep : Set (GenSample S A N) :=
    {ω_s : GenSample S A N | separationEvent (empKernel hN_pos ω_s) r γ ω}
  let Good : Set (GenSample S A N) :=
    {ω_s : GenSample S A N |
      let πhat := optPolicy (empKernel hN_pos ω_s) r γ
      let B := 6 * Real.sqrt (2 * Real.log (32 * (Fintype.card S : ℝ) *
        (Fintype.card A : ℝ) / ((1 - γ) ^ 3 * ω * δ)) / ((N : ℝ) * (1 - γ) ^ 3))
      vecInfNorm (valueFn (empKernel hN_pos ω_s) r γ πhat - valueFn kernel r γ πhat) ≤ B ∧
      ∀ s : S, optValueFn kernel r γ s - valueFn kernel r γ πhat s ≤ 2 * B}
  let Bad_gap : Set (GenSample S A N) :=
    {ω_s : GenSample S A N | separationEvent (empKernel hN_pos ω_s) r γ ω ∧ ω_s ∉ Good}
  have hsub : E_sep ⊆ Good ∪ Bad_gap := fun ω_s hω ↦
    if hg : ω_s ∈ Good then Or.inl hg else Or.inr ⟨hω, hg⟩
  have hunion : (genModelMeasure kernel N).real E_sep ≤
      (genModelMeasure kernel N).real Good + (genModelMeasure kernel N).real Bad_gap :=
    (measureReal_mono hsub (genModelMeasure_ne_top kernel N _)).trans
      (measureReal_union_le Good Bad_gap)
  change (genModelMeasure kernel N).real Bad_gap ≤ 2 * δ at hbad
  change 1 - δ ≤ (genModelMeasure kernel N).real E_sep at hsep
  change 1 - 3 * δ ≤ (genModelMeasure kernel N).real Good; linarith

/-- Optimal planning error bound under the gap separation condition: there exists a universal
constant `c₀ > 0` such that for any finite MDP `(S, A, kernel, r, γ)` with normalized rewards
`0 ≤ r ≤ 1` and discount `0 < γ < 1`, any `0 < ω < 1`, `δ > 0`, and sample size `N > 0`
satisfying `N ≥ c₀ log(|S| |A| / ((1 - γ) δ ω)) / (1 - γ)`, if `separationEvent` holds with
`genModelMeasure` probability at least `1 - δ`, then with probability at least `1 - 3 δ` both
`‖Vhat^{πhat} - V^{πhat}‖_∞ ≤ 6 √(2 log(32 |S| |A| / ((1 - γ)³ ω δ)) / (N (1 - γ)³))` and
`∀ s, V^*(s) - V^{πhat}(s) ≤ 12 √(2 log(32 |S| |A| / ((1 - γ)³ ω δ)) / (N (1 - γ)³))` hold. -/
theorem lem_gap_separation_condition.{u, v} :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {S : Type u} {A : Type v} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
        [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
        (kernel : S × A → PMF S) {r : S × A → ℝ}, (∀ p, 0 ≤ r p ∧ r p ≤ 1) →
        ∀ {γ : ℝ}, 0 < γ → γ < 1 → ∀ {ω δ : ℝ}, 0 < ω → ω < 1 → 0 < δ →
        ∀ {N : ℕ} (hN_pos : 0 < N),
          c₀ * Real.log ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) /
            ((1 - γ) * δ * ω)) / (1 - γ) ≤ (N : ℝ) →
          1 - δ ≤ (genModelMeasure kernel N).real
            {ω_s : GenSample S A N | separationEvent (empKernel hN_pos ω_s) r γ ω} →
          1 - 3 * δ ≤ (genModelMeasure kernel N).real
            {ω_s : GenSample S A N |
              let πhat := optPolicy (empKernel hN_pos ω_s) r γ
              vecInfNorm (valueFn (empKernel hN_pos ω_s) r γ πhat -
                valueFn kernel r γ πhat) ≤
                6 * Real.sqrt (2 * Real.log (32 * (Fintype.card S : ℝ) *
                  (Fintype.card A : ℝ) / ((1 - γ) ^ 3 * ω * δ)) / ((N : ℝ) * (1 - γ) ^ 3)) ∧
              ∀ s : S, optValueFn kernel r γ s - valueFn kernel r γ πhat s ≤
                12 * Real.sqrt (2 * Real.log (32 * (Fintype.card S : ℝ) *
                  (Fintype.card A : ℝ) / ((1 - γ) ^ 3 * ω * δ)) /
                  ((N : ℝ) * (1 - γ) ^ 3))} := by
  refine ⟨3360, by norm_num, ?_⟩
  intro S A _ _ _ _ _ _ _ kernel r hr γ hγ0 hγ1 ω δ hω0 hω1 hδ0 N hN_pos hN hsep
  have h := lem_gap_separation_condition_of_bound kernel (M := 1) le_rfl (by norm_num)
    (fun p ↦ (hr p).1) (fun p ↦ (hr p).2) hγ0 hγ1 hω0 hω1 hδ0 hN_pos hN hsep
  refine h.trans_eq ?_
  congr 1; ext ω_s; simp only [Set.mem_ofPred_eq]
  have h12 : 2 * (6 * Real.sqrt (2 * Real.log (32 * (Fintype.card S : ℝ) *
      (Fintype.card A : ℝ) / ((1 - γ) ^ 3 * ω * δ)) / ((N : ℝ) * (1 - γ) ^ 3))) =
      12 * Real.sqrt (2 * Real.log (32 * (Fintype.card S : ℝ) *
      (Fintype.card A : ℝ) / ((1 - γ) ^ 3 * ω * δ)) / ((N : ℝ) * (1 - γ) ^ 3)) := by ring
  simp_rw [h12]

end GapSeparationGuarantees

end Papers.arxiv_2005_12900
end
