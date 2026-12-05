module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Govinda M. Kamath, Tavor Z. Baharav, Ilan
   Shomorony, "Adaptive Learning of Rank-One Models for Efficient Pairwise Sequence Alignment",
   arXiv:2011.04832 (v1), https://arxiv.org/abs/2011.04832. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_04832.ThresholdingBandit

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
# Thresholding Discrepancy Counterexamples, Row Averages, and Non-Vacuity (`arXiv:2011.04832v1`)

Companion analysis module to `Papers.arxiv_2011_04832.ThresholdingBandit` containing:
1. Compiled-source statement-discrepancy counterexamples for thresholding (`adaptivity.tex:161,
   176,186,196-198,207,230,238`, `app_spectral.tex:484-521`);
2. Row-average unbiasedness, pairwise swap tail, argmax recovery, and bias (Appendix H.1,
   Eqs. (42)–(43), `app_spectral.tex:560-614`);
3. A joint intended-domain non-vacuity witness for `repairedThreshAlg_correct_and_budget`
   (`n = 2 ^ 34`, nonconstant `u, v`), all proved under standard Lean axioms (`propext`,
   `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section
namespace Papers.arxiv_2011_04832
open Finset MeasureTheory ProbabilityTheory Set
open scoped NNReal

private lemma log_ge_one_of_four_le' {n : ℕ} (hn : 4 ≤ n) : 1 ≤ Real.log n := by
  have h := Real.log_le_log (by norm_num) (by exact_mod_cast hn : (4 : ℝ) ≤ n)
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat] at h
  linarith [Real.log_two_gt_d9]

private lemma prodBernoulli_mem' {n m : ℕ} {c C : ℝ} (hc0 : 0 < c) (hC1 : C < 1) {u : Fin n → ℝ}
    {v : Fin m → ℝ} (hu : ∀ i, u i ∈ Icc c C) (hv : ∀ j, v j ∈ Icc c C) (p : Fin n × Fin m) :
    u p.1 * v p.2 ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (hc0.le.trans (hu p.1).1) (hc0.le.trans (hv p.2).1),
    by nlinarith [(hu p.1).2, (hv p.2).2, hc0.le.trans (hu p.1).1, hc0.le.trans (hv p.2).1]⟩

private lemma isBoundedRankOneModel_of_mp_sub {n m nv : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {c C : ℝ} (hc0 : 0 < c) (hcC : c < C) (hC1 : C < 1)
    {u : Fin n → ℝ} {v_base : Fin nv → ℝ} (hu : ∀ i, u i ∈ Icc c C) (hv : ∀ j, v_base j ∈ Icc c C)
    (hm_le : m ≤ nv) {φ : Ω → (Fin n × Fin nv → ℝ)} (hφ : MeasurePreserving φ μ
      (Measure.pi fun p : Fin n × Fin nv ↦ bernoulliMeasure (1 : ℝ) 0
        ⟨u p.1 * v_base p.2, prodBernoulli_mem' hc0 hC1 hu hv p⟩)) :
    IsBoundedRankOneModel n m μ c C u (fun j : Fin m ↦ v_base (j.castLE hm_le))
      (fun ω ↦ Matrix.of fun i j ↦ φ ω (i, j.castLE hm_le)) := by
  rw [isBoundedRankOneModel_def, isRankOneBernoulliModel_def]
  have hmp s (hs : MeasurableSet s) := hφ.measure_preimage hs.nullMeasurableSet
  have hind_pull : iIndepFun (fun (p : Fin n × Fin nv) ω ↦ φ ω p) μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s t ht
    rw [show (⋂ p ∈ s, (fun ω ↦ φ ω p) ⁻¹' t p) =
        φ ⁻¹' (⋂ p ∈ s, (fun x : Fin n × Fin nv → ℝ ↦ x p) ⁻¹' t p) by ext ω; simp,
      hmp _ (s.measurableSet_biInter fun p hp ↦ (ht p hp).preimage (measurable_pi_apply p)),
      (iIndepFun_pi (X := fun (_ : Fin n × Fin nv) (x : ℝ) ↦ x)
        (fun _ ↦ aemeasurable_id) (μ := _)).measure_inter_preimage_eq_mul s ht]
    exact Finset.prod_congr rfl fun p hp ↦ (hmp _ ((ht p hp).preimage (measurable_pi_apply p))).symm
  refine ⟨hc0, hcC, hC1, hu, fun j ↦ hv _, inferInstance,
    fun i j ↦ (measurable_pi_apply (i, j.castLE hm_le)).comp hφ.measurable,
    hind_pull.precomp (g := fun p : Fin n × Fin m ↦ (p.1, p.2.castLE hm_le)) fun _ _ h ↦
      Prod.ext (Prod.ext_iff.mp h).1 (Fin.castLE_injective hm_le (Prod.ext_iff.mp h).2),
    fun i j ↦ ⟨_, ⟨((measurable_pi_apply _).comp hφ.measurable).aemeasurable,
      ((measurePreserving_eval _ (i, j.castLE hm_le)).comp hφ).map_eq⟩⟩⟩

private lemma spectralEstimate_cast_rows {n N m : ℕ} (hN : N = n) (vNorm : ℝ)
    (A : Matrix (Fin N) (Fin m) ℝ) (X : Matrix (Fin n) (Fin m) ℝ)
    (hAX : ∀ (k : Fin N) (j : Fin m), A k j = X (Fin.cast hN k) j)
    (k : Fin N) (i : Fin n) (hki : (k : ℕ) = i) :
    spectralEstimate vNorm A k = spectralEstimate vNorm X i := by
  subst hN; obtain rfl : k = i := Fin.ext hki
  have h : A = X := by ext a b; exact hAX a b
  rw [h]

private lemma fin_orderIso_self_eq {n : ℕ} (e : Fin n ≃o Fin n) (i : Fin n) : e i = i := by
  have h1 : i ≤ e i := e.strictMono.id_le i
  have h2 : e i ≤ i := by
    have hs := e.symm.strictMono.id_le (e i)
    rwa [id_eq, e.symm_apply_apply] at hs
  exact le_antisymm h2 h1

private lemma roundEstimate_univ {n m : ℕ} (vNorm : ℝ) (X : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin n) : roundEstimate (Finset.univ : Finset (Fin n)) vNorm X i =
      spectralEstimate vNorm X i := by
  let e : Fin n ≃o Fin n :=
    (Fin.castOrderIso (Finset.card_fin n).symm).trans
      (((Finset.univ : Finset (Fin n)).orderIsoOfFin rfl).trans
        { toFun := Subtype.val
          invFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl })
  have he (k : Fin (Finset.univ : Finset (Fin n)).card) :
      finsetElem Finset.univ k = Fin.cast (Finset.card_fin n) k := by
    have h0 := fin_orderIso_self_eq e (Fin.cast (Finset.card_fin n) k)
    change ((Finset.univ.orderIsoOfFin rfl) k).1 = Fin.cast (Finset.card_fin n) k at h0
    rw [finsetElem_def]; exact h0
  let k := ((Finset.univ : Finset (Fin n)).orderIsoOfFin rfl).symm ⟨i, Finset.mem_univ i⟩
  have hki : k.1 = i.1 := by
    have hk := congrArg Fin.val (he k)
    have ha := congrArg (fun x : Finset.univ ↦ x.1.1)
      ((Finset.univ.orderIsoOfFin rfl).apply_symm_apply ⟨i, Finset.mem_univ i⟩)
    rw [finsetElem_def] at hk; exact hk.symm.trans ha
  rw [roundEstimate_apply_mem Finset.univ _ _ (Finset.mem_univ i)]
  exact spectralEstimate_cast_rows (Finset.card_fin n) vNorm (submatrixRows Finset.univ X) X
    (fun a b ↦ by rw [submatrixRows_apply, he a]) k i hki

/-! ### 1. Thresholding Errata Counterexamples (`adaptivity.tex`, `app_spectral.tex`) -/
section ErrataCounterexamples

private lemma leadingRightSV_e0 {r : ℕ} (hr : 0 < r) (A : Matrix (Fin r) (Fin 4) ℝ)
    (hA : ∀ i j, A i j = if j = 0 then 1 else 0) : (leadingRightSV A).ofLp 0 = 1 := by
  let e0 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (fun j : Fin 4 ↦ if j = 0 then 1 else 0)
  have he0 : ‖e0‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by simp [e0, EuclideanSpace.norm_sq_eq])
  have hAe0 : ‖A.toEuclideanLin e0‖ = Real.sqrt r := (sq_eq_sq₀ (norm_nonneg _)
    (Real.sqrt_nonneg _)).mp (by
      simp [Real.sq_sqrt (Nat.cast_nonneg r), EuclideanSpace.norm_sq_eq, Matrix.mulVec,
        dotProduct, e0, hA])
  have hc i : A.mulVec (leadingRightSV A).ofLp i = (leadingRightSV A).ofLp 0 := by
    change ∑ j : Fin 4, A i j * (leadingRightSV A).ofLp j = _
    rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hA i j, hj]) (by simp)]; simp [hA]
  have hlin : Real.sqrt r ≤ ‖A.toEuclideanLin (leadingRightSV A)‖ :=
    (hAe0 ▸ (Matrix.norm_toEuclideanLin_le_spectralNorm A e0).trans_eq
      (by rw [he0, mul_one])).trans_eq (leadingRightSV_spectralNorm (by norm_num) fun i j ↦ by
        rw [hA]; split_ifs <;> norm_num).symm
  have hw0_sq : 1 ≤ ((leadingRightSV A).ofLp 0) ^ 2 := le_of_mul_le_mul_left (by
    simpa [Real.sq_sqrt (Nat.cast_nonneg r), EuclideanSpace.norm_sq_eq, hc, Real.norm_eq_abs,
      sq_abs] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hlin 2) (by positivity : (0 : ℝ) < r)
  have hnorm_sq : ∑ j : Fin 4, ((leadingRightSV A).ofLp j) ^ 2 = 1 := by
    simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using
      show ‖leadingRightSV A‖ ^ 2 = 1 by rw [leadingRightSV_norm (by norm_num), one_pow]
  nlinarith [leadingRightSV_nonneg A 0, le_antisymm (hnorm_sq ▸ Finset.single_le_sum
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0)) hw0_sq]

/-- Erratum counterexample (`adaptivity.tex:196-198`, `app_spectral.tex:504`): with clean-up
radius `C(t_C) = β - α`, a genuine bounded rank-one Bernoulli model exhibits a
positive-probability event where `u 0 = β + (β - α)/4 > β` and `|û_0 - u_0| = (β - α)/4`,
yet `û_0 = β` fails `û_0 - (β - α) > α`. -/
theorem thresh_cleanup_ci_erratum_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (c C α β : ℝ) (u : Fin 5 → ℝ)
      (v : Fin 4 → ℝ) (X : Ω → Matrix (Fin 5) (Fin 4) ℝ), 0 ≤ α ∧ α < β ∧ β ≤ 1 ∧
      u 0 = β + (β - α) / 4 ∧ IsBoundedRankOneModel 5 4 μ c C u v X ∧
      0 < μ.real {ω | let uhat := spectralEstimate ‖WithLp.toLp 2 v‖ (X ω) 0
        uhat = β ∧ |uhat - u 0| ≤ (β - α) / 2 ∧ |uhat - u 0| ≤ β - α ∧
        ¬ (α < uhat - (β - α))} := by
  let c₀ : ℝ := 1 / 4; let C₀ : ℝ := 4 / 5
  let u : Fin 5 → ℝ := fun _ ↦ 3 / 4; let v : Fin 4 → ℝ := fun _ ↦ 3 / 4
  let μi : (p : Fin 5 × Fin 4) → Measure ℝ := fun p ↦ bernoulliMeasure (1 : ℝ) 0
    ⟨u p.1 * v p.2, prodBernoulli_mem' (c := c₀) (C := C₀) (by norm_num [c₀]) (by norm_num [C₀])
      (fun _ ↦ by norm_num [u, c₀, C₀]) (fun _ ↦ by norm_num [v, c₀, C₀]) p⟩
  let μ := Measure.pi μi
  let X : ((Fin 5 × Fin 4) → ℝ) → Matrix (Fin 5) (Fin 4) ℝ :=
    fun ω ↦ Matrix.of fun i j ↦ ω (i, j)
  have hmod : IsBoundedRankOneModel 5 4 μ c₀ C₀ u v X :=
    isBoundedRankOneModel_of_mp_sub (by norm_num [c₀]) (by norm_num [c₀, C₀]) (by norm_num [C₀])
      (fun _ ↦ by norm_num [u, c₀, C₀]) (fun _ ↦ by norm_num [v, c₀, C₀]) le_rfl (.id μ)
  have _ := hmod.isRankOne.isProbabilityMeasure
  have hvnorm : ‖WithLp.toLp 2 v‖ = 3 / 2 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    (by simp [EuclideanSpace.norm_sq_eq, v]; norm_num)
  let s : Fin 5 × Fin 4 → Set ℝ := fun p ↦ if p.2 = 0 then {1} else {0}
  have hsub : univ.pi s ⊆ {ω | let uhat := spectralEstimate ‖WithLp.toLp 2 v‖ (X ω) 0
      uhat = 2 / 3 ∧ |uhat - u 0| ≤ (2 / 3 - 1 / 3) / 2 ∧ |uhat - u 0| ≤ 2 / 3 - 1 / 3 ∧
      ¬ (1 / 3 < uhat - (2 / 3 - 1 / 3))} := fun ω hω ↦ by
    have hrow i j : X ω i j = if j = 0 then 1 else 0 := by
      have hm := hω (i, j) (mem_univ _); dsimp [X, s] at hm ⊢; split_ifs at hm ⊢ <;> simpa using hm
    have hw0 := leadingRightSV_e0 (r := 5 - 5 / 2) (by norm_num) (rowSplitB 5 4 (X ω))
      fun i j ↦ by rw [rowSplitB_apply, hrow]
    have huhat : spectralEstimate ‖WithLp.toLp 2 v‖ (X ω) 0 = 2 / 3 := by
      rw [spectralEstimate_apply_lt _ _ (by norm_num), leadingRightSV_norm (by norm_num), one_mul,
        hvnorm, Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hrow 0 j, hj]) (by simp)]
      simp [hrow 0 0, hw0]
    dsimp only [mem_ofPred_eq]; rw [huhat]; refine ⟨rfl, ?_, ?_, ?_⟩ <;> norm_num [u]
  have hpi_pos : 0 < μ.real (univ.pi s) := by
    rw [measureReal_def, Measure.pi_pi μi s, ENNReal.toReal_prod]
    refine Finset.prod_pos fun ⟨i, j⟩ _ ↦ ?_; rw [← measureReal_def]; dsimp only [s]
    by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte]
    · rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton 1) rfl
        (by norm_num)]; change 0 < u i * v j; norm_num [u, v]
    · rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton 0)
        (by norm_num) rfl]; change 0 < 1 - u i * v j; norm_num [u, v]
  exact ⟨(Fin 5 × Fin 4) → ℝ, inferInstance, μ, c₀, C₀, 1 / 3, 2 / 3, u, v, X,
    by norm_num, by norm_num, by norm_num, by norm_num [u], hmod,
    hpi_pos.trans_le (measureReal_mono hsub (measure_ne_top _ _))⟩

/-- Erratum counterexample (`adaptivity.tex:238`, `app_spectral.tex:515-521`): for `α = 0.5`,
`β = 0.6`, `u_i = 0.9` (`Γ_i = 0.4`), `n ≥ 4`, and `0 < c < 1`, arm `i` can survive rounds
`0, 1, 2` (`Γ_i / 2 ≤ 2^{-r}`, `3 ≤ r_max`) and incur `t_0+t_1+t_2+t_3 > 32 log n / (C₄ Γ_i²)`. -/
theorem thresh_constant_32_erratum_counterexample {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hc0 : 0 < c) (_hc1 : c < 1) :
    let α : ℝ := 1 / 2; let β : ℝ := 3 / 5; let u_i : ℝ := 9 / 10
    let Γ_i : ℝ := threshDifficulty α β u_i
    Γ_i = 2 / 5 ∧ (∀ r : ℕ, r ≤ 2 → Γ_i / 2 ≤ (2 : ℝ) ^ (-(r : ℤ))) ∧
      3 ≤ threshMaxRound α β ∧ 32 * Real.log n / (constC4 c * Γ_i ^ 2) <
        ((threshRoundPulls c n 0 + threshRoundPulls c n 1 +
          threshRoundPulls c n 2 + threshRoundPulls c n 3 : ℕ) : ℝ) := by
  have hc4 := constC4_pos hc0; have hlog := log_ge_one_of_four_le' hn
  have hΓ : threshDifficulty (1 / 2) (3 / 5) (9 / 10) = 2 / 5 := by
    rw [threshDifficulty_of_gt (by norm_num)]; norm_num
  refine ⟨hΓ, fun r hr ↦ ?_, ?_, ?_⟩
  · rw [hΓ, zpow_neg, zpow_natCast, show (2 / 5 : ℝ) / 2 = 1 / 5 by norm_num,
      le_inv_comm₀ (by positivity) (by positivity)]
    linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr,
      show (1 / (1 / 5 : ℝ) : ℝ) = 5 by norm_num]
  · rw [threshMaxRound_def]; refine Nat.succ_le_succ ((Nat.le_floor_iff (by positivity)).mpr ?_)
    rw [le_div_iff₀ (Real.log_pos (by norm_num)),
      show ((3 - 1 : ℕ) : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (2 : ℕ)) by rw [Real.log_pow]]
    exact Real.log_le_log (by positivity) (by norm_num)
  · rw [hΓ]; let L := Real.log n / constC4 c; have hL : 0 < L := div_pos (by linarith) hc4
    have hle k : 48 * (4 : ℝ) ^ k * L ≤ threshRoundPulls c n k := by
      rw [threshRoundPulls_def]; exact (le_of_eq (by dsimp [L]; ring)).trans (Nat.le_ceil _)
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3; norm_num at h0 h1 h2 h3
    rw [show 32 * Real.log n / (constC4 c * (2 / 5 : ℝ) ^ 2) = 200 * L by
      dsimp [L]; field_simp [hc4.ne']; ring]; push_cast; linarith

/-- Erratum counterexample (`adaptivity.tex:161`): any `m ≤ 12 * log n / (C₄ * (β - α)²)`
strictly violates `lem:CI`'s uniform condition `eq:CI2` (`(3 log n + 2 log (m + n)) /
(((β - α) / 2)² * C₄) ≤ m`) whenever `4 ≤ n` and `4 ≤ m + n`, explaining the repaired factor
`24` in `nonadaptive_thresholding_prob`. -/
theorem nonadaptive_thresh_ci_erratum {n m : ℕ} {c α β : ℝ} (hc0 : 0 < c) (hαβ : α < β)
    (_hn : 4 ≤ n) (hmn4 : 4 ≤ m + n)
    (hm_le : (m : ℝ) ≤ 12 * Real.log n / (constC4 c * (β - α) ^ 2)) :
    (m : ℝ) < (3 * Real.log n + 2 * Real.log (m + n)) / (((β - α) / 2) ^ 2 * constC4 c) := by
  have hc4 := constC4_pos hc0; have hβα := sub_pos.mpr hαβ
  have hlog_mn : 0 < Real.log (m + n) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < m + n))
  have heq : 12 * Real.log n / (constC4 c * (β - α) ^ 2) =
      (3 * Real.log n) / (((β - α) / 2) ^ 2 * constC4 c) := by
    field_simp [hβα.ne', hc4.ne']; ring
  exact hm_le.trans_lt (heq ▸ div_lt_div_of_pos_right (by linarith) (by positivity))

/-- Discrepancy counterexample (`adaptivity.tex:176`, `app_spectral.tex:493`,
`README.md ## Formalization Notes`):
Algorithm 3's literal loop limit `r_max_lit = ⌈log₂(1 / (β - α))⌉ - 1` yields `r_max_lit = 0`
and `2^{-r_max_lit} = 1 ≥ (β - α) / 2` at `n = 2 ^ 34, α = 1/4, β = 3/4`. On a genuine
bounded rank-one Bernoulli model with nonconstant `u, v₀`, the round-`0` radius `2^0 = 1`
eliminates zero arms (`C_acc = ∅, C_rej = ∅, S₁ = univ`) with probability `≥ 1 - 1 / n² > 0`,
so the `if |S₁| < κ` break never triggers (`κ_lit < threshKappa ≤ S₁.card`). -/
theorem thresh_loop_rmax_erratum_counterexample :
    ∃ (n : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (c C α β : ℝ) (u : Fin n → ℝ) (v₀ : Fin (threshRoundPulls c n 0) → ℝ)
      (X₀ : Ω → Matrix (Fin n) (Fin (threshRoundPulls c n 0)) ℝ),
      4 ≤ n ∧ 0 ≤ α ∧ α < β ∧ β ≤ 1 ∧
      Real.sqrt (1200 * Real.log n / (constC4 c * n)) < β - α ∧
      Nat.ceil (Real.log (1 / (β - α)) / Real.log 2) - 1 = 0 ∧
      (β - α) / 2 ≤
        (2 : ℝ) ^ (-((Nat.ceil (Real.log (1 / (β - α)) / Real.log 2) - 1 : ℕ) : ℤ)) ∧
      IsBoundedRankOneModel n (threshRoundPulls c n 0) μ c C u v₀ X₀ ∧
      (∃ i₁ i₂, u i₁ ≠ u i₂) ∧ 0 < 1 - 1 / (n : ℝ) ^ 2 ∧
      1 - 1 / (n : ℝ) ^ 2 ≤ μ.real {ω |
        let vN := ‖WithLp.toLp 2 v₀‖
        let C_acc := Finset.univ.filter fun i : Fin n ↦
          α < roundEstimate Finset.univ vN (X₀ ω) i - (2 : ℝ) ^ (-(0 : ℤ))
        let C_rej := Finset.univ.filter fun i : Fin n ↦
          roundEstimate Finset.univ vN (X₀ ω) i + (2 : ℝ) ^ (-(0 : ℤ)) < β
        let S₁ := Finset.univ \ (C_acc ∪ C_rej)
        C_acc = ∅ ∧ C_rej = ∅ ∧ S₁ = Finset.univ ∧
          Nat.floor (12 * Real.log n / (constC4 c * (β - α) ^ 2)) < S₁.card ∧
          threshKappa c α β n ≤ S₁.card} := by
  let n : ℕ := 2 ^ 34; let c : ℝ := 1 / 2; let C : ℝ := 3 / 4
  let α : ℝ := 1 / 4; let β : ℝ := 3 / 4
  rcases (by norm_num [c, C, α, β, n] : 0 < c ∧ c < C ∧ C < 1 ∧ 0 ≤ α ∧ α < β ∧ β ≤ 1 ∧ 4 ≤ n)
    with ⟨hc0, hcC, hC1, hα0, hαβ, hβ1, hn⟩
  have hc4_val : constC4 c = 1 / 27648 := by
    rw [constC4_eq_of_le_one hc0.le (by norm_num [c])]; norm_num [c]
  have hgap : Real.sqrt (1200 * Real.log n / (constC4 c * n)) < β - α :=
    (Real.sqrt_lt' (by norm_num [α, β])).mpr (by
      have hlog_lt : Real.log (n : ℝ) < 34 := by
        rw [show (n : ℝ) = (2 : ℝ) ^ (34 : ℕ) by norm_num [n], Real.log_pow]
        push_cast; linarith [Real.log_two_lt_d9]
      have h1 : 1200 * Real.log (n : ℝ) / (constC4 c * n) <
          1200 * 34 / ((1 / 27648 : ℝ) * n) := by rw [hc4_val]; gcongr
      linarith [show 1200 * (34 : ℝ) / ((1 / 27648 : ℝ) * (2 ^ 34 : ℕ)) <
        (3 / 4 - 1 / 4 : ℝ) ^ 2 by norm_num])
  have hrmax0 : Nat.ceil (Real.log (1 / (β - α)) / Real.log 2) - 1 = 0 := by
    rw [show 1 / (β - α) = (2 : ℝ) by norm_num [α, β],
      div_self (Real.log_pos (by norm_num)).ne']; norm_num
  have hκn := threshKappa_le_n hc0 hαβ (by omega) hgap
  have ht0_le : threshRoundPulls c n 0 ≤ n :=
    (threshRoundPulls_le_threshKappa hc0 hαβ (by norm_num [α, β]) (Nat.zero_le _)).trans hκn
  have hm0 : 0 < threshRoundPulls c n 0 := by
    rw [threshRoundPulls_def, Nat.ceil_pos]; have := constC4_pos hc0
    have := log_ge_one_of_four_le' hn; positivity
  let u : Fin n → ℝ := fun i ↦ if i.1 = 0 then 11 / 20 else 1 / 2
  have hu : ∀ i, u i ∈ Icc c C := fun i ↦ by dsimp [u]; split_ifs <;> norm_num [c, C]
  let Ω := Fin n × Fin n → ℝ
  let μ : Measure Ω := Measure.pi fun p : Fin n × Fin n ↦
    bernoulliMeasure (1 : ℝ) 0 ⟨u p.1 * u p.2, prodBernoulli_mem' hc0 hC1 hu hu p⟩
  let v₀ : Fin (threshRoundPulls c n 0) → ℝ := fun j ↦ u (j.castLE ht0_le)
  let X₀ (ω : Ω) : Matrix (Fin n) (Fin (threshRoundPulls c n 0)) ℝ :=
    Matrix.of fun i j ↦ ω (i, j.castLE ht0_le)
  have hX0 : IsBoundedRankOneModel n (threshRoundPulls c n 0) μ c C u v₀ X₀ :=
    isBoundedRankOneModel_of_mp_sub hc0 hcC hC1 hu hu ht0_le (.id μ)
  have hlog := log_ge_one_of_four_le' hn
  have hlog_mn : 2 * Real.log ((threshRoundPulls c n 0 : ℝ) + n) ≤ 3 * Real.log n := by
    have hpow : (threshRoundPulls c n 0 + n) ^ 2 ≤ n ^ 3 :=
      calc (threshRoundPulls c n 0 + n) ^ 2 ≤ (2 * n) ^ 2 :=
            Nat.pow_le_pow_left (by omega) 2
        _ = 4 * n ^ 2 := by ring
        _ ≤ n * n ^ 2 := Nat.mul_le_mul_right _ hn
        _ = n ^ 3 := by ring
    have h := Real.log_le_log (by positivity) (by exact_mod_cast hpow :
      (((threshRoundPulls c n 0 + n : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ (3 : ℕ)))
    rw [Real.log_pow, Real.log_pow] at h; simpa [Nat.cast_add] using h
  have hcond : (3 * Real.log n + 2 * Real.log (threshRoundPulls c n 0 + n)) /
      ((1 / 2 : ℝ) ^ 2 * constC4 c) ≤ min (threshRoundPulls c n 0 : ℝ) n := by
    rw [min_eq_left (Nat.cast_le.mpr ht0_le)]
    refine (div_le_div_of_nonneg_right (show 3 * Real.log n + 2 * Real.log (threshRoundPulls c n 0 +
      n) ≤ 6 * Real.log n by linarith) (by positivity)).trans ?_
    rw [show 6 * Real.log n / ((1 / 2 : ℝ) ^ 2 * constC4 c) = 24 * Real.log n / constC4 c by
      field_simp [(constC4_pos hc0).ne']; ring]
    have h24 : 24 * Real.log n / constC4 c ≤ 48 * (4 : ℝ) ^ 0 * Real.log n / constC4 c := by
      rw [pow_zero, mul_one]
      exact div_le_div_of_nonneg_right (by linarith) (constC4_pos hc0).le
    rw [threshRoundPulls_def]; exact h24.trans (Nat.le_ceil _)
  have hci := spectralEstimate_ci_uniform hX0 (by omega) hm0 (by omega) (by norm_num) (by norm_num)
    hcond
  have hκ_lt : Nat.floor (12 * Real.log n / (constC4 c * (β - α) ^ 2)) < n := by
    have hc4 := constC4_pos hc0; have hβα := sub_pos.mpr hαβ
    have hlt_r : 12 * Real.log n / (constC4 c * (β - α) ^ 2) < (threshKappa c α β n : ℝ) := by
      rw [threshKappa_def]; refine lt_of_lt_of_le ?_ (Nat.le_ceil _)
      exact div_lt_div_of_pos_right (by linarith) (by positivity)
    exact by exact_mod_cast (Nat.floor_le (by positivity)).trans_lt (hlt_r.trans_le
      (Nat.cast_le.mpr hκn))
  have hprob_mono : μ.real {ω | ∀ i : Fin n,
      |spectralEstimate ‖WithLp.toLp 2 v₀‖ (X₀ ω) i - u i| ≤ 1 / 2} ≤
      μ.real {ω |
        let vN := ‖WithLp.toLp 2 v₀‖
        let C_acc := Finset.univ.filter fun i : Fin n ↦
          α < roundEstimate Finset.univ vN (X₀ ω) i - (2 : ℝ) ^ (-(0 : ℤ))
        let C_rej := Finset.univ.filter fun i : Fin n ↦
          roundEstimate Finset.univ vN (X₀ ω) i + (2 : ℝ) ^ (-(0 : ℤ)) < β
        let S₁ := Finset.univ \ (C_acc ∪ C_rej)
        C_acc = ∅ ∧ C_rej = ∅ ∧ S₁ = Finset.univ ∧
          Nat.floor (12 * Real.log n / (constC4 c * (β - α) ^ 2)) < S₁.card ∧
          threshKappa c α β n ≤ S₁.card} := by
    have _ := hX0.isRankOne.isProbabilityMeasure
    refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)
    dsimp only [mem_ofPred_eq] at hω ⊢
    have hacc : (Finset.univ.filter fun i : Fin n ↦
        α < roundEstimate Finset.univ ‖WithLp.toLp 2 v₀‖ (X₀ ω) i - (2 : ℝ) ^ (-(0 : ℤ))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro i _; rw [roundEstimate_univ]
      have hbd := (abs_sub_le_iff.mp (hω i)).1
      have hui : u i ≤ 11 / 20 := by dsimp [u]; split_ifs <;> norm_num
      norm_num [α]; linarith
    have hrej : (Finset.univ.filter fun i : Fin n ↦
        roundEstimate Finset.univ ‖WithLp.toLp 2 v₀‖ (X₀ ω) i + (2 : ℝ) ^ (-(0 : ℤ)) < β) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro i _; rw [roundEstimate_univ]
      have hbd := (abs_sub_le_iff.mp (hω i)).2
      have hui : 1 / 2 ≤ u i := by dsimp [u]; split_ifs <;> norm_num
      norm_num [β]; linarith
    have hs1 : Finset.univ \ (∅ ∪ ∅ : Finset (Fin n)) = Finset.univ := by simp
    rw [hacc, hrej, hs1, Finset.card_univ, Fintype.card_fin]
    exact ⟨rfl, rfl, rfl, hκ_lt, hκn⟩
  refine ⟨n, Ω, inferInstance, μ, c, C, α, β, u, v₀, X₀, hn, hα0, hαβ, hβ1, hgap, hrmax0,
    by rw [hrmax0]; norm_num [α, β], hX0, ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by norm_num [u]⟩,
    by norm_num [n], hci.trans hprob_mono⟩

/-- Discrepancy counterexample (`adaptivity.tex:176,186,207,230,238`, `app_spectral.tex:484-490`,
`README.md ## Formalization Notes`): under Theorem 3's literal `12` conditions (`hgap`,
`κ_lit = ⌊12 log n / (C₄ (β - α)²)⌋`, and `2 * (12 log n / (C₄ (β - α)²))²`), at
`n = 2 ^ 23, c = 1/2, C = 4/5, α = 1/10, β = 9/10` with nonconstant `u : Fin n → [c, C]`
(`Γ_i = β - α`), we have `√(12 log n / (C₄ n)) < β - α` and `κ_lit < n`, yet `n < t₀`,
`κ_lit < 12 log n / (C₄ (β - α)²) < t₀`, `n < t_C`, `κ_lit < t_C`, and round `0` alone exceeds
Theorem 3 Eq. (20). -/
theorem thresh_12_kappa_budget_erratum_counterexample :
    ∃ (n : ℕ) (hn : 4 ≤ n) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (c C α β : ℝ) (u : Fin n → ℝ) (v₀ : Fin (threshRoundPulls c n 0) → ℝ)
      (X₀ : Ω → Matrix (Fin n) (Fin (threshRoundPulls c n 0)) ℝ),
      0 ≤ α ∧ α < β ∧ β ≤ 1 ∧
      IsBoundedRankOneModel n (threshRoundPulls c n 0) μ c C u v₀ X₀ ∧
      (∃ i₁ i₂, u i₁ ≠ u i₂) ∧
      Real.sqrt (12 * Real.log n / (constC4 c * n)) < β - α ∧
      let κ_lit := Nat.floor (12 * Real.log n / (constC4 c * (β - α) ^ 2))
      κ_lit < n ∧ n < threshRoundPulls c n 0 ∧
      12 * Real.log n / (constC4 c * (β - α) ^ 2) < (threshRoundPulls c n 0 : ℝ) ∧
      κ_lit < threshRoundPulls c n 0 ∧
      n < threshCleanupPulls c α β n ∧ κ_lit < threshCleanupPulls c α β n ∧
      2 * (12 * Real.log n / (constC4 c * (β - α) ^ 2)) ^ 2 +
        ∑ ℓ ∈ Finset.Icc κ_lit (n - 1), 32 * Real.log n /
          (constC4 c * threshDifficultySorted α β u ⟨min ℓ (n - 1), by omega⟩ ^ 2) <
        ((n * threshRoundPulls c n 0 : ℕ) : ℝ) := by
  let n : ℕ := 2 ^ 23; let c : ℝ := 1 / 2; let C : ℝ := 4 / 5
  let α : ℝ := 1 / 10; let β : ℝ := 9 / 10
  rcases (by norm_num [c, C, α, β, n] : 0 < c ∧ c < C ∧ C < 1 ∧ 0 ≤ α ∧ α < β ∧ β ≤ 1 ∧ 4 ≤ n)
    with ⟨hc0, hcC, hC1, hα0, hαβ, hβ1, hn⟩
  have hc4_val : constC4 c = 1 / 27648 := by
    rw [constC4_eq_of_le_one hc0.le (by norm_num [c])]; norm_num [c]
  let L_lo : ℝ := 23 * (6931471803 / 10 ^ 10)
  let L_hi : ℝ := 23 * (6931471808 / 10 ^ 10)
  have hlog_eq : Real.log (n : ℝ) = 23 * Real.log 2 := by
    rw [show (n : ℝ) = (2 : ℝ) ^ (23 : ℕ) by norm_num [n], Real.log_pow]; push_cast; rfl
  have hlog_lo : L_lo < Real.log (n : ℝ) := by
    rw [hlog_eq]; dsimp [L_lo]; linarith [Real.log_two_gt_d9]
  have hlog_hi : Real.log (n : ℝ) < L_hi := by
    rw [hlog_eq]; dsimp [L_hi]; linarith [Real.log_two_lt_d9]
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith [show (0 : ℝ) < L_lo by norm_num [L_lo]]
  have hκ_eq : 12 * Real.log n / (constC4 c * (β - α) ^ 2) = 518400 * Real.log n := by
    rw [hc4_val]; norm_num [α, β]; ring
  have ht0_eq : 48 * (4 : ℝ) ^ 0 * Real.log n / constC4 c = 1327104 * Real.log n := by
    rw [hc4_val]; norm_num; ring
  have htC_eq : 24 * Real.log n / (constC4 c * (β - α) ^ 2) = 1036800 * Real.log n := by
    rw [hc4_val]; norm_num [α, β]; ring
  have h32_eq : 32 * Real.log n / (constC4 c * (β - α) ^ 2) = 1382400 * Real.log n := by
    rw [hc4_val]; norm_num [α, β]; ring
  have hgap : Real.sqrt (12 * Real.log n / (constC4 c * n)) < β - α :=
    (Real.sqrt_lt' (by norm_num [α, β])).mpr (by
      rw [hc4_val]
      have h1 : 12 * Real.log (n : ℝ) / ((1 / 27648 : ℝ) * n) <
          12 * L_hi / ((1 / 27648 : ℝ) * n) := by gcongr
      linarith [show 12 * L_hi / ((1 / 27648 : ℝ) * (2 ^ 23 : ℕ)) < (9 / 10 - 1 / 10 : ℝ) ^ 2 by
        norm_num [L_hi]])
  have hκ_lt_n : Nat.floor (12 * Real.log n / (constC4 c * (β - α) ^ 2)) < n := by
    have hlt : (Nat.floor (12 * Real.log n / (constC4 c * (β - α) ^ 2)) : ℝ) < n :=
      (Nat.floor_le (by rw [hκ_eq]; positivity)).trans_lt (by
        rw [hκ_eq]; linarith [show 518400 * L_hi < (n : ℝ) by norm_num [L_hi, n]])
    exact_mod_cast hlt
  have ht0_le : 1327104 * Real.log n ≤ (threshRoundPulls c n 0 : ℝ) := by
    rw [threshRoundPulls_def, ← ht0_eq]; exact Nat.le_ceil _
  have hn_lt_t0 : n < threshRoundPulls c n 0 := by
    have : (n : ℝ) < (threshRoundPulls c n 0 : ℝ) := by
      linarith [show (n : ℝ) < 1327104 * L_lo by norm_num [L_lo, n]]
    exact_mod_cast this
  have hκr_lt_t0 : 12 * Real.log n / (constC4 c * (β - α) ^ 2) < (threshRoundPulls c n 0 : ℝ) := by
    rw [hκ_eq]; linarith
  have hκ_lt_t0 : Nat.floor (12 * Real.log n / (constC4 c * (β - α) ^ 2)) <
      threshRoundPulls c n 0 := by
    have h1 : (Nat.floor (12 * Real.log n / (constC4 c * (β - α) ^ 2)) : ℝ) <
        threshRoundPulls c n 0 :=
      (Nat.floor_le (by rw [hκ_eq]; positivity)).trans_lt hκr_lt_t0
    exact_mod_cast h1
  have htC_le : 1036800 * Real.log n ≤ (threshCleanupPulls c α β n : ℝ) := by
    rw [threshCleanupPulls_def, ← htC_eq]; exact Nat.le_ceil _
  have hn_lt_tC : n < threshCleanupPulls c α β n := by
    have : (n : ℝ) < (threshCleanupPulls c α β n : ℝ) := by
      linarith [show (n : ℝ) < 1036800 * L_lo by norm_num [L_lo, n]]
    exact_mod_cast this
  have hκ_lt_tC : Nat.floor (12 * Real.log n / (constC4 c * (β - α) ^ 2)) <
      threshCleanupPulls c α β n := hκ_lt_n.trans hn_lt_tC
  let u : Fin n → ℝ := fun i ↦ if i.1 = 0 then 4 / 5 else 1 / 2
  have hu : ∀ i, u i ∈ Icc c C := fun i ↦ by dsimp [u]; split_ifs <;> norm_num [c, C]
  let v₀ : Fin (threshRoundPulls c n 0) → ℝ := fun j ↦ if j.1 = 0 then 4 / 5 else 1 / 2
  have hv₀ : ∀ j, v₀ j ∈ Icc c C := fun j ↦ by dsimp [v₀]; split_ifs <;> norm_num [c, C]
  let Ω := Fin n × Fin (threshRoundPulls c n 0) → ℝ
  let μ : Measure Ω := Measure.pi fun p : Fin n × Fin (threshRoundPulls c n 0) ↦
    bernoulliMeasure (1 : ℝ) 0 ⟨u p.1 * v₀ p.2, prodBernoulli_mem' hc0 hC1 hu hv₀ p⟩
  let X₀ (ω : Ω) : Matrix (Fin n) (Fin (threshRoundPulls c n 0)) ℝ :=
    Matrix.of fun i j ↦ ω (i, j)
  have hX0 : IsBoundedRankOneModel n (threshRoundPulls c n 0) μ c C u v₀ X₀ :=
    isBoundedRankOneModel_of_mp_sub hc0 hcC hC1 hu hv₀ le_rfl (.id μ)
  have hγ_eq (ℓ : Fin n) : threshDifficultySorted α β u ℓ = β - α := by
    rw [threshDifficultySorted_def]
    have hm := hu (threshOrder α β u ℓ)
    dsimp only [c, C, α, β] at hm ⊢
    exact threshDifficulty_of_mem_Icc (by linarith [hm.1]) (by linarith [hm.2])
  have hbudget : 2 * (12 * Real.log n / (constC4 c * (β - α) ^ 2)) ^ 2 +
      ∑ ℓ ∈ Finset.Icc (Nat.floor (12 * Real.log n / (constC4 c * (β - α) ^ 2))) (n - 1),
        32 * Real.log n / (constC4 c * threshDifficultySorted α β u ⟨min ℓ (n - 1), by omega⟩ ^ 2) <
      ((n * threshRoundPulls c n 0 : ℕ) : ℝ) := by
    let κ_lit := Nat.floor (12 * Real.log n / (constC4 c * (β - α) ^ 2))
    change 2 * (12 * Real.log n / (constC4 c * (β - α) ^ 2)) ^ 2 +
        ∑ ℓ ∈ Finset.Icc κ_lit (n - 1), 32 * Real.log n /
          (constC4 c * threshDifficultySorted α β u ⟨min ℓ (n - 1), by omega⟩ ^ 2) <
      ((n * threshRoundPulls c n 0 : ℕ) : ℝ)
    simp_rw [hγ_eq, h32_eq]
    rw [Finset.sum_const, Nat.card_Icc, show n - 1 + 1 - κ_lit = n - κ_lit by omega, nsmul_eq_mul,
      Nat.cast_sub hκ_lt_n.le]
    have hκ_lb : 518400 * L_lo - 1 < (κ_lit : ℝ) := by
      have hfl := Nat.lt_floor_add_one (12 * Real.log n / (constC4 c * (β - α) ^ 2))
      change 12 * Real.log n / (constC4 c * (β - α) ^ 2) < (κ_lit : ℝ) + 1 at hfl
      rw [hκ_eq] at hfl; linarith
    have hsum_le : ((n : ℝ) - (κ_lit : ℝ)) * (1382400 * Real.log n) ≤
        ((n : ℝ) + 1 - 518400 * L_lo) * (1382400 * L_hi) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num [L_lo, n])
    have hsq_le : 2 * (12 * Real.log n / (constC4 c * (β - α) ^ 2)) ^ 2 ≤
        2 * (518400 * L_hi) ^ 2 := by
      rw [hκ_eq]; have : (0 : ℝ) ≤ 518400 * Real.log n := by positivity
      nlinarith
    have hrhs_ge : (n : ℝ) * (1327104 * L_lo) ≤ ((n * threshRoundPulls c n 0 : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)).trans
        (mul_le_mul_of_nonneg_left ht0_le (Nat.cast_nonneg n))
    have hnum : 2 * (518400 * L_hi) ^ 2 + ((n : ℝ) + 1 - 518400 * L_lo) * (1382400 * L_hi) <
        (n : ℝ) * (1327104 * L_lo) := by norm_num [L_lo, L_hi, n]
    exact (add_le_add hsq_le hsum_le).trans_lt (hnum.trans_le hrhs_ge)
  exact ⟨n, hn, Ω, inferInstance, μ, c, C, α, β, u, v₀, X₀, hα0, hαβ, hβ1, hX0,
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by norm_num [u]⟩, hgap, hκ_lt_n, hn_lt_t0, hκr_lt_t0, hκ_lt_t0,
    hn_lt_tC, hκ_lt_tC, hbudget⟩
end ErrataCounterexamples

/-! ### 2. Row Averages (`app_spectral.tex:560-604`) -/
section RowAverages
/-- Row-average estimator `û_i^(m) = (1 / m) * ∑ j, X_{i, j}` (`app_spectral.tex:570-573`). -/
def rowAvgEstimate {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) : ℝ :=
  (m : ℝ)⁻¹ * ∑ j : Fin m, X i j
lemma rowAvgEstimate_def {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) :
    rowAvgEstimate X i = (m : ℝ)⁻¹ * ∑ j : Fin m, X i j := by unfold rowAvgEstimate; rfl
@[simp] lemma rowAvgEstimate_apply {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) :
    rowAvgEstimate X i = (m : ℝ)⁻¹ * ∑ j : Fin m, X i j := rowAvgEstimate_def X i

private lemma integrable_entry_of_rankOne {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hX : IsRankOneBernoulliModel n m μ u v X) (i : Fin n) (j : Fin m) :
    Integrable (fun ω ↦ X ω i j) μ :=
  have _ := hX.isProbabilityMeasure
  Integrable.of_bound (hX.measurable_entry i j).aestronglyMeasurable 1 (by
    filter_upwards [hX.ae_nonneg, hX.ae_le_one] with ω h0 h1
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 i j)]; exact h1 i j)

/-- Expectation of the row-average estimator (`app_spectral.tex:570-573`): equals `v̄ * u_i`. -/
theorem rowAvgEstimate_integral_eq {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hX : IsRankOneBernoulliModel n m μ u v X) (i : Fin n) :
    ∫ ω, rowAvgEstimate (X ω) i ∂μ = ((m : ℝ)⁻¹ * ∑ j : Fin m, v j) * u i := by
  simp_rw [rowAvgEstimate_apply, integral_const_mul]
  rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_entry_of_rankOne hX i j]
  simp_rw [hX.integral_entry i, ← Finset.mul_sum]; ring

/-- Expectation of row-average differences (`app_spectral.tex:578-581`). -/
theorem rowAvgEstimate_diff_integral_eq {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hX : IsRankOneBernoulliModel n m μ u v X) (i k : Fin n) :
    ∫ ω, (rowAvgEstimate (X ω) i - rowAvgEstimate (X ω) k) ∂μ =
      ((m : ℝ)⁻¹ * ∑ j : Fin m, v j) * (u i - u k) := by
  have hint r : Integrable (fun ω ↦ rowAvgEstimate (X ω) r) μ := by
    simp_rw [rowAvgEstimate_apply]
    exact (integrable_finsetSum Finset.univ fun j _ ↦
      integrable_entry_of_rankOne hX r j).const_mul _
  rw [integral_sub (hint i) (hint k), rowAvgEstimate_integral_eq hX i,
    rowAvgEstimate_integral_eq hX k]; ring

private lemma rankOne_entry_subG {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hX : IsRankOneBernoulliModel n m μ u v X) (r : Fin n) (j : Fin m) :
    HasSubgaussianMGF (fun ω ↦ X ω r j - u r * v j) ((1 / 2 : ℝ≥0) ^ 2) μ :=
  have _ := hX.isProbabilityMeasure
  by simpa [show ‖(1 - u r * v j) - -(u r * v j)‖₊ = (1 : ℝ≥0) by
      rw [show (1 - u r * v j) - -(u r * v j) = (1 : ℝ) by ring, nnNorm_one], one_div] using
    hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (a := -(u r * v j)) (b := 1 - u r * v j)
      ((hX.measurable_entry r j).sub_const _).aemeasurable (by
        filter_upwards [hX.ae_nonneg, hX.ae_le_one] with ω h0 h1
        exact ⟨by linarith [h0 r j], by linarith [h1 r j]⟩) (hX.integral_sub_mean r j)

/-- Pairwise swap tail bound for row averages (`app_spectral.tex:585-590`). -/
theorem rowAvgEstimate_swap_prob {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hX : IsRankOneBernoulliModel n m μ u v X) (hm : 0 < m) (hv : ∀ j, 0 ≤ v j)
    {i k : Fin n} (huk : u k < u i) :
    μ.real {ω | rowAvgEstimate (X ω) i ≤ rowAvgEstimate (X ω) k} ≤
      2 * Real.exp (-(m : ℝ) * ((m : ℝ)⁻¹ * ∑ j : Fin m, v j) ^ 2 * (u k - u i) ^ 2 / 4) := by
  have _ := hX.isProbabilityMeasure; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let vbar := (m : ℝ)⁻¹ * ∑ j : Fin m, v j; let t := (m : ℝ) * vbar * (u i - u k) / 2
  have hvbar : 0 ≤ vbar := mul_nonneg (inv_nonneg.mpr hm_pos.le) (Finset.sum_nonneg fun j _ ↦ hv j)
  have ht : 0 ≤ t := by positivity
  let Yi j ω := -(X ω i j - u i * v j); let Yk j ω := X ω k j - u k * v j
  have hind r : iIndepFun (fun j ω ↦ X ω r j) μ := hX.iIndepFun.precomp
    (g := fun j : Fin m ↦ (r, j)) fun _ _ h ↦ by simpa using congrArg Prod.snd h
  have htail {Z : Fin m → Ω → ℝ} (hZi : iIndepFun Z μ)
      (hZg : ∀ j, HasSubgaussianMGF (Z j) ((1 / 2 : ℝ≥0) ^ 2) μ) :
      μ.real {ω | t ≤ ∑ j : Fin m, Z j ω} ≤ Real.exp (-(m : ℝ) * vbar ^ 2 * (u k - u i) ^ 2 / 4) :=
    (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZi (fun j _ ↦ hZg j) ht).trans
      (Real.exp_le_exp.mpr (by
        rw [show ((∑ _ : Fin m, ((1 / 2 : ℝ≥0) ^ 2 : ℝ≥0) : ℝ≥0) : ℝ) = (m : ℝ) / 4 by
            push_cast; simp [Finset.sum_const, nsmul_eq_mul]; ring,
          show -t ^ 2 / (2 * ((m : ℝ) / 4)) = -(m : ℝ) * vbar ^ 2 * (u k - u i) ^ 2 / 2 by
            dsimp [t]; field_simp [hm_pos.ne']; ring]
        linarith [show 0 ≤ (m : ℝ) * vbar ^ 2 * (u k - u i) ^ 2 by positivity]))
  have hti : μ.real {ω | t ≤ ∑ j : Fin m, Yi j ω} ≤ _ := htail ((hind i).comp
    (fun j x ↦ -(x - u i * v j)) fun _ ↦ by fun_prop) fun j ↦ (rankOne_entry_subG hX i j).neg
  have htk : μ.real {ω | t ≤ ∑ j : Fin m, Yk j ω} ≤ _ := htail ((hind k).comp
    (fun j x ↦ x - u k * v j) fun _ ↦ by fun_prop) fun j ↦ rankOne_entry_subG hX k j
  have hsub : {ω | rowAvgEstimate (X ω) i ≤ rowAvgEstimate (X ω) k} ⊆
      {ω | t ≤ ∑ j : Fin m, Yi j ω} ∪ {ω | t ≤ ∑ j : Fin m, Yk j ω} := fun ω hω ↦ by
    rw [mem_ofPred_eq, rowAvgEstimate_apply, rowAvgEstimate_apply] at hω
    have hsum_le := le_of_mul_le_mul_left hω (inv_pos.mpr hm_pos)
    have hid : ∑ j : Fin m, Yi j ω + ∑ j : Fin m, Yk j ω =
        (∑ j : Fin m, X ω k j - ∑ j : Fin m, X ω i j) + 2 * t := by
      simp_rw [← Finset.sum_add_distrib, show ∀ j, Yi j ω + Yk j ω =
        (X ω k j - X ω i j) + (u i - u k) * v j by intro j; dsimp [Yi, Yk]; ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1; dsimp [t, vbar]; field_simp [hm_pos.ne']
    by_contra hnot; simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot; linarith
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (by linarith))

/-- Uniform argmax recovery probability via row averages (`app_spectral.tex:595-598`). -/
theorem rowAvgEstimate_argmax_prob {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hX : IsRankOneBernoulliModel n m μ u v X) (hm : 0 < m) (hv : ∀ j, 0 ≤ v j)
    (hvbar : 0 < (m : ℝ)⁻¹ * ∑ j : Fin m, v j) (iStar : Fin n) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hgap : ∀ k : Fin n, k ≠ iStar → u k + ε ≤ u iStar)
    (hm_ge : 4 * Real.log (2 * n / δ) / (((m : ℝ)⁻¹ * ∑ j : Fin m, v j) ^ 2 * ε ^ 2) ≤ m) :
    1 - δ ≤ μ.real {ω | ∀ k : Fin n, k ≠ iStar →
      rowAvgEstimate (X ω) k < rowAvgEstimate (X ω) iStar} := by
  have _ := hX.isProbabilityMeasure; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos iStar)
  let vbar := (m : ℝ)⁻¹ * ∑ j : Fin m, v j
  let B (k : Fin n) : Set Ω := {ω | rowAvgEstimate (X ω) iStar ≤ rowAvgEstimate (X ω) k}
  have hmeas r : Measurable (fun ω ↦ rowAvgEstimate (X ω) r) := by
    simp_rw [rowAvgEstimate_apply]
    exact (Finset.measurable_sum Finset.univ fun j _ ↦ hX.measurable_entry r j).const_mul _
  have hk_le k (hk : k ≠ iStar) : μ.real (B k) ≤ δ / n := by
    have h1 := (div_le_iff₀ (mul_pos (sq_pos_of_pos hvbar) (sq_pos_of_pos hε))).mp hm_ge
    have h2 := mul_le_mul_of_nonneg_left (by nlinarith [hgap k hk] : ε ^ 2 ≤ (u k - u iStar) ^ 2)
      (by positivity : 0 ≤ (m : ℝ) * vbar ^ 2)
    have hbe := (rowAvgEstimate_swap_prob hX hm hv (by linarith [hgap k hk])).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith :
        -(m : ℝ) * vbar ^ 2 * (u k - u iStar) ^ 2 / 4 ≤ -Real.log (2 * n / δ))) zero_le_two)
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at hbe
    exact hbe.trans_eq (by field_simp [hn_pos.ne'])
  have hU_le : μ.real (⋃ k ∈ Finset.univ.erase iStar, B k) ≤ δ :=
    (measureReal_biUnion_finset_le _ B).trans ((Finset.sum_le_sum fun k hk ↦
      hk_le k (Finset.mem_erase.mp hk).1).trans (by
      have hcard : ((Finset.univ.erase iStar).card : ℝ) ≤ n := by
        exact_mod_cast Finset.card_erase_le.trans (Finset.card_fin n).le
      rw [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq
        (mul_div_cancel₀ δ hn_pos.ne')))
  have hprob := probReal_compl_eq_one_sub (μ := μ) (s := ⋃ k ∈ Finset.univ.erase iStar, B k)
    (MeasurableSet.biUnion (Finset.countable_toSet _)
      fun k _ ↦ measurableSet_le (hmeas iStar) (hmeas k))
  rw [show (⋃ k ∈ Finset.univ.erase iStar, B k)ᶜ = {ω | ∀ k : Fin n, k ≠ iStar →
    rowAvgEstimate (X ω) k < rowAvgEstimate (X ω) iStar} by ext ω; simp [B, not_le]] at hprob
  linarith

/-- Bias of row averages (`app_spectral.tex:566, 602`): under `IsBoundedRankOneModel`, the
expected row average is strictly below `u_i` (at most `C * u_i`), avoiding direct thresholding. -/
theorem rowAvgEstimate_biased {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c C : ℝ} {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hX : IsBoundedRankOneModel n m μ c C u v X) (hm : 0 < m) (i : Fin n) :
    ∫ ω, rowAvgEstimate (X ω) i ∂μ ≤ C * u i ∧ ∫ ω, rowAvgEstimate (X ω) i ∂μ < u i := by
  rw [rowAvgEstimate_integral_eq hX.isRankOne i]
  have hvbar : (m : ℝ)⁻¹ * ∑ j : Fin m, v j ≤ C := by
    rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr hm)]
    exact (Finset.sum_le_sum fun j _ ↦ (hX.v_mem j).2).trans_eq (by simp [mul_comm])
  have hu_pos : 0 < u i := hX.c_pos.trans_le (hX.u_mem i).1
  exact ⟨mul_le_mul_of_nonneg_right hvbar hu_pos.le,
    (mul_le_mul_of_nonneg_right hvbar hu_pos.le).trans_lt
      (mul_lt_of_lt_one_left hu_pos hX.C_lt_one)⟩
end RowAverages

/-! ### 3. Joint Non-Vacuity Witness -/
section NonVacuity
private lemma iIndepFun_option_prod {Ω₁ Ω₂ ι : Type*} {γ : Option ι → Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [∀ k, MeasurableSpace (γ k)]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f : (r : ι) → Ω₁ → γ (some r)} (hf_m : ∀ r, Measurable (f r)) (hf_ind : iIndepFun f μ₁)
    {g : Ω₂ → γ none} (hg_m : Measurable g) :
    iIndepFun (β := γ) (fun k ω ↦ match k with | some r => f r ω.1 | none => g ω.2)
      (μ₁.prod μ₂) := by
  classical
  let fn : (k : Option ι) → Ω₁ × Ω₂ → γ k := fun k ω ↦
    match k with | some r => f r ω.1 | none => g ω.2
  rw [show (fun k ω ↦ match k with | some r => f r ω.1 | none => g ω.2) = fn from rfl,
    iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s t ht
  let A (r : ι) := f r ⁻¹' t (some r); let s' := s.preimage some (Option.some_injective ι).injOn
  have hfst r (hr : r ∈ s') : (μ₁.prod μ₂) (fn (some r) ⁻¹' t (some r)) = μ₁ (A r) :=
    measurePreserving_fst.measure_preimage
      ((ht (some r) (Finset.mem_preimage.mp hr)).preimage (hf_m r)).nullMeasurableSet
  have hpi := hf_ind.measure_inter_preimage_eq_mul s' fun r hr ↦ ht _ (Finset.mem_preimage.mp hr)
  let B : Set Ω₂ := if none ∈ s then g ⁻¹' t none else univ
  have hi : (⋂ k ∈ s, fn k ⁻¹' t k) = (⋂ r ∈ s', A r) ×ˢ B := by
    ext ⟨x, y⟩; by_cases hn : none ∈ s <;> simp [B, hn, s', A, fn, Option.forall, and_comm]
  have hrest : ∏ r ∈ s', μ₁ (A r) = ∏ r ∈ s', (μ₁.prod μ₂) (fn (some r) ⁻¹' t (some r)) :=
    Finset.prod_congr rfl fun r hr ↦ (hfst r hr).symm
  rw [hi, Measure.prod_prod, hpi, hrest]; by_cases hn : none ∈ s
  · have hs : s = insert none (s'.image some) := by ext k; cases k <;> simp [s', hn]
    have hsnd : (μ₁.prod μ₂) (fn none ⁻¹' t none) = μ₂ B := by
      rw [show B = g ⁻¹' t none by simp [B, hn]]
      exact measurePreserving_snd.measure_preimage ((ht none hn).preimage hg_m).nullMeasurableSet
    conv_rhs => rw [hs, Finset.prod_insert (by simp),
      Finset.prod_image (fun _ _ _ _ h ↦ Option.some_injective ι h)]
    rw [mul_comm, ← hsnd]
  · have hs : s = s'.image some := by ext k; cases k <;> simp [s', hn]
    simp only [B, hn, ↓reduceIte, measure_univ, mul_one]
    conv_rhs => rw [hs, Finset.prod_image (fun _ _ _ _ h ↦ Option.some_injective ι h)]

/-- Joint non-vacuity witness inhabiting all hypotheses of
`repairedThreshAlg_correct_and_budget` simultaneously on `n = 2 ^ 34` with nonconstant `u, v`. -/
theorem repairedThreshAlg_nonvacuous_witness :
    ∃ (n : ℕ) (hn : 4 ≤ n) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (c C α β : ℝ) (u : Fin n → ℝ)
      (v_round : (r : Fin (threshMaxRound α β + 1)) → Fin (threshRoundPulls c n r.1) → ℝ)
      (X_round : (r : Fin (threshMaxRound α β + 1)) →
        Ω → Matrix (Fin n) (Fin (threshRoundPulls c n r.1)) ℝ)
      (v_clean : Fin (threshCleanupPulls c α β n) → ℝ)
      (X_clean : Ω → Matrix (Fin n) (Fin (threshCleanupPulls c α β n)) ℝ),
      0 ≤ α ∧ α < β ∧ β ≤ 1 ∧
      Real.sqrt (1200 * Real.log n / (constC4 c * n)) < β - α ∧
      (∀ r : Fin (threshMaxRound α β + 1),
        IsBoundedRankOneModel n (threshRoundPulls c n r.1) μ c C u (v_round r) (X_round r)) ∧
      IsBoundedRankOneModel n (threshCleanupPulls c α β n) μ c C u v_clean X_clean ∧
      iIndepFun (β := fun k : Option (Fin (threshMaxRound α β + 1)) ↦ Matrix (Fin n)
        (Fin (Option.elim k (threshCleanupPulls c α β n) (fun r ↦ threshRoundPulls c n r.1))) ℝ)
        (fun k ω ↦ match k with | some r => X_round r ω | none => X_clean ω) μ ∧
      (∃ i₁ i₂, u i₁ ≠ u i₂) ∧
      1 - 2 / (n : ℝ) ≤ μ.real {ω |
        let res :=
          repairedThreshRun n c α β (fun r ↦ ‖WithLp.toLp 2 (v_round r)‖)
            (fun r ↦ X_round r ω) ‖WithLp.toLp 2 v_clean‖ (X_clean ω)
        {i : Fin n | β < u i} ⊆ (res.1 : Set (Fin n)) ∧
          (res.1 : Set (Fin n)) ⊆ {i : Fin n | α < u i} ∧
          (res.2 : ℝ) ≤ 2 * (1200 * Real.log n / (constC4 c * (β - α) ^ 2)) ^ 2 +
            ∑ ℓ ∈ Finset.Icc (threshKappa c α β n) (n - 1), 1050 * Real.log n /
              (constC4 c * threshDifficultySorted α β u ⟨min ℓ (n - 1), by omega⟩ ^ 2)} := by
  let n : ℕ := 2 ^ 34; let c : ℝ := 1 / 2; let C : ℝ := 3 / 4
  let α : ℝ := 1 / 4; let β : ℝ := 3 / 4
  rcases (by norm_num [c, C, α, β, n] : 0 < c ∧ c < C ∧ C < 1 ∧ 0 ≤ α ∧ α < β ∧ β ≤ 1 ∧ 4 ≤ n)
    with ⟨hc0, hcC, hC1, hα0, hαβ, hβ1, hn⟩
  have hgap : Real.sqrt (1200 * Real.log n / (constC4 c * n)) < β - α :=
    (Real.sqrt_lt' (by norm_num [α, β])).mpr (by
      have hc4_val : constC4 c = 1 / 27648 := by
        rw [constC4_eq_of_le_one hc0.le (by norm_num [c])]; norm_num [c]
      have hlog_lt : Real.log (n : ℝ) < 34 := by
        rw [show (n : ℝ) = (2 : ℝ) ^ (34 : ℕ) by norm_num [n], Real.log_pow]
        push_cast; linarith [Real.log_two_lt_d9]
      have h1 : 1200 * Real.log (n : ℝ) / (constC4 c * n) <
          1200 * 34 / ((1 / 27648 : ℝ) * n) := by rw [hc4_val]; gcongr
      linarith [show 1200 * (34 : ℝ) / ((1 / 27648 : ℝ) * (2 ^ 34 : ℕ)) <
        (3 / 4 - 1 / 4 : ℝ) ^ 2 by norm_num])
  have hκn := threshKappa_le_n hc0 hαβ (by omega) hgap
  have ht_r_le (r : Fin (threshMaxRound α β + 1)) : threshRoundPulls c n r.1 ≤ n :=
    (threshRoundPulls_le_threshKappa hc0 hαβ (by norm_num [α, β])
      (Nat.lt_succ_iff.mp r.2)).trans hκn
  have ht_C_le : threshCleanupPulls c α β n ≤ n :=
    (threshCleanupPulls_le_threshKappa hc0 hαβ hn).trans hκn
  let u : Fin n → ℝ := fun i ↦ if i.1 = 0 then 3 / 4 else 1 / 2
  have hu : ∀ i, u i ∈ Icc c C := fun i ↦ by dsimp [u]; split_ifs <;> norm_num [c, C]
  let μ_mat : Measure (Fin n × Fin n → ℝ) := Measure.pi fun p : Fin n × Fin n ↦
    bernoulliMeasure (1 : ℝ) 0 ⟨u p.1 * u p.2, prodBernoulli_mem' hc0 hC1 hu hu p⟩
  let Ω := (Fin (threshMaxRound α β + 1) → Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ)
  let μ : Measure Ω := (Measure.pi fun (_ : Fin (threshMaxRound α β + 1)) ↦ μ_mat).prod μ_mat
  let v_round (r : Fin (threshMaxRound α β + 1)) (j : Fin (threshRoundPulls c n r.1)) : ℝ :=
    u (j.castLE (ht_r_le r))
  let v_clean (j : Fin (threshCleanupPulls c α β n)) : ℝ := u (j.castLE ht_C_le)
  let X_round (r : Fin (threshMaxRound α β + 1)) (ω : Ω) :
      Matrix (Fin n) (Fin (threshRoundPulls c n r.1)) ℝ :=
    Matrix.of fun i j ↦ ω.1 r (i, j.castLE (ht_r_le r))
  let X_clean (ω : Ω) : Matrix (Fin n) (Fin (threshCleanupPulls c α β n)) ℝ :=
    Matrix.of fun i j ↦ ω.2 (i, j.castLE ht_C_le)
  have hX_round (r : Fin (threshMaxRound α β + 1)) :
      IsBoundedRankOneModel n (threshRoundPulls c n r.1) μ c C u (v_round r) (X_round r) :=
    isBoundedRankOneModel_of_mp_sub hc0 hcC hC1 hu hu (ht_r_le r)
      ((measurePreserving_eval (fun _ : Fin (threshMaxRound α β + 1) ↦ μ_mat) r).comp
        (measurePreserving_fst (ν := μ_mat)))
  have hX_clean : IsBoundedRankOneModel n (threshCleanupPulls c α β n) μ c C u v_clean X_clean :=
    isBoundedRankOneModel_of_mp_sub hc0 hcC hC1 hu hu ht_C_le
      (measurePreserving_snd (μ := Measure.pi fun _ : Fin (threshMaxRound α β + 1) ↦ μ_mat))
  let γ : Option (Fin (threshMaxRound α β + 1)) → Type := fun k ↦ Matrix (Fin n)
    (Fin (Option.elim k (threshCleanupPulls c α β n) (fun r ↦ threshRoundPulls c n r.1))) ℝ
  have hm_mat {m : ℕ} (hm : m ≤ n) : Measurable (fun x : Fin n × Fin n → ℝ ↦
      Matrix.of fun i (j : Fin m) ↦ x (i, j.castLE hm)) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hindep : iIndepFun (β := γ)
      (fun k ω ↦ match k with | some r => X_round r ω | none => X_clean ω) μ :=
    (iIndepFun_option_prod (γ := γ) (fun r ↦ (hm_mat (ht_r_le r)).comp (measurable_pi_apply r))
      (iIndepFun_pi (X := fun r (x : Fin n × Fin n → ℝ) ↦
          (Matrix.of fun i (j : Fin (threshRoundPulls c n r.1)) ↦
            x (i, j.castLE (ht_r_le r)) : γ (some r)))
        fun r ↦ (hm_mat (ht_r_le r)).aemeasurable) (hm_mat ht_C_le)).congr fun k ↦
      .of_eq (funext fun ω ↦ by cases k <;> rfl)
  exact ⟨n, hn, Ω, inferInstance, μ, c, C, α, β, u, v_round, X_round, v_clean, X_clean,
    hα0, hαβ, hβ1, hgap, hX_round, hX_clean, hindep, ⟨⟨0, by omega⟩, ⟨1, by omega⟩,
      by norm_num [u]⟩,
    repairedThreshAlg_correct_and_budget hα0 hαβ hβ1 hn hgap hX_round hX_clean hindep⟩
end NonVacuity

end Papers.arxiv_2011_04832
