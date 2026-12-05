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

public import Papers.arxiv_2011_04832.Defs
public import Papers.arxiv_2011_04832.SpectralConfidence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
# Adaptive Spectral Thresholding Bandits (`arXiv:2011.04832v1`)

Formalization of Lemma 3 (Eqs. (17)–(18)), non-adaptive thresholding (`adaptivity.tex`),
and repaired Algorithm 3 and Theorem 3 (Eq. (20)), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Companion discrepancy counterexamples, row-average bounds, and
the joint non-vacuity witness live in `Papers.arxiv_2011_04832.ThresholdingAnalysis`. Sources:
`adaptivity.tex`, `app_spectral.tex`.
-/

public section
noncomputable section
namespace Papers.arxiv_2011_04832
open Finset MeasureTheory ProbabilityTheory Set
open scoped NNReal

private lemma log_nat_le_mul_log {a b : ℕ} (k : ℕ) (ha : 0 < a) (h : a ≤ b ^ k) :
    Real.log a ≤ k * Real.log b := by
  simpa [Real.log_pow] using
    Real.log_le_log (by positivity) (by exact_mod_cast h : (a : ℝ) ≤ b ^ k)

/-! ### 1. Spectral Confidence Intervals (`lem:CI`) and Non-Adaptive Thresholding -/
section ConfidenceIntervals

private lemma spectralEstimate_bad_snap01_le {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c C : ℝ} {u : Fin n → ℝ} {v : Fin m → ℝ}
    {X : Ω → Matrix (Fin n) (Fin m) ℝ} (hX : IsBoundedRankOneModel n m μ c C u v X)
    (hn : 2 ≤ n) (hm : 0 < m) {Γ δ : ℝ} (hΓ0 : 0 < Γ) (hΓ1 : Γ < 1) (hδ : 0 < δ)
    (hcond : (Real.log (1 / δ) + Real.log ((m + n + 2 : ℕ) : ℝ)) /
      (Γ ^ 2 * constC4 c) ≤ min (m : ℝ) n) (i : Fin n) :
    MeasurableSet {ω | Γ < |spectralEstimate ‖WithLp.toLp 2 v‖ (snap01 (X ω)) i - u i|} ∧
      μ.real {ω | Γ < |spectralEstimate ‖WithLp.toLp 2 v‖ (snap01 (X ω)) i - u i|} ≤ δ := by
  have _ := hX.isRankOne.isProbabilityMeasure; have hc4 := constC4_pos hX.c_pos
  have hK : (0 : ℝ) < ((m + n + 2 : ℕ) : ℝ) := by positivity
  have hexp := Real.exp_le_exp.mpr (by
    linarith [(div_le_iff₀ (mul_pos (sq_pos_of_pos hΓ0) hc4)).mp hcond] :
    -constC4 c * min (m : ℝ) n * Γ ^ 2 ≤ -Real.log (1 / δ) + -Real.log ((m + n + 2 : ℕ) : ℝ))
  rw [Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ),
    Real.exp_log hK, one_div, inv_inv] at hexp
  have htail : μ.real {ω | Γ < |spectralEstimate ‖WithLp.toLp 2 v‖ (X ω) i - u i|} ≤ δ :=
    (spectralEstimate_tail_C4 hX hn hm hΓ0 hΓ1 i).trans
      ((mul_le_mul_of_nonneg_left hexp hK.le).trans_eq (by field_simp [hK.ne']))
  have hae : {ω | Γ < |spectralEstimate ‖WithLp.toLp 2 v‖ (X ω) i - u i|} =ᵐ[μ]
      {ω | Γ < |spectralEstimate ‖WithLp.toLp 2 v‖ (snap01 (X ω)) i - u i|} :=
    Filter.Eventually.set_eq ((ae_eq_snap01 hX.isRankOne).mono fun ω hω ↦ by simp [← hω])
  have hms : ∀ a b, Measurable fun ω ↦ snap01 (X ω) a b := fun a b ↦ by
    simp only [snap01_apply]
    exact .ite ((hX.isRankOne.measurable_entry a b) (measurableSet_singleton 1))
      measurable_const measurable_const
  exact ⟨measurable_comp_of_zero_one hms (fun _ a b ↦ snap01_zero_or_one _ a b)
    (fun M ↦ |spectralEstimate ‖WithLp.toLp 2 v‖ M i - u i|) measurableSet_Ioi,
    by rwa [← measureReal_congr hae]⟩

/-- Pointwise spectral confidence interval (`lem:CI`, `eq:CI`, `adaptivity.tex:136-142`). -/
theorem spectralEstimate_ci_pointwise {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c C : ℝ} {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hX : IsBoundedRankOneModel n m μ c C u v X) (hn : 2 ≤ n) (hm : 0 < m)
    {Γ δ : ℝ} (hΓ0 : 0 < Γ) (hΓ1 : Γ < 1) (hδ : 0 < δ)
    (hcond : (Real.log (1 / δ) + Real.log ((m + n + 2 : ℕ) : ℝ)) /
      (Γ ^ 2 * constC4 c) ≤ min (m : ℝ) n) (i : Fin n) :
    1 - δ ≤ μ.real {ω | |spectralEstimate ‖WithLp.toLp 2 v‖ (X ω) i - u i| ≤ Γ} := by
  have _ := hX.isRankOne.isProbabilityMeasure
  obtain ⟨hBm, hBle⟩ := spectralEstimate_bad_snap01_le hX hn hm hΓ0 hΓ1 hδ hcond i
  have hae : {ω | |spectralEstimate ‖WithLp.toLp 2 v‖ (X ω) i - u i| ≤ Γ} =ᵐ[μ]
      {ω | Γ < |spectralEstimate ‖WithLp.toLp 2 v‖ (snap01 (X ω)) i - u i|}ᶜ :=
    Filter.Eventually.set_eq ((ae_eq_snap01 hX.isRankOne).mono fun ω hω ↦ by simp [← hω])
  rw [measureReal_congr hae, probReal_compl_eq_one_sub (μ := μ) hBm]; linarith

/-- Uniform spectral confidence interval (`lem:CI`, `eq:CI2`, `adaptivity.tex:143-149`). -/
theorem spectralEstimate_ci_uniform {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c C : ℝ} {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hX : IsBoundedRankOneModel n m μ c C u v X) (hn : 2 ≤ n) (hm : 0 < m)
    (hmn4 : 4 ≤ m + n) {Γ : ℝ} (hΓ0 : 0 < Γ) (hΓ1 : Γ < 1)
    (hcond : (3 * Real.log n + 2 * Real.log (m + n)) / (Γ ^ 2 * constC4 c) ≤ min (m : ℝ) n) :
    1 - 1 / (n : ℝ) ^ 2 ≤
      μ.real {ω | ∀ i : Fin n, |spectralEstimate ‖WithLp.toLp 2 v‖ (X ω) i - u i| ≤ Γ} := by
  have _ := hX.isRankOne.isProbabilityMeasure; have hn0 : (0 : ℝ) < n := by positivity
  let δ : ℝ := 1 / (n : ℝ) ^ 3
  have hlog_δ : Real.log (1 / δ) = 3 * Real.log n := by
    rw [show 1 / δ = (n : ℝ) ^ (3 : ℕ) by simp [δ], Real.log_pow]; norm_num
  have hlog_mn : Real.log ((m + n + 2 : ℕ) : ℝ) ≤ 2 * Real.log (m + n) := by
    simpa [Nat.cast_add] using
      log_nat_le_mul_log 2 (by omega) (by nlinarith : m + n + 2 ≤ (m + n) ^ 2)
  let B (i : Fin n) := {ω | Γ < |spectralEstimate ‖WithLp.toLp 2 v‖ (snap01 (X ω)) i - u i|}
  have hB i := spectralEstimate_bad_snap01_le hX hn hm hΓ0 hΓ1 (by positivity)
    ((div_le_div_of_nonneg_right (by linarith : Real.log (1 / δ) +
      Real.log ((m + n + 2 : ℕ) : ℝ) ≤ 3 * Real.log n + 2 * Real.log (m + n))
      (mul_nonneg (sq_nonneg Γ) (constC4_pos hX.c_pos).le)).trans hcond) i
  have hU_le : μ.real (⋃ i : Fin n, B i) ≤ 1 / (n : ℝ) ^ 2 :=
    (measureReal_iUnion_fintype_le B).trans ((Finset.sum_le_sum fun i _ ↦ (hB i).2).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul, δ]; field_simp [hn0.ne']))
  have hae : (⋃ i : Fin n, B i)ᶜ =ᵐ[μ]
      {ω | ∀ i : Fin n, |spectralEstimate ‖WithLp.toLp 2 v‖ (X ω) i - u i| ≤ Γ} :=
    Filter.Eventually.set_eq ((ae_eq_snap01 hX.isRankOne).mono fun ω hω ↦ by simp [B, ← hω])
  rw [← measureReal_congr hae, probReal_compl_eq_one_sub (μ := μ)
    (MeasurableSet.iUnion fun i ↦ (hB i).1)]; linarith

/-- Non-adaptive thresholding estimator (`adaptivity.tex:159-161`): rows `> (α + β) / 2`. -/
def nonadaptiveThreshSet {n m : ℕ} (α β vNorm : ℝ) (X : Matrix (Fin n) (Fin m) ℝ) :
    Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (α + β) / 2 < spectralEstimate vNorm X i
lemma nonadaptiveThreshSet_def {n m : ℕ} (α β vNorm : ℝ) (X : Matrix (Fin n) (Fin m) ℝ) :
    nonadaptiveThreshSet α β vNorm X = Finset.univ.filter fun i : Fin n ↦
      (α + β) / 2 < spectralEstimate vNorm X i := by unfold nonadaptiveThreshSet; rfl
@[simp] lemma mem_nonadaptiveThreshSet {n m : ℕ} (α β vNorm : ℝ) (X : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin n) : i ∈ nonadaptiveThreshSet α β vNorm X ↔
      (α + β) / 2 < spectralEstimate vNorm X i := by rw [nonadaptiveThreshSet_def]; simp

/-- Non-adaptive thresholding (`adaptivity.tex:159-161`, repaired factor `24`). -/
theorem nonadaptive_thresholding_prob {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c C α β : ℝ} {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hX : IsBoundedRankOneModel n m μ c C u v X) (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1)
    (hn : 4 ≤ n) (hmn : m ≤ n) (hm_ge : 24 * Real.log n / (constC4 c * (β - α) ^ 2) ≤ m) :
    1 - 1 / (n : ℝ) ^ 2 ≤ μ.real {ω | {i : Fin n | β < u i} ⊆
        (nonadaptiveThreshSet α β ‖WithLp.toLp 2 v‖ (X ω) : Set (Fin n)) ∧
      (nonadaptiveThreshSet α β ‖WithLp.toLp 2 v‖ (X ω) : Set (Fin n)) ⊆
        {i : Fin n | α < u i}} := by
  have _ := hX.isRankOne.isProbabilityMeasure; have hc4 := constC4_pos hX.c_pos
  have hm : 0 < m := Nat.cast_pos.mp (lt_of_lt_of_le (by
    have := Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n); positivity) hm_ge)
  have hlog_mn : 2 * Real.log ((m : ℝ) + n) ≤ 3 * Real.log n := by
    simpa [Nat.cast_pow, Nat.cast_add, Real.log_pow] using log_nat_le_mul_log 3 (by positivity)
      (by nlinarith [Nat.pow_le_pow_left (by omega : m + n ≤ 2 * n) 2] : (m + n) ^ 2 ≤ n ^ 3)
  have hcond : (3 * Real.log n + 2 * Real.log (m + n)) / (((β - α) / 2) ^ 2 * constC4 c) ≤
      min (m : ℝ) n := by
    rw [min_eq_left (Nat.cast_le.mpr hmn)]
    refine (div_le_div_of_nonneg_right (by linarith : 3 * Real.log n + 2 * Real.log (m + n) ≤
      6 * Real.log n) (by positivity)).trans ?_
    rw [show 6 * Real.log n / (((β - α) / 2) ^ 2 * constC4 c) = 24 * Real.log n /
      (constC4 c * (β - α) ^ 2) by field_simp [(sub_pos.mpr hαβ).ne', hc4.ne']; ring]; exact hm_ge
  refine (spectralEstimate_ci_uniform hX (by omega) hm (by omega) (by linarith) (by linarith)
    hcond).trans (measureReal_mono (fun ω hω ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩)
      (measure_ne_top _ _))
  · simp only [Finset.mem_coe, mem_nonadaptiveThreshSet]; dsimp only [Set.mem_ofPred_eq] at hi
    linarith [(abs_sub_le_iff.mp (hω i)).2]
  · simp only [Finset.mem_coe, mem_nonadaptiveThreshSet] at hi
    dsimp only [Set.mem_ofPred_eq]; linarith [(abs_sub_le_iff.mp (hω i)).1]
end ConfidenceIntervals

/-! ### 2. Repaired Algorithm 3 (`alg:thresh`) -/
section RepairedAlgorithm

/-- Maximum elimination round index `r_max = ⌊log₂(2 / (β - α))⌋ + 1` in repaired Algorithm 3. -/
def threshMaxRound (α β : ℝ) : ℕ := Nat.floor (Real.log (2 / (β - α)) / Real.log 2) + 1
lemma threshMaxRound_def (α β : ℝ) : threshMaxRound α β =
    Nat.floor (Real.log (2 / (β - α)) / Real.log 2) + 1 := by unfold threshMaxRound; rfl
/-- Sample count `t_r = ⌈48 * 4^r * log n / C₄⌉` in round `r` of Algorithm 3 (`adaptivity.tex`). -/
def threshRoundPulls (c : ℝ) (n r : ℕ) : ℕ :=
  Nat.ceil (48 * (4 : ℝ) ^ r * Real.log n / constC4 c)
lemma threshRoundPulls_def (c : ℝ) (n r : ℕ) : threshRoundPulls c n r =
    Nat.ceil (48 * (4 : ℝ) ^ r * Real.log n / constC4 c) := by unfold threshRoundPulls; rfl
/-- Repaired clean-up size threshold `κ' = ⌈1200 * log n / (C₄ * (β - α)^2)⌉`. -/
def threshKappa (c α β : ℝ) (n : ℕ) : ℕ :=
  Nat.ceil (1200 * Real.log n / (constC4 c * (β - α) ^ 2))
lemma threshKappa_def (c α β : ℝ) (n : ℕ) : threshKappa c α β n =
    Nat.ceil (1200 * Real.log n / (constC4 c * (β - α) ^ 2)) := by unfold threshKappa; rfl
/-- Repaired clean-up sample count `t_C = ⌈24 * log n / (C₄ * (β - α)^2)⌉`. -/
def threshCleanupPulls (c α β : ℝ) (n : ℕ) : ℕ :=
  Nat.ceil (24 * Real.log n / (constC4 c * (β - α) ^ 2))
lemma threshCleanupPulls_def (c α β : ℝ) (n : ℕ) : threshCleanupPulls c α β n =
    Nat.ceil (24 * Real.log n / (constC4 c * (β - α) ^ 2)) := by unfold threshCleanupPulls; rfl
/-- Canonical `k`-th element of a finite set `S : Finset (Fin n)` via `Finset.orderIsoOfFin`. -/
def finsetElem {n : ℕ} (S : Finset (Fin n)) (k : Fin S.card) : Fin n := (S.orderIsoOfFin rfl k).1
lemma finsetElem_def {n : ℕ} (S : Finset (Fin n)) (k : Fin S.card) :
    finsetElem S k = (S.orderIsoOfFin rfl k).1 := by unfold finsetElem; rfl
lemma finsetElem_injective {n : ℕ} (S : Finset (Fin n)) : Function.Injective (finsetElem S) :=
  fun _ _ h ↦ (S.orderIsoOfFin rfl).injective (Subtype.ext (by simpa [finsetElem_def] using h))
lemma finsetElem_mem {n : ℕ} (S : Finset (Fin n)) (k : Fin S.card) : finsetElem S k ∈ S :=
  (S.orderIsoOfFin rfl k).2
/-- Row-restricted submatrix on the active coordinates `S : Finset (Fin n)`. -/
def submatrixRows {n m : ℕ} (S : Finset (Fin n)) (X : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin S.card) (Fin m) ℝ := Matrix.of fun k j ↦ X (finsetElem S k) j
lemma submatrixRows_def {n m : ℕ} (S : Finset (Fin n)) (X : Matrix (Fin n) (Fin m) ℝ) :
    submatrixRows S X = Matrix.of fun k j ↦ X (finsetElem S k) j := by unfold submatrixRows; rfl
@[simp] lemma submatrixRows_apply {n m : ℕ} (S : Finset (Fin n)) (X : Matrix (Fin n) (Fin m) ℝ)
    (k : Fin S.card) (j : Fin m) :
    submatrixRows S X k j = X (finsetElem S k) j := by rw [submatrixRows_def]; rfl
/-- Spectral estimate of coordinate `i ∈ S` from `submatrixRows S X`. -/
def roundEstimate {n m : ℕ} (S : Finset (Fin n)) (vNorm : ℝ) (X : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin n) : ℝ := if hi : i ∈ S then
  spectralEstimate vNorm (submatrixRows S X) ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩) else 0
lemma roundEstimate_def {n m : ℕ} (S : Finset (Fin n)) (vNorm : ℝ) (X : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin n) : roundEstimate S vNorm X i = if hi : i ∈ S then
    spectralEstimate vNorm (submatrixRows S X) ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩) else 0 := by
  unfold roundEstimate; rfl
lemma roundEstimate_apply_mem {n m : ℕ} (S : Finset (Fin n)) (vNorm : ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) {i : Fin n} (hi : i ∈ S) : roundEstimate S vNorm X i =
    spectralEstimate vNorm (submatrixRows S X) ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩) := by
  rw [roundEstimate_def, dite_eq_left hi]
/-- First `k` elements of `S : Finset (Fin n)` in increasing order. -/
def takeFirst {n : ℕ} (k : ℕ) (S : Finset (Fin n)) : Finset (Fin n) :=
  (Finset.univ.filter fun i : Fin S.card ↦ i.1 < k).image (finsetElem S)
lemma takeFirst_def {n : ℕ} (k : ℕ) (S : Finset (Fin n)) : takeFirst k S =
    (Finset.univ.filter fun i : Fin S.card ↦ i.1 < k).image (finsetElem S) := by
  unfold takeFirst; rfl
private lemma takeFirst_subset {n : ℕ} (k : ℕ) (S : Finset (Fin n)) : takeFirst k S ⊆ S :=
  fun _ hx ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp (takeFirst_def k S ▸ hx)
  hi ▸ finsetElem_mem S i
private lemma card_filter_lt_fin {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < k).card = k := by
  rw [show Finset.univ.filter (fun i : Fin n ↦ i.1 < k) = (Finset.univ : Finset (Fin k)).map
    ⟨Fin.castLE hk, Fin.castLE_injective hk⟩ by ext i; simp only [Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk]; exact ⟨fun hi ↦
      ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩, Finset.card_map, Finset.card_fin]
private lemma card_takeFirst {n : ℕ} (k : ℕ) (S : Finset (Fin n)) :
    (takeFirst k S).card = min k S.card := by
  rw [takeFirst_def, Finset.card_image_of_injective _ (finsetElem_injective S),
    show Finset.univ.filter (fun i : Fin S.card ↦ i.1 < k) = Finset.univ.filter fun i :
      Fin S.card ↦ i.1 < min k S.card by ext i; simp, card_filter_lt_fin (min_le_right _ _)]
/-- Single round update `(S, A, stopped, S_C, queries) ↦ (S', A', stopped', S_C', queries')`
of repaired Algorithm 3 (`alg:thresh`). -/
def repairedThreshStep (n : ℕ) (c α β : ℝ) (r : ℕ) (vNorm : ℝ)
    (X : Matrix (Fin n) (Fin (threshRoundPulls c n r)) ℝ)
    (st : Finset (Fin n) × Finset (Fin n) × Bool × Finset (Fin n) × ℕ) :
    Finset (Fin n) × Finset (Fin n) × Bool × Finset (Fin n) × ℕ :=
  if st.2.2.1 then st else
    let C_acc := st.1.filter fun i ↦ α < roundEstimate st.1 vNorm X i - (2 : ℝ) ^ (-(r : ℤ))
    let C_rej := st.1.filter fun i ↦ roundEstimate st.1 vNorm X i + (2 : ℝ) ^ (-(r : ℤ)) < β
    let S' := st.1 \ (C_acc ∪ C_rej); let κ' := threshKappa c α β n
    let q' := st.2.2.2.2 + st.1.card * threshRoundPulls c n r
    if S'.card < κ' then (S', st.2.1 ∪ C_acc, true,
      S' ∪ takeFirst (κ' - S'.card) (C_acc ∪ C_rej), q')
    else (S', st.2.1 ∪ C_acc, false, st.2.2.2.1, q')
lemma repairedThreshStep_def (n : ℕ) (c α β : ℝ) (r : ℕ) (vNorm : ℝ)
    (X : Matrix (Fin n) (Fin (threshRoundPulls c n r)) ℝ)
    (st : Finset (Fin n) × Finset (Fin n) × Bool × Finset (Fin n) × ℕ) :
    repairedThreshStep n c α β r vNorm X st = if st.2.2.1 then st else
      let C_acc := st.1.filter fun i ↦ α < roundEstimate st.1 vNorm X i - (2 : ℝ) ^ (-(r : ℤ))
      let C_rej := st.1.filter fun i ↦ roundEstimate st.1 vNorm X i + (2 : ℝ) ^ (-(r : ℤ)) < β
      let S' := st.1 \ (C_acc ∪ C_rej); let κ' := threshKappa c α β n
      let q' := st.2.2.2.2 + st.1.card * threshRoundPulls c n r
      if S'.card < κ' then (S', st.2.1 ∪ C_acc, true,
        S' ∪ takeFirst (κ' - S'.card) (C_acc ∪ C_rej), q')
      else (S', st.2.1 ∪ C_acc, false, st.2.2.2.1, q') := by unfold repairedThreshStep; rfl
/-- Structural recursion running rounds `0, ..., k - 1` of repaired Algorithm 3. -/
def repairedThreshRounds (n : ℕ) (c α β : ℝ) (vNorm_round : Fin (threshMaxRound α β + 1) → ℝ)
    (X_round : (r : Fin (threshMaxRound α β + 1)) →
      Matrix (Fin n) (Fin (threshRoundPulls c n r.1)) ℝ) (k : ℕ) :
    Finset (Fin n) × Finset (Fin n) × Bool × Finset (Fin n) × ℕ :=
  Nat.rec (Finset.univ, ∅, false, ∅, 0) (fun r st ↦ if hr : r < threshMaxRound α β + 1 then
    repairedThreshStep n c α β r (vNorm_round ⟨r, hr⟩) (X_round ⟨r, hr⟩) st else st) k
lemma repairedThreshRounds_zero (n : ℕ) (c α β : ℝ) (vN : Fin (threshMaxRound α β + 1) → ℝ)
    (X : (r : Fin (threshMaxRound α β + 1)) → Matrix (Fin n) (Fin (threshRoundPulls c n r.1)) ℝ) :
    repairedThreshRounds n c α β vN X 0 = (Finset.univ, ∅, false, ∅, 0) := by
  unfold repairedThreshRounds; rfl
lemma repairedThreshRounds_succ (n : ℕ) (c α β : ℝ) (vN : Fin (threshMaxRound α β + 1) → ℝ)
    (X : (r : Fin (threshMaxRound α β + 1)) → Matrix (Fin n) (Fin (threshRoundPulls c n r.1)) ℝ)
    (r : ℕ) : repairedThreshRounds n c α β vN X (r + 1) =
    let st := repairedThreshRounds n c α β vN X r
    if hr : r < threshMaxRound α β + 1 then
      repairedThreshStep n c α β r (vN ⟨r, hr⟩) (X ⟨r, hr⟩) st else st := by
  unfold repairedThreshRounds; rfl
/-- Full repaired Algorithm 3 (`alg:thresh`): elimination rounds `0..r_max`, padded clean-up
of size `κ'` with `t_C` pulls, returning `(R, total_queries)`. -/
def repairedThreshRun (n : ℕ) (c α β : ℝ) (vNorm_round : Fin (threshMaxRound α β + 1) → ℝ)
    (X_round : (r : Fin (threshMaxRound α β + 1)) →
      Matrix (Fin n) (Fin (threshRoundPulls c n r.1)) ℝ)
    (vNorm_clean : ℝ) (X_clean : Matrix (Fin n) (Fin (threshCleanupPulls c α β n)) ℝ) :
    Finset (Fin n) × ℕ :=
  let st := repairedThreshRounds n c α β vNorm_round X_round (threshMaxRound α β + 1)
  let S_C := if st.2.2.1 then st.2.2.2.1 else takeFirst (threshKappa c α β n) st.1
  let C_A := S_C.filter fun i ↦ α < roundEstimate S_C vNorm_clean X_clean i - (β - α) / 2
  (st.2.1 ∪ C_A, st.2.2.2.2 + S_C.card * threshCleanupPulls c α β n)
lemma repairedThreshRun_def (n : ℕ) (c α β : ℝ) (vN_r : Fin (threshMaxRound α β + 1) → ℝ)
    (X_r : (r : Fin (threshMaxRound α β + 1)) →
      Matrix (Fin n) (Fin (threshRoundPulls c n r.1)) ℝ) (vN_c : ℝ)
    (X_c : Matrix (Fin n) (Fin (threshCleanupPulls c α β n)) ℝ) :
    repairedThreshRun n c α β vN_r X_r vN_c X_c =
      let st := repairedThreshRounds n c α β vN_r X_r (threshMaxRound α β + 1)
      let S_C := if st.2.2.1 then st.2.2.2.1 else takeFirst (threshKappa c α β n) st.1
      let C_A := S_C.filter fun i ↦ α < roundEstimate S_C vN_c X_c i - (β - α) / 2
      (st.2.1 ∪ C_A, st.2.2.2.2 + S_C.card * threshCleanupPulls c α β n) := by
  unfold repairedThreshRun; rfl
end RepairedAlgorithm

/-! ### 3. Repaired Theorem 3 (`thm:thresh_bdt_main`, `eq:thresholdingtotal1`) -/
section RepairedTheorem3

private lemma submatrixRows_isBoundedRankOneModel {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c C : ℝ} {u : Fin n → ℝ} {v : Fin m → ℝ}
    {X : Ω → Matrix (Fin n) (Fin m) ℝ} (hX : IsBoundedRankOneModel n m μ c C u v X)
    (S : Finset (Fin n)) : IsBoundedRankOneModel S.card m μ c C (fun k ↦ u (finsetElem S k)) v
      (fun ω ↦ submatrixRows S (X ω)) := by
  rw [isBoundedRankOneModel_def, isRankOneBernoulliModel_def]; have h1 := hX.isRankOne
  refine ⟨hX.c_pos, hX.c_lt_C, hX.C_lt_one, fun _ ↦ hX.u_mem _, hX.v_mem, h1.isProbabilityMeasure,
    fun k j ↦ by simpa using h1.measurable_entry _ j, ?_,
    fun k j ↦ by simpa using h1.hasLaw_entry _ j⟩
  simp_rw [submatrixRows_apply]; exact h1.iIndepFun.precomp
    (g := fun p : Fin S.card × Fin m ↦ (finsetElem S p.1, p.2))
    fun _ _ h ↦ Prod.ext (finsetElem_injective S (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2

private lemma threshMaxRound_rad_lt {α β : ℝ} (hαβ : α < β) :
    (2 : ℝ) ^ (-(threshMaxRound α β : ℤ)) < (β - α) / 2 := by
  have hlt := (Real.log_lt_log_iff (by positivity) (by positivity)).mp (by
    rw [Real.log_pow, ← div_lt_iff₀ (Real.log_pos (by norm_num)), threshMaxRound_def]
    push_cast; exact Nat.lt_floor_add_one _ :
    Real.log (2 / (β - α)) < Real.log ((2 : ℝ) ^ threshMaxRound α β))
  rw [zpow_neg, zpow_natCast, inv_eq_one_div, div_lt_iff₀ (by positivity)]
  linarith [(div_lt_iff₀ (sub_pos.mpr hαβ)).mp hlt]

private lemma four_pow_le_of_le_threshMaxRound {α β : ℝ} (hαβ : α < β) (hβα : β - α ≤ 1)
    {r : ℕ} (hr : r ≤ threshMaxRound α β) : (4 : ℝ) ^ r ≤ 16 / (β - α) ^ 2 := by
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hle : Real.log ((2 : ℝ) ^ threshMaxRound α β) ≤ Real.log (4 / (β - α)) := by
    rw [Real.log_pow, show (4 : ℝ) / (β - α) = 2 * (2 / (β - α)) by ring,
      Real.log_mul (by norm_num) (by positivity), threshMaxRound_def, Nat.cast_add, Nat.cast_one]
    linarith [(le_div_iff₀ hl2).mp (Nat.floor_le (div_nonneg (Real.log_nonneg
      ((one_le_div (sub_pos.mpr hαβ)).mpr (by linarith : β - α ≤ 2))) hl2.le))]
  have hsq := pow_le_pow_left₀ (by positivity) ((pow_le_pow_right₀ (by norm_num) hr).trans
    ((Real.log_le_log_iff (by positivity) (by positivity)).mp hle)) 2
  rw [← pow_mul, mul_comm r 2, pow_mul, div_pow] at hsq; norm_num at hsq; exact hsq

private lemma constC4_le_div_18 {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) : constC4 c ≤ 1 / 18 := by
  rw [constC4_def]; nlinarith [pow_le_one₀ (n := 2) hc0.le hc1.le,
    min_le_left (1 / 18 : ℝ) (constC2 c / 9)]

private lemma log_ge_one_of_four_le {n : ℕ} (hn : 4 ≤ n) : 1 ≤ Real.log n := by
  have h := Real.log_le_log (by norm_num) (by exact_mod_cast hn : (4 : ℝ) ≤ n)
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat] at h
  linarith [Real.log_two_gt_d9]

private lemma threshMaxRound_add_one_le_n {c α β : ℝ} {n : ℕ} (hc0 : 0 < c) (hc1 : c < 1)
    (hαβ : α < β) (hβα : β - α ≤ 1) (hn : 4 ≤ n)
    (hgap : Real.sqrt (1200 * Real.log n / (constC4 c * n)) < β - α) :
    threshMaxRound α β + 1 ≤ n := by
  have hc4 := constC4_pos hc0; have hc4_le := constC4_le_div_18 hc0 hc1
  have hlog := log_ge_one_of_four_le hn; have hβα_pos := sub_pos.mpr hαβ
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let k := Nat.floor (Real.log (2 / (β - α)) / Real.log 2)
  have hk_nn : 0 ≤ Real.log (2 / (β - α)) / Real.log 2 :=
    div_nonneg (Real.log_nonneg ((one_le_div hβα_pos).mpr (by linarith))) hl2.le
  have h2k : (2 : ℝ) ^ k ≤ 2 / (β - α) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
    exact (le_div_iff₀ hl2).mp (Nat.floor_le hk_nn)
  have hm_le : ((k + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := k + 1)))
  have h4_le : ((k + 2 : ℕ) : ℝ) ≤ 4 / (β - α) := by
    calc ((k + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 1) := hm_le
      _ = 2 * (2 : ℝ) ^ k := by rw [pow_succ']
      _ ≤ 2 * (2 / (β - α)) := by linarith
      _ = 4 / (β - α) := by ring
  have hsq : ((k + 2 : ℕ) : ℝ) ^ 2 ≤ 16 / (β - α) ^ 2 := by
    have h4 := pow_le_pow_left₀ (by positivity) h4_le 2
    rw [div_pow] at h4; norm_num at h4; exact_mod_cast h4
  have hgap_sq := pow_lt_pow_left₀ hgap (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
  rw [Real.sq_sqrt (by positivity), div_lt_iff₀ (by positivity)] at hgap_sq
  have h21600 : (21600 : ℝ) < (β - α) ^ 2 * n := by nlinarith
  have hlt_n : ((k + 2 : ℕ) : ℝ) < n := by
    have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    have h16 : 16 / (β - α) ^ 2 < n := (div_lt_iff₀ (sq_pos_of_pos hβα_pos)).mpr (by linarith)
    nlinarith
  have hkn : k + 2 < n := by exact_mod_cast hlt_n
  rw [threshMaxRound_def]; dsimp only [k] at hkn; omega

private lemma threshKappa_ge_two {c α β : ℝ} {n : ℕ} (hc0 : 0 < c) (hc1 : c < 1)
    (hαβ : α < β) (hβα : β - α ≤ 1) (hn : 4 ≤ n) : 2 ≤ threshKappa c α β n := by
  rw [threshKappa_def]; refine Nat.succ_le_of_lt (Nat.lt_ceil.mpr ?_)
  have := constC4_pos hc0; have := constC4_le_div_18 hc0 hc1; have := log_ge_one_of_four_le hn
  have := pow_le_one₀ (n := 2) (sub_nonneg.mpr hαβ.le) hβα
  rw [Nat.cast_one, lt_div_iff₀ (by positivity)]; nlinarith

/-- Under `√(1200 log n / (C₄ n)) < β - α`, the clean-up threshold satisfies `κ' ≤ n`. -/
lemma threshKappa_le_n {c α β : ℝ} {n : ℕ} (hc0 : 0 < c) (hαβ : α < β) (hn : 0 < n)
    (hgap : Real.sqrt (1200 * Real.log n / (constC4 c * n)) < β - α) :
    threshKappa c α β n ≤ n := by
  rw [threshKappa_def, Nat.ceil_le]; have hc4 := constC4_pos hc0; have := sub_pos.mpr hαβ
  have hsq := pow_lt_pow_left₀ hgap (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
  rw [Real.sq_sqrt (by positivity), div_lt_iff₀ (by positivity)] at hsq
  exact ((div_lt_iff₀ (by positivity : 0 < constC4 c * (β - α) ^ 2)).mpr (by nlinarith)).le

/-- Each active elimination round `r ≤ r_max` uses at most `threshKappa` pulls per arm. -/
lemma threshRoundPulls_le_threshKappa {c α β : ℝ} {n r : ℕ} (hc0 : 0 < c)
    (hαβ : α < β) (hβα : β - α ≤ 1) (hr : r ≤ threshMaxRound α β) :
    threshRoundPulls c n r ≤ threshKappa c α β n := by
  rw [threshRoundPulls_def, threshKappa_def]; refine Nat.ceil_mono ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn0; · simp
  · have hln := Real.log_nonneg (by exact_mod_cast hn0 : (1 : ℝ) ≤ n); have hc4 := constC4_pos hc0
    have h4 := (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hαβ))).mp
      (four_pow_le_of_le_threshMaxRound hαβ hβα hr)
    rw [div_le_div_iff₀ hc4 (mul_pos hc4 (sq_pos_of_pos (sub_pos.mpr hαβ))),
      show 48 * (4 : ℝ) ^ r * Real.log n * (constC4 c * (β - α) ^ 2) =
        (48 * (4 : ℝ) ^ r * (β - α) ^ 2) * (Real.log n * constC4 c) by ring,
      show 1200 * Real.log n * constC4 c = 1200 * (Real.log n * constC4 c) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hln hc4.le)

/-- Clean-up pulls `t_C` are at most `threshKappa`. -/
lemma threshCleanupPulls_le_threshKappa {c α β : ℝ} {n : ℕ} (hc0 : 0 < c) (hαβ : α < β)
    (hn : 4 ≤ n) : threshCleanupPulls c α β n ≤ threshKappa c α β n := by
  rw [threshCleanupPulls_def, threshKappa_def]; have := constC4_pos hc0
  have := log_ge_one_of_four_le hn; have := sub_pos.mpr hαβ
  exact Nat.ceil_mono (by gcongr; norm_num)

private lemma sum_threshRoundPulls_le {c : ℝ} {n : ℕ} (hc0 : 0 < c) (hc1 : c < 1) (hn : 4 ≤ n)
    (r : ℕ) : ∑ s ∈ Finset.range (r + 1), (threshRoundPulls c n s : ℝ) ≤
      (196 / 3 : ℝ) * (4 : ℝ) ^ r * (Real.log n / constC4 c) := by
  have hc4 := constC4_pos hc0; have := log_ge_one_of_four_le hn
  have hL : 1 ≤ Real.log n / constC4 c :=
    (le_div_iff₀ hc4).mpr (by linarith [constC4_le_div_18 hc0 hc1])
  have hterm s : (threshRoundPulls c n s : ℝ) ≤ 49 * (Real.log n / constC4 c) * (4 : ℝ) ^ s := by
    rw [threshRoundPulls_def]
    have := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := s)) hL
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 48 * (4 : ℝ) ^ s * Real.log n / constC4 c)
    linarith [show 48 * (4 : ℝ) ^ s * Real.log n / constC4 c =
      48 * ((4 : ℝ) ^ s * (Real.log n / constC4 c)) by ring]
  have hgeom : ∑ s ∈ Finset.range (r + 1), (4 : ℝ) ^ s ≤ (4 / 3 : ℝ) * (4 : ℝ) ^ r := by
    linarith [geom_sum_mul (4 : ℝ) (r + 1), pow_succ' (4 : ℝ) r]
  exact ((Finset.sum_le_sum fun s _ ↦ hterm s).trans_eq (Finset.mul_sum ..).symm).trans
    ((mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by ring))

section RoundsHelpers
variable {n : ℕ} {c α β : ℝ} (vN : Fin (threshMaxRound α β + 1) → ℝ)
  (X : (r : Fin (threshMaxRound α β + 1)) → Matrix (Fin n) (Fin (threshRoundPulls c n r.1)) ℝ)

private def roundAcc {n : ℕ} {c : ℝ} (α : ℝ) (r : ℕ) (S : Finset (Fin n)) (vN0 : ℝ)
    (Xr : Matrix (Fin n) (Fin (threshRoundPulls c n r)) ℝ) : Finset (Fin n) :=
  S.filter fun i ↦ α < roundEstimate S vN0 Xr i - (2 : ℝ) ^ (-(r : ℤ))
private def roundRej {n : ℕ} {c : ℝ} (β : ℝ) (r : ℕ) (S : Finset (Fin n)) (vN0 : ℝ)
    (Xr : Matrix (Fin n) (Fin (threshRoundPulls c n r)) ℝ) : Finset (Fin n) :=
  S.filter fun i ↦ roundEstimate S vN0 Xr i + (2 : ℝ) ^ (-(r : ℤ)) < β

private lemma repairedThreshStep_active_eq {r : ℕ} {vN0 : ℝ}
    {Xr : Matrix (Fin n) (Fin (threshRoundPulls c n r)) ℝ}
    {st : Finset (Fin n) × Finset (Fin n) × Bool × Finset (Fin n) × ℕ} (h : st.2.2.1 = false) :
    repairedThreshStep n c α β r vN0 Xr st =
      let C := roundAcc α r st.1 vN0 Xr ∪ roundRej β r st.1 vN0 Xr; let S' := st.1 \ C
      let κ' := threshKappa c α β n; let q' := st.2.2.2.2 + st.1.card * threshRoundPulls c n r
      if S'.card < κ' then (S', st.2.1 ∪ roundAcc α r st.1 vN0 Xr, true,
        S' ∪ takeFirst (κ' - S'.card) C, q')
      else (S', st.2.1 ∪ roundAcc α r st.1 vN0 Xr, false, st.2.2.2.1, q') := by
  rw [repairedThreshStep_def, ite_eq_right_iff.mpr fun ht ↦ absurd (h.symm.trans ht)
    Bool.false_ne_true]; rfl

private lemma repairedThreshRounds_inv (hkn : threshKappa c α β n ≤ n) (k : ℕ) :
    let st := repairedThreshRounds n c α β vN X k
    (st.2.2.1 = false → threshKappa c α β n ≤ st.1.card) ∧
      (st.2.2.1 = true → st.2.2.2.1.card = threshKappa c α β n ∧ st.1 ⊆ st.2.2.2.1) := by
  induction k with
  | zero =>
    rw [repairedThreshRounds_zero]; exact ⟨fun _ ↦ by simpa using hkn, fun h ↦ (by cases h)⟩
  | succ r ih =>
    rw [repairedThreshRounds_succ]; dsimp only; split_ifs with hr
    · cases hs : (repairedThreshRounds n c α β vN X r).2.2.1
      · rw [repairedThreshStep_active_eq hs]; dsimp only; have hge := ih.1 hs
        set st := repairedThreshRounds n c α β vN X r; split_ifs with hlt
        · refine ⟨fun h ↦ (by cases h), fun _ ↦ ?_⟩
          set C := roundAcc α r st.1 (vN ⟨r, hr⟩) (X ⟨r, hr⟩) ∪
            roundRej β r st.1 (vN ⟨r, hr⟩) (X ⟨r, hr⟩)
          have hd : Disjoint (st.1 \ C) C := disjoint_sdiff_self_left
          have hsum : (st.1 \ C).card + C.card = st.1.card := by
            rw [← Finset.card_union_of_disjoint hd, Finset.sdiff_union_of_subset
              (show C ⊆ st.1 from Finset.union_subset (Finset.filter_subset _ _)
                (Finset.filter_subset _ _))]
          rw [Finset.card_union_of_disjoint (hd.mono_right (takeFirst_subset _ _)),
            card_takeFirst, min_eq_left (by omega)]
          exact ⟨by omega, Finset.subset_union_left⟩
        · exact ⟨fun _ ↦ not_lt.mp hlt, fun h ↦ (by cases h)⟩
      · rw [repairedThreshStep_def, ite_eq_left_iff.mpr fun h ↦ absurd hs h]
        exact ⟨fun h ↦ (by simp [hs] at h), fun _ ↦ ih.2 hs⟩
    · exact ih

private lemma repairedThreshRounds_mono {s k : ℕ} (hsk : s ≤ k) :
    let st_s := repairedThreshRounds n c α β vN X s
    let st_k := repairedThreshRounds n c α β vN X k
    (st_k.2.2.1 = false → st_s.2.2.1 = false ∧ st_k.1 ⊆ st_s.1) ∧ (st_s.2.1 ⊆ st_k.2.1) := by
  induction k with
  | zero =>
    obtain rfl : s = 0 := Nat.le_zero.mp hsk
    exact ⟨fun _ ↦ ⟨rfl, Finset.Subset.rfl⟩, Finset.Subset.rfl⟩
  | succ r ih =>
    rcases Nat.eq_or_lt_of_le hsk with rfl | hlt
    · exact ⟨fun h ↦ ⟨h, Finset.Subset.rfl⟩, Finset.Subset.rfl⟩
    · have ihr := ih (Nat.lt_succ_iff.mp hlt); rw [repairedThreshRounds_succ]; dsimp only
      split_ifs with hr
      · cases hs : (repairedThreshRounds n c α β vN X r).2.2.1
        · rw [repairedThreshStep_active_eq hs]; dsimp only; split_ifs
          · exact ⟨fun h ↦ (by cases h), ihr.2.trans Finset.subset_union_left⟩
          · exact ⟨fun _ ↦ ⟨(ihr.1 hs).1, Finset.sdiff_subset.trans (ihr.1 hs).2⟩,
              ihr.2.trans Finset.subset_union_left⟩
        · rw [repairedThreshStep_def, ite_eq_left_iff.mpr fun h ↦ absurd hs h]; exact ihr
      · exact ihr

private lemma repairedThreshRounds_queries_eq :
    (repairedThreshRounds n c α β vN X (threshMaxRound α β + 1)).2.2.2.2 =
      ∑ r : Fin (threshMaxRound α β + 1),
        let st := repairedThreshRounds n c α β vN X r.1
        if st.2.2.1 then 0 else st.1.card * threshRoundPulls c n r.1 := by
  have aux (k : ℕ) (hk : k ≤ threshMaxRound α β + 1) :
      (repairedThreshRounds n c α β vN X k).2.2.2.2 = ∑ r ∈ Finset.range k,
        let st := repairedThreshRounds n c α β vN X r
        if st.2.2.1 then 0 else st.1.card * threshRoundPulls c n r := by
    induction k with
    | zero => simp [repairedThreshRounds_zero]
    | succ r ih =>
      have hr : r < threshMaxRound α β + 1 := hk
      rw [repairedThreshRounds_succ, dite_eq_left hr, Finset.sum_range_succ, ← ih hr.le]
      cases hs : (repairedThreshRounds n c α β vN X r).2.2.1
      · rw [repairedThreshStep_active_eq hs, ite_eq_right_iff.mpr fun ht ↦
          absurd (hs.symm.trans ht) Bool.false_ne_true]; dsimp only; split_ifs <;> rfl
      · rw [repairedThreshStep_def, ite_eq_left_iff.mpr fun h ↦ absurd hs h,
          ite_eq_left_iff.mpr fun h ↦ absurd hs h, add_zero]
  rw [aux _ le_rfl, ← Fin.sum_univ_eq_sum_range]

private lemma repairedThreshRounds_congr_lt
    {X₁ X₂ : (r : Fin (threshMaxRound α β + 1)) →
      Matrix (Fin n) (Fin (threshRoundPulls c n r.1)) ℝ} (k : ℕ)
    (hX : ∀ r : Fin (threshMaxRound α β + 1), r.1 < k → X₁ r = X₂ r) :
    repairedThreshRounds n c α β vN X₁ k = repairedThreshRounds n c α β vN X₂ k := by
  induction k with
  | zero => simp [repairedThreshRounds_zero]
  | succ r ih =>
    rw [repairedThreshRounds_succ, repairedThreshRounds_succ,
      ih (fun s hs ↦ hX s (Nat.lt_succ_of_lt hs))]; dsimp only
    split_ifs with hr; · rw [hX ⟨r, hr⟩ (Nat.lt_succ_self r)]
    · rfl
end RoundsHelpers

private lemma eliminated_of_rad_lt_half_diff {α β u uhat rad : ℝ} (hαβ : α ≤ β)
    (herr : |uhat - u| ≤ rad) (hlt : rad < threshDifficulty α β u / 2) :
    α < uhat - rad ∨ uhat + rad < β := by
  have := abs_sub_le_iff.mp herr
  by_cases hbu : β < u; · rw [threshDifficulty_of_gt hbu] at hlt; left; linarith
  · by_cases hua : u < α; · rw [threshDifficulty_of_lt hαβ hua] at hlt; right; linarith
    · rw [threshDifficulty_of_mem_Icc (not_lt.mp hua) (not_lt.mp hbu)] at hlt
      by_contra hnone; push Not at hnone; linarith

private def boolGridToMat {r m : ℕ} (B : Fin r → Fin m → Bool) : Matrix (Fin r) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if B i j then 1 else 0

private lemma measurable_boolGrid_from_real {r m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → Matrix (Fin r) (Fin m) ℝ} (hXm : ∀ i j, Measurable (fun ω ↦ X ω i j)) :
    Measurable (fun ω (i : Fin r) (j : Fin m) ↦ decide (X ω i j = 1)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ by
    rw [show (fun ω ↦ decide (X ω i j = 1)) = fun ω ↦ if X ω i j = 1 then true else false by
      ext ω; by_cases h : X ω i j = 1 <;> simp [h]]
    exact .ite ((hXm i j) (measurableSet_singleton 1)) measurable_const measurable_const

private lemma indep_finite_partition_prob_le {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Finite α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [Finite β] [MeasurableSingletonClass β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → α} {g : Ω → β} (hind : IndepFun f g μ)
    (hf : Measurable f) (hg : Measurable g) (cand : Finset γ) (T_of : α → γ) (active : α → Prop)
    (bad : γ → β → Prop) (hT : ∀ ω, active (f ω) → T_of (f ω) ∈ cand) {bound : ℝ}
    (hbound_nn : 0 ≤ bound) (hbound : ∀ t ∈ cand, μ.real (g ⁻¹' {b | bad t b}) ≤ bound) :
    MeasurableSet {ω | active (f ω) ∧ bad (T_of (f ω)) (g ω)} ∧
      μ.real {ω | active (f ω) ∧ bad (T_of (f ω)) (g ω)} ≤ bound := by
  classical
  refine ⟨(Set.toFinite {p : α × β | active p.1 ∧ bad (T_of p.1) p.2}).measurableSet.preimage
    (hf.prodMk hg), ?_⟩
  let E (t : γ) := f ⁻¹' {a | active a ∧ T_of a = t}; let G (t : γ) := g ⁻¹' {b | bad t b}
  have hsub : {ω | active (f ω) ∧ bad (T_of (f ω)) (g ω)} ⊆ ⋃ t ∈ cand, (E t ∩ G t) :=
    fun ω ⟨ha, hb⟩ ↦ Set.mem_iUnion₂.mpr ⟨T_of (f ω), hT ω ha, ⟨ha, rfl⟩, hb⟩
  have hdisj : PairwiseDisjoint (cand : Set γ) E := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.2.symm.trans h2.2)
  have hsum : ∑ t ∈ cand, μ.real (E t ∩ G t) ≤ ∑ t ∈ cand, μ.real (E t) * bound :=
    Finset.sum_le_sum fun t ht ↦ by
      have hmul := hind.measure_inter_preimage_eq_mul {a | active a ∧ T_of a = t} {b | bad t b}
        (Set.toFinite _).measurableSet (Set.toFinite _).measurableSet
      rw [show μ.real (E t ∩ G t) = μ.real (E t) * μ.real (G t) by
        simpa [E, G, Measure.real, ENNReal.toReal_mul] using congrArg ENNReal.toReal hmul]
      exact mul_le_mul_of_nonneg_left (hbound t ht) measureReal_nonneg
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le cand fun t ↦ E t ∩ G t).trans (hsum.trans ?_))
  rw [← Finset.sum_mul, ← measureReal_biUnion_finset hdisj
    (fun t _ ↦ (Set.toFinite _).measurableSet.preimage hf)]
  exact (mul_le_mul_of_nonneg_right (measureReal_le_one (μ := μ)) hbound_nn).trans_eq (one_mul _)

private lemma obs_bad_prob_le {n : ℕ} {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {cols : ι → ℕ} {B_obs : ∀ k : ι, Ω → Fin n → Fin (cols k) → Bool}
    (hB_meas : ∀ k, Measurable (B_obs k)) (hB_ind : iIndepFun B_obs μ) (P : Finset ι) (k0 : ι)
    (hk0 : k0 ∉ P) {c C : ℝ} {u : Fin n → ℝ} {v0 : Fin (cols k0) → ℝ}
    {X0 : Ω → Matrix (Fin n) (Fin (cols k0)) ℝ}
    (hX0 : IsBoundedRankOneModel n (cols k0) μ c C u v0 X0)
    (hX0_eq : ∀ ω, boolGridToMat (B_obs k0 ω) = snap01 (X0 ω)) (hn : 4 ≤ n) (hm0 : 0 < cols k0)
    (cand : Finset (Finset (Fin n)))
    (T_of : (∀ k : P, Fin n → Fin (cols k.1) → Bool) → Finset (Fin n))
    (active : (∀ k : P, Fin n → Fin (cols k.1) → Bool) → Prop)
    (hT : ∀ ω, active (fun k : P ↦ B_obs k.1 ω) → T_of (fun k : P ↦ B_obs k.1 ω) ∈ cand)
    (hcand : ∀ T ∈ cand, 2 ≤ T.card ∧ cols k0 ≤ T.card) {Γ Γ' : ℝ}
    (hΓ0 : 0 < Γ') (hΓ1 : Γ' < 1) (hΓ_le : Γ' ≤ Γ)
    (h5 : (5 / Γ' ^ 2) * (Real.log n / constC4 c) ≤ cols k0) :
    MeasurableSet {ω | active (fun k : P ↦ B_obs k.1 ω) ∧ ∃ i ∈ T_of (fun k : P ↦ B_obs k.1 ω),
      Γ < |roundEstimate (T_of (fun k : P ↦ B_obs k.1 ω)) ‖WithLp.toLp 2 v0‖
        (boolGridToMat (B_obs k0 ω)) i - u i|} ∧
    μ.real {ω | active (fun k : P ↦ B_obs k.1 ω) ∧ ∃ i ∈ T_of (fun k : P ↦ B_obs k.1 ω),
      Γ < |roundEstimate (T_of (fun k : P ↦ B_obs k.1 ω)) ‖WithLp.toLp 2 v0‖
        (boolGridToMat (B_obs k0 ω)) i - u i|} ≤ 1 / (n : ℝ) ^ 2 := by
  classical
  have hind : IndepFun (fun ω (k : P) ↦ B_obs k.1 ω) (B_obs k0) μ := by
    simpa [Function.comp_def] using (hB_ind.indepFun_finset P {k0}
      (Finset.disjoint_singleton_right.mpr hk0) hB_meas).comp
      measurable_id (measurable_pi_apply ⟨k0, Finset.mem_singleton_self _⟩)
  refine indep_finite_partition_prob_le hind (measurable_pi_iff.mpr fun k ↦ hB_meas k.1)
    (hB_meas k0) cand T_of active (fun T M ↦ ∃ i ∈ T,
      Γ < |roundEstimate T ‖WithLp.toLp 2 v0‖ (boolGridToMat M) i - u i|) hT (by positivity)
    fun T hTm ↦ ?_
  have hc4 := constC4_pos hX0.c_pos; obtain ⟨hT2, hTk⟩ := hcand T hTm
  have hTn : T.card ≤ n := (Finset.card_le_univ T).trans_eq (Fintype.card_fin n)
  have hT0 : (0 : ℝ) < T.card := by positivity
  have hlog1 : Real.log ((n : ℝ) ^ 2 * T.card) ≤ 3 * Real.log n := by
    simpa [Nat.cast_mul, Nat.cast_pow] using
      log_nat_le_mul_log 3 (by positivity) (by nlinarith : n ^ 2 * T.card ≤ n ^ 3)
  have hlog2 : Real.log ((cols k0 + T.card + 2 : ℕ) : ℝ) ≤ 2 * Real.log n := by
    simpa using log_nat_le_mul_log 2 (by positivity) (by nlinarith : cols k0 + T.card + 2 ≤ n ^ 2)
  have hcond : (Real.log (1 / (1 / ((n : ℝ) ^ 2 * T.card))) +
      Real.log ((cols k0 + T.card + 2 : ℕ) : ℝ)) / (Γ' ^ 2 * constC4 c) ≤
      min (cols k0 : ℝ) T.card := by
    rw [min_eq_left (Nat.cast_le.mpr hTk), one_div_one_div]
    refine (div_le_div_of_nonneg_right (by linarith : Real.log ((n : ℝ) ^ 2 * T.card) +
      Real.log ((cols k0 + T.card + 2 : ℕ) : ℝ) ≤ 5 * Real.log n) (by positivity)).trans ?_
    rw [show 5 * Real.log n / (Γ' ^ 2 * constC4 c) = (5 / Γ' ^ 2) * (Real.log n / constC4 c) by
      ring]; exact h5
  let B (k : Fin T.card) : Set Ω := {ω | Γ' < |spectralEstimate ‖WithLp.toLp 2 v0‖
    (snap01 (submatrixRows T (X0 ω))) k - u (finsetElem T k)|}
  have hsub : B_obs k0 ⁻¹' {M | ∃ i ∈ T, Γ < |roundEstimate T ‖WithLp.toLp 2 v0‖
      (boolGridToMat M) i - u i|} ⊆ ⋃ k : Fin T.card, B k := fun ω ⟨i, hiT, hlt⟩ ↦ by
    refine Set.mem_iUnion.mpr ⟨(T.orderIsoOfFin rfl).symm ⟨i, hiT⟩, ?_⟩
    rw [hX0_eq ω, roundEstimate_apply_mem T _ _ hiT, show submatrixRows T (snap01 (X0 ω)) =
      snap01 (submatrixRows T (X0 ω)) by ext k j; simp [snap01_apply]] at hlt
    have hu_eq : u (finsetElem T ((T.orderIsoOfFin rfl).symm ⟨i, hiT⟩)) = u i :=
      congrArg (fun x : T ↦ u x.1) ((T.orderIsoOfFin rfl).apply_symm_apply ⟨i, hiT⟩)
    dsimp only [B]; rw [hu_eq]; exact lt_of_le_of_lt hΓ_le hlt
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_iUnion_fintype_le B).trans ((Finset.sum_le_sum fun k _ ↦
      (spectralEstimate_bad_snap01_le (submatrixRows_isBoundedRankOneModel hX0 T) hT2 hm0 hΓ0 hΓ1
        (by positivity) hcond k).2).trans_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
    mul_comm ((n : ℝ) ^ 2), ← div_div, div_self hT0.ne', one_div]

private lemma rounds_sound_and_stop {n : ℕ} {c α β : ℝ} {u : Fin n → ℝ} (hαβ : α < β)
    (hκpos : 0 < threshKappa c α β n) (vN_r : Fin (threshMaxRound α β + 1) → ℝ)
    (X_r : (r : Fin (threshMaxRound α β + 1)) → Matrix (Fin n) (Fin (threshRoundPulls c n r.1)) ℝ)
    (hgood_r : ∀ r : Fin (threshMaxRound α β + 1),
      (repairedThreshRounds n c α β vN_r X_r r.1).2.2.1 = false →
      ∀ i ∈ (repairedThreshRounds n c α β vN_r X_r r.1).1,
      |roundEstimate (repairedThreshRounds n c α β vN_r X_r r.1).1 (vN_r r) (X_r r) i - u i| ≤
        (2 : ℝ) ^ (-(r.1 : ℤ))) :
    let rnd := repairedThreshRounds n c α β vN_r X_r
    (∀ k ≤ threshMaxRound α β + 1, (∀ i ∈ (rnd k).2.1, α < u i) ∧
      (∀ i : Fin n, i ∉ (rnd k).1 → i ∉ (rnd k).2.1 → u i < β)) ∧
      (rnd (threshMaxRound α β + 1)).2.2.1 = true := by
  let rnd := repairedThreshRounds n c α β vN_r X_r
  have hsound k (hk : k ≤ threshMaxRound α β + 1) :
      (∀ i ∈ (rnd k).2.1, α < u i) ∧ (∀ i, i ∉ (rnd k).1 → i ∉ (rnd k).2.1 → u i < β) := by
    induction k with
    | zero => simp [rnd, repairedThreshRounds_zero]
    | succ r ih =>
      have hr : r < threshMaxRound α β + 1 := hk; obtain ⟨ihA, ihS⟩ := ih hr.le
      dsimp only [rnd] at *; rw [repairedThreshRounds_succ, dite_eq_left hr]
      cases hs : (repairedThreshRounds n c α β vN_r X_r r).2.2.1
      · rw [repairedThreshStep_active_eq hs]; dsimp only
        set st := repairedThreshRounds n c α β vN_r X_r r
        let Acc := roundAcc α r st.1 (vN_r ⟨r, hr⟩) (X_r ⟨r, hr⟩)
        let Rej := roundRej β r st.1 (vN_r ⟨r, hr⟩) (X_r ⟨r, hr⟩)
        split_ifs <;> refine ⟨fun i hi ↦ (Finset.mem_union.mp hi).elim (ihA i) fun h ↦ by
          linarith [(abs_sub_le_iff.mp (hgood_r ⟨r, hr⟩ hs i (Finset.mem_filter.mp h).1)).1,
            (Finset.mem_filter.mp h).2], fun i hiS' hiA' ↦ ?_⟩
        all_goals
          rw [Finset.mem_union, not_or] at hiA'
          by_cases hiS : i ∈ st.1
          · rcases Finset.mem_union.mp (by_contra fun hn ↦ hiS' (Finset.mem_sdiff.mpr ⟨hiS, hn⟩))
              with h | h
            · exact absurd h hiA'.2
            · linarith [(abs_sub_le_iff.mp (hgood_r ⟨r, hr⟩ hs i hiS)).2,
                (Finset.mem_filter.mp h).2]
          · exact ihS i hiS hiA'.1
      · rw [repairedThreshStep_def, ite_eq_left_iff.mpr fun h ↦ absurd hs h]; exact ⟨ihA, ihS⟩
  refine ⟨hsound, by_contra fun hnot ↦ ?_⟩
  have hfalse := Bool.eq_false_iff.mpr hnot
  have hsr := ((repairedThreshRounds_mono vN_r X_r (Nat.le_succ (threshMaxRound α β))).1 hfalse).1
  have hr : threshMaxRound α β < threshMaxRound α β + 1 := Nat.lt_succ_self _
  rw [repairedThreshRounds_succ, dite_eq_left hr, repairedThreshStep_active_eq hsr] at hfalse
  dsimp only at hfalse; set st := repairedThreshRounds n c α β vN_r X_r (threshMaxRound α β)
  have hS'_empty : st.1 \ (roundAcc α (threshMaxRound α β) st.1 (vN_r ⟨_, hr⟩) (X_r ⟨_, hr⟩) ∪
      roundRej β (threshMaxRound α β) st.1 (vN_r ⟨_, hr⟩) (X_r ⟨_, hr⟩)) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun i hiS' ↦ by
      obtain ⟨hiS, hi_not⟩ := Finset.mem_sdiff.mp hiS'
      exact (eliminated_of_rad_lt_half_diff hαβ.le (hgood_r ⟨_, hr⟩ hsr i hiS)
        (lt_of_lt_of_le (threshMaxRound_rad_lt hαβ) (div_le_div_of_nonneg_right
          (threshDifficulty_ge_sub α β (u i)) zero_le_two))).elim
        (fun h1 ↦ hi_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiS, h1⟩)))
        fun h2 ↦ hi_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiS, h2⟩))
  split_ifs at hfalse with hlt; rw [hS'_empty, Finset.card_empty] at hlt; omega

private lemma armPulls_le {n : ℕ} {c C α β : ℝ} {u : Fin n → ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hC1 : C < 1) (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1) (hn : 4 ≤ n)
    (hu : ∀ i, u i ∈ Icc c C) (vN_r : Fin (threshMaxRound α β + 1) → ℝ)
    (X_r : (r : Fin (threshMaxRound α β + 1)) → Matrix (Fin n) (Fin (threshRoundPulls c n r.1)) ℝ)
    (hgood_r : ∀ r : Fin (threshMaxRound α β + 1),
      (repairedThreshRounds n c α β vN_r X_r r.1).2.2.1 = false →
      ∀ i ∈ (repairedThreshRounds n c α β vN_r X_r r.1).1,
      |roundEstimate (repairedThreshRounds n c α β vN_r X_r r.1).1 (vN_r r) (X_r r) i - u i| ≤
        (2 : ℝ) ^ (-(r.1 : ℤ))) (i : Fin n) :
    (∑ r : Fin (threshMaxRound α β + 1),
      if (repairedThreshRounds n c α β vN_r X_r r.1).2.2.1 = false ∧
          i ∈ (repairedThreshRounds n c α β vN_r X_r r.1).1
        then (threshRoundPulls c n r.1 : ℝ) else 0) ≤
      1050 * Real.log n / (constC4 c * threshDifficulty α β (u i) ^ 2) := by
  let rnd := repairedThreshRounds n c α β vN_r X_r
  let R_i := Finset.univ.filter fun r : Fin (threshMaxRound α β + 1) ↦
    (rnd r.1).2.2.1 = false ∧ i ∈ (rnd r.1).1
  have hc4 := constC4_pos hc0; have hlog := log_ge_one_of_four_le hn
  by_cases hRi : R_i.Nonempty
  · set r_last := R_i.max' hRi; have hr_prop := (Finset.mem_filter.mp (Finset.max'_mem R_i hRi)).2
    have hle_sum : (∑ r : Fin (threshMaxRound α β + 1),
        if (rnd r.1).2.2.1 = false ∧ i ∈ (rnd r.1).1 then (threshRoundPulls c n r.1 : ℝ) else 0) ≤
        ∑ s ∈ Finset.range (r_last.1 + 1), (threshRoundPulls c n s : ℝ) := by
      rw [← Finset.sum_filter, ← Finset.sum_image (f := fun s ↦ (threshRoundPulls c n s : ℝ))
        (g := Fin.val) fun _ _ _ _ h ↦ Fin.ext h]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ hs ↦ by
        obtain ⟨r, hr, e⟩ := Finset.mem_image.mp hs
        exact e ▸ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' R_i r hr)))
        fun _ _ _ ↦ Nat.cast_nonneg _
    have hΓ_pos := lt_of_lt_of_le (sub_pos.mpr hαβ) (threshDifficulty_ge_sub α β (u i))
    have h4r_le : (4 : ℝ) ^ r_last.1 ≤ 16 / threshDifficulty α β (u i) ^ 2 := by
      rcases Nat.eq_zero_or_pos r_last.1 with hr0 | hrpos
      · have : threshDifficulty α β (u i) ≤ 1 := by
          have := hc0.le.trans (hu i).1; have := (hu i).2.trans hC1.le
          rw [threshDifficulty_def]; split_ifs <;> linarith
        rw [hr0, pow_zero, le_div_iff₀ (sq_pos_of_pos hΓ_pos)]; nlinarith
      · set r_prev : Fin (threshMaxRound α β + 1) := ⟨r_last.1 - 1, by omega⟩
        have hmono := (repairedThreshRounds_mono vN_r X_r
          (show r_prev.1 ≤ r_last.1 by dsimp [r_prev]; omega)).1 hr_prop.1
        have hle_rad : threshDifficulty α β (u i) / 2 ≤ (2 : ℝ) ^ (-(r_prev.1 : ℤ)) :=
          by_contra fun hnot ↦ by
            have hi_curr : i ∈ (rnd (r_prev.1 + 1)).1 := by
              simpa [r_prev, show r_last.1 - 1 + 1 = r_last.1 by omega] using hr_prop.2
            dsimp only [rnd] at hi_curr; rw [repairedThreshRounds_succ, dite_eq_left r_prev.2,
              repairedThreshStep_active_eq hmono.1] at hi_curr; dsimp only at hi_curr
            have hi_u : i ∈ roundAcc α r_prev.1 (rnd r_prev.1).1 (vN_r r_prev) (X_r r_prev) ∪
                roundRej β r_prev.1 (rnd r_prev.1).1 (vN_r r_prev) (X_r r_prev) :=
              (eliminated_of_rad_lt_half_diff hαβ.le (hgood_r r_prev hmono.1 i (hmono.2 hr_prop.2))
                (lt_of_not_ge hnot)).elim
                (fun h1 ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmono.2 hr_prop.2, h1⟩))
                fun h2 ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmono.2 hr_prop.2, h2⟩)
            split_ifs at hi_curr <;> exact (Finset.mem_sdiff.mp hi_curr).2 hi_u
        rw [zpow_neg, zpow_natCast, le_inv_comm₀ (by positivity) (by positivity), inv_div]
          at hle_rad
        have hsq := pow_le_pow_left₀ (by positivity) hle_rad 2
        rw [← pow_mul, mul_comm r_prev.1 2, pow_mul, div_pow] at hsq; norm_num at hsq
        rw [show r_last.1 = r_prev.1 + 1 by dsimp [r_prev]; omega, pow_succ', div_eq_mul_inv]
        rw [div_eq_mul_inv] at hsq; linarith
    refine (hle_sum.trans (sum_threshRoundPulls_le hc0 hc1 hn r_last.1)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4r_le (by positivity))
        (by positivity)).trans ?_)
    rw [show (196 / 3 : ℝ) * (16 / threshDifficulty α β (u i) ^ 2) * (Real.log n / constC4 c) =
      (3136 / 3 : ℝ) * Real.log n / (constC4 c * threshDifficulty α β (u i) ^ 2) by
      field_simp [hΓ_pos.ne', hc4.ne']; ring]; gcongr; norm_num
  · rw [Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦
      absurd ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩⟩ hRi]; positivity

private lemma budget_small_total_le {n : ℕ} {c α β : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hαβ : α < β) (hβα : β - α ≤ 1) (hn : 4 ≤ n) (S_C A_small : Finset (Fin n))
    (hSC_card : S_C.card = threshKappa c α β n) (hA_card : A_small.card = threshKappa c α β n)
    (armPulls : Fin n → ℝ) (harm_max : ∀ i, armPulls i ≤
      1050 * (Real.log n / (constC4 c * (β - α) ^ 2))) :
    (∑ i ∈ A_small, armPulls i) + (S_C.card * threshCleanupPulls c α β n : ℝ) ≤
      2 * (1200 * Real.log n / (constC4 c * (β - α) ^ 2)) ^ 2 := by
  let X := Real.log n / (constC4 c * (β - α) ^ 2); have hc4 := constC4_pos hc0
  have := log_ge_one_of_four_le hn; have := constC4_le_div_18 hc0 hc1
  have := pow_le_one₀ (n := 2) (sub_nonneg.mpr hαβ.le) hβα
  have hX_ge : 1 ≤ X := (le_div_iff₀ (mul_pos hc4 (sq_pos_of_pos (sub_pos.mpr hαβ)))).mpr
    (by nlinarith)
  have hκ_le : (threshKappa c α β n : ℝ) ≤ 1201 * X := by
    rw [threshKappa_def, show 1200 * Real.log n / (constC4 c * (β - α) ^ 2) = 1200 * X by
      dsimp [X]; ring]
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 1200 * X)]
  have htC_le : (threshCleanupPulls c α β n : ℝ) ≤ 25 * X := by
    rw [threshCleanupPulls_def, show 24 * Real.log n / (constC4 c * (β - α) ^ 2) = 24 * X by
      dsimp [X]; ring]
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 24 * X)]
  have hA_le : ∑ i ∈ A_small, armPulls i ≤ (threshKappa c α β n : ℝ) * (1050 * X) :=
    (Finset.sum_le_sum fun i _ ↦ harm_max i).trans_eq (by simp [hA_card, X])
  have hC_le : (S_C.card * threshCleanupPulls c α β n : ℝ) ≤ (threshKappa c α β n : ℝ) * (25 * X) :=
    hSC_card ▸ mul_le_mul_of_nonneg_left htC_le (Nat.cast_nonneg _)
  have := mul_le_mul_of_nonneg_right hκ_le (by positivity : 0 ≤ 1075 * X)
  rw [show 1200 * Real.log n / (constC4 c * (β - α) ^ 2) = 1200 * X by dsimp [X]; ring]
  nlinarith [sq_nonneg X]

/-- Repaired Theorem 3 (`thm:thresh_bdt_main`, `eq:thresholdingtotal1`, `adaptivity.tex:229-244`,
`app_spectral.tex:478-532`). -/
theorem repairedThreshAlg_correct_and_budget {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c C α β : ℝ} {u : Fin n → ℝ}
    {v_round : (r : Fin (threshMaxRound α β + 1)) → Fin (threshRoundPulls c n r.1) → ℝ}
    {X_round : (r : Fin (threshMaxRound α β + 1)) →
      Ω → Matrix (Fin n) (Fin (threshRoundPulls c n r.1)) ℝ}
    {v_clean : Fin (threshCleanupPulls c α β n) → ℝ}
    {X_clean : Ω → Matrix (Fin n) (Fin (threshCleanupPulls c α β n)) ℝ}
    (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1) (hn : 4 ≤ n)
    (hgap : Real.sqrt (1200 * Real.log n / (constC4 c * n)) < β - α)
    (hX_round : ∀ r : Fin (threshMaxRound α β + 1),
      IsBoundedRankOneModel n (threshRoundPulls c n r.1) μ c C u (v_round r) (X_round r))
    (hX_clean : IsBoundedRankOneModel n (threshCleanupPulls c α β n) μ c C u v_clean X_clean)
    (hindep : iIndepFun
      (β := fun k : Option (Fin (threshMaxRound α β + 1)) ↦
        Matrix (Fin n) (Fin (Option.elim k (threshCleanupPulls c α β n)
          (fun r ↦ threshRoundPulls c n r.1))) ℝ)
      (fun k ω ↦ match k with | some r => X_round r ω | none => X_clean ω) μ) :
    1 - 2 / (n : ℝ) ≤
      μ.real {ω |
        let res := repairedThreshRun n c α β (fun r ↦ ‖WithLp.toLp 2 (v_round r)‖)
          (fun r ↦ X_round r ω) ‖WithLp.toLp 2 v_clean‖ (X_clean ω)
        {i : Fin n | β < u i} ⊆ (res.1 : Set (Fin n)) ∧
          (res.1 : Set (Fin n)) ⊆ {i : Fin n | α < u i} ∧
          (res.2 : ℝ) ≤ 2 * (1200 * Real.log n / (constC4 c * (β - α) ^ 2)) ^ 2 +
            ∑ ℓ ∈ Finset.Icc (threshKappa c α β n) (n - 1),
              1050 * Real.log n /
                (constC4 c * threshDifficultySorted α β u ⟨min ℓ (n - 1), by omega⟩ ^ 2)} := by
  have _ := hX_clean.isRankOne.isProbabilityMeasure
  have hc0 := hX_clean.c_pos; have hc1 := hX_clean.c_lt_one; have hC1 := hX_clean.C_lt_one
  have hc4 := constC4_pos hc0; have hkn := threshKappa_le_n hc0 hαβ (by omega) hgap
  have hrmax := threshMaxRound_add_one_le_n hc0 hc1 hαβ (by linarith) hn hgap
  have hκ2 := threshKappa_ge_two hc0 hc1 hαβ (by linarith) hn
  have hlog := log_ge_one_of_four_le hn; have hlog_pos : 0 < Real.log n := by linarith
  let cols (k : Option (Fin (threshMaxRound α β + 1))) : ℕ :=
    Option.elim k (threshCleanupPulls c α β n) (fun r ↦ threshRoundPulls c n r.1)
  let B_obs : ∀ k : Option (Fin (threshMaxRound α β + 1)), Ω → Fin n → Fin (cols k) → Bool :=
    fun k ω i j ↦ match k with
      | some r => decide (X_round r ω i j = 1) | none => decide (X_clean ω i j = 1)
  have hB_meas k : Measurable (B_obs k) := by cases k with
    | some r => exact measurable_boolGrid_from_real (hX_round r).isRankOne.measurable_entry
    | none => exact measurable_boolGrid_from_real hX_clean.isRankOne.measurable_entry
  have hB_ind : iIndepFun B_obs μ :=
    (hindep.comp (fun _ M i j ↦ decide (M i j = 1)) fun _ ↦ measurable_boolGrid_from_real
      fun i j ↦ (measurable_pi_apply j).comp (measurable_pi_apply i)).congr fun k ↦
      .of_eq (funext fun ω ↦ by cases k <;> rfl)
  have hbg {r m : ℕ} (M : Matrix (Fin r) (Fin m) ℝ) :
      boolGridToMat (fun i j ↦ decide (M i j = 1)) = snap01 M := by
    ext i j; simp only [boolGridToMat, Matrix.of_apply, snap01_apply]; split_ifs <;> simp_all
  let vN_r r := ‖WithLp.toLp 2 (v_round r)‖; let vN_c := ‖WithLp.toLp 2 v_clean‖
  let rounds_snap ω :=
    repairedThreshRounds n c α β vN_r (fun r ↦ boolGridToMat (B_obs (some r) ω))
  let B_round (r : Fin (threshMaxRound α β + 1)) : Set Ω :=
    {ω | (rounds_snap ω r.1).2.2.1 = false ∧ ∃ i ∈ (rounds_snap ω r.1).1, (2 : ℝ) ^ (-(r.1 : ℤ)) <
      |roundEstimate (rounds_snap ω r.1).1 (vN_r r) (boolGridToMat (B_obs (some r) ω)) i - u i|}
  let S_C_snap (ω : Ω) := let st := rounds_snap ω (threshMaxRound α β + 1)
    if st.2.2.1 then st.2.2.2.1 else takeFirst (threshKappa c α β n) st.1
  let B_clean : Set Ω := {ω | ∃ i ∈ S_C_snap ω,
    (β - α) / 2 < |roundEstimate (S_C_snap ω) vN_c (boolGridToMat (B_obs none ω)) i - u i|}
  have hBr (r : Fin (threshMaxRound α β + 1)) :
      MeasurableSet (B_round r) ∧ μ.real (B_round r) ≤ 1 / (n : ℝ) ^ 2 := by
    let P := (Finset.univ.filter fun s : Fin (threshMaxRound α β + 1) ↦ s.1 < r.1).image some
    let g (x : ∀ k : P, Fin n → Fin (cols k.1) → Bool) := repairedThreshRounds n c α β vN_r
      (fun s ↦ if hs : some s ∈ P then boolGridToMat (x ⟨some s, hs⟩) else 0) r.1
    have hst ω : rounds_snap ω r.1 = g (fun k : P ↦ B_obs k.1 ω) :=
      repairedThreshRounds_congr_lt vN_r r.1 fun s hs ↦ by
        have : some s ∈ P :=
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
        simp [this]
    let Γ' : ℝ := if r.1 = 0 then 1 / 2 else (2 : ℝ) ^ (-(r.1 : ℤ))
    have hΓ : 0 < Γ' ∧ Γ' < 1 ∧ Γ' ≤ (2 : ℝ) ^ (-(r.1 : ℤ)) ∧ 5 / Γ' ^ 2 ≤ 48 * (4 : ℝ) ^ r.1 := by
      by_cases h0 : r.1 = 0
      · simp [Γ', h0]; norm_num
      · simp only [Γ', h0, ↓reduceIte, le_rfl, true_and]; refine ⟨by positivity, ?_, ?_⟩
        · rw [zpow_neg, zpow_natCast, inv_lt_one_iff₀]; exact Or.inr (one_lt_pow₀ (by norm_num) h0)
        · rw [zpow_neg, zpow_natCast, inv_pow, div_inv_eq_mul, ← pow_mul, mul_comm r.1 2,
            pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
          linarith [show (0 : ℝ) ≤ (4 : ℝ) ^ r.1 by positivity]
    have h5 : (5 / Γ' ^ 2) * (Real.log n / constC4 c) ≤ threshRoundPulls c n r.1 :=
      (mul_le_mul_of_nonneg_right hΓ.2.2.2 (div_nonneg hlog_pos.le hc4.le)).trans
        ((le_of_eq (by ring)).trans (Nat.le_ceil _))
    have hm : 0 < cols (some r) := show 0 < threshRoundPulls c n r.1 from by
      rw [threshRoundPulls_def, Nat.ceil_pos]; positivity
    have hobs := obs_bad_prob_le hB_meas hB_ind P (some r) (by simp [P]) (hX_round r)
      (fun ω ↦ hbg _) hn hm (Finset.univ.filter fun T : Finset (Fin n) ↦
        threshKappa c α β n ≤ T.card) (fun x ↦ (g x).1) (fun x ↦ (g x).2.2.1 = false)
      (fun ω hf ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← hst ω] at hf ⊢; exact (repairedThreshRounds_inv vN_r _ hkn r.1).1 hf⟩)
      (fun T hT ↦ ⟨hκ2.trans (Finset.mem_filter.mp hT).2, (threshRoundPulls_le_threshKappa hc0 hαβ
        (by linarith) (Nat.lt_succ_iff.mp r.2)).trans (Finset.mem_filter.mp hT).2⟩)
      hΓ.1 hΓ.2.1 hΓ.2.2.1 h5
    have hBr_eq : B_round r = {ω | (g fun k ↦ B_obs k.1 ω).2.2.1 = false ∧
        ∃ i ∈ (g fun k ↦ B_obs k.1 ω).1, (2 : ℝ) ^ (-(r.1 : ℤ)) <
          |roundEstimate (g fun k ↦ B_obs k.1 ω).1 ‖WithLp.toLp 2 (v_round r)‖
            (boolGridToMat (B_obs (some r) ω)) i - u i|} := by
      ext ω; dsimp only [B_round, vN_r, mem_ofPred_eq]; rw [hst]
    exact ⟨hBr_eq ▸ hobs.1, hBr_eq ▸ hobs.2⟩
  have hBc : MeasurableSet B_clean ∧ μ.real B_clean ≤ 1 / (n : ℝ) ^ 2 := by
    let P := (Finset.univ : Finset (Fin (threshMaxRound α β + 1))).image some
    let g (x : ∀ k : P, Fin n → Fin (cols k.1) → Bool) : Finset (Fin n) :=
      let st := repairedThreshRounds n c α β vN_r (fun s ↦ if hs : some s ∈ P then
        boolGridToMat (x ⟨some s, hs⟩) else 0) (threshMaxRound α β + 1)
      if st.2.2.1 then st.2.2.2.1 else takeFirst (threshKappa c α β n) st.1
    have hsc ω : S_C_snap ω = g (fun k : P ↦ B_obs k.1 ω) := by
      have hst := repairedThreshRounds_congr_lt vN_r (threshMaxRound α β + 1)
        (X₁ := fun s ↦ boolGridToMat (B_obs (some s) ω))
        (X₂ := fun s ↦ if hs : some s ∈ P then boolGridToMat (B_obs (some s) ω) else 0)
        fun s _ ↦ by have : some s ∈ P := Finset.mem_image_of_mem _ (Finset.mem_univ s); simp [this]
      dsimp only [S_C_snap, g, rounds_snap]; rw [hst]
    have h5 : (5 / ((β - α) / 2) ^ 2) * (Real.log n / constC4 c) ≤ threshCleanupPulls c α β n :=
      (le_of_eq (by field_simp [(sub_pos.mpr hαβ).ne', hc4.ne']; ring)).trans
        ((div_le_div_of_nonneg_right (by linarith : 20 * Real.log n ≤ 24 * Real.log n)
          (by positivity)).trans (Nat.le_ceil _))
    have hm : 0 < cols none := show 0 < threshCleanupPulls c α β n from by
      rw [threshCleanupPulls_def, Nat.ceil_pos]; have := sub_pos.mpr hαβ; positivity
    have hobs := obs_bad_prob_le hB_meas hB_ind P none (by simp [P]) hX_clean (fun ω ↦ hbg _) hn hm
      (Finset.univ.filter fun T : Finset (Fin n) ↦ T.card = threshKappa c α β n) g (fun _ ↦ True)
      (fun ω _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← hsc ω]; have hinv := repairedThreshRounds_inv vN_r
          (fun s ↦ boolGridToMat (B_obs (some s) ω)) hkn (threshMaxRound α β + 1)
        dsimp only [S_C_snap, rounds_snap]
        cases hstop : (rounds_snap ω (threshMaxRound α β + 1)).2.2.1
        · simp [card_takeFirst, min_eq_left (hinv.1 hstop)]
        · simp [(hinv.2 hstop).1]⟩)
      (fun T hT ↦ ⟨(Finset.mem_filter.mp hT).2 ▸ hκ2,
        (Finset.mem_filter.mp hT).2 ▸ threshCleanupPulls_le_threshKappa hc0 hαβ hn⟩)
      (by linarith) (by linarith) le_rfl h5
    have hBc_eq : B_clean = {ω | True ∧ ∃ i ∈ g fun k ↦ B_obs k.1 ω,
        (β - α) / 2 < |roundEstimate (g fun k ↦ B_obs k.1 ω) ‖WithLp.toLp 2 v_clean‖
          (boolGridToMat (B_obs none ω)) i - u i|} := by
      ext ω; dsimp only [B_clean, vN_c, mem_ofPred_eq]; rw [hsc]; simp only [true_and]
    exact ⟨hBc_eq ▸ hobs.1, hBc_eq ▸ hobs.2⟩
  let Bad : Set Ω := (⋃ r : Fin (threshMaxRound α β + 1), B_round r) ∪ B_clean
  have hgood_prob : 1 - 2 / (n : ℝ) ≤ μ.real Badᶜ := by
    have hn_pos : (0 : ℝ) < n := by positivity
    have hU : μ.real (⋃ r, B_round r) ≤ ((threshMaxRound α β + 1 : ℕ) : ℝ) / (n : ℝ) ^ 2 :=
      (measureReal_iUnion_fintype_le B_round).trans ((Finset.sum_le_sum fun r _ ↦
        (hBr r).2).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]))
    have h1 : ((threshMaxRound α β + 1 : ℕ) : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hn_pos]
      nlinarith [show ((threshMaxRound α β + 1 : ℕ) : ℝ) ≤ n from Nat.cast_le.mpr hrmax]
    have h2 : 1 / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := div_le_div_of_nonneg_left zero_le_one hn_pos
      (by nlinarith [show (1 : ℝ) ≤ n from by exact_mod_cast (by omega : 1 ≤ n)])
    rw [probReal_compl_eq_one_sub (μ := μ)
      ((MeasurableSet.iUnion fun r ↦ (hBr r).1).union hBc.1)]
    linarith [(measureReal_union_le _ _ : μ.real Bad ≤ _), hU.trans h1, hBc.2.trans h2,
      show (2 : ℝ) / n = 1 / n + 1 / n by ring]
  have hae_r : ∀ᵐ ω ∂μ, ∀ r : Fin (threshMaxRound α β + 1),
      X_round r ω = boolGridToMat (B_obs (some r) ω) := ae_all_iff.mpr fun r ↦
    (ae_eq_snap01 (hX_round r).isRankOne).mono fun ω hω ↦ hω.trans (hbg _).symm
  have hae_c : ∀ᵐ ω ∂μ, X_clean ω = boolGridToMat (B_obs none ω) :=
    (ae_eq_snap01 hX_clean.isRankOne).mono fun ω hω ↦ hω.trans (hbg _).symm
  refine hgood_prob.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [hae_r, hae_c] with ω hω_r hω_c hω_nb
  let rnd := repairedThreshRounds n c α β vN_r (fun s ↦ X_round s ω)
  have hrnd : rounds_snap ω = rnd := by dsimp [rounds_snap, rnd]; rw [funext hω_r]; rfl
  let r_max := threshMaxRound α β; let κ' := threshKappa c α β n
  have hgood_r (r : Fin (r_max + 1)) (hs : (rnd r.1).2.2.1 = false) (i : Fin n)
      (hi : i ∈ (rnd r.1).1) :
      |roundEstimate (rnd r.1).1 (vN_r r) (X_round r ω) i - u i| ≤ (2 : ℝ) ^ (-(r.1 : ℤ)) := by
    have hnb : ω ∉ B_round r := fun h ↦ hω_nb (mem_union_left _ (mem_iUnion.mpr ⟨r, h⟩))
    simp only [B_round, mem_ofPred_eq, not_and, not_exists, not_lt] at hnb
    rw [hrnd, ← hω_r r] at hnb; exact hnb hs i hi
  obtain ⟨hround_sound, hstop_end⟩ :=
    rounds_sound_and_stop hαβ (by omega) vN_r (fun s ↦ X_round s ω) hgood_r
  have hinv_end := (repairedThreshRounds_inv vN_r _ hkn (r_max + 1)).2 hstop_end
  set st_end := rnd (r_max + 1)
  have hSC_eq : (if st_end.2.2.1 then st_end.2.2.2.1 else takeFirst κ' st_end.1) = st_end.2.2.2.1 :=
    ite_eq_left_iff.mpr fun h ↦ absurd hstop_end h
  have hgood_c : ∀ i ∈ st_end.2.2.2.1,
      |roundEstimate st_end.2.2.2.1 vN_c (X_clean ω) i - u i| ≤ (β - α) / 2 := fun i hi ↦ by
    have hnc : ω ∉ B_clean := fun h ↦ hω_nb (mem_union_right _ h)
    dsimp only [B_clean, mem_ofPred_eq] at hnc; push Not at hnc
    dsimp only [S_C_snap] at hnc; rw [hrnd, hSC_eq, ← hω_c] at hnc; exact hnc i hi
  dsimp only; rw [repairedThreshRun_def]; dsimp only; rw [hSC_eq]
  obtain ⟨hA_sound, hS_sound⟩ := hround_sound (r_max + 1) le_rfl
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
  · simp only [Finset.mem_coe, Finset.mem_union]; dsimp only [mem_ofPred_eq] at hi
    by_cases hiA : i ∈ st_end.2.1; · exact Or.inl hiA
    · have hiS : i ∈ st_end.1 := by_contra fun hn ↦ absurd (hS_sound i hn hiA) (not_lt.mpr hi.le)
      exact Or.inr (Finset.mem_filter.mpr ⟨hinv_end.2 hiS,
        by linarith [(abs_sub_le_iff.mp (hgood_c i (hinv_end.2 hiS))).2]⟩)
  · simp only [Finset.mem_coe, Finset.mem_union] at hi; dsimp only [mem_ofPred_eq] at hi ⊢
    rcases hi with hiA | hiCA; · exact hA_sound i hiA
    · linarith [(abs_sub_le_iff.mp (hgood_c i (Finset.mem_filter.mp hiCA).1)).1,
        (Finset.mem_filter.mp hiCA).2]
  · let armPulls (i : Fin n) : ℝ := ∑ r : Fin (r_max + 1),
      if (rnd r.1).2.2.1 = false ∧ i ∈ (rnd r.1).1 then (threshRoundPulls c n r.1 : ℝ) else 0
    have hq_cast : (st_end.2.2.2.2 : ℝ) = ∑ i : Fin n, armPulls i := by
      rw [repairedThreshRounds_queries_eq, Nat.cast_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; dsimp only [armPulls, rnd]
      cases hs : (repairedThreshRounds n c α β vN_r (fun s ↦ X_round s ω) r.1).2.2.1 <;>
        simp [Finset.sum_ite_mem]
    have harm_gamma (i : Fin n) := armPulls_le hc0 hc1 hC1 hα0 hαβ hβ1 hn hX_clean.u_mem
      vN_r (fun s ↦ X_round s ω) hgood_r i
    let A_small := (Finset.univ.filter fun ℓ : Fin n ↦ ℓ.1 < κ').image (threshOrder α β u)
    have hA_card : A_small.card = κ' := by
      rw [Finset.card_image_of_injective _ (threshOrder α β u).injective, card_filter_lt_fin hkn]
    have hsmall_total := budget_small_total_le hc0 hc1 hαβ (by linarith) hn st_end.2.2.2.1 A_small
      hinv_end.1 hA_card armPulls fun i ↦ (harm_gamma i).trans (by
        have := threshDifficulty_ge_sub α β (u i); rw [mul_div_assoc']; gcongr)
    have hrem_total : ∑ i ∈ Finset.univ \ A_small, armPulls i ≤
        ∑ ℓ ∈ Finset.Icc κ' (n - 1), 1050 * Real.log n /
          (constC4 c * threshDifficultySorted α β u ⟨min ℓ (n - 1), by omega⟩ ^ 2) :=
      (Finset.sum_le_sum fun i _ ↦ harm_gamma i).trans_eq (Finset.sum_bij
        (fun i _ ↦ ((threshOrder α β u).symm i).1)
        (fun i hi ↦ Finset.mem_Icc.mpr ⟨by_contra fun hlt ↦ (Finset.mem_sdiff.mp hi).2
          (Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩,
            Equiv.apply_symm_apply _ i⟩), by omega⟩)
        (fun _ _ _ _ h ↦ (threshOrder α β u).symm.injective (Fin.ext h))
        (fun ℓ hℓ ↦ ⟨threshOrder α β u ⟨ℓ, by have := (Finset.mem_Icc.mp hℓ).2; omega⟩,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
            simp only [A_small, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            rintro ⟨ℓ', hℓ', heq⟩
            have he := congrArg Fin.val ((threshOrder α β u).injective heq); dsimp at he
            have := (Finset.mem_Icc.mp hℓ).1; omega⟩, by simp⟩)
        fun i _ ↦ by
          rw [show (⟨min ((threshOrder α β u).symm i).1 (n - 1), by omega⟩ : Fin n) =
            (threshOrder α β u).symm i from Fin.ext (min_eq_left (by omega)),
            threshDifficultySorted_def, Equiv.apply_symm_apply])
    push_cast; change (st_end.2.2.2.2 : ℝ) + (st_end.2.2.2.1.card : ℝ) * _ ≤ _
    rw [hq_cast, ← Finset.sum_sdiff (Finset.subset_univ A_small),
      add_comm (∑ i ∈ Finset.univ \ A_small, _)]; linarith
end RepairedTheorem3

end Papers.arxiv_2011_04832
