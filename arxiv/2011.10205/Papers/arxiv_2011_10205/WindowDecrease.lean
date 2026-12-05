module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Gaitonde, Eva Tardos, "Virtues of
   Patience in Strategic Queuing Systems", arXiv:2011.10205 (v1),
   https://arxiv.org/abs/2011.10205. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10205.Defs
public import Papers.arxiv_2011_10205.ProbabilityTools
public import Papers.arxiv_2011_10205.QueuingModel
public import Papers.arxiv_2011_10205.RateProperties

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.ConditionalProbability

/-!
# General Adapted Window Age-Decrease Engine

This module extracts and formalizes the general conditional-probability, shifted-filtration Azuma,
and adapted block-tail window age-decrease engine underlying Lemma C.1 in
`arXiv:2011.10205v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_10205.measureReal_inter_eq_cond_mul`,
  `Papers.arxiv_2011_10205.condExp_cond_ae_eq`,
  `Papers.arxiv_2011_10205.shiftFiltration`,
  `Papers.arxiv_2011_10205.shiftFiltration_apply`,
  `Papers.arxiv_2011_10205.measureReal_inter_sum_le_of_condExp_ge`,
  `Papers.arxiv_2011_10205.measureReal_inter_sum_ge_of_condExp_le`: conditional probability
  factorization, conditional expectation invariance, shifted filtrations, and conditioned
  `[0, M]`-valued Azuma–Hoeffding tail bounds.
* `Papers.arxiv_2011_10205.evalAge_window_decrease_of_block_tail_arbitrary_window`,
  `Papers.arxiv_2011_10205.evalAge_window_decrease_of_block_tail`: general adapted window
  age-decrease engine parameterized by block tail exponent `γ ∈ (0, 1]`.

## Source correspondence

* Conditional Azuma and adapted block-tail decrease engine (`arXiv:2011.10205v1`,
  Lemma C.1): `measureReal_inter_sum_le_of_condExp_ge`,
  `measureReal_inter_sum_ge_of_condExp_le`,
  `evalAge_window_decrease_of_block_tail_arbitrary_window`,
  `evalAge_window_decrease_of_block_tail`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2011_10205

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Conditional probability and shifted-filtration Azuma helpers -/

/-- Product formula for the real-valued conditional probability of an intersection:
`P.real (E ∩ S) = (ProbabilityTheory.cond P E).real S * P.real E`. -/
theorem measureReal_inter_eq_cond_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {E S : Set Ω} (hE : MeasurableSet E) :
    P.real (E ∩ S) = (ProbabilityTheory.cond P E).real S * P.real E := by
  rw [measureReal_def, measureReal_def, measureReal_def,
    ← ProbabilityTheory.cond_mul_eq_inter hE, ENNReal.toReal_mul]

private lemma integrable_cond_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : Set Ω} (hE_meas : MeasurableSet E)
    (hE_ne : P E ≠ 0) {f : Ω → ℝ} (hf : Integrable f P) :
    Integrable f (ProbabilityTheory.cond P E) := by
  have hle : ProbabilityTheory.cond P E ≤ (P E)⁻¹ • P := by
    refine Measure.le_iff.mpr fun s _ ↦ ?_
    rw [ProbabilityTheory.cond_apply hE_meas, smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (measure_mono Set.inter_subset_right) zero_le
  exact (hf.smul_measure (ENNReal.inv_ne_top.mpr hE_ne)).mono_measure hle

/-- Conditioning `P` on an `m`-measurable positive-probability event `E` preserves `P[f | m]`
almost everywhere under `ProbabilityTheory.cond P E`. -/
theorem condExp_cond_ae_eq {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {E : Set Ω}
    (hE : MeasurableSet[m] E) (hE_ne : P E ≠ 0) {f : Ω → ℝ} (hf : Integrable f P) :
    P[f | m] =ᵐ[ProbabilityTheory.cond P E] (ProbabilityTheory.cond P E)[f | m] := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond P E) :=
    ProbabilityTheory.cond_isProbabilityMeasure hE_ne
  have hE_mΩ : MeasurableSet[mΩ] E := hm E hE
  have hf_Q : @Integrable ℝ _ _ Ω mΩ f (ProbabilityTheory.cond P E) :=
    @integrable_cond_of_integrable Ω mΩ P E hE_mΩ hE_ne f hf
  have hce_Q : @Integrable ℝ _ _ Ω mΩ (P[f | m]) (ProbabilityTheory.cond P E) :=
    @integrable_cond_of_integrable Ω mΩ P E hE_mΩ hE_ne (P[f | m]) integrable_condExp
  refine @ae_eq_condExp_of_forall_setIntegral_eq Ω ℝ m mΩ (ProbabilityTheory.cond P E)
    _ _ _ hm _ f (P[f | m]) hf_Q (fun s _ _ ↦ hce_Q.integrableOn) (fun s hs _ ↦ ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable
  have hs_mΩ : MeasurableSet[mΩ] s := hm s hs
  have hpe_pos : 0 < (P E).toReal := ENNReal.toReal_pos hE_ne (measure_ne_top P E)
  have h1 := @Measure.toNNReal_smul_integral_cond_eq_setIntegral Ω mΩ ℝ _ _ P E
    (s.indicator (P[f | m])) (measure_ne_top P E)
  have h2 := @Measure.toNNReal_smul_integral_cond_eq_setIntegral Ω mΩ ℝ _ _ P E
    (s.indicator f) (measure_ne_top P E)
  rw [integral_indicator hs_mΩ, integral_indicator hs_mΩ,
    Measure.restrict_restrict hs_mΩ, Set.inter_comm,
    NNReal.smul_def, smul_eq_mul] at h1 h2
  have hce_eq : ∫ x in E ∩ s, P[f | m] x ∂P = ∫ x in E ∩ s, f x ∂P :=
    setIntegral_condExp hm hf (hE.inter hs)
  exact mul_left_cancel₀ hpe_pos.ne' (h1.trans (hce_eq.trans h2.symm))

/-- Time-shifted filtration `k ↦ ℱ (t₀ + k)` starting at deterministic step `t₀`. -/
def shiftFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℕ mΩ)
    (t₀ : ℕ) : Filtration ℕ mΩ where
  seq k := ℱ (t₀ + k)
  mono' _ _ hij := ℱ.mono (Nat.add_le_add_left hij t₀)
  le' k := ℱ.le (t₀ + k)

/-- Unfolding lemma for `shiftFiltration`: `(shiftFiltration ℱ t₀) k = ℱ (t₀ + k)`. -/
@[simp] theorem shiftFiltration_apply {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℕ mΩ) (t₀ k : ℕ) : shiftFiltration ℱ t₀ k = ℱ (t₀ + k) := by rfl

/-- Conditioned lower-tail Azuma bound over `[t₀, t₀ + w)` for `[0, M]`-valued processes
with `P[Y k | ℱ (t₀ + k)] ≥ᵐ μ_val`, intersected with an `ℱ t₀`-measurable event `E₀`. -/
theorem measureReal_inter_sum_le_of_condExp_ge {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {Y : ℕ → Ω → ℝ}
    {t₀ w : ℕ} {M μ_val u : ℝ} {E₀ : Set Ω} (hE₀ : MeasurableSet[ℱ t₀] E₀)
    (hM : 0 < M) (hu : 0 ≤ u)
    (hY_meas : ∀ k < w, StronglyMeasurable[ℱ (t₀ + k + 1)] (Y k))
    (hY_mem : ∀ k < w, ∀ᵐ ω ∂P, Y k ω ∈ Set.Icc 0 M)
    (hY_ce : ∀ k < w, (fun _ ↦ μ_val) ≤ᵐ[P] P[Y k | ℱ (t₀ + k)]) :
    P.real (E₀ ∩ {ω | ∑ k ∈ Finset.range w, Y k ω ≤ (w : ℝ) * μ_val - u}) ≤
      Real.exp (-2 * u ^ 2 / ((w : ℝ) * M ^ 2)) * P.real E₀ := by
  have hE₀_mΩ : MeasurableSet E₀ := ℱ.le t₀ E₀ hE₀
  by_cases hE₀_ne : P E₀ = 0
  · simp [measureReal_def, hE₀_ne, measure_mono_null Set.inter_subset_left hE₀_ne]
  · have : IsProbabilityMeasure (ProbabilityTheory.cond P E₀) :=
      ProbabilityTheory.cond_isProbabilityMeasure hE₀_ne
    let 𝒢 := shiftFiltration ℱ t₀
    have hY_int : ∀ k < w, Integrable (Y k) P := fun k hk ↦ (integrable_const M).mono'
      ((hY_meas k hk).mono (ℱ.le (t₀ + k + 1))).aestronglyMeasurable
      ((hY_mem k hk).mono fun _ hω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg hω.1]; exact hω.2)
    have hQ_ce : ∀ k < w, (fun _ ↦ μ_val) ≤ᵐ[ProbabilityTheory.cond P E₀]
        (ProbabilityTheory.cond P E₀)[Y k | 𝒢 k] := fun k hk ↦ by
      have hE₀_gk : MeasurableSet[𝒢 k] E₀ :=
        shiftFiltration_apply ℱ t₀ k ▸ ℱ.mono (Nat.le_add_right t₀ k) E₀ hE₀
      have hae : (fun _ ↦ μ_val) ≤ᵐ[ProbabilityTheory.cond P E₀] P[Y k | 𝒢 k] :=
        ProbabilityTheory.cond_absolutelyContinuous.ae_le
          (shiftFiltration_apply ℱ t₀ k ▸ hY_ce k hk)
      exact hae.trans_eq (condExp_cond_ae_eq (𝒢.le k) hE₀_gk hE₀_ne (hY_int k hk))
    have hbound := measureReal_sum_le_of_condExp_ge (P := ProbabilityTheory.cond P E₀) (ℱ := 𝒢)
      hM hu (fun k hk ↦ by rw [shiftFiltration_apply, ← Nat.add_assoc]; exact hY_meas k hk)
      (fun k hk ↦ ProbabilityTheory.cond_absolutelyContinuous (hY_mem k hk)) hQ_ce
    rw [measureReal_inter_eq_cond_mul P hE₀_mΩ]
    exact mul_le_mul_of_nonneg_right hbound measureReal_nonneg

/-- Conditioned upper-tail Azuma bound over `[t₀, t₀ + w)` for `[0, M]`-valued processes
with `P[X k | ℱ (t₀ + k)] ≤ᵐ μ_val`, intersected with an `ℱ t₀`-measurable event `E₀`. -/
theorem measureReal_inter_sum_ge_of_condExp_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    {t₀ w : ℕ} {M μ_val u : ℝ} {E₀ : Set Ω} (hE₀ : MeasurableSet[ℱ t₀] E₀)
    (hM : 0 < M) (hu : 0 ≤ u)
    (hX_meas : ∀ k < w, StronglyMeasurable[ℱ (t₀ + k + 1)] (X k))
    (hX_mem : ∀ k < w, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc 0 M)
    (hX_ce : ∀ k < w, P[X k | ℱ (t₀ + k)] ≤ᵐ[P] fun _ ↦ μ_val) :
    P.real (E₀ ∩ {ω | (w : ℝ) * μ_val + u ≤ ∑ k ∈ Finset.range w, X k ω}) ≤
      Real.exp (-2 * u ^ 2 / ((w : ℝ) * M ^ 2)) * P.real E₀ := by
  have hE₀_mΩ : MeasurableSet E₀ := ℱ.le t₀ E₀ hE₀
  by_cases hE₀_ne : P E₀ = 0
  · simp [measureReal_def, hE₀_ne, measure_mono_null Set.inter_subset_left hE₀_ne]
  · have : IsProbabilityMeasure (ProbabilityTheory.cond P E₀) :=
      ProbabilityTheory.cond_isProbabilityMeasure hE₀_ne
    let 𝒢 := shiftFiltration ℱ t₀
    have hX_int : ∀ k < w, Integrable (X k) P := fun k hk ↦ (integrable_const M).mono'
      ((hX_meas k hk).mono (ℱ.le (t₀ + k + 1))).aestronglyMeasurable
      ((hX_mem k hk).mono fun _ hω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg hω.1]; exact hω.2)
    have hQ_ce : ∀ k < w, (ProbabilityTheory.cond P E₀)[X k | 𝒢 k] ≤ᵐ[ProbabilityTheory.cond P E₀]
        fun _ ↦ μ_val := fun k hk ↦ by
      have hE₀_gk : MeasurableSet[𝒢 k] E₀ :=
        shiftFiltration_apply ℱ t₀ k ▸ ℱ.mono (Nat.le_add_right t₀ k) E₀ hE₀
      have hae : P[X k | 𝒢 k] ≤ᵐ[ProbabilityTheory.cond P E₀] fun _ ↦ μ_val :=
        ProbabilityTheory.cond_absolutelyContinuous.ae_le
          (shiftFiltration_apply ℱ t₀ k ▸ hX_ce k hk)
      exact (condExp_cond_ae_eq (𝒢.le k) hE₀_gk hE₀_ne (hX_int k hk)).symm.trans_le hae
    have hbound := measureReal_sum_ge_of_condExp_le (P := ProbabilityTheory.cond P E₀) (ℱ := 𝒢)
      hM hu (fun k hk ↦ by rw [shiftFiltration_apply, ← Nat.add_assoc]; exact hX_meas k hk)
      (fun k hk ↦ ProbabilityTheory.cond_absolutelyContinuous (hX_mem k hk)) hQ_ce
    rw [measureReal_inter_eq_cond_mul P hE₀_mΩ]
    exact mul_le_mul_of_nonneg_right hbound measureReal_nonneg

/-! ### General adapted window age-decrease engine (Lemma C.1) -/

private lemma measurable_finset_sup' {Ω ι : Type*} {m : MeasurableSpace Ω} {s : Finset ι}
    (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable[m] (f i)) :
    Measurable[m] (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) := by
  let _ : MeasurableSpace Ω := m
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a t hat ih =>
    by_cases ht : t.Nonempty
    · rw [show (fun ω ↦ (Finset.cons a t hat).sup' hs (fun i ↦ f i ω)) =
          fun ω ↦ max (f a ω) (t.sup' ht (fun i ↦ f i ω)) by ext ω; rw [Finset.sup'_cons ht]]
      exact (hf a (Finset.mem_cons_self a t)).max
        (ih ht fun i hi ↦ hf i (Finset.mem_cons.mpr (Or.inr hi)))
    · rcases Finset.not_nonempty_iff_eq_empty.mp ht with rfl
      simpa using hf a (Finset.mem_cons_self a ∅)

private lemma measurable_finset_inf' {Ω ι : Type*} {m : MeasurableSpace Ω} {s : Finset ι}
    (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable[m] (f i)) :
    Measurable[m] (fun ω ↦ s.inf' hs (fun i ↦ f i ω)) := by
  let _ : MeasurableSpace Ω := m
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a t hat ih =>
    by_cases ht : t.Nonempty
    · rw [show (fun ω ↦ (Finset.cons a t hat).inf' hs (fun i ↦ f i ω)) =
          fun ω ↦ min (f a ω) (t.inf' ht (fun i ↦ f i ω)) by ext ω; rw [Finset.inf'_cons ht]]
      exact (hf a (Finset.mem_cons_self a t)).min
        (ih ht fun i hi ↦ hf i (Finset.mem_cons.mpr (Or.inr hi)))
    · rcases Finset.not_nonempty_iff_eq_empty.mp ht with rfl
      simpa using hf a (Finset.mem_cons_self a ∅)

private lemma measurable_intCast_comp {Ω : Type*} {m : MeasurableSpace Ω} {f : Ω → ℤ}
    (hf : Measurable[m] f) : Measurable[m] (fun ω ↦ (f ω : ℝ)) := by
  let _ : MeasurableSpace Ω := m; exact (Measurable.of_discrete (f := Int.cast)).comp hf

private lemma measurable_natCast_comp {Ω : Type*} {m : MeasurableSpace Ω} {f : Ω → ℕ}
    (hf : Measurable[m] f) : Measurable[m] (fun ω ↦ (f ω : ℝ)) := by
  let _ : MeasurableSpace Ω := m; exact (Measurable.of_discrete (f := Nat.cast)).comp hf

section EngineHelpers

variable {n m : ℕ} {Ω : Type*}
  (init : Fin n → ℤ) (route : ℕ → Ω → Fin n → Fin m)
  (coin : ℕ → Ω → Fin m → Bool) (gap : ℕ → Ω → Fin n → ℕ)

private noncomputable abbrev evalClr (t : ℕ) (ω : Ω) (i : Fin n) : ℝ :=
  stepCleared t (evalTimestamp init route coin gap t ω) (route t ω) (coin t ω) i

private def evalDom (t : ℕ) (U I : Finset (Fin n)) (ω : Ω) : Prop :=
  ∀ i ∈ I, evalTimestamp init route coin gap t ω i ≤ (t : ℤ) ∧
    ∀ q ∉ U ∪ I, evalTimestamp init route coin gap t ω q ≤ (t : ℤ) →
      evalTimestamp init route coin gap t ω i < evalTimestamp init route coin gap t ω q

private noncomputable def evalMaxAge (U : Finset (Fin n))
    (hU_compl : (Finset.univ \ U).Nonempty) (t : ℕ) (ω : Ω) : ℝ :=
  (Finset.univ \ U).sup' hU_compl (fun q ↦ evalAge init route coin gap t ω q)

private noncomputable def evalRelAge (t₀ s : ℕ) (ω : Ω) (i : Fin n) : ℝ :=
  (t₀ : ℝ) - (evalTimestamp init route coin gap (t₀ + s) ω i : ℝ)

private def stepRelSet (U I : Finset (Fin n)) (hU_compl : (Finset.univ \ U).Nonempty)
    (t₀ L : ℕ) (f_val ε : ℝ) (b : ℕ) : Set Ω :=
  {ω | ∀ i ∈ I, evalRelAge init route coin gap t₀ (b * L) ω i ≤
    evalMaxAge init route coin gap U hU_compl t₀ ω - ((b : ℝ) - 3) * (L : ℝ) * f_val * (1 - ε / 2)}

private def stepGapSet (lam : Fin n → ℝ) (I : Finset (Fin n))
    (t₀ L : ℕ) (f_val ε : ℝ) (q : ℕ) : Set Ω :=
  {ω | ∀ i ∈ I, -(ε * (L : ℝ) * f_val / 4) ≤ ∑ k ∈ Finset.range L,
    evalClr init route coin gap (t₀ + q * L + k) ω i *
      ((gap (t₀ + q * L + k) ω i : ℝ) - (lam i)⁻¹)}

private def stepClrSet (lam : Fin n → ℝ) (U I : Finset (Fin n))
    (t₀ L : ℕ) (f_val ε : ℝ) (q : ℕ) : Set Ω :=
  {ω | (∃ k < L, ¬ evalDom init route coin gap (t₀ + q * L + k) U I ω) ∨
    (1 - ε / 4) * (L : ℝ) * f_val * arrivalSum lam I ≤
      ∑ k ∈ Finset.range L, ∑ i ∈ I, evalClr init route coin gap (t₀ + q * L + k) ω i}

private def stepGoodSet (lam : Fin n → ℝ) (U I : Finset (Fin n))
    (hU_compl : (Finset.univ \ U).Nonempty) (t₀ L : ℕ) (f_val ε : ℝ) (E₀ : Set Ω) :
    ℕ → Set Ω :=
  Nat.rec E₀ fun b Ab ↦
    Ab ∩ stepRelSet init route coin gap U I hU_compl t₀ L f_val ε (b + 1) ∩
      stepGapSet init route coin gap lam I t₀ L f_val ε b ∩
      stepClrSet init route coin gap lam U I t₀ L f_val ε b

private lemma priorityDom_of_relAge_gt {U I : Finset (Fin n)}
    (hU_compl : (Finset.univ \ U).Nonempty) {t₀ W T : ℕ} {f_val : ℝ} {ω : Ω}
    (hM_ge : (W : ℝ) * f_val ≤
      (Finset.univ \ U).sup' hU_compl (fun q ↦ evalAge init route coin gap t₀ ω q))
    (h_out : ∀ q ∈ (Finset.univ \ U) \ I, evalAge init route coin gap t₀ ω q <
      (Finset.univ \ U).sup' hU_compl (fun q' ↦ evalAge init route coin gap t₀ ω q') -
        (W : ℝ) * f_val)
    (hR_gt : ∀ i ∈ I,
      (Finset.univ \ U).sup' hU_compl (fun q' ↦ evalAge init route coin gap t₀ ω q') -
          (W : ℝ) * f_val <
        (t₀ : ℝ) - (evalTimestamp init route coin gap (t₀ + T) ω i : ℝ))
    {s : ℕ} (hs : s < T) : evalDom init route coin gap (t₀ + s) U I ω := by
  set M₀ := (Finset.univ \ U).sup' hU_compl (fun q ↦ evalAge init route coin gap t₀ ω q)
  intro i hiI
  have hts_mono_i : (evalTimestamp init route coin gap (t₀ + s) ω i : ℝ) ≤
      (evalTimestamp init route coin gap (t₀ + T) ω i : ℝ) := by
    exact_mod_cast evalTimestamp_mono init route coin gap (by omega) ω i
  have hts_lt_t0 : (evalTimestamp init route coin gap (t₀ + s) ω i : ℝ) < (t₀ : ℝ) := by
    linarith [hR_gt i hiI]
  have hact_i : evalTimestamp init route coin gap (t₀ + s) ω i ≤ ((t₀ + s : ℕ) : ℤ) := by
    have hlt_z : evalTimestamp init route coin gap (t₀ + s) ω i < (t₀ : ℤ) := by
      exact_mod_cast hts_lt_t0
    omega
  refine ⟨hact_i, fun q hq_not _ ↦ ?_⟩
  have hq_mem : q ∈ (Finset.univ \ U) \ I := by
    rw [Finset.mem_sdiff, Finset.mem_sdiff]
    exact ⟨⟨Finset.mem_univ q, fun hqU ↦ hq_not (Finset.mem_union_left I hqU)⟩,
      fun hqI ↦ hq_not (Finset.mem_union_right U hqI)⟩
  have hq_lt : (t₀ : ℝ) - (evalTimestamp init route coin gap t₀ ω q : ℝ) < M₀ - (W : ℝ) * f_val :=
    (le_max_right 0 _).trans_lt (by rw [← evalAge_def]; exact h_out q hq_mem)
  have hts_mono_q : (evalTimestamp init route coin gap t₀ ω q : ℝ) ≤
      (evalTimestamp init route coin gap (t₀ + s) ω q : ℝ) := by
    exact_mod_cast evalTimestamp_mono init route coin gap (Nat.le_add_right t₀ s) ω q
  exact_mod_cast (by linarith [hR_gt i hiI] :
    (evalTimestamp init route coin gap (t₀ + s) ω i : ℝ) <
      (evalTimestamp init route coin gap (t₀ + s) ω q : ℝ))

private lemma relAge_min_le_of_block_events {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    {U I : Finset (Fin n)} (hU_compl : (Finset.univ \ U).Nonempty)
    (hI : I.Nonempty) (hI_sub : I ⊆ Finset.univ \ U)
    {t₀ W L b : ℕ} {f_val ε : ℝ} {ω : Ω}
    (hε_pos : 0 < ε) (_hε_lt : ε < 1) (hf_pos : 0 < f_val) (hbL : b * L ≤ W)
    (hM_ge : (W : ℝ) * f_val ≤
      (Finset.univ \ U).sup' hU_compl (fun q ↦ evalAge init route coin gap t₀ ω q))
    (h_out : ∀ q ∈ (Finset.univ \ U) \ I, evalAge init route coin gap t₀ ω q <
      (Finset.univ \ U).sup' hU_compl (fun q' ↦ evalAge init route coin gap t₀ ω q') -
        (W : ℝ) * f_val)
    (hgap_blocks : ∀ q < b, ∀ i ∈ I, -(ε * (L : ℝ) * f_val / 4) ≤ ∑ k ∈ Finset.range L,
      evalClr init route coin gap (t₀ + q * L + k) ω i *
        ((gap (t₀ + q * L + k) ω i : ℝ) - (lam i)⁻¹))
    (hclr_blocks : ∀ q < b,
      (∃ k < L, ¬ evalDom init route coin gap (t₀ + q * L + k) U I ω) ∨
        (1 - ε / 4) * (L : ℝ) * f_val * arrivalSum lam I ≤
          ∑ k ∈ Finset.range L, ∑ i ∈ I, evalClr init route coin gap (t₀ + q * L + k) ω i) :
    I.inf' hI (fun i ↦ (t₀ : ℝ) - (evalTimestamp init route coin gap (t₀ + b * L) ω i : ℝ)) ≤
      (Finset.univ \ U).sup' hU_compl (fun q ↦ evalAge init route coin gap t₀ ω q) -
        (b : ℝ) * (L : ℝ) * f_val * (1 - ε / 2) := by
  set M₀ := (Finset.univ \ U).sup' hU_compl (fun q ↦ evalAge init route coin gap t₀ ω q)
  set R_b : Fin n → ℝ := fun i ↦ (t₀ : ℝ) - (evalTimestamp init route coin gap (t₀ + b * L) ω i : ℝ)
  by_cases hlow : I.inf' hI R_b ≤ M₀ - (W : ℝ) * f_val
  · have hle1 : (b : ℝ) * (L : ℝ) * f_val ≤ (W : ℝ) * f_val :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hbL) hf_pos.le
    linarith [mul_le_of_le_one_right (by positivity : 0 ≤ (b : ℝ) * (L : ℝ) * f_val)
      (by linarith : 1 - ε / 2 ≤ 1)]
  · push Not at hlow
    have hR_gt : ∀ i ∈ I, M₀ - (W : ℝ) * f_val < R_b i :=
      fun i hiI ↦ hlow.trans_le (Finset.inf'_le R_b hiI)
    have hblock_lb : ∀ q ∈ Finset.range b, (1 - ε / 2) * (L : ℝ) * f_val * arrivalSum lam I ≤
        (∑ i ∈ I, lam i * (evalTimestamp init route coin gap (t₀ + (q + 1) * L) ω i : ℝ)) -
          (∑ i ∈ I, lam i * (evalTimestamp init route coin gap (t₀ + q * L) ω i : ℝ)) := by
      intro q hq_mem
      have hq : q < b := Finset.mem_range.mp hq_mem
      have hclr_q : (1 - ε / 4) * (L : ℝ) * f_val * arrivalSum lam I ≤
          ∑ k ∈ Finset.range L, ∑ i ∈ I, evalClr init route coin gap (t₀ + q * L + k) ω i := by
        rcases hclr_blocks q hq with ⟨k, hkL, hnot⟩ | hge
        · exfalso; apply hnot
          have hdom := priorityDom_of_relAge_gt init route coin gap hU_compl hM_ge h_out hR_gt
            (s := q * L + k) (by nlinarith)
          simpa only [evalDom, Nat.add_assoc] using hdom
        · exact hge
      have hper_i : ∀ i ∈ I,
          (∑ k ∈ Finset.range L, evalClr init route coin gap (t₀ + q * L + k) ω i) -
            lam i * (ε * (L : ℝ) * f_val / 4) ≤
          lam i * ((evalTimestamp init route coin gap (t₀ + (q + 1) * L) ω i : ℝ) -
            (evalTimestamp init route coin gap (t₀ + q * L) ω i : ℝ)) := by
        intro i hiI
        have hgi := mul_le_mul_of_nonneg_left (hgap_blocks q hq i hiI) (hlam i).le
        have hts_diff : (evalTimestamp init route coin gap (t₀ + (q + 1) * L) ω i : ℝ) -
            (evalTimestamp init route coin gap (t₀ + q * L) ω i : ℝ) =
            ∑ k ∈ Finset.range L, evalClr init route coin gap (t₀ + q * L + k) ω i *
              (gap (t₀ + q * L + k) ω i : ℝ) := by
          have h := evalTimestamp_add_sub init route coin gap (t₀ + q * L) L ω i
          rwa [show t₀ + q * L + L = t₀ + (q + 1) * L by ring] at h
        have hexp : lam i * ∑ k ∈ Finset.range L,
            evalClr init route coin gap (t₀ + q * L + k) ω i *
              ((gap (t₀ + q * L + k) ω i : ℝ) - (lam i)⁻¹) =
            lam i * ((evalTimestamp init route coin gap (t₀ + (q + 1) * L) ω i : ℝ) -
              (evalTimestamp init route coin gap (t₀ + q * L) ω i : ℝ)) -
            ∑ k ∈ Finset.range L, evalClr init route coin gap (t₀ + q * L + k) ω i := by
          rw [hts_diff, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_; field_simp [(hlam i).ne']
        linarith
      have hsum_i := Finset.sum_le_sum hper_i
      rw [Finset.sum_sub_distrib, Finset.sum_comm, ← Finset.sum_mul, ← arrivalSum_apply] at hsum_i
      simp only [mul_sub, Finset.sum_sub_distrib] at hsum_i; linarith
    have htel := Finset.sum_le_sum hblock_lb
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_range_sub (fun q ↦
        ∑ i ∈ I, lam i * (evalTimestamp init route coin gap (t₀ + q * L) ω i : ℝ)),
      Nat.zero_mul, Nat.add_zero] at htel
    have hub : (∑ i ∈ I, lam i * (evalTimestamp init route coin gap (t₀ + b * L) ω i : ℝ)) -
        (∑ i ∈ I, lam i * (evalTimestamp init route coin gap t₀ ω i : ℝ)) ≤
        arrivalSum lam I * (M₀ - I.inf' hI R_b) := by
      rw [← Finset.sum_sub_distrib, arrivalSum_apply, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hiI ↦ ?_
      have hi_age : (t₀ : ℝ) - (evalTimestamp init route coin gap t₀ ω i : ℝ) ≤ M₀ :=
        (le_max_right 0 _).trans (by rw [← evalAge_def]; exact Finset.le_sup' _ (hI_sub hiI))
      have hi_inf : I.inf' hI R_b ≤ R_b i := Finset.inf'_le R_b hiI
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (by dsimp only [R_b] at hi_inf; linarith) (hlam i).le
    have hdiv := le_of_mul_le_mul_left (by linarith :
      arrivalSum lam I * ((b : ℝ) * (L : ℝ) * f_val * (1 - ε / 2)) ≤
        arrivalSum lam I * (M₀ - I.inf' hI R_b)) (arrivalSum_pos hlam hI)
    linarith

private lemma activeNearMax_card_le_and_step_of_large_gap
    {U I : Finset (Fin n)} (hU_compl : (Finset.univ \ U).Nonempty)
    (hI : I.Nonempty) (hI_sub : I ⊆ Finset.univ \ U)
    {t₀ W B L b : ℕ} {f_val ε : ℝ} {ω : Ω}
    (hε_pos : 0 < ε) (hε_lt : ε < 1) (hf_pos : 0 < f_val)
    (hB_ge : 3 ≤ B) (hL_pos : 0 < L) (hbB : b < B) (hBL_le : B * L ≤ W)
    (hM_ge : (W : ℝ) * f_val ≤
      (Finset.univ \ U).sup' hU_compl (fun q ↦ evalAge init route coin gap t₀ ω q))
    (h_out : ∀ q ∈ (Finset.univ \ U) \ I, evalAge init route coin gap t₀ ω q <
      (Finset.univ \ U).sup' hU_compl (fun q' ↦ evalAge init route coin gap t₀ ω q') -
        (W : ℝ) * f_val)
    (hDb : ∀ i ∈ I, (t₀ : ℝ) - (evalTimestamp init route coin gap (t₀ + b * L) ω i : ℝ) ≤
      (Finset.univ \ U).sup' hU_compl (fun q ↦ evalAge init route coin gap t₀ ω q) -
        ((b : ℝ) - 3) * (L : ℝ) * f_val * (1 - ε / 2))
    (hgap_gt : (L : ℝ) * f_val <
      I.sup' hI (fun i ↦ (t₀ : ℝ) - (evalTimestamp init route coin gap (t₀ + b * L) ω i : ℝ)) -
        I.inf' hI (fun i ↦ (t₀ : ℝ) - (evalTimestamp init route coin gap (t₀ + b * L) ω i : ℝ)))
    (hmax_gt : (Finset.univ \ U).sup' hU_compl (fun q ↦ evalAge init route coin gap t₀ ω q) -
        ((b : ℝ) - 2) * (L : ℝ) * f_val * (1 - ε / 2) <
      I.sup' hI (fun i ↦ (t₀ : ℝ) - (evalTimestamp init route coin gap (t₀ + b * L) ω i : ℝ))) :
    let tb := t₀ + b * L
    let Mb := (Finset.univ \ U).sup' hU_compl (fun q ↦ evalAge init route coin gap tb ω q)
    (L : ℝ) * f_val ≤ Mb ∧
      ((Finset.univ \ U).filter (fun q ↦ Mb - (L : ℝ) * f_val ≤
        evalAge init route coin gap tb ω q)).card ≤ I.card - 1 ∧
      ((Finset.univ \ U).sup' hU_compl (fun q ↦ evalAge init route coin gap (tb + L) ω q) - Mb ≤
        (1 - (1 - ε / 2) * f_val) * (L : ℝ) →
        ∀ i ∈ I, (t₀ : ℝ) - (evalTimestamp init route coin gap (t₀ + (b + 1) * L) ω i : ℝ) ≤
          (Finset.univ \ U).sup' hU_compl (fun q ↦ evalAge init route coin gap t₀ ω q) -
            (((b + 1 : ℕ) : ℝ) - 3) * (L : ℝ) * f_val * (1 - ε / 2)) := by
  intro tb Mb
  set M₀ := (Finset.univ \ U).sup' hU_compl (fun q ↦ evalAge init route coin gap t₀ ω q)
  set R_b : Fin n → ℝ := fun i ↦ (t₀ : ℝ) - (evalTimestamp init route coin gap (t₀ + b * L) ω i : ℝ)
  set Rmax := I.sup' hI R_b
  set Rmin := I.inf' hI R_b
  have hb_le_B1 : (b : ℝ) ≤ (B : ℝ) - 1 := by
    have hcast : ((b + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hbB
    push_cast at hcast; linarith
  have hB3_nn : 0 ≤ (B : ℝ) - 3 := by
    have : (3 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_ge
    linarith
  have hcoeff_le : ((b : ℝ) - 2) * (1 - ε / 2) ≤ (B : ℝ) - 3 := by
    rcases le_total ((b : ℝ) - 2) 0 with hneg | hpos
    · exact (mul_nonpos_of_nonpos_of_nonneg hneg (by linarith)).trans hB3_nn
    · exact (mul_le_of_le_one_right hpos (by linarith)).trans (by linarith)
  have hBL_f_le : (B : ℝ) * (L : ℝ) * f_val ≤ (W : ℝ) * f_val :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hBL_le) hf_pos.le
  have hLf_pos : 0 < (L : ℝ) * f_val := mul_pos (Nat.cast_pos.mpr hL_pos) hf_pos
  have hRmax_gt_sub : M₀ - ((B : ℝ) - 3) * (L : ℝ) * f_val < Rmax := by
    linarith [mul_le_mul_of_nonneg_right hcoeff_le hLf_pos.le]
  have hRmax_gt_3Lf : 3 * ((L : ℝ) * f_val) < Rmax := by linarith
  have hout_tb : ∀ q ∈ (Finset.univ \ U) \ I,
      evalAge init route coin gap tb ω q < ((b * L : ℝ) + Rmax) - (L : ℝ) * f_val := by
    intro q hq
    have h1 := evalAge_add_le init route coin gap t₀ (b * L) ω q
    have h2 := h_out q hq
    push_cast at h1 ⊢; linarith
  have hin_tb : ∀ i ∈ I, evalAge init route coin gap tb ω i ≤ (b * L : ℝ) + Rmax := by
    intro i hiI; rw [evalAge_def]
    have hle : R_b i ≤ Rmax := Finset.le_sup' R_b hiI
    have heq : (tb : ℝ) - (evalTimestamp init route coin gap tb ω i : ℝ) =
        (b * L : ℝ) + R_b i := by dsimp only [tb, R_b]; push_cast; ring
    rw [heq]; have : (0 : ℝ) ≤ (b * L : ℝ) := by positivity
    exact max_le (by linarith) (by linarith)
  obtain ⟨i_max, hi_max_mem, hi_max_eq⟩ := Finset.exists_mem_eq_sup' hI R_b
  have hi_max_age : evalAge init route coin gap tb ω i_max = (b * L : ℝ) + Rmax := by
    rw [evalAge_def]
    have heq : (tb : ℝ) - (evalTimestamp init route coin gap tb ω i_max : ℝ) =
        (b * L : ℝ) + Rmax := by
      dsimp only [Rmax]; rw [hi_max_eq]; dsimp only [tb, R_b]; push_cast; ring
    rw [heq]; have : (0 : ℝ) ≤ (b * L : ℝ) := by positivity
    exact max_eq_right (by linarith)
  have hMb_eq : Mb = (b * L : ℝ) + Rmax := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]; intro q hqU; by_cases hqI : q ∈ I
      · exact hin_tb q hqI
      · exact (hout_tb q (Finset.mem_sdiff.mpr ⟨hqU, hqI⟩)).le.trans (by linarith)
    · rw [← hi_max_age]
      exact Finset.le_sup' (fun q ↦ evalAge init route coin gap tb ω q) (hI_sub hi_max_mem)
  have hMb_ge_Lf : (L : ℝ) * f_val ≤ Mb := by
    rw [hMb_eq]
    have : (0 : ℝ) ≤ (b * L : ℝ) := by positivity
    linarith
  obtain ⟨i_min, hi_min_mem, hi_min_eq⟩ := Finset.exists_mem_eq_inf' hI R_b
  have hi_min_lt : evalAge init route coin gap tb ω i_min < Mb - (L : ℝ) * f_val := by
    rw [hMb_eq, evalAge_def]
    have heq : (tb : ℝ) - (evalTimestamp init route coin gap tb ω i_min : ℝ) =
        (b * L : ℝ) + Rmin := by
      dsimp only [Rmin]; rw [hi_min_eq]; dsimp only [tb, R_b]; push_cast; ring
    rw [heq]; have : (0 : ℝ) ≤ (b * L : ℝ) := by positivity
    exact max_lt (by linarith) (by linarith)
  have hsub_erase : (Finset.univ \ U).filter
      (fun q ↦ Mb - (L : ℝ) * f_val ≤ evalAge init route coin gap tb ω q) ⊆ I.erase i_min := by
    intro q hq_filt; rcases Finset.mem_filter.mp hq_filt with ⟨hqU, hq_ge⟩
    have hqI : q ∈ I := by
      by_contra hq_not_I; linarith [hout_tb q (Finset.mem_sdiff.mpr ⟨hqU, hq_not_I⟩)]
    exact Finset.mem_erase.mpr ⟨fun h ↦ by subst h; linarith, hqI⟩
  have hcard_le : ((Finset.univ \ U).filter
      (fun q ↦ Mb - (L : ℝ) * f_val ≤ evalAge init route coin gap tb ω q)).card ≤ I.card - 1 :=
    (Finset.card_le_card hsub_erase).trans_eq (Finset.card_erase_of_mem hi_min_mem)
  refine ⟨hMb_ge_Lf, hcard_le, fun hdec i hiI ↦ ?_⟩
  have hage_next : evalAge init route coin gap (tb + L) ω i ≤
      Mb + (1 - (1 - ε / 2) * f_val) * (L : ℝ) := by
    linarith [Finset.le_sup' (fun q ↦ evalAge init route coin gap (tb + L) ω q) (hI_sub hiI)]
  have hraw_le : ((tb + L : ℕ) : ℝ) - (evalTimestamp init route coin gap (tb + L) ω i : ℝ) ≤
      evalAge init route coin gap (tb + L) ω i := by rw [evalAge_def]; exact le_max_right 0 _
  have htbL : tb + L = t₀ + (b + 1) * L := by dsimp only [tb]; ring
  rw [htbL] at hraw_le hage_next
  have hRmax_le : Rmax ≤ M₀ - ((b : ℝ) - 3) * (L : ℝ) * f_val * (1 - ε / 2) :=
    (Finset.sup'_le_iff hI R_b).mpr hDb
  push_cast at hraw_le ⊢; rw [hMb_eq] at hage_next; linarith

private lemma evalAge_measurable {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (hts_meas : ∀ t i, Measurable[ℱ t] (fun ω ↦ evalTimestamp init route coin gap t ω i))
    (t : ℕ) (q : Fin n) : Measurable[ℱ t] (fun ω ↦ evalAge init route coin gap t ω q) := by
  let _ : MeasurableSpace Ω := ℱ t
  simp only [evalAge_def]
  exact measurable_const.max (measurable_const.sub (measurable_intCast_comp (hts_meas t q)))

private lemma stepGoodSet_measurable {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (lam : Fin n → ℝ) (U I : Finset (Fin n)) (hU_compl : (Finset.univ \ U).Nonempty)
    (hts_meas : ∀ t i, Measurable[ℱ t] (fun ω ↦ evalTimestamp init route coin gap t ω i))
    (hclr_meas : ∀ t i, Measurable[ℱ (t + 1)] (fun ω ↦ evalClr init route coin gap t ω i))
    (hgap_meas : ∀ t i, Measurable[ℱ (t + 1)] (fun ω ↦ gap t ω i))
    (t₀ L : ℕ) (f_val ε : ℝ) {E₀ : Set Ω} (hE₀_meas : MeasurableSet[ℱ t₀] E₀) (b : ℕ) :
    MeasurableSet[ℱ (t₀ + b * L)]
      (stepGoodSet init route coin gap lam U I hU_compl t₀ L f_val ε E₀ b) := by
  have hM_m : ∀ t, Measurable[ℱ t] (evalMaxAge init route coin gap U hU_compl t) := fun t ↦
    measurable_finset_sup' hU_compl fun q _ ↦ evalAge_measurable init route coin gap ℱ hts_meas t q
  have hR_m : ∀ s i, Measurable[ℱ (t₀ + s)] (fun ω ↦ evalRelAge init route coin gap t₀ s ω i) :=
    fun s i ↦ by
      let _ : MeasurableSpace Ω := ℱ (t₀ + s)
      exact measurable_const.sub (measurable_intCast_comp (hts_meas (t₀ + s) i))
  have hD_m : ∀ d, MeasurableSet[ℱ (t₀ + d * L)]
      (stepRelSet init route coin gap U I hU_compl t₀ L f_val ε d) := fun d ↦ by
    have hM0 := (hM_m t₀).mono (ℱ.mono (Nat.le_add_right t₀ (d * L))) le_rfl
    have hRd := hR_m (d * L)
    rw [show stepRelSet init route coin gap U I hU_compl t₀ L f_val ε d = ⋂ i ∈ I,
        {ω | evalRelAge init route coin gap t₀ (d * L) ω i ≤
          evalMaxAge init route coin gap U hU_compl t₀ ω -
            ((d : ℝ) - 3) * (L : ℝ) * f_val * (1 - ε / 2)} by ext ω; simp [stepRelSet]]
    let _ : MeasurableSpace Ω := ℱ (t₀ + d * L)
    exact Finset.measurableSet_biInter I fun i _ ↦
      measurableSet_le (hRd i) (hM0.sub measurable_const)
  have hDom_m : ∀ t, MeasurableSet[ℱ t] {ω | evalDom init route coin gap t U I ω} := fun t ↦ by
    let _ : MeasurableSpace Ω := ℱ t
    rw [show {ω | evalDom init route coin gap t U I ω} = ⋂ i ∈ I,
        ({ω | evalTimestamp init route coin gap t ω i ≤ (t : ℤ)} ∩ ⋂ r ∈ Finset.univ \ (U ∪ I),
          ({ω | evalTimestamp init route coin gap t ω r ≤ (t : ℤ)}ᶜ ∪
            {ω | evalTimestamp init route coin gap t ω i <
              evalTimestamp init route coin gap t ω r})) by ext ω; simp [evalDom, imp_iff_not_or]]
    exact Finset.measurableSet_biInter I fun i _ ↦ (measurableSet_le (hts_meas t i)
      measurable_const).inter (Finset.measurableSet_biInter _ fun r _ ↦
        (measurableSet_le (hts_meas t r) measurable_const).compl.union
          (measurableSet_lt (hts_meas t i) (hts_meas t r)))
  have hEgap_m : ∀ q, MeasurableSet[ℱ (t₀ + (q + 1) * L)]
      (stepGapSet init route coin gap lam I t₀ L f_val ε q) := fun q ↦ by
    let _ : MeasurableSpace Ω := ℱ (t₀ + (q + 1) * L)
    rw [show stepGapSet init route coin gap lam I t₀ L f_val ε q = ⋂ i ∈ I,
        {ω | -(ε * (L : ℝ) * f_val / 4) ≤ ∑ k ∈ Finset.range L,
          evalClr init route coin gap (t₀ + q * L + k) ω i *
            ((gap (t₀ + q * L + k) ω i : ℝ) - (lam i)⁻¹)} by ext ω; simp [stepGapSet]]
    refine Finset.measurableSet_biInter I fun i _ ↦ measurableSet_le measurable_const
      (Finset.measurable_sum (Finset.range L) fun k hk ↦ ?_)
    have hk_le : t₀ + q * L + k + 1 ≤ t₀ + (q + 1) * L := by
      have := Finset.mem_range.mp hk; nlinarith
    exact ((hclr_meas _ i).mono (ℱ.mono hk_le) le_rfl).mul
      (((measurable_natCast_comp (hgap_meas _ i)).mono (ℱ.mono hk_le) le_rfl).sub measurable_const)
  have hFclr_m : ∀ q, MeasurableSet[ℱ (t₀ + (q + 1) * L)]
      (stepClrSet init route coin gap lam U I t₀ L f_val ε q) := fun q ↦ by
    have hDom_sub : ∀ k ∈ Finset.range L, MeasurableSet[ℱ (t₀ + (q + 1) * L)]
        {ω | evalDom init route coin gap (t₀ + q * L + k) U I ω} := fun k hk ↦
      ℱ.mono (by have := Finset.mem_range.mp hk; nlinarith) _ (hDom_m _)
    rw [show stepClrSet init route coin gap lam U I t₀ L f_val ε q =
        (⋃ k ∈ Finset.range L, {ω | evalDom init route coin gap (t₀ + q * L + k) U I ω}ᶜ) ∪
          {ω | (1 - ε / 4) * (L : ℝ) * f_val * arrivalSum lam I ≤
            ∑ k ∈ Finset.range L, ∑ i ∈ I, evalClr init route coin gap (t₀ + q * L + k) ω i} by
      ext ω; simp [stepClrSet]]
    let _ : MeasurableSpace Ω := ℱ (t₀ + (q + 1) * L)
    refine (Finset.measurableSet_biUnion (Finset.range L) fun k hk ↦ (hDom_sub k hk).compl).union ?_
    refine measurableSet_le measurable_const (Finset.measurable_sum (Finset.range L) fun k hk ↦
      Finset.measurable_sum I fun i _ ↦ ?_)
    exact (hclr_meas (t₀ + q * L + k) i).mono
      (ℱ.mono (by have := Finset.mem_range.mp hk; nlinarith)) le_rfl
  induction b with
  | zero =>
    rw [show stepGoodSet init route coin gap lam U I hU_compl t₀ L f_val ε E₀ 0 = E₀ from rfl,
      Nat.zero_mul, Nat.add_zero]
    exact hE₀_meas
  | succ b ih =>
    exact (((ℱ.mono (by nlinarith) _ ih).inter (hD_m (b + 1))).inter (hEgap_m b)).inter
      (hFclr_m b)

private lemma stepGoodSet_subset_base (lam : Fin n → ℝ) (U I : Finset (Fin n))
    (hU_compl : (Finset.univ \ U).Nonempty) (t₀ L : ℕ) (f_val ε : ℝ) (E₀ : Set Ω) (b : ℕ) :
    stepGoodSet init route coin gap lam U I hU_compl t₀ L f_val ε E₀ b ⊆ E₀ := by
  induction b with
  | zero => exact Subset.rfl
  | succ b ih => exact fun _ h ↦ ih h.1.1.1

private lemma stepGoodSet_subset_stepRel (lam : Fin n → ℝ) (U I : Finset (Fin n))
    (hU_compl : (Finset.univ \ U).Nonempty) (hI_sub : I ⊆ Finset.univ \ U)
    (t₀ L : ℕ) {f_val ε : ℝ} (hL_nn : 0 ≤ (L : ℝ) * f_val) (hε_le : ε ≤ 2)
    (E₀ : Set Ω) (b : ℕ) :
    stepGoodSet init route coin gap lam U I hU_compl t₀ L f_val ε E₀ b ⊆
      stepRelSet init route coin gap U I hU_compl t₀ L f_val ε b := by
  cases b with
  | zero =>
    intro ω _ i hiI
    have h1 : evalRelAge init route coin gap t₀ (0 * L) ω i ≤
        evalMaxAge init route coin gap U hU_compl t₀ ω := by
      change (t₀ : ℝ) - (evalTimestamp init route coin gap (t₀ + 0 * L) ω i : ℝ) ≤ _
      rw [Nat.zero_mul, Nat.add_zero]
      exact (le_max_right 0 _).trans (by rw [← evalAge_def]; exact Finset.le_sup' _ (hI_sub hiI))
    have hpos : 0 ≤ (3 : ℝ) * ((L : ℝ) * f_val) * (1 - ε / 2) :=
      mul_nonneg (mul_nonneg (by norm_num) hL_nn) (by linarith)
    simp only [Nat.cast_zero, zero_sub]; linarith
  | succ b => exact fun _ h ↦ h.1.1.2

private lemma stepGoodSet_past (lam : Fin n → ℝ) (U I : Finset (Fin n))
    (hU_compl : (Finset.univ \ U).Nonempty) (t₀ L : ℕ) (f_val ε : ℝ) (E₀ : Set Ω)
    (b q : ℕ) (hq : q < b) :
    stepGoodSet init route coin gap lam U I hU_compl t₀ L f_val ε E₀ b ⊆
      stepGapSet init route coin gap lam I t₀ L f_val ε q ∩
        stepClrSet init route coin gap lam U I t₀ L f_val ε q := by
  induction b with
  | zero => exact absurd hq (Nat.not_lt_zero _)
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hlt | rfl
    · exact fun _ h ↦ ih hlt h.1.1.1
    · exact fun _ h ↦ ⟨h.1.2, h.2⟩

private lemma step_rel_prob_bound [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) (lam : Fin n → ℝ)
    (hlam : ∀ i, 0 < lam i) {U I : Finset (Fin n)}
    (hU_compl : (Finset.univ \ U).Nonempty) (hI : I.Nonempty) (hI_sub : I ⊆ Finset.univ \ U)
    {τ : ℕ} (hI_card : I.card ≤ τ + 1) {t₀ W B L b : ℕ} {f_val γ ε C_ih c_ih c_min : ℝ}
    (hf_pos : 0 < f_val) (hε_pos : 0 < ε) (hε_lt : ε < 1)
    (hC_ih : 0 < C_ih) (hc_min_ih : c_min ≤ c_ih) (hL_rpow : 0 ≤ (L : ℝ) ^ γ)
    (hB_ge : 3 ≤ B) (hL_pos : 0 < L) (hb : b < B) (hBL_le : B * L ≤ W)
    (hts_meas : ∀ t i, Measurable[ℱ t] (fun ω ↦ evalTimestamp init route coin gap t ω i))
    (h_ih : ∀ (t₁ W₁ : ℕ) (E₁ : Set Ω), MeasurableSet[ℱ t₁] E₁ →
      (∀ ω ∈ E₁, (W₁ : ℝ) * f_val ≤ evalMaxAge init route coin gap U hU_compl t₁ ω ∧
        ((Finset.univ \ U).filter (fun q ↦
          evalMaxAge init route coin gap U hU_compl t₁ ω - (W₁ : ℝ) * f_val ≤
            evalAge init route coin gap t₁ ω q)).card ≤ τ) →
      P.real (E₁ ∩ {ω | (1 - (1 - ε / 2) * f_val) * (W₁ : ℝ) <
        evalMaxAge init route coin gap U hU_compl (t₁ + W₁) ω -
          evalMaxAge init route coin gap U hU_compl t₁ ω}) ≤
        C_ih * Real.exp (-c_ih * (W₁ : ℝ) ^ γ) * P.real E₁)
    {E₀ : Set Ω}
    (hE₀_cond : ∀ ω ∈ E₀,
      (W : ℝ) * f_val ≤ evalMaxAge init route coin gap U hU_compl t₀ ω ∧
      ∀ q ∈ (Finset.univ \ U) \ I,
        evalAge init route coin gap t₀ ω q <
          evalMaxAge init route coin gap U hU_compl t₀ ω - (W : ℝ) * f_val)
    (hAb_meas : MeasurableSet[ℱ (t₀ + b * L)]
      (stepGoodSet init route coin gap lam U I hU_compl t₀ L f_val ε E₀ b)) :
    P.real (stepGoodSet init route coin gap lam U I hU_compl t₀ L f_val ε E₀ b ∩
        (stepRelSet init route coin gap U I hU_compl t₀ L f_val ε (b + 1))ᶜ) ≤
      C_ih * Real.exp (-c_min * (L : ℝ) ^ γ) * P.real E₀ := by
  let A_b := stepGoodSet init route coin gap lam U I hU_compl t₀ L f_val ε E₀ b
  let M_fn := evalMaxAge init route coin gap U hU_compl
  let R := evalRelAge init route coin gap t₀
  let Rmax_fn : Ω → ℝ := fun ω ↦ I.sup' hI (fun i ↦ R (b * L) ω i)
  let Rmin_fn : Ω → ℝ := fun ω ↦ I.inf' hI (fun i ↦ R (b * L) ω i)
  let G_b : Set Ω := A_b ∩
    {ω | (L : ℝ) * f_val < Rmax_fn ω - Rmin_fn ω} ∩
    {ω | M_fn t₀ ω - ((b : ℝ) - 2) * (L : ℝ) * f_val * (1 - ε / 2) < Rmax_fn ω}
  have hexp_ih : Real.exp (-c_ih * (L : ℝ) ^ γ) ≤ Real.exp (-c_min * (L : ℝ) ^ γ) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hM0_m : Measurable[ℱ (t₀ + b * L)] (M_fn t₀) :=
    (measurable_finset_sup' hU_compl fun q _ ↦
      evalAge_measurable init route coin gap ℱ hts_meas t₀ q).mono
      (ℱ.mono (Nat.le_add_right t₀ (b * L))) le_rfl
  have hRb_m : ∀ i, Measurable[ℱ (t₀ + b * L)] (fun ω ↦ R (b * L) ω i) := fun i ↦ by
    let _ : MeasurableSpace Ω := ℱ (t₀ + b * L)
    exact measurable_const.sub (measurable_intCast_comp (hts_meas (t₀ + b * L) i))
  have hGb_meas : MeasurableSet[ℱ (t₀ + b * L)] G_b := by
    have hRmax_m := measurable_finset_sup' hI fun i _ ↦ hRb_m i
    have hRmin_m := measurable_finset_inf' hI fun i _ ↦ hRb_m i
    let _ : MeasurableSpace Ω := ℱ (t₀ + b * L)
    exact (hAb_meas.inter (measurableSet_lt measurable_const (hRmax_m.sub hRmin_m))).inter
      (measurableSet_lt (hM0_m.sub measurable_const) hRmax_m)
  have hsub_ih : A_b ∩ (stepRelSet init route coin gap U I hU_compl t₀ L f_val ε (b + 1))ᶜ ⊆
      G_b ∩ {ω | (1 - (1 - ε / 2) * f_val) * (L : ℝ) <
        M_fn (t₀ + b * L + L) ω - M_fn (t₀ + b * L) ω} := by
    intro ω ⟨hωA, hω_notD⟩
    have hωE0 := stepGoodSet_subset_base init route coin gap lam U I hU_compl t₀ L f_val ε E₀ b hωA
    rcases hE₀_cond ω hωE0 with ⟨hM_ge, h_out⟩
    have hRmin_le : Rmin_fn ω ≤ M_fn t₀ ω - (b : ℝ) * (L : ℝ) * f_val * (1 - ε / 2) :=
      relAge_min_le_of_block_events init route coin gap hlam hU_compl hI hI_sub
        hε_pos hε_lt hf_pos ((Nat.mul_le_mul_right L hb.le).trans hBL_le) hM_ge h_out
        (fun q hq ↦ (stepGoodSet_past init route coin gap lam U I hU_compl t₀ L f_val ε E₀
          b q hq hωA).1)
        (fun q hq ↦ (stepGoodSet_past init route coin gap lam U I hU_compl t₀ L f_val ε E₀
          b q hq hωA).2)
    have h_antitone : ∀ i ∈ I, R ((b + 1) * L) ω i ≤ Rmax_fn ω := fun i hiI ↦ by
      have hts_le : (evalTimestamp init route coin gap (t₀ + b * L) ω i : ℝ) ≤
          (evalTimestamp init route coin gap (t₀ + (b + 1) * L) ω i : ℝ) := by
        exact_mod_cast evalTimestamp_mono init route coin gap (by nlinarith) ω i
      exact (by change (t₀ : ℝ) - _ ≤ (t₀ : ℝ) - _; linarith :
        R ((b + 1) * L) ω i ≤ R (b * L) ω i).trans (Finset.le_sup' (fun j ↦ R (b * L) ω j) hiI)
    have hmax_gt : M_fn t₀ ω - ((b : ℝ) - 2) * (L : ℝ) * f_val * (1 - ε / 2) < Rmax_fn ω := by
      by_contra hle; push Not at hle
      apply hω_notD; intro i hiI
      have := h_antitone i hiI; push_cast; linarith
    have hgap_gt : (L : ℝ) * f_val < Rmax_fn ω - Rmin_fn ω := by
      by_contra hle; push Not at hle
      have : 0 ≤ (L : ℝ) * f_val := by positivity
      have hLf_le : (L : ℝ) * f_val ≤ 2 * (L : ℝ) * f_val * (1 - ε / 2) := by nlinarith
      linarith
    have hDb := stepGoodSet_subset_stepRel init route coin gap lam U I hU_compl hI_sub t₀ L
      (by positivity) (by linarith) E₀ b hωA
    refine ⟨⟨⟨hωA, hgap_gt⟩, hmax_gt⟩, ?_⟩
    by_contra hgood
    exact hω_notD ((activeNearMax_card_le_and_step_of_large_gap init route coin gap
      hU_compl hI hI_sub hε_pos hε_lt hf_pos hB_ge hL_pos hb hBL_le hM_ge h_out
      hDb hgap_gt hmax_gt).2.2 (not_lt.mp hgood))
  have hGb_cond : ∀ ω ∈ G_b,
      (L : ℝ) * f_val ≤ M_fn (t₀ + b * L) ω ∧
      ((Finset.univ \ U).filter (fun q ↦
        M_fn (t₀ + b * L) ω - (L : ℝ) * f_val ≤
          evalAge init route coin gap (t₀ + b * L) ω q)).card ≤ τ := by
    intro ω ⟨⟨hωA, hgap_gt⟩, hmax_gt⟩
    have hωE0 := stepGoodSet_subset_base init route coin gap lam U I hU_compl t₀ L f_val ε E₀ b hωA
    rcases hE₀_cond ω hωE0 with ⟨hM_ge, h_out⟩
    have hDb := stepGoodSet_subset_stepRel init route coin gap lam U I hU_compl hI_sub t₀ L
      (by positivity) (by linarith) E₀ b hωA
    rcases activeNearMax_card_le_and_step_of_large_gap init route coin gap
      hU_compl hI hI_sub hε_pos hε_lt hf_pos hB_ge hL_pos hb hBL_le hM_ge h_out
      hDb hgap_gt hmax_gt with ⟨hMb_ge, hcard_le, _⟩
    exact ⟨hMb_ge, hcard_le.trans (Nat.sub_le_of_le_add hI_card)⟩
  have hih_bd := h_ih (t₀ + b * L) L G_b hGb_meas hGb_cond
  have hPGb_le : P.real G_b ≤ P.real E₀ := measureReal_mono
    (fun _ h ↦ stepGoodSet_subset_base init route coin gap lam U I hU_compl t₀ L f_val ε E₀ b h.1.1)
    (measure_ne_top P _)
  exact ((measureReal_mono hsub_ih (measure_ne_top P _)).trans hih_bd).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hexp_ih hC_ih.le) hPGb_le
      measureReal_nonneg (by positivity))

private lemma step_bad_subset (lam : Fin n → ℝ)
    {U I : Finset (Fin n)} (hU_compl : (Finset.univ \ U).Nonempty) (hI_sub : I ⊆ Finset.univ \ U)
    {t₀ W B L : ℕ} {f_val ε : ℝ} (hf_pos : 0 < f_val) (hε_pos : 0 < ε) (hε_lt : ε < 1)
    (hB_pos : 0 < B) (hB_ge_r : 8 / ε ≤ (B : ℝ)) (hL_ge_B : B ≤ L) (hBL_le : B * L ≤ W)
    (hL_div : L = W / B) (E₀ : Set Ω)
    (hE₀_cond : ∀ ω ∈ E₀,
      (W : ℝ) * f_val ≤ evalMaxAge init route coin gap U hU_compl t₀ ω ∧
      ∀ q ∈ (Finset.univ \ U) \ I,
        evalAge init route coin gap t₀ ω q <
          evalMaxAge init route coin gap U hU_compl t₀ ω - (W : ℝ) * f_val) :
    E₀ ∩ {ω | (1 - (1 - ε) * f_val) * (W : ℝ) <
        evalMaxAge init route coin gap U hU_compl (t₀ + W) ω -
          evalMaxAge init route coin gap U hU_compl t₀ ω} ⊆
      E₀ \ stepGoodSet init route coin gap lam U I hU_compl t₀ L f_val ε E₀ B := by
  intro ω ⟨hωE0, hbad⟩
  refine ⟨hωE0, fun hωAB ↦ ?_⟩
  rcases hE₀_cond ω hωE0 with ⟨_, h_out⟩
  have hDB := stepGoodSet_subset_stepRel init route coin gap lam U I hU_compl hI_sub t₀ L
    (by positivity) (by linarith) E₀ B hωAB
  have hW_lt : W < B * L + B := by
    have := Nat.div_add_mod W B; have := Nat.mod_lt W hB_pos; rw [← hL_div] at *; omega
  have hW_le_r : (W : ℝ) ≤ (B : ℝ) * (L : ℝ) + (B : ℝ) := by
    have : (W : ℝ) ≤ ((B * L + B : ℕ) : ℝ) := by exact_mod_cast hW_lt.le
    push_cast at this; exact this
  have hB_eps : 4 ≤ (B : ℝ) * (ε / 2) := by
    have := mul_le_mul_of_nonneg_right hB_ge_r hε_pos.le
    rw [div_mul_cancel₀ 8 hε_pos.ne'] at this; linarith
  have hL_ge_B_r : (B : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge_B
  have htarget_ineq : (W : ℝ) * (1 - ε) ≤ ((B : ℝ) - 3) * (L : ℝ) * (1 - ε / 2) := by
    have h1 := mul_le_mul_of_nonneg_right hW_le_r (by linarith : 0 ≤ 1 - ε)
    have h2 := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ (B : ℝ) * (ε / 2) - 3)
      (by positivity : 0 ≤ (L : ℝ))
    have h3 : 0 ≤ 3 * (L : ℝ) * (ε / 2) := by positivity
    have h4 : 0 ≤ (B : ℝ) * ε := by positivity
    nlinarith
  have htarget_f : (W : ℝ) * f_val * (1 - ε) ≤
      ((B : ℝ) - 3) * (L : ℝ) * f_val * (1 - ε / 2) := by
    have := mul_le_mul_of_nonneg_right htarget_ineq hf_pos.le; linarith
  have hall_le : evalMaxAge init route coin gap U hU_compl (t₀ + W) ω ≤
      evalMaxAge init route coin gap U hU_compl t₀ ω + (1 - (1 - ε) * f_val) * (W : ℝ) := by
    change (Finset.univ \ U).sup' hU_compl (fun q ↦ evalAge init route coin gap (t₀ + W) ω q) ≤ _
    rw [Finset.sup'_le_iff]; intro q hqU
    by_cases hqI : q ∈ I
    · rw [evalAge_def]
      have hts_mono : (evalTimestamp init route coin gap (t₀ + B * L) ω q : ℝ) ≤
          (evalTimestamp init route coin gap (t₀ + W) ω q : ℝ) := by
        exact_mod_cast evalTimestamp_mono init route coin gap (by omega) ω q
      have hRW_le : evalRelAge init route coin gap t₀ W ω q ≤
          evalRelAge init route coin gap t₀ (B * L) ω q := by
        change (t₀ : ℝ) - _ ≤ (t₀ : ℝ) - _; linarith
      have hDB_q := hDB q hqI
      have hraw : ((t₀ + W : ℕ) : ℝ) - (evalTimestamp init route coin gap (t₀ + W) ω q : ℝ) =
          (W : ℝ) + evalRelAge init route coin gap t₀ W ω q := by
        change _ = (W : ℝ) + ((t₀ : ℝ) - _); push_cast; ring
      rw [hraw]
      have : 0 ≤ (W : ℝ) + ε * ((W : ℝ) * f_val) := by positivity
      exact max_le (by linarith [(hE₀_cond ω hωE0).1]) (by linarith)
    · have h1 := evalAge_add_le init route coin gap t₀ W ω q
      have h2 := h_out q (Finset.mem_sdiff.mpr ⟨hqU, hqI⟩)
      have : 0 ≤ ε * ((W : ℝ) * f_val) := by positivity
      linarith
  linarith [mem_ofPred.mp hbad]

private lemma evalAge_window_decrease_fixed_set_step [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) (lam : Fin n → ℝ)
    (hlam : ∀ i, 0 < lam i) {U I : Finset (Fin n)}
    (hU_compl : (Finset.univ \ U).Nonempty) (hI : I.Nonempty) (hI_sub : I ⊆ Finset.univ \ U)
    {τ : ℕ} (hI_card : I.card ≤ τ + 1)
    {f_val γ ε C_ih c_ih C_g c_g C_c c_c : ℝ}
    (hf_pos : 0 < f_val) (_hγ : γ ∈ Set.Ioc (0 : ℝ) 1)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) (hC_ih : 0 < C_ih) (_hc_ih : 0 < c_ih)
    (hC_g : 0 < C_g) (_hc_g : 0 < c_g) (hC_c : 0 < C_c) (_hc_c : 0 < c_c)
    (hts_meas : ∀ t i, Measurable[ℱ t] (fun ω ↦ evalTimestamp init route coin gap t ω i))
    (hclr_meas : ∀ t i, Measurable[ℱ (t + 1)] (fun ω ↦ evalClr init route coin gap t ω i))
    (hgap_meas : ∀ t i, Measurable[ℱ (t + 1)] (fun ω ↦ gap t ω i))
    (h_ih : ∀ (t₁ W₁ : ℕ) (E₁ : Set Ω), MeasurableSet[ℱ t₁] E₁ →
      (∀ ω ∈ E₁, (W₁ : ℝ) * f_val ≤
          (Finset.univ \ U).sup' hU_compl (fun q ↦ evalAge init route coin gap t₁ ω q) ∧
        ((Finset.univ \ U).filter (fun q ↦
          (Finset.univ \ U).sup' hU_compl (fun q' ↦ evalAge init route coin gap t₁ ω q') -
            (W₁ : ℝ) * f_val ≤ evalAge init route coin gap t₁ ω q)).card ≤ τ) →
      P.real (E₁ ∩ {ω | (1 - (1 - ε / 2) * f_val) * (W₁ : ℝ) <
        (Finset.univ \ U).sup' hU_compl (fun q ↦ evalAge init route coin gap (t₁ + W₁) ω q) -
          (Finset.univ \ U).sup' hU_compl (fun q ↦ evalAge init route coin gap t₁ ω q)}) ≤
        C_ih * Real.exp (-c_ih * (W₁ : ℝ) ^ γ) * P.real E₁)
    (h_gap : ∀ (t₁ L₁ : ℕ) (i : Fin n) (E₁ : Set Ω), MeasurableSet[ℱ t₁] E₁ →
      P.real (E₁ ∩ {ω | ∑ k ∈ Finset.range L₁,
        evalClr init route coin gap (t₁ + k) ω i *
          ((gap (t₁ + k) ω i : ℝ) - (lam i)⁻¹) < -(ε * f_val / 4 * (L₁ : ℝ))}) ≤
        C_g * Real.exp (-c_g * (L₁ : ℝ) ^ γ) * P.real E₁)
    (h_clr : ∀ (t₁ L₁ : ℕ) (E₁ : Set Ω), MeasurableSet[ℱ t₁] E₁ →
      P.real (E₁ ∩ {ω |
        (∀ k < L₁, evalDom init route coin gap (t₁ + k) U I ω) ∧
        ∑ k ∈ Finset.range L₁, ∑ i ∈ I, evalClr init route coin gap (t₁ + k) ω i <
          (1 - ε / 4) * (L₁ : ℝ) * f_val * arrivalSum lam I}) ≤
        C_c * Real.exp (-c_c * (L₁ : ℝ) ^ γ) * P.real E₁)
    {t₀ W : ℕ} (hW_ge : Nat.ceil (8 / ε) * Nat.ceil (8 / ε) ≤ W)
    {E₀ : Set Ω} (hE₀_meas : MeasurableSet[ℱ t₀] E₀)
    (hE₀_cond : ∀ ω ∈ E₀,
      (W : ℝ) * f_val ≤
        (Finset.univ \ U).sup' hU_compl (fun q ↦ evalAge init route coin gap t₀ ω q) ∧
      ∀ q ∈ (Finset.univ \ U) \ I,
        evalAge init route coin gap t₀ ω q <
          (Finset.univ \ U).sup' hU_compl (fun q' ↦ evalAge init route coin gap t₀ ω q') -
            (W : ℝ) * f_val) :
    let B := Nat.ceil (8 / ε)
    let L := W / B
    let c_min := min c_ih (min c_g c_c)
    P.real (E₀ ∩ {ω | (1 - (1 - ε) * f_val) * (W : ℝ) <
      (Finset.univ \ U).sup' hU_compl (fun q ↦ evalAge init route coin gap (t₀ + W) ω q) -
        (Finset.univ \ U).sup' hU_compl (fun q ↦ evalAge init route coin gap t₀ ω q)}) ≤
      ((B : ℝ) * (C_ih + (n : ℝ) * C_g + C_c)) *
        Real.exp (-c_min * (L : ℝ) ^ γ) * P.real E₀ := by
  intro B L c_min
  have h8_gt : (8 : ℝ) < 8 / ε := (lt_div_iff₀ hε_pos).mpr (by linarith)
  have hB_ge_r : 8 / ε ≤ (B : ℝ) := Nat.le_ceil (8 / ε)
  have hB_ge9 : 9 ≤ B := Nat.succ_le_of_lt (by exact_mod_cast h8_gt.trans_le hB_ge_r)
  have hB_pos : 0 < B := by omega
  have hL_ge_B : B ≤ L := (Nat.le_div_iff_mul_le hB_pos).mpr (by rwa [mul_comm])
  have hL_pos : 0 < L := lt_of_lt_of_le hB_pos hL_ge_B
  have hBL_le : B * L ≤ W := Nat.mul_div_le W B
  have hL_rpow_nn : 0 ≤ (L : ℝ) ^ γ := Real.rpow_nonneg (Nat.cast_nonneg L) γ
  let A := stepGoodSet init route coin gap lam U I hU_compl t₀ L f_val ε E₀
  have hA_meas : ∀ b, MeasurableSet[ℱ (t₀ + b * L)] (A b) :=
    stepGoodSet_measurable init route coin gap ℱ lam U I hU_compl hts_meas hclr_meas hgap_meas
      t₀ L f_val ε hE₀_meas
  have hstep_bound : ∀ b ∈ Finset.range B,
      P.real (A b \ A (b + 1)) ≤
        (C_ih + (n : ℝ) * C_g + C_c) * Real.exp (-c_min * (L : ℝ) ^ γ) * P.real E₀ := by
    intro b hb_mem
    have hb : b < B := Finset.mem_range.mp hb_mem
    have hPE_le : P.real (A b) ≤ P.real E₀ := measureReal_mono
      (stepGoodSet_subset_base init route coin gap lam U I hU_compl t₀ L f_val ε E₀ b)
      (measure_ne_top P _)
    have hexp_g : Real.exp (-c_g * (L : ℝ) ^ γ) ≤ Real.exp (-c_min * (L : ℝ) ^ γ) :=
      Real.exp_le_exp.mpr
        (by nlinarith [(min_le_right c_ih (min c_g c_c)).trans (min_le_left c_g c_c)])
    have hexp_c : Real.exp (-c_c * (L : ℝ) ^ γ) ≤ Real.exp (-c_min * (L : ℝ) ^ γ) :=
      Real.exp_le_exp.mpr
        (by nlinarith [(min_le_right c_ih (min c_g c_c)).trans (min_le_right c_g c_c)])
    have hgap_b : P.real (A b ∩ (stepGapSet init route coin gap lam I t₀ L f_val ε b)ᶜ) ≤
        (n : ℝ) * C_g * Real.exp (-c_min * (L : ℝ) ^ γ) * P.real E₀ := by
      have hsub_g : A b ∩ (stepGapSet init route coin gap lam I t₀ L f_val ε b)ᶜ ⊆
          ⋃ i ∈ I, (A b ∩ {ω | ∑ k ∈ Finset.range L,
            evalClr init route coin gap (t₀ + b * L + k) ω i *
              ((gap (t₀ + b * L + k) ω i : ℝ) - (lam i)⁻¹) <
                -(ε * f_val / 4 * (L : ℝ))}) := by
        intro ω ⟨hωA, hωG⟩
        simp only [stepGapSet, mem_compl_iff, mem_ofPred, not_forall, not_le] at hωG
        rcases hωG with ⟨i, hiI, hlt⟩
        refine Set.mem_biUnion hiI ⟨hωA, ?_⟩
        change ∑ k ∈ Finset.range L, _ < -(ε * f_val / 4 * (L : ℝ))
        linarith [show ε * f_val / 4 * (L : ℝ) = ε * (L : ℝ) * f_val / 4 by ring]
      have hcard_I : (I.card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (I.card_le_univ.trans_eq (Fintype.card_fin n))
      calc P.real (A b ∩ (stepGapSet init route coin gap lam I t₀ L f_val ε b)ᶜ)
          ≤ ∑ i ∈ I, P.real (A b ∩ {ω | ∑ k ∈ Finset.range L,
              evalClr init route coin gap (t₀ + b * L + k) ω i *
                ((gap (t₀ + b * L + k) ω i : ℝ) - (lam i)⁻¹) <
                  -(ε * f_val / 4 * (L : ℝ))}) :=
            (measureReal_mono hsub_g (measure_ne_top P _)).trans (measureReal_biUnion_finset_le I _)
        _ ≤ ∑ _i ∈ I, C_g * Real.exp (-c_min * (L : ℝ) ^ γ) * P.real E₀ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hi_bd := h_gap (t₀ + b * L) L i (A b) (hA_meas b)
            simp only [evalClr, Nat.add_assoc] at hi_bd ⊢
            exact hi_bd.trans (mul_le_mul (mul_le_mul_of_nonneg_left hexp_g hC_g.le)
              hPE_le measureReal_nonneg (by positivity))
        _ ≤ (n : ℝ) * C_g * Real.exp (-c_min * (L : ℝ) ^ γ) * P.real E₀ := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            nlinarith [show 0 ≤ C_g * Real.exp (-c_min * (L : ℝ) ^ γ) * P.real E₀ by positivity]
    have hclr_b : P.real (A b ∩ (stepClrSet init route coin gap lam U I t₀ L f_val ε b)ᶜ) ≤
        C_c * Real.exp (-c_min * (L : ℝ) ^ γ) * P.real E₀ := by
      have hsub_c : A b ∩ (stepClrSet init route coin gap lam U I t₀ L f_val ε b)ᶜ ⊆ A b ∩ {ω |
          (∀ k < L, evalDom init route coin gap (t₀ + b * L + k) U I ω) ∧
          ∑ k ∈ Finset.range L, ∑ i ∈ I, evalClr init route coin gap (t₀ + b * L + k) ω i <
            (1 - ε / 4) * (L : ℝ) * f_val * arrivalSum lam I} := by
        intro ω ⟨hωA, hωF⟩
        simp only [stepClrSet, mem_compl_iff, mem_ofPred, not_or, not_exists, not_and, not_not,
          not_le] at hωF
        exact ⟨hωA, hωF⟩
      have hc_bd := h_clr (t₀ + b * L) L (A b) (hA_meas b)
      simp only [evalDom, evalClr, Nat.add_assoc] at hc_bd hsub_c
      exact ((measureReal_mono hsub_c (measure_ne_top P _)).trans hc_bd).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hexp_c hC_c.le) hPE_le
          measureReal_nonneg (by positivity))
    have hD_b := step_rel_prob_bound init route coin gap P ℱ lam hlam hU_compl hI hI_sub hI_card
      hf_pos hε_pos hε_lt hC_ih (min_le_left c_ih (min c_g c_c)) hL_rpow_nn
      (by omega) hL_pos hb hBL_le hts_meas h_ih hE₀_cond (hA_meas b)
    have hdiff_sub : A b \ A (b + 1) ⊆
        (A b ∩ (stepRelSet init route coin gap U I hU_compl t₀ L f_val ε (b + 1))ᶜ) ∪
          (A b ∩ (stepGapSet init route coin gap lam I t₀ L f_val ε b)ᶜ) ∪
          (A b ∩ (stepClrSet init route coin gap lam U I t₀ L f_val ε b)ᶜ) := by
      intro ω ⟨hωA, hnot⟩
      by_cases h1 : ω ∈ stepRelSet init route coin gap U I hU_compl t₀ L f_val ε (b + 1)
      · by_cases h2 : ω ∈ stepGapSet init route coin gap lam I t₀ L f_val ε b
        · right; exact ⟨hωA, fun h3 ↦ hnot ⟨⟨⟨hωA, h1⟩, h2⟩, h3⟩⟩
        · left; right; exact ⟨hωA, h2⟩
      · left; left; exact ⟨hωA, h1⟩
    have hunion1 := (measureReal_mono hdiff_sub (measure_ne_top P _)).trans
      ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
    linarith
  have hAB_good := step_bad_subset init route coin gap lam hU_compl hI_sub
    hf_pos hε_pos hε_lt hB_pos hB_ge_r hL_ge_B hBL_le rfl E₀ hE₀_cond
  have htelescope : E₀ \ A B ⊆ ⋃ b ∈ Finset.range B, (A b \ A (b + 1)) := by
    have haux : ∀ k, A 0 \ A k ⊆ ⋃ b ∈ Finset.range k, (A b \ A (b + 1)) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        intro ω ⟨h0, hnk1⟩
        by_cases hk : ω ∈ A k
        · exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), hk, hnk1⟩
        · rcases Set.mem_iUnion₂.mp (ih ⟨h0, hk⟩) with ⟨b, hb, hmem⟩
          exact Set.mem_iUnion₂.mpr
            ⟨b, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hb)), hmem⟩
    exact haux B
  change P.real (E₀ ∩ {ω | (1 - (1 - ε) * f_val) * (W : ℝ) <
      evalMaxAge init route coin gap U hU_compl (t₀ + W) ω -
        evalMaxAge init route coin gap U hU_compl t₀ ω}) ≤ _
  calc P.real (E₀ ∩ {ω | (1 - (1 - ε) * f_val) * (W : ℝ) <
        evalMaxAge init route coin gap U hU_compl (t₀ + W) ω -
          evalMaxAge init route coin gap U hU_compl t₀ ω})
      ≤ ∑ b ∈ Finset.range B, P.real (A b \ A (b + 1)) :=
        (measureReal_mono (hAB_good.trans htelescope) (measure_ne_top P _)).trans
          (measureReal_biUnion_finset_le (Finset.range B) _)
    _ ≤ ((B : ℝ) * (C_ih + (n : ℝ) * C_g + C_c)) * Real.exp (-c_min * (L : ℝ) ^ γ) * P.real E₀ :=
        (Finset.sum_le_sum hstep_bound).trans_eq (by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)

end EngineHelpers

/-- **General adapted window age-decrease engine (arbitrary window length):** for any adapted
deferred-decisions queuing trajectory whose per-block weighted arrival-gap deviations and stopped
priority-dominated packet clearances satisfy stretched-exponential lower-tail bounds with exponent
`γ ∈ (0, 1]`, whenever at step `t₀` on an `ℱ t₀`-measurable event `E₀` the maximum age outside `U`
is at least `W * f_val` and at most `τ` queues outside `U` are within `W * f_val` of that maximum,
the maximum age outside `U` grows by more than `(1 - (1 - ε) * f_val) * W` over `[t₀, t₀ + W)`
with probability at most `C₁ * exp (-C₂ * W ^ γ) * P.real E₀`. -/
theorem evalAge_window_decrease_of_block_tail_arbitrary_window {n m : ℕ} {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    (init : Fin n → ℤ) (route : ℕ → Ω → Fin n → Fin m)
    (coin : ℕ → Ω → Fin m → Bool) (gap : ℕ → Ω → Fin n → ℕ) (lam : Fin n → ℝ)
    (hlam : ∀ i, 0 < lam i) {U : Finset (Fin n)} (hU_compl : (Finset.univ \ U).Nonempty)
    {f_val γ : ℝ} (hf_nonneg : 0 ≤ f_val) (hγ : γ ∈ Set.Ioc (0 : ℝ) 1)
    (hts_meas : ∀ t i, Measurable[ℱ t] (fun ω ↦ evalTimestamp init route coin gap t ω i))
    (hclr_meas : ∀ t i, Measurable[ℱ (t + 1)]
      (fun ω ↦ stepCleared t (evalTimestamp init route coin gap t ω) (route t ω) (coin t ω) i))
    (hgap_meas : ∀ t i, Measurable[ℱ (t + 1)] (fun ω ↦ gap t ω i))
    (h_gap_tail : ∀ δ_rel > 0, ∃ C_g > 0, ∃ c_g > 0,
      ∀ (t₁ L₁ : ℕ) (i : Fin n) (E₁ : Set Ω), MeasurableSet[ℱ t₁] E₁ →
        P.real (E₁ ∩ {ω | ∑ k ∈ Finset.range L₁,
          stepCleared (t₁ + k) (evalTimestamp init route coin gap (t₁ + k) ω)
            (route (t₁ + k) ω) (coin (t₁ + k) ω) i *
            ((gap (t₁ + k) ω i : ℝ) - (lam i)⁻¹) < -(δ_rel * (L₁ : ℝ))}) ≤
          C_g * Real.exp (-c_g * (L₁ : ℝ) ^ γ) * P.real E₁)
    (h_clr_tail : ∀ δ_rel ∈ Set.Ioo (0 : ℝ) 1, ∃ C_c > 0, ∃ c_c > 0,
      ∀ (t₁ L₁ : ℕ) (K : Finset (Fin n)), K.Nonempty → K ⊆ Finset.univ \ U →
        ∀ (E₁ : Set Ω), MeasurableSet[ℱ t₁] E₁ →
          P.real (E₁ ∩ {ω |
            (∀ k < L₁, ∀ i ∈ K,
              evalTimestamp init route coin gap (t₁ + k) ω i ≤ ((t₁ + k : ℕ) : ℤ) ∧
              ∀ q ∉ U ∪ K,
                evalTimestamp init route coin gap (t₁ + k) ω q ≤ ((t₁ + k : ℕ) : ℤ) →
                evalTimestamp init route coin gap (t₁ + k) ω i <
                  evalTimestamp init route coin gap (t₁ + k) ω q) ∧
            ∑ k ∈ Finset.range L₁, ∑ i ∈ K,
              stepCleared (t₁ + k) (evalTimestamp init route coin gap (t₁ + k) ω)
                (route (t₁ + k) ω) (coin (t₁ + k) ω) i <
              (1 - δ_rel) * (L₁ : ℝ) * f_val * arrivalSum lam K}) ≤
            C_c * Real.exp (-c_c * (L₁ : ℝ) ^ γ) * P.real E₁)
    (τ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (t₀ W : ℕ) (E₀ : Set Ω), MeasurableSet[ℱ t₀] E₀ →
      (∀ ω ∈ E₀,
        (W : ℝ) * f_val ≤
          (Finset.univ \ U).sup' hU_compl (fun q ↦ evalAge init route coin gap t₀ ω q) ∧
        ((Finset.univ \ U).filter (fun q ↦
          (Finset.univ \ U).sup' hU_compl (fun q' ↦ evalAge init route coin gap t₀ ω q') -
            (W : ℝ) * f_val ≤ evalAge init route coin gap t₀ ω q)).card ≤ τ) →
      P.real (E₀ ∩ {ω | (1 - (1 - ε) * f_val) * (W : ℝ) <
        (Finset.univ \ U).sup' hU_compl (fun q ↦ evalAge init route coin gap (t₀ + W) ω q) -
          (Finset.univ \ U).sup' hU_compl (fun q ↦ evalAge init route coin gap t₀ ω q)}) ≤
        C₁ * Real.exp (-C₂ * (W : ℝ) ^ γ) * P.real E₀ := by
  induction τ generalizing ε with
  | zero =>
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun t₀ W E₀ _ hcond ↦ ?_⟩
    have hempty : E₀ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
      obtain ⟨q_max, hq_mem, hq_eq⟩ := Finset.exists_mem_eq_sup' hU_compl
        (fun q ↦ evalAge init route coin gap t₀ ω q)
      have hWf_nn : 0 ≤ (W : ℝ) * f_val := mul_nonneg (Nat.cast_nonneg W) hf_nonneg
      have hpos_card : 0 < ((Finset.univ \ U).filter (fun q ↦
          (Finset.univ \ U).sup' hU_compl (fun q' ↦ evalAge init route coin gap t₀ ω q') -
            (W : ℝ) * f_val ≤ evalAge init route coin gap t₀ ω q)).card :=
        Finset.card_pos.mpr ⟨q_max, Finset.mem_filter.mpr ⟨hq_mem, by linarith⟩⟩
      have hle_zero := (hcond ω hω).2; omega
    subst hempty; simp only [Set.empty_inter, measureReal_empty, mul_zero, le_rfl]
  | succ τ ih =>
    by_cases htriv : 1 ≤ ε ∨ f_val = 0
    · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun t₀ W E₀ _ _ ↦ ?_⟩
      have hbad_empty : {ω | (1 - (1 - ε) * f_val) * (W : ℝ) <
          (Finset.univ \ U).sup' hU_compl (fun q ↦ evalAge init route coin gap (t₀ + W) ω q) -
            (Finset.univ \ U).sup' hU_compl (fun q ↦ evalAge init route coin gap t₀ ω q)} = ∅ := by
        ext ω; simp only [mem_ofPred, Set.mem_empty_iff_false, iff_false, not_lt]
        have hle_sup : (Finset.univ \ U).sup' hU_compl
            (fun q ↦ evalAge init route coin gap (t₀ + W) ω q) ≤
            (Finset.univ \ U).sup' hU_compl (fun q ↦ evalAge init route coin gap t₀ ω q) +
              (W : ℝ) := by
          rw [Finset.sup'_le_iff]; intro q hq
          linarith [evalAge_add_le init route coin gap t₀ W ω q,
            Finset.le_sup' (fun q' ↦ evalAge init route coin gap t₀ ω q') hq]
        have h1 : (1 - ε) * f_val ≤ 0 := by
          rcases htriv with hε1 | rfl
          · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hf_nonneg
          · simp
        linarith [le_mul_of_one_le_left (Nat.cast_nonneg W) (by linarith : 1 ≤ 1 - (1 - ε) * f_val)]
      rw [hbad_empty, Set.inter_empty, measureReal_empty]
      exact mul_nonneg (mul_nonneg zero_le_one (Real.exp_nonneg _)) measureReal_nonneg
    · obtain ⟨hε_lt1, hf_ne⟩ := not_or.mp htriv
      have hε_lt1 : ε < 1 := lt_of_not_ge hε_lt1
      have hf_pos : 0 < f_val := lt_of_le_of_ne hf_nonneg (Ne.symm hf_ne)
      obtain ⟨C_ih, hC_ih, c_ih, hc_ih, h_ih⟩ := ih (by linarith : 0 < ε / 2)
      obtain ⟨C_g, hC_g, c_g, hc_g, h_gap⟩ := h_gap_tail (ε * f_val / 4) (by positivity)
      obtain ⟨C_c, hC_c, c_c, hc_c, h_clr⟩ := h_clr_tail (ε / 4) ⟨by linarith, by linarith⟩
      let B : ℕ := Nat.ceil (8 / ε)
      have hB_pos : 0 < B := Nat.ceil_pos.mpr (by positivity)
      have hn_pos : 0 < n := by rcases hU_compl with ⟨q, _⟩; exact Fin.pos q
      let c_min : ℝ := min c_ih (min c_g c_c)
      have hc_min_pos : 0 < c_min := lt_min hc_ih (lt_min hc_g hc_c)
      let C_step : ℝ := (B : ℝ) * (C_ih + (n : ℝ) * C_g + C_c)
      have hC_step_pos : 0 < C_step := by
        have : 0 < (B : ℝ) := Nat.cast_pos.mpr hB_pos
        have : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        positivity
      have hB_rpos : 0 < (B : ℝ) := Nat.cast_pos.mpr hB_pos
      let C₂ : ℝ := c_min / (2 * (B : ℝ)) ^ γ
      have hC₂_pos : 0 < C₂ := div_pos hc_min_pos (Real.rpow_pos_of_pos (by positivity) γ)
      let C₁ : ℝ := max C_step (Real.exp (C₂ * ((B * B : ℕ) : ℝ) ^ γ))
      have hC₁_pos : 0 < C₁ := hC_step_pos.trans_le (le_max_left _ _)
      refine ⟨C₁, hC₁_pos, C₂, hC₂_pos, fun t₀ W E₀ hE₀_meas hE₀_cond ↦ ?_⟩
      by_cases hW_ge : B * B ≤ W
      · let L : ℕ := W / B
        have hL_ge_B : B ≤ L := (Nat.le_div_iff_mul_le hB_pos).mpr (by rwa [mul_comm])
        have hW_le_2BL : (W : ℝ) ≤ (2 * (B : ℝ)) * (L : ℝ) := by
          have hlt : W < B * L + B := by
            have := Nat.div_add_mod W B; have := Nat.mod_lt W hB_pos; dsimp only [L]; omega
          have hcast : (W : ℝ) ≤ ((2 * B * L : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : W ≤ _)
          push_cast at hcast; linarith
        have hexp_WL : Real.exp (-c_min * (L : ℝ) ^ γ) ≤ Real.exp (-C₂ * (W : ℝ) ^ γ) := by
          refine Real.exp_le_exp.mpr ?_
          have h2B_pos : 0 < 2 * (B : ℝ) := by positivity
          have hrpow_le : ((W : ℝ) / (2 * (B : ℝ))) ^ γ ≤ (L : ℝ) ^ γ :=
            Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg W) h2B_pos.le)
              ((div_le_iff₀ h2B_pos).mpr (mul_comm (2 * (B : ℝ)) (L : ℝ) ▸ hW_le_2BL)) hγ.1.le
          rw [Real.div_rpow (Nat.cast_nonneg W) h2B_pos.le] at hrpow_le
          have hmul := mul_le_mul_of_nonneg_left hrpow_le hc_min_pos.le
          dsimp only [C₂]
          linarith [show c_min * ((W : ℝ) ^ γ / (2 * (B : ℝ)) ^ γ) =
            (c_min / (2 * (B : ℝ)) ^ γ) * (W : ℝ) ^ γ by ring]
        let M₀_fn : Ω → ℝ := fun ω ↦
          (Finset.univ \ U).sup' hU_compl (fun q ↦ evalAge init route coin gap t₀ ω q)
        let actSet : Ω → Finset (Fin n) := fun ω ↦
          (Finset.univ \ U).filter (fun q ↦
            M₀_fn ω - (W : ℝ) * f_val ≤ evalAge init route coin gap t₀ ω q)
        let bad : Set Ω := {ω | (1 - (1 - ε) * f_val) * (W : ℝ) <
          (Finset.univ \ U).sup' hU_compl (fun q ↦ evalAge init route coin gap (t₀ + W) ω q) -
            M₀_fn ω}
        have hAge_m : ∀ t q, Measurable[ℱ t] (fun ω ↦ evalAge init route coin gap t ω q) :=
          evalAge_measurable init route coin gap ℱ hts_meas
        have hM₀_m : Measurable[ℱ t₀] M₀_fn :=
          measurable_finset_sup' hU_compl fun q _ ↦ hAge_m t₀ q
        have hbad_mΩ : MeasurableSet bad := by
          let mW := ℱ (t₀ + W)
          have hMW_m : Measurable[mW] (fun ω ↦ (Finset.univ \ U).sup' hU_compl
              (fun q ↦ evalAge init route coin gap (t₀ + W) ω q)) :=
            measurable_finset_sup' hU_compl fun q _ ↦ hAge_m (t₀ + W) q
          have hM₀_mW : Measurable[mW] M₀_fn :=
            hM₀_m.mono (ℱ.mono (Nat.le_add_right t₀ W)) le_rfl
          let _ : MeasurableSpace Ω := mW
          exact ℱ.le (t₀ + W) _ (measurableSet_lt measurable_const (hMW_m.sub hM₀_mW))
        let fam : Finset (Finset (Fin n)) :=
          (Finset.univ \ U).powerset.filter (fun I ↦ I.Nonempty ∧ I.card ≤ τ + 1)
        let piece : Finset (Fin n) → Set Ω := fun I ↦ E₀ ∩ {ω | actSet ω = I}
        have hpiece_ft0 : ∀ I ∈ fam, MeasurableSet[ℱ t₀] (piece I) := by
          intro I hI_fam
          have hI_sub : I ⊆ Finset.univ \ U :=
            Finset.mem_powerset.mp (Finset.mem_filter.mp hI_fam).1
          have heq_set : {ω | actSet ω = I} =
              (⋂ i ∈ I, {ω | M₀_fn ω - (W : ℝ) * f_val ≤ evalAge init route coin gap t₀ ω i}) ∩
              (⋂ q ∈ (Finset.univ \ U) \ I,
                {ω | evalAge init route coin gap t₀ ω q < M₀_fn ω - (W : ℝ) * f_val}) := by
            ext ω; simp only [actSet, mem_ofPred, Set.mem_inter_iff, Set.mem_iInter]
            constructor
            · rintro rfl
              refine ⟨fun i hi ↦ (Finset.mem_filter.mp hi).2, fun q hq_sdiff ↦ ?_⟩
              rcases Finset.mem_sdiff.mp hq_sdiff with ⟨hqU, hq_not⟩
              by_contra hge; push Not at hge; exact hq_not (Finset.mem_filter.mpr ⟨hqU, hge⟩)
            · rintro ⟨hin, hout⟩; ext q; constructor
              · intro hq; rcases Finset.mem_filter.mp hq with ⟨hqU, hge⟩
                by_contra hqI; linarith [hout q (Finset.mem_sdiff.mpr ⟨hqU, hqI⟩)]
              · intro hqI; exact Finset.mem_filter.mpr ⟨hI_sub hqI, hin q hqI⟩
          let _ : MeasurableSpace Ω := ℱ t₀
          dsimp only [piece]; rw [heq_set]
          exact hE₀_meas.inter ((Finset.measurableSet_biInter I fun i _ ↦
            measurableSet_le (hM₀_m.sub measurable_const) (hAge_m t₀ i)).inter
            (Finset.measurableSet_biInter _ fun q _ ↦
              measurableSet_lt (hAge_m t₀ q) (hM₀_m.sub measurable_const)))
        have hdisj_piece : Set.PairwiseDisjoint (↑fam) piece := fun _ _ _ _ hne ↦
          Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)
        have hdisj_inter : Set.PairwiseDisjoint (↑fam) (fun I ↦ piece I ∩ bad) :=
          fun _ h1 _ h2 hne ↦ (hdisj_piece h1 h2 hne).mono
            Set.inter_subset_left Set.inter_subset_left
        have hunion_E0 : (⋃ I ∈ fam, piece I) = E₀ := by
          ext ω; simp only [Set.mem_iUnion, piece, Set.mem_inter_iff, mem_ofPred]
          refine ⟨fun ⟨_, _, hωE0, _⟩ ↦ hωE0, fun hωE0 ↦ ?_⟩
          obtain ⟨q_max, hq_mem, hq_eq⟩ := Finset.exists_mem_eq_sup' hU_compl
            (fun q ↦ evalAge init route coin gap t₀ ω q)
          have hWf_nn : 0 ≤ (W : ℝ) * f_val := by positivity
          have hne_act : (actSet ω).Nonempty :=
            ⟨q_max, Finset.mem_filter.mpr ⟨hq_mem, by dsimp only [M₀_fn]; linarith⟩⟩
          exact ⟨actSet ω, Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hne_act, (hE₀_cond ω hωE0).2⟩,
            hωE0, rfl⟩
        have hunion_bad : (⋃ I ∈ fam, (piece I ∩ bad)) = E₀ ∩ bad := by
          rw [← hunion_E0]; ext ω; simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
          exact ⟨fun ⟨I, hI, hP, hB⟩ ↦ ⟨⟨I, hI, hP⟩, hB⟩, fun ⟨⟨I, hI, hP⟩, hB⟩ ↦ ⟨I, hI, hP, hB⟩⟩
        have hpiece_bd : ∀ I ∈ fam,
            P.real (piece I ∩ bad) ≤
              C_step * Real.exp (-c_min * (L : ℝ) ^ γ) * P.real (piece I) := by
          intro I hI_fam
          rcases Finset.mem_filter.mp hI_fam with ⟨hI_pow, hI_ne, hI_card⟩
          have hI_sub : I ⊆ Finset.univ \ U := Finset.mem_powerset.mp hI_pow
          refine evalAge_window_decrease_fixed_set_step init route coin gap P ℱ lam hlam
            hU_compl hI_ne hI_sub hI_card hf_pos hγ hε hε_lt1 hC_ih hc_ih hC_g hc_g hC_c hc_c
            hts_meas hclr_meas hgap_meas h_ih h_gap
            (fun t₁ L₁ E₁ hE₁ ↦ h_clr t₁ L₁ I hI_ne hI_sub E₁ hE₁) hW_ge
            (hpiece_ft0 I hI_fam) fun ω ⟨hωE0, hact_eq⟩ ↦ ⟨(hE₀_cond ω hωE0).1, ?_⟩
          intro q hq_sdiff
          rcases Finset.mem_sdiff.mp hq_sdiff with ⟨hqU, hq_notI⟩
          rw [← hact_eq] at hq_notI
          by_contra hge; push Not at hge; exact hq_notI (Finset.mem_filter.mpr ⟨hqU, hge⟩)
        change P.real (E₀ ∩ bad) ≤ _
        calc P.real (E₀ ∩ bad)
            = P.real (⋃ I ∈ fam, (piece I ∩ bad)) := by rw [hunion_bad]
          _ = ∑ I ∈ fam, P.real (piece I ∩ bad) := measureReal_biUnion_finset hdisj_inter
              (fun I hI ↦ (ℱ.le t₀ _ (hpiece_ft0 I hI)).inter hbad_mΩ)
          _ ≤ ∑ I ∈ fam, C_step * Real.exp (-c_min * (L : ℝ) ^ γ) * P.real (piece I) :=
              Finset.sum_le_sum hpiece_bd
          _ = C_step * Real.exp (-c_min * (L : ℝ) ^ γ) * P.real E₀ := by
              rw [← Finset.mul_sum, ← measureReal_biUnion_finset hdisj_piece
                (fun I hI ↦ ℱ.le t₀ _ (hpiece_ft0 I hI)), hunion_E0]
          _ ≤ C₁ * Real.exp (-C₂ * (W : ℝ) ^ γ) * P.real E₀ := mul_le_mul_of_nonneg_right
              (mul_le_mul (le_max_left _ _) hexp_WL (Real.exp_nonneg _) hC₁_pos.le)
              measureReal_nonneg
      · push Not at hW_ge
        have hrpow_le : (W : ℝ) ^ γ ≤ ((B * B : ℕ) : ℝ) ^ γ :=
          Real.rpow_le_rpow (Nat.cast_nonneg W) (by exact_mod_cast hW_ge.le) hγ.1.le
        have hone_le : 1 ≤ C₁ * Real.exp (-C₂ * (W : ℝ) ^ γ) := by
          calc (1 : ℝ)
              = Real.exp (C₂ * ((B * B : ℕ) : ℝ) ^ γ) *
                  Real.exp (-C₂ * ((B * B : ℕ) : ℝ) ^ γ) := by
                rw [← Real.exp_add]; ring_nf; exact Real.exp_zero.symm
            _ ≤ C₁ * Real.exp (-C₂ * (W : ℝ) ^ γ) := mul_le_mul (le_max_right _ _)
                (Real.exp_le_exp.mpr (by nlinarith [hC₂_pos])) (Real.exp_nonneg _) hC₁_pos.le
        calc P.real (E₀ ∩ _)
            ≤ 1 * P.real E₀ := by
              rw [one_mul]; exact measureReal_mono Set.inter_subset_left (measure_ne_top P _)
          _ ≤ C₁ * Real.exp (-C₂ * (W : ℝ) ^ γ) * P.real E₀ :=
              mul_le_mul_of_nonneg_right hone_le measureReal_nonneg

/-- **General adapted window age-decrease engine (`w = a * ⌈6 / ε⌉₊ ^ (τ - 1)` form):**
specialization of `evalAge_window_decrease_of_block_tail_arbitrary_window` to geometric window
scales `w = a * (Nat.ceil (6 / ε)) ^ (τ - 1)` (`1 ≤ τ`), yielding tail decay
`C₁ * exp (-C₂ * a ^ γ) * P.real E₀`. -/
theorem evalAge_window_decrease_of_block_tail {n m : ℕ} {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    (init : Fin n → ℤ) (route : ℕ → Ω → Fin n → Fin m)
    (coin : ℕ → Ω → Fin m → Bool) (gap : ℕ → Ω → Fin n → ℕ) (lam : Fin n → ℝ)
    (hlam : ∀ i, 0 < lam i) {U : Finset (Fin n)} (hU_compl : (Finset.univ \ U).Nonempty)
    {f_val γ : ℝ} (hf_nonneg : 0 ≤ f_val) (hγ : γ ∈ Set.Ioc (0 : ℝ) 1)
    (hts_meas : ∀ t i, Measurable[ℱ t] (fun ω ↦ evalTimestamp init route coin gap t ω i))
    (hclr_meas : ∀ t i, Measurable[ℱ (t + 1)]
      (fun ω ↦ stepCleared t (evalTimestamp init route coin gap t ω) (route t ω) (coin t ω) i))
    (hgap_meas : ∀ t i, Measurable[ℱ (t + 1)] (fun ω ↦ gap t ω i))
    (h_gap_tail : ∀ δ_rel > 0, ∃ C_g > 0, ∃ c_g > 0,
      ∀ (t₁ L₁ : ℕ) (i : Fin n) (E₁ : Set Ω), MeasurableSet[ℱ t₁] E₁ →
        P.real (E₁ ∩ {ω | ∑ k ∈ Finset.range L₁,
          stepCleared (t₁ + k) (evalTimestamp init route coin gap (t₁ + k) ω)
            (route (t₁ + k) ω) (coin (t₁ + k) ω) i *
            ((gap (t₁ + k) ω i : ℝ) - (lam i)⁻¹) < -(δ_rel * (L₁ : ℝ))}) ≤
          C_g * Real.exp (-c_g * (L₁ : ℝ) ^ γ) * P.real E₁)
    (h_clr_tail : ∀ δ_rel ∈ Set.Ioo (0 : ℝ) 1, ∃ C_c > 0, ∃ c_c > 0,
      ∀ (t₁ L₁ : ℕ) (K : Finset (Fin n)), K.Nonempty → K ⊆ Finset.univ \ U →
        ∀ (E₁ : Set Ω), MeasurableSet[ℱ t₁] E₁ →
          P.real (E₁ ∩ {ω |
            (∀ k < L₁, ∀ i ∈ K,
              evalTimestamp init route coin gap (t₁ + k) ω i ≤ ((t₁ + k : ℕ) : ℤ) ∧
              ∀ q ∉ U ∪ K,
                evalTimestamp init route coin gap (t₁ + k) ω q ≤ ((t₁ + k : ℕ) : ℤ) →
                evalTimestamp init route coin gap (t₁ + k) ω i <
                  evalTimestamp init route coin gap (t₁ + k) ω q) ∧
            ∑ k ∈ Finset.range L₁, ∑ i ∈ K,
              stepCleared (t₁ + k) (evalTimestamp init route coin gap (t₁ + k) ω)
                (route (t₁ + k) ω) (coin (t₁ + k) ω) i <
              (1 - δ_rel) * (L₁ : ℝ) * f_val * arrivalSum lam K}) ≤
            C_c * Real.exp (-c_c * (L₁ : ℝ) ^ γ) * P.real E₁)
    {τ : ℕ} (_hτ : 1 ≤ τ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (t₀ a : ℕ),
      let w := a * (Nat.ceil (6 / ε)) ^ (τ - 1)
      ∀ (E₀ : Set Ω), MeasurableSet[ℱ t₀] E₀ →
        (∀ ω ∈ E₀,
          (w : ℝ) * f_val ≤
            (Finset.univ \ U).sup' hU_compl (fun q ↦ evalAge init route coin gap t₀ ω q) ∧
          ((Finset.univ \ U).filter (fun q ↦
            (Finset.univ \ U).sup' hU_compl (fun q' ↦ evalAge init route coin gap t₀ ω q') -
              (w : ℝ) * f_val ≤ evalAge init route coin gap t₀ ω q)).card ≤ τ) →
        P.real (E₀ ∩ {ω | (1 - (1 - ε) * f_val) * (w : ℝ) <
          (Finset.univ \ U).sup' hU_compl (fun q ↦ evalAge init route coin gap (t₀ + w) ω q) -
            (Finset.univ \ U).sup' hU_compl (fun q ↦ evalAge init route coin gap t₀ ω q)}) ≤
          C₁ * Real.exp (-C₂ * (a : ℝ) ^ γ) * P.real E₀ := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hgen⟩ :=
    evalAge_window_decrease_of_block_tail_arbitrary_window P ℱ init route coin gap lam hlam
      hU_compl hf_nonneg hγ hts_meas hclr_meas hgap_meas h_gap_tail h_clr_tail τ hε
  let M_step : ℕ := (Nat.ceil (6 / ε)) ^ (τ - 1)
  have hM_pos : 0 < M_step := pow_pos (Nat.ceil_pos.mpr (by positivity)) (τ - 1)
  refine ⟨C₁, hC₁, C₂ * (M_step : ℝ) ^ γ,
    mul_pos hC₂ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hM_pos) γ), fun t₀ a E₀ hE₀ hcond ↦ ?_⟩
  refine (hgen t₀ (a * M_step) E₀ hE₀ hcond).trans_eq ?_
  rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg M_step)]; ring_nf

end Papers.arxiv_2011_10205
