module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oxana A. Manita, Mark A. Peletier, Jacobus
   W. Portegies, Jaron Sanders, Albert Senen-Cerda, "Universal Approximation in Dropout Neural
   Networks", arXiv:2012.10351 (v1), https://arxiv.org/abs/2012.10351. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10351.DropoutClasses
public import PaperLib.Analysis.Approximation.LeshnoNetwork.UniversalApprox

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Moments.Variance

/-!
# Random-Approximation Universal Approximation for Dropout Neural Networks

Formalization of Section 1.3 (`thm:approximation_in_probability-intro`, `cor:main-intro`),
Section 3.1 (`thm:approximation_in_probability`), Section 3.2 (Examples), Section 3.3 (`cor:main`
and Leshno $L^r(\mu)$ corollaries), Section 3.5 (`ex:MC-bad-regular`), and Appendices A.1–A.2
(`lemma:function_in_span_dropout_expectations`, proofs of `thm:approximation_in_probability` and
`cor:main`) of `UADNNs.tex`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2012_10351

/-! ### Finite-Support Expectation Operator and Span Lemma -/

section SpanLemma

private lemma seminorm_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Seminorm ℝ E) (x : E) : 0 ≤ s x := by
  have h : 0 ≤ s x + s (-x) := by
    calc (0 : ℝ) = s 0 := (map_zero s).symm
      _ = s (x + -x) := by rw [add_neg_cancel]
      _ ≤ s x + s (-x) := map_add_le_add s x (-x)
  rw [map_neg_eq_map s x] at h; linarith

private lemma seminorm_sum_le {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Seminorm ℝ E) (t : Finset ι) (g : ι → E) :
    s (∑ i ∈ t, g i) ≤ ∑ i ∈ t, s (g i) := by
  classical
  induction t using Finset.induction with
  | empty => simp [map_zero]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (map_add_le_add s _ _).trans (add_le_add le_rfl ih)

private lemma tendsto_sum_ennreal_zero {ι : Type*} (t : Finset ι) (g : ι → ℕ → ℝ≥0∞)
    (hg : ∀ i ∈ t, Tendsto (g i) atTop (𝓝 0)) :
    Tendsto (fun M ↦ ∑ i ∈ t, g i M) atTop (𝓝 0) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    simpa only [zero_add] using (hg i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- Expectation $\mathbb{E}[\Psi(\cdot, w \odot f)]$ in `F` for a `{0, 1}^n`-valued random
vector `f`, expressed as a finite sum over `Finset (Fin n)` without `CompleteSpace F`. -/
noncomputable def expectedBinaryEval {d n : ℕ} {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (Ψ : EuclideanSpace ℝ (Fin d) → (Fin n → ℝ) → ℝ)
    (hmem : ∀ w : Fin n → ℝ, (fun x ↦ Ψ x w) ∈ F)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → Fin n → ℝ) (w : Fin n → ℝ) : F :=
  ∑ S : Finset (Fin n),
    P.real {ω | f ω = indicatorVec S} •
      (⟨fun x ↦ Ψ x (vecHadamard w (indicatorVec S)), hmem _⟩ : F)

theorem expectedBinaryEval_def {d n : ℕ} {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (Ψ : EuclideanSpace ℝ (Fin d) → (Fin n → ℝ) → ℝ)
    (hmem : ∀ w : Fin n → ℝ, (fun x ↦ Ψ x w) ∈ F)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → Fin n → ℝ) (w : Fin n → ℝ) :
    expectedBinaryEval Ψ hmem P f w =
      ∑ S : Finset (Fin n),
        P.real {ω | f ω = indicatorVec S} •
          (⟨fun x ↦ Ψ x (vecHadamard w (indicatorVec S)), hmem _⟩ : F) := rfl

@[simp]
theorem expectedBinaryEval_apply {d n : ℕ} {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (Ψ : EuclideanSpace ℝ (Fin d) → (Fin n → ℝ) → ℝ)
    (hmem : ∀ w : Fin n → ℝ, (fun x ↦ Ψ x w) ∈ F)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → Fin n → ℝ) (w : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (expectedBinaryEval Ψ hmem P f w : EuclideanSpace ℝ (Fin d) → ℝ) x =
      ∑ S : Finset (Fin n),
        P.real {ω | f ω = indicatorVec S} * Ψ x (vecHadamard w (indicatorVec S)) := by
  rw [expectedBinaryEval_def]
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private lemma integrable_eval_vecHadamard {d n : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin d) → (Fin n → ℝ) → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {f : Ω → Fin n → ℝ} (hf_meas : Measurable f) (hf_val : ∀ ω, IsBinaryVec (f ω))
    (w : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ Ψ x (vecHadamard w (f ω))) P ∧
      ∫ ω, Ψ x (vecHadamard w (f ω)) ∂P =
        ∑ S : Finset (Fin n),
          P.real {ω | f ω = indicatorVec S} * Ψ x (vecHadamard w (indicatorVec S)) := by
  classical
  have hA_meas : ∀ S : Finset (Fin n), MeasurableSet {ω | f ω = indicatorVec S} := fun S ↦
    hf_meas (measurableSet_singleton (indicatorVec S))
  have hfun : (fun ω ↦ Ψ x (vecHadamard w (f ω))) =
      fun ω ↦ ∑ S : Finset (Fin n),
        ({ω | f ω = indicatorVec S} : Set Ω).indicator
          (fun _ ↦ Ψ x (vecHadamard w (indicatorVec S))) ω := by
    ext ω
    have heq : f ω = indicatorVec (binarySupport (f ω)) :=
      (indicatorVec_binarySupport (hf_val ω)).symm
    rw [Finset.sum_eq_single (binarySupport (f ω))]
    · rw [Set.indicator_of_mem heq, ← heq]
    · intro S _ hne; rw [Set.indicator_of_notMem]
      exact fun hmemS ↦ hne (indicatorVec_injective n (hmemS.symm.trans heq))
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hint_piece : ∀ S : Finset (Fin n),
      Integrable (({ω | f ω = indicatorVec S} : Set Ω).indicator
        (fun _ ↦ Ψ x (vecHadamard w (indicatorVec S)))) P := fun S ↦
    (integrable_indicator_iff (hA_meas S)).mpr integrableOn_const
  rw [hfun]
  refine ⟨integrable_finsetSum Finset.univ fun S _ ↦ hint_piece S, ?_⟩
  rw [integral_finsetSum Finset.univ fun S _ ↦ hint_piece S]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [integral_indicator_const _ (hA_meas S), smul_eq_mul]

/-- Pointwise Bochner-integral formula for `expectedBinaryEval`. -/
theorem expectedBinaryEval_apply_eq_integral {d n : ℕ}
    {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (Ψ : EuclideanSpace ℝ (Fin d) → (Fin n → ℝ) → ℝ)
    (hmem : ∀ w : Fin n → ℝ, (fun x ↦ Ψ x w) ∈ F)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {f : Ω → Fin n → ℝ} (hf_meas : Measurable f) (hf_val : ∀ ω, IsBinaryVec (f ω))
    (w : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (expectedBinaryEval Ψ hmem P f w : EuclideanSpace ℝ (Fin d) → ℝ) x =
      ∫ ω, Ψ x (vecHadamard w (f ω)) ∂P := by
  rw [expectedBinaryEval_apply, (integrable_eval_vecHadamard Ψ P hf_meas hf_val w x).2]

/-- Inductive linear-combination coefficients `a_U` resolving `Ψ(·, w ⊙ 1_V)` in terms of
expectations `E[Ψ(·, (w ⊙ 1_U) ⊙ f^U)]`, depending only on the laws of `(f^U)`. -/
noncomputable def subsetExpansionCoeffs {n : ℕ} {Ω : Finset (Fin n) → Type*}
    [∀ U, MeasurableSpace (Ω U)] (P : ∀ U, Measure (Ω U))
    (f : ∀ U, Ω U → Fin n → ℝ) (V U : Finset (Fin n)) : ℝ :=
  let denom : ℝ :=
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ V ⊆ S),
      (P V).real {ω | f V ω = indicatorVec S}
  denom⁻¹ * ((if U = V then 1 else 0) -
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ ¬ V ⊆ S),
      (P V).real {ω | f V ω = indicatorVec S} *
        if _ : (V ∩ S).card < V.card then subsetExpansionCoeffs P f (V ∩ S) U else 0)
termination_by V.card

/-- Explicit constants `a_U` (`UADNNs.tex:477, 1222–1239`), independent of `Ψ` and `w`. -/
noncomputable def dropoutLinearCombCoeffs {n : ℕ} {Ω : Finset (Fin n) → Type*}
    [∀ U, MeasurableSpace (Ω U)] (P : ∀ U, Measure (Ω U))
    (f : ∀ U, Ω U → Fin n → ℝ) (U : Finset (Fin n)) : ℝ :=
  subsetExpansionCoeffs P f Finset.univ U

private lemma subsetExpansionCoeffs_denom_pos {n : ℕ} {Ω : Finset (Fin n) → Type*}
    [∀ U, MeasurableSpace (Ω U)] (P : ∀ U, Measure (Ω U)) [∀ U, IsProbabilityMeasure (P U)]
    (f : ∀ U, Ω U → Fin n → ℝ) (hf_pos : ∀ U, 0 < (P U) {ω | f U ω = 1})
    (V : Finset (Fin n)) :
    0 < ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ V ⊆ S),
      (P V).real {ω | f V ω = indicatorVec S} := by
  have hmem : Finset.univ ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ V ⊆ S) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_univ V⟩
  have hterm : 0 < (P V).real {ω | f V ω = indicatorVec (Finset.univ : Finset (Fin n))} := by
    rw [indicatorVec_univ, measureReal_def]
    exact ENNReal.toReal_pos (hf_pos V).ne' (measure_ne_top _ _)
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (f := fun S : Finset (Fin n) ↦ (P V).real {ω | f V ω = indicatorVec S})
      (fun _ _ ↦ measureReal_nonneg) hmem)

/-- Exact finite-sum decomposition (`UADNNs.tex:1222–1239`) for every `V : Finset (Fin n)`. -/
theorem sum_subsetExpansionCoeffs_smul_expectedBinaryEval {d n : ℕ}
    {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (Ψ : EuclideanSpace ℝ (Fin d) → (Fin n → ℝ) → ℝ)
    (hmem : ∀ w : Fin n → ℝ, (fun x ↦ Ψ x w) ∈ F)
    {Ω : Finset (Fin n) → Type*} [∀ U, MeasurableSpace (Ω U)]
    (P : ∀ U, Measure (Ω U)) [∀ U, IsProbabilityMeasure (P U)]
    (f : ∀ U, Ω U → Fin n → ℝ) (hf_pos : ∀ U, 0 < (P U) {ω | f U ω = 1})
    (w : Fin n → ℝ) (V : Finset (Fin n)) :
    ∑ U : Finset (Fin n),
      subsetExpansionCoeffs P f V U •
        expectedBinaryEval Ψ hmem (P U) (f U) (vecHadamard w (indicatorVec U)) =
      ⟨fun x ↦ Ψ x (vecHadamard w (indicatorVec V)), hmem _⟩ := by
  induction V using Finset.strongInduction with
  | H V ih =>
    let E : Finset (Fin n) → F := fun U ↦
      expectedBinaryEval Ψ hmem (P U) (f U) (vecHadamard w (indicatorVec U))
    let g : Finset (Fin n) → F := fun S ↦
      ⟨fun x ↦ Ψ x (vecHadamard w (indicatorVec S)), hmem _⟩
    let denom : ℝ :=
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ V ⊆ S),
        (P V).real {ω | f V ω = indicatorVec S}
    have hdenom_pos : 0 < denom := subsetExpansionCoeffs_denom_pos P f hf_pos V
    have hcoeff (U : Finset (Fin n)) :
        subsetExpansionCoeffs P f V U = denom⁻¹ * ((if U = V then 1 else 0) -
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ ¬ V ⊆ S),
            (P V).real {ω | f V ω = indicatorVec S} *
              if _ : (V ∩ S).card < V.card then subsetExpansionCoeffs P f (V ∩ S) U else 0) :=
      by rw [subsetExpansionCoeffs]
    have hEV : E V = denom • g V +
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ ¬ V ⊆ S),
          (P V).real {ω | f V ω = indicatorVec S} • g (V ∩ S) := by
      change expectedBinaryEval Ψ hmem (P V) (f V) (vecHadamard w (indicatorVec V)) = _
      rw [expectedBinaryEval_def,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S ↦ V ⊆ S)]
      congr 1
      · rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hVS : V ∩ S = V := Finset.inter_eq_left.mpr (Finset.mem_filter.mp hS).2
        simp [g, vecHadamard_assoc, hVS]
      · refine Finset.sum_congr rfl fun S _ ↦ ?_; simp [g, vecHadamard_assoc]
    have hswap :
        ∑ U : Finset (Fin n),
          (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ ¬ V ⊆ S),
            (P V).real {ω | f V ω = indicatorVec S} *
              if _ : (V ∩ S).card < V.card then subsetExpansionCoeffs P f (V ∩ S) U else 0) •
            E U =
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ ¬ V ⊆ S),
            (P V).real {ω | f V ω = indicatorVec S} • g (V ∩ S) := by
      simp_rw [Finset.sum_smul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hnsub : ¬ V ⊆ S := (Finset.mem_filter.mp hS).2
      have hssub : V ∩ S ⊂ V := Finset.inter_subset_left.ssubset_of_ne fun heq ↦
        hnsub (heq ▸ Finset.inter_subset_right)
      have hcard : (V ∩ S).card < V.card := Finset.card_lt_card hssub
      simp_rw [dite_eq_left_iff.mpr (fun h ↦ absurd hcard h), mul_smul, ← Finset.smul_sum]
      exact congrArg ((P V).real {ω | f V ω = indicatorVec S} • ·) (ih (V ∩ S) hssub)
    have hEV_ite : (∑ U : Finset (Fin n), (if U = V then (1 : ℝ) else 0) • E U) = E V := by simp
    calc ∑ U : Finset (Fin n), subsetExpansionCoeffs P f V U • E U
        = ∑ U : Finset (Fin n), denom⁻¹ • (((if U = V then (1 : ℝ) else 0) -
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ ¬ V ⊆ S),
              (P V).real {ω | f V ω = indicatorVec S} *
                if _ : (V ∩ S).card < V.card then subsetExpansionCoeffs P f (V ∩ S) U else 0) •
            E U) := Finset.sum_congr rfl fun U _ ↦ by rw [hcoeff U, mul_smul]
      _ = denom⁻¹ • (E V -
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ ¬ V ⊆ S),
              (P V).real {ω | f V ω = indicatorVec S} • g (V ∩ S)) := by
          rw [← Finset.smul_sum]; congr 1
          simp_rw [sub_smul, Finset.sum_sub_distrib, hEV_ite, hswap]
      _ = denom⁻¹ • (denom • g V) := by rw [hEV, add_sub_cancel_right]
      _ = g V := by rw [← mul_smul, inv_mul_cancel₀ hdenom_pos.ne', one_smul]

/-- Lemma `lemma:function_in_span_dropout_expectations` (`UADNNs.tex:1202–1239`): for every subset
`V : Finset (Fin n)`, `Ψ(·, w ⊙ 1_V)` lies in the linear span of the expectations
`E[Ψ(·, (w ⊙ 1_U) ⊙ f^U)]` over `U : Finset (Fin n)`, both in `F` and pointwise as Bochner
integrals. -/
theorem function_in_span_dropout_expectations {d n : ℕ}
    {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (Ψ : EuclideanSpace ℝ (Fin d) → (Fin n → ℝ) → ℝ)
    (hmem : ∀ w : Fin n → ℝ, (fun x ↦ Ψ x w) ∈ F)
    {Ω : Finset (Fin n) → Type*} [∀ U, MeasurableSpace (Ω U)]
    (P : ∀ U, Measure (Ω U)) [∀ U, IsProbabilityMeasure (P U)]
    (f : ∀ U, Ω U → Fin n → ℝ)
    (hf_meas : ∀ U, Measurable (f U)) (hf_val : ∀ U ω, IsBinaryVec (f U ω))
    (hf_pos : ∀ U, 0 < (P U) {ω | f U ω = 1}) (w : Fin n → ℝ) (V : Finset (Fin n)) :
    (⟨fun x ↦ Ψ x (vecHadamard w (indicatorVec V)), hmem _⟩ : F) ∈
        Submodule.span ℝ (Set.range fun U ↦
          expectedBinaryEval Ψ hmem (P U) (f U) (vecHadamard w (indicatorVec U))) ∧
      (fun x ↦ Ψ x (vecHadamard w (indicatorVec V))) ∈
        Submodule.span ℝ (Set.range fun U (x : EuclideanSpace ℝ (Fin d)) ↦
          ∫ ω, Ψ x (vecHadamard (vecHadamard w (indicatorVec U)) (f U ω)) ∂P U) := by
  have hid := (sum_subsetExpansionCoeffs_smul_expectedBinaryEval Ψ hmem P f hf_pos w V).symm
  have hF : (⟨fun x ↦ Ψ x (vecHadamard w (indicatorVec V)), hmem _⟩ : F) ∈
      Submodule.span ℝ (Set.range fun U ↦
        expectedBinaryEval Ψ hmem (P U) (f U) (vecHadamard w (indicatorVec U))) := by
    rw [hid]
    exact Submodule.sum_mem _ fun U _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨U, rfl⟩)
  refine ⟨hF, ?_⟩
  have hpt_eq : (fun x ↦ Ψ x (vecHadamard w (indicatorVec V))) =
      ∑ U : Finset (Fin n), subsetExpansionCoeffs P f V U •
        (fun x ↦ ∫ ω, Ψ x (vecHadamard (vecHadamard w (indicatorVec U)) (f U ω)) ∂P U) := by
    have hval : (fun x ↦ Ψ x (vecHadamard w (indicatorVec V))) =
        ((∑ U : Finset (Fin n), subsetExpansionCoeffs P f V U •
          expectedBinaryEval Ψ hmem (P U) (f U) (vecHadamard w (indicatorVec U)) : F) :
          EuclideanSpace ℝ (Fin d) → ℝ) := congrArg Subtype.val hid
    rw [hval]; ext x
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun U _ ↦ by
      rw [expectedBinaryEval_apply_eq_integral Ψ hmem (P U) (hf_meas U) (hf_val U) _ x]
  rw [hpt_eq]
  exact Submodule.sum_mem _ fun U _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨U, rfl⟩)

end SpanLemma

/-! ### Central Random-Approximation Theorem (`thm:approximation_in_probability`) -/

section ApproxInProbability

private lemma evalRandom_eq_toFunF {d : ℕ} {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (net : DropoutNet d F) (w : Fin net.n → ℝ) (ω : net.Ω) :
    net.evalRandom w ω = net.toFunF (vecHadamard w (net.f ω)) := by
  ext x; simp [DropoutNet.evalRandom_apply]

/-- Product probability measure for `M` independent copies of `(f^U)_{U ∈ 2^n}`. -/
noncomputable def dropoutAvgMeasure {n : ℕ} {Ω : Finset (Fin n) → Type*}
    [∀ U, MeasurableSpace (Ω U)] (P : ∀ U, Measure (Ω U)) (M : ℕ) :
    Measure (Fin M → ∀ U : Finset (Fin n), Ω U) :=
  Measure.pi fun _ : Fin M ↦ Measure.pi fun U : Finset (Fin n) ↦ P U

instance instIsProbabilityMeasure_dropoutAvgMeasure {n : ℕ} {Ω : Finset (Fin n) → Type*}
    [∀ U, MeasurableSpace (Ω U)] (P : ∀ U, Measure (Ω U)) [∀ U, IsProbabilityMeasure (P U)]
    (M : ℕ) : IsProbabilityMeasure (dropoutAvgMeasure P M) := by
  dsimp only [dropoutAvgMeasure]; infer_instance

/-- Empirical average `M⁻¹ ∑_{i=1}^M ∑_U a_U Ψ(·, (w ⊙ 1_U) ⊙ f^{i,U})` in `F`. -/
noncomputable def dropoutAvgEval {d n : ℕ} {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (Ψ : EuclideanSpace ℝ (Fin d) → (Fin n → ℝ) → ℝ)
    (hmem : ∀ w : Fin n → ℝ, (fun x ↦ Ψ x w) ∈ F)
    {Ω : Finset (Fin n) → Type*} (f : ∀ U, Ω U → Fin n → ℝ)
    (a : Finset (Fin n) → ℝ) (w : Fin n → ℝ) (M : ℕ)
    (ω : Fin M → ∀ U : Finset (Fin n), Ω U) : F :=
  ((M : ℝ)⁻¹) • ∑ i : Fin M, ∑ U : Finset (Fin n),
    a U • (⟨fun x ↦ Ψ x (vecHadamard (vecHadamard w (indicatorVec U)) (f U (ω i U))),
      hmem _⟩ : F)

theorem dropoutAvgEval_def {d n : ℕ} {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (Ψ : EuclideanSpace ℝ (Fin d) → (Fin n → ℝ) → ℝ)
    (hmem : ∀ w : Fin n → ℝ, (fun x ↦ Ψ x w) ∈ F)
    {Ω : Finset (Fin n) → Type*} (f : ∀ U, Ω U → Fin n → ℝ)
    (a : Finset (Fin n) → ℝ) (w : Fin n → ℝ) (M : ℕ)
    (ω : Fin M → ∀ U : Finset (Fin n), Ω U) :
    dropoutAvgEval Ψ hmem f a w M ω =
      ((M : ℝ)⁻¹) • ∑ i : Fin M, ∑ U : Finset (Fin n),
        a U • (⟨fun x ↦ Ψ x (vecHadamard (vecHadamard w (indicatorVec U)) (f U (ω i U))),
          hmem _⟩ : F) := rfl

/-- Measurability of `ω ↦ s (net.evalRandom w ω - ζ)` for any `DropoutNet` and `Seminorm` `s`. -/
theorem measurable_dropoutNet_seminorm_sub {d : ℕ}
    {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)} (s : Seminorm ℝ F)
    (net : DropoutNet d F) (w : Fin net.n → ℝ) (ζ : F) :
    Measurable fun ω ↦ s (net.evalRandom w ω - ζ) := by
  classical
  have hfun : (fun ω ↦ s (net.evalRandom w ω - ζ)) =
      fun ω ↦ ∑ S : Finset (Fin net.n),
        if net.f ω = indicatorVec S then
          s (net.toFunF (vecHadamard w (indicatorVec S)) - ζ) else 0 := by
    ext ω
    have heq : net.f ω = indicatorVec (binarySupport (net.f ω)) :=
      (indicatorVec_binarySupport (net.hf_val ω)).symm
    rw [Finset.sum_eq_single (binarySupport (net.f ω))]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h), evalRandom_eq_toFunF, ← heq]
    · intro S _ hne; rw [ite_eq_right_iff]
      exact fun hS ↦ absurd (indicatorVec_injective net.n (hS.symm.trans heq)) hne
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hfun]
  refine Finset.measurable_sum _ fun S _ ↦ Measurable.ite ?_ measurable_const measurable_const
  exact net.hf_meas (measurableSet_singleton (indicatorVec S))

/-- Pointwise measurability of `ω ↦ (net.evalRandom w ω).1 x` for any `DropoutNet`. -/
theorem measurable_dropoutNet_eval {d : ℕ}
    {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (net : DropoutNet d F) (w : Fin net.n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable fun ω ↦ (net.evalRandom w ω : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  classical
  have hfun : (fun ω ↦ (net.evalRandom w ω : EuclideanSpace ℝ (Fin d) → ℝ) x) =
      fun ω ↦ ∑ S : Finset (Fin net.n),
        if net.f ω = indicatorVec S then net.Ψ x (vecHadamard w (indicatorVec S)) else 0 := by
    ext ω
    have heq : net.f ω = indicatorVec (binarySupport (net.f ω)) :=
      (indicatorVec_binarySupport (net.hf_val ω)).symm
    rw [Finset.sum_eq_single (binarySupport (net.f ω))]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h), DropoutNet.evalRandom_apply, ← heq]
    · intro S _ hne; rw [ite_eq_right_iff]
      exact fun hS ↦ absurd (indicatorVec_injective net.n (hS.symm.trans heq)) hne
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hfun]
  refine Finset.measurable_sum _ fun S _ ↦ Measurable.ite ?_ measurable_const measurable_const
  exact net.hf_meas (measurableSet_singleton (indicatorVec S))

private lemma measurable_dropoutAvg_seminorm_sub {d n : ℕ}
    {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)} (s : Seminorm ℝ F)
    (Ψ : EuclideanSpace ℝ (Fin d) → (Fin n → ℝ) → ℝ)
    (hmem : ∀ w : Fin n → ℝ, (fun x ↦ Ψ x w) ∈ F)
    {Ω : Finset (Fin n) → Type*} [∀ U, MeasurableSpace (Ω U)]
    (f : ∀ U, Ω U → Fin n → ℝ) (hf_meas : ∀ U, Measurable (f U))
    (hf_val : ∀ U ω, IsBinaryVec (f U ω)) (a : Finset (Fin n) → ℝ) (w : Fin n → ℝ)
    (M : ℕ) (target : F) :
    Measurable fun ω : Fin M → ∀ U : Finset (Fin n), Ω U ↦
      s (dropoutAvgEval Ψ hmem f a w M ω - target) := by
  classical
  let evalAt : (Fin M → Finset (Fin n) → Finset (Fin n)) → F := fun g ↦
    ((M : ℝ)⁻¹) • ∑ i : Fin M, ∑ U : Finset (Fin n),
      a U • (⟨fun x ↦ Ψ x (vecHadamard (vecHadamard w (indicatorVec U)) (indicatorVec (g i U))),
        hmem _⟩ : F)
  have hfun : (fun ω : Fin M → ∀ U : Finset (Fin n), Ω U ↦
        s (dropoutAvgEval Ψ hmem f a w M ω - target)) =
      fun ω ↦ ∑ g : Fin M → Finset (Fin n) → Finset (Fin n),
        if ∀ i U, f U (ω i U) = indicatorVec (g i U) then s (evalAt g - target) else 0 := by
    ext ω
    let g₀ : Fin M → Finset (Fin n) → Finset (Fin n) := fun i U ↦ binarySupport (f U (ω i U))
    have heq : ∀ i U, f U (ω i U) = indicatorVec (g₀ i U) := fun i U ↦
      (indicatorVec_binarySupport (hf_val U (ω i U))).symm
    rw [Finset.sum_eq_single g₀]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]
      congr 2; rw [dropoutAvgEval_def]; dsimp only [evalAt]; simp_rw [← heq]
    · intro g _ hne; rw [ite_eq_right_iff]; intro hg
      apply absurd _ hne; funext i U
      exact indicatorVec_injective n ((hg i U).symm.trans (heq i U))
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hfun]
  refine Finset.measurable_sum _ fun g _ ↦ Measurable.ite ?_ measurable_const measurable_const
  have hset_eq : {ω : Fin M → ∀ U : Finset (Fin n), Ω U |
        ∀ i U, f U (ω i U) = indicatorVec (g i U)} =
      ⋂ i : Fin M, ⋂ U : Finset (Fin n), {ω | f U (ω i U) = indicatorVec (g i U)} := by
    ext ω; simp
  rw [hset_eq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun U ↦ ?_
  have hcoord : Measurable fun ω : Fin M → ∀ U' : Finset (Fin n), Ω U' ↦ f U (ω i U) :=
    (hf_meas U).comp ((measurable_pi_apply U).comp (measurable_pi_apply i))
  exact hcoord (measurableSet_singleton (indicatorVec (g i U)))

private lemma dropoutAvgEval_sub_expected {d n : ℕ}
    {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (Ψ : EuclideanSpace ℝ (Fin d) → (Fin n → ℝ) → ℝ)
    (hmem : ∀ w : Fin n → ℝ, (fun x ↦ Ψ x w) ∈ F)
    {Ω : Finset (Fin n) → Type*} [∀ U, MeasurableSpace (Ω U)]
    (P : ∀ U, Measure (Ω U)) (f : ∀ U, Ω U → Fin n → ℝ)
    (hf_val : ∀ U ω, IsBinaryVec (f U ω))
    (a : Finset (Fin n) → ℝ) (w : Fin n → ℝ) (M : ℕ)
    (ω : Fin M → ∀ U : Finset (Fin n), Ω U) :
    let v : Finset (Fin n) × Finset (Fin n) → F := fun p ↦
      a p.1 • (⟨fun x ↦ Ψ x (vecHadamard (vecHadamard w (indicatorVec p.1)) (indicatorVec p.2)),
        hmem _⟩ : F)
    let χ : Finset (Fin n) × Finset (Fin n) → (∀ U, Ω U) → ℝ := fun p y ↦
      ({u | f p.1 u = indicatorVec p.2} : Set (Ω p.1)).indicator (fun _ ↦ 1) (y p.1)
    let c : Finset (Fin n) × Finset (Fin n) → ℝ := fun p ↦
      (P p.1).real {u | f p.1 u = indicatorVec p.2}
    dropoutAvgEval Ψ hmem f a w M ω -
        ∑ U : Finset (Fin n),
          a U • expectedBinaryEval Ψ hmem (P U) (f U) (vecHadamard w (indicatorVec U)) =
      ∑ p : Finset (Fin n) × Finset (Fin n),
        (((M : ℝ)⁻¹ * ∑ i : Fin M, χ p (ω i)) - c p) • v p := by
  classical
  intro v χ c
  have h1 : dropoutAvgEval Ψ hmem f a w M ω =
      ∑ p : Finset (Fin n) × Finset (Fin n), ((M : ℝ)⁻¹ * ∑ i : Fin M, χ p (ω i)) • v p := by
    rw [dropoutAvgEval_def, Fintype.sum_prod_type]
    have hinner (i : Fin M) (U : Finset (Fin n)) :
        a U • (⟨fun x ↦ Ψ x (vecHadamard (vecHadamard w (indicatorVec U)) (f U (ω i U))),
          hmem _⟩ : F) =
        ∑ S : Finset (Fin n), χ (U, S) (ω i) • v (U, S) := by
      have heq : f U (ω i U) = indicatorVec (binarySupport (f U (ω i U))) :=
        (indicatorVec_binarySupport (hf_val U (ω i U))).symm
      rw [Finset.sum_eq_single (binarySupport (f U (ω i U)))]
      · have hmem' : ω i U ∈ {u | f U u = indicatorVec (binarySupport (f U (ω i U)))} := heq
        simp only [χ, Set.indicator_of_mem hmem', one_smul]
        congr 1; simp_rw [← heq]
      · intro S _ hne
        have hnot : ¬ f U (ω i U) = indicatorVec S := fun h ↦
          hne (indicatorVec_injective n (h.symm.trans heq))
        simp [χ, hnot]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hinner, Finset.smul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← Finset.smul_sum, ← Finset.sum_smul, ← smul_assoc, smul_eq_mul]
  have h2 : ∑ U : Finset (Fin n),
      a U • expectedBinaryEval Ψ hmem (P U) (f U) (vecHadamard w (indicatorVec U)) =
      ∑ p : Finset (Fin n) × Finset (Fin n), c p • v p := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [expectedBinaryEval_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun S _ ↦ smul_comm _ _ _
  rw [h1, h2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ (sub_smul _ _ _).symm

private lemma bound_dropoutAvgEval_sub {d n : ℕ}
    {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)} (s : Seminorm ℝ F)
    (Ψ : EuclideanSpace ℝ (Fin d) → (Fin n → ℝ) → ℝ)
    (hmem : ∀ w : Fin n → ℝ, (fun x ↦ Ψ x w) ∈ F)
    {Ω : Finset (Fin n) → Type*} [∀ U, MeasurableSpace (Ω U)]
    (P : ∀ U, Measure (Ω U)) [∀ U, IsProbabilityMeasure (P U)]
    (f : ∀ U, Ω U → Fin n → ℝ) (hf_meas : ∀ U, Measurable (f U))
    (hf_val : ∀ U ω, IsBinaryVec (f U ω))
    (a : Finset (Fin n) → ℝ) (w : Fin n → ℝ)
    (htarget : ∑ U : Finset (Fin n),
      a U • expectedBinaryEval Ψ hmem (P U) (f U) (vecHadamard w (indicatorVec U)) =
      ⟨fun x ↦ Ψ x w, hmem w⟩) :
    ∃ C : ℝ, ∀ M ω,
      s (dropoutAvgEval Ψ hmem f a w M ω - ⟨fun x ↦ Ψ x w, hmem w⟩) ≤ C := by
  let v : Finset (Fin n) × Finset (Fin n) → F := fun p ↦
    a p.1 • (⟨fun x ↦ Ψ x (vecHadamard (vecHadamard w (indicatorVec p.1)) (indicatorVec p.2)),
      hmem _⟩ : F)
  refine ⟨∑ p : Finset (Fin n) × Finset (Fin n), 2 * s (v p), fun M ω ↦ ?_⟩
  rw [← htarget, dropoutAvgEval_sub_expected Ψ hmem P f hf_val a w M ω]
  refine (seminorm_sum_le s _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  rw [map_smul_eq_mul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (seminorm_nonneg s _)
  let χ : (∀ U, Ω U) → ℝ := fun y ↦
    ({u | f p.1 u = indicatorVec p.2} : Set (Ω p.1)).indicator (fun _ ↦ 1) (y p.1)
  have hχ_bd : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1 := fun y ↦ by
    classical
    by_cases hy : y p.1 ∈ {u | f p.1 u = indicatorVec p.2} <;> simp [χ, hy]
  have havg0 : 0 ≤ (M : ℝ)⁻¹ * ∑ i : Fin M, χ (ω i) :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
      (Finset.sum_nonneg fun i _ ↦ (hχ_bd (ω i)).1)
  have havg1 : (M : ℝ)⁻¹ * ∑ i : Fin M, χ (ω i) ≤ 1 := by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp
    · calc (M : ℝ)⁻¹ * ∑ i : Fin M, χ (ω i)
          ≤ (M : ℝ)⁻¹ * ∑ _i : Fin M, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hχ_bd (ω i)).2)
              (inv_nonneg.mpr (Nat.cast_nonneg M))
        _ = 1 := by
            simp [Finset.sum_const, nsmul_eq_mul,
              inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr hM.ne')]
  have hc0 : 0 ≤ (P p.1).real {u | f p.1 u = indicatorVec p.2} := measureReal_nonneg
  have hc1 : (P p.1).real {u | f p.1 u = indicatorVec p.2} ≤ 1 := by
    have _ : MeasurableSet {u | f p.1 u = indicatorVec p.2} :=
      (hf_meas p.1) (measurableSet_singleton (indicatorVec p.2))
    exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [measureReal_def])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma tendsto_rpow_integral_varying_of_tendsto_prob_of_bound
    {Ω : ℕ → Type*} [∀ M, MeasurableSpace (Ω M)]
    {P : ∀ M, Measure (Ω M)} [∀ M, IsProbabilityMeasure (P M)]
    {Y : ∀ M, Ω M → ℝ} (hY_meas : ∀ M, Measurable (Y M))
    (hY_nonneg : ∀ M ω, 0 ≤ Y M ω) {C : ℝ} (hY_bd : ∀ M ω, Y M ω ≤ C)
    (hprob : ∀ ε : ℝ, 0 < ε → Tendsto (fun M ↦ (P M).real {ω | ε < Y M ω}) atTop (𝓝 0))
    {q : ℝ} (hq : 1 ≤ q) :
    Tendsto (fun M ↦ (∫ ω, (Y M ω) ^ q ∂P M) ^ (1 / q)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let R : ℝ := max C 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right C 1)
  have hY_bd' : ∀ M ω, Y M ω ≤ R := fun M ω ↦ (hY_bd M ω).trans (le_max_left C 1)
  have hdelta_pos : 0 < (ε / (4 * R)) ^ q := Real.rpow_pos_of_pos (by positivity) q
  obtain ⟨N, hN⟩ :=
    Metric.tendsto_atTop.mp (hprob (ε / 2) (half_pos hε)) ((ε / (4 * R)) ^ q) hdelta_pos
  refine ⟨N, fun M hM ↦ ?_⟩
  have hprob_lt : (P M).real {ω | ε / 2 < Y M ω} < (ε / (4 * R)) ^ q := by
    have h := hN M hM
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h
  have hlt := rpow_integral_lt_of_bound_of_prob_lt (hY_meas M) (hY_nonneg M) hR hε hq
    (hY_bd' M) hprob_lt
  have hnn : 0 ≤ (∫ ω, (Y M ω) ^ q ∂P M) ^ (1 / q) :=
    Real.rpow_nonneg (integral_nonneg fun ω ↦ Real.rpow_nonneg (hY_nonneg M ω) q) _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact hlt

/-- Theorem `thm:approximation_in_probability` (`UADNNs.tex:468–492, 1241–1260`) with explicit
constants `a := dropoutLinearCombCoeffs P f`. -/
theorem thm_approximation_in_probability_with_coeffs {d n : ℕ}
    {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)} (s : Seminorm ℝ F)
    (Ψ : EuclideanSpace ℝ (Fin d) → (Fin n → ℝ) → ℝ)
    (hmem : ∀ w : Fin n → ℝ, (fun x ↦ Ψ x w) ∈ F)
    {Ω : Finset (Fin n) → Type*} [∀ U, MeasurableSpace (Ω U)]
    (P : ∀ U, Measure (Ω U)) [∀ U, IsProbabilityMeasure (P U)]
    (f : ∀ U, Ω U → Fin n → ℝ) (hf_meas : ∀ U, Measurable (f U))
    (hf_val : ∀ U ω, IsBinaryVec (f U ω)) (hf_pos : ∀ U, 0 < (P U) {ω | f U ω = 1})
    (w : Fin n → ℝ) :
    let a := dropoutLinearCombCoeffs P f
    let target : F := ⟨fun x ↦ Ψ x w, hmem w⟩
    (∑ U : Finset (Fin n),
      a U • expectedBinaryEval Ψ hmem (P U) (f U) (vecHadamard w (indicatorVec U)) = target) ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      ∑ U : Finset (Fin n),
        a U * ∫ ω, Ψ x (vecHadamard (vecHadamard w (indicatorVec U)) (f U ω)) ∂P U = Ψ x w) ∧
    (∀ M : ℕ, Measurable fun ω ↦ s (dropoutAvgEval Ψ hmem f a w M ω - target)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun M : ℕ ↦ (dropoutAvgMeasure P M).real
      {ω | ε < s (dropoutAvgEval Ψ hmem f a w M ω - target)}) atTop (𝓝 0)) ∧
    (∀ q : ℝ, 1 ≤ q → Tendsto (fun M : ℕ ↦
      (∫ ω, (s (dropoutAvgEval Ψ hmem f a w M ω - target)) ^ q
        ∂dropoutAvgMeasure P M) ^ (1 / q)) atTop (𝓝 0)) := by
  intro a target
  have hspan :
      ∑ U : Finset (Fin n),
        a U • expectedBinaryEval Ψ hmem (P U) (f U) (vecHadamard w (indicatorVec U)) =
          target := by
    have h := sum_subsetExpansionCoeffs_smul_expectedBinaryEval Ψ hmem P f hf_pos w Finset.univ
    simpa [a, dropoutLinearCombCoeffs, indicatorVec_univ, vecHadamard_one_right, target] using h
  have hpt : ∀ x,
      ∑ U : Finset (Fin n),
        a U * ∫ ω, Ψ x (vecHadamard (vecHadamard w (indicatorVec U)) (f U ω)) ∂P U = Ψ x w := by
    intro x
    have hx := congrArg (fun (g : F) ↦ (g : EuclideanSpace ℝ (Fin d) → ℝ) x) hspan
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hx
    have htarget : (target : EuclideanSpace ℝ (Fin d) → ℝ) x = Ψ x w := rfl
    rw [← htarget, ← hx]
    exact Finset.sum_congr rfl fun U _ ↦ by
      rw [expectedBinaryEval_apply_eq_integral Ψ hmem (P U) (hf_meas U) (hf_val U) _ x]
  have hmeas : ∀ M, Measurable fun ω ↦ s (dropoutAvgEval Ψ hmem f a w M ω - target) := fun M ↦
    measurable_dropoutAvg_seminorm_sub s Ψ hmem f hf_meas hf_val a w M target
  let Q : Measure (∀ U : Finset (Fin n), Ω U) := Measure.pi fun U ↦ P U
  let _ : IsProbabilityMeasure Q := by dsimp only [Q]; infer_instance
  let v : Finset (Fin n) × Finset (Fin n) → F := fun p ↦
    a p.1 • (⟨fun x ↦ Ψ x (vecHadamard (vecHadamard w (indicatorVec p.1)) (indicatorVec p.2)),
      hmem _⟩ : F)
  let χ : Finset (Fin n) × Finset (Fin n) → (∀ U, Ω U) → ℝ := fun p y ↦
    ({u | f p.1 u = indicatorVec p.2} : Set (Ω p.1)).indicator (fun _ ↦ 1) (y p.1)
  let c : Finset (Fin n) × Finset (Fin n) → ℝ := fun p ↦
    (P p.1).real {u | f p.1 u = indicatorVec p.2}
  have hχ_meas : ∀ p, Measurable (χ p) := fun p ↦ by
    have hset : MeasurableSet {u | f p.1 u = indicatorVec p.2} :=
      (hf_meas p.1) (measurableSet_singleton (indicatorVec p.2))
    exact (measurable_const.indicator hset).comp (measurable_pi_apply p.1)
  have hχ_bd : ∀ p y, 0 ≤ χ p y ∧ χ p y ≤ 1 := fun p y ↦ by
    classical
    by_cases hy : y p.1 ∈ {u | f p.1 u = indicatorVec p.2} <;> simp [χ, hy]
  have hχ_int : ∀ p, Integrable (χ p) Q := fun p ↦
    Integrable.of_bound (hχ_meas p).aestronglyMeasurable 1
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hχ_bd p y).1]; exact (hχ_bd p y).2)
  have hχ_exp : ∀ p, ∫ y, χ p y ∂Q = c p := fun p ↦ by
    have hset : MeasurableSet {u | f p.1 u = indicatorVec p.2} :=
      (hf_meas p.1) (measurableSet_singleton (indicatorVec p.2))
    have hmp := MeasureTheory.measurePreserving_eval (fun U ↦ P U) p.1
    change ∫ y, ({u | f p.1 u = indicatorVec p.2} : Set (Ω p.1)).indicator
      (fun _ ↦ (1 : ℝ)) (y p.1) ∂Q = c p
    rw [← integral_map (measurable_pi_apply p.1).aemeasurable
        (measurable_const.indicator hset).aestronglyMeasurable,
      hmp.map_eq, integral_indicator_const (1 : ℝ) hset, smul_eq_mul, mul_one]
  have hdiff_le : ∀ M ω, s (dropoutAvgEval Ψ hmem f a w M ω - target) ≤
      ∑ p : Finset (Fin n) × Finset (Fin n),
        |(M : ℝ)⁻¹ * ∑ i : Fin M, χ p (ω i) - c p| * s (v p) := fun M ω ↦ by
    rw [← hspan, dropoutAvgEval_sub_expected Ψ hmem P f hf_val a w M ω]
    refine (seminorm_sum_le s _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [map_smul_eq_mul, Real.norm_eq_abs]
  have hprob : ∀ ε : ℝ, 0 < ε → Tendsto (fun M : ℕ ↦ (dropoutAvgMeasure P M).real
      {ω | ε < s (dropoutAvgEval Ψ hmem f a w M ω - target)}) atTop (𝓝 0) := by
    intro ε hε
    let L : ℝ := (∑ p : Finset (Fin n) × Finset (Fin n), s (v p)) + 1
    have hL : 0 < L := by
      have : 0 ≤ ∑ p : Finset (Fin n) × Finset (Fin n), s (v p) :=
        Finset.sum_nonneg fun p _ ↦ seminorm_nonneg s _
      linarith
    have hεL : 0 < ε / L := div_pos hε hL
    have hsum_tend : Tendsto (fun M : ℕ ↦ ∑ p : Finset (Fin n) × Finset (Fin n),
        (dropoutAvgMeasure P M)
          {ω | ε / L ≤ ‖(M : ℝ)⁻¹ • (∑ i : Fin M, χ p (ω i)) - ∫ y, χ p y ∂Q‖})
        atTop (𝓝 0) :=
      tendsto_sum_ennreal_zero Finset.univ _ fun p _ ↦
        tendsto_prob_pi_avg Q (hχ_meas p) (hχ_int p) hεL
    have hle_enn : ∀ M : ℕ,
        (dropoutAvgMeasure P M) {ω | ε < s (dropoutAvgEval Ψ hmem f a w M ω - target)} ≤
        ∑ p : Finset (Fin n) × Finset (Fin n),
          (dropoutAvgMeasure P M)
            {ω | ε / L ≤ ‖(M : ℝ)⁻¹ • (∑ i : Fin M, χ p (ω i)) - ∫ y, χ p y ∂Q‖} := by
      intro M
      refine (measure_mono fun ω hω ↦ ?_).trans (measure_biUnion_finset_le _ _)
      rw [Set.mem_iUnion₂]; by_contra hnone; push Not at hnone
      have hlt : s (dropoutAvgEval Ψ hmem f a w M ω - target) < ε := by
        calc s (dropoutAvgEval Ψ hmem f a w M ω - target)
            ≤ ∑ p, |(M : ℝ)⁻¹ * ∑ i, χ p (ω i) - c p| * s (v p) := hdiff_le M ω
          _ ≤ ∑ p, (ε / L) * s (v p) := by
              refine Finset.sum_le_sum fun p _ ↦
                mul_le_mul_of_nonneg_right ?_ (seminorm_nonneg s _)
              have hp := hnone p (Finset.mem_univ _)
              rw [Set.mem_ofPred_eq, not_le, Real.norm_eq_abs, smul_eq_mul, hχ_exp p] at hp
              exact hp.le
          _ = (ε / L) * ∑ p, s (v p) := (Finset.mul_sum _ _ _).symm
          _ < (ε / L) * L := mul_lt_mul_of_pos_left (lt_add_one _) hεL
          _ = ε := div_mul_cancel₀ ε hL.ne'
      exact hlt.not_gt hω
    have henn_tend : Tendsto (fun M : ℕ ↦ (dropoutAvgMeasure P M)
        {ω | ε < s (dropoutAvgEval Ψ hmem f a w M ω - target)}) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tend
        (fun _ ↦ bot_le) hle_enn
    simpa [measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp henn_tend
  obtain ⟨C, hbd⟩ := bound_dropoutAvgEval_sub s Ψ hmem P f hf_meas hf_val a w hspan
  refine ⟨hspan, hpt, hmeas, hprob, fun q hq ↦ ?_⟩
  exact tendsto_rpow_integral_varying_of_tendsto_prob_of_bound
    (Y := fun M ω ↦ s (dropoutAvgEval Ψ hmem f a w M ω - target))
    hmeas (fun _ _ ↦ seminorm_nonneg s _) hbd hprob hq

/-- Theorem `thm:approximation_in_probability` (`UADNNs.tex:468–492`): existence of constants
`a_U` independent of `w` yielding exact expectation matching, convergence in probability, and
`L^q` convergence (`1 ≤ q`) in any seminormed space `(F, s)`. -/
theorem thm_approximation_in_probability {d n : ℕ}
    {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)} (s : Seminorm ℝ F)
    (Ψ : EuclideanSpace ℝ (Fin d) → (Fin n → ℝ) → ℝ)
    (hmem : ∀ w : Fin n → ℝ, (fun x ↦ Ψ x w) ∈ F)
    {Ω : Finset (Fin n) → Type*} [∀ U, MeasurableSpace (Ω U)]
    (P : ∀ U, Measure (Ω U)) [∀ U, IsProbabilityMeasure (P U)]
    (f : ∀ U, Ω U → Fin n → ℝ) (hf_meas : ∀ U, Measurable (f U))
    (hf_val : ∀ U ω, IsBinaryVec (f U ω)) (hf_pos : ∀ U, 0 < (P U) {ω | f U ω = 1}) :
    ∃ a : Finset (Fin n) → ℝ, ∀ w : Fin n → ℝ,
      let target : F := ⟨fun x ↦ Ψ x w, hmem w⟩
      (∑ U : Finset (Fin n),
        a U • expectedBinaryEval Ψ hmem (P U) (f U) (vecHadamard w (indicatorVec U)) = target) ∧
      (∀ x : EuclideanSpace ℝ (Fin d),
        ∑ U : Finset (Fin n),
          a U * ∫ ω, Ψ x (vecHadamard (vecHadamard w (indicatorVec U)) (f U ω)) ∂P U = Ψ x w) ∧
      (∀ M : ℕ, Measurable fun ω ↦ s (dropoutAvgEval Ψ hmem f a w M ω - target)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun M : ℕ ↦ (dropoutAvgMeasure P M).real
        {ω | ε < s (dropoutAvgEval Ψ hmem f a w M ω - target)}) atTop (𝓝 0)) ∧
      (∀ q : ℝ, 1 ≤ q → Tendsto (fun M : ℕ ↦
        (∫ ω, (s (dropoutAvgEval Ψ hmem f a w M ω - target)) ^ q
          ∂dropoutAvgMeasure P M) ^ (1 / q)) atTop (𝓝 0)) :=
  ⟨dropoutLinearCombCoeffs P f, fun w ↦
    thm_approximation_in_probability_with_coeffs s Ψ hmem P f hf_meas hf_val hf_pos w⟩

/-- Theorem `thm:approximation_in_probability-intro` (`UADNNs.tex:209–220`): the constants `a_U`
depend only on the filter family `(f^U)`, independent of both `Ψ` and `w`. -/
theorem thm_approximation_in_probability_intro {n : ℕ}
    {Ω : Finset (Fin n) → Type*} [∀ U, MeasurableSpace (Ω U)]
    (P : ∀ U, Measure (Ω U)) [∀ U, IsProbabilityMeasure (P U)]
    (f : ∀ U, Ω U → Fin n → ℝ) (hf_meas : ∀ U, Measurable (f U))
    (hf_val : ∀ U ω, IsBinaryVec (f U ω)) (hf_pos : ∀ U, 0 < (P U) {ω | f U ω = 1}) :
    ∃ a : Finset (Fin n) → ℝ, ∀ {d : ℕ} (Ψ : EuclideanSpace ℝ (Fin d) → (Fin n → ℝ) → ℝ)
      (w : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)),
      ∑ U : Finset (Fin n),
        a U * ∫ ω, Ψ x (vecHadamard (vecHadamard w (indicatorVec U)) (f U ω)) ∂P U = Ψ x w :=
  ⟨dropoutLinearCombCoeffs P f, fun {d} Ψ w x ↦
    (thm_approximation_in_probability_with_coeffs
      (0 : Seminorm ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)))
      Ψ (fun _ ↦ Submodule.mem_top) P f hf_meas hf_val hf_pos w).2.1 x⟩

end ApproxInProbability

/-! ### Universal Approximation for `DDNN` Classes (`cor:main`) -/

section CorMain

private lemma measurePreserving_piProdCurry {α : Type*} [MeasurableSpace α]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (μ : Measure α) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun (ω : (ι₁ × ι₂) → α) (i : ι₁) (j : ι₂) ↦ ω (i, j))
      (Measure.pi fun _ : ι₁ × ι₂ ↦ μ)
      (Measure.pi fun _ : ι₁ ↦ Measure.pi fun _ : ι₂ ↦ μ) := by
  let e : ((ι₁ × ι₂) → α) ≃ᵐ (ι₁ → ι₂ → α) :=
    { toFun := fun ω i j ↦ ω (i, j), invFun := fun ω p ↦ ω p.1 p.2
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      measurable_toFun := measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
        measurable_pi_apply (i, j)
      measurable_invFun := measurable_pi_iff.mpr fun p ↦
        (measurable_pi_apply p.2).comp (measurable_pi_apply p.1) }
  have hsymm : MeasurePreserving e.symm
      (Measure.pi fun _ : ι₁ ↦ Measure.pi fun _ : ι₂ ↦ μ)
      (Measure.pi fun _ : ι₁ × ι₂ ↦ μ) := by
    refine ⟨e.symm.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    have hpre : e.symm ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i : ι₁ ↦ Set.univ.pi fun j : ι₂ ↦ s (i, j)) := by
      ext ω; exact ⟨fun h i _ j _ ↦ h (i, j) (Set.mem_univ _),
        fun h p _ ↦ h p.1 (Set.mem_univ _) p.2 (Set.mem_univ _)⟩
    change (Measure.map e.symm (Measure.pi _)) (Set.univ.pi s) = _
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun p : ι₁ × ι₂ ↦ μ (s p))).symm
  exact hsymm.symm

/-- Constructive `DropoutNet.indepFinSum` bridge for Corollary `cor:main`
(`UADNNs.tex:1265–1286`): produces explicit finite linear combination weights and parameter
vectors for `phi` approximating `ζ` in probability and `L^q` (`1 ≤ q`). -/
theorem cor_main_indepFinSum {d : ℕ} {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (s : Seminorm ℝ F) (phi : DropoutNet d F) (v : Fin phi.n → ℝ) (ζ : F)
    {q ε : ℝ} (hq : 1 ≤ q) (hε : 0 < ε) (hclose : s (phi.toFunF v - ζ) < ε) :
    ∃ (K : ℕ) (a : Fin (K + 1) → ℝ) (v_vec : (i : Fin (K + 1)) → Fin phi.n → ℝ),
      let net := DropoutNet.indepFinSum K a (fun _ ↦ phi)
      let w := DropoutNet.indepFinSumParams K a (fun _ ↦ phi) v_vec
      net.P.real {ω | ε < s (net.evalRandom w ω - ζ)} < ε ∧
      (∫ ω, (s (net.evalRandom w ω - ζ)) ^ q ∂net.P) ^ (1 / q) < ε := by
  let α₀ : ℝ := s (phi.toFunF v - ζ)
  let η : ℝ := ε - α₀
  have hη : 0 < η := sub_pos.mpr hclose
  have hα₀_nn : 0 ≤ α₀ := seminorm_nonneg s _
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  let P_f : Finset (Fin phi.n) → Measure phi.Ω := fun _ ↦ phi.P
  let f_f : (U : Finset (Fin phi.n)) → phi.Ω → Fin phi.n → ℝ := fun _ ↦ phi.f
  obtain ⟨hspan, _, hmeas, hprob, hLq⟩ := thm_approximation_in_probability_with_coeffs s phi.Ψ
    phi.mem_F P_f f_f (fun _ ↦ phi.hf_meas) (fun _ ↦ phi.hf_val) (fun _ ↦ phi.hf_pos) v
  let aU := dropoutLinearCombCoeffs P_f f_f
  let Y (M : ℕ) := dropoutAvgEval phi.Ψ phi.mem_F f_f aU v M
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hprob η hη) (min ε η) (lt_min hε hη)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hLq q hq) η hη
  let m : ℕ := max N₁ N₂
  let M : ℕ := m + 1
  have hprob_lt : (dropoutAvgMeasure P_f M).real {ω | η < s (Y M ω - phi.toFunF v)} < ε := by
    have h := hN₁ M ((le_max_left N₁ N₂).trans (Nat.le_succ m))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h
    exact h.trans_le (min_le_left _ _)
  have hLq_lt :
      (∫ ω, (s (Y M ω - phi.toFunF v)) ^ q ∂dropoutAvgMeasure P_f M) ^ (1 / q) < η := by
    have h : dist
        ((∫ ω, (s (Y M ω - phi.toFunF v)) ^ q ∂dropoutAvgMeasure P_f M) ^ (1 / q)) 0 < η :=
      hN₂ M ((le_max_right N₁ N₂).trans (Nat.le_succ m))
    have hnn : 0 ≤ (∫ ω, (s (Y M ω - phi.toFunF v)) ^ q ∂dropoutAvgMeasure P_f M) ^ (1 / q) :=
      Real.rpow_nonneg (integral_nonneg fun ω ↦ Real.rpow_nonneg (seminorm_nonneg s _) q) _
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
  have hC : 0 < Fintype.card (Fin M × Finset (Fin phi.n)) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos (Nat.succ_pos m) Fintype.card_pos
  let K : ℕ := Fintype.card (Fin M × Finset (Fin phi.n)) - 1
  have hK : K + 1 = Fintype.card (Fin M × Finset (Fin phi.n)) := Nat.sub_add_cancel hC
  let e : (Fin M × Finset (Fin phi.n)) ≃ Fin (K + 1) :=
    (Fintype.equivFin (Fin M × Finset (Fin phi.n))).trans (Fin.castOrderIso hK.symm).toEquiv
  let a : Fin (K + 1) → ℝ := fun idx ↦ (M : ℝ)⁻¹ * aU (e.symm idx).2
  let v_vec : (i : Fin (K + 1)) → Fin phi.n → ℝ :=
    fun idx ↦ vecHadamard v (indicatorVec (e.symm idx).2)
  refine ⟨K, a, v_vec, ?_⟩
  intro net w
  let proj₁ := DropoutNet.indepFinSumProj K a (fun _ ↦ phi)
  let proj₂ : (Fin (K + 1) → phi.Ω) → (Fin M × Finset (Fin phi.n) → phi.Ω) :=
    (MeasurableEquiv.piCongrLeft (fun _ ↦ phi.Ω) e).symm
  let proj₃ : (Fin M × Finset (Fin phi.n) → phi.Ω) → (Fin M → Finset (Fin phi.n) → phi.Ω) :=
    fun ω i U ↦ ω (i, U)
  let proj : net.Ω → (Fin M → ∀ _ : Finset (Fin phi.n), phi.Ω) := fun ω ↦ proj₃ (proj₂ (proj₁ ω))
  have hmp₁ : MeasurePreserving proj₁ net.P (Measure.pi fun _ : Fin (K + 1) ↦ phi.P) :=
    DropoutNet.measurePreserving_indepFinSumProj K a (fun _ ↦ phi)
  have hmp₂ : MeasurePreserving proj₂ (Measure.pi fun _ : Fin (K + 1) ↦ phi.P)
      (Measure.pi fun _ : Fin M × Finset (Fin phi.n) ↦ phi.P) :=
    (measurePreserving_piCongrLeft (fun _ : Fin (K + 1) ↦ phi.P) e).symm
  have hmp₃ : MeasurePreserving proj₃
      (Measure.pi fun _ : Fin M × Finset (Fin phi.n) ↦ phi.P) (dropoutAvgMeasure P_f M) :=
    measurePreserving_piProdCurry phi.P
  have hmp : MeasurePreserving proj net.P (dropoutAvgMeasure P_f M) :=
    hmp₃.comp (hmp₂.comp hmp₁)
  have heval_eq : ∀ ω, net.evalRandom w ω = Y M (proj ω) := fun ω ↦ by
    rw [DropoutNet.evalRandom_indepFinSum K a (fun _ ↦ phi) v_vec ω]
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp only [Y, dropoutAvgEval_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun U _ ↦ ?_
    have heq1 : a (e (i, U)) = (M : ℝ)⁻¹ * aU U := by simp [a]
    have heq2 : v_vec (e (i, U)) = vecHadamard v (indicatorVec U) := by simp [v_vec]
    have heq3 : DropoutNet.indepFinSumProj K a (fun _ ↦ phi) ω (e (i, U)) = proj ω i U := by
      dsimp only [proj, proj₃, proj₂, proj₁]
      simp [MeasurableEquiv.piCongrLeft]
    rw [heq1, heq2, heq3, mul_smul]
    ext x; simp [f_f]
  have htri : ∀ ω', s (Y M ω' - ζ) ≤ s (Y M ω' - phi.toFunF v) + α₀ := fun ω' ↦ by
    calc s (Y M ω' - ζ)
        = s ((Y M ω' - phi.toFunF v) + (phi.toFunF v - ζ)) := by rw [sub_add_sub_cancel]
      _ ≤ s (Y M ω' - phi.toFunF v) + α₀ := map_add_le_add s _ _
  have hset_sub : {ω' : Fin M → ∀ _ : Finset (Fin phi.n), phi.Ω | ε < s (Y M ω' - ζ)} ⊆
      {ω' | η < s (Y M ω' - phi.toFunF v)} := fun ω' hω' ↦ by
    have h := htri ω'; simp only [Set.mem_ofPred_eq] at hω' ⊢; linarith
  have hmeas_Yζ : Measurable fun ω' ↦ s (Y M ω' - ζ) :=
    measurable_dropoutAvg_seminorm_sub s phi.Ψ phi.mem_F f_f (fun _ ↦ phi.hf_meas)
      (fun _ ↦ phi.hf_val) aU v M ζ
  have hset_meas : MeasurableSet {ω' | ε < s (Y M ω' - ζ)} :=
    measurableSet_lt measurable_const hmeas_Yζ
  refine ⟨?_, ?_⟩
  · have hpre : {ω | ε < s (net.evalRandom w ω - ζ)} =
        proj ⁻¹' {ω' | ε < s (Y M ω' - ζ)} := by ext ω; simp [heval_eq ω]
    rw [hpre, measureReal_def, hmp.measure_preimage hset_meas.nullMeasurableSet]
    exact (measureReal_mono hset_sub).trans_lt hprob_lt
  · have hint_eq : ∫ ω, (s (net.evalRandom w ω - ζ)) ^ q ∂net.P =
        ∫ ω', (s (Y M ω' - ζ)) ^ q ∂dropoutAvgMeasure P_f M := by
      simp_rw [heval_eq]
      rw [← integral_map hmp.aemeasurable
          (hmeas_Yζ.pow_const q).aestronglyMeasurable, hmp.map_eq]
    rw [hint_eq]
    obtain ⟨C, hbd⟩ := bound_dropoutAvgEval_sub s phi.Ψ phi.mem_F P_f f_f
      (fun _ ↦ phi.hf_meas) (fun _ ↦ phi.hf_val) aU v hspan
    have hbd' : ∀ ω', s (Y M ω' - phi.toFunF v) ≤ C := hbd M
    let q_enn : ℝ≥0∞ := ENNReal.ofReal q
    have hq1 : 1 ≤ q_enn := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
    have hq0 : q_enn ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
    have hq_top : q_enn ≠ ⊤ := ENNReal.ofReal_ne_top
    have hmem_g : MemLp (fun ω' ↦ s (Y M ω' - phi.toFunF v)) q_enn (dropoutAvgMeasure P_f M) :=
      MemLp.of_bound (hmeas M).aestronglyMeasurable (max C 0) (Eventually.of_forall fun ω' ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (seminorm_nonneg s _)]
        exact (hbd' ω').trans (le_max_left C 0))
    have hmem_h : MemLp (fun ω' ↦ s (Y M ω' - ζ)) q_enn (dropoutAvgMeasure P_f M) :=
      MemLp.of_bound hmeas_Yζ.aestronglyMeasurable (max C 0 + α₀)
        (Eventually.of_forall fun ω' ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (seminorm_nonneg s _)]
          have hle : s (Y M ω' - phi.toFunF v) ≤ max C 0 := (hbd' ω').trans (le_max_left C 0)
          exact (htri ω').trans (add_le_add hle le_rfl))
    have hlp_le : eLpNorm (fun ω' ↦ s (Y M ω' - ζ)) q_enn (dropoutAvgMeasure P_f M) ≤
        eLpNorm (fun ω' ↦ s (Y M ω' - phi.toFunF v)) q_enn (dropoutAvgMeasure P_f M) +
          ENNReal.ofReal α₀ := by
      have hmono : eLpNorm (fun ω' ↦ s (Y M ω' - ζ)) q_enn (dropoutAvgMeasure P_f M) ≤
          eLpNorm (fun ω' ↦ s (Y M ω' - phi.toFunF v) + α₀) q_enn (dropoutAvgMeasure P_f M) := by
        refine eLpNorm_mono_ae hmeas_Yζ.aestronglyMeasurable (Eventually.of_forall fun ω' ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (seminorm_nonneg s _),
          Real.norm_eq_abs, abs_of_nonneg (add_nonneg (seminorm_nonneg s _) hα₀_nn)]
        exact htri ω'
      have hadd := eLpNorm_add_le (f := fun ω' ↦ s (Y M ω' - phi.toFunF v))
        (g := fun _ ↦ α₀) (μ := dropoutAvgMeasure P_f M) hq1
      have hconst : eLpNorm (fun _ : Fin M → ∀ _ : Finset (Fin phi.n), phi.Ω ↦ α₀)
          q_enn (dropoutAvgMeasure P_f M) = ENNReal.ofReal α₀ := by
        rw [eLpNorm_const' α₀ hq0 hq_top, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hα₀_nn,
          measure_univ, ENNReal.one_rpow, mul_one]
      exact hmono.trans (hadd.trans (add_le_add le_rfl hconst.le))
    have heq_h : eLpNorm (fun ω' ↦ s (Y M ω' - ζ)) q_enn (dropoutAvgMeasure P_f M) =
        ENNReal.ofReal ((∫ ω', (s (Y M ω' - ζ)) ^ q ∂dropoutAvgMeasure P_f M) ^ (1 / q)) := by
      rw [hmem_h.eLpNorm_eq_integral_rpow_norm hq0 hq_top,
        ENNReal.toReal_ofReal hq_pos.le, one_div]
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (seminorm_nonneg s _)]
    have heq_g : eLpNorm (fun ω' ↦ s (Y M ω' - phi.toFunF v)) q_enn (dropoutAvgMeasure P_f M) =
        ENNReal.ofReal ((∫ ω', (s (Y M ω' - phi.toFunF v)) ^ q ∂dropoutAvgMeasure P_f M) ^
          (1 / q)) := by
      rw [hmem_g.eLpNorm_eq_integral_rpow_norm hq0 hq_top,
        ENNReal.toReal_ofReal hq_pos.le, one_div]
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (seminorm_nonneg s _)]
    rw [heq_h, heq_g, ← ENNReal.ofReal_add
      (Real.rpow_nonneg (integral_nonneg fun ω' ↦ Real.rpow_nonneg (seminorm_nonneg s _) q) _)
      hα₀_nn] at hlp_le
    have hrpow_le : (∫ ω', (s (Y M ω' - ζ)) ^ q ∂dropoutAvgMeasure P_f M) ^ (1 / q) ≤
        (∫ ω', (s (Y M ω' - phi.toFunF v)) ^ q ∂dropoutAvgMeasure P_f M) ^ (1 / q) + α₀ := by
      exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg
        (Real.rpow_nonneg (integral_nonneg fun ω' ↦ Real.rpow_nonneg (seminorm_nonneg s _) q) _)
        hα₀_nn)).mp hlp_le
    linarith

/-- Sharp `< ε` version of Corollary `cor:main` (`UADNNs.tex:1265–1286`). -/
theorem cor_main_of_lt {d : ℕ} {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (s : Seminorm ℝ F) (C : DDNNClass d F) (ζ : F) {q ε : ℝ} (hq : 1 ≤ q) (hε : 0 < ε)
    (phi : DropoutNet d F) (hphi : C.mem phi) (v : Fin phi.n → ℝ)
    (hclose : s (phi.toFunF v - ζ) < ε) :
    ∃ (net : DropoutNet d F), C.mem net ∧ ∃ w : Fin net.n → ℝ,
      net.P.real {ω | ε < s (net.evalRandom w ω - ζ)} < ε ∧
      (∫ ω, (s (net.evalRandom w ω - ζ)) ^ q ∂net.P) ^ (1 / q) < ε := by
  obtain ⟨K, a, v_vec, hprob, hLq⟩ := cor_main_indepFinSum s phi v ζ hq hε hclose
  exact ⟨DropoutNet.indepFinSum K a (fun _ ↦ phi),
    DropoutNet.mem_indepFinSum C K a (fun _ ↦ phi) (fun _ ↦ hphi),
    DropoutNet.indepFinSumParams K a (fun _ ↦ phi) v_vec, hprob, hLq⟩

/-- Corollary `cor:main` / `cor:main-intro` (`UADNNs.tex:258–269, 591–602`): if some `phi ∈ C`
approximates `ζ` within `< ε / 2` when filters are all `1`, then some `net ∈ C` approximates `ζ`
within `ε` in probability and in `L^q` (`1 ≤ q`). -/
theorem cor_main {d : ℕ} {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (s : Seminorm ℝ F) (C : DDNNClass d F) (ζ : F) {q ε : ℝ} (hq : 1 ≤ q) (hε : 0 < ε)
    (phi : DropoutNet d F) (hphi : C.mem phi) (v : Fin phi.n → ℝ)
    (hclose : s (phi.toFunF v - ζ) < ε / 2) :
    ∃ (net : DropoutNet d F), C.mem net ∧ ∃ w : Fin net.n → ℝ,
      net.P.real {ω | ε < s (net.evalRandom w ω - ζ)} < ε ∧
      (∫ ω, (s (net.evalRandom w ω - ζ)) ^ q ∂net.P) ^ (1 / q) < ε :=
  cor_main_of_lt s C ζ hq hε phi hphi v (hclose.trans (half_lt_self hε))

end CorMain

/-! ### Examples (`UADNNs.tex:502–565`) and Variance Bound -/

section Examples

/-- Every sigmoidal function (`σ → 0` at `-∞`, `σ → 1` at `+∞`) is non-polynomial. -/
theorem sigmoidal_not_polynomial {σ : ℝ → ℝ} (hBot : Tendsto σ atBot (𝓝 0))
    (hTop : Tendsto σ atTop (𝓝 1)) (P : Polynomial ℝ) : σ ≠ P.eval := by
  intro heq
  by_cases hdeg : P.natDegree = 0
  · have hC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hconst : σ = fun _ ↦ P.coeff 0 := funext fun x ↦ by
      rw [congrFun heq x]; conv_lhs => rw [hC]; simp
    rw [hconst] at hBot hTop
    have h0 : P.coeff 0 = 0 := tendsto_const_nhds_iff.mp hBot
    have h1 : P.coeff 0 = 1 := tendsto_const_nhds_iff.mp hTop
    linarith
  · have hdeg_pos : 0 < P.degree :=
      Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg)
    have habs : Tendsto (fun x : ℝ ↦ |P.eval x|) atTop atTop :=
      Polynomial.abs_tendsto_atTop hdeg_pos
    have hlim : Tendsto (fun x : ℝ ↦ |P.eval x|) atTop (𝓝 1) := by
      simpa [heq] using hTop.abs
    have hev := (habs.eventually_gt_atTop (2 : ℝ)).and
      (hlim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))
    obtain ⟨x, hx1, hx2⟩ := hev.exists
    linarith

/-- Concrete helper pushing probability and `L^q` bounds along a `MeasurePreserving` realization
of a combined network. -/
private theorem approx_of_measurePreserving_realization {d : ℕ}
    {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)} (s : Seminorm ℝ F)
    {net net_tot : DropoutNet d F} {w : Fin net.n → ℝ} {w_tot : Fin net_tot.n → ℝ}
    {φ : net.Ω → net_tot.Ω} (hmp : MeasurePreserving φ net.P net_tot.P)
    (heval : ∀ ω, net.evalRandom w ω = net_tot.evalRandom w_tot (φ ω))
    {ζ : F} {q ε : ℝ} (hprob : net.P.real {ω | ε < s (net.evalRandom w ω - ζ)} < ε)
    (hLq : (∫ ω, (s (net.evalRandom w ω - ζ)) ^ q ∂net.P) ^ (1 / q) < ε) :
    net_tot.P.real {ω' | ε < s (net_tot.evalRandom w_tot ω' - ζ)} < ε ∧
      (∫ ω', (s (net_tot.evalRandom w_tot ω' - ζ)) ^ q ∂net_tot.P) ^ (1 / q) < ε := by
  have hmeas : Measurable fun ω' ↦ s (net_tot.evalRandom w_tot ω' - ζ) :=
    measurable_dropoutNet_seminorm_sub s net_tot w_tot ζ
  have hset : MeasurableSet {ω' | ε < s (net_tot.evalRandom w_tot ω' - ζ)} :=
    measurableSet_lt measurable_const hmeas
  have hpre : φ ⁻¹' {ω' | ε < s (net_tot.evalRandom w_tot ω' - ζ)} =
      {ω | ε < s (net.evalRandom w ω - ζ)} := by
    ext ω; simp [heval ω]
  refine ⟨?_, ?_⟩
  · rw [measureReal_def, ← hmp.measure_preimage hset.nullMeasurableSet, hpre]
    exact hprob
  · have hint : ∫ ω', (s (net_tot.evalRandom w_tot ω' - ζ)) ^ q ∂net_tot.P =
        ∫ ω, (s (net.evalRandom w ω - ζ)) ^ q ∂net.P := by
      rw [← hmp.map_eq, integral_map hmp.aemeasurable (hmeas.pow_const q).aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ by simp [heval ω])
    rw [hint]; exact hLq

/-- Example 1 (`UADNNs.tex:502–542`): one-hidden-layer dropconnect networks with continuous
sigmoidal activation `σ` are universally approximating in `(continuousSubmodule d,
unitCubeSupSeminorm d)` in probability and in `L^q` (`1 ≤ q`). -/
theorem example_one_hidden_layer_dropconnect {d : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hBot : Tendsto σ atBot (𝓝 0)) (hTop : Tendsto σ atTop (𝓝 1))
    (ζ : continuousSubmodule d) {q ε : ℝ} (hq : 1 ≤ q) (hε : 0 < ε)
    (p : unitInterval) (hp : (p : ℝ) < 1) :
    ∃ (N : ℕ) (w : Fin (shallowDropconnectContinuousNet σ hσ d N p hp).n → ℝ),
      let net := shallowDropconnectContinuousNet σ hσ d N p hp
      net.P.real {ω | ε < unitCubeSupSeminorm d (net.evalRandom w ω - ζ)} < ε ∧
      (∫ ω, (unitCubeSupSeminorm d (net.evalRandom w ω - ζ)) ^ q ∂net.P) ^ (1 / q) < ε := by
  have hnp : ∀ P : Polynomial ℝ, σ ≠ P.eval := sigmoidal_not_polynomial hBot hTop
  obtain ⟨N₀, P₀, hP₀⟩ := ShallowNetwork.exists_eval_sub_lt_of_continuous hσ hnp
    (isCompact_unitCube d) ζ.2 (by positivity : 0 < ε / 4)
  let phi := shallowDropconnectContinuousNet σ hσ d N₀ p hp
  let v := ShallowNetwork.flatten P₀
  have hclose : unitCubeSupSeminorm d (phi.toFunF v - ζ) < ε := by
    have hle : unitCubeSupSeminorm d (phi.toFunF v - ζ) ≤ ε / 4 := by
      refine compactSupSeminorm_le_of_forall (isCompact_unitCube d) _ (by positivity)
        fun x hx ↦ ?_
      change |shallowParamEval σ d N₀ x (ShallowNetwork.flatten P₀) - ζ.1 x| ≤ ε / 4
      rw [shallowParamEval_flatten]
      exact (hP₀ x hx).le
    linarith
  obtain ⟨K, a, v_vec, hprob, hLq⟩ :=
    cor_main_indepFinSum (unitCubeSupSeminorm d) phi v ζ hq hε hclose
  obtain ⟨w_tot, φ, hmp, heval⟩ := exists_shallowDropconnectNetIn_of_indepFinSum σ
    (continuousSubmodule d) (fun N w ↦ continuous_shallowParamEval hσ d N w) p hp K a
    (fun _ ↦ N₀) v_vec
  exact ⟨∑ _ : Fin (K + 1), N₀, w_tot,
    approx_of_measurePreserving_realization (unitCubeSupSeminorm d) hmp heval hprob hLq⟩

/-- Example 2 (`UADNNs.tex:547–551`): deep feedforward dropconnect networks on
`(continuousSubmodule d, unitCubeSupSeminorm d)` satisfy exact expectation matching and `L^q`
convergence (`thm_approximation_in_probability`), and any target approximated within `ε` by
`arch` is approximated in probability and `L^q` by an independent combination of
`dropconnectNet`. -/
theorem example_deep_dropconnect {d : ℕ} (arch : FeedforwardArch d) (p : unitInterval)
    (hp : (p : ℝ) < 1) :
    let net := dropconnectNet arch p hp
    (∃ a : Finset (Fin net.n) → ℝ, ∀ w : Fin net.n → ℝ,
      let target := net.toFunF w
      (∀ x, ∑ U, a U * ∫ ω, net.Ψ x (vecHadamard (vecHadamard w (indicatorVec U)) (net.f ω))
        ∂net.P = net.Ψ x w) ∧
      (∀ q : ℝ, 1 ≤ q → Tendsto (fun M : ℕ ↦ (∫ ω, (unitCubeSupSeminorm d
        (dropoutAvgEval net.Ψ net.mem_F (fun _ ↦ net.f) a w M ω - target)) ^ q
          ∂dropoutAvgMeasure (fun _ ↦ net.P) M) ^ (1 / q)) atTop (𝓝 0))) ∧
    (∀ (ζ : continuousSubmodule d) {q ε : ℝ}, 1 ≤ q → 0 < ε →
      ∀ v : Fin net.n → ℝ, unitCubeSupSeminorm d (net.toFunF v - ζ) < ε →
      ∃ net' : DropoutNet d (continuousSubmodule d),
        (ddnnClosure (fun n ↦ ∃ a' p' hp', n = dropconnectNet a' p' hp')).mem net' ∧
        ∃ w' : Fin net'.n → ℝ,
          net'.P.real {ω | ε < unitCubeSupSeminorm d (net'.evalRandom w' ω - ζ)} < ε ∧
          (∫ ω, (unitCubeSupSeminorm d (net'.evalRandom w' ω - ζ)) ^ q ∂net'.P) ^
            (1 / q) < ε) := by
  intro net
  refine ⟨⟨dropoutLinearCombCoeffs (fun _ ↦ net.P) (fun _ ↦ net.f), fun w ↦ ?_⟩,
    fun ζ q ε hq hε v hclose ↦ ?_⟩
  · have h := thm_approximation_in_probability_with_coeffs (unitCubeSupSeminorm d) net.Ψ net.mem_F
      (fun _ ↦ net.P) (fun _ ↦ net.f) (fun _ ↦ net.hf_meas) (fun _ ↦ net.hf_val)
      (fun _ ↦ net.hf_pos) w
    exact ⟨h.2.1, h.2.2.2.2⟩
  · exact cor_main_of_lt (unitCubeSupSeminorm d)
      (ddnnClosure (fun n ↦ ∃ a' p' hp', n = dropconnectNet a' p' hp'))
      ζ hq hε net (mem_ddnnClosure_of_base ⟨arch, p, hp, rfl⟩) v hclose

/-- Variance-to-$L^2$ domination on `[0, 1]^d` (`UADNNs.tex:559–564`): for any random continuous
function `Z : Ω → continuousSubmodule d`, `sup_{x ∈ [0,1]^d} Var(ζ(x) - Z(x)) ≤ E[‖ζ - Z‖^2]`. -/
theorem variance_le_integral_unitCubeSupSeminorm_sq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ζ : continuousSubmodule d)
    (Z : Ω → continuousSubmodule d) (hZ_eval : ∀ x, Measurable fun ω ↦ (Z ω).1 x)
    (hZ_norm : Measurable fun ω ↦ unitCubeSupSeminorm d (ζ - Z ω))
    {R : ℝ} (hZ_bd : ∀ ω, unitCubeSupSeminorm d (ζ - Z ω) ≤ R) :
    (∀ x ∈ unitCube d,
      ProbabilityTheory.variance (fun ω ↦ ζ.1 x - (Z ω).1 x) P ≤
        ∫ ω, (unitCubeSupSeminorm d (ζ - Z ω)) ^ 2 ∂P) ∧
    sSup ((fun x ↦ ProbabilityTheory.variance (fun ω ↦ ζ.1 x - (Z ω).1 x) P) '' unitCube d) ≤
      ∫ ω, (unitCubeSupSeminorm d (ζ - Z ω)) ^ 2 ∂P := by
  let R₀ : ℝ := max R 0
  have hint_norm : Integrable (fun ω ↦ (unitCubeSupSeminorm d (ζ - Z ω)) ^ 2) P :=
    Integrable.of_bound (hZ_norm.pow_const 2).aestronglyMeasurable (R₀ ^ 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h0 : 0 ≤ unitCubeSupSeminorm d (ζ - Z ω) := seminorm_nonneg _ _
        exact sq_le_sq' (by linarith [le_max_right R 0]) ((hZ_bd ω).trans (le_max_left R 0)))
  have hpt : ∀ x ∈ unitCube d,
      ProbabilityTheory.variance (fun ω ↦ ζ.1 x - (Z ω).1 x) P ≤
        ∫ ω, (unitCubeSupSeminorm d (ζ - Z ω)) ^ 2 ∂P := by
    intro x hx
    have hmeas_x : Measurable fun ω ↦ ζ.1 x - (Z ω).1 x := measurable_const.sub (hZ_eval x)
    have hvar :=
      ProbabilityTheory.variance_le_expectation_sq (μ := P) hmeas_x.aestronglyMeasurable
    have hint_x : Integrable (fun ω ↦ (ζ.1 x - (Z ω).1 x) ^ 2) P :=
      Integrable.of_bound (hmeas_x.pow_const 2).aestronglyMeasurable (R₀ ^ 2)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have habs : |ζ.1 x - (Z ω).1 x| ≤ R₀ :=
            (abs_le_compactSupSeminorm (isCompact_unitCube d) (ζ - Z ω) hx).trans
              ((hZ_bd ω).trans (le_max_left R 0))
          rw [← sq_abs (ζ.1 x - (Z ω).1 x)]
          exact sq_le_sq' (by linarith [abs_nonneg (ζ.1 x - (Z ω).1 x), le_max_right R 0]) habs)
    refine hvar.trans (integral_mono hint_x hint_norm fun ω ↦ ?_)
    dsimp only [Pi.pow_apply]; rw [← sq_abs (ζ.1 x - (Z ω).1 x)]
    have hnn := seminorm_nonneg (unitCubeSupSeminorm d) (ζ - Z ω)
    have habs := abs_le_compactSupSeminorm (isCompact_unitCube d) (ζ - Z ω) hx
    exact sq_le_sq' (by linarith [abs_nonneg (ζ.1 x - (Z ω).1 x)]) habs
  exact ⟨hpt, csSup_le ((unitCube_nonempty d).image _) fun _ hy ↦ by
    rcases hy with ⟨x, hx, rfl⟩; exact hpt x hx⟩

/-- Example 3 (`UADNNs.tex:554–565`): deep feedforward node-dropout networks with general
continuous activations on `(continuousSubmodule d, unitCubeSupSeminorm d)`, together with the
pointwise and supremum variance bound `sup_{x ∈ [0,1]^d} Var(ζ(x) - Z(x)) ≤ E[‖ζ - Z‖^2]`. -/
theorem example_deep_node_dropout {d : ℕ} (arch : FeedforwardArch d)
    (p : Fin arch.L → unitInterval) (hp : ∀ j, (p j : ℝ) < 1) :
    let net := nodeDropoutNet arch p hp
    (∃ a : Finset (Fin net.n) → ℝ, ∀ w : Fin net.n → ℝ,
      let target := net.toFunF w
      (∀ x, ∑ U, a U * ∫ ω, net.Ψ x (vecHadamard (vecHadamard w (indicatorVec U)) (net.f ω))
        ∂net.P = net.Ψ x w) ∧
      (∀ q : ℝ, 1 ≤ q → Tendsto (fun M : ℕ ↦ (∫ ω, (unitCubeSupSeminorm d
        (dropoutAvgEval net.Ψ net.mem_F (fun _ ↦ net.f) a w M ω - target)) ^ q
          ∂dropoutAvgMeasure (fun _ ↦ net.P) M) ^ (1 / q)) atTop (𝓝 0))) ∧
    (∀ (ζ : continuousSubmodule d) (net' : DropoutNet d (continuousSubmodule d))
      (w' : Fin net'.n → ℝ),
      sSup ((fun x ↦ ProbabilityTheory.variance
        (fun ω ↦ ζ.1 x - (net'.evalRandom w' ω).1 x) net'.P) '' unitCube d) ≤
        ∫ ω, (unitCubeSupSeminorm d (ζ - net'.evalRandom w' ω)) ^ 2 ∂net'.P) := by
  intro net
  refine ⟨⟨dropoutLinearCombCoeffs (fun _ ↦ net.P) (fun _ ↦ net.f), fun w ↦ ?_⟩,
    fun ζ net' w' ↦ ?_⟩
  · have h := thm_approximation_in_probability_with_coeffs (unitCubeSupSeminorm d) net.Ψ net.mem_F
      (fun _ ↦ net.P) (fun _ ↦ net.f) (fun _ ↦ net.hf_meas) (fun _ ↦ net.hf_val)
      (fun _ ↦ net.hf_pos) w
    exact ⟨h.2.1, h.2.2.2.2⟩
  · classical
    let R : ℝ := ∑ S : Finset (Fin net'.n),
      unitCubeSupSeminorm d (ζ - net'.toFunF (vecHadamard w' (indicatorVec S)))
    have hbd : ∀ ω, unitCubeSupSeminorm d (ζ - net'.evalRandom w' ω) ≤ R := fun ω ↦ by
      have heq : net'.f ω = indicatorVec (binarySupport (net'.f ω)) :=
        (indicatorVec_binarySupport (net'.hf_val ω)).symm
      have hmem : binarySupport (net'.f ω) ∈ (Finset.univ : Finset (Finset (Fin net'.n))) :=
        Finset.mem_univ _
      rw [evalRandom_eq_toFunF, heq]
      exact Finset.single_le_sum (f := fun S : Finset (Fin net'.n) ↦
          unitCubeSupSeminorm d (ζ - net'.toFunF (vecHadamard w' (indicatorVec S))))
        (fun _ _ ↦ seminorm_nonneg _ _) hmem
    have hnorm : Measurable fun ω ↦ unitCubeSupSeminorm d (ζ - net'.evalRandom w' ω) := by
      have h_eq : (fun ω ↦ unitCubeSupSeminorm d (ζ - net'.evalRandom w' ω)) =
          fun ω ↦ unitCubeSupSeminorm d (net'.evalRandom w' ω - ζ) := by
        ext ω; rw [← neg_sub ζ (net'.evalRandom w' ω), map_neg_eq_map]
      rw [h_eq]
      exact measurable_dropoutNet_seminorm_sub (unitCubeSupSeminorm d) net' w' ζ
    exact (variance_le_integral_unitCubeSupSeminorm_sq net'.P ζ (net'.evalRandom w')
      (measurable_dropoutNet_eval net' w') hnorm hbd).2

end Examples

/-! ### Leshno $L^r(\mu)$ Corollaries (`UADNNs.tex:606–617`) -/

section LeshnoLpCorollaries

private theorem exists_shallowDropout_approx_of_base {σ : ℝ → ℝ} (hσ_meas : Measurable σ)
    (hσ_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ t ∈ Icc (-R) R, |σ t| ≤ M)
    (hnp : ∀ P : Polynomial ℝ, ¬ (σ =ᵐ[volume] P.eval))
    {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hμ_supp : IsCompact μ.support) (hμ_ac : μ ≪ volume)
    {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr_top : r ≠ ⊤)
    (ζ : memLpSubmodule r μ) {q ε : ℝ} (hq : 1 ≤ q) (hε : 0 < ε)
    (Ω_f : ℕ → Type) [∀ N, MeasurableSpace (Ω_f N)]
    (P_f : ∀ N, Measure (Ω_f N)) [∀ N, IsProbabilityMeasure (P_f N)]
    (f_f : ∀ N, Ω_f N → Fin (N * d + (N + N)) → ℝ)
    (hf_meas_f : ∀ N, Measurable (f_f N)) (hf_val_f : ∀ N ω, IsBinaryVec (f_f N ω))
    (hf_pos_f : ∀ N, 0 < (P_f N) {ω | f_f N ω = 1})
    (hreal : ∀ (K : ℕ) (a : Fin (K + 1) → ℝ) (N : Fin (K + 1) → ℕ)
      (v : (i : Fin (K + 1)) → Fin (N i * d + (N i + N i)) → ℝ),
      let mkNet (M : ℕ) : DropoutNet d (memLpSubmodule r μ) :=
        ⟨M * d + (M + M), shallowParamEval σ d M,
          fun w ↦ memLp_shallowParamEval hσ_meas hσ_loc hμ_supp w,
          Ω_f M, P_f M, f_f M, hf_meas_f M, hf_val_f M, hf_pos_f M⟩
      let nets : Fin (K + 1) → DropoutNet d (memLpSubmodule r μ) := fun i ↦ mkNet (N i)
      let net_tot := mkNet (∑ i : Fin (K + 1), N i)
      ∃ (w_tot : Fin net_tot.n → ℝ) (φ : (DropoutNet.indepFinSum K a nets).Ω → net_tot.Ω),
        MeasurePreserving φ (DropoutNet.indepFinSum K a nets).P net_tot.P ∧
        ∀ ω, (DropoutNet.indepFinSum K a nets).evalRandom
            (DropoutNet.indepFinSumParams K a nets v) ω = net_tot.evalRandom w_tot (φ ω)) :
    let mkNet (M : ℕ) : DropoutNet d (memLpSubmodule r μ) :=
      ⟨M * d + (M + M), shallowParamEval σ d M,
        fun w ↦ memLp_shallowParamEval hσ_meas hσ_loc hμ_supp w,
        Ω_f M, P_f M, f_f M, hf_meas_f M, hf_val_f M, hf_pos_f M⟩
    ∃ (N : ℕ) (w : Fin (mkNet N).n → ℝ),
      let net := mkNet N
      net.P.real {ω | ε < memLpSeminorm hr1 μ (net.evalRandom w ω - ζ)} < ε ∧
      (∫ ω, (memLpSeminorm hr1 μ (net.evalRandom w ω - ζ)) ^ q ∂net.P) ^ (1 / q) < ε := by
  intro mkNet
  have hε2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
  obtain ⟨N₀, P₀, hP₀⟩ := ShallowNetwork.exists_eval_eLpNorm_sub_lt hσ_meas hσ_loc hnp
    hμ_supp hμ_ac hr1 hr_top ζ.2 hε2_pos
  let phi := mkNet N₀
  let v : Fin phi.n → ℝ := ShallowNetwork.flatten P₀
  have hclose : memLpSeminorm hr1 μ (phi.toFunF v - ζ) < ε := by
    have hfun : (phi.toFunF v - ζ : memLpSubmodule r μ).1 =
        fun x ↦ ShallowNetwork.eval σ P₀ x - ζ.1 x := by
      ext x
      change shallowParamEval σ d N₀ x (ShallowNetwork.flatten P₀) - ζ.1 x = _
      rw [shallowParamEval_flatten]
    rw [memLpSeminorm_apply, hfun]
    have hlt := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hP₀
    rw [ENNReal.toReal_ofReal (half_pos hε).le] at hlt
    exact hlt.trans (half_lt_self hε)
  obtain ⟨K, a, v_vec, hprob, hLq⟩ :=
    cor_main_indepFinSum (memLpSeminorm hr1 μ) phi v ζ hq hε hclose
  obtain ⟨w_tot, φ, hmp, heval⟩ := hreal K a (fun _ ↦ N₀) v_vec
  exact ⟨∑ _ : Fin (K + 1), N₀, w_tot,
    approx_of_measurePreserving_realization (memLpSeminorm hr1 μ) hmp heval hprob hLq⟩

/-- Corollary `UADNNs.tex:606–617` (Dropconnect): for compactly supported `μ ≪ volume`,
`1 ≤ r < ∞`, and locally bounded measurable a.e.-nonpolynomial `σ`, one-hidden-layer dropconnect
networks are dense in probability and in `L^q` over `L^r(μ)`. -/
theorem cor_leshno_shallow_dropconnect_Lp {σ : ℝ → ℝ} (hσ_meas : Measurable σ)
    (hσ_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ t ∈ Icc (-R) R, |σ t| ≤ M)
    (hnp : ∀ P : Polynomial ℝ, ¬ (σ =ᵐ[volume] P.eval))
    {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ_supp : IsCompact μ.support) (hμ_ac : μ ≪ volume)
    {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr_top : r ≠ ⊤)
    (ζ : memLpSubmodule r μ) {q ε : ℝ} (hq : 1 ≤ q) (hε : 0 < ε)
    (p : unitInterval) (hp : (p : ℝ) < 1) :
    ∃ (N : ℕ) (w : Fin (shallowDropconnectNet σ hσ_meas hσ_loc hμ_supp r N p hp).n → ℝ),
      let net := shallowDropconnectNet σ hσ_meas hσ_loc hμ_supp r N p hp
      net.P.real {ω | ε < memLpSeminorm hr1 μ (net.evalRandom w ω - ζ)} < ε ∧
      (∫ ω, (memLpSeminorm hr1 μ (net.evalRandom w ω - ζ)) ^ q ∂net.P) ^ (1 / q) < ε :=
  exists_shallowDropout_approx_of_base hσ_meas hσ_loc hnp hμ_supp hμ_ac hr1 hr_top ζ hq hε
    (fun N ↦ ((Fin N × Fin d) ⊕ Fin N) → Bool)
    (fun _ ↦ bernoulliPiMeasure fun _ ↦ unitInterval.symm p)
    (fun N ↦ shallowDropconnectFilter d N)
    (fun N ↦ measurable_shallowDropconnectFilter d N)
    (fun N ↦ isBinaryVec_shallowDropconnectFilter d N)
    (fun N ↦ shallowDropconnect_all_one_pos d N p hp)
    fun K a N v ↦ exists_shallowDropconnectNetIn_of_indepFinSum σ (memLpSubmodule r μ)
      (fun _ w ↦ memLp_shallowParamEval hσ_meas hσ_loc hμ_supp w) p hp K a N v

/-- Corollary `UADNNs.tex:606–617` (Node-dropout): under the same Leshno hypotheses,
one-hidden-layer node-dropout networks are dense in probability and in `L^q` over `L^r(μ)`. -/
theorem cor_leshno_shallow_nodeDropout_Lp {σ : ℝ → ℝ} (hσ_meas : Measurable σ)
    (hσ_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ t ∈ Icc (-R) R, |σ t| ≤ M)
    (hnp : ∀ P : Polynomial ℝ, ¬ (σ =ᵐ[volume] P.eval))
    {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ_supp : IsCompact μ.support) (hμ_ac : μ ≪ volume)
    {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr_top : r ≠ ⊤)
    (ζ : memLpSubmodule r μ) {q ε : ℝ} (hq : 1 ≤ q) (hε : 0 < ε)
    (p : unitInterval) (hp : (p : ℝ) < 1) :
    ∃ (N : ℕ) (w : Fin (shallowNodeDropoutNet σ hσ_meas hσ_loc hμ_supp r N p hp).n → ℝ),
      let net := shallowNodeDropoutNet σ hσ_meas hσ_loc hμ_supp r N p hp
      net.P.real {ω | ε < memLpSeminorm hr1 μ (net.evalRandom w ω - ζ)} < ε ∧
      (∫ ω, (memLpSeminorm hr1 μ (net.evalRandom w ω - ζ)) ^ q ∂net.P) ^ (1 / q) < ε :=
  exists_shallowDropout_approx_of_base hσ_meas hσ_loc hnp hμ_supp hμ_ac hr1 hr_top ζ hq hε
    (fun N ↦ Fin N → Bool)
    (fun N ↦ bernoulliPiMeasure fun _ : Fin N ↦ unitInterval.symm p)
    (fun N ↦ shallowNodeDropoutFilter d N)
    (fun N ↦ measurable_shallowNodeDropoutFilter d N)
    (fun N ↦ isBinaryVec_shallowNodeDropoutFilter d N)
    (fun N ↦ shallowNodeDropout_all_one_pos d N p hp)
    fun K a N v ↦ exists_shallowNodeDropoutNetIn_of_indepFinSum σ (memLpSubmodule r μ)
      (fun _ w ↦ memLp_shallowParamEval hσ_meas hσ_loc hμ_supp w) p hp K a N v

end LeshnoLpCorollaries

/-! ### Counterexample to Expectation-Replacement on Random-Approx (`ex:MC-bad-regular`) -/

section ExMCBadRegular

/-- Example `ex:MC-bad-regular` (`UADNNs.tex:655–668`): `4 f₁ ReLU(f₂ x - 1)` with i.i.d.
Bernoulli(`1/2`) filters `f₁, f₂` has exact expectation `ReLU(x - 1)` everywhere, whereas
replacing `f₁, f₂` by their expectations `1/2` gives `2 ReLU(x/2 - 1)`, differing by `1` for
all `x ≥ 2` (and supremum discrepancy `1` on `[0, 2]`). -/
theorem ex_MC_bad_regular :
    let pHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let P : Measure (Fin 2 → Bool) := bernoulliPiMeasure fun _ ↦ pHalf
    (∀ x : ℝ, ∫ ω : Fin 2 → Bool,
      4 * boolToReal (ω 0) * relu (boolToReal (ω 1) * x - 1) ∂P = relu (x - 1)) ∧
    (∫ ω : Fin 2 → Bool, boolToReal (ω 0) ∂P = 1 / 2 ∧
      ∫ ω : Fin 2 → Bool, boolToReal (ω 1) ∂P = 1 / 2) ∧
    (∀ x : ℝ, 2 ≤ x → |4 * (1 / 2 : ℝ) * relu ((1 / 2 : ℝ) * x - 1) - relu (x - 1)| = 1) ∧
    (∀ x ∈ Icc (0 : ℝ) 2, |4 * (1 / 2 : ℝ) * relu ((1 / 2 : ℝ) * x - 1) - relu (x - 1)| ≤ 1) := by
  intro pHalf P
  have hP_tt : P.real {![true, true]} = 1 / 4 := by
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, ← one_div]
    have hb : bernoulliBoolMeasure pHalf {true} = (1 / 2 : ℝ≥0∞) := by
      rw [bernoulliBoolMeasure_singleton_true,
        show (unitInterval.toNNReal pHalf : ℝ≥0∞) = ENNReal.ofReal (pHalf : ℝ) from
          (ENNReal.ofReal_eq_coe_nnreal pHalf.prop.1).symm,
        show (pHalf : ℝ) = 1 / 2 from rfl, hhalf]
    rw [measureReal_def, show P = bernoulliPiMeasure (fun _ : Fin 2 ↦ pHalf) from rfl,
      bernoulliPiMeasure_singleton]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hb]
    norm_num [ENNReal.toReal_div, ENNReal.toReal_mul]
  refine ⟨fun x ↦ ?_,
    ⟨integral_boolToReal_bernoulliPiMeasure _ 0, integral_boolToReal_bernoulliPiMeasure _ 1⟩,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [integral_fintype Integrable.of_finite]
    rw [Fintype.sum_eq_single (![true, true] : Fin 2 → Bool)]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, boolToReal_true, mul_one, one_mul,
        smul_eq_mul]
      rw [hP_tt]; ring
    · intro ω hne
      cases h0 : ω 0
      · simp
      · cases h1 : ω 1
        · simp [relu_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]
        · exfalso; apply hne; ext i; fin_cases i <;> simp [h0, h1]
  · rw [relu_of_nonneg (by linarith), relu_of_nonneg (by linarith)]
    rw [show 4 * (1 / 2 : ℝ) * ((1 / 2 : ℝ) * x - 1) - (x - 1) = -1 by ring]
    norm_num
  · by_cases hx1 : x ≤ 1
    · rw [relu_of_nonpos (by linarith), relu_of_nonpos (by linarith)]; norm_num
    · rw [relu_of_nonpos (by linarith [hx.2]), relu_of_nonneg (by linarith)]
      rw [abs_of_nonpos (by linarith)]; linarith [hx.2]

end ExMCBadRegular

end Papers.arxiv_2012_10351
