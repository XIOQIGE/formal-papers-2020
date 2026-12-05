/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos Nikolaou, Henry Reeve, Gavin
   Brown, "Margin Maximization as Lossless Maximal Compression", arXiv:2001.10318 (v1),
   https://arxiv.org/abs/2001.10318v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.FinitelySupported
public import Mathlib.Basic.Real.Sign

/-!
# Core Definitions for Binary Classification, Information Compression, and Functional Margin

Formalizes the foundational definitions of Nikolaou, Reeve, and Brown,
*Margin Maximization as Lossless Maximal Compression* (`arXiv:2001.10318v1`):
binary labels $\mathcal{Y} = \{-1, +1\}$, empirical measures $\hat{\mathbb{P}}_n$,
classification risk $\mathcal{R}_P(f)$, risk minimizers $f^*_P$, noiselessness
(`def:noiselessness`, `def:noiselessnessP`), losslessness (`def:losslessness`, `def:losslessnessP`),
maximal compression (`def:max_comp`, `def:max_compP`), lossless maximal compression
(`def:lossless_max_comp`, `def:lossless_max_compP`), expected functional margin, and margin
maximizers.

## Main declarations

- `Papers.arxiv_2001_10318.labelVal`: canonical embedding of `Bool` into `{-1, +1} ⊂ ℝ`.
- `Papers.arxiv_2001_10318.empiricalDist`: empirical probability measure $\hat{\mathbb{P}}_n$
  associated with a nonempty finite labeled sample `S : Fin n → X × Bool`.
- `Papers.arxiv_2001_10318.risk`, `Papers.arxiv_2001_10318.IsRiskMinimizer`,
  `Papers.arxiv_2001_10318.bayesRiskMinimizer`,
  `Papers.arxiv_2001_10318.isRiskMinimizer_bayesRiskMinimizer`.
- `Papers.arxiv_2001_10318.IsNoiseless`, `Papers.arxiv_2001_10318.IsLossless`,
  `Papers.arxiv_2001_10318.IsMaximalCompressor`, `Papers.arxiv_2001_10318.IsLMC`.
- `Papers.arxiv_2001_10318.expectedMargin`, `Papers.arxiv_2001_10318.IsMarginMaximizer`.

## Source correspondence

- Section 2.1 (`riskDefnEqn`, `empiricalMeasureDefn`, `L130–142`): `labelVal`, `empiricalDist`,
  `risk`, `risk_empiricalDist_eq`.
- Section 2.3 (`L201–206`): `expectedMargin`, `expectedMargin_empiricalDist_eq`.
- Section 3.1 (`def:noiselessness`, `L238–242`) & Appendix A (`def:noiselessnessP`, `L674–677`):
  `IsNoiseless`.
- Section 3.1 (`L247–251`): `IsRiskMinimizer`, `bayesRiskMinimizer`,
  `isRiskMinimizer_bayesRiskMinimizer`.
- Section 3.1 (`def:losslessness`, `L264–268`) & Appendix A (`def:losslessnessP`, `L705–707`):
  `IsLossless`.
- Section 3.1 (`def:max_comp`, `L300–304`) & Appendix A (`def:max_compP`, `L737–739`):
  `IsMaximalCompressor`.
- Section 3.1 (`def:lossless_max_comp`, `L310–313`) & Appendix A (`def:lossless_max_compP`,
  `L741–743`): `IsLMC`.
- Section 3.2 & Appendix A (`L407`, `L423`, `L764`): `IsMarginMaximizer`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2001_10318

section LabelsAndEmpirical

/-- Canonical real encoding of binary class labels $\mathcal{Y} = \{-1, +1\}$ (`true` $\mapsto +1$,
`false` $\mapsto -1$). -/
def labelVal (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Definitional unfolding of `labelVal`. -/
lemma labelVal_def (b : Bool) : labelVal b = if b then 1 else -1 := by
  rfl

/-- Evaluation of `labelVal` on `true`. -/
@[simp, grind =]
lemma labelVal_true : labelVal true = 1 := by
  rfl

/-- Evaluation of `labelVal` on `false`. -/
@[simp, grind =]
lemma labelVal_false : labelVal false = -1 := by
  rfl

/-- `labelVal` is injective. -/
theorem labelVal_injective : Function.Injective labelVal := by
  intro a b hab
  cases a <;> cases b
  · rfl
  · simp [labelVal] at hab
    norm_num at hab
  · simp [labelVal] at hab
    norm_num at hab
  · rfl

/-- Every binary label value squares to `1`. -/
@[simp]
lemma labelVal_sq (b : Bool) : labelVal b ^ 2 = 1 := by
  cases b <;> norm_num

/-- Every binary label value has absolute value `1`. -/
@[simp]
lemma abs_labelVal (b : Bool) : |labelVal b| = 1 := by
  cases b <;> norm_num

/-- `Real.sign r = labelVal b` if and only if the functional margin `labelVal b * r` is
strictly positive. -/
theorem realSign_eq_labelVal_iff (r : ℝ) (b : Bool) :
    Real.sign r = labelVal b ↔ 0 < labelVal b * r := by
  cases b
  · rw [labelVal_false]
    constructor
    · intro h
      by_contra hn
      rw [not_lt] at hn
      have hr0 : 0 ≤ r := by linarith
      rcases eq_or_lt_of_le hr0 with rfl | hrpos
      · simp at h
      · rw [Real.sign_of_pos hrpos] at h
        norm_num at h
    · intro h
      exact Real.sign_of_neg (by linarith)
  · rw [labelVal_true, one_mul]
    constructor
    · intro h
      by_contra hn
      rw [not_lt] at hn
      rcases eq_or_lt_of_le hn with rfl | hrneg
      · simp at h
      · rw [Real.sign_of_neg hrneg] at h
        norm_num at h
    · intro h
      exact Real.sign_of_pos h

/-- `Real.sign r ≠ labelVal b` if and only if `labelVal b * r ≤ 0`. -/
theorem realSign_ne_labelVal_iff (r : ℝ) (b : Bool) :
    Real.sign r ≠ labelVal b ↔ labelVal b * r ≤ 0 := by
  rw [ne_eq, realSign_eq_labelVal_iff, not_lt]

variable {X : Type*} [MeasurableSpace X]

/-- Empirical probability distribution $\hat{\mathbb{P}}_n$ on $X \times \mathcal{Y}$ induced
by a nonempty finite training sample `S : Fin n → X × Bool`. -/
noncomputable def empiricalDist {n : ℕ} [NeZero n] (S : Fin n → X × Bool) :
    Measure (X × Bool) :=
  (TauCeti.Probability.empiricalMeasureOfFintype S : Measure (X × Bool))

/-- Definitional unfolding of `empiricalDist`. -/
lemma empiricalDist_def {n : ℕ} [NeZero n] (S : Fin n → X × Bool) :
    empiricalDist S = (TauCeti.Probability.empiricalMeasureOfFintype S : Measure (X × Bool)) := by
  rfl

/-- `empiricalDist S` is a probability measure. -/
scoped instance instIsProbabilityMeasureEmpiricalDist {n : ℕ} [NeZero n]
    (S : Fin n → X × Bool) : IsProbabilityMeasure (empiricalDist S) := by
  rw [empiricalDist_def]
  infer_instance

/-- `empiricalDist S` is finitely supported. -/
theorem isFinitelySupported_empiricalDist [MeasurableSingletonClass X] {n : ℕ} [NeZero n]
    (S : Fin n → X × Bool) : IsFinitelySupported (empiricalDist S) :=
  isFinitelySupported_empiricalMeasureOfFintype S

/-- Empirical probability of any subset `A ⊆ X × Bool` under `empiricalDist S` equals the
normalized sample indicator average $\frac{1}{n} \sum_{i \in [n]} \mathbf{1}\{S_i \in A\}$. -/
theorem empiricalDist_real_apply [MeasurableSingletonClass X] {n : ℕ} [NeZero n]
    (S : Fin n → X × Bool) (A : Set (X × Bool)) :
    (empiricalDist S).real A = (n : ℝ)⁻¹ * ∑ i : Fin n, A.indicator (fun _ ↦ (1 : ℝ)) (S i) := by
  classical
  let T : Finset (X × Bool) := Finset.univ.image S
  have hT : (empiricalDist S) (T : Set (X × Bool))ᶜ = 0 := by
    rw [empiricalDist_def,
      TauCeti.Probability.empiricalMeasureOfFintype_apply T.measurableSet.compl]
    have hsum : (∑ i : Fin n, (T : Set (X × Bool))ᶜ.indicator (1 : X × Bool → ℝ≥0∞) (S i)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : S i ∈ (T : Set (X × Bool)) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem S (Finset.mem_univ i))
      exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hi) _
    rw [hsum, mul_zero]
  have hsing : ∀ p : X × Bool,
      (empiricalDist S).real {p} = (n : ℝ)⁻¹ * ∑ i : Fin n, if S i = p then 1 else 0 := by
    intro p
    rw [empiricalDist_def, Measure.real,
      TauCeti.Probability.empiricalMeasureOfFintype_apply (measurableSet_singleton p),
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin,
      ENNReal.toReal_sum fun i _ ↦ by
        by_cases h : S i ∈ ({p} : Set (X × Bool)) <;> simp [h]]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : S i = p <;> simp [h]
  rw [IsFinitelySupported.measureReal_eq_sum hT A]
  simp_rw [hsing, Set.indicator_apply]
  have hnorm : ∀ p : X × Bool,
      (if p ∈ A then (n : ℝ)⁻¹ * ∑ i : Fin n, if S i = p then (1 : ℝ) else 0 else 0) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, if p ∈ A then (if S i = p then (1 : ℝ) else 0) else 0 := by
    intro p
    by_cases hp : p ∈ A <;> simp [hp]
  simp_rw [hnorm]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hiT : S i ∈ T := Finset.mem_image_of_mem S (Finset.mem_univ i)
  have hterm : (∑ p ∈ T, if p ∈ A then (if S i = p then (1 : ℝ) else 0) else 0) =
      ∑ p ∈ T, if p = S i then (if p ∈ A then (1 : ℝ) else 0) else 0 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hpA : p ∈ A <;> by_cases hsp : S i = p
    · subst hsp
      simp [hpA]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hsp),
        ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hsp)), ite_self]
    · subst hsp
      simp [hpA]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hsp),
        ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hsp)), ite_self]
  rw [hterm, Finset.sum_ite_eq' T (S i) (fun p ↦ if p ∈ A then (1 : ℝ) else 0),
    ite_eq_left_of_eq_true _ _ (eq_true hiT)]

/-- First marginal singleton probability of `empiricalDist S`. -/
theorem empiricalDist_fst_real_singleton [MeasurableSingletonClass X] {n : ℕ} [NeZero n]
    (S : Fin n → X × Bool) (x : X) [DecidablePred fun i : Fin n ↦ (S i).1 = x] :
    (empiricalDist S).fst.real {x} = (n : ℝ)⁻¹ * ∑ i : Fin n, if (S i).1 = x then 1 else 0 := by
  classical
  rw [Measure.real, Measure.fst_apply (measurableSet_singleton x), ← Measure.real,
    empiricalDist_real_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff]

/-- Second marginal singleton probability of `empiricalDist S`. -/
theorem empiricalDist_snd_real_singleton [MeasurableSingletonClass X] {n : ℕ} [NeZero n]
    (S : Fin n → X × Bool) (y : Bool) :
    (empiricalDist S).snd.real {y} = (n : ℝ)⁻¹ * ∑ i : Fin n, if (S i).2 = y then 1 else 0 := by
  classical
  rw [Measure.real, Measure.snd_apply (measurableSet_singleton y), ← Measure.real,
    empiricalDist_real_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Set.indicator_apply]

end LabelsAndEmpirical

section RiskAndNoiselessness

variable {X : Type*} [MeasurableSpace X]

/-- True or empirical classification risk $\mathcal{R}_P(h) = P[\mathrm{sign}(h(X)) \neq Y]$
of a real-valued scoring function `h : X → ℝ` with respect to `P : Measure (X × Bool)`. -/
noncomputable def risk (P : Measure (X × Bool)) (h : X → ℝ) : ℝ :=
  P.real {p : X × Bool | Real.sign (h p.1) ≠ labelVal p.2}

/-- Definitional unfolding of `risk`. -/
lemma risk_def (P : Measure (X × Bool)) (h : X → ℝ) :
    risk P h = P.real {p : X × Bool | Real.sign (h p.1) ≠ labelVal p.2} :=
  rfl

/-- Classification risk is always nonnegative. -/
theorem risk_nonneg (P : Measure (X × Bool)) (h : X → ℝ) : 0 ≤ risk P h :=
  measureReal_nonneg

/-- Finite-sum formula for `risk P h` when `P` is finitely supported on `SX ×ˢ Finset.univ`. -/
theorem risk_eq_sum_of_isFinitelySupported [MeasurableSingletonClass X]
    {P : Measure (X × Bool)} [IsFiniteMeasure P] {SX : Finset X}
    (hSX : P ((SX ×ˢ (Finset.univ : Finset Bool) : Finset (X × Bool)) : Set (X × Bool))ᶜ = 0)
    (h : X → ℝ) :
    risk P h =
      ∑ x ∈ SX, ∑ y : Bool, if Real.sign (h x) ≠ labelVal y then P.real {(x, y)} else 0 := by
  rw [risk_def, IsFinitelySupported.measureReal_eq_sum hSX _, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  simp [Set.indicator_apply]

/-- Empirical risk formula $\mathcal{R}_{\mathcal{S}}(h) = \frac{1}{n} \sum_{i \in [n]}
\mathbf{1}\{\mathrm{sign}(h(\mathbf{x}^i)) \neq y^i\}$ on a training dataset `S`. -/
theorem risk_empiricalDist_eq [MeasurableSingletonClass X] {n : ℕ} [NeZero n]
    (S : Fin n → X × Bool) (h : X → ℝ) :
    risk (empiricalDist S) h =
      (n : ℝ)⁻¹ * ∑ i : Fin n, if Real.sign (h (S i).1) ≠ labelVal (S i).2 then 1 else 0 := by
  classical
  rw [risk_def, empiricalDist_real_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]

/-- A model `fStar : X → Set.Icc (-1 : ℝ) 1` is a *risk minimizer* with respect to `P` if it
minimizes `risk P` over all models `f : X → Set.Icc (-1 : ℝ) 1`. -/
def IsRiskMinimizer (P : Measure (X × Bool)) (fStar : X → Set.Icc (-1 : ℝ) 1) : Prop :=
  ∀ f : X → Set.Icc (-1 : ℝ) 1, risk P (fun x ↦ (fStar x : ℝ)) ≤ risk P (fun x ↦ (f x : ℝ))

/-- Definitional unfolding of `IsRiskMinimizer`. -/
lemma isRiskMinimizer_def (P : Measure (X × Bool)) (fStar : X → Set.Icc (-1 : ℝ) 1) :
    IsRiskMinimizer P fStar ↔
      ∀ f : X → Set.Icc (-1 : ℝ) 1, risk P (fun x ↦ (fStar x : ℝ)) ≤ risk P (fun x ↦ (f x : ℝ)) :=
  Iff.rfl

/-- Canonical Bayes classifier $f^*_P : X \to [-1, 1]$ assigning $+1$ when
$P(\{(x, -1)\}) \le P(\{(x, +1)\})$ and $-1$ otherwise. -/
noncomputable def bayesRiskMinimizer (P : Measure (X × Bool)) : X → Set.Icc (-1 : ℝ) 1 :=
  fun x ↦ if P.real {(x, false)} ≤ P.real {(x, true)}
    then ⟨1, by norm_num⟩ else ⟨-1, by norm_num⟩

/-- Definitional unfolding of `bayesRiskMinimizer`. -/
lemma bayesRiskMinimizer_def (P : Measure (X × Bool)) (x : X) :
    bayesRiskMinimizer P x =
      if P.real {(x, false)} ≤ P.real {(x, true)}
      then ⟨1, by norm_num⟩ else ⟨-1, by norm_num⟩ :=
  rfl

/-- Evaluation of `(bayesRiskMinimizer P x : ℝ)` when positive class probability is at least the
negative class probability. -/
@[simp]
lemma bayesRiskMinimizer_coe_of_le {P : Measure (X × Bool)} {x : X}
    (h : P.real {(x, false)} ≤ P.real {(x, true)}) :
    (bayesRiskMinimizer P x : ℝ) = 1 := by
  simp [bayesRiskMinimizer, h]

/-- Evaluation of `(bayesRiskMinimizer P x : ℝ)` when negative class probability strictly exceeds
positive class probability. -/
@[simp]
lemma bayesRiskMinimizer_coe_of_lt {P : Measure (X × Bool)} {x : X}
    (h : P.real {(x, true)} < P.real {(x, false)}) :
    (bayesRiskMinimizer P x : ℝ) = -1 := by
  simp [bayesRiskMinimizer, not_le.mpr h]

/-- `bayesRiskMinimizer P` is a global risk minimizer over all `[-1, 1]`-valued models for any
finitely supported finite measure `P`. -/
theorem isRiskMinimizer_bayesRiskMinimizer [MeasurableSingletonClass X]
    (P : Measure (X × Bool)) [IsFiniteMeasure P] (hP : IsFinitelySupported P) :
    IsRiskMinimizer P (bayesRiskMinimizer P) := by
  classical
  obtain ⟨S, hS⟩ := hP
  let SX : Finset X := S.image Prod.fst
  have hSX : P ((SX ×ˢ (Finset.univ : Finset Bool) : Finset (X × Bool)) : Set (X × Bool))ᶜ = 0 := by
    refine measure_mono_null (fun p hp ↦ ?_) hS
    intro hmem
    apply hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true]
    exact Finset.mem_image_of_mem Prod.fst hmem
  intro f
  rw [risk_eq_sum_of_isFinitelySupported hSX, risk_eq_sum_of_isFinitelySupported hSX]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  simp only [Fintype.sum_bool, labelVal_true, labelVal_false]
  have hpF : 0 ≤ P.real {(x, false)} := measureReal_nonneg
  have hneg1 : Real.sign (-1 : ℝ) = -1 := Real.sign_of_neg (by norm_num)
  have hpos_val :
      (if Real.sign (1 : ℝ) ≠ 1 then P.real {(x, true)} else 0) +
        (if Real.sign (1 : ℝ) ≠ -1 then P.real {(x, false)} else 0) = P.real {(x, false)} := by
    rw [Real.sign_one]
    have h1 : ¬ ((1 : ℝ) ≠ 1) := by norm_num
    have h2 : (1 : ℝ) ≠ -1 := by norm_num
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
      ite_eq_left_of_eq_true _ _ (eq_true h2), zero_add]
  have hneg_val :
      (if Real.sign (-1 : ℝ) ≠ 1 then P.real {(x, true)} else 0) +
        (if Real.sign (-1 : ℝ) ≠ -1 then P.real {(x, false)} else 0) = P.real {(x, true)} := by
    rw [hneg1]
    have h1 : (-1 : ℝ) ≠ 1 := by norm_num
    have h2 : ¬ ((-1 : ℝ) ≠ -1) := by norm_num
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
      ite_eq_right_of_eq_false _ _ (eq_false h2), add_zero]
  have hleft :
      (if Real.sign (bayesRiskMinimizer P x : ℝ) ≠ 1 then P.real {(x, true)} else 0) +
        (if Real.sign (bayesRiskMinimizer P x : ℝ) ≠ -1 then P.real {(x, false)} else 0) =
      min (P.real {(x, true)}) (P.real {(x, false)}) := by
    by_cases hle : P.real {(x, false)} ≤ P.real {(x, true)}
    · have hb : (bayesRiskMinimizer P x : ℝ) = 1 := by
        simp [bayesRiskMinimizer, hle]
      rw [hb, hpos_val, min_eq_right hle]
    · have hb : (bayesRiskMinimizer P x : ℝ) = -1 := by
        simp [bayesRiskMinimizer, hle]
      rw [hb, hneg_val, min_eq_left (lt_of_not_ge hle).le]
  rw [hleft]
  rcases lt_trichotomy (f x : ℝ) 0 with hr | hr | hr
  · rw [Real.sign_of_neg hr]
    have h1 : (-1 : ℝ) ≠ 1 := by norm_num
    have h2 : ¬ ((-1 : ℝ) ≠ -1) := by norm_num
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
      ite_eq_right_of_eq_false _ _ (eq_false h2), add_zero]
    exact min_le_left _ _
  · rw [hr, Real.sign_zero]
    have h1 : (0 : ℝ) ≠ 1 := by norm_num
    have h2 : (0 : ℝ) ≠ -1 := by norm_num
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right hpF)
  · rw [Real.sign_of_pos hr]
    have h1 : ¬ ((1 : ℝ) ≠ 1) := by norm_num
    have h2 : (1 : ℝ) ≠ -1 := by norm_num
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
      ite_eq_left_of_eq_true _ _ (eq_true h2), zero_add]
    exact min_le_right _ _

/-- Every finitely supported finite measure admits a risk minimizer in `X → Set.Icc (-1 : ℝ) 1`. -/
theorem exists_isRiskMinimizer [MeasurableSingletonClass X]
    (P : Measure (X × Bool)) [IsFiniteMeasure P] (hP : IsFinitelySupported P) :
    ∃ fStar : X → Set.Icc (-1 : ℝ) 1, IsRiskMinimizer P fStar :=
  ⟨bayesRiskMinimizer P, isRiskMinimizer_bayesRiskMinimizer P hP⟩

/-- A distribution `P` on `X × Bool` is *noiseless* if and only if the conditional Shannon entropy
$H_P(Y \mid X)$ vanishes. -/
noncomputable def IsNoiseless (P : Measure (X × Bool)) : Prop :=
  condEntropyRVSupport (Prod.snd : X × Bool → Bool) Prod.fst P = 0

/-- Definitional unfolding of `IsNoiseless`. -/
lemma isNoiseless_def (P : Measure (X × Bool)) :
    IsNoiseless P ↔ condEntropyRVSupport (Prod.snd : X × Bool → Bool) Prod.fst P = 0 :=
  Iff.rfl

end RiskAndNoiselessness

section CompressionAndMargin

variable {X : Type*} [MeasurableSpace X]

/-- A model `f : X → Set.Icc (-1 : ℝ) 1` is *lossless* with respect to `P` if and only if
$I_P(F; Y) = I_P(Y; X)$ where $F = f(X)$. -/
noncomputable def IsLossless (P : Measure (X × Bool)) (f : X → Set.Icc (-1 : ℝ) 1) : Prop :=
  mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.snd P =
    mutualInfoRV (Prod.fst : X × Bool → X) Prod.snd P

/-- Definitional unfolding of `IsLossless`. -/
lemma isLossless_def (P : Measure (X × Bool)) (f : X → Set.Icc (-1 : ℝ) 1) :
    IsLossless P f ↔
      mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.snd P =
        mutualInfoRV (Prod.fst : X × Bool → X) Prod.snd P :=
  Iff.rfl

/-- A model `f : X → Set.Icc (-1 : ℝ) 1` is a *maximal compressor* with respect to `P` if and
only if $I_P(F; X) = I_P(F; Y)$. -/
noncomputable def IsMaximalCompressor (P : Measure (X × Bool))
    (f : X → Set.Icc (-1 : ℝ) 1) : Prop :=
  mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.fst P =
    mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.snd P

/-- Definitional unfolding of `IsMaximalCompressor`. -/
lemma isMaximalCompressor_def (P : Measure (X × Bool)) (f : X → Set.Icc (-1 : ℝ) 1) :
    IsMaximalCompressor P f ↔
      mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.fst P =
        mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.snd P :=
  Iff.rfl

/-- A model `f : X → Set.Icc (-1 : ℝ) 1` is a *lossless maximal compressor (LMC)* with respect
to `P` if and only if it is both lossless and a maximal compressor with respect to `P`. -/
noncomputable def IsLMC (P : Measure (X × Bool)) (f : X → Set.Icc (-1 : ℝ) 1) : Prop :=
  IsLossless P f ∧ IsMaximalCompressor P f

/-- Definitional unfolding of `IsLMC`. -/
lemma isLMC_def (P : Measure (X × Bool)) (f : X → Set.Icc (-1 : ℝ) 1) :
    IsLMC P f ↔ IsLossless P f ∧ IsMaximalCompressor P f :=
  Iff.rfl

/-- Expected functional margin $\mathbb{E}_{(X, Y) \sim P}[Y \cdot h(X)]$ of a scoring function
`h : X → ℝ` with respect to `P`. -/
noncomputable def expectedMargin (P : Measure (X × Bool)) (h : X → ℝ) : ℝ :=
  ∫ p : X × Bool, labelVal p.2 * h p.1 ∂P

/-- Definitional unfolding of `expectedMargin`. -/
lemma expectedMargin_def (P : Measure (X × Bool)) (h : X → ℝ) :
    expectedMargin P h = ∫ p : X × Bool, labelVal p.2 * h p.1 ∂P :=
  rfl

/-- Finite-sum formula for `expectedMargin P h` when `P` is finitely supported on
`SX ×ˢ Finset.univ`. -/
theorem expectedMargin_eq_sum_of_isFinitelySupported [MeasurableSingletonClass X]
    {P : Measure (X × Bool)} [IsFiniteMeasure P] {SX : Finset X}
    (hSX : P ((SX ×ˢ (Finset.univ : Finset Bool) : Finset (X × Bool)) : Set (X × Bool))ᶜ = 0)
    (h : X → ℝ) :
    expectedMargin P h = ∑ x ∈ SX, ∑ y : Bool, P.real {(x, y)} * (labelVal y * h x) := by
  classical
  let g : X × Bool → ℝ := fun p ↦
    ∑ q ∈ SX ×ˢ (Finset.univ : Finset Bool),
      ({q} : Set (X × Bool)).indicator (fun _ ↦ labelVal q.2 * h q.1) p
  have hg_ae : (fun p : X × Bool ↦ labelVal p.2 * h p.1) =ᵐ[P] g := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun p hp ↦ ?_) hSX
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_product,
      Finset.mem_univ, and_true] at hp ⊢
    intro hpSX
    apply hp
    have hpMem : p ∈ SX ×ˢ (Finset.univ : Finset Bool) := Finset.mem_product.mpr ⟨hpSX,
      Finset.mem_univ p.2⟩
    have hterm : (∑ q ∈ SX ×ˢ (Finset.univ : Finset Bool),
        ({q} : Set (X × Bool)).indicator (fun _ ↦ labelVal q.2 * h q.1) p) =
        ∑ q ∈ SX ×ˢ (Finset.univ : Finset Bool),
          if q = p then labelVal q.2 * h q.1 else 0 := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hqp : q = p <;> simp [hqp]
    dsimp only [g]
    rw [hterm, Finset.sum_ite_eq' (SX ×ˢ Finset.univ) p (fun q ↦ labelVal q.2 * h q.1),
      ite_eq_left_of_eq_true _ _ (eq_true hpMem)]
  have hint : ∀ q ∈ SX ×ˢ (Finset.univ : Finset Bool),
      Integrable (({q} : Set (X × Bool)).indicator (fun _ ↦ labelVal q.2 * h q.1)) P := by
    intro q _
    exact (integrable_const (labelVal q.2 * h q.1)).indicator (measurableSet_singleton q)
  have hint_sum : ∀ s : Finset (X × Bool),
      (∀ q ∈ s, Integrable (({q} : Set (X × Bool)).indicator (fun _ ↦ labelVal q.2 * h q.1)) P) →
      Integrable (fun p : X × Bool ↦
        ∑ q ∈ s, ({q} : Set (X × Bool)).indicator (fun _ ↦ labelVal q.2 * h q.1) p) P ∧
      ∫ p : X × Bool,
        (∑ q ∈ s, ({q} : Set (X × Bool)).indicator (fun _ ↦ labelVal q.2 * h q.1) p) ∂P =
      ∑ q ∈ s,
        ∫ p : X × Bool, ({q} : Set (X × Bool)).indicator (fun _ ↦ labelVal q.2 * h q.1) p ∂P := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, integral_zero, and_true]
      exact integrable_zero _ _ _
    | @insert q s hqs ih =>
      have ih' := ih fun r hr ↦ hs r (Finset.mem_insert_of_mem hr)
      have hqint := hs q (Finset.mem_insert_self q s)
      simp_rw [Finset.sum_insert hqs]
      refine ⟨hqint.add ih'.1, ?_⟩
      rw [integral_add hqint ih'.1, ih'.2]
  rw [expectedMargin_def, integral_congr_ae hg_ae, (hint_sum _ hint).2]
  simp_rw [integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul, Measure.real]
  rw [Finset.sum_product]

/-- Average functional margin formula $\frac{1}{n} \sum_{i \in [n]} y^i h(\mathbf{x}^i)$ on a
training dataset `S`. -/
theorem expectedMargin_empiricalDist_eq [MeasurableSingletonClass X] {n : ℕ} [NeZero n]
    (S : Fin n → X × Bool) (h : X → ℝ) :
    expectedMargin (empiricalDist S) h =
      (n : ℝ)⁻¹ * ∑ i : Fin n, labelVal (S i).2 * h (S i).1 := by
  classical
  let SX : Finset X := Finset.univ.image (Prod.fst ∘ S)
  have hSX : (empiricalDist S)
      ((SX ×ˢ (Finset.univ : Finset Bool) : Finset (X × Bool)) : Set (X × Bool))ᶜ = 0 := by
    rw [empiricalDist_def,
      TauCeti.Probability.empiricalMeasureOfFintype_apply (SX ×ˢ Finset.univ).measurableSet.compl]
    have hsum : (∑ i : Fin n,
        ((SX ×ˢ (Finset.univ : Finset Bool) : Finset (X × Bool)) : Set (X × Bool))ᶜ.indicator
          (1 : X × Bool → ℝ≥0∞) (S i)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi :
          S i ∈ ((SX ×ˢ (Finset.univ : Finset Bool) : Finset (X × Bool)) : Set (X × Bool)) := by
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true]
        exact Finset.mem_image_of_mem (Prod.fst ∘ S) (Finset.mem_univ i)
      exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hi) _
    rw [hsum, mul_zero]
  rw [expectedMargin_eq_sum_of_isFinitelySupported hSX h]
  have hsing : ∀ (x : X) (y : Bool),
      (empiricalDist S).real {(x, y)} = (n : ℝ)⁻¹ * ∑ i : Fin n, if S i = (x, y) then 1 else 0 :=
    fun x y ↦ by
      rw [empiricalDist_real_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Set.indicator_apply]
  simp_rw [hsing]
  have hdist : ∀ (x : X) (y : Bool),
      ((n : ℝ)⁻¹ * ∑ i : Fin n, if S i = (x, y) then (1 : ℝ) else 0) * (labelVal y * h x) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, if S i = (x, y) then labelVal y * h x else 0 := by
    intro x y
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hdist, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  have hswap :
      (∑ y : Bool, ∑ x ∈ SX, ∑ i : Fin n, if S i = (x, y) then labelVal y * h x else 0) =
        ∑ y : Bool, ∑ i : Fin n, ∑ x ∈ SX, if S i = (x, y) then labelVal y * h x else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hiSX : (S i).1 ∈ SX := Finset.mem_image_of_mem (Prod.fst ∘ S) (Finset.mem_univ i)
  have hinner : ∀ x : X,
      (∑ y : Bool, if S i = (x, y) then labelVal y * h x else 0) =
        if (S i).1 = x then labelVal (S i).2 * h x else 0 := by
    intro x
    rcases hSi : S i with ⟨xi, yi⟩
    by_cases hxi : xi = x
    · subst hxi
      simp only [Fintype.sum_bool, Prod.mk.injEq, true_and]
      cases yi
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      · simp only [Bool.true_eq_false, ↓reduceIte, add_zero]
    · simp only [Fintype.sum_bool]
      have hf : (xi, yi) ≠ (x, false) := fun h ↦ hxi (congrArg Prod.fst h)
      have ht : (xi, yi) ≠ (x, true) := fun h ↦ hxi (congrArg Prod.fst h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hf), ite_eq_right_of_eq_false _ _ (eq_false ht),
        ite_eq_right_of_eq_false _ _ (eq_false hxi), add_zero]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun x _ ↦ hinner x]
  have hterm : (∑ x ∈ SX, if (S i).1 = x then labelVal (S i).2 * h x else 0) =
      ∑ x ∈ SX, if x = (S i).1 then labelVal (S i).2 * h x else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : (S i).1 = x
    · subst hx
      rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hx),
        ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hx))]
  rw [hterm, Finset.sum_ite_eq' SX (S i).1 (fun x ↦ labelVal (S i).2 * h x),
    ite_eq_left_of_eq_true _ _ (eq_true hiSX)]

/-- A real-valued scoring function `h : X → ℝ` is a *margin maximizer* with respect to `P` if it
takes normalized scores in `[-1, 1]` on the support of `P.fst` and maximizes `expectedMargin P`
among all `[-1, 1]`-valued models. -/
def IsMarginMaximizer (P : Measure (X × Bool)) (h : X → ℝ) : Prop :=
  (∀ x : X, P.fst {x} ≠ 0 → h x ∈ Set.Icc (-1 : ℝ) 1) ∧
    ∀ h' : X → Set.Icc (-1 : ℝ) 1, expectedMargin P (fun x ↦ (h' x : ℝ)) ≤ expectedMargin P h

/-- Definitional unfolding of `IsMarginMaximizer`. -/
lemma isMarginMaximizer_def (P : Measure (X × Bool)) (h : X → ℝ) :
    IsMarginMaximizer P h ↔
      (∀ x : X, P.fst {x} ≠ 0 → h x ∈ Set.Icc (-1 : ℝ) 1) ∧
        ∀ h' : X → Set.Icc (-1 : ℝ) 1,
          expectedMargin P (fun x ↦ (h' x : ℝ)) ≤ expectedMargin P h :=
  Iff.rfl

end CompressionAndMargin

end Papers.arxiv_2001_10318
