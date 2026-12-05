module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Vaškevičius, Nikita Zhivotovskiy,
   "Suboptimality of constrained least squares and improvements via non-linear predictors",
   arXiv:2009.09304v2 (https://arxiv.org/abs/2009.09304; DOI: 10.3150/22-bej1465; preprint
   2020, rev. 2021; Bernoulli 29(1), 473–495, 2023). Original paper copyright (c) 2020–2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MatrixBernstein.Classic
public import Papers.arxiv_2009_09304.SparseGram
public import Papers.arxiv_2009_09304.SpectralPerturbation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Simultaneous Quadratic-Form Concentration Bounds for Constrained Least Squares

This module proves in Lean 4 under standard Lean axioms the simultaneous high-probability bounds
on the sparse Gram matrix `A = ∑ i ∈ I, X_i X_iᵀ` and centered counts noise vector `ζ` for i.i.d.
samples drawn from `badDistMeasure d` (`arXiv:2009.09304v2`, Section 4.2 and Appendix D.3):

1. **Latent Bernoulli–Uniform product coupling and conditional concentration**:
   Under the product measure
   `(Measure.pi fun _ : Fin n ↦ Ber(true, false, sparseWeight d)).prod
     (Measure.pi fun _ : Fin n ↦ uniformSparseSupport d)`,
   Chebyshev's inequality controls `|I|` around `n d^{-1/2}`, a pair-intersection second-moment
   expansion controls `‖ζ‖²` around `|I| √d`, Matrix Chernoff lower and upper eigenvalue tails
   control `A.lambdaMin` and `(P_⊥ A P_⊥).lambdaMax`, and Classic Matrix Bernstein controls
   `‖A - |I| • E₁‖ ≤ |I| d^{-3/2}`.
2. **Simultaneous high-probability quadratic-form bounds**:
   `QuadraticFormsGoodEvent`, `measurableSet_quadraticFormsGoodEvent`,
   `bounds_on_quadratic_forms_pi`, `bounds_on_quadratic_forms_covariates`, and
   `bounds_on_quadratic_forms` establish all six properties simultaneously with probability at
   least `1 / 2` for `IsSquare d`, `256 ≤ d`, and `256 * (d : ℝ) ^ 3 * Real.log (d : ℝ) ≤ (n : ℝ)`,
   together with a concrete non-vacuity witness `exists_quadraticFormsGoodEvent_256`.

## Main declarations

* `Papers.arxiv_2009_09304.norm_sq_centeredCountsVec_eq_offDiag`
* `Papers.arxiv_2009_09304.QuadraticFormsGoodEvent`,
  `Papers.arxiv_2009_09304.quadraticFormsGoodEvent_def`,
  `Papers.arxiv_2009_09304.measurableSet_quadraticFormsGoodEvent`
* `Papers.arxiv_2009_09304.bounds_on_quadratic_forms_pi`,
  `Papers.arxiv_2009_09304.bounds_on_quadratic_forms_covariates`,
  `Papers.arxiv_2009_09304.bounds_on_quadratic_forms`,
  `Papers.arxiv_2009_09304.exists_quadraticFormsGoodEvent_256`

## Source correspondence

* `main.tex` (`arXiv:2009.09304v2`):
  - Section 4.2, Lemma 4.3 (lines 983–1010) and Appendix D.3 (Proof of Lemma 4.3,
    lines 1476–1715).
-/

public section

noncomputable section

open Finset InnerProductSpace MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace unitInterval

namespace Papers.arxiv_2009_09304

/-! ### 1. Latent Product Coupling and Conditional Concentration Bounds -/

section LatentConcentration

private lemma mulVec_vecMulVec_self_sc {d : ℕ} (v x : Fin d → ℝ) :
    Matrix.vecMulVec v v *ᵥ x = (v ⬝ᵥ x) • v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integral_pi_eval {α E : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] {μ : Measure α} [IsProbabilityMeasure μ] (i : ι) (f : α → E) :
    ∫ ω : ι → α, f (ω i) ∂(Measure.pi fun _ : ι ↦ μ) = ∫ x : α, f x ∂μ :=
  ((measurePreserving_eval (α := fun _ : ι ↦ α) (fun _ ↦ μ) i).hasLaw).integral_comp (f := f)
    (Integrable.of_finite (f := f) (μ := μ)).aestronglyMeasurable

private lemma iIndepFun_pi_coord {α β : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] {n : ℕ} {μ : Measure α} [IsProbabilityMeasure μ] (f : α → β) :
    iIndepFun (fun (i : Fin n) (ω : Fin n → α) ↦ f (ω i)) (Measure.pi fun _ : Fin n ↦ μ) :=
  iIndepFun_pi (Ω := fun _ : Fin n ↦ α) (𝓧 := fun _ : Fin n ↦ β)
    (X := fun _ x ↦ f x) fun _ ↦ Measurable.of_discrete.aemeasurable

/-- Deterministic expansion of `‖centeredCountsVec d n X‖ ^ 2` when every active covariate `X i`
(`i ∈ sparseIndexSet d n X`) equals `sparseCovariate d (S i)` with `S i ∈ sparseSubsets d`:
`‖ζ‖ ^ 2 = |I| * (√d - 1) + ∑ p ∈ I.offDiag, (#(S p.1 ∩ S p.2) - 1)`. -/
lemma norm_sq_centeredCountsVec_eq_offDiag {d n : ℕ} (hd : IsSquare d) (hd1 : 1 ≤ d)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {S : Fin n → Finset (Fin d)}
    (hX : ∀ i ∈ sparseIndexSet d n X, S i ∈ sparseSubsets d ∧ X i = sparseCovariate d (S i)) :
    ‖centeredCountsVec d n X‖ ^ 2 =
      ((sparseIndexSet d n X).card : ℝ) * (Real.sqrt (d : ℝ) - 1) +
        ∑ p ∈ (sparseIndexSet d n X).offDiag, ((#(S p.1 ∩ S p.2) : ℝ) - 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  set idxSet := sparseIndexSet d n X
  let η : Fin n → Fin d → ℝ := fun i j ↦
    (if j ∈ S i then (1 : ℝ) else 0) - (Real.sqrt (d : ℝ))⁻¹
  have hcoord : ∀ j : Fin d, (centeredCountsVec d n X).ofLp j = ∑ i ∈ idxSet, η i j := fun j ↦ by
    rw [centeredCountsVec_apply, countsVec_apply, sparseGramMatrix_def, Matrix.sum_apply,
      Finset.sum_mul]
    have hv : (∑ i ∈ idxSet, Matrix.vecMulVec (X i).ofLp (X i).ofLp j j * Real.sqrt (d : ℝ)) =
        ∑ i ∈ idxSet, if j ∈ S i then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(hX i hi).2, Matrix.vecMulVec_apply, sparseCovariate_apply]
      by_cases hj : j ∈ S i
      · simp only [hj, ↓reduceIte, ← sq, inv_pow, Real.sq_sqrt hsqrt_pos.le,
          inv_mul_cancel₀ hsqrt_pos.ne']
      · simp [hj]
    rw [hv]
    simp only [η, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rfl
  have hnorm : ‖centeredCountsVec d n X‖ ^ 2 = ∑ j : Fin d, (∑ i ∈ idxSet, η i j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hcoord j, sq]
  rw [hnorm]
  have hsq_sum : ∀ j : Fin d, (∑ i ∈ idxSet, η i j) ^ 2 =
      (∑ i ∈ idxSet, η i j ^ 2) + ∑ p ∈ idxSet.offDiag, η p.1 j * η p.2 j := fun j ↦ by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.diag_union_offDiag idxSet,
      Finset.sum_union (Finset.disjoint_diag_offDiag idxSet)]
    congr 1
    exact Finset.sum_bij (fun p _ ↦ p.1) (fun _ hp ↦ (Finset.mem_diag.mp hp).1)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ Prod.ext heq (by
        rw [← (Finset.mem_diag.mp hp₁).2, ← (Finset.mem_diag.mp hp₂).2, heq]))
      (fun i hi ↦ ⟨(i, i), Finset.mem_diag.mpr ⟨hi, rfl⟩, rfl⟩)
      (fun p hp ↦ by rw [(Finset.mem_diag.mp hp).2, sq])
  simp_rw [hsq_sum]
  rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  congr 1
  · have hdiag_i : ∀ i ∈ idxSet, (∑ j : Fin d, η i j ^ 2) = Real.sqrt (d : ℝ) - 1 := fun i hi ↦ by
      have hcardS : (#(S i) : ℝ) = Real.sqrt (d : ℝ) := by
        rw [mem_sparseSubsets.mp (hX i hi).1, real_sqrt_eq_nat_sqrt hd]
      have hpt : ∀ j : Fin d, η i j ^ 2 =
          (if j ∈ S i then (1 : ℝ) else 0) -
            2 * (Real.sqrt (d : ℝ))⁻¹ * (if j ∈ S i then (1 : ℝ) else 0) + (d : ℝ)⁻¹ :=
        fun j ↦ by
          simp only [η]
          by_cases hj : j ∈ S i
          · simp [hj, sub_sq, inv_pow, Real.sq_sqrt hd_pos.le]
          · simp [hj, inv_pow, Real.sq_sqrt hd_pos.le]
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcardS,
        mul_inv_cancel₀ hd_pos.ne']
      field_simp [hsqrt_pos.ne']; ring
    rw [Finset.sum_congr rfl hdiag_i, Finset.sum_const, nsmul_eq_mul]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    rcases Finset.mem_offDiag.mp hp with ⟨hp1, hp2, _⟩
    have hc1 : (#(S p.1) : ℝ) = Real.sqrt (d : ℝ) := by
      rw [mem_sparseSubsets.mp (hX p.1 hp1).1, real_sqrt_eq_nat_sqrt hd]
    have hc2 : (#(S p.2) : ℝ) = Real.sqrt (d : ℝ) := by
      rw [mem_sparseSubsets.mp (hX p.2 hp2).1, real_sqrt_eq_nat_sqrt hd]
    have hpt : ∀ j : Fin d, η p.1 j * η p.2 j =
        (if j ∈ S p.1 ∩ S p.2 then (1 : ℝ) else 0) -
          (Real.sqrt (d : ℝ))⁻¹ * (if j ∈ S p.1 then (1 : ℝ) else 0) -
          (Real.sqrt (d : ℝ))⁻¹ * (if j ∈ S p.2 then (1 : ℝ) else 0) + (d : ℝ)⁻¹ := fun j ↦ by
      simp only [η, Finset.mem_inter]
      have hsq : (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (d : ℝ))⁻¹ = (d : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hd_pos.le]
      by_cases h1j : j ∈ S p.1 <;> by_cases h2j : j ∈ S p.2 <;>
        simp [h1j, h2j] <;> linarith
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul,
      mul_one, mul_one, mul_one, hc1, hc2, inv_mul_cancel₀ hsqrt_pos.ne',
      mul_inv_cancel₀ hd_pos.ne']
    ring

private def bernoulliPiMeasure (d n : ℕ) : Measure (Fin n → Bool) :=
  Measure.pi fun _ : Fin n ↦ Ber(true, false, sparseWeight d)

private instance isProbabilityMeasure_bernoulliPiMeasure (d n : ℕ) :
    IsProbabilityMeasure (bernoulliPiMeasure d n) := by
  unfold bernoulliPiMeasure; infer_instance

private def uniformSupportPiMeasure (d n : ℕ) : Measure (Fin n → SparseSupport d) :=
  Measure.pi fun _ : Fin n ↦ uniformSparseSupport d

private instance isProbabilityMeasure_uniformSupportPiMeasure (d n : ℕ) :
    IsProbabilityMeasure (uniformSupportPiMeasure d n) := by
  unfold uniformSupportPiMeasure; infer_instance

private def activeBoolSet (n : ℕ) (b : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ b i = true

private def latentSampleVec (d n : ℕ) (ω : (Fin n → Bool) × (Fin n → SparseSupport d)) :
    Fin n → EuclideanSpace ℝ (Fin d) × ℝ :=
  fun i ↦ latentSamplePair d (ω.1 i, ω.2 i)

private def latentCovariateVec (d n : ℕ) (b : Fin n → Bool) (u : Fin n → SparseSupport d) :
    Fin n → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ (latentSamplePair d (b i, u i)).1

private lemma measurePreserving_latentSampleVec (d n : ℕ) :
    MeasurePreserving (latentSampleVec d n)
      ((bernoulliPiMeasure d n).prod (uniformSupportPiMeasure d n))
      (Measure.pi fun _ : Fin n ↦ badDistMeasure d) := by
  have h1 := (measurePreserving_arrowProdEquivProdArrow Bool (SparseSupport d) (Fin n)
    (fun _ ↦ Ber(true, false, sparseWeight d)) (fun _ ↦ uniformSparseSupport d)).symm
  have h2 := measurePreserving_pi
    (fun _ : Fin n ↦ (Ber(true, false, sparseWeight d)).prod (uniformSparseSupport d))
    (fun _ : Fin n ↦ badDistMeasure d)
    (fun _ ↦ (hasLaw_latentSamplePair_badDistMeasure d).measurePreserving Measurable.of_discrete)
  exact h2.comp h1

private lemma sparseIndexSet_latentCovariateVec {d n : ℕ} (hd : IsSquare d) (hd4 : 4 ≤ d)
    (b : Fin n → Bool) (u : Fin n → SparseSupport d) :
    sparseIndexSet d n (latentCovariateVec d n b u) = activeBoolSet n b := by
  ext i
  simp only [mem_sparseIndexSet, activeBoolSet, Finset.mem_filter_univ, latentCovariateVec]
  cases hb : b i
  · simp
  · simp only [latentSamplePair_true, sparsePoint_fst, ne_eq, iff_true]
    exact sparseCovariate_ne_dense hd hd4 (mem_sparseSubsets.mpr (u i).card_eq)

private lemma sparseGramMatrix_latentCovariateVec {d n : ℕ} (hd : IsSquare d) (hd4 : 4 ≤ d)
    (b : Fin n → Bool) (u : Fin n → SparseSupport d) :
    sparseGramMatrix d n (latentCovariateVec d n b u) =
      ∑ i ∈ activeBoolSet n b,
        Matrix.vecMulVec (sparseCovariate d (u i).support).ofLp
          (sparseCovariate d (u i).support).ofLp := by
  rw [sparseGramMatrix_def, sparseIndexSet_latentCovariateVec hd hd4 b u]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hb : b i = true := (Finset.mem_filter_univ i).mp hi
  simp [latentCovariateVec, hb]

/-- Chebyshev concentration bound for `|activeBoolSet n b|` around `n * d^{-1/2}` under
`bernoulliPiMeasure d n`. -/
private lemma bernoulliPiMeasure_bad_card_le {d n : ℕ} (hd1 : 1 ≤ d) (hn_pos : 0 < n) :
    (bernoulliPiMeasure d n).real
      {b : Fin n → Bool |
        ¬ ((1 / 2 : ℝ) * (n : ℝ) * (Real.sqrt (d : ℝ))⁻¹ ≤ ((activeBoolSet n b).card : ℝ) ∧
          ((activeBoolSet n b).card : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ) * (Real.sqrt (d : ℝ))⁻¹)} ≤
      4 * Real.sqrt (d : ℝ) / (n : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hn_pos' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  let g : Bool → ℝ := fun x ↦ if x then 1 else 0
  let Y : (Fin n → Bool) → ℝ := ∑ i : Fin n, fun b ↦ g (b i)
  have hY_eq : ∀ b : Fin n → Bool, Y b = ((activeBoolSet n b).card : ℝ) := fun b ↦ by
    simp only [Y, Finset.sum_apply, g, activeBoolSet, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  have hg_int : ∫ x, g x ∂Ber(true, false, sparseWeight d) = (Real.sqrt (d : ℝ))⁻¹ := by
    rw [bernoulliMeasure_def, integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac, integral_dirac]
    simp [g, NNReal.smul_def]
  have hg_var : Var[g; Ber(true, false, sparseWeight d)] ≤ (Real.sqrt (d : ℝ))⁻¹ := by
    have hv := variance_le_sub_mul_sub (μ := Ber(true, false, sparseWeight d))
      (a := 0) (b := 1) (X := g)
      (Filter.Eventually.of_forall fun x : Bool ↦ by cases x <;> simp [g])
      Measurable.of_discrete.aemeasurable
    rw [hg_int, sub_zero] at hv
    have hle1 : 1 - (Real.sqrt (d : ℝ))⁻¹ ≤ 1 := sub_le_self 1 (by positivity)
    exact hv.trans (by nlinarith)
  have hY_mean : ∫ b, Y b ∂bernoulliPiMeasure d n = (n : ℝ) * (Real.sqrt (d : ℝ))⁻¹ := by
    have hY_fn : Y = fun b : Fin n → Bool ↦ ∑ i : Fin n, g (b i) := by ext b; simp [Y]
    rw [hY_fn, bernoulliPiMeasure, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    simp_rw [integral_pi_eval _ g, hg_int]
    simp
  have hY_var : Var[Y; bernoulliPiMeasure d n] ≤ (n : ℝ) * (Real.sqrt (d : ℝ))⁻¹ := by
    have hv := variance_sum_pi (μ := fun _ : Fin n ↦ Ber(true, false, sparseWeight d))
      (X := fun _ ↦ g) (fun _ ↦ MemLp.of_discrete)
    change Var[Y; bernoulliPiMeasure d n] = _ at hv
    rw [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hg_var (Nat.cast_nonneg n)
  set c : ℝ := (1 / 2 : ℝ) * (n : ℝ) * (Real.sqrt (d : ℝ))⁻¹
  have hc_pos : 0 < c := by positivity
  have hsub : {b : Fin n → Bool |
        ¬ ((1 / 2 : ℝ) * (n : ℝ) * (Real.sqrt (d : ℝ))⁻¹ ≤ ((activeBoolSet n b).card : ℝ) ∧
          ((activeBoolSet n b).card : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ) * (Real.sqrt (d : ℝ))⁻¹)} ⊆
      {b : Fin n → Bool | c ≤ |Y b - ∫ b', Y b' ∂bernoulliPiMeasure d n|} := by
    intro b hb
    rw [Set.mem_ofPred_eq] at hb ⊢
    rw [← hY_eq b] at hb
    rw [hY_mean]
    have hc_eq : (1 / 2 : ℝ) * (n : ℝ) * (Real.sqrt (d : ℝ))⁻¹ = c := rfl
    have hc3_eq : (3 / 2 : ℝ) * (n : ℝ) * (Real.sqrt (d : ℝ))⁻¹ = 3 * c := by
      simp only [c]; ring
    have hc2_eq : (n : ℝ) * (Real.sqrt (d : ℝ))⁻¹ = 2 * c := by simp only [c]; ring
    rw [hc_eq, hc3_eq] at hb
    rw [hc2_eq]
    rcases not_and_or.mp hb with h1 | h2
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  have hcheb := meas_ge_le_variance_div_sq (μ := bernoulliPiMeasure d n)
    (X := Y) MemLp.of_discrete hc_pos
  have hreal : (bernoulliPiMeasure d n).real
      {b | c ≤ |Y b - ∫ b', Y b' ∂bernoulliPiMeasure d n|} ≤
      Var[Y; bernoulliPiMeasure d n] / c ^ 2 := by
    rw [Measure.real]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans
      (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg c))).le
  refine (measureReal_mono hsub).trans (hreal.trans ?_)
  calc Var[Y; bernoulliPiMeasure d n] / c ^ 2
      ≤ ((n : ℝ) * (Real.sqrt (d : ℝ))⁻¹) / c ^ 2 :=
        div_le_div_of_nonneg_right hY_var (sq_nonneg c)
    _ = 4 * Real.sqrt (d : ℝ) / (n : ℝ) := by
        simp only [c]
        field_simp [hn_pos'.ne', hsqrt_pos.ne']
        ring

private def pairCenteredInter (d n : ℕ) (p : Fin n × Fin n)
    (u : Fin n → SparseSupport d) : ℝ :=
  (#((u p.1).support ∩ (u p.2).support) : ℝ) - 1

private lemma integral_pairCenteredInter_sq_le {d n : ℕ} (hd : IsSquare d) (hd4 : 4 ≤ d)
    {p : Fin n × Fin n} (hp : p.1 ≠ p.2) :
    ∫ u, (pairCenteredInter d n p u) ^ 2 ∂uniformSupportPiMeasure d n ≤ 1 := by
  have hind : ((fun u : Fin n → SparseSupport d ↦ u p.1) ⟂ᵢ[uniformSupportPiMeasure d n]
      (fun u ↦ u p.2)) :=
    (iIndepFun_pi_coord (n := n) (μ := uniformSparseSupport d) id).indepFun hp
  have hlaw1 : HasLaw (fun u : Fin n → SparseSupport d ↦ u p.1)
      (uniformSparseSupport d) (uniformSupportPiMeasure d n) :=
    (measurePreserving_eval (α := fun _ : Fin n ↦ SparseSupport d)
      (fun _ ↦ uniformSparseSupport d) p.1).hasLaw
  have hlaw2 : HasLaw (fun u : Fin n → SparseSupport d ↦ u p.2)
      (uniformSparseSupport d) (uniformSupportPiMeasure d n) :=
    (measurePreserving_eval (α := fun _ : Fin n ↦ SparseSupport d)
      (fun _ ↦ uniformSparseSupport d) p.2).hasLaw
  have hprod := (indepFun_iff_hasLaw_prodMk_prod hlaw1 hlaw2).mp hind
  let g : SparseSupport d × SparseSupport d → ℝ := fun v ↦
    ((#(v.1.support ∩ v.2.support) : ℝ) - 1) ^ 2
  have hcomp : ∫ u, (pairCenteredInter d n p u) ^ 2 ∂uniformSupportPiMeasure d n =
      ∫ v, g v ∂(uniformSparseSupport d).prod (uniformSparseSupport d) :=
    hprod.integral_comp (f := g) Measurable.of_discrete.aestronglyMeasurable
  rw [hcomp, integral_prod _ Integrable.of_finite]
  calc ∫ u₁, (∫ u₂, g (u₁, u₂) ∂uniformSparseSupport d) ∂uniformSparseSupport d
      ≤ ∫ _u₁, (1 : ℝ) ∂uniformSparseSupport d :=
        integral_mono Integrable.of_finite Integrable.of_finite fun u₁ ↦
          integral_uniformSparseSupport_card_inter_sub_one_sq_le hd hd4 u₁
    _ = 1 := by rw [integral_const, probReal_univ, one_smul]

private lemma integral_pairCenteredInter_mul_eq_zero_of_ne {d n : ℕ} (hd : IsSquare d)
    (hd1 : 1 ≤ d) {p q : Fin n × Fin n} (hq1 : q.1 ≠ p.1) (hq2 : q.1 ≠ p.2) (hq12 : q.1 ≠ q.2) :
    ∫ u, pairCenteredInter d n p u * pairCenteredInter d n q u
      ∂uniformSupportPiMeasure d n = 0 := by
  classical
  let mp := (measurePreserving_piEquivPiSubtypeProd
    (α := fun _ : Fin n ↦ SparseSupport d)
    (fun _ : Fin n ↦ uniformSparseSupport d) (· = q.1)).symm
  let e := (MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : Fin n ↦ SparseSupport d) (· = q.1)).symm
  let F : (Fin n → SparseSupport d) → ℝ := fun u ↦
    pairCenteredInter d n p u * pairCenteredInter d n q u
  have h_eq := mp.hasLaw.integral_comp (f := F) Measurable.of_discrete.aestronglyMeasurable
  change ∫ u, F u ∂uniformSupportPiMeasure d n = 0
  rw [uniformSupportPiMeasure, ← h_eq, Function.comp_def, integral_prod_symm _ Integrable.of_finite]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun u₂ ↦ ?_)
  let c : ℝ := (#((u₂ ⟨p.1, hq1.symm⟩).support ∩ (u₂ ⟨p.2, hq2.symm⟩).support) : ℝ) - 1
  have hfactor : (fun u₁ ↦ F (e (u₁, u₂))) =
      fun u₁ ↦ c * ((#((u₂ ⟨q.2, hq12.symm⟩).support ∩ (u₁ ⟨q.1, rfl⟩).support) : ℝ) - 1) := by
    ext u₁
    have he_p1 : e (u₁, u₂) p.1 = u₂ ⟨p.1, hq1.symm⟩ := by simp [e, hq1.symm]
    have he_p2 : e (u₁, u₂) p.2 = u₂ ⟨p.2, hq2.symm⟩ := by simp [e, hq2.symm]
    have he_q1 : e (u₁, u₂) q.1 = u₁ ⟨q.1, rfl⟩ := by simp [e]
    have he_q2 : e (u₁, u₂) q.2 = u₂ ⟨q.2, hq12.symm⟩ := by simp [e, hq12.symm]
    simp only [F, pairCenteredInter, he_p1, he_p2, he_q1, he_q2, c, Finset.inter_comm]
  dsimp only [Pi.zero_apply]
  change ∫ u₁, F (e (u₁, u₂)) ∂_ = 0
  rw [Subsingleton.elim (Subtype.fintype fun x : Fin n ↦ x = q.1) inferInstance,
    hfactor, integral_const_mul,
    integral_pi_eval (⟨q.1, rfl⟩ : {i : Fin n // i = q.1})
      (fun s : SparseSupport d ↦ ((#((u₂ ⟨q.2, hq12.symm⟩).support ∩ s.support) : ℝ) - 1)),
    integral_uniformSparseSupport_card_inter_sub_one hd hd1, mul_zero]

/-- Conditional concentration of `∑ p ∈ (activeBoolSet n b).offDiag, pairCenteredInter d n p u`
under `uniformSupportPiMeasure d n`: failure probability at most `1 / 16` when `256 ≤ d`. -/
private lemma uniformSupportPiMeasure_bad_zeta_le {d n : ℕ} (hd : IsSquare d) (hd256 : 256 ≤ d)
    {b : Fin n → Bool} (hm_pos : 1 ≤ (activeBoolSet n b).card) :
    let m : ℝ := ((activeBoolSet n b).card : ℝ)
    (uniformSupportPiMeasure d n).real
      {u : Fin n → SparseSupport d |
        (3 / 8 : ℝ) * m * Real.sqrt (d : ℝ) ≤
          |∑ p ∈ (activeBoolSet n b).offDiag, pairCenteredInter d n p u|} ≤ 1 / 16 := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hd4 : 4 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  intro m
  have hm_pos' : 0 < m := Nat.cast_pos.mpr (by omega)
  set s := activeBoolSet n b
  let W : (Fin n → SparseSupport d) → ℝ := fun u ↦ ∑ p ∈ s.offDiag, pairCenteredInter d n p u
  have hW2 : ∫ u, W u ^ 2 ∂uniformSupportPiMeasure d n ≤ 2 * m ^ 2 := by
    have hsq : (fun u ↦ W u ^ 2) = fun u ↦
        ∑ p ∈ s.offDiag, ∑ q ∈ s.offDiag,
          pairCenteredInter d n p u * pairCenteredInter d n q u := by
      ext u; simp only [W, sq, Finset.sum_mul_sum]
    rw [hsq, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    have hp_bound : ∀ p ∈ s.offDiag,
        ∫ u, (∑ q ∈ s.offDiag, pairCenteredInter d n p u * pairCenteredInter d n q u)
          ∂uniformSupportPiMeasure d n ≤ 2 := by
      intro p hp
      have hp_ne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
      let pairSet : Finset (Fin n × Fin n) := {p, p.swap}
      have hzero : ∀ q ∈ s.offDiag, q ∉ pairSet →
          ∫ u, pairCenteredInter d n p u * pairCenteredInter d n q u
            ∂uniformSupportPiMeasure d n = 0 := by
        intro q hq hq_not
        have hq_ne : q.1 ≠ q.2 := (Finset.mem_offDiag.mp hq).2.2
        simp only [pairSet, Finset.mem_insert, Finset.mem_singleton, not_or] at hq_not
        by_cases hq1 : q.1 ≠ p.1 ∧ q.1 ≠ p.2
        · exact integral_pairCenteredInter_mul_eq_zero_of_ne hd hd1 hq1.1 hq1.2 hq_ne
        · have hq1_or : q.1 = p.1 ∨ q.1 = p.2 := by tauto
          have hq2 : q.2 ≠ p.1 ∧ q.2 ≠ p.2 := by
            refine ⟨fun h21 ↦ ?_, fun h22 ↦ ?_⟩
            · rcases hq1_or with h11 | h12
              · exact hq_ne (h11.trans h21.symm)
              · exact hq_not.2 (Prod.ext h12 h21)
            · rcases hq1_or with h11 | h12
              · exact hq_not.1 (Prod.ext h11 h22)
              · exact hq_ne (h12.trans h22.symm)
          have hswap : ∀ u, pairCenteredInter d n q u = pairCenteredInter d n q.swap u :=
            fun u ↦ by simp [pairCenteredInter, Finset.inter_comm]
          simp_rw [hswap]
          exact integral_pairCenteredInter_mul_eq_zero_of_ne hd hd1 hq2.1 hq2.2 hq_ne.symm
      rw [← Finset.sum_filter_add_sum_filter_not s.offDiag (· ∈ pairSet)]
      have hnot_zero : (∑ q ∈ s.offDiag.filter (fun q ↦ ¬ q ∈ pairSet),
          ∫ u, pairCenteredInter d n p u * pairCenteredInter d n q u
            ∂uniformSupportPiMeasure d n) = 0 :=
        Finset.sum_eq_zero fun q hq ↦
          hzero q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
      rw [hnot_zero, add_zero]
      have hmem_le : ∀ q ∈ s.offDiag.filter (· ∈ pairSet),
          ∫ u, pairCenteredInter d n p u * pairCenteredInter d n q u
            ∂uniformSupportPiMeasure d n ≤ 1 := by
        intro q hq
        have hqp : q = p ∨ q = p.swap := by simpa [pairSet] using (Finset.mem_filter.mp hq).2
        have hprod_eq : (fun u ↦ pairCenteredInter d n p u * pairCenteredInter d n q u) =
            fun u ↦ (pairCenteredInter d n p u) ^ 2 := by
          ext u; rcases hqp with rfl | rfl <;> simp [pairCenteredInter, Finset.inter_comm, sq]
        rw [hprod_eq]
        exact integral_pairCenteredInter_sq_le hd hd4 hp_ne
      have hcard_le2 : (s.offDiag.filter (· ∈ pairSet)).card ≤ 2 :=
        (Finset.card_le_card fun _ hx ↦ (Finset.mem_filter.mp hx).2).trans
          ((Finset.card_insert_le p {p.swap}).trans (by simp))
      calc (∑ q ∈ s.offDiag.filter (· ∈ pairSet),
            ∫ u, pairCenteredInter d n p u * pairCenteredInter d n q u
              ∂uniformSupportPiMeasure d n)
          ≤ ∑ _q ∈ s.offDiag.filter (· ∈ pairSet), (1 : ℝ) := Finset.sum_le_sum hmem_le
        _ = ((s.offDiag.filter (· ∈ pairSet)).card : ℝ) := by simp
        _ ≤ 2 := by exact_mod_cast hcard_le2
    have hsub_off : s.offDiag ⊆ s ×ˢ s := fun _ hp ↦
      Finset.mem_product.mpr ⟨(Finset.mem_offDiag.mp hp).1, (Finset.mem_offDiag.mp hp).2.1⟩
    have hcard_off : (s.offDiag.card : ℝ) ≤ m ^ 2 := by
      have hc : s.offDiag.card ≤ s.card * s.card :=
        (Finset.card_le_card hsub_off).trans_eq (Finset.card_product s s)
      have hcR : (s.offDiag.card : ℝ) ≤ (s.card : ℝ) * (s.card : ℝ) := by exact_mod_cast hc
      simpa [sq] using hcR
    calc (∑ p ∈ s.offDiag, ∫ u, (∑ q ∈ s.offDiag,
            pairCenteredInter d n p u * pairCenteredInter d n q u) ∂uniformSupportPiMeasure d n)
        ≤ ∑ _p ∈ s.offDiag, (2 : ℝ) := Finset.sum_le_sum hp_bound
      _ = 2 * (s.offDiag.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ 2 * m ^ 2 := mul_le_mul_of_nonneg_left hcard_off (by norm_num)
  set t : ℝ := (3 / 8 : ℝ) * m * Real.sqrt (d : ℝ)
  have ht_pos : 0 < t := by positivity
  have hsub : {u : Fin n → SparseSupport d | t ≤ |W u|} ⊆ {u | t ^ 2 ≤ W u ^ 2} := by
    intro u hu
    rw [Set.mem_ofPred_eq] at hu ⊢
    rw [← sq_abs (W u)]
    exact pow_le_pow_left₀ ht_pos.le hu 2
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := uniformSupportPiMeasure d n)
    (Filter.Eventually.of_forall fun u ↦ sq_nonneg (W u)) Integrable.of_finite (t ^ 2)
  have hdiv : (uniformSupportPiMeasure d n).real {u | t ^ 2 ≤ W u ^ 2} ≤
      (2 * m ^ 2) / t ^ 2 :=
    (le_div_iff₀' (sq_pos_of_pos ht_pos)).mpr (hmarkov.trans hW2)
  refine (measureReal_mono hsub).trans (hdiv.trans ?_)
  have hval : (2 * m ^ 2) / t ^ 2 = (128 / 9 : ℝ) / (d : ℝ) := by
    simp only [t]
    field_simp [hm_pos'.ne', hd_pos.ne', (Real.sqrt_pos.mpr hd_pos).ne']
    rw [Real.sq_sqrt hd_pos.le]
    ring
  rw [hval, div_le_iff₀ hd_pos]
  have hd256R : (256 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd256
  linarith

private lemma exp_neg_two_mul_log {x : ℝ} (hx : 0 < x) :
    Real.exp (-2 * Real.log x) = (x ^ 2)⁻¹ := by
  have hlog : -2 * Real.log x = Real.log ((x ^ 2)⁻¹) := by
    rw [Real.log_inv, Real.log_pow]; push_cast; ring
  rw [hlog, Real.exp_log (by positivity)]

private lemma five_le_log_of_ge_256 {d : ℕ} (hd256 : 256 ≤ d) :
    (5 : ℝ) ≤ Real.log (d : ℝ) := by
  have hpow : (2 : ℝ) ^ 8 ≤ (d : ℝ) := by
    have h256 : (256 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd256
    linarith [show (2 : ℝ) ^ 8 = 256 by norm_num]
  have hle := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hle
  push_cast at hle
  linarith [Real.log_two_gt_d9]

/-- Matrix Chernoff lower-tail bound on
`(sparseGramMatrix d n (latentCovariateVec d n b u)).lambdaMin` under
`uniformSupportPiMeasure d n`. -/
private lemma uniformSupportPiMeasure_bad_lambdaMin_le {d n : ℕ} (hd : IsSquare d)
    (hd256 : 256 ≤ d) {b : Fin n → Bool}
    (hm_ge : 32 * (d : ℝ) * Real.log (d : ℝ) ≤ ((activeBoolSet n b).card : ℝ)) :
    (uniformSupportPiMeasure d n).real
      {u : Fin n → SparseSupport d |
        (sparseGramMatrix d n (latentCovariateVec d n b u)).lambdaMin ≤
          (4 * (d : ℝ))⁻¹ * ((activeBoolSet n b).card : ℝ)} ≤ 1 / 16 := by
  have hd1 : 1 ≤ d := by omega
  have hd4 : 4 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd1
  set s := activeBoolSet n b
  set m : ℝ := (s.card : ℝ)
  let M : SparseSupport d → Matrix (Fin d) (Fin d) ℝ := fun v ↦
    Matrix.vecMulVec (sparseCovariate d v.support).ofLp (sparseCovariate d v.support).ofLp
  let X : Fin n → (Fin n → SparseSupport d) → Matrix (Fin d) (Fin d) ℝ := fun i u ↦ M (u i)
  have hX_ind : iIndepFun X (uniformSupportPiMeasure d n) :=
    iIndepFun_pi_coord (n := n) (μ := uniformSparseSupport d) M
  have hX_psd : ∀ i ∈ s, ∀ᵐ u ∂uniformSupportPiMeasure d n, (X i u).PosSemidef := fun i _ ↦
    Filter.Eventually.of_forall fun u ↦
      Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (Matrix.isHermitian_iff_isSymm.mpr
          (by ext r c; simp [X, M, Matrix.vecMulVec_apply, mul_comm]))
        fun x ↦ by
          rw [star_trivial, mulVec_vecMulVec_self_sc, dotProduct_smul, smul_eq_mul,
            dotProduct_comm x]
          exact mul_self_nonneg _
  have hX_bdd : ∀ i ∈ s, ∀ᵐ u ∂uniformSupportPiMeasure d n, ‖X i u‖ ≤ 1 := fun i _ ↦
    Filter.Eventually.of_forall fun u ↦
      norm_vecMulVec_sparseCovariate_le_one hd (mem_sparseSubsets.mpr (u i).card_eq)
  have hmean : ∑ i ∈ s, ∫ u, X i u ∂uniformSupportPiMeasure d n =
      m • sparseUnitExpectedGram d := by
    have hi : ∀ i ∈ s, ∫ u, X i u ∂uniformSupportPiMeasure d n = sparseUnitExpectedGram d := by
      intro i _
      rw [uniformSupportPiMeasure, integral_pi_eval i M, integral_uniformSparseSupport_outer hd hd4]
    rw [Finset.sum_congr rfl hi, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
  have hm_nn : 0 ≤ m := Nat.cast_nonneg _
  have hμ_min : m * (2 * (d : ℝ))⁻¹ ≤
      (∑ i ∈ s, ∫ u, X i u ∂uniformSupportPiMeasure d n).lambdaMin := by
    rw [hmean, (isSymm_sparseUnitExpectedGram d).lambdaMin_smul hm_nn]
    exact mul_le_mul_of_nonneg_left (lambdaMin_sparseUnitExpectedGram_ge hd1) hm_nn
  have hch := Matrix.matrix_chernoff_lambdaMin_le hX_ind
    (fun _ ↦ Measurable.of_discrete.aemeasurable) hX_psd zero_lt_one hX_bdd hμ_min
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hset_eq : {u | (sparseGramMatrix d n (latentCovariateVec d n b u)).lambdaMin ≤
        (4 * (d : ℝ))⁻¹ * m} =
      {u | (∑ i ∈ s, X i u).lambdaMin ≤ (1 - 1 / 2 : ℝ) * (m * (2 * (d : ℝ))⁻¹)} := by
    ext u
    simp only [Set.mem_ofPred_eq, sparseGramMatrix_latentCovariateVec hd hd4 b u, X, M, s]
    have hrhs : (4 * (d : ℝ))⁻¹ * m = (1 - 1 / 2 : ℝ) * (m * (2 * (d : ℝ))⁻¹) := by ring
    rw [hrhs]
  rw [hset_eq]
  refine hch.trans ?_
  rw [Fintype.card_fin]
  have hrate : (1 / 8 : ℝ) ≤ Matrix.chernoffLowerRate (1 / 2) := by
    rw [Matrix.chernoffLowerRate_def, show (1 - (1 / 2 : ℝ)) = 2⁻¹ by norm_num, Real.log_inv]
    linarith [Real.log_two_lt_d9]
  have hexp_arg : -(m * (2 * (d : ℝ))⁻¹ / 1) * Matrix.chernoffLowerRate (1 / 2) ≤
      -2 * Real.log (d : ℝ) := by
    have h1 : (m / (2 * (d : ℝ))) * (1 / 8 : ℝ) ≤
        (m * (2 * (d : ℝ))⁻¹ / 1) * Matrix.chernoffLowerRate (1 / 2) := by
      have hpos : 0 ≤ m / (2 * (d : ℝ)) := by positivity
      calc (m / (2 * (d : ℝ))) * (1 / 8 : ℝ)
          ≤ (m / (2 * (d : ℝ))) * Matrix.chernoffLowerRate (1 / 2) :=
            mul_le_mul_of_nonneg_left hrate hpos
        _ = (m * (2 * (d : ℝ))⁻¹ / 1) * Matrix.chernoffLowerRate (1 / 2) := by ring
    have h2 : 2 * Real.log (d : ℝ) ≤ (m / (2 * (d : ℝ))) * (1 / 8 : ℝ) := by
      rw [show (m / (2 * (d : ℝ))) * (1 / 8 : ℝ) = m / (16 * (d : ℝ)) by ring,
        le_div_iff₀ (by positivity)]
      linarith
    linarith
  calc (d : ℝ) * Real.exp (-(m * (2 * (d : ℝ))⁻¹ / 1) * Matrix.chernoffLowerRate (1 / 2))
      ≤ (d : ℝ) * Real.exp (-2 * Real.log (d : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) hd_pos.le
    _ = (d : ℝ)⁻¹ := by rw [exp_neg_two_mul_log hd_pos]; field_simp [hd_pos.ne']
    _ ≤ 1 / 16 := by
        rw [inv_le_comm₀ hd_pos (by norm_num)]
        have : (256 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd256
        linarith

/-- Matrix Chernoff upper-tail bound on `(P_⊥ A P_⊥).lambdaMax` under
`uniformSupportPiMeasure d n`. -/
private lemma uniformSupportPiMeasure_bad_perpLambdaMax_le {d n : ℕ} (hd : IsSquare d)
    (hd256 : 256 ≤ d) {b : Fin n → Bool}
    (hm_ge : 8 * (d : ℝ) * Real.log (d : ℝ) ≤ ((activeBoolSet n b).card : ℝ)) :
    (uniformSupportPiMeasure d n).real
      {u : Fin n → SparseSupport d |
        2 * ((activeBoolSet n b).card : ℝ) * (d : ℝ)⁻¹ ≤
          (perpProjMatrix d * sparseGramMatrix d n (latentCovariateVec d n b u) *
            perpProjMatrix d).lambdaMax} ≤ 1 / 16 := by
  have hd1 : 1 ≤ d := by omega
  have hd4 : 4 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd1
  set s := activeBoolSet n b
  set m : ℝ := (s.card : ℝ)
  let M : SparseSupport d → Matrix (Fin d) (Fin d) ℝ := fun v ↦
    Matrix.vecMulVec (sparseCovariate d v.support).ofLp (sparseCovariate d v.support).ofLp
  let PM : SparseSupport d → Matrix (Fin d) (Fin d) ℝ := fun v ↦
    perpProjMatrix d * M v * perpProjMatrix d
  let Y : Fin n → (Fin n → SparseSupport d) → Matrix (Fin d) (Fin d) ℝ := fun i u ↦ PM (u i)
  have hY_ind : iIndepFun Y (uniformSupportPiMeasure d n) :=
    iIndepFun_pi_coord (n := n) (μ := uniformSparseSupport d) PM
  have hY_psd : ∀ i ∈ s, ∀ᵐ u ∂uniformSupportPiMeasure d n, (Y i u).PosSemidef := fun i _ ↦
    Filter.Eventually.of_forall fun u ↦ by
      have hM_psd : (M (u i)).PosSemidef :=
        Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
          (Matrix.isHermitian_iff_isSymm.mpr
            (by ext r c; simp [M, Matrix.vecMulVec_apply, mul_comm]))
          fun x ↦ by
            rw [star_trivial, mulVec_vecMulVec_self_sc, dotProduct_smul, smul_eq_mul,
              dotProduct_comm x]
            exact mul_self_nonneg _
      simpa only [Y, PM, (posSemidef_perpProjMatrix d).isHermitian.eq] using
        hM_psd.mul_mul_conjTranspose_same (perpProjMatrix d)
  have hY_bdd : ∀ i ∈ s, ∀ᵐ u ∂uniformSupportPiMeasure d n, ‖Y i u‖ ≤ 1 := fun i _ ↦
    Filter.Eventually.of_forall fun u ↦ by
      have hP := norm_perpProjMatrix_le_one d
      have hM := norm_vecMulVec_sparseCovariate_le_one hd (mem_sparseSubsets.mpr (u i).card_eq)
      calc ‖perpProjMatrix d * M (u i) * perpProjMatrix d‖
          ≤ ‖perpProjMatrix d * M (u i)‖ * ‖perpProjMatrix d‖ := norm_mul_le _ _
        _ ≤ (‖perpProjMatrix d‖ * ‖M (u i)‖) * ‖perpProjMatrix d‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (1 * 1) * 1 := by gcongr
        _ = 1 := by ring
  have hY_mean_le : (∑ i ∈ s, ∫ u, Y i u ∂uniformSupportPiMeasure d n).lambdaMax ≤
      m * (d : ℝ)⁻¹ := by
    have hi : ∀ i ∈ s, ∫ u, Y i u ∂uniformSupportPiMeasure d n =
        perpProjMatrix d * sparseUnitExpectedGram d * perpProjMatrix d := by
      intro i _
      rw [uniformSupportPiMeasure, integral_pi_eval i PM]
      have hentry : ∀ {Ω' : Type} [Fintype Ω'] [MeasurableSpace Ω'] [DiscreteMeasurableSpace Ω']
          (μ' : Measure Ω') [IsFiniteMeasure μ'] (G : Ω' → Matrix (Fin d) (Fin d) ℝ) (r c : Fin d),
          (∫ v, G v ∂μ') r c = ∫ v, G v r c ∂μ' := by
        intro Ω' _ _ _ μ' _ G r c
        let lm : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ :=
          { toFun := fun M ↦ M r c
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        let clm := lm.toContinuousLinearMap
        exact (clm.integral_comp_comm (φ := G) (μ := μ') Integrable.of_finite).symm
      ext r c
      rw [hentry _ PM r c]
      simp only [PM, Matrix.mul_apply]
      simp_rw [Finset.sum_mul]
      rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
      have houter := integral_uniformSparseSupport_outer hd hd4
      have hstep : ∀ k : Fin d,
          ∫ v, (∑ l : Fin d, perpProjMatrix d r l * M v l k) * perpProjMatrix d k c
            ∂uniformSparseSupport d =
          (∑ l : Fin d, perpProjMatrix d r l * sparseUnitExpectedGram d l k) *
            perpProjMatrix d k c := fun k ↦ by
        rw [integral_mul_const, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
        congr 1
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [integral_const_mul, ← hentry _ M l k, houter]
      simp_rw [← Finset.sum_mul, hstep]
    rw [Finset.sum_congr rfl hi, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    have hP_symm : (perpProjMatrix d * sparseUnitExpectedGram d * perpProjMatrix d).IsSymm := by
      have hp := (posSemidef_sparseUnitExpectedGram hd1).mul_mul_conjTranspose_same
        (perpProjMatrix d)
      rw [(posSemidef_perpProjMatrix d).isHermitian.eq] at hp
      exact Matrix.isHermitian_iff_isSymm.mp hp.isHermitian
    have hle1 : (perpProjMatrix d * sparseUnitExpectedGram d * perpProjMatrix d).lambdaMax ≤
        (d : ℝ)⁻¹ :=
      (hP_symm.lambdaMax_le_iff_le_smul_one _).mpr (perpProjMatrix_sparseUnitExpectedGram_le hd1)
    rw [hP_symm.lambdaMax_smul (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left hle1 (Nat.cast_nonneg _)
  have hch := Matrix.matrix_chernoff_lambdaMax_ge hY_ind
    (fun _ ↦ Measurable.of_discrete.aemeasurable) hY_psd zero_lt_one hY_bdd hY_mean_le
    (by norm_num : (0 : ℝ) ≤ 1)
  have hset_eq : {u | 2 * m * (d : ℝ)⁻¹ ≤
        (perpProjMatrix d * sparseGramMatrix d n (latentCovariateVec d n b u) *
          perpProjMatrix d).lambdaMax} =
      {u | (1 + 1 : ℝ) * (m * (d : ℝ)⁻¹) ≤ (∑ i ∈ s, Y i u).lambdaMax} := by
    ext u
    simp only [Set.mem_ofPred_eq, sparseGramMatrix_latentCovariateVec hd hd4 b u,
      Finset.mul_sum, Finset.sum_mul, Y, PM, M, s]
    have hlhs : 2 * m * (d : ℝ)⁻¹ = (1 + 1 : ℝ) * (m * (d : ℝ)⁻¹) := by ring
    rw [hlhs]
  rw [hset_eq]
  refine hch.trans ?_
  rw [Fintype.card_fin]
  have hrate : (1 / 4 : ℝ) ≤ Matrix.chernoffUpperRate 1 := by
    rw [Matrix.chernoffUpperRate_def, show (1 + 1 : ℝ) = 2 by norm_num]
    linarith [Real.log_two_gt_d9]
  have hexp_arg : -(m * (d : ℝ)⁻¹ / 1) * Matrix.chernoffUpperRate 1 ≤
      -2 * Real.log (d : ℝ) := by
    have h1 : (m * (d : ℝ)⁻¹) * (1 / 4 : ℝ) ≤
        (m * (d : ℝ)⁻¹ / 1) * Matrix.chernoffUpperRate 1 := by
      have hpos : 0 ≤ m * (d : ℝ)⁻¹ := by positivity
      calc (m * (d : ℝ)⁻¹) * (1 / 4 : ℝ)
          ≤ (m * (d : ℝ)⁻¹) * Matrix.chernoffUpperRate 1 := mul_le_mul_of_nonneg_left hrate hpos
        _ = (m * (d : ℝ)⁻¹ / 1) * Matrix.chernoffUpperRate 1 := by ring
    have h2 : 2 * Real.log (d : ℝ) ≤ (m * (d : ℝ)⁻¹) * (1 / 4 : ℝ) := by
      rw [show (m * (d : ℝ)⁻¹) * (1 / 4 : ℝ) = m / (4 * (d : ℝ)) by ring,
        le_div_iff₀ (by positivity)]
      linarith
    linarith
  calc (d : ℝ) * Real.exp (-(m * (d : ℝ)⁻¹ / 1) * Matrix.chernoffUpperRate 1)
      ≤ (d : ℝ) * Real.exp (-2 * Real.log (d : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) hd_pos.le
    _ = (d : ℝ)⁻¹ := by rw [exp_neg_two_mul_log hd_pos]; field_simp [hd_pos.ne']
    _ ≤ 1 / 16 := by
        rw [inv_le_comm₀ hd_pos (by norm_num)]
        have : (256 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd256
        linarith

/-- Classic Matrix Bernstein bound on
`‖sparseGramMatrix d n (latentCovariateVec d n b u) - m • sparseUnitExpectedGram d‖`
under `uniformSupportPiMeasure d n`. -/
private lemma uniformSupportPiMeasure_bad_bernstein_le {d n : ℕ} (hd : IsSquare d)
    (hd256 : 256 ≤ d) {b : Fin n → Bool} (hm_pos : 1 ≤ (activeBoolSet n b).card)
    (hm_ge : 8 * (d : ℝ) ^ 2 * Real.sqrt (d : ℝ) * Real.log (d : ℝ) ≤
      ((activeBoolSet n b).card : ℝ)) :
    let m : ℝ := ((activeBoolSet n b).card : ℝ)
    (uniformSupportPiMeasure d n).real
      {u : Fin n → SparseSupport d |
        m * ((d : ℝ) * Real.sqrt (d : ℝ))⁻¹ ≤
          ‖sparseGramMatrix d n (latentCovariateVec d n b u) -
            m • sparseUnitExpectedGram d‖} ≤ 1 / 16 := by
  have hd1 : 1 ≤ d := by omega
  have hd4 : 4 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd1
  intro m
  have hm_pos' : 0 < m := Nat.cast_pos.mpr (by omega)
  set s := activeBoolSet n b
  set E₁ := sparseUnitExpectedGram d
  let CM : SparseSupport d → Matrix (Fin d) (Fin d) ℝ := fun v ↦
    Matrix.vecMulVec (sparseCovariate d v.support).ofLp (sparseCovariate d v.support).ofLp - E₁
  let Z : Fin n → (Fin n → SparseSupport d) → Matrix (Fin d) (Fin d) ℝ := fun i u ↦ CM (u i)
  have hZ_ind : iIndepFun Z (uniformSupportPiMeasure d n) :=
    iIndepFun_pi_coord (n := n) (μ := uniformSparseSupport d) CM
  have hZ_symm : ∀ i ∈ s, ∀ᵐ u ∂uniformSupportPiMeasure d n, (Z i u).IsSymm := fun i _ ↦
    Filter.Eventually.of_forall fun u ↦
      (by ext r c; simp [Matrix.vecMulVec_apply, mul_comm] :
        (Matrix.vecMulVec (sparseCovariate d (u i).support).ofLp
          (sparseCovariate d (u i).support).ofLp).IsSymm).sub
        (isSymm_sparseUnitExpectedGram d)
  have hZ_mean : ∀ i ∈ s, ∫ u, Z i u ∂uniformSupportPiMeasure d n = 0 := by
    intro i _
    rw [uniformSupportPiMeasure, integral_pi_eval i CM]
    simp only [CM]
    rw [integral_sub Integrable.of_finite Integrable.of_finite,
      integral_uniformSparseSupport_outer hd hd4, integral_const, probReal_univ, one_smul, sub_self]
  have hZ_bdd : ∀ i ∈ s, ∀ᵐ u ∂uniformSupportPiMeasure d n, ‖Z i u‖ ≤ 2 := fun i _ ↦
    Filter.Eventually.of_forall fun u ↦ by
      have h1 := norm_vecMulVec_sparseCovariate_le_one hd (mem_sparseSubsets.mpr (u i).card_eq)
      have h2 : ‖E₁‖ ≤ 1 := by
        rw [norm_sparseUnitExpectedGram hd1]
        exact inv_le_one_of_one_le₀ (by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hd1))
      exact (norm_sub_le _ _).trans (by linarith)
  have hV_le : ∑ i ∈ s, ∫ u, (Z i u) ^ 2 ∂uniformSupportPiMeasure d n ≤ m • E₁ := by
    have hi : ∀ i ∈ s, ∫ u, (Z i u) ^ 2 ∂uniformSupportPiMeasure d n ≤ E₁ := by
      intro i _
      rw [uniformSupportPiMeasure, integral_pi_eval i (fun v ↦ (CM v) ^ 2)]
      exact integral_uniformSparseSupport_centered_outer_sq_le hd hd4
    have hsum_psd :
        (m • E₁ - ∑ i ∈ s, ∫ u, (Z i u) ^ 2 ∂uniformSupportPiMeasure d n).PosSemidef := by
      have hconst : m • E₁ = ∑ _i ∈ s, E₁ := by
        rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
      rw [hconst, ← Finset.sum_sub_distrib]
      exact Matrix.posSemidef_sum s fun i his ↦ Matrix.le_iff.mp (hi i his)
    exact Matrix.le_iff.mpr hsum_psd
  set t : ℝ := m * ((d : ℝ) * Real.sqrt (d : ℝ))⁻¹
  have ht_nn : 0 ≤ t := by positivity
  have hbern := Matrix.matrix_bernstein_norm hZ_ind (fun _ ↦ Measurable.of_discrete.aemeasurable)
    (by norm_num : (0 : ℝ) ≤ 2) hZ_symm hZ_mean hZ_bdd hV_le ht_nn
  have hset_eq : {u | t ≤ ‖sparseGramMatrix d n (latentCovariateVec d n b u) - m • E₁‖} =
      {u | t ≤ ‖∑ i ∈ s, Z i u‖} := by
    ext u
    simp only [Set.mem_ofPred_eq, sparseGramMatrix_latentCovariateVec hd hd4 b u, Z, CM,
      Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, s, m]
  rw [hset_eq]
  refine hbern.trans ?_
  rw [Fintype.card_fin]
  have hV_norm : ‖m • E₁‖ = m * (Real.sqrt (d : ℝ))⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg hm_pos'.le, norm_sparseUnitExpectedGram hd1]
  have hexp_arg : -(t ^ 2 / 2) / (‖m • E₁‖ + 2 * t / 3) ≤ -2 * Real.log (d : ℝ) := by
    rw [hV_norm, neg_div]
    have hdenom_le : m * (Real.sqrt (d : ℝ))⁻¹ + 2 * t / 3 ≤ 2 * m * (Real.sqrt (d : ℝ))⁻¹ := by
      have ht_le : 2 * t / 3 ≤ m * (Real.sqrt (d : ℝ))⁻¹ := by
        simp only [t]
        have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        have hinv_le : ((d : ℝ) * Real.sqrt (d : ℝ))⁻¹ ≤ (Real.sqrt (d : ℝ))⁻¹ :=
          inv_anti₀ hsqrt_pos (by nlinarith)
        calc 2 * (m * ((d : ℝ) * Real.sqrt (d : ℝ))⁻¹) / 3
            ≤ m * ((d : ℝ) * Real.sqrt (d : ℝ))⁻¹ := by
              have : 0 ≤ m * ((d : ℝ) * Real.sqrt (d : ℝ))⁻¹ := by positivity
              linarith
          _ ≤ m * (Real.sqrt (d : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hinv_le hm_pos'.le
      linarith
    have hratio :
        2 * Real.log (d : ℝ) ≤ (t ^ 2 / 2) / (m * (Real.sqrt (d : ℝ))⁻¹ + 2 * t / 3) := by
      calc 2 * Real.log (d : ℝ)
          ≤ m / (4 * (d : ℝ) ^ 2 * Real.sqrt (d : ℝ)) := by
            rw [le_div_iff₀ (by positivity)]; linarith
        _ = (t ^ 2 / 2) / (2 * m * (Real.sqrt (d : ℝ))⁻¹) := by
            rw [div_eq_div_iff (by positivity) (by positivity)]
            simp only [t, mul_pow, inv_pow, Real.sq_sqrt hd_pos.le]
            field_simp [hm_pos'.ne', hd_pos.ne', hsqrt_pos.ne']
            rw [Real.sq_sqrt hd_pos.le]; ring
        _ ≤ (t ^ 2 / 2) / (m * (Real.sqrt (d : ℝ))⁻¹ + 2 * t / 3) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hdenom_le
    linarith
  calc 2 * (d : ℝ) * Real.exp (-(t ^ 2 / 2) / (‖m • E₁‖ + 2 * t / 3))
      ≤ 2 * (d : ℝ) * Real.exp (-2 * Real.log (d : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (by positivity)
    _ = 2 * (d : ℝ)⁻¹ := by rw [exp_neg_two_mul_log hd_pos]; field_simp [hd_pos.ne']
    _ ≤ 1 / 16 := by
        rw [show 2 * (d : ℝ)⁻¹ = 2 / (d : ℝ) from (div_eq_mul_inv 2 _).symm, div_le_iff₀ hd_pos]
        have : (256 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd256
        linarith

end LatentConcentration

/-! ### 2. Simultaneous High-Probability Quadratic-Form Bounds -/

section MainConcentrationTheorem

/-- Simultaneous high-probability quadratic-form event on `X : Fin n → EuclideanSpace ℝ (Fin d)`:
* `(1 / 2) * n * d^{-1/2} ≤ |I(X)| ≤ (3 / 2) * n * d^{-1/2}`,
* `(1 / 4) * n ≤ ‖ζ(X)‖ ^ 2 ≤ 3 * n`,
* `(sparseGramMatrix d n X).PosDef ∧ IsUnit (sparseGramMatrix d n X)`,
* `(1 / 16) * d * √d ≤ ζ(X)ᵀ A(X)⁻¹ ζ(X)`,
* `1ᵀ A(X)⁻¹ 1 ≤ 34 * d ^ 2 / n`,
* `1ᵀ (A(X)⁻¹)² 1 ≤ 260 * d ^ 3 / n ^ 2`. -/
def QuadraticFormsGoodEvent (d n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  ((1 / 2 : ℝ) * (n : ℝ) * (Real.sqrt (d : ℝ))⁻¹ ≤ ((sparseIndexSet d n X).card : ℝ) ∧
    ((sparseIndexSet d n X).card : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ) * (Real.sqrt (d : ℝ))⁻¹) ∧
  ((1 / 4 : ℝ) * (n : ℝ) ≤ ‖centeredCountsVec d n X‖ ^ 2 ∧
    ‖centeredCountsVec d n X‖ ^ 2 ≤ 3 * (n : ℝ)) ∧
  ((sparseGramMatrix d n X).PosDef ∧ IsUnit (sparseGramMatrix d n X)) ∧
  (1 / 16 : ℝ) * (d : ℝ) * Real.sqrt (d : ℝ) ≤
    (centeredCountsVec d n X).ofLp ⬝ᵥ
      ((sparseGramMatrix d n X)⁻¹ *ᵥ (centeredCountsVec d n X).ofLp) ∧
  (allOnesVec d).ofLp ⬝ᵥ ((sparseGramMatrix d n X)⁻¹ *ᵥ (allOnesVec d).ofLp) ≤
    34 * (d : ℝ) ^ 2 / (n : ℝ) ∧
  (allOnesVec d).ofLp ⬝ᵥ (((sparseGramMatrix d n X)⁻¹ ^ 2) *ᵥ (allOnesVec d).ofLp) ≤
    260 * (d : ℝ) ^ 3 / (n : ℝ) ^ 2

/-- Definitional unfolding of `QuadraticFormsGoodEvent`. -/
lemma quadraticFormsGoodEvent_def (d n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    QuadraticFormsGoodEvent d n X ↔
      ((1 / 2 : ℝ) * (n : ℝ) * (Real.sqrt (d : ℝ))⁻¹ ≤ ((sparseIndexSet d n X).card : ℝ) ∧
        ((sparseIndexSet d n X).card : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ) * (Real.sqrt (d : ℝ))⁻¹) ∧
      ((1 / 4 : ℝ) * (n : ℝ) ≤ ‖centeredCountsVec d n X‖ ^ 2 ∧
        ‖centeredCountsVec d n X‖ ^ 2 ≤ 3 * (n : ℝ)) ∧
      ((sparseGramMatrix d n X).PosDef ∧ IsUnit (sparseGramMatrix d n X)) ∧
      (1 / 16 : ℝ) * (d : ℝ) * Real.sqrt (d : ℝ) ≤
        (centeredCountsVec d n X).ofLp ⬝ᵥ
          ((sparseGramMatrix d n X)⁻¹ *ᵥ (centeredCountsVec d n X).ofLp) ∧
      (allOnesVec d).ofLp ⬝ᵥ ((sparseGramMatrix d n X)⁻¹ *ᵥ (allOnesVec d).ofLp) ≤
        34 * (d : ℝ) ^ 2 / (n : ℝ) ∧
      (allOnesVec d).ofLp ⬝ᵥ (((sparseGramMatrix d n X)⁻¹ ^ 2) *ᵥ (allOnesVec d).ofLp) ≤
        260 * (d : ℝ) ^ 3 / (n : ℝ) ^ 2 := Iff.rfl

private lemma measurable_sparseIndexSet_card (d n : ℕ) :
    Measurable fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ ((sparseIndexSet d n X).card : ℝ) := by
  have h_eq : (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ ((sparseIndexSet d n X).card : ℝ)) =
      fun X ↦ ∑ i : Fin n,
        Set.indicator {Y : Fin n → EuclideanSpace ℝ (Fin d) | Y i ≠ (d : ℝ)⁻¹ • allOnesVec d}
          (fun _ ↦ (1 : ℝ)) X := by
    ext X
    classical
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, sparseIndexSet_def,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h_eq]
  refine Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ ↦
    measurable_const.indicator ?_
  exact ((measurableSet_singleton ((d : ℝ)⁻¹ • allOnesVec d)).preimage
    (continuous_apply i).measurable).compl

private lemma measurable_sparseGramMatrix_entry (d n : ℕ) (r c : Fin d) :
    Measurable fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ sparseGramMatrix d n X r c := by
  have h_eq : (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ sparseGramMatrix d n X r c) =
      fun X ↦ ∑ i : Fin n,
        Set.indicator {Y : Fin n → EuclideanSpace ℝ (Fin d) | Y i ≠ (d : ℝ)⁻¹ • allOnesVec d}
          (fun Y ↦ (Y i).ofLp r * (Y i).ofLp c) X := by
    ext X
    classical
    simp only [sparseGramMatrix_def, Matrix.sum_apply, Matrix.vecMulVec_apply,
      Set.indicator_apply, Set.mem_ofPred_eq, sparseIndexSet_def, ← Finset.sum_filter]
  rw [h_eq]
  refine Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ ↦ ?_
  have hopen : MeasurableSet
      {Y : Fin n → EuclideanSpace ℝ (Fin d) | Y i ≠ (d : ℝ)⁻¹ • allOnesVec d} :=
    ((measurableSet_singleton ((d : ℝ)⁻¹ • allOnesVec d)).preimage
      (continuous_apply i).measurable).compl
  have hr : Continuous fun Y : Fin n → EuclideanSpace ℝ (Fin d) ↦ (Y i).ofLp r :=
    (PiLp.continuous_apply 2 _ r).comp (continuous_apply i)
  have hc : Continuous fun Y : Fin n → EuclideanSpace ℝ (Fin d) ↦ (Y i).ofLp c :=
    (PiLp.continuous_apply 2 _ c).comp (continuous_apply i)
  exact (hr.mul hc).measurable.indicator hopen

private lemma measurable_det_of_entries {α : Type*} [MeasurableSpace α] {d : ℕ}
    {F : α → Matrix (Fin d) (Fin d) ℝ} (hF : ∀ r c : Fin d, Measurable fun x ↦ F x r c) :
    Measurable fun x ↦ (F x).det := by
  have h_eq : (fun x ↦ (F x).det) = fun x ↦
      ∑ perm : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign perm : ℤ) : ℝ) * ∏ i : Fin d, F x (perm i) i := by
    ext x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun perm _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [h_eq]
  refine Finset.measurable_sum Finset.univ fun perm _ ↦ measurable_const.mul ?_
  exact Finset.measurable_prod Finset.univ fun i _ ↦ hF (perm i) i

private lemma measurable_inv_entry_of_entries {α : Type*} [MeasurableSpace α] {d : ℕ}
    {F : α → Matrix (Fin d) (Fin d) ℝ} (hF : ∀ r c : Fin d, Measurable fun x ↦ F x r c)
    (r c : Fin d) :
    Measurable fun x ↦ (F x)⁻¹ r c := by
  have h_eq : (fun x ↦ (F x)⁻¹ r c) = fun x ↦ ((F x).det)⁻¹ * (F x).adjugate r c := by
    ext x; simp [Matrix.inv_def]
  rw [h_eq]
  refine (measurable_inv.comp (measurable_det_of_entries hF)).mul ?_
  have hadj_eq : (fun x ↦ (F x).adjugate r c) =
      fun x ↦ (Matrix.updateRow (F x) c (Pi.single r 1)).det := by
    ext x; exact Matrix.adjugate_apply (F x) r c
  rw [hadj_eq]
  refine measurable_det_of_entries fun r' c' ↦ ?_
  by_cases hrc : r' = c
  · subst hrc
    simp [Matrix.updateRow_self, measurable_const]
  · simp [Matrix.updateRow_ne hrc, hF r' c']

/-- Borel measurability of `{X | QuadraticFormsGoodEvent d n X}` on
`Fin n → EuclideanSpace ℝ (Fin d)`. -/
theorem measurableSet_quadraticFormsGoodEvent (d n : ℕ) :
    MeasurableSet {X : Fin n → EuclideanSpace ℝ (Fin d) | QuadraticFormsGoodEvent d n X} := by
  have hmc := measurable_sparseIndexSet_card d n
  have hmA := measurable_sparseGramMatrix_entry d n
  have hmAinv := fun r c ↦ measurable_inv_entry_of_entries hmA r c
  have hmAinv2 : ∀ r c : Fin d, Measurable
      fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ ((sparseGramMatrix d n X)⁻¹ ^ 2) r c := by
    intro r c
    simp only [sq, Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun k _ ↦ (hmAinv r k).mul (hmAinv k c)
  have hmζ_coord : ∀ j : Fin d, Measurable
      fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ (centeredCountsVec d n X).ofLp j := by
    intro j
    have h_eq : (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ (centeredCountsVec d n X).ofLp j) =
        fun X ↦ sparseGramMatrix d n X j j * Real.sqrt (d : ℝ) -
          ((sparseIndexSet d n X).card : ℝ) * (Real.sqrt (d : ℝ))⁻¹ := by
      ext X; simp [centeredCountsVec_apply, countsVec_apply]
    rw [h_eq]
    exact ((hmA j j).mul measurable_const).sub (hmc.mul measurable_const)
  have hm_normζ : Measurable fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ‖centeredCountsVec d n X‖ ^ 2 := by
    have h_eq : (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ ‖centeredCountsVec d n X‖ ^ 2) =
        fun X ↦ ∑ j : Fin d, ((centeredCountsVec d n X).ofLp j) ^ 2 := by
      ext X
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
    rw [h_eq]
    exact Finset.measurable_sum Finset.univ fun j _ ↦ (hmζ_coord j).pow_const 2
  have hm_unit : MeasurableSet
      {X : Fin n → EuclideanSpace ℝ (Fin d) |
        (sparseGramMatrix d n X).PosDef ∧ IsUnit (sparseGramMatrix d n X)} := by
    have heq : {X : Fin n → EuclideanSpace ℝ (Fin d) |
          (sparseGramMatrix d n X).PosDef ∧ IsUnit (sparseGramMatrix d n X)} =
        {X | (sparseGramMatrix d n X).det ≠ 0} := by
      ext X
      simp [posDef_sparseGramMatrix_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    rw [heq]
    exact ((measurableSet_singleton (0 : ℝ)).preimage (measurable_det_of_entries hmA)).compl
  have hm_quad : ∀ (f : (Fin n → EuclideanSpace ℝ (Fin d)) → Fin d → ℝ)
      (g : (Fin n → EuclideanSpace ℝ (Fin d)) → Matrix (Fin d) (Fin d) ℝ),
      (∀ j, Measurable fun X ↦ f X j) → (∀ r c, Measurable fun X ↦ g X r c) →
      Measurable (fun X ↦ f X ⬝ᵥ (g X *ᵥ f X)) := by
    intro f g hf hg
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.measurable_sum Finset.univ fun r _ ↦
      (hf r).mul (Finset.measurable_sum Finset.univ fun c _ ↦ (hg r c).mul (hf c))
  unfold QuadraticFormsGoodEvent
  exact (((measurableSet_le measurable_const hmc).inter (measurableSet_le hmc measurable_const)
    ).inter (((measurableSet_le measurable_const hm_normζ).inter
      (measurableSet_le hm_normζ measurable_const)).inter (hm_unit.inter
        ((measurableSet_le measurable_const
            (hm_quad (fun X ↦ (centeredCountsVec d n X).ofLp) _ hmζ_coord hmAinv)).inter
          ((measurableSet_le
              (hm_quad (fun _ ↦ (allOnesVec d).ofLp) _ (fun _ ↦ measurable_const) hmAinv)
              measurable_const).inter
            (measurableSet_le
              (hm_quad (fun _ ↦ (allOnesVec d).ofLp) _ (fun _ ↦ measurable_const) hmAinv2)
              measurable_const))))))

/-- **Simultaneous high-probability quadratic-form bounds (`Measure.pi` form)**:
for `IsSquare d`, `256 ≤ d`, and `256 * (d : ℝ) ^ 3 * Real.log (d : ℝ) ≤ (n : ℝ)`, an i.i.d.
sample drawn from `Measure.pi (fun _ : Fin n ↦ badDistMeasure d)` satisfies
`QuadraticFormsGoodEvent d n (fun i ↦ (Z i).1)` with probability at least `1 / 2`. -/
theorem bounds_on_quadratic_forms_pi {d n : ℕ} (hd : IsSquare d) (hd256 : 256 ≤ d)
    (hn : 256 * (d : ℝ) ^ 3 * Real.log (d : ℝ) ≤ (n : ℝ)) :
    (1 / 2 : ℝ) ≤
      (Measure.pi fun _ : Fin n ↦ badDistMeasure d).real
        {Z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ |
          QuadraticFormsGoodEvent d n (fun i ↦ (Z i).1)} := by
  have hd1 : 1 ≤ d := by omega
  have hd4 : 4 ≤ d := by omega
  have hd16 : 16 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hlog5 : (5 : ℝ) ≤ Real.log (d : ℝ) := five_le_log_of_ge_256 hd256
  have hd256R : (256 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd256
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := by
    have : (0 : ℝ) < 256 * (d : ℝ) ^ 3 * Real.log (d : ℝ) := by positivity
    linarith
  have hn_pos : 0 < n := by exact_mod_cast hn_pos_real
  have hsqrt_ge16 : (16 : ℝ) ≤ Real.sqrt (d : ℝ) :=
    Real.le_sqrt_of_sq_le (by linarith [show (16 : ℝ) ^ 2 = 256 by norm_num])
  have hsqrt_le_d : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
    nlinarith [Real.sq_sqrt hd_pos.le]
  have hd_le_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hd_le_cube : (d : ℝ) ≤ (d : ℝ) ^ 3 := by
    calc (d : ℝ) ≤ (d : ℝ) * (d : ℝ) ^ 2 := by nlinarith
      _ = (d : ℝ) ^ 3 := by ring
  let GoodB : Set (Fin n → Bool) :=
    {b | (1 / 2 : ℝ) * (n : ℝ) * (Real.sqrt (d : ℝ))⁻¹ ≤ ((activeBoolSet n b).card : ℝ) ∧
      ((activeBoolSet n b).card : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ) * (Real.sqrt (d : ℝ))⁻¹}
  have hGoodB_prob : (7 / 8 : ℝ) ≤ (bernoulliPiMeasure d n).real GoodB := by
    have hbad := bernoulliPiMeasure_bad_card_le hd1 hn_pos
    have hbad_le : 4 * Real.sqrt (d : ℝ) / (n : ℝ) ≤ 1 / 8 := by
      rw [div_le_iff₀ hn_pos_real]
      have hn_ge1 : 256 * (d : ℝ) ^ 3 * 1 ≤ 256 * (d : ℝ) ^ 3 * Real.log (d : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hn_ge : 256 * (d : ℝ) ≤ (n : ℝ) := by linarith
      linarith
    have hcompl : (bernoulliPiMeasure d n).real GoodBᶜ ≤ 1 / 8 := hbad.trans hbad_le
    have hsum : (bernoulliPiMeasure d n).real GoodB + (bernoulliPiMeasure d n).real GoodBᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right MeasurableSet.of_discrete,
        Set.union_compl_self, probReal_univ]
    linarith
  let BadU₁ (b : Fin n → Bool) : Set (Fin n → SparseSupport d) :=
    {u | (3 / 8 : ℝ) * ((activeBoolSet n b).card : ℝ) * Real.sqrt (d : ℝ) ≤
      |∑ p ∈ (activeBoolSet n b).offDiag, pairCenteredInter d n p u|}
  let BadU₂ (b : Fin n → Bool) : Set (Fin n → SparseSupport d) :=
    {u | (sparseGramMatrix d n (latentCovariateVec d n b u)).lambdaMin ≤
      (4 * (d : ℝ))⁻¹ * ((activeBoolSet n b).card : ℝ)}
  let BadU₃ (b : Fin n → Bool) : Set (Fin n → SparseSupport d) :=
    {u | 2 * ((activeBoolSet n b).card : ℝ) * (d : ℝ)⁻¹ ≤
      (perpProjMatrix d * sparseGramMatrix d n (latentCovariateVec d n b u) *
        perpProjMatrix d).lambdaMax}
  let BadU₄ (b : Fin n → Bool) : Set (Fin n → SparseSupport d) :=
    {u | ((activeBoolSet n b).card : ℝ) * ((d : ℝ) * Real.sqrt (d : ℝ))⁻¹ ≤
      ‖sparseGramMatrix d n (latentCovariateVec d n b u) -
        ((activeBoolSet n b).card : ℝ) • sparseUnitExpectedGram d‖}
  let GoodU (b : Fin n → Bool) : Set (Fin n → SparseSupport d) :=
    ((BadU₁ b ∪ BadU₂ b) ∪ (BadU₃ b ∪ BadU₄ b))ᶜ
  have hGoodU_prob : ∀ b ∈ GoodB, (3 / 4 : ℝ) ≤ (uniformSupportPiMeasure d n).real (GoodU b) := by
    intro b hb
    set m : ℝ := ((activeBoolSet n b).card : ℝ)
    have hm_ge128 : 128 * (d : ℝ) ^ 2 * Real.sqrt (d : ℝ) * Real.log (d : ℝ) ≤ m := by
      have h1 : 128 * (d : ℝ) ^ 2 * Real.sqrt (d : ℝ) * Real.log (d : ℝ) =
          (1 / 2 : ℝ) * (256 * (d : ℝ) ^ 3 * Real.log (d : ℝ)) * (Real.sqrt (d : ℝ))⁻¹ := by
        field_simp [hsqrt_pos.ne']
        rw [Real.sq_sqrt hd_pos.le]
        ring
      rw [h1]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num))
        (by positivity)).trans hb.1
    have hprod_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 * Real.sqrt (d : ℝ) * Real.log (d : ℝ) := by
      have hd2_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      have h12 : (1 : ℝ) ≤ (d : ℝ) ^ 2 * Real.sqrt (d : ℝ) := by nlinarith
      nlinarith
    have hm_gt1 : (1 : ℝ) < m := by linarith
    have hm_pos : 1 ≤ (activeBoolSet n b).card := by
      by_contra h0
      have hcard0 : (activeBoolSet n b).card = 0 := by omega
      simp [m, hcard0] at hm_gt1
      linarith
    have hm_ge_lamMin : 32 * (d : ℝ) * Real.log (d : ℝ) ≤ m := by
      have h1 : 32 * (d : ℝ) ≤ 128 * (d : ℝ) ^ 2 := by nlinarith
      have h2 : 128 * (d : ℝ) ^ 2 * 1 ≤ 128 * (d : ℝ) ^ 2 * Real.sqrt (d : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h3 : 32 * (d : ℝ) ≤ 128 * (d : ℝ) ^ 2 * Real.sqrt (d : ℝ) := by linarith
      exact (mul_le_mul_of_nonneg_right h3 (by positivity)).trans hm_ge128
    have hm_ge_perp : 8 * (d : ℝ) * Real.log (d : ℝ) ≤ m := by
      have : 0 ≤ (d : ℝ) * Real.log (d : ℝ) := by positivity
      linarith
    have hm_ge_bern : 8 * (d : ℝ) ^ 2 * Real.sqrt (d : ℝ) * Real.log (d : ℝ) ≤ m := by
      have : 0 ≤ (d : ℝ) ^ 2 * Real.sqrt (d : ℝ) * Real.log (d : ℝ) := by positivity
      linarith
    have hb1 := uniformSupportPiMeasure_bad_zeta_le hd hd256 hm_pos
    have hb2 := uniformSupportPiMeasure_bad_lambdaMin_le hd hd256 hm_ge_lamMin
    have hb3 := uniformSupportPiMeasure_bad_perpLambdaMax_le hd hd256 hm_ge_perp
    have hb4 := uniformSupportPiMeasure_bad_bernstein_le hd hd256 hm_pos hm_ge_bern
    have hunion : (uniformSupportPiMeasure d n).real
        ((BadU₁ b ∪ BadU₂ b) ∪ (BadU₃ b ∪ BadU₄ b)) ≤ 1 / 4 := by
      calc (uniformSupportPiMeasure d n).real ((BadU₁ b ∪ BadU₂ b) ∪ (BadU₃ b ∪ BadU₄ b))
          ≤ (uniformSupportPiMeasure d n).real (BadU₁ b ∪ BadU₂ b) +
              (uniformSupportPiMeasure d n).real (BadU₃ b ∪ BadU₄ b) :=
            measureReal_union_le _ _
        _ ≤ ((uniformSupportPiMeasure d n).real (BadU₁ b) +
              (uniformSupportPiMeasure d n).real (BadU₂ b)) +
            ((uniformSupportPiMeasure d n).real (BadU₃ b) +
              (uniformSupportPiMeasure d n).real (BadU₄ b)) :=
            add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)
        _ ≤ (1 / 16 + 1 / 16) + (1 / 16 + 1 / 16) :=
            add_le_add (add_le_add hb1 hb2) (add_le_add hb3 hb4)
        _ = 1 / 4 := by norm_num
    have hsum : (uniformSupportPiMeasure d n).real (GoodU b) +
        (uniformSupportPiMeasure d n).real ((BadU₁ b ∪ BadU₂ b) ∪ (BadU₃ b ∪ BadU₄ b)) = 1 := by
      rw [add_comm, ← measureReal_union disjoint_compl_right MeasurableSet.of_discrete,
        Set.union_compl_self, probReal_univ]
    linarith
  let GoodLatent : Set ((Fin n → Bool) × (Fin n → SparseSupport d)) :=
    {ω | ω.1 ∈ GoodB ∧ ω.2 ∈ GoodU ω.1}
  have hGoodLatent_prob : (1 / 2 : ℝ) ≤
      ((bernoulliPiMeasure d n).prod (uniformSupportPiMeasure d n)).real GoodLatent := by
    have hind_int : ∀ {Ω' : Type} [Fintype Ω'] [MeasurableSpace Ω'] [DiscreteMeasurableSpace Ω']
        (μ' : Measure Ω') (S : Set Ω'),
        μ'.real S = ∫ x, S.indicator (fun _ ↦ (1 : ℝ)) x ∂μ' := fun μ' S ↦ by
      rw [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one]
    rw [hind_int _ GoodLatent, integral_prod _ Integrable.of_finite]
    have hprod_ind : ∀ (b : Fin n → Bool) (u : Fin n → SparseSupport d),
        GoodLatent.indicator (fun _ ↦ (1 : ℝ)) (b, u) =
          GoodB.indicator (fun _ ↦ (1 : ℝ)) b * (GoodU b).indicator (fun _ ↦ (1 : ℝ)) u := by
      intro b u
      by_cases hb : b ∈ GoodB <;> by_cases hu : u ∈ GoodU b <;>
        simp [GoodLatent, hb, hu]
    simp_rw [hprod_ind, integral_const_mul, ← hind_int (uniformSupportPiMeasure d n)]
    have hinner_ge : ∀ b : Fin n → Bool,
        (3 / 4 : ℝ) * GoodB.indicator (fun _ ↦ (1 : ℝ)) b ≤
          GoodB.indicator (fun _ ↦ (1 : ℝ)) b * (uniformSupportPiMeasure d n).real (GoodU b) := by
      intro b
      by_cases hb : b ∈ GoodB
      · simp only [Set.indicator_of_mem hb, mul_one, one_mul]
        exact hGoodU_prob b hb
      · simp [Set.indicator_of_notMem hb]
    have hmono := integral_mono (μ := bernoulliPiMeasure d n)
      Integrable.of_finite Integrable.of_finite hinner_ge
    rw [integral_const_mul, ← hind_int (bernoulliPiMeasure d n)] at hmono
    linarith
  have hGoodLatent_imp : ∀ ω ∈ GoodLatent,
      QuadraticFormsGoodEvent d n (fun i ↦ (latentSampleVec d n ω i).1) := by
    rintro ⟨b, u⟩ ⟨hb, hu⟩
    change QuadraticFormsGoodEvent d n (latentCovariateVec d n b u)
    set X := latentCovariateVec d n b u
    set s := activeBoolSet n b
    set m : ℝ := (s.card : ℝ)
    have hidx : sparseIndexSet d n X = s := sparseIndexSet_latentCovariateVec hd hd4 b u
    have hm_pos' : 0 < m := by
      have : 0 < (1 / 2 : ℝ) * (n : ℝ) * (Real.sqrt (d : ℝ))⁻¹ := by positivity
      linarith [hb.1]
    have hX_sparse_S : ∀ i ∈ sparseIndexSet d n X,
        (u i).support ∈ sparseSubsets d ∧ X i = sparseCovariate d (u i).support := by
      intro i hi
      rw [hidx] at hi
      have hbi : b i = true := (Finset.mem_filter_univ i).mp hi
      refine ⟨mem_sparseSubsets.mpr (u i).card_eq, ?_⟩
      simp [X, latentCovariateVec, hbi]
    have hX_sparse : ∀ i ∈ sparseIndexSet d n X,
        ∃ S ∈ sparseSubsets d, X i = sparseCovariate d S :=
      fun i hi ↦ ⟨(u i).support, (hX_sparse_S i hi).1, (hX_sparse_S i hi).2⟩
    simp only [GoodU, Set.mem_compl_iff, Set.mem_union, not_or] at hu
    rcases hu with ⟨⟨hu1, hu2⟩, ⟨hu3, hu4⟩⟩
    simp only [BadU₁, BadU₂, BadU₃, BadU₄, Set.mem_ofPred_eq, not_le] at hu1 hu2 hu3 hu4
    have ha : (1 / 2 : ℝ) * (n : ℝ) * (Real.sqrt (d : ℝ))⁻¹ ≤ ((sparseIndexSet d n X).card : ℝ) ∧
        ((sparseIndexSet d n X).card : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ) * (Real.sqrt (d : ℝ))⁻¹ := by
      rwa [hidx]
    have hζ_eq := norm_sq_centeredCountsVec_eq_offDiag (S := fun i ↦ (u i).support) hd hd1
      hX_sparse_S
    rw [hidx] at hζ_eq
    have hw_abs : |∑ p ∈ s.offDiag, pairCenteredInter d n p u| ≤
        (3 / 8 : ℝ) * m * Real.sqrt (d : ℝ) := hu1.le
    rcases abs_le.mp hw_abs with ⟨hw_lo, hw_hi⟩
    have h1_le_sqrt : (1 : ℝ) ≤ (1 / 16 : ℝ) * Real.sqrt (d : ℝ) := by linarith
    have hζ_ge_m : (1 / 2 : ℝ) * m * Real.sqrt (d : ℝ) ≤ ‖centeredCountsVec d n X‖ ^ 2 := by
      have hm1 : m * 1 ≤ m * ((1 / 16 : ℝ) * Real.sqrt (d : ℝ)) :=
        mul_le_mul_of_nonneg_left h1_le_sqrt hm_pos'.le
      change ‖centeredCountsVec d n X‖ ^ 2 =
        m * (Real.sqrt (d : ℝ) - 1) + ∑ p ∈ s.offDiag, pairCenteredInter d n p u at hζ_eq
      linarith
    have hm_sqrt_ge : (1 / 2 : ℝ) * (n : ℝ) ≤ m * Real.sqrt (d : ℝ) := by
      have hm1 := mul_le_mul_of_nonneg_right hb.1 hsqrt_pos.le
      rwa [mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', mul_one] at hm1
    have hm_sqrt_le : m * Real.sqrt (d : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ) := by
      have hm2 := mul_le_mul_of_nonneg_right hb.2 hsqrt_pos.le
      rwa [mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', mul_one] at hm2
    have hb_zeta : (1 / 4 : ℝ) * (n : ℝ) ≤ ‖centeredCountsVec d n X‖ ^ 2 ∧
        ‖centeredCountsVec d n X‖ ^ 2 ≤ 3 * (n : ℝ) := by
      change ‖centeredCountsVec d n X‖ ^ 2 =
        m * (Real.sqrt (d : ℝ) - 1) + ∑ p ∈ s.offDiag, pairCenteredInter d n p u at hζ_eq
      refine ⟨by linarith, ?_⟩
      have hm_nn : 0 ≤ m := hm_pos'.le
      linarith
    set A := sparseGramMatrix d n X
    have hH : A.IsHermitian := (posSemidef_sparseGramMatrix d n X).isHermitian
    have hlam_min_pos : 0 < A.lambdaMin := lt_trans (by positivity) hu2
    have hA_posDef : A.PosDef := by
      have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd1
      exact hH.posDef_iff_eigenvalues_pos.mpr fun k ↦
        lt_of_lt_of_le hlam_min_pos (hH.lambdaMin_le_eigenvalues k)
    have hc_posDef : A.PosDef ∧ IsUnit A := ⟨hA_posDef, hA_posDef.isUnit⟩
    have hlam1 : m * (Real.sqrt (d : ℝ))⁻¹ ≤ A.lambdaMax := by
      simpa [A, hidx, m] using lambdaMax_sparseGramMatrix_ge hd hd1 hX_sparse
    have h1A1 : (allOnesVec d).ofLp ⬝ᵥ (A *ᵥ (allOnesVec d).ofLp) = m * Real.sqrt (d : ℝ) := by
      simpa [A, hidx, m] using allOnesVec_dotProduct_sparseGramMatrix hd hd1 hX_sparse
    have hζ_orth : ⟪centeredCountsVec d n X, allOnesVec d⟫ = 0 :=
      inner_centeredCountsVec_allOnesVec hd hd1 hX_sparse
    have hbern_sharp : ‖A - m • sparseUnitExpectedGram d‖ ≤
        m * ((d : ℝ) * Real.sqrt (d : ℝ))⁻¹ := hu4.le
    have hbern_weak : ‖A - m • sparseUnitExpectedGram d‖ ≤ m * (d : ℝ)⁻¹ := by
      refine hbern_sharp.trans (mul_le_mul_of_nonneg_left ?_ hm_pos'.le)
      exact inv_anti₀ hd_pos (by nlinarith)
    have hd_quad : (1 / 16 : ℝ) * (d : ℝ) * Real.sqrt (d : ℝ) ≤
        (centeredCountsVec d n X).ofLp ⬝ᵥ (A⁻¹ *ᵥ (centeredCountsVec d n X).ofLp) := by
      have hspec := zeta_inv_quadratic_ge_of_spectral_events hd16 hA_posDef hm_pos'
        hlam1 hu3.le hbern_weak hζ_orth
      calc (1 / 16 : ℝ) * (d : ℝ) * Real.sqrt (d : ℝ)
          = (8⁻¹ * (d : ℝ) / m) * ((1 / 2 : ℝ) * m * Real.sqrt (d : ℝ)) := by
            field_simp [hm_pos'.ne']; ring
        _ ≤ (8⁻¹ * (d : ℝ) / m) * ‖centeredCountsVec d n X‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hζ_ge_m (by positivity)
        _ ≤ (centeredCountsVec d n X).ofLp ⬝ᵥ (A⁻¹ *ᵥ (centeredCountsVec d n X).ofLp) := hspec
    have he_quad : (allOnesVec d).ofLp ⬝ᵥ (A⁻¹ *ᵥ (allOnesVec d).ofLp) ≤
        34 * (d : ℝ) ^ 2 / (n : ℝ) := by
      have hspec := allOnes_inv_quadratic_le_of_spectral_events hd16 hA_posDef hm_pos'
        h1A1 hlam1 hu2.le hu3.le hbern_sharp
      refine hspec.trans ?_
      calc 17 * (d : ℝ) * Real.sqrt (d : ℝ) / m
          ≤ 17 * (d : ℝ) * Real.sqrt (d : ℝ) /
              ((1 / 2 : ℝ) * (n : ℝ) * (Real.sqrt (d : ℝ))⁻¹) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hb.1
        _ = 34 * (d : ℝ) ^ 2 / (n : ℝ) := by
            field_simp [hn_pos_real.ne', hsqrt_pos.ne']
            rw [Real.sq_sqrt hd_pos.le]; ring
    have hf_quad : (allOnesVec d).ofLp ⬝ᵥ ((A⁻¹ ^ 2) *ᵥ (allOnesVec d).ofLp) ≤
        260 * (d : ℝ) ^ 3 / (n : ℝ) ^ 2 := by
      have hspec := allOnes_inv_sq_quadratic_le_of_spectral_events hd16 hA_posDef hm_pos'
        h1A1 hlam1 hu2.le hu3.le hbern_sharp
      refine hspec.trans ?_
      have hm_sq_ge : ((1 / 2 : ℝ) * (n : ℝ) * (Real.sqrt (d : ℝ))⁻¹) ^ 2 ≤ m ^ 2 :=
        pow_le_pow_left₀ (by positivity) hb.1 2
      calc 65 * (d : ℝ) ^ 2 / m ^ 2
          ≤ 65 * (d : ℝ) ^ 2 / (((1 / 2 : ℝ) * (n : ℝ) * (Real.sqrt (d : ℝ))⁻¹) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hm_sq_ge
        _ = 260 * (d : ℝ) ^ 3 / (n : ℝ) ^ 2 := by
            rw [mul_pow, inv_pow, Real.sq_sqrt hd_pos.le]
            field_simp [hn_pos_real.ne', hd_pos.ne']; ring
    exact ⟨ha, hb_zeta, hc_posDef, hd_quad, he_quad, hf_quad⟩
  have hmeas_Z : MeasurableSet
      {Z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ |
        QuadraticFormsGoodEvent d n (fun i ↦ (Z i).1)} := by
    have hproj : Continuous
        (fun (Z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (i : Fin n) ↦ (Z i).1) :=
      continuous_pi fun i ↦ continuous_fst.comp (continuous_apply i)
    exact (measurableSet_quadraticFormsGoodEvent d n).preimage hproj.measurable
  have hlaw := (measurePreserving_latentSampleVec d n).hasLaw
  rw [← hlaw.measureReal_eq hmeas_Z]
  exact hGoodLatent_prob.trans (measureReal_mono hGoodLatent_imp)

/-- **Simultaneous high-probability quadratic-form bounds (general i.i.d. covariates)**:
for any probability space `(Ω, P)` and independent covariate vectors
`X : Fin n → Ω → EuclideanSpace ℝ (Fin d)` each distributed as `(badDistMeasure d).map Prod.fst`,
if `IsSquare d`, `256 ≤ d`, and `256 * (d : ℝ) ^ 3 * Real.log (d : ℝ) ≤ (n : ℝ)`, then
`QuadraticFormsGoodEvent d n (fun i ↦ X i ω)` holds with probability at least `1 / 2`. -/
theorem bounds_on_quadratic_forms_covariates {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d n : ℕ} (hd : IsSquare d) (hd256 : 256 ≤ d)
    (hn : 256 * (d : ℝ) ^ 3 * Real.log (d : ℝ) ≤ (n : ℝ))
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hX_ind : iIndepFun X P)
    (hX_law : ∀ i : Fin n, HasLaw (X i) ((badDistMeasure d).map Prod.fst) P) :
    (1 / 2 : ℝ) ≤ P.real {ω : Ω | QuadraticFormsGoodEvent d n (fun i ↦ X i ω)} := by
  have hpi_cov : MeasurePreserving
      (fun (Z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (i : Fin n) ↦ (Z i).1)
      (Measure.pi fun _ : Fin n ↦ badDistMeasure d)
      (Measure.pi fun _ : Fin n ↦ (badDistMeasure d).map Prod.fst) :=
    measurePreserving_pi (fun _ ↦ badDistMeasure d)
      (fun _ ↦ (badDistMeasure d).map Prod.fst)
      (fun _ ↦ ⟨measurable_fst, rfl⟩)
  have hX_vec_law : HasLaw (fun ω (i : Fin n) ↦ X i ω)
      (Measure.pi fun _ : Fin n ↦ (badDistMeasure d).map Prod.fst) P := by
    refine ⟨AEMeasurable.of_eval fun i ↦ (hX_law i).aemeasurable, ?_⟩
    rw [hX_ind.map_fun_eq_pi_map fun i ↦ (hX_law i).aemeasurable]
    congr 1; funext i; exact (hX_law i).map_eq
  rw [hX_vec_law.measureReal_eq (measurableSet_quadraticFormsGoodEvent d n),
    ← hpi_cov.hasLaw.measureReal_eq (measurableSet_quadraticFormsGoodEvent d n)]
  exact bounds_on_quadratic_forms_pi hd hd256 hn

/-- **Simultaneous high-probability quadratic-form bounds (general i.i.d. sample pairs)**:
for any probability space `(Ω, P)` and independent sample pairs
`Z : Fin n → Ω → EuclideanSpace ℝ (Fin d) × ℝ` each with law `badDistMeasure d`, if `IsSquare d`,
`256 ≤ d`, and `256 * (d : ℝ) ^ 3 * Real.log (d : ℝ) ≤ (n : ℝ)`, then
`QuadraticFormsGoodEvent d n (fun i ↦ (Z i ω).1)` holds with probability at least `1 / 2`. -/
theorem bounds_on_quadratic_forms {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d n : ℕ} (hd : IsSquare d) (hd256 : 256 ≤ d)
    (hn : 256 * (d : ℝ) ^ 3 * Real.log (d : ℝ) ≤ (n : ℝ))
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin d) × ℝ} (hZ_ind : iIndepFun Z P)
    (hZ_law : ∀ i : Fin n, HasLaw (Z i) (badDistMeasure d) P) :
    (1 / 2 : ℝ) ≤ P.real {ω : Ω | QuadraticFormsGoodEvent d n (fun i ↦ (Z i ω).1)} := by
  have hX_ind : iIndepFun (fun i ω ↦ (Z i ω).1) P :=
    hZ_ind.comp (fun _ p ↦ p.1) (fun _ ↦ measurable_fst)
  have hX_law : ∀ i : Fin n, HasLaw (fun ω ↦ (Z i ω).1) ((badDistMeasure d).map Prod.fst) P :=
    fun i ↦ (hasLaw_map measurable_fst.aemeasurable).comp (hZ_law i)
  exact bounds_on_quadratic_forms_covariates hd hd256 hn hX_ind hX_law

/-- Concrete intended-domain non-vacuity witness at `d = 256 = 16 ^ 2` and `n = 256 ^ 5`:
all hypotheses of `bounds_on_quadratic_forms_pi` hold jointly and `QuadraticFormsGoodEvent 256 n`
is non-empty. -/
theorem exists_quadraticFormsGoodEvent_256 :
    ∃ X : Fin (256 ^ 5) → EuclideanSpace ℝ (Fin 256),
      QuadraticFormsGoodEvent 256 (256 ^ 5) X := by
  have hd : IsSquare 256 := ⟨16, by norm_num⟩
  have hd256 : 256 ≤ 256 := le_rfl
  have hlog : Real.log (256 : ℝ) ≤ 256 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hn : 256 * (256 : ℝ) ^ 3 * Real.log (256 : ℝ) ≤ ((256 ^ 5 : ℕ) : ℝ) := by
    push_cast; nlinarith
  have hprob := bounds_on_quadratic_forms_pi (n := 256 ^ 5) hd hd256 hn
  by_contra hempty
  push Not at hempty
  have hset0 : {Z : Fin (256 ^ 5) → EuclideanSpace ℝ (Fin 256) × ℝ |
      QuadraticFormsGoodEvent 256 (256 ^ 5) (fun i ↦ (Z i).1)} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun Z hZ ↦ hempty (fun i ↦ (Z i).1) hZ
  rw [hset0, measureReal_empty] at hprob
  norm_num at hprob

end MainConcentrationTheorem

end Papers.arxiv_2009_09304
