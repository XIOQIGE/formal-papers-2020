module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Schaden, Elisabeth Ullmann,
   "Asymptotic Analysis of Multilevel Best Linear Unbiased Estimators", arXiv:2012.03658,
   https://arxiv.org/abs/2012.03658. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03658.SAOBOptimality
public import Papers.arxiv_2012_03658.RichardsonEstimates
public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Section 5 Academic Gaussian Model, ACV-MF Estimator, and Sign-Pattern Obstruction

Formalizes the Section 5 academic Gaussian model, the coefficient and relative-variance error
metrics, the Section 6
approximate control variate multifidelity estimator $\mathrm{ACV\text{-}MF}$, its alternating
sign condition, the checkerboard sign-pattern obstruction preventing
$\mathrm{ACV\text{-}MF}$ from realizing third-order Richardson extrapolation ($\mathrm{RE}, 3$)
group combinations, and an end-to-end joint non-vacuity witness on the infinite-product Gaussian
probability space under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_03658.stdGaussianSeqMeasure`,
  `Papers.arxiv_2012_03658.academicToyCholesky`,
  `Papers.arxiv_2012_03658.academicToyZ`,
  `Papers.arxiv_2012_03658.academicToyCoeff`,
  `Papers.arxiv_2012_03658.academicToyModel`,
  `Papers.arxiv_2012_03658.academicToyCost`,
  `Papers.arxiv_2012_03658.academicToyGamma`,
  `Papers.arxiv_2012_03658.academicToyCholesky_mul_transpose`,
  `Papers.arxiv_2012_03658.academicToyExpansion_hasPathwiseExpansion`,
  `Papers.arxiv_2012_03658.posDef_modelCovMatrix_academicToyModel`.
- `Papers.arxiv_2012_03658.saobCoefficientError`,
  `Papers.arxiv_2012_03658.saobCoefficientError_nonneg`,
  `Papers.arxiv_2012_03658.saobCoefficientError_eq_zero_iff`,
  `Papers.arxiv_2012_03658.saobRelativeVarianceError`,
  `Papers.arxiv_2012_03658.saobRelativeVarianceError_nonneg`.
- `Papers.arxiv_2012_03658.acvmfGroup`,
  `Papers.arxiv_2012_03658.acvmfCoeff`,
  `Papers.arxiv_2012_03658.acvmfCoeff_eq_zero_of_notMem`,
  `Papers.arxiv_2012_03658.sum_acvmfCoeff_eq`,
  `Papers.arxiv_2012_03658.acvmfEstimator`,
  `Papers.arxiv_2012_03658.acvmfEstimator_eq_classical_form`,
  `Papers.arxiv_2012_03658.integral_acvmfEstimator`,
  `Papers.arxiv_2012_03658.acvmf_sign_equality`,
  `Papers.arxiv_2012_03658.reVector_checkerboard_sign_obstruction`.
- `Papers.arxiv_2012_03658.witness_academicToy_saob_and_re_nonvacuous`.

## Source correspondence

- `\label{section_re_convergence_to_saob}`, `\label{equation_numerics_toy_problem}`:
  `stdGaussianSeqMeasure`, `academicToyCholesky`, `academicToyZ`, `academicToyCoeff`,
  `academicToyModel`, `academicToyCost`, `academicToyGamma`,
  `academicToyCholesky_mul_transpose`, `academicToyExpansion_hasPathwiseExpansion`,
  `posDef_modelCovMatrix_academicToyModel`.
- `\label{equation_coefficient_error}`, `\label{equation_variance_error}`:
  `saobCoefficientError`, `saobRelativeVarianceError`.
- `\label{section_acv}`,
  `\label{equation_acv_sign_equality}`: `acvmfGroup`, `acvmfCoeff`, `acvmfEstimator`,
  `acvmfEstimator_eq_classical_form`, `integral_acvmfEstimator`, `acvmf_sign_equality`,
  `reVector_checkerboard_sign_obstruction`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_03658

open Finset MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators ENNReal Matrix

/-! ### 1. Section 5 Academic Gaussian Model and Error Metrics -/

section AcademicToyModel

private lemma sum_fin_eq_sum_range_toy {α : Type*} [AddCommMonoid α] (n : ℕ) (f : Fin n → α) :
    ∑ i : Fin n, f i = ∑ j ∈ Finset.range n, if hj : j < n then f ⟨j, hj⟩ else 0 := by
  refine Finset.sum_bij (fun i _ ↦ i.val) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_range.mpr i.isLt
  · intro i₁ _ i₂ _ h; exact Fin.ext h
  · intro j hj; exact ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩
  · intro i _; rw [dite_eq_left i.isLt]

private lemma memLp_finset_sum_toy {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_mem : MemLp (f a) 2 μ := hf a (Finset.mem_insert_self a s)
    have hs_mem : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [hsum]
    exact ha_mem.add hs_mem

private lemma integral_sq_add_le_toy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, (f ω + g ω) ^ 2 ∂μ ≤ 2 * ∫ ω, f ω ^ 2 ∂μ + 2 * ∫ ω, g ω ^ 2 ∂μ := by
  have hf2 : Integrable (fun ω ↦ f ω ^ 2) μ := hf.integrable_sq
  have hg2 : Integrable (fun ω ↦ g ω ^ 2) μ := hg.integrable_sq
  have hfg2 : Integrable (fun ω ↦ (f ω + g ω) ^ 2) μ := (hf.add hg).integrable_sq
  have hpoint : ∀ ω, (f ω + g ω) ^ 2 ≤ 2 * f ω ^ 2 + 2 * g ω ^ 2 := fun ω ↦ by
    nlinarith [sq_nonneg (f ω - g ω)]
  calc ∫ ω, (f ω + g ω) ^ 2 ∂μ
      ≤ ∫ ω, (2 * f ω ^ 2 + 2 * g ω ^ 2) ∂μ :=
        integral_mono hfg2 ((hf2.const_mul 2).add (hg2.const_mul 2)) hpoint
    _ = 2 * ∫ ω, f ω ^ 2 ∂μ + 2 * ∫ ω, g ω ^ 2 ∂μ := by
        rw [integral_add (hf2.const_mul 2) (hg2.const_mul 2),
          integral_const_mul, integral_const_mul]

/-- Standard product Gaussian probability measure on $\mathbb{R}^\mathbb{N}$, providing countably
many i.i.d. $\mathcal{N}(0, 1)$ coordinates. -/
noncomputable def stdGaussianSeqMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1

/-- Definitional expansion of `stdGaussianSeqMeasure`. -/
lemma stdGaussianSeqMeasure_def :
    stdGaussianSeqMeasure = Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1 := by rfl

instance instIsProbabilityMeasureStdGaussianSeqMeasure :
    IsProbabilityMeasure stdGaussianSeqMeasure := by
  rw [stdGaussianSeqMeasure_def]
  infer_instance

private lemma memLp_eval_stdGaussianSeq (n : ℕ) :
    MemLp (fun ω : ℕ → ℝ ↦ ω n) 2 stdGaussianSeqMeasure := by
  have hmp : MeasurePreserving (Function.eval n) stdGaussianSeqMeasure (gaussianReal 0 1) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) n
  exact (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving hmp

private lemma integral_sq_eval_stdGaussianSeq (n : ℕ) :
    ∫ ω, (ω n) ^ 2 ∂stdGaussianSeqMeasure = 1 := by
  have hmap : stdGaussianSeqMeasure.map (Function.eval n) = gaussianReal 0 1 :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) n).map_eq
  have h1 : ∫ ω, (ω n) ^ 2 ∂stdGaussianSeqMeasure = ∫ x, x ^ 2 ∂gaussianReal 0 1 := by
    have hm := integral_map (μ := stdGaussianSeqMeasure) (φ := Function.eval n)
      (f := fun x : ℝ ↦ x ^ 2) (measurable_pi_apply n).aemeasurable
      ((continuous_pow 2).aestronglyMeasurable)
    rw [hmap] at hm
    exact hm.symm
  rw [h1]
  have hvar : variance (fun x : ℝ ↦ x) (gaussianReal 0 1) = (1 : ℝ) := by simp
  have hmean : ∫ x, x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
  have hid : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 1) :=
    memLp_id_gaussianReal (μ := 0) (v := 1) 2
  rw [variance_eq_sub hid, hmean] at hvar
  simp only [Pi.pow_apply] at hvar
  linarith

/-- Lower-triangular Cholesky factor $L$ of the $4 \times 4$ exponential correlation matrix
$Q_{ij} = \exp(-|i - j|)$, satisfying $L L^\top = Q$. -/
noncomputable def academicToyCholesky : Fin 4 → Fin 4 → ℝ :=
  fun i j ↦
    if j.val = 0 then Real.exp (-(i.val : ℝ))
    else if j.val ≤ i.val then
      Real.sqrt (1 - Real.exp (-2)) * Real.exp (-((i.val - j.val : ℕ) : ℝ))
    else 0

/-- Definitional expansion of `academicToyCholesky`. -/
lemma academicToyCholesky_def :
    academicToyCholesky =
      fun i j ↦
        if j.val = 0 then Real.exp (-(i.val : ℝ))
        else if j.val ≤ i.val then
          Real.sqrt (1 - Real.exp (-2)) * Real.exp (-((i.val - j.val : ℕ) : ℝ))
        else 0 := by rfl

/-- Evaluation of `academicToyCholesky`. -/
@[simp, grind =]
lemma academicToyCholesky_apply (i j : Fin 4) :
    academicToyCholesky i j =
      if j.val = 0 then Real.exp (-(i.val : ℝ))
      else if j.val ≤ i.val then
        Real.sqrt (1 - Real.exp (-2)) * Real.exp (-((i.val - j.val : ℕ) : ℝ))
      else 0 := by rfl

/-- Exact quantity of interest $Z(\omega)$ in the Section 5 academic model. -/
noncomputable def academicToyZ (ω : ℕ → ℝ) : ℝ :=
  ∑ j : Fin 4, academicToyCholesky 0 j * ω j.val

/-- Definitional expansion of `academicToyZ`. -/
lemma academicToyZ_def :
    academicToyZ = fun ω ↦ ∑ j : Fin 4, academicToyCholesky 0 j * ω j.val := by rfl

/-- Evaluation of `academicToyZ`. -/
@[simp, grind =]
lemma academicToyZ_apply (ω : ℕ → ℝ) :
    academicToyZ ω = ∑ j : Fin 4, academicToyCholesky 0 j * ω j.val := by rfl

/-- Expansion coefficients $c_k(\omega)$ ($k \in \{2, 3, 4\}$) in the Section 5 academic model,
jointly Gaussian with $(Z, c_2, c_3, c_4)^\top \sim \mathcal{N}(0, Q)$ where
$Q_{ij} = \exp(-|i - j|)$. -/
noncomputable def academicToyCoeff (k : ℕ) (ω : ℕ → ℝ) : ℝ :=
  if hk : k - 1 < 4 then
    ∑ j : Fin 4, academicToyCholesky ⟨k - 1, hk⟩ j * ω j.val
  else 0

/-- Definitional expansion of `academicToyCoeff`. -/
lemma academicToyCoeff_def :
    academicToyCoeff = fun k ω ↦
      if hk : k - 1 < 4 then
        ∑ j : Fin 4, academicToyCholesky ⟨k - 1, hk⟩ j * ω j.val
      else 0 := by rfl

/-- Evaluation of `academicToyCoeff`. -/
@[simp, grind =]
lemma academicToyCoeff_apply (k : ℕ) (ω : ℕ → ℝ) :
    academicToyCoeff k ω =
      if hk : k - 1 < 4 then
        ∑ j : Fin 4, academicToyCholesky ⟨k - 1, hk⟩ j * ω j.val
      else 0 := by rfl

/-- Level-$\ell$ model $Z_\ell(\omega)$ of the Section 5 academic model with base accuracy shift
$\ell_0$. -/
noncomputable def academicToyModel (ℓ₀ ℓ : ℕ) (ω : ℕ → ℝ) : ℝ :=
  academicToyZ ω +
    ∑ k ∈ Finset.Icc 2 4, academicToyCoeff k ω * (2 : ℝ) ^ (-(((k - 1) * (ℓ + ℓ₀) : ℕ) : ℝ)) +
    (1 / 10 : ℝ) * ω (ℓ + 4) * (2 : ℝ) ^ (-3 * ((ℓ + ℓ₀ : ℕ) : ℝ))

/-- Definitional expansion of `academicToyModel`. -/
lemma academicToyModel_def (ℓ₀ ℓ : ℕ) :
    academicToyModel ℓ₀ ℓ = fun ω ↦
      academicToyZ ω +
        ∑ k ∈ Finset.Icc 2 4,
          academicToyCoeff k ω * (2 : ℝ) ^ (-(((k - 1) * (ℓ + ℓ₀) : ℕ) : ℝ)) +
        (1 / 10 : ℝ) * ω (ℓ + 4) * (2 : ℝ) ^ (-3 * ((ℓ + ℓ₀ : ℕ) : ℝ)) := by rfl

/-- Evaluation of `academicToyModel`. -/
@[simp, grind =]
lemma academicToyModel_apply (ℓ₀ ℓ : ℕ) (ω : ℕ → ℝ) :
    academicToyModel ℓ₀ ℓ ω =
      academicToyZ ω +
        ∑ k ∈ Finset.Icc 2 4,
          academicToyCoeff k ω * (2 : ℝ) ^ (-(((k - 1) * (ℓ + ℓ₀) : ℕ) : ℝ)) +
        (1 / 10 : ℝ) * ω (ℓ + 4) * (2 : ℝ) ^ (-3 * ((ℓ + ℓ₀ : ℕ) : ℝ)) := by rfl

/-- Artificial model evaluation cost $\mathrm{Cost}(Z_\ell) = 4^{\ell - 1}$ in the Section 5
academic model. -/
noncomputable def academicToyCost (ℓ : ℕ) : ℝ := (4 : ℝ) ^ (ℓ - 1)

/-- Definitional expansion of `academicToyCost`. -/
lemma academicToyCost_def : academicToyCost = fun ℓ ↦ (4 : ℝ) ^ (ℓ - 1) := by rfl

/-- Evaluation of `academicToyCost`. -/
@[simp, grind =]
lemma academicToyCost_apply (ℓ : ℕ) : academicToyCost ℓ = (4 : ℝ) ^ (ℓ - 1) := by rfl

/-- Rate sequence $\gamma(j) = j - 1$ for the Section 5 academic model
($\gamma(1) = 0, \gamma(2) = 1, \gamma(3) = 2, \gamma(4) = 3$). -/
def academicToyGamma (j : ℕ) : ℝ := ((j - 1 : ℕ) : ℝ)

/-- Definitional expansion of `academicToyGamma`. -/
lemma academicToyGamma_def : academicToyGamma = fun j ↦ ((j - 1 : ℕ) : ℝ) := by rfl

/-- Evaluation of `academicToyGamma`. -/
@[simp, grind =]
lemma academicToyGamma_apply (j : ℕ) : academicToyGamma j = ((j - 1 : ℕ) : ℝ) := by rfl

/-- The covariance of $(Z, c_2, c_3, c_4)$ in the Section 5 academic model equals
$Q_{ij} = \exp(-|i - j|)$. -/
theorem academicToyCholesky_mul_transpose (i k : Fin 4) :
    ∑ j : Fin 4, academicToyCholesky i j * academicToyCholesky k j =
      Real.exp (-|((i.val : ℝ) - (k.val : ℝ))|) := by
  have h1 : ∀ a b : ℕ, a ≤ b →
      ∑ j ∈ Finset.range (a + 1),
        (if j = 0 then Real.exp (-(a : ℝ))
         else Real.sqrt (1 - Real.exp (-2)) * Real.exp (-((a - j : ℕ) : ℝ))) *
        (if j = 0 then Real.exp (-(b : ℝ))
         else Real.sqrt (1 - Real.exp (-2)) * Real.exp (-((b - j : ℕ) : ℝ))) =
      Real.exp (-((b : ℝ) - (a : ℝ))) := by
    intro a b hab
    have hexp_lt : Real.exp (-2 : ℝ) < 1 := by
      rw [Real.exp_lt_one_iff]
      norm_num
    have hsq : Real.sqrt (1 - Real.exp (-2)) ^ 2 = 1 - Real.exp (-2) :=
      Real.sq_sqrt (by linarith)
    induction a with
    | zero =>
      simp [Real.exp_zero]
    | succ a ih =>
      rw [Finset.sum_range_succ]
      have hterm :
          (if a + 1 = 0 then Real.exp (-((a + 1 : ℕ) : ℝ))
           else Real.sqrt (1 - Real.exp (-2)) *
             Real.exp (-((a + 1 - (a + 1) : ℕ) : ℝ))) *
          (if a + 1 = 0 then Real.exp (-(b : ℝ))
           else Real.sqrt (1 - Real.exp (-2)) *
             Real.exp (-((b - (a + 1) : ℕ) : ℝ))) =
          (1 - Real.exp (-2)) * Real.exp (-((b : ℝ) - ((a + 1 : ℕ) : ℝ))) := by
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.sub_self,
          Nat.cast_zero, neg_zero, Real.exp_zero, mul_one]
        have hsub : ((b - (a + 1) : ℕ) : ℝ) = (b : ℝ) - ((a + 1 : ℕ) : ℝ) :=
          Nat.cast_sub hab
        rw [hsub]
        calc Real.sqrt (1 - Real.exp (-2)) *
              (Real.sqrt (1 - Real.exp (-2)) * Real.exp (-((b : ℝ) - ((a + 1 : ℕ) : ℝ))))
            = Real.sqrt (1 - Real.exp (-2)) ^ 2 *
                Real.exp (-((b : ℝ) - ((a + 1 : ℕ) : ℝ))) := by ring
          _ = (1 - Real.exp (-2)) * Real.exp (-((b : ℝ) - ((a + 1 : ℕ) : ℝ))) := by rw [hsq]
      have hprev :
          ∑ j ∈ Finset.range (a + 1),
            (if j = 0 then Real.exp (-((a + 1 : ℕ) : ℝ))
             else Real.sqrt (1 - Real.exp (-2)) * Real.exp (-((a + 1 - j : ℕ) : ℝ))) *
            (if j = 0 then Real.exp (-(b : ℝ))
             else Real.sqrt (1 - Real.exp (-2)) * Real.exp (-((b - j : ℕ) : ℝ))) =
          Real.exp (-1) *
            ∑ j ∈ Finset.range (a + 1),
              (if j = 0 then Real.exp (-(a : ℝ))
               else Real.sqrt (1 - Real.exp (-2)) * Real.exp (-((a - j : ℕ) : ℝ))) *
              (if j = 0 then Real.exp (-(b : ℝ))
               else Real.sqrt (1 - Real.exp (-2)) * Real.exp (-((b - j : ℕ) : ℝ))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hja : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        split_ifs with hj0
        · have heq : Real.exp (-((a + 1 : ℕ) : ℝ)) = Real.exp (-1) * Real.exp (-(a : ℝ)) := by
            rw [← Real.exp_add]
            congr 1
            push_cast
            ring
          rw [heq]
          ring
        · have hsub1 : ((a + 1 - j : ℕ) : ℝ) = ((a - j : ℕ) : ℝ) + 1 := by
            have : a + 1 - j = (a - j) + 1 := by omega
            rw [this]
            push_cast
            rfl
          have heq : Real.exp (-((a + 1 - j : ℕ) : ℝ)) =
              Real.exp (-1) * Real.exp (-((a - j : ℕ) : ℝ)) := by
            rw [hsub1, ← Real.exp_add]
            congr 1
            ring
          rw [heq]
          ring
      rw [hterm, hprev, ih (by omega), ← Real.exp_add]
      have hcomb :
          Real.exp (-1 + -((b : ℝ) - (a : ℝ))) =
            Real.exp (-2) * Real.exp (-((b : ℝ) - ((a + 1 : ℕ) : ℝ))) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [hcomb]
      ring
  have hsym : ∀ x y : Fin 4, x.val ≤ y.val →
      ∑ j : Fin 4, academicToyCholesky x j * academicToyCholesky y j =
        Real.exp (-((y.val : ℝ) - (x.val : ℝ))) := by
    intro x y hxy
    rw [sum_fin_eq_sum_range_toy]
    have hsub : Finset.range (x.val + 1) ⊆ Finset.range 4 :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · have hcongr :
          ∑ n ∈ Finset.range (x.val + 1),
            (if hn : n < 4 then
              academicToyCholesky x ⟨n, hn⟩ * academicToyCholesky y ⟨n, hn⟩
            else 0) =
          ∑ j ∈ Finset.range (x.val + 1),
            (if j = 0 then Real.exp (-(x.val : ℝ))
             else Real.sqrt (1 - Real.exp (-2)) * Real.exp (-((x.val - j : ℕ) : ℝ))) *
            (if j = 0 then Real.exp (-(y.val : ℝ))
             else Real.sqrt (1 - Real.exp (-2)) * Real.exp (-((y.val - j : ℕ) : ℝ))) := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hnx : n ≤ x.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        have hn4 : n < 4 := by omega
        have hny : n ≤ y.val := le_trans hnx hxy
        rw [dite_eq_left (by omega)]
        simp only [academicToyCholesky_apply, hnx, hny, ↓reduceIte]
      rw [hcongr]
      exact h1 x.val y.val hxy
    · intro n hn4 hnx
      rw [Finset.mem_range] at hn4 hnx
      rw [dite_eq_left (by omega)]
      have hgt : ¬ (n ≤ x.val) := by omega
      have hne0 : n ≠ 0 := by omega
      simp [academicToyCholesky_apply, hne0, hgt]
  rcases le_total i.val k.val with hik | hki
  · rw [hsym i k hik]
    have hcast : (i.val : ℝ) ≤ (k.val : ℝ) := Nat.cast_le.mpr hik
    rw [abs_of_nonpos (by linarith)]
    congr 1
    ring
  · rw [Finset.sum_congr rfl fun j _ ↦ mul_comm _ _]
    rw [hsym k i hki]
    have hcast : (k.val : ℝ) ≤ (i.val : ℝ) := Nat.cast_le.mpr hki
    rw [abs_of_nonneg (by linarith)]

/-- The Section 5 academic model satisfies
`HasPathwiseExpansion` on the genuine Gaussian probability space `stdGaussianSeqMeasure` with
$q = 4$, $\gamma = (0, 1, 2, 3)$, $\mathrm{Cost}(Z_\ell) = 4^{\ell - 1}$, and
$\gamma_{\mathrm{cost}} = 2$. -/
theorem academicToyExpansion_hasPathwiseExpansion (ℓ₀ : ℕ) :
    HasPathwiseExpansion
      academicToyZ
      (academicToyModel ℓ₀)
      academicToyCost
      stdGaussianSeqMeasure
      4
      academicToyGamma
      2 := by
  have hmemZ : MemLp academicToyZ 2 stdGaussianSeqMeasure :=
    memLp_finset_sum_toy fun j _ ↦ (memLp_eval_stdGaussianSeq j.val).const_mul _
  have hmemC : ∀ k : ℕ, MemLp (academicToyCoeff k) 2 stdGaussianSeqMeasure := by
    intro k
    by_cases hk : k - 1 < 4
    · have heq : academicToyCoeff k = fun ω ↦
          ∑ j : Fin 4, academicToyCholesky ⟨k - 1, hk⟩ j * ω j.val := by
        ext ω
        simp [academicToyCoeff_apply, hk]
      rw [heq]
      exact memLp_finset_sum_toy fun j _ ↦ (memLp_eval_stdGaussianSeq j.val).const_mul _
    · have heq : academicToyCoeff k = fun _ ↦ (0 : ℝ) := by
        ext ω
        simp [academicToyCoeff_apply, hk]
      rw [heq]
      exact memLp_const 0
  refine
    { one_le_q := by omega
      gamma_one := by simp [academicToyGamma_apply]
      gamma_strictMono := ?_
      gammaCost_pos := by norm_num
      memLp_Z := hmemZ
      memLp_ZSeq := ?_
      exists_expansion := ?_
      exists_cost_bound := ?_ }
  · intro a ha b hb hab
    simp only [Set.mem_Icc] at ha hb
    simp only [academicToyGamma_apply]
    exact_mod_cast (by omega : a - 1 < b - 1)
  · intro ℓ _
    refine (hmemZ.add (memLp_finset_sum_toy fun k _ ↦ (hmemC k).mul_const _)).add ?_
    exact ((memLp_eval_stdGaussianSeq (ℓ + 4)).const_mul _).mul_const _
  · let cCoeff : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦
      academicToyCoeff j ω * (2 : ℝ) ^ (-((ℓ₀ : ℝ) * academicToyGamma j))
    let Crem : ℝ :=
      2 * (∫ ω, academicToyCoeff 4 ω ^ 2 ∂stdGaussianSeqMeasure + 1)
    have hCrem_pos : 0 < Crem := by
      have hnn : 0 ≤ ∫ ω, academicToyCoeff 4 ω ^ 2 ∂stdGaussianSeqMeasure :=
        integral_nonneg fun _ ↦ sq_nonneg _
      linarith
    refine ⟨cCoeff, Crem, 1, hCrem_pos, ?_, ?_⟩
    · intro j _ _
      exact (hmemC j).mul_const _
    · intro ℓ hℓ
      have hrem_eq : ∀ ω,
          academicToyModel ℓ₀ ℓ ω - academicToyZ ω -
            ∑ j ∈ Finset.Ico 2 4, cCoeff j ω * (2 : ℝ) ^ (-(ℓ : ℝ) * academicToyGamma j) =
          academicToyCoeff 4 ω * (2 : ℝ) ^ (-3 * ((ℓ + ℓ₀ : ℕ) : ℝ)) +
            (1 / 10 : ℝ) * ω (ℓ + 4) * (2 : ℝ) ^ (-3 * ((ℓ + ℓ₀ : ℕ) : ℝ)) := by
        intro ω
        dsimp only [academicToyModel, cCoeff]
        have hIcc : Finset.Icc 2 4 = insert 4 (Finset.Ico 2 4) := by decide
        have h4not : (4 : ℕ) ∉ Finset.Ico 2 4 := by decide
        rw [hIcc, Finset.sum_insert h4not]
        have h23 :
            ∑ k ∈ Finset.Ico 2 4,
              academicToyCoeff k ω * (2 : ℝ) ^ (-(((k - 1) * (ℓ + ℓ₀) : ℕ) : ℝ)) =
            ∑ j ∈ Finset.Ico 2 4,
              academicToyCoeff j ω * (2 : ℝ) ^ (-((ℓ₀ : ℝ) * academicToyGamma j)) *
                (2 : ℝ) ^ (-(ℓ : ℝ) * academicToyGamma j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 2
          simp only [academicToyGamma_apply]
          push_cast
          ring
        have h4pow :
            (2 : ℝ) ^ (-(((4 - 1) * (ℓ + ℓ₀) : ℕ) : ℝ)) =
              (2 : ℝ) ^ (-3 * ((ℓ + ℓ₀ : ℕ) : ℝ)) := by
          congr 1
          push_cast
          ring
        rw [h23, h4pow]
        ring
      simp_rw [hrem_eq]
      let f1 : (ℕ → ℝ) → ℝ := fun ω ↦
        academicToyCoeff 4 ω * (2 : ℝ) ^ (-3 * ((ℓ + ℓ₀ : ℕ) : ℝ))
      let f2 : (ℕ → ℝ) → ℝ := fun ω ↦
        (1 / 10 : ℝ) * ω (ℓ + 4) * (2 : ℝ) ^ (-3 * ((ℓ + ℓ₀ : ℕ) : ℝ))
      have hf1 : MemLp f1 2 stdGaussianSeqMeasure := (hmemC 4).mul_const _
      have hf2 : MemLp f2 2 stdGaussianSeqMeasure :=
        ((memLp_eval_stdGaussianSeq (ℓ + 4)).const_mul _).mul_const _
      have hpow_le :
          ((2 : ℝ) ^ (-3 * ((ℓ + ℓ₀ : ℕ) : ℝ))) ^ 2 ≤
            (2 : ℝ) ^ (-2 * (ℓ : ℝ) * academicToyGamma 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        simp only [academicToyGamma_apply]
        push_cast
        have hℓ₀nn : (0 : ℝ) ≤ (ℓ₀ : ℝ) := Nat.cast_nonneg ℓ₀
        linarith
      have hI1 :
          ∫ ω, f1 ω ^ 2 ∂stdGaussianSeqMeasure =
            ((2 : ℝ) ^ (-3 * ((ℓ + ℓ₀ : ℕ) : ℝ))) ^ 2 *
              ∫ ω, academicToyCoeff 4 ω ^ 2 ∂stdGaussianSeqMeasure := by
        dsimp only [f1]
        have h : (fun ω : ℕ → ℝ ↦
            (academicToyCoeff 4 ω * (2 : ℝ) ^ (-3 * ((ℓ + ℓ₀ : ℕ) : ℝ))) ^ 2) =
            fun ω ↦ ((2 : ℝ) ^ (-3 * ((ℓ + ℓ₀ : ℕ) : ℝ))) ^ 2 *
              academicToyCoeff 4 ω ^ 2 := by
          ext ω; ring
        rw [h, integral_const_mul]
      have hI2 :
          ∫ ω, f2 ω ^ 2 ∂stdGaussianSeqMeasure =
            (1 / 100 : ℝ) * ((2 : ℝ) ^ (-3 * ((ℓ + ℓ₀ : ℕ) : ℝ))) ^ 2 := by
        dsimp only [f2]
        have h : (fun ω : ℕ → ℝ ↦
            ((1 / 10 : ℝ) * ω (ℓ + 4) * (2 : ℝ) ^ (-3 * ((ℓ + ℓ₀ : ℕ) : ℝ))) ^ 2) =
            fun ω ↦ (1 / 100 : ℝ) * ((2 : ℝ) ^ (-3 * ((ℓ + ℓ₀ : ℕ) : ℝ))) ^ 2 *
              (ω (ℓ + 4)) ^ 2 := by
          ext ω; ring
        rw [h, integral_const_mul, integral_sq_eval_stdGaussianSeq, mul_one]
      have hnnC4 : 0 ≤ ∫ ω, academicToyCoeff 4 ω ^ 2 ∂stdGaussianSeqMeasure :=
        integral_nonneg fun _ ↦ sq_nonneg _
      calc ∫ ω, (f1 ω + f2 ω) ^ 2 ∂stdGaussianSeqMeasure
          ≤ 2 * ∫ ω, f1 ω ^ 2 ∂stdGaussianSeqMeasure +
              2 * ∫ ω, f2 ω ^ 2 ∂stdGaussianSeqMeasure := integral_sq_add_le_toy hf1 hf2
        _ = 2 * (((2 : ℝ) ^ (-3 * ((ℓ + ℓ₀ : ℕ) : ℝ))) ^ 2 *
              ∫ ω, academicToyCoeff 4 ω ^ 2 ∂stdGaussianSeqMeasure) +
              2 * ((1 / 100 : ℝ) * ((2 : ℝ) ^ (-3 * ((ℓ + ℓ₀ : ℕ) : ℝ))) ^ 2) := by
            rw [hI1, hI2]
        _ ≤ 2 * (∫ ω, academicToyCoeff 4 ω ^ 2 ∂stdGaussianSeqMeasure + 1) *
              ((2 : ℝ) ^ (-3 * ((ℓ + ℓ₀ : ℕ) : ℝ))) ^ 2 := by
            have hsq_nn : 0 ≤ ((2 : ℝ) ^ (-3 * ((ℓ + ℓ₀ : ℕ) : ℝ))) ^ 2 := sq_nonneg _
            nlinarith
        _ ≤ Crem * (2 : ℝ) ^ (-2 * (ℓ : ℝ) * academicToyGamma 4) :=
            mul_le_mul_of_nonneg_left hpow_le (le_of_lt hCrem_pos)
  · refine ⟨1, zero_lt_one, fun ℓ hℓ ↦ ⟨?_, ?_⟩⟩
    · simp only [academicToyCost_apply]
      positivity
    · simp only [academicToyCost_apply]
      rw [one_mul]
      have hpow : (4 : ℝ) ^ (ℓ - 1) = (2 : ℝ) ^ (((2 * (ℓ - 1) : ℕ) : ℝ)) := by
        rw [Real.rpow_natCast, pow_mul]
        norm_num
      rw [hpow]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hle : 2 * (ℓ - 1) ≤ 2 * ℓ := by omega
      have hcast : ((2 * (ℓ - 1) : ℕ) : ℝ) ≤ ((2 * ℓ : ℕ) : ℝ) := Nat.cast_le.mpr hle
      push_cast at hcast ⊢
      linarith

/-- Square-integrability of `academicToyModel ℓ₀ (i.val + 1)` under `stdGaussianSeqMeasure`. -/
lemma memLp_academicToyModel (ℓ₀ : ℕ) {L : ℕ} (i : Fin L) :
    MemLp (academicToyModel ℓ₀ (i.val + 1)) 2 stdGaussianSeqMeasure :=
  (academicToyExpansion_hasPathwiseExpansion ℓ₀).memLp_ZSeq (i.val + 1) (by omega)

/-- Strict positive definiteness of the model covariance matrix
$C = \mathrm{Cov}(Z_1, \dots, Z_L)$ for the Section 5 academic Gaussian model at every number of
levels $L$ and base shift $\ell_0$,
proved via orthogonal coordinate decomposition on `stdGaussianSeqMeasure`. -/
theorem posDef_modelCovMatrix_academicToyModel (L ℓ₀ : ℕ) :
    (modelCovMatrix (fun i : Fin L ↦ academicToyModel ℓ₀ (i.val + 1))
      stdGaussianSeqMeasure).PosDef := by
  have hmem : ∀ i : Fin L, MemLp (academicToyModel ℓ₀ (i.val + 1)) 2 stdGaussianSeqMeasure :=
    memLp_academicToyModel ℓ₀
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_modelCovMatrix _ _)) fun v hv ↦ ?_
  simp only [star_trivial, ← variance_linearComb_eq_dotProduct_mulVec hmem v]
  let s : Finset ℕ := Finset.range (L + 5)
  let baseCoeff : Fin 4 → ℝ := fun j ↦
    ∑ i : Fin L, v i * (academicToyCholesky 0 j +
      ∑ k ∈ Finset.Icc 2 4,
        (if hk : k - 1 < 4 then academicToyCholesky ⟨k - 1, hk⟩ j else 0) *
          (2 : ℝ) ^ (-(((k - 1) * (i.val + 1 + ℓ₀) : ℕ) : ℝ)))
  let noiseCoeff : Fin L → ℝ := fun i ↦
    (1 / 10 : ℝ) * (2 : ℝ) ^ (-3 * ((i.val + 1 + ℓ₀ : ℕ) : ℝ))
  let a : ℕ → ℝ := fun n ↦
    (if hn : n < 4 then baseCoeff ⟨n, hn⟩ else 0) +
    (if hn5 : 5 ≤ n ∧ n < L + 5 then v ⟨n - 5, by omega⟩ * noiseCoeff ⟨n - 5, by omega⟩ else 0)
  have hcomb : ∀ ω : ℕ → ℝ,
      ∑ i : Fin L, v i * academicToyModel ℓ₀ (i.val + 1) ω = ∑ n ∈ s, a n * ω n := by
    intro ω
    have hsplit : ∀ i : Fin L,
        academicToyModel ℓ₀ (i.val + 1) ω =
          (∑ j : Fin 4, (academicToyCholesky 0 j +
            ∑ k ∈ Finset.Icc 2 4,
              (if hk : k - 1 < 4 then academicToyCholesky ⟨k - 1, hk⟩ j else 0) *
                (2 : ℝ) ^ (-(((k - 1) * (i.val + 1 + ℓ₀) : ℕ) : ℝ))) * ω j.val) +
          noiseCoeff i * ω (i.val + 5) := by
      intro i
      rw [academicToyModel_apply, academicToyZ_apply]
      have hidx : i.val + 1 + 4 = i.val + 5 := by omega
      rw [hidx]
      have hkSum :
          ∑ k ∈ Finset.Icc 2 4,
            academicToyCoeff k ω * (2 : ℝ) ^ (-(((k - 1) * (i.val + 1 + ℓ₀) : ℕ) : ℝ)) =
          ∑ j : Fin 4,
            (∑ k ∈ Finset.Icc 2 4,
              (if hk : k - 1 < 4 then academicToyCholesky ⟨k - 1, hk⟩ j else 0) *
                (2 : ℝ) ^ (-(((k - 1) * (i.val + 1 + ℓ₀) : ℕ) : ℝ))) * ω j.val := by
        have hkTerm : ∀ k : ℕ,
            academicToyCoeff k ω * (2 : ℝ) ^ (-(((k - 1) * (i.val + 1 + ℓ₀) : ℕ) : ℝ)) =
            ∑ j : Fin 4,
              ((if hk : k - 1 < 4 then academicToyCholesky ⟨k - 1, hk⟩ j else 0) *
                (2 : ℝ) ^ (-(((k - 1) * (i.val + 1 + ℓ₀) : ℕ) : ℝ))) * ω j.val := by
          intro k
          rw [academicToyCoeff_apply]
          split_ifs with hk
          · rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
          · simp
        simp_rw [hkTerm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul ..).symm
      rw [hkSum]
      simp only [add_mul, Finset.sum_add_distrib, noiseCoeff]
      ring
    have hsum_split :
        ∑ i : Fin L, v i * academicToyModel ℓ₀ (i.val + 1) ω =
        (∑ i : Fin L, v i * ∑ j : Fin 4,
          (academicToyCholesky 0 j +
            ∑ k ∈ Finset.Icc 2 4,
              (if hk : k - 1 < 4 then academicToyCholesky ⟨k - 1, hk⟩ j else 0) *
                (2 : ℝ) ^ (-(((k - 1) * (i.val + 1 + ℓ₀) : ℕ) : ℝ))) * ω j.val) +
        ∑ i : Fin L, v i * (noiseCoeff i * ω (i.val + 5)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsplit i, mul_add]
    have hbaseSum :
        ∑ i : Fin L, v i * ∑ j : Fin 4,
          (academicToyCholesky 0 j +
            ∑ k ∈ Finset.Icc 2 4,
              (if hk : k - 1 < 4 then academicToyCholesky ⟨k - 1, hk⟩ j else 0) *
                (2 : ℝ) ^ (-(((k - 1) * (i.val + 1 + ℓ₀) : ℕ) : ℝ))) * ω j.val =
        ∑ n ∈ s, (if hn : n < 4 then baseCoeff ⟨n, hn⟩ else 0) * ω n := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have h4 : ∑ j : Fin 4, baseCoeff j * ω j.val =
          ∑ n ∈ Finset.range 4, (if hn : n < 4 then baseCoeff ⟨n, hn⟩ else 0) * ω n := by
        rw [sum_fin_eq_sum_range_toy]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        split_ifs <;> ring
      have hsub4 : Finset.range 4 ⊆ s := Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub4]
      · simp_rw [baseCoeff, Finset.sum_mul, mul_assoc] at h4
        exact h4
      · intro n _ hnot4
        rw [Finset.mem_range] at hnot4
        rw [dite_eq_right hnot4, zero_mul]
    have hnoiseSum :
        ∑ i : Fin L, v i * (noiseCoeff i * ω (i.val + 5)) =
        ∑ n ∈ s,
          (if hn5 : 5 ≤ n ∧ n < L + 5 then
            v ⟨n - 5, by omega⟩ * noiseCoeff ⟨n - 5, by omega⟩
          else 0) * ω n := by
      have hsplit_s :
          ∑ n ∈ s,
            (if hn5 : 5 ≤ n ∧ n < L + 5 then
              v ⟨n - 5, by omega⟩ * noiseCoeff ⟨n - 5, by omega⟩
            else 0) * ω n =
          ∑ n ∈ s.filter (fun n ↦ 5 ≤ n ∧ n < L + 5),
            (if hn5 : 5 ≤ n ∧ n < L + 5 then
              v ⟨n - 5, by omega⟩ * noiseCoeff ⟨n - 5, by omega⟩
            else 0) * ω n := by
        rw [← Finset.sum_filter_add_sum_filter_not s (fun n ↦ 5 ≤ n ∧ n < L + 5)]
        have hzero_not :
            ∑ n ∈ s.filter (fun n ↦ ¬(5 ≤ n ∧ n < L + 5)),
              (if hn5 : 5 ≤ n ∧ n < L + 5 then
                v ⟨n - 5, by omega⟩ * noiseCoeff ⟨n - 5, by omega⟩
              else 0) * ω n = 0 := by
          refine Finset.sum_eq_zero fun n hn ↦ ?_
          rw [Finset.mem_filter] at hn
          rw [dite_eq_right hn.2, zero_mul]
        rw [hzero_not, add_zero]
      rw [hsplit_s]
      refine Finset.sum_bij (fun i _ ↦ i.val + 5) ?_ ?_ ?_ ?_
      · intro i _
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, by omega⟩⟩
      · intro i₁ _ i₂ _ h
        exact Fin.ext (by omega)
      · intro n hn
        rcases Finset.mem_filter.mp hn with ⟨_, hn5, hnL⟩
        exact ⟨⟨n - 5, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro i _
        have hcond : 5 ≤ i.val + 5 ∧ i.val + 5 < L + 5 := ⟨by omega, by omega⟩
        rw [dite_eq_left hcond]
        have hfin : (⟨i.val + 5 - 5, by omega⟩ : Fin L) = i := Fin.ext (by dsimp; omega)
        rw [hfin]
        dsimp only [noiseCoeff]
        ring
    rw [hsum_split, hbaseSum, hnoiseSum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [a]
    ring
  have hfun : (fun ω : ℕ → ℝ ↦ ∑ i : Fin L, v i * academicToyModel ℓ₀ (i.val + 1) ω) =
      (fun x : s → ℝ ↦ ∑ j : s, a j.val * x j) ∘ s.restrict := by
    ext ω
    rw [hcomb ω, Function.comp_apply, ← Finset.sum_coe_sort s (fun n ↦ a n * ω n)]
    rfl
  have hmap : stdGaussianSeqMeasure.map s.restrict = Measure.pi (fun _ : s ↦ gaussianReal 0 1) :=
    Measure.infinitePi_map_restrict (fun _ : ℕ ↦ gaussianReal 0 1)
  have hmem_coord : ∀ j : s, MemLp (fun y : ℝ ↦ a j.val * y) 2 (gaussianReal 0 1) := fun j ↦
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).const_mul (a j.val)
  have hsum_fn :
      (fun x : s → ℝ ↦ ∑ j : s, a j.val * x j) = ∑ j : s, fun x : s → ℝ ↦ a j.val * x j := by
    ext x
    simp
  have hvar_eq :
      variance (fun ω ↦ ∑ i : Fin L, v i * academicToyModel ℓ₀ (i.val + 1) ω)
        stdGaussianSeqMeasure =
      ∑ j : s, (a j.val) ^ 2 := by
    rw [hfun, ← variance_map]
    · rw [hmap, hsum_fn,
        variance_sum_pi (μ := fun _ : s ↦ gaussianReal 0 1)
          (X := fun j y ↦ a j.val * y) hmem_coord]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [variance_const_mul]
      have hvar1 : variance (fun y : ℝ ↦ y) (gaussianReal 0 1) = (1 : ℝ) := by simp
      rw [hvar1, mul_one]
    · exact (Finset.measurable_fun_sum Finset.univ fun j _ ↦
        measurable_const.mul (measurable_pi_apply j)).aemeasurable
    · exact (Finset.measurable_restrict s).aemeasurable
  rw [hvar_eq]
  by_contra hle
  push Not at hle
  have hzero_term : ∀ j : s, (a j.val) ^ 2 = 0 := fun j ↦ by
    have hnonneg : ∀ k ∈ (Finset.univ : Finset s), 0 ≤ (a k.val) ^ 2 := fun _ _ ↦ sq_nonneg _
    have hsum0 : ∑ k : s, (a k.val) ^ 2 = 0 :=
      le_antisymm hle (Finset.sum_nonneg hnonneg)
    exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 j (Finset.mem_univ j)
  apply hv
  ext i
  have hjMem : i.val + 5 ∈ s := Finset.mem_range.mpr (by omega)
  have ha0 : a (i.val + 5) = 0 := sq_eq_zero_iff.mp (hzero_term ⟨i.val + 5, hjMem⟩)
  have hnot4 : ¬ (i.val + 5 < 4) := by omega
  have hcond : 5 ≤ i.val + 5 ∧ i.val + 5 < L + 5 := ⟨by omega, by omega⟩
  have hfin : (⟨i.val + 5 - 5, by omega⟩ : Fin L) = i := Fin.ext (by dsimp; omega)
  simp only [a, dite_eq_right hnot4, dite_eq_left hcond, hfin, zero_add] at ha0
  have hnoise_pos : 0 < noiseCoeff i := by
    dsimp only [noiseCoeff]
    positivity
  rcases mul_eq_zero.mp ha0 with hvi | hni
  · exact hvi
  · exact absurd hni (ne_of_gt hnoise_pos)

/-- Coefficient discrepancy metric:
$r^q(\ell_0) = \left(\sum_{k = 1}^L \|\beta^{k, \mathrm{SAOB}, q}(\ell_0) -
\beta^{k, \mathrm{RE}, q}\|^2\right)^{1 / 2}$. -/
noncomputable def saobCoefficientError {L : ℕ} (βSAOB βRE : Fin L → Fin L → ℝ) : ℝ :=
  Real.sqrt (∑ k : Fin L, ∑ ℓ : Fin L, (βSAOB k ℓ - βRE k ℓ) ^ 2)

/-- Definitional expansion of `saobCoefficientError`. -/
lemma saobCoefficientError_def {L : ℕ} (βSAOB βRE : Fin L → Fin L → ℝ) :
    saobCoefficientError βSAOB βRE =
      Real.sqrt (∑ k : Fin L, ∑ ℓ : Fin L, (βSAOB k ℓ - βRE k ℓ) ^ 2) := by rfl

/-- Evaluation of `saobCoefficientError`. -/
@[simp, grind =]
lemma saobCoefficientError_apply {L : ℕ} (βSAOB βRE : Fin L → Fin L → ℝ) :
    saobCoefficientError βSAOB βRE =
      Real.sqrt (∑ k : Fin L, ∑ ℓ : Fin L, (βSAOB k ℓ - βRE k ℓ) ^ 2) := by rfl

/-- Nonnegativity of `saobCoefficientError`. -/
theorem saobCoefficientError_nonneg {L : ℕ} (βSAOB βRE : Fin L → Fin L → ℝ) :
    0 ≤ saobCoefficientError βSAOB βRE :=
  Real.sqrt_nonneg _

/-- `saobCoefficientError` vanishes if and only if the two coefficient families coincide
identically. -/
theorem saobCoefficientError_eq_zero_iff {L : ℕ} (βSAOB βRE : Fin L → Fin L → ℝ) :
    saobCoefficientError βSAOB βRE = 0 ↔ βSAOB = βRE := by
  have hnonneg : 0 ≤ ∑ k : Fin L, ∑ ℓ : Fin L, (βSAOB k ℓ - βRE k ℓ) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [saobCoefficientError_apply, Real.sqrt_eq_zero hnonneg,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _), sq_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h ↦ funext fun k ↦ funext fun ℓ ↦ h k ℓ, fun h ↦ by subst h; intro k ℓ; rfl⟩

/-- Relative variance excess:
$e^q(\ell_0) = (\mathrm{Var}(\widehat{\mu}^{\mathrm{RE}, q}_L(\ell_0)) -
\mathrm{Var}(\widehat{\mu}^{\mathrm{SAOB}, q}_L(\ell_0))) /
\mathrm{Var}(\widehat{\mu}^{\mathrm{SAOB}, q}_L(\ell_0))$. -/
noncomputable def saobRelativeVarianceError (varRE varSAOB : ℝ) : ℝ :=
  (varRE - varSAOB) / varSAOB

/-- Definitional expansion of `saobRelativeVarianceError`. -/
lemma saobRelativeVarianceError_def (varRE varSAOB : ℝ) :
    saobRelativeVarianceError varRE varSAOB = (varRE - varSAOB) / varSAOB := by rfl

/-- Evaluation of `saobRelativeVarianceError`. -/
@[simp, grind =]
lemma saobRelativeVarianceError_apply (varRE varSAOB : ℝ) :
    saobRelativeVarianceError varRE varSAOB = (varRE - varSAOB) / varSAOB := by rfl

/-- Nonnegativity of `saobRelativeVarianceError` whenever `0 < varSAOB` and
`varSAOB ≤ varRE`. -/
theorem saobRelativeVarianceError_nonneg {varRE varSAOB : ℝ}
    (hpos : 0 < varSAOB) (hle : varSAOB ≤ varRE) :
    0 ≤ saobRelativeVarianceError varRE varSAOB :=
  div_nonneg (sub_nonneg.mpr hle) (le_of_lt hpos)

end AcademicToyModel

/-! ### 2. Section 6 ACV-MF Estimator and Sign-Pattern Obstruction -/

section ACVMF

/-- Model group family $S^k$ of the $\mathrm{ACV\text{-}MF}$ estimator: $S^L = \{1, \dots, L\}$
(`Finset.univ`) and $S^k = \{k\}$ for $k < L$. -/
def acvmfGroup (L : ℕ) (k : Fin L) : Finset (Fin L) :=
  if k.val + 1 = L then Finset.univ else {k}

/-- Definitional expansion of `acvmfGroup`. -/
lemma acvmfGroup_def (L : ℕ) (k : Fin L) :
    acvmfGroup L k = if k.val + 1 = L then Finset.univ else {k} := by rfl

/-- Evaluation of `acvmfGroup`. -/
@[simp, grind =]
lemma acvmfGroup_apply (L : ℕ) (k : Fin L) :
    acvmfGroup L k = if k.val + 1 = L then Finset.univ else {k} := by rfl

/-- Every $\mathrm{ACV\text{-}MF}$ model group is nonempty. -/
lemma acvmfGroup_nonempty (L : ℕ) (k : Fin L) : (acvmfGroup L k).Nonempty := by
  rw [acvmfGroup_apply]
  split_ifs
  · exact ⟨k, Finset.mem_univ k⟩
  · exact Finset.singleton_nonempty k

/-- Injectivity of the $\mathrm{ACV\text{-}MF}$ model group family `acvmfGroup L`. -/
lemma acvmfGroup_injective (L : ℕ) : Function.Injective (acvmfGroup L) := by
  intro k₁ k₂ h
  by_cases h1 : k₁.val + 1 = L <;> by_cases h2 : k₂.val + 1 = L
  · exact Fin.ext (by omega)
  · rw [acvmfGroup_apply, ite_eq_left h1, acvmfGroup_apply, ite_eq_right h2] at h
    have hmem : k₁ ∈ ({k₂} : Finset (Fin L)) := h ▸ Finset.mem_univ k₁
    rw [Finset.mem_singleton] at hmem
    exact hmem
  · rw [acvmfGroup_apply, ite_eq_right h1, acvmfGroup_apply, ite_eq_left h2] at h
    have hmem : k₂ ∈ ({k₁} : Finset (Fin L)) := h.symm ▸ Finset.mem_univ k₂
    rw [Finset.mem_singleton] at hmem
    exact hmem.symm
  · rw [acvmfGroup_apply, ite_eq_right h1, acvmfGroup_apply, ite_eq_right h2] at h
    exact Finset.singleton_injective h

/-- Group-normalized linear estimator coefficient vectors $\beta^{k, \mathrm{ACV\text{-}MF}}$
representing `\label{equation_acvmf_definition}` in `linearGroupEstimator` form:
$\beta^L = e_L + \sum_{\ell = 1}^{L - 1} \beta_\ell e_\ell$ and $\beta^k = -\beta_k e_k$ for
$k < L$. -/
def acvmfCoeff (L : ℕ) (β : Fin L → ℝ) (k : Fin L) : Fin L → ℝ :=
  if k.val + 1 = L then
    Pi.single k 1 +
      ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val + 1 < L), Pi.single j (β j)
  else Pi.single k (-β k)

/-- Definitional expansion of `acvmfCoeff`. -/
lemma acvmfCoeff_def (L : ℕ) (β : Fin L → ℝ) (k : Fin L) :
    acvmfCoeff L β k =
      if k.val + 1 = L then
        Pi.single k 1 +
          ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val + 1 < L), Pi.single j (β j)
      else Pi.single k (-β k) := by rfl

/-- Evaluation of `acvmfCoeff`. -/
@[simp, grind =]
lemma acvmfCoeff_apply (L : ℕ) (β : Fin L → ℝ) (k : Fin L) :
    acvmfCoeff L β k =
      if k.val + 1 = L then
        Pi.single k 1 +
          ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val + 1 < L), Pi.single j (β j)
      else Pi.single k (-β k) := by rfl

/-- Support property of `acvmfCoeff`: $\beta^{k, \mathrm{ACV\text{-}MF}}_\ell = 0$ whenever
$\ell \notin S^k$. -/
lemma acvmfCoeff_eq_zero_of_notMem (L : ℕ) (β : Fin L → ℝ) (k ℓ : Fin L)
    (hℓ : ℓ ∉ acvmfGroup L k) :
    acvmfCoeff L β k ℓ = 0 := by
  rw [acvmfGroup_apply] at hℓ
  rw [acvmfCoeff_apply]
  split_ifs with hk
  · rw [ite_eq_left hk] at hℓ
    exact absurd (Finset.mem_univ ℓ) hℓ
  · rw [ite_eq_right hk, Finset.mem_singleton] at hℓ
    exact Pi.single_eq_of_ne hℓ _

/-- Unbiasedness sum constraint for `acvmfCoeff`: for any $L \ge 1$ and control-variate weights
$\beta \in \mathbb{R}^L$, $\sum_{k = 1}^L \beta^{k, \mathrm{ACV\text{-}MF}} = e_L$. -/
theorem sum_acvmfCoeff_eq {L : ℕ} (hL : 1 ≤ L) (β : Fin L → ℝ) :
    ∑ k : Fin L, acvmfCoeff L β k = Pi.single ⟨L - 1, by omega⟩ (1 : ℝ) := by
  let kTop : Fin L := ⟨L - 1, by omega⟩
  let sLow : Finset (Fin L) := Finset.univ.filter (fun k : Fin L ↦ k.val + 1 < L)
  have huniv : (Finset.univ : Finset (Fin L)) = insert kTop sLow := by
    ext k
    have hk_lt : k.val < L := k.isLt
    simp only [Finset.mem_univ, Finset.mem_insert, true_iff]
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Fin.ext_iff]
    dsimp only [kTop]
    omega
  have hnotMem : kTop ∉ sLow := by
    rw [Finset.mem_filter]
    dsimp only [kTop]
    omega
  rw [huniv, Finset.sum_insert hnotMem]
  have htop : acvmfCoeff L β kTop =
      Pi.single kTop 1 + ∑ j ∈ sLow, Pi.single j (β j) := by
    rw [acvmfCoeff_apply, ite_eq_left (by dsimp [kTop]; omega)]
  have hlow : ∑ k ∈ sLow, acvmfCoeff L β k = -∑ j ∈ sLow, Pi.single j (β j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sLow] at hk
    rw [acvmfCoeff_apply, ite_eq_right (by omega), Pi.single_neg]
  rw [htop, hlow, add_neg_cancel_right]

/-- The Approximate Control Variate Multifidelity ($\mathrm{ACV\text{-}MF}$) estimator realized
on `SampleSpace` via `linearGroupEstimator`. -/
noncomputable def acvmfEstimator {Ω : Type*} {L : ℕ} (Z : Fin L → Ω → ℝ)
    (n : Fin L → ℕ) (β : Fin L → ℝ) : SampleSpace Ω n → ℝ :=
  linearGroupEstimator Z (acvmfGroup L) n (acvmfCoeff L β)

/-- Definitional expansion of `acvmfEstimator`. -/
lemma acvmfEstimator_def {Ω : Type*} {L : ℕ} (Z : Fin L → Ω → ℝ)
    (n : Fin L → ℕ) (β : Fin L → ℝ) :
    acvmfEstimator Z n β = linearGroupEstimator Z (acvmfGroup L) n (acvmfCoeff L β) := by rfl

/-- Evaluation of `acvmfEstimator`. -/
@[simp, grind =]
lemma acvmfEstimator_apply {Ω : Type*} {L : ℕ} (Z : Fin L → Ω → ℝ)
    (n : Fin L → ℕ) (β : Fin L → ℝ) (ω : SampleSpace Ω n) :
    acvmfEstimator Z n β ω = linearGroupEstimator Z (acvmfGroup L) n (acvmfCoeff L β) ω := by rfl

/-- Exact equivalence between `acvmfEstimator` and the classical control-variate formula
`\label{equation_acvmf_definition}`:
$\widehat{\mu}^{\mathrm{ACV-MF}}_L = \frac{1}{n_L} \sum_{i = 1}^{n_L} Z_L(\omega^i) +
\sum_{\ell = 1}^{L - 1} \beta_\ell \left(\frac{1}{n_L} \sum_{i = 1}^{n_L} Z_\ell(\omega^i) -
\frac{1}{n_\ell} \sum_{i = 1}^{n_\ell} Z_\ell(\omega^i)\right)$. -/
theorem acvmfEstimator_eq_classical_form {Ω : Type*} {L : ℕ} (hL : 1 ≤ L)
    (Z : Fin L → Ω → ℝ) {n : Fin L → ℕ} (hn : ∀ k : Fin L, 1 ≤ n k)
    (β : Fin L → ℝ) (ω : SampleSpace Ω n) :
    acvmfEstimator Z n β ω =
      (n ⟨L - 1, by omega⟩ : ℝ)⁻¹ *
        ∑ i : Fin (n ⟨L - 1, by omega⟩), Z ⟨L - 1, by omega⟩ (ω ⟨L - 1, by omega⟩ i) +
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L ↦ ℓ.val + 1 < L),
        β ℓ * ((n ⟨L - 1, by omega⟩ : ℝ)⁻¹ *
            ∑ i : Fin (n ⟨L - 1, by omega⟩), Z ℓ (ω ⟨L - 1, by omega⟩ i) -
          (n ℓ : ℝ)⁻¹ * ∑ i : Fin (n ℓ), Z ℓ (ω ℓ i)) := by
  let kTop : Fin L := ⟨L - 1, by omega⟩
  let sLow : Finset (Fin L) := Finset.univ.filter (fun k : Fin L ↦ k.val + 1 < L)
  have huniv : (Finset.univ : Finset (Fin L)) = insert kTop sLow := by
    ext k
    have hk_lt : k.val < L := k.isLt
    simp only [Finset.mem_univ, Finset.mem_insert, true_iff]
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Fin.ext_iff]
    dsimp only [kTop]
    omega
  have hnotMem : kTop ∉ sLow := by
    rw [Finset.mem_filter]
    dsimp only [kTop]
    omega
  conv_lhs =>
    rw [acvmfEstimator_apply, linearGroupEstimator_apply, huniv, Finset.sum_insert hnotMem]
  have hneTop : n kTop ≠ 0 := by have := hn kTop; omega
  rw [ite_eq_right hneTop]
  have htopGroup : acvmfGroup L kTop = insert kTop sLow := by
    rw [acvmfGroup_apply, ite_eq_left (by dsimp [kTop]; omega), huniv]
  have htopTerm :
      (n kTop : ℝ)⁻¹ * ∑ i : Fin (n kTop), ∑ ℓ ∈ acvmfGroup L kTop,
        acvmfCoeff L β kTop ℓ * Z ℓ (ω kTop i) =
      (n kTop : ℝ)⁻¹ * ∑ i : Fin (n kTop), Z kTop (ω kTop i) +
        ∑ ℓ ∈ sLow, β ℓ * ((n kTop : ℝ)⁻¹ * ∑ i : Fin (n kTop), Z ℓ (ω kTop i)) := by
    rw [htopGroup]
    have hinner : ∀ i : Fin (n kTop),
        ∑ ℓ ∈ insert kTop sLow, acvmfCoeff L β kTop ℓ * Z ℓ (ω kTop i) =
        Z kTop (ω kTop i) + ∑ ℓ ∈ sLow, β ℓ * Z ℓ (ω kTop i) := by
      intro i
      rw [Finset.sum_insert hnotMem]
      have hcTop : acvmfCoeff L β kTop kTop = 1 := by
        rw [acvmfCoeff_apply, ite_eq_left (by dsimp [kTop]; omega), Pi.add_apply,
          Pi.single_eq_same, Finset.sum_apply, Finset.sum_eq_zero, add_zero]
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Pi.single_eq_of_ne (by intro heq; rw [← heq] at hj; dsimp [kTop] at hj; omega) _
      rw [hcTop, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      have hℓne : ℓ ≠ kTop := fun heq ↦ hnotMem (heq ▸ hℓ)
      have hcℓ : acvmfCoeff L β kTop ℓ = β ℓ := by
        rw [acvmfCoeff_apply, ite_eq_left (by dsimp [kTop]; omega), Pi.add_apply,
          Pi.single_eq_of_ne hℓne, zero_add, Finset.sum_apply, Finset.sum_eq_single ℓ]
        · simp
        · intro j _ hj; exact Pi.single_eq_of_ne hj.symm _
        · intro habs; exact absurd hℓ habs
      rw [hcℓ]
    simp_rw [hinner, Finset.sum_add_distrib, mul_add]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hlowTerm :
      ∑ k ∈ sLow, (if n k = 0 then 0 else
        (n k : ℝ)⁻¹ * ∑ i : Fin (n k), ∑ ℓ ∈ acvmfGroup L k,
          acvmfCoeff L β k ℓ * Z ℓ (ω k i)) =
      -∑ ℓ ∈ sLow, β ℓ * ((n ℓ : ℝ)⁻¹ * ∑ i : Fin (n ℓ), Z ℓ (ω ℓ i)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sLow] at hk
    have hnek : n k ≠ 0 := by have := hn k; omega
    rw [ite_eq_right hnek, acvmfGroup_apply, ite_eq_right (by omega), acvmfCoeff_apply,
      ite_eq_right (by omega)]
    simp only [Finset.sum_singleton, Pi.single_apply, ↓reduceIte, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [htopTerm, hlowTerm]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- Unbiasedness of `acvmfEstimator` for the finest-level mean $\mathbb{E}[Z_L]$ whenever
$L \ge 1$ and $n_k \ge 1$ for every $k$. -/
theorem integral_acvmfEstimator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L : ℕ} (hL : 1 ≤ L)
    {Z : Fin L → Ω → ℝ} (hZ : ∀ ℓ, MemLp (Z ℓ) 2 μ)
    {n : Fin L → ℕ} (hn : ∀ k : Fin L, 1 ≤ n k) (β : Fin L → ℝ) :
    ∫ ω, acvmfEstimator Z n β ω ∂(sampleMeasure μ n) = ∫ ω, Z ⟨L - 1, by omega⟩ ω ∂μ := by
  rw [acvmfEstimator_def,
    integral_linearGroupEstimator hZ (acvmfCoeff_eq_zero_of_notMem L β)
      (fun k hmk ↦ absurd hmk (by have := hn k; omega)),
    sum_acvmfCoeff_eq hL β]
  simp [dotProduct, Pi.single_apply, modelMean_apply]

/-- Alternating sign-pattern identity for
$\mathrm{ACV\text{-}MF}$: for every $1 \le L$ and every coarse level $k \in \{1, \dots, L - 1\}$,
$\mathrm{sign}(\beta^L_k) = -\mathrm{sign}(\beta^k_k)$. -/
theorem acvmf_sign_equality {L : ℕ} (hL : 1 ≤ L) (β : Fin L → ℝ)
    (k : Fin L) (hk : k.val + 1 < L) :
    Real.sign (acvmfCoeff L β ⟨L - 1, by omega⟩ k) = -Real.sign (acvmfCoeff L β k k) := by
  let kTop : Fin L := ⟨L - 1, by omega⟩
  have hkne : k ≠ kTop := by
    intro heq
    rw [heq] at hk
    dsimp [kTop] at hk
    omega
  have hkMem : k ∈ Finset.univ.filter (fun j : Fin L ↦ j.val + 1 < L) := by
    simp [hk]
  have htopVal : acvmfCoeff L β kTop k = β k := by
    rw [acvmfCoeff_apply, ite_eq_left (by dsimp [kTop]; omega), Pi.add_apply,
      Pi.single_eq_of_ne hkne, zero_add, Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro j _ hj; exact Pi.single_eq_of_ne hj.symm _
    · intro habs; exact absurd hkMem habs
  have hlowVal : acvmfCoeff L β k k = -β k := by
    rw [acvmfCoeff_apply, ite_eq_right (by omega), Pi.single_eq_same]
  rw [htopVal, hlowVal, Real.sign_neg, neg_neg]

/-- Checkerboard sign-pattern obstruction (Section 6): for $L = 4$, $q = 3$, and any strictly
increasing $\gamma$ with $\gamma(1) = 0$ (such as `academicToyGamma`), at group $k = 3$
(0-based index `2`), the Richardson extrapolation difference vector
$\beta^3_{\mathrm{RE}} = v^{3, 3} - v^{2, 3}$ has strictly alternating signs
$\beta^3_{\mathrm{RE}, 0} > 0$, $\beta^3_{\mathrm{RE}, 1} < 0$, $\beta^3_{\mathrm{RE}, 2} > 0$,
and therefore cannot be realized by any $\mathrm{ACV\text{-}MF}$ group coefficient vector
$\beta^{k, \mathrm{ACV\text{-}MF}}$ for any $\beta \in \mathbb{R}^4$ and any
$k \in \mathrm{Fin}\,4$. -/
theorem reVector_checkerboard_sign_obstruction {γ : ℕ → ℝ}
    (hγ1 : γ 1 = 0) (hγ : StrictMonoOn γ (Set.Icc 1 3)) :
    0 < (reVector 4 γ 3 3 - reVector 4 γ 2 3) 0 ∧
    (reVector 4 γ 3 3 - reVector 4 γ 2 3) 1 < 0 ∧
    0 < (reVector 4 γ 3 3 - reVector 4 γ 2 3) 2 ∧
    ∀ (β : Fin 4 → ℝ) (k : Fin 4),
      acvmfCoeff 4 β k ≠ reVector 4 γ 3 3 - reVector 4 γ 2 3 := by
  set a : ℝ := (2 : ℝ) ^ γ 2
  have ha_gt : 1 < a := one_lt_two_rpow_gamma hγ1 hγ (by omega) (by omega)
  have hden_pos : 0 < a - 1 := sub_pos.mpr ha_gt
  have hv2 : reVector 4 γ 2 3 =
      ((a - 1)⁻¹ • ((a • (downShiftMatrix 4 *ᵥ reVector 4 γ 1 3)) - reVector 4 γ 1 3)) :=
    reVector_succ_of_lt (by omega : 1 ≤ 1) (by omega : 1 + 1 < 3)
  have hv3 : reVector 4 γ 3 3 = downShiftMatrix 4 *ᵥ reVector 4 γ 2 3 :=
    reVector_succ_of_ge (by omega : 1 ≤ 2) (by omega : 3 ≤ 2 + 1)
  have hv2_0 : reVector 4 γ 2 3 0 = -(a - 1)⁻¹ := by
    rw [hv2]
    simp [downShiftMatrix_mulVec_zero]
  have hv2_1 : reVector 4 γ 2 3 1 = a * (a - 1)⁻¹ := by
    rw [hv2]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      downShiftMatrix_mulVec_succ _ _ (by decide : 0 < (1 : Fin 4).val),
      reVector_one]
    norm_num
    ring
  have hv2_2 : reVector 4 γ 2 3 2 = 0 :=
    reVector_eq_zero_of_ge (2 : Fin 4) (by decide)
  have hv2_3 : reVector 4 γ 2 3 3 = 0 :=
    reVector_eq_zero_of_ge (3 : Fin 4) (by decide)
  have hv3_0 : reVector 4 γ 3 3 0 = 0 := by
    rw [hv3, downShiftMatrix_mulVec_zero _ _ rfl]
  have hv3_1 : reVector 4 γ 3 3 1 = -(a - 1)⁻¹ := by
    rw [hv3, downShiftMatrix_mulVec_succ _ _ (by decide : 0 < (1 : Fin 4).val)]
    exact hv2_0
  have hv3_2 : reVector 4 γ 3 3 2 = a * (a - 1)⁻¹ := by
    rw [hv3, downShiftMatrix_mulVec_succ _ _ (by decide : 0 < (2 : Fin 4).val)]
    exact hv2_1
  have hv3_3 : reVector 4 γ 3 3 3 = 0 := by
    rw [hv3, downShiftMatrix_mulVec_succ _ _ (by decide : 0 < (3 : Fin 4).val)]
    exact hv2_2
  have hd0 : (reVector 4 γ 3 3 - reVector 4 γ 2 3) 0 = (a - 1)⁻¹ := by
    simp [hv3_0, hv2_0]
  have hd1 : (reVector 4 γ 3 3 - reVector 4 γ 2 3) 1 = -((a + 1) * (a - 1)⁻¹) := by
    simp only [Pi.sub_apply, hv3_1, hv2_1]
    ring
  have hd2 : (reVector 4 γ 3 3 - reVector 4 γ 2 3) 2 = a * (a - 1)⁻¹ := by
    simp [hv3_2, hv2_2]
  have hd3 : (reVector 4 γ 3 3 - reVector 4 γ 2 3) 3 = 0 := by
    simp [hv3_3, hv2_3]
  have hpos0 : 0 < (reVector 4 γ 3 3 - reVector 4 γ 2 3) 0 := by
    rw [hd0]
    positivity
  have hneg1 : (reVector 4 γ 3 3 - reVector 4 γ 2 3) 1 < 0 := by
    rw [hd1]
    have hpos_num : 0 < (a + 1) * (a - 1)⁻¹ := by positivity
    linarith
  have hpos2 : 0 < (reVector 4 γ 3 3 - reVector 4 γ 2 3) 2 := by
    rw [hd2]
    positivity
  refine ⟨hpos0, hneg1, hpos2, fun β k heq ↦ ?_⟩
  fin_cases k
  · have hval : acvmfCoeff 4 β 0 1 = (reVector 4 γ 3 3 - reVector 4 γ 2 3) 1 := congrFun heq 1
    have hacv : acvmfCoeff 4 β 0 1 = 0 := by
      rw [acvmfCoeff_apply, ite_eq_right (by decide), Pi.single_eq_of_ne (by decide)]
    linarith
  · have hval : acvmfCoeff 4 β 1 0 = (reVector 4 γ 3 3 - reVector 4 γ 2 3) 0 := congrFun heq 0
    have hacv : acvmfCoeff 4 β 1 0 = 0 := by
      rw [acvmfCoeff_apply, ite_eq_right (by decide), Pi.single_eq_of_ne (by decide)]
    linarith
  · have hval : acvmfCoeff 4 β 2 0 = (reVector 4 γ 3 3 - reVector 4 γ 2 3) 0 := congrFun heq 0
    have hacv : acvmfCoeff 4 β 2 0 = 0 := by
      rw [acvmfCoeff_apply, ite_eq_right (by decide), Pi.single_eq_of_ne (by decide)]
    linarith
  · have hval : acvmfCoeff 4 β 3 3 = (reVector 4 γ 3 3 - reVector 4 γ 2 3) 3 := congrFun heq 3
    have hacv : acvmfCoeff 4 β 3 3 = 1 := by
      rw [acvmfCoeff_apply, ite_eq_left (by decide), Pi.add_apply, Pi.single_eq_same,
        Finset.sum_apply, Finset.sum_eq_zero, add_zero]
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Pi.single_eq_of_ne (by intro h; rw [← h] at hj; dsimp at hj; omega) _
    linarith

end ACVMF

/-! ### 3. Joint Non-Vacuity Witness on the Section 5 Academic Gaussian Model -/

section AcademicNonVacuityWitness

/-- Joint non-vacuity witness on the infinite-product Gaussian probability space
`stdGaussianSeqMeasure` for the $L = 4$ Section 5 academic model: simultaneously establishes
strict positive definiteness
of $C = \mathrm{Cov}(Z_1, \dots, Z_4)$, existence of an optimal $\mathrm{SAOB}, 3$ allocation
$m^*$ over `allModelGroup 4` within the $\mathrm{RE}, 3$ budget, nonnegativity of the relative
variance excess `saobRelativeVarianceError`, and superiority of $\mathrm{SAOB}, 3$ over
$\mathrm{RE}, 3$ in mean squared error relative to $\mathbb{E}[Z]$. -/
theorem witness_academicToy_saob_and_re_nonvacuous :
    let μ := stdGaussianSeqMeasure
    let Z : Fin 4 → (ℕ → ℝ) → ℝ := fun i ↦ academicToyModel 0 (i.val + 1)
    let C := modelCovMatrix Z μ
    let w : Fin 4 → ℝ := fun i ↦ academicToyCost (i.val + 1)
    let α : Fin 4 → ℝ := reVector 4 academicToyGamma 4 3
    let S' : Fin 4 → Finset (Fin 4) := fun k ↦ reModelGroup 4 3 (k.val + 1)
    let m' : Fin 4 → ℕ := fun _ ↦ 1
    let β' : Fin 4 → Fin 4 → ℝ := fun k ↦
      reVector 4 academicToyGamma (k.val + 1) 3 - reVector 4 academicToyGamma k.val 3
    C.PosDef ∧
      ∃ mStar : AllModelGroups 4 → ℕ,
        IsSAOBAllocation C w (allModelGroup 4) α (allocationCost w S' m') (3 : ℕ∞) mStar ∧
        0 ≤ saobRelativeVarianceError
          (variance (linearGroupEstimator Z S' m' β') (sampleMeasure μ m'))
          (variance (blueEstimator μ Z (allModelGroup 4) mStar α) (sampleMeasure μ mStar)) ∧
        meanSquaredError (blueEstimator μ Z (allModelGroup 4) mStar α)
          (∫ ω, academicToyZ ω ∂μ) (sampleMeasure μ mStar) ≤
        meanSquaredError (linearGroupEstimator Z S' m' β')
          (∫ ω, academicToyZ ω ∂μ) (sampleMeasure μ m') := by
  intro μ Z C w α S' m' β'
  have hC : C.PosDef := posDef_modelCovMatrix_academicToyModel 4 0
  have hZ : ∀ i : Fin 4, MemLp (Z i) 2 μ := memLp_academicToyModel 0
  have hw : ∀ i : Fin 4, 0 < w i := fun i ↦ by
    simp only [w, academicToyCost_apply]
    positivity
  have hS' : ∀ k : Fin 4, (S' k).Nonempty := fun k ↦
    reModelGroup_nonempty (by omega : 1 ≤ 3) (by omega : 1 ≤ k.val + 1) (by omega : k.val + 1 ≤ 4)
  have hinj : Function.Injective S' := by
    intro k₁ k₂ h
    have heq := reModelGroup_injective (by omega : 1 ≤ 3)
      (by omega : 1 ≤ k₁.val + 1) (by omega : k₁.val + 1 ≤ 4)
      (by omega : 1 ≤ k₂.val + 1) (by omega : k₂.val + 1 ≤ 4) h
    exact Fin.ext (by omega)
  have hsupp : ∀ k ℓ, ℓ ∉ S' k → β' k ℓ = 0 := fun k ℓ hℓ ↦ by
    have h := reVector_sub_eq_zero_of_notMem_reModelGroup (γ := academicToyGamma)
      (by omega : 2 ≤ 3) (by omega : 1 ≤ k.val + 1) ℓ hℓ
    simpa [β'] using h
  have hzero : ∀ k, m' k = 0 → β' k = 0 := fun k hmk ↦ by
    simp [m'] at hmk
  have hsum : ∑ k : Fin 4, β' k = α := by
    ext i
    simp only [Finset.sum_apply, β', Pi.sub_apply, Fin.sum_univ_four, α]
    have h3 : (3 : Fin 4).val = 3 := rfl
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3, zero_add, Nat.reduceAdd,
      reVector_zero, Pi.zero_apply]
    ring
  have hcouple : ∀ k : Fin 4, (3 : ℕ∞) < ((S' k).card : ℕ∞) → m' k = 0 := fun k hcard ↦ by
    exfalso
    have hle : (S' k).card ≤ 3 := card_reModelGroup_le 4 3 (k.val + 1)
    have hle' : ((S' k).card : ℕ∞) ≤ 3 := Nat.cast_le.mpr hle
    exact not_lt.mpr hle' hcard
  let estRE := linearGroupEstimator Z S' m' β'
  let qTarget : ℝ := ∫ ω, academicToyZ ω ∂μ
  let ε : ℝ := Real.sqrt (meanSquaredError estRE qTarget (sampleMeasure μ m'))
  have hmse_nn : 0 ≤ meanSquaredError estRE qTarget (sampleMeasure μ m') :=
    meanSquaredError_nonneg estRE qTarget (sampleMeasure μ m')
  have hmse_le : meanSquaredError estRE qTarget (sampleMeasure μ m') ≤ ε ^ 2 := by
    dsimp only [ε]
    rw [Real.sq_sqrt hmse_nn]
  have hopt := saob_complexity_optimal_allModelGroups hZ hC academicToyZ hw
    hS' hinj hsupp hzero hsum hcouple hmse_le le_rfl
  rcases hopt with ⟨⟨mStar, hmStar⟩, hall⟩
  have hmStar_feas : IsFeasibleBLUE C (allModelGroup 4) mStar α :=
    ((isAdmissibleSAOBAllocation_iff _ _ _ _ _ _ _).mp
      ((isSAOBAllocation_iff _ _ _ _ _ _ _).mp hmStar).1).1
  have hmse_star := (hall mStar hmStar).1
  rw [Real.sq_sqrt hmse_nn] at hmse_star
  have hvar_le :
      variance (blueEstimator μ Z (allModelGroup 4) mStar α) (sampleMeasure μ mStar) ≤
        variance estRE (sampleMeasure μ m') :=
    saob_variance_minimal_allModelGroups hZ hC hmStar hS' hinj hsupp hzero hsum le_rfl hcouple
  have hα_ne : α ≠ 0 := by
    intro hα0
    have hdiag : 0 < α ⟨3, by omega⟩ :=
      reVector_diag_pos (by simp [academicToyGamma_apply])
        (((academicToyExpansion_hasPathwiseExpansion 0).gamma_strictMono).mono
          (Set.Icc_subset_Icc_right (by omega : 3 ≤ 4)))
        (by omega : 1 ≤ 4) (by omega : 4 ≤ 4)
    rw [hα0] at hdiag
    exact lt_irrefl 0 hdiag
  let βStar := blueCoeff C (allModelGroup 4) mStar α
  have hsumStar : ∑ g : AllModelGroups 4, βStar g = α := sum_blueCoeff_eq hmStar_feas
  have hex_g : ∃ g₀ : AllModelGroups 4, βStar g₀ ≠ 0 := by
    by_contra hall0
    push Not at hall0
    apply hα_ne
    rw [← hsumStar]
    exact Finset.sum_eq_zero fun g _ ↦ hall0 g
  rcases hex_g with ⟨g₀, hg₀⟩
  have hmStar_g₀ : mStar g₀ ≠ 0 := by
    intro hm0
    exact hg₀ (blueCoeff_eq_zero_of_m_eq_zero C (allModelGroup 4) mStar α hm0)
  have hvar_pos :
      0 < variance (blueEstimator μ Z (allModelGroup 4) mStar α) (sampleMeasure μ mStar) := by
    rw [variance_blueEstimator hZ hC hmStar_feas, ← groupVarianceSum_blueCoeff hC hmStar_feas,
      groupVarianceSum_apply]
    have hnonneg : ∀ g ∈ (Finset.univ : Finset (AllModelGroups 4)),
        0 ≤ if mStar g = 0 then (0 : ℝ) else (mStar g : ℝ)⁻¹ * (βStar g ⬝ᵥ (C *ᵥ βStar g)) := by
      intro g _
      split_ifs
      · exact le_rfl
      · refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
        simpa only [star_trivial] using hC.posSemidef.dotProduct_mulVec_nonneg (βStar g)
    have hterm_pos :
        0 < if mStar g₀ = 0 then (0 : ℝ) else
          (mStar g₀ : ℝ)⁻¹ * (βStar g₀ ⬝ᵥ (C *ᵥ βStar g₀)) := by
      rw [ite_eq_right hmStar_g₀]
      have hquad := hC.dotProduct_mulVec_pos hg₀
      simp only [star_trivial] at hquad
      have hm_pos : (0 : ℝ) < (mStar g₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hmStar_g₀)
      positivity
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hnonneg (Finset.mem_univ g₀))
  exact ⟨hC, mStar, hmStar, saobRelativeVarianceError_nonneg hvar_pos hvar_le, hmse_star⟩

end AcademicNonVacuityWitness

end Papers.arxiv_2012_03658
