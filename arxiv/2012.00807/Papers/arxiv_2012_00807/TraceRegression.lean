module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Chinot, Matthias Löffler, Sara van
   de Geer, "On the robustness of minimum norm interpolators and regularized empirical risk
   minimizers", arXiv:2012.00807, https://arxiv.org/abs/2012.00807, DOI:
   https://doi.org/10.1214/22-aos2190. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2012_00807.Defs
public import Papers.arxiv_2012_00807.TraceRegressionDefs
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2012_00807.DualityAndLowerBound
import Papers.arxiv_2012_00807.GaussianConcentration
import Papers.arxiv_2012_00807.GaussianMoments
import Papers.arxiv_2012_00807.GeneralTheory
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.MatrixNormal.Basic

/-!
# Low-Rank Trace Regression (Lemma 5.5, Theorems 3.5 and 3.6)

Formalizes Lemma 5.5 and Theorems 3.5 and 3.6 of Chinot, Löffler, and van de Geer
(`arXiv:2012.00807`) under standard Lean axioms:

- Uniform spectral-norm lower bound on the sphere for i.i.d. standard Gaussian sensing matrices
  (`trace_spectral_inf_lower_bound`, `trace_spectral_sInf_lower_bound`, Lemma 5.5), proved via
  column-wise `χ²` lower tails, Davidson–Szarek operator-norm tails, and an `ε`-net union bound
  with transpose symmetry.
- Non-asymptotic Frobenius estimation error bounds for minimum nuclear norm interpolators
  (`traceRegression_interpolator_error_bound`, Theorem 3.5), both without rank assumptions and in
  the rank-`s` regime.
- Non-asymptotic Frobenius estimation error bounds for regularized nuclear-norm empirical risk
  minimizers (`traceRegression_rerm_error_bound`, Theorem 3.6), both without rank assumptions and
  in the rank-`s` regime.

## Main declarations

- `Papers.arxiv_2012_00807.trace_spectral_inf_lower_bound`
- `Papers.arxiv_2012_00807.trace_spectral_sInf_lower_bound`
- `Papers.arxiv_2012_00807.traceRegression_interpolator_error_bound`
- `Papers.arxiv_2012_00807.traceRegression_rerm_error_bound`

## Source correspondence

Corresponds to `L1Interpolation.tex` (`arXiv:2012.00807`):
- Section 3.3 (`lines 564–590`): `traceRegression_interpolator_error_bound` and
  `traceRegression_rerm_error_bound`.
- Section 5.6 (`lines 1059–1098`): Lemma 5.5 and assembly of
  Theorems 3.5 and 3.6 from Theorems 2.1–2.2, Lemma 2.2, and `TraceRegressionDefs`.
- Appendix C (`lines 1187–1215`): proof of Lemma 5.5.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators InnerProductSpace Kronecker Matrix NNReal Pointwise RealInnerProductSpace
open scoped Matrix.Norms.Frobenius

namespace Papers.arxiv_2012_00807

/-! ### 1. Lemma 5.5 — Uniform Spectral-Norm Lower Bound on the Sphere -/
section SpectralInfLowerBound

private lemma map_transpose_stdGaussianMatrix (p₁ p₂ : ℕ) :
    (TauCeti.Probability.stdGaussianMatrix p₁ p₂).map Matrix.transpose =
      TauCeti.Probability.stdGaussianMatrix p₂ p₁ := by
  rw [TauCeti.Probability.stdGaussianMatrix_def, TauCeti.Probability.stdGaussianMatrix_def,
    TauCeti.Probability.map_transpose_matrixNormalMeasure, Matrix.transpose_zero]

private lemma map_pi_stdGaussian_cols_to_stdGaussianMatrix (p₁ p₂ : ℕ) :
    (Measure.pi fun _ : Fin p₂ ↦ stdGaussian (EuclideanSpace ℝ (Fin p₁))).map
        (fun Y : Fin p₂ → EuclideanSpace ℝ (Fin p₁) ↦ Matrix.of fun i j ↦ Y j i) =
      TauCeti.Probability.stdGaussianMatrix p₁ p₂ := by
  let μ0 : Measure (Fin p₂ → Fin p₁ → ℝ) :=
    Measure.pi fun _ : Fin p₂ ↦ Measure.pi fun _ : Fin p₁ ↦ gaussianReal 0 1
  have h1 : (Measure.pi fun _ : Fin p₂ ↦ stdGaussian (EuclideanSpace ℝ (Fin p₁))) =
      μ0.map (fun x j ↦ WithLp.toLp 2 (x j)) := by
    have hpi := Measure.pi_map_pi
      (μ := fun _ : Fin p₂ ↦ Measure.pi fun _ : Fin p₁ ↦ gaussianReal 0 1)
      (f := fun _ : Fin p₂ ↦ (WithLp.toLp 2 : (Fin p₁ → ℝ) → EuclideanSpace ℝ (Fin p₁)))
      (fun _ ↦ (WithLp.measurable_toLp 2 (Fin p₁ → ℝ)).aemeasurable)
    rw [hpi]
    congr 1; funext _
    exact (ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin p₁)).symm
  have h2 : μ0.map (fun x (q : Fin p₁ × Fin p₂) ↦ x q.2 q.1) =
      Measure.pi fun _ : Fin p₁ × Fin p₂ ↦ gaussianReal 0 1 := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    have hmeas_f : Measurable (fun (x : Fin p₂ → Fin p₁ → ℝ) (q : Fin p₁ × Fin p₂) ↦ x q.2 q.1) :=
      by fun_prop
    rw [Measure.map_apply hmeas_f (.univ_pi hs)]
    have hpre : (fun (x : Fin p₂ → Fin p₁ → ℝ) (q : Fin p₁ × Fin p₂) ↦ x q.2 q.1) ⁻¹'
        Set.univ.pi s =
        Set.univ.pi fun j : Fin p₂ ↦ Set.univ.pi fun i : Fin p₁ ↦ s (i, j) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Prod.forall]
      exact ⟨fun h j i ↦ h i j, fun h i j ↦ h j i⟩
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    rw [Fintype.prod_prod_type, Finset.prod_comm]
  have h3 := (TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix p₁ p₂).map_eq
  rw [h1, Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : (fun Y : Fin p₂ → EuclideanSpace ℝ (Fin p₁) ↦ Matrix.of fun i j ↦ Y j i) ∘
      (fun (x : Fin p₂ → Fin p₁ → ℝ) j ↦ WithLp.toLp 2 (x j)) =
      (fun z : Fin p₁ × Fin p₂ → ℝ ↦ Matrix.of fun i j ↦ z (i, j)) ∘
        (fun x (q : Fin p₁ × Fin p₂) ↦ x q.2 q.1) := by
    funext x; ext i j; rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), h2]
  exact h3

private lemma map_sum_smul_stdGaussian_fin {n : ℕ} {ι : Type*} [Fintype ι]
    {v : Fin n → ℝ} (hv : ∑ k : Fin n, v k ^ 2 = 1) :
    (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ ι)).map
        (fun x ↦ ∑ k : Fin n, v k • x k) =
      stdGaussian (EuclideanSpace ℝ ι) := by
  classical
  let μ := Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ ι)
  have hmeas : Measurable (fun x : Fin n → EuclideanSpace ℝ ι ↦ ∑ k : Fin n, v k • x k) := by
    fun_prop
  have : IsProbabilityMeasure (μ.map fun x ↦ ∑ k : Fin n, v k • x k) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop)]
  have hexp (x : Fin n → EuclideanSpace ℝ ι) :
      Complex.exp ((⟪∑ k : Fin n, v k • x k, t⟫_ℝ : ℝ) * Complex.I) =
        ∏ k : Fin n, Complex.exp ((⟪x k, v k • t⟫_ℝ : ℝ) * Complex.I) := by
    simp only [sum_inner, real_inner_smul_left, real_inner_smul_right, Complex.ofReal_sum,
      Finset.sum_mul, Complex.exp_sum]
  change (∫ x : Fin n → EuclideanSpace ℝ ι,
      Complex.exp ((⟪∑ k : Fin n, v k • x k, t⟫_ℝ : ℝ) * Complex.I) ∂μ) =
      charFun (stdGaussian (EuclideanSpace ℝ ι)) t
  simp_rw [hexp]
  rw [integral_fintype_prod_eq_prod
    (f := fun k (y : EuclideanSpace ℝ ι) ↦
      Complex.exp ((⟪y, v k • t⟫_ℝ : ℝ) * Complex.I))]
  have hfac (k : Fin n) :
      (∫ y : EuclideanSpace ℝ ι, Complex.exp ((⟪y, v k • t⟫_ℝ : ℝ) * Complex.I)
        ∂stdGaussian (EuclideanSpace ℝ ι)) =
        Complex.exp (-((v k : ℂ) ^ 2 * (‖t‖ : ℂ) ^ 2) / 2) := by
    rw [← multivariateGaussian_zero_one (ι := ι)]
    have hcf := charFun_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι))
      (S := (1 : Matrix ι ι ℝ)) Matrix.PosSemidef.one (v k • t)
    rw [charFun_apply] at hcf
    rw [hcf]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    have hquad : (v k • t).ofLp ⬝ᵥ (1 : Matrix ι ι ℝ) *ᵥ (v k • t).ofLp =
        v k ^ 2 * ‖t‖ ^ 2 := by
      rw [Matrix.one_mulVec, WithLp.ofLp_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        smul_eq_mul, ← mul_assoc, ← sq]
      have hdot : t.ofLp ⬝ᵥ t.ofLp = ‖t‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]; simp
      rw [hdot]
    rw [hquad, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow]
    congr 1; ring
  simp_rw [hfac, ← Complex.exp_sum]
  have hsum_exp : (∑ k : Fin n, -((v k : ℂ) ^ 2 * (‖t‖ : ℂ) ^ 2) / 2) =
      -((‖t‖ : ℂ) ^ 2) / 2 := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib, ← Finset.sum_mul]
    have hhv : (∑ k : Fin n, (v k : ℂ) ^ 2) = 1 := by exact_mod_cast hv
    rw [hhv, one_mul]
  rw [hsum_exp, ← multivariateGaussian_zero_one (ι := ι),
    charFun_multivariateGaussian Matrix.PosSemidef.one t]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, Matrix.one_mulVec]
  have hdot : t.ofLp ⬝ᵥ t.ofLp = ‖t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]; simp
  rw [hdot, Complex.ofReal_pow, neg_div]

private lemma map_sum_smul_stdGaussianMatrix {n p₁ p₂ : ℕ} {v : EuclideanSpace ℝ (Fin n)}
    (hv : ‖v‖ = 1) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.stdGaussianMatrix p₁ p₂).map
        (fun X : Fin n → Matrix (Fin p₁) (Fin p₂) ℝ ↦ ∑ k : Fin n, v k • X k) =
      TauCeti.Probability.stdGaussianMatrix p₁ p₂ := by
  let e : Matrix (Fin p₁) (Fin p₂) ℝ ≃ᵐ EuclideanSpace ℝ (Fin p₂ × Fin p₁) :=
    TauCeti.matrixVecMeasurableEquiv 2
  have he_map : (TauCeti.Probability.stdGaussianMatrix p₁ p₂).map e =
      stdGaussian (EuclideanSpace ℝ (Fin p₂ × Fin p₁)) := by
    rw [TauCeti.Probability.stdGaussianMatrix_def,
      TauCeti.Probability.matrixNormalMeasure_of_posSemidef 0 Matrix.PosSemidef.one
        Matrix.PosSemidef.one,
      MeasurableEquiv.map_map_symm, ← multivariateGaussian_zero_one]
    have h0 : WithLp.toLp 2 (0 : Matrix (Fin p₁) (Fin p₂) ℝ).vec =
        (0 : EuclideanSpace ℝ (Fin p₂ × Fin p₁)) := by ext ⟨j, i⟩; rfl
    have h1 : (1 : Matrix (Fin p₂) (Fin p₂) ℝ) ⊗ₖ (1 : Matrix (Fin p₁) (Fin p₁) ℝ) = 1 := by
      ext ⟨a, b⟩ ⟨c, d⟩
      by_cases h1 : b = d <;> by_cases h2 : a = c <;>
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply, h1, h2]
    rw [h0, h1]
  have he_symm_map : (stdGaussian (EuclideanSpace ℝ (Fin p₂ × Fin p₁))).map e.symm =
      TauCeti.Probability.stdGaussianMatrix p₁ p₂ := by
    rw [← he_map, MeasurableEquiv.map_symm_map]
  have hpi_map : (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.stdGaussianMatrix p₁ p₂).map
      (fun X k ↦ e (X k)) =
      Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin p₂ × Fin p₁)) := by
    rw [Measure.pi_map_pi (fun _ ↦ e.measurable.aemeasurable)]
    simp_rw [he_map]
  have hv_sq : ∑ k : Fin n, (v k) ^ 2 = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa only [Real.norm_eq_abs, sq_abs] using hsq
  have hsum_vec := map_sum_smul_stdGaussian_fin (ι := Fin p₂ × Fin p₁) hv_sq
  have hcomm : (fun X : Fin n → Matrix (Fin p₁) (Fin p₂) ℝ ↦ ∑ k : Fin n, v k • X k) =
      e.symm ∘ (fun y : Fin n → EuclideanSpace ℝ (Fin p₂ × Fin p₁) ↦ ∑ k : Fin n, v k • y k) ∘
        (fun X k ↦ e (X k)) := by
    funext X
    apply e.injective
    simp only [Function.comp_apply, MeasurableEquiv.apply_symm_apply]
    ext ⟨j, i⟩
    simp [e, TauCeti.matrixVecMeasurableEquiv_apply, Matrix.vec, Matrix.sum_apply,
      Matrix.smul_apply]
  have hmeas1 : Measurable (fun X : Fin n → Matrix (Fin p₁) (Fin p₂) ℝ ↦ fun k ↦ e (X k)) :=
    measurable_pi_iff.mpr fun k ↦ e.measurable.comp (measurable_pi_apply k)
  have hmeas2 : Measurable (fun y : Fin n → EuclideanSpace ℝ (Fin p₂ × Fin p₁) ↦
      ∑ k : Fin n, v k • y k) := by fun_prop
  rw [hcomm, ← Measure.map_map e.symm.measurable (hmeas2.comp hmeas1),
    ← Measure.map_map hmeas2 hmeas1, hpi_map, hsum_vec, he_symm_map]

private lemma measureReal_opNorm_le_sqrt_half_stdGaussianMatrix {p₁ p₂ : ℕ} (hp₁ : 0 < p₁) :
    (TauCeti.Probability.stdGaussianMatrix p₁ p₂).real
        {G : Matrix (Fin p₁) (Fin p₂) ℝ |
          ‖G.toEuclideanLin.toContinuousLinearMap‖ ≤ Real.sqrt ((p₁ : ℝ) / 2)} ≤
      Real.exp (-((p₁ : ℝ) * (p₂ : ℝ)) / 16) := by
  let S : Set (Matrix (Fin p₁) (Fin p₂) ℝ) :=
    {G | ∀ j : Fin p₂, ‖WithLp.toLp 2 (fun i : Fin p₁ ↦ G i j)‖ ^ 2 ≤ (p₁ : ℝ) / 2}
  have hsub : {G : Matrix (Fin p₁) (Fin p₂) ℝ |
        ‖G.toEuclideanLin.toContinuousLinearMap‖ ≤ Real.sqrt ((p₁ : ℝ) / 2)} ⊆ S := by
    intro G hG j
    have hcol : ‖WithLp.toLp 2 (fun i : Fin p₁ ↦ G i j)‖ ≤
        ‖G.toEuclideanLin.toContinuousLinearMap‖ := by
      let ej : EuclideanSpace ℝ (Fin p₂) := EuclideanSpace.single j (1 : ℝ)
      have hej : ‖ej‖ = 1 := by simp [ej]
      have happ : G.toEuclideanLin.toContinuousLinearMap ej =
          WithLp.toLp 2 (fun i : Fin p₁ ↦ G i j) := by
        ext i
        simp [ej, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]
      calc ‖WithLp.toLp 2 (fun i : Fin p₁ ↦ G i j)‖
          = ‖G.toEuclideanLin.toContinuousLinearMap ej‖ := by rw [happ]
        _ ≤ ‖G.toEuclideanLin.toContinuousLinearMap‖ * ‖ej‖ :=
            G.toEuclideanLin.toContinuousLinearMap.le_opNorm ej
        _ = ‖G.toEuclideanLin.toContinuousLinearMap‖ := by rw [hej, mul_one]
    have hle : ‖WithLp.toLp 2 (fun i : Fin p₁ ↦ G i j)‖ ≤ Real.sqrt ((p₁ : ℝ) / 2) :=
      hcol.trans hG
    calc ‖WithLp.toLp 2 (fun i : Fin p₁ ↦ G i j)‖ ^ 2
        ≤ Real.sqrt ((p₁ : ℝ) / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = (p₁ : ℝ) / 2 := Real.sq_sqrt (by positivity)
  have hS_meas : MeasurableSet S := by
    have heq : S = ⋂ j : Fin p₂,
        {G : Matrix (Fin p₁) (Fin p₂) ℝ |
          ‖WithLp.toLp 2 (fun i : Fin p₁ ↦ G i j)‖ ^ 2 ≤ (p₁ : ℝ) / 2} := by
      ext G; simp [S]
    rw [heq]
    refine MeasurableSet.iInter fun j ↦ isClosed_le ?_ continuous_const |>.measurableSet
    have hcont_col : Continuous (fun G : Matrix (Fin p₁) (Fin p₂) ℝ ↦
        WithLp.toLp 2 (fun i : Fin p₁ ↦ G i j)) := by
      let L : Matrix (Fin p₁) (Fin p₂) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin p₁) :=
        { toFun := fun G ↦ WithLp.toLp 2 (fun i ↦ G i j)
          map_add' := fun A B ↦ by ext i; rfl
          map_smul' := fun c A ↦ by ext i; rfl }
      exact L.continuous_of_finiteDimensional
    exact (continuous_norm.comp hcont_col).pow 2
  let ψ : (Fin p₂ → EuclideanSpace ℝ (Fin p₁)) → Matrix (Fin p₁) (Fin p₂) ℝ :=
    fun Y ↦ Matrix.of fun i j ↦ Y j i
  have hψ_meas : Measurable ψ := by fun_prop
  have hpre : ψ ⁻¹' S = Set.univ.pi fun _ : Fin p₂ ↦
      {g : EuclideanSpace ℝ (Fin p₁) | ‖g‖ ^ 2 ≤ (p₁ : ℝ) / 2} := by
    ext Y
    simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact ⟨fun h j ↦ h j, fun h j ↦ h j⟩
  have hchi := measureReal_chiSquared_le_sub_le hp₁ (t := (p₁ : ℝ) / 16) (by positivity)
  have hval : (p₁ : ℝ) - 2 * Real.sqrt ((p₁ : ℝ) * ((p₁ : ℝ) / 16)) = (p₁ : ℝ) / 2 := by
    have h1 : (p₁ : ℝ) * ((p₁ : ℝ) / 16) = ((p₁ : ℝ) / 4) ^ 2 := by ring
    rw [h1, Real.sqrt_sq (by positivity)]; ring
  rw [hval, ← neg_div] at hchi
  have hS_prob : (TauCeti.Probability.stdGaussianMatrix p₁ p₂).real S =
      ((stdGaussian (EuclideanSpace ℝ (Fin p₁))).real
        {g : EuclideanSpace ℝ (Fin p₁) | ‖g‖ ^ 2 ≤ (p₁ : ℝ) / 2}) ^ p₂ := by
    rw [← map_pi_stdGaussian_cols_to_stdGaussianMatrix p₁ p₂,
      map_measureReal_apply hψ_meas hS_meas, hpre, Measure.real, Measure.pi_pi,
      ENNReal.toReal_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  calc (TauCeti.Probability.stdGaussianMatrix p₁ p₂).real
        {G | ‖G.toEuclideanLin.toContinuousLinearMap‖ ≤ Real.sqrt ((p₁ : ℝ) / 2)}
      ≤ (TauCeti.Probability.stdGaussianMatrix p₁ p₂).real S := measureReal_mono hsub
    _ = ((stdGaussian (EuclideanSpace ℝ (Fin p₁))).real
          {g | ‖g‖ ^ 2 ≤ (p₁ : ℝ) / 2}) ^ p₂ := hS_prob
    _ ≤ (Real.exp (-(p₁ : ℝ) / 16)) ^ p₂ :=
        pow_le_pow_left₀ measureReal_nonneg hchi p₂
    _ = Real.exp (-((p₁ : ℝ) * (p₂ : ℝ)) / 16) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

private lemma net_card_le_exp_helper {n p₁ p₂ : ℕ} (hn : 0 < n) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hcond : 48 * (n : ℝ) * Real.log (32 * (n : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ))) ≤
      (p₁ : ℝ) * (p₂ : ℝ)) :
    (3 / (1 / (20 * Real.sqrt ((n : ℝ) * (p₂ : ℝ))))) ^ n ≤
      Real.exp (((p₁ : ℝ) * (p₂ : ℝ)) / 32) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp₁1 : (1 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp₁
  have hp₂1 : (1 : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hp₂
  have h3ε : 3 / (1 / (20 * Real.sqrt ((n : ℝ) * (p₂ : ℝ)))) =
      60 * Real.sqrt ((n : ℝ) * (p₂ : ℝ)) := by field_simp; ring
  have h3ε_pos : 0 < 60 * Real.sqrt ((n : ℝ) * (p₂ : ℝ)) := by positivity
  have hsq_le : (60 * Real.sqrt ((n : ℝ) * (p₂ : ℝ))) ^ 2 ≤
      (32 * (n : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ))) ^ 3 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hn_le : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
      calc (n : ℝ) = (n : ℝ) * 1 * 1 := by ring
        _ ≤ (n : ℝ) * (n : ℝ) * (n : ℝ) := by gcongr
        _ = (n : ℝ) ^ 3 := by ring
    have hp_le : 4 * (p₂ : ℝ) ≤ ((p₁ : ℝ) + (p₂ : ℝ)) ^ 3 := by
      have h2 : (2 : ℝ) ≤ (p₁ : ℝ) + (p₂ : ℝ) := by linarith
      have hp2_le : (p₂ : ℝ) ≤ (p₁ : ℝ) + (p₂ : ℝ) := by linarith
      calc 4 * (p₂ : ℝ) = 2 * 2 * (p₂ : ℝ) := by ring
        _ ≤ ((p₁ : ℝ) + (p₂ : ℝ)) * ((p₁ : ℝ) + (p₂ : ℝ)) * ((p₁ : ℝ) + (p₂ : ℝ)) := by gcongr
        _ = ((p₁ : ℝ) + (p₂ : ℝ)) ^ 3 := by ring
    have hprod : 4 * ((n : ℝ) * (p₂ : ℝ)) ≤ (n : ℝ) ^ 3 * ((p₁ : ℝ) + (p₂ : ℝ)) ^ 3 := by
      calc 4 * ((n : ℝ) * (p₂ : ℝ)) = (n : ℝ) * (4 * (p₂ : ℝ)) := by ring
        _ ≤ (n : ℝ) ^ 3 * ((p₁ : ℝ) + (p₂ : ℝ)) ^ 3 := by gcongr
    have hpow : (32 * (n : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ))) ^ 3 =
        32768 * ((n : ℝ) ^ 3 * ((p₁ : ℝ) + (p₂ : ℝ)) ^ 3) := by ring
    rw [hpow]
    linarith only [hprod, show (0 : ℝ) ≤ (n : ℝ) * (p₂ : ℝ) by positivity]
  have hlog_le : Real.log (60 * Real.sqrt ((n : ℝ) * (p₂ : ℝ))) ≤
      (3 / 2 : ℝ) * Real.log (32 * (n : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ))) := by
    have h1 := Real.log_le_log (pow_pos h3ε_pos 2) hsq_le
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith only [h1]
  have hnlog : (n : ℝ) * Real.log (60 * Real.sqrt ((n : ℝ) * (p₂ : ℝ))) ≤
      ((p₁ : ℝ) * (p₂ : ℝ)) / 32 := by
    have h1 := mul_le_mul_of_nonneg_left hlog_le hn_pos.le
    linarith only [h1, hcond]
  rw [h3ε]
  have hpow_eq : (60 * Real.sqrt ((n : ℝ) * (p₂ : ℝ))) ^ n =
      Real.exp ((n : ℝ) * Real.log (60 * Real.sqrt ((n : ℝ) * (p₂ : ℝ)))) := by
    rw [Real.exp_nat_mul, Real.exp_log h3ε_pos]
  rw [hpow_eq]
  exact Real.exp_le_exp.mpr hnlog

private lemma trace_spectral_inf_lower_bound_of_le {n p₁ p₂ : ℕ} (hn : 0 < n) (hp₁ : 0 < p₁)
    (hp₂ : 0 < p₂)
    (hcond : 48 * (n : ℝ) * Real.log (32 * (n : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ))) ≤
      (p₁ : ℝ) * (p₂ : ℝ)) :
    ∃ E : Set (Fin n → Matrix (Fin p₁) (Fin p₂) ℝ),
      MeasurableSet E ∧
      1 - 2 * (n : ℝ) * Real.exp (-((p₁ : ℝ) * (p₂ : ℝ)) / 32) ≤
        (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.stdGaussianMatrix p₁ p₂).real E ∧
      E ⊆ {X : Fin n → Matrix (Fin p₁) (Fin p₂) ℝ |
        ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
          Real.sqrt (p₁ : ℝ) / 2 ≤
            ‖(∑ i : Fin n, v i • X i).toEuclideanLin.toContinuousLinearMap‖} := by
  have : SecondCountableTopology (Matrix (Fin p₁) (Fin p₂) ℝ) := secondCountable_matrix_fin p₁ p₂
  have : BorelSpace (Matrix (Fin p₁) (Fin p₂) ℝ) :=
    Matrix.instBorelSpaceOfCountableOfSecondCountableTopology (Fin p₁) (Fin p₂) ℝ
  have : BorelSpace (Fin n → Matrix (Fin p₁) (Fin p₂) ℝ) := Pi.borelSpace
  let μ := TauCeti.Probability.stdGaussianMatrix p₁ p₂
  let P := Measure.pi fun _ : Fin n ↦ μ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr hp₁
  have hp₂_pos : (0 : ℝ) < (p₂ : ℝ) := Nat.cast_pos.mpr hp₂
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp₁1 : (1 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp₁
  have hp₂1 : (1 : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hp₂
  let ε : ℝ := 1 / (20 * Real.sqrt ((n : ℝ) * (p₂ : ℝ)))
  have hε_pos : 0 < ε := by positivity
  have hε_le1 : ε ≤ 1 := by
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) * (p₂ : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith only [hn1, hp₂1]
    exact div_le_one_of_le₀ (by linarith only [hsqrt1]) (by positivity)
  obtain ⟨N, hN_sub, hN_cov, hN_card⟩ := exists_sphere_eps_net_three_div n hε_pos hε_le1
  let B₁ : Set (Fin n → Matrix (Fin p₁) (Fin p₂) ℝ) :=
    ⋃ i : Fin n, {X | 4 * Real.sqrt ((p₁ : ℝ) * (p₂ : ℝ)) <
      ‖(X i).toEuclideanLin.toContinuousLinearMap‖}
  let B₂ : Set (Fin n → Matrix (Fin p₁) (Fin p₂) ℝ) :=
    ⋃ w ∈ N, {X | ‖(∑ i : Fin n, w i • X i).toEuclideanLin.toContinuousLinearMap‖ ≤
      Real.sqrt ((p₁ : ℝ) / 2)}
  have hB₁_meas : MeasurableSet B₁ := by
    refine MeasurableSet.iUnion fun i ↦ ?_
    exact (isOpen_lt continuous_const
      (continuous_clmOpNorm.comp (continuous_apply i))).measurableSet
  have hB₂_meas : MeasurableSet B₂ := by
    refine Finset.measurableSet_biUnion N fun w _ ↦ ?_
    have hsum_cont : Continuous (fun X : Fin n → Matrix (Fin p₁) (Fin p₂) ℝ ↦
        ∑ i : Fin n, w i • X i) := by fun_prop
    exact (isClosed_le (continuous_clmOpNorm.comp hsum_cont) continuous_const).measurableSet
  refine ⟨(B₁ ∪ B₂)ᶜ, (hB₁_meas.union hB₂_meas).compl, ?_, ?_⟩
  · have hB₁_prob : P.real B₁ ≤ (n : ℝ) * Real.exp (-((p₁ : ℝ) * (p₂ : ℝ)) / 32) := by
      have hunion : P.real B₁ ≤ ∑ i : Fin n,
          P.real {X : Fin n → Matrix (Fin p₁) (Fin p₂) ℝ |
            4 * Real.sqrt ((p₁ : ℝ) * (p₂ : ℝ)) <
              ‖(X i).toEuclideanLin.toContinuousLinearMap‖} :=
        measureReal_iUnion_fintype_le _
      have hsingle (i : Fin n) :
          P.real {X : Fin n → Matrix (Fin p₁) (Fin p₂) ℝ |
            4 * Real.sqrt ((p₁ : ℝ) * (p₂ : ℝ)) <
              ‖(X i).toEuclideanLin.toContinuousLinearMap‖} ≤
            Real.exp (-((p₁ : ℝ) * (p₂ : ℝ)) / 32) := by
        have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ) i
        have hset_meas : MeasurableSet {G : Matrix (Fin p₁) (Fin p₂) ℝ |
            4 * Real.sqrt ((p₁ : ℝ) * (p₂ : ℝ)) < ‖G.toEuclideanLin.toContinuousLinearMap‖} :=
          (isOpen_lt continuous_const continuous_clmOpNorm).measurableSet
        have hpre : P.real {X | 4 * Real.sqrt ((p₁ : ℝ) * (p₂ : ℝ)) <
              ‖(X i).toEuclideanLin.toContinuousLinearMap‖} =
            μ.real {G | 4 * Real.sqrt ((p₁ : ℝ) * (p₂ : ℝ)) <
              ‖G.toEuclideanLin.toContinuousLinearMap‖} := by
          rw [← hmp.map_eq, map_measureReal_apply hmp.measurable hset_meas]; rfl
        rw [hpre]
        have hthr : Real.sqrt (p₁ : ℝ) + Real.sqrt (p₂ : ℝ) +
            Real.sqrt (2 * (p₁ : ℝ) * (p₂ : ℝ)) ≤ 4 * Real.sqrt ((p₁ : ℝ) * (p₂ : ℝ)) := by
          have hs1 : Real.sqrt (p₁ : ℝ) ≤ Real.sqrt ((p₁ : ℝ) * (p₂ : ℝ)) :=
            Real.sqrt_le_sqrt (by nlinarith only [hp₁1, hp₂1])
          have hs2 : Real.sqrt (p₂ : ℝ) ≤ Real.sqrt ((p₁ : ℝ) * (p₂ : ℝ)) :=
            Real.sqrt_le_sqrt (by nlinarith only [hp₁1, hp₂1])
          have hs3 : Real.sqrt (2 * (p₁ : ℝ) * (p₂ : ℝ)) ≤ 2 * Real.sqrt ((p₁ : ℝ) * (p₂ : ℝ)) := by
            rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
            have hsqrt2 : Real.sqrt 2 ≤ 2 := by
              rw [Real.sqrt_le_left (by norm_num)]; norm_num
            nlinarith only [hsqrt2, Real.sqrt_nonneg ((p₁ : ℝ) * (p₂ : ℝ))]
          linarith only [hs1, hs2, hs3]
        have hsub : {G : Matrix (Fin p₁) (Fin p₂) ℝ |
              4 * Real.sqrt ((p₁ : ℝ) * (p₂ : ℝ)) < ‖G.toEuclideanLin.toContinuousLinearMap‖} ⊆
            {G | Real.sqrt (p₁ : ℝ) + Real.sqrt (p₂ : ℝ) +
                Real.sqrt (2 * (p₁ : ℝ) * (p₂ : ℝ)) <
              ‖G.toEuclideanLin.toContinuousLinearMap‖} :=
          fun G hG ↦ lt_of_le_of_lt hthr hG
        have htail := measureReal_opNorm_stdGaussianMatrix_gt_le p₁ p₂
          (u := Real.sqrt (2 * (p₁ : ℝ) * (p₂ : ℝ))) (Real.sqrt_nonneg _)
        have hexp_eq : -(Real.sqrt (2 * (p₁ : ℝ) * (p₂ : ℝ))) ^ 2 / 2 =
            -((p₁ : ℝ) * (p₂ : ℝ)) := by
          rw [Real.sq_sqrt (by positivity)]; ring
        rw [hexp_eq] at htail
        exact (measureReal_mono hsub).trans
          (htail.trans (Real.exp_le_exp.mpr (by nlinarith only [hp₁_pos, hp₂_pos])))
      calc P.real B₁
          ≤ ∑ i : Fin n, P.real {X | 4 * Real.sqrt ((p₁ : ℝ) * (p₂ : ℝ)) <
              ‖(X i).toEuclideanLin.toContinuousLinearMap‖} := hunion
        _ ≤ ∑ _i : Fin n, Real.exp (-((p₁ : ℝ) * (p₂ : ℝ)) / 32) :=
            Finset.sum_le_sum fun i _ ↦ hsingle i
        _ = (n : ℝ) * Real.exp (-((p₁ : ℝ) * (p₂ : ℝ)) / 32) := by simp
    have hB₂_prob : P.real B₂ ≤ Real.exp (-((p₁ : ℝ) * (p₂ : ℝ)) / 32) := by
      have hunion : P.real B₂ ≤ ∑ w ∈ N,
          P.real {X : Fin n → Matrix (Fin p₁) (Fin p₂) ℝ |
            ‖(∑ i : Fin n, w i • X i).toEuclideanLin.toContinuousLinearMap‖ ≤
              Real.sqrt ((p₁ : ℝ) / 2)} :=
        measureReal_biUnion_finset_le N _
      have hsingle (w : EuclideanSpace ℝ (Fin n)) (hw : w ∈ N) :
          P.real {X : Fin n → Matrix (Fin p₁) (Fin p₂) ℝ |
            ‖(∑ i : Fin n, w i • X i).toEuclideanLin.toContinuousLinearMap‖ ≤
              Real.sqrt ((p₁ : ℝ) / 2)} ≤
            Real.exp (-((p₁ : ℝ) * (p₂ : ℝ)) / 16) := by
        have hw_norm : ‖w‖ = 1 := by
          have := hN_sub hw; simpa [Metric.mem_sphere, dist_zero_right] using this
        have hmap := map_sum_smul_stdGaussianMatrix (p₁ := p₁) (p₂ := p₂) hw_norm
        have hmeas_sum : Measurable (fun X : Fin n → Matrix (Fin p₁) (Fin p₂) ℝ ↦
            ∑ i : Fin n, w i • X i) := by fun_prop
        have hmeas_set : MeasurableSet {G : Matrix (Fin p₁) (Fin p₂) ℝ |
            ‖G.toEuclideanLin.toContinuousLinearMap‖ ≤ Real.sqrt ((p₁ : ℝ) / 2)} :=
          (isClosed_le continuous_clmOpNorm continuous_const).measurableSet
        have hpre : P.real {X | ‖(∑ i : Fin n, w i • X i).toEuclideanLin.toContinuousLinearMap‖ ≤
              Real.sqrt ((p₁ : ℝ) / 2)} =
            μ.real {G | ‖G.toEuclideanLin.toContinuousLinearMap‖ ≤ Real.sqrt ((p₁ : ℝ) / 2)} := by
          dsimp only [μ, P]
          conv_rhs => rw [← hmap]
          rw [map_measureReal_apply hmeas_sum hmeas_set]; rfl
        rw [hpre]
        exact measureReal_opNorm_le_sqrt_half_stdGaussianMatrix hp₁
      have hcard_exp : (3 / ε) ^ n ≤ Real.exp (((p₁ : ℝ) * (p₂ : ℝ)) / 32) :=
        net_card_le_exp_helper hn hp₁ hp₂ hcond
      calc P.real B₂
          ≤ ∑ w ∈ N, P.real {X |
              ‖(∑ i : Fin n, w i • X i).toEuclideanLin.toContinuousLinearMap‖ ≤
                Real.sqrt ((p₁ : ℝ) / 2)} := hunion
        _ ≤ ∑ _w ∈ N, Real.exp (-((p₁ : ℝ) * (p₂ : ℝ)) / 16) :=
            Finset.sum_le_sum fun w hw ↦ hsingle w hw
        _ = (N.card : ℝ) * Real.exp (-((p₁ : ℝ) * (p₂ : ℝ)) / 16) := by simp
        _ ≤ (3 / ε) ^ n * Real.exp (-((p₁ : ℝ) * (p₂ : ℝ)) / 16) :=
            mul_le_mul_of_nonneg_right hN_card (Real.exp_nonneg _)
        _ ≤ Real.exp (((p₁ : ℝ) * (p₂ : ℝ)) / 32) * Real.exp (-((p₁ : ℝ) * (p₂ : ℝ)) / 16) :=
            mul_le_mul_of_nonneg_right hcard_exp (Real.exp_nonneg _)
        _ = Real.exp (-((p₁ : ℝ) * (p₂ : ℝ)) / 32) := by
            rw [← Real.exp_add]; congr 1; ring
    have hcompl : P.real (B₁ ∪ B₂)ᶜ = 1 - P.real (B₁ ∪ B₂) := by
      rw [measureReal_compl (hB₁_meas.union hB₂_meas), probReal_univ]
    have hunion_prob : P.real (B₁ ∪ B₂) ≤ P.real B₁ + P.real B₂ := measureReal_union_le B₁ B₂
    rw [hcompl]
    have hexp_nn : 0 ≤ Real.exp (-((p₁ : ℝ) * (p₂ : ℝ)) / 32) := (Real.exp_pos _).le
    have hn_add : (n : ℝ) * Real.exp (-((p₁ : ℝ) * (p₂ : ℝ)) / 32) +
        Real.exp (-((p₁ : ℝ) * (p₂ : ℝ)) / 32) ≤
        2 * (n : ℝ) * Real.exp (-((p₁ : ℝ) * (p₂ : ℝ)) / 32) := by
      nlinarith
    linarith
  · intro X hX v hv
    have hnot1 : X ∉ B₁ := fun h ↦ hX (Or.inl h)
    have hnot2 : X ∉ B₂ := fun h ↦ hX (Or.inr h)
    have hX_op : ∀ i : Fin n,
        ‖(X i).toEuclideanLin.toContinuousLinearMap‖ ≤ 4 * Real.sqrt ((p₁ : ℝ) * (p₂ : ℝ)) := by
      intro i
      by_contra hlt; push Not at hlt
      exact hnot1 (Set.mem_iUnion.mpr ⟨i, hlt⟩)
    have hv_mem : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hv
    obtain ⟨w, hw_mem, hvw⟩ := hN_cov v hv_mem
    have hw_op : Real.sqrt ((p₁ : ℝ) / 2) <
        ‖(∑ i : Fin n, w i • X i).toEuclideanLin.toContinuousLinearMap‖ := by
      by_contra hle_op; push Not at hle_op
      exact hnot2 (Set.mem_biUnion hw_mem hle_op)
    have hl1_le : ∑ i : Fin n, |v i - w i| ≤ Real.sqrt (n : ℝ) * ε := by
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
        (fun _ ↦ (1 : ℝ)) (fun i ↦ |v i - w i|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, sq_abs] at hcs
      have hnorm_sq : ∑ i : Fin n, (v i - w i) ^ 2 = ‖v - w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
      rw [hnorm_sq, Real.sqrt_sq (norm_nonneg _)] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_left hvw (Real.sqrt_nonneg _))
    have hdiff_op :
        ‖(∑ i : Fin n, (v i - w i) • X i).toEuclideanLin.toContinuousLinearMap‖ ≤
          Real.sqrt (p₁ : ℝ) / 5 := by
      have hlin : (∑ i : Fin n, (v i - w i) • X i).toEuclideanLin.toContinuousLinearMap =
          ∑ i : Fin n, (v i - w i) • (X i).toEuclideanLin.toContinuousLinearMap := by
        ext x k; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Finset.mul_sum]
      rw [hlin]
      calc ‖∑ i : Fin n, (v i - w i) • (X i).toEuclideanLin.toContinuousLinearMap‖
          ≤ ∑ i : Fin n, ‖(v i - w i) • (X i).toEuclideanLin.toContinuousLinearMap‖ :=
            norm_sum_le _ _
        _ = ∑ i : Fin n, |v i - w i| * ‖(X i).toEuclideanLin.toContinuousLinearMap‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ i : Fin n, |v i - w i| * (4 * Real.sqrt ((p₁ : ℝ) * (p₂ : ℝ))) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hX_op i) (abs_nonneg _)
        _ = (∑ i : Fin n, |v i - w i|) * (4 * Real.sqrt ((p₁ : ℝ) * (p₂ : ℝ))) := by
            rw [← Finset.sum_mul]
        _ ≤ (Real.sqrt (n : ℝ) * ε) * (4 * Real.sqrt ((p₁ : ℝ) * (p₂ : ℝ))) :=
            mul_le_mul_of_nonneg_right hl1_le (by positivity)
        _ = Real.sqrt (p₁ : ℝ) / 5 := by
            dsimp only [ε]
            rw [Real.sqrt_mul hn_pos.le, Real.sqrt_mul hp₁_pos.le]
            have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
            have hsp2 : Real.sqrt (p₂ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp₂_pos).ne'
            field_simp [hsn, hsp2]
            ring
    have hsplit : (∑ i : Fin n, w i • X i).toEuclideanLin.toContinuousLinearMap =
        (∑ i : Fin n, v i • X i).toEuclideanLin.toContinuousLinearMap -
          (∑ i : Fin n, (v i - w i) • X i).toEuclideanLin.toContinuousLinearMap := by
      ext x k
      simp only [LinearMap.coe_toContinuousLinearMap', sub_apply,
        PiLp.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, sub_mul,
        Finset.sum_sub_distrib]
      ring
    have htri : ‖(∑ i : Fin n, w i • X i).toEuclideanLin.toContinuousLinearMap‖ ≤
        ‖(∑ i : Fin n, v i • X i).toEuclideanLin.toContinuousLinearMap‖ +
          ‖(∑ i : Fin n, (v i - w i) • X i).toEuclideanLin.toContinuousLinearMap‖ := by
      rw [hsplit]
      exact norm_sub_le _ _
    have hconst : Real.sqrt (p₁ : ℝ) / 2 ≤
        Real.sqrt ((p₁ : ℝ) / 2) - Real.sqrt (p₁ : ℝ) / 5 := by
      rw [Real.sqrt_div hp₁_pos.le]
      have h710 : (7 / 10 : ℝ) ≤ 1 / Real.sqrt 2 := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
        have hsqrt2 : Real.sqrt 2 ≤ 10 / 7 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        linarith
      have := mul_le_mul_of_nonneg_right h710 (Real.sqrt_nonneg (p₁ : ℝ))
      linarith [show (1 / Real.sqrt 2) * Real.sqrt (p₁ : ℝ) =
        Real.sqrt (p₁ : ℝ) / Real.sqrt 2 by ring]
    linarith

private lemma trace_spectral_inf_lower_bound_measurable {n p₁ p₂ : ℕ} (hn : 0 < n) (hp₁ : 0 < p₁)
    (hp₂ : 0 < p₂)
    (hcond : 48 * (n : ℝ) * Real.log (32 * (n : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ))) ≤
      (p₁ : ℝ) * (p₂ : ℝ)) :
    ∃ E : Set (Fin n → Matrix (Fin p₁) (Fin p₂) ℝ),
      MeasurableSet E ∧
      1 - 2 * (n : ℝ) * Real.exp (-((p₁ : ℝ) * (p₂ : ℝ)) / 32) ≤
        (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.stdGaussianMatrix p₁ p₂).real E ∧
      E ⊆ {X : Fin n → Matrix (Fin p₁) (Fin p₂) ℝ |
        ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
          Real.sqrt (max (p₁ : ℝ) (p₂ : ℝ)) / 2 ≤
            ‖(∑ i : Fin n, v i • X i).toEuclideanLin.toContinuousLinearMap‖} := by
  by_cases hle : p₂ ≤ p₁
  · obtain ⟨E, hE_meas, hE_prob, hE_sub⟩ :=
      trace_spectral_inf_lower_bound_of_le hn hp₁ hp₂ hcond
    have hmax : max (p₁ : ℝ) (p₂ : ℝ) = (p₁ : ℝ) := max_eq_left (by exact_mod_cast hle)
    rw [hmax]
    exact ⟨E, hE_meas, hE_prob, hE_sub⟩
  · push Not at hle
    have hcond' : 48 * (n : ℝ) * Real.log (32 * (n : ℝ) * ((p₂ : ℝ) + (p₁ : ℝ))) ≤
        (p₂ : ℝ) * (p₁ : ℝ) := by
      simpa only [add_comm, mul_comm] using hcond
    obtain ⟨E', hE'_meas, hE'_prob, hE'_sub⟩ :=
      trace_spectral_inf_lower_bound_of_le hn hp₂ hp₁ hcond'
    let T : (Fin n → Matrix (Fin p₁) (Fin p₂) ℝ) → (Fin n → Matrix (Fin p₂) (Fin p₁) ℝ) :=
      fun X i ↦ (X i)ᵀ
    have hT_meas : Measurable T := by fun_prop
    have hT_map : (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.stdGaussianMatrix p₁ p₂).map T =
        Measure.pi fun _ : Fin n ↦ TauCeti.Probability.stdGaussianMatrix p₂ p₁ := by
      rw [Measure.pi_map_pi (fun _ ↦ by fun_prop)]
      simp_rw [map_transpose_stdGaussianMatrix]
    refine ⟨T ⁻¹' E', hE'_meas.preimage hT_meas, ?_, ?_⟩
    · rw [← map_measureReal_apply hT_meas hE'_meas, hT_map]
      simpa only [mul_comm (p₂ : ℝ) (p₁ : ℝ)] using hE'_prob
    · intro X hX v hv
      have hmax : max (p₁ : ℝ) (p₂ : ℝ) = (p₂ : ℝ) := max_eq_right (by exact_mod_cast hle.le)
      rw [hmax]
      have hv' := hE'_sub hX v hv
      have hsum_t : (∑ i : Fin n, v i • (X i)ᵀ) = (∑ i : Fin n, v i • X i)ᵀ := by
        ext a b; simp [Matrix.sum_apply, Matrix.transpose_apply]
      rw [hsum_t, clmOpNorm_transpose] at hv'
      exact hv'

/-- **Lemma 5.5** (`L1Interpolation.tex`, `Lemma \ref{Lemma lower bound spec}`, Appendix C):
uniform spectral-norm lower bound on the sphere for i.i.d. standard Gaussian sensing matrices. -/
theorem trace_spectral_inf_lower_bound {n p₁ p₂ : ℕ} (hn : 0 < n) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hcond : 48 * (n : ℝ) * Real.log (32 * (n : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ))) ≤
      (p₁ : ℝ) * (p₂ : ℝ)) :
    1 - 2 * (n : ℝ) * Real.exp (-((p₁ : ℝ) * (p₂ : ℝ)) / 32) ≤
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.stdGaussianMatrix p₁ p₂).real
        {X : Fin n → Matrix (Fin p₁) (Fin p₂) ℝ |
          ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
            Real.sqrt (max (p₁ : ℝ) (p₂ : ℝ)) / 2 ≤
              ‖(∑ i : Fin n, v i • X i).toEuclideanLin.toContinuousLinearMap‖} := by
  obtain ⟨E, _, hprob, hsub⟩ := trace_spectral_inf_lower_bound_measurable hn hp₁ hp₂ hcond
  exact hprob.trans (measureReal_mono hsub)

/-- **Lemma 5.5 (`sInf` formulation)** (`L1Interpolation.tex`, line 1081):
uniform lower bound on `inf_{v ∈ S^{n-1}} ‖∑ i, v i • X i‖_op` with probability at least
`1 - 2 n exp(-p₁ p₂ / 32)`. -/
theorem trace_spectral_sInf_lower_bound {n p₁ p₂ : ℕ} (hn : 0 < n) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hcond : 48 * (n : ℝ) * Real.log (32 * (n : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ))) ≤
      (p₁ : ℝ) * (p₂ : ℝ)) :
    1 - 2 * (n : ℝ) * Real.exp (-((p₁ : ℝ) * (p₂ : ℝ)) / 32) ≤
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.stdGaussianMatrix p₁ p₂).real
        {X : Fin n → Matrix (Fin p₁) (Fin p₂) ℝ |
          Real.sqrt (max (p₁ : ℝ) (p₂ : ℝ)) / 2 ≤
            sInf {t : ℝ | ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧
              t = ‖(∑ i : Fin n, v i • X i).toEuclideanLin.toContinuousLinearMap‖}} := by
  refine (trace_spectral_inf_lower_bound hn hp₁ hp₂ hcond).trans (measureReal_mono ?_)
  intro X hX
  have hne : {t : ℝ | ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧
      t = ‖(∑ i : Fin n, v i • X i).toEuclideanLin.toContinuousLinearMap‖}.Nonempty := by
    let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
    exact ⟨_, e0, by simp [e0], rfl⟩
  refine le_csInf hne ?_
  rintro t ⟨v, hv, rfl⟩
  exact hX v hv

end SpectralInfLowerBound

/-! ### 2. Deterministic Noise-Interpolator, Constant, and Joint-Event Helpers -/
section TraceRegressionHelpers

private lemma frobeniusIPS_smul_eq' {p₁ p₂ : ℕ} (c : ℝ) (A : Matrix (Fin p₁) (Fin p₂) ℝ) :
    @HSMul.hSMul ℝ (Matrix (Fin p₁) (Fin p₂) ℝ) (Matrix (Fin p₁) (Fin p₂) ℝ)
      (@instHSMul ℝ (Matrix (Fin p₁) (Fin p₂) ℝ)
        (@InnerProductSpace.toNormedSpace ℝ (Matrix (Fin p₁) (Fin p₂) ℝ) _ _
          Matrix.frobeniusInnerProductSpace).toModule.toDistribMulAction.toDistribSMul.toSMul)
      c A = c • A := by
  set B : Matrix (Fin p₁) (Fin p₂) ℝ :=
    @HSMul.hSMul ℝ (Matrix (Fin p₁) (Fin p₂) ℝ) (Matrix (Fin p₁) (Fin p₂) ℝ)
      (@instHSMul ℝ (Matrix (Fin p₁) (Fin p₂) ℝ)
        (@InnerProductSpace.toNormedSpace ℝ (Matrix (Fin p₁) (Fin p₂) ℝ) _ _
          Matrix.frobeniusInnerProductSpace).toModule.toDistribMulAction.toDistribSMul.toSMul)
      c A
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜 := ℝ).mp
  have h1 : ∀ X : Matrix (Fin p₁) (Fin p₂) ℝ, ⟪B, X⟫_ℝ = c * ⟪A, X⟫_ℝ := fun X ↦ by
    simpa [B] using @real_inner_smul_left (Matrix (Fin p₁) (Fin p₂) ℝ) _
      Matrix.frobeniusInnerProductSpace A X c
  rw [inner_sub_left, h1, Matrix.frobenius_inner_smul_left, conj_trivial, sub_self]

private lemma linearIndependent_of_dualNorm_inf_pos_ips {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} {N : Seminorm ℝ H} {X : Fin n → H} {m : ℝ} (hm : 0 < m)
    (hinf : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → m ≤ dualNorm N (∑ i : Fin n, v i • X i)) :
    LinearIndependent ℝ X := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 c
  by_contra hci
  have hv0 : v ≠ 0 := fun h ↦ hci (congrFun (congrArg WithLp.ofLp h) i)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let u : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
  have hu_sum : ∑ k : Fin n, u k • X k = 0 := by
    calc ∑ k : Fin n, u k • X k
        = ∑ k : Fin n, (‖v‖⁻¹ * c k) • X k := rfl
      _ = ‖v‖⁻¹ • ∑ k : Fin n, c k • X k := by simp_rw [mul_smul, ← Finset.smul_sum]
      _ = 0 := by rw [hc, smul_zero]
  have hge := hinf u hu_norm
  rw [hu_sum, dualNorm_zero] at hge
  linarith

private lemma exists_noiseInterpolator_of_linearIndependent_ips {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [ProperSpace H] {n : ℕ} {N : Seminorm ℝ H} (hN_cont : Continuous N)
    (hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ≤ N x) {X : Fin n → H}
    (hX : LinearIndependent ℝ X) (ξ : Fin n → ℝ) :
    ∃ νHat : H, IsNoiseInterpolator N X ξ νHat := by
  let A : H →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun h ↦ WithLp.toLp 2 fun i ↦ ⟪X i, h⟫_ℝ
      map_add' := fun h₁ h₂ ↦ by ext i; simp [inner_add_right]
      map_smul' := fun c h ↦ by ext i; simp [real_inner_smul_right] }
  have hA_surj : Function.Surjective A := by
    have hrange : LinearMap.range A = ⊤ := by
      by_contra hne
      have : (LinearMap.range A).HasOrthogonalProjection := inferInstance
      obtain ⟨y, hy_notMem⟩ := SetLike.exists_notMem_of_ne_top (LinearMap.range A) hne
      obtain ⟨w, hw_mem, hyw_orth⟩ :=
        Submodule.HasOrthogonalProjection.exists_orthogonal (K := LinearMap.range A) y
      let v := y - w
      have hv_ne : v ≠ 0 := sub_ne_zero.mpr fun heq ↦ hy_notMem (heq ▸ hw_mem)
      have hv_orth : ∀ h : H, ⟪A h, v⟫_ℝ = 0 := fun h ↦
        (Submodule.mem_orthogonal _ v).mp hyw_orth (A h) ⟨h, rfl⟩
      have hv_zero : ∀ h : H, ⟪∑ i, v i • X i, h⟫_ℝ = 0 := by
        intro h
        have hinner : ⟪A h, v⟫_ℝ = 0 := hv_orth h
        have hsum : ⟪A h, v⟫_ℝ = ∑ i, v i * ⟪X i, h⟫_ℝ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, A]
        rw [sum_inner]; simp_rw [real_inner_smul_left]; linarith
      have hlin : ∑ i, v i • X i = 0 := inner_self_eq_zero.mp (hv_zero _)
      apply hv_ne; ext i
      exact Fintype.linearIndependent_iff.mp hX v hlin i
    intro y
    have hy : y ∈ LinearMap.range A := by rw [hrange]; trivial
    exact hy
  obtain ⟨h₀, hh₀⟩ := hA_surj (WithLp.toLp 2 ξ)
  have hh₀_interp : ∀ i : Fin n, ⟪X i, h₀⟫_ℝ = ξ i := fun i ↦
    congrFun (congrArg WithLp.ofLp hh₀) i
  let K : Set H := {h | (∀ i : Fin n, ⟪X i, h⟫_ℝ = ξ i) ∧ N h ≤ N h₀}
  have hK_ne : K.Nonempty := ⟨h₀, hh₀_interp, le_rfl⟩
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {h : H | ∀ i : Fin n, ⟪X i, h⟫_ℝ = ξ i} := by
      have heq : {h : H | ∀ i : Fin n, ⟪X i, h⟫_ℝ = ξ i} =
          ⋂ i : Fin n, {h | ⟪X i, h⟫_ℝ = ξ i} := by ext h; simp
      rw [heq]
      exact isClosed_iInter fun i ↦
        isClosed_eq (continuous_const.inner continuous_id) continuous_const
    exact h1.inter (isClosed_le hN_cont continuous_const)
  have hK_bdd : Bornology.IsBounded K := by
    obtain ⟨c, hc, hN_coerc⟩ := hcoerc
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨N h₀ / c, fun h hh ↦ ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    rw [le_div_iff₀ hc, mul_comm]
    exact (hN_coerc h).trans hh.2
  have hK_cpt : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  obtain ⟨νHat, hν_mem, hν_min⟩ := hK_cpt.exists_isMinOn hK_ne hN_cont.continuousOn
  refine ⟨νHat, (isNoiseInterpolator_iff ..).mpr ((isMinNormInterpolator_iff ..).mpr
    ⟨hν_mem.1, fun h hh ↦ ?_⟩)⟩
  by_cases hle : N h ≤ N h₀
  · exact hν_min ⟨hh, hle⟩
  · push Not at hle
    exact (hν_min ⟨hh₀_interp, le_rfl⟩).trans hle.le

private lemma noiseInterpolator_bound_of_dualInf_ips {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [ProperSpace H] {n : ℕ} (hn : 0 < n) {N : Seminorm ℝ H}
    (hN_cont : Continuous N) (hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ≤ N x)
    {X : Fin n → H} {m : ℝ} (hm : 0 < m)
    (hinf : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
      m ≤ dualNorm N (∑ i : Fin n, v i • X i))
    (ξ : Fin n → ℝ) :
    ∃ νHat : H, IsNoiseInterpolator N X ξ νHat ∧ N νHat ≤ ‖WithLp.toLp 2 ξ‖ / m := by
  have hLI : LinearIndependent ℝ X := linearIndependent_of_dualNorm_inf_pos_ips hm hinf
  obtain ⟨νHat, hνHat⟩ := exists_noiseInterpolator_of_linearIndependent_ips hN_cont hcoerc hLI ξ
  have hne : {t : ℝ | ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧
      t = dualNorm N (∑ i : Fin n, v i • X i)}.Nonempty := by
    let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
    exact ⟨_, e0, by simp [e0], rfl⟩
  have hinf_ge : m ≤ sInf {t : ℝ | ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧
      t = dualNorm N (∑ i : Fin n, v i • X i)} := by
    refine le_csInf hne ?_
    rintro t ⟨v, hv, rfl⟩
    exact hinf v hv
  have hinf_pos : 0 < sInf {t : ℝ | ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧
      t = dualNorm N (∑ i : Fin n, v i • X i)} :=
    lt_of_lt_of_le hm hinf_ge
  have hbd := (noiseInterpolator_norm_bounds hN_cont hcoerc hLI hνHat).2 hinf_pos
  exact ⟨νHat, hνHat, hbd.trans (div_le_div_of_nonneg_left (norm_nonneg _) hm hinf_ge)⟩

private lemma noiseInterpolator_bound_of_spectralInf {n p₁ p₂ : ℕ} (hn : 0 < n) (hp₁ : 0 < p₁)
    {X : Fin n → Matrix (Fin p₁) (Fin p₂) ℝ}
    (hX : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
      Real.sqrt (max (p₁ : ℝ) (p₂ : ℝ)) / 2 ≤
        ‖(∑ i : Fin n, v i • X i).toEuclideanLin.toContinuousLinearMap‖)
    (ξ : Fin n → ℝ) :
    ∃ νHat : Matrix (Fin p₁) (Fin p₂) ℝ,
      IsNoiseInterpolator (nuclearSeminorm p₁ p₂) X ξ νHat ∧
      nuclearSeminorm p₁ p₂ νHat ≤
        2 * ‖WithLp.toLp 2 ξ‖ / Real.sqrt (max (p₁ : ℝ) (p₂ : ℝ)) := by
  have hmax_pos : (0 : ℝ) < max (p₁ : ℝ) (p₂ : ℝ) :=
    lt_of_lt_of_le (Nat.cast_pos.mpr hp₁) (le_max_left _ _)
  have hm_pos : 0 < Real.sqrt (max (p₁ : ℝ) (p₂ : ℝ)) / 2 := by positivity
  obtain ⟨νHat, hνHat, hbd⟩ := noiseInterpolator_bound_of_dualInf_ips
    (H := Matrix (Fin p₁) (Fin p₂) ℝ) hn (continuous_nuclearSeminorm p₁ p₂)
    (nuclearSeminorm_coercive p₁ p₂) hm_pos
    (fun v hv ↦ by
      have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦
        frobeniusIPS_smul_eq' (v i) (X i)
      rw [hsum, dualNorm_nuclearSeminorm]
      exact hX v hv) ξ
  refine ⟨νHat, hνHat, hbd.trans_eq (by ring)⟩

private lemma log_two_ge_half : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h1 := Real.log_le_sub_one_of_pos (x := (1 / 2 : ℝ)) (by norm_num)
  rw [one_div, Real.log_inv] at h1
  linarith

private lemma cond_implications {n p₁ p₂ : ℕ} (hn : 0 < n) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hcond : (n : ℝ) * Real.log ((n : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ))) ≤
      (1 / 800 : ℝ) * (p₁ : ℝ) * (p₂ : ℝ)) :
    400 * (n : ℝ) ≤ (p₁ : ℝ) * (p₂ : ℝ) ∧
    16 ≤ p₁ * p₂ ∧
    48 * (n : ℝ) * Real.log (32 * (n : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ))) ≤ (p₁ : ℝ) * (p₂ : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp₁1 : (1 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp₁
  have hp₂1 : (1 : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hp₂
  have hprod2 : (2 : ℝ) ≤ (n : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ)) := by nlinarith
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log ((n : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ))) :=
    log_two_ge_half.trans (Real.log_le_log (by norm_num) hprod2)
  have h400 : 400 * (n : ℝ) ≤ (p₁ : ℝ) * (p₂ : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
  have h16 : 16 ≤ p₁ * p₂ := by
    have h16r : (16 : ℝ) ≤ ((p₁ * p₂ : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h16r
  have h32 : 32 * (n : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ)) ≤ ((n : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ))) ^ 6 := by
    have hpow5 : (32 : ℝ) ≤ ((n : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ))) ^ 5 := by
      calc (32 : ℝ) = 2 ^ 5 := by norm_num
        _ ≤ ((n : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ))) ^ 5 := pow_le_pow_left₀ (by norm_num) hprod2 5
    calc 32 * (n : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ))
        = 32 * ((n : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ))) := by ring
      _ ≤ ((n : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ))) ^ 5 * ((n : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ))) := by gcongr
      _ = ((n : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ))) ^ 6 := by ring
  have hlog32 : Real.log (32 * (n : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ))) ≤
      6 * Real.log ((n : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ))) := by
    calc Real.log (32 * (n : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ)))
        ≤ Real.log (((n : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ))) ^ 6) :=
          Real.log_le_log (by positivity) h32
      _ = 6 * Real.log ((n : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ))) := Real.log_pow _ _
  have hlem : 48 * (n : ℝ) * Real.log (32 * (n : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ))) ≤
      (p₁ : ℝ) * (p₂ : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hlog32 (show (0 : ℝ) ≤ 48 * (n : ℝ) by positivity)
    nlinarith
  exact ⟨h400, h16, hlem⟩

private lemma exp_joint_tail_le {n p₁ p₂ : ℕ} (hn : 0 < n)
    (h400 : 400 * (n : ℝ) ≤ (p₁ : ℝ) * (p₂ : ℝ)) :
    Real.exp (-((4 / 27 : ℝ) ^ 2) * (n : ℝ) / 8) +
        2 * (n : ℝ) * Real.exp (-((p₁ : ℝ) * (p₂ : ℝ)) / 32) ≤
      Real.exp (-(1 / 1000 : ℝ) * (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp_pos : 0 < Real.exp (-(1 / 1000 : ℝ) * (n : ℝ)) := Real.exp_pos _
  suffices h : Real.exp (-(1 / 600 : ℝ) * (n : ℝ)) +
      2 * (n : ℝ) * Real.exp (-12 * (n : ℝ)) ≤ 1 by
    have h1 : Real.exp (-((4 / 27 : ℝ) ^ 2) * (n : ℝ) / 8) ≤
        Real.exp (-(1 / 600 : ℝ) * (n : ℝ)) * Real.exp (-(1 / 1000 : ℝ) * (n : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have h2 : Real.exp (-((p₁ : ℝ) * (p₂ : ℝ)) / 32) ≤
        Real.exp (-12 * (n : ℝ)) * Real.exp (-(1 / 1000 : ℝ) * (n : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc Real.exp (-((4 / 27 : ℝ) ^ 2) * (n : ℝ) / 8) +
          2 * (n : ℝ) * Real.exp (-((p₁ : ℝ) * (p₂ : ℝ)) / 32)
        ≤ Real.exp (-(1 / 600 : ℝ) * (n : ℝ)) * Real.exp (-(1 / 1000 : ℝ) * (n : ℝ)) +
          2 * (n : ℝ) * (Real.exp (-12 * (n : ℝ)) * Real.exp (-(1 / 1000 : ℝ) * (n : ℝ))) := by
            gcongr
      _ = (Real.exp (-(1 / 600 : ℝ) * (n : ℝ)) + 2 * (n : ℝ) * Real.exp (-12 * (n : ℝ))) *
          Real.exp (-(1 / 1000 : ℝ) * (n : ℝ)) := by ring
      _ ≤ 1 * Real.exp (-(1 / 1000 : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right h hexp_pos.le
      _ = Real.exp (-(1 / 1000 : ℝ) * (n : ℝ)) := one_mul _
  have ht1 : Real.exp (-(1 / 600 : ℝ) * (n : ℝ)) ≤ 600 / 601 := by
    have hle : -(1 / 600 : ℝ) * (n : ℝ) ≤ -(1 / 600 : ℝ) := by nlinarith
    have hexp : 601 / 600 ≤ Real.exp (1 / 600 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 600 : ℝ)]
    calc Real.exp (-(1 / 600 : ℝ) * (n : ℝ))
        ≤ Real.exp (-(1 / 600 : ℝ)) := Real.exp_le_exp.mpr hle
      _ = (Real.exp (1 / 600 : ℝ))⁻¹ := Real.exp_neg _
      _ ≤ (601 / 600 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp
      _ = 600 / 601 := by norm_num
  have ht2 : 2 * (n : ℝ) * Real.exp (-12 * (n : ℝ)) ≤ 1 / 1024 := by
    have hn_exp : (n : ℝ) ≤ Real.exp (n : ℝ) := by linarith [Real.add_one_le_exp (n : ℝ)]
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h11 : (2048 : ℝ) ≤ Real.exp 11 := by
      calc (2048 : ℝ) = (2 : ℝ) ^ 11 := by norm_num
        _ ≤ (Real.exp 1) ^ 11 := pow_le_pow_left₀ (by norm_num) h2e 11
        _ = Real.exp 11 := by rw [← Real.exp_nat_mul]; norm_num
    have hle11 : -11 * (n : ℝ) ≤ -11 := by linarith
    calc 2 * (n : ℝ) * Real.exp (-12 * (n : ℝ))
        ≤ 2 * Real.exp (n : ℝ) * Real.exp (-12 * (n : ℝ)) := by gcongr
      _ = 2 * Real.exp (-11 * (n : ℝ)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ 2 * Real.exp (-11) := by gcongr
      _ = 2 * (Real.exp 11)⁻¹ := by rw [Real.exp_neg]
      _ ≤ 2 * (2048 : ℝ)⁻¹ := by gcongr
      _ = 1 / 1024 := by norm_num
  linarith

private lemma traceRegression_rStar_bounds {n p₁ p₂ : ℕ} (hn : 0 < n) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (h400 : 400 * (n : ℝ) ≤ (p₁ : ℝ) * (p₂ : ℝ)) (h16 : 16 ≤ p₁ * p₂) :
    let κ : ℝ := 1 / Real.sqrt 3
    let δ : ℝ := (1 - κ ^ 2) ^ 2 / 3
    let γ : ℝ := κ * δ / 32
    localRadFixedPoint (nuclearSeminorm p₁ p₂)
        (TauCeti.Probability.stdGaussianMatrix p₁ p₂) n γ ≤
      432 * Real.sqrt 3 * Real.sqrt (max (p₁ : ℝ) (p₂ : ℝ) / (n : ℝ)) ∧
    1 / Real.sqrt ((min p₁ p₂ : ℕ) : ℝ) ≤
      localRadFixedPoint (nuclearSeminorm p₁ p₂)
        (TauCeti.Probability.stdGaussianMatrix p₁ p₂) n γ := by
  intro κ δ γ
  have hδ_eq : δ = 4 / 27 := by
    dsimp [δ, κ]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hγ_eq : γ = 1 / (216 * Real.sqrt 3) := by
    dsimp [γ]; rw [hδ_eq]; dsimp [κ]; ring
  have hγ_pos : 0 < γ := by rw [hγ_eq]; positivity
  have h2γ : 2 / γ = 432 * Real.sqrt 3 := by
    rw [hγ_eq]
    have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs3]; ring
  have hle := localRadFixedPoint_nuclear_le (n := n) (p₁ := p₁) (p₂ := p₂) hn hp₁ hγ_pos
  rw [h2γ, Nat.cast_max] at hle
  have hγp : γ * Real.sqrt (n : ℝ) < Real.sqrt (((p₁ * p₂ : ℕ) : ℝ) / 2) / 2 := by
    have hsq_lt : (γ * Real.sqrt (n : ℝ)) ^ 2 <
        (Real.sqrt (((p₁ * p₂ : ℕ) : ℝ) / 2) / 2) ^ 2 := by
      have hlhs : (γ * Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) / 139968 := by
        rw [hγ_eq, mul_pow, div_pow, one_pow, mul_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt (Nat.cast_nonneg n)]
        ring
      have hrhs : (Real.sqrt (((p₁ * p₂ : ℕ) : ℝ) / 2) / 2) ^ 2 = ((p₁ : ℝ) * (p₂ : ℝ)) / 8 := by
        rw [div_pow, Real.sq_sqrt (by positivity), Nat.cast_mul]
        ring
      rw [hlhs, hrhs]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      linarith only [h400, hn_pos]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  have hlb := inv_sqrt_min_le_localRadFixedPoint_nuclear hn hp₁ hp₂ hγ_pos h16 hγp
  exact ⟨hle, hlb⟩

private lemma traceRegression_joint_event_prob {n p₁ p₂ : ℕ} (hn : 0 < n) (hp₁ : 0 < p₁)
    (hp₂ : 0 < p₂)
    (hcond : (n : ℝ) * Real.log ((n : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ))) ≤
      (1 / 800 : ℝ) * (p₁ : ℝ) * (p₂ : ℝ)) :
    let κ : ℝ := 1 / Real.sqrt 3
    let δ : ℝ := (1 - κ ^ 2) ^ 2 / 3
    let γ : ℝ := κ * δ / 32
    let μ := TauCeti.Probability.stdGaussianMatrix p₁ p₂
    let N := nuclearSeminorm p₁ p₂
    1 - Real.exp (-(1 / 1000 : ℝ) * (n : ℝ)) ≤
      (Measure.pi fun _ : Fin n ↦ μ).real
        ({X : Fin n → Matrix (Fin p₁) (Fin p₂) ℝ |
            ∀ h ∈ smallBallCone N μ (localRadFixedPoint N μ n γ),
              predNormSq μ h ≤
                (8 / (δ * κ ^ 2)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, h⟫_ℝ ^ 2)} ∩
          {X : Fin n → Matrix (Fin p₁) (Fin p₂) ℝ |
            ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
              Real.sqrt (max (p₁ : ℝ) (p₂ : ℝ)) / 2 ≤
                ‖(∑ i : Fin n, v i • X i).toEuclideanLin.toContinuousLinearMap‖}) := by
  intro κ δ γ μ N
  have : SecondCountableTopology (Matrix (Fin p₁) (Fin p₂) ℝ) := secondCountable_matrix_fin p₁ p₂
  have hBorel : @BorelSpace (Matrix (Fin p₁) (Fin p₂) ℝ)
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace _ :=
    Matrix.instBorelSpaceOfCountableOfSecondCountableTopology (Fin p₁) (Fin p₂) ℝ
  obtain ⟨h400, -, hlem_cond⟩ := cond_implications hn hp₁ hp₂ hcond
  have hκ_pos : 0 < κ := by positivity
  have hκ_mem : κ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
      (by positivity)⟩
  have hδ_eq : δ = 4 / 27 := by
    dsimp [δ, κ]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hδ_pos : 0 < δ := by rw [hδ_eq]; norm_num
  have hγ_pos : 0 < γ := by positivity
  let P := Measure.pi fun _ : Fin n ↦ μ
  let A : Set (Fin n → Matrix (Fin p₁) (Fin p₂) ℝ) :=
    {X | ∀ h ∈ smallBallCone N μ (localRadFixedPoint N μ n γ),
      predNormSq μ h ≤ (8 / (δ * κ ^ 2)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, h⟫_ℝ ^ 2)}
  have hA_prob : 1 - Real.exp (-δ ^ 2 * (n : ℝ) / 8) ≤ P.real A :=
    @smallBall_quadratic_process_lower_bound_sharp (Matrix (Fin p₁) (Fin p₂) ℝ) _ _ _ _ hBorel
      μ _ N (nuclearSeminorm_coercive p₁ p₂) n hn κ δ hκ_pos hδ_pos
      (hasSmallBall_stdGaussianMatrix p₁ p₂ hκ_mem)
      (localRadFixedPoint_nonempty_nuclear hn hγ_pos)
      (fun s hs ↦ integrable_rademacher_nuclear s hs)
  obtain ⟨E, hE_meas, hE_prob, hE_sub⟩ :=
    trace_spectral_inf_lower_bound_measurable hn hp₁ hp₂ hlem_cond
  have hinter : P.real A + P.real E - 1 ≤ P.real (A ∩ E) := by
    have hsub : A ⊆ (A ∩ E) ∪ Eᶜ := fun X hX ↦ by
      by_cases hE : X ∈ E
      · exact Or.inl ⟨hX, hE⟩
      · exact Or.inr hE
    have hle1 : P.real A ≤ P.real (A ∩ E) + P.real Eᶜ :=
      (measureReal_mono hsub).trans (measureReal_union_le (A ∩ E) Eᶜ)
    rw [measureReal_compl hE_meas, probReal_univ] at hle1
    linarith
  have htail := exp_joint_tail_le hn h400
  rw [hδ_eq] at hA_prob
  have hcomb : 1 - Real.exp (-(1 / 1000 : ℝ) * (n : ℝ)) ≤ P.real (A ∩ E) := by linarith
  exact hcomb.trans (measureReal_mono (Set.inter_subset_inter_right A hE_sub))

private lemma add_sq_le_two_mul_sq {a b : ℝ} : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma max_sq_le_max_sq {a b : ℝ} : (max a b) ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]; exact le_max_right _ _
  · rw [max_eq_left hba]; exact le_max_left _ _

private lemma rank_zero_nuclearSeminorm_eq_zero {p₁ p₂ : ℕ} {hStar : Matrix (Fin p₁) (Fin p₂) ℝ}
    (hr : hStar.rank ≤ 0) : nuclearSeminorm p₁ p₂ hStar = 0 := by
  have hle : nuclearSeminorm p₁ p₂ hStar ≤ 0 := by
    rw [nuclearSeminorm_apply]
    have h0 : hStar.rank = 0 := Nat.eq_zero_of_le_zero hr
    have hbound := Matrix.nuclearNorm_le_sqrt_rank_mul_frobenius hStar
    rw [h0, Nat.cast_zero, Real.sqrt_zero, zero_mul] at hbound
    exact hbound
  exact le_antisymm hle (apply_nonneg (nuclearSeminorm p₁ p₂) hStar)

private lemma rStar_mul_noise_sq_le {n p₁ p₂ : ℕ} (hn : 0 < n) (hp₁ : 0 < p₁) {rStar noiseN : ℝ}
    (hr_nn : 0 ≤ rStar) (hν_nn : 0 ≤ noiseN)
    (hr_le : rStar ≤ 432 * Real.sqrt 3 * Real.sqrt (max (p₁ : ℝ) (p₂ : ℝ) / (n : ℝ)))
    {ξ : Fin n → ℝ} (hν_le : noiseN ≤ 2 * ‖WithLp.toLp 2 ξ‖ / Real.sqrt (max (p₁ : ℝ) (p₂ : ℝ))) :
    (rStar * noiseN) ^ 2 ≤ 2239488 * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmax_pos : (0 : ℝ) < max (p₁ : ℝ) (p₂ : ℝ) :=
    lt_of_lt_of_le (Nat.cast_pos.mpr hp₁) (le_max_left _ _)
  have hcancel : Real.sqrt (max (p₁ : ℝ) (p₂ : ℝ) / (n : ℝ)) *
      (2 * ‖WithLp.toLp 2 ξ‖ / Real.sqrt (max (p₁ : ℝ) (p₂ : ℝ))) =
      2 * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)) := by
    rw [Real.sqrt_div hmax_pos.le]
    have hsm : Real.sqrt (max (p₁ : ℝ) (p₂ : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hmax_pos).ne'
    field_simp [hsm]
  have hrν_le : rStar * noiseN ≤ 864 * Real.sqrt 3 * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)) :=
    calc rStar * noiseN
        ≤ (432 * Real.sqrt 3 * Real.sqrt (max (p₁ : ℝ) (p₂ : ℝ) / (n : ℝ))) *
            (2 * ‖WithLp.toLp 2 ξ‖ / Real.sqrt (max (p₁ : ℝ) (p₂ : ℝ))) :=
          mul_le_mul hr_le hν_le hν_nn (by positivity)
      _ = 432 * Real.sqrt 3 * (Real.sqrt (max (p₁ : ℝ) (p₂ : ℝ) / (n : ℝ)) *
            (2 * ‖WithLp.toLp 2 ξ‖ / Real.sqrt (max (p₁ : ℝ) (p₂ : ℝ)))) := by ring
      _ = 864 * Real.sqrt 3 * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)) := by rw [hcancel]; ring
  have hpow := pow_le_pow_left₀ (mul_nonneg hr_nn hν_nn) hrν_le 2
  have hrhs : (864 * Real.sqrt 3 * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ))) ^ 2 =
      2239488 * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) := by
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sq_sqrt hn_pos.le]
    ring
  linarith only [hpow, hrhs]

private lemma two_rStar_mul_hStar_sq_le {n p₁ p₂ : ℕ} (hn : 0 < n) {rStar starN : ℝ}
    (hr_nn : 0 ≤ rStar) (hs_nn : 0 ≤ starN)
    (hr_le : rStar ≤ 432 * Real.sqrt 3 * Real.sqrt (max (p₁ : ℝ) (p₂ : ℝ) / (n : ℝ))) :
    (2 * (rStar * starN)) ^ 2 ≤ 2239488 * (starN ^ 2 * (((p₁ : ℝ) + (p₂ : ℝ)) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : 2 * (rStar * starN) ≤
      864 * Real.sqrt 3 * Real.sqrt (max (p₁ : ℝ) (p₂ : ℝ) / (n : ℝ)) * starN := by
    have := mul_le_mul_of_nonneg_right hr_le hs_nn
    linarith only [this]
  have hpow2 := pow_le_pow_left₀ (mul_nonneg zero_le_two (mul_nonneg hr_nn hs_nn)) h1 2
  have hrhs2 : (864 * Real.sqrt 3 * Real.sqrt (max (p₁ : ℝ) (p₂ : ℝ) / (n : ℝ)) * starN) ^ 2 =
      2239488 * (starN ^ 2 * (max (p₁ : ℝ) (p₂ : ℝ) / (n : ℝ))) := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sq_sqrt (by positivity)]
    ring
  have hmax_le_sum : max (p₁ : ℝ) (p₂ : ℝ) / (n : ℝ) ≤ ((p₁ : ℝ) + (p₂ : ℝ)) / (n : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) p₂])
      (by linarith [Nat.cast_nonneg (α := ℝ) p₁])
  have hstep : 2239488 * (starN ^ 2 * (max (p₁ : ℝ) (p₂ : ℝ) / (n : ℝ))) ≤
      2239488 * (starN ^ 2 * (((p₁ : ℝ) + (p₂ : ℝ)) / (n : ℝ))) := by gcongr
  linarith only [hpow2, hrhs2, hstep]

private lemma four_sqrt_s_mul_rStar_le_half {n p₁ p₂ s : ℕ} (hn : 0 < n) {rStar : ℝ}
    (hr_le : rStar ≤ 432 * Real.sqrt 3 * Real.sqrt (max (p₁ : ℝ) (p₂ : ℝ) / (n : ℝ)))
    (hsd : (s : ℝ) * max (p₁ : ℝ) (p₂ : ℝ) ≤ (1 / 35831808 : ℝ) * (n : ℝ)) :
    4 * Real.sqrt (s : ℝ) * rStar ≤ 1 / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs_d : Real.sqrt (s : ℝ) * Real.sqrt (max (p₁ : ℝ) (p₂ : ℝ) / (n : ℝ)) ≤
      Real.sqrt (1 / 35831808 : ℝ) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg s)]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_div_assoc', div_le_iff₀ hn_pos]
    exact hsd
  have hconst_sqrt : 1728 * Real.sqrt 3 * Real.sqrt (1 / 35831808 : ℝ) = 1 / 2 := by
    calc 1728 * Real.sqrt 3 * Real.sqrt (1 / 35831808 : ℝ)
        = 1728 * (Real.sqrt 3 * Real.sqrt (1 / 35831808 : ℝ)) := by ring
      _ = 1728 * Real.sqrt ((3 : ℝ) * (1 / 35831808 : ℝ)) := by
          rw [← Real.sqrt_mul (by norm_num)]
      _ = 1728 * Real.sqrt ((1 / 3456 : ℝ) ^ 2) := by norm_num
      _ = 1 / 2 := by rw [Real.sqrt_sq (by norm_num)]; norm_num
  calc 4 * Real.sqrt (s : ℝ) * rStar
      ≤ 4 * Real.sqrt (s : ℝ) *
          (432 * Real.sqrt 3 * Real.sqrt (max (p₁ : ℝ) (p₂ : ℝ) / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hr_le (by positivity)
    _ = 1728 * Real.sqrt 3 *
          (Real.sqrt (s : ℝ) * Real.sqrt (max (p₁ : ℝ) (p₂ : ℝ) / (n : ℝ))) := by ring
    _ ≤ 1728 * Real.sqrt 3 * Real.sqrt (1 / 35831808 : ℝ) :=
        mul_le_mul_of_nonneg_left hs_d (by positivity)
    _ = 1 / 2 := hconst_sqrt

end TraceRegressionHelpers

/-! ### 3. Main Theorems: Theorems 3.5 and 3.6 -/
section TraceRegressionTheorems

/-- **Theorem 3.5** (`L1Interpolation.tex`, `Theorem \ref{corollary matrix}`):
non-asymptotic Frobenius estimation error bounds for the minimum nuclear norm interpolator
under i.i.d. standard Gaussian sensing matrices, both without rank assumptions and in the
rank-`s` regime. -/
theorem traceRegression_interpolator_error_bound :
    ∃ C > (0 : ℝ), ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ c₃ > (0 : ℝ),
      ∀ {n p₁ p₂ : ℕ}, 0 < n → 0 < p₁ → 0 < p₂ →
        (n : ℝ) * Real.log ((n : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ))) ≤ c₁ * (p₁ : ℝ) * (p₂ : ℝ) →
        1 - Real.exp (-c₂ * (n : ℝ)) ≤
          (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.stdGaussianMatrix p₁ p₂).real
            {X : Fin n → Matrix (Fin p₁) (Fin p₂) ℝ |
              ∀ (hStar : Matrix (Fin p₁) (Fin p₂) ℝ) (ξ : Fin n → ℝ)
                (hHat : Matrix (Fin p₁) (Fin p₂) ℝ),
                IsMinNormInterpolator (nuclearSeminorm p₁ p₂) X
                  (fun i ↦ ⟪X i, hStar⟫_ℝ + ξ i) hHat →
                ‖hHat - hStar‖ ^ 2 ≤ C * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ) +
                  nuclearSeminorm p₁ p₂ hStar ^ 2 * (((p₁ : ℝ) + (p₂ : ℝ)) / (n : ℝ))) ∧
                ∀ {s : ℕ}, hStar.rank ≤ s →
                  (s : ℝ) * max (p₁ : ℝ) (p₂ : ℝ) ≤ c₃ * (n : ℝ) →
                  ‖hHat - hStar‖ ^ 2 ≤ C * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ))} := by
  refine ⟨8957952, by norm_num, 1 / 800, by norm_num, 1 / 1000, by norm_num,
    1 / 35831808, by norm_num, ?_⟩
  intro n p₁ p₂ hn hp₁ hp₂ hcond
  let κ : ℝ := 1 / Real.sqrt 3
  let δ : ℝ := (1 - κ ^ 2) ^ 2 / 3
  let γ : ℝ := κ * δ / 32
  let μ := TauCeti.Probability.stdGaussianMatrix p₁ p₂
  let N := nuclearSeminorm p₁ p₂
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hκ_pos : 0 < κ := by positivity
  have hδ_eq : δ = 4 / 27 := by
    dsimp [δ, κ]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hδ_pos : 0 < δ := by rw [hδ_eq]; norm_num
  obtain ⟨h400, h16, -⟩ := cond_implications hn hp₁ hp₂ hcond
  obtain ⟨hr_le, hr_lb⟩ := traceRegression_rStar_bounds hn hp₁ hp₂ h400 h16
  have hjoint := traceRegression_joint_event_prob hn hp₁ hp₂ hcond
  refine hjoint.trans (measureReal_mono ?_)
  rintro X ⟨hX1, hX2⟩ hStar ξ hHat hhHat
  obtain ⟨νHat, hνHat, hν_le⟩ := noiseInterpolator_bound_of_spectralInf hn hp₁ hX2 ξ
  have hrν_sq := rStar_mul_noise_sq_le hn hp₁ (localRadFixedPoint_nonneg _ _ _ _)
    (apply_nonneg N νHat) hr_le hν_le
  have hsb_const_sq : (Real.sqrt 8 / (κ * Real.sqrt δ)) ^ 2 = 162 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8),
      Real.sq_sqrt hδ_pos.le, hδ_eq]
    dsimp [κ]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hsb_term_sq : (Real.sqrt 8 / (κ * Real.sqrt δ) *
      (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ))) ^ 2 =
      162 * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) := by
    rw [mul_pow, hsb_const_sq, div_pow, Real.sq_sqrt hn_pos.le]
  have hpos_xi : 0 ≤ ‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ) := by positivity
  obtain ⟨hp1, hp2_res⟩ := minNormInterpolator_error_bound_of_smallBall_event
    (H := Matrix (Fin p₁) (Fin p₂) ℝ) hn hκ_pos hδ_pos (nuclearSeminorm_coercive p₁ p₂)
    hX1 hStar ξ hHat νHat hhHat hνHat
  refine ⟨?_, ?_⟩
  · rw [predNorm_stdGaussianMatrix] at hp1
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hp1 2
    have hmax_sq := max_sq_le_max_sq
      (a := Real.sqrt 8 / (κ * Real.sqrt δ) * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)))
      (b := localRadFixedPoint N μ n γ * (2 * N hStar + N νHat))
    have hr_star_sq := two_rStar_mul_hStar_sq_le hn (localRadFixedPoint_nonneg _ _ _ _)
      (apply_nonneg N hStar) hr_le
    have hbranch2 : (localRadFixedPoint N μ n γ * (2 * N hStar + N νHat)) ^ 2 ≤
        2 * (2 * (localRadFixedPoint N μ n γ * N hStar)) ^ 2 +
          2 * (localRadFixedPoint N μ n γ * N νHat) ^ 2 := by
      have heq : localRadFixedPoint N μ n γ * (2 * N hStar + N νHat) =
          2 * (localRadFixedPoint N μ n γ * N hStar) +
            localRadFixedPoint N μ n γ * N νHat := by ring
      rw [heq]; exact add_sq_le_two_mul_sq
    have hpos_star : 0 ≤ N hStar ^ 2 * (((p₁ : ℝ) + (p₂ : ℝ)) / (n : ℝ)) := by positivity
    have hmax_le : max ((Real.sqrt 8 / (κ * Real.sqrt δ) *
          (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ))) ^ 2)
          ((localRadFixedPoint N μ n γ * (2 * N hStar + N νHat)) ^ 2) ≤
        8957952 * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ) +
          N hStar ^ 2 * (((p₁ : ℝ) + (p₂ : ℝ)) / (n : ℝ))) :=
      max_le (by linarith only [hsb_term_sq, hpos_xi, hpos_star])
        (by linarith only [hbranch2, hr_star_sq, hrν_sq, hpos_xi, hpos_star])
    exact hpow.trans (hmax_sq.trans hmax_le)
  · intro s hrank hsd
    have h4sr := four_sqrt_s_mul_rStar_le_half hn hr_le hsd
    have hsub_low := nuclear_subdiffLower_ge_half hp₁ hp₂ hr_lb hrank h4sr
    have hsub_ne := normSubdiff_nonempty_of_continuous (H := Matrix (Fin p₁) (Fin p₂) ℝ)
      (continuous_nuclearSeminorm p₁ p₂) hStar
    have hp2' := hp2_res (ζ := 1 / 2) (by norm_num) hsub_ne hsub_low
    rw [predNorm_stdGaussianMatrix] at hp2'
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hp2' 2
    have hmax_sq := max_sq_le_max_sq
      (a := Real.sqrt 8 / (κ * Real.sqrt δ) * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)))
      (b := localRadFixedPoint N μ n γ * N νHat / (1 / 2))
    have hbranch2 : (localRadFixedPoint N μ n γ * N νHat / (1 / 2)) ^ 2 =
        4 * (localRadFixedPoint N μ n γ * N νHat) ^ 2 := by ring
    have hmax_le : max ((Real.sqrt 8 / (κ * Real.sqrt δ) *
          (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ))) ^ 2)
          ((localRadFixedPoint N μ n γ * N νHat / (1 / 2)) ^ 2) ≤
        8957952 * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) := by
      rw [hbranch2]
      exact max_le (by linarith only [hsb_term_sq, hpos_xi])
        (by linarith only [hrν_sq, hpos_xi])
    exact hpow.trans (hmax_sq.trans hmax_le)

/-- **Theorem 3.6** (`L1Interpolation.tex`, `Theorem \ref{erm trace regression}`):
non-asymptotic Frobenius estimation error bounds for the regularized nuclear-norm empirical risk
minimizer (`lam > 0`) under i.i.d. standard Gaussian sensing matrices, both without rank
assumptions and in the rank-`s` regime. -/
theorem traceRegression_rerm_error_bound :
    ∃ C > (0 : ℝ), ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ c₃ > (0 : ℝ),
      ∀ {n p₁ p₂ : ℕ}, 0 < n → 0 < p₁ → 0 < p₂ →
        (n : ℝ) * Real.log ((n : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ))) ≤ c₁ * (p₁ : ℝ) * (p₂ : ℝ) →
        1 - Real.exp (-c₂ * (n : ℝ)) ≤
          (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.stdGaussianMatrix p₁ p₂).real
            {X : Fin n → Matrix (Fin p₁) (Fin p₂) ℝ |
              ∀ (lam : ℝ) (hStar : Matrix (Fin p₁) (Fin p₂) ℝ) (ξ : Fin n → ℝ)
                (hLam : Matrix (Fin p₁) (Fin p₂) ℝ),
                0 < lam →
                IsRERM (nuclearSeminorm p₁ p₂) X (fun i ↦ ⟪X i, hStar⟫_ℝ + ξ i) lam hLam →
                ‖hLam - hStar‖ ^ 2 ≤ C * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ) +
                  nuclearSeminorm p₁ p₂ hStar ^ 2 * (((p₁ : ℝ) + (p₂ : ℝ)) / (n : ℝ)) +
                  lam * nuclearSeminorm p₁ p₂ hStar) ∧
                ∀ {s : ℕ}, hStar.rank ≤ s →
                  (s : ℝ) * max (p₁ : ℝ) (p₂ : ℝ) ≤ c₃ * (n : ℝ) →
                  ‖hLam - hStar‖ ^ 2 ≤ C * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ) +
                    (s : ℝ) * lam ^ 2)} := by
  refine ⟨8957952, by norm_num, 1 / 800, by norm_num, 1 / 1000, by norm_num,
    1 / 35831808, by norm_num, ?_⟩
  intro n p₁ p₂ hn hp₁ hp₂ hcond
  let κ : ℝ := 1 / Real.sqrt 3
  let δ : ℝ := (1 - κ ^ 2) ^ 2 / 3
  let γ : ℝ := κ * δ / 32
  let μ := TauCeti.Probability.stdGaussianMatrix p₁ p₂
  let N := nuclearSeminorm p₁ p₂
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hκ_pos : 0 < κ := by positivity
  have hδ_eq : δ = 4 / 27 := by
    dsimp [δ, κ]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hδ_pos : 0 < δ := by rw [hδ_eq]; norm_num
  obtain ⟨h400, h16, -⟩ := cond_implications hn hp₁ hp₂ hcond
  obtain ⟨hr_le, hr_lb⟩ := traceRegression_rStar_bounds hn hp₁ hp₂ h400 h16
  have hr_pos : 0 < localRadFixedPoint N μ n γ :=
    lt_of_lt_of_le (one_div_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (lt_min hp₁ hp₂)))) hr_lb
  have hjoint := traceRegression_joint_event_prob hn hp₁ hp₂ hcond
  refine hjoint.trans (measureReal_mono ?_)
  rintro X ⟨hX1, hX2⟩ lam hStar ξ hLam hlam hRERM
  obtain ⟨νHat, hνHat, hν_le⟩ := noiseInterpolator_bound_of_spectralInf hn hp₁ hX2 ξ
  have hrν_sq := rStar_mul_noise_sq_le hn hp₁ (localRadFixedPoint_nonneg _ _ _ _)
    (apply_nonneg N νHat) hr_le hν_le
  have hδκ_val : δ * κ ^ 2 = 4 / 81 := by
    rw [hδ_eq]; dsimp [κ]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h2sqrt8_sq : (2 * Real.sqrt 8 / (Real.sqrt δ * κ)) ^ 2 = 648 := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8),
      Real.sq_sqrt hδ_pos.le, hδκ_val]
    norm_num
  have h4sqrt8_sq : (4 * Real.sqrt 8 / (Real.sqrt δ * κ)) ^ 2 = 2592 := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8),
      Real.sq_sqrt hδ_pos.le, hδκ_val]
    norm_num
  have h32_val : 32 / (δ * κ ^ 2) = 648 := by rw [hδκ_val]; norm_num
  have hpos_xi : 0 ≤ ‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ) := by positivity
  obtain ⟨hp1, hp2_res⟩ := rerm_error_bound_of_smallBall_event
    (H := Matrix (Fin p₁) (Fin p₂) ℝ) hn hκ_pos hδ_pos (nuclearSeminorm_coercive p₁ p₂)
    hX1 hlam hStar ξ hLam νHat hRERM hνHat
  refine ⟨?_, ?_⟩
  · rw [predNorm_stdGaussianMatrix] at hp1
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hp1 2
    have hmax_sq := max_sq_le_max_sq
      (a := 2 * Real.sqrt 8 / (Real.sqrt δ * κ) *
        (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ) + Real.sqrt (lam * N hStar)))
      (b := localRadFixedPoint N μ n γ * (2 * N hStar + N νHat))
    have hbranch1 : (2 * Real.sqrt 8 / (Real.sqrt δ * κ) *
        (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ) + Real.sqrt (lam * N hStar))) ^ 2 ≤
        1296 * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ) + lam * N hStar) := by
      rw [mul_pow, h2sqrt8_sq]
      have hadd : (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ) + Real.sqrt (lam * N hStar)) ^ 2 ≤
          2 * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)) ^ 2 +
            2 * (Real.sqrt (lam * N hStar)) ^ 2 := add_sq_le_two_mul_sq
      rw [div_pow, Real.sq_sqrt hn_pos.le,
        Real.sq_sqrt (mul_nonneg hlam.le (apply_nonneg N hStar))] at hadd
      linarith only [hadd]
    have hr_star_sq := two_rStar_mul_hStar_sq_le hn (localRadFixedPoint_nonneg _ _ _ _)
      (apply_nonneg N hStar) hr_le
    have hbranch2 : (localRadFixedPoint N μ n γ * (2 * N hStar + N νHat)) ^ 2 ≤
        2 * (2 * (localRadFixedPoint N μ n γ * N hStar)) ^ 2 +
          2 * (localRadFixedPoint N μ n γ * N νHat) ^ 2 := by
      have heq : localRadFixedPoint N μ n γ * (2 * N hStar + N νHat) =
          2 * (localRadFixedPoint N μ n γ * N hStar) +
            localRadFixedPoint N μ n γ * N νHat := by ring
      rw [heq]; exact add_sq_le_two_mul_sq
    have hpos_star : 0 ≤ N hStar ^ 2 * (((p₁ : ℝ) + (p₂ : ℝ)) / (n : ℝ)) := by positivity
    have hpos_lam : 0 ≤ lam * N hStar := mul_nonneg hlam.le (apply_nonneg N hStar)
    have hmax_le : max ((2 * Real.sqrt 8 / (Real.sqrt δ * κ) *
          (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ) + Real.sqrt (lam * N hStar))) ^ 2)
          ((localRadFixedPoint N μ n γ * (2 * N hStar + N νHat)) ^ 2) ≤
        8957952 * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ) +
          N hStar ^ 2 * (((p₁ : ℝ) + (p₂ : ℝ)) / (n : ℝ)) + lam * N hStar) :=
      max_le (by linarith only [hbranch1, hpos_xi, hpos_star, hpos_lam])
        (by linarith only [hbranch2, hr_star_sq, hrν_sq, hpos_xi, hpos_star, hpos_lam])
    exact hpow.trans (hmax_sq.trans hmax_le)
  · intro s hrank hsd
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · have hstar0 : N hStar = 0 := rank_zero_nuclearSeminorm_eq_zero hrank
      rw [predNorm_stdGaussianMatrix] at hp1
      rw [hstar0, mul_zero, Real.sqrt_zero, add_zero, mul_zero, zero_add] at hp1
      have hpow := pow_le_pow_left₀ (norm_nonneg _) hp1 2
      have hmax_sq := max_sq_le_max_sq
        (a := 2 * Real.sqrt 8 / (Real.sqrt δ * κ) * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)))
        (b := localRadFixedPoint N μ n γ * N νHat)
      have hbranch1 : (2 * Real.sqrt 8 / (Real.sqrt δ * κ) *
          (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ))) ^ 2 =
          648 * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) := by
        rw [mul_pow, h2sqrt8_sq, div_pow, Real.sq_sqrt hn_pos.le]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      exact hpow.trans (hmax_sq.trans (max_le
        (by linarith only [hbranch1, hpos_xi]) (by linarith only [hrν_sq, hpos_xi])))
    · have h4sr := four_sqrt_s_mul_rStar_le_half hn hr_le hsd
      have hsub_low := nuclear_subdiffLower_ge_half hp₁ hp₂ hr_lb hrank h4sr
      have hsub_up := nuclear_subdiffUpper_le hr_pos.le hrank
      have hsub_ne := normSubdiff_nonempty_of_continuous (H := Matrix (Fin p₁) (Fin p₂) ℝ)
        (continuous_nuclearSeminorm p₁ p₂) hStar
      have hζBar_pos : 0 < Real.sqrt (s : ℝ) * localRadFixedPoint N μ n γ :=
        mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs_pos)) hr_pos
      have hp2' := hp2_res (ζ := 1 / 2) (ζBar := Real.sqrt (s : ℝ) * localRadFixedPoint N μ n γ)
        hr_pos (by norm_num) hζBar_pos hsub_ne hsub_low hsub_up
      rw [predNorm_stdGaussianMatrix] at hp2'
      have hcancel : lam * (Real.sqrt (s : ℝ) * localRadFixedPoint N μ n γ) /
          localRadFixedPoint N μ n γ = Real.sqrt (s : ℝ) * lam := by
        field_simp [hr_pos.ne']
      rw [hcancel, h32_val] at hp2'
      have hpow := pow_le_pow_left₀ (norm_nonneg _) hp2' 2
      have hmax_sq := max_sq_le_max_sq
        (a := 4 * Real.sqrt 8 / (Real.sqrt δ * κ) * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)) +
          648 * (Real.sqrt (s : ℝ) * lam))
        (b := localRadFixedPoint N μ n γ * N νHat / (1 / 2))
      have hbranch1 : (4 * Real.sqrt 8 / (Real.sqrt δ * κ) *
          (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)) + 648 * (Real.sqrt (s : ℝ) * lam)) ^ 2 ≤
          5184 * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) + 839808 * ((s : ℝ) * lam ^ 2) := by
        have hadd : (4 * Real.sqrt 8 / (Real.sqrt δ * κ) *
              (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)) + 648 * (Real.sqrt (s : ℝ) * lam)) ^ 2 ≤
            2 * (4 * Real.sqrt 8 / (Real.sqrt δ * κ) *
              (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ))) ^ 2 +
            2 * (648 * (Real.sqrt (s : ℝ) * lam)) ^ 2 := add_sq_le_two_mul_sq
        have ht1 : (4 * Real.sqrt 8 / (Real.sqrt δ * κ) *
            (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ))) ^ 2 =
            2592 * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) := by
          rw [mul_pow, h4sqrt8_sq, div_pow, Real.sq_sqrt hn_pos.le]
        have ht2 : (648 * (Real.sqrt (s : ℝ) * lam)) ^ 2 = 419904 * ((s : ℝ) * lam ^ 2) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg s)]
          ring
        linarith only [hadd, ht1, ht2]
      have hbranch2 : (localRadFixedPoint N μ n γ * N νHat / (1 / 2)) ^ 2 =
          4 * (localRadFixedPoint N μ n γ * N νHat) ^ 2 := by ring
      have hpos_slam : 0 ≤ (s : ℝ) * lam ^ 2 := by positivity
      have hmax_le : max ((4 * Real.sqrt 8 / (Real.sqrt δ * κ) *
            (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)) + 648 * (Real.sqrt (s : ℝ) * lam)) ^ 2)
            ((localRadFixedPoint N μ n γ * N νHat / (1 / 2)) ^ 2) ≤
          8957952 * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ) + (s : ℝ) * lam ^ 2) := by
        rw [hbranch2]
        exact max_le (by linarith only [hbranch1, hpos_xi, hpos_slam])
          (by linarith only [hrν_sq, hpos_xi, hpos_slam])
      exact hpow.trans (hmax_sq.trans hmax_le)

end TraceRegressionTheorems

end Papers.arxiv_2012_00807
