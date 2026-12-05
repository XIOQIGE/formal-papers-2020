module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Cockayne, Ilse C. F. Ipsen, Chris J.
   Oates, Tim W. Reid, "Probabilistic Iterative Methods for Linear Systems", arXiv:2012.12615
   (v1), https://arxiv.org/abs/2012.12615v1. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_12615.StrongCalibration

import Mathlib.Tactic.FinCases
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Weak Calibration and Comparison with Strong Calibration

Formalizes Section 4.1 (`main_text.tex:582–636`) and the strong-versus-weak calibration
comparison (`main_text.tex:896–899`) of Cockayne, Ipsen, Oates, and Reid (`arXiv:2012.12615v1`)
under standard Lean axioms:
* Marginal output distribution `marginalOutputDist`, product-space representation
  `marginalOutputDist_eq_map_prod`, and weak calibration `IsWeaklyCalibrated`
  (, `isWeaklyCalibrated_const`).
* Exact linear Gaussian marginal law `gaussian_linear_marginal_law` and Stein self-consistency
  equivalence `gaussian_linear_marginal_eq_self_iff`.
* Exact weak calibration characterization `isWeaklyCalibrated_stationary_iff` for stationary
  linear probabilistic iterative methods.
* Uncorrelated strong-implies-weak calibration
  `isWeaklyCalibrated_of_stronglyCalibrated_uncorrelated`.
* Asymptotic marginal covariance self-consistency `tendsto_stationaryMarginalCov_of_norm_lt_one`.
* `Fin 2` Richardson counterexample `exists_stronglyCalibrated_not_weaklyCalibrated_richardson`
  ($\omega = 2/3$) proving that strong calibration does not imply weak calibration in general.
-/

public section

open MeasureTheory ProbabilityTheory Matrix WithLp Filter
open scoped RealInnerProductSpace Topology BigOperators MatrixOrder

namespace Papers.arxiv_2012_12615

/-! ### 1. Marginal Output Distribution and Weak Calibration -/

section WeakCalibration

variable {E : Type*} [MeasurableSpace E]

/-- Marginal output distribution $\nu$ obtained by drawing $X \sim \mu_0$, forming $b = A(X)$,
and sampling $Y \mid X \sim \mathrm{pnmOut}(b)$. -/
noncomputable def marginalOutputDist (μ₀ : Measure E) (A : E → E) (pnmOut : E → Measure E) :
    Measure E :=
  μ₀.bind (fun x ↦ pnmOut (A x))
/-- Definitional unfolding of `marginalOutputDist`. -/
theorem marginalOutputDist_def (μ₀ : Measure E) (A : E → E) (pnmOut : E → Measure E) :
    marginalOutputDist μ₀ A pnmOut = μ₀.bind (fun x ↦ pnmOut (A x)) := by rfl

/-- Product-space pushforward representation of `marginalOutputDist` when `pnmOut b = μ₀.map (S b)`.
-/
theorem marginalOutputDist_eq_map_prod (μ₀ : Measure E) [SFinite μ₀] (A : E → E)
    (S : E → E → E) (hSA : Measurable (fun p : E × E ↦ S (A p.1) p.2)) :
    marginalOutputDist μ₀ A (fun b ↦ μ₀.map (S b)) =
      (μ₀.prod μ₀).map (fun p : E × E ↦ S (A p.1) p.2) := by
  have hS_x : ∀ x : E, Measurable (S (A x)) := fun x ↦
    hSA.comp (measurable_const.prodMk measurable_id)
  have hmeas_kernel : Measurable (fun x : E ↦ μ₀.map (S (A x))) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    rw [show (fun x : E ↦ (μ₀.map (S (A x))) s) =
      fun x : E ↦ μ₀ (Prod.mk x ⁻¹' ((fun p : E × E ↦ S (A p.1) p.2) ⁻¹' s)) from
        funext fun x ↦ by rw [Measure.map_apply (hS_x x) hs]; rfl]
    exact measurable_measure_prodMk_left (hs.preimage hSA)
  ext s hs
  rw [marginalOutputDist_def, Measure.bind_apply hs hmeas_kernel.aemeasurable,
    Measure.map_apply hSA hs, Measure.prod_apply (hs.preimage hSA)]
  refine lintegral_congr fun x ↦ ?_; rw [Measure.map_apply (hS_x x) hs]; rfl

/-- Weak calibration (self-consistency): for every $m > 0$, `marginalOutputDist μ₀ A (pnmSeq m)`
equals the prior $\mu_0$. -/
def IsWeaklyCalibrated (μ₀ : Measure E) (A : E → E) (pnmSeq : ℕ → E → Measure E) : Prop :=
  ∀ m > 0, marginalOutputDist μ₀ A (pnmSeq m) = μ₀
/-- Definitional unfolding of `IsWeaklyCalibrated`. -/
theorem isWeaklyCalibrated_def (μ₀ : Measure E) (A : E → E) (pnmSeq : ℕ → E → Measure E) :
    IsWeaklyCalibrated μ₀ A pnmSeq ↔ ∀ m > 0, marginalOutputDist μ₀ A (pnmSeq m) = μ₀ := by rfl
@[simp] theorem isWeaklyCalibrated_iff (μ₀ : Measure E) (A : E → E) (pnmSeq : ℕ → E → Measure E) :
    IsWeaklyCalibrated μ₀ A pnmSeq ↔ ∀ m > 0, marginalOutputDist μ₀ A (pnmSeq m) = μ₀ := by rfl

/-- A method whose output distribution is identically `μ₀` for every $b$ and $m > 0$ is weakly
calibrated when `μ₀` is a probability measure. -/
theorem isWeaklyCalibrated_const (μ₀ : Measure E) [IsProbabilityMeasure μ₀] (A : E → E)
    (pnmSeq : ℕ → E → Measure E) (hconst : ∀ m > 0, ∀ b : E, pnmSeq m b = μ₀) :
    IsWeaklyCalibrated μ₀ A pnmSeq := by
  rw [isWeaklyCalibrated_iff]; intro m hm
  rw [marginalOutputDist_def,
    show (fun x : E ↦ pnmSeq m (A x)) = fun _ : E ↦ μ₀ from funext fun x ↦ hconst m hm (A x)]
  ext s hs; rw [Measure.bind_apply hs measurable_const.aemeasurable, lintegral_const,
    measure_univ, mul_one]

end WeakCalibration

/-! ### 2. Linear Gaussian Marginals and Stationary Weak Calibration -/

section LinearGaussianMarginal

variable {d : ℕ}

/-- Exact Gaussian marginal law of $(X, X_0) \mapsto (I_d - M) X + M X_0$ under
$(X, X_0) \sim \mathcal{N}(x_0, S_0) \otimes \mathcal{N}(x_0, S_0)$. -/
theorem gaussian_linear_marginal_law (x₀ : EuclideanSpace ℝ (Fin d))
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosSemidef) (M : Matrix (Fin d) (Fin d) ℝ) :
    ((multivariateGaussian x₀ S₀).prod (multivariateGaussian x₀ S₀)).map
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          toEuclideanCLM (𝕜 := ℝ) (1 - M) p.1 + toEuclideanCLM (𝕜 := ℝ) M p.2) =
      multivariateGaussian x₀ ((1 - M) * S₀ * (1 - M)ᵀ + M * S₀ * Mᵀ) := by
  let μ₀ := multivariateGaussian x₀ S₀
  have hconv : (μ₀.prod μ₀).map
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        toEuclideanCLM (𝕜 := ℝ) (1 - M) p.1 + toEuclideanCLM (𝕜 := ℝ) M p.2) =
      (μ₀.map (fun x ↦ toEuclideanCLM (𝕜 := ℝ) (1 - M) x + 0)) ∗
        (μ₀.map (fun y ↦ toEuclideanCLM (𝕜 := ℝ) M y + 0)) := by
    rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext p; simp
  have hpsd1 := posSemidef_mul_mul_transpose hS₀ (1 - M)
  have hpsd2 := posSemidef_mul_mul_transpose hS₀ M
  rw [hconv, multivariateGaussian_map_affine x₀ hS₀ (1 - M) 0,
    multivariateGaussian_map_affine x₀ hS₀ M 0,
    TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian _ _ hpsd1 hpsd2]
  congr 1
  rw [add_zero, add_zero, ← add_apply, ← map_add, sub_add_cancel, map_one, one_apply_eq_self]

/-- A linear Gaussian iteration with error matrix $M$ leaves $\mathcal{N}(x_0, S_0)$ invariant iff
$(I_d - M) S_0 (I_d - M)^\top + M S_0 M^\top = S_0$. -/
theorem gaussian_linear_marginal_eq_self_iff (x₀ : EuclideanSpace ℝ (Fin d))
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosSemidef) (M : Matrix (Fin d) (Fin d) ℝ) :
    ((multivariateGaussian x₀ S₀).prod (multivariateGaussian x₀ S₀)).map
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          toEuclideanCLM (𝕜 := ℝ) (1 - M) p.1 + toEuclideanCLM (𝕜 := ℝ) M p.2) =
      multivariateGaussian x₀ S₀ ↔ (1 - M) * S₀ * (1 - M)ᵀ + M * S₀ * Mᵀ = S₀ := by
  rw [gaussian_linear_marginal_law x₀ hS₀ M]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hcov := congrArg TauCeti.covMatrix h
  rwa [TauCeti.Probability.covMatrix_multivariateGaussian x₀
      ((posSemidef_mul_mul_transpose hS₀ (1 - M)).add (posSemidef_mul_mul_transpose hS₀ M)),
    TauCeti.Probability.covMatrix_multivariateGaussian x₀ hS₀] at hcov

private lemma stationaryIterate_inv_eq (x₀ : EuclideanSpace ℝ (Fin d))
    {A G : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A) (x : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    stationaryIterate G (toEuclideanCLM (𝕜 := ℝ) ((1 - G) * A⁻¹) (toEuclideanCLM (𝕜 := ℝ) A x))
        x₀ m =
      toEuclideanCLM (𝕜 := ℝ) (1 - G ^ m) x + toEuclideanCLM (𝕜 := ℝ) (G ^ m) x₀ := by
  have hfp := isFixedPointConsistent_of_inv (G := G) hA rfl rfl (x := x)
  have herr := stationaryIterate_error_eq hfp x₀ m
  calc stationaryIterate G (toEuclideanCLM (𝕜 := ℝ) ((1 - G) * A⁻¹)
        (toEuclideanCLM (𝕜 := ℝ) A x)) x₀ m
      = x - toEuclideanCLM (𝕜 := ℝ) (G ^ m) (x - x₀) := by rw [← herr]; abel
    _ = toEuclideanCLM (𝕜 := ℝ) (1 - G ^ m) x + toEuclideanCLM (𝕜 := ℝ) (G ^ m) x₀ := by
      rw [map_sub, map_sub, map_one, sub_apply, one_apply_eq_self]; abel

/-- Marginal output distribution of a linear stationary first-degree method with
$f(b) = (I_d - G) A^{-1} b$ initialized at $\mathcal{N}(x_0, S_0)$ after $m$ steps. -/
theorem marginalOutputDist_stationary (x₀ : EuclideanSpace ℝ (Fin d))
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosSemidef) {A G : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUnit A) (m : ℕ) :
    marginalOutputDist (multivariateGaussian x₀ S₀) (toEuclideanCLM (𝕜 := ℝ) A)
        (fun b ↦ probabilisticIterate
          (fun _ ↦ stationaryAffineMap G (toEuclideanCLM (𝕜 := ℝ) ((1 - G) * A⁻¹) b)) m
          (multivariateGaussian x₀ S₀)) =
      multivariateGaussian x₀ ((1 - G ^ m) * S₀ * (1 - G ^ m)ᵀ + G ^ m * S₀ * (G ^ m)ᵀ) := by
  let S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun b y ↦ (stationaryAffineMap G (toEuclideanCLM (𝕜 := ℝ) ((1 - G) * A⁻¹) b))^[m] y
  have hprob : (fun b ↦ probabilisticIterate
      (fun _ ↦ stationaryAffineMap G (toEuclideanCLM (𝕜 := ℝ) ((1 - G) * A⁻¹) b)) m
      (multivariateGaussian x₀ S₀)) = fun b ↦ (multivariateGaussian x₀ S₀).map (S b) :=
    funext fun b ↦ probabilisticIterate_stationary G _ m _
  have hSA : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      S (toEuclideanCLM (𝕜 := ℝ) A p.1) p.2) =
      fun p ↦ toEuclideanCLM (𝕜 := ℝ) (1 - G ^ m) p.1 + toEuclideanCLM (𝕜 := ℝ) (G ^ m) p.2 :=
    funext fun p ↦ by
      dsimp only [S]
      rw [← stationaryIterate_def, stationaryIterate_inv_eq p.2 hA p.1 m]
  rw [hprob, marginalOutputDist_eq_map_prod _ _ S (by rw [hSA]; fun_prop), hSA,
    gaussian_linear_marginal_law x₀ hS₀ (G ^ m)]

private lemma marginalCov_eq_self_iff_two_smul (M S₀ : Matrix (Fin d) (Fin d) ℝ) :
    (1 - M) * S₀ * (1 - M)ᵀ + M * S₀ * Mᵀ = S₀ ↔
      (2 : ℝ) • (M * S₀ * Mᵀ) = M * S₀ + S₀ * Mᵀ := by
  have hexp : (1 - M) * S₀ * (1 - M)ᵀ + M * S₀ * Mᵀ =
      S₀ + ((2 : ℝ) • (M * S₀ * Mᵀ) - (M * S₀ + S₀ * Mᵀ)) := by
    rw [transpose_sub, transpose_one, two_smul]
    noncomm_ring
  rw [hexp, add_eq_left, sub_eq_zero]

/-- Necessary and sufficient condition for weak calibration of a linear stationary probabilistic
iterative method initialized at $\mathcal{N}(x_0, S_0)$: for all $m > 0$,
$2 G^m S_0 (G^m)^\top = G^m S_0 + S_0 (G^m)^\top$. -/
theorem isWeaklyCalibrated_stationary_iff (x₀ : EuclideanSpace ℝ (Fin d))
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosSemidef) {A G : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUnit A) :
    IsWeaklyCalibrated (multivariateGaussian x₀ S₀) (toEuclideanCLM (𝕜 := ℝ) A)
        (fun m b ↦ probabilisticIterate
          (fun _ ↦ stationaryAffineMap G (toEuclideanCLM (𝕜 := ℝ) ((1 - G) * A⁻¹) b)) m
          (multivariateGaussian x₀ S₀)) ↔
      ∀ m > 0, (2 : ℝ) • (G ^ m * S₀ * (G ^ m)ᵀ) = G ^ m * S₀ + S₀ * (G ^ m)ᵀ := by
  rw [isWeaklyCalibrated_iff]
  refine forall₂_congr fun m _ ↦ ?_
  rw [marginalOutputDist_stationary x₀ hS₀ hA m, ← marginalCov_eq_self_iff_two_smul (G ^ m) S₀]
  rw [← gaussian_linear_marginal_law x₀ hS₀ (G ^ m)]
  exact gaussian_linear_marginal_eq_self_iff x₀ hS₀ (G ^ m)

end LinearGaussianMarginal

/-! ### 3. When Strong Calibration Implies Weak Calibration -/

section UncorrelatedImpliesWeak

variable {d : ℕ}

private lemma covMatrix_eq_of_whitened_eq_stdGaussian
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : Measurable Z) {T : Matrix (Fin d) (Fin d) ℝ} (hT : T.PosDef)
    (hwhite : μ.map (fun ω ↦ toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt T)⁻¹ (Z ω)) =
      multivariateGaussian 0 1) :
    μ.map Z = (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1).map
      (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt T)) := by
  have hL_unit : IsUnit (CFC.sqrt T) := (isLeftSqrtFactor_cfc_sqrt hT.posSemidef).isUnit hT
  have hdet := (Matrix.isUnit_iff_isUnit_det (CFC.sqrt T)).mp hL_unit
  have hcomp : (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt T) ∘
      fun ω ↦ toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt T)⁻¹ (Z ω)) = Z := by
    funext ω; rw [Function.comp_apply, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.mul_def, ← map_mul, Matrix.mul_nonsing_inv _ hdet, map_one,
      one_apply_eq_self]
  have hmeas_w : Measurable (fun ω ↦ toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt T)⁻¹ (Z ω)) :=
    (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt T)⁻¹).measurable.comp hZ
  rw [← hwhite, Measure.map_map (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt T)).measurable hmeas_w, hcomp]

/-- When a Gaussian probabilistic numerical method is strongly calibrated with $b$-independent
covariance `covSeq m` and affine point estimate `meanSeq m (A X) = x₀ + (1 - M) (X - x₀)`
uncorrelated with the residual (`(1 - M) * S₀ * Mᵀ + M * S₀ * (1 - M)ᵀ = 0`), the method is
also weakly calibrated. -/
theorem isWeaklyCalibrated_of_stronglyCalibrated_uncorrelated (x₀ : EuclideanSpace ℝ (Fin d))
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosSemidef) (A : Matrix (Fin d) (Fin d) ℝ)
    (meanSeq : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (covSeq : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hstrong : IsStronglyCalibratedNonsingular (multivariateGaussian x₀ S₀) A meanSeq
      (fun m _ ↦ covSeq m))
    (huncorr : ∀ m > 0, ∃ M : Matrix (Fin d) (Fin d) ℝ,
      (∀ x, meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x) =
        x₀ + toEuclideanCLM (𝕜 := ℝ) (1 - M) (x - x₀)) ∧
      (1 - M) * S₀ * Mᵀ + M * S₀ * (1 - M)ᵀ = 0) :
    IsWeaklyCalibrated (multivariateGaussian x₀ S₀) (toEuclideanCLM (𝕜 := ℝ) A)
      (fun m b ↦ multivariateGaussian (meanSeq m b) (covSeq m)) := by
  rw [isWeaklyCalibrated_iff]; intro m hm
  rw [isStronglyCalibratedNonsingular_iff] at hstrong
  obtain ⟨hpd_fn, hwhite⟩ := hstrong m hm
  have hpd : (covSeq m).PosDef := hpd_fn 0
  obtain ⟨M, hmean_eq, hcross⟩ := huncorr m hm
  have hres_eq : (fun x ↦ x - meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x)) =
      fun x ↦ toEuclideanCLM (𝕜 := ℝ) M x + (-toEuclideanCLM (𝕜 := ℝ) M x₀) := by
    funext x
    simp only [hmean_eq, map_sub, map_one, sub_apply, one_apply_eq_self]
    abel
  have hZ_meas : Measurable (fun x ↦ x - meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x)) := by
    rw [hres_eq]; fun_prop
  have hlaw_res := covMatrix_eq_of_whitened_eq_stdGaussian (multivariateGaussian x₀ S₀)
    hZ_meas hpd hwhite
  have hpush_sqrt : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1).map
      (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (covSeq m))) = multivariateGaussian 0 (covSeq m) := by
    rw [show (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (covSeq m)) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      fun v ↦ toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (covSeq m)) v + 0 from funext fun v ↦ by simp,
      multivariateGaussian_map_affine 0 Matrix.PosSemidef.one (CFC.sqrt (covSeq m)) 0,
      map_zero, zero_add, Matrix.mul_one,
      (isLeftSqrtFactor_iff _ _).mp (isLeftSqrtFactor_cfc_sqrt hpd.posSemidef)]
  have hpush_M : (multivariateGaussian x₀ S₀).map
      (fun x ↦ toEuclideanCLM (𝕜 := ℝ) M x + (-toEuclideanCLM (𝕜 := ℝ) M x₀)) =
      multivariateGaussian 0 (M * S₀ * Mᵀ) := by
    rw [multivariateGaussian_map_affine x₀ hS₀ M (-toEuclideanCLM (𝕜 := ℝ) M x₀), add_neg_cancel]
  rw [hres_eq, hpush_M, hpush_sqrt] at hlaw_res
  have hcov_eq : M * S₀ * Mᵀ = covSeq m := by
    have hcov := congrArg TauCeti.covMatrix hlaw_res
    rwa [TauCeti.Probability.covMatrix_multivariateGaussian 0 (posSemidef_mul_mul_transpose hS₀ M),
      TauCeti.Probability.covMatrix_multivariateGaussian 0 hpd.posSemidef] at hcov
  have hS₀_decomp : (1 - M) * S₀ * (1 - M)ᵀ + covSeq m = S₀ := by
    rw [← hcov_eq]
    have hsum : ((1 - M) * S₀ * (1 - M)ᵀ + M * S₀ * Mᵀ) +
        ((1 - M) * S₀ * Mᵀ + M * S₀ * (1 - M)ᵀ) = S₀ := by
      calc ((1 - M) * S₀ * (1 - M)ᵀ + M * S₀ * Mᵀ) + ((1 - M) * S₀ * Mᵀ + M * S₀ * (1 - M)ᵀ)
          = ((1 - M) + M) * S₀ * ((1 - M) + M)ᵀ := by
            rw [transpose_add, transpose_sub, transpose_one]; noncomm_ring
        _ = S₀ := by simp
    rw [hcross, add_zero] at hsum; exact hsum
  have hmean_aff : (fun x ↦ meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x)) =
      fun x ↦ toEuclideanCLM (𝕜 := ℝ) (1 - M) x + toEuclideanCLM (𝕜 := ℝ) M x₀ := by
    funext x
    simp only [hmean_eq, map_sub, map_one, sub_apply, one_apply_eq_self]; abel
  have hgauss_eq : (fun x ↦ multivariateGaussian (meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x))
      (covSeq m)) = fun x ↦ (multivariateGaussian 0 (covSeq m)).map
        (fun z ↦ z + meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x)) := by
    funext x
    rw [show (fun z : EuclideanSpace ℝ (Fin d) ↦ z + meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x)) =
      fun z ↦ toEuclideanCLM (𝕜 := ℝ) 1 z + meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x) from
        funext fun z ↦ by simp,
      multivariateGaussian_map_affine 0 hpd.posSemidef 1 _, map_zero, zero_add,
      Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  have hconv_prod : marginalOutputDist (multivariateGaussian x₀ S₀) (toEuclideanCLM (𝕜 := ℝ) A)
      (fun b ↦ multivariateGaussian (meanSeq m b) (covSeq m)) =
      ((multivariateGaussian x₀ S₀).map (fun x ↦ meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x))) ∗
        multivariateGaussian 0 (covSeq m) := by
    rw [marginalOutputDist_def, hgauss_eq]
    let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x)
    have hmeanA : Measurable g := by
      dsimp only [g]
      rw [hmean_aff]
      fun_prop
    let ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (covSeq m)
    let fadd : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun p ↦ p.2 + g p.1
    have hfadd : Measurable fadd := measurable_snd.add (hmeanA.comp measurable_fst)
    have hmeas_k : Measurable (fun x ↦ ν.map (fun z ↦ z + g x)) := by
      refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
      rw [show (fun x ↦ (ν.map (fun z ↦ z + g x)) s) =
        fun x ↦ ν (Prod.mk x ⁻¹' (fadd ⁻¹' s)) from
          funext fun x ↦ by rw [Measure.map_apply (by fun_prop) hs]; rfl]
      exact measurable_measure_prodMk_left (hs.preimage hfadd)
    ext s hs
    rw [Measure.bind_apply hs hmeas_k.aemeasurable, Measure.conv,
      Measure.map_apply measurable_add hs,
      Measure.prod_apply (hs.preimage measurable_add)]
    have hlint : ∫⁻ y, ν (Prod.mk y ⁻¹' ((fun p : _ × _ ↦ p.1 + p.2) ⁻¹' s))
          ∂((multivariateGaussian x₀ S₀).map g) =
        ∫⁻ x, ν (Prod.mk (g x) ⁻¹' ((fun p : _ × _ ↦ p.1 + p.2) ⁻¹' s))
          ∂(multivariateGaussian x₀ S₀) :=
      MeasureTheory.lintegral_map
        (measurable_measure_prodMk_left (hs.preimage measurable_add)) hmeanA
    rw [hlint]
    refine lintegral_congr fun x ↦ ?_
    rw [Measure.map_apply (by fun_prop) hs]
    congr 1; ext z; simp [add_comm]
  rw [hconv_prod, hmean_aff,
    multivariateGaussian_map_affine x₀ hS₀ (1 - M) (toEuclideanCLM (𝕜 := ℝ) M x₀),
    TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian _ _
      (posSemidef_mul_mul_transpose hS₀ (1 - M)) hpd.posSemidef,
    add_zero, show toEuclideanCLM (𝕜 := ℝ) (1 - M) x₀ + toEuclideanCLM (𝕜 := ℝ) M x₀ = x₀ by
      rw [← add_apply, ← map_add, sub_add_cancel, map_one, one_apply_eq_self],
    hS₀_decomp]

end UncorrelatedImpliesWeak

/-! ### 4. Asymptotic Marginal Self-Consistency and Non-Implication Counterexample -/

section AsymptoticAndCounterexample

variable {d : ℕ}

private lemma continuous_marginalCov (S₀ : Matrix (Fin d) (Fin d) ℝ) :
    Continuous fun M : Matrix (Fin d) (Fin d) ℝ ↦ (1 - M) * S₀ * (1 - M)ᵀ + M * S₀ * Mᵀ := by
  fun_prop

private lemma toEuclideanCLM_pow_eq (G : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) :
    toEuclideanCLM (𝕜 := ℝ) (G ^ m) = (toEuclideanCLM (𝕜 := ℝ) G) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, map_mul, ih]

/-- If $\|G\|_2 < 1$, then $G^m \to 0$ and the stationary marginal covariance
$(I_d - G^m) S_0 (I_d - G^m)^\top + G^m S_0 (G^m)^\top$ converges to $S_0$ as $m \to \infty$. -/
theorem tendsto_stationaryMarginalCov_of_norm_lt_one (G S₀ : Matrix (Fin d) (Fin d) ℝ)
    (hG : ‖toEuclideanCLM (𝕜 := ℝ) G‖ < 1) :
    Tendsto (fun m ↦ G ^ m) atTop (nhds 0) ∧
      Tendsto (fun m ↦ (1 - G ^ m) * S₀ * (1 - G ^ m)ᵀ + G ^ m * S₀ * (G ^ m)ᵀ)
        atTop (nhds S₀) := by
  have hpow0 : Tendsto (fun m ↦ G ^ m) atTop (nhds 0) := by
    have hentry : ∀ i j : Fin d, Tendsto (fun m ↦ (G ^ m) i j) atTop (nhds 0) := fun i j ↦ by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hle : ∀ m : ℕ, ‖(G ^ m) i j - 0‖ ≤ ‖toEuclideanCLM (𝕜 := ℝ) G‖ ^ m := fun m ↦ by
        rw [sub_zero, Real.norm_eq_abs]
        cases m with
        | zero =>
          by_cases hij : i = j <;> simp [hij]
        | succ k =>
          let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
          have hej_norm : ‖ej‖ = 1 := by simp [ej, EuclideanSpace.single, PiLp.norm_single]
          have hcomp : (toEuclideanCLM (𝕜 := ℝ) (G ^ (k + 1)) ej).ofLp i = (G ^ (k + 1)) i j := by
            rw [toEuclideanCLM_apply]
            change ((G ^ (k + 1)) *ᵥ (PiLp.single 2 j (1 : ℝ)).ofLp) i = (G ^ (k + 1)) i j
            simp
          have hcoord : |(G ^ (k + 1)) i j| ≤ ‖toEuclideanCLM (𝕜 := ℝ) (G ^ (k + 1)) ej‖ := by
            rw [← hcomp, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ i
          calc |(G ^ (k + 1)) i j| ≤ ‖toEuclideanCLM (𝕜 := ℝ) (G ^ (k + 1)) ej‖ := hcoord
            _ ≤ ‖toEuclideanCLM (𝕜 := ℝ) (G ^ (k + 1))‖ * ‖ej‖ :=
              ContinuousLinearMap.le_opNorm _ _
            _ = ‖(toEuclideanCLM (𝕜 := ℝ) G) ^ (k + 1)‖ := by
              rw [hej_norm, mul_one, toEuclideanCLM_pow_eq]
            _ ≤ ‖toEuclideanCLM (𝕜 := ℝ) G‖ ^ (k + 1) := norm_pow_le' _ (Nat.succ_pos k)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hle ?_
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hG
    have hpi : Tendsto (fun m i j ↦ (G ^ m) i j) atTop (nhds (0 : Fin d → Fin d → ℝ)) :=
      tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hentry i j
    exact (continuous_matrixOf.mpr continuous_id).tendsto 0 |>.comp hpi
  have hcov_tend : Tendsto (fun m ↦ (1 - G ^ m) * S₀ * (1 - G ^ m)ᵀ + G ^ m * S₀ * (G ^ m)ᵀ)
      atTop (nhds S₀) := by
    have ht := ((continuous_marginalCov S₀).tendsto 0).comp hpow0
    have hc0 : (1 - (0 : Matrix (Fin d) (Fin d) ℝ)) * S₀ * (1 - 0)ᵀ + 0 * S₀ * 0ᵀ = S₀ := by
      simp only [sub_zero, transpose_one, Matrix.one_mul, Matrix.mul_one, transpose_zero,
        Matrix.zero_mul, add_zero]
    rw [hc0] at ht
    exact ht
  exact ⟨hpow0, hcov_tend⟩

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` showing that strong calibration does not imply
weak calibration: for $A = I_2$, $\mu_0 = \mathcal{N}(e_0, I_2)$, and stationary Richardson with
$\omega = 2/3$ ($G = \tfrac{1}{3} I_2$, $\|G\|_2 < 1$), the method is strongly calibrated at every
step $m > 0$, yet fails weak calibration at $m = 1$ since its marginal covariance is
$\tfrac{5}{9} I_2 \ne I_2$. -/
theorem exists_stronglyCalibrated_not_weaklyCalibrated_richardson :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
      (S₀ : Matrix (Fin 2) (Fin 2) ℝ),
      IsUnit A ∧ S₀.PosDef ∧ IsUnit (richardsonG (2 / 3 : ℝ) A) ∧
      ‖toEuclideanCLM (𝕜 := ℝ) (richardsonG (2 / 3 : ℝ) A)‖ < 1 ∧
      IsStronglyCalibratedNonsingular (multivariateGaussian x₀ S₀) A
        (fun m b ↦ stationaryIterate (richardsonG (2 / 3 : ℝ) A) (richardsonF (2 / 3 : ℝ) b) x₀ m)
        (fun m _ ↦ stationaryCov (richardsonG (2 / 3 : ℝ) A) S₀ m) ∧
      marginalOutputDist (multivariateGaussian x₀ S₀) (toEuclideanCLM (𝕜 := ℝ) A)
        (fun b ↦ probabilisticIterate
          (fun _ ↦ stationaryAffineMap (richardsonG (2 / 3 : ℝ) A) (richardsonF (2 / 3 : ℝ) b))
          1 (multivariateGaussian x₀ S₀)) =
        multivariateGaussian x₀ ((5 / 9 : ℝ) • 1) ∧
      ¬ IsWeaklyCalibrated (multivariateGaussian x₀ S₀) (toEuclideanCLM (𝕜 := ℝ) A)
          (fun m b ↦ probabilisticIterate
            (fun _ ↦ stationaryAffineMap (richardsonG (2 / 3 : ℝ) A) (richardsonF (2 / 3 : ℝ) b))
            m (multivariateGaussian x₀ S₀)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let G : Matrix (Fin 2) (Fin 2) ℝ := richardsonG (2 / 3 : ℝ) A
  have hG_eq : G = (1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [show G = richardsonG (2 / 3 : ℝ) A from rfl, richardsonG_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num
  have hf_eq : (richardsonF (2 / 3 : ℝ) : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      fun b ↦ toEuclideanCLM (𝕜 := ℝ) ((1 - G) * A⁻¹) b := by
    funext b; rw [richardsonF_def, hG_eq]
    ext i; simp [A]; ring
  have hG_unit : IsUnit G := by
    rw [hG_eq]
    exact ⟨⟨(1 / 3 : ℝ) • 1, (3 : ℝ) • 1,
      by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num,
      by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num⟩, rfl⟩
  have hG_norm : ‖toEuclideanCLM (𝕜 := ℝ) G‖ < 1 := by
    have h1 := ContinuousLinearMap.opNorm_le_bound
      (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) zero_le_one fun v ↦ by simp
    rw [hG_eq, map_smul, map_one, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    exact (mul_le_of_le_one_right (by norm_num) h1).trans_lt (by norm_num)
  have hstrong := isStronglyCalibratedNonsingular_richardson (2 / 3 : ℝ) A x₀ Matrix.PosDef.one
    hG_unit
  have hmarg1 : marginalOutputDist (multivariateGaussian x₀ S₀) (toEuclideanCLM (𝕜 := ℝ) A)
      (fun b ↦ probabilisticIterate
        (fun _ ↦ stationaryAffineMap G (richardsonF (2 / 3 : ℝ) b)) 1
        (multivariateGaussian x₀ S₀)) =
      multivariateGaussian x₀ ((5 / 9 : ℝ) • 1) := by
    have hmat : (1 - G ^ 1) * S₀ * (1 - G ^ 1)ᵀ + G ^ 1 * S₀ * (G ^ 1)ᵀ = (5 / 9 : ℝ) • 1 := by
      rw [pow_one, hG_eq]
      have h1G : (1 - (1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = (2 / 3 : ℝ) • 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
      rw [h1G, show S₀ = (1 : Matrix (Fin 2) (Fin 2) ℝ) from rfl]
      ext i j; fin_cases i <;> fin_cases j <;> simp [smul_smul] <;> norm_num
    rw [show (fun b ↦ probabilisticIterate
        (fun _ ↦ stationaryAffineMap G (richardsonF (2 / 3 : ℝ) b)) 1
        (multivariateGaussian x₀ S₀)) = fun b ↦ probabilisticIterate
        (fun _ ↦ stationaryAffineMap G (toEuclideanCLM (𝕜 := ℝ) ((1 - G) * A⁻¹) b)) 1
        (multivariateGaussian x₀ S₀) from by simp only [hf_eq],
      marginalOutputDist_stationary x₀ Matrix.PosSemidef.one isUnit_one 1, hmat]
  have hnotweak : ¬ IsWeaklyCalibrated (multivariateGaussian x₀ S₀) (toEuclideanCLM (𝕜 := ℝ) A)
      (fun m b ↦ probabilisticIterate
        (fun _ ↦ stationaryAffineMap G (richardsonF (2 / 3 : ℝ) b)) m
        (multivariateGaussian x₀ S₀)) := by
    intro hweak
    rw [isWeaklyCalibrated_iff] at hweak
    have h1 := hweak 1 Nat.one_pos
    rw [hmarg1] at h1
    have hcov := congrArg TauCeti.covMatrix h1
    have hpsd59 : (((5 / 9 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).PosSemidef := by
      simpa only [smul_smul] using Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 5 / 9)
    rw [TauCeti.Probability.covMatrix_multivariateGaussian x₀ hpsd59,
      TauCeti.Probability.covMatrix_multivariateGaussian x₀ Matrix.PosSemidef.one] at hcov
    have h00 := congrFun (congrFun hcov 0) 0
    simp at h00
    norm_num at h00
  exact ⟨A, x₀, S₀, isUnit_one, Matrix.PosDef.one, hG_unit, hG_norm, hstrong, hmarg1, hnotweak⟩

/-- Non-degenerate `Fin 2` witness for `isWeaklyCalibrated_of_stronglyCalibrated_uncorrelated`
using the non-symmetric skew factor $M = \frac{1}{2}\begin{pmatrix} 1 & 1 \\ -1 & 1 \end{pmatrix}$
satisfying $M M^\top = \frac{1}{2} I_2$ and $(I_2 - M) M^\top + M (I_2 - M)^\top = 0$. -/
theorem example_uncorrelated_strongImpliesWeak_fin2 (x₀ : EuclideanSpace ℝ (Fin 2)) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let M : Matrix (Fin 2) (Fin 2) ℝ := realJordanBlock2 (1 / 2) (1 / 2)
    let covSeq : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (1 / 2 : ℝ) • 1
    let meanSeq : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ b ↦ x₀ + toEuclideanCLM (𝕜 := ℝ) (1 - M) (b - x₀)
    M ≠ 0 ∧ M ≠ 1 ∧ IsUnit M ∧
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef ∧
      IsLeftSqrtFactor M ((1 / 2 : ℝ) • 1) ∧
      (1 - M) * S₀ * Mᵀ + M * S₀ * (1 - M)ᵀ = 0 ∧
      IsStronglyCalibratedNonsingular (multivariateGaussian x₀ S₀) A meanSeq
        (fun m _ ↦ covSeq m) ∧
      IsWeaklyCalibrated (multivariateGaussian x₀ S₀) (toEuclideanCLM (𝕜 := ℝ) A)
        (fun m b ↦ multivariateGaussian (meanSeq m b) (covSeq m)) := by
  intro A S₀ M covSeq meanSeq
  have hM_ne0 : M ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [M, realJordanBlock2_apply] at h00
  have hM_ne1 : M ≠ 1 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [M, realJordanBlock2_apply] at h01
  have hM_unit : IsUnit M := isUnit_realJordanBlock2 (by norm_num)
  have hcov_pd : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    (Matrix.PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef).smul (by norm_num : (0 : ℝ) < 1 / 2)
  have hM_sqrt : IsLeftSqrtFactor M ((1 / 2 : ℝ) • 1) := by
    rw [isLeftSqrtFactor_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, realJordanBlock2_apply]
    norm_num
  have hcross : (1 - M) * S₀ * Mᵀ + M * S₀ * (1 - M)ᵀ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S₀, M, Matrix.mul_apply, Fin.sum_univ_two, realJordanBlock2_apply] <;> norm_num
  have hstrong : IsStronglyCalibratedNonsingular (multivariateGaussian x₀ S₀) A meanSeq
      (fun m _ ↦ covSeq m) := by
    rw [isStronglyCalibratedNonsingular_iff]; intro m _
    refine ⟨fun _ ↦ hcov_pd, ?_⟩
    have hZ_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        x - meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x)) =
        fun x ↦ toEuclideanCLM (𝕜 := ℝ) M (x - x₀) := by
      funext x
      simp only [meanSeq, A, map_one, one_apply_eq_self, map_sub, sub_apply]
      abel
    have hZ_meas : AEMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        x - meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x)) (multivariateGaussian x₀ S₀) := by
      rw [hZ_eq]; exact (by fun_prop : Measurable _).aemeasurable
    rw [← map_inv_sqrtFactor_eq_stdGaussian_iff (multivariateGaussian x₀ S₀) hZ_meas hcov_pd
      hM_sqrt]
    have hdetM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM_unit
    have hmap_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ toEuclideanCLM (𝕜 := ℝ) M⁻¹
        (x - meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x))) =
        fun x ↦ toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₀)⁻¹ (x - x₀) := by
      funext x
      rw [congrFun hZ_eq x, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
        ← map_mul, Matrix.nonsing_inv_mul M hdetM, map_one, one_apply_eq_self]
      simp [S₀, CFC.sqrt_one]
    rw [hmap_eq]
    exact multivariateGaussian_map_inv_cfc_sqrt_sub x₀ Matrix.PosDef.one
  have huncorr : ∀ m > 0, ∃ M' : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ x, meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x) =
        x₀ + toEuclideanCLM (𝕜 := ℝ) (1 - M') (x - x₀)) ∧
      (1 - M') * S₀ * M'ᵀ + M' * S₀ * (1 - M')ᵀ = 0 :=
    fun _ _ ↦ ⟨M, fun x ↦ by simp [meanSeq, A], hcross⟩
  have hweak : IsWeaklyCalibrated (multivariateGaussian x₀ S₀) (toEuclideanCLM (𝕜 := ℝ) A)
      (fun m b ↦ multivariateGaussian (meanSeq m b) (covSeq m)) :=
    isWeaklyCalibrated_of_stronglyCalibrated_uncorrelated x₀ Matrix.PosSemidef.one A meanSeq
      covSeq hstrong huncorr
  exact ⟨hM_ne0, hM_ne1, hM_unit, hcov_pd, hM_sqrt, hcross, hstrong, hweak⟩

/-- Non-degenerate rank-1 `Fin 2` witness with `G = Matrix.diagonal ![1, 0]` that is both
singularly strongly calibrated (`r = 1`) and weakly calibrated. -/
theorem example_singular_weaklyCalibrated_fin2 (x₀ : EuclideanSpace ℝ (Fin 2)) :
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    0 < G.rank ∧ G.rank < 2 ∧ G.rank = 1 ∧ G.IsDiagonalizable ∧
      IsStronglyCalibratedSingular (r := 1) (multivariateGaussian x₀ S₀) A
        (fun m b ↦ stationaryIterate G (toEuclideanCLM (𝕜 := ℝ) ((1 - G) * A⁻¹) b) x₀ m)
        (stationaryCov G S₀) ∧
      IsWeaklyCalibrated (multivariateGaussian x₀ S₀) (toEuclideanCLM (𝕜 := ℝ) A)
        (fun m b ↦ probabilisticIterate
          (fun _ ↦ stationaryAffineMap G (toEuclideanCLM (𝕜 := ℝ) ((1 - G) * A⁻¹) b)) m
          (multivariateGaussian x₀ S₀)) := by
  intro G S₀ A
  have hrank : G.rank = 1 := by
    rw [show G = Matrix.diagonal ![1, 0] from rfl, Matrix.rank_diagonal]
    have hcard : ({i : Fin 2 // (![1, 0] : Fin 2 → ℝ) i ≠ 0} : Type) ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨0, by norm_num⟩
        left_inv := fun ⟨i, hi⟩ ↦ by
          fin_cases i
          · rfl
          · exact absurd rfl hi
        right_inv := fun () ↦ rfl }
    rw [Fintype.card_congr hcard, Fintype.card_unit]
  have hdiag : G.IsDiagonalizable := Matrix.isDiagonalizable_diagonal ![1, 0]
  have hstrong : IsStronglyCalibratedSingular (r := 1) (multivariateGaussian x₀ S₀) A
      (fun m b ↦ stationaryIterate G (toEuclideanCLM (𝕜 := ℝ) ((1 - G) * A⁻¹) b) x₀ m)
      (stationaryCov G S₀) := by
    have hcal := isStronglyCalibratedSingular_of_isDiagonalizable x₀ Matrix.PosDef.one A
      (toEuclideanCLM (𝕜 := ℝ) ((1 - G) * A⁻¹))
      (Filter.Eventually.of_forall fun _ ↦ isFixedPointConsistent_of_inv isUnit_one rfl rfl)
      hdiag (by omega) (by omega)
    rwa [hrank] at hcal
  have hG_idem : G * G = G := by
    rw [show G = Matrix.diagonal ![1, 0] from rfl, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i <;> norm_num
  have hG_pow : ∀ m > 0, G ^ m = G := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih (Nat.succ_pos k), hG_idem]
  have hweak : IsWeaklyCalibrated (multivariateGaussian x₀ S₀) (toEuclideanCLM (𝕜 := ℝ) A)
      (fun m b ↦ probabilisticIterate
        (fun _ ↦ stationaryAffineMap G (toEuclideanCLM (𝕜 := ℝ) ((1 - G) * A⁻¹) b)) m
        (multivariateGaussian x₀ S₀)) := by
    rw [isWeaklyCalibrated_stationary_iff x₀ Matrix.PosSemidef.one isUnit_one]
    intro m hm
    rw [hG_pow m hm]
    have hGt : Gᵀ = G := Matrix.diagonal_transpose _
    rw [hGt, Matrix.mul_one, Matrix.one_mul, hG_idem, two_smul]
  exact ⟨by omega, by omega, hrank, hdiag, hstrong, hweak⟩

end AsymptoticAndCounterexample

end Papers.arxiv_2012_12615
