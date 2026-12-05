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

public import PaperLib.Analysis.PositiveDefinite.Universal
public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
public import Papers.arxiv_2012_12615.MMDTesting
public import Papers.arxiv_2012_12615.StationaryLinear
public import Papers.arxiv_2012_12615.StrongCalibration

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Kernel Interpolation, Initial Distributions, Richardson Variants, and Function-Space Covariance

Formalizes Section 5 (`main_text.tex:683–943`) of Cockayne, Ipsen, Oates, and Reid
(arXiv:2012.12615v1) under standard Lean axioms:

* **Section 5.1 (`main_text.tex:688–721`)**: parametric kernel interpolants `kernelInterpolant`,
  Gram matrices `kernelGramMatrix`, equivalence with `kernelGramMatrix c z *ᵥ x = y`, unique
  solvability `existsUnique_kernelInterpolant_of_posDef` with explicit inverse solution
  `(kernelGramMatrix c z)⁻¹ *ᵥ y`, and the squared exponential kernel `sqExpKernel` via
  `RadialBasis.gaussianKernel` with strict positive definiteness
  `posDef_kernelGramMatrix_sqExpKernel` and `existsUnique_kernelInterpolant_sqExpKernel`.
* **Section 5.2 (, `main_text.tex:722–742`)**: Gaussian initial distributions
  `defaultInitDist` ($\mathcal{N}(0, I_d)$), `naturalInitDist` ($\mathcal{N}(0, A^{-1})$ with
  `posDef_inv_of_posDef`), and `optInitDist` ($\mathcal{N}(0, \nu^2_{\mathrm{opt}} S_0)$ via
  `optScaleSq`, `optScaleSq_nonneg`, and `posSemidef_optScaleSq_smul`).
* **Section 5.3 (`main_text.tex:775–828`)**: minimax-optimal step size `optimalRichardsonStep`
  with full matrix operator-norm and spectral-radius optimality (`Splitting.lean`), adaptive
  minimum-residual step size `adaptiveRichardsonStep` (`norm_sq_sub_smul_eq_add_sq`,
  `norm_sq_sub_adaptiveRichardsonStep_le`, `norm_sq_sub_adaptiveRichardsonStep_lt`), Young's
  second-degree step `secondOrderRichardsonStep` (`secondOrderSigma`,
  `add_richardsonExtremeEigenvalues_eq_zero`, `secondOrderRichardsonStep_eq_secondDegreeStep`,
  `secondOrderRichardsonStep_fixed`) vs. literal display `secondOrderSigmaPaper`
  (`secondOrderRichardsonStepPaper_eval_diag`,
  `exists_counterexample_secondOrderSigmaPaper_not_fixed`), and second-order initial laws
  `iidSecondOrderInit`, `corrSecondOrderInit`, and `richSecondOrderInit`.
* **Section 5.5 (, `main_text.tex:911–926`)**: function-space covariance
  `functionSpaceCov` ($A S_m A^\top$), pushforward `multivariateGaussian_map_functionSpace`, and
  exact simplification `functionSpaceCov_natural_richardson` ($A G^{2m}$) for $S_0 = A^{-1}$.
-/

public section

open MeasureTheory ProbabilityTheory Matrix WithLp Filter
open scoped RealInnerProductSpace Topology BigOperators ENNReal NNReal

namespace Papers.arxiv_2012_12615

/-! ### Kernel Interpolation and Squared Exponential Kernel -/

section KernelInterpolation

variable {α : Type*} {d : ℕ}

/-- Parametric kernel interpolant $g(u) = \sum_{i=1}^d x_i c(u, z_i)$ associated with a kernel
$c$, interpolation nodes $z$, and weight vector $x$. -/
def kernelInterpolant (c : α → α → ℝ) (z : Fin d → α) (x : Fin d → ℝ) (u : α) : ℝ :=
  ∑ i : Fin d, x i * c u (z i)

/-- Unapplied definitional unfolding of `kernelInterpolant`. -/
theorem kernelInterpolant_def (c : α → α → ℝ) (z : Fin d → α) (x : Fin d → ℝ) :
    kernelInterpolant c z x = fun u ↦ ∑ i : Fin d, x i * c u (z i) := by rfl

@[simp] theorem kernelInterpolant_apply (c : α → α → ℝ) (z : Fin d → α) (x : Fin d → ℝ) (u : α) :
    kernelInterpolant c z x u = ∑ i : Fin d, x i * c u (z i) := by rfl

/-- Kernel Gram matrix $A_{i,j} = c(z_i, z_j)$ evaluated at nodes $z$. -/
def kernelGramMatrix (c : α → α → ℝ) (z : Fin d → α) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ c (z i) (z j)

/-- Definitional unfolding of `kernelGramMatrix`. -/
theorem kernelGramMatrix_def (c : α → α → ℝ) (z : Fin d → α) :
    kernelGramMatrix c z = Matrix.of fun i j ↦ c (z i) (z j) := by rfl

@[simp] theorem kernelGramMatrix_apply (c : α → α → ℝ) (z : Fin d → α) (i j : Fin d) :
    kernelGramMatrix c z i j = c (z i) (z j) := by rfl

/-- Symmetry of `kernelGramMatrix c z` when $c$ is symmetric on the nodes $z$. -/
theorem isSymm_kernelGramMatrix {c : α → α → ℝ} {z : Fin d → α}
    (hc : ∀ i j : Fin d, c (z i) (z j) = c (z j) (z i)) : (kernelGramMatrix c z).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp [hc j i]

/-- For a kernel symmetric on the nodes $z$, evaluating `kernelInterpolant c z x` at $z_j$ yields
the $j$-th coordinate of `kernelGramMatrix c z *ᵥ x`. -/
theorem kernelInterpolant_node_eq_mulVec (c : α → α → ℝ) (z : Fin d → α)
    (hc : ∀ i j : Fin d, c (z i) (z j) = c (z j) (z i)) (x : Fin d → ℝ) (j : Fin d) :
    kernelInterpolant c z x (z j) = (kernelGramMatrix c z *ᵥ x) j := by
  rw [kernelInterpolant_apply, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [kernelGramMatrix_apply, hc j i, mul_comm]

/-- For a kernel symmetric on $z$, matching observations $y$ at all nodes $z_j$ is equivalent to
the linear system `kernelGramMatrix c z *ᵥ x = y`. -/
theorem kernelInterpolant_eq_iff_mulVec_eq (c : α → α → ℝ) (z : Fin d → α)
    (hc : ∀ i j : Fin d, c (z i) (z j) = c (z j) (z i)) (x y : Fin d → ℝ) :
    (∀ j : Fin d, kernelInterpolant c z x (z j) = y j) ↔ kernelGramMatrix c z *ᵥ x = y := by
  simp_rw [kernelInterpolant_node_eq_mulVec c z hc x, ← funext_iff]

/-- When $c$ is symmetric on $z$ and `kernelGramMatrix c z` is positive definite, the interpolation
equations hold if and only if $x = (\mathrm{kernelGramMatrix}\ c\ z)^{-1} y$. -/
theorem kernelInterpolant_eq_iff_eq_inv_mulVec {c : α → α → ℝ} {z : Fin d → α}
    (hc : ∀ i j : Fin d, c (z i) (z j) = c (z j) (z i))
    (hA : (kernelGramMatrix c z).PosDef) (x y : Fin d → ℝ) :
    (∀ j : Fin d, kernelInterpolant c z x (z j) = y j) ↔ x = (kernelGramMatrix c z)⁻¹ *ᵥ y := by
  have hAdet := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  rw [kernelInterpolant_eq_iff_mulVec_eq c z hc x y]
  exact ⟨fun hxy ↦ by rw [← hxy, mulVec_mulVec, nonsing_inv_mul _ hAdet, one_mulVec],
    fun hx ↦ by rw [hx, mulVec_mulVec, mul_nonsing_inv _ hAdet, one_mulVec]⟩

/-- Explicit interpolation property of the inverse-Gram weight vector
$x = (\mathrm{kernelGramMatrix}\ c\ z)^{-1} y$ when `kernelGramMatrix c z` is positive definite. -/
theorem kernelInterpolant_inv_mulVec {c : α → α → ℝ} {z : Fin d → α}
    (hc : ∀ i j : Fin d, c (z i) (z j) = c (z j) (z i))
    (hA : (kernelGramMatrix c z).PosDef) (y : Fin d → ℝ) (j : Fin d) :
    kernelInterpolant c z ((kernelGramMatrix c z)⁻¹ *ᵥ y) (z j) = y j :=
  (kernelInterpolant_eq_iff_eq_inv_mulVec hc hA _ y).mpr rfl j

/-- Unique solvability of the kernel interpolation equations whenever $c$ is symmetric on $z$ and
`kernelGramMatrix c z` is positive definite. -/
theorem existsUnique_kernelInterpolant_of_posDef {c : α → α → ℝ} {z : Fin d → α}
    (hc : ∀ i j : Fin d, c (z i) (z j) = c (z j) (z i))
    (hA : (kernelGramMatrix c z).PosDef) (y : Fin d → ℝ) :
    ∃! x : Fin d → ℝ, ∀ j : Fin d, kernelInterpolant c z x (z j) = y j := by
  simp_rw [kernelInterpolant_eq_iff_eq_inv_mulVec hc hA]; exact existsUnique_eq

end KernelInterpolation

section SquaredExponentialKernel

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Squared exponential kernel $c(x, y) = \exp(-\|x - y\|^2 / (2 \ell^2))$ expressed via canonical
`RadialBasis.gaussianKernel (1 / (2 * ℓ ^ 2))`. -/
noncomputable def sqExpKernel (ℓ : ℝ) (x y : E) : ℝ :=
  RadialBasis.gaussianKernel (1 / (2 * ℓ ^ 2)) x y

/-- Equivalence of `sqExpKernel` with `RadialBasis.gaussianKernel`. -/
theorem sqExpKernel_eq_gaussianKernel (ℓ : ℝ) (x y : E) :
    sqExpKernel ℓ x y = RadialBasis.gaussianKernel (1 / (2 * ℓ ^ 2)) x y := by rfl

/-- Definitional formula for `sqExpKernel`. -/
theorem sqExpKernel_def (ℓ : ℝ) (x y : E) :
    sqExpKernel ℓ x y = Real.exp (- ‖x - y‖ ^ 2 / (2 * ℓ ^ 2)) := by
  rw [sqExpKernel_eq_gaussianKernel, RadialBasis.gaussianKernel_def]
  congr 1; ring

/-- Symmetry of the squared exponential kernel. -/
theorem sqExpKernel_symm (ℓ : ℝ) (x y : E) : sqExpKernel ℓ x y = sqExpKernel ℓ y x :=
  RadialBasis.gaussianKernel_symm (1 / (2 * ℓ ^ 2)) x y

/-- Unit diagonal normalization $c(x, x) = 1$ of the squared exponential kernel. -/
@[simp] theorem sqExpKernel_self (ℓ : ℝ) (x : E) : sqExpKernel ℓ x x = 1 :=
  RadialBasis.gaussianKernel_self (1 / (2 * ℓ ^ 2)) x

/-- Strict positivity of the squared exponential kernel. -/
theorem sqExpKernel_pos (ℓ : ℝ) (x y : E) : 0 < sqExpKernel ℓ x y := by
  rw [sqExpKernel_def]; exact Real.exp_pos _

/-- Global upper bound $c(x, y) \le 1$ of the squared exponential kernel. -/
theorem sqExpKernel_le_one (ℓ : ℝ) (x y : E) : sqExpKernel ℓ x y ≤ 1 := by
  rw [sqExpKernel_def, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

/-- Positive definiteness of the squared exponential Gram matrix `kernelGramMatrix (sqExpKernel ℓ)`
at injective nodes `z : Fin d → V` for `0 < ℓ` in a finite-dimensional real inner product space
(in particular `V = ℝ` for Section 5.1). -/
theorem posDef_kernelGramMatrix_sqExpKernel {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {z : Fin d → V} (hz : Function.Injective z) :
    (kernelGramMatrix (sqExpKernel ℓ) z).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨isSymm_kernelGramMatrix fun i j ↦ sqExpKernel_symm ℓ (z i) (z j), fun x hx ↦ ?_⟩
  cases d with
  | zero => exact False.elim (hx (Subsingleton.elim x 0))
  | succ N =>
    have hcpd : Matrix.IsStrictlyCPD (⊥ : Submodule ℝ (V → ℝ))
        (RadialBasis.gaussianKernel (1 / (2 * ℓ ^ 2)) (E := V)) :=
      RadialBasis.isStrictlyCPD_bot_gaussianKernel (by positivity)
    have hquad := (Matrix.isStrictlyCPD_iff.mp hcpd).2 N z hz x hx fun _ hp ↦ by
      rw [(Submodule.mem_bot ℝ).mp hp]; simp
    have hsum : star x ⬝ᵥ kernelGramMatrix (sqExpKernel ℓ) z *ᵥ x =
        ∑ j, ∑ k, x j * x k * RadialBasis.gaussianKernel (1 / (2 * ℓ ^ 2)) (z j) (z k) := by
      simp only [star_trivial, dotProduct, mulVec, kernelGramMatrix_apply,
        sqExpKernel_eq_gaussianKernel, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rwa [hsum]

/-- Unique solvability of kernel interpolation for the squared exponential kernel `sqExpKernel ℓ`
with `0 < ℓ` at distinct (injective) nodes `z : Fin d → V`. -/
theorem existsUnique_kernelInterpolant_sqExpKernel {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {z : Fin d → V} (hz : Function.Injective z) (y : Fin d → ℝ) :
    ∃! x : Fin d → ℝ, ∀ j : Fin d, kernelInterpolant (sqExpKernel ℓ) z x (z j) = y j :=
  existsUnique_kernelInterpolant_of_posDef (fun i j ↦ sqExpKernel_symm ℓ (z i) (z j))
    (posDef_kernelGramMatrix_sqExpKernel hℓ hz) y

end SquaredExponentialKernel

section SquaredExponentialUniversalAndMMD

/-- Positive semidefiniteness of `sqExpKernel ℓ` on any real inner-product space `E` for all
`ℓ : ℝ`. -/
theorem posSemidef_sqExpKernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ℓ : ℝ) : Matrix.PosSemidef (fun x y : E ↦ sqExpKernel ℓ x y) := by
  have heq : (fun x y : E ↦ sqExpKernel ℓ x y) =
      fun x y : E ↦ Real.exp (-(1 / (2 * ℓ ^ 2)) * ‖x - y‖ ^ 2) := by
    ext x y
    rw [sqExpKernel_def]
    congr 1
    ring
  rw [heq]
  exact TauCeti.posSemidef_exp_neg_mul_sq_dist (by positivity)

/-- On any compact subset `K : Set E` (`hK : IsCompact K`) of a real inner-product space `E`, the
squared exponential kernel `sqExpKernel ℓ` with `0 < ℓ` is universal on `K`. -/
theorem isUniversalKernel_sqExpKernel_subtype {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hK : IsCompact K) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    TauCeti.IsUniversalKernel (fun x y : K ↦ sqExpKernel ℓ (x : E) (y : E)) := by
  have heq : (fun x y : K ↦ sqExpKernel ℓ (x : E) (y : E)) =
      fun x y : K ↦ Real.exp (-(1 / (2 * ℓ ^ 2)) * ‖(x : E) - (y : E)‖ ^ 2) := by
    ext x y
    rw [sqExpKernel_def]
    congr 1
    ring
  rw [heq]
  exact TauCeti.isUniversalKernel_exp_neg_mul_sq_dist_of_isCompact hK (by positivity)

/-- On a compact subset `K : Set E` (`hK : IsCompact K`) of a real inner-product Borel space `E`,
the unit-ball Kolmogorov RKHS MMD of `sqExpKernel ℓ` (`0 < ℓ`) separates finite Borel measures
`μ, ν` on `K`. -/
theorem mmd_sqExpKernel_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {K : Set E} (hK : IsCompact K) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (μ ν : Measure K) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    let hk : Matrix.PosSemidef (fun x y : K ↦ sqExpKernel ℓ (x : E) (y : E)) :=
      (posSemidef_sqExpKernel (E := E) ℓ).submatrix Subtype.val
    mmd (let : RKHS ℝ hk.KolmogorovSpace K ℝ := hk.rkhs
      (fun f : hk.KolmogorovSpace ↦ (f : K → ℝ)) '' Metric.closedBall 0 1) μ ν = 0 ↔
      μ = ν := by
  intro hk
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hkc : Continuous (Function.uncurry (fun x y : K ↦ sqExpKernel ℓ (x : E) (y : E))) := by
    have heq : Function.uncurry (fun x y : K ↦ sqExpKernel ℓ (x : E) (y : E)) =
        fun p : K × K ↦ Real.exp (-‖(p.1 : E) - (p.2 : E)‖ ^ 2 / (2 * ℓ ^ 2)) := by
      ext ⟨x, y⟩
      exact sqExpKernel_def ℓ (x : E) (y : E)
    rw [heq]
    exact Real.continuous_exp.comp
      (((((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)).norm.pow 2).neg).div_const _)
  exact mmd_kolmogorovUnitBall_eq_zero_iff_eq_measure hk hkc
    (isUniversalKernel_sqExpKernel_subtype hK hℓ) μ ν

end SquaredExponentialUniversalAndMMD

/-! ### Candidate Gaussian Initial Distributions -/

section InitialDistributions

/-- Default uninformative Gaussian initial distribution $\mathcal{N}(0, I_d)$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def defaultInitDist (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateGaussian 0 1

theorem defaultInitDist_def (d : ℕ) : defaultInitDist d = multivariateGaussian 0 1 := by rfl

@[simp] theorem defaultInitDist_eq_stdGaussian (d : ℕ) :
    defaultInitDist d = stdGaussian (EuclideanSpace ℝ (Fin d)) := by simp [defaultInitDist_def]

instance instIsProbabilityMeasureDefaultInitDist (d : ℕ) :
    IsProbabilityMeasure (defaultInitDist d) := by rw [defaultInitDist_def]; infer_instance

/-- Natural system-informed Gaussian initial distribution $\mathcal{N}(0, A^{-1})$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def naturalInitDist {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian 0 A⁻¹

theorem naturalInitDist_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    naturalInitDist A = multivariateGaussian 0 A⁻¹ := by rfl

instance instIsProbabilityMeasureNaturalInitDist {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    IsProbabilityMeasure (naturalInitDist A) := by rw [naturalInitDist_def]; infer_instance

/-- Positive definiteness of $A^{-1}$ whenever $A$ is positive definite. -/
theorem posDef_inv_of_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) : A⁻¹.PosDef :=
  Matrix.posDef_inv_iff.mpr hA

/-- Maximum-likelihood scale estimator
$\nu^2_{\mathrm{opt}} = \frac{1}{N d} \sum_{i=1}^N x_i^\top S_0^{-1} x_i$ computed from $N$ ansatz
solution vectors and base covariance matrix $S_0$. -/
noncomputable def optScaleSq {d N : ℕ} (S₀ : Matrix (Fin d) (Fin d) ℝ)
    (ansatz : Fin N → Fin d → ℝ) : ℝ :=
  (1 / ((N : ℝ) * (d : ℝ))) * ∑ i : Fin N, dotProduct (ansatz i) (S₀⁻¹ *ᵥ ansatz i)

theorem optScaleSq_def {d N : ℕ} (S₀ : Matrix (Fin d) (Fin d) ℝ) (ansatz : Fin N → Fin d → ℝ) :
    optScaleSq S₀ ansatz =
      (1 / ((N : ℝ) * (d : ℝ))) * ∑ i : Fin N, dotProduct (ansatz i) (S₀⁻¹ *ᵥ ansatz i) := by rfl

/-- Representation of `optScaleSq` in terms of canonical `Matrix.weightedNorm S₀⁻¹` when
$S_0^{-1}$ is positive semidefinite. -/
theorem optScaleSq_eq_sum_weightedNorm_sq {d N : ℕ} {S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀⁻¹.PosSemidef) (ansatz : Fin N → Fin d → ℝ) :
    optScaleSq S₀ ansatz = (1 / ((N : ℝ) * (d : ℝ))) *
      ∑ i : Fin N, Matrix.weightedNorm S₀⁻¹ (WithLp.toLp 2 (ansatz i)) ^ 2 := by
  rw [optScaleSq_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.weightedNorm_sq_of_posSemidef hS₀, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial]
  change _ = (S₀⁻¹ *ᵥ ansatz i) ⬝ᵥ ansatz i
  exact dotProduct_comm (ansatz i) (S₀⁻¹ *ᵥ ansatz i)

/-- Non-negativity of `optScaleSq S₀ ansatz` when $S_0^{-1}$ is positive semidefinite. -/
theorem optScaleSq_nonneg {d N : ℕ} {S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀⁻¹.PosSemidef) (ansatz : Fin N → Fin d → ℝ) : 0 ≤ optScaleSq S₀ ansatz := by
  rw [optScaleSq_def]; refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  simpa only [star_trivial] using hS₀.dotProduct_mulVec_nonneg (ansatz i)

/-- Scale-adapted Gaussian initial distribution $\mathcal{N}(0, \nu^2_{\mathrm{opt}} S_0)$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def optInitDist {d N : ℕ} (S₀ : Matrix (Fin d) (Fin d) ℝ)
    (ansatz : Fin N → Fin d → ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateGaussian 0 (optScaleSq S₀ ansatz • S₀)

theorem optInitDist_def {d N : ℕ} (S₀ : Matrix (Fin d) (Fin d) ℝ) (ansatz : Fin N → Fin d → ℝ) :
    optInitDist S₀ ansatz = multivariateGaussian 0 (optScaleSq S₀ ansatz • S₀) := by rfl

instance instIsProbabilityMeasureOptInitDist {d N : ℕ} (S₀ : Matrix (Fin d) (Fin d) ℝ)
    (ansatz : Fin N → Fin d → ℝ) : IsProbabilityMeasure (optInitDist S₀ ansatz) := by
  rw [optInitDist_def]; infer_instance

/-- Positive semidefiniteness of `optScaleSq S₀ ansatz • S₀` whenever $S_0$ is positive definite. -/
theorem posSemidef_optScaleSq_smul {d N : ℕ} {S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) (ansatz : Fin N → Fin d → ℝ) : (optScaleSq S₀ ansatz • S₀).PosSemidef :=
  hS₀.posSemidef.smul (optScaleSq_nonneg (posDef_inv_of_posDef hS₀).posSemidef ansatz)

/-- Gaussian profile log-likelihood (up to additive constants)
$\ell(v) = -\frac{N d}{2} \log v - \frac{1}{2 v} S$ as a function of the scale parameter
$v = \nu^2 > 0$. -/
noncomputable def scaleLogLik (N d : ℕ) (S v : ℝ) : ℝ :=
  -(((N : ℝ) * (d : ℝ)) / 2) * Real.log v - (1 / (2 * v)) * S

/-- Definitional unfolding of `scaleLogLik`. -/
theorem scaleLogLik_def (N d : ℕ) (S v : ℝ) :
    scaleLogLik N d S v = -(((N : ℝ) * (d : ℝ)) / 2) * Real.log v - (1 / (2 * v)) * S := by rfl

/-- Unique global maximization of `scaleLogLik N d S` over `v > 0` at `optScaleSq S₀ ansatz` when
`0 < N`, `0 < d`, `S₀.PosDef`, and at least one ansatz vector `ansatz i` is nonzero. -/
theorem optScaleSq_mle {d N : ℕ} (hN : 0 < N) (hd : 0 < d) {S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) {ansatz : Fin N → Fin d → ℝ} (hans : ∃ i : Fin N, ansatz i ≠ 0) :
    let S := ∑ i : Fin N, dotProduct (ansatz i) (S₀⁻¹ *ᵥ ansatz i)
    0 < optScaleSq S₀ ansatz ∧
      ∀ v > 0, scaleLogLik N d S v ≤ scaleLogLik N d S (optScaleSq S₀ ansatz) ∧
        (scaleLogLik N d S v = scaleLogLik N d S (optScaleSq S₀ ansatz) ↔
          v = optScaleSq S₀ ansatz) := by
  intro S
  have hS₀_inv : S₀⁻¹.PosDef := posDef_inv_of_posDef hS₀
  obtain ⟨i₀, hi₀⟩ := hans
  have hterm_nonneg : ∀ i : Fin N, 0 ≤ dotProduct (ansatz i) (S₀⁻¹ *ᵥ ansatz i) := fun i ↦ by
    simpa only [star_trivial] using hS₀_inv.posSemidef.dotProduct_mulVec_nonneg (ansatz i)
  have hi₀_pos : 0 < dotProduct (ansatz i₀) (S₀⁻¹ *ᵥ ansatz i₀) := by
    simpa only [star_trivial] using hS₀_inv.dotProduct_mulVec_pos hi₀
  have hS_pos : 0 < S :=
    lt_of_lt_of_le hi₀_pos (Finset.single_le_sum (fun i _ ↦ hterm_nonneg i) (Finset.mem_univ i₀))
  have hNd_pos : (0 : ℝ) < (N : ℝ) * (d : ℝ) := by positivity
  have hv₀_pos : 0 < optScaleSq S₀ ansatz := by
    rw [optScaleSq_def]
    exact mul_pos (one_div_pos.mpr hNd_pos) hS_pos
  have hS_eq : S = (N : ℝ) * (d : ℝ) * optScaleSq S₀ ansatz := by
    rw [optScaleSq_def]
    field_simp [hNd_pos.ne']
    rfl
  refine ⟨hv₀_pos, fun v hv ↦ ?_⟩
  set v₀ := optScaleSq S₀ ansatz
  have hdiff : scaleLogLik N d S v₀ - scaleLogLik N d S v =
      (((N : ℝ) * (d : ℝ)) / 2) * ((v₀ / v - 1) - Real.log (v₀ / v)) := by
    rw [scaleLogLik_def, scaleLogLik_def, hS_eq, Real.log_div hv₀_pos.ne' hv.ne']
    field_simp [hv₀_pos.ne', hv.ne']
    ring
  have hlog_le : Real.log (v₀ / v) ≤ v₀ / v - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hv₀_pos hv)
  have hle : scaleLogLik N d S v ≤ scaleLogLik N d S v₀ := by
    rw [← sub_nonneg, hdiff]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hlog_le)
  refine ⟨hle, ⟨fun heq ↦ ?_, fun hvv₀ ↦ by rw [hvv₀]⟩⟩
  by_contra hne
  have hratio_ne : v₀ / v ≠ 1 := fun hr ↦ hne ((div_eq_one_iff_eq hv.ne').mp hr).symm
  have hlog_lt : Real.log (v₀ / v) < v₀ / v - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hv₀_pos hv) hratio_ne
  have hlt : scaleLogLik N d S v < scaleLogLik N d S v₀ := by
    rw [← sub_pos, hdiff]
    exact mul_pos (by positivity) (sub_pos.mpr hlog_lt)
  exact hlt.ne heq

end InitialDistributions

/-! ### Stationary, Adaptive, and Second-Degree Richardson Variants -/

section RichardsonVariants

/-- Optimal stationary Richardson step size $\omega = 2 / (\lambda_{\min} + \lambda_{\max})$ for
extreme positive eigenvalues $\lambda_{\min} \le \lambda_{\max}$. -/
noncomputable def optimalRichardsonStep (lamMin lamMax : ℝ) : ℝ := 2 / (lamMin + lamMax)

theorem optimalRichardsonStep_def (lamMin lamMax : ℝ) :
    optimalRichardsonStep lamMin lamMax = 2 / (lamMin + lamMax) := by rfl

/-- Exact minimax spectral radius
$(\lambda_{\max} - \lambda_{\min}) / (\lambda_{\min} + \lambda_{\max})$ achieved by
`optimalRichardsonStep lamMin lamMax` when $0 < \lambda_{\min} \le \lambda_{\max}$. -/
theorem max_abs_one_sub_optimalRichardsonStep_eq {lamMin lamMax : ℝ}
    (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax) :
    max |1 - optimalRichardsonStep lamMin lamMax * lamMin|
        |1 - optimalRichardsonStep lamMin lamMax * lamMax| =
      (lamMax - lamMin) / (lamMin + lamMax) := by
  have hsum : 0 < lamMin + lamMax := by linarith
  have h1 : 1 - optimalRichardsonStep lamMin lamMax * lamMin =
      (lamMax - lamMin) / (lamMin + lamMax) := by
    rw [optimalRichardsonStep_def]; field_simp [hsum.ne']; ring
  have h2 : 1 - optimalRichardsonStep lamMin lamMax * lamMax =
      -((lamMax - lamMin) / (lamMin + lamMax)) := by
    rw [optimalRichardsonStep_def]; field_simp [hsum.ne']; ring
  rw [h1, h2, abs_neg, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hle) hsum.le), max_self]

/-- At `optimalRichardsonStep lamMin lamMax`, the extreme-eigenvalue contraction factor is strictly
less than $1$ whenever $0 < \lambda_{\min} \le \lambda_{\max}$. -/
theorem max_abs_one_sub_optimalRichardsonStep_lt_one {lamMin lamMax : ℝ}
    (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax) :
    max |1 - optimalRichardsonStep lamMin lamMax * lamMin|
        |1 - optimalRichardsonStep lamMin lamMax * lamMax| < 1 := by
  rw [max_abs_one_sub_optimalRichardsonStep_eq hmin hle,
    div_lt_one (by linarith : 0 < lamMin + lamMax)]
  linarith

/-- Strict minimax optimality of `optimalRichardsonStep lamMin lamMax`: any $\omega \ne \omega^*$
yields a strictly larger extreme-eigenvalue modulus. -/
theorem max_abs_one_sub_optimalRichardsonStep_lt {lamMin lamMax : ℝ}
    (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax) {ω : ℝ}
    (hω : ω ≠ optimalRichardsonStep lamMin lamMax) :
    max |1 - optimalRichardsonStep lamMin lamMax * lamMin|
        |1 - optimalRichardsonStep lamMin lamMax * lamMax| <
      max |1 - ω * lamMin| |1 - ω * lamMax| := by
  have hsum : 0 < lamMin + lamMax := by linarith
  rw [max_abs_one_sub_optimalRichardsonStep_eq hmin hle]
  rcases lt_or_gt_of_ne hω with hlt | hgt
  · have hmul := mul_lt_mul_of_pos_right hlt hmin
    have h1 : 1 - optimalRichardsonStep lamMin lamMax * lamMin =
        (lamMax - lamMin) / (lamMin + lamMax) := by
      rw [optimalRichardsonStep_def]; field_simp [hsum.ne']; ring
    exact (by linarith : (lamMax - lamMin) / (lamMin + lamMax) < 1 - ω * lamMin).trans_le
      ((le_abs_self _).trans (le_max_left _ _))
  · have hmul := mul_lt_mul_of_pos_right hgt (lt_of_lt_of_le hmin hle)
    have h2 : optimalRichardsonStep lamMin lamMax * lamMax - 1 =
        (lamMax - lamMin) / (lamMin + lamMax) := by
      rw [optimalRichardsonStep_def]; field_simp [hsum.ne']; ring
    have habs : ω * lamMax - 1 ≤ |1 - ω * lamMax| := by rw [abs_sub_comm]; exact le_abs_self _
    exact (by linarith : (lamMax - lamMin) / (lamMin + lamMax) < ω * lamMax - 1).trans_le
      (habs.trans (le_max_right _ _))

/-- Global minimax optimality of `optimalRichardsonStep lamMin lamMax` over all real step sizes. -/
theorem max_abs_one_sub_optimalRichardsonStep_le {lamMin lamMax : ℝ}
    (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax) (ω : ℝ) :
    max |1 - optimalRichardsonStep lamMin lamMax * lamMin|
        |1 - optimalRichardsonStep lamMin lamMax * lamMax| ≤
      max |1 - ω * lamMin| |1 - ω * lamMax| := by
  by_cases hω : ω = optimalRichardsonStep lamMin lamMax
  · rw [hω]
  · exact (max_abs_one_sub_optimalRichardsonStep_lt hmin hle hω).le

/-- For every eigenvalue $\lambda \in [\lambda_{\min}, \lambda_{\max}]$, $|1 - \omega \lambda|$ is
bounded by the maximum at the interval endpoints. -/
private lemma abs_one_sub_mul_le_max {lamMin lamMax lam : ℝ}
    (hmin : lamMin ≤ lam) (hmax : lam ≤ lamMax) (ω : ℝ) :
    |1 - ω * lam| ≤ max |1 - ω * lamMin| |1 - ω * lamMax| := by
  rw [abs_le]
  rcases le_total 0 ω with hω | hω
  · exact ⟨(neg_le_neg (le_max_right _ _)).trans ((neg_abs_le _).trans (by nlinarith)),
      (by nlinarith : 1 - ω * lam ≤ 1 - ω * lamMin).trans ((le_abs_self _).trans (le_max_left _ _))⟩
  · exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (by nlinarith)),
      (by nlinarith : 1 - ω * lam ≤ 1 - ω * lamMax).trans
        ((le_abs_self _).trans (le_max_right _ _))⟩

section MatrixOptimalRichardson

open scoped Matrix.Norms.L2Operator

private lemma norm_toEuclideanCLM_eq_l2_opNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    ‖toEuclideanCLM (𝕜 := ℝ) M‖ = ‖M‖ := by
  rw [Matrix.l2_opNorm_def]
  congr 1

private lemma l2_opNorm_map_ofReal_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    ‖M.map Complex.ofReal‖ ≤ ‖M‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun z ↦ ?_
  let zre : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ (z i).re)
  let zim : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ (z i).im)
  have hnorm_z : ‖z‖ ^ 2 = ‖zre‖ ^ 2 + ‖zim‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [zre, zim, sq]
  have hmul_coord : ∀ i : Fin d,
      ((M.map Complex.ofReal *ᵥ z.ofLp) i) =
        ((M *ᵥ zre.ofLp) i : ℂ) + Complex.I * ((M *ᵥ zim.ofLp) i : ℂ) := fun i ↦ by
    simp only [mulVec, dotProduct, map_apply, zre, zim, Complex.ofReal_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    apply Complex.ext <;> simp
  have hnorm_Mz :
      ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin d) (n := Fin d)).trans
          LinearMap.toContinuousLinearMap) (M.map Complex.ofReal) z‖ ^ 2 =
        ‖toEuclideanCLM (𝕜 := ℝ) M zre‖ ^ 2 + ‖toEuclideanCLM (𝕜 := ℝ) M zim‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖(M.map Complex.ofReal *ᵥ z.ofLp) i‖ ^ 2 =
      ‖(M *ᵥ zre.ofLp) i‖ ^ 2 + ‖(M *ᵥ zim.ofLp) i‖ ^ 2
    rw [hmul_coord i, Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, sq]
  have hsq_le :
      ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin d) (n := Fin d)).trans
          LinearMap.toContinuousLinearMap) (M.map Complex.ofReal) z‖ ^ 2 ≤
        (‖M‖ * ‖z‖) ^ 2 := by
    rw [hnorm_Mz, mul_pow, hnorm_z, mul_add]
    have hre := ContinuousLinearMap.le_opNorm (toEuclideanCLM (𝕜 := ℝ) M) zre
    have him := ContinuousLinearMap.le_opNorm (toEuclideanCLM (𝕜 := ℝ) M) zim
    rw [norm_toEuclideanCLM_eq_l2_opNorm] at hre him
    have hre2 : ‖toEuclideanCLM (𝕜 := ℝ) M zre‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖zre‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hre 2
    have him2 : ‖toEuclideanCLM (𝕜 := ℝ) M zim‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖zim‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) him 2
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (norm_nonneg M) (norm_nonneg z)) hsq_le

private lemma abs_one_sub_mul_le_norm_richardsonG {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {t : ℝ} (ht : t ∈ spectrum ℝ A) (ω : ℝ) :
    |1 - ω * t| ≤ ‖toEuclideanCLM (𝕜 := ℝ) (richardsonG ω A)‖ := by
  obtain ⟨i, hi⟩ := hA.isHermitian.spectrum_real_eq_range_eigenvalues ▸ ht
  let v : EuclideanSpace ℝ (Fin d) := hA.isHermitian.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hA.isHermitian.eigenvectorBasis.orthonormal.1 i
  have hv_eig : toEuclideanCLM (𝕜 := ℝ) (richardsonG ω A) v = (1 - ω * t) • v := by
    apply WithLp.ofLp_injective 2
    rw [toEuclideanCLM_apply, ofLp_smul, richardsonG_def]
    change (1 - ω • A) *ᵥ v.ofLp = (1 - ω * t) • v.ofLp
    rw [sub_mulVec, one_mulVec, smul_mulVec, hA.isHermitian.mulVec_eigenvectorBasis i, hi,
      sub_smul, one_smul, smul_smul]
  calc |1 - ω * t| = ‖(1 - ω * t) • v‖ := by rw [norm_smul, Real.norm_eq_abs, hv_norm, mul_one]
    _ = ‖toEuclideanCLM (𝕜 := ℝ) (richardsonG ω A) v‖ := by rw [hv_eig]
    _ ≤ ‖toEuclideanCLM (𝕜 := ℝ) (richardsonG ω A)‖ * ‖v‖ :=
      ContinuousLinearMap.le_opNorm _ v
    _ = ‖toEuclideanCLM (𝕜 := ℝ) (richardsonG ω A)‖ := by rw [hv_norm, mul_one]

private lemma ofReal_abs_one_sub_mul_le_spectralRadius {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {t : ℝ} (ht : t ∈ spectrum ℝ A) (ω : ℝ) :
    ENNReal.ofReal |1 - ω * t| ≤ spectralRadius ℂ ((richardsonG ω A).map Complex.ofReal) := by
  obtain ⟨i, hi⟩ := hA.isHermitian.spectrum_real_eq_range_eigenvalues ▸ ht
  let v : EuclideanSpace ℝ (Fin d) := hA.isHermitian.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hA.isHermitian.eigenvectorBasis.orthonormal.1 i
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv_norm
  let w : Fin d → ℂ := fun k ↦ (v.ofLp k : ℂ)
  have hw_ne : w ≠ 0 := fun h0 ↦ hv_ne <| WithLp.ofLp_injective 2 <| funext fun k ↦
    Complex.ofReal_eq_zero.mp (congr_fun h0 k)
  let c : ℂ := ((1 - ω * t : ℝ) : ℂ)
  have heig : ((richardsonG ω A).map Complex.ofReal) *ᵥ w = c • w := by
    have hv_mul : richardsonG ω A *ᵥ v.ofLp = (1 - ω * t) • v.ofLp := by
      rw [richardsonG_def, sub_mulVec, one_mulVec, smul_mulVec,
        hA.isHermitian.mulVec_eigenvectorBasis i, hi, sub_smul, one_smul, smul_smul]
    ext k
    have hmul : (((richardsonG ω A).map Complex.ofReal) *ᵥ w) k =
        ((richardsonG ω A *ᵥ v.ofLp) k : ℂ) := by
      simp [mulVec, dotProduct, w]
    rw [hmul, hv_mul]
    simp [c, w]
  have hmem : c ∈ spectrum ℂ ((richardsonG ω A).map Complex.ofReal) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    intro hu
    have hker : (c • (1 : Matrix (Fin d) (Fin d) ℂ) -
        (richardsonG ω A).map Complex.ofReal) *ᵥ w = 0 := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, heig, sub_self]
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hu
    exact hw_ne (hinj (hker.trans (mulVec_zero _).symm))
  have hnn : (‖c‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ ((richardsonG ω A).map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun z _ ↦ (‖z‖₊ : ℝ≥0∞)) c hmem
  have hc_norm : (‖c‖₊ : ℝ≥0∞) = ENNReal.ofReal |1 - ω * t| := by
    rw [ENNReal.ofReal_eq_coe_nnreal (abs_nonneg _), ENNReal.coe_inj]
    ext
    simp only [coe_nnNorm, c, Complex.norm_real, Real.norm_eq_abs, NNReal.coe_mk]
  rwa [← hc_norm]

/-- Upper bound on the $\ell_2$-operator norm of `richardsonG ω A` for positive-definite `A` whose
spectrum lies in `[lamMin, lamMax]`. -/
theorem l2_opNorm_richardsonG_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    {lamMin lamMax : ℝ} (hspec : spectrum ℝ A ⊆ Set.Icc lamMin lamMax) (ω : ℝ) :
    ‖toEuclideanCLM (𝕜 := ℝ) (richardsonG ω A)‖ ≤ max |1 - ω * lamMin| |1 - ω * lamMax| := by
  rw [norm_toEuclideanCLM_eq_l2_opNorm, richardsonG_def]
  exact hA.l2_opNorm_one_sub_smul_le hspec ω

/-- Exact $\ell_2$-operator norm formula for `richardsonG ω A` when `lamMin` and `lamMax` are the
least and greatest eigenvalues of positive-definite `A`. -/
theorem l2_opNorm_richardsonG_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    {lamMin lamMax : ℝ} (hmin : IsLeast (spectrum ℝ A) lamMin)
    (hmax : IsGreatest (spectrum ℝ A) lamMax) (ω : ℝ) :
    ‖toEuclideanCLM (𝕜 := ℝ) (richardsonG ω A)‖ = max |1 - ω * lamMin| |1 - ω * lamMax| :=
  le_antisymm (l2_opNorm_richardsonG_le hA (fun _ ht ↦ ⟨hmin.2 ht, hmax.2 ht⟩) ω)
    (max_le (abs_one_sub_mul_le_norm_richardsonG hA hmin.1 ω)
      (abs_one_sub_mul_le_norm_richardsonG hA hmax.1 ω))

/-- Exact $\ell_2$-operator norm at `optimalRichardsonStep lamMin lamMax`, expressed both via
extreme eigenvalues and via `A.l2CondNumber` (`Splitting.lean`). -/
theorem l2_opNorm_richardsonG_optimal_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    {lamMin lamMax : ℝ} (hmin : IsLeast (spectrum ℝ A) lamMin)
    (hmax : IsGreatest (spectrum ℝ A) lamMax) :
    ‖toEuclideanCLM (𝕜 := ℝ) (richardsonG (optimalRichardsonStep lamMin lamMax) A)‖ =
        (lamMax - lamMin) / (lamMin + lamMax) ∧
      ‖toEuclideanCLM (𝕜 := ℝ) (richardsonG (optimalRichardsonStep lamMin lamMax) A)‖ =
        (A.l2CondNumber - 1) / (A.l2CondNumber + 1) := by
  rw [norm_toEuclideanCLM_eq_l2_opNorm, richardsonG_def, optimalRichardsonStep_def, add_comm]
  have heq := hA.l2_opNorm_one_sub_optimal_smul_eq (𝕜 := ℝ) hmin hmax
  simp only [RCLike.ofReal_real_eq_id, id_eq] at heq
  simpa only [add_comm lamMax lamMin] using heq

/-- Contraction `< 1` of `toEuclideanCLM (richardsonG (optimalRichardsonStep lamMin lamMax) A)`
for positive-definite `A` with spectrum in `[lamMin, lamMax]` (`0 < lamMin ≤ lamMax`). -/
theorem l2_opNorm_richardsonG_optimal_lt_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    {lamMin lamMax : ℝ} (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax)
    (hspec : spectrum ℝ A ⊆ Set.Icc lamMin lamMax) :
    ‖toEuclideanCLM (𝕜 := ℝ) (richardsonG (optimalRichardsonStep lamMin lamMax) A)‖ < 1 :=
  (l2_opNorm_richardsonG_le hA hspec (optimalRichardsonStep lamMin lamMax)).trans_lt
    (max_abs_one_sub_optimalRichardsonStep_lt_one hmin hle)

/-- Strict $\ell_2$-operator-norm minimax optimality of `optimalRichardsonStep lamMin lamMax`
over all `ω ≠ optimalRichardsonStep lamMin lamMax`. -/
theorem l2_opNorm_richardsonG_optimal_lt {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    {lamMin lamMax : ℝ} (hmin : IsLeast (spectrum ℝ A) lamMin)
    (hmax : IsGreatest (spectrum ℝ A) lamMax) {ω : ℝ}
    (hω : ω ≠ optimalRichardsonStep lamMin lamMax) :
    ‖toEuclideanCLM (𝕜 := ℝ) (richardsonG (optimalRichardsonStep lamMin lamMax) A)‖ <
      ‖toEuclideanCLM (𝕜 := ℝ) (richardsonG ω A)‖ := by
  obtain ⟨i_min, hi_min⟩ := hA.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hmin.1
  have hmin_pos : 0 < lamMin := hi_min ▸ hA.eigenvalues_pos i_min
  have hle : lamMin ≤ lamMax := hmin.2 hmax.1
  rw [l2_opNorm_richardsonG_eq hA hmin hmax, l2_opNorm_richardsonG_eq hA hmin hmax]
  exact max_abs_one_sub_optimalRichardsonStep_lt hmin_pos hle hω

/-- Global $\ell_2$-operator-norm minimax optimality of `optimalRichardsonStep lamMin lamMax`. -/
theorem l2_opNorm_richardsonG_optimal_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    {lamMin lamMax : ℝ} (hmin : IsLeast (spectrum ℝ A) lamMin)
    (hmax : IsGreatest (spectrum ℝ A) lamMax) (ω : ℝ) :
    ‖toEuclideanCLM (𝕜 := ℝ) (richardsonG (optimalRichardsonStep lamMin lamMax) A)‖ ≤
      ‖toEuclideanCLM (𝕜 := ℝ) (richardsonG ω A)‖ := by
  by_cases hω : ω = optimalRichardsonStep lamMin lamMax
  · rw [hω]
  · exact (l2_opNorm_richardsonG_optimal_lt hA hmin hmax hω).le

private lemma spectralRadius_le_ofReal_l2_opNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    spectralRadius ℂ M ≤ ENNReal.ofReal ‖M‖ := by
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun k hk ↦ ?_
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hk
  have hninj : ¬ Function.Injective (k • (1 : Matrix (Fin d) (Fin d) ℂ) - M).mulVec :=
    fun hinj ↦ hk (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  obtain ⟨w, hw_ne, hw0⟩ : ∃ w : Fin d → ℂ, w ≠ 0 ∧ (k • 1 - M) *ᵥ w = 0 := by
    by_contra! hall
    exact hninj fun u v huv ↦ sub_eq_zero.mp (by_contra fun hne ↦
      hall (u - v) hne (by rw [mulVec_sub, huv, sub_self]))
  have hMw : M *ᵥ w = k • w := by
    have hsub : k • w - M *ᵥ w = 0 := by
      simpa [sub_mulVec, smul_mulVec, one_mulVec] using hw0
    exact (sub_eq_zero.mp hsub).symm
  let v : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 w
  have hv_ne : v ≠ 0 := fun hv ↦ hw_ne (by simpa [v] using congrArg WithLp.ofLp hv)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hclm : ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin d) (n := Fin d)).trans
      LinearMap.toContinuousLinearMap) M v = k • v := by
    apply WithLp.ofLp_injective 2
    change M *ᵥ w = k • w
    exact hMw
  have hle_mul : ‖k‖ * ‖v‖ ≤ ‖M‖ * ‖v‖ := by
    calc ‖k‖ * ‖v‖ = ‖k • v‖ := (norm_smul k v).symm
      _ = ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin d) (n := Fin d)).trans
            LinearMap.toContinuousLinearMap) M v‖ := by rw [hclm]
      _ ≤ ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin d) (n := Fin d)).trans
            LinearMap.toContinuousLinearMap) M‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
      _ = ‖M‖ * ‖v‖ := by rw [← Matrix.l2_opNorm_def]
  have hk_le : ‖k‖ ≤ ‖M‖ := le_of_mul_le_mul_right hle_mul hv_pos
  rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg M), ENNReal.coe_le_coe]
  exact Subtype.mk_le_mk.mpr hk_le

/-- Exact spectral radius of `richardsonG ω A` when `lamMin` and `lamMax` are the least and
greatest eigenvalues of positive-definite `A`. -/
theorem spectralRadius_richardsonG_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    {lamMin lamMax : ℝ} (hmin : IsLeast (spectrum ℝ A) lamMin)
    (hmax : IsGreatest (spectrum ℝ A) lamMax) (ω : ℝ) :
    spectralRadius ℂ ((richardsonG ω A).map Complex.ofReal) =
      ENNReal.ofReal (max |1 - ω * lamMin| |1 - ω * lamMax|) := by
  refine le_antisymm ?_ ?_
  · refine (spectralRadius_le_ofReal_l2_opNorm ((richardsonG ω A).map Complex.ofReal)).trans ?_
    refine ENNReal.ofReal_le_ofReal ((l2_opNorm_map_ofReal_le (richardsonG ω A)).trans ?_)
    rw [← norm_toEuclideanCLM_eq_l2_opNorm]
    exact l2_opNorm_richardsonG_le hA (fun _ ht ↦ ⟨hmin.2 ht, hmax.2 ht⟩) ω
  · rcases le_total |1 - ω * lamMin| |1 - ω * lamMax| with hle | hle
    · rw [max_eq_right hle]
      exact ofReal_abs_one_sub_mul_le_spectralRadius hA hmax.1 ω
    · rw [max_eq_left hle]
      exact ofReal_abs_one_sub_mul_le_spectralRadius hA hmin.1 ω

/-- Exact spectral radius at `optimalRichardsonStep lamMin lamMax` for positive-definite `A`
with least and greatest eigenvalues `lamMin` and `lamMax`. -/
theorem spectralRadius_richardsonG_optimal_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {lamMin lamMax : ℝ} (hmin : IsLeast (spectrum ℝ A) lamMin)
    (hmax : IsGreatest (spectrum ℝ A) lamMax) :
    spectralRadius ℂ ((richardsonG (optimalRichardsonStep lamMin lamMax) A).map Complex.ofReal) =
      ENNReal.ofReal ((lamMax - lamMin) / (lamMin + lamMax)) := by
  obtain ⟨i_min, hi_min⟩ := hA.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hmin.1
  have hmin_pos : 0 < lamMin := hi_min ▸ hA.eigenvalues_pos i_min
  have hle : lamMin ≤ lamMax := hmin.2 hmax.1
  rw [spectralRadius_richardsonG_eq hA hmin hmax,
    max_abs_one_sub_optimalRichardsonStep_eq hmin_pos hle]

/-- Spectral radius at `optimalRichardsonStep lamMin lamMax` is strictly less than `1`. -/
theorem spectralRadius_richardsonG_optimal_lt_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {lamMin lamMax : ℝ} (hmin : IsLeast (spectrum ℝ A) lamMin)
    (hmax : IsGreatest (spectrum ℝ A) lamMax) :
    spectralRadius ℂ ((richardsonG (optimalRichardsonStep lamMin lamMax) A).map Complex.ofReal) <
      1 := by
  obtain ⟨i_min, hi_min⟩ := hA.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hmin.1
  have hmin_pos : 0 < lamMin := hi_min ▸ hA.eigenvalues_pos i_min
  have hle : lamMin ≤ lamMax := hmin.2 hmax.1
  rw [spectralRadius_richardsonG_optimal_eq hA hmin hmax, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
    (by rw [div_lt_one (by linarith : 0 < lamMin + lamMax)]; linarith)

/-- Strict spectral-radius minimax optimality of `optimalRichardsonStep lamMin lamMax` over all
`ω ≠ optimalRichardsonStep lamMin lamMax`. -/
theorem spectralRadius_richardsonG_optimal_lt {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {lamMin lamMax : ℝ} (hmin : IsLeast (spectrum ℝ A) lamMin)
    (hmax : IsGreatest (spectrum ℝ A) lamMax) {ω : ℝ}
    (hω : ω ≠ optimalRichardsonStep lamMin lamMax) :
    spectralRadius ℂ ((richardsonG (optimalRichardsonStep lamMin lamMax) A).map Complex.ofReal) <
      spectralRadius ℂ ((richardsonG ω A).map Complex.ofReal) := by
  obtain ⟨i_min, hi_min⟩ := hA.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hmin.1
  have hmin_pos : 0 < lamMin := hi_min ▸ hA.eigenvalues_pos i_min
  have hle : lamMin ≤ lamMax := hmin.2 hmax.1
  rw [spectralRadius_richardsonG_eq hA hmin hmax, spectralRadius_richardsonG_eq hA hmin hmax]
  have hlt := max_abs_one_sub_optimalRichardsonStep_lt hmin_pos hle hω
  exact (ENNReal.ofReal_lt_ofReal_iff
    (lt_of_le_of_lt (le_max_of_le_left (abs_nonneg _)) hlt)).mpr hlt

/-- Global spectral-radius minimax optimality of `optimalRichardsonStep lamMin lamMax`. -/
theorem spectralRadius_richardsonG_optimal_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {lamMin lamMax : ℝ} (hmin : IsLeast (spectrum ℝ A) lamMin)
    (hmax : IsGreatest (spectrum ℝ A) lamMax) (ω : ℝ) :
    spectralRadius ℂ ((richardsonG (optimalRichardsonStep lamMin lamMax) A).map Complex.ofReal) ≤
      spectralRadius ℂ ((richardsonG ω A).map Complex.ofReal) := by
  by_cases hω : ω = optimalRichardsonStep lamMin lamMax
  · rw [hω]
  · exact (spectralRadius_richardsonG_optimal_lt hA hmin hmax hω).le

/-- Convergence of stationary Richardson iteration at `optimalRichardsonStep lamMin lamMax` for
positive-definite `A` with spectrum in `[lamMin, lamMax]`. -/
theorem tendsto_stationaryIterate_optimalRichardson {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {lamMin lamMax : ℝ} (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax)
    (hspec : spectrum ℝ A ⊆ Set.Icc lamMin lamMax)
    {b x : EuclideanSpace ℝ (Fin d)} (hAx : toEuclideanCLM (𝕜 := ℝ) A x = b)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (stationaryIterate (richardsonG (optimalRichardsonStep lamMin lamMax) A)
        (richardsonF (optimalRichardsonStep lamMin lamMax) b) x₀) atTop (nhds x) :=
  tendsto_stationaryIterate_of_norm_lt_one
    (isFixedPointConsistent_richardson (optimalRichardsonStep lamMin lamMax) hAx)
    (l2_opNorm_richardsonG_optimal_lt_one hA hmin hle hspec) x₀

end MatrixOptimalRichardson

variable {d : ℕ}

/-- Adaptive minimum-residual Richardson step size
$\omega_m = \langle r, A r \rangle / \|A r\|^2$ for system matrix $A$ and residual $r$. -/
noncomputable def adaptiveRichardsonStep (A : Matrix (Fin d) (Fin d) ℝ)
    (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  inner ℝ r (toEuclideanCLM (𝕜 := ℝ) A r) / ‖toEuclideanCLM (𝕜 := ℝ) A r‖ ^ 2

/-- Definitional unfolding of `adaptiveRichardsonStep`. -/
theorem adaptiveRichardsonStep_def (A : Matrix (Fin d) (Fin d) ℝ) (r : EuclideanSpace ℝ (Fin d)) :
    adaptiveRichardsonStep A r =
      inner ℝ r (toEuclideanCLM (𝕜 := ℝ) A r) / ‖toEuclideanCLM (𝕜 := ℝ) A r‖ ^ 2 := by rfl

/-- Residual update identity $b - A(x + \omega(b - A x)) = r - \omega A r$ for one Richardson
step with residual $r = b - A x$. -/
theorem cgResidual_richardsonStep (ω : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (b x : EuclideanSpace ℝ (Fin d)) :
    cgResidual A b (WithLp.toLp 2 (A.richardsonStep ω b.ofLp x.ofLp)) =
      cgResidual A b x - ω • toEuclideanCLM (𝕜 := ℝ) A (cgResidual A b x) := by
  ext i
  simp [cgResidual_def, richardsonStep_toLp_eq_linear, richardsonG_def, richardsonF_def]
  ring

/-- Orthogonal residual decomposition for adaptive Richardson iteration: the squared updated
residual norm splits into the minimum value at `adaptiveRichardsonStep A r` plus
$(\omega - \omega_m)^2 \|A r\|^2$. -/
theorem norm_sq_sub_smul_eq_add_sq (A : Matrix (Fin d) (Fin d) ℝ)
    (r : EuclideanSpace ℝ (Fin d)) (ω : ℝ) :
    ‖r - ω • toEuclideanCLM (𝕜 := ℝ) A r‖ ^ 2 =
      ‖r - adaptiveRichardsonStep A r • toEuclideanCLM (𝕜 := ℝ) A r‖ ^ 2 +
        (ω - adaptiveRichardsonStep A r) ^ 2 * ‖toEuclideanCLM (𝕜 := ℝ) A r‖ ^ 2 := by
  let v := toEuclideanCLM (𝕜 := ℝ) A r
  let ω₀ := adaptiveRichardsonStep A r
  change ‖r - ω • v‖ ^ 2 = ‖r - ω₀ • v‖ ^ 2 + (ω - ω₀) ^ 2 * ‖v‖ ^ 2
  by_cases hv : v = 0
  · simp [hv, ω₀, adaptiveRichardsonStep_def, v]
  · have hv_sq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    have hω₀ : ω₀ * ‖v‖ ^ 2 = inner ℝ r v := by
      rw [show ω₀ = adaptiveRichardsonStep A r from rfl, adaptiveRichardsonStep_def]
      exact div_mul_cancel₀ (inner ℝ r v) hv_sq
    have hexpand (c : ℝ) : ‖r - c • v‖ ^ 2 = ‖r‖ ^ 2 - 2 * c * inner ℝ r v + c ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
      ring
    rw [hexpand ω, hexpand ω₀, ← hω₀]; ring

/-- `adaptiveRichardsonStep A r` minimizes $\|r - \omega A r\|^2$ over all
$\omega \in \mathbb{R}$. -/
theorem norm_sq_sub_adaptiveRichardsonStep_le (A : Matrix (Fin d) (Fin d) ℝ)
    (r : EuclideanSpace ℝ (Fin d)) (ω : ℝ) :
    ‖r - adaptiveRichardsonStep A r • toEuclideanCLM (𝕜 := ℝ) A r‖ ^ 2 ≤
      ‖r - ω • toEuclideanCLM (𝕜 := ℝ) A r‖ ^ 2 := by
  rw [norm_sq_sub_smul_eq_add_sq A r ω]
  linarith [show 0 ≤ (ω - adaptiveRichardsonStep A r) ^ 2 * ‖toEuclideanCLM (𝕜 := ℝ) A r‖ ^ 2
    by positivity]

/-- Strict optimality of `adaptiveRichardsonStep A r` whenever $A r \ne 0$ and
$\omega \ne \mathrm{adaptiveRichardsonStep}\ A\ r$. -/
theorem norm_sq_sub_adaptiveRichardsonStep_lt (A : Matrix (Fin d) (Fin d) ℝ)
    (r : EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (hAr : toEuclideanCLM (𝕜 := ℝ) A r ≠ 0) (hω : ω ≠ adaptiveRichardsonStep A r) :
    ‖r - adaptiveRichardsonStep A r • toEuclideanCLM (𝕜 := ℝ) A r‖ ^ 2 <
      ‖r - ω • toEuclideanCLM (𝕜 := ℝ) A r‖ ^ 2 := by
  rw [norm_sq_sub_smul_eq_add_sq A r ω]
  linarith [mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hω))
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hAr))]

/-- Young's spectral ratio $\sigma = (\beta - \alpha) / (2 - (\beta + \alpha))$ for extreme
eigenvalues $\alpha = \lambda_{\min}(G)$ and $\beta = \lambda_{\max}(G)$. -/
noncomputable def secondOrderSigma (α β : ℝ) : ℝ := (β - α) / (2 - (β + α))

/-- Definitional unfolding of `secondOrderSigma`. -/
theorem secondOrderSigma_def (α β : ℝ) : secondOrderSigma α β = (β - α) / (2 - (β + α)) := by rfl

/-- At `optimalRichardsonStep lamMin lamMax`, the extreme eigenvalues
$\alpha = 1 - \omega \lambda_{\max}$ and $\beta = 1 - \omega \lambda_{\min}$ of $G = I - \omega A$
satisfy $\alpha + \beta = 0$. -/
theorem add_richardsonExtremeEigenvalues_eq_zero {lamMin lamMax : ℝ} (hsum : lamMin + lamMax ≠ 0) :
    (1 - optimalRichardsonStep lamMin lamMax * lamMax) +
      (1 - optimalRichardsonStep lamMin lamMax * lamMin) = 0 := by
  rw [optimalRichardsonStep_def]; field_simp [hsum]; ring

/-- Literal display ratio $\sigma_{\mathrm{paper}} = (\beta - \alpha) / (2 - (\beta - \alpha))$
with $-\alpha$ in place of $+\alpha$ in the denominator. -/
noncomputable def secondOrderSigmaPaper (α β : ℝ) : ℝ := (β - α) / (2 - (β - α))

/-- Definitional unfolding of `secondOrderSigmaPaper`. -/
theorem secondOrderSigmaPaper_def (α β : ℝ) :
    secondOrderSigmaPaper α β = (β - α) / (2 - (β - α)) := by rfl

/-- Chebyshev relaxation parameter $\gamma = 2 / (1 + \sqrt{1 - \sigma^2})$ in second-degree
Richardson iteration. -/
noncomputable def secondOrderGamma (σ : ℝ) : ℝ := 2 / (1 + Real.sqrt (1 - σ ^ 2))

/-- Definitional unfolding of `secondOrderGamma`. -/
theorem secondOrderGamma_def (σ : ℝ) : secondOrderGamma σ = 2 / (1 + Real.sqrt (1 - σ ^ 2)) := by
  rfl

/-- Strict positivity of `secondOrderGamma σ` for every real $\sigma$. -/
theorem secondOrderGamma_pos (σ : ℝ) : 0 < secondOrderGamma σ := by
  rw [secondOrderGamma_def]; exact div_pos zero_lt_two (by positivity)

/-- Parameterized second-degree Richardson step with arbitrary spectral ratio parameter $\sigma$
and relaxation factor $\gamma = \mathrm{secondOrderGamma}(\sigma)$. -/
noncomputable def secondOrderRichardsonStepWithSigma (σ : ℝ) (G : Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d)) (α β : ℝ)
    (xPrev2 xPrev1 : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (secondOrderGamma σ * σ) •
      ((2 / (β - α)) • toEuclideanCLM (𝕜 := ℝ) G xPrev1 - ((β + α) / (β - α)) • xPrev1) +
    (1 - secondOrderGamma σ) • xPrev2 + ((2 * secondOrderGamma σ * σ) / (β - α)) • f

/-- Definitional unfolding of `secondOrderRichardsonStepWithSigma`. -/
theorem secondOrderRichardsonStepWithSigma_def (σ : ℝ) (G : Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d)) (α β : ℝ) (xPrev2 xPrev1 : EuclideanSpace ℝ (Fin d)) :
    secondOrderRichardsonStepWithSigma σ G f α β xPrev2 xPrev1 =
      (secondOrderGamma σ * σ) •
          ((2 / (β - α)) • toEuclideanCLM (𝕜 := ℝ) G xPrev1 - ((β + α) / (β - α)) • xPrev1) +
        (1 - secondOrderGamma σ) • xPrev2 + ((2 * secondOrderGamma σ * σ) / (β - α)) • f := by rfl

/-- Young's second-degree Richardson step using `secondOrderSigma α β`. -/
noncomputable def secondOrderRichardsonStep (G : Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d)) (α β : ℝ)
    (xPrev2 xPrev1 : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  secondOrderRichardsonStepWithSigma (secondOrderSigma α β) G f α β xPrev2 xPrev1

/-- Definitional unfolding of `secondOrderRichardsonStep`. -/
theorem secondOrderRichardsonStep_def (G : Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d)) (α β : ℝ) (xPrev2 xPrev1 : EuclideanSpace ℝ (Fin d)) :
    secondOrderRichardsonStep G f α β xPrev2 xPrev1 =
      secondOrderRichardsonStepWithSigma (secondOrderSigma α β) G f α β xPrev2 xPrev1 := by rfl

/-- `secondOrderRichardsonStep` is an instance of the general stationary second-degree recurrence
`secondDegreeStep`. -/
theorem secondOrderRichardsonStep_eq_secondDegreeStep (G : Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d)) (α β : ℝ) (xPrev2 xPrev1 : EuclideanSpace ℝ (Fin d)) :
    secondOrderRichardsonStep G f α β xPrev2 xPrev1 =
      secondDegreeStep
        ((secondOrderGamma (secondOrderSigma α β) * secondOrderSigma α β) •
          ((2 / (β - α)) • G - ((β + α) / (β - α)) • (1 : Matrix (Fin d) (Fin d) ℝ)))
        ((1 - secondOrderGamma (secondOrderSigma α β)) • (1 : Matrix (Fin d) (Fin d) ℝ))
        (((2 * secondOrderGamma (secondOrderSigma α β) * secondOrderSigma α β) / (β - α)) • f)
        xPrev2 xPrev1 := by
  rw [secondOrderRichardsonStep_def, secondOrderRichardsonStepWithSigma_def, secondDegreeStep_def]
  simp only [map_smul, map_sub, map_one, smul_apply, sub_apply, one_apply_eq_self]

/-- Fixed-point consistency of Young's second-degree Richardson step: when $\beta \ne \alpha$,
$2 - (\beta + \alpha) \ne 0$, and `IsFixedPointConsistent G f x`, $(x, x)$ is mapped to $x$. -/
theorem secondOrderRichardsonStep_fixed {G : Matrix (Fin d) (Fin d) ℝ}
    {f x : EuclideanSpace ℝ (Fin d)} {α β : ℝ}
    (hβα : β ≠ α) (hdenom : 2 - (β + α) ≠ 0) (hfp : IsFixedPointConsistent G f x) :
    secondOrderRichardsonStep G f α β x x = x := by
  have hsub : β - α ≠ 0 := sub_ne_zero.mpr hβα
  rw [secondOrderRichardsonStep_def, secondOrderRichardsonStepWithSigma_def, hfp.eq_sub,
    secondOrderSigma_def]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hsub, hdenom]; ring

/-- Evaluating the literal display recurrence (`secondOrderSigmaPaper α β`) on $(x, x)$ under
`IsFixedPointConsistent G f x` scales $x$ by $1 - 2 \gamma \alpha / (2 - (\beta - \alpha))$. -/
theorem secondOrderRichardsonStepPaper_eval_diag {G : Matrix (Fin d) (Fin d) ℝ}
    {f x : EuclideanSpace ℝ (Fin d)} {α β : ℝ}
    (hβα : β ≠ α) (hdenom : 2 - (β - α) ≠ 0) (hfp : IsFixedPointConsistent G f x) :
    secondOrderRichardsonStepWithSigma (secondOrderSigmaPaper α β) G f α β x x =
      (1 - (2 * secondOrderGamma (secondOrderSigmaPaper α β) * α) / (2 - (β - α))) • x := by
  have hsub : β - α ≠ 0 := sub_ne_zero.mpr hβα
  rw [secondOrderRichardsonStepWithSigma_def, hfp.eq_sub]
  set γ := secondOrderGamma (secondOrderSigmaPaper α β)
  rw [secondOrderSigmaPaper_def]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hsub, hdenom]; ring

/-- Under `IsFixedPointConsistent G f x`, $\beta \ne \alpha$, and $2 - (\beta - \alpha) \ne 0$, the
literal display parameter `secondOrderSigmaPaper α β` fixes a nonzero $x$ iff $\alpha = 0$. -/
theorem secondOrderRichardsonStepPaper_fixed_iff {G : Matrix (Fin d) (Fin d) ℝ}
    {f x : EuclideanSpace ℝ (Fin d)} {α β : ℝ}
    (hβα : β ≠ α) (hdenom : 2 - (β - α) ≠ 0) (hfp : IsFixedPointConsistent G f x) (hx : x ≠ 0) :
    secondOrderRichardsonStepWithSigma (secondOrderSigmaPaper α β) G f α β x x = x ↔ α = 0 := by
  rw [secondOrderRichardsonStepPaper_eval_diag hβα hdenom hfp]
  have hγ : secondOrderGamma (secondOrderSigmaPaper α β) ≠ 0 := (secondOrderGamma_pos _).ne'
  refine ⟨fun h ↦ ?_, fun hα ↦ by simp [hα]⟩
  have hzero :
      ((1 - (2 * secondOrderGamma (secondOrderSigmaPaper α β) * α) / (2 - (β - α))) - 1) • x =
        0 := by rw [sub_smul, one_smul, h, sub_self]
  rcases smul_eq_zero.mp hzero with hscalar | hx0
  · have hdiv : (2 * secondOrderGamma (secondOrderSigmaPaper α β) * α) / (2 - (β - α)) = 0 := by
      linarith
    rcases div_eq_zero_iff.mp hdiv with hmul | hd
    · exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero hγ)
    · exact False.elim (hdenom hd)
  · exact False.elim (hx hx0)

/-- Concrete positive-definite witness on $\mathbb{R}^2$ ($A = \mathrm{diag}(1, 3)$, optimal step
$\omega = 1/2$, extreme eigenvalues $\alpha = -1/2 < \beta = 1/2$ of $G = I - \omega A$) where
`secondOrderRichardsonStep` fixes the exact nonzero solution $x$ while `secondOrderSigmaPaper`
does not. -/
theorem exists_counterexample_secondOrderSigmaPaper_not_fixed :
    ∃ (A G : Matrix (Fin 2) (Fin 2) ℝ) (b f x : EuclideanSpace ℝ (Fin 2)) (α β : ℝ),
      A.PosDef ∧ b ≠ 0 ∧ x ≠ 0 ∧ toEuclideanCLM (𝕜 := ℝ) A x = b ∧
        IsLeast (spectrum ℝ A) 1 ∧ IsGreatest (spectrum ℝ A) 3 ∧
        G = richardsonG (optimalRichardsonStep 1 3) A ∧
        f = richardsonF (optimalRichardsonStep 1 3) b ∧
        IsLeast (spectrum ℝ G) α ∧ IsGreatest (spectrum ℝ G) β ∧
        IsFixedPointConsistent G f x ∧ α < β ∧ 0 ≤ 1 - secondOrderSigmaPaper α β ^ 2 ∧
        secondOrderRichardsonStep G f α β x x = x ∧
        secondOrderRichardsonStepWithSigma (secondOrderSigmaPaper α β) G f α β x x ≠ x := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 3]
  let ω : ℝ := optimalRichardsonStep 1 3
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let b : EuclideanSpace ℝ (Fin 2) := toEuclideanCLM (𝕜 := ℝ) A x
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hb : b ≠ 0 := fun h0 ↦ by
    have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [b, A, x, mulVec_diagonal] at h
  have hx : x ≠ 0 := fun h0 ↦ by
    have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [x] at h
  have hA_min : IsLeast (spectrum ℝ A) 1 := by
    rw [show A = Matrix.diagonal ![1, 3] from rfl, spectrum_diagonal]
    exact ⟨⟨0, rfl⟩, fun y ⟨i, hi⟩ ↦ by fin_cases i <;> norm_num [← hi]⟩
  have hA_max : IsGreatest (spectrum ℝ A) 3 := by
    rw [show A = Matrix.diagonal ![1, 3] from rfl, spectrum_diagonal]
    exact ⟨⟨1, rfl⟩, fun y ⟨i, hi⟩ ↦ by fin_cases i <;> norm_num [← hi]⟩
  have hG_diag : richardsonG ω A = Matrix.diagonal ![(1 / 2 : ℝ), -(1 / 2)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [richardsonG_def, ω, optimalRichardsonStep_def, A] <;> norm_num
  have hG_min : IsLeast (spectrum ℝ (richardsonG ω A)) (-(1 / 2 : ℝ)) := by
    rw [hG_diag, spectrum_diagonal]
    exact ⟨⟨1, rfl⟩, fun y ⟨i, hi⟩ ↦ by fin_cases i <;> norm_num [← hi]⟩
  have hG_max : IsGreatest (spectrum ℝ (richardsonG ω A)) (1 / 2 : ℝ) := by
    rw [hG_diag, spectrum_diagonal]
    exact ⟨⟨0, rfl⟩, fun y ⟨i, hi⟩ ↦ by fin_cases i <;> norm_num [← hi]⟩
  have hfp : IsFixedPointConsistent (richardsonG ω A) (richardsonF ω b) x :=
    isFixedPointConsistent_richardson ω rfl
  refine ⟨A, richardsonG ω A, b, richardsonF ω b, x, -(1 / 2), 1 / 2, hA, hb, hx, rfl,
    hA_min, hA_max, rfl, rfl, hG_min, hG_max, hfp, by norm_num,
    by norm_num [secondOrderSigmaPaper_def],
    secondOrderRichardsonStep_fixed (by norm_num) (by norm_num) hfp, ?_⟩
  rw [ne_eq, secondOrderRichardsonStepPaper_fixed_iff (α := -(1 / 2)) (β := 1 / 2)
    (by norm_num) (by norm_num) hfp hx]; norm_num

/-! ### Second-Degree Joint Initial Distributions (`IID`, `CORR`, `RICH`) -/

/-- Independent-copy joint initial distribution $\mu_0 \otimes \mu_0$ for $(x_0, x_1)$. -/
noncomputable def iidSecondOrderInit (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := μ₀.prod μ₀

/-- Definitional unfolding of `iidSecondOrderInit`. -/
theorem iidSecondOrderInit_def (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    iidSecondOrderInit μ₀ = μ₀.prod μ₀ := by rfl

/-- Perfectly correlated diagonal joint initial distribution $(x_0, x_0)_\# \mu_0$. -/
noncomputable def corrSecondOrderInit (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := μ₀.map (fun x₀ ↦ (x₀, x₀))

/-- Definitional unfolding of `corrSecondOrderInit`. -/
theorem corrSecondOrderInit_def (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    corrSecondOrderInit μ₀ = μ₀.map (fun x₀ ↦ (x₀, x₀)) := by rfl

/-- Richardson-stepped joint initial distribution
$(x_0, \mathrm{richardsonStep}\ A\ \omega\ b\ x_0)_\# \mu_0$. -/
noncomputable def richSecondOrderInit (ω : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  μ₀.map (fun x₀ ↦ (x₀, WithLp.toLp 2 (A.richardsonStep ω b.ofLp x₀.ofLp)))

/-- Definitional unfolding of `richSecondOrderInit`. -/
theorem richSecondOrderInit_def (ω : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    richSecondOrderInit ω A b μ₀ =
      μ₀.map (fun x₀ ↦ (x₀, WithLp.toLp 2 (A.richardsonStep ω b.ofLp x₀.ofLp))) := by rfl

private lemma measurable_richardsonStep_toLp (ω : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun x₀ : EuclideanSpace ℝ (Fin d) ↦
      WithLp.toLp 2 (A.richardsonStep ω b.ofLp x₀.ofLp)) := by
  rw [funext (richardsonStep_toLp_eq_stationaryAffineMap ω A b)]
  exact measurable_stationaryAffineMap _ _

/-- First marginal of `iidSecondOrderInit μ₀` for a probability measure $\mu_0$. -/
theorem map_fst_iidSecondOrderInit (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ₀] : (iidSecondOrderInit μ₀).map Prod.fst = μ₀ := by
  simp [iidSecondOrderInit_def]

/-- First marginal of `corrSecondOrderInit μ₀`. -/
theorem map_fst_corrSecondOrderInit (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    (corrSecondOrderInit μ₀).map Prod.fst = μ₀ := by
  have hdiag : Measurable (fun x₀ : EuclideanSpace ℝ (Fin d) ↦ (x₀, x₀)) := by fun_prop
  rw [corrSecondOrderInit_def, Measure.map_map measurable_fst hdiag]; exact Measure.map_id

/-- First marginal of `richSecondOrderInit ω A b μ₀`. -/
theorem map_fst_richSecondOrderInit (ω : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    (richSecondOrderInit ω A b μ₀).map Prod.fst = μ₀ := by
  have hpair : Measurable (fun x₀ : EuclideanSpace ℝ (Fin d) ↦
      (x₀, WithLp.toLp 2 (A.richardsonStep ω b.ofLp x₀.ofLp))) :=
    measurable_id.prodMk (measurable_richardsonStep_toLp ω A b)
  rw [richSecondOrderInit_def, Measure.map_map measurable_fst hpair]; exact Measure.map_id

/-- Second marginal of `iidSecondOrderInit μ₀` for a probability measure $\mu_0$. -/
theorem map_snd_iidSecondOrderInit (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ₀] : (iidSecondOrderInit μ₀).map Prod.snd = μ₀ := by
  simp [iidSecondOrderInit_def]

/-- Second marginal of `corrSecondOrderInit μ₀`. -/
theorem map_snd_corrSecondOrderInit (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    (corrSecondOrderInit μ₀).map Prod.snd = μ₀ := by
  have hdiag : Measurable (fun x₀ : EuclideanSpace ℝ (Fin d) ↦ (x₀, x₀)) := by fun_prop
  rw [corrSecondOrderInit_def, Measure.map_map measurable_snd hdiag]; exact Measure.map_id

/-- Second marginal of `richSecondOrderInit ω A b μ₀`. -/
theorem map_snd_richSecondOrderInit (ω : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    (richSecondOrderInit ω A b μ₀).map Prod.snd =
      μ₀.map (fun x₀ ↦ WithLp.toLp 2 (A.richardsonStep ω b.ofLp x₀.ofLp)) := by
  have hpair : Measurable (fun x₀ : EuclideanSpace ℝ (Fin d) ↦
      (x₀, WithLp.toLp 2 (A.richardsonStep ω b.ofLp x₀.ofLp))) :=
    measurable_id.prodMk (measurable_richardsonStep_toLp ω A b)
  rw [richSecondOrderInit_def, Measure.map_map measurable_snd hpair]; rfl

/-- Both `iidSecondOrderInit μ₀` and `corrSecondOrderInit μ₀` induce the exact same marginal
distribution $\mu_0$ for $x_1$ whenever $\mu_0$ is a probability measure. -/
theorem snd_marginal_iid_eq_corr (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ₀] :
    (iidSecondOrderInit μ₀).map Prod.snd = μ₀ ∧ (corrSecondOrderInit μ₀).map Prod.snd = μ₀ :=
  ⟨map_snd_iidSecondOrderInit μ₀, map_snd_corrSecondOrderInit μ₀⟩

/-- For any positive dimension $d$, the joint laws `iidSecondOrderInit (defaultInitDist d)` and
`corrSecondOrderInit (defaultInitDist d)` are distinct measures. -/
theorem iidSecondOrderInit_ne_corrSecondOrderInit_defaultInitDist (d : ℕ) [NeZero d] :
    iidSecondOrderInit (defaultInitDist d) ≠ corrSecondOrderInit (defaultInitDist d) := by
  let E := EuclideanSpace ℝ (Fin d)
  let e : E := WithLp.toLp 2 (fun _ ↦ (3 : ℝ))
  let U : Set E := Metric.ball (0 : E) 1
  let V : Set E := Metric.ball e 1
  have hball_ne (c : E) : stdGaussian E (Metric.ball c 1) ≠ 0 := fun h0 ↦ by
    have hc : c ∈ (stdGaussian E).support := by
      rw [TauCeti.Probability.support_stdGaussian E]; trivial
    exact (Measure.mem_support_iff.mp hc) (Filter.eventually_smallSets.mpr
      ⟨Metric.ball c 1, Metric.ball_mem_nhds c zero_lt_one,
        fun t ht ↦ by simp [measure_mono_null ht h0]⟩)
  have hpre : (fun x₀ : E ↦ (x₀, x₀)) ⁻¹' (U ×ˢ V) = ∅ := by
    ext x; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxU hxV
    have hxU' : ‖x‖ < 1 := by simpa [U, Metric.mem_ball, dist_zero_right] using hxU
    have hxV' : ‖x - e‖ < 1 := by simpa [V, Metric.mem_ball, dist_eq_norm] using hxV
    have he_norm : (3 : ℝ) ≤ ‖e‖ := by
      simpa [e] using PiLp.norm_apply_le e ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
    have htri : ‖e‖ ≤ ‖x - e‖ + ‖x‖ := by
      have h1 : ‖e‖ ≤ ‖e - x‖ + ‖x‖ := by simpa only [sub_add_cancel] using norm_add_le (e - x) x
      rwa [norm_sub_rev e x] at h1
    linarith
  intro heq
  have heval := congr_arg (fun μ : Measure (E × E) ↦ μ (U ×ˢ V)) heq
  have hlhs : iidSecondOrderInit (defaultInitDist d) (U ×ˢ V) ≠ 0 := by
    rw [iidSecondOrderInit_def, defaultInitDist_eq_stdGaussian, Measure.prod_prod]
    exact mul_ne_zero (hball_ne 0) (hball_ne e)
  have hdiag : Measurable (fun x₀ : E ↦ (x₀, x₀)) := by fun_prop
  have hrhs : corrSecondOrderInit (defaultInitDist d) (U ×ˢ V) = 0 := by
    rw [corrSecondOrderInit_def,
      Measure.map_apply hdiag (Metric.isOpen_ball.prod Metric.isOpen_ball).measurableSet,
      hpre, measure_empty]
  exact hlhs (heval.trans hrhs)

/-- Specialization to $d = 2$: `iidSecondOrderInit` and `corrSecondOrderInit` produce distinct
joint distributions when initialized at `defaultInitDist 2`. -/
theorem iidSecondOrderInit_defaultInitDist_two_ne_corrSecondOrderInit :
    iidSecondOrderInit (defaultInitDist 2) ≠ corrSecondOrderInit (defaultInitDist 2) :=
  iidSecondOrderInit_ne_corrSecondOrderInit_defaultInitDist 2

end RichardsonVariants

/-! ### Function-Space Covariance and Spectral Simplification under the Natural Prior -/

section FunctionSpaceCovariance

variable {d : ℕ}

/-- Function-space node covariance matrix $A S_m A^\top$ induced by pushing the $m$-th weight-space
covariance `stationaryCov G S₀ m` through $A$. -/
def functionSpaceCov (A G S₀ : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  A * stationaryCov G S₀ m * Aᵀ

/-- Definitional unfolding of `functionSpaceCov`. -/
theorem functionSpaceCov_def (A G S₀ : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) :
    functionSpaceCov A G S₀ m = A * stationaryCov G S₀ m * Aᵀ := by rfl

/-- Positive semidefiniteness of `functionSpaceCov A G S₀ m` whenever $S_0$ is positive
semidefinite. -/
theorem posSemidef_functionSpaceCov (A G : Matrix (Fin d) (Fin d) ℝ)
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosSemidef) (m : ℕ) :
    (functionSpaceCov A G S₀ m).PosSemidef :=
  posSemidef_mul_mul_transpose (posSemidef_stationaryCov G hS₀ m) A

/-- Applying `toEuclideanCLM (kernelGramMatrix c z)` to a weight vector $x$ evaluates the kernel
interpolant $(g(z_1), \dots, g(z_d))$ at the interpolation nodes when $c$ is symmetric on $z$. -/
theorem toEuclideanCLM_kernelGramMatrix_apply {α : Type*} (c : α → α → ℝ) (z : Fin d → α)
    (hc : ∀ i j : Fin d, c (z i) (z j) = c (z j) (z i))
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (toEuclideanCLM (𝕜 := ℝ) (kernelGramMatrix c z) x) j =
      kernelInterpolant c z x.ofLp (z j) :=
  (kernelInterpolant_node_eq_mulVec c z hc x.ofLp j).symm

/-- Pushing forward the $m$-th Gaussian weight iterate
$\mathcal{N}(x_m, \mathrm{stationaryCov}\ G\ S_0\ m)$ along `toEuclideanCLM A` yields the
function-space node Gaussian $\mathcal{N}(A x_m, \mathrm{functionSpaceCov}\ A\ G\ S_0\ m)$. -/
theorem multivariateGaussian_map_functionSpace (A G : Matrix (Fin d) (Fin d) ℝ)
    (f x₀ : EuclideanSpace ℝ (Fin d)) {S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosSemidef) (m : ℕ) :
    (multivariateGaussian (stationaryIterate G f x₀ m) (stationaryCov G S₀ m)).map
        (toEuclideanCLM (𝕜 := ℝ) A) =
      multivariateGaussian (toEuclideanCLM (𝕜 := ℝ) A (stationaryIterate G f x₀ m))
        (functionSpaceCov A G S₀ m) := by
  have hfun : (toEuclideanCLM (𝕜 := ℝ) A :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      fun v ↦ toEuclideanCLM (𝕜 := ℝ) A v + 0 := by funext v; simp
  conv_lhs => rw [hfun]
  rw [multivariateGaussian_map_affine (stationaryIterate G f x₀ m)
    (posSemidef_stationaryCov G hS₀ m) A 0, add_zero, ← functionSpaceCov_def]

/-- Under the natural prior $S_0 = A^{-1}$ for positive-definite $A$ and stationary Richardson
iteration $G = I_d - \omega A$, the function-space covariance simplifies to $A G^{2m}$. -/
theorem functionSpaceCov_natural_richardson (ω : ℝ) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (m : ℕ) :
    functionSpaceCov A (richardsonG ω A) A⁻¹ m = A * (richardsonG ω A) ^ (2 * m) := by
  have hAsymm : Aᵀ = A := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hA.isHermitian.eq
  have hGsymm : (richardsonG ω A)ᵀ = richardsonG ω A := by
    rw [richardsonG_def, transpose_sub, transpose_one, transpose_smul, hAsymm]
  have hcomm : Commute (richardsonG ω A) A := by
    change richardsonG ω A * A = A * richardsonG ω A
    rw [richardsonG_def, sub_mul, one_mul, smul_mul_assoc, mul_sub, mul_one, mul_smul_comm]
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  rw [functionSpaceCov_def, stationaryCov_def, transpose_pow, hGsymm, hAsymm]
  calc
    A * ((richardsonG ω A) ^ m * A⁻¹ * (richardsonG ω A) ^ m) * A =
        A * (richardsonG ω A) ^ m * A⁻¹ * ((richardsonG ω A) ^ m * A) := by simp only [mul_assoc]
    _ = A * (richardsonG ω A) ^ m * (A⁻¹ * A) * (richardsonG ω A) ^ m := by
      rw [hcomm.pow_left m]; simp only [mul_assoc]
    _ = A * ((richardsonG ω A) ^ m * (richardsonG ω A) ^ m) := by
      rw [nonsing_inv_mul A hAdet, mul_one, mul_assoc]
    _ = A * (richardsonG ω A) ^ (2 * m) := by rw [← pow_add, two_mul]

/-- Non-degenerate `Fin 2` pipeline witness for the squared exponential kernel at nodes
`z = ![0, 1]` with lengthscale `ℓ = 1`, natural prior `naturalInitDist A = N(0, A⁻¹)`, minimax
optimal Richardson step `ω = 1`, contraction `< 1`, nonsingular strong calibration, and
function-space covariance `A * G ^ (2 * m)`. -/
theorem example_kernel_richardson_pipeline_fin2 :
    let z : Fin 2 → ℝ := ![0, 1]
    let A : Matrix (Fin 2) (Fin 2) ℝ := kernelGramMatrix (sqExpKernel 1) z
    let lamMin : ℝ := 1 - Real.exp (-1 / 2)
    let lamMax : ℝ := 1 + Real.exp (-1 / 2)
    let ω : ℝ := optimalRichardsonStep lamMin lamMax
    let G : Matrix (Fin 2) (Fin 2) ℝ := richardsonG ω A
    A.PosDef ∧
      A⁻¹.PosDef ∧
      naturalInitDist A = multivariateGaussian 0 A⁻¹ ∧
      IsLeast (spectrum ℝ A) lamMin ∧
      IsGreatest (spectrum ℝ A) lamMax ∧
      ω = 1 ∧
      ‖toEuclideanCLM (𝕜 := ℝ) G‖ < 1 ∧
      IsStronglyCalibratedNonsingular (naturalInitDist A) A
        (fun m b ↦ stationaryIterate G (richardsonF ω b) 0 m)
        (fun m _ ↦ stationaryCov G A⁻¹ m) ∧
      ∀ m : ℕ, functionSpaceCov A G A⁻¹ m = A * G ^ (2 * m) := by
  intro z A lamMin lamMax ω G
  have hz : Function.Injective z := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [z]
  have hA : A.PosDef := posDef_kernelGramMatrix_sqExpKernel one_pos hz
  have hA_inv : A⁻¹.PosDef := posDef_inv_of_posDef hA
  have hA00 : A 0 0 = 1 := by simp [A, z]
  have hA01 : A 0 1 = Real.exp (-1 / 2) := by simp [A, z, sqExpKernel_def]
  have hA10 : A 1 0 = Real.exp (-1 / 2) := by simp [A, z, sqExpKernel_def]
  have hA11 : A 1 1 = 1 := by simp [A, z]
  have hspec_iff : ∀ μ : ℝ, μ ∈ spectrum ℝ A ↔ μ = lamMin ∨ μ = lamMax := fun μ ↦ by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hA00, hA01,
      hA10, hA11, Fin.isValue, one_ne_zero, ↓reduceIte, zero_ne_one, mul_one, mul_zero,
      zero_sub, neg_mul, mul_neg, neg_neg]
    have hfac : (μ - 1) * (μ - 1) - Real.exp (-1 / 2) * Real.exp (-1 / 2) =
        (μ - lamMin) * (μ - lamMax) := by
      dsimp [lamMin, lamMax]
      ring
    rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have hexp_pos : 0 < Real.exp (-1 / 2) := Real.exp_pos _
  have hexp_lt_one : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hle : lamMin ≤ lamMax := by dsimp [lamMin, lamMax]; linarith
  have hmin_pos : 0 < lamMin := by dsimp [lamMin]; linarith
  have hA_min : IsLeast (spectrum ℝ A) lamMin :=
    ⟨(hspec_iff lamMin).mpr (.inl rfl), fun μ hμ ↦ by
      rcases (hspec_iff μ).mp hμ with rfl | rfl <;> linarith⟩
  have hA_max : IsGreatest (spectrum ℝ A) lamMax :=
    ⟨(hspec_iff lamMax).mpr (.inr rfl), fun μ hμ ↦ by
      rcases (hspec_iff μ).mp hμ with rfl | rfl <;> linarith⟩
  have hω : ω = 1 := by
    dsimp [ω, optimalRichardsonStep, lamMin, lamMax]
    norm_num
  have hspec_sub : spectrum ℝ A ⊆ Set.Icc lamMin lamMax := fun μ hμ ↦ ⟨hA_min.2 hμ, hA_max.2 hμ⟩
  have hnorm_lt : ‖toEuclideanCLM (𝕜 := ℝ) G‖ < 1 :=
    l2_opNorm_richardsonG_optimal_lt_one hA hmin_pos hle hspec_sub
  have hG_unit : IsUnit G := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
    dsimp [G]
    rw [hω, richardsonG_def, one_smul]
    simp only [Matrix.sub_apply, Matrix.one_apply, hA00, hA01, hA10, hA11, Fin.isValue,
      one_ne_zero, ↓reduceIte, zero_ne_one, sub_self, zero_sub, zero_mul, neg_mul, mul_neg,
      neg_neg]
    exact neg_ne_zero.mpr (mul_ne_zero hexp_pos.ne' hexp_pos.ne')
  have hstrong : IsStronglyCalibratedNonsingular (naturalInitDist A) A
      (fun m b ↦ stationaryIterate G (richardsonF ω b) 0 m)
      (fun m _ ↦ stationaryCov G A⁻¹ m) := by
    rw [naturalInitDist_def]
    exact isStronglyCalibratedNonsingular_richardson ω A 0 hA_inv hG_unit
  refine ⟨hA, hA_inv, naturalInitDist_def A, hA_min, hA_max, hω, hnorm_lt, hstrong, ?_⟩
  exact fun m ↦ functionSpaceCov_natural_richardson ω hA m

end FunctionSpaceCovariance

end Papers.arxiv_2012_12615
