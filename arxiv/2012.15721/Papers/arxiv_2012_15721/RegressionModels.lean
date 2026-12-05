module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasser Aldaghri, Hessam Mahdavifar, Ahmad
   Beirami, "Coded Machine Unlearning", arXiv:2012.15721 (v1), https://arxiv.org/abs/2012.15721,
   DOI: https://doi.org/10.1109/ACCESS.2021.3090019. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import PaperLib.Statistics.RidgeRegression.Basic

/-!
# Regression Models, RKHS Representer Theorem, and Feature Maps for Coded Machine Unlearning

This module formalizes the regression setup of Section II-A (Eqs. (1)–(8)) and the random
projection and polynomial feature expansions of Section III and Appendix A (Eqs. (14)–(17)) of
`arXiv:2012.15721v1` on canonical `Mathlib` (`RKHS`) and `PaperLib`
(`RKHS.nodalSubspace`, `ProbabilityTheory.ridgeObjective`, `ProbabilityTheory.ridgeEstimate`,
`ProbabilityTheory.olsObjective`, `ProbabilityTheory.multipleOlsEstimate`) carriers under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2012_15721.noisyObservation`: additive-noise regression model
  $y_i = f(x_i) + \epsilon_i$ (Eq. (1)).
* `Papers.arxiv_2012_15721.regularizedEmpiricalLoss`: regularized empirical squared-error loss
  in a real reproducing kernel Hilbert space `RKHS ℝ H X ℝ` (Eq. (2)).
* `Papers.arxiv_2012_15721.representer_minimizer_mem_nodalSubspace`,
  `Papers.arxiv_2012_15721.representer_theorem_exists_weights`,
  `Papers.arxiv_2012_15721.representer_theorem_eval`: finite-sample Representer Theorem (Eq. (4))
  on canonical `RKHS ℝ H X ℝ` and `RKHS.nodalSubspace`.
* `Papers.arxiv_2012_15721.rkhsGramMatrix`, `Papers.arxiv_2012_15721.kernelMatrix`,
  `Papers.arxiv_2012_15721.rkhsKernelRidgeLoss`,
  `Papers.arxiv_2012_15721.regularizedEmpiricalLoss_kernelComb_eq_rkhsKernelRidgeLoss`,
  `Papers.arxiv_2012_15721.kernelRidgeLoss`,
  `Papers.arxiv_2012_15721.kernelComb_apply_sample`,
  `Papers.arxiv_2012_15721.norm_sq_kernelComb_eq_dotProduct_rkhsGramMatrix`:
  RKHS Gram matrix evaluation, norm-squared identity, RKHS-norm kernel ridge loss, and $L_2$
  kernel ridge regression loss (Eqs. (5)–(6)).
* `Papers.arxiv_2012_15721.randomProjectedFeatureMatrix`,
  `Papers.arxiv_2012_15721.cosineProjectedFeatureMatrix`,
  `Papers.arxiv_2012_15721.randomProjectedPredictor`,
  `Papers.arxiv_2012_15721.hadamardPowMatrix`,
  `Papers.arxiv_2012_15721.polyFeatureMatrix`:
  random feature projections and elementwise degree-$c$ polynomial feature expansions
  (Eqs. (7)–(8), (14)–(17)).
* `Papers.arxiv_2012_15721.ridgeLoss`,
  `Papers.arxiv_2012_15721.IsStrictlyConvexRidge`,
  `Papers.arxiv_2012_15721.isMinOn_ridgeObjective_iff_eq_ridgeEstimate_of_strictlyConvex`,
  `Papers.arxiv_2012_15721.existsUnique_isMinOn_ridgeObjective`,
  `Papers.arxiv_2012_15721.isMinOn_ridgeLoss_iff_eq_ridgeEstimate`,
  `Papers.arxiv_2012_15721.existsUnique_isMinOn_ridgeLoss`:
  sample-normalized ridge loss and unified strict-convexity global minimizer uniqueness covering
  both ridge regression ($\alpha > 0$) and full-column-rank ordinary least squares ($\alpha = 0$).

## Source correspondence

* `Unlearning.tex`, Section II-A (`\label{problem_protocol}`,
  lines 429–464): noisy regression model Eq. (1), regularized empirical loss Eq. (2), optimal
  predictor Eq. (3), Representer Theorem Eq. (4),
  kernel matrix model Eqs. (5)–(6), and random feature projection model Eqs. (7)–(8).
* `Unlearning.tex`, Section III & Appendix A (lines 621–625,
  710–714, 759–763): cosine random projections Eqs. (14)–(15) and elementwise polynomial feature
  matrices Eqs. (16)–(17).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_15721

open Matrix BigOperators ProbabilityTheory

/-! ### 1. Noisy Regression Model, Regularized Empirical Loss, and RKHS Representer Theorem -/

/-- Additive-noise regression observation model $y_i = f(x_i) + \epsilon_i$ (Eq. (1)). -/
def noisyObservation {X ι : Type*} (f : X → ℝ) (x : ι → X) (ε : ι → ℝ) (i : ι) : ℝ :=
  f (x i) + ε i

theorem noisyObservation_def {X ι : Type*} (f : X → ℝ) (x : ι → X) (ε : ι → ℝ) :
    noisyObservation f x ε = fun i ↦ f (x i) + ε i := by
  rfl

@[simp, grind =]
theorem noisyObservation_apply {X ι : Type*} (f : X → ℝ) (x : ι → X) (ε : ι → ℝ) (i : ι) :
    noisyObservation f x ε i = f (x i) + ε i := by
  rfl

/-- Regularized empirical squared-error loss in a real reproducing kernel Hilbert space
`RKHS ℝ H X ℝ` (Eq. (2)):
$\ell(X, y; f) = \frac{1}{|\iota|} \sum_{i \in \iota} (y_i - f(x_i))^2 + \Omega(\|f\|_H)$. -/
noncomputable def regularizedEmpiricalLoss {ι X H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ]
    (x : ι → X) (y : ι → ℝ) (Ω : ℝ → ℝ) (f : H) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * (∑ i : ι, (y i - f (x i)) ^ 2) + Ω ‖f‖

theorem regularizedEmpiricalLoss_def {ι X H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ]
    (x : ι → X) (y : ι → ℝ) (Ω : ℝ → ℝ) :
    regularizedEmpiricalLoss (H := H) x y Ω =
      fun f ↦ (1 / (Fintype.card ι : ℝ)) * (∑ i : ι, (y i - f (x i)) ^ 2) + Ω ‖f‖ := by
  rfl

@[simp, grind =]
theorem regularizedEmpiricalLoss_apply {ι X H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ]
    (x : ι → X) (y : ι → ℝ) (Ω : ℝ → ℝ) (f : H) :
    regularizedEmpiricalLoss x y Ω f =
      (1 / (Fintype.card ι : ℝ)) * (∑ i : ι, (y i - f (x i)) ^ 2) + Ω ‖f‖ := by
  rfl

/-- Orthogonal projection of any $f \in H$ onto the finite-dimensional nodal kernel subspace
`RKHS.nodalSubspace H x` preserves all sample evaluations $s(x_i) = f(x_i)$ and satisfies
$\|f\|^2 = \|s\|^2 + \|f - s\|^2$. -/
theorem exists_nodalSubspace_projection {ι X H : Type*} [Finite ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (x : ι → X) (f : H) :
    ∃ s ∈ RKHS.nodalSubspace H x,
      (∀ i : ι, s (x i) = f (x i)) ∧ ‖f‖ ^ 2 = ‖s‖ ^ 2 + ‖f - s‖ ^ 2 := by
  have hfd : FiniteDimensional ℝ (RKHS.nodalSubspace H x) := by
    rw [RKHS.nodalSubspace_def]
    exact FiniteDimensional.span_of_finite ℝ (Set.finite_range fun i ↦ RKHS.kerFun H (x i) 1)
  have _ : CompleteSpace (RKHS.nodalSubspace H x) :=
    FiniteDimensional.completeSpace ℝ (RKHS.nodalSubspace H x)
  let s : H := (RKHS.nodalSubspace H x).starProjection f
  have hs : s ∈ RKHS.nodalSubspace H x :=
    Submodule.starProjection_apply_mem (RKHS.nodalSubspace H x) f
  have hperp : f - s ∈ (RKHS.nodalSubspace H x)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal f
  have hinterp : ∀ i : ι, s (x i) = f (x i) := by
    intro i
    have h0 : @inner ℝ H _ (RKHS.kerFun H (x i) 1) (f - s) = 0 :=
      (Submodule.mem_orthogonal (RKHS.nodalSubspace H x) (f - s)).mp hperp
        (RKHS.kerFun H (x i) 1) (RKHS.kerFun_mem_nodalSubspace x i)
    have hev : @inner ℝ H _ (RKHS.kerFun H (x i) 1) (f - s) = f (x i) - s (x i) := by
      rw [RKHS.kerFun_inner, RKHS.coe_sub, Pi.sub_apply]
      simp
    linarith
  exact ⟨s, hs, hinterp, RKHS.norm_sq_eq_add_norm_sub_sq_of_interpolates hs hinterp⟩

/-- Finite-sample Representer Theorem (subspace form): in any real reproducing kernel Hilbert
space `RKHS ℝ H X ℝ`, when $\Omega$ is strictly increasing on $[0, \infty)$, every global minimizer
$f^*$ of `regularizedEmpiricalLoss x y Ω` lies in `RKHS.nodalSubspace H x`. -/
theorem representer_minimizer_mem_nodalSubspace {ι X H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (x : ι → X) (y : ι → ℝ) {Ω : ℝ → ℝ}
    (hΩ : StrictMonoOn Ω (Set.Ici 0)) {fStar : H}
    (hfStar : IsMinOn (regularizedEmpiricalLoss x y Ω) Set.univ fStar) :
    fStar ∈ RKHS.nodalSubspace H x := by
  by_contra hnot
  rcases exists_nodalSubspace_projection x fStar with ⟨s, hs, hinterp, hpyth⟩
  have hne : fStar - s ≠ 0 := by
    intro h0
    rw [sub_eq_zero] at h0
    exact hnot (h0 ▸ hs)
  have hpos : 0 < ‖fStar - s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hnorm_lt : ‖s‖ < ‖fStar‖ := by
    have hsq : ‖s‖ ^ 2 < ‖fStar‖ ^ 2 := by linarith
    nlinarith [norm_nonneg s, norm_nonneg fStar]
  have hΩ_lt : Ω ‖s‖ < Ω ‖fStar‖ :=
    hΩ (Set.mem_Ici.mpr (norm_nonneg s)) (Set.mem_Ici.mpr (norm_nonneg fStar)) hnorm_lt
  have hloss_lt : regularizedEmpiricalLoss x y Ω s < regularizedEmpiricalLoss x y Ω fStar := by
    simp only [regularizedEmpiricalLoss_apply, hinterp]
    linarith
  have hle : regularizedEmpiricalLoss x y Ω fStar ≤ regularizedEmpiricalLoss x y Ω s :=
    hfStar (Set.mem_univ s)
  linarith

/-- Finite-sample Representer Theorem (weight expansion form, Eq. (4)): every global minimizer $f^*$
of `regularizedEmpiricalLoss x y Ω` with strictly increasing $\Omega$ admits a representation
$f^* = \sum_{i \in \iota} w_i k(\cdot, x_i)$. -/
theorem representer_theorem_exists_weights {ι X H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (x : ι → X) (y : ι → ℝ) {Ω : ℝ → ℝ}
    (hΩ : StrictMonoOn Ω (Set.Ici 0)) {fStar : H}
    (hfStar : IsMinOn (regularizedEmpiricalLoss x y Ω) Set.univ fStar) :
    ∃ w : ι → ℝ, fStar = ∑ i : ι, w i • RKHS.kerFun H (x i) 1 := by
  have hmem := representer_minimizer_mem_nodalSubspace x y hΩ hfStar
  rw [RKHS.nodalSubspace_def, Submodule.mem_span_range_iff_exists_fun] at hmem
  rcases hmem with ⟨w, hw⟩
  exact ⟨w, hw.symm⟩

/-- Pointwise evaluation of a finite kernel expansion $\sum_{i \in \iota} w_i k(\cdot, x_i)$ at any
point $z \in X$. -/
theorem sum_smul_kerFun_apply {ι X H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (x : ι → X) (w : ι → ℝ) (z : X) :
    (∑ i : ι, w i • RKHS.kerFun H (x i) 1) z = ∑ i : ι, w i * RKHS.kernel H z (x i) 1 := by
  have hcoe :
      ((∑ i : ι, w i • RKHS.kerFun H (x i) 1 : H) : X → ℝ) =
        ∑ i : ι, w i • ((RKHS.kerFun H (x i) 1 : H) : X → ℝ) := by
    rw [← RKHS.coeCLM_apply (𝕜 := ℝ), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, RKHS.coeCLM_apply]
  rw [hcoe, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [RKHS.kerFun_apply]

/-- Pointwise Representer Theorem (Eq. (4)): every global minimizer $f^*$ evaluates everywhere as
$f^*(z) = \sum_{i \in \iota} w_i k(z, x_i)$. -/
theorem representer_theorem_eval {ι X H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (x : ι → X) (y : ι → ℝ) {Ω : ℝ → ℝ}
    (hΩ : StrictMonoOn Ω (Set.Ici 0)) {fStar : H}
    (hfStar : IsMinOn (regularizedEmpiricalLoss x y Ω) Set.univ fStar) :
    ∃ w : ι → ℝ, ∀ z : X, fStar z = ∑ i : ι, w i * RKHS.kernel H z (x i) 1 := by
  rcases representer_theorem_exists_weights x y hΩ hfStar with ⟨w, rfl⟩
  exact ⟨w, sum_smul_kerFun_apply x w⟩

/-- Empirical Gram (kernel) matrix $K_{i,j} = k(x_i, x_j)$ of an explicit scalar kernel
$k : X \times X \to \mathbb{R}$ evaluated on samples $x : \iota \to X$. -/
def kernelMatrix {X ι : Type*} (k : X → X → ℝ) (x : ι → X) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ k (x i) (x j)

theorem kernelMatrix_def {X ι : Type*} (k : X → X → ℝ) (x : ι → X) :
    kernelMatrix k x = Matrix.of fun i j ↦ k (x i) (x j) := by
  rfl

@[simp, grind =]
theorem kernelMatrix_apply {X ι : Type*} (k : X → X → ℝ) (x : ι → X) (i j : ι) :
    kernelMatrix k x i j = k (x i) (x j) := by
  rfl

/-- Canonical RKHS Gram matrix $K_{i,j} = k_H(x_i, x_j)(1)$ associated with a real reproducing
kernel Hilbert space `RKHS ℝ H X ℝ` on sample points $x : \iota \to X$ (Eq. (5)). -/
noncomputable def rkhsGramMatrix {ι X : Type*} (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (x : ι → X) : Matrix ι ι ℝ :=
  kernelMatrix (fun a b ↦ RKHS.kernel H a b 1) x

theorem rkhsGramMatrix_def {ι X : Type*} (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (x : ι → X) :
    rkhsGramMatrix H x = Matrix.of fun i j ↦ RKHS.kernel H (x i) (x j) 1 := by
  rfl

@[simp, grind =]
theorem rkhsGramMatrix_apply {ι X : Type*} (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (x : ι → X) (i j : ι) :
    rkhsGramMatrix H x i j = RKHS.kernel H (x i) (x j) 1 := by
  rfl

/-- Evaluating a finite kernel expansion $\sum_j w_j k(\cdot, x_j)$ at sample $x_i$ equals the
$i$-th entry of the Gram matrix-vector product $(K w)_i$ (Eq. (5)). -/
theorem kernelComb_apply_sample {ι X H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (x : ι → X) (w : ι → ℝ) (i : ι) :
    (∑ j : ι, w j • RKHS.kerFun H (x j) 1) (x i) = (rkhsGramMatrix H x *ᵥ w) i := by
  rw [sum_smul_kerFun_apply, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rkhsGramMatrix_apply, mul_comm]

/-- Squared RKHS norm of a finite kernel expansion:
$\|\sum_j w_j k(\cdot, x_j)\|_H^2 = w^\top K w$. -/
theorem norm_sq_kernelComb_eq_dotProduct_rkhsGramMatrix {ι X H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (x : ι → X) (w : ι → ℝ) :
    ‖∑ j : ι, w j • RKHS.kerFun H (x j) 1‖ ^ 2 = w ⬝ᵥ (rkhsGramMatrix H x *ᵥ w) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, RKHS.kerFun_inner, kernelComb_apply_sample]
  simp

/-- RKHS-norm regularized kernel ridge loss obtained by substituting the Representer Theorem
expansion $f = \sum_{j \in \iota} w_j k(\cdot, x_j)$ into Eq. (2) with $\Omega(t) = \lambda t^2$:
$\frac{1}{|\iota|} \sum_{i \in \iota} (y_i - (K w)_i)^2 + \lambda (w^\top K w)$. -/
noncomputable def rkhsKernelRidgeLoss {ι : Type*} [Fintype ι]
    (K : Matrix ι ι ℝ) (y : ι → ℝ) (lam : ℝ) (w : ι → ℝ) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * olsObjective K y w + lam * (w ⬝ᵥ (K *ᵥ w))

theorem rkhsKernelRidgeLoss_def {ι : Type*} [Fintype ι]
    (K : Matrix ι ι ℝ) (y : ι → ℝ) (lam : ℝ) :
    rkhsKernelRidgeLoss K y lam =
      fun w ↦
        (1 / (Fintype.card ι : ℝ)) * (∑ i : ι, (y i - (K *ᵥ w) i) ^ 2) +
          lam * (w ⬝ᵥ (K *ᵥ w)) := by
  rfl

@[simp, grind =]
theorem rkhsKernelRidgeLoss_apply {ι : Type*} [Fintype ι]
    (K : Matrix ι ι ℝ) (y : ι → ℝ) (lam : ℝ) (w : ι → ℝ) :
    rkhsKernelRidgeLoss K y lam w =
      (1 / (Fintype.card ι : ℝ)) * (∑ i : ι, (y i - (K *ᵥ w) i) ^ 2) +
        lam * (w ⬝ᵥ (K *ᵥ w)) := by
  rfl

/-- Exact bridge from Eq. (2) to `rkhsKernelRidgeLoss`: evaluating `regularizedEmpiricalLoss` with
quadratic RKHS-norm penalty $\Omega(t) = \lambda t^2$ on a finite kernel expansion
$f = \sum_j w_j k(\cdot, x_j)$ equals `rkhsKernelRidgeLoss (rkhsGramMatrix H x) y lam w`. -/
theorem regularizedEmpiricalLoss_kernelComb_eq_rkhsKernelRidgeLoss {ι X H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (x : ι → X) (y : ι → ℝ) (lam : ℝ) (w : ι → ℝ) :
    regularizedEmpiricalLoss x y (fun t ↦ lam * t ^ 2)
        (∑ j : ι, w j • RKHS.kerFun H (x j) 1) =
      rkhsKernelRidgeLoss (rkhsGramMatrix H x) y lam w := by
  rw [regularizedEmpiricalLoss_apply, rkhsKernelRidgeLoss_apply,
    norm_sq_kernelComb_eq_dotProduct_rkhsGramMatrix]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [kernelComb_apply_sample]

/-- Finite-dimensional $L_2$-regularized kernel ridge regression loss as written in Eq. (6)
(`Unlearning.tex`, line 452):
$\ell(K, y; w) = \frac{1}{|\iota|} \sum_{i \in \iota} (y_i - (K w)_i)^2 + \lambda (w^\top w)$,
using Euclidean $L_2$ regularization on the coefficient vector $w$. -/
noncomputable def kernelRidgeLoss {ι : Type*} [Fintype ι]
    (K : Matrix ι ι ℝ) (y : ι → ℝ) (lam : ℝ) (w : ι → ℝ) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * olsObjective K y w + lam * (w ⬝ᵥ w)

theorem kernelRidgeLoss_def {ι : Type*} [Fintype ι]
    (K : Matrix ι ι ℝ) (y : ι → ℝ) (lam : ℝ) :
    kernelRidgeLoss K y lam =
      fun w ↦ (1 / (Fintype.card ι : ℝ)) * (∑ i : ι, (y i - (K *ᵥ w) i) ^ 2) + lam * (w ⬝ᵥ w) := by
  rfl

@[simp, grind =]
theorem kernelRidgeLoss_apply {ι : Type*} [Fintype ι]
    (K : Matrix ι ι ℝ) (y : ι → ℝ) (lam : ℝ) (w : ι → ℝ) :
    kernelRidgeLoss K y lam w =
      (1 / (Fintype.card ι : ℝ)) * (∑ i : ι, (y i - (K *ᵥ w) i) ^ 2) + lam * (w ⬝ᵥ w) := by
  rfl

/-- The empirical squared-error data-fit term of `regularizedEmpiricalLoss` on a kernel expansion
$\sum_j w_j k(\cdot, x_j)$ equals the finite-dimensional data-fit term on `rkhsGramMatrix H x`. -/
theorem empiricalFit_kernelComb_eq_olsObjective {ι X H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (x : ι → X) (y : ι → ℝ) (w : ι → ℝ) :
    (1 / (Fintype.card ι : ℝ)) *
        (∑ i : ι, (y i - (∑ j : ι, w j • RKHS.kerFun H (x j) 1) (x i)) ^ 2) =
      (1 / (Fintype.card ι : ℝ)) * olsObjective (rkhsGramMatrix H x) y w := by
  congr 1
  rw [olsObjective_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [kernelComb_apply_sample]

/-! ### 2. Random Feature Projections and Polynomial Feature Expansions -/

/-- Random feature projection matrix $(X_p)_{i,j} = \phi(x_i^\top \theta_j + b_j)$ with activation
function $\phi : \mathbb{R} \to \mathbb{R}$, projection directions
$\theta : \delta \to \kappa \to \mathbb{R}$, and biases $b : \delta \to \mathbb{R}$ (Eqs. (7)–(8)).
-/
def randomProjectedFeatureMatrix {ι κ δ : Type*} [Fintype κ]
    (φ : ℝ → ℝ) (X : Matrix ι κ ℝ) (θ : δ → κ → ℝ) (b : δ → ℝ) : Matrix ι δ ℝ :=
  Matrix.of fun i j ↦ φ ((X i ⬝ᵥ θ j) + b j)

theorem randomProjectedFeatureMatrix_def {ι κ δ : Type*} [Fintype κ]
    (φ : ℝ → ℝ) (X : Matrix ι κ ℝ) (θ : δ → κ → ℝ) (b : δ → ℝ) :
    randomProjectedFeatureMatrix φ X θ b =
      Matrix.of fun i j ↦ φ ((X i ⬝ᵥ θ j) + b j) := by
  rfl

@[simp, grind =]
theorem randomProjectedFeatureMatrix_apply {ι κ δ : Type*} [Fintype κ]
    (φ : ℝ → ℝ) (X : Matrix ι κ ℝ) (θ : δ → κ → ℝ) (b : δ → ℝ) (i : ι) (j : δ) :
    randomProjectedFeatureMatrix φ X θ b i j = φ ((X i ⬝ᵥ θ j) + b j) := by
  rfl

/-- Random Fourier feature projection matrix with cosine activation $\phi = \cos$
(Section III, Eqs. (14)–(15)). -/
noncomputable def cosineProjectedFeatureMatrix {ι κ δ : Type*} [Fintype κ]
    (X : Matrix ι κ ℝ) (θ : δ → κ → ℝ) (b : δ → ℝ) : Matrix ι δ ℝ :=
  randomProjectedFeatureMatrix Real.cos X θ b

theorem cosineProjectedFeatureMatrix_def {ι κ δ : Type*} [Fintype κ]
    (X : Matrix ι κ ℝ) (θ : δ → κ → ℝ) (b : δ → ℝ) :
    cosineProjectedFeatureMatrix X θ b = randomProjectedFeatureMatrix Real.cos X θ b := by
  rfl

@[simp, grind =]
theorem cosineProjectedFeatureMatrix_apply {ι κ δ : Type*} [Fintype κ]
    (X : Matrix ι κ ℝ) (θ : δ → κ → ℝ) (b : δ → ℝ) (i : ι) (j : δ) :
    cosineProjectedFeatureMatrix X θ b i j = Real.cos ((X i ⬝ᵥ θ j) + b j) := by
  rfl

/-- Random feature predictor $\hat{f}(x) = \sum_{j \in \delta} \phi(x^\top \theta_j + b_j) w_j$
(deterministic part of Eq. (7)). -/
def randomProjectedPredictor {κ δ : Type*} [Fintype κ] [Fintype δ]
    (φ : ℝ → ℝ) (θ : δ → κ → ℝ) (b : δ → ℝ) (w : δ → ℝ) (x : κ → ℝ) : ℝ :=
  ∑ j : δ, φ ((x ⬝ᵥ θ j) + b j) * w j

theorem randomProjectedPredictor_def {κ δ : Type*} [Fintype κ] [Fintype δ]
    (φ : ℝ → ℝ) (θ : δ → κ → ℝ) (b : δ → ℝ) (w : δ → ℝ) :
    randomProjectedPredictor φ θ b w =
      fun x ↦ ∑ j : δ, φ ((x ⬝ᵥ θ j) + b j) * w j := by
  rfl

@[simp, grind =]
theorem randomProjectedPredictor_apply {κ δ : Type*} [Fintype κ] [Fintype δ]
    (φ : ℝ → ℝ) (θ : δ → κ → ℝ) (b : δ → ℝ) (w : δ → ℝ) (x : κ → ℝ) :
    randomProjectedPredictor φ θ b w x = ∑ j : δ, φ ((x ⬝ᵥ θ j) + b j) * w j := by
  rfl

/-- Multiplying the random projected feature matrix $X_p$ by $w$ evaluates
`randomProjectedPredictor` on each sample row $X_i$ (Eq. (8)). -/
@[simp, grind =]
theorem randomProjectedFeatureMatrix_mulVec_apply {ι κ δ : Type*} [Fintype κ] [Fintype δ]
    (φ : ℝ → ℝ) (X : Matrix ι κ ℝ) (θ : δ → κ → ℝ) (b : δ → ℝ) (w : δ → ℝ) (i : ι) :
    (randomProjectedFeatureMatrix φ X θ b *ᵥ w) i =
      randomProjectedPredictor φ θ b w (X i) := by
  rfl

/-- Elementwise (Hadamard) $c$-th power $X^{\circ c}$ of a feature matrix $X$. -/
def hadamardPowMatrix {ι κ : Type*} (X : Matrix ι κ ℝ) (c : ℕ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ (X i j) ^ c

theorem hadamardPowMatrix_def {ι κ : Type*} (X : Matrix ι κ ℝ) (c : ℕ) :
    hadamardPowMatrix X c = Matrix.of fun i j ↦ (X i j) ^ c := by
  rfl

@[simp, grind =]
theorem hadamardPowMatrix_apply {ι κ : Type*} (X : Matrix ι κ ℝ) (c : ℕ) (i : ι) (j : κ) :
    hadamardPowMatrix X c i j = (X i j) ^ c := by
  rfl

@[simp]
theorem hadamardPowMatrix_one {ι κ : Type*} (X : Matrix ι κ ℝ) :
    hadamardPowMatrix X 1 = X := by
  ext i j
  simp [hadamardPowMatrix]

theorem hadamardPowMatrix_mul {ι κ : Type*} (X : Matrix ι κ ℝ) (c₁ c₂ : ℕ) :
    hadamardPowMatrix X (c₁ * c₂) = hadamardPowMatrix (hadamardPowMatrix X c₁) c₂ := by
  ext i j
  simp [hadamardPowMatrix, pow_mul]

/-- Polynomial feature expansion matrix $[X, X^{\circ 2}, \dots, X^{\circ \mathrm{deg}}]$ without
cross-feature interaction terms (Eqs. (16)–(17)). -/
def polyFeatureMatrix {ι κ : Type*} (X : Matrix ι κ ℝ) (deg : ℕ) :
    Matrix ι (Fin deg × κ) ℝ :=
  Matrix.of fun i p ↦ (X i p.2) ^ (p.1.val + 1)

theorem polyFeatureMatrix_def {ι κ : Type*} (X : Matrix ι κ ℝ) (deg : ℕ) :
    polyFeatureMatrix X deg = Matrix.of fun i p ↦ (X i p.2) ^ (p.1.val + 1) := by
  rfl

@[simp, grind =]
theorem polyFeatureMatrix_apply {ι κ : Type*} (X : Matrix ι κ ℝ) (deg : ℕ)
    (i : ι) (p : Fin deg × κ) :
    polyFeatureMatrix X deg i p = (X i p.2) ^ (p.1.val + 1) := by
  rfl

theorem polyFeatureMatrix_eq_hadamardPowMatrix {ι κ : Type*} (X : Matrix ι κ ℝ) (deg : ℕ)
    (i : ι) (c : Fin deg) (j : κ) :
    polyFeatureMatrix X deg i (c, j) = hadamardPowMatrix X (c.val + 1) i j := by
  rfl

/-! ### 3. Sample-Normalized Ridge Loss and Unified Strict-Convexity Uniqueness -/

/-- Sample-size normalized ridge regression loss (Eq. (6) generalized to rectangular design matrix):
$\frac{1}{|\iota|} \sum_{i \in \iota} (y_i - (X w)_i)^2 + \lambda (w^\top w)$. -/
noncomputable def ridgeLoss {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (lam : ℝ) (w : κ → ℝ) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * olsObjective X y w + lam * (w ⬝ᵥ w)

theorem ridgeLoss_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (lam : ℝ) :
    ridgeLoss X y lam =
      fun w ↦ (1 / (Fintype.card ι : ℝ)) * (∑ i : ι, (y i - (X *ᵥ w) i) ^ 2) + lam * (w ⬝ᵥ w) := by
  rfl

@[simp, grind =]
theorem ridgeLoss_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (lam : ℝ) (w : κ → ℝ) :
    ridgeLoss X y lam w =
      (1 / (Fintype.card ι : ℝ)) * (∑ i : ι, (y i - (X *ᵥ w) i) ^ 2) + lam * (w ⬝ᵥ w) := by
  rfl

/-- `kernelRidgeLoss` is `ridgeLoss` specialized to a square Gram matrix $K$. -/
theorem kernelRidgeLoss_eq_ridgeLoss {ι : Type*} [Fintype ι]
    (K : Matrix ι ι ℝ) (y : ι → ℝ) (lam : ℝ) (w : ι → ℝ) :
    kernelRidgeLoss K y lam w = ridgeLoss K y lam w := by
  rfl

/-- Over a nonempty sample index type `ι`, `ridgeLoss X y lam` equals $\frac{1}{|\iota|}$ times
the canonical `ProbabilityTheory.ridgeObjective X y ((Fintype.card ι : ℝ) * lam)`. -/
theorem ridgeLoss_eq_inv_card_mul_ridgeObjective {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] (X : Matrix ι κ ℝ) (y : ι → ℝ) (lam : ℝ) (w : κ → ℝ) :
    ridgeLoss X y lam w =
      (1 / (Fintype.card ι : ℝ)) * ridgeObjective X y ((Fintype.card ι : ℝ) * lam) w := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsq : (∑ j : κ, w j ^ 2) = w ⬝ᵥ w := by simp [dotProduct, sq]
  simp only [ridgeLoss_apply, ridgeObjective_apply, hsq]
  rw [mul_add, ← mul_assoc (1 / (Fintype.card ι : ℝ)),
    ← mul_assoc (1 / (Fintype.card ι : ℝ)) (Fintype.card ι : ℝ) lam,
    one_div_mul_cancel hcard, one_mul]

/-- Over a nonempty sample index type `ι`, minimizing `ridgeLoss X y lam` is equivalent to
minimizing `ProbabilityTheory.ridgeObjective X y ((Fintype.card ι : ℝ) * lam)`. -/
theorem isMinOn_ridgeLoss_iff_isMinOn_ridgeObjective {ι κ : Type*}
    [Fintype ι] [Nonempty ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (lam : ℝ) (w₀ : κ → ℝ) :
    IsMinOn (ridgeLoss X y lam) Set.univ w₀ ↔
      IsMinOn (ridgeObjective X y ((Fintype.card ι : ℝ) * lam)) Set.univ w₀ := by
  have hpos : 0 < (1 / (Fintype.card ι : ℝ)) :=
    one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  constructor <;> intro h w hw
  · have hw' := h hw
    change ridgeLoss X y lam w₀ ≤ ridgeLoss X y lam w at hw'
    rw [ridgeLoss_eq_inv_card_mul_ridgeObjective,
      ridgeLoss_eq_inv_card_mul_ridgeObjective] at hw'
    exact le_of_mul_le_mul_left hw' hpos
  · have hw' := h hw
    change ridgeLoss X y lam w₀ ≤ ridgeLoss X y lam w
    rw [ridgeLoss_eq_inv_card_mul_ridgeObjective,
      ridgeLoss_eq_inv_card_mul_ridgeObjective]
    exact mul_le_mul_of_nonneg_left hw' (le_of_lt hpos)

/-- Unified strict convexity condition covering both Tikhonov--ridge regression ($\alpha > 0$ for
any design matrix $X$) and full-column-rank ordinary least squares ($\alpha = 0$ with injective
`X.mulVec`). -/
def IsStrictlyConvexRidge {ι κ : Type*} [Fintype κ] (X : Matrix ι κ ℝ) (α : ℝ) : Prop :=
  0 < α ∨ (α = 0 ∧ Function.Injective X.mulVec)

@[simp, grind =]
theorem isStrictlyConvexRidge_iff {ι κ : Type*} [Fintype κ] (X : Matrix ι κ ℝ) (α : ℝ) :
    IsStrictlyConvexRidge X α ↔ 0 < α ∨ (α = 0 ∧ Function.Injective X.mulVec) := by
  rfl

theorem isStrictlyConvexRidge_of_pos {ι κ : Type*} [Fintype κ]
    (X : Matrix ι κ ℝ) {α : ℝ} (hα : 0 < α) :
    IsStrictlyConvexRidge X α := by
  exact Or.inl hα

theorem isStrictlyConvexRidge_zero_of_injective {ι κ : Type*} [Fintype κ]
    {X : Matrix ι κ ℝ} (hinj : Function.Injective X.mulVec) :
    IsStrictlyConvexRidge X 0 := by
  exact Or.inr ⟨rfl, hinj⟩

theorem IsStrictlyConvexRidge.nonneg {ι κ : Type*} [Fintype κ]
    {X : Matrix ι κ ℝ} {α : ℝ} (h : IsStrictlyConvexRidge X α) :
    0 ≤ α := by
  rcases h with hpos | ⟨rfl, _⟩
  · exact le_of_lt hpos
  · exact le_refl 0

/-- Under `IsStrictlyConvexRidge X α`, the regularized Gram matrix `ridgeMatrix X α` is
invertible (`IsUnit det`). -/
theorem isUnit_det_ridgeMatrix_of_strictlyConvex {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} {α : ℝ} (h : IsStrictlyConvexRidge X α) :
    IsUnit (ridgeMatrix X α).det := by
  rcases h with hpos | ⟨rfl, hinj⟩
  · exact isUnit_det_ridgeMatrix X hpos
  · rw [ridgeMatrix_zero]
    exact (isUnit_det_gramMatrix_iff_injective X).mpr hinj

/-- Under `IsStrictlyConvexRidge X α`, a weight vector $w$ is a global minimizer of
`ProbabilityTheory.ridgeObjective X y α` if and only if
$w = \mathrm{ProbabilityTheory.ridgeEstimate}(X, y, \alpha)$. -/
theorem isMinOn_ridgeObjective_iff_eq_ridgeEstimate_of_strictlyConvex {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} {α : ℝ} (h : IsStrictlyConvexRidge X α) (y : ι → ℝ) (w : κ → ℝ) :
    IsMinOn (ridgeObjective X y α) Set.univ w ↔ w = ridgeEstimate X y α := by
  rcases h with hpos | ⟨rfl, hinj⟩
  · exact isMinOn_ridgeObjective_iff_eq_ridgeEstimate X y hpos w
  · have hunit : IsUnit (gramMatrix X).det :=
      (isUnit_det_gramMatrix_iff_injective X).mpr hinj
    have hfun : ridgeObjective X y 0 = olsObjective X y := by
      ext v
      exact ridgeObjective_zero X y v
    rw [hfun, ridgeEstimate_zero]
    exact isMinOn_olsObjective_iff_eq_multipleOlsEstimate hunit y w

/-- Under `IsStrictlyConvexRidge X α`, `ProbabilityTheory.ridgeObjective X y α` has a unique
global minimizer. -/
theorem existsUnique_isMinOn_ridgeObjective {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    {X : Matrix ι κ ℝ} {α : ℝ} (h : IsStrictlyConvexRidge X α) (y : ι → ℝ) :
    ∃! w : κ → ℝ, IsMinOn (ridgeObjective X y α) Set.univ w := by
  classical
  refine ⟨ridgeEstimate X y α,
    (isMinOn_ridgeObjective_iff_eq_ridgeEstimate_of_strictlyConvex h y _).mpr rfl, ?_⟩
  intro w hw
  exact (isMinOn_ridgeObjective_iff_eq_ridgeEstimate_of_strictlyConvex h y w).mp hw

/-- Over a nonempty sample index type `ι`, `IsStrictlyConvexRidge X lam` implies
`IsStrictlyConvexRidge X ((Fintype.card ι : ℝ) * lam)`. -/
theorem isStrictlyConvexRidge_card_mul {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {X : Matrix ι κ ℝ} {lam : ℝ} (h : IsStrictlyConvexRidge X lam) :
    IsStrictlyConvexRidge X ((Fintype.card ι : ℝ) * lam) := by
  rcases h with hpos | ⟨rfl, hinj⟩
  · exact Or.inl (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hpos)
  · exact Or.inr ⟨mul_zero _, hinj⟩

/-- Over a nonempty sample index type `ι` and under `IsStrictlyConvexRidge X lam`, a weight vector
$w$ is a global minimizer of `ridgeLoss X y lam` if and only if
$w = \mathrm{ProbabilityTheory.ridgeEstimate}(X, y, |\iota| \lambda)$. -/
theorem isMinOn_ridgeLoss_iff_eq_ridgeEstimate {ι κ : Type*}
    [Fintype ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} {lam : ℝ} (h : IsStrictlyConvexRidge X lam)
    (y : ι → ℝ) (w : κ → ℝ) :
    IsMinOn (ridgeLoss X y lam) Set.univ w ↔
      w = ridgeEstimate X y ((Fintype.card ι : ℝ) * lam) := by
  rw [isMinOn_ridgeLoss_iff_isMinOn_ridgeObjective,
    isMinOn_ridgeObjective_iff_eq_ridgeEstimate_of_strictlyConvex
      (isStrictlyConvexRidge_card_mul h)]

/-- Over a nonempty sample index type `ι` and under `IsStrictlyConvexRidge X lam`,
`ridgeLoss X y lam` has a unique global minimizer. -/
theorem existsUnique_isMinOn_ridgeLoss {ι κ : Type*}
    [Fintype ι] [Nonempty ι] [Fintype κ]
    {X : Matrix ι κ ℝ} {lam : ℝ} (h : IsStrictlyConvexRidge X lam) (y : ι → ℝ) :
    ∃! w : κ → ℝ, IsMinOn (ridgeLoss X y lam) Set.univ w := by
  classical
  refine ⟨ridgeEstimate X y ((Fintype.card ι : ℝ) * lam),
    (isMinOn_ridgeLoss_iff_eq_ridgeEstimate h y _).mpr rfl, ?_⟩
  intro w hw
  exact (isMinOn_ridgeLoss_iff_eq_ridgeEstimate h y w).mp hw

end Papers.arxiv_2012_15721
