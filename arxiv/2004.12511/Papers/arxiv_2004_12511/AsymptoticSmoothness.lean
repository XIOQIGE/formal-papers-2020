module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Motamed, "Hierarchical Low-Rank
   Approximation of Regularized Wasserstein Distance", arXiv:2004.12511 (v1),
   https://arxiv.org/abs/2004.12511. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Papers.arxiv_2004_12511.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Asymptotic Smoothness of $L^p$ and Gaussian Gibbs Kernels

This module formalizes Section 3.1 (Definition 2, Assumption A2, and the $L^p$ and Gaussian
kernel asymptotic smoothness analysis) of Mohammad Motamed, *Hierarchical Low-Rank Approximation
of Regularized Wasserstein Distance* (`arXiv:2004.12511v1`), entirely under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2004_12511.IsAsymptoticallySmoothKernelMatrix` and
  `Papers.arxiv_2004_12511.AssumptionA2`: kernel-matrix asymptotic smoothness (Definition 2)
  and the per-coordinate Gibbs kernel smoothness condition (Assumption A2), linked to
  `gibbsKernel` and `weightedGibbsKernel`.
* `Papers.arxiv_2004_12511.lpKernel`, `Papers.arxiv_2004_12511.lpWeightedKernel`,
  `Papers.arxiv_2004_12511.gaussianKernel`, `Papers.arxiv_2004_12511.gaussianWeightedKernel`:
  the $L^p$ and $p = 2$ Gaussian Gibbs and cost-weighted Gibbs kernels.
* `Papers.arxiv_2004_12511.physicistsHermite` and
  `Papers.arxiv_2004_12511.iteratedDeriv_gaussianKernel_eq_physicistsHermite`:
  the physicists' Hermite polynomials and the $m$-th derivative identity for the Gaussian kernel.
* `Papers.arxiv_2004_12511.isAsymptoticallySmoothWith_gaussianKernel`,
  `Papers.arxiv_2004_12511.isAsymptoticallySmoothWith_gaussianWeightedKernel_s_zero`,
  `Papers.arxiv_2004_12511.isAsymptoticallySmoothWith_gaussianWeightedKernel_unit_of_ge`,
  `Papers.arxiv_2004_12511.isAsymptoticallySmoothWith_gaussianWeightedKernel_s_neg_two`:
  Cauchy-estimate asymptotic smoothness bounds for the Gaussian kernels.
* `Papers.arxiv_2004_12511.not_exp_neg_half_sq_le_abs_inv_pow` and
  `Papers.arxiv_2004_12511.not_isAsymptoticallySmoothWith_gaussianWeightedKernel_unit`:
  counterexamples documenting Note 1 in `README.md` (`## Formalization Notes`).
* `Papers.arxiv_2004_12511.isAsymptoticallySmoothWith_lpKernel`,
  `Papers.arxiv_2004_12511.isAsymptoticallySmoothWith_lpWeightedKernel`,
  `Papers.arxiv_2004_12511.assumptionA2_lpCost`:
  asymptotic smoothness of the general $L^p$ kernels for all $p \in [1, \infty)$.

## Source correspondence

* Section 3.1 Definition 2 (Eq. (15)):
  `IsAsymptoticallySmoothKernelMatrix`, extending `Basic.lean`.
* Section 3.1 Assumption A2: `AssumptionA2`, `isAsymptoticallySmoothKernelMatrix_gibbsKernel`,
  `isAsymptoticallySmoothKernelMatrix_weightedGibbsKernel`, `assumptionA2_lpCost`.
* Section 3.1 $L^p$ and $p = 2$ Gaussian kernels (`Fast_Sink.tex`): `lpKernel`,
  `lpWeightedKernel`, `gaussianKernel`, `gaussianWeightedKernel`,
  `iteratedDeriv_gaussianKernel_eq_physicistsHermite`, and the Cauchy-estimate bounds.

## Formalization notes

In `arXiv:2004.12511v1`, Section 3.1 asserts $\exp(-z^2 / 2) \le |z|^{-m}$ for all $z \neq 0$
and $m \in \mathbb{N}$ (refuted at $m = 4, z = 2$ by `not_exp_neg_half_sq_le_abs_inv_pow`) and
claims that $\hat{\kappa}(x, y) = (x - y)^2 \exp(-\lambda (x - y)^2)$ satisfies Definition 2
(Eq. (15)) with $(c_0, \alpha, \beta, s) = (1, 2, 0, 0)$ without restricting $\lambda$ (refuted
at $\lambda = 1 / 8$ by `not_isAsymptoticallySmoothWith_gaussianWeightedKernel_unit`). The
unweighted Gaussian estimate with $(1, 2, 0, 0)$ holds for all $\lambda \ge 0$ via Cauchy's
integral estimate, and the weighted Gaussian kernel satisfies Eq. (15) with
$(9 / (e \lambda), 2, 0, 0)$ for $\lambda > 0$ (hence $(1, 2, 0, 0)$ whenever
$\lambda \ge 9 / e$) and with $(9 / 4, 2, 0, -2)$ uniformly for $\lambda \ge 0$. See
`README.md` (`## Formalization Notes`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2004_12511

section KernelMatricesAndAssumptionA2

/-- A matrix $A \in \mathbb{R}^{\iota \times \kappa}$ is an asymptotically smooth kernel matrix
if $A_{ij} = \kappa(x_i, y_j)$ for an asymptotically smooth kernel $\kappa$ and grids $x, y$. -/
def IsAsymptoticallySmoothKernelMatrix {ι κ : Type*} (A : Matrix ι κ ℝ) : Prop :=
  ∃ (κf : ℝ → ℝ → ℝ) (x : ι → ℝ) (y : κ → ℝ),
    IsAsymptoticallySmooth κf ∧ ∀ i j, A i j = κf (x i) (y j)

/-- Definitional unfolding of `IsAsymptoticallySmoothKernelMatrix`. -/
theorem isAsymptoticallySmoothKernelMatrix_def {ι κ : Type*} (A : Matrix ι κ ℝ) :
    IsAsymptoticallySmoothKernelMatrix A ↔
      ∃ (κf : ℝ → ℝ → ℝ) (x : ι → ℝ) (y : κ → ℝ),
        IsAsymptoticallySmooth κf ∧ ∀ i j, A i j = κf (x i) (y j) := by
  exact Iff.rfl

/-- A family of one-dimensional cost functions $c_k : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$
and regularization parameter $\lambda$ satisfies the Gibbs kernel asymptotic smoothness
condition if for every coordinate $k$, both $\kappa_k(x, y) = \exp(-\lambda c_k(x, y))$ and
$\hat{\kappa}_k(x, y) = c_k(x, y) \exp(-\lambda c_k(x, y))$ are asymptotically smooth. -/
def AssumptionA2 {ι : Type*} (c : ι → ℝ → ℝ → ℝ) (lam : ℝ) : Prop :=
  ∀ k : ι,
    IsAsymptoticallySmooth (fun x y ↦ Real.exp (-(lam * c k x y))) ∧
    IsAsymptoticallySmooth (fun x y ↦ c k x y * Real.exp (-(lam * c k x y)))

/-- Definitional unfolding of `AssumptionA2`. -/
theorem assumptionA2_def {ι : Type*} (c : ι → ℝ → ℝ → ℝ) (lam : ℝ) :
    AssumptionA2 c lam ↔
      ∀ k : ι,
        IsAsymptoticallySmooth (fun x y ↦ Real.exp (-(lam * c k x y))) ∧
        IsAsymptoticallySmooth (fun x y ↦ c k x y * Real.exp (-(lam * c k x y))) := by
  exact Iff.rfl

/-- A Gibbs kernel matrix generated on grids by a cost whose Gibbs kernel is asymptotically smooth
is an asymptotically smooth kernel matrix. -/
theorem isAsymptoticallySmoothKernelMatrix_gibbsKernel {ι κ : Type*}
    {C : Matrix ι κ ℝ} {c : ℝ → ℝ → ℝ} {x : ι → ℝ} {y : κ → ℝ} {lam : ℝ}
    (hC : ∀ i j, C i j = c (x i) (y j))
    (hκ : IsAsymptoticallySmooth (fun s t ↦ Real.exp (-(lam * c s t)))) :
    IsAsymptoticallySmoothKernelMatrix (gibbsKernel C lam) := by
  rw [isAsymptoticallySmoothKernelMatrix_def]
  exact ⟨fun s t ↦ Real.exp (-(lam * c s t)), x, y, hκ, fun i j ↦ by
    rw [gibbsKernel_apply, hC i j]⟩

/-- A cost-weighted Gibbs kernel matrix generated on grids by a cost whose weighted Gibbs kernel
is asymptotically smooth is an asymptotically smooth kernel matrix. -/
theorem isAsymptoticallySmoothKernelMatrix_weightedGibbsKernel {ι κ : Type*}
    {C : Matrix ι κ ℝ} {c : ℝ → ℝ → ℝ} {x : ι → ℝ} {y : κ → ℝ} {lam : ℝ}
    (hC : ∀ i j, C i j = c (x i) (y j))
    (hκ : IsAsymptoticallySmooth (fun s t ↦ c s t * Real.exp (-(lam * c s t)))) :
    IsAsymptoticallySmoothKernelMatrix (weightedGibbsKernel C lam) := by
  rw [isAsymptoticallySmoothKernelMatrix_def]
  exact ⟨fun s t ↦ c s t * Real.exp (-(lam * c s t)), x, y, hκ, fun i j ↦ by
    rw [weightedGibbsKernel_apply, hC i j, mul_comm]⟩

end KernelMatricesAndAssumptionA2

section KernelDefinitions

/-- The one-dimensional $L^p$ Gibbs kernel $\kappa_p(x, y) = \exp(-\lambda |x - y|^p)$. -/
noncomputable def lpKernel (lam p : ℝ) (x y : ℝ) : ℝ :=
  Real.exp (-(lam * |x - y| ^ p))

/-- Definitional unfolding of `lpKernel`. -/
theorem lpKernel_def (lam p : ℝ) :
    lpKernel lam p = fun x y ↦ Real.exp (-(lam * |x - y| ^ p)) := by
  rfl

/-- Pointwise evaluation of `lpKernel`. -/
@[simp]
theorem lpKernel_apply (lam p x y : ℝ) :
    lpKernel lam p x y = Real.exp (-(lam * |x - y| ^ p)) := by
  rfl

/-- The one-dimensional cost-weighted $L^p$ Gibbs kernel
$\hat{\kappa}_p(x, y) = |x - y|^p \exp(-\lambda |x - y|^p)$. -/
noncomputable def lpWeightedKernel (lam p : ℝ) (x y : ℝ) : ℝ :=
  |x - y| ^ p * Real.exp (-(lam * |x - y| ^ p))

/-- Definitional unfolding of `lpWeightedKernel`. -/
theorem lpWeightedKernel_def (lam p : ℝ) :
    lpWeightedKernel lam p = fun x y ↦ |x - y| ^ p * Real.exp (-(lam * |x - y| ^ p)) := by
  rfl

/-- Pointwise evaluation of `lpWeightedKernel`. -/
@[simp]
theorem lpWeightedKernel_apply (lam p x y : ℝ) :
    lpWeightedKernel lam p x y = |x - y| ^ p * Real.exp (-(lam * |x - y| ^ p)) := by
  rfl

/-- The one-dimensional Gaussian Gibbs kernel $\kappa(x, y) = \exp(-\lambda (x - y)^2)$. -/
noncomputable def gaussianKernel (lam : ℝ) (x y : ℝ) : ℝ :=
  Real.exp (-(lam * (x - y) ^ 2))

/-- Definitional unfolding of `gaussianKernel`. -/
theorem gaussianKernel_def (lam : ℝ) :
    gaussianKernel lam = fun x y ↦ Real.exp (-(lam * (x - y) ^ 2)) := by
  rfl

/-- Pointwise evaluation of `gaussianKernel`. -/
@[simp]
theorem gaussianKernel_apply (lam x y : ℝ) :
    gaussianKernel lam x y = Real.exp (-(lam * (x - y) ^ 2)) := by
  rfl

/-- The one-dimensional cost-weighted Gaussian Gibbs kernel
$\hat{\kappa}(x, y) = (x - y)^2 \exp(-\lambda (x - y)^2)$. -/
noncomputable def gaussianWeightedKernel (lam : ℝ) (x y : ℝ) : ℝ :=
  (x - y) ^ 2 * Real.exp (-(lam * (x - y) ^ 2))

/-- Definitional unfolding of `gaussianWeightedKernel`. -/
theorem gaussianWeightedKernel_def (lam : ℝ) :
    gaussianWeightedKernel lam = fun x y ↦ (x - y) ^ 2 * Real.exp (-(lam * (x - y) ^ 2)) := by
  rfl

/-- Pointwise evaluation of `gaussianWeightedKernel`. -/
@[simp]
theorem gaussianWeightedKernel_apply (lam x y : ℝ) :
    gaussianWeightedKernel lam x y = (x - y) ^ 2 * Real.exp (-(lam * (x - y) ^ 2)) := by
  rfl

/-- At $p = 2$, the $L^p$ Gibbs kernel coincides with the Gaussian kernel. -/
theorem lpKernel_two (lam : ℝ) : lpKernel lam 2 = gaussianKernel lam := by
  funext x y
  simp [lpKernel_apply, gaussianKernel_apply]

/-- At $p = 2$, the cost-weighted $L^p$ Gibbs kernel coincides with the cost-weighted Gaussian
kernel. -/
theorem lpWeightedKernel_two (lam : ℝ) :
    lpWeightedKernel lam 2 = gaussianWeightedKernel lam := by
  funext x y
  simp [lpWeightedKernel_apply, gaussianWeightedKernel_apply]

end KernelDefinitions

section HermiteIdentity

/-- The physicists' Hermite polynomials $H_m(x)$, defined recursively by $H_0 = 1$ and
$H_{m+1}(x) = 2 x H_m(x) - H_m'(x)$. -/
noncomputable def physicistsHermite : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 =>
      Polynomial.C 2 * Polynomial.X * physicistsHermite n -
        Polynomial.derivative (physicistsHermite n)

private theorem iteratedDeriv_exp_neg_sq (m : ℕ) (u : ℝ) :
    iteratedDeriv m (fun t : ℝ ↦ Real.exp (-(t ^ 2))) u =
      (-1 : ℝ) ^ m * (physicistsHermite m).eval u * Real.exp (-(u ^ 2)) := by
  induction m generalizing u with
  | zero => simp [physicistsHermite]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv m (fun t : ℝ ↦ Real.exp (-(t ^ 2))) =
        fun t : ℝ ↦ (-1 : ℝ) ^ m * (physicistsHermite m).eval t * Real.exp (-(t ^ 2)) :=
      funext ih
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ ↦ (-1 : ℝ) ^ m * (physicistsHermite m).eval t)
        ((-1 : ℝ) ^ m * (physicistsHermite m).derivative.eval u) u :=
      (Polynomial.hasDerivAt (physicistsHermite m) u).const_mul ((-1 : ℝ) ^ m)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2)))
        (Real.exp (-(u ^ 2)) * (-(2 * u))) u := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
        simpa using hasDerivAt_pow 2 u
      exact hsq.neg.exp
    have hprod := h1.mul h2
    have hderiv :
        deriv (fun t : ℝ ↦ (-1 : ℝ) ^ m * (physicistsHermite m).eval t *
          Real.exp (-(t ^ 2))) u =
          (-1 : ℝ) ^ m * (physicistsHermite m).derivative.eval u * Real.exp (-(u ^ 2)) +
            (-1 : ℝ) ^ m * (physicistsHermite m).eval u *
              (Real.exp (-(u ^ 2)) * (-(2 * u))) :=
      hprod.deriv
    rw [hderiv, physicistsHermite, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, pow_succ]
    ring

/-- Higher derivatives of the Gaussian kernel in terms of physicists' Hermite polynomials: for
all $\lambda \ge 0$, $m \in \mathbb{N}$, and $x, y \in \mathbb{R}$,
$\partial_x^m \exp(-\lambda (x - y)^2) = (-\sqrt{\lambda})^m H_m(\sqrt{\lambda}(x - y))
\exp(-\lambda (x - y)^2)$. -/
theorem iteratedDeriv_gaussianKernel_eq_physicistsHermite {lam : ℝ} (hlam : 0 ≤ lam)
    (m : ℕ) (x y : ℝ) :
    iteratedDeriv m (fun t ↦ gaussianKernel lam t y) x =
      (-Real.sqrt lam) ^ m *
        Polynomial.aeval (Real.sqrt lam * (x - y)) (physicistsHermite m) *
        Real.exp (-(lam * (x - y) ^ 2)) := by
  let c : ℝ := Real.sqrt lam
  let g : ℝ → ℝ := fun u ↦ Real.exp (-(u ^ 2))
  let h : ℝ → ℝ := fun s ↦ g (c * s)
  have hc_sq : c ^ 2 = lam := Real.sq_sqrt hlam
  have hfun : (fun t ↦ gaussianKernel lam t y) = fun t ↦ h (t - y) := by
    funext t
    simp only [gaussianKernel_apply, h, g]
    congr 2
    rw [mul_pow, hc_sq]
  have hg_smooth : ContDiff ℝ m g := by dsimp only [g]; fun_prop
  have hsub : iteratedDeriv m (fun t ↦ h (t - y)) x = iteratedDeriv m h (x - y) :=
    congr_fun (iteratedDeriv_comp_sub_const (n := m) (f := h) (s := y)) x
  have hmul : iteratedDeriv m h (x - y) = c ^ m * iteratedDeriv m g (c * (x - y)) :=
    congr_fun (iteratedDeriv_comp_const_mul hg_smooth c) (x - y)
  have haeval : Polynomial.aeval (Real.sqrt lam * (x - y)) (physicistsHermite m) =
      (physicistsHermite m).eval (Real.sqrt lam * (x - y)) := by
    rw [Polynomial.aeval_def]
    rfl
  rw [hfun, hsub, hmul, iteratedDeriv_exp_neg_sq m (c * (x - y)), haeval]
  have hpow : c ^ m * (-1 : ℝ) ^ m = (-Real.sqrt lam) ^ m := by
    dsimp only [c]
    rw [← mul_pow]
    congr 1
    ring
  have hexp : (c * (x - y)) ^ 2 = lam * (x - y) ^ 2 := by
    rw [mul_pow, hc_sq]
  rw [hexp]
  dsimp only [c] at hpow ⊢
  linear_combination
    (physicistsHermite m).eval (Real.sqrt lam * (x - y)) *
      Real.exp (-(lam * (x - y) ^ 2)) * hpow

end HermiteIdentity

section HolomorphicCauchyHelpers

private theorem mul_exp_neg_le_exp_neg_one (t : ℝ) : t * Real.exp (-t) ≤ Real.exp (-1) := by
  have h1 : t ≤ Real.exp (t - 1) := by linarith [Real.add_one_le_exp (t - 1)]
  calc
    t * Real.exp (-t) ≤ Real.exp (t - 1) * Real.exp (-t) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp ((t - 1) + (-t)) := (Real.exp_add _ _).symm
    _ = Real.exp (-1) := by ring_nf

private theorem iteratedDeriv_re_comp_ofReal {U : Set ℂ} (hU : IsOpen U) :
    ∀ (n : ℕ) {f : ℂ → ℂ}, DifferentiableOn ℂ f U → ∀ {x : ℝ}, (x : ℂ) ∈ U →
      iteratedDeriv n (fun t : ℝ ↦ (f t).re) x = (iteratedDeriv n f x).re
  | 0, _, _, _, _ => by simp
  | n + 1, f, hf, x, hx => by
    have hnhds : {t : ℝ | (t : ℂ) ∈ U} ∈ nhds x :=
      (hU.preimage Complex.continuous_ofReal).mem_nhds hx
    have hderiv_eq : deriv (fun t : ℝ ↦ (f t).re) =ᶠ[nhds x] fun t : ℝ ↦ (deriv f t).re := by
      filter_upwards [hnhds] with t ht
      exact (hf.differentiableAt (hU.mem_nhds ht)).hasDerivAt.real_of_complex.deriv
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hderiv_eq.iteratedDeriv_eq n]
    exact iteratedDeriv_re_comp_ofReal hU n (hf.deriv hU) hx

private theorem abs_iteratedDeriv_le_of_holomorphic_extension
    {g : ℝ → ℝ} {f : ℂ → ℂ} {x R C : ℝ} (hR : 0 < R)
    (hf : DiffContOnCl ℂ f (Metric.ball (x : ℂ) R))
    (hg : ∀ t : ℝ, |t - x| < R → g t = (f t).re)
    (hC : ∀ w ∈ Metric.sphere (x : ℂ) R, ‖f w‖ ≤ C) (m : ℕ) :
    |iteratedDeriv m g x| ≤ (m.factorial : ℝ) * C / R ^ m := by
  have heq : g =ᶠ[nhds x] fun t : ℝ ↦ (f t).re := by
    filter_upwards [Metric.ball_mem_nhds x hR] with t ht
    exact hg t (by simpa [Real.dist_eq] using ht)
  rw [heq.iteratedDeriv_eq m,
    iteratedDeriv_re_comp_ofReal Metric.isOpen_ball m hf.1 (Metric.mem_ball_self hR)]
  exact (Complex.abs_re_le_norm _).trans
    (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hR hf hC)

private theorem cauchy_bound_eq_smooth_rhs {C ρ d : ℝ} (hd : 0 < d) (m : ℕ) :
    (m.factorial : ℝ) * C / (ρ * d) ^ m =
      C * (m.factorial : ℝ) * ρ⁻¹ ^ m * (m : ℝ) ^ (0 : ℝ) * d ^ (-(m : ℝ) - 0) := by
  rw [Real.rpow_zero, mul_one, sub_zero, Real.rpow_neg hd.le, Real.rpow_natCast, mul_pow,
    div_eq_mul_inv, mul_inv, inv_pow]
  ring

private theorem abs_iteratedDeriv_sub_eq_abs {φ : ℝ → ℝ} (heven : ∀ u, φ (-u) = φ u)
    (m : ℕ) (x y : ℝ) :
    |iteratedDeriv m (fun t ↦ φ (t - y)) x| = |iteratedDeriv m φ (|x - y|)| := by
  rw [congr_fun (iteratedDeriv_comp_sub_const (n := m) (f := φ) (s := y)) x]
  rcases le_or_gt 0 (x - y) with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h]
    have hcomp : iteratedDeriv m φ (x - y) = (-1 : ℝ) ^ m * iteratedDeriv m φ (-(x - y)) := by
      have h1 := iteratedDeriv_comp_neg m φ (x - y)
      rw [show (fun s ↦ φ (-s)) = φ from funext heven] at h1
      simpa using h1
    rw [hcomp, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

private theorem contDiffOn_comp_ofReal_re_of_holomorphic
    {κ : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {f : ℂ → ℂ}
    (hκ : ∀ x y, κ x y = φ (x - y)) (heven : ∀ u, φ (-u) = φ u)
    (hf_diff : DifferentiableOn ℂ f {w : ℂ | 0 < w.re})
    (hre : ∀ t : ℝ, 0 < t → φ t = (f t).re) (y : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ κ t y) {y}ᶜ := by
  have hU_open : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hf_cd_c : ContDiffOn ℂ (⊤ : ℕ∞) f {w : ℂ | 0 < w.re} := hf_diff.contDiffOn hU_open
  have hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℂ ↦ (f w).re) {w : ℂ | 0 < w.re} :=
    Complex.reCLM.contDiff.comp_contDiffOn (hf_cd_c.restrict_scalars ℝ)
  have hφ_pos : ∀ t : ℝ, 0 < t → ContDiffAt ℝ (⊤ : ℕ∞) φ t := by
    intro t ht
    have h_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ (f u).re) t :=
      (hf_cd.contDiffAt (hU_open.mem_nhds (by simpa using ht))).comp t
        Complex.ofRealCLM.contDiff.contDiffAt
    refine h_cd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact hre u hu
  rw [isOpen_compl_singleton.contDiffOn_iff]
  intro t₀ ht₀
  have h_eq : (fun t ↦ κ t y) = fun t ↦ φ (t - y) := funext fun t ↦ hκ t y
  rw [h_eq]
  rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp ht₀) with ht₀_lt | ht₀_gt
  · have hpos : 0 < y - t₀ := sub_pos.mpr ht₀_lt
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun t ↦ φ (y - t)) t₀ :=
      (hφ_pos (y - t₀) hpos).comp t₀ (contDiff_const.sub contDiff_id).contDiffAt
    refine hcd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [← heven (t - y), show -(t - y) = y - t by ring]
  · have hpos : 0 < t₀ - y := sub_pos.mpr ht₀_gt
    exact (hφ_pos (t₀ - y) hpos).comp t₀ (contDiff_id.sub contDiff_const).contDiffAt

end HolomorphicCauchyHelpers

section GaussianAsymptoticSmoothness

private theorem gaussian_sphere_bounds {x y : ℝ} {w : ℂ}
    (hw : w ∈ Metric.sphere (x : ℂ) (|x - y| / 2)) :
    (x - y) ^ 2 / 4 ≤ ((w - (y : ℂ)) ^ 2).re ∧ ‖(w - (y : ℂ)) ^ 2‖ ≤ 9 / 4 * (x - y) ^ 2 := by
  set d : ℝ := x - y
  set a : ℝ := (w - (x : ℂ)).re
  set b : ℝ := (w - (x : ℂ)).im
  have hnorm : ‖w - (x : ℂ)‖ = |d| / 2 := by
    simpa [Metric.mem_sphere, dist_eq_norm, d] using hw
  constructor
  · have hab : a ^ 2 + b ^ 2 = d ^ 2 / 4 := by
      have hsq : ‖w - (x : ℂ)‖ ^ 2 = (|d| / 2) ^ 2 := by rw [hnorm]
      rw [Complex.sq_norm, Complex.normSq_apply] at hsq
      nlinarith [sq_abs d]
    have hre : ((w - (y : ℂ)) ^ 2).re = (a + d) ^ 2 - b ^ 2 := by
      rw [sq, Complex.mul_re]
      simp only [a, b, d, Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
      ring
    rw [hre]
    nlinarith [sq_nonneg (a + d / 2)]
  · have htri : ‖w - (y : ℂ)‖ ≤ 3 / 2 * |d| := by
      have hdecomp : w - (y : ℂ) = (w - (x : ℂ)) + ((d : ℝ) : ℂ) := by
        simp only [d]; push_cast; ring
      calc
        ‖w - (y : ℂ)‖ = ‖(w - (x : ℂ)) + ((d : ℝ) : ℂ)‖ := by rw [hdecomp]
        _ ≤ ‖w - (x : ℂ)‖ + ‖((d : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = 3 / 2 * |d| := by rw [hnorm, Complex.norm_real, Real.norm_eq_abs]; ring
    rw [norm_pow]
    calc
      ‖w - (y : ℂ)‖ ^ 2 ≤ (3 / 2 * |d|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ = 9 / 4 * d ^ 2 := by rw [mul_pow, sq_abs]; ring

private theorem abs_iteratedDeriv_gaussianWeighted_le {lam x y C : ℝ} (hxy : x ≠ y)
    (hC : ∀ w ∈ Metric.sphere (x : ℂ) (|x - y| / 2),
      ‖(w - (y : ℂ)) ^ 2 * Complex.exp (-((lam : ℂ) * (w - (y : ℂ)) ^ 2))‖ ≤ C)
    (m : ℕ) :
    |iteratedDeriv m (fun t ↦ gaussianWeightedKernel lam t y) x| ≤
      (m.factorial : ℝ) * C / (|x - y| / 2) ^ m := by
  have hR : 0 < |x - y| / 2 := by positivity [abs_pos.mpr (sub_ne_zero.mpr hxy)]
  let f : ℂ → ℂ := fun w ↦ (w - (y : ℂ)) ^ 2 * Complex.exp (-((lam : ℂ) * (w - (y : ℂ)) ^ 2))
  have hf_diff : Differentiable ℂ f := by dsimp only [f]; fun_prop
  refine abs_iteratedDeriv_le_of_holomorphic_extension hR
    (hf_diff.differentiableOn.diffContOnCl_ball (Set.subset_univ _)) (fun t _ ↦ ?_) hC m
  dsimp only [f]
  have hval : ((t : ℂ) - (y : ℂ)) ^ 2 * Complex.exp (-((lam : ℂ) * ((t : ℂ) - (y : ℂ)) ^ 2)) =
      (((t - y) ^ 2 * Real.exp (-(lam * (t - y) ^ 2)) : ℝ) : ℂ) := by
    rw [show -((lam : ℂ) * ((t : ℂ) - (y : ℂ)) ^ 2) =
      ((-(lam * (t - y) ^ 2) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
    push_cast
    ring
  rw [gaussianWeightedKernel_apply, hval, Complex.ofReal_re]

/-- The Gaussian Gibbs kernel $\kappa(x, y) = \exp(-\lambda (x - y)^2)$ is asymptotically smooth
with exact constants $(c_0, \alpha, \beta, s) = (1, 2, 0, 0)$ for every $\lambda \ge 0$. -/
theorem isAsymptoticallySmoothWith_gaussianKernel {lam : ℝ} (hlam : 0 ≤ lam) :
    IsAsymptoticallySmoothWith (gaussianKernel lam) 1 2 0 0 := by
  rw [isAsymptoticallySmoothWith_def]
  refine ⟨fun y ↦ ?_, fun x y hxy m _ ↦ ?_⟩
  · have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ gaussianKernel lam t y) := by
      simp_rw [gaussianKernel_apply]
      fun_prop
    exact hcd.contDiffOn
  · have hd : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have hR : 0 < |x - y| / 2 := by positivity
    let f : ℂ → ℂ := fun w ↦ Complex.exp (-((lam : ℂ) * (w - (y : ℂ)) ^ 2))
    have hf_diff : Differentiable ℂ f := by dsimp only [f]; fun_prop
    have hbound := abs_iteratedDeriv_le_of_holomorphic_extension
      (g := fun t ↦ gaussianKernel lam t y) hR
      (hf_diff.differentiableOn.diffContOnCl_ball (Set.subset_univ _))
      (fun t _ ↦ by
        dsimp only [f]
        rw [gaussianKernel_apply, show -((lam : ℂ) * ((t : ℂ) - (y : ℂ)) ^ 2) =
          ((-(lam * (t - y) ^ 2) : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp, Complex.ofReal_re])
      (fun w hw ↦ by
        have hre := (gaussian_sphere_bounds hw).1
        dsimp only [f]
        rw [Complex.norm_exp, show (-((lam : ℂ) * (w - (y : ℂ)) ^ 2)).re =
          -(lam * ((w - (y : ℂ)) ^ 2).re) by simp]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x - y)])) m
    have hrhs := cauchy_bound_eq_smooth_rhs (C := 1) (ρ := (1 / 2 : ℝ)) hd m
    rw [show (1 / 2 : ℝ) * |x - y| = |x - y| / 2 by ring,
      show ((1 / 2 : ℝ)⁻¹) = 2 by norm_num] at hrhs
    exact hbound.trans_eq hrhs

/-- For every $\lambda \ge 0$, the Gaussian Gibbs kernel is asymptotically smooth. -/
theorem isAsymptoticallySmooth_gaussianKernel {lam : ℝ} (hlam : 0 ≤ lam) :
    IsAsymptoticallySmooth (gaussianKernel lam) := by
  rw [isAsymptoticallySmooth_def]
  exact ⟨1, 2, 0, 0, isAsymptoticallySmoothWith_gaussianKernel hlam⟩

/-- For every $\lambda > 0$, the cost-weighted Gaussian Gibbs kernel
$\hat{\kappa}(x, y) = (x - y)^2 \exp(-\lambda (x - y)^2)$ is asymptotically smooth with
constants $(9 / (e \lambda), 2, 0, 0)$. -/
theorem isAsymptoticallySmoothWith_gaussianWeightedKernel_s_zero {lam : ℝ} (hlam : 0 < lam) :
    IsAsymptoticallySmoothWith (gaussianWeightedKernel lam) (9 / (Real.exp 1 * lam)) 2 0 0 := by
  rw [isAsymptoticallySmoothWith_def]
  refine ⟨fun y ↦ ?_, fun x y hxy m _ ↦ ?_⟩
  · have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ gaussianWeightedKernel lam t y) := by
      simp_rw [gaussianWeightedKernel_apply]
      fun_prop
    exact hcd.contDiffOn
  · have hd : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have hbound := abs_iteratedDeriv_gaussianWeighted_le (lam := lam) hxy (fun w hw ↦ by
      obtain ⟨hre, hsq⟩ := gaussian_sphere_bounds hw
      set t : ℝ := lam * ((x - y) ^ 2 / 4)
      have ht_eq : 9 / 4 * (x - y) ^ 2 = (9 / lam) * t := by dsimp only [t]; field_simp [hlam.ne']
      rw [norm_mul, Complex.norm_exp,
        show (-((lam : ℂ) * (w - (y : ℂ)) ^ 2)).re = -(lam * ((w - (y : ℂ)) ^ 2).re) by simp]
      calc
        ‖(w - (y : ℂ)) ^ 2‖ * Real.exp (-(lam * ((w - (y : ℂ)) ^ 2).re))
            ≤ (9 / 4 * (x - y) ^ 2) * Real.exp (-t) :=
          mul_le_mul hsq (Real.exp_le_exp.mpr (by dsimp only [t]; nlinarith))
            (Real.exp_pos _).le (by positivity)
        _ = (9 / lam) * (t * Real.exp (-t)) := by rw [ht_eq]; ring
        _ ≤ (9 / lam) * Real.exp (-1) :=
          mul_le_mul_of_nonneg_left (mul_exp_neg_le_exp_neg_one t) (by positivity)
        _ = 9 / (Real.exp 1 * lam) := by rw [Real.exp_neg]; ring) m
    have hrhs := cauchy_bound_eq_smooth_rhs (C := 9 / (Real.exp 1 * lam)) (ρ := (1 / 2 : ℝ)) hd m
    rw [show (1 / 2 : ℝ) * |x - y| = |x - y| / 2 by ring,
      show ((1 / 2 : ℝ)⁻¹) = 2 by norm_num] at hrhs
    exact hbound.trans_eq hrhs

/-- Whenever $\lambda \ge 9 / e$, the cost-weighted Gaussian Gibbs kernel satisfies the unit
leading constant asymptotic smoothness estimate with $(c_0, \alpha, \beta, s) = (1, 2, 0, 0)$. -/
theorem isAsymptoticallySmoothWith_gaussianWeightedKernel_unit_of_ge {lam : ℝ}
    (hlam : 9 / Real.exp 1 ≤ lam) :
    IsAsymptoticallySmoothWith (gaussianWeightedKernel lam) 1 2 0 0 := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  have hc : 9 / (Real.exp 1 * lam) ≤ 1 := by
    rw [div_le_one (mul_pos (Real.exp_pos 1) hlam_pos)]
    have hmul := mul_le_mul_of_nonneg_left hlam (Real.exp_pos 1).le
    have hsimp : Real.exp 1 * (9 / Real.exp 1) = 9 := by field_simp [(Real.exp_pos 1).ne']
    linarith
  exact (isAsymptoticallySmoothWith_gaussianWeightedKernel_s_zero hlam_pos).mono_const
    (by norm_num : (0 : ℝ) ≤ 2) hc

/-- Uniformly for all $\lambda \ge 0$, the cost-weighted Gaussian Gibbs kernel is asymptotically
smooth with constants $(9 / 4, 2, 0, -2)$. -/
theorem isAsymptoticallySmoothWith_gaussianWeightedKernel_s_neg_two {lam : ℝ} (hlam : 0 ≤ lam) :
    IsAsymptoticallySmoothWith (gaussianWeightedKernel lam) (9 / 4) 2 0 (-2) := by
  rw [isAsymptoticallySmoothWith_def]
  refine ⟨fun y ↦ ?_, fun x y hxy m _ ↦ ?_⟩
  · have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ gaussianWeightedKernel lam t y) := by
      simp_rw [gaussianWeightedKernel_apply]
      fun_prop
    exact hcd.contDiffOn
  · have hd : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have hbound := abs_iteratedDeriv_gaussianWeighted_le (lam := lam) hxy (fun w hw ↦ by
      obtain ⟨hre, hsq⟩ := gaussian_sphere_bounds hw
      rw [norm_mul, Complex.norm_exp,
        show (-((lam : ℂ) * (w - (y : ℂ)) ^ 2)).re = -(lam * ((w - (y : ℂ)) ^ 2).re) by simp]
      have hexp : Real.exp (-(lam * ((w - (y : ℂ)) ^ 2).re)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x - y)])
      calc
        ‖(w - (y : ℂ)) ^ 2‖ * Real.exp (-(lam * ((w - (y : ℂ)) ^ 2).re))
            ≤ (9 / 4 * (x - y) ^ 2) * 1 :=
          mul_le_mul hsq hexp (Real.exp_pos _).le (by positivity)
        _ = 9 / 4 * (x - y) ^ 2 := mul_one _) m
    have hrpow : |x - y| ^ (-(m : ℝ) - (-2 : ℝ)) = |x - y| ^ 2 / |x - y| ^ m := by
      rw [show (-(m : ℝ) - (-2 : ℝ)) = (2 : ℝ) - (m : ℝ) by ring, Real.rpow_sub hd,
        Real.rpow_two, Real.rpow_natCast]
    calc
      |iteratedDeriv m (fun t ↦ gaussianWeightedKernel lam t y) x|
          ≤ (m.factorial : ℝ) * (9 / 4 * (x - y) ^ 2) / (|x - y| / 2) ^ m := hbound
      _ = (9 / 4) * (m.factorial : ℝ) * 2 ^ m * (m : ℝ) ^ (0 : ℝ) *
          (|x - y| ^ 2 / |x - y| ^ m) := by
        rw [Real.rpow_zero, mul_one, ← sq_abs (x - y), div_pow]
        field_simp [hd.ne']
      _ = (9 / 4) * (m.factorial : ℝ) * 2 ^ m * (m : ℝ) ^ (0 : ℝ) *
          |x - y| ^ (-(m : ℝ) - (-2 : ℝ)) := by rw [hrpow]

/-- For every $\lambda \ge 0$, the cost-weighted Gaussian Gibbs kernel is asymptotically
smooth. -/
theorem isAsymptoticallySmooth_gaussianWeightedKernel {lam : ℝ} (hlam : 0 ≤ lam) :
    IsAsymptoticallySmooth (gaussianWeightedKernel lam) := by
  rw [isAsymptoticallySmooth_def]
  exact ⟨9 / 4, 2, 0, -2, isAsymptoticallySmoothWith_gaussianWeightedKernel_s_neg_two hlam⟩

end GaussianAsymptoticSmoothness

section ErratumCounterexamples

/-- Counterexample refuting the universal bound $\exp(-z^2 / 2) \le |z|^{-m}$ for $z \neq 0$ and
$m \ge 1$: at $m = 4$ and $z = 2$, one has $|2|^{-4} = 1 / 16 < e^{-2}$. -/
theorem not_exp_neg_half_sq_le_abs_inv_pow :
    ∃ (m : ℕ) (z : ℝ), 1 ≤ m ∧ z ≠ 0 ∧ |z| ^ (-(m : ℝ)) < Real.exp (-(z ^ 2 / 2)) := by
  refine ⟨4, 2, by norm_num, by norm_num, ?_⟩
  have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp2 : Real.exp 2 < 16 := by
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]; nlinarith [Real.exp_pos 1]
  have hlhs : |(2 : ℝ)| ^ (-((4 : ℕ) : ℝ)) = (16 : ℝ)⁻¹ := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_natCast]
    norm_num
  rw [hlhs, show -((2 : ℝ) ^ 2 / 2) = -(2 : ℝ) by norm_num, Real.exp_neg]
  exact inv_strictAnti₀ (Real.exp_pos 2) hexp2

/-- Counterexample refuting the $\lambda$-independent unit constant estimate
$(c_0, \alpha, \beta, s) = (1, 2, 0, 0)$ for the cost-weighted Gaussian kernel: at
$\lambda = 1 / 8$, the first derivative at $(x, y) = (2, 0)$ equals $2 e^{-1/2} > 1$. -/
theorem not_isAsymptoticallySmoothWith_gaussianWeightedKernel_unit :
    ¬ IsAsymptoticallySmoothWith (gaussianWeightedKernel (1 / 8)) 1 2 0 0 := by
  intro h
  have h1 := h.iteratedDeriv_le (x := 2) (y := 0) (by norm_num) (m := 1) (le_refl 1)
  have hderiv :
      HasDerivAt (fun t : ℝ ↦ gaussianWeightedKernel (1 / 8) t 0)
        (2 * Real.exp (-(1 / 2 : ℝ))) 2 := by
    have hfun : (fun t : ℝ ↦ gaussianWeightedKernel (1 / 8) t 0) =
        fun t : ℝ ↦ t ^ 2 * Real.exp (-(1 / 8 * t ^ 2)) := by
      funext t; simp [gaussianWeightedKernel_apply]
    rw [hfun]
    have hsq := hasDerivAt_pow 2 (2 : ℝ)
    convert hsq.mul ((hsq.const_mul (1 / 8 : ℝ)).neg.exp) using 1
    simp only [Pi.neg_apply]
    ring_nf
  rw [iteratedDeriv_one, hderiv.deriv, abs_of_pos (by positivity)] at h1
  have hrhs :
      (1 : ℝ) * ((1 : ℕ).factorial : ℝ) * 2 ^ 1 * ((1 : ℕ) : ℝ) ^ (0 : ℝ) *
        |(2 : ℝ) - 0| ^ (-((1 : ℕ) : ℝ) - 0) = 1 := by
    rw [Nat.factorial_one, Real.rpow_zero, sub_zero, sub_zero,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Nat.cast_one, Real.rpow_one]
    norm_num
  rw [hrhs] at h1
  have hsq_le : (2 * Real.exp (-(1 / 2 : ℝ))) ^ 2 ≤ 1 ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have hsq_eq : (2 * Real.exp (-(1 / 2 : ℝ))) ^ 2 = 4 * (Real.exp 1)⁻¹ := by
    rw [mul_pow, ← Real.exp_nat_mul]; norm_num [Real.exp_neg]
  rw [hsq_eq, one_pow] at hsq_le
  have h4le : 4 ≤ Real.exp 1 := by
    have hmul := mul_le_mul_of_nonneg_right hsq_le (Real.exp_pos 1).le
    rwa [mul_assoc, inv_mul_cancel₀ (Real.exp_pos 1).ne', mul_one, one_mul] at hmul
  linarith [Real.exp_one_lt_d9]

end ErratumCounterexamples

section GeneralLpAsymptoticSmoothness

private theorem lp_sin_theta_bounds {p : ℝ} (hp : 1 ≤ p) :
    0 < Real.sin (Real.pi / (4 * p)) ∧ Real.sin (Real.pi / (4 * p)) < 1 := by
  have hp_pos : 0 < p := by linarith
  have hpos : 0 < Real.pi / (4 * p) := div_pos Real.pi_pos (by positivity)
  have hle : Real.pi / (4 * p) ≤ Real.pi / 4 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  have hlt_pi2 : Real.pi / (4 * p) < Real.pi / 2 := lt_of_le_of_lt hle (by linarith [Real.pi_pos])
  refine ⟨Real.sin_pos_of_pos_of_lt_pi hpos (lt_trans hlt_pi2 (by linarith [Real.pi_pos])), ?_⟩
  simpa [Real.sin_pi_div_two] using Real.strictMonoOn_sin
    ⟨by linarith, hlt_pi2.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hlt_pi2

private theorem lp_re_pos_of_mem_closedBall {p d : ℝ} (hp : 1 ≤ p) (hd : 0 < d) {w : ℂ}
    (hw : w ∈ Metric.closedBall (d : ℂ) (Real.sin (Real.pi / (4 * p)) * d)) :
    0 < w.re := by
  have hsin_lt : Real.sin (Real.pi / (4 * p)) < 1 := (lp_sin_theta_bounds hp).2
  have hre : |w.re - d| ≤ Real.sin (Real.pi / (4 * p)) * d := by
    calc
      |w.re - d| = |(w - (d : ℂ)).re| := by simp
      _ ≤ ‖w - (d : ℂ)‖ := Complex.abs_re_le_norm _
      _ ≤ Real.sin (Real.pi / (4 * p)) * d := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  nlinarith [(abs_le.mp hre).1]

private theorem lp_abs_arg_le_of_mem_sphere {p d : ℝ} (hp : 1 ≤ p) (hd : 0 < d) {w : ℂ}
    (hw : w ∈ Metric.sphere (d : ℂ) (Real.sin (Real.pi / (4 * p)) * d)) :
    |w.arg| ≤ Real.pi / (4 * p) := by
  set θ : ℝ := Real.pi / (4 * p)
  have hp_pos : 0 < p := by linarith
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hθ_le : θ ≤ Real.pi / 4 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  have hθ_lt : θ < Real.pi / 2 := lt_of_le_of_lt hθ_le (by linarith [Real.pi_pos])
  have hsin_pos : 0 < Real.sin θ := (lp_sin_theta_bounds hp).1
  have hw_re : 0 < w.re := lp_re_pos_of_mem_closedBall hp hd (Metric.sphere_subset_closedBall hw)
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hw_re; exact lt_irrefl 0 hw_re
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hdist : (w.re - d) ^ 2 + w.im ^ 2 = (Real.sin θ * d) ^ 2 := by
    have h1 : ‖w - (d : ℂ)‖ ^ 2 = (Real.sin θ * d) ^ 2 := by
      rw [show ‖w - (d : ℂ)‖ = Real.sin θ * d by simpa [Metric.mem_sphere, dist_eq_norm] using hw]
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
      sub_zero] at h1
    linarith
  have hw_sq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hsin_sq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have him_sq : w.im ^ 2 ≤ ‖w‖ ^ 2 * Real.sin θ ^ 2 := by
    have hdiff : ‖w‖ ^ 2 * Real.sin θ ^ 2 - w.im ^ 2 =
        (w.re - d * Real.cos θ ^ 2) ^ 2 +
          Real.cos θ ^ 2 * ((Real.sin θ * d) ^ 2 - ((w.re - d) ^ 2 + w.im ^ 2)) := by
      rw [← hw_sq, mul_pow, hsin_sq]
      ring
    rw [hdist, sub_self, mul_zero, add_zero] at hdiff
    nlinarith [sq_nonneg (w.re - d * Real.cos θ ^ 2)]
  have him_abs : |w.im| ≤ ‖w‖ * Real.sin θ := by
    have hsq : |w.im| ^ 2 ≤ (‖w‖ * Real.sin θ) ^ 2 := by rw [sq_abs, mul_pow]; exact him_sq
    nlinarith [sq_nonneg (|w.im| - ‖w‖ * Real.sin θ), abs_nonneg w.im,
      mul_nonneg hnorm_pos.le hsin_pos.le]
  have hsin_arg : |Real.sin w.arg| ≤ Real.sin θ := by
    rw [Complex.sin_arg, abs_div, abs_of_pos hnorm_pos, div_le_iff₀ hnorm_pos]
    linarith
  have harg_mem : w.arg ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have h := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re))
    exact ⟨h.1.le, h.2.le⟩
  obtain ⟨hlow, hhigh⟩ := abs_le.mp hsin_arg
  refine abs_le.mpr ⟨?_,
    (Real.strictMonoOn_sin.le_iff_le harg_mem ⟨by linarith, hθ_lt.le⟩).mp hhigh⟩
  exact (Real.strictMonoOn_sin.le_iff_le ⟨by linarith, by linarith⟩ harg_mem).mp
    (by rwa [Real.sin_neg])

private theorem lp_cpow_norm_and_re {p d : ℝ} (hp : 1 ≤ p) (hd : 0 < d) {w : ℂ}
    (hw : w ∈ Metric.sphere (d : ℂ) (Real.sin (Real.pi / (4 * p)) * d)) :
    ‖w ^ (p : ℂ)‖ = ‖w‖ ^ p ∧ Real.sqrt 2 / 2 * ‖w‖ ^ p ≤ (w ^ (p : ℂ)).re := by
  have hw_re : 0 < w.re := lp_re_pos_of_mem_closedBall hp hd (Metric.sphere_subset_closedBall hw)
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hw_re; exact lt_irrefl 0 hw_re
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hcpow : w ^ (p : ℂ) = Complex.exp (Complex.log w * (p : ℂ)) :=
    Complex.cpow_def_of_ne_zero hw_ne (p : ℂ)
  have hlog_re : (Complex.log w * (p : ℂ)).re = Real.log ‖w‖ * p := by simp [Complex.log_re]
  have hlog_im : (Complex.log w * (p : ℂ)).im = w.arg * p := by simp [Complex.log_im]
  have hp_pos : 0 < p := by linarith
  have habs_mul : |w.arg * p| ≤ Real.pi / 4 := by
    rw [abs_mul, abs_of_pos hp_pos]
    calc
      |w.arg| * p ≤ (Real.pi / (4 * p)) * p :=
        mul_le_mul_of_nonneg_right (lp_abs_arg_le_of_mem_sphere hp hd hw) hp_pos.le
      _ = Real.pi / 4 := by field_simp [hp_pos.ne']
  have hcos_ge : Real.sqrt 2 / 2 ≤ Real.cos (w.arg * p) := by
    rw [← Real.cos_abs (w.arg * p), ← Real.cos_pi_div_four]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, le_trans habs_mul (by linarith [Real.pi_pos])⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ habs_mul
  refine ⟨by rw [hcpow, Complex.norm_exp, hlog_re, Real.rpow_def_of_pos hnorm_pos], ?_⟩
  rw [hcpow, Complex.exp_re, hlog_re, hlog_im, ← Real.rpow_def_of_pos hnorm_pos, mul_comm]
  exact mul_le_mul_of_nonneg_left hcos_ge (Real.rpow_nonneg (norm_nonneg w) p)

private theorem isAsymptoticallySmoothWith_lp_of_holomorphic
    {κ : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {f : ℂ → ℂ} {p C : ℝ} (hp : 1 ≤ p)
    (hκ : ∀ x y, κ x y = φ (x - y)) (heven : ∀ u, φ (-u) = φ u)
    (hf_diff : DifferentiableOn ℂ f {w : ℂ | 0 < w.re})
    (hre : ∀ t : ℝ, 0 < t → φ t = (f t).re)
    (hC : ∀ d : ℝ, 0 < d →
      ∀ w ∈ Metric.sphere (d : ℂ) (Real.sin (Real.pi / (4 * p)) * d), ‖f w‖ ≤ C) :
    IsAsymptoticallySmoothWith κ C (Real.sin (Real.pi / (4 * p)))⁻¹ 0 0 := by
  rw [isAsymptoticallySmoothWith_def]
  refine ⟨fun y ↦ contDiffOn_comp_ofReal_re_of_holomorphic hκ heven hf_diff hre y,
    fun x y hxy m _ ↦ ?_⟩
  set d : ℝ := |x - y|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hxy)
  obtain ⟨hsin_pos, hsin_lt⟩ := lp_sin_theta_bounds hp
  set R : ℝ := Real.sin (Real.pi / (4 * p)) * d
  have hR : 0 < R := mul_pos hsin_pos hd
  have hsym : |iteratedDeriv m (fun t ↦ κ t y) x| = |iteratedDeriv m φ d| := by
    rw [show (fun t ↦ κ t y) = fun t ↦ φ (t - y) from funext fun t ↦ hκ t y]
    exact abs_iteratedDeriv_sub_eq_abs heven m x y
  have hf : DiffContOnCl ℂ f (Metric.ball (d : ℂ) R) :=
    hf_diff.diffContOnCl_ball fun w hw ↦ lp_re_pos_of_mem_closedBall hp hd hw
  have hg : ∀ t : ℝ, |t - d| < R → φ t = (f t).re := fun t ht ↦
    hre t (by
      have hlow : d - Real.sin (Real.pi / (4 * p)) * d < t := by linarith [(abs_lt.mp ht).1]
      nlinarith)
  rw [hsym]
  exact (abs_iteratedDeriv_le_of_holomorphic_extension hR hf hg (hC d hd) m).trans_eq
    (cauchy_bound_eq_smooth_rhs (C := C) (ρ := Real.sin (Real.pi / (4 * p))) hd m)

/-- For every $p \ge 1$ and $\lambda \ge 0$, the $L^p$ Gibbs kernel
$\kappa_p(x, y) = \exp(-\lambda |x - y|^p)$ is asymptotically smooth with constants
$(1, (\sin(\pi / (4 p)))^{-1}, 0, 0)$. -/
theorem isAsymptoticallySmoothWith_lpKernel {lam p : ℝ} (hp : 1 ≤ p) (hlam : 0 ≤ lam) :
    IsAsymptoticallySmoothWith (lpKernel lam p) 1 (Real.sin (Real.pi / (4 * p)))⁻¹ 0 0 := by
  refine isAsymptoticallySmoothWith_lp_of_holomorphic hp
    (φ := fun u ↦ Real.exp (-(lam * |u| ^ p)))
    (f := fun w ↦ Complex.exp (-((lam : ℂ) * w ^ (p : ℂ))))
    (fun _ _ ↦ lpKernel_apply _ _ _ _) (fun u ↦ by simp) ?_ ?_ ?_
  · have hpow : DifferentiableOn ℂ (fun w : ℂ ↦ w ^ (p : ℂ)) {w : ℂ | 0 < w.re} :=
      differentiableOn_id.cpow_const fun w hw ↦ Complex.mem_slitPlane_iff.mpr (Or.inl hw)
    exact ((hpow.const_mul (lam : ℂ)).neg).cexp
  · intro t ht
    rw [abs_of_pos ht, ← Complex.ofReal_cpow ht.le p,
      show -((lam : ℂ) * ((t ^ p : ℝ) : ℂ)) = ((-(lam * t ^ p) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  · intro d hd w hw
    have hre := (lp_cpow_norm_and_re hp hd hw).2
    rw [Complex.norm_exp,
      show (-((lam : ℂ) * w ^ (p : ℂ))).re = -(lam * (w ^ (p : ℂ)).re) by simp]
    have hre_nonneg : 0 ≤ (w ^ (p : ℂ)).re := by
      have h1 : 0 ≤ Real.sqrt 2 / 2 := by positivity
      have h2 : 0 ≤ ‖w‖ ^ p := Real.rpow_nonneg (norm_nonneg w) p
      nlinarith
    exact Real.exp_le_one_iff.mpr (by nlinarith)

/-- For every $p \ge 1$ and $\lambda > 0$, the cost-weighted $L^p$ Gibbs kernel
$\hat{\kappa}_p(x, y) = |x - y|^p \exp(-\lambda |x - y|^p)$ is asymptotically smooth with
constants $(\sqrt{2} / (e \lambda), (\sin(\pi / (4 p)))^{-1}, 0, 0)$. -/
theorem isAsymptoticallySmoothWith_lpWeightedKernel {lam p : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam) :
    IsAsymptoticallySmoothWith (lpWeightedKernel lam p)
      (Real.sqrt 2 / (Real.exp 1 * lam)) (Real.sin (Real.pi / (4 * p)))⁻¹ 0 0 := by
  refine isAsymptoticallySmoothWith_lp_of_holomorphic hp
    (φ := fun u ↦ |u| ^ p * Real.exp (-(lam * |u| ^ p)))
    (f := fun w ↦ w ^ (p : ℂ) * Complex.exp (-((lam : ℂ) * w ^ (p : ℂ))))
    (fun _ _ ↦ lpWeightedKernel_apply _ _ _ _) (fun u ↦ by simp) ?_ ?_ ?_
  · have hpow : DifferentiableOn ℂ (fun w : ℂ ↦ w ^ (p : ℂ)) {w : ℂ | 0 < w.re} :=
      differentiableOn_id.cpow_const fun w hw ↦ Complex.mem_slitPlane_iff.mpr (Or.inl hw)
    exact hpow.mul ((hpow.const_mul (lam : ℂ)).neg).cexp
  · intro t ht
    rw [abs_of_pos ht, ← Complex.ofReal_cpow ht.le p,
      show -((lam : ℂ) * ((t ^ p : ℝ) : ℂ)) = ((-(lam * t ^ p) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  · intro d hd w hw
    obtain ⟨hnorm_eq, hre_ge⟩ := lp_cpow_norm_and_re hp hd hw
    set t : ℝ := lam * (Real.sqrt 2 / 2 * ‖w‖ ^ p)
    have hM_eq : ‖w‖ ^ p = (Real.sqrt 2 / lam) * t := by
      dsimp only [t]
      field_simp [hlam.ne']
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [norm_mul, Complex.norm_exp,
      show (-((lam : ℂ) * w ^ (p : ℂ))).re = -(lam * (w ^ (p : ℂ)).re) by simp, hnorm_eq]
    calc
      ‖w‖ ^ p * Real.exp (-(lam * (w ^ (p : ℂ)).re))
          ≤ ‖w‖ ^ p * Real.exp (-t) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp only [t]; nlinarith))
          (Real.rpow_nonneg (norm_nonneg w) p)
      _ = (Real.sqrt 2 / lam) * (t * Real.exp (-t)) := by rw [hM_eq]; ring
      _ ≤ (Real.sqrt 2 / lam) * Real.exp (-1) :=
        mul_le_mul_of_nonneg_left (mul_exp_neg_le_exp_neg_one t) (by positivity)
      _ = Real.sqrt 2 / (Real.exp 1 * lam) := by rw [Real.exp_neg]; ring

/-- For every $p \ge 1$ and $\lambda \ge 0$, the $L^p$ Gibbs kernel is asymptotically smooth. -/
theorem isAsymptoticallySmooth_lpKernel {lam p : ℝ} (hp : 1 ≤ p) (hlam : 0 ≤ lam) :
    IsAsymptoticallySmooth (lpKernel lam p) := by
  rw [isAsymptoticallySmooth_def]
  exact ⟨1, (Real.sin (Real.pi / (4 * p)))⁻¹, 0, 0,
    isAsymptoticallySmoothWith_lpKernel hp hlam⟩

/-- For every $p \ge 1$ and $\lambda > 0$, the cost-weighted $L^p$ Gibbs kernel is
asymptotically smooth. -/
theorem isAsymptoticallySmooth_lpWeightedKernel {lam p : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam) :
    IsAsymptoticallySmooth (lpWeightedKernel lam p) := by
  rw [isAsymptoticallySmooth_def]
  exact ⟨Real.sqrt 2 / (Real.exp 1 * lam), (Real.sin (Real.pi / (4 * p)))⁻¹, 0, 0,
    isAsymptoticallySmoothWith_lpWeightedKernel hp hlam⟩

/-- Any coordinate family of $L^p$ costs $c_k(x, y) = |x - y|^p$ with $p \ge 1$ and $\lambda > 0$
satisfies the Gibbs kernel asymptotic smoothness assumption. -/
theorem assumptionA2_lpCost {ι : Type*} {lam p : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam) :
    AssumptionA2 (fun (_ : ι) x y ↦ |x - y| ^ p) lam := by
  rw [assumptionA2_def]
  intro _
  constructor
  · simpa only [← lpKernel_def] using isAsymptoticallySmooth_lpKernel hp hlam.le
  · simpa only [← lpWeightedKernel_def] using isAsymptoticallySmooth_lpWeightedKernel hp hlam

end GeneralLpAsymptoticSmoothness

end Papers.arxiv_2004_12511
