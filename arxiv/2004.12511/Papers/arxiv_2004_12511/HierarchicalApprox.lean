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

public import Papers.arxiv_2004_12511.Basic
public import PaperLib.NumericalAnalysis.Approximation.BarycentricLagrange
public import PaperLib.NumericalAnalysis.Approximation.ChebyshevL2
public import TauCeti.Analysis.Matrix.Frobenius
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Algebra.Polynomial.DividedDifference
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Hierarchical Low-Rank Approximation and Accuracy Analysis

This module formalizes Section 3.2.2 (Parts I–III) and Section 3.2.3 (accuracy, global Frobenius
error, and adaptive local rank selection) of Mohammad Motamed, *Hierarchical Low-Rank
Approximation of Regularized Wasserstein Distance* (`arXiv:2004.12511v1`), all under standard
Lean axioms.

## Main declarations

* **Part I (Cluster geometry & admissibility)**: `kernelMatrix`, `clusterMin`, `clusterMax`,
  `clusterDiam`, `clusterDist`, `admissibilityRatio`, `IsAdmissibleBlock`,
  `clusterDist_le_abs_sub_of_separated`, `clusterDist_le_abs_sub_of_admissibilityRatio_lt_two`,
  `clusterDist_le_abs_sub_of_separated_or_admissibilityRatio_lt_two`.
* **Part II (Barycentric Chebyshev low-rank factorization)**: `chebyshevKernelApprox`,
  `chebyshevKernelApprox_eq_eval_interpolate`, `chebyshevKernelApprox_eq_first_barycentric`,
  `leftInterpFactor`, `rightInterpFactor`, `leftInterpFactor_mul_transpose_rightInterpFactor`,
  `rank_leftInterpFactor_mul_transpose_le`, `leftInterpFactor_mul_transpose_mulVec`.
* **Part III (Block partition, $\mathcal{H}$-matrix assembly & matvec)**: `BlockPartition`,
  `quadtreeTwoBlockPartition`, `hMatrix`, `hMatVec`, `hMatVec_eq_mulVec`.
* **Section 3.2.3 (Interpolation error, sharp Chebyshev nodal bound, Frobenius error & adaptive
  rank)**: `exists_iteratedDeriv_eq_zero_of_strictMono_eq_zero_on`,
  `exists_sub_eval_interpolate_eq_nodalPoly_mul_iteratedDeriv`,
  `eval_nodalPoly_chebyshevZeroNode`, `eval_nodalPoly_affineChebyshevZeroNode`,
  `abs_eval_nodalPoly_affineChebyshevZeroNode_le`, `abs_kernel_sub_chebyshevKernelApprox_le`,
  `abs_kernel_sub_hMatrix_le_of_admissible`, `frobenius_norm_sq_sub_hMatrix`,
  `frobenius_norm_sub_hMatrix_le_of_entrywise`, `optimalLocalRank`,
  `mul_pow_le_of_optimalLocalRank`, `optimalLocalRank_le_const_add_mul_log`,
  `frobenius_norm_sub_hMatrix_le_of_optimalLocalRank`.

## Formalization notes

For `arXiv:2004.12511v1` Section 3.2.3 (`Fast_Sink.tex`, lines 1488–1504): (1) the Chebyshev
nodal polynomial bound carries a sharp factor of `2`
(`eval_nodalPoly_affineChebyshevZeroNode_right`, `exists_mem_Icc_abs_nodalPoly_ge_two_mul`,
`exists_asymptoticallySmooth_interpError_gt_paper_bound`, and the repaired bound
`abs_kernel_sub_chebyshevKernelApprox_le`), and (2) the bounding-interval distance estimate
`|x - y| ≥ dist(τ, σ)` requires disjoint bounding intervals or `η < 2` (plus
`clusterMin < clusterMax` for affine Chebyshev interpolation), witnessed by
`exists_interleaved_clusters_abs_sub_lt_clusterDist`. See `README.md` (`## Formalization Notes`).
-/

public section

open scoped Matrix Polynomial Matrix.Norms.Frobenius

namespace Papers.arxiv_2004_12511

/-! ### Part I: 1D kernel matrix, cluster geometry, and admissibility -/

section ClusterGeometry

/-- The one-dimensional kernel matrix $A = [\kappa(x_i, y_j)]$. -/
def kernelMatrix {ι : Type*} (κ : ℝ → ℝ → ℝ) (x y : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ κ (x i) (y j)

/-- Definitional unfolding of `kernelMatrix`. -/
theorem kernelMatrix_def {ι : Type*} (κ : ℝ → ℝ → ℝ) (x y : ι → ℝ) :
    kernelMatrix κ x y = Matrix.of fun i j ↦ κ (x i) (y j) := by
  rfl

/-- Entrywise evaluation of `kernelMatrix`. -/
@[simp]
theorem kernelMatrix_apply {ι : Type*} (κ : ℝ → ℝ → ℝ) (x y : ι → ℝ) (i j : ι) :
    kernelMatrix κ x y i j = κ (x i) (y j) := by
  rfl

/-- The minimum coordinate $\min_{i \in \tau} x_i$ of a nonempty cluster $\tau$. -/
def clusterMin {ι : Type*} (x : ι → ℝ) (τ : Finset ι) (hτ : τ.Nonempty) : ℝ :=
  τ.inf' hτ x

/-- Definitional unfolding of `clusterMin`. -/
theorem clusterMin_def {ι : Type*} (x : ι → ℝ) (τ : Finset ι) (hτ : τ.Nonempty) :
    clusterMin x τ hτ = τ.inf' hτ x := by
  rfl

/-- Every point in $\tau$ is bounded below by `clusterMin`. -/
theorem clusterMin_le {ι : Type*} (x : ι → ℝ) {τ : Finset ι} (hτ : τ.Nonempty)
    {i : ι} (hi : i ∈ τ) : clusterMin x τ hτ ≤ x i := by
  rw [clusterMin_def]
  exact Finset.inf'_le x hi

/-- The minimum coordinate `clusterMin` is attained at some index in $\tau$. -/
theorem exists_eq_clusterMin {ι : Type*} (x : ι → ℝ) {τ : Finset ι} (hτ : τ.Nonempty) :
    ∃ i ∈ τ, x i = clusterMin x τ hτ := by
  rw [clusterMin_def]
  obtain ⟨i, hi, hmin⟩ := Finset.exists_mem_eq_inf' hτ x
  exact ⟨i, hi, hmin.symm⟩

/-- The maximum coordinate $\max_{i \in \tau} x_i$ of a nonempty cluster $\tau$. -/
def clusterMax {ι : Type*} (x : ι → ℝ) (τ : Finset ι) (hτ : τ.Nonempty) : ℝ :=
  τ.sup' hτ x

/-- Definitional unfolding of `clusterMax`. -/
theorem clusterMax_def {ι : Type*} (x : ι → ℝ) (τ : Finset ι) (hτ : τ.Nonempty) :
    clusterMax x τ hτ = τ.sup' hτ x := by
  rfl

/-- Every point in $\tau$ is bounded above by `clusterMax`. -/
theorem le_clusterMax {ι : Type*} (x : ι → ℝ) {τ : Finset ι} (hτ : τ.Nonempty)
    {i : ι} (hi : i ∈ τ) : x i ≤ clusterMax x τ hτ := by
  rw [clusterMax_def]
  exact Finset.le_sup' x hi

/-- The maximum coordinate `clusterMax` is attained at some index in $\tau$. -/
theorem exists_eq_clusterMax {ι : Type*} (x : ι → ℝ) {τ : Finset ι} (hτ : τ.Nonempty) :
    ∃ i ∈ τ, x i = clusterMax x τ hτ := by
  rw [clusterMax_def]
  obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' hτ x
  exact ⟨i, hi, hmax.symm⟩

/-- The cluster minimum is at most the cluster maximum. -/
theorem clusterMin_le_clusterMax {ι : Type*} (x : ι → ℝ) {τ : Finset ι} (hτ : τ.Nonempty) :
    clusterMin x τ hτ ≤ clusterMax x τ hτ := by
  have ⟨i, hi⟩ := hτ
  exact (clusterMin_le x hτ hi).trans (le_clusterMax x hτ hi)

/-- Every coordinate $x_i$ ($i \in \tau$) lies in the cluster bounding interval
$[\min_{k\in\tau} x_k, \max_{k\in\tau} x_k]$. -/
theorem mem_Icc_clusterMin_clusterMax {ι : Type*} (x : ι → ℝ) {τ : Finset ι} (hτ : τ.Nonempty)
    {i : ι} (hi : i ∈ τ) : x i ∈ Set.Icc (clusterMin x τ hτ) (clusterMax x τ hτ) := by
  exact ⟨clusterMin_le x hτ hi, le_clusterMax x hτ hi⟩

/-- The diameter $\mathrm{diam}(\tau) = \max_{i\in\tau} x_i - \min_{i\in\tau} x_i$ of a nonempty
1D cluster. -/
def clusterDiam {ι : Type*} (x : ι → ℝ) (τ : Finset ι) (hτ : τ.Nonempty) : ℝ :=
  clusterMax x τ hτ - clusterMin x τ hτ

/-- Definitional unfolding of `clusterDiam`. -/
theorem clusterDiam_def {ι : Type*} (x : ι → ℝ) (τ : Finset ι) (hτ : τ.Nonempty) :
    clusterDiam x τ hτ = clusterMax x τ hτ - clusterMin x τ hτ := by
  rfl

/-- Cluster diameter is nonnegative. -/
theorem clusterDiam_nonneg {ι : Type*} (x : ι → ℝ) {τ : Finset ι} (hτ : τ.Nonempty) :
    0 ≤ clusterDiam x τ hτ := by
  rw [clusterDiam_def]
  exact sub_nonneg.mpr (clusterMin_le_clusterMax x hτ)

/-- Cluster diameter agrees with $|\max_{i\in\tau} x_i - \min_{i\in\tau} x_i|$. -/
theorem clusterDiam_eq_abs {ι : Type*} (x : ι → ℝ) {τ : Finset ι} (hτ : τ.Nonempty) :
    clusterDiam x τ hτ = |clusterMax x τ hτ - clusterMin x τ hτ| := by
  rw [clusterDiam_def, abs_of_nonneg (sub_nonneg.mpr (clusterMin_le_clusterMax x hτ))]

/-- The cluster separation distance
$\mathrm{dist}(\tau, \sigma) = \min_{i \in \tau, j \in \sigma} |x_i - y_j|$. -/
def clusterDist {ι : Type*} (x y : ι → ℝ) (τ σ : Finset ι)
    (hτ : τ.Nonempty) (hσ : σ.Nonempty) : ℝ :=
  (τ ×ˢ σ).inf' (hτ.product hσ) fun p ↦ |x p.1 - y p.2|

/-- Definitional unfolding of `clusterDist`. -/
theorem clusterDist_def {ι : Type*} (x y : ι → ℝ) (τ σ : Finset ι)
    (hτ : τ.Nonempty) (hσ : σ.Nonempty) :
    clusterDist x y τ σ hτ hσ = (τ ×ˢ σ).inf' (hτ.product hσ) fun p ↦ |x p.1 - y p.2| := by
  rfl

/-- Cluster distance is nonnegative. -/
theorem clusterDist_nonneg {ι : Type*} (x y : ι → ℝ) {τ σ : Finset ι}
    (hτ : τ.Nonempty) (hσ : σ.Nonempty) : 0 ≤ clusterDist x y τ σ hτ hσ := by
  rw [clusterDist_def, Finset.le_inf'_iff]
  intro p _
  exact abs_nonneg _

/-- Cluster distance bounds every pairwise distance $|x_i - y_j|$ ($i \in \tau, j \in \sigma$). -/
theorem clusterDist_le {ι : Type*} (x y : ι → ℝ) {τ σ : Finset ι}
    (hτ : τ.Nonempty) (hσ : σ.Nonempty) {i j : ι} (hi : i ∈ τ) (hj : j ∈ σ) :
    clusterDist x y τ σ hτ hσ ≤ |x i - y j| := by
  rw [clusterDist_def]
  exact Finset.inf'_le (fun p : ι × ι ↦ |x p.1 - y p.2|)
    (show (i, j) ∈ τ ×ˢ σ from Finset.mem_product.mpr ⟨hi, hj⟩)

/-- The admissibility ratio
$\eta(\tau, \sigma) = \mathrm{diam}(\tau) / \mathrm{dist}(\tau, \sigma)$. -/
noncomputable def admissibilityRatio {ι : Type*} (x y : ι → ℝ) (τ σ : Finset ι)
    (hτ : τ.Nonempty) (hσ : σ.Nonempty) : ℝ :=
  clusterDiam x τ hτ / clusterDist x y τ σ hτ hσ

/-- Definitional unfolding of `admissibilityRatio`. -/
theorem admissibilityRatio_def {ι : Type*} (x y : ι → ℝ) (τ σ : Finset ι)
    (hτ : τ.Nonempty) (hσ : σ.Nonempty) :
    admissibilityRatio x y τ σ hτ hσ = clusterDiam x τ hτ / clusterDist x y τ σ hτ hσ := by
  rfl

/-- The admissibility ratio is nonnegative. -/
theorem admissibilityRatio_nonneg {ι : Type*} (x y : ι → ℝ) {τ σ : Finset ι}
    (hτ : τ.Nonempty) (hσ : σ.Nonempty) : 0 ≤ admissibilityRatio x y τ σ hτ hσ := by
  rw [admissibilityRatio_def]
  exact div_nonneg (clusterDiam_nonneg x hτ) (clusterDist_nonneg x y hτ hσ)

/-- A block $\tau \times \sigma$ is $\eta_0$-admissible if its clusters are strictly separated
($\mathrm{dist}(\tau, \sigma) > 0$) and
$\mathrm{diam}(\tau) / \mathrm{dist}(\tau, \sigma) \le \eta_0$. -/
def IsAdmissibleBlock {ι : Type*} (x y : ι → ℝ) (η₀ : ℝ) (τ σ : Finset ι)
    (hτ : τ.Nonempty) (hσ : σ.Nonempty) : Prop :=
  0 < clusterDist x y τ σ hτ hσ ∧ admissibilityRatio x y τ σ hτ hσ ≤ η₀

/-- Definitional unfolding of `IsAdmissibleBlock`. -/
theorem isAdmissibleBlock_def {ι : Type*} (x y : ι → ℝ) (η₀ : ℝ) (τ σ : Finset ι)
    (hτ : τ.Nonempty) (hσ : σ.Nonempty) :
    IsAdmissibleBlock x y η₀ τ σ hτ hσ ↔
      0 < clusterDist x y τ σ hτ hσ ∧ admissibilityRatio x y τ σ hτ hσ ≤ η₀ := by
  exact Iff.rfl

/-- Simp characterization of `IsAdmissibleBlock`. -/
@[simp]
theorem isAdmissibleBlock_iff {ι : Type*} (x y : ι → ℝ) (η₀ : ℝ) (τ σ : Finset ι)
    (hτ : τ.Nonempty) (hσ : σ.Nonempty) :
    IsAdmissibleBlock x y η₀ τ σ hτ hσ ↔
      0 < clusterDist x y τ σ hτ hσ ∧ admissibilityRatio x y τ σ hτ hσ ≤ η₀ := by
  exact Iff.rfl

/-- If the bounding intervals of $\tau$ and $\sigma$ are disjoint (separated), then every pair of
points in the bounding intervals is separated by at least $\mathrm{dist}(\tau, \sigma)$. -/
theorem clusterDist_le_abs_sub_of_separated {ι : Type*} (x y : ι → ℝ) {τ σ : Finset ι}
    (hτ : τ.Nonempty) (hσ : σ.Nonempty)
    (hsep : clusterMax x τ hτ < clusterMin y σ hσ ∨ clusterMax y σ hσ < clusterMin x τ hτ) :
    ∀ a ∈ Set.Icc (clusterMin x τ hτ) (clusterMax x τ hτ),
      ∀ b ∈ Set.Icc (clusterMin y σ hσ) (clusterMax y σ hσ),
        clusterDist x y τ σ hτ hσ ≤ |a - b| := by
  intro a ha b hb
  rcases hsep with hlt | hlt
  · obtain ⟨i, hi, hxi⟩ := exists_eq_clusterMax x hτ
    obtain ⟨j, hj, hyj⟩ := exists_eq_clusterMin y hσ
    have hd : clusterDist x y τ σ hτ hσ ≤ |x i - y j| := clusterDist_le x y hτ hσ hi hj
    rw [hxi, hyj, abs_of_neg (by linarith)] at hd
    rw [abs_of_neg (by linarith [ha.2, hb.1])]
    linarith [ha.2, hb.1]
  · obtain ⟨i, hi, hxi⟩ := exists_eq_clusterMin x hτ
    obtain ⟨j, hj, hyj⟩ := exists_eq_clusterMax y hσ
    have hd : clusterDist x y τ σ hτ hσ ≤ |x i - y j| := clusterDist_le x y hτ hσ hi hj
    rw [hxi, hyj, abs_of_pos (by linarith)] at hd
    rw [abs_of_pos (by linarith [ha.1, hb.2])]
    linarith [ha.1, hb.2]

/-- Even without assuming disjoint bounding intervals, if $\mathrm{dist}(\tau, \sigma) > 0$ and
$\eta(\tau, \sigma) < 2$, then no point $y_j$ ($j \in \sigma$) lies in the bounding interval of
$\tau$, so $|a - y_j| \ge \mathrm{dist}(\tau, \sigma)$ for every $a$ in that interval. -/
theorem clusterDist_le_abs_sub_of_admissibilityRatio_lt_two {ι : Type*} (x y : ι → ℝ)
    {τ σ : Finset ι} (hτ : τ.Nonempty) (hσ : σ.Nonempty)
    (hdist : 0 < clusterDist x y τ σ hτ hσ)
    (hη : admissibilityRatio x y τ σ hτ hσ < 2) :
    ∀ a ∈ Set.Icc (clusterMin x τ hτ) (clusterMax x τ hτ),
      ∀ j ∈ σ, clusterDist x y τ σ hτ hσ ≤ |a - y j| := by
  intro a ha j hj
  obtain ⟨i₁, hi₁, hxi₁⟩ := exists_eq_clusterMin x hτ
  obtain ⟨i₂, hi₂, hxi₂⟩ := exists_eq_clusterMax x hτ
  have hd₁ : clusterDist x y τ σ hτ hσ ≤ |x i₁ - y j| := clusterDist_le x y hτ hσ hi₁ hj
  have hd₂ : clusterDist x y τ σ hτ hσ ≤ |x i₂ - y j| := clusterDist_le x y hτ hσ hi₂ hj
  rw [hxi₁] at hd₁
  rw [hxi₂] at hd₂
  rw [admissibilityRatio_def, div_lt_iff₀ hdist, clusterDiam_def] at hη
  by_cases hleft : y j < clusterMin x τ hτ
  · rw [abs_of_pos (by linarith)] at hd₁
    rw [abs_of_pos (by linarith [ha.1])]
    linarith [ha.1]
  · push Not at hleft
    by_cases hright : clusterMax x τ hτ < y j
    · rw [abs_of_neg (by linarith)] at hd₂
      rw [abs_of_neg (by linarith [ha.2])]
      linarith [ha.2]
    · push Not at hright
      rw [abs_of_nonpos (by linarith)] at hd₁
      rw [abs_of_nonneg (by linarith)] at hd₂
      linarith

/-- Combining the separated-interval and $\eta(\tau, \sigma) < 2$ regimes: if
$\mathrm{dist}(\tau, \sigma) > 0$ and either the bounding intervals of $\tau$ and $\sigma$ are
disjoint or $\eta(\tau, \sigma) < 2$, then $|a - y_j| \ge \mathrm{dist}(\tau, \sigma)$ for every
$a$ in the bounding interval of $\tau$ and every $j \in \sigma$. -/
theorem clusterDist_le_abs_sub_of_separated_or_admissibilityRatio_lt_two {ι : Type*}
    (x y : ι → ℝ) {τ σ : Finset ι} (hτ : τ.Nonempty) (hσ : σ.Nonempty)
    (hdist : 0 < clusterDist x y τ σ hτ hσ)
    (hsep :
      (clusterMax x τ hτ < clusterMin y σ hσ ∨ clusterMax y σ hσ < clusterMin x τ hτ) ∨
        admissibilityRatio x y τ σ hτ hσ < 2) :
    ∀ a ∈ Set.Icc (clusterMin x τ hτ) (clusterMax x τ hτ),
      ∀ j ∈ σ, clusterDist x y τ σ hτ hσ ≤ |a - y j| := by
  rcases hsep with hdisj | hη
  · exact fun a ha j hj ↦
      clusterDist_le_abs_sub_of_separated x y hτ hσ hdisj a ha (y j)
        (mem_Icc_clusterMin_clusterMax y hσ hj)
  · exact clusterDist_le_abs_sub_of_admissibilityRatio_lt_two x y hτ hσ hdist hη

/-- Interleaved-cluster witness showing that `dist(τ, σ) > 0` alone does not guarantee
`|a - y_j| ≥ dist(τ, σ)` on `[min τ, max τ]`: `x = ![0, 2, 4]`, `τ = {0, 2}`, `σ = {1}` has
`dist = 2` and `η = 2`, while `2 ∈ [0, 4]` satisfies `|2 - x 1| = 0 < 2`. -/
theorem exists_interleaved_clusters_abs_sub_lt_clusterDist :
    ∃ (x : Fin 3 → ℝ) (τ σ : Finset (Fin 3)) (hτ : τ.Nonempty) (hσ : σ.Nonempty),
      0 < clusterDist x x τ σ hτ hσ ∧ admissibilityRatio x x τ σ hτ hσ = 2 ∧
      ∃ a ∈ Set.Icc (clusterMin x τ hτ) (clusterMax x τ hτ),
        ∃ j ∈ σ, |a - x j| < clusterDist x x τ σ hτ hσ := by
  refine ⟨![0, 2, 4], {0, 2}, {1}, ⟨0, by decide⟩, ⟨1, by decide⟩,
    ?_, ?_, 2, ?_, 1, by decide, ?_⟩
  · simp [clusterDist]; norm_num
  · simp [admissibilityRatio, clusterDiam, clusterMin, clusterMax, clusterDist]; norm_num
  · simp [clusterMin, clusterMax]; norm_num
  · simp [clusterDist]; norm_num

end ClusterGeometry

/-! ### Part II: Barycentric Lagrange Chebyshev separable low-rank approximation -/

section ChebyshevLowRank

/-- Barycentric Lagrange Chebyshev approximation $\kappa^{(m+1)}(x, y)$ of a 1D kernel $\kappa$
in its first variable using $r = m + 1$ affine Chebyshev roots on $[a, b]$. -/
noncomputable def chebyshevKernelApprox (κ : ℝ → ℝ → ℝ) (a b : ℝ) (m : ℕ) (x y : ℝ) : ℝ :=
  Lagrange.barycentricInterpolate Finset.univ
    (Polynomial.Chebyshev.affineChebyshevZeroNode a b m)
    (Lagrange.barycentricWeight Finset.univ (Polynomial.Chebyshev.affineChebyshevZeroNode a b m))
    (fun k ↦ κ (Polynomial.Chebyshev.affineChebyshevZeroNode a b m k) y) x

/-- Definitional unfolding of `chebyshevKernelApprox`. -/
theorem chebyshevKernelApprox_def (κ : ℝ → ℝ → ℝ) (a b : ℝ) (m : ℕ) (x y : ℝ) :
    chebyshevKernelApprox κ a b m x y =
      Lagrange.barycentricInterpolate Finset.univ
        (Polynomial.Chebyshev.affineChebyshevZeroNode a b m)
        (Lagrange.barycentricWeight Finset.univ
          (Polynomial.Chebyshev.affineChebyshevZeroNode a b m))
        (fun k ↦ κ (Polynomial.Chebyshev.affineChebyshevZeroNode a b m k) y) x := by
  rfl

/-- For $a < b$, `chebyshevKernelApprox` evaluates the unique degree-$\le m$ Chebyshev polynomial
interpolant of $t \mapsto \kappa(t, y)$ on $[a, b]$. -/
theorem chebyshevKernelApprox_eq_eval_interpolate (κ : ℝ → ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (m : ℕ) (x y : ℝ) :
    chebyshevKernelApprox κ a b m x y =
      (Polynomial.Chebyshev.affineChebyshevInterpolant a b hab m
        (fun k ↦ κ (Polynomial.Chebyshev.affineChebyshevZeroNode a b m k) y)).eval x := by
  rw [chebyshevKernelApprox_def, Polynomial.Chebyshev.affineChebyshevInterpolant_def]
  exact Lagrange.barycentricInterpolate_eq_eval_interpolate Finset.univ_nonempty
    (Polynomial.Chebyshev.injective_affineChebyshevZeroNode hab m).injOn _ x

/-- Away from the Chebyshev nodes on $[a, b]$ ($a < b$), `chebyshevKernelApprox` equals the first
barycentric Lagrange formula $\ell(x) \sum_k \frac{w_k}{x - \hat{x}_k} \kappa(\hat{x}_k, y)$. -/
theorem chebyshevKernelApprox_eq_first_barycentric (κ : ℝ → ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (m : ℕ) {x : ℝ}
    (hx : ∀ k : Fin (m + 1), x ≠ Polynomial.Chebyshev.affineChebyshevZeroNode a b m k)
    (y : ℝ) :
    chebyshevKernelApprox κ a b m x y =
      (Lagrange.nodalPoly Finset.univ
          (Polynomial.Chebyshev.affineChebyshevZeroNode a b m)).eval x *
        ∑ k : Fin (m + 1),
          (Lagrange.barycentricWeight Finset.univ
              (Polynomial.Chebyshev.affineChebyshevZeroNode a b m) k /
            (x - Polynomial.Chebyshev.affineChebyshevZeroNode a b m k)) *
            κ (Polynomial.Chebyshev.affineChebyshevZeroNode a b m k) y := by
  rw [chebyshevKernelApprox_def, Lagrange.barycentricInterpolate_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Lagrange.barycentricBasis_eq_eval_basis Finset.univ_nonempty
    (Polynomial.Chebyshev.injective_affineChebyshevZeroNode hab m).injOn (Finset.mem_univ k) x,
    Lagrange.eval_basis_eq_nodalPoly_mul_barycentricWeight_div (Finset.mem_univ k)
      (fun j _ ↦ hx j), mul_assoc]

/-- Left low-rank interpolation factor $L \in \mathbb{R}^{\tau \times (m+1)}$ with entries given
by the barycentric Lagrange basis polynomials evaluated at $x_i$ ($i \in \tau$). -/
noncomputable def leftInterpFactor {ι : Type*} (x : ι → ℝ) (τ : Finset ι)
    (a b : ℝ) (m : ℕ) : Matrix τ (Fin (m + 1)) ℝ :=
  Matrix.of fun i k ↦
    Lagrange.barycentricBasis Finset.univ
      (Polynomial.Chebyshev.affineChebyshevZeroNode a b m)
      (Lagrange.barycentricWeight Finset.univ
        (Polynomial.Chebyshev.affineChebyshevZeroNode a b m))
      k (x i.1)

/-- Definitional unfolding of `leftInterpFactor`. -/
theorem leftInterpFactor_def {ι : Type*} (x : ι → ℝ) (τ : Finset ι) (a b : ℝ) (m : ℕ) :
    leftInterpFactor x τ a b m = Matrix.of fun i k ↦
      Lagrange.barycentricBasis Finset.univ
        (Polynomial.Chebyshev.affineChebyshevZeroNode a b m)
        (Lagrange.barycentricWeight Finset.univ
          (Polynomial.Chebyshev.affineChebyshevZeroNode a b m))
        k (x i.1) := by
  rfl

/-- Entrywise evaluation of `leftInterpFactor`. -/
@[simp]
theorem leftInterpFactor_apply {ι : Type*} (x : ι → ℝ) (τ : Finset ι) (a b : ℝ) (m : ℕ)
    (i : τ) (k : Fin (m + 1)) :
    leftInterpFactor x τ a b m i k =
      Lagrange.barycentricBasis Finset.univ
        (Polynomial.Chebyshev.affineChebyshevZeroNode a b m)
        (Lagrange.barycentricWeight Finset.univ
          (Polynomial.Chebyshev.affineChebyshevZeroNode a b m))
        k (x i.1) := by
  rfl

/-- Right low-rank interpolation factor $R \in \mathbb{R}^{\sigma \times (m+1)}$ with entries
$R_{jk} = \kappa(\hat{x}_k, y_j)$ ($j \in \sigma$). -/
noncomputable def rightInterpFactor {ι : Type*} (κ : ℝ → ℝ → ℝ) (y : ι → ℝ) (σ : Finset ι)
    (a b : ℝ) (m : ℕ) : Matrix σ (Fin (m + 1)) ℝ :=
  Matrix.of fun j k ↦ κ (Polynomial.Chebyshev.affineChebyshevZeroNode a b m k) (y j.1)

/-- Definitional unfolding of `rightInterpFactor`. -/
theorem rightInterpFactor_def {ι : Type*} (κ : ℝ → ℝ → ℝ) (y : ι → ℝ) (σ : Finset ι)
    (a b : ℝ) (m : ℕ) :
    rightInterpFactor κ y σ a b m = Matrix.of fun j k ↦
      κ (Polynomial.Chebyshev.affineChebyshevZeroNode a b m k) (y j.1) := by
  rfl

/-- Entrywise evaluation of `rightInterpFactor`. -/
@[simp]
theorem rightInterpFactor_apply {ι : Type*} (κ : ℝ → ℝ → ℝ) (y : ι → ℝ) (σ : Finset ι)
    (a b : ℝ) (m : ℕ) (j : σ) (k : Fin (m + 1)) :
    rightInterpFactor κ y σ a b m j k =
      κ (Polynomial.Chebyshev.affineChebyshevZeroNode a b m k) (y j.1) := by
  rfl

/-- Exact separable low-rank factorization $L R^\top = [\kappa^{(m+1)}(x_i, y_j)]$. -/
theorem leftInterpFactor_mul_transpose_rightInterpFactor {ι : Type*} (κ : ℝ → ℝ → ℝ)
    (x y : ι → ℝ) (τ σ : Finset ι) (a b : ℝ) (m : ℕ) (i : τ) (j : σ) :
    (leftInterpFactor x τ a b m * (rightInterpFactor κ y σ a b m)ᵀ) i j =
      chebyshevKernelApprox κ a b m (x i.1) (y j.1) := by
  simp [Matrix.mul_apply, chebyshevKernelApprox_def, Lagrange.barycentricInterpolate_apply]

/-- The separable approximation $L R^\top$ has matrix rank at most $r = m + 1$. -/
theorem rank_leftInterpFactor_mul_transpose_le {ι : Type*} (κ : ℝ → ℝ → ℝ)
    (x y : ι → ℝ) (τ σ : Finset ι) (a b : ℝ) (m : ℕ) :
    (leftInterpFactor x τ a b m * (rightInterpFactor κ y σ a b m)ᵀ).rank ≤ m + 1 := by
  calc
    (leftInterpFactor x τ a b m * (rightInterpFactor κ y σ a b m)ᵀ).rank
        ≤ (leftInterpFactor x τ a b m).rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin (m + 1)) := Matrix.rank_le_card_width _
    _ = m + 1 := Fintype.card_fin (m + 1)

/-- Factored matrix-vector product $(L R^\top) w = L (R^\top w)$. -/
theorem leftInterpFactor_mul_transpose_mulVec {ι : Type*} (κ : ℝ → ℝ → ℝ)
    (x y : ι → ℝ) (τ σ : Finset ι) (a b : ℝ) (m : ℕ) (w : σ → ℝ) :
    (leftInterpFactor x τ a b m * (rightInterpFactor κ y σ a b m)ᵀ) *ᵥ w =
      leftInterpFactor x τ a b m *ᵥ ((rightInterpFactor κ y σ a b m)ᵀ *ᵥ w) := by
  exact (Matrix.mulVec_mulVec w (leftInterpFactor x τ a b m)
    (rightInterpFactor κ y σ a b m)ᵀ).symm

end ChebyshevLowRank

/-! ### Part III: Block partition, hierarchical matrix assembly, and block matvec -/

section HierarchicalMatrix

/-- A hierarchical block partition of the square index product $\iota \times \iota$ into pairwise
disjoint nonempty rectangular blocks $\tau \times \sigma$, split into disjoint collections
`admissible` ($P_{\mathrm{admissible}}$) and `inadmissible` ($P_{\mathrm{inadmissible}}$). -/
structure BlockPartition (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Admissible blocks treated by low-rank separable approximation. -/
  admissible : Finset (Finset ι × Finset ι)
  /-- Inadmissible blocks evaluated directly as exact full-rank submatrices. -/
  inadmissible : Finset (Finset ι × Finset ι)
  /-- Admissible and inadmissible block collections are disjoint. -/
  disjoint_adm_inadm : Disjoint admissible inadmissible
  /-- Every block in the partition has a nonempty row cluster. -/
  nonempty_row : ∀ B ∈ admissible ∪ inadmissible, B.1.Nonempty
  /-- Every block in the partition has a nonempty column cluster. -/
  nonempty_col : ∀ B ∈ admissible ∪ inadmissible, B.2.Nonempty
  /-- Distinct blocks cover pairwise disjoint sets of matrix entries. -/
  pairwiseDisjoint :
    Set.PairwiseDisjoint (↑(admissible ∪ inadmissible) : Set (Finset ι × Finset ι))
      (fun B ↦ B.1 ×ˢ B.2)
  /-- The blocks cover every matrix index $(i, j) \in \iota \times \iota$. -/
  biUnion_eq_univ :
    (admissible ∪ inadmissible).biUnion (fun B ↦ B.1 ×ˢ B.2) = Finset.univ

/-- Concrete one-level quadtree `BlockPartition` on `Fin (2 * n)` ($n > 0$), splitting indices
into lower and upper halves with off-diagonal admissible and diagonal inadmissible blocks. -/
def quadtreeTwoBlockPartition (n : ℕ) (hn : 0 < n) : BlockPartition (Fin (2 * n)) :=
  let I₀ : Finset (Fin (2 * n)) := Finset.univ.filter fun i ↦ i.1 < n
  let I₁ : Finset (Fin (2 * n)) := Finset.univ.filter fun i ↦ n ≤ i.1
  have hI₀ : I₀.Nonempty := ⟨⟨0, by omega⟩, by simp [I₀, hn]⟩
  have hI₁ : I₁.Nonempty := ⟨⟨n, by omega⟩, by simp [I₁]⟩
  have hdisjI : Disjoint I₀ I₁ := by
    rw [Finset.disjoint_left]
    intro i hi₀ hi₁
    simp only [I₀, I₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi₀ hi₁
    omega
  have hne : I₀ ≠ I₁ := fun h ↦ by
    obtain ⟨i, hi⟩ := hI₀
    exact Finset.disjoint_left.mp hdisjI hi (h ▸ hi)
  { admissible := {(I₀, I₁), (I₁, I₀)}
    inadmissible := {(I₀, I₀), (I₁, I₁)}
    disjoint_adm_inadm := by
      rw [Finset.disjoint_left]
      intro B hB₁ hB₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB₁ hB₂
      rcases hB₁ with rfl | rfl <;> rcases hB₂ with h | h <;>
        simp only [Prod.mk.injEq] at h
      · exact hne h.2.symm
      · exact hne h.1
      · exact hne h.1.symm
      · exact hne h.2
    nonempty_row := by
      intro B hB
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with (rfl | rfl) | (rfl | rfl) <;> assumption
    nonempty_col := by
      intro B hB
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with (rfl | rfl) | (rfl | rfl) <;> assumption
    pairwiseDisjoint := by
      intro B₁ hB₁ B₂ hB₂ hneB
      simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hB₁ hB₂
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_product] at hp₁ hp₂
      rcases hB₁ with (rfl | rfl) | (rfl | rfl) <;>
        rcases hB₂ with (rfl | rfl) | (rfl | rfl) <;>
        first
        | exact hneB rfl
        | exact Finset.disjoint_left.mp hdisjI hp₁.1 hp₂.1
        | exact Finset.disjoint_left.mp hdisjI hp₂.1 hp₁.1
        | exact Finset.disjoint_left.mp hdisjI hp₁.2 hp₂.2
        | exact Finset.disjoint_left.mp hdisjI hp₂.2 hp₁.2
    biUnion_eq_univ := by
      ext ⟨i, j⟩
      simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_product, Finset.mem_univ, iff_true]
      by_cases hi : i.1 < n <;> by_cases hj : j.1 < n
      · exact ⟨(I₀, I₀), Or.inr (Or.inl rfl), by simp [I₀, hi], by simp [I₀, hj]⟩
      · exact ⟨(I₀, I₁), Or.inl (Or.inl rfl), by simp [I₀, hi], by simp [I₁]; omega⟩
      · exact ⟨(I₁, I₀), Or.inl (Or.inr rfl), by simp [I₁]; omega, by simp [I₀, hj]⟩
      · exact ⟨(I₁, I₁), Or.inr (Or.inr rfl), by simp [I₁]; omega, by simp [I₁]; omega⟩ }

/-- Admissible blocks of `quadtreeTwoBlockPartition`: the two off-diagonal half-blocks. -/
@[simp]
theorem quadtreeTwoBlockPartition_admissible (n : ℕ) (hn : 0 < n) :
    (quadtreeTwoBlockPartition n hn).admissible =
      {(Finset.univ.filter fun i : Fin (2 * n) ↦ i.1 < n,
        Finset.univ.filter fun i : Fin (2 * n) ↦ n ≤ i.1),
       (Finset.univ.filter fun i : Fin (2 * n) ↦ n ≤ i.1,
        Finset.univ.filter fun i : Fin (2 * n) ↦ i.1 < n)} := by
  rfl

/-- The hierarchical matrix $A_{\mathrm{H}}$ associated with a `BlockPartition`, kernel $\kappa$,
point sets $x, y$, and per-block polynomial order `localOrder` (rank $r = \mathrm{order} + 1$):
admissible blocks use `chebyshevKernelApprox` on their row bounding interval, while inadmissible
blocks retain the exact kernel entries $\kappa(x_i, y_j)$. -/
noncomputable def hMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (P : BlockPartition ι)
    (κ : ℝ → ℝ → ℝ) (x y : ι → ℝ) (localOrder : Finset ι × Finset ι → ℕ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    (∑ B ∈ P.admissible.attach,
      if i ∈ B.1.1 ∧ j ∈ B.1.2 then
        chebyshevKernelApprox κ
          (clusterMin x B.1.1 (P.nonempty_row B.1 (Finset.mem_union_left _ B.2)))
          (clusterMax x B.1.1 (P.nonempty_row B.1 (Finset.mem_union_left _ B.2)))
          (localOrder B.1) (x i) (y j)
      else 0) +
    (∑ B ∈ P.inadmissible,
      if i ∈ B.1 ∧ j ∈ B.2 then κ (x i) (y j) else 0)

/-- Definitional unfolding of `hMatrix`. -/
theorem hMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι] (P : BlockPartition ι)
    (κ : ℝ → ℝ → ℝ) (x y : ι → ℝ) (localOrder : Finset ι × Finset ι → ℕ) :
    hMatrix P κ x y localOrder = Matrix.of fun i j ↦
      (∑ B ∈ P.admissible.attach,
        if i ∈ B.1.1 ∧ j ∈ B.1.2 then
          chebyshevKernelApprox κ
            (clusterMin x B.1.1 (P.nonempty_row B.1 (Finset.mem_union_left _ B.2)))
            (clusterMax x B.1.1 (P.nonempty_row B.1 (Finset.mem_union_left _ B.2)))
            (localOrder B.1) (x i) (y j)
        else 0) +
      (∑ B ∈ P.inadmissible,
        if i ∈ B.1 ∧ j ∈ B.2 then κ (x i) (y j) else 0) := by
  rfl

/-- On an admissible block $B \in P_{\mathrm{admissible}}$, `hMatrix` equals the Chebyshev
low-rank kernel approximation on $B$'s row bounding interval. -/
theorem hMatrix_apply_admissible {ι : Type*} [Fintype ι] [DecidableEq ι] (P : BlockPartition ι)
    (κ : ℝ → ℝ → ℝ) (x y : ι → ℝ) (localOrder : Finset ι × Finset ι → ℕ)
    {B : Finset ι × Finset ι} (hB : B ∈ P.admissible) {i j : ι} (hi : i ∈ B.1) (hj : j ∈ B.2) :
    hMatrix P κ x y localOrder i j =
      chebyshevKernelApprox κ
        (clusterMin x B.1 (P.nonempty_row B (Finset.mem_union_left _ hB)))
        (clusterMax x B.1 (P.nonempty_row B (Finset.mem_union_left _ hB)))
        (localOrder B) (x i) (y j) := by
  rw [hMatrix_def, Matrix.of_apply]
  have hijB : (i, j) ∈ B.1 ×ˢ B.2 := Finset.mem_product.mpr ⟨hi, hj⟩
  have h1 :
      (∑ B' ∈ P.admissible.attach,
        if i ∈ B'.1.1 ∧ j ∈ B'.1.2 then
          chebyshevKernelApprox κ
            (clusterMin x B'.1.1 (P.nonempty_row B'.1 (Finset.mem_union_left _ B'.2)))
            (clusterMax x B'.1.1 (P.nonempty_row B'.1 (Finset.mem_union_left _ B'.2)))
            (localOrder B'.1) (x i) (y j)
        else 0) =
      chebyshevKernelApprox κ
        (clusterMin x B.1 (P.nonempty_row B (Finset.mem_union_left _ hB)))
        (clusterMax x B.1 (P.nonempty_row B (Finset.mem_union_left _ hB)))
        (localOrder B) (x i) (y j) := by
    rw [Finset.sum_eq_single ⟨B, hB⟩]
    · simp [hi, hj]
    · intro B' _ hne
      have hne' : B'.1 ≠ B := fun h ↦ hne (Subtype.ext h)
      have hdisj := P.pairwiseDisjoint
        (Finset.mem_coe.mpr (Finset.mem_union_left _ B'.2))
        (Finset.mem_coe.mpr (Finset.mem_union_left _ hB)) hne'
      have hnot : ¬(i ∈ B'.1.1 ∧ j ∈ B'.1.2) := fun h ↦
        Finset.disjoint_left.mp hdisj
          (show (i, j) ∈ B'.1.1 ×ˢ B'.1.2 from Finset.mem_product.mpr h) hijB
      simp [hnot]
    · intro hmem
      exact absurd (Finset.mem_attach _ ⟨B, hB⟩) hmem
  have h2 : (∑ B' ∈ P.inadmissible, if i ∈ B'.1 ∧ j ∈ B'.2 then κ (x i) (y j) else 0) = 0 := by
    refine Finset.sum_eq_zero fun B' hB' ↦ ?_
    have hne : B' ≠ B := fun h ↦
      Finset.disjoint_left.mp P.disjoint_adm_inadm hB (h ▸ hB')
    have hdisj := P.pairwiseDisjoint
      (Finset.mem_coe.mpr (Finset.mem_union_right _ hB'))
      (Finset.mem_coe.mpr (Finset.mem_union_left _ hB)) hne
    have hnot : ¬(i ∈ B'.1 ∧ j ∈ B'.2) := fun h ↦
      Finset.disjoint_left.mp hdisj
        (show (i, j) ∈ B'.1 ×ˢ B'.2 from Finset.mem_product.mpr h) hijB
    simp [hnot]
  rw [h1, h2, add_zero]

/-- On an inadmissible block $B \in P_{\mathrm{inadmissible}}$, `hMatrix` equals the exact kernel
matrix entry $\kappa(x_i, y_j)$. -/
theorem hMatrix_apply_inadmissible {ι : Type*} [Fintype ι] [DecidableEq ι] (P : BlockPartition ι)
    (κ : ℝ → ℝ → ℝ) (x y : ι → ℝ) (localOrder : Finset ι × Finset ι → ℕ)
    {B : Finset ι × Finset ι} (hB : B ∈ P.inadmissible) {i j : ι} (hi : i ∈ B.1) (hj : j ∈ B.2) :
    hMatrix P κ x y localOrder i j = κ (x i) (y j) := by
  rw [hMatrix_def, Matrix.of_apply]
  have hijB : (i, j) ∈ B.1 ×ˢ B.2 := Finset.mem_product.mpr ⟨hi, hj⟩
  have h1 :
      (∑ B' ∈ P.admissible.attach,
        if i ∈ B'.1.1 ∧ j ∈ B'.1.2 then
          chebyshevKernelApprox κ
            (clusterMin x B'.1.1 (P.nonempty_row B'.1 (Finset.mem_union_left _ B'.2)))
            (clusterMax x B'.1.1 (P.nonempty_row B'.1 (Finset.mem_union_left _ B'.2)))
            (localOrder B'.1) (x i) (y j)
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun B' _ ↦ ?_
    have hne : B'.1 ≠ B := fun h ↦
      Finset.disjoint_left.mp P.disjoint_adm_inadm B'.2 (h.symm ▸ hB)
    have hdisj := P.pairwiseDisjoint
      (Finset.mem_coe.mpr (Finset.mem_union_left _ B'.2))
      (Finset.mem_coe.mpr (Finset.mem_union_right _ hB)) hne
    have hnot : ¬(i ∈ B'.1.1 ∧ j ∈ B'.1.2) := fun h ↦
      Finset.disjoint_left.mp hdisj
        (show (i, j) ∈ B'.1.1 ×ˢ B'.1.2 from Finset.mem_product.mpr h) hijB
    simp [hnot]
  have h2 : (∑ B' ∈ P.inadmissible, if i ∈ B'.1 ∧ j ∈ B'.2 then κ (x i) (y j) else 0) =
      κ (x i) (y j) := by
    rw [Finset.sum_eq_single B]
    · simp [hi, hj]
    · intro B' hB' hne
      have hdisj := P.pairwiseDisjoint
        (Finset.mem_coe.mpr (Finset.mem_union_right _ hB'))
        (Finset.mem_coe.mpr (Finset.mem_union_right _ hB)) hne
      have hnot : ¬(i ∈ B'.1 ∧ j ∈ B'.2) := fun h ↦
        Finset.disjoint_left.mp hdisj
          (show (i, j) ∈ B'.1 ×ˢ B'.2 from Finset.mem_product.mpr h) hijB
      simp [hnot]
    · intro hmem
      exact absurd hB hmem
  rw [h1, h2, zero_add]

/-- Block-assembled hierarchical matrix-vector product $\mathbf{s}_{\mathrm{H}}$: accumulates
$L (R^\top \mathbf{z}|_\sigma)$ over admissible blocks and
$A|_{\tau\times\sigma} \mathbf{z}|_\sigma$ over inadmissible blocks. -/
noncomputable def hMatVec {ι : Type*} [Fintype ι] [DecidableEq ι] (P : BlockPartition ι)
    (κ : ℝ → ℝ → ℝ) (x y : ι → ℝ) (localOrder : Finset ι × Finset ι → ℕ) (z : ι → ℝ) : ι → ℝ :=
  fun i ↦
    (∑ B ∈ P.admissible.attach,
      if hi : i ∈ B.1.1 then
        let hτ := P.nonempty_row B.1 (Finset.mem_union_left _ B.2)
        let a := clusterMin x B.1.1 hτ
        let b := clusterMax x B.1.1 hτ
        let L := leftInterpFactor x B.1.1 a b (localOrder B.1)
        let R := rightInterpFactor κ y B.1.2 a b (localOrder B.1)
        (L *ᵥ (Rᵀ *ᵥ fun j : B.1.2 ↦ z j.1)) ⟨i, hi⟩
      else 0) +
    (∑ B ∈ P.inadmissible,
      if i ∈ B.1 then ∑ j ∈ B.2, κ (x i) (y j) * z j else 0)

/-- Definitional unfolding of `hMatVec`. -/
theorem hMatVec_def {ι : Type*} [Fintype ι] [DecidableEq ι] (P : BlockPartition ι)
    (κ : ℝ → ℝ → ℝ) (x y : ι → ℝ) (localOrder : Finset ι × Finset ι → ℕ) (z : ι → ℝ) :
    hMatVec P κ x y localOrder z = fun i ↦
      (∑ B ∈ P.admissible.attach,
        if hi : i ∈ B.1.1 then
          let hτ := P.nonempty_row B.1 (Finset.mem_union_left _ B.2)
          let a := clusterMin x B.1.1 hτ
          let b := clusterMax x B.1.1 hτ
          let L := leftInterpFactor x B.1.1 a b (localOrder B.1)
          let R := rightInterpFactor κ y B.1.2 a b (localOrder B.1)
          (L *ᵥ (Rᵀ *ᵥ fun j : B.1.2 ↦ z j.1)) ⟨i, hi⟩
        else 0) +
      (∑ B ∈ P.inadmissible,
        if i ∈ B.1 then ∑ j ∈ B.2, κ (x i) (y j) * z j else 0) := by
  rfl

/-- The block-assembled hierarchical matvec `hMatVec` equals the matrix-vector product
$A_{\mathrm{H}} \mathbf{z}$. -/
theorem hMatVec_eq_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (P : BlockPartition ι)
    (κ : ℝ → ℝ → ℝ) (x y : ι → ℝ) (localOrder : Finset ι × Finset ι → ℕ) (z : ι → ℝ) :
    hMatVec P κ x y localOrder z = hMatrix P κ x y localOrder *ᵥ z := by
  ext i
  rw [hMatVec_def, Matrix.mulVec, dotProduct]
  simp only [hMatrix_def, Matrix.of_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    by_cases hi : i ∈ B.1.1
    · simp only [hi, ↓reduceDIte]
      rw [← leftInterpFactor_mul_transpose_mulVec, Matrix.mulVec, dotProduct]
      simp_rw [leftInterpFactor_mul_transpose_rightInterpFactor]
      rw [Finset.univ_eq_attach, Finset.sum_attach B.1.2
        (fun j ↦ chebyshevKernelApprox κ _ _ _ (x i) (y j) * z j)]
      rw [← Finset.sum_subset (Finset.subset_univ B.1.2)]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [hj]
      · intro j _ hj
        simp [hj]
    · simp only [hi, ↓reduceDIte]
      exact (Finset.sum_eq_zero fun j _ ↦ by simp).symm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    by_cases hi : i ∈ B.1
    · simp only [hi, ↓reduceIte]
      rw [← Finset.sum_subset (Finset.subset_univ B.2)]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [hj]
      · intro j _ hj
        simp [hj]
    · simp only [hi, ↓reduceIte]
      exact (Finset.sum_eq_zero fun j _ ↦ by simp).symm

end HierarchicalMatrix

/-! ### Section 3.2.3: Interpolation error, Chebyshev nodal bound, Frobenius error & rank -/

section AccuracyAndRank

/-- Local-interval iterated Rolle's theorem: if $y_0 < \dots < y_{m+1}$ lie in $[a, b]$, $h$ is
continuous on $[a, b]$ with differentiable iterated derivatives up to order $m$ on $(a, b)$, and
$h(y_i) = 0$ for all $i$, then $h^{(m+1)}(\xi) = 0$ for some $\xi \in (y_0, y_{m+1})$. -/
theorem exists_iteratedDeriv_eq_zero_of_strictMono_eq_zero_on
    {m : ℕ} {a b : ℝ} {h : ℝ → ℝ} {y : Fin (m + 2) → ℝ}
    (hy : StrictMono y) (hy_mem : ∀ i, y i ∈ Set.Icc a b)
    (hh_cont : ContinuousOn h (Set.Icc a b))
    (hh_diff : ∀ j ≤ m, DifferentiableOn ℝ (iteratedDeriv j h) (Set.Ioo a b))
    (hroots : ∀ i : Fin (m + 2), h (y i) = 0) :
    ∃ ξ ∈ Set.Ioo (y 0) (y (Fin.last (m + 1))), iteratedDeriv (m + 1) h ξ = 0 := by
  induction m generalizing a b h with
  | zero =>
    have h01 : (0 : Fin 2) < Fin.last 1 := by decide
    have hIcc : Set.Icc (y 0) (y (Fin.last 1)) ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc (hy_mem 0).1 (hy_mem (Fin.last 1)).2
    have hIoo : Set.Ioo (y 0) (y (Fin.last 1)) ⊆ Set.Ioo a b :=
      Set.Ioo_subset_Ioo (hy_mem 0).1 (hy_mem (Fin.last 1)).2
    have hdiff0 : DifferentiableOn ℝ h (Set.Ioo a b) := by
      simpa only [iteratedDeriv_zero] using hh_diff 0 le_rfl
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope h (hy h01)
      (hh_cont.mono hIcc) (hdiff0.mono hIoo)
    rw [hroots (Fin.last 1), hroots 0, sub_self, zero_div] at hslope
    exact ⟨ξ, hξ, by simpa only [zero_add, iteratedDeriv_one] using hslope⟩
  | succ m ih =>
    have hdiff0 : DifferentiableOn ℝ h (Set.Ioo a b) := by
      simpa only [iteratedDeriv_zero] using hh_diff 0 (Nat.zero_le _)
    have hstep : ∀ i : Fin (m + 2),
        ∃ c ∈ Set.Ioo (y i.castSucc) (y i.succ), deriv h c = 0 := fun i ↦ by
      have hIcc : Set.Icc (y i.castSucc) (y i.succ) ⊆ Set.Icc a b :=
        Set.Icc_subset_Icc (hy_mem i.castSucc).1 (hy_mem i.succ).2
      have hIoo : Set.Ioo (y i.castSucc) (y i.succ) ⊆ Set.Ioo a b :=
        Set.Ioo_subset_Ioo (hy_mem i.castSucc).1 (hy_mem i.succ).2
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope h (hy Fin.castSucc_lt_succ)
        (hh_cont.mono hIcc) (hdiff0.mono hIoo)
      rw [hroots i.succ, hroots i.castSucc, sub_self, zero_div] at hslope
      exact ⟨c, hc, hslope⟩
    choose y' hy' using hstep
    have hy'_mono : StrictMono y' := fun i j hij ↦
      ((hy' i).1.2.trans_le (hy.monotone (Fin.succ_le_castSucc_iff.mpr hij))).trans (hy' j).1.1
    have hIcc_sub : Set.Icc (y' 0) (y' (Fin.last (m + 1))) ⊆ Set.Ioo a b := fun t ht ↦
      ⟨lt_of_le_of_lt (hy_mem 0).1 ((hy' 0).1.1.trans_le ht.1),
        lt_of_le_of_lt ht.2 ((hy' (Fin.last (m + 1))).1.2.trans_le
          (by simpa only [Fin.succ_last] using (hy_mem (Fin.last (m + 2))).2))⟩
    have hIoo_sub : Set.Ioo (y' 0) (y' (Fin.last (m + 1))) ⊆ Set.Ioo a b :=
      Set.Ioo_subset_Icc_self.trans hIcc_sub
    have hdiff1 : DifferentiableOn ℝ (deriv h) (Set.Ioo a b) := by
      simpa only [iteratedDeriv_one] using hh_diff 1 (Nat.succ_le_succ (Nat.zero_le m))
    have hh'_diff : ∀ j ≤ m,
        DifferentiableOn ℝ (iteratedDeriv j (deriv h)) (Set.Ioo (y' 0) (y' (Fin.last (m + 1)))) :=
      fun j hj ↦ by
        rw [← iteratedDeriv_succ']
        exact (hh_diff (j + 1) (Nat.add_le_add_right hj 1)).mono hIoo_sub
    have hy'_mem : ∀ i, y' i ∈ Set.Icc (y' 0) (y' (Fin.last (m + 1))) := fun i ↦
      ⟨hy'_mono.monotone (Fin.zero_le i), hy'_mono.monotone (Fin.le_last i)⟩
    obtain ⟨ξ, hξ, hξ_zero⟩ := ih hy'_mono hy'_mem (hdiff1.continuousOn.mono hIcc_sub)
      hh'_diff fun i ↦ (hy' i).2
    refine ⟨ξ, ⟨(hy' 0).1.1.trans hξ.1, ?_⟩, by rwa [iteratedDeriv_succ']⟩
    exact hξ.2.trans (by simpa only [Fin.succ_last] using (hy' (Fin.last (m + 1))).1.2)

/-- Cauchy Lagrange interpolation remainder theorem on a compact interval $[a, b]$: for any
$C^{m+1}$ function on $[a, b]$ and $m + 1$ distinct nodes in $[a, b]$, there exists
$\xi \in [a, b]$ with $f(x) - P(x) = \frac{\omega(x)}{(m+1)!} f^{(m+1)}(\xi)$. -/
theorem exists_sub_eval_interpolate_eq_nodalPoly_mul_iteratedDeriv
    {m : ℕ} {a b : ℝ} {nodes : Fin (m + 1) → ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hinj : Function.Injective nodes)
    (hnodes : ∀ k, nodes k ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b)
    (hf : ContDiffOn ℝ (m + 1 : ℕ) f (Set.Icc a b)) :
    ∃ ξ ∈ Set.Icc a b,
      f x - (Lagrange.interpolate Finset.univ nodes (f ∘ nodes)).eval x =
        ((Lagrange.nodalPoly Finset.univ nodes).eval x / ((m + 1).factorial : ℝ)) *
          iteratedDeriv (m + 1) f ξ := by
  classical
  by_cases hmem : ∃ k : Fin (m + 1), x = nodes k
  · obtain ⟨k, rfl⟩ := hmem
    refine ⟨nodes k, hx, ?_⟩
    rw [Lagrange.eval_interpolate_at_node (f ∘ nodes) hinj.injOn (Finset.mem_univ k),
      Function.comp_apply, sub_self, Lagrange.eval_nodalPoly]
    have hprod : ∏ j : Fin (m + 1), (nodes k - nodes j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)
    rw [hprod, zero_div, zero_mul]
  · push Not at hmem
    let P : ℝ[X] := Lagrange.interpolate Finset.univ nodes (f ∘ nodes)
    let ω : ℝ[X] := Lagrange.nodalPoly Finset.univ nodes
    have hωx : ω.eval x ≠ 0 :=
      Lagrange.eval_nodalPoly_ne_zero_of_forall_ne (fun j _ ↦ hmem j)
    let c : ℝ := (f x - P.eval x) / ω.eval x
    let Q : ℝ[X] := P + Polynomial.C c * ω
    let g : ℝ → ℝ := fun t ↦ f t - Q.eval t
    have hP_deg_lt : P.degree < (m + 1 : ℕ) := by
      have h := Lagrange.degree_interpolate_lt (f ∘ nodes) (s := Finset.univ) hinj.injOn
      simpa only [Finset.card_univ, Fintype.card_fin] using h
    have hP_natDeg_le : P.natDegree ≤ m := by
      rcases eq_or_ne P 0 with hP0 | hP0
      · simp [hP0]
      · rw [Polynomial.degree_eq_natDegree hP0, Nat.cast_lt] at hP_deg_lt
        exact Nat.le_of_lt_succ hP_deg_lt
    have hω_natDeg : ω.natDegree = m + 1 := by
      simp [ω]
    have hQ_natDeg : Q.natDegree ≤ m + 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans
        (max_le (hP_natDeg_le.trans (Nat.le_succ m)) ?_)
      exact (Polynomial.natDegree_C_mul_le c ω).trans hω_natDeg.le
    have hQ_coeff : Q.coeff (m + 1) = c := by
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hP_natDeg_le), zero_add,
        ← hω_natDeg, Polynomial.coeff_natDegree,
        (Lagrange.monic_nodalPoly Finset.univ nodes).leadingCoeff, mul_one]
    have h_iter_Q : Polynomial.derivative^[m + 1] Q =
        Polynomial.C (((m + 1).factorial : ℝ) * c) := by
      have hsub : Q.natDegree - (m + 1) = 0 := Nat.sub_eq_zero_of_le hQ_natDeg
      have hdeg : (Polynomial.derivative^[m + 1] Q).natDegree = 0 :=
        Nat.eq_zero_of_le_zero ((Polynomial.natDegree_iterate_derivative Q (m + 1)).trans hsub.le)
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.coeff_iterate_derivative,
        zero_add, Nat.descFactorial_self, nsmul_eq_mul, hQ_coeff]
    let S : Finset ℝ := insert x (Finset.univ.image nodes)
    have hx_not_mem : x ∉ Finset.univ.image nodes := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun k hk ↦ hmem k hk.symm
    have hS_card : S.card = m + 2 := by
      rw [Finset.card_insert_of_notMem hx_not_mem, Finset.card_image_of_injective _ hinj,
        Finset.card_univ, Fintype.card_fin]
    let y : Fin (m + 2) → ℝ := S.orderEmbOfFin hS_card
    have hy_mono : StrictMono y := (S.orderEmbOfFin hS_card).strictMono
    have hy_mem : ∀ i, y i ∈ Set.Icc a b := fun i ↦ by
      have hmemS : y i ∈ S := Finset.orderEmbOfFin_mem S hS_card i
      rcases Finset.mem_insert.mp hmemS with hEq | himg
      · rw [hEq]; exact hx
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp himg
        rw [← hk]; exact hnodes k
    have hQ_contDiff : ContDiff ℝ (m + 1 : ℕ) (fun t : ℝ ↦ Q.eval t) :=
      Lagrange.contDiff_polynomial_eval Q (m + 1 : ℕ)
    have hg_contDiffOn : ContDiffOn ℝ (m + 1 : ℕ) g (Set.Icc a b) :=
      hf.sub hQ_contDiff.contDiffOn
    have hg_diff : ∀ j ≤ m, DifferentiableOn ℝ (iteratedDeriv j g) (Set.Ioo a b) := fun j hj ↦ by
      have h1 : DifferentiableOn ℝ (iteratedDerivWithin j g (Set.Ioo a b)) (Set.Ioo a b) :=
        (hg_contDiffOn.mono Set.Ioo_subset_Icc_self).differentiableOn_iteratedDerivWithin
          (by exact_mod_cast Nat.lt_succ_of_le hj) isOpen_Ioo.uniqueDiffOn
      exact h1.congr (fun t ht ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioo ht).symm)
    have hg_roots : ∀ i : Fin (m + 2), g (y i) = 0 := fun i ↦ by
      have hmemS : y i ∈ S := Finset.orderEmbOfFin_mem S hS_card i
      rcases Finset.mem_insert.mp hmemS with hEq | himg
      · rw [hEq]
        dsimp only [g, Q, c]
        rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, div_mul_cancel₀ _ hωx]
        ring
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp himg
        rw [← hk]
        dsimp only [g, Q, P, ω]
        rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Lagrange.eval_interpolate_at_node (f ∘ nodes) hinj.injOn (Finset.mem_univ k),
          Function.comp_apply, Lagrange.eval_nodalPoly,
          Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _), mul_zero, add_zero, sub_self]
    obtain ⟨ξ, hξ, hξ_zero⟩ := exists_iteratedDeriv_eq_zero_of_strictMono_eq_zero_on
      hy_mono hy_mem hg_contDiffOn.continuousOn hg_diff hg_roots
    have hξ_oo : ξ ∈ Set.Ioo a b :=
      ⟨lt_of_le_of_lt (hy_mem 0).1 hξ.1, lt_of_lt_of_le hξ.2 (hy_mem (Fin.last (m + 1))).2⟩
    refine ⟨ξ, Set.Ioo_subset_Icc_self hξ_oo, ?_⟩
    have hf_at : ContDiffAt ℝ (m + 1 : ℕ) f ξ := hf.contDiffAt (Icc_mem_nhds hξ_oo.1 hξ_oo.2)
    have hsub_deriv : iteratedDeriv (m + 1) g ξ =
        iteratedDeriv (m + 1) f ξ - iteratedDeriv (m + 1) (fun t : ℝ ↦ Q.eval t) ξ :=
      iteratedDeriv_fun_sub hf_at hQ_contDiff.contDiffAt
    rw [hsub_deriv, congrFun (Lagrange.iteratedDeriv_polynomial_eval Q (m + 1)) ξ,
      h_iter_Q, Polynomial.eval_C, sub_eq_zero] at hξ_zero
    have hfact_ne : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
    have hc_eq : c = iteratedDeriv (m + 1) f ξ / ((m + 1).factorial : ℝ) := by
      field_simp [hfact_ne]
      linarith
    have hfx : f x - P.eval x = c * ω.eval x := (div_eq_iff hωx).mp rfl
    rw [hfx, hc_eq]
    ring

/-- The monic nodal polynomial of the $m + 1$ standard Chebyshev zeros on $[-1, 1]$ equals
$2^{-m} T_{m+1}$. -/
theorem eval_nodalPoly_chebyshevZeroNode (m : ℕ) (t : ℝ) :
    (Lagrange.nodalPoly Finset.univ (Polynomial.Chebyshev.chebyshevZeroNode m)).eval t =
      (2 : ℝ)⁻¹ ^ m * (Polynomial.Chebyshev.T ℝ (m + 1)).eval t := by
  let p : ℝ[X] := Lagrange.nodalPoly Finset.univ (Polynomial.Chebyshev.chebyshevZeroNode m)
  let q : ℝ[X] := Polynomial.C ((2 : ℝ)⁻¹ ^ m) * Polynomial.Chebyshev.T ℝ (m + 1)
  suffices hpq : p = q by
    simpa only [q, Polynomial.eval_mul, Polynomial.eval_C] using congrArg (Polynomial.eval t) hpq
  have hp_deg : p.natDegree = m + 1 := by
    simp [p]
  have hp_monic : p.Monic := Lagrange.monic_nodalPoly _ _
  have hc_ne : ((2 : ℝ)⁻¹ ^ m) ≠ 0 := by positivity
  have hT_deg : (Polynomial.Chebyshev.T ℝ (m + 1)).natDegree = m + 1 := by
    rw [show (m + 1 : ℤ) = ((m + 1 : ℕ) : ℤ) by push_cast; rfl,
      Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
  have hT_lc : (Polynomial.Chebyshev.T ℝ (m + 1)).leadingCoeff = (2 : ℝ) ^ m := by
    rw [show (m + 1 : ℤ) = ((m + 1 : ℕ) : ℤ) by push_cast; rfl,
      Polynomial.Chebyshev.leadingCoeff_T, Int.natAbs_natCast, Nat.add_sub_cancel]
  have hq_deg : q.natDegree = m + 1 := by
    rw [Polynomial.natDegree_C_mul hc_ne, hT_deg]
  have hq_lc : q.leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hT_lc, ← mul_pow,
      inv_mul_cancel₀ two_ne_zero, one_pow]
  have hp_ne : p ≠ 0 := hp_monic.ne_zero
  have hq_ne : q ≠ 0 := fun h ↦ by simp [h] at hq_lc
  have hsub_deg : (p - q).degree < ((m + 1 : ℕ) : WithBot ℕ) := by
    have hdeg_eq : p.degree = q.degree := by
      rw [Polynomial.degree_eq_natDegree hp_ne, Polynomial.degree_eq_natDegree hq_ne,
        hp_deg, hq_deg]
    have hlt := Polynomial.degree_sub_lt_left hdeg_eq hp_ne (by rw [hp_monic.leadingCoeff, hq_lc])
    rwa [Polynomial.degree_eq_natDegree hp_ne, hp_deg] at hlt
  have hsub_zero : p - q = 0 := by
    by_contra hne
    have hnat_lt : (p - q).natDegree < (Finset.univ.image
        (Polynomial.Chebyshev.chebyshevZeroNode m)).card := by
      rw [Finset.card_image_of_injective _ (Polynomial.Chebyshev.injective_chebyshevZeroNode m),
        Finset.card_univ, Fintype.card_fin]
      rw [Polynomial.degree_eq_natDegree hne, Nat.cast_lt] at hsub_deg
      exact hsub_deg
    have hroots : ∀ z ∈ Finset.univ.image (Polynomial.Chebyshev.chebyshevZeroNode m),
        (p - q).eval z = 0 := by
      intro z hz
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
      simp only [Polynomial.eval_sub, p, q, Lagrange.eval_nodalPoly, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.Chebyshev.eval_T_chebyshevZeroNode, mul_zero, sub_zero]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
    exact hne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (p - q) _ hroots hnat_lt)
  exact sub_eq_zero.mp hsub_zero

/-- Exact formula for the monic nodal polynomial of the $m + 1$ affine Chebyshev nodes on
$[a, b]$: $\omega(x) = 2 ((b - a) / 4)^{m+1} T_{m+1}((2x - (a + b)) / (b - a))$. -/
theorem eval_nodalPoly_affineChebyshevZeroNode {a b : ℝ} (hab : a < b) (m : ℕ) (x : ℝ) :
    (Lagrange.nodalPoly Finset.univ
        (Polynomial.Chebyshev.affineChebyshevZeroNode a b m)).eval x =
      2 * ((b - a) / 4) ^ (m + 1) *
        (Polynomial.Chebyshev.T ℝ (m + 1)).eval ((2 * x - (a + b)) / (b - a)) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [Lagrange.eval_nodalPoly]
  have hfactor : ∀ k : Fin (m + 1),
      x - Polynomial.Chebyshev.affineChebyshevZeroNode a b m k =
        ((b - a) / 2) * ((2 * x - (a + b)) / (b - a) -
          Polynomial.Chebyshev.chebyshevZeroNode m k) := fun k ↦ by
    rw [Polynomial.Chebyshev.affineChebyshevZeroNode_def]
    field_simp [hba]
    ring
  simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← Lagrange.eval_nodalPoly, eval_nodalPoly_chebyshevZeroNode]
  have hconst : ((b - a) / 2) ^ (m + 1) * (2 : ℝ)⁻¹ ^ m = 2 * ((b - a) / 4) ^ (m + 1) := by
    rw [div_pow, div_pow, inv_pow]
    have h4 : (4 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) := by
      rw [← mul_pow]; norm_num
    rw [h4, pow_succ (2 : ℝ) m]
    field_simp
  rw [← mul_assoc, hconst]

/-- Sharp uniform bound on the affine Chebyshev nodal polynomial over $[a, b]$:
$|\omega(x)| \le 2 \bigl(\frac{b - a}{4}\bigr)^{m+1}$ for all $x \in [a, b]$. -/
theorem abs_eval_nodalPoly_affineChebyshevZeroNode_le {a b : ℝ} (hab : a < b) (m : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |(Lagrange.nodalPoly Finset.univ
        (Polynomial.Chebyshev.affineChebyshevZeroNode a b m)).eval x| ≤
      2 * ((b - a) / 4) ^ (m + 1) := by
  rw [eval_nodalPoly_affineChebyshevZeroNode hab m x, abs_mul]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hconst_nonneg : 0 ≤ 2 * ((b - a) / 4) ^ (m + 1) := by positivity
  rw [abs_of_nonneg hconst_nonneg]
  let t : ℝ := (2 * x - (a + b)) / (b - a)
  have ht_lo : -1 ≤ t := by
    rw [le_div_iff₀ hba]; linarith [hx.1]
  have ht_hi : t ≤ 1 := by
    rw [div_le_iff₀ hba]; linarith [hx.2]
  have hT_le : |(Polynomial.Chebyshev.T ℝ (m + 1)).eval t| ≤ 1 := by
    rw [← Real.cos_arccos ht_lo ht_hi]
    have hcos := Polynomial.Chebyshev.T_real_cos (n := ((m + 1 : ℕ) : ℤ)) (θ := Real.arccos t)
    simpa only [Int.cast_natCast] using (hcos.symm ▸ Real.abs_cos_le_one _)
  calc
    2 * ((b - a) / 4) ^ (m + 1) * |(Polynomial.Chebyshev.T ℝ (m + 1)).eval t|
        ≤ 2 * ((b - a) / 4) ^ (m + 1) * 1 := mul_le_mul_of_nonneg_left hT_le hconst_nonneg
    _ = 2 * ((b - a) / 4) ^ (m + 1) := mul_one _

/-- At the right endpoint $x = b$, the affine Chebyshev nodal polynomial attains
$2 \bigl(\frac{b - a}{4}\bigr)^{m+1}$, strictly exceeding $\bigl(\frac{b - a}{4}\bigr)^{m+1}$. -/
theorem eval_nodalPoly_affineChebyshevZeroNode_right {a b : ℝ} (hab : a < b) (m : ℕ) :
    (Lagrange.nodalPoly Finset.univ
        (Polynomial.Chebyshev.affineChebyshevZeroNode a b m)).eval b =
      2 * ((b - a) / 4) ^ (m + 1) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [eval_nodalPoly_affineChebyshevZeroNode hab m b]
  have h1 : (2 * b - (a + b)) / (b - a) = 1 := by field_simp [hba]; ring
  rw [h1, Polynomial.Chebyshev.T_eval_one, mul_one]

/-- Optimality of the factor of `2` (Chebyshev extremal theorem): for any $m + 1$ real nodes and
any $a < b$, the monic nodal polynomial attains magnitude at least $2 ((b - a) / 4)^{m+1}$
somewhere on $[a, b]$. -/
theorem exists_mem_Icc_abs_nodalPoly_ge_two_mul {a b : ℝ} (hab : a < b) (m : ℕ)
    (nodes : Fin (m + 1) → ℝ) :
    ∃ x ∈ Set.Icc a b,
      2 * ((b - a) / 4) ^ (m + 1) ≤ |(Lagrange.nodalPoly Finset.univ nodes).eval x| := by
  by_contra hlt
  push Not at hlt
  let ω : ℝ[X] := Lagrange.nodalPoly Finset.univ nodes
  let M : ℝ := 2 * ((b - a) / 4) ^ (m + 1)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hM_pos : 0 < M := by positivity
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn
    (⟨a, Set.left_mem_Icc.mpr hab.le⟩ : (Set.Icc a b).Nonempty)
    (ω.continuous.abs.continuousOn)
  let M₀ : ℝ := |ω.eval x₀|
  have hM₀_lt : M₀ < M := hlt x₀ hx₀_mem
  let M₁ : ℝ := (M₀ + M) / 2
  have hM₁_pos : 0 < M₁ := by
    have : 0 ≤ M₀ := abs_nonneg _
    dsimp only [M₁]
    linarith
  have hM₁_lt : M₁ < M := by
    dsimp only [M₁]
    linarith
  let L : ℝ[X] := Polynomial.C ((b - a) / 2) * Polynomial.X + Polynomial.C ((a + b) / 2)
  let Q : ℝ[X] := Polynomial.C M₁⁻¹ * (ω.comp L)
  have hba2 : (b - a) / 2 ≠ 0 := by positivity
  have hL_deg : L.natDegree = 1 := by
    dsimp only [L]
    rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul hba2, Polynomial.natDegree_X]
  have hL_lc : L.leadingCoeff = (b - a) / 2 := by
    rw [Polynomial.leadingCoeff, hL_deg]
    simp [L]
  have hω_deg : ω.natDegree = m + 1 := by
    simp [ω]
  have hQ_deg_le : Q.degree ≤ ((m + 1 : ℕ) : WithBot ℕ) := by
    have hnat : Q.natDegree ≤ m + 1 := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_comp, hω_deg, hL_deg, mul_one]
    exact Polynomial.degree_le_of_natDegree_le hnat
  have hQ_bnd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |Q.eval t| ≤ 1 := by
    intro t ht
    have hx_mem : L.eval t ∈ Set.Icc a b := by
      simp only [L, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Set.mem_Icc]
      constructor <;> nlinarith [ht.1, ht.2]
    have hω_le : |ω.eval (L.eval t)| ≤ M₁ := by
      have hmax : |ω.eval (L.eval t)| ≤ M₀ := hx₀_max hx_mem
      dsimp only [M₁]
      linarith
    rw [show Q.eval t = M₁⁻¹ * ω.eval (L.eval t) by
      simp [Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp],
      abs_mul, abs_of_pos (inv_pos.mpr hM₁_pos)]
    calc
      M₁⁻¹ * |ω.eval (L.eval t)| ≤ M₁⁻¹ * M₁ :=
        mul_le_mul_of_nonneg_left hω_le (inv_nonneg.mpr hM₁_pos.le)
      _ = 1 := inv_mul_cancel₀ hM₁_pos.ne'
  have hlc_le : Q.leadingCoeff ≤ (2 : ℝ) ^ m := by
    simpa using Polynomial.Chebyshev.leadingCoeff_le_of_forall_abs_le_one hQ_deg_le hQ_bnd
  have hQ_lc : Q.leadingCoeff = M₁⁻¹ * ((b - a) / 2) ^ (m + 1) := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_comp (by rw [hL_deg]; omega),
      (Lagrange.monic_nodalPoly Finset.univ nodes).leadingCoeff, hL_lc, hω_deg, one_mul]
  rw [hQ_lc] at hlc_le
  have hM_le : M ≤ M₁ := by
    have h1 : ((b - a) / 2) ^ (m + 1) ≤ M₁ * (2 : ℝ) ^ m := by
      have hmul := mul_le_mul_of_nonneg_left hlc_le hM₁_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hM₁_pos.ne', one_mul] at hmul
    have h2 : M * (2 : ℝ) ^ m = ((b - a) / 2) ^ (m + 1) := by
      dsimp only [M]
      rw [div_pow, div_pow]
      have h4 : (4 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) := by
        rw [← mul_pow]; norm_num
      rw [h4, pow_succ (2 : ℝ) m]
      field_simp
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    nlinarith
  linarith

/-- The Cauchy kernel $\kappa(x, y) = (y - x)^{-1}$ is asymptotically smooth with constants
$c_0 = 1$, $\alpha = 1$, $\beta = 0$, $s = 1$. -/
theorem isAsymptoticallySmoothWith_inv_sub :
    IsAsymptoticallySmoothWith (fun x y ↦ (y - x)⁻¹) 1 1 0 1 := by
  have hderiv : ∀ (m : ℕ) (y t : ℝ), t ≠ y →
      iteratedDeriv m (fun s ↦ (y - s)⁻¹) t = (m.factorial : ℝ) / (y - t) ^ (m + 1) := by
    intro m
    induction m with
    | zero =>
      intro y t _
      simp [iteratedDeriv_zero]
    | succ m ih =>
      intro y t hty
      rw [iteratedDeriv_succ]
      have hopen : IsOpen {s : ℝ | s ≠ y} := isOpen_ne
      have hev : iteratedDeriv m (fun s ↦ (y - s)⁻¹) =ᶠ[nhds t]
          fun s ↦ (m.factorial : ℝ) / (y - s) ^ (m + 1) := by
        filter_upwards [hopen.mem_nhds hty] with s hs
        exact ih y s hs
      rw [hev.deriv_eq]
      have hne : y - t ≠ 0 := sub_ne_zero.mpr hty.symm
      have hpow_ne : (y - t) ^ (m + 1) ≠ 0 := pow_ne_zero _ hne
      have hd1 : HasDerivAt (fun s : ℝ ↦ y - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub y
      have hd2 : HasDerivAt (fun s : ℝ ↦ (y - s) ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * (y - t) ^ m * (-1)) t := by
        simpa using hd1.fun_pow (m + 1)
      have hd3 : HasDerivAt (fun s : ℝ ↦ (m.factorial : ℝ) / (y - s) ^ (m + 1))
          ((m.factorial : ℝ) *
            (-(((m + 1 : ℕ) : ℝ) * (y - t) ^ m * (-1)) / ((y - t) ^ (m + 1)) ^ 2)) t := by
        simpa only [div_eq_mul_inv] using (hd2.fun_inv hpow_ne).const_mul (m.factorial : ℝ)
      rw [hd3.deriv, Nat.factorial_succ, Nat.cast_mul]
      have hpow_eq : ((y - t) ^ (m + 1)) ^ 2 = (y - t) ^ m * (y - t) ^ (m + 2) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [hpow_eq]
      have hpm : (y - t) ^ m ≠ 0 := pow_ne_zero _ hne
      have hp2 : (y - t) ^ (m + 2) ≠ 0 := pow_ne_zero _ hne
      field_simp [hpm, hp2]
  rw [isAsymptoticallySmoothWith_def]
  refine ⟨fun y ↦ (contDiffOn_const.sub contDiffOn_id).inv fun t ht ↦ sub_ne_zero.mpr (Ne.symm ht),
    fun x y hxy m _ ↦ ?_⟩
  rw [hderiv m y x hxy, abs_div, abs_of_nonneg (by positivity), abs_pow, abs_sub_comm y x,
    one_mul, one_pow, mul_one, Real.rpow_zero, mul_one]
  have hxy_pos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  have hrpow : |x - y| ^ (-(m : ℝ) - 1) = (|x - y| ^ (m + 1))⁻¹ := by
    rw [show -(m : ℝ) - 1 = -((m + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hxy_pos.le, Real.rpow_natCast]
  rw [hrpow, div_eq_mul_inv]

/-- Explicit counterexample showing the sharp factor `2` in the Chebyshev nodal bound cannot be
omitted in the pointwise interpolation error estimate: for the asymptotically smooth Cauchy kernel
$\kappa(x, y) = (y - x)^{-1}$ ($c_0 = 1, \alpha = 1, \beta = 0, s = 1$) on $[0, 1]$ with $y = 2$
and $r = 1$ ($m = 0$), the interpolation error at $x = 1$ is $1/3 > 1/4$. -/
theorem exists_asymptoticallySmooth_interpError_gt_paper_bound :
    let κ : ℝ → ℝ → ℝ := fun x y ↦ (y - x)⁻¹
    IsAsymptoticallySmoothWith κ 1 1 0 1 ∧
      (∀ ξ ∈ Set.Icc (0 : ℝ) 1, (1 : ℝ) ≤ |ξ - 2|) ∧
      (1 : ℝ) * ((1 : ℕ) : ℝ) ^ (0 : ℝ) * (1 : ℝ) ^ (-(1 : ℝ)) *
        ((1 : ℝ) / 4 * ((1 - 0) / 1)) ^ 1 <
        |κ 1 2 - chebyshevKernelApprox κ 0 1 0 1 2| := by
  refine ⟨isAsymptoticallySmoothWith_inv_sub, ?_, ?_⟩
  · intro ξ hξ
    rw [abs_of_neg (by linarith [hξ.2])]
    linarith [hξ.2]
  · have hnode : Polynomial.Chebyshev.affineChebyshevZeroNode 0 1 0 0 = 1 / 2 := by
      rw [Polynomial.Chebyshev.affineChebyshevZeroNode_def,
        Polynomial.Chebyshev.chebyshevZeroNode_def]
      norm_num [Real.cos_pi_div_two]
    have happrox : chebyshevKernelApprox (fun x y ↦ (y - x)⁻¹) 0 1 0 1 2 = 2 / 3 := by
      rw [chebyshevKernelApprox_eq_eval_interpolate (fun x y ↦ (y - x)⁻¹)
          (by norm_num : (0 : ℝ) < 1),
        Polynomial.Chebyshev.affineChebyshevInterpolant_def, Lagrange.interpolate_apply]
      simp [Lagrange.basis, hnode]
      norm_num
    rw [happrox]
    norm_num

/-- Sharp pointwise Chebyshev interpolation error bound for asymptotically smooth kernels,
incorporating the sharp Chebyshev nodal factor `2`:
$|\kappa(x, y) - \kappa^{(r)}(x, y)| \le 2 c_0 r^\beta \mathrm{dist}^{-s}
\bigl(\frac{\alpha}{4} \frac{b - a}{\mathrm{dist}}\bigr)^r$ for $r = m + 1$. -/
theorem abs_kernel_sub_chebyshevKernelApprox_le
    {κ : ℝ → ℝ → ℝ} {c₀ α β s a b dist x y : ℝ} {m : ℕ}
    (hab : a < b) (hx : x ∈ Set.Icc a b)
    (hκ : IsAsymptoticallySmoothWith κ c₀ α β s)
    (hdist_pos : 0 < dist) (hdist : ∀ ξ ∈ Set.Icc a b, dist ≤ |ξ - y|)
    (hc₀ : 0 ≤ c₀) (hα : 0 ≤ α) (hrs : 0 ≤ ((m + 1 : ℕ) : ℝ) + s) :
    |κ x y - chebyshevKernelApprox κ a b m x y| ≤
      2 * c₀ * ((m + 1 : ℕ) : ℝ) ^ β * dist ^ (-s) *
        (α / 4 * ((b - a) / dist)) ^ (m + 1) := by
  have hsub_compl : Set.Icc a b ⊆ ({y}ᶜ : Set ℝ) := fun ξ hξ hξy ↦ by
    have hd : dist ≤ |ξ - y| := hdist ξ hξ
    rw [Set.mem_singleton_iff.mp hξy, sub_self, abs_zero] at hd
    linarith
  have hcont : ContDiffOn ℝ (m + 1 : ℕ) (fun t ↦ κ t y) (Set.Icc a b) :=
    ((hκ.contDiffOn y).mono hsub_compl).of_le
      (by exact_mod_cast (le_top : ((m + 1 : ℕ) : ℕ∞) ≤ ⊤))
  rw [chebyshevKernelApprox_eq_eval_interpolate κ hab m x y,
    Polynomial.Chebyshev.affineChebyshevInterpolant_def]
  obtain ⟨ξ, hξ, hrem⟩ := exists_sub_eval_interpolate_eq_nodalPoly_mul_iteratedDeriv
    (Polynomial.Chebyshev.injective_affineChebyshevZeroNode hab m)
    (Polynomial.Chebyshev.affineChebyshevZeroNode_mem_Icc hab.le m) hx hcont
  change κ x y - (Lagrange.interpolate Finset.univ
    (Polynomial.Chebyshev.affineChebyshevZeroNode a b m)
    (fun k ↦ κ (Polynomial.Chebyshev.affineChebyshevZeroNode a b m k) y)).eval x = _ at hrem
  rw [hrem, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((m + 1).factorial : ℝ))]
  have hω := abs_eval_nodalPoly_affineChebyshevZeroNode_le hab m hx
  have hξ_dist : dist ≤ |ξ - y| := hdist ξ hξ
  have hξy : ξ ≠ y := sub_ne_zero.mp (abs_pos.mp (hdist_pos.trans_le hξ_dist))
  have hder := hκ.iteratedDeriv_le hξy (Nat.succ_pos m)
  have hrpow_le : |ξ - y| ^ (-((m + 1 : ℕ) : ℝ) - s) ≤ dist ^ (-((m + 1 : ℕ) : ℝ) - s) :=
    Real.rpow_le_rpow_of_nonpos hdist_pos hξ_dist (by linarith)
  have hcoeff_nonneg :
      0 ≤ c₀ * ((m + 1).factorial : ℝ) * α ^ (m + 1) * ((m + 1 : ℕ) : ℝ) ^ β := by positivity
  have hder_le : |iteratedDeriv (m + 1) (fun t ↦ κ t y) ξ| ≤
      c₀ * ((m + 1).factorial : ℝ) * α ^ (m + 1) * ((m + 1 : ℕ) : ℝ) ^ β *
        dist ^ (-((m + 1 : ℕ) : ℝ) - s) :=
    hder.trans (mul_le_mul_of_nonneg_left hrpow_le hcoeff_nonneg)
  have hfact_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) := by positivity
  have hprod :
      |(Lagrange.nodalPoly Finset.univ
            (Polynomial.Chebyshev.affineChebyshevZeroNode a b m)).eval x| /
          ((m + 1).factorial : ℝ) *
        |iteratedDeriv (m + 1) (fun t ↦ κ t y) ξ| ≤
      (2 * ((b - a) / 4) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        (c₀ * ((m + 1).factorial : ℝ) * α ^ (m + 1) * ((m + 1 : ℕ) : ℝ) ^ β *
          dist ^ (-((m + 1 : ℕ) : ℝ) - s)) :=
    mul_le_mul (div_le_div_of_nonneg_right hω hfact_pos.le) hder_le (abs_nonneg _)
      (by have : 0 ≤ b - a := (sub_pos.mpr hab).le; positivity)
  refine hprod.trans_eq ?_
  have hrpow_split :
      dist ^ (-((m + 1 : ℕ) : ℝ) - s) = dist ^ (-s) * (dist ^ (m + 1))⁻¹ := by
    rw [sub_eq_add_neg, add_comm, Real.rpow_add hdist_pos]
    congr 1
    rw [Real.rpow_neg hdist_pos.le, Real.rpow_natCast]
  rw [hrpow_split, mul_pow, div_pow, div_pow, div_pow]
  have hfact_ne : ((m + 1).factorial : ℝ) ≠ 0 := hfact_pos.ne'
  have hdist_pow_ne : dist ^ (m + 1) ≠ 0 := pow_ne_zero _ hdist_pos.ne'
  field_simp [hfact_ne, hdist_pow_ne]

/-- Entrywise hierarchical matrix approximation error on an admissible block: combines the cluster
separation estimate (covering both disjoint cluster bounding intervals for arbitrary
$\eta < 4/\alpha$ and any cluster configuration with $\eta < 2$) with the sharp pointwise
Chebyshev interpolation bound. -/
theorem abs_kernel_sub_hMatrix_le_of_admissible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : BlockPartition ι) (κ : ℝ → ℝ → ℝ) (x y : ι → ℝ)
    (localOrder : Finset ι × Finset ι → ℕ) {c₀ α β s : ℝ}
    {B : Finset ι × Finset ι} (hB : B ∈ P.admissible) {i j : ι} (hi : i ∈ B.1) (hj : j ∈ B.2)
    (hκ : IsAsymptoticallySmoothWith κ c₀ α β s)
    (hτ_lt :
      clusterMin x B.1 (P.nonempty_row B (Finset.mem_union_left _ hB)) <
        clusterMax x B.1 (P.nonempty_row B (Finset.mem_union_left _ hB)))
    (hdist_pos :
      0 < clusterDist x y B.1 B.2 (P.nonempty_row B (Finset.mem_union_left _ hB))
        (P.nonempty_col B (Finset.mem_union_left _ hB)))
    (hsep :
      (clusterMax x B.1 (P.nonempty_row B (Finset.mem_union_left _ hB)) <
          clusterMin y B.2 (P.nonempty_col B (Finset.mem_union_left _ hB)) ∨
        clusterMax y B.2 (P.nonempty_col B (Finset.mem_union_left _ hB)) <
          clusterMin x B.1 (P.nonempty_row B (Finset.mem_union_left _ hB))) ∨
      admissibilityRatio x y B.1 B.2 (P.nonempty_row B (Finset.mem_union_left _ hB))
        (P.nonempty_col B (Finset.mem_union_left _ hB)) < 2)
    (hc₀ : 0 ≤ c₀) (hα : 0 ≤ α) (hrs : 0 ≤ ((localOrder B + 1 : ℕ) : ℝ) + s) :
    let hτ := P.nonempty_row B (Finset.mem_union_left _ hB)
    let hσ := P.nonempty_col B (Finset.mem_union_left _ hB)
    |kernelMatrix κ x y i j - hMatrix P κ x y localOrder i j| ≤
      2 * c₀ * ((localOrder B + 1 : ℕ) : ℝ) ^ β * (clusterDist x y B.1 B.2 hτ hσ) ^ (-s) *
        (α / 4 * admissibilityRatio x y B.1 B.2 hτ hσ) ^ (localOrder B + 1) := by
  dsimp only
  rw [kernelMatrix_apply, hMatrix_apply_admissible P κ x y localOrder hB hi hj,
    admissibilityRatio_def, clusterDiam_def]
  exact abs_kernel_sub_chebyshevKernelApprox_le hτ_lt
    (mem_Icc_clusterMin_clusterMax x _ hi) hκ hdist_pos
    (fun ξ hξ ↦ clusterDist_le_abs_sub_of_separated_or_admissibilityRatio_lt_two x y _ _ hdist_pos
      hsep ξ hξ j hj) hc₀ hα hrs

/-- Global squared Frobenius error identity: $\|A - A_{\mathrm{H}}\|_F^2$ equals the sum of
squared entrywise errors over admissible blocks only (inadmissible blocks are exact). -/
theorem frobenius_norm_sq_sub_hMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : BlockPartition ι) (κ : ℝ → ℝ → ℝ) (x y : ι → ℝ)
    (localOrder : Finset ι × Finset ι → ℕ) :
    ‖kernelMatrix κ x y - hMatrix P κ x y localOrder‖ ^ 2 =
      ∑ B ∈ P.admissible, ∑ i ∈ B.1, ∑ j ∈ B.2,
        (kernelMatrix κ x y i j - hMatrix P κ x y localOrder i j) ^ 2 := by
  have hsq : ‖kernelMatrix κ x y - hMatrix P κ x y localOrder‖ ^ 2 =
      ∑ i : ι, ∑ j : ι, (kernelMatrix κ x y i j - hMatrix P κ x y localOrder i j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp [sq]
  rw [hsq, ← Fintype.sum_prod_type', ← P.biUnion_eq_univ,
    Finset.sum_biUnion P.pairwiseDisjoint, Finset.sum_union P.disjoint_adm_inadm]
  have hinadm :
      ∑ B ∈ P.inadmissible, ∑ p ∈ B.1 ×ˢ B.2,
        (kernelMatrix κ x y p.1 p.2 - hMatrix P κ x y localOrder p.1 p.2) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun B hB ↦ Finset.sum_eq_zero fun p hp ↦ ?_
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
    rw [kernelMatrix_apply, hMatrix_apply_inadmissible P κ x y localOrder hB hi hj, sub_self,
      zero_pow (by norm_num)]
  rw [hinadm, add_zero]
  refine Finset.sum_congr rfl fun B _ ↦ Finset.sum_product _ _ _

/-- Global Frobenius accuracy guarantee: if every admissible entry has error at most
$\varepsilon_{\mathrm{TOL}} / n$, then
$\|A - A_{\mathrm{H}}\|_F \le \varepsilon_{\mathrm{TOL}}$. -/
theorem frobenius_norm_sub_hMatrix_le_of_entrywise {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : BlockPartition ι) (κ : ℝ → ℝ → ℝ) (x y : ι → ℝ)
    (localOrder : Finset ι × Finset ι → ℕ) {ε_tol : ℝ}
    (hε : 0 ≤ ε_tol) (hcard : 0 < Fintype.card ι)
    (hentry : ∀ B ∈ P.admissible, ∀ i ∈ B.1, ∀ j ∈ B.2,
      |kernelMatrix κ x y i j - hMatrix P κ x y localOrder i j| ≤
        ε_tol / (Fintype.card ι : ℝ)) :
    ‖kernelMatrix κ x y - hMatrix P κ x y localOrder‖ ≤ ε_tol := by
  have hsq_le : ‖kernelMatrix κ x y - hMatrix P κ x y localOrder‖ ^ 2 ≤ ε_tol ^ 2 := by
    rw [frobenius_norm_sq_sub_hMatrix]
    have hsum_le :
        ∑ B ∈ P.admissible, ∑ i ∈ B.1, ∑ j ∈ B.2,
            (kernelMatrix κ x y i j - hMatrix P κ x y localOrder i j) ^ 2 ≤
          ∑ B ∈ P.admissible, ∑ _i ∈ B.1, ∑ _j ∈ B.2, (ε_tol / (Fintype.card ι : ℝ)) ^ 2 := by
      refine Finset.sum_le_sum fun B hB ↦ Finset.sum_le_sum fun i hi ↦
        Finset.sum_le_sum fun j hj ↦ ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hentry B hB i hi j hj) 2
    refine hsum_le.trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← Finset.sum_mul, ← Nat.cast_mul,
      ← Nat.cast_sum]
    have hcard_le :
        ∑ B ∈ P.admissible, B.1.card * B.2.card ≤ Fintype.card ι * Fintype.card ι := by
      have hdisj : Set.PairwiseDisjoint (↑P.admissible : Set (Finset ι × Finset ι))
          (fun B ↦ B.1 ×ˢ B.2) :=
        P.pairwiseDisjoint.subset (Finset.coe_subset.mpr Finset.subset_union_left)
      calc
        ∑ B ∈ P.admissible, B.1.card * B.2.card
            = ∑ B ∈ P.admissible, (B.1 ×ˢ B.2).card := by
              refine Finset.sum_congr rfl fun B _ ↦ (Finset.card_product B.1 B.2).symm
        _ = (P.admissible.biUnion (fun B ↦ B.1 ×ˢ B.2)).card := (Finset.card_biUnion hdisj).symm
        _ ≤ (Finset.univ : Finset (ι × ι)).card := Finset.card_le_univ _
        _ = Fintype.card ι * Fintype.card ι := by rw [Finset.card_univ, Fintype.card_prod]
    have hcard_real : ((∑ B ∈ P.admissible, B.1.card * B.2.card : ℕ) : ℝ) ≤
        ((Fintype.card ι : ℝ)) ^ 2 := by
      simpa [sq, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hcard_le
    have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
    calc
      ((∑ B ∈ P.admissible, B.1.card * B.2.card : ℕ) : ℝ) *
          (ε_tol / (Fintype.card ι : ℝ)) ^ 2
          ≤ (Fintype.card ι : ℝ) ^ 2 * (ε_tol / (Fintype.card ι : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard_real (sq_nonneg _)
      _ = ε_tol ^ 2 := by rw [div_pow]; field_simp [hcard_ne]
  nlinarith [norm_nonneg (kernelMatrix κ x y - hMatrix P κ x y localOrder)]

/-- Adaptive local rank formula
$r = \lceil \log(\varepsilon_{\mathrm{TOL}} / (C n_k)) / \log(\alpha \eta / 4) \rceil$
(pass $C = 2 c$ for the sharp pointwise bound). -/
noncomputable def optimalLocalRank (ε_tol C α η : ℝ) (n_k : ℕ) : ℕ :=
  Nat.ceil (Real.log (ε_tol / (C * (n_k : ℝ))) / Real.log (α * η / 4))

/-- Definitional unfolding of `optimalLocalRank`. -/
theorem optimalLocalRank_def (ε_tol C α η : ℝ) (n_k : ℕ) :
    optimalLocalRank ε_tol C α η n_k =
      Nat.ceil (Real.log (ε_tol / (C * (n_k : ℝ))) / Real.log (α * η / 4)) := by
  rfl

/-- Choosing local rank $r \ge \mathrm{optimalLocalRank}$ guarantees the entrywise tolerance
$C (\alpha \eta / 4)^r \le \varepsilon_{\mathrm{TOL}} / n_k$. -/
theorem mul_pow_le_of_optimalLocalRank {ε_tol C α η : ℝ} {n_k r : ℕ}
    (hε : 0 < ε_tol) (hC : 0 < C) (hn : 0 < n_k)
    (hρ_pos : 0 < α * η / 4) (hρ_lt : α * η / 4 < 1)
    (hr : optimalLocalRank ε_tol C α η n_k ≤ r) :
    C * (α * η / 4) ^ r ≤ ε_tol / (n_k : ℝ) := by
  have hlog_neg : Real.log (α * η / 4) < 0 := Real.log_neg hρ_pos hρ_lt
  have hn_pos : (0 : ℝ) < (n_k : ℝ) := Nat.cast_pos.mpr hn
  have hceil : Real.log (ε_tol / (C * (n_k : ℝ))) / Real.log (α * η / 4) ≤ (r : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hr)
  have hmul : (r : ℝ) * Real.log (α * η / 4) ≤ Real.log (ε_tol / (C * (n_k : ℝ))) := by
    have h1 := mul_le_mul_of_nonpos_right hceil hlog_neg.le
    rwa [div_mul_cancel₀ _ hlog_neg.ne] at h1
  have hpow_le : (α * η / 4) ^ r ≤ ε_tol / (C * (n_k : ℝ)) := by
    have h1 : Real.log ((α * η / 4) ^ r) ≤ Real.log (ε_tol / (C * (n_k : ℝ))) := by
      rwa [Real.log_pow]
    have h2 := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log (pow_pos hρ_pos r), Real.exp_log (by positivity)] at h2
  calc
    C * (α * η / 4) ^ r ≤ C * (ε_tol / (C * (n_k : ℝ))) :=
      mul_le_mul_of_nonneg_left hpow_le hC.le
    _ = ε_tol / (n_k : ℝ) := by field_simp [hC.ne', hn_pos.ne']

/-- Logarithmic growth bound on `optimalLocalRank` as a function of the grid size $n_k$. -/
theorem optimalLocalRank_le_const_add_mul_log {ε_tol C α η : ℝ} {n_k : ℕ}
    (hε : 0 < ε_tol) (hC : 0 < C) (hn : 0 < n_k)
    (hρ_pos : 0 < α * η / 4) (hρ_lt : α * η / 4 < 1) :
    ((optimalLocalRank ε_tol C α η n_k : ℕ) : ℝ) ≤
      max 0 (Real.log (ε_tol / C) / Real.log (α * η / 4)) + 1 +
        (1 / (-Real.log (α * η / 4))) * Real.log (n_k : ℝ) := by
  rw [optimalLocalRank_def]
  have hlog_neg : Real.log (α * η / 4) < 0 := Real.log_neg hρ_pos hρ_lt
  have hneg_pos : 0 < -Real.log (α * η / 4) := neg_pos.mpr hlog_neg
  have hn_ge : (1 : ℝ) ≤ (n_k : ℝ) := by exact_mod_cast hn
  have hlog_n_nonneg : 0 ≤ Real.log (n_k : ℝ) := Real.log_nonneg hn_ge
  have hB_pos : 0 < 1 / (-Real.log (α * η / 4)) := by positivity
  by_cases hnonneg : 0 ≤ Real.log (ε_tol / (C * (n_k : ℝ))) / Real.log (α * η / 4)
  · have hceil_le :
        ((Nat.ceil (Real.log (ε_tol / (C * (n_k : ℝ))) / Real.log (α * η / 4)) : ℕ) : ℝ) ≤
          Real.log (ε_tol / (C * (n_k : ℝ))) / Real.log (α * η / 4) + 1 :=
      (Nat.ceil_lt_add_one hnonneg).le
    have hsplit : Real.log (ε_tol / (C * (n_k : ℝ))) / Real.log (α * η / 4) =
        Real.log (ε_tol / C) / Real.log (α * η / 4) +
          (1 / (-Real.log (α * η / 4))) * Real.log (n_k : ℝ) := by
      rw [← div_div, Real.log_div (by positivity) (by positivity)]
      field_simp [hlog_neg.ne]
      ring
    have hmax : Real.log (ε_tol / C) / Real.log (α * η / 4) ≤
        max 0 (Real.log (ε_tol / C) / Real.log (α * η / 4)) := le_max_right _ _
    linarith
  · push Not at hnonneg
    have hzero : Nat.ceil (Real.log (ε_tol / (C * (n_k : ℝ))) / Real.log (α * η / 4)) = 0 :=
      Nat.ceil_eq_zero.mpr hnonneg.le
    rw [hzero, Nat.cast_zero]
    have h0 : (0 : ℝ) ≤ max 0 (Real.log (ε_tol / C) / Real.log (α * η / 4)) := le_max_left _ _
    have hterm : 0 ≤ (1 / (-Real.log (α * η / 4))) * Real.log (n_k : ℝ) :=
      mul_nonneg hB_pos.le hlog_n_nonneg
    linarith

/-- End-to-end adaptive global Frobenius accuracy guarantee: when each admissible block
$B = \tau \times \sigma \in P_{\mathrm{admissible}}$ chooses local Chebyshev rank
$r(B) = \mathrm{localOrder}(B) + 1 \ge \mathrm{optimalLocalRank}(\varepsilon_{\mathrm{TOL}},
2 c_B, \alpha, \eta_B, n)$ (where $c_B = c_0 r(B)^\beta \mathrm{dist}(\tau, \sigma)^{-s}$),
the hierarchical approximation satisfies
$\|A - A_{\mathrm{H}}\|_F \le \varepsilon_{\mathrm{TOL}}$. -/
theorem frobenius_norm_sub_hMatrix_le_of_optimalLocalRank {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : BlockPartition ι) (κ : ℝ → ℝ → ℝ) (x y : ι → ℝ)
    (localOrder : Finset ι × Finset ι → ℕ) {c₀ α β s ε_tol : ℝ}
    (hε : 0 < ε_tol) (hcard : 0 < Fintype.card ι) (hc₀ : 0 < c₀) (hα : 0 < α)
    (hκ : IsAsymptoticallySmoothWith κ c₀ α β s)
    (hblocks : ∀ B, (hB : B ∈ P.admissible) →
      let hτ := P.nonempty_row B (Finset.mem_union_left _ hB)
      let hσ := P.nonempty_col B (Finset.mem_union_left _ hB)
      let distB := clusterDist x y B.1 B.2 hτ hσ
      let ηB := admissibilityRatio x y B.1 B.2 hτ hσ
      clusterMin x B.1 hτ < clusterMax x B.1 hτ ∧
      0 < distB ∧
      ((clusterMax x B.1 hτ < clusterMin y B.2 hσ ∨
        clusterMax y B.2 hσ < clusterMin x B.1 hτ) ∨ ηB < 2) ∧
      α * ηB / 4 < 1 ∧
      0 ≤ ((localOrder B + 1 : ℕ) : ℝ) + s ∧
      optimalLocalRank ε_tol (2 * c₀ * ((localOrder B + 1 : ℕ) : ℝ) ^ β * distB ^ (-s))
        α ηB (Fintype.card ι) ≤ localOrder B + 1) :
    ‖kernelMatrix κ x y - hMatrix P κ x y localOrder‖ ≤ ε_tol := by
  refine frobenius_norm_sub_hMatrix_le_of_entrywise P κ x y localOrder hε.le hcard ?_
  intro B hB i hi j hj
  obtain ⟨hτ_lt, hdist_pos, hsep, hρ_lt, hrs, hrank⟩ := hblocks B hB
  set hτ := P.nonempty_row B (Finset.mem_union_left _ hB)
  set hσ := P.nonempty_col B (Finset.mem_union_left _ hB)
  set distB := clusterDist x y B.1 B.2 hτ hσ
  set ηB := admissibilityRatio x y B.1 B.2 hτ hσ
  have hpoint := abs_kernel_sub_hMatrix_le_of_admissible P κ x y localOrder hB hi hj hκ hτ_lt
    hdist_pos hsep hc₀.le hα.le hrs
  have hη_pos : 0 < ηB := by
    dsimp only [ηB]
    rw [admissibilityRatio_def, clusterDiam_def]
    exact div_pos (sub_pos.mpr hτ_lt) hdist_pos
  have hC_pos : 0 < 2 * c₀ * ((localOrder B + 1 : ℕ) : ℝ) ^ β * distB ^ (-s) :=
    mul_pos
      (mul_pos (mul_pos two_pos hc₀)
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) _))
      (Real.rpow_pos_of_pos hdist_pos _)
  have hρ_pos : 0 < α * ηB / 4 := div_pos (mul_pos hα hη_pos) (by norm_num)
  have hrank_bound := mul_pow_le_of_optimalLocalRank hε hC_pos hcard hρ_pos hρ_lt hrank
  calc
    |kernelMatrix κ x y i j - hMatrix P κ x y localOrder i j|
        ≤ 2 * c₀ * ((localOrder B + 1 : ℕ) : ℝ) ^ β * distB ^ (-s) *
            (α / 4 * ηB) ^ (localOrder B + 1) := hpoint
    _ = 2 * c₀ * ((localOrder B + 1 : ℕ) : ℝ) ^ β * distB ^ (-s) *
          (α * ηB / 4) ^ (localOrder B + 1) := by ring
    _ ≤ ε_tol / (Fintype.card ι : ℝ) := hrank_bound

end AccuracyAndRank

end Papers.arxiv_2004_12511
