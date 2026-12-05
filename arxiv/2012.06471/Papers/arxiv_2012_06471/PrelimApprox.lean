module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paria Abbasi, Andreas Klingler, Tim Netzer,
   "Approximate completely positive semidefinite factorizations and their ranks",
   arXiv:2012.06471, https://arxiv.org/abs/2012.06471, DOI:
   https://doi.org/10.1016/j.laa.2023.08.005. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.ApproxCaratheodory
public import PaperLib.Optimization.Conic.SemidefiniteCone

import PaperLib.Probability.Concentration.GaussianInnerProjection
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Approximate Carathéodory, Low-Rank PSD Approximation, and Multiplicative JL Preliminaries

This module formalizes the approximation and dimension-reduction preliminaries at the end of
Section 2 (*Notations and preliminaries*) of Paria Abbasi, Andreas Klingler, and Tim Netzer,
*Approximate Completely Positive Semidefinite Rank* (`arXiv:2012.06471`,
`main.tex`, lines 301–337):

1. **Cardinality-bounded convex hull chain on $\mathbb{R}^d$**: the identity
   $\mathrm{conv}_1(P) = P$, step monotonicity
   $\mathrm{conv}_k(P) \subseteq \mathrm{conv}_{k+1}(P)$, and exact Carathéodory stabilization
   $\mathrm{conv}_{d+1}(P) = \mathrm{conv}(P)$ in `EuclideanSpace ℝ (Fin d)`.
2. **Approximate Carathéodory Theorem on $\mathbb{R}^d$ and singleton diameter-zero disproof**:
   both the positive-diameter form ($k = \lceil \mathrm{diam}(P)^2 / (2\varepsilon^2) \rceil$ when
   $\mathrm{diam}(P) > 0$) and the unconditional guarded ceiling form
   ($k_0 = \max(1, \lceil \mathrm{diam}(P)^2 / (2\varepsilon^2) \rceil)$), together with a disproof
   of the unguarded ceiling formula on singletons $P = \{x_0\}$.
3. **Low-rank Frobenius approximation of positive semidefinite matrices**: unconditional
   trace-preserving approximation of any $A \in \mathcal{S}_+^d$ within strict Frobenius error
   $\sqrt{\mathrm{tr}((A - B)^2)} < \varepsilon$ by $B \in \mathcal{S}_+^d$ of rank at most
   $\lceil \mathrm{tr}(A)^2 / \varepsilon^2 \rceil$, stated both on `Matrix.SymmFrobenius (Fin d)`
   and on `Matrix (Fin d) (Fin d) ℝ`.
4. **Udell–Townsend multiplicative inner-product Johnson–Lindenstrauss theorem**: existence of a
   linear map $Q : \mathbb{R}^d \to \mathbb{R}^r$ (and an $r \times d$ real matrix $Q$) with
   $r = \lceil 8 \log(m + 1) / \varepsilon^2 \rceil$ approximating all pairwise inner products of
   $m$ vectors within $\varepsilon(\|x_i\|_2^2 + \|x_j\|_2^2 - \langle x_i, x_j \rangle)$.

## Main declarations

- `Papers.arxiv_2012_06471.boundedConvexHull_one_euclidean`,
  `Papers.arxiv_2012_06471.boundedConvexHull_subset_succ_euclidean`,
  `Papers.arxiv_2012_06471.boundedConvexHull_succ_eq_convexHull_euclidean`.
- `Papers.arxiv_2012_06471.not_exists_mem_boundedConvexHull_ceil_singleton_euclidean`,
  `Papers.arxiv_2012_06471.exists_mem_boundedConvexHull_euclidean_lt_of_diam_pos`,
  `Papers.arxiv_2012_06471.exists_mem_boundedConvexHull_max_one_euclidean_lt`.
- `Papers.arxiv_2012_06471.exists_mem_psdCone_trace_eq_norm_sub_lt_rank_le`,
  `Papers.arxiv_2012_06471.exists_posSemidef_trace_eq_frobenius_lt_rank_le`.
- `Papers.arxiv_2012_06471.exists_linearMap_udellTownsend_euclidean`,
  `Papers.arxiv_2012_06471.exists_matrix_udellTownsend_dotProduct`.

## Source correspondence

`main.tex`, Section 2 (`\label{Sec:Not}`, lines 301–337):
- Lines 301–303 (bounded convex hull chain): `boundedConvexHull_one_euclidean`,
  `boundedConvexHull_subset_succ_euclidean`, `boundedConvexHull_succ_eq_convexHull_euclidean`.
- Lines 305–311:
  `not_exists_mem_boundedConvexHull_ceil_singleton_euclidean`,
  `exists_mem_boundedConvexHull_euclidean_lt_of_diam_pos`,
  `exists_mem_boundedConvexHull_max_one_euclidean_lt`.
- Lines 314–329:
  `exists_mem_psdCone_trace_eq_norm_sub_lt_rank_le`,
  `exists_posSemidef_trace_eq_frobenius_lt_rank_le`.
- Lines 331–336:
  `exists_linearMap_udellTownsend_euclidean`, `exists_matrix_udellTownsend_dotProduct`.

## Formalization Notes

- **Singleton diameter-zero edge case in `\label{thm:approxCara2}` (`main.tex` lines 305–311)**:
  when $P = \{x_0\} \subseteq \mathbb{R}^d$ is a singleton, $P$ is bounded and
  $x_0 \in \mathrm{conv}(P)$, yet $\mathrm{diam}(P) = 0$, so
  $k = \lceil \mathrm{diam}(P)^2 / (2\varepsilon^2) \rceil = 0$ and $\mathrm{conv}_0(P) = \emptyset$
  contains no $\varepsilon$-approximation to $x_0$
  (`not_exists_mem_boundedConvexHull_ceil_singleton_euclidean`). Adding $\mathrm{diam}(P) > 0$
  (`exists_mem_boundedConvexHull_euclidean_lt_of_diam_pos`) or clamping the cardinality bound to
  $\max(1, \lceil \mathrm{diam}(P)^2 / (2\varepsilon^2) \rceil)$
  (`exists_mem_boundedConvexHull_max_one_euclidean_lt`) restores unconditional validity. The
  downstream PSD low-rank corollary `\label{lmm:3}` holds unconditionally without any extra
  hypothesis (`exists_posSemidef_trace_eq_frobenius_lt_rank_le`), since $A = 0$ is approximated by
  $B = 0$ of rank $0$ while any nonzero $A \in \mathcal{S}_+^d$ has $\mathrm{tr}(A) > 0$ and hence
  $\lceil \mathrm{tr}(A)^2 / \varepsilon^2 \rceil \ge 1$.
-/

public section

namespace Papers.arxiv_2012_06471

open Matrix Matrix.SymmFrobenius
open scoped Matrix

/-! ### 1. Cardinality-bounded convex hull chain and Approximate Carathéodory on `ℝ^d` -/

section ApproxCaratheodoryEuclidean

/-- For any subset $P$ of `EuclideanSpace ℝ (Fin d)`, the $1$-term convex hull
`Convex.boundedConvexHull ℝ 1 P` equals $P$. -/
theorem boundedConvexHull_one_euclidean (d : ℕ) (P : Set (EuclideanSpace ℝ (Fin d))) :
    Convex.boundedConvexHull ℝ 1 P = P :=
  Convex.boundedConvexHull_one P

/-- Step inclusion $\mathrm{conv}_k(P) \subseteq \mathrm{conv}_{k+1}(P)$ for subsets $P$ of
`EuclideanSpace ℝ (Fin d)`. -/
theorem boundedConvexHull_subset_succ_euclidean (d k : ℕ) (P : Set (EuclideanSpace ℝ (Fin d))) :
    Convex.boundedConvexHull ℝ k P ⊆ Convex.boundedConvexHull ℝ (k + 1) P :=
  Convex.boundedConvexHull_mono_left (Nat.le_succ k)

/-- **Exact Carathéodory Stabilization on $\mathbb{R}^d$**: for any $d \in \mathbb{N}$ and any
subset $P$ of `EuclideanSpace ℝ (Fin d)`, the $(d + 1)$-term convex hull
`Convex.boundedConvexHull ℝ (d + 1) P` equals the full convex hull `convexHull ℝ P`. -/
theorem boundedConvexHull_succ_eq_convexHull_euclidean (d : ℕ)
    (P : Set (EuclideanSpace ℝ (Fin d))) :
    Convex.boundedConvexHull ℝ (d + 1) P = convexHull ℝ P := by
  simpa only [finrank_euclideanSpace_fin] using
    Convex.boundedConvexHull_finrank_add_one_eq_convexHull (R := ℝ) P

/-- **Singleton Diameter-Zero Disproof for Unguarded Ceiling Approximation**: for every
$d \in \mathbb{N}$, $x_0 \in \mathbb{R}^d$, and $\varepsilon > 0$, the singleton $P = \{x_0\}$ is
bounded and satisfies $x_0 \in \mathrm{conv}(P)$, yet
$k = \lceil \mathrm{diam}(P)^2 / (2\varepsilon^2) \rceil = 0$ yields
$\mathrm{conv}_k(P) = \emptyset$ so no $b \in \mathrm{conv}_k(P)$ satisfies
$\|x_0 - b\|_2 < \varepsilon$. -/
theorem not_exists_mem_boundedConvexHull_ceil_singleton_euclidean (d : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    Bornology.IsBounded ({x₀} : Set (EuclideanSpace ℝ (Fin d))) ∧
      x₀ ∈ convexHull ℝ ({x₀} : Set (EuclideanSpace ℝ (Fin d))) ∧
      ¬ ∃ b ∈ Convex.boundedConvexHull ℝ
        ⌈Metric.diam ({x₀} : Set (EuclideanSpace ℝ (Fin d))) ^ 2 / (2 * ε ^ 2)⌉₊
        ({x₀} : Set (EuclideanSpace ℝ (Fin d))), ‖x₀ - b‖ < ε := by
  refine ⟨Bornology.isBounded_singleton, subset_convexHull ℝ _ (Set.mem_singleton x₀), ?_⟩
  have hceil :
      ⌈Metric.diam ({x₀} : Set (EuclideanSpace ℝ (Fin d))) ^ 2 / (2 * ε ^ 2)⌉₊ = 0 :=
    Nat.ceil_eq_zero.mpr <|
      (div_le_iff₀ (mul_pos zero_lt_two (sq_pos_of_pos hε))).mpr (by simp)
  rw [hceil, Convex.boundedConvexHull_zero]
  simp

/-- **Approximate Carathéodory Theorem on $\mathbb{R}^d$ (Positive-Diameter Form)**: for any bounded
subset $P$ of `EuclideanSpace ℝ (Fin d)` with $\mathrm{diam}(P) > 0$, any $\varepsilon > 0$, and any
$a \in \mathrm{conv}(P)$, there exists
$b \in \mathrm{conv}_{\lceil \mathrm{diam}(P)^2 / (2\varepsilon^2) \rceil}(P)$ such that
$\|a - b\|_2 < \varepsilon$. -/
theorem exists_mem_boundedConvexHull_euclidean_lt_of_diam_pos {d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : Bornology.IsBounded P) (hdiam : 0 < Metric.diam P)
    {ε : ℝ} (hε : 0 < ε) {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ convexHull ℝ P) :
    ∃ b ∈ Convex.boundedConvexHull ℝ ⌈Metric.diam P ^ 2 / (2 * ε ^ 2)⌉₊ P, ‖a - b‖ < ε :=
  Convex.exists_mem_boundedConvexHull_norm_sub_lt_of_diam_pos hP hdiam hε ha

/-- **Approximate Carathéodory Theorem on $\mathbb{R}^d$ (`max 1` Ceiling Form)**: for any bounded
subset $P$ of `EuclideanSpace ℝ (Fin d)`, any $\varepsilon > 0$, and any $a \in \mathrm{conv}(P)$,
there exists $b \in \mathrm{conv}_{\max(1, \lceil \mathrm{diam}(P)^2 / (2\varepsilon^2) \rceil)}(P)$
such that $\|a - b\|_2 < \varepsilon$. -/
theorem exists_mem_boundedConvexHull_max_one_euclidean_lt {d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : Bornology.IsBounded P) {ε : ℝ} (hε : 0 < ε)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ convexHull ℝ P) :
    ∃ b ∈ Convex.boundedConvexHull ℝ (max 1 ⌈Metric.diam P ^ 2 / (2 * ε ^ 2)⌉₊) P,
      ‖a - b‖ < ε :=
  Convex.exists_mem_boundedConvexHull_max_one_norm_sub_lt hP hε ha

end ApproxCaratheodoryEuclidean

/-! ### 2. Low-rank Frobenius approximation of positive semidefinite matrices -/

section LowRankPsdApprox

private lemma rank_sum_le {ι n : Type*} [Fintype n] (s : Finset ι) (M : ι → Matrix n n ℝ) :
    (∑ r ∈ s, M r).rank ≤ ∑ r ∈ s, (M r).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert r s hrs ih =>
    rw [Finset.sum_insert hrs, Finset.sum_insert hrs]
    exact (Matrix.rank_add_le (M r) (∑ q ∈ s, M q)).trans (Nat.add_le_add_left ih _)

private lemma trace_toMatrix_outerSelf {n : Type*} [Fintype n] (u : EuclideanSpace ℝ n) :
    (outerSelf u).toMatrix.trace = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Matrix.trace, Matrix.diag_apply, toMatrix_outerSelf_apply, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_congr rfl fun i _ ↦ (sq (u.ofLp i)).symm

private lemma inner_outerSelf_outerSelf {n : Type*} [Fintype n] (u v : EuclideanSpace ℝ n) :
    inner ℝ (outerSelf u) (outerSelf v) = inner ℝ u v ^ 2 := by
  rw [inner_eq_sum, PiLp.inner_apply, sq]
  simp only [toMatrix_outerSelf_apply, RCLike.inner_apply, conj_trivial]
  calc ∑ i : n, ∑ j : n, u.ofLp i * u.ofLp j * (v.ofLp i * v.ofLp j)
    _ = ∑ i : n, ∑ j : n, (v.ofLp i * u.ofLp i) * (v.ofLp j * u.ofLp j) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ i : n, v.ofLp i * u.ofLp i) * ∑ j : n, v.ofLp j * u.ofLp j := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

private lemma norm_outerSelf_sub_le_sqrt_two {n : Type*} [Fintype n] {u v : EuclideanSpace ℝ n}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖outerSelf u - outerSelf v‖ ≤ √2 := by
  have hsq : ‖outerSelf u - outerSelf v‖ ^ 2 ≤ (√2 : ℝ) ^ 2 := by
    rw [norm_sub_sq_real, norm_outerSelf, norm_outerSelf, hu, hv, inner_outerSelf_outerSelf,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [sq_nonneg (inner ℝ u v)]
  exact le_of_sq_le_sq hsq (Real.sqrt_nonneg 2)

private lemma eq_sum_eigenvalues_smul_outerSelf {d : ℕ} (X : SymmFrobenius (Fin d)) :
    X = ∑ k : Fin d, (X.isHermitian_toMatrix.eigenvalues k) •
      outerSelf (X.isHermitian_toMatrix.eigenvectorBasis k) := by
  let hH := X.isHermitian_toMatrix
  ext i j
  have hspec := congrFun (congrFun hH.spectral_theorem i) j
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_apply] at hspec
  rw [hspec, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial,
    Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.IsHermitian.eigenvectorUnitary_apply,
    Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, map_smul, Matrix.smul_apply, smul_eq_mul,
    toMatrix_outerSelf_apply]
  ring

private lemma sum_smul_mem_psdCone {d m : ℕ} {p : Fin m → ℝ} (hp : ∀ r, 0 ≤ p r)
    {z : Fin m → SymmFrobenius (Fin d)} (hz : ∀ r, z r ∈ ProperCone.psdCone (Fin d)) :
    ∑ r : Fin m, p r • z r ∈ ProperCone.psdCone (Fin d) := by
  have hfin : ∀ s : Finset (Fin m), ∑ r ∈ s, p r • z r ∈ ProperCone.psdCone (Fin d) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => exact (ProperCone.psdCone (Fin d)).zero_mem
    | insert r s hrs ih =>
      rw [Finset.sum_insert hrs]
      exact (ProperCone.psdCone (Fin d)).add_mem
        ((ProperCone.psdCone (Fin d)).smul_mem (hz r) (hp r)) ih
  exact hfin Finset.univ

/-- **Low-Rank Frobenius Approximation in `ProperCone.psdCone (Fin d)`**: for every
$X \in \mathcal{S}_+^d$ and $\varepsilon > 0$, there exists $Y \in \mathcal{S}_+^d$ with
$\mathrm{tr}(Y) = \mathrm{tr}(X)$, $\|X - Y\|_F < \varepsilon$, and
$\mathrm{rank}(Y) \le \lceil \mathrm{tr}(X)^2 / \varepsilon^2 \rceil$. -/
theorem exists_mem_psdCone_trace_eq_norm_sub_lt_rank_le {d : ℕ} {X : SymmFrobenius (Fin d)}
    (hX : X ∈ ProperCone.psdCone (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y ∈ ProperCone.psdCone (Fin d),
      Y.toMatrix.trace = X.toMatrix.trace ∧
      ‖X - Y‖ < ε ∧
      Y.toMatrix.rank ≤ ⌈X.toMatrix.trace ^ 2 / ε ^ 2⌉₊ := by
  rcases eq_or_ne X 0 with rfl | hX0
  · refine ⟨0, (ProperCone.psdCone (Fin d)).zero_mem, rfl, ?_, by simp⟩
    simpa using hε
  · have hA : X.toMatrix.PosSemidef := ProperCone.mem_psdCone_iff.mp hX
    set t : ℝ := X.toMatrix.trace
    have ht_ne : t ≠ 0 := hA.trace_eq_zero_iff.not.mpr (toMatrix_eq_zero_iff.not.mpr hX0)
    have ht_pos : 0 < t := lt_of_le_of_ne hA.trace_nonneg ht_ne.symm
    have hk_one : 1 ≤ ⌈t ^ 2 / ε ^ 2⌉₊ :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
    let P : Set (SymmFrobenius (Fin d)) :=
      (fun u : EuclideanSpace ℝ (Fin d) ↦ t • outerSelf u) '' Metric.sphere 0 1
    have hP_bdd : Bornology.IsBounded P := by
      refine Metric.isBounded_closedBall (x := (0 : SymmFrobenius (Fin d))) (r := t) |>.subset ?_
      rintro _ ⟨u, hu, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hu
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le,
        norm_outerSelf, hu, one_pow, mul_one]
    have hdiam_le : Metric.diam P ≤ √2 * t := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hu hv
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_outerSelf_sub_le_sqrt_two hu hv) ht_pos.le
    have hX_conv : X ∈ convexHull ℝ P := by
      let hH := X.isHermitian_toMatrix
      have hsum_eig : ∑ k : Fin d, hH.eigenvalues k = t := by
        simpa [t] using hH.trace_eq_sum_eigenvalues.symm
      refine mem_convexHull_of_exists_fintype
        (fun k : Fin d ↦ t⁻¹ * hH.eigenvalues k)
        (fun k : Fin d ↦ t • outerSelf (hH.eigenvectorBasis k))
        (fun k ↦ mul_nonneg (inv_nonneg.mpr ht_pos.le) (hA.eigenvalues_nonneg k))
        (by rw [← Finset.mul_sum, hsum_eig, inv_mul_cancel₀ ht_pos.ne'])
        (fun k ↦ ⟨hH.eigenvectorBasis k,
          mem_sphere_zero_iff_norm.mpr (hH.eigenvectorBasis.orthonormal.1 k), rfl⟩)
        ?_
      conv_rhs => rw [eq_sum_eigenvalues_smul_outerSelf X]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul, mul_comm t⁻¹, mul_assoc, inv_mul_cancel₀ ht_pos.ne', mul_one]
    obtain ⟨Y, hY_mem, hXY_lt⟩ :=
      Convex.exists_mem_boundedConvexHull_max_one_norm_sub_lt hP_bdd hε hX_conv
    have hmax_le : max 1 ⌈Metric.diam P ^ 2 / (2 * ε ^ 2)⌉₊ ≤ ⌈t ^ 2 / ε ^ 2⌉₊ := by
      refine max_le hk_one (Nat.ceil_mono ?_)
      have hsq : Metric.diam P ^ 2 ≤ 2 * t ^ 2 := by
        calc Metric.diam P ^ 2 ≤ (√2 * t) ^ 2 :=
              sq_le_sq' (by linarith [Metric.diam_nonneg (s := P)]) hdiam_le
          _ = 2 * t ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
      calc Metric.diam P ^ 2 / (2 * ε ^ 2)
          ≤ (2 * t ^ 2) / (2 * ε ^ 2) :=
            div_le_div_of_nonneg_right hsq (by positivity)
        _ = t ^ 2 / ε ^ 2 :=
            mul_div_mul_left (t ^ 2) (ε ^ 2) two_ne_zero
    obtain ⟨m, hm_le, p, z, hp₀, hp₁, hzP, rfl⟩ :=
      Convex.mem_boundedConvexHull_iff.mp (Convex.boundedConvexHull_mono_left hmax_le hY_mem)
    choose v hv_sphere hz_eq using hzP
    dsimp only at hz_eq
    refine ⟨∑ r : Fin m, p r • z r, sum_smul_mem_psdCone hp₀ fun r ↦ ?_, ?_, hXY_lt, ?_⟩
    · rw [← hz_eq r]
      exact (ProperCone.psdCone (Fin d)).smul_mem (ProperCone.outerSelf_mem_psdCone (v r)) ht_pos.le
    · rw [map_sum, Matrix.trace_sum]
      have htr_each : ∀ r : Fin m, (p r • z r).toMatrix.trace = p r * t := fun r ↦ by
        have hv1 : ‖v r‖ = 1 := mem_sphere_zero_iff_norm.mp (hv_sphere r)
        rw [← hz_eq r, smul_smul, map_smul, Matrix.trace_smul, trace_toMatrix_outerSelf, hv1,
          one_pow, smul_eq_mul, mul_one]
      simp_rw [htr_each, ← Finset.sum_mul, hp₁, one_mul]
    · rw [map_sum]
      refine (rank_sum_le Finset.univ fun r ↦ (p r • z r).toMatrix).trans ?_
      have hrank_one : ∀ r : Fin m, ((p r • z r).toMatrix).rank ≤ 1 := fun r ↦ by
        have hmat : (p r • z r).toMatrix =
            Matrix.vecMulVec ((p r * t) • (v r).ofLp) (v r).ofLp := by
          ext i j
          rw [← hz_eq r, smul_smul, map_smul, Matrix.smul_apply, toMatrix_outerSelf_apply,
            Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
          ring
        rw [hmat]
        exact Matrix.rank_vecMulVec_le _ _
      calc ∑ r : Fin m, ((p r • z r).toMatrix).rank
          ≤ ∑ _r : Fin m, 1 := Finset.sum_le_sum fun r _ ↦ hrank_one r
        _ = m := by simp
        _ ≤ ⌈t ^ 2 / ε ^ 2⌉₊ := hm_le

/-- **Low-Rank Frobenius Approximation of Positive Semidefinite Matrices**: for every $d \in
\mathbb{N}$, every positive semidefinite matrix $A \in \mathcal{S}_+^d$, and every
$\varepsilon > 0$, there exists a positive semidefinite matrix $B \in \mathcal{S}_+^d$ satisfying
$\mathrm{tr}(B) = \mathrm{tr}(A)$, $\sqrt{\mathrm{tr}((A - B)^2)} < \varepsilon$, and
$\mathrm{rank}(B) \le \lceil \mathrm{tr}(A)^2 / \varepsilon^2 \rceil$. -/
theorem exists_posSemidef_trace_eq_frobenius_lt_rank_le {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Matrix (Fin d) (Fin d) ℝ,
      B.PosSemidef ∧
      B.trace = A.trace ∧
      √((A - B) ^ 2).trace < ε ∧
      B.rank ≤ ⌈A.trace ^ 2 / ε ^ 2⌉₊ := by
  let X : SymmFrobenius (Fin d) :=
    SymmFrobenius.ofIsSymm A (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian)
  have hX : X ∈ ProperCone.psdCone (Fin d) := ProperCone.mem_psdCone_iff.mpr hA
  obtain ⟨Y, hY_psd, hY_tr, hXY_norm, hY_rank⟩ :=
    exists_mem_psdCone_trace_eq_norm_sub_lt_rank_le hX hε
  refine ⟨Y.toMatrix, ProperCone.mem_psdCone_iff.mp hY_psd, hY_tr, ?_, hY_rank⟩
  have hnorm : √((A - Y.toMatrix) ^ 2).trace = ‖X - Y‖ := by
    rw [SymmFrobenius.norm_eq_sqrt_trace_sq, map_sub, SymmFrobenius.toMatrix_ofIsSymm, sq]
  exact hnorm.trans_lt hXY_norm

end LowRankPsdApprox

/-! ### 3. Udell–Townsend multiplicative inner-product Johnson–Lindenstrauss theorem -/

section UdellTownsendJl

/-- **Multiplicative Inner-Product Johnson–Lindenstrauss Theorem on $\mathbb{R}^d$**: for any
$0 < \varepsilon < 1$ and any $m$ vectors $x_1, \dots, x_m$ in `EuclideanSpace ℝ (Fin d)`, setting
$r = \lceil 8 \log(m + 1) / \varepsilon^2 \rceil$, there exists a linear map
$Q : \mathbb{R}^d \to \mathbb{R}^r$ such that
$|\langle x_i, x_j \rangle - \langle Q x_i, Q x_j \rangle| \le
\varepsilon(\|x_i\|_2^2 + \|x_j\|_2^2 - \langle x_i, x_j \rangle)$ for all
$i, j \in \{1, \dots, m\}$. -/
theorem exists_linearMap_udellTownsend_euclidean {m d : ℕ} {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∃ Q : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin ⌈8 * Real.log ((m : ℝ) + 1) / ε ^ 2⌉₊),
      ∀ i j : Fin m,
        |inner ℝ (x i) (x j) - inner ℝ (Q (x i)) (Q (x j))| ≤
          ε * (‖x i‖ ^ 2 + ‖x j‖ ^ 2 - inner ℝ (x i) (x j)) :=
  ProbabilityTheory.exists_linearMap_inner_sub_le_udellTownsend_ceil hε₀ hε₁ x

/-- **Matrix Dot-Product Form of the Udell–Townsend Johnson–Lindenstrauss Theorem**: for any
$0 < \varepsilon < 1$ and any $m$ vectors $x_1, \dots, x_m \in \mathbb{R}^d$, setting
$r = \lceil 8 \log(m + 1) / \varepsilon^2 \rceil$, there exists an $r \times d$ real matrix $Q$ such
that $|x_i^\top x_j - x_i^\top (Q^\top Q) x_j| \le
\varepsilon(x_i^\top x_i + x_j^\top x_j - x_i^\top x_j)$ for all $i, j \in \{1, \dots, m\}$. -/
theorem exists_matrix_udellTownsend_dotProduct {m d : ℕ} {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (x : Fin m → Fin d → ℝ) :
    ∃ Q : Matrix (Fin ⌈8 * Real.log ((m : ℝ) + 1) / ε ^ 2⌉₊) (Fin d) ℝ,
      ∀ i j : Fin m,
        |x i ⬝ᵥ x j - x i ⬝ᵥ ((Qᵀ * Q) *ᵥ x j)| ≤
          ε * (x i ⬝ᵥ x i + x j ⬝ᵥ x j - x i ⬝ᵥ x j) := by
  obtain ⟨Q, hQ⟩ :=
    ProbabilityTheory.exists_matrix_transpose_dotProduct_sub_le_udellTownsend_ceil hε₀ hε₁ x
  refine ⟨Q, fun i j ↦ ?_⟩
  rw [← Matrix.mulVec_mulVec]
  exact hQ i j

end UdellTownsendJl

end Papers.arxiv_2012_06471
