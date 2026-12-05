/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Dung Trinh, Khanh Duy Trinh, "Beta
   Laguerre processes in a high temperature regime", arXiv:2004.14613,
   https://arxiv.org/abs/2004.14613, DOI: https://doi.org/10.1016/j.spa.2021.03.002. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.JacobiOperator.Unbounded
public import PaperLib.Probability.Moments.CarlemanMethod
public import PaperLib.Probability.Moments.Hamburger
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Equilibrium Measure of the High-Temperature Beta Laguerre Ensemble

This module formalizes the algebraic, spectral-Jacobi, and Stieltjes-moment theory of the
equilibrium probability measure $\nu_{\alpha, c}$ ($\alpha > 0$, $c > 0$) of the high-temperature
$\beta$-Laguerre ensemble under standard Lean axioms:

1. **Associated Laguerre Jacobi matrix $J_{\alpha, c}$**: defines the lower-bidiagonal factor
   `laguerreBidiag` ($B_{\alpha, c}$), the symmetric tridiagonal product `laguerreJacobi`
   ($J_{\alpha, c} = B_{\alpha, c} B_{\alpha, c}^\top$), the diagonal and off-diagonal sequences
   `laguerreDiag` and `laguerreOffDiag`, the finite-support matrix-vector action
   `laguerreJacobiApply` (bridged to `JacobiOperator.halfLineFormalDiff`), the iterated
   $(0, 0)$-entry moments `jacobiMoment`, and the self-convolutive recurrence
   `selfConvolutiveMoment`.
2. **Self-convolutive moment identity**: proves `jacobiMoment_eq_selfConvolutiveMoment` under
   standard Lean axioms via a formal power series shift identity in `ℝ⟦X⟧` derived simultaneously
   from the Riccati differential equation for `selfConvolutiveMoment` and the Schur-complement /
   rank-one perturbation identities for `laguerreJacobiApply`.
3. **Existence, support, and moment determinacy of $\nu_{\alpha, c}$**: establishes both Stieltjes
   Hankel positivity conditions directly from the factorization $J_{\alpha, c} = B_{\alpha, c}
   B_{\alpha, c}^\top$, proves the sub-factorial growth bound
   $u_k \le (\alpha + c + 1)^k k!$, constructs `laguerreEquilibriumMeasure` on $[0, \infty)$,
   and proves moment determinacy (`isMomentDeterminateOn_Ici_laguerreEquilibriumMeasure`,
   `isMomentDeterminate_laguerreEquilibriumMeasure`, `eq_laguerreEquilibriumMeasure_of_moments`).

## Main declarations

* `Papers.arxiv_2004_14613.laguerreBidiag`, `Papers.arxiv_2004_14613.laguerreDiag`,
  `Papers.arxiv_2004_14613.laguerreOffDiag`, `Papers.arxiv_2004_14613.laguerreJacobi`,
  `Papers.arxiv_2004_14613.laguerreJacobi_eq_tridiag`,
  `Papers.arxiv_2004_14613.laguerreJacobiApply`,
  `Papers.arxiv_2004_14613.laguerreJacobiApply_eq_halfLineFormalDiff`,
  `Papers.arxiv_2004_14613.jacobiMoment`, `Papers.arxiv_2004_14613.selfConvolutiveMoment`.
* `Papers.arxiv_2004_14613.jacobiMoment_eq_selfConvolutiveMoment`,
  `Papers.arxiv_2004_14613.jacobiMoment_succ`.
* `Papers.arxiv_2004_14613.jacobiMoment_hankel_nonneg`,
  `Papers.arxiv_2004_14613.jacobiMoment_shifted_hankel_nonneg`,
  `Papers.arxiv_2004_14613.selfConvolutiveMoment_le_factorial`,
  `Papers.arxiv_2004_14613.laguerreEquilibriumMeasure`,
  `Papers.arxiv_2004_14613.laguerreEquilibriumMeasure_Iio_zero`,
  `Papers.arxiv_2004_14613.integral_pow_laguerreEquilibriumMeasure`,
  `Papers.arxiv_2004_14613.eq_laguerreEquilibriumMeasure_of_moments`,
  `Papers.arxiv_2004_14613.isMomentDeterminateOn_Ici_laguerreEquilibriumMeasure`,
  `Papers.arxiv_2004_14613.isMomentDeterminate_laguerreEquilibriumMeasure`.
* `Papers.arxiv_2004_14613.selfConvolutiveMoment_two`,
  `Papers.arxiv_2004_14613.laguerreEquilibriumMeasure_ne_dirac`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2004.14613`), Subsection 3.4:
* Lines 653–669 (Jacobi matrix $J_{\alpha, c}$ and moments $u_k = (J_{\alpha, c})^k(1,1)$):
  `laguerreBidiag`, `laguerreJacobi`, `laguerreJacobi_eq_tridiag`, `laguerreJacobiApply`,
  `jacobiMoment`, `laguerreEquilibriumMeasure`, `integral_pow_laguerreEquilibriumMeasure`,
  `eq_laguerreEquilibriumMeasure_of_moments`,
  `isMomentDeterminateOn_Ici_laguerreEquilibriumMeasure`.
* Equation (17) (lines 680–683): `selfConvolutiveMoment`,
  `jacobiMoment_eq_selfConvolutiveMoment`, `jacobiMoment_succ`.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Nat Topology PowerSeries

namespace Papers.arxiv_2004_14613
/-! ### Part 1: Associated Laguerre Bidiagonal and Jacobi Matrices -/

/-- Lower-bidiagonal matrix $B_{\alpha, c}$ (0-indexed) whose product $B_{\alpha, c}
B_{\alpha, c}^\top$ is the associated Laguerre Jacobi matrix $J_{\alpha, c}$:
diagonal entry $(n, n)$ is $\sqrt{\alpha + c + n}$, subdiagonal entry $(n + 1, n)$ is
$\sqrt{c + n + 1}$, and all other entries vanish. -/
def laguerreBidiag (α c : ℝ) (i j : ℕ) : ℝ :=
  if i = j then Real.sqrt (α + c + i)
  else if i = j + 1 then Real.sqrt (c + j + 1)
  else 0

/-- Definitional formula for `laguerreBidiag`. -/
lemma laguerreBidiag_def (α c : ℝ) (i j : ℕ) :
    laguerreBidiag α c i j =
      if i = j then Real.sqrt (α + c + i)
      else if i = j + 1 then Real.sqrt (c + j + 1)
      else 0 := by rfl

@[simp, grind =]
lemma laguerreBidiag_diag (α c : ℝ) (n : ℕ) :
    laguerreBidiag α c n n = Real.sqrt (α + c + n) := by simp [laguerreBidiag_def]

@[simp, grind =]
lemma laguerreBidiag_subdiag (α c : ℝ) (n : ℕ) :
    laguerreBidiag α c (n + 1) n = Real.sqrt (c + n + 1) := by simp [laguerreBidiag_def]

/-- Off-bidiagonal entries of `laguerreBidiag` vanish. -/
lemma laguerreBidiag_eq_zero_of_ne {α c : ℝ} {i j : ℕ} (h0 : i ≠ j) (h1 : i ≠ j + 1) :
    laguerreBidiag α c i j = 0 := by simp [laguerreBidiag_def, h0, h1]

/-- Main diagonal sequence of the associated Laguerre Jacobi matrix $J_{\alpha, c}$:
$d_0 = \alpha + c$ and $d_{n+1} = \alpha + 2c + 2n + 2$. -/
def laguerreDiag (α c : ℝ) : ℕ → ℝ
  | 0 => α + c
  | n + 1 => α + 2 * c + 2 * n + 2

@[simp, grind =]
lemma laguerreDiag_zero (α c : ℝ) : laguerreDiag α c 0 = α + c := by rfl

@[simp, grind =]
lemma laguerreDiag_succ (α c : ℝ) (n : ℕ) :
    laguerreDiag α c (n + 1) = α + 2 * c + 2 * n + 2 := by rfl

/-- Off-diagonal sequence of the associated Laguerre Jacobi matrix $J_{\alpha, c}$:
$a_n = \sqrt{(c + n + 1)(\alpha + c + n)}$. -/
def laguerreOffDiag (α c : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt ((c + n + 1) * (α + c + n))

/-- Definitional formula for `laguerreOffDiag`. -/
lemma laguerreOffDiag_def (α c : ℝ) (n : ℕ) :
    laguerreOffDiag α c n = Real.sqrt ((c + n + 1) * (α + c + n)) := by rfl

@[simp, grind =]
lemma laguerreOffDiag_apply (α c : ℝ) (n : ℕ) :
    laguerreOffDiag α c n = Real.sqrt ((c + n + 1) * (α + c + n)) := by rfl

/-- Symmetric tridiagonal Jacobi matrix $J_{\alpha, c} = B_{\alpha, c} B_{\alpha, c}^\top$
defined via its finite inner product of rows of `laguerreBidiag`. -/
def laguerreJacobi (α c : ℝ) (i j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (max i j + 2), laguerreBidiag α c i k * laguerreBidiag α c j k

/-- Definitional formula for `laguerreJacobi`. -/
lemma laguerreJacobi_def (α c : ℝ) (i j : ℕ) :
    laguerreJacobi α c i j =
      ∑ k ∈ Finset.range (max i j + 2), laguerreBidiag α c i k * laguerreBidiag α c j k := by rfl

/-- Symmetry of the associated Laguerre Jacobi matrix $J_{\alpha, c}$. -/
lemma laguerreJacobi_symm (α c : ℝ) (i j : ℕ) :
    laguerreJacobi α c i j = laguerreJacobi α c j i := by
  simp only [laguerreJacobi_def, max_comm i j, mul_comm]

/-- Explicit tridiagonal evaluation of $J_{\alpha, c} = B_{\alpha, c} B_{\alpha, c}^\top$ for
$\alpha > 0$ and $c > 0$: diagonal entries are `laguerreDiag α c`, adjacent off-diagonal entries
are `laguerreOffDiag α c`, and all other entries vanish. -/
theorem laguerreJacobi_eq_tridiag {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (i j : ℕ) :
    laguerreJacobi α c i j =
      if i = j then laguerreDiag α c i
      else if i + 1 = j then laguerreOffDiag α c i
      else if j + 1 = i then laguerreOffDiag α c j
      else 0 := by
  rw [laguerreJacobi_def]
  split_ifs with h0 h1 h2
  · subst h0; rcases i with _ | n
    · rw [max_self, Finset.sum_eq_single 0]
      · simp only [laguerreBidiag_diag, Nat.cast_zero, add_zero, laguerreDiag_zero]
        exact Real.mul_self_sqrt (by linarith)
      · intro k _ hk0; rw [laguerreBidiag_eq_zero_of_ne hk0.symm (by omega), zero_mul]
      · intro h; simp at h
    · rw [max_self, ← Finset.sum_subset (s₁ := {n, n + 1}) (by intro x hx; simp at hx ⊢; omega),
        Finset.sum_pair (by omega), laguerreBidiag_subdiag, laguerreBidiag_diag,
        Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity), laguerreDiag_succ]
      · push_cast; ring
      · intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rw [laguerreBidiag_eq_zero_of_ne (by omega) (by omega), zero_mul]
  · subst h1; rw [Finset.sum_eq_single i]
    · simp only [laguerreBidiag_diag, laguerreBidiag_subdiag, laguerreOffDiag_apply]
      rw [mul_comm, ← Real.sqrt_mul (by positivity)]
    · intro k _ hki
      by_cases hki1 : i = k + 1
      · have h2' : i + 1 ≠ k ∧ i + 1 ≠ k + 1 := by omega
        rw [laguerreBidiag_eq_zero_of_ne h2'.1 h2'.2, mul_zero]
      · rw [laguerreBidiag_eq_zero_of_ne hki.symm hki1, zero_mul]
    · intro h; simp at h; omega
  · subst h2; rw [Finset.sum_eq_single j]
    · simp only [laguerreBidiag_subdiag, laguerreBidiag_diag, laguerreOffDiag_apply]
      rw [← Real.sqrt_mul (by positivity)]
    · intro k _ hkj
      by_cases hkj1 : j = k + 1
      · have h2' : j + 1 ≠ k ∧ j + 1 ≠ k + 1 := by omega
        rw [laguerreBidiag_eq_zero_of_ne h2'.1 h2'.2, zero_mul]
      · rw [laguerreBidiag_eq_zero_of_ne hkj.symm hkj1, mul_zero]
    · intro h; simp at h; omega
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hi : i = k ∨ i = k + 1
    · have hj : j ≠ k ∧ j ≠ k + 1 := by omega
      rw [laguerreBidiag_eq_zero_of_ne hj.1 hj.2, mul_zero]
    · push Not at hi; rw [laguerreBidiag_eq_zero_of_ne hi.1 hi.2, zero_mul]

/-- Action of the symmetric tridiagonal Jacobi matrix $J_{\alpha, c}$ on real sequences
$v : \mathbb{N} \to \mathbb{R}$. -/
def laguerreJacobiApply (α c : ℝ) (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => laguerreDiag α c 0 * v 0 + laguerreOffDiag α c 0 * v 1
  | n + 1 =>
    laguerreOffDiag α c n * v n + laguerreDiag α c (n + 1) * v (n + 1) +
      laguerreOffDiag α c (n + 1) * v (n + 2)

@[simp, grind =]
lemma laguerreJacobiApply_zero (α c : ℝ) (v : ℕ → ℝ) :
    laguerreJacobiApply α c v 0 =
      laguerreDiag α c 0 * v 0 + laguerreOffDiag α c 0 * v 1 := by rfl

@[simp, grind =]
lemma laguerreJacobiApply_succ (α c : ℝ) (v : ℕ → ℝ) (n : ℕ) :
    laguerreJacobiApply α c v (n + 1) =
      laguerreOffDiag α c n * v n + laguerreDiag α c (n + 1) * v (n + 1) +
        laguerreOffDiag α c (n + 1) * v (n + 2) := by rfl

/-- Complexified `laguerreJacobiApply` agrees identically with the formal half-line Jacobi
difference operator `JacobiOperator.halfLineFormalDiff`. -/
theorem laguerreJacobiApply_eq_halfLineFormalDiff (α c : ℝ) (v : ℕ → ℝ) (n : ℕ) :
    (laguerreJacobiApply α c v n : ℂ) =
      JacobiOperator.halfLineFormalDiff (laguerreOffDiag α c) (laguerreDiag α c)
        (fun k ↦ (v k : ℂ)) n := by
  rcases n with _ | n
  · simp only [laguerreJacobiApply_zero, JacobiOperator.halfLineFormalDiff_zero,
      Complex.ofReal_add, Complex.ofReal_mul]; ring
  · simp only [laguerreJacobiApply_succ, JacobiOperator.halfLineFormalDiff_succ,
      Complex.ofReal_add, Complex.ofReal_mul]; ring

/-- Matrix-vector evaluation of `laguerreJacobiApply` via `laguerreJacobi`. -/
theorem laguerreJacobiApply_eq_sum {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (v : ℕ → ℝ) (i : ℕ) :
    laguerreJacobiApply α c v i =
      ∑ j ∈ Finset.range (i + 2), laguerreJacobi α c i j * v j := by
  rcases i with _ | n
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [laguerreJacobi_eq_tridiag hα hc, laguerreJacobiApply_zero]; norm_num
  · rw [← Finset.sum_subset (s₁ := {n, n + 1, n + 2}) (by intro x hx; simp at hx ⊢; omega)]
    · rw [Finset.sum_insert (by simp), Finset.sum_pair (by omega)]
      simp only [laguerreJacobi_eq_tridiag hα hc, laguerreJacobiApply_succ]
      split_ifs <;> first | omega | ring
    · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [laguerreJacobi_eq_tridiag hα hc]; split_ifs <;> first | omega | simp

/-- The $k$-th spectral moment $(J_{\alpha, c})^k(0, 0)$ (corresponding to $(J_{\alpha, c})^k(1, 1)$
in $1$-based indexing) of the associated Laguerre Jacobi matrix. -/
def jacobiMoment (α c : ℝ) (k : ℕ) : ℝ :=
  ((laguerreJacobiApply α c)^[k] (Pi.single 0 1)) 0

/-- Definitional formula for `jacobiMoment`. -/
lemma jacobiMoment_def (α c : ℝ) (k : ℕ) :
    jacobiMoment α c k = ((laguerreJacobiApply α c)^[k] (Pi.single 0 1)) 0 := by rfl

@[simp, grind =]
lemma jacobiMoment_zero (α c : ℝ) : jacobiMoment α c 0 = 1 := by simp [jacobiMoment_def]

@[simp, grind =]
lemma jacobiMoment_one (α c : ℝ) : jacobiMoment α c 1 = α + c := by simp [jacobiMoment_def]

/-- Self-convolutive moment sequence $\{u_k\}$ defined recursively by $u_0 = 1$ and
$u_{k+1} = (\alpha + k) u_k + c \sum_{i = 0}^{k} u_i u_{k - i}$. -/
def selfConvolutiveMoment (α c : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    (α + k) * selfConvolutiveMoment α c k +
      c * ∑ i : Fin (k + 1),
        selfConvolutiveMoment α c i.1 * selfConvolutiveMoment α c (k - i.1)

@[simp, grind =]
lemma selfConvolutiveMoment_zero (α c : ℝ) : selfConvolutiveMoment α c 0 = 1 := by
  rw [selfConvolutiveMoment]

@[simp, grind =]
lemma selfConvolutiveMoment_succ (α c : ℝ) (k : ℕ) :
    selfConvolutiveMoment α c (k + 1) =
      (α + k) * selfConvolutiveMoment α c k +
        c * ∑ i ∈ Finset.range (k + 1),
          selfConvolutiveMoment α c i * selfConvolutiveMoment α c (k - i) := by
  rw [selfConvolutiveMoment,
    Fin.sum_univ_eq_sum_range (fun i ↦ selfConvolutiveMoment α c i *
      selfConvolutiveMoment α c (k - i))]

lemma selfConvolutiveMoment_one (α c : ℝ) : selfConvolutiveMoment α c 1 = α + c := by simp

lemma selfConvolutiveMoment_nonneg {α c : ℝ} (hα : 0 ≤ α) (hc : 0 ≤ c) (k : ℕ) :
    0 ≤ selfConvolutiveMoment α c k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k
    · simp
    · rw [selfConvolutiveMoment_succ]
      refine add_nonneg (mul_nonneg (by positivity) (ih k (by omega)))
        (mul_nonneg hc (Finset.sum_nonneg fun i hi ↦ ?_))
      have hik : i ≤ k := by rw [Finset.mem_range] at hi; omega
      exact mul_nonneg (ih i (by omega)) (ih (k - i) (by omega))

/-! ### Part 2: Formal Power Series Proof of the Self-Convolutive Moment Identity -/

section FormalPowerSeriesProof

private def tridiagApply (a b : ℕ → ℝ) (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => b 0 * v 0 + a 0 * v 1
  | n + 1 => a n * v n + b (n + 1) * v (n + 1) + a (n + 1) * v (n + 2)

private def tridiagVecSeries (a b : ℕ → ℝ) (n : ℕ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun k ↦ ((tridiagApply a b)^[k] (Pi.single 0 1)) n

private lemma coeff_tridiagVecSeries (a b : ℕ → ℝ) (n k : ℕ) :
    PowerSeries.coeff k (tridiagVecSeries a b n) =
      ((tridiagApply a b)^[k] (Pi.single 0 1)) n := PowerSeries.coeff_mk k _

private lemma tridiagVecSeries_zero_eq (a b : ℕ → ℝ) :
    tridiagVecSeries a b 0 =
      1 + PowerSeries.C (b 0) * PowerSeries.X * tridiagVecSeries a b 0 +
        PowerSeries.C (a 0) * PowerSeries.X * tridiagVecSeries a b 1 := by
  ext k; rcases k with _ | k
  · simp [tridiagVecSeries, mul_assoc]
  · simp only [map_add, coeff_tridiagVecSeries, PowerSeries.coeff_one, Nat.succ_ne_zero,
      ↓reduceIte, zero_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      Function.iterate_succ_apply']; rfl

private lemma tridiagVecSeries_succ_eq (a b : ℕ → ℝ) (n : ℕ) :
    tridiagVecSeries a b (n + 1) =
      PowerSeries.C (a n) * PowerSeries.X * tridiagVecSeries a b n +
        PowerSeries.C (b (n + 1)) * PowerSeries.X * tridiagVecSeries a b (n + 1) +
        PowerSeries.C (a (n + 1)) * PowerSeries.X * tridiagVecSeries a b (n + 2) := by
  ext k; rcases k with _ | k
  · simp [tridiagVecSeries, mul_assoc]
  · simp only [map_add, coeff_tridiagVecSeries, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, Function.iterate_succ_apply']; rfl

private lemma tridiag_homog_unique (a b : ℕ → ℝ) (D : ℕ → ℝ⟦X⟧)
    (h0 : ∀ n, PowerSeries.constantCoeff (D n) = 0)
    (heq0 : D 0 = PowerSeries.C (b 0) * PowerSeries.X * D 0 +
      PowerSeries.C (a 0) * PowerSeries.X * D 1)
    (heqs : ∀ n, D (n + 1) = PowerSeries.C (a n) * PowerSeries.X * D n +
      PowerSeries.C (b (n + 1)) * PowerSeries.X * D (n + 1) +
      PowerSeries.C (a (n + 1)) * PowerSeries.X * D (n + 2)) :
    ∀ n, D n = 0 := by
  have hc : ∀ k n, PowerSeries.coeff k (D n) = 0 := fun k ↦ by
    induction k with
    | zero => intro n; simpa using h0 n
    | succ k ih =>
      intro n; rcases n with _ | n
      · rw [heq0]; simp [mul_assoc, ih]
      · rw [heqs n]; simp [mul_assoc, ih]
  intro n; ext k; simpa using hc k n

private lemma tridiag_schur_complement (a b : ℕ → ℝ) :
    tridiagVecSeries a b 0 =
      1 + PowerSeries.C (b 0) * PowerSeries.X * tridiagVecSeries a b 0 +
        PowerSeries.C (a 0 ^ 2) * PowerSeries.X ^ 2 * tridiagVecSeries a b 0 *
          tridiagVecSeries (fun n ↦ a (n + 1)) (fun n ↦ b (n + 1)) 0 := by
  let a' := fun n ↦ a (n + 1); let b' := fun n ↦ b (n + 1)
  let V := tridiagVecSeries a b; let W := tridiagVecSeries a' b'
  let D : ℕ → ℝ⟦X⟧ := fun n ↦ V (n + 1) - PowerSeries.C (a 0) * PowerSeries.X * V 0 * W n
  have hD : ∀ n, D n = 0 := by
    refine tridiag_homog_unique a' b' D
      (fun n ↦ by simp [D, V, tridiagVecSeries, mul_assoc]) ?_ fun n ↦ ?_
    · change V 1 - PowerSeries.C (a 0) * PowerSeries.X * V 0 * W 0 = _; dsimp only [D, a', b']
      linear_combination tridiagVecSeries_succ_eq a b 0 -
        PowerSeries.C (a 0) * PowerSeries.X * V 0 * tridiagVecSeries_zero_eq a' b'
    · change V (n + 2) - PowerSeries.C (a 0) * PowerSeries.X * V 0 * W (n + 1) = _
      dsimp only [D, a', b']
      linear_combination tridiagVecSeries_succ_eq a b (n + 1) -
        PowerSeries.C (a 0) * PowerSeries.X * V 0 * tridiagVecSeries_succ_eq a' b' n
  rw [map_pow]
  linear_combination tridiagVecSeries_zero_eq a b +
    PowerSeries.C (a 0) * PowerSeries.X * sub_eq_zero.mp (hD 0)

private lemma tridiag_rank_one_perturb (a b btilde : ℕ → ℝ) (δ : ℝ)
    (hb0 : btilde 0 = b 0 + δ) (hbs : ∀ n, btilde (n + 1) = b (n + 1)) :
    tridiagVecSeries a btilde 0 *
        (1 - PowerSeries.C δ * PowerSeries.X * tridiagVecSeries a b 0) =
      tridiagVecSeries a b 0 := by
  let V := tridiagVecSeries a b; let Vt := tridiagVecSeries a btilde
  let D : ℕ → ℝ⟦X⟧ := fun n ↦ Vt n - V n * (1 + PowerSeries.C δ * PowerSeries.X * Vt 0)
  have hD : ∀ n, D n = 0 := by
    refine tridiag_homog_unique a b D (fun n ↦ by
      rcases n with _ | n <;> simp [D, V, Vt, tridiagVecSeries, mul_assoc]) ?_ fun n ↦ ?_
    · have hVt0 := tridiagVecSeries_zero_eq a btilde; rw [hb0, map_add] at hVt0; dsimp only [D]
      linear_combination hVt0 -
        (1 + PowerSeries.C δ * PowerSeries.X * Vt 0) * tridiagVecSeries_zero_eq a b
    · have hVtn := tridiagVecSeries_succ_eq a btilde n; rw [hbs n] at hVtn; dsimp only [D]
      linear_combination hVtn -
        (1 + PowerSeries.C δ * PowerSeries.X * Vt 0) * tridiagVecSeries_succ_eq a b n
  linear_combination sub_eq_zero.mp (hD 0)

private def jacobiSeries (α c : ℝ) : ℝ⟦X⟧ := PowerSeries.mk (jacobiMoment α c)

private lemma jacobiSeries_eq_tridiagVecSeries (α c : ℝ) :
    jacobiSeries α c = tridiagVecSeries (laguerreOffDiag α c) (laguerreDiag α c) 0 := by
  have heq : laguerreJacobiApply α c = tridiagApply (laguerreOffDiag α c) (laguerreDiag α c) := by
    ext v n; cases n <;> rfl
  ext k; simp [jacobiSeries, coeff_tridiagVecSeries, jacobiMoment_def, heq]

private lemma jacobiSeries_shift_eq {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    (1 - PowerSeries.C (c + 1) * PowerSeries.X * jacobiSeries α (c + 1)) *
        (jacobiSeries α c - 1) =
      PowerSeries.C (α + c) * PowerSeries.X * jacobiSeries α c := by
  let a := laguerreOffDiag α c; let b := laguerreDiag α c
  let a' := fun n ↦ a (n + 1); let b' := fun n ↦ b (n + 1)
  have ha' : a' = laguerreOffDiag α (c + 1) := by
    ext n; simp only [a', a, laguerreOffDiag_apply, Nat.cast_succ]; congr 1; ring
  have hschur := tridiag_schur_complement a b
  have ha0sq : a 0 ^ 2 = (c + 1) * (α + c) := by
    simp only [a, laguerreOffDiag_apply, Nat.cast_zero, add_zero]
    exact Real.sq_sqrt (by positivity)
  have hrank : tridiagVecSeries a' b' 0 *
        (1 - PowerSeries.C (c + 1) * PowerSeries.X * jacobiSeries α (c + 1)) =
      jacobiSeries α (c + 1) := by
    rw [jacobiSeries_eq_tridiagVecSeries, ha']
    exact tridiag_rank_one_perturb (laguerreOffDiag α (c + 1)) (laguerreDiag α (c + 1)) b' (c + 1)
      (by simp only [b', b, laguerreDiag_succ, laguerreDiag_zero, Nat.cast_zero]; ring)
      (fun n ↦ by simp only [b', b, laguerreDiag_succ, Nat.cast_succ]; ring)
  rw [← jacobiSeries_eq_tridiagVecSeries, show b 0 = α + c from rfl, ha0sq, map_mul] at hschur
  linear_combination
    (1 - PowerSeries.C (c + 1) * PowerSeries.X * jacobiSeries α (c + 1)) * hschur +
    PowerSeries.C (c + 1) * PowerSeries.C (α + c) * PowerSeries.X ^ 2 * jacobiSeries α c * hrank

private def selfConvSeries (α c : ℝ) : ℝ⟦X⟧ := PowerSeries.mk (selfConvolutiveMoment α c)

private lemma coeff_X_sq_mul_derivative (F : ℝ⟦X⟧) (k : ℕ) :
    PowerSeries.coeff (k + 1) (PowerSeries.X ^ 2 * d⁄dX F) = (k : ℝ) * PowerSeries.coeff k F := by
  rcases k with _ | m
  · simp [sq, mul_assoc]
  · rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative, mul_comm]; push_cast; rfl

private lemma selfConvSeries_riccati (α c : ℝ) :
    PowerSeries.X ^ 2 * d⁄dX (selfConvSeries α c) +
        (PowerSeries.C α * PowerSeries.X - 1) * selfConvSeries α c +
        PowerSeries.C c * PowerSeries.X * (selfConvSeries α c) ^ 2 + 1 = 0 := by
  ext n; rcases n with _ | k
  · simp [selfConvSeries, sub_mul, mul_assoc]
  · rw [map_add, map_add, map_add, coeff_X_sq_mul_derivative, sub_mul, map_sub, one_mul,
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k), add_zero, sq,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [selfConvSeries, PowerSeries.coeff_mk, selfConvolutiveMoment_succ, map_zero]; ring

private lemma eq_selfConvSeries_of_riccati {α c : ℝ} {F : ℝ⟦X⟧}
    (h0 : PowerSeries.constantCoeff F = 1)
    (hode : PowerSeries.X ^ 2 * d⁄dX F + (PowerSeries.C α * PowerSeries.X - 1) * F +
      PowerSeries.C c * PowerSeries.X * F ^ 2 + 1 = 0) :
    F = selfConvSeries α c := by
  ext n; rw [selfConvSeries, PowerSeries.coeff_mk]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | k
    · simpa using h0
    · have hk := congrArg (PowerSeries.coeff (k + 1)) hode
      rw [map_add, map_add, map_add, coeff_X_sq_mul_derivative, sub_mul, map_sub, one_mul,
        mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k), add_zero, sq,
        PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_zero] at hk
      rw [selfConvolutiveMoment_succ]
      have hsum : ∑ i ∈ Finset.range (k + 1),
            PowerSeries.coeff i F * PowerSeries.coeff (k - i) F =
          ∑ i ∈ Finset.range (k + 1),
            selfConvolutiveMoment α c i * selfConvolutiveMoment α c (k - i) :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hik : i ≤ k := by rw [Finset.mem_range] at hi; omega
          rw [ih i (by omega), ih (k - i) (by omega)]
      rw [← hsum, ← ih k (by omega)]; linarith

private lemma selfConvSeries_shift_eq {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    (1 - PowerSeries.C (c + 1) * PowerSeries.X * selfConvSeries α (c + 1)) *
        (selfConvSeries α c - 1) =
      PowerSeries.C (α + c) * PowerSeries.X * selfConvSeries α c := by
  let P := selfConvSeries α c
  have hP0 : PowerSeries.constantCoeff P = 1 := by simp [P, selfConvSeries]
  have hP1 : PowerSeries.coeff 1 P = α + c := by simp [P, selfConvSeries]
  let Q : ℝ⟦X⟧ := PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) P
  have hXQ : PowerSeries.X * Q = P - 1 := by
    have h := PowerSeries.sub_const_eq_X_mul_shift P; rw [hP0, map_one] at h; exact h.symm
  have hQ0 : PowerSeries.constantCoeff Q = α + c := by simp [Q, hP1]
  have hQ_ne : PowerSeries.constantCoeff Q ≠ 0 := by rw [hQ0]; linarith
  have hQ_eq : Q = PowerSeries.X * d⁄dX P + PowerSeries.C α * P + PowerSeries.C c * P ^ 2 :=
    sub_eq_zero.mp <| (mul_eq_zero.mp (show PowerSeries.X *
      (Q - (PowerSeries.X * d⁄dX P + PowerSeries.C α * P + PowerSeries.C c * P ^ 2)) = 0 by
      linear_combination hXQ - selfConvSeries_riccati α c)).resolve_left PowerSeries.X_ne_zero
  let R : ℝ⟦X⟧ := d⁄dX P + PowerSeries.C c * P * Q
  have hXR : PowerSeries.X * R = Q - PowerSeries.C (α + c) * P := by
    dsimp only [R]; rw [map_add]; linear_combination PowerSeries.C c * P * hXQ - hQ_eq
  let N : ℝ⟦X⟧ := PowerSeries.C (c + 1)⁻¹ * (R * Q⁻¹)
  have hN_rel : PowerSeries.C (c + 1) * N * Q = R := by
    have hc1 : (c + 1 : ℝ) ≠ 0 := by linarith
    calc PowerSeries.C (c + 1) * (PowerSeries.C (c + 1)⁻¹ * (R * Q⁻¹)) * Q
        = PowerSeries.C ((c + 1) * (c + 1)⁻¹) * (R * (Q⁻¹ * Q)) := by rw [map_mul]; ring
      _ = R := by rw [mul_inv_cancel₀ hc1, map_one, PowerSeries.inv_mul_cancel Q hQ_ne,
          mul_one, one_mul]
  have hN0 : PowerSeries.constantCoeff N = 1 := by
    have hc1 : (c + 1 : ℝ) ≠ 0 := by linarith
    have hαc : α + c ≠ 0 := by linarith
    have hdP0 : PowerSeries.constantCoeff (d⁄dX P) = α + c := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_derivative]; simp [hP1]
    have hQinv0 : PowerSeries.constantCoeff Q⁻¹ = (α + c)⁻¹ := by
      have h1 := congrArg PowerSeries.constantCoeff (PowerSeries.mul_inv_cancel Q hQ_ne)
      rw [map_mul, map_one, hQ0] at h1; exact eq_inv_of_mul_eq_one_right h1
    have hR0 : PowerSeries.constantCoeff R = (c + 1) * (α + c) := by
      dsimp only [R]
      rw [map_add, map_mul, map_mul, hdP0, PowerSeries.constantCoeff_C, hP0, hQ0]; ring
    dsimp only [N]; rw [map_mul, map_mul, PowerSeries.constantCoeff_C, hR0, hQinv0]
    field_simp [hc1, hαc]
  have hXQ' : PowerSeries.X * d⁄dX Q = d⁄dX P - Q := by
    have h := congrArg (PowerSeries.derivative (R := ℝ)) hXQ
    simp only [Derivation.leibniz, map_sub, PowerSeries.derivative_X, PowerSeries.derivative_one,
      smul_eq_mul, mul_one, sub_zero] at h; linear_combination h
  have hXR' : PowerSeries.X * d⁄dX R = d⁄dX Q - PowerSeries.C (α + c) * d⁄dX P - R := by
    have h := congrArg (PowerSeries.derivative (R := ℝ)) hXR
    simp only [Derivation.leibniz, map_sub, PowerSeries.derivative_X, PowerSeries.derivative_C,
      smul_eq_mul, mul_one, mul_zero] at h; linear_combination h
  have hNQ' : PowerSeries.C (c + 1) * Q ^ 2 * d⁄dX N = d⁄dX R * Q - R * d⁄dX Q := by
    have h := congrArg (PowerSeries.derivative (R := ℝ)) hN_rel
    simp only [Derivation.leibniz, PowerSeries.derivative_C, smul_eq_mul, mul_zero, add_zero] at h
    linear_combination Q * h - d⁄dX Q * hN_rel
  have hN_ode_mul : PowerSeries.C (c + 1) * Q ^ 2 *
      (PowerSeries.X ^ 2 * d⁄dX N + (PowerSeries.C α * PowerSeries.X - 1) * N +
        PowerSeries.C (c + 1) * PowerSeries.X * N ^ 2 + 1) = 0 := by
    have hterm1 : PowerSeries.X ^ 2 * (PowerSeries.C (c + 1) * Q ^ 2 * d⁄dX N) =
        -Q ^ 2 + PowerSeries.C (α + c) * d⁄dX P := by
      linear_combination PowerSeries.X ^ 2 * hNQ' + PowerSeries.X * Q * hXR' -
        PowerSeries.X * R * hXQ' + Q * hXQ' - PowerSeries.C (α + c) * d⁄dX P * hXQ - d⁄dX P * hXR
    have hC1 : PowerSeries.C (c + 1) + PowerSeries.C α - (1 : ℝ⟦X⟧) = PowerSeries.C (α + c) := by
      rw [← (PowerSeries.C (R := ℝ)).map_one, ← map_add, ← map_sub]; congr 1; ring
    have hinner : Q ^ 2 + d⁄dX P - PowerSeries.C α * P * Q - P * R = 0 := by
      dsimp only [R]; linear_combination Q * hQ_eq + d⁄dX P * hXQ
    calc _ = PowerSeries.X ^ 2 * (PowerSeries.C (c + 1) * Q ^ 2 * d⁄dX N) +
            (PowerSeries.C α * PowerSeries.X - 1) * (PowerSeries.C (c + 1) * N * Q) * Q +
            PowerSeries.X * (PowerSeries.C (c + 1) * N * Q) ^ 2 +
            PowerSeries.C (c + 1) * Q ^ 2 := by ring
      _ = PowerSeries.C (α + c) * (Q ^ 2 + d⁄dX P - PowerSeries.C α * P * Q - P * R) := by
          rw [hterm1, hN_rel]; linear_combination (PowerSeries.C α * Q + R) * hXR + Q ^ 2 * hC1
      _ = 0 := by rw [hinner, mul_zero]
  have hC_ne : PowerSeries.C (c + 1) ≠ (0 : ℝ⟦X⟧) := fun h ↦ by
    have := congrArg PowerSeries.constantCoeff h; simp at this; linarith
  have hN_ode := (mul_eq_zero.mp hN_ode_mul).resolve_left
    (mul_ne_zero hC_ne (pow_ne_zero 2 fun h ↦ hQ_ne (by simp [h])))
  rw [← eq_selfConvSeries_of_riccati hN0 hN_ode]
  change (1 - PowerSeries.C (c + 1) * PowerSeries.X * N) * (P - 1) =
    PowerSeries.C (α + c) * PowerSeries.X * P
  linear_combination (1 - PowerSeries.C (c + 1) * PowerSeries.X * N) * (-hXQ) -
    PowerSeries.X * PowerSeries.X * hN_rel - PowerSeries.X * hXR

private lemma eq_of_shift_recurrence {α : ℝ} {G₁ G₂ : ℝ → ℝ⟦X⟧}
    (h0₁ : ∀ c, 0 < c → PowerSeries.constantCoeff (G₁ c) = 1)
    (h0₂ : ∀ c, 0 < c → PowerSeries.constantCoeff (G₂ c) = 1)
    (hsh₁ : ∀ c, 0 < c → (1 - PowerSeries.C (c + 1) * PowerSeries.X * G₁ (c + 1)) * (G₁ c - 1) =
      PowerSeries.C (α + c) * PowerSeries.X * G₁ c)
    (hsh₂ : ∀ c, 0 < c → (1 - PowerSeries.C (c + 1) * PowerSeries.X * G₂ (c + 1)) * (G₂ c - 1) =
      PowerSeries.C (α + c) * PowerSeries.X * G₂ c) :
    ∀ k c, 0 < c → PowerSeries.coeff k (G₁ c) = PowerSeries.coeff k (G₂ c) := by
  have hstep : ∀ (G : ℝ → ℝ⟦X⟧) (c : ℝ) (k : ℕ),
      (1 - PowerSeries.C (c + 1) * PowerSeries.X * G (c + 1)) * (G c - 1) =
        PowerSeries.C (α + c) * PowerSeries.X * G c →
      PowerSeries.coeff (k + 1) (G c) = (α + c) * PowerSeries.coeff k (G c) +
        (c + 1) * ∑ i ∈ Finset.range (k + 1),
          PowerSeries.coeff i (G (c + 1)) * PowerSeries.coeff (k - i) (G c - 1) := by
    intro G c k hsh
    have hk := congrArg (PowerSeries.coeff (k + 1))
      (show G c - 1 = PowerSeries.C (α + c) * PowerSeries.X * G c +
        PowerSeries.C (c + 1) * PowerSeries.X * (G (c + 1) * (G c - 1)) by linear_combination hsh)
    rw [map_sub, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k), sub_zero, map_add,
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hk
    exact hk
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro c hc; rcases k with _ | k
    · simp [h0₁ c hc, h0₂ c hc]
    · rw [hstep G₁ c k (hsh₁ c hc), hstep G₂ c k (hsh₂ c hc), ih k (by omega) c hc]
      congr 2; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := by rw [Finset.mem_range] at hi; omega
      rw [ih i (by omega) (c + 1) (by linarith), map_sub, map_sub, ih (k - i) (by omega) c hc]

end FormalPowerSeriesProof

/-- **Self-convolutive moment identity**: for all $\alpha > 0$, $c > 0$, and $k \in \mathbb{N}$, the
$(0, 0)$ entry of $(J_{\alpha, c})^k$ equals the self-convolutive moment sequence
`selfConvolutiveMoment α c k`. -/
theorem jacobiMoment_eq_selfConvolutiveMoment {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (k : ℕ) :
    jacobiMoment α c k = selfConvolutiveMoment α c k := by
  have h := eq_of_shift_recurrence (α := α) (G₁ := jacobiSeries α) (G₂ := selfConvSeries α)
    (fun c _ ↦ by simp [jacobiSeries]) (fun c _ ↦ by simp [selfConvSeries])
    (fun c hc' ↦ jacobiSeries_shift_eq hα hc') (fun c hc' ↦ selfConvSeries_shift_eq hα hc') k c hc
  simpa [jacobiSeries, selfConvSeries] using h

/-- Explicit self-convolutive recurrence satisfied by the Jacobi moments:
$u_{k+1} = (\alpha + k) u_k + c \sum_{i = 0}^k u_i u_{k - i}$ for $\alpha > 0$ and $c > 0$. -/
theorem jacobiMoment_succ {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (k : ℕ) :
    jacobiMoment α c (k + 1) =
      (α + k) * jacobiMoment α c k +
        c * ∑ i ∈ Finset.range (k + 1), jacobiMoment α c i * jacobiMoment α c (k - i) := by
  simp only [jacobiMoment_eq_selfConvolutiveMoment hα hc, selfConvolutiveMoment_succ]

/-! ### Part 3: Stieltjes Positivity, Factorial Bound, and Equilibrium Measure $\nu_{\alpha, c}$ -/

section StieltjesAndDeterminacy

private def laguerreBidiagApply (α c : ℝ) (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => Real.sqrt (α + c) * v 0
  | n + 1 => Real.sqrt (c + n + 1) * v n + Real.sqrt (α + c + (n + 1 : ℕ)) * v (n + 1)

private def laguerreBidiagTransposeApply (α c : ℝ) (v : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (α + c + n) * v n + Real.sqrt (c + n + 1) * v (n + 1)

private lemma laguerreJacobiApply_eq_bidiag_comp {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (v : ℕ → ℝ) (n : ℕ) :
    laguerreJacobiApply α c v n =
      laguerreBidiagApply α c (laguerreBidiagTransposeApply α c v) n := by
  rcases n with _ | n
  · simp only [laguerreJacobiApply_zero, laguerreDiag_zero, laguerreOffDiag_apply,
      laguerreBidiagApply, laguerreBidiagTransposeApply, Nat.cast_zero, add_zero, zero_add]
    have h0 := Real.mul_self_sqrt (show 0 ≤ α + c by linarith)
    have h1 : Real.sqrt (α + c) * Real.sqrt (c + 1) = Real.sqrt ((c + 1) * (α + c)) := by
      rw [mul_comm, ← Real.sqrt_mul (by linarith)]
    linear_combination -(v 0 * h0) - v 1 * h1
  · simp only [laguerreJacobiApply_succ, laguerreDiag_succ, laguerreOffDiag_apply,
      laguerreBidiagApply, laguerreBidiagTransposeApply]
    have h1 := (Real.sqrt_mul (show 0 ≤ c + n + 1 by positivity) (α + c + n)).symm
    have h2 := Real.mul_self_sqrt (show 0 ≤ c + n + 1 by positivity)
    have h3 : Real.sqrt (α + c + ((n + 1 : ℕ) : ℝ)) *
        Real.sqrt (α + c + ((n + 1 : ℕ) : ℝ)) = α + c + n + 1 := by
      rw [Real.mul_self_sqrt (by positivity)]; push_cast; ring
    have h4 : Real.sqrt (α + c + ((n + 1 : ℕ) : ℝ)) *
        Real.sqrt (c + ((n + 1 : ℕ) : ℝ) + 1) =
        Real.sqrt ((c + ((n + 1 : ℕ) : ℝ) + 1) * (α + c + ((n + 1 : ℕ) : ℝ))) := by
      rw [mul_comm, ← Real.sqrt_mul (by positivity)]
    linear_combination v n * h1.symm + v (n + 1) * (h2.symm + h3.symm) + v (n + 2) * h4.symm

private lemma sum_bidiag_adjoint (α c : ℝ) (u w : ℕ → ℝ) (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1), u n * laguerreBidiagApply α c w n -
      ∑ n ∈ Finset.range (M + 1), laguerreBidiagTransposeApply α c u n * w n =
      -(Real.sqrt (c + M + 1) * u (M + 1) * w M) := by
  induction M with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, laguerreBidiagApply,
      laguerreBidiagTransposeApply, Nat.cast_zero, add_zero]; ring
  | succ M ih =>
    rw [Finset.sum_range_succ (fun n ↦ u n * laguerreBidiagApply α c w n) (M + 1),
      Finset.sum_range_succ (fun n ↦ laguerreBidiagTransposeApply α c u n * w n) (M + 1)]
    have hstep : u (M + 1) * laguerreBidiagApply α c w (M + 1) -
        laguerreBidiagTransposeApply α c u (M + 1) * w (M + 1) =
        Real.sqrt (c + M + 1) * u (M + 1) * w M -
          Real.sqrt (c + (M + 1 : ℕ) + 1) * u (M + 2) * w (M + 1) := by
      simp only [laguerreBidiagApply, laguerreBidiagTransposeApply]; ring
    linear_combination ih + hstep

private lemma jacobi_iterate_single_eq_zero {α c : ℝ} {k n : ℕ} (h : k < n) :
    ((laguerreJacobiApply α c)^[k] (Pi.single 0 1)) n = 0 := by
  induction k generalizing n with
  | zero => simp only [Function.iterate_zero, id_eq]; exact Pi.single_eq_of_ne (by omega) 1
  | succ k ih =>
    rw [Function.iterate_succ_apply']; rcases n with _ | n
    · omega
    · simp only [laguerreJacobiApply_succ]
      rw [ih (by omega), ih (by omega), ih (by omega)]; ring

private lemma jacobi_sum_symm {α c : ℝ} (hα : 0 < α) (hc : 0 < c) {u w : ℕ → ℝ} {M : ℕ}
    (hu : u (M + 1) = 0) :
    ∑ n ∈ Finset.range (M + 1), u n * laguerreJacobiApply α c w n =
      ∑ n ∈ Finset.range (M + 1),
        laguerreBidiagTransposeApply α c u n * laguerreBidiagTransposeApply α c w n := by
  have h1 := sum_bidiag_adjoint α c u (laguerreBidiagTransposeApply α c w) M
  rw [hu, mul_zero, zero_mul, neg_zero] at h1
  have h2 : ∑ n ∈ Finset.range (M + 1), u n * laguerreJacobiApply α c w n =
      ∑ n ∈ Finset.range (M + 1),
        u n * laguerreBidiagApply α c (laguerreBidiagTransposeApply α c w) n :=
    Finset.sum_congr rfl fun n _ ↦ by rw [laguerreJacobiApply_eq_bidiag_comp hα hc]
  linarith

private lemma jacobiMoment_add_eq_inner {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (j l M : ℕ)
    (hM : j + l ≤ M) :
    jacobiMoment α c (j + l) =
      ∑ n ∈ Finset.range (M + 1),
        ((laguerreJacobiApply α c)^[j] (Pi.single 0 1)) n *
          ((laguerreJacobiApply α c)^[l] (Pi.single 0 1)) n := by
  induction j generalizing l with
  | zero =>
    rw [zero_add, jacobiMoment_def, Finset.sum_eq_single 0]
    · simp
    · intro n _ hn0; simp [Pi.single_eq_of_ne hn0]
    · intro h; simp at h
  | succ j ih =>
    rw [show j + 1 + l = j + (l + 1) by omega, ih (l + 1) (by omega)]
    have hstep1 := jacobi_sum_symm hα hc (u := (laguerreJacobiApply α c)^[j] (Pi.single 0 1))
      (w := (laguerreJacobiApply α c)^[l] (Pi.single 0 1)) (M := M)
      (jacobi_iterate_single_eq_zero (by omega))
    have hstep2 := jacobi_sum_symm hα hc (u := (laguerreJacobiApply α c)^[l] (Pi.single 0 1))
      (w := (laguerreJacobiApply α c)^[j] (Pi.single 0 1)) (M := M)
      (jacobi_iterate_single_eq_zero (by omega))
    simp only [Function.iterate_succ_apply']
    calc _ = _ := hstep1
      _ = ∑ n ∈ Finset.range (M + 1),
            laguerreBidiagTransposeApply α c ((laguerreJacobiApply α c)^[l] (Pi.single 0 1)) n *
              laguerreBidiagTransposeApply α c ((laguerreJacobiApply α c)^[j] (Pi.single 0 1)) n :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = _ := hstep2.symm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma jacobiMoment_add_succ_eq_inner {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (j l M : ℕ)
    (hM : j + l + 1 ≤ M) :
    jacobiMoment α c (j + l + 1) =
      ∑ n ∈ Finset.range (M + 1),
        laguerreBidiagTransposeApply α c ((laguerreJacobiApply α c)^[j] (Pi.single 0 1)) n *
          laguerreBidiagTransposeApply α c ((laguerreJacobiApply α c)^[l] (Pi.single 0 1)) n := by
  rw [add_assoc, jacobiMoment_add_eq_inner hα hc j (l + 1) M (by omega)]
  simpa only [Function.iterate_succ_apply'] using jacobi_sum_symm hα hc
    (u := (laguerreJacobiApply α c)^[j] (Pi.single 0 1))
    (w := (laguerreJacobiApply α c)^[l] (Pi.single 0 1)) (M := M)
    (jacobi_iterate_single_eq_zero (by omega))

private lemma sum_sq_swap {N M : ℕ} (e : ℕ → ℕ → ℝ) (v : Fin N → ℝ) :
    ∑ j : Fin N, ∑ k : Fin N, ∑ n ∈ Finset.range (M + 1), (v j * e j n) * (v k * e k n) =
      ∑ n ∈ Finset.range (M + 1), (∑ j : Fin N, v j * e j n) ^ 2 := by
  have h1 : ∀ j : Fin N,
      ∑ k : Fin N, ∑ n ∈ Finset.range (M + 1), (v j * e j n) * (v k * e k n) =
        ∑ n ∈ Finset.range (M + 1), ∑ k : Fin N, (v j * e j n) * (v k * e k n) :=
    fun _ ↦ Finset.sum_comm
  simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

end StieltjesAndDeterminacy

/-- **First Stieltjes Hankel condition**: the unshifted Hankel quadratic form of `jacobiMoment α c`
is positive semidefinite for all $\alpha > 0$ and $c > 0$. -/
theorem jacobiMoment_hankel_nonneg {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (N : ℕ) (v : Fin N → ℝ) :
    0 ≤ ∑ j : Fin N, ∑ k : Fin N, jacobiMoment α c (j + k) * v j * v k := by
  let M := 2 * N; let e : ℕ → ℕ → ℝ := fun j n ↦ ((laguerreJacobiApply α c)^[j] (Pi.single 0 1)) n
  have hrew : ∑ j : Fin N, ∑ k : Fin N, jacobiMoment α c (j + k) * v j * v k =
      ∑ n ∈ Finset.range (M + 1), (∑ j : Fin N, v j * e j n) ^ 2 := by
    rw [← sum_sq_swap e v]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [jacobiMoment_add_eq_inner hα hc j k M (by omega), Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [e]; ring
  rw [hrew]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **Second Stieltjes Hankel condition**: the shifted Hankel quadratic form of `jacobiMoment α c`
is positive semidefinite for all $\alpha > 0$ and $c > 0$. -/
theorem jacobiMoment_shifted_hankel_nonneg {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (N : ℕ) (v : Fin N → ℝ) :
    0 ≤ ∑ j : Fin N, ∑ k : Fin N, jacobiMoment α c (j + k + 1) * v j * v k := by
  let M := 2 * N + 1
  let e : ℕ → ℕ → ℝ := fun j n ↦
    laguerreBidiagTransposeApply α c ((laguerreJacobiApply α c)^[j] (Pi.single 0 1)) n
  have hrew : ∑ j : Fin N, ∑ k : Fin N, jacobiMoment α c (j + k + 1) * v j * v k =
      ∑ n ∈ Finset.range (M + 1), (∑ j : Fin N, v j * e j n) ^ 2 := by
    rw [← sum_sq_swap e v]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [jacobiMoment_add_succ_eq_inner hα hc j k M (by omega), Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [e]; ring
  rw [hrew]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma exists_laguerreEquilibriumMeasure {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    ∃ σ : Measure ℝ, IsProbabilityMeasure σ ∧ σ (Iio 0) = 0 ∧
      ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) σ ∧ ∫ x : ℝ, x ^ k ∂σ = jacobiMoment α c k := by
  obtain ⟨σ, _, hneg, hmom⟩ := exists_measure_Ici_of_stieltjes_moments
    (jacobiMoment_hankel_nonneg hα hc) (jacobiMoment_shifted_hankel_nonneg hα hc)
  exact ⟨σ, isProbabilityMeasure_iff_real.mpr (by simpa [integral_const] using (hmom 0).2),
    hneg, hmom⟩

/-- The **equilibrium probability measure** $\nu_{\alpha, c}$ ($\alpha > 0$, $c > 0$) of the
high-temperature $\beta$-Laguerre ensemble, supported on $[0, \infty)$ with moments
$\int x^k \, d\nu_{\alpha, c}(x) = (J_{\alpha, c})^k(0, 0)$. -/
def laguerreEquilibriumMeasure (α c : ℝ) (hα : 0 < α) (hc : 0 < c) :
    ProbabilityMeasure ℝ :=
  ⟨Classical.choose (exists_laguerreEquilibriumMeasure hα hc),
    (Classical.choose_spec (exists_laguerreEquilibriumMeasure hα hc)).1⟩

/-- The equilibrium measure $\nu_{\alpha, c}$ assigns zero mass to $(-\infty, 0)$. -/
theorem laguerreEquilibriumMeasure_Iio_zero {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    (laguerreEquilibriumMeasure α c hα hc : Measure ℝ) (Iio 0) = 0 :=
  (Classical.choose_spec (exists_laguerreEquilibriumMeasure hα hc)).2.1

/-- Almost every point under $\nu_{\alpha, c}$ is nonnegative. -/
theorem ae_nonneg_laguerreEquilibriumMeasure {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    ∀ᵐ x ∂(laguerreEquilibriumMeasure α c hα hc : Measure ℝ), 0 ≤ x := by
  rw [ae_iff, show {x : ℝ | ¬ 0 ≤ x} = Iio 0 by ext x; simp]
  exact laguerreEquilibriumMeasure_Iio_zero hα hc

/-- Every monomial $x \mapsto x^k$ is integrable with respect to $\nu_{\alpha, c}$. -/
theorem integrable_pow_laguerreEquilibriumMeasure {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (laguerreEquilibriumMeasure α c hα hc : Measure ℝ) :=
  ((Classical.choose_spec (exists_laguerreEquilibriumMeasure hα hc)).2.2 k).1

/-- The $k$-th moment of $\nu_{\alpha, c}$ equals `jacobiMoment α c k`. -/
theorem integral_pow_laguerreEquilibriumMeasure {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂(laguerreEquilibriumMeasure α c hα hc : Measure ℝ) = jacobiMoment α c k :=
  ((Classical.choose_spec (exists_laguerreEquilibriumMeasure hα hc)).2.2 k).2

/-- The $k$-th moment of $\nu_{\alpha, c}$ equals `selfConvolutiveMoment α c k`. -/
theorem integral_pow_laguerreEquilibriumMeasure_eq_selfConvolutive
    {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂(laguerreEquilibriumMeasure α c hα hc : Measure ℝ) =
      selfConvolutiveMoment α c k := by
  rw [integral_pow_laguerreEquilibriumMeasure, jacobiMoment_eq_selfConvolutiveMoment hα hc]

/-- The measure $\nu_{\alpha, c}$ represents the Hamburger moment sequence `jacobiMoment α c`. -/
theorem representsHamburgerMoment_laguerreEquilibriumMeasure
    {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    RepresentsHamburgerMoment (laguerreEquilibriumMeasure α c hα hc : Measure ℝ)
      (jacobiMoment α c) :=
  ⟨inferInstance, fun k ↦
    ⟨integrable_pow_laguerreEquilibriumMeasure hα hc k,
      integral_pow_laguerreEquilibriumMeasure hα hc k⟩⟩

private lemma moment_mul_le_moment_add {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (i j : ℕ) :
    selfConvolutiveMoment α c i * selfConvolutiveMoment α c j ≤
      selfConvolutiveMoment α c (i + j) := by
  let μ : Measure ℝ := laguerreEquilibriumMeasure α c hα hc
  have hmom := integral_pow_laguerreEquilibriumMeasure_eq_selfConvolutive hα hc
  have hint := integrable_pow_laguerreEquilibriumMeasure hα hc
  have hae := ae_nonneg_laguerreEquilibriumMeasure hα hc
  have hinner : ∀ y : ℝ, 0 ≤ y →
      0 ≤ selfConvolutiveMoment α c (i + j) - y ^ j * selfConvolutiveMoment α c i -
        y ^ i * selfConvolutiveMoment α c j + y ^ (i + j) := fun y hy ↦ by
    have hnn : 0 ≤ ∫ x : ℝ, (x ^ i - y ^ i) * (x ^ j - y ^ j) ∂μ :=
      integral_nonneg_of_ae <| by
        filter_upwards [hae] with x hx
        rcases le_total x y with hxy | hyx
        · exact mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.mpr (pow_le_pow_left₀ hx hxy i))
            (sub_nonpos.mpr (pow_le_pow_left₀ hx hxy j))
        · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy hyx i))
            (sub_nonneg.mpr (pow_le_pow_left₀ hy hyx j))
    have h2 : Integrable (fun x : ℝ ↦ x ^ (i + j) - y ^ j * x ^ i) μ :=
      (hint (i + j)).sub ((hint i).const_mul (y ^ j))
    have h1 : Integrable (fun x : ℝ ↦ x ^ (i + j) - y ^ j * x ^ i - y ^ i * x ^ j) μ :=
      h2.sub ((hint j).const_mul (y ^ i))
    have heval : ∫ x : ℝ, (x ^ i - y ^ i) * (x ^ j - y ^ j) ∂μ =
        selfConvolutiveMoment α c (i + j) - y ^ j * selfConvolutiveMoment α c i -
          y ^ i * selfConvolutiveMoment α c j + y ^ (i + j) := by
      calc _ = ∫ x : ℝ, ((x ^ (i + j) - y ^ j * x ^ i - y ^ i * x ^ j) + y ^ (i + j)) ∂μ := by
              congr 1; ext x; rw [pow_add, pow_add]; ring
        _ = (∫ x : ℝ, (x ^ (i + j) - y ^ j * x ^ i - y ^ i * x ^ j) ∂μ) +
              ∫ _ : ℝ, y ^ (i + j) ∂μ := integral_add h1 (integrable_const _)
        _ = ((∫ x : ℝ, (x ^ (i + j) - y ^ j * x ^ i) ∂μ) - ∫ x : ℝ, y ^ i * x ^ j ∂μ) +
              ∫ _ : ℝ, y ^ (i + j) ∂μ := by rw [integral_sub h2 ((hint j).const_mul (y ^ i))]
        _ = ((∫ x : ℝ, x ^ (i + j) ∂μ) - (∫ x : ℝ, y ^ j * x ^ i ∂μ) -
              (∫ x : ℝ, y ^ i * x ^ j ∂μ)) + ∫ _ : ℝ, y ^ (i + j) ∂μ := by
            rw [integral_sub (hint (i + j)) ((hint i).const_mul (y ^ j))]
        _ = _ := by
            rw [integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
              hmom (i + j), hmom i, hmom j]
    linarith
  have houter : 0 ≤ ∫ y : ℝ, (selfConvolutiveMoment α c (i + j) -
      y ^ j * selfConvolutiveMoment α c i - y ^ i * selfConvolutiveMoment α c j + y ^ (i + j)) ∂μ :=
    integral_nonneg_of_ae (by filter_upwards [hae] with y hy; exact hinner y hy)
  have hi1 : Integrable (fun y : ℝ ↦ selfConvolutiveMoment α c (i + j) -
      y ^ j * selfConvolutiveMoment α c i) μ := (integrable_const _).sub ((hint j).mul_const _)
  have hi2 : Integrable (fun y : ℝ ↦ selfConvolutiveMoment α c (i + j) -
      y ^ j * selfConvolutiveMoment α c i - y ^ i * selfConvolutiveMoment α c j) μ :=
    hi1.sub ((hint i).mul_const _)
  have heval2 : ∫ y : ℝ, (selfConvolutiveMoment α c (i + j) - y ^ j * selfConvolutiveMoment α c i -
        y ^ i * selfConvolutiveMoment α c j + y ^ (i + j)) ∂μ =
      2 * (selfConvolutiveMoment α c (i + j) -
        selfConvolutiveMoment α c i * selfConvolutiveMoment α c j) := by
    calc _ = (∫ y : ℝ, (selfConvolutiveMoment α c (i + j) - y ^ j * selfConvolutiveMoment α c i -
            y ^ i * selfConvolutiveMoment α c j) ∂μ) + ∫ y : ℝ, y ^ (i + j) ∂μ :=
          integral_add hi2 (hint (i + j))
      _ = ((∫ y : ℝ, (selfConvolutiveMoment α c (i + j) - y ^ j * selfConvolutiveMoment α c i) ∂μ) -
            ∫ y : ℝ, y ^ i * selfConvolutiveMoment α c j ∂μ) + ∫ y : ℝ, y ^ (i + j) ∂μ := by
          rw [integral_sub hi1 ((hint i).mul_const _)]
      _ = ((∫ _ : ℝ, selfConvolutiveMoment α c (i + j) ∂μ) -
            (∫ y : ℝ, y ^ j * selfConvolutiveMoment α c i ∂μ) -
            (∫ y : ℝ, y ^ i * selfConvolutiveMoment α c j ∂μ)) + ∫ y : ℝ, y ^ (i + j) ∂μ := by
          rw [integral_sub (integrable_const _) ((hint j).mul_const _)]
      _ = _ := by
          rw [integral_const, probReal_univ, one_smul, integral_mul_const, integral_mul_const,
            hmom j, hmom i, hmom (i + j)]; ring
  linarith

/-- **Sub-factorial growth bound**: for $\alpha > 0$, $c > 0$, and every $k \in \mathbb{N}$,
`selfConvolutiveMoment α c k ≤ (α + c + 1) ^ k * k!`. -/
theorem selfConvolutiveMoment_le_factorial {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (k : ℕ) :
    selfConvolutiveMoment α c k ≤ (α + c + 1) ^ k * (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [selfConvolutiveMoment_succ]
    have hsum_le : ∑ i ∈ Finset.range (k + 1),
          selfConvolutiveMoment α c i * selfConvolutiveMoment α c (k - i) ≤
        ((k : ℝ) + 1) * selfConvolutiveMoment α c k := by
      calc _ ≤ ∑ _i ∈ Finset.range (k + 1), selfConvolutiveMoment α c k :=
            Finset.sum_le_sum fun i hi ↦ by
              have hik : i ≤ k := by rw [Finset.mem_range] at hi; omega
              simpa [Nat.add_sub_cancel' hik] using moment_mul_le_moment_add hα hc i (k - i)
        _ = ((k : ℝ) + 1) * selfConvolutiveMoment α c k := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
    have huk_nn := selfConvolutiveMoment_nonneg hα.le hc.le k
    have hcoef : α + k + c * ((k : ℝ) + 1) ≤ (α + c + 1) * ((k : ℝ) + 1) := by nlinarith
    calc _ ≤ (α + k) * selfConvolutiveMoment α c k +
            c * (((k : ℝ) + 1) * selfConvolutiveMoment α c k) := by gcongr
      _ = (α + k + c * ((k : ℝ) + 1)) * selfConvolutiveMoment α c k := by ring
      _ ≤ ((α + c + 1) * ((k : ℝ) + 1)) * ((α + c + 1) ^ k * (k.factorial : ℝ)) :=
          mul_le_mul hcoef ih huk_nn (by positivity)
      _ = (α + c + 1) ^ (k + 1) * ((k + 1).factorial : ℝ) := by
          rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]; ring

/-- Exponential moment integrability of $\nu_{\alpha, c}$: $x \mapsto e^{a |x|}$ is
$\nu_{\alpha, c}$-integrable for every $0 < a < (\alpha + c + 1)^{-1}$. -/
theorem integrable_exp_mul_abs_laguerreEquilibriumMeasure {α c a : ℝ}
    (hα : 0 < α) (hc : 0 < c) (ha0 : 0 < a) (haR : a < (α + c + 1)⁻¹) :
    Integrable (fun x : ℝ ↦ Real.exp (a * |x|))
      (laguerreEquilibriumMeasure α c hα hc : Measure ℝ) := by
  refine integrable_exp_mul_abs_of_even_moment_le
    (representsHamburgerMoment_laguerreEquilibriumMeasure hα hc)
    zero_le_one (by positivity : 0 < α + c + 1) (fun m ↦ ?_) ha0 haR
  rw [one_mul, jacobiMoment_eq_selfConvolutiveMoment hα hc]
  exact selfConvolutiveMoment_le_factorial hα hc (2 * m)

/-- **Hamburger moment determinacy of $\nu_{\alpha, c}$**: any Borel probability measure $\mu$ on
$\mathbb{R}$ whose moments match `jacobiMoment α c` coincides with
`laguerreEquilibriumMeasure α c hα hc`. -/
theorem eq_laguerreEquilibriumMeasure_of_moments {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (μ : ProbabilityMeasure ℝ)
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ) ∧
      ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ) = jacobiMoment α c k) :
    μ = laguerreEquilibriumMeasure α c hα hc := by
  have hfin : IsFiniteMeasure (μ : Measure ℝ) :=
    ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  apply Subtype.ext
  exact eq_of_representsHamburgerMoment_of_even_moment_le
    ⟨hfin, hmom⟩ (representsHamburgerMoment_laguerreEquilibriumMeasure hα hc)
    zero_le_one (by positivity : 0 < α + c + 1) fun m ↦ by
      rw [one_mul, jacobiMoment_eq_selfConvolutiveMoment hα hc]
      exact selfConvolutiveMoment_le_factorial hα hc (2 * m)


/-- The equilibrium measure $\nu_{\alpha, c}$ is moment-determinate on $[0, \infty)$. -/
theorem isMomentDeterminateOn_Ici_laguerreEquilibriumMeasure {α c : ℝ} (hα : 0 < α)
    (hc : 0 < c) :
    IsMomentDeterminateOn (Set.Ici (0 : ℝ))
      (laguerreEquilibriumMeasure α c hα hc : Measure ℝ) :=
  IsMomentDeterminateOn.of_probabilityMeasure
    (by simpa only [Set.compl_Ici] using laguerreEquilibriumMeasure_Iio_zero hα hc)
    (integrable_pow_laguerreEquilibriumMeasure hα hc)
    (fun ν hνprob _ hν_int hν_mom ↦ by
      have heq := eq_laguerreEquilibriumMeasure_of_moments hα hc ⟨ν, hνprob⟩ fun k ↦
        ⟨hν_int k, (hν_mom k).trans (integral_pow_laguerreEquilibriumMeasure hα hc k)⟩
      exact congrArg Subtype.val heq)

/-- The equilibrium measure $\nu_{\alpha, c}$ is moment-determinate on $\mathbb{R}$. -/
theorem isMomentDeterminate_laguerreEquilibriumMeasure {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    IsMomentDeterminate (laguerreEquilibriumMeasure α c hα hc : Measure ℝ) :=
  isMomentDeterminate_iff_isMomentDeterminateOn_univ.mpr <|
    IsMomentDeterminateOn.of_probabilityMeasure (by simp)
      (integrable_pow_laguerreEquilibriumMeasure hα hc)
      (fun ν hνprob _ hν_int hν_mom ↦ by
        have heq := eq_laguerreEquilibriumMeasure_of_moments hα hc ⟨ν, hνprob⟩ fun k ↦
          ⟨hν_int k, (hν_mom k).trans (integral_pow_laguerreEquilibriumMeasure hα hc k)⟩
        exact congrArg Subtype.val heq)

section Witnesses

/-- Second self-convolutive moment witness: $u_2 = (\alpha + c)^2 + (c + 1)(\alpha + c)$. -/
theorem selfConvolutiveMoment_two (α c : ℝ) :
    selfConvolutiveMoment α c 2 = (α + c) ^ 2 + (c + 1) * (α + c) := by
  rw [selfConvolutiveMoment_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp
  ring

/-- Non-degeneracy witness: for $\alpha > 0$ and $c > 0$, $\nu_{\alpha, c}$ is not a Dirac point
mass at any $x_0 \in \mathbb{R}$, as its variance $(c + 1)(\alpha + c)$ is strictly positive. -/
theorem laguerreEquilibriumMeasure_ne_dirac {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (x₀ : ℝ) :
    (laguerreEquilibriumMeasure α c hα hc : Measure ℝ) ≠ Measure.dirac x₀ := by
  intro heq
  have hm1 := integral_pow_laguerreEquilibriumMeasure_eq_selfConvolutive hα hc 1
  have hm2 := integral_pow_laguerreEquilibriumMeasure_eq_selfConvolutive hα hc 2
  rw [heq, integral_dirac (fun x : ℝ ↦ x ^ 1) x₀, selfConvolutiveMoment_one] at hm1
  rw [heq, integral_dirac (fun x : ℝ ↦ x ^ 2) x₀, selfConvolutiveMoment_two] at hm2
  simp only [pow_one] at hm1
  nlinarith [mul_pos (by linarith : (0 : ℝ) < c + 1) (by linarith : (0 : ℝ) < α + c)]


end Witnesses

end Papers.arxiv_2004_14613
